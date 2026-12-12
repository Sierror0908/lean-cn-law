#!/usr/bin/env python3
"""Unit tests for scripts/sync_contributors.py."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import sync_contributors as sc  # noqa: E402


class SyncContributorsTests(unittest.TestCase):
    def test_rest_all_sources_including_coauthors_and_reviews_fallback(self) -> None:
        api = "https://api.github.com/repos/example/law"
        pages = {
            f"{api}/contributors?per_page=100": [{"login": "Committer", "id": 1}],
            f"{api}/commits?per_page=100": [
                {
                    "author": {"login": "CommitAuthor", "id": 2},
                    "committer": {"login": "web-flow", "id": 19864447},
                    "commit": {
                        "author": {"email": "commitauthor@example.org"},
                        "committer": {"email": "noreply@github.com"},
                        "message": (
                            "feat: sample\n\n"
                            "Co-authored-by: Alice <101+CoAuthorId@users.noreply.github.com>\n"
                            "Co-authored-by: Bob <CoAuthorPlain@users.noreply.github.com>\n"
                            "Co-authored-by: @AtHandleAuthor <someone@example.org>\n"
                            "Co-authored-by: KnownEmail <commitauthor@example.org>\n"
                            "Co-authored-by: Claude <noreply@anthropic.com>\n"
                            "Co-authored-by: Devin <158243242+devin-ai-integration[bot]@users.noreply.github.com>\n"
                        ),
                    },
                },
            ],
            f"{api}/pulls?state=all&per_page=100": [
                {"number": 42, "user": {"login": "PrAuthor", "id": 3}},
            ],
            f"{api}/pulls/42/reviews?per_page=100": [
                {"user": {"login": "PrReviewer", "id": 4}},
                {"user": {"login": "review-bot[bot]", "type": "Bot"}},
            ],
            f"{api}/issues?state=all&per_page=100": [{"user": {"login": "IssueAuthor", "id": 5}}],
            f"{api}/issues/comments?per_page=100": [
                {"user": {"login": "DiscussionReader", "id": 6}, "body": "@mentions are not authors"},
                {"user": {"login": "Automation", "type": "Bot"}},
                {"user": None},
            ],
            f"{api}/pulls/comments?per_page=100": [
                {"user": {"login": "CodeReviewer", "id": 7}},
                {"user": {"login": "discussionreader"}},
                {"user": {"login": "codex"}},
            ],
        }
        with patch.object(sc, "fetch_paginated_api", side_effect=lambda url, token: pages[url]):
            users = sc.fetch_all_github_users("example/law", None)
        people = sc.merge_and_sort_contributors(users, sc.DEFAULT_EXCLUDE)
        self.assertEqual(
            [p["login"] for p in people],
            [
                "AtHandleAuthor",
                "CoAuthorId",
                "CoAuthorPlain",
                "CodeReviewer",
                "CommitAuthor",
                "Committer",
                "DiscussionReader",
                "IssueAuthor",
                "PrAuthor",
                "PrReviewer",
            ],
        )
        by_login = {p["login"]: p for p in people}
        self.assertEqual(by_login["CoAuthorId"]["id"], 101)
        self.assertIn("avatars.githubusercontent.com/u/101", by_login["CoAuthorId"]["avatar_url"])
        self.assertEqual(by_login["DiscussionReader"]["id"], 6)

    def test_authenticated_graphql_reviews_discussions_and_profile_hydration(self) -> None:
        api = "https://api.github.com/repos/example/law"
        rest_pages = {
            f"{api}/contributors?per_page=100": [{"login": "Committer", "id": 1}],
            f"{api}/commits?per_page=100": [
                {
                    "author": {"login": "Committer", "id": 1},
                    "committer": {"login": "web-flow", "id": 19864447},
                    "commit": {
                        "message": "fix: edge case\n\nCo-authored-by: Carol <carolhandle@users.noreply.github.com>\n",
                    },
                }
            ],
            f"{api}/pulls?state=all&per_page=100": [{"number": 7, "user": {"login": "PrAuthor", "id": 2}}],
            f"{api}/issues?state=all&per_page=100": [{"user": {"login": "IssueAuthor", "id": 3}}],
            f"{api}/issues/comments?per_page=100": [{"user": {"login": "IssueCommenter", "id": 4}}],
            f"{api}/pulls/comments?per_page=100": [{"user": {"login": "InlineReviewer", "id": 5}}],
        }

        def fake_graphql(query: str, variables: dict, token: str) -> dict:
            self.assertEqual(token, "tok-123")
            if query == sc.PR_REVIEWS_QUERY:
                if variables["cursor"] is None:
                    return {
                        "repository": {
                            "pullRequests": {
                                "pageInfo": {"hasNextPage": True, "endCursor": "pr-p1"},
                                "nodes": [
                                    {
                                        "number": 7,
                                        "reviews": {
                                            "pageInfo": {"hasNextPage": True, "endCursor": "rev-p1"},
                                            "nodes": [
                                                {
                                                    "author": {
                                                        "__typename": "User",
                                                        "login": "GraphQLReviewer1",
                                                        "databaseId": 11,
                                                        "avatarUrl": "https://avatars.githubusercontent.com/u/11?v=4",
                                                        "url": "https://github.com/GraphQLReviewer1",
                                                    }
                                                }
                                            ],
                                        },
                                    }
                                ],
                            }
                        }
                    }
                return {
                    "repository": {
                        "pullRequests": {
                            "pageInfo": {"hasNextPage": False, "endCursor": None},
                            "nodes": [
                                {
                                    "number": 8,
                                    "reviews": {
                                        "pageInfo": {"hasNextPage": False, "endCursor": None},
                                        "nodes": [
                                            {
                                                "author": {
                                                    "__typename": "Bot",
                                                    "login": "ci-bot",
                                                    "avatarUrl": "",
                                                    "url": "https://github.com/apps/ci-bot",
                                                }
                                            }
                                        ],
                                    },
                                }
                            ],
                        }
                    }
                }
            if query == sc.PR_REVIEWS_MORE_QUERY:
                self.assertEqual(variables["number"], 7)
                return {
                    "repository": {
                        "pullRequest": {
                            "reviews": {
                                "pageInfo": {"hasNextPage": False, "endCursor": None},
                                "nodes": [
                                    {
                                        "author": {
                                            "__typename": "User",
                                            "login": "GraphQLReviewer2",
                                            "databaseId": 12,
                                            "avatarUrl": "https://avatars.githubusercontent.com/u/12?v=4",
                                            "url": "https://github.com/GraphQLReviewer2",
                                        }
                                    }
                                ],
                            }
                        }
                    }
                }
            if query == sc.DISCUSSIONS_QUERY:
                return {
                    "repository": {
                        "hasDiscussionsEnabled": True,
                        "discussions": {
                            "pageInfo": {"hasNextPage": False, "endCursor": None},
                            "nodes": [
                                {
                                    "number": 100,
                                    "author": {
                                        "__typename": "User",
                                        "login": "DiscussionAuthor",
                                        "databaseId": 20,
                                        "avatarUrl": "https://avatars.githubusercontent.com/u/20?v=4",
                                        "url": "https://github.com/DiscussionAuthor",
                                    },
                                    "comments": {
                                        "pageInfo": {"hasNextPage": True, "endCursor": "dc-p1"},
                                        "nodes": [
                                            {
                                                "id": "DC_1",
                                                "author": {
                                                    "__typename": "User",
                                                    "login": "DiscussionCommenter1",
                                                    "databaseId": 21,
                                                    "avatarUrl": "https://avatars.githubusercontent.com/u/21?v=4",
                                                    "url": "https://github.com/DiscussionCommenter1",
                                                },
                                                "replies": {
                                                    "pageInfo": {"hasNextPage": True, "endCursor": "dr-p1"},
                                                    "nodes": [
                                                        {
                                                            "author": {
                                                                "__typename": "User",
                                                                "login": "DiscussionReplier1",
                                                                "databaseId": 22,
                                                                "avatarUrl": "https://avatars.githubusercontent.com/u/22?v=4",
                                                                "url": "https://github.com/DiscussionReplier1",
                                                            }
                                                        }
                                                    ],
                                                },
                                            }
                                        ],
                                    },
                                }
                            ],
                        },
                    }
                }
            if query == sc.DISCUSSION_COMMENTS_MORE_QUERY:
                self.assertEqual(variables["number"], 100)
                return {
                    "repository": {
                        "discussion": {
                            "comments": {
                                "pageInfo": {"hasNextPage": False, "endCursor": None},
                                "nodes": [
                                    {
                                        "id": "DC_2",
                                        "author": {
                                            "__typename": "User",
                                            "login": "DiscussionCommenter2",
                                            "databaseId": 23,
                                            "avatarUrl": "https://avatars.githubusercontent.com/u/23?v=4",
                                            "url": "https://github.com/DiscussionCommenter2",
                                        },
                                        "replies": {"pageInfo": {"hasNextPage": False, "endCursor": None}, "nodes": []},
                                    },
                                    {
                                        "id": "DC_3",
                                        "author": {"__typename": "Mannequin", "login": "ghost-import"},
                                        "replies": {"pageInfo": {"hasNextPage": False, "endCursor": None}, "nodes": []},
                                    },
                                ],
                            }
                        }
                    }
                }
            if query == sc.DISCUSSION_REPLIES_MORE_QUERY:
                self.assertEqual(variables["id"], "DC_1")
                return {
                    "node": {
                        "replies": {
                            "pageInfo": {"hasNextPage": False, "endCursor": None},
                            "nodes": [
                                {
                                    "author": {
                                        "__typename": "User",
                                        "login": "DiscussionReplier2",
                                        "databaseId": 24,
                                        "avatarUrl": "https://avatars.githubusercontent.com/u/24?v=4",
                                        "url": "https://github.com/DiscussionReplier2",
                                    }
                                }
                            ],
                        }
                    }
                }
            raise AssertionError(f"Unexpected GraphQL query: {query[:40]}")

        def fake_profile(login: str, token: str | None) -> dict | None:
            self.assertEqual(login, "carolhandle")
            return {
                "login": "CarolHandle",
                "id": 99,
                "type": "User",
                "avatar_url": "https://avatars.githubusercontent.com/u/99?v=4",
                "html_url": "https://github.com/CarolHandle",
            }

        with (
            patch.object(sc, "fetch_paginated_api", side_effect=lambda url, token: rest_pages[url]),
            patch.object(sc, "fetch_graphql", side_effect=fake_graphql),
            patch.object(sc, "fetch_user_profile", side_effect=fake_profile),
        ):
            users = sc.fetch_all_github_users("example/law", "tok-123")

        people = sc.merge_and_sort_contributors(users, sc.DEFAULT_EXCLUDE)
        self.assertEqual(
            [p["login"] for p in people],
            [
                "CarolHandle",
                "Committer",
                "DiscussionAuthor",
                "DiscussionCommenter1",
                "DiscussionCommenter2",
                "DiscussionReplier1",
                "DiscussionReplier2",
                "GraphQLReviewer1",
                "GraphQLReviewer2",
                "InlineReviewer",
                "IssueAuthor",
                "IssueCommenter",
                "PrAuthor",
            ],
        )
        carol = next(p for p in people if p["login"] == "CarolHandle")
        self.assertEqual(carol["id"], 99)

    def test_disabled_discussions_returns_empty(self) -> None:
        with patch.object(
            sc,
            "fetch_graphql",
            return_value={"repository": {"hasDiscussionsEnabled": False, "discussions": {"nodes": []}}},
        ):
            self.assertEqual(sc.fetch_discussion_users_graphql("example/law", "tok"), [])

    def test_filters_bots_and_excluded_agents_and_sorts_case_insensitive(self) -> None:
        raw = [
            {"login": "Zhen1999", "id": 64884652, "type": "User", "avatar_url": "https://avatars.githubusercontent.com/u/64884652?v=4"},
            {"login": "codex", "id": 267193182, "type": "User", "avatar_url": "https://avatars.githubusercontent.com/u/267193182?v=4"},
            {"login": "dependabot[bot]", "id": 49699333, "type": "Bot", "avatar_url": "https://avatars.githubusercontent.com/u/49699333?v=4"},
            {"login": "lean-cn-law", "id": 1, "type": "Organization"},
            {"login": "YinkaiYu", "id": 104674783, "type": "User", "avatar_url": "https://avatars.githubusercontent.com/u/104674783?v=4"},
            {"login": "crazywoola", "id": 100913391, "type": "User", "avatar_url": "https://avatars.githubusercontent.com/u/100913391?v=4"},
            {"login": "yinkaiyu", "type": "User"},  # duplicate differing only by case
            None,
        ]
        result = sc.merge_and_sort_contributors(raw, sc.DEFAULT_EXCLUDE)
        self.assertEqual([c["login"] for c in result], ["crazywoola", "YinkaiYu", "Zhen1999"])
        self.assertEqual(result[1]["id"], 104674783)

    def test_wraps_rows_at_five_cells_per_row(self) -> None:
        contribs = [
            {
                "login": f"user{i}",
                "id": i,
                "avatar_url": f"https://avatars.githubusercontent.com/u/{i}?v=4",
                "html_url": f"https://github.com/user{i}",
            }
            for i in range(1, 8)
        ]
        table = sc.render_readme_table(contribs, cells_per_row=5)
        self.assertEqual(table.count("  <tr>"), 2)
        self.assertEqual(table.count("  </tr>"), 2)
        self.assertIn("<sub><b>@user1</b></sub>", table)
        self.assertIn("<sub><b>@user7</b></sub>", table)
        self.assertIn("&amp;s=96", table)

    def test_replace_marked_block_preserves_surrounding_blank_lines(self) -> None:
        src = (
            "Intro\n\n"
            "<!-- contributors:start -->\nold\n<!-- contributors:end -->\n\n"
            "- **License**: Apache 2.0\n"
        )
        out = sc.replace_marked_block(src, "<table>\n</table>")
        self.assertIn("</table>\n<!-- contributors:end -->\n\n- **License**", out)
        # Idempotent on second application
        self.assertEqual(sc.replace_marked_block(out, "<table>\n</table>"), out)

    def test_replace_marked_block_fails_closed_when_markers_missing(self) -> None:
        with self.assertRaises(ValueError):
            sc.replace_marked_block("No markers here\n", "<table></table>")

    def test_repo_files_pass_offline_check(self) -> None:
        self.assertEqual(sc.main(["--check"]), 0)


if __name__ == "__main__":
    unittest.main()
