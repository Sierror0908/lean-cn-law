"""Preview or archive completed items in lean-cn-law's organization Project #1."""

import argparse
import json
import subprocess
import sys

ITEM = """
  id isArchived project { id }
  status: fieldValueByName(name: "Status") {
    ... on ProjectV2ItemFieldSingleSelectValue { name }
  }
"""
LIST = """
query($after: String) {
  organization(login: "lean-cn-law") {
    projectV2(number: 1) {
      id
      items(first: 100, after: $after) {
        nodes { %s }
        pageInfo { hasNextPage endCursor }
      }
    }
  }
}
""" % ITEM
READ = """
query($ids: [ID!]!) {
  nodes(ids: $ids) { ... on ProjectV2Item { %s } }
}
""" % ITEM
ARCHIVE = """
mutation($project: ID!, $item: ID!) {
  archiveProjectV2Item(input: {projectId: $project, itemId: $item}) {
    item { id isArchived }
  }
}
"""
BATCH = 20


def graphql(query, **variables):
    result = subprocess.run(
        ["gh", "api", "graphql", "--input", "-"],
        input=json.dumps({"query": query, "variables": variables}),
        capture_output=True, encoding="utf-8", check=True, timeout=90,
    )
    response = json.loads(result.stdout)
    if response.get("errors"):
        raise RuntimeError("GraphQL returned errors")
    return response["data"]


def eligible(item, project):
    return (
        item["project"]["id"] == project
        and item["isArchived"] is False
        and (item["status"] or {}).get("name") == "Done / 已完成"
    )


def collect():
    project = cursor = None
    seen = set()
    candidates = {}
    while True:
        board = graphql(LIST, after=cursor)["organization"]["projectV2"]
        if not board["id"] or (project and board["id"] != project):
            raise RuntimeError("Project identity missing or changed during pagination")
        project = board["id"]
        page = board["items"]
        for item in page["nodes"]:
            if eligible(item, project):
                candidates[item["id"]] = None
        info = page["pageInfo"]
        if info["hasNextPage"] is False:
            return project, list(candidates)
        cursor = info["endCursor"]
        if not cursor or cursor in seen:
            raise RuntimeError("Missing or repeated pagination cursor")
        seen.add(cursor)


def run(apply):
    project, candidates = collect()
    print(f"Project #1 archive candidates={len(candidates)}, apply={apply}")
    if not apply:
        for item_id in candidates:
            print(f"Would archive {item_id}")
        return
    archived = 0
    for start in range(0, len(candidates), BATCH):
        ids = candidates[start:start + BATCH]
        nodes = graphql(READ, ids=ids)["nodes"]
        for item_id, item in zip(ids, nodes, strict=True):
            if item is None or item["id"] != item_id:
                raise RuntimeError(f"Cannot confirm item {item_id}")
            if not eligible(item, project):
                print(f"Skipping changed item {item_id}")
                continue
            result = graphql(ARCHIVE, project=project, item=item_id)
            updated = result["archiveProjectV2Item"]["item"]
            if updated["id"] != item_id or updated["isArchived"] is not True:
                raise RuntimeError(f"Archive not confirmed for {item_id}")
            archived += 1
    print(f"Archived={archived}, skipped={len(candidates) - archived}")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--apply", action="store_true", help="Apply archive mutations")
    args = parser.parse_args(argv)
    try:
        run(args.apply)
    except (OSError, subprocess.SubprocessError, ValueError, KeyError, TypeError,
            RuntimeError) as exc:
        print(f"Project archive failed ({type(exc).__name__}): {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
