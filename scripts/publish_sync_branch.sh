# Sourced by the two trusted main-branch generators after their file allowlists.
# Keep an identical open PR's SHA stable so repeated events don't reset CI.
case "$branch" in
  bot/sync-contributors|bot/sync-status) ;;
  *) echo "::error::Unexpected sync branch"; exit 1 ;;
esac
pr=$(gh pr list -R "$GITHUB_REPOSITORY" --base main --head "$branch" --state open \
  --json number,headRefOid,isCrossRepository \
  --jq '.[] | select(.isCrossRepository == false) | [.number,.headRefOid] | @tsv')
read -r existing_pr previous_sha <<< "$pr"
if [ -n "$existing_pr" ]; then
  # Don't starve a busy repository by overwriting a batch mid-verification.
  active=$(gh run list -R "$GITHUB_REPOSITORY" -w ci.yml --commit "$previous_sha" \
    --json status --jq '[.[] | select(.status != "completed")] | length')
  if [ "$active" != 0 ]; then
    echo "PR #$existing_pr is being verified. Deferring changes to the next sync."
    exit 0
  fi
fi
sync_sha=$(git rev-parse HEAD)
if [ -n "$existing_pr" ] && git fetch --depth=2 origin "refs/heads/$branch" &&
   [ "$(git rev-parse FETCH_HEAD^)" = "$(git rev-parse HEAD^)" ] &&
   git diff --quiet FETCH_HEAD HEAD; then
  sync_sha=$(git rev-parse FETCH_HEAD)
else
  git push --force origin "HEAD:refs/heads/$branch"
fi

verify_sync_branch() {
  # A GITHUB_TOKEN push creates an approval-gated pull_request run. Dispatch
  # the full read-only CI on this commit instead. A custom token triggers PR CI.
  if [ "$USE_BUILTIN_TOKEN" = true ]; then
    runs=$(gh run list -R "$GITHUB_REPOSITORY" -w ci.yml --commit "$sync_sha" \
      --event workflow_dispatch --json status,conclusion \
      --jq '[.[] | select(.status != "completed" or .conclusion == "success")] | length')
    if [ "$runs" = 0 ]; then
      gh workflow run ci.yml -R "$GITHUB_REPOSITORY" --ref "$branch"
    fi
  fi
  if [ "$(gh pr view "$1" -R "$GITHUB_REPOSITORY" --json autoMergeRequest --jq '.autoMergeRequest == null')" = true ]; then
    gh pr merge "$1" -R "$GITHUB_REPOSITORY" --auto --squash --match-head-commit "$sync_sha"
  fi
}
