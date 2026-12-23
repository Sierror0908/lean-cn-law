# Sourced by the two trusted main-branch generators after their file allowlists.
# Keep an identical open PR's SHA stable so repeated events don't reset CI.
case "$branch" in
  bot/sync-contributors|bot/sync-status) ;;
  *) echo "::error::Unexpected sync branch"; exit 1 ;;
esac
pr=$(gh pr list -R "$GITHUB_REPOSITORY" --base main --head "$branch" --state open \
  --json number,headRefOid,mergeable,isCrossRepository \
  --jq '.[] | select(.isCrossRepository == false) | [.number,.headRefOid,(.mergeable // "UNKNOWN")] | @tsv')
read -r existing_pr previous_sha existing_mergeable <<< "$pr"
if [ -n "$existing_pr" ]; then
  # Don't starve a busy repository by overwriting a batch mid-verification.
  active=$(gh run list -R "$GITHUB_REPOSITORY" -w ci.yml --commit "$previous_sha" \
    --json status --jq '[.[] | select(.status != "completed")] | length')
  if [[ ! "$active" =~ ^[0-9]+$ ]] || [ "$active" != 0 ]; then
    echo "PR #$existing_pr is being verified. Deferring changes to the next sync."
    exit 0
  fi
  # On push churn, never reset an open, non-conflicting rolling PR that already passed CI.
  if [ "${GITHUB_EVENT_NAME:-}" = "push" ] && [ "${existing_mergeable:-}" != "CONFLICTING" ]; then
    passed=$(gh run list -R "$GITHUB_REPOSITORY" -w ci.yml --commit "$previous_sha" \
      --json status,conclusion --jq '[.[] | select(.status == "completed" and .conclusion == "success")] | length')
    if [[ ! "$passed" =~ ^[0-9]+$ ]] || [ "$passed" != 0 ]; then
      echo "PR #$existing_pr already passed CI and is awaiting merge. Deferring push churn."
      exit 0
    fi
  fi
fi
sync_sha=$(git rev-parse HEAD)
if [ -n "$existing_pr" ] && git fetch --depth=2 origin "refs/heads/$branch" &&
   [ "$(git rev-parse FETCH_HEAD^)" = "$(git rev-parse HEAD^)" ] &&
   git diff --quiet FETCH_HEAD HEAD; then
  sync_sha=$(git rev-parse FETCH_HEAD)
else
  # Atomic compare-and-swap so concurrent push/refresh fallback runs cannot clobber each other.
  if [ -n "$existing_pr" ]; then
    expected_remote_sha="$previous_sha"
  else
    expected_remote_sha="$(git ls-remote --heads origin "refs/heads/$branch" | awk '{print $1}')"
  fi
  if ! git push "--force-with-lease=refs/heads/$branch:${expected_remote_sha}" origin "HEAD:refs/heads/$branch"; then
    echo "Sync branch $branch moved concurrently; deferring publication."
    exit 0
  fi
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
