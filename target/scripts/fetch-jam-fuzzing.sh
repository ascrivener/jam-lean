#!/usr/bin/env bash
# Fetch jam-conformance/jam-fuzzing at the pinned commits:
# * target/vendor/jam-fuzzing at COMMIT (1b85472, jam-fuzzing PR 237, which shrank the `fuzz` spec
#   and re-recorded the examples on it):
#   - the official GP v0.8.1 fuzzer sessions (fuzz-proto/examples/0.8.1/{forks,no_forks}), recorded
#     on the `fuzz` chain and replayed in CI with JAM_FUZZ_SPEC=fuzz;
#   - the GP v0.8.0 sessions, of which the target's crafter and vector generators use the genesis
#     (fuzz-proto/examples/0.8.0/no_forks/00000001_fuzzer_initialize.bin, converted by
#     JamTarget/Upgrade.lean); unchanged since the earlier pins cddba17 and 15f206d.
# * target/vendor/jam-fuzzing-15f206d at BLOCKVIZ_COMMIT (15f206d): the earlier GP v0.8.1 sessions,
#   recorded on the `tiny` chain, from which `blockviz --examples` exports the committed
#   docs/blockviz/*.json (a git worktree of the same clone).
set -euo pipefail
REPO=https://github.com/jam-conformance/jam-fuzzing
COMMIT=1b8547290a39233b0869bbe2c083a09b3c669f8c            # [fuzz-proto] Shrink the fuzz spec (#237)
BLOCKVIZ_COMMIT=15f206d7e79b3db5f70eea6512766bf7aed665fb   # [0.8.1] minifuzz examples (tiny)
VENDOR="$(cd "$(dirname "$0")/.." && pwd)/vendor"
DEST="$VENDOR/jam-fuzzing"
OLD="$VENDOR/jam-fuzzing-15f206d"
if [ ! -d "$DEST/.git" ]; then
  git clone --quiet "$REPO" "$DEST"
fi
for c in "$COMMIT" "$BLOCKVIZ_COMMIT"; do
  git -C "$DEST" cat-file -e "$c^{commit}" 2>/dev/null || git -C "$DEST" fetch --quiet origin
done
git -C "$DEST" -c advice.detachedHead=false checkout --quiet "$COMMIT"
if [ ! -e "$OLD/.git" ]; then
  git -C "$DEST" worktree prune
  git -C "$DEST" worktree add --quiet --detach "$OLD" "$BLOCKVIZ_COMMIT"
fi
git -C "$OLD" -c advice.detachedHead=false checkout --quiet "$BLOCKVIZ_COMMIT"
echo "jam-fuzzing at $(git -C "$DEST" rev-parse HEAD); blockviz sessions at $(git -C "$OLD" rev-parse HEAD)"
