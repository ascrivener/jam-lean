#!/usr/bin/env bash
# Fetch jam-conformance/jam-fuzzing at the pinned commit into target/vendor/jam-fuzzing:
# * the official GP v0.8.1 fuzzer sessions (fuzz-proto/examples/0.8.1/{forks,no_forks}), replayed in CI;
# * the GP v0.8.0 sessions, of which the target's crafter and vector generators use the genesis
#   (fuzz-proto/examples/0.8.0/no_forks/00000001_fuzzer_initialize.bin, converted by
#   JamTarget/Upgrade.lean); unchanged since the earlier pin cddba17.
set -euo pipefail
REPO=https://github.com/jam-conformance/jam-fuzzing
COMMIT=15f206d7e79b3db5f70eea6512766bf7aed665fb   # [0.8.1] minifuzz examples
DEST="$(dirname "$0")/../vendor/jam-fuzzing"
if [ ! -d "$DEST/.git" ]; then
  git clone --quiet "$REPO" "$DEST"
fi
git -C "$DEST" cat-file -e "$COMMIT^{commit}" 2>/dev/null || git -C "$DEST" fetch --quiet origin
git -C "$DEST" -c advice.detachedHead=false checkout --quiet "$COMMIT"
echo "jam-fuzzing at $(git -C "$DEST" rev-parse HEAD)"
