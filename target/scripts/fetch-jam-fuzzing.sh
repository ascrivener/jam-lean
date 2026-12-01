#!/usr/bin/env bash
# Fetch jam-conformance/jam-fuzzing at the pinned commit into target/vendor/jam-fuzzing: the GP v0.8.0
# fuzzer sessions, of which the target's crafter and vector generators use the genesis
# (fuzz-proto/examples/0.8.0/no_forks/00000001_fuzzer_initialize.bin, converted by JamTarget/Upgrade.lean).
set -euo pipefail
REPO=https://github.com/jam-conformance/jam-fuzzing
COMMIT=cddba17d4a0798a7c794e003df0c21140e1fc09a
DEST="$(dirname "$0")/../vendor/jam-fuzzing"
if [ ! -d "$DEST/.git" ]; then
  git clone --quiet "$REPO" "$DEST"
fi
git -C "$DEST" -c advice.detachedHead=false checkout --quiet "$COMMIT"
echo "jam-fuzzing at $(git -C "$DEST" rev-parse HEAD)"
