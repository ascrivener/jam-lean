#!/usr/bin/env bash
# Fetch the Gray Paper v0.8.1 JAM test vectors (codec, the STFs the model checks, trie, shuffle and
# erasure) into vendor/jam-test-vectors.
# RUN-ONLY BRANCH: REV is the head of the draft PR jam-conformance/jam-test-vectors#117 (v0.8.1,
# "feedback welcome"). Adam, 2026-11-30: run now, pin on merge; main's pin moves only after #117
# merges upstream.
set -euo pipefail
REPO=https://github.com/jam-conformance/jam-test-vectors.git
REV=af667627ba4bb26baf214d1ac049ba4d202ba2c8
DEST="$(dirname "$0")/../vendor/jam-test-vectors"
if [ ! -d "$DEST/.git" ]; then
  git init --quiet "$DEST"
  git -C "$DEST" remote add origin "$REPO"
fi
git -C "$DEST" sparse-checkout set codec stf/accumulate stf/history stf/authorizations stf/statistics \
  stf/preimages stf/disputes stf/assurances stf/reports stf/safrole trie shuffle erasure
if ! git -C "$DEST" cat-file -e "$REV^{commit}" 2>/dev/null; then
  git -C "$DEST" fetch --quiet --depth 1 --filter=blob:none origin "$REV"
fi
git -C "$DEST" -c advice.detachedHead=false checkout --quiet "$REV"
echo "jam-test-vectors at ${REV:0:7} (jam-conformance/jam-test-vectors#117 head)"
