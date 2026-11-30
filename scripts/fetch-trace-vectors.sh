#!/usr/bin/env bash
# Fetch the binary block-import traces of the Gray Paper v0.8.1 JAM test vectors
# (jam-conformance/jam-test-vectors `traces/*/*.bin`) into vendor/jam-traces.
# RUN-ONLY BRANCH: REV is the head of the draft PR jam-conformance/jam-test-vectors#117.
# The JSON copies are left out. Pass trace names to fetch only those, e.g.
#   scripts/fetch-trace-vectors.sh fallback safrole storage_light
set -euo pipefail
REPO=https://github.com/jam-conformance/jam-test-vectors.git
REV=af667627ba4bb26baf214d1ac049ba4d202ba2c8
DEST="$(dirname "$0")/../vendor/jam-traces"
if [ ! -d "$DEST/.git" ]; then
  git init --quiet "$DEST"
  git -C "$DEST" remote add origin "$REPO"
  git -C "$DEST" fetch --quiet --depth 1 --filter=blob:none origin "$REV"
fi
names=("$@")
if [ ${#names[@]} -eq 0 ]; then
  names=(fallback safrole storage storage_light preimages preimages_light fuzzy fuzzy_light)
fi
patterns=()
for n in "${names[@]}"; do patterns+=("/traces/$n/*.bin"); done
git -C "$DEST" sparse-checkout set --no-cone "${patterns[@]}"
git -C "$DEST" -c advice.detachedHead=false checkout --quiet "$REV"
echo "jam-test-vectors traces at ${REV:0:7}: ${names[*]}"
