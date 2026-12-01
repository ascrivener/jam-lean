#!/usr/bin/env bash
# Fetch the binary block-import traces of the Gray Paper v0.8.1 JAM test vectors
# (davxy/jam-test-vectors PR 117, "update traces", pinned at commit af66762; `traces/*/*.bin`,
# about 1.8 GB, 1000 blocks) into vendor/jam-traces-081. The JSON copies are left out. Their tiny
# chain is the fuzzer protocol's (jam-fuzzing fuzz-proto/README.md, "Protocol Parameters"), with
# 𝖦_A = 10,000,000 and 𝖦_I = 50,000,000 (`JAM.Params.tiny`). Pass trace names to fetch only those.
set -euo pipefail
REPO=https://github.com/davxy/jam-test-vectors.git
COMMIT=af667627ba4bb26baf214d1ac049ba4d202ba2c8   # PR 117 head, "update traces"
DEST="$(dirname "$0")/../vendor/jam-traces-081"
if [ ! -d "$DEST/.git" ]; then
  git init --quiet "$DEST"
  git -C "$DEST" remote add origin "$REPO"
fi
names=("$@")
if [ ${#names[@]} -eq 0 ]; then
  names=(fallback safrole storage storage_light preimages preimages_light fuzzy fuzzy_light)
fi
patterns=()
for n in "${names[@]}"; do patterns+=("/traces/$n/*.bin"); done
git -C "$DEST" sparse-checkout set --no-cone "${patterns[@]}"
git -C "$DEST" fetch --quiet --depth 1 --filter=blob:none origin "$COMMIT"
git -C "$DEST" -c advice.detachedHead=false checkout --quiet "$COMMIT"
[ "$(git -C "$DEST" rev-parse HEAD)" = "$COMMIT" ]
echo "jam-test-vectors v0.8.1 traces at ${COMMIT:0:7}: ${names[*]}"
