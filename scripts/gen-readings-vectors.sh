#!/usr/bin/env bash
# Regenerate the readings vectors (block-import sessions first, see below): for each seed Tests/readings-seeds/<format>/<id>.json (a davxy
# STF case's input and pre-state), run the model (`readingsgen`, Tests/ReadingsGen.lean) and write
# the whole case, with the model's output and post-state, to vectors/readings/<format>/<id>.json.
# Expected outputs therefore come from jam-lean, never from hand-writing.
#   scripts/gen-readings-vectors.sh          # regenerate
#   scripts/gen-readings-vectors.sh --check  # fail if a committed vector differs from the model's
set -euo pipefail
cd "$(dirname "$0")/.."
lake build readingsgen-exe readingssession-exe >/dev/null
status=0
# Block-import sessions: Tests/readings-seeds/session/<id>.txt → vectors/readings/session/<id>/
# (`readingssession gen`, Tests/ReadingsSession.lean), the fuzzer's session format with the model's answers.
for seed in Tests/readings-seeds/session/*.txt; do
  [ -e "$seed" ] || continue
  id=$(basename "$seed" .txt)
  out=vectors/readings/session/$id
  if [ "${1:-}" = "--check" ]; then
    tmp=$(mktemp -d)
    .lake/build/bin/readingssession gen "$seed" "$tmp/$id" >/dev/null
    if ! diff -r "$tmp/$id" "$out" >/dev/null 2>&1; then echo "$out differs from the model's output" >&2; status=1; fi
    rm -rf "$tmp"
  else
    rm -rf "$out"; .lake/build/bin/readingssession gen "$seed" "$out"
  fi
done
for seed in Tests/readings-seeds/*/*.json; do
  fmt=$(basename "$(dirname "$seed")"); id=$(basename "$seed" .json)
  out=vectors/readings/$fmt/$id.json
  mkdir -p "vectors/readings/$fmt"
  new=$(.lake/build/bin/readingsgen "$fmt" "$seed" | python3 -c 'import json,sys; print(json.dumps(json.load(sys.stdin), indent=4))')
  if [ "${1:-}" = "--check" ]; then
    if [ "$new" != "$(cat "$out" 2>/dev/null)" ]; then echo "$out differs from the model's output" >&2; status=1; fi
  else
    printf '%s\n' "$new" > "$out"; echo "wrote $out"
  fi
done
exit $status
