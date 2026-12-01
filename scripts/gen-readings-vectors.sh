#!/usr/bin/env bash
# Regenerate the readings vectors: for each seed Tests/readings-seeds/<format>/<id>.json (a davxy
# STF case's input and pre-state), run the model (`readingsgen`, Tests/ReadingsGen.lean) and write
# the whole case, with the model's output and post-state, to vectors/readings/<format>/<id>.json.
# Expected outputs therefore come from jam-lean, never from hand-writing.
#   scripts/gen-readings-vectors.sh          # regenerate
#   scripts/gen-readings-vectors.sh --check  # fail if a committed vector differs from the model's
set -euo pipefail
cd "$(dirname "$0")/.."
lake build readingsgen-exe >/dev/null
status=0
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
