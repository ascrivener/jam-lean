#!/bin/sh
# Standard target entry point: bind JAM_FUZZ_SOCK_PATH and run one `jam-lean-target serve`
# process per fuzzer connection (fresh session state for each, as the protocol requires).
set -eu
# `docker run IMAGE blockviz [ARGS]`: block import stage by stage, as JSON (docs/blockviz.md).
if [ "${1:-}" = blockviz ]; then
  shift; exec /usr/local/bin/blockviz "$@"
fi
if [ -z "${JAM_FUZZ:-}" ]; then
  echo "jam-lean-target has only a fuzz mode; set JAM_FUZZ" >&2; exit 1
fi
# jam-fuzzing fuzz-proto/README.md, "Entry Point": with JAM_FUZZ defined, JAM_FUZZ_SPEC,
# JAM_FUZZ_DATA_PATH and JAM_FUZZ_SOCK_PATH must all be provided, and a target must refuse to start
# if any is missing. No default spec: the fuzzer's default (`fuzz` since GP 0.8.1) is not ours.
for v in JAM_FUZZ_SPEC JAM_FUZZ_DATA_PATH JAM_FUZZ_SOCK_PATH; do
  eval "val=\${$v:-}"
  if [ -z "$val" ]; then
    echo "jam-lean-target: JAM_FUZZ is set but $v is missing; refusing to start (see the fuzzer's fuzz-proto/README.md, Entry Point)" >&2
    exit 1
  fi
done
case "$JAM_FUZZ_SPEC" in
  tiny|fuzz|full) ;;
  *) echo "jam-lean-target: JAM_FUZZ_SPEC must be tiny, fuzz or full, not $JAM_FUZZ_SPEC; refusing to start" >&2; exit 1 ;;
esac
mkdir -p "$JAM_FUZZ_DATA_PATH" "$(dirname "$JAM_FUZZ_SOCK_PATH")"
rm -f "$JAM_FUZZ_SOCK_PATH"
exec socat UNIX-LISTEN:"$JAM_FUZZ_SOCK_PATH",fork EXEC:"/usr/local/bin/jam-lean-target serve"
