#!/usr/bin/env bash
# Publish this checkout's .lake as the `lake-cache` release, for scripts/fetch-lake.sh. Run by CI after a
# green build on main (needs GH_TOKEN with contents: write, and gh, zstd).
#
#   scripts/publish-lake.sh model|full
#
# Scope: `model` is the model job's .lake (PVM, JAM, JamCrypto, the tests and the fuzzer target; no
# Services), published on every green main run; `full` is the proof attempts' whole build (manual runs).
#
# Assets: lake-<sha>-<scope>.tar.zst.NN (parts under GitHub's 2 GiB asset limit) and meta.txt, which names
# the current parts (sha=, time=, toolchain=, scope=, parts=). New parts are uploaded before meta.txt moves
# to them, and the parts meta.txt named before are kept, so a download in progress never sees a
# half-replaced set. Other parts are deleted, so the release holds at most two builds.
# meta.txt only moves forward (by commit time), since main's runs can overlap, and a `model` build never
# replaces a `full` one of the same commit. A newer model build does replace an older full one: most
# sessions want the current model, and the attempts' next green run on main publishes full again.
set -euo pipefail
SCOPE="${1:-}"
case "$SCOPE" in model|full) ;; *) echo "usage: $0 model|full" >&2; exit 2;; esac
REPO="${GITHUB_REPOSITORY:?}"; SHA="${GITHUB_SHA:?}"; TAG=lake-cache
time=$(git show -s --format=%cI "$SHA")
work=$(mktemp -d -p "${RUNNER_TEMP:-/tmp}")

if ! gh release view "$TAG" -R "$REPO" >/dev/null 2>&1; then
  gh release create "$TAG" -R "$REPO" --prerelease --target "$SHA" --title "main's latest .lake (for cloud sessions)" \
    --notes "Written by CI on every green main run; fetch it with scripts/fetch-lake.sh. Not a release of the project."
fi

cur_meta=$(gh release download "$TAG" -R "$REPO" -p meta.txt -O - 2>/dev/null || true)
cur() { printf '%s\n' "$cur_meta" | sed -n "s/^$1=//p"; }
cur_time=$(cur time); cur_sha=$(cur sha); cur_parts=$(cur parts); cur_scope=$(cur scope); cur_scope=${cur_scope:-full}  # before scope=: full
if [ -n "$cur_time" ] && [ "$(date -d "$cur_time" +%s)" -gt "$(date -d "$time" +%s)" ]; then
  echo "the published build ($cur_time) is newer than $SHA ($time); not publishing"; exit 0
fi
if [ "$cur_sha" = "$SHA" ] && { [ "$SCOPE" = "$cur_scope" ] || [ "$SCOPE" = model ]; }; then
  echo "a $cur_scope build of $SHA is already published; not replacing it with this $SCOPE build"; exit 0
fi

df -h "$work" .lake | sed 1d
stem="lake-$SHA-$SCOPE.tar.zst"
tar -cf - .lake | zstd -T0 -6 -q | split -b 1900M -d - "$work/$stem."
parts=$(cd "$work" && ls "$stem".* | tr '\n' ' ')
ls -l "$work"
gh release upload "$TAG" -R "$REPO" --clobber "$work/$stem".*
printf 'sha=%s\ntime=%s\ntoolchain=%s\nscope=%s\nparts=%s\n' "$SHA" "$time" "$(cat lean-toolchain)" "$SCOPE" "$parts" > "$work/meta.txt"
gh release upload "$TAG" -R "$REPO" --clobber "$work/meta.txt"

# keep this build's parts and the ones meta.txt named before; delete the rest
keep=" meta.txt $parts $cur_parts "
gh release view "$TAG" -R "$REPO" --json assets -q '.assets[].name' | while read -r a; do
  case "$keep" in
    *" $a "*) ;;
    *) gh release delete-asset "$TAG" "$a" -R "$REPO" -y ;;
  esac
done
rm -rf "$work"
