#!/bin/sh
set -eu
cd "$(dirname "$0")"
tool="$HOME/.elan/toolchains/leanprover--lean4---v4.37.0-rc2/bin"
if [ -x "$tool/lean" ]; then export PATH="$tool:$PATH"; fi
lean --version
lake build
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|native_decide|unsafe)([^[:alnum:]_]|$)|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]' MDS/*.lean MDS.lean Tests.lean Audit.lean; then exit 1; fi
for f in MDS/*.lean MDS.lean Tests.lean; do
  printf 'Checking %s\n' "$f"
  lake env lean -DwarningAsError=true "$f"
done
audit=.lake/axioms.log
lake env lean -DwarningAsError=true Audit.lean > "$audit"
cat "$audit"
awk '/depends on axioms:/ {
  n++
  sub(/^.*depends on axioms: /,"")
  gsub(/propext|Classical\.choice|Quot\.sound|\[|\]| |,/,"")
  if (length($0)) bad=1
}
END { if (n!=60 || bad) exit 1; print "Axiom audit passed for",n,"declarations" }' "$audit"
lake env leanchecker -v MDS >.lake/replay.log 2>&1 || { cat .lake/replay.log; exit 1; }
cat .lake/replay.log
for f in MDS/*.lean; do
  mod=$(basename "$f" .lean)
  grep -Fxq "replaying MDS.$mod" .lake/replay.log || exit 1
done
echo "Verified."

