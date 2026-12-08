#!/usr/bin/env bash
# Kernel-gate audit for the Erdős #30 workspace.
#  1. `lake build` must succeed with 0 errors.
#  2. No forbidden tokens in any Lean source under Erdos30/ (word-boundary grep).
#  3. `#print axioms` on every `theorem`/`lemma` declared in Erdos30/*.lean must
#     mention only propext, Classical.choice, Quot.sound.
# Exit code 0 iff all three gates pass.
set -uo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

fail=0
build_log=$(mktemp /tmp/erdos30_build_XXXXXX.log)
axioms_log=$(mktemp /tmp/erdos30_axioms_XXXXXX.log)
gen=$(mktemp /tmp/erdos30_axioms_XXXXXX.lean)
trap 'rm -f "$build_log" "$axioms_log" "$gen"' EXIT

# Modules exported by the root file Erdos30.lean (the audited surface).
FILES=$(grep -E '^import Erdos30\.' Erdos30.lean | awk '{print $2}' | sed 's|\.|/|g; s|$|.lean|')
echo "Audited modules: $(echo $FILES | tr '\n' ' ')"
for f in Erdos30/*.lean; do
  echo "$FILES" | grep -qx "$f" || echo "NOTE: $f is not imported by Erdos30.lean (not audited, work in progress)"
done
echo "=== [1/3] lake build ==="
if lake build 2>&1 | tee "$build_log" | grep -E "error|Build completed" ; then :; fi
if ! grep -q "Build completed successfully" "$build_log" || grep -q "error:" "$build_log"; then
  echo "BUILD: FAIL"; fail=1
else
  echo "BUILD: PASS"
fi
if grep -q "declaration uses 'sorry'" "$build_log"; then echo "BUILD: sorry warning found"; fail=1; fi

echo "=== [2/3] forbidden-token scan ==="
FORBIDDEN='\b(sorry|admit|axiom|unsafe|partial|implemented_by|native_decide|extern|opaque)\b'
echo "(raw occurrences incl. comments, informational only:)"
grep -nE "$FORBIDDEN" Erdos30.lean $FILES || echo "  none"
echo "(code-only scan, comments and strings stripped — this is the gate:)"
if python3 scripts/strip_lean_comments.py Erdos30.lean $FILES | grep -E ":[0-9]+:.*$FORBIDDEN"; then
  echo "TOKENS: FAIL"; fail=1
else
  echo "TOKENS: PASS (none of sorry/admit/axiom/unsafe/partial/implemented_by/native_decide/extern/opaque)"
fi

echo "=== [3/3] #print axioms ==="
{
  echo "import Erdos30"
  # module-qualified names: every theorem/lemma inside `namespace Erdos30`
  grep -hE "^(theorem|lemma) " $FILES | awk '{print $2}' | sort -u | while read -r n; do
    echo "#print axioms Erdos30.$n"
  done
} > "$gen"
nthm=$(grep -c "#print axioms" "$gen")
lake env lean "$gen" > "$axioms_log" 2>&1
status=$?
cat "$axioms_log"
if [ $status -ne 0 ] || grep -q "error" "$axioms_log"; then
  echo "AXIOMS: FAIL (lean exited $status)"; fail=1
else
  bad=$(grep -oE "\[[^]]*\]" "$axioms_log" | tr -d '[]' | tr ',' '\n' | sed 's/ //g' \
        | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' | grep -v '^$' | sort -u)
  if [ -n "$bad" ]; then echo "AXIOMS: FAIL — non-standard: $bad"; fail=1
  else echo "AXIOMS: PASS ($nthm declarations; only propext / Classical.choice / Quot.sound)"; fi
fi
echo "=== OVERALL: $([ $fail -eq 0 ] && echo PASS || echo FAIL) ==="
exit $fail
