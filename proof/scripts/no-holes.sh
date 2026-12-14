#!/usr/bin/env bash
# No hole and no new assumption anywhere in the proof.
# Two readings, and both must be clean.
#   1. Lean's own answer (scripts/Holes.lean): no constant of the proof is an
#      axiom, and no constant of the proof rests on an axiom other than the three.
#      This reading needs the proof built; it builds it.
#   2. The text of the sources, read whole, comments included: none of the words
#      that make a hole, a new assumption, or a record that goes round the kernel.
#      A word in a comment is a finding too: nothing is stripped before the search.
# Writes reports/no-holes.txt; last line is "PF-HOLES: PASS" or "PF-HOLES: FAIL".
set -euo pipefail
unset CDPATH
cd "$(dirname "$0")/.." || { echo "PF-HOLES: FAIL"; exit 1; }
mkdir -p reports
out=reports/no-holes.txt
: > "$out"
found=0

words='sorry|sorryAx|admit|axiom|unsafe|implemented_by|extern|native_decide|ofReduceBool|skipKernelTC|addDecl|addAndCompile|run_cmd|run_elab|run_meta|elab|elab_rules|macro|macro_rules|syntax|initialize|builtin_initialize|set_option'
files=0
while IFS= read -r f; do
  files=$((files + 1))
  if grep -nE "(^|[^A-Za-z0-9_])($words)([^A-Za-z0-9_]|\$)" "$f" > "$out.tmp"; then
    while IFS= read -r l; do echo "hole $f $l" >> "$out"; done < "$out.tmp"
    found=1
  fi
  if grep -nE '^[[:space:]]*(public[[:space:]]+)?import[[:space:]]+(Negative|Lean)([.[:space:]]|$)' "$f" > "$out.tmp"; then
    while IFS= read -r l; do echo "import $f $l" >> "$out"; done < "$out.tmp"
    found=1
  fi
  rm -f "$out.tmp"
done < <(find Group101Proof Group101Proof.lean -name '*.lean' | LC_ALL=C sort)
echo "files scanned: $files" >> "$out"
if [ "$files" -eq 0 ]; then echo "no source file was found" >> "$out"; found=1; fi

if lake build > reports/no-holes.build.txt 2>&1 && lake env lean scripts/Holes.lean > reports/no-holes.lean.txt 2>&1; then
  grep '^PF-LEAN-HOLE' reports/no-holes.lean.txt >> "$out" || true
  summary="$(grep -c '^PF-LEAN-HOLES constants=[1-9][0-9]* axioms=[0-9]* findings=0$' reports/no-holes.lean.txt || true)"
  if [ "$summary" != 1 ]; then echo "Lean's reading is not clean" >> "$out"; found=1; fi
else
  echo "Lean's reading did not run" >> "$out"
  found=1
fi

if [ "$found" -eq 0 ]; then echo "PF-HOLES: PASS" >> "$out"; else echo "PF-HOLES: FAIL" >> "$out"; fi
tail -n 1 "$out"
[ "$found" -eq 0 ]
