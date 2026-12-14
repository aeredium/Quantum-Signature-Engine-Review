#!/usr/bin/env bash
# Three checkers of separate make must agree.
#   1. Lean's own kernel, by the build.
#   2. nanoda, an independent kernel written in Rust, on the exported proof.
#   3. con-ron in its verified mode, a third kernel, on the same export.
# Only the three standard axioms are permitted. Takes no argument.
# A listed name is counted by the kind the export gives it: a theorem is a proven
# result, a definition is not, and a listed axiom or opaque constant fails the run.
# Writes everything under reports/; last line is "PF-CHECK: PASS" or "PF-CHECK: FAIL",
# and on a pass the line before it is "counted: N theorems, M definitions".
set -euo pipefail
unset CDPATH
cd "$(dirname "$0")/.." || { echo "PF-CHECK: FAIL"; exit 1; }
mkdir -p reports
log=reports/check-all.txt
: > "$log"
fail() { echo "step $1 FAIL${2:+ ($2)}" >> "$log"; echo "PF-CHECK: FAIL" >> "$log"; tail -n 1 "$log"; exit 1; }
pass() { echo "step $1 PASS $2" >> "$log"; }

# The tools. A tool that is absent is a failure, never a pass.
bin="$(lean --print-prefix)/bin" || fail tools "lean is not on the path"
for tool in "$bin/leanexport" "$bin/nanoda_bin" "$bin/con-ron"; do
  [ -x "$tool" ] || fail tools "$tool is not there"
done
command -v python3 > /dev/null || fail tools "python3 is not there"
here="$(pwd)"
case "$here" in *[\"\\]*) fail tools "the folder's path holds a quote or a backslash" ;; esac

bash scripts/no-holes.sh > /dev/null 2>&1 || fail holes
pass holes "$(tail -n 1 reports/no-holes.txt)"

lake build > reports/build.txt 2>&1 || fail build
pass build "$(grep -c '' reports/build.txt) lines"

# The list of what the checkers must accept. Every line that is not a comment and not empty must be a
# module and a name, each a plain Lean name: a line of any other shape fails the
# run, so that no result drops out of the list unseen.
plain="^[A-Za-z_][A-Za-z0-9_.']*\$"
mods=()
names=()
while IFS= read -r line || [ -n "$line" ]; do
  case "$line" in '' | '#'*) continue ;; esac
  read -r m n rest <<< "$line" || true
  if [ -z "${m:-}" ] || [ -z "${n:-}" ] || [ -n "${rest:-}" ]; then fail results "not a module and a name: $line"; fi
  [[ "$m" =~ $plain ]] || fail results "not a plain name: $m"
  [[ "$n" =~ $plain ]] || fail results "not a plain name: $n"
  for seen in "${names[@]:-}"; do [ "$seen" != "$n" ] || fail results "listed twice: $n"; done
  mods+=("$m")
  names+=("$n")
done < scripts/results.txt
[ "${#names[@]}" -gt 0 ] || fail results "the list is empty"
umods=()
while IFS= read -r um; do umods+=("$um"); done < <(printf '%s\n' "${mods[@]}" | LC_ALL=C sort -u)
pass results "${#names[@]} listed"

# The axioms each result rests on, printed by Lean itself. Lean may break a long
# answer over several lines, so the lines of one answer are joined first. Each
# listed name must have exactly one answer, and every axiom in it must be one of
# the three.
ax=reports/Axioms.lean
{ for m in "${umods[@]}"; do echo "import $m"; done; for n in "${names[@]}"; do echo "#print axioms $n"; done; } > "$ax"
lake env lean "$ax" > reports/axioms.txt 2>&1 || fail axioms "Lean did not answer"
awk '/^\x27/ { if (buf != "") print buf; buf = $0; next } { buf = buf " " $0 } END { if (buf != "") print buf }' reports/axioms.txt > reports/axioms.joined.txt
for n in "${names[@]}"; do
  answers="$(grep -c -F -e "'$n' depends on axioms: [" -e "'$n' does not depend on any axioms" reports/axioms.joined.txt || true)"
  [ "$answers" = 1 ] || fail axioms "$answers answers for $n"
  answer="$(grep -F -e "'$n' depends on axioms: [" -e "'$n' does not depend on any axioms" reports/axioms.joined.txt)"
  case "$answer" in
    *"does not depend on any axioms") continue ;;
    *"]") ;;
    *) fail axioms "the answer for $n does not end" ;;
  esac
  list="${answer#*depends on axioms: [}"
  list="${list%]}"
  while IFS= read -r a; do
    case "$a" in propext | Classical.choice | Quot.sound) ;; *) fail axioms "$n rests on $a" ;; esac
  done < <(printf '%s\n' "$list" | tr ',' '\n' | tr -d ' ')
done
[ "$(grep -c '' reports/axioms.joined.txt)" = "${#names[@]}" ] || fail axioms "Lean printed more than the answers"
pass axioms "${#names[@]} listed"

lake env "$bin/leanexport" "${umods[@]}" -- "${names[@]}" > reports/export.ndjson 2> reports/export.err || fail export
# What the two independent checkers are given: every listed name must be declared
# in it, and it must declare no axiom but the three.
# The kind of each listed name is read from the same export, which is what the
# two independent checkers check: a theorem is counted as a theorem, a definition
# or an inductive type (a structure is one) as a definition, never as a proven
# result. A listed name that is an axiom or an opaque constant proves nothing and
# fails the run, and so does a name the export declares more than once.
python3 scripts/export-names.py reports/export.ndjson > reports/export.names.txt || fail export "the export could not be read"
theorems=0
definitions=0
for n in "${names[@]}"; do
  if grep -q -x -F -e "axiom $n" -e "opaque $n" reports/export.names.txt; then fail export "$n is an axiom or an opaque constant"; fi
  grep -q -x -F -e "thm $n" -e "def $n" -e "opaque $n" -e "inductive $n" reports/export.names.txt || fail export "$n is not in the export"
  [ "$(grep -c -x -F -e "axiom $n" -e "thm $n" -e "def $n" -e "opaque $n" -e "quot $n" -e "inductive $n" -e "ctor $n" -e "rec $n" reports/export.names.txt || true)" = 1 ] || fail export "$n is declared more than once in the export"
  if grep -q -x -F "thm $n" reports/export.names.txt; then theorems=$((theorems + 1)); else definitions=$((definitions + 1)); fi
done
[ $((theorems + definitions)) = "${#names[@]}" ] || fail export "the counts of theorems and definitions do not add up to the list"
while IFS= read -r a; do
  case "$a" in "axiom propext" | "axiom Classical.choice" | "axiom Quot.sound") ;; *) fail export "the export declares $a" ;; esac
done < <(grep '^axiom ' reports/export.names.txt || true)
declared="$(grep -c '' reports/export.names.txt)"
pass export "$(grep -c '' reports/export.ndjson) lines, $declared declarations, of the ${#names[@]} listed $theorems theorems and $definitions definitions"

cat > reports/nanoda.json <<JSON
{
  "export_file_path": "$here/reports/export.ndjson",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
JSON
"$bin/nanoda_bin" reports/nanoda.json > reports/nanoda.txt 2>&1 || fail nanoda
grep -q "^Checked $declared declarations with no typechecker errors" reports/nanoda.txt || fail nanoda "it did not check the $declared declarations of the export"
pass nanoda "$(head -n 1 reports/nanoda.txt)"

# The reading of con-ron's report is scripts/conron-report.sh, a program of its
# own so that scripts/check-negative.sh can give it false reports: the report must
# be the report of a good run for the declarations of this export, in its exact
# words, and the reading says why when it is not.
"$bin/con-ron" --verified reports/export.ndjson > reports/conron.txt 2>&1 || fail conron
why="$(bash scripts/conron-report.sh reports/conron.txt reports/export.names.txt)" || fail conron "$why"
pass conron "$(tail -n 1 reports/conron.txt)"

echo "counted: $theorems theorems, $definitions definitions" >> "$log"
echo "PF-CHECK: PASS" >> "$log"
tail -n 2 "$log"
