#!/usr/bin/env bash
# Each independent checker must refuse a false record.
# Four false records and one true record, the control, under tests/Negative; each
# is exported and given to both checkers. The test passes only if
#   - each checker accepts the control, with its own words of success, and
#   - each checker refuses each false record, ends with an error, and says in its
#     own words what it refused.
# A checker that is absent, or that fails on the control, fails the test: a failure
# of a checker is never counted as a refusal by itself.
# con-ron names the declaration it refuses, and the name is required. nanoda does
# not name it: it stops at a failed check of its type checker, or names the axiom
# it does not permit; one of the two is required, and the control shows that it
# does not stop so on a true record made by the same road.
# The guards of the scripts themselves are tried by the same rule. Eight false
# inputs are made from the control: five false reports of con-ron for the reading
# of its report (scripts/conron-report.sh, which check-all.sh uses), and three false
# exports for the reading of the export (scripts/export-names.py). Each reading
# must accept the control and refuse each false input in the exact words of the
# guard it is made for; a refusal in other words is a failure.
# Takes no argument. Writes under reports/negative/.
# Last line is "PF-NEGATIVE: PASS" or "PF-NEGATIVE: FAIL".
set -euo pipefail
unset CDPATH
cd "$(dirname "$0")/.." || { echo "PF-NEGATIVE: FAIL"; exit 1; }
d=reports/negative
mkdir -p "$d"
log=$d/check-negative.txt
: > "$log"
ok=1
no() { echo "$1 FAIL" >> "$log"; ok=0; }
yes() { echo "$1 PASS" >> "$log"; }
# The verdict is not the absence of a recorded failure: each of the nineteen
# results, the three acceptances of the control, the eight refusals by the
# checkers and the eight refusals by the guards of the scripts, must be on record
# by its exact line, once, and the record must hold no other line.
expected_lines() {
  echo "good1 nanoda accepted the control PASS"
  echo "good1 conron accepted the control PASS"
  for n in 1 2 3 4; do
    named="Negative.bad$n"
    [ "$n" -ne 4 ] || named="Negative.extra"
    echo "bad$n nanoda refused PASS"
    echo "bad$n conron refused, naming $named PASS"
  done
  echo "good1 report accepted the control PASS"
  echo "badA report refused: the word declined in the middle of a line PASS"
  echo "badB report refused: the line of the blocks given twice PASS"
  echo "badC report refused: a block other than Lean.Syntax PASS"
  echo "badD export refused: a boolean for the index of a name PASS"
  echo "badE export refused: the index of a name given twice PASS"
  echo "badF export refused: a boolean for the index by which a declaration refers to its name PASS"
  echo "badG report refused: a NUL byte and a line of trouble after it PASS"
  echo "badH report refused: a line of trouble with a byte that is not plain text inside it PASS"
}
finish() {
  : > "$log.missing"
  while IFS= read -r want; do
    if [ "$(grep -c -x -F -e "$want" "$log" || true)" != 1 ]; then
      echo "not on record once: $want" >> "$log.missing"
      ok=0
    fi
  done < <(expected_lines)
  if [ "$(grep -c '' "$log" || true)" != 19 ]; then
    echo "the record does not hold exactly nineteen lines" >> "$log.missing"
    ok=0
  fi
  cat "$log.missing" >> "$log"
  rm -f "$log.missing"
  if [ "$ok" -eq 1 ]; then echo "PF-NEGATIVE: PASS" >> "$log"; else echo "PF-NEGATIVE: FAIL" >> "$log"; fi
  tail -n 1 "$log"
  [ "$ok" -eq 1 ]
  exit
}

bin="$(lean --print-prefix)/bin" || { no "lean is not on the path"; finish; }
for tool in "$bin/leanexport" "$bin/nanoda_bin" "$bin/con-ron"; do
  [ -x "$tool" ] || { no "$tool is not there"; finish; }
done
command -v python3 > /dev/null || { no "python3 is not there"; finish; }
here="$(pwd)"
case "$here" in *[\"\\]*) no "the folder's path holds a quote or a backslash"; finish ;; esac

lake build Negative > "$d/build.txt" 2>&1 || { no build; finish; }

conf() { cat > "$2" <<JSON
{ "export_file_path": "$here/$1", "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "print_success_message": true }
JSON
}

# export <file's module> <name>: the export of one record, and the proof that
# the record is in it.
export_one() {
  lake env "$bin/leanexport" "$1" -- "$2" > "$d/$3.ndjson" 2> "$d/$3.export.err" || { no "$3 export"; return 1; }
  python3 scripts/export-names.py "$d/$3.ndjson" > "$d/$3.names.txt" || { no "$3 export could not be read"; return 1; }
  grep -q -x -F -e "thm $2" -e "def $2" "$d/$3.names.txt" || { no "$3 is not in its export"; return 1; }
  conf "$d/$3.ndjson" "$d/$3.json" || { no "$3 settings of nanoda could not be written"; return 1; }
  [ -s "$d/$3.json" ] || { no "$3 settings of nanoda are empty"; return 1; }
}

# The control.
if export_one Negative.Good1 Negative.good1 good1; then
  if "$bin/nanoda_bin" "$d/good1.json" > "$d/good1.nanoda.txt" 2>&1 && grep -q '^Checked [1-9][0-9]* declarations with no typechecker errors' "$d/good1.nanoda.txt"; then
    yes "good1 nanoda accepted the control"
  else no "good1 nanoda did not accept the control"; fi
  if "$bin/con-ron" --verified "$d/good1.ndjson" > "$d/good1.conron.txt" 2>&1 && grep -q '^con-ron: accepted [1-9][0-9]* declarations (--verified)' "$d/good1.conron.txt"; then
    yes "good1 conron accepted the control"
  else no "good1 conron did not accept the control"; fi
fi

# The false records. The fourth is refused for its axiom, which is the
# declaration both checkers name.
for n in 1 2 3 4; do
  export_one "Negative.Bad$n" "Negative.bad$n" "bad$n" || continue
  named="Negative.bad$n"
  [ "$n" -ne 4 ] || named="Negative.extra"

  if "$bin/nanoda_bin" "$d/bad$n.json" > "$d/bad$n.nanoda.txt" 2>&1; then
    no "bad$n nanoda ACCEPTED"
  elif grep -q 'with no typechecker errors' "$d/bad$n.nanoda.txt"; then
    no "bad$n nanoda ended with an error and words of success"
  elif grep -q -F "unpermitted axiom \"$named\"" "$d/bad$n.nanoda.txt" || grep -q -E "panicked at src/tc\.rs" "$d/bad$n.nanoda.txt"; then
    yes "bad$n nanoda refused"
  else
    no "bad$n nanoda failed without the words of a refusal"
  fi

  if "$bin/con-ron" --verified "$d/bad$n.ndjson" > "$d/bad$n.conron.txt" 2>&1; then
    no "bad$n conron ACCEPTED"
  elif grep -q 'accepted [0-9]* declarations' "$d/bad$n.conron.txt"; then
    no "bad$n conron ended with an error and words of success"
  elif grep -E '^con-ron: (rejected|declined): ' "$d/bad$n.conron.txt" | grep -q -F " $named,"; then
    yes "bad$n conron refused, naming $named"
  else
    no "bad$n conron failed without naming $named"
  fi
done

# The guards of the scripts. Each false input is the control with one change, so
# that the one change is what is refused; they are tried only when con-ron's
# acceptance of the control is on record, since its report is the control here.
# report_refused <record> <the guard's exact words> <what goes on record>
report_refused() {
  if said="$(bash scripts/conron-report.sh "$d/$1.conron.txt" "$d/good1.names.txt" 2> "$d/$1.report.err")"; then
    no "$1 report ACCEPTED"
  elif [ "$said" = "$2" ]; then
    yes "$1 report refused: $3"
  else
    no "$1 report failed without the words of its guard"
  fi
}
# export_refused <record> <the guard's exact words> <what goes on record>
export_refused() {
  if cmp -s "$d/$1.ndjson" "$d/good1.ndjson"; then
    no "$1 export is the control unchanged"
  elif python3 scripts/export-names.py "$d/$1.ndjson" > "$d/$1.names.txt" 2> "$d/$1.names.err"; then
    no "$1 export ACCEPTED"
  elif [ "$(cat "$d/$1.names.err")" = "$2" ]; then
    yes "$1 export refused: $3"
  else
    no "$1 export failed without the words of its guard"
  fi
}
if [ "$(grep -c -x -F "good1 conron accepted the control PASS" "$log" || true)" = 1 ]; then
  if said="$(bash scripts/conron-report.sh "$d/good1.conron.txt" "$d/good1.names.txt" 2> "$d/good1.report.err")" && [ -z "$said" ]; then
    yes "good1 report accepted the control"
  else no "good1 report did not accept the control"; fi

  block() { echo "con-ron: 1 inductive blocks modelled in-process: $1 (30 generated records, checked by the fold as declarations and not counted as records of the file)"; }
  # The word declined in the middle of a line, not at its beginning.
  { cat "$d/good1.conron.txt"; echo "con-ron: note: 1 declaration declined by the fold"; } > "$d/badA.conron.txt"
  report_refused badA "its report holds a word of refusal" "the word declined in the middle of a line"
  # The line of the blocks, in the exact words of a good run, twice.
  { block Lean.Syntax; block Lean.Syntax; cat "$d/good1.conron.txt"; } > "$d/badB.conron.txt"
  report_refused badB "it said more than once which blocks it modelled" "the line of the blocks given twice"
  # The line of the blocks once, naming a block other than Lean.Syntax.
  { block Lean.Parser; cat "$d/good1.conron.txt"; } > "$d/badC.conron.txt"
  report_refused badC "its report holds 1 lines that a good run does not print" "a block other than Lean.Syntax"

  # The first name of the export, given the index true in place of 1.
  awk '!done && /^\{"in":1,/ { sub(/"in":1,/, "\"in\":true,"); done = 1 } { print }' "$d/good1.ndjson" > "$d/badD.ndjson"
  export_refused badD "a name of the export has an index of its own that is not an integer or is given twice" "a boolean for the index of a name"
  # The first name of the export, given a second time under the same index.
  awk '{ print } !done && /^\{"in":1,/ { print; done = 1 }' "$d/good1.ndjson" > "$d/badE.ndjson"
  export_refused badE "a name of the export has an index of its own that is not an integer or is given twice" "the index of a name given twice"
  # The first theorem of the export, referring to its name by the index true.
  awk '!done && /^\{"thm":/ { if (sub(/"name":[0-9]+/, "\"name\":true")) done = 1 } { print }' "$d/good1.ndjson" > "$d/badF.ndjson"
  export_refused badF "a declaration of the export refers to its name by an index that is not an integer or that the export has not given" "a boolean for the index by which a declaration refers to its name"

  # A NUL byte, and after it a line that a good run does not print.
  { cat "$d/good1.conron.txt"; printf '\000\n'; echo "con-ron: 1 declaration was not checked"; } > "$d/badG.conron.txt"
  report_refused badG "its report holds a NUL byte" "a NUL byte and a line of trouble after it"
  # A line that a good run does not print, with the byte 0xFF inside it. That
  # byte is not valid UTF-8: in a locale of UTF-8 the reading as it stood before
  # the locale C was set did not count this line, and accepted the report.
  { cat "$d/good1.conron.txt"; printf 'con-ron: 1 declaration was not checked \377\n'; } > "$d/badH.conron.txt"
  report_refused badH "its report holds a byte that is not plain text" "a line of trouble with a byte that is not plain text inside it"
fi
finish
