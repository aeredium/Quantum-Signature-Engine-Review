#!/usr/bin/env bash
# The reading of con-ron's report, apart from the
# run that makes the report, so that scripts/check-negative.sh can give it false
# reports and see each refused. Used by scripts/check-all.sh for the true report.
# Takes the report, then the names of the export as scripts/export-names.py
# prints them. A report of a good run: no word, exit 0. Any other: one line that
# says why, exit 1.
#
# con-ron counts a declaration as Lean's kernel takes it in: an inductive type is
# one, with its constructors and its recursor inside it, and the quotient records
# are built in. So the number it must accept is the number of declarations of the
# export less its constructors, recursors and quotient records. It must accept
# exactly that many, and refuse or decline none. Its report must hold that one
# line of acceptance, no line that begins with a refusal, in any letter case, and
# beside them only the lines it prints on a good run: the count of the inductive
# blocks it modelled in-process, in the exact words of a good run and at most
# once. The words rejected and declined may stand nowhere in the report.
#
# The reading is made in the locale C, whatever the locale of the caller, so that
# every tool here reads bytes. In a locale of UTF-8 grep takes a line with a byte
# that is not valid UTF-8 for binary and does not print it, and a line of trouble
# that holds such a byte is then not counted. A report that holds a NUL byte is
# refused before any other reading, for the same cause: grep takes such a file
# for binary, and may then answer for its lines in other words than for the lines
# of a text. A report that holds any other byte that is not printable ASCII or
# the end of a line is refused next: the report of a good run holds none, and no
# guard below should have to answer for a byte it was not written for. Every grep
# takes "--" before its file, so that no name of a file is read as an option.
set -euo pipefail
export LC_ALL=C
refuse() { echo "$1"; exit 1; }
[ "$#" -eq 2 ] || refuse "the report and the names of the export were not both given"
report="$1"
[ -f "$report" ] || refuse "the report is not there"
[ -f "$2" ] || refuse "the names of the export are not there"
[ "$(LC_ALL=C tr -d -c '\000' < "$report" | wc -c)" -eq 0 ] || refuse "its report holds a NUL byte"
[ "$(tr -d '\012\040-\176' < "$report" | wc -c)" -eq 0 ] || refuse "its report holds a byte that is not plain text"
declared="$(grep -c '' -- "$2" || true)"
inside="$(grep -c -E '^(ctor|rec|quot) ' -- "$2" || true)"
expected=$((declared - inside))
[ "$expected" -gt 0 ] || refuse "nothing is expected of it"
if grep -q -i -E '^con-ron: (rejected|declined)' -- "$report"; then refuse "it refused or declined a declaration"; fi
if grep -q -i -E 'rejected|declined' -- "$report"; then refuse "its report holds a word of refusal"; fi
[ "$(grep -c -E '^con-ron: accepted [0-9]+ declarations \(--verified\)' -- "$report" || true)" = 1 ] || refuse "it did not say once what it accepted"
[ "$(grep -c -x -F "con-ron: accepted $expected declarations (--verified)" -- "$report" || true)" = 1 ] || refuse "it did not accept the $expected declarations expected of it"
blocks='^con-ron: [0-9]+ inductive blocks modelled in-process: Lean\.Syntax \(([0-9]+) generated records, checked by the fold as declarations and not counted as records of the file\)$'
other="$(grep -v -x -F "con-ron: accepted $expected declarations (--verified)" -- "$report" | grep -c -v -E "$blocks" || true)"
[ "$other" = 0 ] || refuse "its report holds $other lines that a good run does not print"
[ "$(grep -c -E "$blocks" -- "$report" || true)" -le 1 ] || refuse "it said more than once which blocks it modelled"
exit 0
