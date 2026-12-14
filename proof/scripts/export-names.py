#!/usr/bin/env python3
# What the independent checkers are given must be what
# was listed. Reads an export file and prints one line for each declaration in it:
# the kind, then the full name. Used by check-all.sh and check-negative.sh to see
# that a listed name is in the export, and which axioms the export declares.
import json
import sys
import unicodedata

def named(names, record):
    # The index by which a declaration refers to its name must be there, an
    # integer, not a boolean, and an index the export has already given.
    i = record.get("name") if isinstance(record, dict) else None
    if isinstance(i, bool) or not isinstance(i, int) or i not in names:
        sys.exit("a declaration of the export refers to its name by an index that is not an integer or that the export has not given")
    return names[i]

def main():
    names = {0: ""}
    with open(sys.argv[1], encoding="utf-8") as f:
        for line in f:
            o = json.loads(line)
            if "in" in o:
                # The record's own index must be an integer, not a boolean, and
                # must not name an index the export has already given.
                own = o["in"]
                if isinstance(own, bool) or not isinstance(own, int) or own in names:
                    sys.exit("a name of the export has an index of its own that is not an integer or is given twice")
                if "str" in o:
                    pre, part = o["str"]["pre"], o["str"]["str"]
                    # The guard: no part of a name may forge a separator (a dot),
                    # a line (a control, a format mark, a separator or a space:
                    # Unicode categories C and Z) or a numeric part (a number
                    # sign, or digits alone).
                    if part == "" or part.isdigit() or any(
                        c in ".#" or unicodedata.category(c)[0] in "CZ" for c in part
                    ):
                        sys.exit(
                            "a name of the export has a part that is empty, all digits, or holds "
                            "a dot, a number sign, a space, a control or a format character"
                        )
                else:
                    pre, i = o["num"]["pre"], o["num"]["i"]
                    # A numeric part is written from its value: the value must
                    # be an integer, not a boolean, and zero or more.
                    if isinstance(i, bool) or not isinstance(i, int) or i < 0:
                        sys.exit("a name of the export has a numeric part that is not an integer of zero or more")
                    part = "#" + str(i)
                # The prefix must be a name the export has already given.
                if isinstance(pre, bool) or not isinstance(pre, int) or pre not in names:
                    sys.exit("a name of the export has a prefix index that the export has not given")
                head = names[pre]
                names[o["in"]] = part if head == "" else head + "." + part
                continue
            for kind in ("axiom", "thm", "def", "opaque", "quot"):
                if kind in o:
                    print(kind, named(names, o[kind]))
            if "inductive" in o:
                for t in o["inductive"]["types"]:
                    print("inductive", named(names, t))
                for c in o["inductive"]["ctors"]:
                    print("ctor", named(names, c))
                for r in o["inductive"]["recs"]:
                    print("rec", named(names, r))

main()
