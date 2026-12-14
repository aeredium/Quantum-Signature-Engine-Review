# The proof

This folder holds the proof that AEREDIUM's three-party ML-DSA-65 signing scheme cannot be forged when its key is made by the ceremony of the paper, without a dealer.

The proof was written by an artificial intelligence, Claude Fable 5.2, made by Anthropic, working under the direction of the AEREDIUM technical team. You need not take its word, or ours. Three independent proof checkers accept every theorem, and you can run them yourself.

## What is proven

The theorem is `Group101Proof.Engine.engine2_target_program`. It bounds the chance that an adversary who controls two of the three parties forges a signature, for each of the three parties as the honest one. The bound reduces a forgery to the unforgeability of single-signer ML-DSA-65 and to Module Learning With Errors. Appendix A of the paper states the model, the premises and the bound.

The check counts 2,187 theorems and 384 definitions. It permits the three standard axioms of Lean and no other.

## How to check it

You need Lean 4, installed with its installer, and Python 3. The folder pins the public release 4.36.0 of Lean, which carries the two independent checkers. Then run in this folder:

    bash scripts/check-all.sh
    bash scripts/check-negative.sh

The first builds the proof with the kernel of Lean, exports it, and has the checkers nanoda and con-ron check the export. Its last line is `PF-CHECK: PASS`, and the line before it gives the number of theorems. The second gives the checkers altered proofs and altered reports, and passes only if each is refused. Its last line is `PF-NEGATIVE: PASS`.

The first run downloads and builds the libraries the proof rests on, which takes time.

## What to read first

The proofs need not be read to be trusted: the checkers do that. What deserves reading is the statement, because a proof is worth what it proves.

1. `docs/statement.md` explains every definition of the statement, what each step assumes, and what the model leaves out.
2. `Group101Proof/Statement/` holds the statement itself: the ceremony, the signing protocol, the adversary, what a forgery is, and the bound.
3. `Group101Proof/Engine/` holds the model of ML-DSA-65 for which the theorem is proven.
4. `spec/ceremony.md` is the specification of the ceremony that the statement follows.

## What the folder holds

- `Group101Proof/`: the statement and the proofs, in Lean 4.
- `scripts/`: the scripts that run the three checkers and the tamper tests, and `scripts/results.txt`, the list of every result the checkers must accept.
- `tests/`: the altered proofs that the checkers must refuse.
- `docs/statement.md` and `spec/ceremony.md`: the two documents named above.
- `PROVENANCE.md`: every tool and library the proof takes from outside, with its source, its exact release and its licence.

## Two notes for the reader

The folder holds two models of the scheme. The first has the commitment hash without a separating byte, and it is kept to show why the byte is needed. The second has the byte, and it is the layout of the signing engine. The theorem named above is for the second.

Comments in the source files refer to files named `Plan`. Those are working plans. They are not part of this publication, and no result rests on them.

## Terms

This folder is published for review under the notice at the top of this repository. You may download it, build it and run its checks. No other right is granted.
