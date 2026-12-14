# Provenance

Date: 14 December 2026.

This file names every tool and library this repository takes from outside: its source, its exact release or commit, its licence, and whether it is in the repository, built here, or only run. Nothing from outside is copied into the repository. The libraries are fetched by the build tool at the commits below, which are those of the file `lake-manifest.json`, and are built on the machine that runs the checks.

A licence is given as it was read in the licence file of the package or of the toolchain. Where no licence file was found, this file says "not found".

## The proof language and its tools

| Tool | Source | Release or commit | Licence | Status |
|---|---|---|---|---|
| Lean 4, with its kernel and the build tool Lake | `https://github.com/leanprover/lean4` | release `v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, pinned by the file `lean-toolchain` | Apache License 2.0 (the file `LICENSE` of the toolchain) | only run |
| The export tool `leanexport` (reports itself as lean4export, version 3.1.0, export format 3.1.0) | shipped in the folder `bin` of the Lean 4 toolchain `v4.36.0` | as shipped with the toolchain | not found as an entry of its own in the licence files of the toolchain; the toolchain's file `LICENSE` is the Apache License 2.0 | only run |
| The independent checker `nanoda_bin` (reports itself as nanoda_bin 0.4.17), written in Rust | shipped in the folder `bin` of the Lean 4 toolchain `v4.36.0` | as shipped with the toolchain | Apache License 2.0 (the file `LICENSES` of the toolchain names nanoda under it) | only run |
| The independent checker `con-ron`, used in its verified mode (it prints no version; its first line of usage is `usage: con-ron [--verified|--trusted] [--jobs=<n>] [--no-mark-persistent]`) | shipped in the folder `bin` of the Lean 4 toolchain `v4.36.0` | as shipped with the toolchain | Apache License 2.0 (the file `LICENSES` of the toolchain names con-ron under it) | only run |

The three checkers of `scripts/check-all.sh` are the kernel of Lean 4 through the build, `nanoda_bin` on the export, and `con-ron --verified` on the same export. The two independent checkers are the copies the pinned release of Lean distributes. The toolchain also ships a program `lean4lean`; this repository does not run it.

## The libraries

All are fetched at the commit given and built here. None is in the repository.

| Library | Source | Commit | Licence | Status |
|---|---|---|---|---|
| VCVio | `https://github.com/Verified-zkEVM/VCVio` | `a67dc14a18c8fb0327b8d23d7207652d5f318c29` | Apache License 2.0 | built here |
| Mathlib | `https://github.com/leanprover-community/mathlib4` | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (the pin of VCVio at the commit above, tag `v4.36.0`) | Apache License 2.0 | built here |
| QuantumFoundations | `https://github.com/lean-crypto-foundations/QuantumFoundations` | `5ecbeec205ce3e9e4a5b7cb900c181884856ba19` | two licence files, Apache License 2.0 and MIT | built here |
| PolyFun | `https://github.com/Verified-zkEVM/PolyFun` | `ecbda703308f84f08f5c3532abe8d136f025a652` | Apache License 2.0 | built here |
| cslib | `https://github.com/leanprover/cslib` | `22b39634cb3dc80d829683ad1f65c5680b722309` | Apache License 2.0 | built here |
| batteries | `https://github.com/leanprover-community/batteries` | `b4b25a3886a16daacaf6615c2eea7170a6e8f458` | Apache License 2.0 | built here |
| aesop | `https://github.com/leanprover-community/aesop` | `66ff77cf0c4c898799e4b94d14db55f7a02d0c5a` | Apache License 2.0 | built here |
| Qq | `https://github.com/leanprover-community/quote4` | `ff055a2fcc835935e0ae607339b455a5f5896b4b` | Apache License 2.0 | built here |
| proofwidgets | `https://github.com/leanprover-community/ProofWidgets4` | `2f0f3520daeac2d9310ff25b7a877a0e5cdaa203` | Apache License 2.0 | built here |
| importGraph | `https://github.com/leanprover-community/import-graph` | `8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0` | Apache License 2.0 | built here |
| LeanSearchClient | `https://github.com/leanprover-community/LeanSearchClient` | `4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9` | Apache License 2.0 | built here |
| plausible | `https://github.com/leanprover-community/plausible` | `054b228ce0ac61d767c6e71ba73a24728f191b72` | Apache License 2.0 | built here |
| Cli | `https://github.com/leanprover/lean4-cli` | `50810f72af7618bee62fe9800dc26e806c188703` | MIT | built here |

The licence of each library was read from the licence file at the root of the package as fetched. Only the first lines of each file were read, which name the licence; the files were not compared word for word with the standard texts.

## A tool that was not used

| Tool | Status |
|---|---|
| The symbolic protocol analyser Tamarin | not run; nothing of it is in the repository. |

## Sources that were read and not copied

- The specification of the ceremony of the signing engine. Its text is kept in `spec/ceremony.md`.
- "Efficient Threshold ML-DSA", 35th USENIX Security Symposium, 2026, in its full version, which is also report 2026/013 of the Cryptology ePrint Archive. It was read whole. The text is under its publishers' copyright and is not stored in this repository: it is cited by section, theorem, figure and game, and described in this repository's own words.
- The signing engine's code, for the parameters of three parties of three at ML-DSA-65 (9 slots, the two radii 510387 and 510504, the factor 6) and for the lengths of its hashes. Read and not copied.
- The public paper on the signing engine, for its description of the ceremony (Section 4) and of the signing protocol (Section 5).
