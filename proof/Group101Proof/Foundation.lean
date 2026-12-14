/-
The foundation this repository builds on: the unforgeability of ML-DSA-65,
as the library VCVio proves it. Nothing is proven in this file. It names the
result so that the checkers of `scripts/check-all.sh` export and check it
together with everything it depends on.
-/
import LatticeCrypto.MLDSA.SecurityCMA

namespace Group101Proof

/-- The single-signer result the later proofs reduce to: the theorem of the
library, under the name this repository uses for it. -/
abbrev mldsa65Unforgeable := @MLDSA.euf_cma_mldsa65

end Group101Proof
