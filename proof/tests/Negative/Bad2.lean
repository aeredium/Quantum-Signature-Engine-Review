import Lean
open Lean Elab Command
-- A checker is trusted only after it is seen to refuse.
-- An equality of two different numbers, proven by reflexivity.
-- Lean's own kernel is switched off for this file alone, so that the false record
-- reaches the export; each independent checker must then refuse it.
set_option debug.skipKernelTC true
run_cmd liftCoreM do
  addDecl <| .thmDecl { name := `Negative.bad2, levelParams := [], type := mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Nat) (mkNatLit 1) (mkNatLit 2), value := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 1) }
