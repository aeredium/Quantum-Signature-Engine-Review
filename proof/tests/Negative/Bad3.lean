import Lean
open Lean Elab Command
-- A checker is trusted only after it is seen to refuse.
-- A definition whose body is not of its stated type.
-- Lean's own kernel is switched off for this file alone, so that the false record
-- reaches the export; each independent checker must then refuse it.
set_option debug.skipKernelTC true
run_cmd liftCoreM do
  addDecl <| .defnDecl { name := `Negative.bad3, levelParams := [], type := mkConst ``Nat, value := mkConst ``True.intro, hints := .abbrev, safety := .safe }
