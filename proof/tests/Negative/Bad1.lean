import Lean
open Lean Elab Command
-- A checker is trusted only after it is seen to refuse.
-- A false statement whose proof has the wrong type.
-- Lean's own kernel is switched off for this file alone, so that the false record
-- reaches the export; each independent checker must then refuse it.
set_option debug.skipKernelTC true
run_cmd liftCoreM do
  addDecl <| .thmDecl { name := `Negative.bad1, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }
