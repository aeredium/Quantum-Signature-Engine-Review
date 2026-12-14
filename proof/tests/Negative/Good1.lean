import Lean
open Lean Elab Command
-- A checker is trusted only after it is seen to refuse.
-- The control: a true record, made by the same road as the false ones, with Lean's
-- own kernel switched off in the same way. Each independent checker must accept it.
-- Without it, a checker that fails on everything would pass for one that refuses.
set_option debug.skipKernelTC true
run_cmd liftCoreM do
  addDecl <| .thmDecl { name := `Negative.good1, levelParams := [], type := mkConst ``True, value := mkConst ``True.intro }
