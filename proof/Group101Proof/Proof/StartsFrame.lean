import Group101Proof.Proof.RunProj

/-!
# After the guess the reduction does not read its count of start queries

`Proof/Plan.md`, sections 10.3 (F18) and 11.4. The last game counts every start query; the
reduction does not count a start query on the guessed handle after the guess. The reduction
compares its count with the guessed number in one place, to find the start query that is
guessed. `redImpl_starts_frame`: once the count is above the guessed number, an answer of the
reduction and the state it leaves, the count aside, are the same from the state with any
count above that number put in its place (`dropStarts`). So the two counts need not agree
after the guess.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

section Handler

variable {m : Type → Type} [Monad m] [LawfulMonad m]
  (lf : (α : Type) → SchemeComp S α → m α)
  (fwd : (q : SignQuery S) → m (SignQuery.Out S q))
  (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (rho : B32) (th : Option S.Rk)

/-- The reduction's state with its count of start queries put at a fixed value above the
guessed number. -/
def dropStarts (s : RedState S) : RedState S := { s with starts := i + 1 }

/-- **A ceremony query does not read the count once it is above the guessed number.** -/
theorem redCer_starts_frame (q : CerQuery S) (s : RedState S) (hs : i < s.starts) :
    (fun w : CerQuery.Out S q × RedState S => (w.1, dropStarts S i w.2)) <$>
        redCer S lf h lpk lsk i rho th q s =
      (fun w : CerQuery.Out S q × RedState S => (w.1, dropStarts S i w.2)) <$>
        redCer S lf h lpk lsk i rho th q (dropStarts S i s) := by
  have hne : ¬ (s.starts = i ∧ cerIsIdle S (s.hon.cer q.handle) = true) := fun hh => by omega
  have hne' : ¬ ((dropStarts S i s).starts = i ∧
      cerIsIdle S ((dropStarts S i s).hon.cer q.handle) = true) := fun hh => by
    have : i + 1 = i := hh.1
    omega
  rcases q with ⟨n, cid, group, lpks⟩ | ⟨n, c'⟩ | ⟨n, r⟩ | ⟨n, d⟩ | ⟨n, t, sg⟩
  · simp only [redCer]
    by_cases hsp : s.special n = true
    · have hsp' : (dropStarts S i s).special n = true := hsp
      rw [ite_eq_left hsp, ite_eq_left hsp']
      simp only [refuseCer, map_pure]
      rfl
    · have hsp' : ¬ (dropStarts S i s).special n = true := hsp
      have hne2 : ¬ (s.starts = i ∧ cerIsIdle S (s.hon.cer n) = true) := hne
      have hne3 : ¬ ((dropStarts S i s).starts = i ∧
          cerIsIdle S ((dropStarts S i s).hon.cer n) = true) := hne'
      rw [ite_eq_right hsp, ite_eq_right hsp', ite_eq_right hne2, ite_eq_right hne3]
      simp only [honCer, map_bind, map_pure, bind_assoc, pure_bind]
      rfl
  all_goals
    simp only [redCer]
    by_cases hsp : s.special n = true
    · have hsp' : (dropStarts S i s).special n = true := hsp
      rw [ite_eq_left hsp, ite_eq_left hsp']
      rw [show (dropStarts S i s).ph = s.ph from rfl]
      cases th <;> cases s.ph <;> first
        | rfl
        | (simp only [refuseCer, map_pure]; rfl)
        | (simp only [map_bind, map_pure]; rfl)
        | (simp only [map_bind]
           refine bind_congr fun a => ?_
           cases a <;> first
             | rfl
             | (simp only [map_bind, map_pure, ↓reduceIte, Bool.false_eq_true]; rfl))
    · have hsp' : ¬ (dropStarts S i s).special n = true := hsp
      rw [ite_eq_right hsp, ite_eq_right hsp']
      simp only [honCer, map_bind, map_pure]
      rfl

/-- **No answer of the reduction reads its count of start queries once the count is above
the guessed number**: the answer and the state afterwards, the count aside, are the same
from the state with the count replaced. -/
theorem redImpl_starts_frame (t : (World S + honestSpec S).Domain) (s : RedState S)
    (hs : i < s.starts) :
    (fun w : (World S + honestSpec S).Range t × RedState S => (w.1, dropStarts S i w.2)) <$>
        (redImpl S lf fwd h lpk lsk i rho th t).run s =
      (fun w : (World S + honestSpec S).Range t × RedState S => (w.1, dropStarts S i w.2)) <$>
        (redImpl S lf fwd h lpk lsk i rho th t).run (dropStarts S i s) := by
  rcases t with w | q | ⟨n, q⟩
  · change (fun w => _) <$> (worldSim S lf w >>= fun u => pure (u, s)) =
      (fun w => _) <$> (worldSim S lf w >>= fun u => pure (u, dropStarts S i s))
    simp only [map_bind, map_pure]
    rfl
  · exact redCer_starts_frame S lf h lpk lsk i rho th q s hs
  · change (fun w => _) <$>
        (if (decide (s.chosen = some n) && s.ph.isDone) = true then _ else _) =
      (fun w => _) <$>
        (if (decide (s.chosen = some n) && s.ph.isDone) = true then _ else _)
    split <;>
      · simp only [map_bind, map_pure]
        rfl

end Handler

end Group101Proof
