import Group101Proof.Proof.ProjBind

/-!
# The reduction reads the matrix seed at two answers only

`Proof/Plan.md`, sections 11.5 (goal 2) and 12. The ideal game draws the matrix seed first
and hands it to the reduction; the last game draws it at the round 2 query of the guessed
ceremony. The reduction reads the seed in two answers: the round 2 answer of the guessed
ceremony with round 1 sent there (it writes the seed into its table), and the round 5 answer
of the guessed ceremony with round 4 sent there (the public key it returns). `readsRho` marks
those two. `redImpl_rho_frame`: every other answer is the same program for any two seeds.
`red_runUntil_rho`: so a run that stops wherever `readsRho` says so is the same program for
any two seeds, and the draw of the seed may be moved to the stop.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **The answers of the reduction that read the matrix seed**: the round 2 query of the
guessed ceremony when round 1 is sent there, and its round 5 query when round 4 is sent. -/
def readsRho : (World S + honestSpec S).Domain → RedState S → Bool
  | .inr (.inl (.round2 n _)), s =>
    s.special n && (match s.ph with
      | .sent1 .. => true
      | _ => false)
  | .inr (.inl (.round5 n _ _)), s =>
    s.special n && (match s.ph with
      | .sent4 .. => true
      | _ => false)
  | _, _ => false

section Handler

variable {m : Type → Type} [Monad m] [LawfulMonad m]
  (lf : (α : Type) → SchemeComp S α → m α)
  (fwd : (q : SignQuery S) → m (SignQuery.Out S q))
  (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (th : Option S.Rk)

omit [LawfulMonad m] in
/-- **A ceremony query that does not read the matrix seed is answered alike for any two
seeds.** -/
theorem redCer_rho_frame (rho rho' : B32) (q : CerQuery S) (s : RedState S)
    (hq : readsRho S (.inr (.inl q)) s = false) :
    redCer S lf h lpk lsk i rho th q s = redCer S lf h lpk lsk i rho' th q s := by
  rcases q with ⟨n, cid, group, lpks⟩ | ⟨n, c'⟩ | ⟨n, r⟩ | ⟨n, d⟩ | ⟨n, t, sg⟩
  · rfl
  · simp only [redCer]
    by_cases hsp : s.special n = true
    · rw [ite_eq_left hsp, ite_eq_left hsp]
      rcases hph : s.ph with _ | ⟨lpks, ctx, cOwn⟩ | _ | _ | _ | _ | _
      case sent1 =>
        simp [readsRho, hsp, hph] at hq
      all_goals rfl
    · rw [ite_eq_right hsp, ite_eq_right hsp]
  · rfl
  · rfl
  · simp only [redCer]
    by_cases hsp : s.special n = true
    · rw [ite_eq_left hsp, ite_eq_left hsp]
      rcases hph : s.ph with _ | _ | _ | _ | ⟨lpks, tr, tOwn, sOwn⟩ | _ | _
      case sent4 =>
        simp [readsRho, hsp, hph] at hq
      all_goals rfl
    · rw [ite_eq_right hsp, ite_eq_right hsp]

omit [LawfulMonad m] in
/-- **An answer of the reduction that does not read the matrix seed is the same for any two
seeds.** -/
theorem redImpl_rho_frame (rho rho' : B32) (t : (World S + honestSpec S).Domain)
    (s : RedState S) (ht : readsRho S t s = false) :
    (redImpl S lf fwd h lpk lsk i rho th t).run s =
      (redImpl S lf fwd h lpk lsk i rho' th t).run s := by
  rcases t with w | q | ⟨n, q⟩
  · rfl
  · exact redCer_rho_frame S lf h lpk lsk i th rho rho' q s ht
  · rfl

omit [LawfulMonad m] in
/-- **The reduction's run does not read the matrix seed before a stop at every answer that
reads it.** For a rule for stopping that says stop wherever `readsRho` does, the run of the
reduction that stops is the same program for any two seeds. -/
theorem red_runUntil_rho (rho rho' : B32)
    (stop : (World S + honestSpec S).Domain → RedState S → Bool)
    (hstop : ∀ t s, readsRho S t s = true → stop t s = true) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : RedState S) :
    runUntil (redImpl S lf fwd h lpk lsk i rho th) stop oa s =
      runUntil (redImpl S lf fwd h lpk lsk i rho' th) stop oa s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind t k ih =>
    rw [runUntil_query_bind, runUntil_query_bind]
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, ite_eq_left hst]
    · rw [ite_eq_right hst, ite_eq_right hst]
      have hr : readsRho S t s = false := by
        rcases hrr : readsRho S t s with _ | _
        · rfl
        · exact absurd (hstop t s hrr) hst
      rw [redImpl_rho_frame S lf fwd h lpk lsk i th rho rho' t s hr]
      exact bind_congr fun w => ih w.1 w.2

end Handler

end Group101Proof
