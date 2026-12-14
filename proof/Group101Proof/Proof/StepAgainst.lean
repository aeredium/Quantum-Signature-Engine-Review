import Group101Proof.Proof.RedSteps

/-!
# One answer of the reduction against one step of the game with the list

`Proof/Plan.md`, sections 10.4 (part b) and 11. Away from the guessed ceremony, an answer of
the reduction, read on the joined table, and a step of the game with the list from that
table return the same answer, leave the same table, and move the honest party's state in the
same way. The relation of the two states that each statement needs is its hypothesis: the
part of the honest party's state that the query reads is the same on both sides.

* `logImpl_step_hon`: a step of the game with the list, with what was added forgotten, is the
  honest party's step run with the table.
* `OtherStep`: the queries the reduction answers as the honest party does.
* `red_log_step_other`: for such a query and equal honest states, the two steps agree on the
  answer, the honest party's state and the table.
* `red_log_cer_other`, `red_log_sign_other`: the same for states that agree only on what the
  query reads (the ceremony of its handle; for a signing query also the sessions under that
  handle), which is the case once the guessed ceremony is held apart.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- **A step of the game with the list, run with the table, is the honest party's step run
with the table**, once the list and the counts are forgotten. -/
theorem logImpl_step_hon (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (t : (World S + honestSpec S).Domain) (ls : LogState S) (c : WCache S) :
    (fun y : ((World S + honestSpec S).Range t × LogState S) × WCache S =>
        ((y.1.1, y.1.2.hon), y.2)) <$> worldRun S ((logImpl S h lpk lsk t).run ls) c =
      worldRun S ((realImpl S h lpk lsk t).run ls.hon) c := by
  rw [← logImpl_step_forget S h lpk lsk t ls, worldRun_map]

/-- A signing step reads the ceremony and the sessions under its handle, and nothing else:
two states that agree there give the same answer and the same sessions afterwards. -/
theorem signStep_congr (h : Party) (n : ℕ) (q : SignQuery S) (st st' : HonestState S)
    (hc : st.cer n = st'.cer n) (hs : st.sign n = st'.sign n) :
    (fun w : SignQuery.Out S q × HonestState S => (w.1, w.2.sign n)) <$> signStep S h n q st =
      (fun w : SignQuery.Out S q × HonestState S => (w.1, w.2.sign n)) <$>
        signStep S h n q st' := by
  unfold signStep
  rw [← hc, ← hs]
  split
  · simp only [map_bind, map_pure, Function.update_self]
  · simp only [map_pure, hs]

/-- The run with the table of a program that ends by applying a function, mapped. -/
theorem worldRun_bind_pure_map {α β γ : Type} (prog : OracleComp (World S) α) (g : α → β)
    (F : β × WCache S → γ) (c : WCache S) :
    F <$> worldRun S (prog >>= fun a => pure (g a)) c =
      (fun w : α × WCache S => F (g w.1, w.2)) <$> worldRun S prog c := by
  rw [worldRun_bind, map_bind, map_eq_bind_pure_comp]
  rfl

/-- Two mapped computations that agree, mapped further. -/
theorem map_of_map_eq {A B C D : Type} {mx : ProbComp A} {my : ProbComp D} {P : A → B}
    {Q : D → B} (hk : P <$> mx = Q <$> my) (G : B → C) :
    (fun a => G (P a)) <$> mx = (fun d => G (Q d)) <$> my := by
  have := congrArg (fun mm => G <$> mm) hk
  simpa only [Functor.map_map] using this

/-- A mapped computation that is another, mapped further. -/
theorem map_of_eq_map {A B C : Type} {mx : ProbComp A} {my : ProbComp B} {P : A → B}
    (hk : P <$> mx = my) (G : B → C) : (fun a => G (P a)) <$> mx = G <$> my := by
  rw [← hk, Functor.map_map]

section Runner

variable {m : Type → Type} [Monad m] [LawfulMonad m] {X Z : Type}
  {lf : (α : Type) → SchemeComp S α → m α}
  {ρ : (α : Type) → m α → X → ProbComp (α × X)} {zOf : X → Z}
  {cacheOf : X → S.roSpec.QueryCache}
  (fwd : (q : SignQuery S) → m (SignQuery.Out S q))
  (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (rho : B32) (th : Option S.Rk)

/-- **The queries the reduction answers as the honest party does**, from a state `s`: every
query to an oracle of the world; a ceremony query whose handle is not the guessed one and
which is not the start query that is guessed; a signing query that is not forwarded. -/
def OtherStep (s : RedState S) : (World S + honestSpec S).Domain → Prop
  | .inl _ => True
  | .inr (.inl q) => s.special q.handle = false ∧
      ¬ (cerIsStart S q = true ∧ s.starts = i ∧ cerIsIdle S (s.hon.cer q.handle) = true)
  | .inr (.inr (n, _)) => ¬ (decide (s.chosen = some n) && s.ph.isDone) = true

/-- **One answer of the reduction against one step of the game with the list, away from the
guessed ceremony.** The reduction is in a state `s` and the game in a state `ls` with the
same honest party's state; the reduction's table and the table of the hash functions of the
scheme, joined, are the table of the game. Then the two return the same answer, the same
honest party's state and the same table. -/
theorem red_log_step_other (hρ : RunOK S lf ρ zOf cacheOf)
    (t : (World S + honestSpec S).Domain) (s : RedState S) (ls : LogState S)
    (hs : s.hon = ls.hon) (ht : OtherStep S i s t) (T : RedTable S) (x : X) :
    (fun z : (((World S + honestSpec S).Range t × RedState S) × RedTable S) × X =>
        ((z.1.1.1, z.1.1.2.hon), (zOf z.2, joinTab S (cacheOf z.2) z.1.2))) <$>
        ρ _ (((redImpl S lf fwd h lpk lsk i rho th t).run s).run T) x =
      (fun y : ((World S + honestSpec S).Range t × LogState S) × WCache S =>
        ((y.1.1, y.1.2.hon), (zOf x, y.2))) <$>
        worldRun S ((logImpl S h lpk lsk t).run ls) (joinTab S (cacheOf x) T) := by
  refine Eq.trans ?_ (map_of_eq_map
    (logImpl_step_hon S h lpk lsk t ls (joinTab S (cacheOf x) T))
    (fun y : ((World S + honestSpec S).Range t × HonestState S) × WCache S =>
      (y.1, (zOf x, y.2)))).symm
  rw [← hs]
  rcases t with t | q | ⟨n, q⟩
  · refine (map_of_map_eq (redImpl_world_tracks S fwd h lpk lsk i rho th hρ t s T x)
      (fun w => ((w.1.1, w.1.2.hon), w.2))).trans ?_
    exact (worldRun_bind_pure_map S (liftM ((World S).query t) : OracleComp (World S) _)
      (fun u => (u, s.hon)) (fun y => (y.1, (zOf x, y.2))) _).symm
  · refine (map_of_map_eq (redCer_other_tracks S h lpk lsk i rho th hρ q s ht.1 ht.2 T x)
      (fun w => ((w.1.1, w.1.2.hon), w.2))).trans ?_
    rw [realImpl_apply_cer]
    exact (worldRun_bind_pure_map S (cerStep S h lpk lsk q (s.hon.cer q.handle))
      (fun ac => (ac.1, ({ s.hon with cer := Function.update s.hon.cer q.handle ac.2 } :
        HonestState S))) (fun y => (y.1, (zOf x, y.2))) _).symm
  · exact map_of_map_eq (redImpl_sign_tracks S fwd h lpk lsk i rho th hρ n q s ht T x)
      (fun w => ((w.1.1, w.1.2.hon), w.2))

omit [LawfulMonad m] in
/-- **A ceremony query away from the guessed ceremony, for states that agree on the ceremony
of its handle.** The two steps return the same answer, leave that ceremony in the same state,
and leave the same table. -/
theorem red_log_cer_other (hρ : RunOK S lf ρ zOf cacheOf) (q : CerQuery S) (s : RedState S)
    (ls : LogState S) (hc : s.hon.cer q.handle = ls.hon.cer q.handle)
    (ht : OtherStep S i s (Sum.inr (Sum.inl q))) (T : RedTable S) (x : X) :
    (fun z : ((CerQuery.Out S q × RedState S) × RedTable S) × X =>
        ((z.1.1.1, z.1.1.2.hon.cer q.handle), (zOf z.2, joinTab S (cacheOf z.2) z.1.2))) <$>
        ρ _ ((redCer S lf h lpk lsk i rho th q s).run T) x =
      (fun y : ((World S + honestSpec S).Range (Sum.inr (Sum.inl q)) × LogState S) × WCache S =>
        ((y.1.1, y.1.2.hon.cer q.handle), (zOf x, y.2))) <$>
        worldRun S ((logImpl S h lpk lsk (Sum.inr (Sum.inl q))).run ls)
          (joinTab S (cacheOf x) T) := by
  refine Eq.trans ?_ (map_of_eq_map
    (logImpl_step_hon S h lpk lsk (Sum.inr (Sum.inl q)) ls (joinTab S (cacheOf x) T))
    (fun y : ((World S + honestSpec S).Range (Sum.inr (Sum.inl q)) × HonestState S) ×
      WCache S => ((y.1.1, y.1.2.cer q.handle), (zOf x, y.2)))).symm
  rw [realImpl_apply_cer, ← hc]
  refine (map_of_map_eq (redCer_other_tracks S h lpk lsk i rho th hρ q s ht.1 ht.2 T x)
    (fun w => ((w.1.1, w.1.2.hon.cer q.handle), w.2))).trans ?_
  refine Eq.trans ?_ (worldRun_bind_pure_map S (cerStep S h lpk lsk q (s.hon.cer q.handle))
    (fun ac => (ac.1, ({ ls.hon with cer := Function.update ls.hon.cer q.handle ac.2 } :
      HonestState S))) (fun y => ((y.1.1, y.1.2.cer q.handle), (zOf x, y.2))) _).symm
  simp only [cerUpd, Function.update_self]

omit [LawfulMonad m] in
/-- **A signing query that is not forwarded, for states that agree on the ceremony and the
sessions under its handle.** The two steps return the same answer, leave those sessions in
the same state, and leave the same table. -/
theorem red_log_sign_other (hρ : RunOK S lf ρ zOf cacheOf) (n : ℕ) (q : SignQuery S)
    (s : RedState S) (ls : LogState S) (hc : s.hon.cer n = ls.hon.cer n)
    (hsg : s.hon.sign n = ls.hon.sign n)
    (ht : OtherStep S i s (Sum.inr (Sum.inr (n, q)))) (T : RedTable S) (x : X) :
    (fun z : (((World S + honestSpec S).Range (Sum.inr (Sum.inr (n, q))) × RedState S) ×
          RedTable S) × X =>
        ((z.1.1.1, z.1.1.2.hon.sign n), (zOf z.2, joinTab S (cacheOf z.2) z.1.2))) <$>
        ρ _ (((redImpl S lf fwd h lpk lsk i rho th (Sum.inr (Sum.inr (n, q)))).run s).run T) x =
      (fun y : ((World S + honestSpec S).Range (Sum.inr (Sum.inr (n, q))) × LogState S) ×
          WCache S => ((y.1.1, y.1.2.hon.sign n), (zOf x, y.2))) <$>
        worldRun S ((logImpl S h lpk lsk (Sum.inr (Sum.inr (n, q)))).run ls)
          (joinTab S (cacheOf x) T) := by
  refine Eq.trans ?_ (map_of_eq_map
    (logImpl_step_hon S h lpk lsk (Sum.inr (Sum.inr (n, q))) ls
      (joinTab S (cacheOf x) T))
    (fun y : ((World S + honestSpec S).Range (Sum.inr (Sum.inr (n, q))) × HonestState S) ×
      WCache S => ((y.1.1, y.1.2.sign n), (zOf x, y.2)))).symm
  refine (map_of_map_eq (redImpl_sign_tracks S fwd h lpk lsk i rho th hρ n q s ht T x)
    (fun w => ((w.1.1, w.1.2.hon.sign n), w.2))).trans ?_
  have hw := signStep_congr S h n q s.hon ls.hon hc hsg
  have h1 : ∀ st : HonestState S,
      (fun y : (SignQuery.Out S q × HonestState S) × WCache S =>
          ((y.1.1, y.1.2.sign n), (zOf x, y.2))) <$>
          worldRun S (signStep S h n q st) (joinTab S (cacheOf x) T) =
        (fun y : (SignQuery.Out S q × SignState S) × WCache S => (y.1, (zOf x, y.2))) <$>
          worldRun S ((fun w : SignQuery.Out S q × HonestState S => (w.1, w.2.sign n)) <$>
            signStep S h n q st) (joinTab S (cacheOf x) T) := by
    intro st
    rw [worldRun_map, Functor.map_map]
  exact (h1 s.hon).trans ((congrArg _ (congrArg (fun p => worldRun S p _) hw)).trans
    (h1 ls.hon).symm)

end Runner

end Group101Proof
