import Group101Proof.Sim.G4aJoint

/-!
# The game G4a with the answers of the message hash drawn late

`Sim/Plan.md`, section 5, game G4, the third event of `g3_le_g4_add_events`. The game G4a
keeps, at a `round2` that finds the vectors, an answer at the input of the message hash of
the session and a seed for every slot. The event `ValClash` reads the answers kept, and its
bound needs that an answer kept and not asked is independent of what happens after it is
kept: of the values drawn later and of the hashes that the adversary gives later. This file
gives the game in which that is so by construction, and proves that it is the game G4a for
the events concerned.

The game (`g4lRun`). Its signer is the signer of G4a that keeps nothing at a `round2`
(`sim4a` with `side = false`). Beside its state the game carries a list of inputs: a `round2`
that is answered and finds the vectors puts the input of the message hash of the session on
the list, when the state does not hold it (`lateIn`, `implL`). After the second stage and the
verification, for every input on the list, in order, a uniform answer is kept at it where
the state still does not hold it (`lateFin`). So every answer kept at the end is drawn after
the whole run. No seed is kept at all.

The equality (`g4a_eq_late`). For every event `P` of the outcome and of the last state that
does not change when an answer is kept at an input of the challenge hash that is not held:
`P` has the same probability in the game G4a and in the game `g4lRun`. It is proven by
induction on the program of the adversary (`late_run`): the seeds may be left out, because
they are kept at inputs of the challenge hash (`RobustC`, `keepSeeds_dropC`); and an answer
kept at an input that is not held may be drawn after the rest of the run, where the input
is still not held (`Eager`, with `sim4a_run_eager` for the rest of the second stage of G4a,
and `lateFin_comm` with `base4a_run_eager` for the verification).

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S)

/-! ## What follows does not change by a seed kept -/

/-- **What follows does not change by a uniform answer kept at an input of the challenge
hash that is not held.** -/
def RobustC (K : G3St H → ProbComp Prop) : Prop :=
  ∀ (mu : H.Mu) (hi : H.High) (y : G3St H), y.heldAt (H.chalIn mu hi) = false →
    prEvent (($ᵗ S.roSpec.Range (H.chalIn mu hi) :
        ProbComp (S.roSpec.Range (H.chalIn mu hi))) >>= fun u =>
      K (y.putP (H.chalIn mu hi) u)) = prEvent (K y)

variable {H}

/-- A seed kept may be left out. -/
theorem keepSeed_dropC {K : G3St H → ProbComp Prop} (hK : RobustC H K) (mu : H.Mu)
    (hi : H.High) (y : G3St H) :
    prEvent (keepSeed H mu hi y >>= fun r => K r.2) = prEvent (K y) := by
  unfold keepSeed G3St.keepAt
  rw [bind_assoc]
  simp only [pure_bind]
  rcases h : y.heldAt (H.chalIn mu hi) with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (prEvent_seedAns H mu hi fun u => K (y.putP (H.chalIn mu hi) u)).trans (hK mu hi y h)
  · simp only [↓reduceIte]
    exact OracleComp.prEvent_bind_const _ _

/-- The seeds of the slots kept may be left out. -/
theorem keepSeeds_dropC {K : G3St H → ProbComp Prop} (hK : RobustC H K) (mu : H.Mu)
    (ws : Party → Slot S → S.Rk) (l : List (Slot S)) :
    ∀ y : G3St H, prEvent (keepSeeds H mu ws l y >>= fun r => K r.2) = prEvent (K y) := by
  induction l with
  | nil =>
    intro y
    change prEvent ((pure ((), y) : ProbComp (Unit × G3St H)) >>= fun r => K r.2) = _
    rw [pure_bind]
  | cons s l ih =>
    intro y
    change prEvent ((keepSeed H mu (H.high (ws 0 s + ws 1 s + ws 2 s)) y >>= fun r =>
      keepSeeds H mu ws l r.2) >>= fun r => K r.2) = _
    rw [bind_assoc]
    exact (OracleComp.prEvent_bind_congr_of_support _ _ (fun r => K r.2)
      fun r _ => ih r.2).trans (keepSeed_dropC hK mu _ y)

variable (H)

/-! ## The answers drawn at the end -/

/-- **The answers drawn late**: for every input of the list, in order, a uniform answer is
kept at it, where neither the table nor the answers kept hold it. -/
def lateFin : List S.ιRO → G3St H → ProbComp (G3St H)
  | [], y => pure y
  | t :: L, y =>
    if y.heldAt t = true then lateFin L y
    else ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u => lateFin L (y.putP t u)

theorem lateFin_nil (y : G3St H) : lateFin H [] y = pure y := rfl

theorem lateFin_cons_held (t : S.ιRO) (L : List S.ιRO) (y : G3St H) (h : y.heldAt t = true) :
    lateFin H (t :: L) y = lateFin H L y := by
  change (if y.heldAt t = true then lateFin H L y else _) = _
  rw [if_pos h]

theorem lateFin_cons_free (t : S.ιRO) (L : List S.ιRO) (y : G3St H) (h : y.heldAt t = false) :
    lateFin H (t :: L) y =
      ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u =>
        lateFin H L (y.putP t u) := by
  change (if y.heldAt t = true then lateFin H L y else _) = _
  rw [if_neg (by rw [h]; exact Bool.false_ne_true)]

/-- **The answers drawn late do not change by a seed kept before them.** -/
theorem lateFin_robustC : ∀ (L : List S.ιRO) (K : G3St H → ProbComp Prop), RobustC H K →
    RobustC H (fun y => lateFin H L y >>= K)
  | [], K, hK => by
    intro mu hi y hy
    simp only [lateFin_nil, pure_bind]
    exact hK mu hi y hy
  | t :: L, K, hK => by
    intro mu hi y hy
    have ih := lateFin_robustC L K hK
    by_cases ht : t = H.chalIn mu hi
    · subst ht
      have e : ∀ u : S.roSpec.Range (H.chalIn mu hi),
          lateFin H (H.chalIn mu hi :: L) (y.putP (H.chalIn mu hi) u) >>= K =
            lateFin H L (y.putP (H.chalIn mu hi) u) >>= K := fun u => by
        rw [lateFin_cons_held H _ L _ (G3St.heldAt_putP_self y _ u)]
      simp only [e]
      rw [lateFin_cons_free H _ L y hy, bind_assoc]
    · by_cases hh : y.heldAt t = true
      · have e : ∀ u : S.roSpec.Range (H.chalIn mu hi),
            lateFin H (t :: L) (y.putP (H.chalIn mu hi) u) >>= K =
              lateFin H L (y.putP (H.chalIn mu hi) u) >>= K := fun u => by
          rw [lateFin_cons_held H t L _ ((G3St.heldAt_putP_ne y ht u).trans hh)]
        simp only [e]
        rw [lateFin_cons_held H t L y hh]
        exact ih mu hi y hy
      · have hh' : y.heldAt t = false := Bool.eq_false_iff.mpr hh
        have e : ∀ u : S.roSpec.Range (H.chalIn mu hi),
            lateFin H (t :: L) (y.putP (H.chalIn mu hi) u) >>= K =
              ($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun v =>
                lateFin H L ((y.putP t v).putP (H.chalIn mu hi) u) >>= K := fun u => by
          rw [lateFin_cons_free H t L _ ((G3St.heldAt_putP_ne y ht u).trans hh'), bind_assoc]
          refine bind_congr fun v => ?_
          rw [G3St.putP_comm y (Ne.symm ht) u v]
        simp only [e]
        rw [OracleComp.prEvent_bind_bind_swap, lateFin_cons_free H t L y hh', bind_assoc]
        refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun v _ => ?_
        exact ih mu hi (y.putP t v) ((G3St.heldAt_putP_ne y (Ne.symm ht) v).trans hy)

/-- **The answers drawn late may be drawn after a program**, when the program lets a kept
answer be drawn when it is asked, at every input, and gives a state that holds every input
the state before it held. -/
theorem lateFin_comm {α : Type} (mx : G3St H → ProbComp (α × G3St H))
    (he : ∀ t, EagerAt H t mx) (hg : ∀ y w, w ∈ support (mx y) → Grow y w.2) :
    ∀ (L : List S.ιRO) (y : G3St H) (K : α × G3St H → ProbComp Prop),
      prEvent (lateFin H L y >>= fun y' => mx y' >>= K) =
        prEvent (mx y >>= fun w => lateFin H L w.2 >>= fun y' => K (w.1, y'))
  | [], y, K => by
    simp only [lateFin_nil, pure_bind]
  | t :: L, y, K => by
    by_cases hh : y.heldAt t = true
    · rw [lateFin_cons_held H t L y hh, lateFin_comm mx he hg L y K]
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w hw => ?_
      rw [lateFin_cons_held H t L w.2 (hg y w hw t hh)]
    · have hh' : y.heldAt t = false := Bool.eq_false_iff.mpr hh
      rw [lateFin_cons_free H t L y hh', bind_assoc]
      refine Eq.trans (OracleComp.prEvent_bind_congr_of_support _ _ _ fun u _ =>
        lateFin_comm mx he hg L (y.putP t u) K) ?_
      refine (he t y hh' (fun w => lateFin H L w.2 >>= fun y' => K (w.1, y'))).trans ?_
      refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
      by_cases hw : w.2.heldAt t = true
      · rw [if_pos hw, lateFin_cons_held H t L w.2 hw]
      · rw [if_neg hw, lateFin_cons_free H t L w.2 (Bool.eq_false_iff.mpr hw), bind_assoc]

/-! ## The handler -/

/-- **The input put on the list at a `round2`**: where the step answered, the session has
revealed and the vectors were found, the input of the message hash of the session, when the
state does not hold it. -/
def lateIn (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H) : List S.ιRO :=
  match o, y.g.st.key, y.g.st.sess sid, y.found sid with
  | some _, some k, some ⟨msg, ctx, _, .revealed _ _ _ _⟩, some _ =>
    if y.heldAt (H.muIn k.tr msg ctx) = true then [] else [H.muIn k.tr msg ctx]
  | _, _, _, _ => []

theorem lateIn_found (sid : B32) (ownW : Slot S → S.Rk) (y : G3St H) (k : SimKey S)
    (msg : S.Msg) (ctx : S.Ctx) (n : ℕ) (cmts : Party → B32)
    (fd : Option (Party → Slot S → S.Rk)) (own : Slot S → S.Rk) (z : Slot S → Option S.Mask)
    (ws : Party → Slot S → S.Rk) (hk : y.g.st.key = some k)
    (hs : y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩)
    (hf : y.found sid = some ws) :
    lateIn H sid (some ownW) y =
      if y.heldAt (H.muIn k.tr msg ctx) = true then [] else [H.muIn k.tr msg ctx] := by
  unfold lateIn
  rw [hk, hs, hf]

theorem lateIn_else (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H)
    (hne : ¬∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws) :
    lateIn H sid o y = [] := by
  unfold lateIn
  split
  · rename_i ownW k msg ctx n cmts fd own z ws hk hs hf
    exact absurd ⟨ownW, k, msg, ctx, n, cmts, fd, own, z, ws, rfl, hk, hs, hf⟩ hne
  · rfl

/-- What a signing query puts on the list: a `round2` the input of `lateIn`, read in the
state after the step; every other query nothing. -/
def recQ : (q : SignQuery S) → (signSpec S).Range q → G3St H → List S.ιRO
  | .round2 sid _ => fun (o : Option (Slot S → S.Rk)) y => lateIn H sid o y
  | .start _ _ _ => fun _ _ => []
  | .next _ => fun _ _ => []
  | .round3 _ _ => fun _ _ => []
  | .finish _ _ => fun _ _ => []

/-- **The handler of the second stage of the game with the answers drawn late.** It is the
handler of the signer that keeps nothing at a `round2`, with the list beside its state. -/
def implL (p : S.Piece) :
    QueryImpl (IdealSpec S) (StateT ((SimTrack S × G3St H) × List S.ιRO) ProbComp) :=
  ⟨fun t s =>
    match t with
    | .inl t => (fun w : (unifSpec + S.roSpec).Range t × G3St H => (w.1, ((s.1.1, w.2), s.2))) <$>
        (base4a H t).run s.1.2
    | .inr q => (fun w : (signSpec S).Range q × G3St H =>
        (w.1, ((s.1.1.after q, w.2), recQ H q w.1 w.2 ++ s.2))) <$> sign4a H false p q s.1.2⟩

theorem implL_run_inl (p : S.Piece) (t : (unifSpec + S.roSpec).Domain)
    (s : (SimTrack S × G3St H) × List S.ιRO) :
    (implL H p (Sum.inl t)).run s =
      (fun w : (unifSpec + S.roSpec).Range t × G3St H => (w.1, ((s.1.1, w.2), s.2))) <$>
        (base4a H t).run s.1.2 := rfl

theorem implL_run_inr (p : S.Piece) (q : SignQuery S) (s : (SimTrack S × G3St H) × List S.ιRO) :
    (implL H p (Sum.inr q)).run s =
      (fun w : (signSpec S).Range q × G3St H =>
        (w.1, ((s.1.1.after q, w.2), recQ H q w.1 w.2 ++ s.2))) <$>
          sign4a H false p q s.1.2 := rfl

/-- A query that puts nothing on the list, against the handler, is the query against the
signer that keeps nothing, with the list beside. -/
theorem implL_run_of_nil (p : S.Piece) (t : (IdealSpec S).Domain)
    (ht : ∀ sid cmt, t ≠ Sum.inr (.round2 sid cmt)) (s : SimTrack S × G3St H)
    (L0 : List S.ιRO) :
    (implL H p t).run (s, L0) =
      (fun w : (IdealSpec S).Range t × (SimTrack S × G3St H) => (w.1, (w.2, L0))) <$>
        (simRunImpl (sim4a H false p) t).run s := by
  rcases t with t | q
  · rw [implL_run_inl, sim4a_run_inl, Functor.map_map]
  · rw [implL_run_inr, sim4a_run_inr, Functor.map_map]
    cases q with
    | round2 sid cmt => exact absurd rfl (ht sid cmt)
    | start sid msg ctx => rfl
    | next sid => rfl
    | round3 sid w => rfl
    | finish sid zz => rfl

/-! ## The second stage -/

/-- **What G4a adds at a `round2`, against the list.** What follows the answers kept is
compared with what follows the list: the seeds are left out, and the answer of the message
hash, where it is drawn, is what the list stands for. -/
theorem sideStep_late (sid : B32) (o : Option (Slot S → S.Rk)) (y : G3St H)
    (Ψ : G3St H → ProbComp Prop) (Ψ' : List S.ιRO → ProbComp Prop) (hC : RobustC H Ψ)
    (h0 : prEvent (Ψ y) = prEvent (Ψ' []))
    (h1 : ∀ t, y.heldAt t = false →
      prEvent (($ᵗ S.roSpec.Range t : ProbComp (S.roSpec.Range t)) >>= fun u =>
        Ψ (y.putP t u)) = prEvent (Ψ' [t])) :
    prEvent (sideStep H sid o y >>= fun r => Ψ r.2) = prEvent (Ψ' (lateIn H sid o y)) := by
  by_cases hc : ∃ ownW k msg ctx n cmts fd own z ws, o = some ownW ∧ y.g.st.key = some k ∧
      y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ ∧ y.found sid = some ws
  · obtain ⟨ownW, k, msg, ctx, n, cmts, fd, own, z0, ws, rfl, hk, hs, hf⟩ := hc
    rw [sideStep_found H sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf,
      lateIn_found H sid ownW y k msg ctx n cmts fd own z0 ws hk hs hf, bind_assoc]
    refine (OracleComp.prEvent_bind_congr_of_support _ _ (fun a => Ψ a.2)
      fun a _ => keepSeeds_dropC hC _ ws _ a.2).trans ?_
    rcases h1' : y.g.st.tab (H.muIn k.tr msg ctx) with _ | u
    · rcases h2' : y.g.pend (H.muIn k.tr msg ctx) with _ | u
      · have hh : y.heldAt (H.muIn k.tr msg ctx) = false := by
          unfold G3St.heldAt
          rw [h1', h2']
          rfl
        rw [sideAsk_fresh H _ y h1' h2', bind_assoc,
          if_neg (by rw [hh]; exact Bool.false_ne_true)]
        simp only [pure_bind]
        exact h1 _ hh
      · have hh : y.heldAt (H.muIn k.tr msg ctx) = true := by
          unfold G3St.heldAt
          rw [h1', h2']
          rfl
        rw [sideAsk_pend H _ y u h1' h2', pure_bind, if_pos hh]
        exact h0
    · have hh : y.heldAt (H.muIn k.tr msg ctx) = true := by
        unfold G3St.heldAt
        rw [h1']
        rfl
      rw [sideAsk_tab H _ y u h1', pure_bind, if_pos hh]
      exact h0
  · rw [sideStep_else H sid o y hc, lateIn_else H sid o y hc, pure_bind]
    exact h0

/-- The `round2` query of G4a against the `round2` query that keeps nothing, for what
follows each, when what G4a adds compares. -/
theorem round2_late (p : S.Piece) (sid : B32) (cmt : Party → B32) (y : G3St H)
    (Φt ΦL : Option (Slot S → S.Rk) × G3St H → ProbComp Prop)
    (h : ∀ w : Option (Slot S → S.Rk) × G3St H,
      prEvent (sideStep H sid w.1 w.2 >>= fun r => Φt (w.1, r.2)) = prEvent (ΦL w)) :
    prEvent (sign4a H true p (.round2 sid cmt) y >>= Φt) =
      prEvent (sign4a H false p (.round2 sid cmt) y >>= ΦL) := by
  refine (round2A_law H p sid cmt y Φt).trans ?_
  change prEvent ((core2 H p sid cmt y >>= fun w => sideTail H true sid w.1 w.2) >>= Φt) =
    prEvent ((core2 H p sid cmt y >>= fun w => sideTail H false sid w.1 w.2) >>= ΦL)
  rw [bind_assoc, bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ?_
  rw [sideTail_true, sideTail_false, bind_assoc, pure_bind]
  simp only [pure_bind]
  exact h w

/-- **The second stage of G4a against the second stage with the list**, for what follows,
when what follows does not change by a uniform answer kept at an input of the challenge
hash that is not held. On the side of G4a the answers of a list `L0` are drawn at the end;
on the other side the list starts as `L0`, and the answers of the whole list are drawn at
the end. -/
theorem late_run (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α) :
    ∀ (s : SimTrack S × G3St H) (L0 : List S.ιRO)
      (K : α × (SimTrack S × G3St H) → ProbComp Prop),
      (∀ a tr, RobustC H (fun y => K (a, (tr, y)))) →
      prEvent ((simulateQ (simRunImpl (sim4a H true p)) oa).run s >>= fun w =>
          lateFin H L0 w.2.2 >>= fun y' => K (w.1, (w.2.1, y'))) =
        prEvent ((simulateQ (implL H p) oa).run (s, L0) >>= fun w =>
          lateFin H w.2.2 w.2.1.2 >>= fun y' => K (w.1, (w.2.1.1, y'))) := by
  induction oa using OracleComp.inductionOn with
  | pure a => intro s L0 K _; rfl
  | query_bind q k ih =>
    intro s L0 K hK
    rw [simulateQ_run_query_bind, simulateQ_run_query_bind, bind_assoc, bind_assoc]
    by_cases hq : ∀ sid cmt, q ≠ Sum.inr (.round2 sid cmt)
    · have hT : (simRunImpl (sim4a H true p) q).run s = (simRunImpl (sim4a H false p) q).run s := by
        rcases q with q | q
        · rw [sim4a_run_inl, sim4a_run_inl]
        · rw [sim4a_run_inr, sim4a_run_inr]
          cases q with
          | round2 sid cmt => exact absurd rfl (hq sid cmt)
          | start sid msg ctx => rfl
          | next sid => rfl
          | round3 sid w => rfl
          | finish sid zz => rfl
      rw [hT, implL_run_of_nil H p q hq s L0, bind_map_left]
      exact OracleComp.prEvent_bind_congr_of_support _ _ _ fun w _ => ih w.1 w.2 L0 K hK
    · have hq' : ∃ sid cmt, q = Sum.inr (.round2 sid cmt) := by
        by_contra hno
        exact hq fun sid cmt e => hno ⟨sid, cmt, e⟩
      obtain ⟨sid, cmt, rfl⟩ := hq'
      rw [sim4a_run_inr, implL_run_inr, bind_map_left, bind_map_left]
      refine round2_late H p sid cmt s.2 _ _ fun w => ?_
      refine sideStep_late H sid w.1 w.2
        (fun y'' => (simulateQ (simRunImpl (sim4a H true p)) (k w.1)).run
          (s.1.after (SignQuery.round2 sid cmt), y'') >>= fun w' =>
            lateFin H L0 w'.2.2 >>= fun y' => K (w'.1, (w'.2.1, y')))
        (fun l => (simulateQ (implL H p) (k w.1)).run
          ((s.1.after (SignQuery.round2 sid cmt), w.2), l ++ L0) >>= fun w' =>
            lateFin H w'.2.2 w'.2.1.2 >>= fun y' => K (w'.1, (w'.2.1.1, y'))) ?_ ?_ ?_
      · intro mu hi y hy
        exact Eager.drop (sim4a_run_eager H (H.chalIn mu hi) true p (k w.1))
          (s.1.after (SignQuery.round2 sid cmt), y) hy _
          (fun a s' hs' => lateFin_robustC H L0 (fun y' => K (a, (s'.1, y'))) (hK a s'.1)
            mu hi s'.2 hs')
      · exact ih w.1 _ L0 K hK
      · intro t ht
        refine ((sim4a_run_eager H t true p (k w.1))
          (s.1.after (SignQuery.round2 sid cmt), w.2) ht _).trans ?_
        refine Eq.trans ?_ (ih w.1 (s.1.after (SignQuery.round2 sid cmt), w.2) (t :: L0) K hK)
        refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w' _ => ?_
        by_cases hw : w'.2.2.heldAt t = true
        · rw [if_pos hw, lateFin_cons_held H t L0 w'.2.2 hw]
        · rw [if_neg hw, lateFin_cons_free H t L0 w'.2.2 (Bool.eq_false_iff.mpr hw), bind_assoc]

/-! ## The game -/

/-- **The game G4a with the answers of the message hash drawn late**, as one run: the first
stage, the second stage against `implL` with an empty list, the verification, and then the
answers of the list. It gives the outcome and the last state. -/
def gameLate (A : IdealAdversary S) : ProbComp (Bool × G3St H) :=
  ($ᵗ B32 : ProbComp B32) >>= fun rho =>
    (simulateQ (base4a H) (A.choose rho)).run (G3St.init H) >>= fun z =>
      S.dealerPiece >>= fun piece =>
        (simulateQ (implL H piece)
            (A.main z.1.2 (S.partialKey rho piece)
              (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))).run
          ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
            S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
            S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), []) >>= fun y =>
        (simulateQ (base4a H)
            (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
              (y.1.1, y.1.2.1) y.1.2.2)).run y.2.1.2 >>= fun v =>
        lateFin H y.2.2 v.2 >>= fun w =>
        pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.1.signed), w)

/-- **The game G4a with the answers of the message hash drawn late** (`Sim/Plan.md`, G4, the
third event). -/
def g4lRun (A : IdealAdversary S) : ProbComp (Bool × G3St H) := gameLate H A

/-- **The game G4a is the game with the answers drawn late**, for every event of the outcome
and of the last state that does not change when an answer is kept at an input of the
challenge hash that is not held. No hypothesis. -/
theorem g4a_eq_late (A : IdealAdversary S) (P : Bool × G3St H → Prop)
    (hP : ∀ (b : Bool) (mu : H.Mu) (hi : H.High) (y : G3St H)
      (u : S.roSpec.Range (H.chalIn mu hi)), y.heldAt (H.chalIn mu hi) = false →
      (P (b, y.putP (H.chalIn mu hi) u) ↔ P (b, y))) :
    Pr{let z ← g4aRun H A}[P z] = Pr{let z ← g4lRun H A}[P z] := by
  have e : ∀ m : ProbComp (Bool × G3St H),
      Pr{let z ← m}[P z] = prEvent (m >>= fun z => pure (P z)) := fun m => by
    rw [bind_pure_comp]
  rw [e, e]
  unfold g4aRun g4lRun gameLate
  rw [game4a_eq]
  unfold tail4a
  rw [bind_assoc, bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ => ?_
  rw [bind_assoc, bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun z _ => ?_
  rw [bind_assoc, bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun piece _ => ?_
  simp only [bind_assoc, pure_bind]
  -- what is made of the outcome of the second stage
  let K : (S.Msg × S.Ctx × S.Sig) × (SimTrack S × G3St H) → ProbComp Prop := fun x =>
    (simulateQ (base4a H)
      (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
        (x.1.1, x.1.2.1) x.1.2.2)).run x.2.2 >>= fun v =>
      pure (P (v.1 && !decide ((x.1.1, x.1.2.1) ∈ x.2.1.signed), v.2))
  have hK : ∀ a tr, RobustC H (fun y => K (a, (tr, y))) := fun a tr mu hi y hy =>
    Eager.drop (base4a_run_eager H (H.chalIn mu hi) (S.mldsa.verify _ (a.1, a.2.1) a.2.2)) y hy
      (fun v => pure (P (v.1 && !decide ((a.1, a.2.1) ∈ tr.signed), v.2)))
      (fun v y' hy' => by
        have e1 : ∀ u : S.roSpec.Range (H.chalIn mu hi),
            (pure (P (v && !decide ((a.1, a.2.1) ∈ tr.signed), y'.putP (H.chalIn mu hi) u)) :
              ProbComp Prop) = pure (P (v && !decide ((a.1, a.2.1) ∈ tr.signed), y')) :=
          fun u => congrArg pure (propext (hP _ mu hi y' u hy'))
        simp only [e1]
        exact OracleComp.prEvent_bind_const _ _)
  have hrun := late_run H piece
    (A.main z.1.2 (S.partialKey rho piece)
      (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
    (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
      S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
      S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩) [] K hK
  simp only [lateFin_nil, pure_bind] at hrun
  refine Eq.trans hrun ?_
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun y _ => ?_
  exact lateFin_comm H
    (fun y' => (simulateQ (base4a H)
      (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
        (y.1.1, y.1.2.1) y.1.2.2)).run y')
    (fun t => base4a_run_eager H t _) (fun y' w hw => base4a_run_grow H _ y' w hw)
    y.2.2 y.2.1.2
    (fun v => pure (P (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.1.signed), v.2)))

end Group101Proof
