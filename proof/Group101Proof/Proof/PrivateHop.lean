import Group101Proof.Proof.PrivateStage

/-!
# The first hop: the seed of the honest piece of the guessed ceremony is 64 uniform bytes

`Proof/Plan.md`, sections 8.2 (F7, step 1) and 9. The game with the list is put in the form of
`hideRealC` (`privReal`, `logGame_eq_privReal`); the two stages together ask `H` at most
`qH + 16 * nC` times (`privA_budget`); so `deferred_hiding_cond` with the input of the seed of
the piece gives the hop (`private_hop`): for every event of what the game returns, the
probability in the game with the list is at most the probability in `privGame` plus
`(qH + 16 * nC) / 2^256`.

`privGame S A i` is the game `G^1_i`: in the ceremony opened by the start query of number `i`,
the seed of the honest piece is 64 uniform bytes and the private value is not used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- A result for the branches that no run takes. -/
def noRes : LogRes S := (false, 0, LogState.init S [])

/-- The context of the hop. -/
def privCtx : PrivSt S → B64
  | .inl d => d.ctx
  | .inr _ => default

/-- The three random strings of the hop. -/
def privStr : PrivSt S → Party → B32
  | .inl d => d.r
  | .inr _ => fun _ => default

/-- The second stage: the rest of the game from the seed of the piece. -/
def privD (h : Party) : PrivSt S → B64 → OracleComp (World S) (LogRes S)
  | .inl d, seed => hopD S h d seed
  | .inr _, _ => pure (noRes S)

/-- The runs in which the hop is not taken: a private value is drawn and the rest of the game
runs. -/
def privElse : PrivSt S → WCache S → ProbComp (LogRes S)
  | .inr f, c => ($ᵗ B32 : ProbComp B32) >>= fun kh => Prod.fst <$> worldRun S (f kh) c
  | .inl _, _ => pure (noRes S)

/-- **The first stage of the first hop, from the start of the game**: key generation, then
`privStage`. -/
def privA (A : Adversary S) (i : ℕ) : OracleComp (World S) (PrivSt S) :=
  (simulateQ (logW S A.honest) (liftS S S.mldsa.keygen)).run [] >>= fun kp =>
    privStage S A.honest kp.1.1 kp.1.2 i (A.main kp.1.1) (LogState.init S kp.2)

/-- **The game with the list, in the form of the hop.** -/
def privReal (A : Adversary S) (i : ℕ) : ProbComp (LogRes S) :=
  hideRealC (spec := S.roSpec + cerSpec S)
    (fun s k => keygenInput S A.honest (privCtx S s) (privStr S s) k) (fun _ _ (y : B64) => y)
    (fun _ => ($ᵗ B32 : ProbComp B32)) (privA S A i) Sum.isLeft (privD S A.honest)
    (fun _ w _ _ => pure w) (privElse S) ∅

/-- **The game after the first hop** (the game `G^1_i` of the plan): in the ceremony opened by
the start query of number `i`, the seed of the honest piece is 64 uniform bytes that are not
asked of `H`. -/
def privGame (A : Adversary S) (i : ℕ) : ProbComp (LogRes S) :=
  hideIdealC (spec := S.roSpec + cerSpec S)
    (fun s k => keygenInput S A.honest (privCtx S s) (privStr S s) k) (fun _ _ (c : B64) => c)
    (fun _ => ($ᵗ B64 : ProbComp B64)) (fun _ => ($ᵗ B32 : ProbComp B32)) (privA S A i)
    Sum.isLeft (privD S A.honest) (fun _ w _ _ => pure w) (privElse S) ∅

/-- The form of the hop is the first stage followed by `realK`. -/
theorem privReal_eq (A : Adversary S) (i : ℕ) :
    privReal S A i = worldRun S (privA S A i) ∅ >>= realK S A.honest := by
  unfold privReal hideRealC
  change worldRun S (privA S A i) ∅ >>= _ = _
  refine bind_congr fun z => ?_
  obtain ⟨x, c⟩ := z
  cases x with
  | inl d =>
    change (if true = true then _ else _) = _
    rw [ite_eq_left rfl]
    refine bind_congr fun kh => ?_
    exact (map_eq_bind_pure_comp _ _ _).symm
  | inr f =>
    change (if false = true then _ else _) = _
    rw [ite_eq_right Bool.false_ne_true]
    rfl

/-- **The game with the list is the game in the form of the hop**, for every event of what the
game returns. -/
theorem logGame_eq_privReal (A : Adversary S) (i : ℕ) (G : LogRes S → ProbComp Prop) :
    prEvent (worldRun S (logGame S A) ∅ >>= fun w => G w.1) = prEvent (privReal S A i >>= G) := by
  rw [privReal_eq, logGame_eq, worldRun_bind]
  unfold privA
  rw [worldRun_bind]
  simp only [bind_assoc]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun kz _ => ?_
  exact privStage_real S A.honest kz.1.1.1 kz.1.1.2 i (A.main kz.1.1.1) (LogState.init S kz.1.2)
    kz.2 G

/-! ## The budget of the two stages -/

/-- What follows the first stage in the budget of the hop: a draw `u` in the place of the
seed, and the second stage. The draw is a parameter: the budget does not depend on it. -/
def privT (h : Party) (u : ProbComp B64) (s : PrivSt S) : OracleComp (World S) (PrivSt S) :=
  (liftM u : OracleComp (World S) B64) >>= fun c => (fun _ => s) <$> privD S h s c

/-- Where the hop is not taken, nothing follows the first stage. -/
theorem privT_inr_bound (h : Party) (u : ProbComp B64)
    (f : B32 → OracleComp (World S) (LogRes S)) (m : ℕ) :
    IsQueryBoundP (privT S h u (Sum.inr f))
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m := by
  unfold privT
  refine isQueryBoundP_bind_le (liftP_hash_bound S u) (fun c _ => ?_) (m := m) (by omega)
  rw [isQueryBoundP_map_iff]
  exact isQueryBoundP_pure _ _ _

/-- **The run of the adversary to its end and the end of the game, within the budget.** -/
theorem log_run_end_bound (h : Party) (lpk : S.PK) (lsk : S.LSK) (oa : AdvProg S)
    {qH nC φ : ℕ} (hH : IsQueryBoundP oa (fun t => isCeremonyHash S t = true) qH)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (s : LogState S) (hφ : cerPotential S s.hon.cer ≤ φ) :
    IsQueryBoundP ((simulateQ (logImpl S h lpk lsk) oa).run s >>= logEnd S h)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) (qH + 16 * nC + φ) := by
  have e : (simulateQ (logImpl S h lpk lsk) oa).run s >>= logEnd S h =
      runUntil (logImpl S h lpk lsk) (fun _ _ => false) oa s >>= fun z =>
        match z.1 with
        | Sum.inl a => logEnd S h (a, z.2)
        | Sum.inr _ => pure (noRes S) := by
    rw [runUntil_never, bind_map_left]
  rw [e]
  refine log_runUntil_hash_bound S h lpk lsk _ _ (fun z m qH' nC' φ' hφ' _ hm => ?_) oa hH hC s hφ
  obtain ⟨st, s'⟩ := z
  rcases st with a | tk
  · change IsQueryBoundP (logEnd S h (a, s')) _ m
    unfold logEnd
    refine isQueryBoundP_bind_le (logForgery_hash_bound S h _ _ _ _ _ _ φ' hφ')
      (fun w _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega)
  · exact isQueryBoundP_pure _ _ _

/-- **The second stage, within the budget**: the commitment to the partial public key, then
the rest of the game. -/
theorem hopD_bound (h : Party) (d : PrivData S) (seed : B64) {qH nC φ : ℕ}
    (hH : ∀ u, IsQueryBoundP (d.k u) (fun t => isCeremonyHash S t = true) qH)
    (hC : ∀ u, IsQueryBoundP (d.k u) (fun t => isCeremonyStart S t = true) nC)
    (hφ : cerPotential S d.s.hon.cer ≤ φ) (hcer : cerRemaining S (d.s.hon.cer d.n) = 14) :
    IsQueryBoundP (hopD S h d seed)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true)
      (1 + (qH + 16 * nC + (φ + 8 - 14))) := by
  unfold hopD
  refine isQueryBoundP_bind_le (logW_run_bound S h _ _ (hashH_hash_bound S _) _)
    (fun dd _ => ?_) (m := qH + 16 * nC + (φ + 8 - 14)) le_rfl
  refine log_run_end_bound S h d.lpk d.lsk _ (hH _) (hC _) _ ?_
  have key := cerPotential_update_le S d.s.hon.cer d.n
    (.sent3 d.lpks d.ctx d.c d.r
      ⟨d.rho, S.expandPiece seed, S.partialKey d.rho (S.expandPiece seed), dd.1⟩)
    hφ (r := 8) (by simp [cerRemaining])
  rw [hcer] at key
  exact key

/-- What the budget asks of what follows the first stage, where the hop is taken: from the
data of the hop, with the budgets the stop left, it asks `H` at most once more than the rest
of the game may after round 3. -/
def TailBound {γ : Type} (T : PrivSt S → OracleComp (World S) γ) : Prop :=
  ∀ (d : PrivData S) (qH nC φ : ℕ),
    (∀ u, IsQueryBoundP (d.k u) (fun t => isCeremonyHash S t = true) qH) →
    (∀ u, IsQueryBoundP (d.k u) (fun t => isCeremonyStart S t = true) nC) →
    cerPotential S d.s.hon.cer ≤ φ → cerRemaining S (d.s.hon.cer d.n) = 14 →
    IsQueryBoundP (T (Sum.inl d))
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true)
      (1 + (qH + 16 * nC + (φ + 8 - 14)))

/-- **From the round 3 query on, the first stage and what follows it are within what the stop
left**, for anything `T` that follows the first stage within `TailBound` and asks nothing
where the hop is not taken. -/
theorem atRound3_budget {γ : Type} (T : PrivSt S → OracleComp (World S) γ)
    (hTr : ∀ f m, IsQueryBoundP (T (Sum.inr f))
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m)
    (hTl : TailBound S T) (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (z2 : LogStop S) (m qH nC φ : ℕ) (hφ : cerPotential S z2.2.hon.cer ≤ φ)
    (hSB : StoppedBound S z2.1 qH nC) (hm : qH + 16 * nC + φ ≤ m) :
    IsQueryBoundP (atRound3 S h lpk lsk n z2 >>= T)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m := by
  unfold atRound3
  rcases hv : round3View S n z2 with _ | v
  · rw [pure_bind]
    exact hTr _ m
  · obtain ⟨hz, hs⟩ := round3View_some S hv
    obtain ⟨st, s2⟩ := z2
    simp only at hz hs hφ hSB ⊢
    subst hz
    obtain ⟨hH, hC⟩ := hSB
    have hH' : ∀ u, IsQueryBoundP (v.k' u) (fun t => isCeremonyHash S t = true) qH := hH.2
    have hC' : ∀ u, IsQueryBoundP (v.k' u) (fun t => isCeremonyStart S t = true) nC := hC.2
    have h14 : 14 ≤ φ := by
      have := (cerRemaining_le_potential S s2.hon.cer n).trans hφ
      rw [hs] at this
      exact_mod_cast this
    rw [bind_assoc]
    refine isQueryBoundP_bind_le (logW_run_bound S h _ _ (commitROpens_hash_bound S _ _ _) _)
      (fun ok _ => ?_) (m := m - 3) (by omega)
    obtain ⟨b, l1⟩ := ok
    cases b
    · rw [ite_eq_right Bool.false_ne_true, pure_bind]
      exact hTr _ _
    · rw [ite_eq_left rfl, bind_assoc]
      refine isQueryBoundP_bind_le (logW_run_bound S h _ _ (hashH_hash_bound S _) _)
        (fun rho _ => ?_) (m := m - 4) (by omega)
      rw [pure_bind]
      have hcer : cerRemaining S (s2.hon.cer n) = 14 := by
        rw [hs]
        rfl
      exact (hTl ⟨lpk, lsk, n, v.lpks, v.ctx, v.c, Function.update v.r' h v.rOwn, rho.1, v.k',
        { s2 with log := rho.2 }⟩ qH nC φ hH' hC' hφ hcer).mono (by omega)

/-- **The first stage and what follows it, within the budget**, from any state. -/
theorem privStage_budget {γ : Type} (T : PrivSt S → OracleComp (World S) γ)
    (hTr : ∀ f m, IsQueryBoundP (T (Sum.inr f))
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m)
    (hTl : TailBound S T) (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)
    (oa : AdvProg S) {qH nC φ : ℕ}
    (hH : IsQueryBoundP oa (fun t => isCeremonyHash S t = true) qH)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (s : LogState S) (hφ : cerPotential S s.hon.cer ≤ φ) :
    IsQueryBoundP (privStage S h lpk lsk i oa s >>= T)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) (qH + 16 * nC + φ) := by
  unfold privStage
  rw [bind_assoc]
  refine log_runUntil_hash_bound S h lpk lsk (stopStart S i) _
    (fun z0 m qH' nC' φ' hφ' hSB hm => ?_) oa hH hC s hφ
  rcases hv : startView S z0 with _ | v
  · rw [pure_bind]
    exact hTr _ m
  · obtain ⟨hz, hs⟩ := startView_some S hv
    obtain ⟨st, s0⟩ := z0
    simp only at hz hs hφ' hSB ⊢
    subst hz
    obtain ⟨hH1, hC1⟩ := hSB
    have hH' : ∀ u, IsQueryBoundP (v.k u) (fun t => isCeremonyHash S t = true) qH' := hH1.2
    have hpos : 0 < nC' := hC1.1.resolve_left fun hn => hn rfl
    have hC' : ∀ u, IsQueryBoundP (v.k u) (fun t => isCeremonyStart S t = true) (nC' - 1) :=
      hC1.2
    obtain ⟨c, φ1, hc, hsup, hle⟩ := realImpl_step_cost S h lpk lsk
      (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks))) s0.hon φ' hφ'
    have hle' : c + φ1 ≤ φ' + 16 := hle
    rw [bind_assoc, logImpl_apply, bind_assoc]
    refine isQueryBoundP_bind_le (logW_run_bound S h _ _ hc s0.log) (fun w hw => ?_)
      (m := qH' + 16 * (nC' - 1) + φ1) (by omega)
    rw [pure_bind, bind_assoc]
    refine log_runUntil_hash_bound S h lpk lsk _ _
      (fun z2 m2 q2 n2 φ2 h1 h2 h3 =>
        atRound3_budget S T hTr hTl h lpk lsk v.n z2 m2 q2 n2 φ2 h1 h2 h3)
      _ (hH' _) (hC' _) _ ?_
    rw [logAfter_hon]
    exact hsup w.1 (mem_support_of_mem_support_simulateQ_run _ _ s0.log hw)

/-- **The first stage from the start of the game and what follows it ask `H` at most
`qH + 16 * nC` times.** -/
theorem privA_budget_of {γ : Type} (T : PrivSt S → OracleComp (World S) γ)
    (hTr : ∀ f m, IsQueryBoundP (T (Sum.inr f))
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m)
    (hTl : TailBound S T) (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) (i : ℕ) :
    IsQueryBoundP (privA S A i >>= T)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true)
      (qH + honestHashQueries * nC) := by
  unfold privA
  rw [bind_assoc]
  refine isQueryBoundP_bind_le (logW_run_bound S A.honest _ _ (liftS_hash_bound S _) [])
    (fun kp _ => ?_) (m := qH + 16 * nC + 0) (by simp [honestHashQueries])
  refine privStage_budget S T hTr hTl A.honest kp.1.1 kp.1.2 i (A.main kp.1.1) (hA kp.1.1).1
    (hA kp.1.1).2.1 (LogState.init S kp.2) ?_
  simp [cerPotential, LogState.init, HonestState.init, cerRemaining]

/-- The draw of the seed and the second stage of the first hop are within `TailBound`. -/
theorem privT_tailBound (h : Party) (u : ProbComp B64) : TailBound S (privT S h u) := by
  intro d qH nC φ hH hC hφ hcer
  unfold privT
  refine isQueryBoundP_bind_le (liftP_hash_bound S u) (fun seed _ => ?_)
    (m := 1 + (qH + 16 * nC + (φ + 8 - 14))) (by omega)
  rw [isQueryBoundP_map_iff]
  exact hopD_bound S h d seed hH hC hφ hcer

/-- **The two stages of the first hop ask `H` at most `qH + 16 * nC` times.** -/
theorem privA_budget (A : Adversary S) {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO)
    (i : ℕ) (u : ProbComp B64) :
    IsQueryBoundP (privA S A i >>= privT S A.honest u)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true)
      (qH + honestHashQueries * nC) :=
  privA_budget_of S _ (privT_inr_bound S A.honest u) (privT_tailBound S A.honest u) A hA i

/-! ## The hop -/

/-- **The first hop.** For every adversary within its budgets, every number `i` and every
event `P` of what the game returns: the probability of `P` in the game with the list is at
most its probability in the game in which the seed of the honest piece of the guessed ceremony
is 64 uniform bytes, plus `(qH + 16 * nC) / 2^256`. -/
theorem private_hop (A : Adversary S) {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO)
    (i : ℕ) (P : LogRes S → Prop) :
    Pr{let z ← worldRun S (logGame S A) ∅}[P z.1] ≤
      Pr{let a ← privGame S A i}[P a] +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  have e1 : Pr{let z ← worldRun S (logGame S A) ∅}[P z.1] = Pr{let a ← privReal S A i}[P a] := by
    have e := logGame_eq_privReal S A i (fun a => pure (P a))
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact e
  rw [e1]
  exact (deferred_hiding_cond (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun s k => keygenInput S A.honest (privCtx S s) (privStr S s) k) (fun _ _ => rfl)
    (fun _ => ($ᵗ B32 : ProbComp B32)) _
    (fun s t => keygenInput_guess S A.honest (privCtx S s) (privStr S s) t)
    (fun _ _ (y : B64) => y) (fun _ _ (c : B64) => c) (fun _ => ($ᵗ B64 : ProbComp B64))
    (fun _ _ => by
      change ((fun y : B64 => y) <$> ($ᵗ B64 : ProbComp B64)) =ᵈ ($ᵗ B64 : ProbComp B64)
      rw [id_map']) (fun _ _ _ => rfl) (privA S A i) Sum.isLeft (privD S A.honest)
    (privA_budget S A hA i ($ᵗ B64 : ProbComp B64)) (fun _ w _ _ => pure w) (privElse S) ∅ (fun _ _ => rfl) P).1

end Group101Proof
