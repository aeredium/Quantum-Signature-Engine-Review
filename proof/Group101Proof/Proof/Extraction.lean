import Group101Proof.Proof.Cut

/-!
# An opening that was not asked before its commitment (hop G2), for the real game

`Proof/Plan.md`, hop G2 and section 6.2. The record kept beside the real game holds, for each
commitment of the adversary that the honest party took (the two `c_j` at an answered round 2
query, the two `d_j` at an answered round 4 query), the commitment and the table as it stood
when the honest party had answered. The bad event: some recorded commitment `v` with its table
`c'`, and some input of `H` with no answer in `c'` whose answer in the final table is `v` under
the label `COMMIT-R` or `COMMIT-T`.

`recordedGame_opening_bound`: for every adversary within its budgets the event has probability
at most `nC * (4 * (Q / 2^256))`, with `Q = qH + 16 * nC`. This is the term `4·nC·Q / 2^256`
of the loss.

The proof charges each step of the game by the number of answers it may add to the table.
`weighted_step_bad_bound` is the general form: a step that may add `c` answers turns the state
bad with probability at most `c * (m * ε)`, where `m` is a measure of the state that a step of
the second marked kind raises by at most one; the answers a step may add are paid from a
potential, which a step of the first kind raises by one and a step of the second kind by `w`.
For the game the potential is that of `Proof/Budget.lean`, `m` is the number of start queries,
and a second potential (`recPend`) shows that at most four commitments are recorded for each
start query.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

section Weighted

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ : Type}

/-- **A bad state reached step by step, with steps of different weights.** `Inv s φ` says that
the state `s` has potential at most `φ`. From a state that is not bad, each step has a cost
`c`: it ends in a bad state with probability at most `c * (m s * ε₀)`, and the cost and the
potential after it are paid by the potential before it, one more for a step marked by `p₁` and
`w` more for a step marked by `p₂`. A step marked by `p₂` raises the measure `m` by at most
one, and no other step raises it. Then a run with at most `n₁` steps of the first kind and
`n₂` of the second ends in a bad state with probability at most
`(n₁ + w * n₂ + φ) * ((m s + n₂) * ε₀)`. -/
theorem weighted_step_bad_bound (impl : QueryImpl spec (StateT σ ProbComp)) (bad : σ → Prop)
    (Inv : σ → ℕ → Prop) (m : σ → ℕ) (p₁ p₂ : ι → Prop) [DecidablePred p₁] [DecidablePred p₂]
    (w : ℕ) (ε₀ : ℝ≥0∞)
    (hstep : ∀ t s φ, Inv s φ → ¬ bad s → ∃ c φ' : ℕ,
      Pr{let z ← (impl t).run s}[bad z.2] ≤ (c : ℝ≥0∞) * ((m s : ℝ≥0∞) * ε₀) ∧
      (∀ z ∈ support ((impl t).run s),
        Inv z.2 φ' ∧ m z.2 ≤ m s + if p₂ t then 1 else 0) ∧
      c + φ' ≤ φ + (if p₁ t then 1 else 0) + (if p₂ t then w else 0))
    {α : Type} (oa : OracleComp spec α) {n₁ n₂ : ℕ} (h₁ : IsQueryBoundP oa p₁ n₁)
    (h₂ : IsQueryBoundP oa p₂ n₂) (s : σ) (φ : ℕ) (hI : Inv s φ) (hs : ¬ bad s) :
    Pr{let z ← (simulateQ impl oa).run s}[bad z.2] ≤
      ((n₁ + w * n₂ + φ : ℕ) : ℝ≥0∞) * (((m s + n₂ : ℕ) : ℝ≥0∞) * ε₀) := by
  induction oa using OracleComp.inductionOn generalizing n₁ n₂ s φ with
  | pure a =>
    refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz => ?_) zero_le
    rw [simulateQ_pure] at hz
    change z ∈ support (pure (a, s) : ProbComp _) at hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    rw [hz]
    exact hs
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at h₁ h₂
    have hrun : (simulateQ impl ((liftM (spec.query t) : OracleComp spec _) >>= k)).run s =
        (impl t).run s >>= fun z => (simulateQ impl (k z.1)).run z.2 := by
      simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
      rfl
    rw [hrun]
    obtain ⟨c, φ', hpr, hsup, hle⟩ := hstep t s φ hI hs
    obtain ⟨n₁', hn₁, hk₁⟩ : ∃ n₁', n₁' + (if p₁ t then 1 else 0) = n₁ ∧
        ∀ u, IsQueryBoundP (k u) p₁ n₁' := by
      by_cases hp : p₁ t
      · have hpos : 0 < n₁ := h₁.1.resolve_left (not_not.mpr hp)
        refine ⟨n₁ - 1, ?_, fun u => by simpa [hp] using h₁.2 u⟩
        rw [ite_eq_left hp]
        omega
      · exact ⟨n₁, by rw [ite_eq_right hp]; rfl, fun u => by simpa [hp] using h₁.2 u⟩
    obtain ⟨n₂', hn₂, hk₂⟩ : ∃ n₂', n₂' + (if p₂ t then 1 else 0) = n₂ ∧
        ∀ u, IsQueryBoundP (k u) p₂ n₂' := by
      by_cases hp : p₂ t
      · have hpos : 0 < n₂ := h₂.1.resolve_left (not_not.mpr hp)
        refine ⟨n₂ - 1, ?_, fun u => by simpa [hp] using h₂.2 u⟩
        rw [ite_eq_left hp]
        omega
      · exact ⟨n₂, by rw [ite_eq_right hp]; rfl, fun u => by simpa [hp] using h₂.2 u⟩
    have hw : w * n₂ = w * n₂' + (if p₂ t then w else 0) := by
      rw [← hn₂]
      split_ifs <;> ring
    have hcont : ∀ z ∈ support ((impl t).run s), ¬ bad z.2 →
        Pr{let y ← (simulateQ impl (k z.1)).run z.2}[bad y.2] ≤
          ((n₁' + w * n₂' + φ' : ℕ) : ℝ≥0∞) * (((m s + n₂ : ℕ) : ℝ≥0∞) * ε₀) := by
      intro z hz hzb
      obtain ⟨hI', hm'⟩ := hsup z hz
      refine (ih z.1 (hk₁ z.1) (hk₂ z.1) z.2 φ' hI' hzb).trans ?_
      have hle' : m z.2 + n₂' ≤ m s + n₂ := by linarith
      gcongr
    refine (prEvent_bind_le_prEvent_add_of_support _ _ (fun z => bad z.2) _ hcont).trans ?_
    have hsum : c + (n₁' + w * n₂' + φ') ≤ n₁ + w * n₂ + φ := by linarith
    calc _ ≤ (c : ℝ≥0∞) * (((m s + n₂ : ℕ) : ℝ≥0∞) * ε₀) +
            ((n₁' + w * n₂' + φ' : ℕ) : ℝ≥0∞) * (((m s + n₂ : ℕ) : ℝ≥0∞) * ε₀) := by
          refine add_le_add (hpr.trans ?_) le_rfl
          have : m s ≤ m s + n₂ := Nat.le_add_right _ _
          gcongr
      _ = ((c + (n₁' + w * n₂' + φ') : ℕ) : ℝ≥0∞) * (((m s + n₂ : ℕ) : ℝ≥0∞) * ε₀) := by
          push_cast
          ring
      _ ≤ ((n₁ + w * n₂ + φ : ℕ) : ℝ≥0∞) * (((m s + n₂ : ℕ) : ℝ≥0∞) * ε₀) := by
          gcongr

end Weighted

variable (S : Scheme)

/-! ## A potential for any weight of the states of a ceremony -/

/-- The sum, over all handles, of a weight of where each ceremony stands. -/
noncomputable def cerPot (w : CerState S → ℕ) (cer : ℕ → CerState S) : ℝ≥0∞ :=
  ∑' n, (w (cer n) : ℝ≥0∞)

/-- One ceremony's weight is at most the sum. -/
theorem cerPot_le (w : CerState S → ℕ) (cer : ℕ → CerState S) (n : ℕ) :
    (w (cer n) : ℝ≥0∞) ≤ cerPot S w cer :=
  le_tsum (fun m => (w (cer m) : ℝ≥0∞)) n

/-- Changing where one ceremony stands moves the sum by the difference of the two weights. -/
theorem cerPot_update (w : CerState S → ℕ) (cer : ℕ → CerState S) (n : ℕ) (c : CerState S) :
    cerPot S w (Function.update cer n c) + w (cer n) = cerPot S w cer + w c := by
  unfold cerPot
  rw [tsum_eq_add_tsum_ite n, tsum_eq_add_tsum_ite (f := fun m => (w (cer m) : ℝ≥0∞)) n]
  rw [Function.update_self]
  have key : ∀ a b t₁ t₂ : ℝ≥0∞, t₁ = t₂ → (a + t₁) + b = (b + t₂) + a := by
    intro a b t₁ t₂ ht
    rw [ht]
    ring
  refine key _ _ _ _ (tsum_congr fun m => ?_)
  split_ifs with hm
  · rfl
  · rw [Function.update_of_ne hm]

/-- If the sum is at most `φ` and one ceremony moves to a state of weight at most `r`, the new
sum is at most `φ + r` less the old weight. -/
theorem cerPot_update_le (w : CerState S → ℕ) (cer : ℕ → CerState S) (n : ℕ) (c : CerState S)
    {φ r : ℕ} (hφ : cerPot S w cer ≤ φ) (hr : w c ≤ r) :
    cerPot S w (Function.update cer n c) ≤ ((φ + r - w (cer n) : ℕ) : ℝ≥0∞) := by
  have h := cerPot_update S w cer n c
  have h2 : cerPot S w (Function.update cer n c) + w (cer n) ≤ ((φ + r : ℕ) : ℝ≥0∞) := by
    rw [h, Nat.cast_add]
    exact add_le_add hφ (by exact_mod_cast hr)
  have hle : w (cer n) ≤ φ + r := by
    have h3 : (w (cer n) : ℝ≥0∞) ≤ ((φ + r : ℕ) : ℝ≥0∞) := le_trans le_add_self h2
    exact_mod_cast h3
  have e : ((φ + r : ℕ) : ℝ≥0∞) = ((φ + r - w (cer n) : ℕ) : ℝ≥0∞) + w (cer n) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hle]
  rw [e] at h2
  exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top _)).mp h2

/-! ## The record of the adversary's commitments -/

/-- The table of the hashes of the real world. -/
abbrev WCache : Type := (S.roSpec + cerSpec S).QueryCache

/-- **The record**: the commitments of the adversary that the honest party took, each with the
table as it stood when the honest party had answered; and the number of start queries. -/
structure G2Rec where
  /-- The recorded commitments with their tables. -/
  vals : List (B32 × WCache S)
  /-- The start queries so far. -/
  starts : ℕ

/-- The commitments after a ceremony step, from the query and where the ceremony stood and
stands: an answered round 2 query adds the two `c_j` of the other parties, an answered round 4
query the two `d_j`, with the table `c'`. -/
def g2Add (h : Party) (c' : WCache S) (l : List (B32 × WCache S)) :
    CerQuery S → CerState S → CerState S → List (B32 × WCache S)
  | .round2 _ v, .sent1 .., .sent2 .. => (v (h + 1), c') :: (v (h + 2), c') :: l
  | .round4 _ v, .sent3 .., .sent4 .. => (v (h + 1), c') :: (v (h + 2), c') :: l
  | _, _, _ => l

/-- How many commitments a ceremony step adds to the record. -/
def recGrowth : CerQuery S → CerState S → CerState S → ℕ
  | .round2 .., .sent1 .., .sent2 .. => 2
  | .round4 .., .sent3 .., .sent4 .. => 2
  | _, _, _ => 0

/-- Whether a ceremony query is a start query. -/
def cerIsStart : CerQuery S → Bool
  | .start .. => true
  | _ => false

/-- **The update of the record.** A ceremony query adds what `g2Add` says, with the table after
the step, and a start query is counted. Every other query leaves the record as it is. -/
def g2Update (h : Party) : (t : (World S + honestSpec S).Domain) →
    HonestState S × WCache S → (World S + honestSpec S).Range t →
    HonestState S × WCache S → G2Rec S → G2Rec S
  | .inr (.inl q), s, _, s', rec =>
    ⟨g2Add S h s'.2 rec.vals q (s.1.cer q.handle) (s'.1.cer q.handle),
      rec.starts + if cerIsStart S q = true then 1 else 0⟩
  | _, _, _, _, rec => rec

theorem g2Add_length (h : Party) (c' : WCache S) (l : List (B32 × WCache S)) (q : CerQuery S)
    (cs cs' : CerState S) :
    (g2Add S h c' l q cs cs').length = l.length + recGrowth S q cs cs' := by
  unfold g2Add recGrowth
  split <;> simp

theorem g2Add_mem (h : Party) (c' : WCache S) (l : List (B32 × WCache S)) (q : CerQuery S)
    (cs cs' : CerState S) {e : B32 × WCache S} (he : e ∈ g2Add S h c' l q cs cs') :
    e ∈ l ∨ e.2 = c' := by
  unfold g2Add at he
  split at he
  · rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr rfl
    · rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr rfl
      · exact Or.inl he
  · rcases List.mem_cons.mp he with rfl | he
    · exact Or.inr rfl
    · rcases List.mem_cons.mp he with rfl | he
      · exact Or.inr rfl
      · exact Or.inl he
  · exact Or.inl he

/-- **The bad event**: a recorded commitment has, in the table `c`, an opening that had no
answer in the table recorded with it. -/
def G2Bad (vals : List (B32 × WCache S)) (c : WCache S) : Prop :=
  ∃ e ∈ vals, HasNewBad e.2 c (fun t u => commitValue S t u = some e.1)

/-- The inputs under the labels `COMMIT-R` and `COMMIT-T`. -/
def commitCounted : (S.roSpec + cerSpec S).Domain → Bool
  | .inr (.commitR ..) => true
  | .inr (.commitT ..) => true
  | _ => false

theorem commitValue_of_not_commitCounted (t : (S.roSpec + cerSpec S).Domain)
    (ht : commitCounted S t = false) (u : (S.roSpec + cerSpec S).Range t) :
    commitValue S t u = none := by
  rcases t with t | t
  · rfl
  · cases t <;> first | rfl | cases ht

/-- **One stage of the game and the bad event.** A program of the world with at most `q`
counted queries is run from a table `c` for which the record is not bad. Afterwards every
recorded commitment is an old one or carries the new table. Then the record is bad for the
new table with probability at most `q * (m / 2^256)`, with `m` the number of old recorded
commitments: a new answer must be one of them. -/
theorem g2_step_bad (counted : (S.roSpec + cerSpec S).Domain → Bool)
    (hfree : ∀ t, counted t = false → ∀ u, commitValue S t u = none)
    {β : Type} (P : OracleComp (World S) β) {q : ℕ}
    (hP : IsQueryBoundP P (fun t => Sum.elim (fun _ => false) counted t = true) q)
    (c : WCache S) (vals : List (B32 × WCache S)) (hnb : ¬ G2Bad S vals c)
    (f : β × WCache S → List (B32 × WCache S))
    (hf : ∀ z ∈ support (worldRun S P c), ∀ e ∈ f z, e ∈ vals ∨ e.2 = z.2) :
    Pr{let z ← worldRun S P c}[G2Bad S (f z) z.2] ≤
      (q : ℝ≥0∞) * ((vals.length : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by
  classical
  refine le_trans (prEvent_mono_of_support _ _
    (fun z => HasNewBad c z.2 (fun t u => ∃ v ∈ (vals.map Prod.fst).toFinset,
      commitValue S t u = some v)) fun z hz hb => ?_)
    (fresh_bad_answer_bound counted _ ((vals.length : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)
      (fun t => ?_) (fun t ht u => ?_) P hP c)
  · obtain ⟨e, he, t, u, h0, h1, hv⟩ := hb
    have hle := le_snd_of_mem_support_run P c hz
    rcases hf z hz e he with hmem | heq
    · rcases hct : c t with _ | u'
      · exact ⟨t, u, hct, h1, e.1,
          List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, hmem, rfl⟩), hv⟩
      · have h2 := hle hct
        rw [h1] at h2
        cases h2
        exact absurd ⟨e, hmem, t, u, h0, hct, hv⟩ hnb
    · rw [heq, h1] at h0
      cases h0
  · refine (prEvent_exists_finset_le_card_mul _ _ _ fun v _ =>
      prEvent_commitValue_le S t v).trans ?_
    have hcard : (vals.map Prod.fst).toFinset.card ≤ vals.length :=
      (List.toFinset_card_le _).trans (by rw [List.length_map])
    gcongr
  · rintro ⟨v, -, hv⟩
    rw [hfree t ht u] at hv
    cases hv

/-! ## The commitments recorded for one ceremony -/

/-- **How many commitments a ceremony may still add to the record**: four once round 1 is
sent, two once round 2 is answered, none once round 4 is. -/
def recPend : CerState S → ℕ
  | .sent1 .. => 4
  | .sent2 .. => 2
  | .sent3 .. => 2
  | _ => 0

/-- What a ceremony query adds to that count: four for a start query. -/
def recCharge : CerQuery S → ℕ
  | .start .. => 4
  | _ => 0

/-- **A ceremony step records no more than the ceremony had left to record.** -/
theorem cerStep_pend (h : Party) (lpk : S.PK) (lsk : S.LSK) (q : CerQuery S) (cs : CerState S) :
    ∀ out ∈ support (cerStep S h lpk lsk q cs),
      recGrowth S q cs out.2 + recPend S out.2 ≤ recPend S cs + recCharge S q := by
  have refuse : ∀ (q : CerQuery S) (cs : CerState S),
      cerStep S h lpk lsk q cs = pure (q.refuse, cs.afterRefusal) →
      ∀ out ∈ support (cerStep S h lpk lsk q cs),
        recGrowth S q cs out.2 + recPend S out.2 ≤ recPend S cs + recCharge S q := by
    intro q cs e out hout
    rw [e, support_pure, Set.mem_singleton_iff] at hout
    rw [hout]
    cases q <;> cases cs <;> simp [recGrowth, recPend, recCharge, CerState.afterRefusal]
  rcases q with ⟨n, cid, group, lpks⟩ | ⟨n, c⟩ | ⟨n, r⟩ | ⟨n, d⟩ | ⟨n, t, s⟩
  · rcases cs with _ | _ | _ | _ | _ | _ | _
    case idle =>
      intro out hout
      simp only [cerStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨ctx, -, x, -, rfl⟩ := hout
      simp [recGrowth, recPend, recCharge]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | ⟨lpks, ctx, k, r, cOwn⟩ | _ | _ | _ | _ | _
    case sent1 =>
      intro out hout
      simp only [cerStep, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      simp [recGrowth, recPend, recCharge]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | ⟨lpks, ctx, k, rOwn, c⟩ | _ | _ | _ | _
    case sent2 =>
      intro out hout
      simp only [cerStep, mem_support_bind_iff] at hout
      obtain ⟨o, -, hout⟩ := hout
      cases o <;>
        · simp only [support_pure, Set.mem_singleton_iff] at hout
          rw [hout]
          simp [recGrowth, recPend, recCharge]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | _ | ⟨lpks, ctx, c, r, o⟩ | _ | _ | _
    case sent3 =>
      intro out hout
      simp only [cerStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
      obtain ⟨s, -, rfl⟩ := hout
      simp [recGrowth, recPend, recCharge]
    all_goals exact refuse _ _ rfl
  · rcases cs with _ | _ | _ | _ | ⟨lpks, tr, o, sOwn⟩ | _ | _
    case sent4 =>
      intro out hout
      simp only [cerStep, mem_support_bind_iff] at hout
      obtain ⟨pk, -, hout⟩ := hout
      cases pk <;>
        · simp only [support_pure, Set.mem_singleton_iff] at hout
          rw [hout]
          simp [recGrowth, recPend, recCharge]
    all_goals exact refuse _ _ rfl

/-! ## The game, step by step -/

/-- The invariant of the game with the record: the potential of `Proof/Budget.lean` is at most
`φ`, and the commitments recorded and still to be recorded are at most four for each start
query. -/
def G2Inv (s : (HonestState S × WCache S) × G2Rec S) (φ : ℕ) : Prop :=
  cerPotential S s.1.1.cer ≤ φ ∧
    ∃ P : ℕ, cerPot S (recPend S) s.1.1.cer ≤ P ∧ s.2.vals.length + P ≤ 4 * s.2.starts

/-- One step of the game with the record: the honest party's step run with the table, then
the update of the record. -/
theorem g2_step_eq (h : Party) (lpk : S.PK) (lsk : S.LSK) (t : (World S + honestSpec S).Domain)
    (st : HonestState S) (c : WCache S) (rec : G2Rec S) :
    ((withRecord (gameImpl S h lpk lsk) (g2Update S h)) t).run ((st, c), rec) =
      worldRun S ((realImpl S h lpk lsk t).run st) c >>= fun p =>
        pure (p.1.1, ((p.1.2, p.2), g2Update S h t (st, c) p.1.1 (p.1.2, p.2) rec)) := by
  rw [withRecord_run, gameImpl_step, bind_map_left]

/-- What a step needs for the weighted bound, from the cost of the honest party's step and the
invariant after it. -/
theorem g2_close (h : Party) (lpk : S.PK) (lsk : S.LSK) (t : (World S + honestSpec S).Domain)
    (st : HonestState S) (c : WCache S) (rec : G2Rec S) (φ : ℕ)
    (hlen : rec.vals.length ≤ 4 * rec.starts) (hb : ¬ G2Bad S rec.vals c) (cq φ' : ℕ)
    (hP : IsQueryBoundP ((realImpl S h lpk lsk t).run st)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) cq)
    (hsup : ∀ x ∈ support ((realImpl S h lpk lsk t).run st), ∀ c' : WCache S,
      G2Inv S ((x.2, c'), g2Update S h t (st, c) x.1 (x.2, c') rec) φ')
    (hle : cq + φ' ≤ φ + (if isCeremonyHash S t = true then 1 else 0) +
      (if isCeremonyStart S t = true then 16 else 0)) :
    ∃ c₁ φ₁ : ℕ,
      Pr{let z ← ((withRecord (gameImpl S h lpk lsk) (g2Update S h)) t).run ((st, c), rec)}[
          G2Bad S z.2.2.vals z.2.1.2] ≤
        (c₁ : ℝ≥0∞) * ((rec.starts : ℝ≥0∞) * (4 * (2 ^ 256 : ℝ≥0∞)⁻¹)) ∧
      (∀ z ∈ support (((withRecord (gameImpl S h lpk lsk) (g2Update S h)) t).run
          ((st, c), rec)),
        G2Inv S z.2 φ₁ ∧
          z.2.2.starts ≤ rec.starts + if isCeremonyStart S t = true then 1 else 0) ∧
      c₁ + φ₁ ≤ φ + (if isCeremonyHash S t = true then 1 else 0) +
        (if isCeremonyStart S t = true then 16 else 0) := by
  refine ⟨cq, φ', ?_, ?_, hle⟩
  · rw [g2_step_eq, prEvent_bind_pure_eq]
    refine (g2_step_bad S (cerCounted S) (commitValue_of_not_counted S) _ hP c rec.vals hb
      (fun p => (g2Update S h t (st, c) p.1.1 (p.1.2, p.2) rec).vals)
      (fun z _ e he => ?_)).trans ?_
    · rcases t with w | q | sq
      · exact Or.inl he
      · exact g2Add_mem S h _ _ _ _ _ he
      · exact Or.inl he
    · have hcast : (rec.vals.length : ℝ≥0∞) ≤ (rec.starts : ℝ≥0∞) * 4 := by
        exact_mod_cast (by omega : rec.vals.length ≤ rec.starts * 4)
      calc (cq : ℝ≥0∞) * ((rec.vals.length : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹) ≤
            (cq : ℝ≥0∞) * (((rec.starts : ℝ≥0∞) * 4) * (2 ^ 256 : ℝ≥0∞)⁻¹) := by gcongr
        _ = (cq : ℝ≥0∞) * ((rec.starts : ℝ≥0∞) * (4 * (2 ^ 256 : ℝ≥0∞)⁻¹)) := by ring
  · intro z hz
    rw [g2_step_eq] at hz
    obtain ⟨p, hp, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    rw [support_pure, Set.mem_singleton_iff] at hz
    subst hz
    have hx : p.1 ∈ support ((realImpl S h lpk lsk t).run st) :=
      mem_support_of_mem_support_simulateQ_run _ _ c hp
    refine ⟨hsup p.1 hx p.2, ?_⟩
    rcases t with w | q | sq
    · exact Nat.le_add_right _ _
    · cases q <;> simp [g2Update, cerIsStart, isCeremonyStart]
    · exact Nat.le_add_right _ _

/-- **One step of the game with the record**, in the form `weighted_step_bad_bound` asks for:
its cost is the number of queries to `H` the honest party's step may make. -/
theorem g2_hstep (h : Party) (lpk : S.PK) (lsk : S.LSK) (t : (World S + honestSpec S).Domain)
    (s : (HonestState S × WCache S) × G2Rec S) (φ : ℕ) (hI : G2Inv S s φ)
    (hb : ¬ G2Bad S s.2.vals s.1.2) :
    ∃ c₁ φ₁ : ℕ,
      Pr{let z ← ((withRecord (gameImpl S h lpk lsk) (g2Update S h)) t).run s}[
          G2Bad S z.2.2.vals z.2.1.2] ≤
        (c₁ : ℝ≥0∞) * ((s.2.starts : ℝ≥0∞) * (4 * (2 ^ 256 : ℝ≥0∞)⁻¹)) ∧
      (∀ z ∈ support (((withRecord (gameImpl S h lpk lsk) (g2Update S h)) t).run s),
        G2Inv S z.2 φ₁ ∧
          z.2.2.starts ≤ s.2.starts + if isCeremonyStart S t = true then 1 else 0) ∧
      c₁ + φ₁ ≤ φ + (if isCeremonyHash S t = true then 1 else 0) +
        (if isCeremonyStart S t = true then 16 else 0) := by
  obtain ⟨⟨st, c⟩, rec⟩ := s
  obtain ⟨hφ, P, hPp, hlen⟩ := hI
  have hφ' : cerPotential S st.cer ≤ φ := hφ
  have hPp' : cerPot S (recPend S) st.cer ≤ P := hPp
  have hlenP : rec.vals.length + P ≤ 4 * rec.starts := hlen
  have hlen' : rec.vals.length ≤ 4 * rec.starts := by omega
  rcases t with w | q | ⟨n, q⟩
  · -- an oracle of the world: one query to it, and the honest party's state stays
    have e : (realImpl S h lpk lsk (Sum.inl w)).run st =
        (liftM ((World S).query w) : OracleComp (World S) _) >>= fun u => pure (u, st) := rfl
    refine g2_close S h lpk lsk (Sum.inl w) st c rec φ hlen' hb
      (if isCeremonyHash S (Sum.inl w) = true then 1 else 0) φ ?_ ?_
      (Nat.le_add_right_of_le (le_of_eq (Nat.add_comm _ _)))
    · rw [e, isQueryBoundP_query_bind_iff]
      refine ⟨?_, fun u => isQueryBoundP_pure _ _ _⟩
      rcases w with i | t | hq
      · exact Or.inl Bool.false_ne_true
      · exact Or.inl Bool.false_ne_true
      · exact Or.inr Nat.one_pos
    · intro x hx c'
      rw [e] at hx
      obtain ⟨u, -, hx⟩ := (mem_support_bind_iff _ _ _).mp hx
      rw [support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨hφ', P, hPp', hlenP⟩
  · -- a ceremony query
    obtain ⟨cq, r, hc, hr, hcr⟩ := cerStep_hash_cost S h lpk lsk q (st.cer q.handle)
    have hrem : cerRemaining S (st.cer q.handle) ≤ φ := by
      have := (cerRemaining_le_potential S st.cer q.handle).trans hφ'
      exact_mod_cast this
    have hpendle : recPend S (st.cer q.handle) ≤ P := by
      have := (cerPot_le S (recPend S) st.cer q.handle).trans hPp'
      exact_mod_cast this
    refine g2_close S h lpk lsk (Sum.inr (Sum.inl q)) st c rec φ hlen' hb cq
      (φ + r - cerRemaining S (st.cer q.handle)) ?_ ?_ ?_
    · rw [realImpl_apply_cer]
      exact isQueryBoundP_bind_le hc (fun ac _ => isQueryBoundP_pure _ _ _) (m := 0) (by omega)
    · intro x hx c'
      rw [realImpl_apply_cer] at hx
      obtain ⟨ac, hac, hx⟩ := (mem_support_bind_iff _ _ _).mp hx
      erw [support_pure, Set.mem_singleton_iff] at hx
      subst hx
      have hpend := cerStep_pend S h lpk lsk q (st.cer q.handle) ac hac
      refine ⟨cerPotential_update_le S st.cer q.handle ac.2 hφ' (hr ac hac),
        P + recPend S ac.2 - recPend S (st.cer q.handle),
        cerPot_update_le S (recPend S) st.cer q.handle ac.2 hPp' le_rfl, ?_⟩
      change (g2Add S h c' rec.vals q (st.cer q.handle)
          (Function.update st.cer q.handle ac.2 q.handle)).length + _ ≤
        4 * (rec.starts + if cerIsStart S q = true then 1 else 0)
      rw [Function.update_self, g2Add_length]
      have hch : recCharge S q = 4 * (if cerIsStart S q = true then 1 else 0) := by
        cases q <;> rfl
      generalize (if cerIsStart S q = true then 1 else 0) = a at hch ⊢
      omega
    · have hch : cerCharge S q =
          if isCeremonyStart S (Sum.inr (Sum.inl q)) = true then 16 else 0 := by
        cases q <;> rfl
      rw [show (if isCeremonyHash S (Sum.inr (Sum.inl q)) = true then 1 else 0) = 0 from rfl,
        ← hch]
      omega
  · -- a signing query: nothing is asked of `H` and no ceremony moves
    have e : (realImpl S h lpk lsk (Sum.inr (Sum.inr (n, q)))).run st = signStep S h n q st :=
      rfl
    refine g2_close S h lpk lsk (Sum.inr (Sum.inr (n, q))) st c rec φ hlen' hb 0 φ ?_ ?_
      (by rw [Nat.zero_add]; exact Nat.le_add_right_of_le (Nat.le_add_right _ _))
    · rw [e]
      exact signStep_hash_bound S h n q st
    · intro x hx c'
      rw [e] at hx
      have hcer := signStep_cer S h n q st hx
      refine ⟨?_, P, ?_, hlenP⟩
      · change cerPotential S x.2.cer ≤ φ
        rw [hcer]
        exact hφ'
      · change cerPot S (recPend S) x.2.cer ≤ P
        rw [hcer]
        exact hPp'

/-- **An opening not asked before its commitment, in a run against the honest party.** For a
program that makes at most `qH` queries to `H` and starts at most `nC` ceremonies, run against
the honest party and the table with the record of the commitments it handed over: some
recorded commitment ends with an opening that had no answer when it was recorded with
probability at most `nC * (4 * (Q / 2^256))`, `Q = qH + 16 * nC`. -/
theorem recorded_run_opening_bound (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) {qH nC : ℕ}
    (hH : IsQueryBoundP oa (fun t => isCeremonyHash S t = true) qH)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC) (c : WCache S) :
    Pr{let z ← (simulateQ (withRecord (gameImpl S h lpk lsk) (g2Update S h)) oa).run
        ((HonestState.init S, c), ⟨[], 0⟩)}[G2Bad S z.2.2.vals z.2.1.2] ≤
      (nC : ℝ≥0∞) *
        (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) := by
  have key := weighted_step_bad_bound (withRecord (gameImpl S h lpk lsk) (g2Update S h))
    (fun s => G2Bad S s.2.vals s.1.2) (G2Inv S) (fun s => s.2.starts)
    (fun t => isCeremonyHash S t = true) (fun t => isCeremonyStart S t = true) 16
    (4 * (2 ^ 256 : ℝ≥0∞)⁻¹) (fun t s φ hI hb => g2_hstep S h lpk lsk t s φ hI hb) oa hH hC
    ((HonestState.init S, c), ⟨[], 0⟩) 0 ?_ ?_
  · refine key.trans (le_of_eq ?_)
    simp only [honestHashQueries]
    push_cast
    ring
  · refine ⟨?_, 0, ?_, ?_⟩ <;>
      simp [cerPotential, cerPot, HonestState.init, cerRemaining, recPend]
  · rintro ⟨e, he, -⟩
    exact absurd he List.not_mem_nil

/-! ## The whole game -/

/-- A computation of the scheme asks `H` nothing under the labels of the commitments. -/
theorem liftS_commit_bound {α : Type} (x : SchemeComp S α) :
    IsQueryBoundP (liftS S x)
      (fun t => Sum.elim (fun _ => false) (commitCounted S) t = true) 0 := by
  have e : liftS S x = liftComp x (World S) := rfl
  rw [e, liftComp_eq_mapLens]
  refine IsQueryBoundP.mapLens _ ((isQueryBoundP_false x 0).of_imp ?_)
  rintro (n | t) h
  · exact Bool.false_ne_true h
  · exact Bool.false_ne_true h

/-- The check of a forgery asks `H` nothing under the labels of the commitments: its one query
to `H` is under the label of the trial message. -/
theorem isForgery_commit_bound (st : HonestState S) (n : ℕ) (msg : S.Msg) (ctx : S.Ctx)
    (sig : S.Sig) :
    IsQueryBoundP (isForgery S st n msg ctx sig)
      (fun t => Sum.elim (fun _ => false) (commitCounted S) t = true) 0 := by
  unfold isForgery
  split
  · rename_i cctx key hst
    refine isQueryBoundP_bind_le (liftS_commit_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
    refine isQueryBoundP_bind_le (n := 0) (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _)
      (by omega)
    unfold trialMessage
    refine isQueryBoundP_bind_le (n := 0) (m := 0) ?_ (fun _ _ => isQueryBoundP_pure _ _ _)
      (by omega)
    change IsQueryBoundP
      (liftM ((World S).query (Sum.inr (Sum.inr (.trial cctx key.pk)))) :
        OracleComp (World S) _) _ 0
    rw [isQueryBoundP_query_iff]
    intro hh
    exact absurd hh Bool.false_ne_true
  · exact isQueryBoundP_pure _ _ _

/-- **The second bad event of the plan, for the real game** (hop G2). For every adversary
within its budgets, in the real game with the record of the commitments the adversary handed
to the honest party: the final table holds, for some recorded commitment, an opening under the
label `COMMIT-R` or `COMMIT-T` that had no answer when the commitment was recorded, with
probability at most `nC * (4 * (Q / 2^256))`, where `Q = qH + 16 * nC`. -/
theorem recordedGame_opening_bound (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    Pr{let x ← recordedGame S A (g2Update S A.honest) ⟨[], 0⟩}[G2Bad S x.2.2.vals x.2.1] ≤
      (nC : ℝ≥0∞) *
        (4 * (((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹)) := by
  unfold recordedGame
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun kz _ => ?_
  refine (prEvent_bind_le_prEvent_of_support _ _ (fun z => G2Bad S z.2.2.vals z.2.1.2) _
    fun z _ hz => ?_).trans
    (recorded_run_opening_bound S A.honest kz.1.1 kz.1.2 (A.main kz.1.1) (hA kz.1.1).1
      (hA kz.1.1).2.1 kz.2)
  rw [prEvent_bind_pure_eq]
  have key := g2_step_bad S (commitCounted S) (commitValue_of_not_commitCounted S)
    (isForgery S z.2.1.1 z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2)
    (isForgery_commit_bound S _ _ _ _ _) z.2.1.2 z.2.2.vals hz (fun _ => z.2.2.vals)
    (fun _ _ e he => Or.inl he)
  exact le_antisymm (key.trans (by simp)) zero_le

end Group101Proof
