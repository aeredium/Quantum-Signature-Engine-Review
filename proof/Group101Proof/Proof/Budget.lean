import Group101Proof.Proof.CeremonyHash
import VCVio.OracleComp.MapLens

/-!
# The real game asks the hash of the ceremony at most `qH + 16 * nC` times

`Proof/Plan.md`, R1. The bounds of this folder are in the number `Q` of queries to the hash `H`
of the ceremony in the whole game. Here that number is proven for the real game of the
statement: for an adversary within its budgets, `realGame` makes at most
`qH + honestHashQueries * nC` queries to `H` on every path (`realGame_hash_budget`).

The adversary's own queries are at most `qH`. The honest party's are counted by a potential on
its state (`cerRemaining`): what a ceremony may still cost. A ceremony is opened by a `start`
query, which is charged 16: 2 at once, 13 for rounds 3 to 5, and 1 that is never spent in the
ceremony and pays for the trial message that the game hashes when it checks the forgery. Every
other query to the honest party costs no more than the potential it releases, and signing
costs nothing: it asks the hash functions of the scheme, which are not counted.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-! ## What each operation of the honest party costs -/

/-- A computation of the scheme, run in the real world, asks `H` nothing. -/
theorem liftS_hash_bound {α : Type} (x : SchemeComp S α) :
    IsQueryBoundP (liftS S x)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 0 := by
  have e : liftS S x = liftComp x (World S) := rfl
  rw [e, liftComp_eq_mapLens]
  refine IsQueryBoundP.mapLens _ ((isQueryBoundP_false x 0).of_imp ?_)
  rintro (n | t) h
  · exact Bool.false_ne_true h
  · exact Bool.false_ne_true h

/-- A draw, run in the real world, asks `H` nothing. -/
theorem liftP_hash_bound {α : Type} (x : ProbComp α) :
    IsQueryBoundP (liftM x : OracleComp (World S) α)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 0 := by
  have e : (liftM x : OracleComp (World S) α) = liftComp x (World S) := rfl
  rw [e, liftComp_eq_mapLens]
  refine IsQueryBoundP.mapLens _ ((isQueryBoundP_false x 0).of_imp ?_)
  rintro n h
  exact Bool.false_ne_true h

/-- One query to `H` is one query to `H`. -/
theorem hashH_hash_bound (q : HashQuery S) :
    IsQueryBoundP (hashH S q)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 1 := by
  change IsQueryBoundP
    (liftM ((World S).query (Sum.inr (Sum.inr q))) : OracleComp (World S) _) _ 1
  rw [isQueryBoundP_query_iff]
  intro _
  exact Nat.one_pos

/-- A check run for the three parties costs three times what it costs for one. -/
theorem allParties_hash_bound (f : Party → OracleComp (World S) Bool) (c : ℕ)
    (hf : ∀ j, IsQueryBoundP (f j)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) c) :
    IsQueryBoundP (allParties f)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) (3 * c) := by
  unfold allParties
  refine isQueryBoundP_bind_le (hf 0) (fun _ _ => ?_) (m := 2 * c) (by omega)
  refine isQueryBoundP_bind_le (hf 1) (fun _ _ => ?_) (m := c) (by omega)
  refine isQueryBoundP_bind_le (hf 2) (fun _ _ => ?_) (m := 0) (by omega)
  exact isQueryBoundP_pure _ _ _

/-- The ceremony context: 1 query. -/
theorem ceremonyContext_hash_bound (inp : CeremonyInput S) :
    IsQueryBoundP (ceremonyContext S inp)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 1 :=
  hashH_hash_bound S _

/-- Round 1: 1 query. -/
theorem round1_hash_bound (ctx : B64) (i : Party) :
    IsQueryBoundP (round1 S ctx i)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 1 := by
  unfold round1
  refine isQueryBoundP_bind_le (liftP_hash_bound S _) (fun k _ => ?_) (m := 1) (by omega)
  refine isQueryBoundP_bind_le (liftP_hash_bound S _) (fun r _ => ?_) (m := 1) (by omega)
  refine isQueryBoundP_bind_le (hashH_hash_bound S _) (fun c _ => ?_) (m := 0) (by omega)
  exact isQueryBoundP_pure _ _ _

/-- The check of round 3: 3 queries. -/
theorem commitROpens_hash_bound (ctx : B64) (c r : Party → B32) :
    IsQueryBoundP (commitROpens S ctx c r)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 3 := by
  unfold commitROpens
  refine allParties_hash_bound S _ 1 fun j => ?_
  refine isQueryBoundP_bind_le (hashH_hash_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
  exact isQueryBoundP_pure _ _ _

/-- Round 3: at most 6 queries. -/
theorem round3_hash_bound (ctx : B64) (i : Party) (k : B32) (c r : Party → B32) :
    IsQueryBoundP (round3 S ctx i k c r)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 6 := by
  unfold round3
  refine isQueryBoundP_bind_le (commitROpens_hash_bound S ctx c r) (fun b _ => ?_) (m := 3)
    (by omega)
  cases b
  · exact isQueryBoundP_pure _ _ _
  · simp only [↓reduceIte]
    refine isQueryBoundP_bind_le (hashH_hash_bound S _) (fun _ _ => ?_) (m := 2) (by omega)
    refine isQueryBoundP_bind_le (hashH_hash_bound S _) (fun _ _ => ?_) (m := 1) (by omega)
    refine isQueryBoundP_bind_le (hashH_hash_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
    exact isQueryBoundP_pure _ _ _

/-- The message of the transcript signature: 1 query. -/
theorem transcriptMessage_hash_bound (tr : Transcript) (j : Party) (t : S.Rk) :
    IsQueryBoundP (transcriptMessage S tr j t)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 1 := by
  unfold transcriptMessage
  refine isQueryBoundP_bind_le (hashH_hash_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
  exact isQueryBoundP_pure _ _ _

/-- Round 4: 1 query. The signature asks the hash functions of the scheme, not `H`. -/
theorem round4_hash_bound (lpk : S.PK) (lsk : S.LSK) (tr : Transcript) (i : Party) (t : S.Rk) :
    IsQueryBoundP (round4 S lpk lsk tr i t)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 1 := by
  unfold round4
  refine isQueryBoundP_bind_le (transcriptMessage_hash_bound S tr i t) (fun _ _ => ?_) (m := 0)
    (by omega)
  exact liftS_hash_bound S _

/-- Round 5: 6 queries. -/
theorem round5_hash_bound (lpk : Party → S.PK) (tr : Transcript) (rho : B32) (t : Party → S.Rk)
    (s : Party → S.Sig) :
    IsQueryBoundP (round5 S lpk tr rho t s)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 6 := by
  unfold round5
  refine isQueryBoundP_bind_le (n := 6) (m := 0) (allParties_hash_bound S _ 2 fun j => ?_)
    (fun b _ => ?_) (by omega)
  · refine isQueryBoundP_bind_le (transcriptMessage_hash_bound S tr j (t j)) (fun _ _ => ?_)
      (m := 1) (by omega)
    refine isQueryBoundP_bind_le (liftS_hash_bound S _) (fun _ _ => ?_) (m := 1) (by omega)
    refine isQueryBoundP_bind_le (hashH_hash_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
    exact isQueryBoundP_pure _ _ _
  · cases b <;> exact isQueryBoundP_pure _ _ _

/-- The trial message: 1 query. -/
theorem trialMessage_hash_bound (ctx : B64) (pk : S.PK) :
    IsQueryBoundP (trialMessage S ctx pk)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 1 := by
  unfold trialMessage
  refine isQueryBoundP_bind_le (hashH_hash_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
  exact isQueryBoundP_pure _ _ _

/-! ## The potential -/

/-- **What a ceremony may still cost in queries to `H`**, by where the honest party stands in
it: 13 for rounds 3 to 5 once round 1 is sent, and 1 more, never spent in the ceremony, for the
trial message of the final check. A ceremony that is not started, or that failed, costs
nothing more. -/
def cerRemaining : CerState S → ℕ
  | .idle => 0
  | .sent1 .. => 14
  | .sent2 .. => 14
  | .sent3 .. => 8
  | .sent4 .. => 7
  | .done .. => 1
  | .failed => 0

/-- **The potential of the honest party's state**: the sum, over all handles, of what each
ceremony may still cost. -/
noncomputable def cerPotential (cer : ℕ → CerState S) : ℝ≥0∞ :=
  ∑' n, (cerRemaining S (cer n) : ℝ≥0∞)

/-- One ceremony's remaining cost is at most the potential. -/
theorem cerRemaining_le_potential (cer : ℕ → CerState S) (n : ℕ) :
    (cerRemaining S (cer n) : ℝ≥0∞) ≤ cerPotential S cer :=
  le_tsum (fun m => (cerRemaining S (cer m) : ℝ≥0∞)) n

/-- Changing where one ceremony stands moves the potential by the difference of the two
remaining costs. -/
theorem cerPotential_update (cer : ℕ → CerState S) (n : ℕ) (c : CerState S) :
    cerPotential S (Function.update cer n c) + cerRemaining S (cer n) =
      cerPotential S cer + cerRemaining S c := by
  unfold cerPotential
  rw [tsum_eq_add_tsum_ite n,
    tsum_eq_add_tsum_ite (f := fun m => (cerRemaining S (cer m) : ℝ≥0∞)) n]
  rw [Function.update_self]
  have key : ∀ a b t₁ t₂ : ℝ≥0∞, t₁ = t₂ → (a + t₁) + b = (b + t₂) + a := by
    intro a b t₁ t₂ ht
    rw [ht]
    ring
  refine key _ _ _ _ (tsum_congr fun m => ?_)
  split_ifs with hm
  · rfl
  · rw [Function.update_of_ne hm]

/-- If the potential is at most `φ` and one ceremony moves to a state whose remaining cost is
at most `r`, the new potential is at most `φ + r` less the old remaining cost. -/
theorem cerPotential_update_le (cer : ℕ → CerState S) (n : ℕ) (c : CerState S) {φ r : ℕ}
    (hφ : cerPotential S cer ≤ φ) (hr : cerRemaining S c ≤ r) :
    cerPotential S (Function.update cer n c) ≤ ((φ + r - cerRemaining S (cer n) : ℕ) : ℝ≥0∞) := by
  have h := cerPotential_update S cer n c
  have h2 : cerPotential S (Function.update cer n c) + cerRemaining S (cer n) ≤
      ((φ + r : ℕ) : ℝ≥0∞) := by
    rw [h, Nat.cast_add]
    exact add_le_add hφ (by exact_mod_cast hr)
  have hle : cerRemaining S (cer n) ≤ φ + r := by
    have h3 : (cerRemaining S (cer n) : ℝ≥0∞) ≤ ((φ + r : ℕ) : ℝ≥0∞) := le_trans le_add_self h2
    exact_mod_cast h3
  have e : ((φ + r : ℕ) : ℝ≥0∞) =
      ((φ + r - cerRemaining S (cer n) : ℕ) : ℝ≥0∞) + cerRemaining S (cer n) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hle]
  rw [e] at h2
  exact (ENNReal.add_le_add_iff_right (ENNReal.natCast_ne_top _)).mp h2

/-! ## One query to the honest party -/

/-- A refused query does not raise what a ceremony may still cost. -/
theorem cerRemaining_afterRefusal (cs : CerState S) :
    cerRemaining S cs.afterRefusal ≤ cerRemaining S cs := by
  cases cs <;> simp [CerState.afterRefusal, cerRemaining]

/-- The charge of a ceremony query: 16 for a `start`, nothing for the others. -/
def cerCharge : CerQuery S → ℕ
  | .start .. => 16
  | _ => 0

/-- **One ceremony query costs no more than the potential it releases, and a `start` 16.** For
every query and every state of the ceremony there are numbers `c` and `r` such that the honest
party's answer makes at most `c` queries to `H`, leaves the ceremony in a state that may still
cost at most `r`, and `c + r` is at most what the ceremony could cost before, plus the charge
of the query. -/
theorem cerStep_hash_cost (h : Party) (lpk : S.PK) (lsk : S.LSK) (q : CerQuery S)
    (cs : CerState S) :
    ∃ c r : ℕ,
      IsQueryBoundP (cerStep S h lpk lsk q cs)
        (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) c ∧
      (∀ out ∈ support (cerStep S h lpk lsk q cs), cerRemaining S out.2 ≤ r) ∧
      c + r ≤ cerRemaining S cs + cerCharge S q := by
  -- a query that does not fit: nothing is asked, and the ceremony ends or stays finished
  have refuse : ∀ (q : CerQuery S) (cs : CerState S),
      cerStep S h lpk lsk q cs = pure (q.refuse, cs.afterRefusal) →
      ∃ c r : ℕ,
        IsQueryBoundP (cerStep S h lpk lsk q cs)
          (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) c ∧
        (∀ out ∈ support (cerStep S h lpk lsk q cs), cerRemaining S out.2 ≤ r) ∧
        c + r ≤ cerRemaining S cs + cerCharge S q := by
    intro q cs e
    refine ⟨0, cerRemaining S cs.afterRefusal, ?_, ?_, ?_⟩
    · rw [e]
      exact isQueryBoundP_pure _ _ _
    · intro out hout
      rw [e, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
    · have := cerRemaining_afterRefusal S cs
      omega
  rcases q with ⟨n, cid, group, lpks⟩ | ⟨n, c⟩ | ⟨n, r⟩ | ⟨n, d⟩ | ⟨n, t, s⟩
  · -- start
    rcases cs with _ | _ | _ | _ | _ | _ | _
    case idle =>
      refine ⟨2, 14, ?_, ?_, by simp [cerRemaining, cerCharge]⟩
      · simp only [cerStep]
        refine isQueryBoundP_bind_le (ceremonyContext_hash_bound S _) (fun ctx _ => ?_) (m := 1)
          (by omega)
        refine isQueryBoundP_bind_le (round1_hash_bound S ctx h) (fun x _ => ?_) (m := 0)
          (by omega)
        exact isQueryBoundP_pure _ _ _
      · intro out hout
        simp only [cerStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
        obtain ⟨ctx, -, x, -, rfl⟩ := hout
        simp [cerRemaining]
    all_goals exact refuse _ _ rfl
  · -- round 2
    rcases cs with _ | ⟨lpks, ctx, k, r, cOwn⟩ | _ | _ | _ | _ | _
    case sent1 =>
      refine ⟨0, 14, ?_, ?_, by simp [cerRemaining, cerCharge]⟩
      · simp only [cerStep]
        exact isQueryBoundP_pure _ _ _
      · intro out hout
        simp only [cerStep, support_pure, Set.mem_singleton_iff] at hout
        rw [hout]
        simp [cerRemaining]
    all_goals exact refuse _ _ rfl
  · -- round 3
    rcases cs with _ | _ | ⟨lpks, ctx, k, rOwn, c⟩ | _ | _ | _ | _
    case sent2 =>
      refine ⟨6, 8, ?_, ?_, by simp [cerRemaining, cerCharge]⟩
      · simp only [cerStep]
        refine isQueryBoundP_bind_le (round3_hash_bound S ctx h k c _) (fun o _ => ?_) (m := 0)
          (by omega)
        cases o <;> exact isQueryBoundP_pure _ _ _
      · intro out hout
        simp only [cerStep, mem_support_bind_iff] at hout
        obtain ⟨o, -, hout⟩ := hout
        cases o <;>
          · simp only [support_pure, Set.mem_singleton_iff] at hout
            rw [hout]
            simp [cerRemaining]
    all_goals exact refuse _ _ rfl
  · -- round 4
    rcases cs with _ | _ | _ | ⟨lpks, ctx, c, r, o⟩ | _ | _ | _
    case sent3 =>
      refine ⟨1, 7, ?_, ?_, by simp [cerRemaining, cerCharge]⟩
      · simp only [cerStep]
        refine isQueryBoundP_bind_le (round4_hash_bound S _ lsk _ h o.t) (fun s _ => ?_) (m := 0)
          (by omega)
        exact isQueryBoundP_pure _ _ _
      · intro out hout
        simp only [cerStep, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
        obtain ⟨s, -, rfl⟩ := hout
        simp [cerRemaining]
    all_goals exact refuse _ _ rfl
  · -- round 5
    rcases cs with _ | _ | _ | _ | ⟨lpks, tr, o, sOwn⟩ | _ | _
    case sent4 =>
      refine ⟨6, 1, ?_, ?_, by simp [cerRemaining, cerCharge]⟩
      · simp only [cerStep]
        refine isQueryBoundP_bind_le (round5_hash_bound S lpks tr o.rho _ _) (fun pk _ => ?_)
          (m := 0) (by omega)
        cases pk <;> exact isQueryBoundP_pure _ _ _
      · intro out hout
        simp only [cerStep, mem_support_bind_iff] at hout
        obtain ⟨pk, -, hout⟩ := hout
        cases pk <;>
          · simp only [support_pure, Set.mem_singleton_iff] at hout
            rw [hout]
            simp [cerRemaining]
    all_goals exact refuse _ _ rfl

/-! ## The whole run -/

/-- The oracles of the adversary in the real game: the oracles of the world as they are, and
the honest party. -/
def realImpl (h : Party) (lpk : S.PK) (lsk : S.LSK) :
    QueryImpl (World S + honestSpec S) (StateT (HonestState S) (OracleComp (World S))) :=
  (World S).passthrough + honestImpl S h lpk lsk

/-- A query of the adversary to an oracle of the world is passed on, and the honest party's
state stays as it is. -/
theorem realImpl_run_world (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (w : (World S).Domain)
    (k : (World S).Range w → OracleComp (World S + honestSpec S) α) (st : HonestState S) :
    (simulateQ (realImpl S h lpk lsk)
        ((liftM ((World S + honestSpec S).query (Sum.inl w)) :
          OracleComp (World S + honestSpec S) _) >>= k)).run st =
      (liftM ((World S).query w) : OracleComp (World S) _) >>= fun u =>
        (simulateQ (realImpl S h lpk lsk) (k u)).run st := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  rfl

/-- A ceremony query is answered by the honest party's step in the ceremony it names. -/
theorem realImpl_run_cer (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (q : CerQuery S)
    (k : (World S + honestSpec S).Range (Sum.inr (Sum.inl q)) →
      OracleComp (World S + honestSpec S) α) (st : HonestState S) :
    (simulateQ (realImpl S h lpk lsk)
        ((liftM ((World S + honestSpec S).query (Sum.inr (Sum.inl q))) :
          OracleComp (World S + honestSpec S) _) >>= k)).run st =
      cerStep S h lpk lsk q (st.cer q.handle) >>= fun ac =>
        (simulateQ (realImpl S h lpk lsk) (k ac.1)).run
          { st with cer := Function.update st.cer q.handle ac.2 } := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  change (cerStep S h lpk lsk q (st.cer q.handle) >>= fun ac =>
    pure (ac.1, ({ st with cer := Function.update st.cer q.handle ac.2 } : HonestState S))) >>=
      _ = _
  refine (bind_assoc _ _ _).trans (bind_congr fun ac => ?_)
  exact pure_bind _ _

/-- What the honest party answers to a signing query, from a state: under the key of a ceremony
that passed round 5 it signs, and it refuses otherwise. -/
def signStep (h : Party) (n : ℕ) (q : SignQuery S)
    (st : HonestState S) : OracleComp (World S) (SignQuery.Out S q × HonestState S) :=
  match st.cer n with
  | .done _ key =>
    liftS S ((signImpl S h key q).run (st.sign n)) >>= fun x =>
      pure (x.1, { st with sign := Function.update st.sign n x.2 })
  | _ => pure (q.refuse, st)

/-- A signing query is answered by the honest party's signing step. -/
theorem realImpl_run_sign (h : Party) (lpk : S.PK) (lsk : S.LSK) {α : Type}
    (n : ℕ) (q : SignQuery S)
    (k : (World S + honestSpec S).Range (Sum.inr (Sum.inr (n, q))) →
      OracleComp (World S + honestSpec S) α) (st : HonestState S) :
    (simulateQ (realImpl S h lpk lsk)
        ((liftM ((World S + honestSpec S).query (Sum.inr (Sum.inr (n, q)))) :
          OracleComp (World S + honestSpec S) _) >>= k)).run st =
      signStep S h n q st >>= fun p =>
        (simulateQ (realImpl S h lpk lsk) (k p.1)).run p.2 := by
  simp only [simulateQ_query_bind, OracleQuery.input_query, StateT.run_bind]
  rfl

/-- A signing step asks `H` nothing. -/
theorem signStep_hash_bound (h : Party) (n : ℕ) (q : SignQuery S) (st : HonestState S) :
    IsQueryBoundP (signStep S h n q st)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) 0 := by
  unfold signStep
  split
  · refine isQueryBoundP_bind_le (liftS_hash_bound S _) (fun _ _ => ?_) (m := 0) (by omega)
    exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- A signing step leaves every ceremony where it stands. -/
theorem signStep_cer (h : Party) (n : ℕ) (q : SignQuery S)
    (st : HonestState S) {out : SignQuery.Out S q × HonestState S}
    (hout : out ∈ support (signStep S h n q st)) : out.2.cer = st.cer := by
  unfold signStep at hout
  split at hout
  · simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hout
    obtain ⟨x, -, rfl⟩ := hout
    rfl
  · rw [support_pure, Set.mem_singleton_iff] at hout
    rw [hout]

/-- **The budget of a run against the honest party.** A program `oa` that makes at most `qH`
queries to `H` and starts at most `nC` ceremonies is run against the honest party from a state
whose potential is at most `φ`, and a continuation `K` follows that asks `H` no more than the
potential of the state it is given. The whole makes at most `qH + 16 * nC + φ` queries to
`H`. -/
theorem honest_run_hash_bound (h : Party) (lpk : S.PK) (lsk : S.LSK) {α β : Type}
    (K : α × HonestState S → OracleComp (World S) β)
    (hK : ∀ z (m : ℕ), cerPotential S z.2.cer ≤ m →
      IsQueryBoundP (K z) (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m)
    (oa : OracleComp (World S + honestSpec S) α) {qH nC φ : ℕ}
    (hH : IsQueryBoundP oa (fun t => isCeremonyHash S t = true) qH)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (st : HonestState S) (hφ : cerPotential S st.cer ≤ φ) :
    IsQueryBoundP ((simulateQ (realImpl S h lpk lsk) oa).run st >>= K)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) (qH + 16 * nC + φ) := by
  induction oa using OracleComp.inductionOn generalizing qH nC φ st with
  | pure a =>
    rw [simulateQ_pure]
    change IsQueryBoundP (pure (a, st) >>= K) _ _
    rw [pure_bind]
    exact (hK (a, st) φ hφ).mono (by omega)
  | query_bind t k ih =>
    rw [isQueryBoundP_query_bind_iff] at hH hC
    rcases t with w | q | ⟨n, q⟩
    · -- an oracle of the world
      rw [realImpl_run_world, bind_assoc, isQueryBoundP_query_bind_iff]
      have hC' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyStart S t = true) nC :=
        fun u => hC.2 u
      rcases w with i | t | hq
      · have hH' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) qH :=
          fun u => hH.2 u
        exact ⟨Or.inl Bool.false_ne_true, fun u => ih u (hH' u) (hC' u) st hφ⟩
      · have hH' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) qH :=
          fun u => hH.2 u
        exact ⟨Or.inl Bool.false_ne_true, fun u => ih u (hH' u) (hC' u) st hφ⟩
      · have hpos : 0 < qH := hH.1.resolve_left fun hn => hn rfl
        have hH' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) (qH - 1) :=
          fun u => hH.2 u
        refine ⟨Or.inr (by omega), fun u => ?_⟩
        change IsQueryBoundP _ _ (qH + 16 * nC + φ - 1)
        exact (ih u (hH' u) (hC' u) st hφ).mono (by omega)
    · -- a ceremony query
      rw [realImpl_run_cer, bind_assoc]
      have hH' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) qH :=
        fun u => hH.2 u
      obtain ⟨c, r, hc, hr, hcr⟩ := cerStep_hash_cost S h lpk lsk q (st.cer q.handle)
      have hrem : cerRemaining S (st.cer q.handle) ≤ φ := by
        have := (cerRemaining_le_potential S st.cer q.handle).trans hφ
        exact_mod_cast this
      -- the starts that remain after this query, and the charge it carries
      obtain ⟨nC', hnC', hk'⟩ : ∃ nC', cerCharge S q + 16 * nC' ≤ 16 * nC ∧
          ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyStart S t = true) nC' := by
        cases q with
        | start n cid group lpks =>
          have hpos : 0 < nC := hC.1.resolve_left fun hn => hn rfl
          exact ⟨nC - 1, by simp only [cerCharge]; omega, fun u => hC.2 u⟩
        | round2 n c' => exact ⟨nC, by simp [cerCharge], fun u => hC.2 u⟩
        | round3 n r' => exact ⟨nC, by simp [cerCharge], fun u => hC.2 u⟩
        | round4 n d => exact ⟨nC, by simp [cerCharge], fun u => hC.2 u⟩
        | round5 n t s => exact ⟨nC, by simp [cerCharge], fun u => hC.2 u⟩
      refine isQueryBoundP_bind_le hc (fun ac hac => ?_)
        (m := qH + 16 * nC' + (φ + r - cerRemaining S (st.cer q.handle))) (by omega)
      exact ih ac.1 (hH' ac.1) (hk' ac.1) _
        (cerPotential_update_le S st.cer q.handle ac.2 hφ (hr ac hac))
    · -- a signing query
      rw [realImpl_run_sign, bind_assoc]
      have hH' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyHash S t = true) qH :=
        fun u => hH.2 u
      have hC' : ∀ u, IsQueryBoundP (k u) (fun t => isCeremonyStart S t = true) nC :=
        fun u => hC.2 u
      refine isQueryBoundP_bind_le (signStep_hash_bound S h n q st) (fun p hp => ?_)
        (m := qH + 16 * nC + φ) (by omega)
      refine ih p.1 (hH' p.1) (hC' p.1) p.2 ?_
      rw [signStep_cer S h n q st hp]
      exact hφ

/-- The check of a forgery asks `H` no more than the potential of the final state: one query,
for the trial message, and only when the ceremony the adversary names has passed round 5. -/
theorem isForgery_hash_bound (st : HonestState S) (n : ℕ) (msg : S.Msg) (ctx : S.Ctx)
    (sig : S.Sig) (m : ℕ) (hm : cerPotential S st.cer ≤ m) :
    IsQueryBoundP (isForgery S st n msg ctx sig)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) m := by
  unfold isForgery
  split
  · rename_i cctx key hst
    have h1 : 1 ≤ m := by
      have := (cerRemaining_le_potential S st.cer n).trans hm
      rw [hst] at this
      exact_mod_cast this
    refine isQueryBoundP_bind_le (liftS_hash_bound S _) (fun _ _ => ?_) (m := 1) (by omega)
    refine isQueryBoundP_bind_le (trialMessage_hash_bound S cctx key.pk) (fun _ _ => ?_) (m := 0)
      (by omega)
    exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_pure _ _ _

/-- **The real game asks the hash of the ceremony at most `qH + 16 * nC` times** (`Proof/Plan.md`,
R1). For every adversary within its budgets, on every path of the real game the number of
queries to `H`, the adversary's and the honest party's together, is at most
`qH + honestHashQueries * nC`. The queries to the hash functions of the scheme are not
counted. -/
theorem realGame_hash_budget (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) :
    IsQueryBoundP (realGame S A)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true)
      (qH + honestHashQueries * nC) := by
  unfold realGame
  refine isQueryBoundP_bind_le (liftS_hash_bound S _) (fun x _ => ?_)
    (m := qH + 16 * nC + 0) (by simp [honestHashQueries])
  obtain ⟨lpk, lsk⟩ := x
  obtain ⟨hH, hC, -, -⟩ := hA lpk
  refine honest_run_hash_bound S A.honest lpk lsk _ ?_ (A.main lpk) hH hC (HonestState.init S) ?_
  · rintro ⟨⟨n, msg, ctx, sig⟩, st⟩ m hm
    exact isForgery_hash_bound S st n msg ctx sig m hm
  · simp [cerPotential, HonestState.init, cerRemaining]

end Group101Proof
