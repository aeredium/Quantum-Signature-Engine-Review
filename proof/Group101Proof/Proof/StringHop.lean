import Group101Proof.Proof.HopsAssembled

/-!
# The fourth hop: the commitment to the honest random string is 32 uniform bytes

`Proof/Plan.md`, sections 8.2 (F7, step 4) and 9.3. In the game after the third hop the honest
party of the guessed ceremony still draws its random string in the start step and commits to
it at once. The run from there to the round 2 query does not read the string
(`log_frame_string`). So that game is in the form of `hideRealC` with the string as the hidden
value (`pieceGame_eq_strReal`): its first stage is the game until the start query of the
guessed number with the context and the private value of the start step (`strStage`), its
second stage the run until the round 2 query, and its third stage all that follows in the game
after the third hop, as a computation from the table (`strE`). `deferred_hiding_cond` with the
input of the commitment to the string gives the hop (`string_hop`), at the cost
`(qH + 16 * nC) / 2^256`.

`stringGame S A i` is the game `G^4_i`: in the guessed ceremony the answer of the start query
is 32 uniform bytes; the random string is drawn at the round 2 query, and the table is then
given those bytes as its answer at the commitment input of the string.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-! ## The game after the third hop, from its first stage -/

/-- What follows the first stage in the game after the third hop: where that hop is taken, 32
uniform bytes as the answer of round 3, the run until the round 4 query, the piece, the write
into the table and the rest; elsewhere a private value and the rest of the game. -/
def pieceK (h : Party) (x : PrivSt S × WCache S) : ProbComp (LogRes S) :=
  match x.1 with
  | .inl d =>
    ($ᵗ B32 : ProbComp B32) >>= fun dc =>
      worldRun S (pieceD S h (Sum.inl d) dc) x.2 >>= fun w =>
        S.dealerPiece >>= fun p =>
          pieceE S h (Sum.inl d) w.1 p
            (w.2.cacheQuery (commitTPieceInput S h d.ctx d.rho p) dc)
  | .inr f => ($ᵗ B32 : ProbComp B32) >>= fun kh => Prod.fst <$> worldRun S (f kh) x.2

/-- The game after the third hop is its first stage followed by `pieceK`. -/
theorem pieceGame_eq (A : Adversary S) (i : ℕ) :
    pieceGame S A i = worldRun S (privA S A i) ∅ >>= pieceK S A.honest := by
  unfold pieceGame hideIdealC
  change worldRun S (privA S A i) ∅ >>= _ = _
  refine bind_congr fun z => ?_
  obtain ⟨x, c⟩ := z
  cases x with
  | inl d =>
    change (if true = true then _ else _) = _
    rw [ite_eq_left rfl]
    rfl
  | inr f =>
    change (if false = true then _ else _) = _
    rw [ite_eq_right Bool.false_ne_true]
    rfl

/-! ## The stages of the fourth hop -/

/-- **What the first stage of the fourth hop leaves where the hop is taken**: the key pair,
the start query of the guessed ceremony, its context, the private value, what the adversary
does with the answer, and the state and the list at the query for the commitment. -/
structure StrData where
  /-- The long-term public key. -/
  lpk : S.PK
  /-- The long-term private key. -/
  lsk : S.LSK
  /-- The handle of the guessed ceremony. -/
  n : ℕ
  /-- The ceremony identifier. -/
  cid : B32
  /-- The group label. -/
  group : S.Group
  /-- The long-term public keys given. -/
  lpks : Party → S.PK
  /-- The context of the ceremony. -/
  ctx : B64
  /-- The private value. -/
  k : B32
  /-- What the adversary does with the answer of the start query. -/
  kAdv : Option B32 → AdvProg S
  /-- The state at the start query. -/
  s0 : LogState S
  /-- The list after the query for the context. -/
  l : HLog S

/-- What the first stage leaves: the data of the hop, or the rest of the game. -/
abbrev StrSt : Type := StrData S ⊕ OracleComp (World S) (LogRes S)

/-- **The first stage of the fourth hop**, from a state of the game with the list: the run
until the start query of number `i`; if it opens a ceremony, the context and the private value
of the start step. -/
def strStage (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (oa : AdvProg S)
    (s : LogState S) : OracleComp (World S) (StrSt S) :=
  runUntil (logImpl S h lpk lsk) (stopStart S i) oa s >>= fun z0 =>
    match startView S z0 with
    | some v =>
      (simulateQ (logW S h)
          (ceremonyContext S ⟨v.cid, v.group, Function.update v.lpks h lpk⟩)).run z0.2.log >>=
        fun a => (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun k =>
          pure (Sum.inl ⟨lpk, lsk, v.n, v.cid, v.group, v.lpks, a.1, k, v.k, z0.2, a.2⟩)
    | none => pure (Sum.inr (logTail S h lpk lsk z0))

/-- The first stage of the fourth hop, from the start of the game. -/
def strA (A : Adversary S) (i : ℕ) : OracleComp (World S) (StrSt S) :=
  (simulateQ (logW S A.honest) (liftS S S.mldsa.keygen)).run [] >>= fun kp =>
    strStage S A.honest kp.1.1 kp.1.2 i (A.main kp.1.1) (LogState.init S kp.2)

/-- The round 2 and round 3 queries of the ceremony `n`. -/
def stop23 (n : ℕ) (t : (World S + honestSpec S).Domain) : Bool :=
  isRound2 S n t || isRound3 S n t

/-- The state after the start step of the guessed ceremony, with a random string and a
commitment. -/
def strState (h : Party) (d : StrData S) (r c : B32) : LogState S :=
  afterStartState S h d.lpk d.n d.cid d.group d.lpks d.s0 d.ctx d.k r c d.l

/-- The context of the hop. -/
def strCtx : StrSt S → B64
  | .inl d => d.ctx
  | .inr _ => default

/-- The second stage of the fourth hop: the run from the answer of the start query until the
round 2 query of the guessed ceremony (or its round 3 query, if that comes first). -/
def strD (h : Party) : StrSt S → B32 → OracleComp (World S) (Option (LogStop S))
  | .inl d, c =>
    some <$> runUntil (logImpl S h d.lpk d.lsk) (fun t _ => stop23 S d.n t) (d.kAdv (some c))
      (strState S h d default c)
  | .inr _, _ => pure none

/-- The third stage of the fourth hop: the string is put into the state, the run goes on until
the round 3 query, and the game after the third hop follows from there, from the table as it
stands. -/
def strE (h : Party) : StrSt S → Option (LogStop S) → B32 → WCache S → ProbComp (LogRes S)
  | .inl d, some z, r, c =>
    worldRun S (runOn (logImpl S h d.lpk d.lsk) (fun t _ => isRound3 S d.n t)
        (z.1, mapLog S d.n (setString S r) z.2) >>= atRound3 S h d.lpk d.lsk d.n) c >>=
      pieceK S h
  | _, _, _, _ => pure (noRes S)

/-- The runs in which the fourth hop is not taken. -/
def strElse : StrSt S → WCache S → ProbComp (LogRes S)
  | .inr f, c => ($ᵗ B32 : ProbComp B32) >>= fun _ => Prod.fst <$> worldRun S f c
  | .inl _, _ => pure (noRes S)

/-- What follows the first stage of the fourth hop in the game after the third hop. -/
def strK (h : Party) (x : StrSt S × WCache S) : ProbComp (LogRes S) :=
  match x.1 with
  | .inl d =>
    ($ᵗ B32 : ProbComp B32) >>= fun r =>
      worldRun S ((liftM ((World S).query (Sum.inr (Sum.inr (.commitR d.ctx h r)))) :
          OracleComp (World S) B32) >>= fun c => strD S h (Sum.inl d) c) x.2 >>= fun w =>
        strE S h (Sum.inl d) w.1 r w.2
  | .inr f => strElse S (Sum.inr f) x.2

/-- **The game after the third hop, in the form of the fourth hop.** -/
def strReal (A : Adversary S) (i : ℕ) : ProbComp (LogRes S) :=
  hideRealC (spec := S.roSpec + cerSpec S)
    (fun s r => commitRInput S A.honest (strCtx S s) r) (fun _ _ (y : B32) => y)
    (fun _ => ($ᵗ B32 : ProbComp B32)) (strA S A i) Sum.isLeft (strD S A.honest)
    (strE S A.honest) (strElse S) ∅

/-- **The game after the fourth hop** (the game `G^4_i` of the plan): in the ceremony opened by
the start query of number `i`, the answer of the start query is 32 uniform bytes; the honest
random string is drawn at the round 2 query, and the table is then given those bytes as its
answer at the commitment input of the string. -/
def stringGame (A : Adversary S) (i : ℕ) : ProbComp (LogRes S) :=
  hideIdealC (spec := S.roSpec + cerSpec S)
    (fun s r => commitRInput S A.honest (strCtx S s) r) (fun _ _ (c : B32) => c)
    (fun _ => ($ᵗ B32 : ProbComp B32)) (fun _ => ($ᵗ B32 : ProbComp B32)) (strA S A i)
    Sum.isLeft (strD S A.honest) (strE S A.honest) (strElse S) ∅

/-- The form of the fourth hop is its first stage followed by `strK`. -/
theorem strReal_eq (A : Adversary S) (i : ℕ) :
    strReal S A i = worldRun S (strA S A i) ∅ >>= strK S A.honest := by
  unfold strReal hideRealC
  change worldRun S (strA S A i) ∅ >>= _ = _
  refine bind_congr fun z => ?_
  obtain ⟨x, c⟩ := z
  cases x with
  | inl d =>
    change (if true = true then _ else _) = _
    rw [ite_eq_left rfl]
    rfl
  | inr f =>
    change (if false = true then _ else _) = _
    rw [ite_eq_right Bool.false_ne_true]
    rfl

/-! ## The game after the third hop is in the form of the fourth hop -/

/-- The honest party's own commitment to its random string is not written to the list. -/
theorem logPush_commitR_own (h : Party) (ctx : B64) (r u : B32) (l : HLog S) :
    logPush S h (Sum.inr (Sum.inr (.commitR ctx h r))) u l = l := by
  simp [logPush, logged]

/-- The random string and its commitment, with the list: a draw and one query, and the list
stays as it is. -/
theorem logW_stringAndCommit (h : Party) (ctx : B64) (l : HLog S) :
    (simulateQ (logW S h) (stringAndCommit S h ctx)).run l =
      (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun r =>
        (liftM ((World S).query (Sum.inr (Sum.inr (.commitR ctx h r)))) :
            OracleComp (World S) B32) >>= fun c => pure ((r, c), l) := by
  unfold stringAndCommit
  refine (logW_run_liftM_bind S h _ _ _).trans (bind_congr fun r => ?_)
  refine (logW_run_bind S h _ _ _).trans ?_
  refine (congrArg (· >>= _) (logW_run_hashH S h (.commitR ctx h r) l)).trans ?_
  refine (bind_assoc _ _ _).trans (bind_congr fun c => ?_)
  refine (pure_bind _ _).trans ?_
  exact congrArg (fun l' => (pure ((r, c), l') : OracleComp (World S) ((B32 × B32) × HLog S)))
    (logPush_commitR_own S h ctx r c l)

/-- Putting another random string into the state after the start step. -/
theorem afterStartState_setString (h : Party) (lpk : S.PK) (n : ℕ) (cid : B32)
    (group : S.Group) (lpks : Party → S.PK) (s0 : LogState S)
    (hs : s0.hon.cer n = CerState.idle) (ctx : B64) (k r r' c : B32) (l : HLog S) :
    mapLog S n (setString S r') (afterStartState S h lpk n cid group lpks s0 ctx k r c l) =
      afterStartState S h lpk n cid group lpks s0 ctx k r' c l := by
  unfold afterStartState
  rw [← logAfter_mapLog S h n (setString S r') (setString_rank S r'),
    mapLog_of_fixed S n (setString S r') s0 (by rw [hs]; rfl)]
  congr 1
  unfold mapCer
  simp [Function.update_self, Function.update_idem, setString]

/-- After the start step round 1 is sent in the ceremony. -/
theorem afterStartState_rank (h : Party) (lpk : S.PK) (n : ℕ) (cid : B32) (group : S.Group)
    (lpks : Party → S.PK) (s0 : LogState S) (ctx : B64) (k r c : B32) (l : HLog S) :
    1 ≤ cerRank S ((afterStartState S h lpk n cid group lpks s0 ctx k r c l).hon.cer n) := by
  unfold afterStartState
  rw [logAfter_hon]
  simp [cerRank]

/-- **The answer to the start query of the guessed ceremony and the run until its round 3
query, cut at the round 2 query**: the context, the private value, the random string and its
commitment; the run until the round 2 query (or the round 3 query) from the state with another
string in the place of the honest one; then the string is put in and the run goes on until the
round 3 query. -/
theorem start_then_eq (h : Party) (lpk : S.PK) (lsk : S.LSK) (v : StartView S)
    (s0 : LogState S) (hs : s0.hon.cer v.n = CerState.idle) {γ : Type}
    (K : LogStop S → OracleComp (World S) γ) :
    ((logImpl S h lpk lsk (Sum.inr (Sum.inl (.start v.n v.cid v.group v.lpks)))).run s0 >>=
        fun w => runUntil (logImpl S h lpk lsk) (fun t _ => isRound3 S v.n t) (v.k w.1) w.2 >>=
          K) =
      (simulateQ (logW S h)
          (ceremonyContext S ⟨v.cid, v.group, Function.update v.lpks h lpk⟩)).run s0.log >>=
        fun a => (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun k =>
          (liftM ($ᵗ B32 : ProbComp B32) : OracleComp (World S) B32) >>= fun r =>
            (liftM ((World S).query (Sum.inr (Sum.inr (.commitR a.1 h r)))) :
                OracleComp (World S) B32) >>= fun c =>
              runUntil (logImpl S h lpk lsk) (fun t _ => stop23 S v.n t) (v.k (some c))
                  (afterStartState S h lpk v.n v.cid v.group v.lpks s0 a.1 k default c a.2) >>=
                fun z =>
                  runOn (logImpl S h lpk lsk) (fun t _ => isRound3 S v.n t)
                      (z.1, mapLog S v.n (setString S r) z.2) >>= K := by
  rw [logImpl_start_idle S h lpk lsk v.n v.cid v.group v.lpks s0 hs]
  refine (bind_assoc _ _ _).trans (bind_congr fun a => ?_)
  refine (bind_assoc _ _ _).trans (bind_congr fun k => ?_)
  refine (bind_assoc _ _ _).trans ?_
  refine (congrArg (· >>= _) (logW_stringAndCommit S h a.1 a.2)).trans ?_
  refine (bind_assoc _ _ _).trans (bind_congr fun r => ?_)
  refine (bind_assoc _ _ _).trans (bind_congr fun c => ?_)
  refine (pure_bind _ _).trans ?_
  refine (pure_bind _ _).trans ?_
  change runUntil (logImpl S h lpk lsk) (fun t _ => isRound3 S v.n t) (v.k (some c))
      (afterStartState S h lpk v.n v.cid v.group v.lpks s0 a.1 k r c a.2) >>= K = _
  rw [runUntil_then (logImpl S h lpk lsk) (fun t _ => isRound3 S v.n t)
      (fun t _ => stop23 S v.n t) (fun t _ ht => by simp [stop23, ht]),
    ← afterStartState_setString S h lpk v.n v.cid v.group v.lpks s0 hs a.1 k default r c a.2,
    log_frame_string S h lpk lsk v.n r (stop23 S v.n)
      (fun c' => by simp [stop23, isRound2]) _ _
      (afterStartState_rank S h lpk v.n v.cid v.group v.lpks s0 a.1 k default c a.2),
    bind_map_left, bind_assoc]

/-- **From any state, the first stage of the first hop followed by the game after the third
hop is the first stage of the fourth hop followed by `strK`.** -/
theorem strStage_eq (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (oa : AdvProg S)
    (s : LogState S) (c : WCache S) :
    worldRun S (privStage S h lpk lsk i oa s) c >>= pieceK S h =
      worldRun S (strStage S h lpk lsk i oa s) c >>= strK S h := by
  unfold privStage strStage
  rw [worldRun_bind, worldRun_bind, bind_assoc, bind_assoc]
  refine bind_congr fun z0 => ?_
  rcases hv : startView S z0.1 with _ | v
  · rfl
  · obtain ⟨hz, hs⟩ := startView_some S hv
    obtain ⟨⟨st, s0⟩, c0⟩ := z0
    simp only at hz hs ⊢
    subst hz
    rw [start_then_eq S h lpk lsk v s0 hs]
    simp only [worldRun_bind, worldRun_liftM, worldRun_pure, worldRun_map, bind_assoc,
      bind_map_left, pure_bind, strK, strD, strE, strState]

/-- **The game after the third hop is the game in the form of the fourth hop.** -/
theorem pieceGame_eq_strReal (A : Adversary S) (i : ℕ) :
    pieceGame S A i = strReal S A i := by
  rw [pieceGame_eq, strReal_eq]
  unfold privA strA
  rw [worldRun_bind, worldRun_bind, bind_assoc, bind_assoc]
  refine bind_congr fun kz => ?_
  exact strStage_eq S A.honest kz.1.1.1 kz.1.1.2 i (A.main kz.1.1.1) (LogState.init S kz.1.2) kz.2

/-! ## The budget of the two stages -/

/-- What follows the first stage in the budget of the fourth hop: a draw `u` in the place of
the commitment, and the second stage, with any function `ρ` of what the two stages left. -/
def strT (h : Party) (u : ProbComp B32) {γ : Type} (ρ : StrSt S → Option (LogStop S) → γ)
    (s : StrSt S) : OracleComp (World S) γ :=
  (liftM u : OracleComp (World S) B32) >>= fun c => ρ s <$> strD S h s c

/-- **The first stage of the fourth hop and what follows it, within the budget**, from any
state. -/
theorem strStage_budget (h : Party) (u : ProbComp B32) {γ : Type}
    (ρ : StrSt S → Option (LogStop S) → γ) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)
    (oa : AdvProg S) {qH nC φ : ℕ}
    (hH : IsQueryBoundP oa (fun t => isCeremonyHash S t = true) qH)
    (hC : IsQueryBoundP oa (fun t => isCeremonyStart S t = true) nC)
    (s : LogState S) (hφ : cerPotential S s.hon.cer ≤ φ) :
    IsQueryBoundP (strStage S h lpk lsk i oa s >>= strT S h u ρ)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true) (qH + 16 * nC + φ) := by
  unfold strStage
  rw [bind_assoc]
  refine log_runUntil_hash_bound S h lpk lsk (stopStart S i) _
    (fun z0 m qH' nC' φ' hφ' hSB hm => ?_) oa hH hC s hφ
  rcases hv : startView S z0 with _ | v
  · rw [pure_bind]
    unfold strT
    refine isQueryBoundP_bind_le (liftP_hash_bound S u) (fun c _ => ?_) (m := m) (by omega)
    rw [isQueryBoundP_map_iff]
    exact isQueryBoundP_pure _ _ _
  · obtain ⟨hz, hs⟩ := startView_some S hv
    obtain ⟨st, s0⟩ := z0
    simp only at hz hs hφ' hSB ⊢
    subst hz
    obtain ⟨hH1, hC1⟩ := hSB
    have hH' : ∀ x, IsQueryBoundP (v.k x) (fun t => isCeremonyHash S t = true) qH' := hH1.2
    have hpos : 0 < nC' := hC1.1.resolve_left fun hn => hn rfl
    have hC' : ∀ x, IsQueryBoundP (v.k x) (fun t => isCeremonyStart S t = true) (nC' - 1) :=
      hC1.2
    rw [bind_assoc]
    refine isQueryBoundP_bind_le
      (logW_run_bound S h _ _ (ceremonyContext_hash_bound S _) _) (fun a _ => ?_)
      (m := m - 1) (by omega)
    rw [bind_assoc]
    refine isQueryBoundP_bind_le (liftP_hash_bound S ($ᵗ B32 : ProbComp B32)) (fun k _ => ?_)
      (m := m - 1) (by omega)
    rw [pure_bind]
    unfold strT
    refine isQueryBoundP_bind_le (liftP_hash_bound S u) (fun c _ => ?_) (m := m - 1) (by omega)
    rw [isQueryBoundP_map_iff]
    change IsQueryBoundP (some <$> runUntil (logImpl S h lpk lsk) (fun t _ => stop23 S v.n t)
      (v.k (some c)) (afterStartState S h lpk v.n v.cid v.group v.lpks s0 a.1 k default c a.2))
      _ _
    rw [isQueryBoundP_map_iff]
    have hpot : cerPotential S (afterStartState S h lpk v.n v.cid v.group v.lpks s0 a.1 k
        default c a.2).hon.cer ≤ ((φ' + 14 - 0 : ℕ) : ℝ≥0∞) := by
      unfold afterStartState
      rw [logAfter_hon]
      have key := cerPotential_update_le S s0.hon.cer v.n
        (.sent1 (Function.update v.lpks h lpk) a.1 k default c) hφ' (r := 14)
        (by simp [cerRemaining])
      rw [hs] at key
      exact key
    exact (log_runUntil_alone S h lpk lsk _ _ (hH' _) (hC' _) _ hpot).mono (by omega)

/-- **The two stages of the fourth hop ask `H` at most `qH + 16 * nC` times.** -/
theorem strA_budget (A : Adversary S) {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO)
    (i : ℕ) (u : ProbComp B32) {γ : Type} (ρ : StrSt S → Option (LogStop S) → γ) :
    IsQueryBoundP (strA S A i >>= strT S A.honest u ρ)
      (fun t => Sum.elim (fun _ => false) (cerCounted S) t = true)
      (qH + honestHashQueries * nC) := by
  unfold strA
  rw [bind_assoc]
  refine isQueryBoundP_bind_le (logW_run_bound S A.honest _ _ (liftS_hash_bound S _) [])
    (fun kp _ => ?_) (m := qH + 16 * nC + 0) (by simp [honestHashQueries])
  refine strStage_budget S A.honest u ρ kp.1.1 kp.1.2 i (A.main kp.1.1) (hA kp.1.1).1
    (hA kp.1.1).2.1 (LogState.init S kp.2) ?_
  simp [cerPotential, LogState.init, HonestState.init, cerRemaining]

/-! ## The hop -/

/-- **The fourth hop.** For every adversary within its budgets, every number `i` and every
event `P` of what the game returns: the probability of `P` in the game after the third hop is
at most its probability in the game in which the commitment to the honest random string of the
guessed ceremony is 32 uniform bytes, plus `(qH + 16 * nC) / 2^256`. -/
theorem string_hop (A : Adversary S) {qH nC qS qRO : ℕ} (hA : A.Bounded qH nC qS qRO)
    (i : ℕ) (P : LogRes S → Prop) :
    Pr{let a ← pieceGame S A i}[P a] ≤
      Pr{let a ← stringGame S A i}[P a] +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ := by
  rw [pieceGame_eq_strReal]
  exact (deferred_hiding_cond (spec := S.roSpec + cerSpec S) (cerCounted S)
    (fun s r => commitRInput S A.honest (strCtx S s) r) (fun _ _ => rfl)
    (fun _ => ($ᵗ B32 : ProbComp B32)) _
    (fun s t => commitRInput_guess S A.honest (strCtx S s) t)
    (fun _ _ (y : B32) => y) (fun _ _ (c : B32) => c) (fun _ => ($ᵗ B32 : ProbComp B32))
    (fun _ _ => by
      change ((fun y : B32 => y) <$> ($ᵗ B32 : ProbComp B32)) =ᵈ ($ᵗ B32 : ProbComp B32)
      rw [id_map']) (fun _ _ _ => rfl) (strA S A i) Sum.isLeft (strD S A.honest)
    (strA_budget S A hA i ($ᵗ B32 : ProbComp B32) (fun s _ => s)) (strE S A.honest) (strElse S) ∅
    (fun _ _ => rfl) P).1

/-- **The first four hops together.** For every adversary within its budgets, under the law of
the seed of a piece, every number `i` and every event `P` of what the game returns:
`Pr[P in the game with the list] ≤ Pr[P in G^4_i] + 2 * (Q / 2^256) + Q * partialKeyGuess S`,
with `Q = qH + 16 * nC`. -/
theorem logGame_le_stringGame (hlaw : SeedPieceLaw S) (A : Adversary S) {qH nC qS qRO : ℕ}
    (hA : A.Bounded qH nC qS qRO) (i : ℕ) (P : LogRes S → Prop) :
    Pr{let z ← worldRun S (logGame S A) ∅}[P z.1] ≤
      Pr{let a ← stringGame S A i}[P a] +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * partialKeyGuess S +
        ((qH + honestHashQueries * nC : ℕ) : ℝ≥0∞) * (2 ^ 256 : ℝ≥0∞)⁻¹ :=
  (logGame_le_pieceGame S hlaw A hA i P).trans
    (add_le_add (add_le_add (string_hop S A hA i P) le_rfl) le_rfl)

end Group101Proof
