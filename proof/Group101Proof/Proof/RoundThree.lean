import Group101Proof.Proof.StartResample

/-!
# The end of the game with the list, and its round 3 spelled out

`Proof/Plan.md`, section 9.3. The first hop is taken at the one query of the honest party that
reads its private value: the seed of its piece, asked in round 3 after the check of the
commitments and after the matrix seed. Here the rest of the game from a stopped run is given a
name (`logEnd`, `logTail`), and the rest of the game from a round 3 query of a ceremony in
which round 2 was answered is spelled out up to and from that query (`round3_tail`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-- What the adversary returns: a handle, a message, a context string and a signature. -/
abbrev AdvOut : Type := ℕ × S.Msg × S.Ctx × S.Sig

/-- A program of the adversary. -/
abbrev AdvProg : Type := OracleComp (World S + honestSpec S) (AdvOut S)

/-- Where a run of the adversary in the game with the list stands when it stops. -/
abbrev LogStop : Type := Stopped (World S + honestSpec S) (AdvOut S) × LogState S

/-- What the game with the list returns: whether the output is a forgery, the handle named,
and the final state. -/
abbrev LogRes : Type := Bool × ℕ × LogState S

/-- **The end of the game with the list**: the check of the forgery, with the list. -/
def logEnd (h : Party) (z : AdvOut S × LogState S) : OracleComp (World S) (LogRes S) :=
  (simulateQ (logW S h) (isForgery S z.2.hon z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2)).run z.2.log >>=
    fun w => pure (w.1, z.1.1, ({ z.2 with log := w.2 } : LogState S))

/-- **The rest of the game from a stopped run**: the run is taken up again and ended. -/
def logTail (h : Party) (lpk : S.PK) (lsk : S.LSK) (z : LogStop S) :
    OracleComp (World S) (LogRes S) :=
  resume (logImpl S h lpk lsk) z >>= logEnd S h

/-- The game with the list is key generation, the run of the adversary, and the end. -/
theorem logGame_eq (A : Adversary S) :
    logGame S A =
      (simulateQ (logW S A.honest) (liftS S S.mldsa.keygen)).run [] >>= fun kp =>
        (simulateQ (logImpl S A.honest kp.1.1 kp.1.2) (A.main kp.1.1)).run
          (LogState.init S kp.2) >>= logEnd S A.honest := rfl

/-- A run of the adversary to its end, then the end of the game, is the run cut by any rule
followed by the rest of the game. -/
theorem run_logEnd_eq_cut (h : Party) (lpk : S.PK) (lsk : S.LSK)
    (stop : (World S + honestSpec S).Domain → LogState S → Bool) (oa : AdvProg S)
    (s : LogState S) :
    (simulateQ (logImpl S h lpk lsk) oa).run s >>= logEnd S h =
      runUntil (logImpl S h lpk lsk) stop oa s >>= logTail S h lpk lsk := by
  rw [log_cut S h lpk lsk stop oa s, bind_assoc]
  rfl

/-- The state with the ceremony `n` put at `cs` and the list `l`. -/
def setCer (s : LogState S) (n : ℕ) (cs : CerState S) (l : HLog S) : LogState S :=
  ⟨⟨Function.update s.hon.cer n cs, s.hon.sign⟩, s.sr, l, s.vals⟩

/-- Putting a ceremony at a state forgets a map applied to that ceremony before. -/
theorem setCer_mapLog (s : LogState S) (n : ℕ) (φ : CerState S → CerState S) (cs : CerState S)
    (l : HLog S) : setCer S (mapLog S n φ s) n cs l = setCer S s n cs l := by
  unfold setCer mapLog mapCer
  simp [Function.update_idem]

/-- Where a ceremony stands after round 3: round 3 sent, or a fault. -/
def afterRound3 (lpks : Party → S.PK) (ctx : B64) (c r : Party → B32) :
    Option (Round3Out S) → CerState S
  | some o => .sent3 lpks ctx c r o
  | none => .failed

/-- **The answer to a round 3 query of a ceremony in which round 2 was answered, with the
list**: the honest party's round 3, then the answer and the state. -/
theorem logImpl_round3_sent2 (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (r' : Party → B32) (s : LogState S) (lpks : Party → S.PK) (ctx : B64) (k rOwn : B32)
    (c : Party → B32) (hs : s.hon.cer n = CerState.sent2 lpks ctx k rOwn c) :
    (logImpl S h lpk lsk (Sum.inr (Sum.inl (.round3 n r')))).run s =
      (simulateQ (logW S h) (round3 S ctx h k c (Function.update r' h rOwn))).run s.log >>=
        fun o => pure (o.1.map (fun x => x.d),
          setCer S s n (afterRound3 S lpks ctx c (Function.update r' h rOwn) o.1) o.2) := by
  have hX : (realImpl S h lpk lsk (Sum.inr (Sum.inl (.round3 n r')))).run s.hon =
      round3 S ctx h k c (Function.update r' h rOwn) >>= fun o =>
        pure (o.map (fun x => x.d), ⟨Function.update s.hon.cer n
          (afterRound3 S lpks ctx c (Function.update r' h rOwn) o), s.hon.sign⟩) := by
    rw [realImpl_apply_cer]
    simp only [CerQuery.handle]
    rw [hs]
    simp only [cerStep]
    refine (bind_assoc _ _ _).trans (bind_congr fun o => ?_)
    cases o <;> exact pure_bind _ _
  rw [logImpl_apply, hX]
  refine (congrArg (· >>= _) (logW_run_bind S h _ _ _)).trans ?_
  refine (bind_assoc _ _ _).trans (bind_congr fun o => ?_)
  rfl

/-- **The honest party's round 3, with the list, spelled out**: the check of the commitments;
then, when they open, the matrix seed, the seed of the piece (which is not written to the
list) and the commitment to the partial public key. -/
theorem logW_round3 (h : Party) (ctx : B64) (k : B32) (c r : Party → B32) (l : HLog S) :
    (simulateQ (logW S h) (round3 S ctx h k c r)).run l =
      (simulateQ (logW S h) (commitROpens S ctx c r)).run l >>= fun ok =>
        if ok.1 = true then
          (simulateQ (logW S h) (hRho S ctx r)).run ok.2 >>= fun rho =>
            (liftM ((World S).query (Sum.inr (Sum.inr (.keygen ctx h k r)))) :
                OracleComp (World S) B64) >>= fun seed =>
              (simulateQ (logW S h)
                  (hCommitT S ctx h (S.partialKey rho.1 (S.expandPiece seed)))).run rho.2 >>=
                fun d => pure (some ⟨rho.1, S.expandPiece seed,
                  S.partialKey rho.1 (S.expandPiece seed), d.1⟩, d.2)
        else pure (none, ok.2) := by
  unfold round3
  refine (logW_run_bind S h _ _ _).trans (bind_congr fun ok => ?_)
  obtain ⟨b, l1⟩ := ok
  cases b
  · rfl
  · change (simulateQ (logW S h) (hRho S ctx r >>= _)).run l1 = _
    rw [ite_eq_left rfl]
    refine (logW_run_bind S h _ _ _).trans (bind_congr fun rho => ?_)
    change (simulateQ (logW S h)
      ((liftM ((World S).query (Sum.inr (Sum.inr (.keygen ctx h k r)))) :
        OracleComp (World S) _) >>= _)).run rho.2 = _
    refine (simulateQ_run_query_bind (logW S h) (Sum.inr (Sum.inr (.keygen ctx h k r))) _
      rho.2).trans ?_
    refine (congrArg (· >>= _) (logW_apply S h _ _)).trans ?_
    refine (bind_assoc _ _ _).trans (bind_congr fun seed => ?_)
    refine (pure_bind _ _).trans ?_
    change (simulateQ (logW S h)
      (hCommitT S ctx h (S.partialKey rho.1 (S.expandPiece seed)) >>= _)).run rho.2 = _
    refine (logW_run_bind S h _ _ _).trans (bind_congr fun d => ?_)
    rfl

/-- **What the first stage of the first hop leaves where the hop is taken**: the key pair, the
handle of the guessed ceremony, what the honest party holds of it (with the three random
strings and the matrix seed), what the adversary does with the answer of round 3, and the
state at the query of the seed of the piece. -/
structure PrivData where
  /-- The long-term public key. -/
  lpk : S.PK
  /-- The long-term private key. -/
  lsk : S.LSK
  /-- The handle of the guessed ceremony. -/
  n : ℕ
  /-- The long-term public keys of the ceremony. -/
  lpks : Party → S.PK
  /-- The context of the ceremony. -/
  ctx : B64
  /-- The three commitments to the random strings. -/
  c : Party → B32
  /-- The three random strings, the honest party's own in its place. -/
  r : Party → B32
  /-- The matrix seed. -/
  rho : B32
  /-- What the adversary does with the answer of round 3. -/
  k : Option B32 → AdvProg S
  /-- The state at the query of the seed of the piece. -/
  s : LogState S

/-- **The rest of the game from the seed of the piece**: the piece, its partial public key and
the commitment to it; the answer of round 3; the run of the adversary to its end; and the end
of the game. -/
def hopD (h : Party) (d : PrivData S) (seed : B64) : OracleComp (World S) (LogRes S) :=
  (simulateQ (logW S h)
      (hCommitT S d.ctx h (S.partialKey d.rho (S.expandPiece seed)))).run d.s.log >>= fun dd =>
    (simulateQ (logImpl S h d.lpk d.lsk) (d.k (some dd.1))).run
        (setCer S d.s d.n (.sent3 d.lpks d.ctx d.c d.r
          ⟨d.rho, S.expandPiece seed, S.partialKey d.rho (S.expandPiece seed), dd.1⟩) dd.2) >>=
      logEnd S h

/-- The rest of the game after a round 3 in which a commitment did not open. -/
def failCont (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (k : Option B32 → AdvProg S)
    (s : LogState S) (l : HLog S) : OracleComp (World S) (LogRes S) :=
  (simulateQ (logImpl S h lpk lsk) (k none)).run (setCer S s n .failed l) >>= logEnd S h

/-- **The rest of the game from a round 3 query of a ceremony in which round 2 was answered,
with a private value `kh` put into the state**: the check of the commitments; when they open,
the matrix seed, the query for the seed of the piece at the input that holds `kh`, and the
rest from that seed; when they do not, the rest after the fault. -/
theorem round3_tail (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (r' : Party → B32)
    (k' : Option B32 → AdvProg S) (s2 : LogState S) (lpks : Party → S.PK) (ctx : B64)
    (kOld rOwn : B32) (c : Party → B32)
    (hs : s2.hon.cer n = CerState.sent2 lpks ctx kOld rOwn c) (kh : B32) :
    logTail S h lpk lsk
        ((Sum.inr ⟨Sum.inr (Sum.inl (.round3 n r')), k'⟩ :
          Stopped (World S + honestSpec S) (AdvOut S)), mapLog S n (setPrivate S kh) s2) =
      (simulateQ (logW S h) (commitROpens S ctx c (Function.update r' h rOwn))).run s2.log >>=
        fun ok =>
          if ok.1 = true then
            (simulateQ (logW S h) (hRho S ctx (Function.update r' h rOwn))).run ok.2 >>=
              fun rho =>
                (liftM ((World S).query
                    (Sum.inr (Sum.inr (.keygen ctx h kh (Function.update r' h rOwn))))) :
                  OracleComp (World S) B64) >>= fun seed =>
                  hopD S h ⟨lpk, lsk, n, lpks, ctx, c, Function.update r' h rOwn, rho.1, k',
                    { s2 with log := rho.2 }⟩ seed
          else failCont S h lpk lsk n k' s2 ok.2 := by
  have hs' : (mapLog S n (setPrivate S kh) s2).hon.cer n =
      CerState.sent2 lpks ctx kh rOwn c := by
    simp [mapLog, mapCer, hs, setPrivate]
  have e1 : logTail S h lpk lsk
        ((Sum.inr ⟨Sum.inr (Sum.inl (.round3 n r')), k'⟩ :
          Stopped (World S + honestSpec S) (AdvOut S)), mapLog S n (setPrivate S kh) s2) =
      (logImpl S h lpk lsk (Sum.inr (Sum.inl (.round3 n r')))).run
          (mapLog S n (setPrivate S kh) s2) >>= fun w =>
        (simulateQ (logImpl S h lpk lsk) (k' w.1)).run w.2 >>= logEnd S h := by
    unfold logTail
    refine (congrArg (· >>= _) (simulateQ_run_query_bind (logImpl S h lpk lsk)
      (Sum.inr (Sum.inl (.round3 n r'))) k' _)).trans ?_
    exact bind_assoc _ _ _
  rw [e1, logImpl_round3_sent2 S h lpk lsk n r' _ lpks ctx kh rOwn c hs', logW_round3]
  refine (bind_assoc _ _ _).trans ?_
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr fun ok => ?_
  obtain ⟨b, l1⟩ := ok
  cases b
  · refine (congrArg (· >>= _) (pure_bind _ _)).trans ?_
    refine (pure_bind _ _).trans ?_
    unfold failCont
    rw [← setCer_mapLog S s2 n (setPrivate S kh)]
    rfl
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    refine (bind_assoc _ _ _).trans (bind_congr fun rho => ?_)
    refine (bind_assoc _ _ _).trans (bind_congr fun seed => ?_)
    unfold hopD
    refine (bind_assoc _ _ _).trans (bind_congr fun d => ?_)
    refine (congrArg (· >>= _) (pure_bind _ _)).trans ?_
    refine (pure_bind _ _).trans ?_
    change _ = (simulateQ (logImpl S h lpk lsk) (k' (some d.1))).run
      (setCer S s2 n _ d.2) >>= logEnd S h
    rw [← setCer_mapLog S s2 n (setPrivate S kh)]
    rfl

end Group101Proof
