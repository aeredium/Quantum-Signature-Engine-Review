import Group101Proof.Sim.G2Stop
import Group101Proof.Sim.RefusedGame

/-!
# The distinguisher of the hop G2, and its two worlds as games

`Sim/Plan.md`, section 5, game G2, step 3 of the route by a bad state, and section 8, goal 5,
(d3). The distinguisher of the Module-LWE game of the secret randomness is handed the matrix
seed and a vector. It draws an attempt number `j` below `qS`, plays the game G2b with its
attempts counted, with the vector as the commitment of the first slot of the attempt number
`j`, stops at the `round2` of that attempt, and says whether the mark of `j` is set.

* `repl`, `openW`, `openV`, `opJ`: the first message of an attempt whose first slot has a
  commitment drawn by a given draw, and the first message that is that one for the attempt
  number `j` and the first message of G2b for every other. `opSpec_opJ`: it is a first
  message of the kind `OpSpec`, so the invariants of `Sim/G2Marks.lean`, the count of
  `Sim/G2Left.lean` and the stop of `Sim/G2Stop.lean` hold for its game;
* `runUntil_past`, `runUntil_aff`: a run that stops, against a handler in which a draw is
  left open and made at most once, depends on the filling in the one way (`Aff` of
  `Sim/Hole.lean`);
* `stopFrom`, `stopFrom_aff`, `stopFrom_lazy`: the game stopped, from a given matrix seed; a
  vector drawn at the first message of the attempt number `j` may be drawn before the game
  and handed in;
* `distRun`, `maskDist2`: the distinguisher. It is a program: it only samples, and it makes
  no query to the hash functions of the scheme;
* `maskMLWE2_true`, `maskMLWE2_false`: in the world of the masks it plays the game stopped in
  which the first slot of the attempt number `j` has the commitment of a fresh mask; in the
  uniform world, a uniform vector.

No hypothesis on the scheme is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-! ## A run that stops, with one draw left open -/

section Open

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α Δ : Type}

/-- **From a state beyond the open draw a run that stops does not depend on the filling.** -/
theorem runUntil_past (implF : ProbComp Δ → QueryImpl spec (StateT σ ProbComp))
    (stop : ι → σ → Bool) (past : σ → Prop)
    (hpast : ∀ X X' t s, past s → (implF X t).run s = (implF X' t).run s)
    (hkeep : ∀ X t s, past s → ∀ w ∈ support ((implF X t).run s), past w.2)
    (X X' : ProbComp Δ) (oa : OracleComp spec α) (s : σ) (hs : past s) :
    runUntil (implF X) stop oa s = runUntil (implF X') stop oa s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind t k ih =>
    rw [runUntil_query_bind, runUntil_query_bind, hpast X X' t s hs]
    by_cases hst : stop t s = true
    · rw [ite_eq_left hst, ite_eq_left hst]
    · rw [ite_eq_right hst, ite_eq_right hst]
      exact OracleComp.bind_congr_of_forall_mem_support _ fun w hw =>
        ih w.1 w.2 (hkeep X' t s hs w hw)

/-- **A run that stops, against a handler with one draw left open, depends on the filling in
the one way.** Away from the states beyond the open draw, a step either does not depend on
the filling, or it is the filling followed by a program, and then leads beyond the open
draw. -/
theorem runUntil_aff (implF : ProbComp Δ → QueryImpl spec (StateT σ ProbComp))
    (stop : ι → σ → Bool) (past : σ → Prop) (X0 : ProbComp Δ)
    (hpast : ∀ X X' t s, past s → (implF X t).run s = (implF X' t).run s)
    (hkeep : ∀ X t s, past s → ∀ w ∈ support ((implF X t).run s), past w.2)
    (hstep : ∀ t s, ¬past s → (∀ X X', (implF X t).run s = (implF X' t).run s) ∨
      ∃ R : Δ → ProbComp (spec.Range t × σ), (∀ X, (implF X t).run s = X >>= R) ∧
        ∀ d, ∀ w ∈ support (R d), past w.2)
    (oa : OracleComp spec α) (s : σ) (fin : Stopped spec α × σ → ProbComp Prop) :
    Aff (fun d : Δ => d) (fun X => prEvent (runUntil (implF X) stop oa s >>= fin)) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a =>
    refine (Aff.const (fin (Sum.inl a, s))).congr fun X => ?_
    rw [runUntil_pure, pure_bind]
  | query_bind t k ih =>
    by_cases hst : stop t s = true
    · refine (Aff.const (fin (Sum.inr ⟨t, k⟩, s))).congr fun X => ?_
      rw [runUntil_query_bind, ite_eq_left hst, pure_bind]
    · by_cases hp : past s
      · refine (Aff.const (runUntil (implF X0) stop
          ((liftM (spec.query t) : OracleComp spec _) >>= k) s >>= fin)).congr fun X => ?_
        rw [runUntil_past implF stop past hpast hkeep X X0 _ s hp]
      · rcases hstep t s hp with hind | ⟨R, hR, hRp⟩
        · refine (Aff.bind ((implF X0 t).run s)
            (fun X w => runUntil (implF X) stop (k w.1) w.2 >>= fin)
            (fun w => ih w.1 w.2)).congr fun X => ?_
          rw [runUntil_query_bind, ite_eq_right hst, hind X X0, bind_assoc]
        · refine (Aff.hole (N := fun d : Δ => d) (fun d => R d >>= fun w =>
            runUntil (implF X0) stop (k w.1) w.2 >>= fin)).congr fun X => ?_
          rw [runUntil_query_bind, ite_eq_right hst, hR X, bind_assoc, bind_assoc]
          refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun d _ => ?_
          refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun w hw => ?_
          rw [runUntil_past implF stop past hpast hkeep X X0 _ w.2 (hRp d w hw)]

end Open

variable {S : Scheme} (H : HashShape S)

/-! ## The first message with the commitment of the first slot replaced -/

/-- A family of vectors with the vector of the first slot replaced. -/
def repl (v : S.Rk) (w : Slot S → S.Rk) : Slot S → S.Rk := fun s => if s.val = 0 then v else w s

/-- **The first message of an attempt of G2b, for given masks and given commitments**: 32
bytes and a rest are drawn, and the answer made of them is kept at the input of the
commitments. -/
def openW (k : SimKey S) (sid : B32) (m : Slot S → S.Mask) (w : Slot S → S.Rk) (x : G2St H) :
    ProbComp (B32 × G2St H) :=
  ($ᵗ B32 : ProbComp B32) >>= fun c => ($ᵗ H.Rest : ProbComp H.Rest) >>= fun r =>
    pure (c, ({ x with
      kept := Function.update x.kept sid (some ⟨m, w, c⟩)
      pend := x.pend.cacheQuery (H.cmtIn k.tr k.h w) (H.cmtAns k.tr k.h w c r)
      bad := x.bad || (tabL x (H.cmtIn k.tr k.h w)).isSome } : G2St H))

/-- **The first message of an attempt whose first slot has a commitment drawn by `X`**: the
vector is drawn, then the masks; the commitments are those of the masks, with the vector in
the first slot. -/
def openV (X : ProbComp S.Rk) (k : SimKey S) (sid : B32) (x : G2St H) :
    ProbComp (B32 × G2St H) :=
  X >>= fun v => finMapM S.slots (fun _ => S.sampleMask) >>= fun m =>
    openW H k sid m (repl v fun s => S.commit k.rho (m s)) x

/-- **The first message that replaces the commitment of the first slot of the attempt number
`j`** and is the first message of G2b for every other attempt. -/
def opJ (j : ℕ) (X : ProbComp S.Rk) : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H) :=
  fun a => if a.n = j then openV H X else openCmt H false

theorem opJ_eq {j : ℕ} (X : ProbComp S.Rk) {a : G2Aux H} (h : a.n = j) :
    opJ H j X a = openV H X := ite_eq_left h

theorem opJ_of_ne {j : ℕ} (X : ProbComp S.Rk) {a : G2Aux H} (h : ¬a.n = j) :
    opJ H j X a = openCmt H false := ite_eq_right h

/-- It is a first message of the kind `OpSpec`. -/
theorem opSpec_opJ (j : ℕ) (X : ProbComp S.Rk) : OpSpec H (opJ H j X) := by
  intro a k sid x r hr
  by_cases h : a.n = j
  · rw [opJ_eq H X h] at hr
    unfold openV openW at hr
    obtain ⟨v, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
    obtain ⟨m, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
    obtain ⟨c, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
    obtain ⟨rr, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    refine ⟨⟨m, repl v fun s => S.commit k.rho (m s), c⟩,
      H.cmtAns k.tr k.h (repl v fun s => S.commit k.rho (m s)) c rr, ?_, ?_⟩ <;> rw [hr]
  · rw [opJ_of_ne H X h] at hr
    exact opSpec_openCmt H a k sid x r hr

/-! ## The steps of the handler in the filling of the open draw -/

/-- A step of the handler with the attempts counted, written out. -/
theorem implX_run (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (p : S.Piece) (t : (IdealSpec S).Domain) (s : (SimTrack S × G2St H) × G2Aux H) :
    (implX H op p t).run s =
      (fun w : (IdealSpec S).Range t × (SimTrack S × G2St H) =>
        (w.1, (w.2, auxUpd t s.1.2 w.1 w.2.2 s.2))) <$>
      (simRunImpl (sim2 (hash2 H false) (op s.2) (revealKept H) p) t).run s.1 := rfl

/-- A signing query against the handler with the attempts counted: the answer is that of the
signing query on the state, and what is beside the state is computed from it. -/
theorem implX_sign_mem (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (p : S.Piece) (q : SignQuery S) (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range (Sum.inr q) × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p (Sum.inr q)).run s)) :
    ∃ r ∈ support (signWith (baseOf H (hash2 H false)) (op s.2) (revealKept H) p q s.1.2),
      w.1 = r.1 ∧ w.2.2 = auxSign q s.1.2 (accepted q r.1) w.2.1.2 s.2 := by
  rw [implX_run, support_map] at hw
  obtain ⟨b, hb, rfl⟩ := hw
  rw [sim2_run_inr, support_map] at hb
  obtain ⟨c, hc, rfl⟩ := hb
  obtain ⟨r, hr, rfl⟩ := keepBad_mem _ s.1.2 c hc
  exact ⟨r, hr, rfl, rfl⟩

variable {H}

/-- A signing query never lowers the number of attempts. -/
theorem auxSign_n_ge (q : SignQuery S) (x y : G2St H) (ans : Bool) (a : G2Aux H) :
    a.n ≤ (auxSign q x ans y a).n := by
  cases q with
  | start sid msg ctx =>
    cases ans
    · exact le_refl _
    · exact Nat.le_succ _
  | next sid =>
    cases ans
    · exact le_of_eq (leave_frame a x sid).1.symm
    · change a.n ≤ (a.leave x sid).n + 1
      rw [(leave_frame a x sid).1]
      exact Nat.le_succ _
  | round2 sid cmt => exact le_refl _
  | round3 sid w => exact le_refl _
  | finish sid z => exact le_refl _

variable (H)

/-- A query of the adversary never lowers the number of attempts. -/
theorem implX_n_ge (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (p : S.Piece) (t : (IdealSpec S).Domain) (s : (SimTrack S × G2St H) × G2Aux H)
    (w : (IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H))
    (hw : w ∈ support ((implX H op p t).run s)) : s.2.n ≤ w.2.2.n := by
  rw [implX_run, support_map] at hw
  obtain ⟨b, -, rfl⟩ := hw
  rcases t with t | q
  · exact le_refl _
  · exact auxSign_n_ge q s.1.2 b.2.2 (accepted q b.1) s.2

/-- Beyond the attempt number `j` a step does not depend on the filling. -/
theorem implJ_past (j : ℕ) (p : S.Piece) (X X' : ProbComp S.Rk) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (hs : ¬s.2.n = j) :
    (implX H (opJ H j X) p t).run s = (implX H (opJ H j X') p t).run s := by
  rw [implX_run, implX_run, opJ_of_ne H X hs, opJ_of_ne H X' hs]

/-- A step of the form `keepBad`, written out. -/
theorem keepBad_run {α : Type} (m : G2St H → ProbComp (α × G2St H)) (x : G2St H) :
    (keepBad m).run x =
      (fun r : α × G2St H => (r.1, { r.2 with bad := x.bad || r.2.bad })) <$> m x := rfl

/-- **A signing query that starts the attempt number `j` is the filling followed by the query
with the value drawn**, when the query is the first message followed by a program. -/
theorem implJ_linear (j : ℕ) (p : S.Piece) (q : SignQuery S)
    (s : (SimTrack S × G2St H) × G2Aux H) (hn : s.2.n = j) (k : SimKey S) (sid : B32)
    (cont : B32 × G2St H → ProbComp ((signSpec S).Range q × G2St H))
    (hform : ∀ op, signWith (baseOf H (hash2 H false)) op (revealKept H) p q s.1.2 =
      op k sid s.1.2 >>= cont) (X : ProbComp S.Rk) :
    (implX H (opJ H j X) p (Sum.inr q)).run s =
      X >>= fun d => (implX H (opJ H j (pure d)) p (Sum.inr q)).run s := by
  have e : ∀ Y : ProbComp S.Rk, (implX H (opJ H j Y) p (Sum.inr q)).run s =
      (fun w : (IdealSpec S).Range (Sum.inr q) × (SimTrack S × G2St H) =>
        (w.1, (w.2, auxUpd (Sum.inr q) s.1.2 w.1 w.2.2 s.2))) <$>
        ((fun a : (signSpec S).Range q × G2St H => (a.1, (s.1.1.after q, a.2))) <$>
          ((fun r : (signSpec S).Range q × G2St H =>
            (r.1, ({ r.2 with bad := s.1.2.bad || r.2.bad } : G2St H))) <$>
            (openV H Y k sid s.1.2 >>= cont))) := fun Y => by
    rw [implX_run, sim2_run_inr, keepBad_run, opJ_eq H Y hn, hform]
  rw [e X, show (fun d => (implX H (opJ H j (pure d)) p (Sum.inr q)).run s) = _ from
    funext fun d => e (pure d)]
  unfold openV
  simp only [map_bind, bind_assoc, pure_bind]

/-- **The shape of a step in the filling**, from a state in which the attempt number `j` has
not started: either the step does not depend on the filling, or it is the filling followed by
the step with the value drawn, and then the attempt number `j` has started. -/
theorem implJ_step (j : ℕ) (p : S.Piece) (t : (IdealSpec S).Domain)
    (s : (SimTrack S × G2St H) × G2Aux H) (_ : ¬j < s.2.n) :
    (∀ X X', (implX H (opJ H j X) p t).run s = (implX H (opJ H j X') p t).run s) ∨
      ∃ R : S.Rk → ProbComp ((IdealSpec S).Range t × ((SimTrack S × G2St H) × G2Aux H)),
        (∀ X, (implX H (opJ H j X) p t).run s = X >>= R) ∧
          ∀ d, ∀ w ∈ support (R d), j < w.2.2.n := by
  by_cases hn : s.2.n = j
  swap
  · exact Or.inl fun X X' => implJ_past H j p X X' t s hn
  rcases t with t | q
  · refine Or.inl fun X X' => ?_
    rw [implX_run, implX_run, sim2_run_inl, sim2_run_inl]
  · cases q with
    | round2 sid cmt =>
      refine Or.inl fun X X' => ?_
      rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
      rfl
    | round3 sid w =>
      refine Or.inl fun X X' => ?_
      rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
      rfl
    | finish sid z =>
      refine Or.inl fun X X' => ?_
      rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run]
      rfl
    | start sid msg ctx =>
      by_cases hc : ∃ k, s.1.2.st.key = some k ∧ s.1.2.st.sess sid = none
      · obtain ⟨k, hk, hss⟩ := hc
        refine Or.inr ⟨fun d => (implX H (opJ H j (pure d)) p
          (Sum.inr (SignQuery.start sid msg ctx))).run s, fun X => ?_, fun d w hw => ?_⟩
        · exact implJ_linear H j p _ s hn k sid _
            (fun op => signWith_start_some _ op _ p sid msg ctx s.1.2 k hk hss) X
        · obtain ⟨r, hr, -, e2⟩ := implX_sign_mem H _ p _ s w hw
          rw [signWith_start_some _ _ _ p sid msg ctx s.1.2 k hk hss] at hr
          obtain ⟨r0, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
          have hr := mem_pure_eq hr
          rw [e2, hr]
          change j < s.2.n + 1
          omega
      · refine Or.inl fun X X' => ?_
        rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run,
          signWith_start_none _ _ _ p sid msg ctx s.1.2 hc,
          signWith_start_none _ _ _ p sid msg ctx s.1.2 hc]
    | next sid =>
      by_cases hc : ∃ k ss, s.1.2.st.key = some k ∧ s.1.2.st.sess sid = some ss
      · obtain ⟨k, ss, hk, hss⟩ := hc
        by_cases hlt : ss.attempt < S.maxAttempts
        · refine Or.inr ⟨fun d => (implX H (opJ H j (pure d)) p
            (Sum.inr (SignQuery.next sid))).run s, fun X => ?_, fun d w hw => ?_⟩
          · exact implJ_linear H j p _ s hn k sid _
              (fun op => signWith_next_some _ op _ p sid s.1.2 k ss hk hss hlt) X
          · obtain ⟨r, hr, -, e2⟩ := implX_sign_mem H _ p _ s w hw
            rw [signWith_next_some _ _ _ p sid s.1.2 k ss hk hss hlt] at hr
            obtain ⟨r0, -, hr⟩ := (mem_support_bind_iff _ _ _).mp hr
            have hr := mem_pure_eq hr
            rw [e2, hr]
            change j < (s.2.leave s.1.2 sid).n + 1
            rw [(leave_frame s.2 s.1.2 sid).1]
            omega
        · refine Or.inl fun X X' => ?_
          rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run,
            signWith_next_last _ _ _ p sid s.1.2 k ss hk hss hlt,
            signWith_next_last _ _ _ p sid s.1.2 k ss hk hss hlt]
      · refine Or.inl fun X X' => ?_
        rw [implX_run, implX_run, sim2_run_inr, sim2_run_inr, keepBad_run, keepBad_run,
          signWith_next_none _ _ _ p sid s.1.2 hc, signWith_next_none _ _ _ p sid s.1.2 hc]

/-! ## The game stopped, from a given matrix seed -/

/-- **The game stopped at the `round2` of the attempt number `j`, from a given matrix seed.** -/
def stopFrom (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H)) (j : ℕ)
    (A : IdealAdversary S) (rho : B32) : ProbComp Bool :=
  (simulateQ (baseOf H (hash2 H false)) (A.choose rho)).run (G2St.init H) >>= fun z =>
    S.dealerPiece >>= fun piece =>
      runUntil (implX H op piece) (stopAt j)
          (A.main z.1.2 (S.partialKey rho piece)
            (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
        ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
          S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
          S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G2Aux.init H) >>= fun y =>
      stopEnd H (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))) j y

/-- The game stopped is the draw of the matrix seed followed by the game from it. -/
theorem stopX_eq (op : G2Aux H → SimKey S → B32 → G2St H → ProbComp (B32 × G2St H)) (j : ℕ)
    (A : IdealAdversary S) :
    stopX H op j A = ($ᵗ B32 : ProbComp B32) >>= fun rho => stopFrom H op j A rho := rfl

/-- **The game stopped depends on the draw of the first slot of the attempt number `j` in the
one way.** -/
theorem stopFrom_aff (j : ℕ) (A : IdealAdversary S) (rho : B32) :
    Aff (fun d : S.Rk => d)
      (fun X => Pr{let b ← stopFrom H (opJ H j X) j A rho}[b = true]) := by
  refine (Aff.bind ((simulateQ (baseOf H (hash2 H false)) (A.choose rho)).run (G2St.init H))
    (fun X z => (fun b => b = true) <$> (S.dealerPiece >>= fun piece =>
      runUntil (implX H (opJ H j X) piece) (stopAt j)
          (A.main z.1.2 (S.partialKey rho piece)
            (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
        ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
          S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
          S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G2Aux.init H) >>= fun y =>
      stopEnd H (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))) j y))
    (fun z => ?_)).congr fun X => by
      unfold stopFrom
      rw [map_bind]
  refine (Aff.bind S.dealerPiece
    (fun X piece => (fun b => b = true) <$> (runUntil (implX H (opJ H j X) piece) (stopAt j)
          (A.main z.1.2 (S.partialKey rho piece)
            (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
        ((⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
          S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
          S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩), G2Aux.init H) >>= fun y =>
      stopEnd H (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))) j y))
    (fun piece => ?_)).congr fun X => by rw [map_bind]
  refine (runUntil_aff (fun X => implX H (opJ H j X) piece) (stopAt j)
    (fun s : (SimTrack S × G2St H) × G2Aux H => j < s.2.n) (pure 0)
    (fun X X' t s hs => implJ_past H j piece X X' t s (Nat.ne_of_gt hs))
    (fun X t s hs w hw => lt_of_lt_of_le hs (implX_n_ge H _ piece t s w hw))
    (fun t s hs => implJ_step H j piece t s hs) _ _
    (fun y => (fun b => b = true) <$>
      stopEnd H (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))) j y)).congr
    fun X => by rw [map_bind]

/-- **A vector drawn at the first message of the attempt number `j` may be drawn before the
game and handed in.** -/
theorem stopFrom_lazy (j : ℕ) (A : IdealAdversary S) (rho : B32) (src : ProbComp S.Rk) :
    Pr{let b ← stopFrom H (opJ H j src) j A rho}[b = true] =
      Pr{let b ← src >>= fun v => stopFrom H (opJ H j (pure v)) j A rho}[b = true] := by
  have h := (stopFrom_aff H j A rho).lazy src (fun v => pure v)
    (fun v => (fun b => b = true) <$> stopFrom H (opJ H j (pure v)) j A rho) (fun _ => rfl)
  rw [bind_pure] at h
  rw [h, map_bind]

/-! ## The distinguisher -/

/-- **What the distinguisher of the hop G2 runs**, from the matrix seed and the vector it is
handed: it draws an attempt number below `qS`, plays the game with its attempts counted, with
the vector as the commitment of the first slot of that attempt, stopped at the `round2` of
that attempt, and says whether the mark of that attempt is set. -/
def distRun (A : IdealAdversary S) (qS : ℕ) (rho : B32) (v : S.Rk) : ProbComp Bool :=
  unifIdx (qS - 1) >>= fun j => stopFrom H (opJ H j.val (pure v)) j.val A rho

/-- **The distinguisher of the hop G2 for the Module-LWE game of the secret randomness**
(the paper's Game 2). It is a program that only samples: every hash query of the game it
plays is answered on the table of that game, so it makes no query to the hash functions of
the scheme. Its work is that of one run of the game, at most. -/
def maskDist2 (A : IdealAdversary S) (qS : ℕ) : B32 → S.Rk → SchemeComp S Bool :=
  fun rho v => liftM (distRun H A qS rho v)

/-- The game the distinguisher plays in a world: the matrix seed, the attempt number, and the
game stopped in which the first slot of that attempt is drawn by `src`. -/
def distWorld (A : IdealAdversary S) (qS : ℕ) (src : B32 → ProbComp S.Rk) : ProbComp Bool :=
  ($ᵗ B32 : ProbComp B32) >>= fun rho => unifIdx (qS - 1) >>= fun j =>
    stopFrom H (opJ H j.val (src rho)) j.val A rho

/-- The game with the vector drawn first and handed to the distinguisher is the game in
which the vector is drawn at the first message of the attempt. -/
theorem distRun_lazy (A : IdealAdversary S) (qS : ℕ) (src : B32 → ProbComp S.Rk) :
    Pr{let b ← (do
      let rho ← ($ᵗ B32 : ProbComp B32)
      let v ← src rho
      distRun H A qS rho v)}[b = true] = Pr{let b ← distWorld H A qS src}[b = true] := by
  unfold distWorld distRun
  simp only [map_bind]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun rho _ => ?_
  rw [OracleComp.prEvent_bind_bind_swap]
  refine OracleComp.prEvent_bind_congr_of_support _ _ _ fun j _ => ?_
  have h := stopFrom_lazy H j.val A rho (src rho)
  rw [map_bind] at h
  exact h.symm

/-- **In the world of the masks the distinguisher plays the game stopped in which the first
slot of the drawn attempt has the commitment of a fresh mask.** -/
theorem maskMLWE2_true (A : IdealAdversary S) (qS : ℕ) :
    (schemeRuntime S).evalDist (maskMLWEGame S (maskDist2 H A qS) true) {true} =
      Pr{let b ← distWorld H A qS (fun rho => S.commit rho <$> S.sampleMask)}[b = true] := by
  rw [← distRun_lazy, schemeRuntime_evalDist_true]
  unfold maskMLWEGame maskDist2
  simp only [↓reduceIte, run'_lift_bind, run'_lift]

/-- **In the uniform world the distinguisher plays the game stopped in which the first slot
of the drawn attempt has a uniform vector.** -/
theorem maskMLWE2_false (A : IdealAdversary S) (qS : ℕ) :
    (schemeRuntime S).evalDist (maskMLWEGame S (maskDist2 H A qS) false) {true} =
      Pr{let b ← distWorld H A qS (fun _ => ($ᵗ S.Rk : ProbComp S.Rk))}[b = true] := by
  rw [← distRun_lazy, schemeRuntime_evalDist_true]
  unfold maskMLWEGame maskDist2
  simp only [Bool.false_eq_true, ↓reduceIte, run'_lift_bind, run'_lift]

end Group101Proof
