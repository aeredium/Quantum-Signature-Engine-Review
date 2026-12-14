import Group101Proof.Proof.Meter

/-!
# The reduction from the real game to the ideal game, as a program

`Proof/Plan.md`, sections 2 (hop G8) and 6.4. `toIdeal S nC qS B A` is the adversary of the
ideal game built from an adversary `A` of the real game:

* it guesses one of the `nC` start queries, generates the long-term key of the honest party
  and runs `A`, answering the hash of the ceremony from a table of its own (the ideal game has
  no oracle for it) and playing the honest party in every ceremony;
* in the ceremony opened by the guessed start query it plays the game the hops end in: the
  honest commitment of round 1 is 32 uniform bytes; at the round 2 query it draws the honest
  random string, writes the commitment into its table at the input of that string, reads the
  two other strings from its table at the two commitments of the query, and writes the matrix
  seed it was given at the input of the matrix seed they form; the honest commitment of round 3
  is 32 uniform bytes; it ends its first stage when `A` asks round 4 there, with the two
  partial public keys read from its table at the two commitments of that query;
* in its second stage it writes the honest commitment into its table at the honest partial
  public key it is given, answers the round 4 query, and goes on; signing under the key of the
  guessed ceremony is forwarded to the signing oracle of the ideal game, and signing under
  every other key it does itself;
* every query to the hash functions of the scheme passes a meter with the ceiling `B` in each
  stage, and the attempts it starts with the signing oracle pass a meter with the ceiling `qS`
  (`Proof/Meter.lean`). So its resources are bounded from every state, for every `A`:
  `toIdeal_bounded`.

The work it does: one run of `A`, the honest party's operations in every ceremony, a table
lookup for each query to the hash of the ceremony, and one search of the list of answered
commitments for each of the two extracted keys.

`ceremonyStep_of_advantage` reduces the step of the ceremony, for this program, to the one
inequality between the two advantages. This file does not prove that inequality;
`Proof/CeremonyProven.lean` proves the step (`ceremonyStep_proven`).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-! ## The table the reduction keeps for the hash of the ceremony -/

/-- The reduction's own table for `H`, and beside it the lists of the answers it gave under the
labels `COMMIT-R` and `COMMIT-T`, newest first: the table is a function and cannot be searched,
the lists can. -/
structure RedTable where
  /-- The answers given so far. -/
  tab : (cerSpec S).QueryCache
  /-- The answered commitments to random strings: context, party, string, answer. -/
  logR : List (B64 × Party × B32 × B32)
  /-- The answered commitments to partial public keys: context, party, vector, answer. -/
  logT : List (B64 × Party × S.Rk × B32)

/-- No answer yet. -/
def RedTable.empty : RedTable S := ⟨∅, [], []⟩

/-- The first list after an answer: an answer under the label `COMMIT-R` is added. -/
def logAddR : (q : HashQuery S) → (cerSpec S).Range q → List (B64 × Party × B32 × B32) →
    List (B64 × Party × B32 × B32)
  | .commitR ctx i r, u, l => (ctx, i, r, u) :: l
  | _, _, l => l

/-- The second list after an answer: an answer under the label `COMMIT-T` is added. -/
def logAddT : (q : HashQuery S) → (cerSpec S).Range q → List (B64 × Party × S.Rk × B32) →
    List (B64 × Party × S.Rk × B32)
  | .commitT ctx i t, u, l => (ctx, i, t, u) :: l
  | _, _, l => l

/-- Write an answer into the table, over what stood there. -/
def RedTable.write (T : RedTable S) (q : HashQuery S) (u : (cerSpec S).Range q) : RedTable S :=
  ⟨T.tab.cacheQuery q u, logAddR S q u T.logR, logAddT S q u T.logT⟩

/-- The string whose commitment under a context and a party was answered with `c`, the newest
such, if there is one. This is the extraction of hop G2 for the random strings. -/
def extractR (log : List (B64 × Party × B32 × B32)) (ctx : B64) (j : Party) (c : B32) :
    Option B32 :=
  (log.find? (fun e => decide (e.1 = ctx ∧ e.2.1 = j ∧ e.2.2.2 = c))).map fun e => e.2.2.1

/-- The vector whose commitment under a context and a party was answered with `d`, the newest
such; the zero vector when there is none. This is the extraction of hop G2 for the partial
public keys. -/
def extractT (log : List (B64 × Party × S.Rk × B32)) (ctx : B64) (j : Party) (d : B32) : S.Rk :=
  match log.find? (fun e => decide (e.1 = ctx ∧ e.2.1 = j ∧ e.2.2.2 = d)) with
  | some e => e.2.2.1
  | none => 0

/-! ## The oracles of the real world, as the reduction answers them

The two stages of the reduction run in two monads: the computations of the scheme, and those
with the signing oracle of the ideal game. `lf` brings a computation of the scheme into the
monad at hand and `fwd` is the signing oracle there. -/

section Handler

variable {m : Type → Type} [Monad m] (lf : (α : Type) → SchemeComp S α → m α)
  (fwd : (q : SignQuery S) → m (SignQuery.Out S q))

/-- A query to `H`, answered from the reduction's table by lazy sampling. -/
def lazyH (q : HashQuery S) : StateT (RedTable S) m ((cerSpec S).Range q) := fun T =>
  match T.tab q with
  | some u => pure (u, T)
  | none =>
    lf _ (liftM ($ᵗ ((cerSpec S).Range q) : ProbComp ((cerSpec S).Range q))) >>= fun u =>
      pure (u, T.write S q u)

/-- The oracles of the real world: sampling and the hash functions of the scheme are passed on,
and `H` is answered from the table. -/
def worldSim : QueryImpl (World S) (StateT (RedTable S) m) where
  toFun
    | .inl n => StateT.lift (lf _ (liftM (unifSpec.query n) : SchemeComp S _))
    | .inr (.inl t) => StateT.lift (lf _ (liftM (S.roSpec.query t) : SchemeComp S _))
    | .inr (.inr q) => lazyH S lf q

/-- A program of the real world, run by the reduction. -/
def inW {α : Type} (x : OracleComp (World S) α) : StateT (RedTable S) m α :=
  simulateQ (worldSim S lf) x

/-- Where the guessed ceremony stands. The reduction plays it in its own way from its start
query on, and the honest party's own state is not used for it. -/
inductive Phase
  /-- The guessed start query has not come. -/
  | early
  /-- Round 1 answered with 32 uniform bytes `c`; no random string is drawn yet. -/
  | sent1 (lpks : Party → S.PK) (ctx : B64) (c : B32)
  /-- Round 2 answered with the random string `r`, drawn then. -/
  | sent2 (lpks : Party → S.PK) (ctx : B64) (r : B32) (c : Party → B32)
  /-- Round 3 answered with 32 uniform bytes `d`; no piece is held. -/
  | sent3 (lpks : Party → S.PK) (ctx : B64) (c r : Party → B32) (d : B32)
  /-- Round 4 answered with the honest partial public key the ideal game gave. -/
  | sent4 (lpks : Party → S.PK) (tr : Transcript) (t : S.Rk) (s : S.Sig)
  /-- Round 5 passed: signing is forwarded to the signing oracle of the ideal game. -/
  | done
  /-- The ceremony ended with a fault. -/
  | failed

/-- A query that does not fit ends the guessed ceremony, unless it is finished. -/
def Phase.afterRefusal : Phase S → Phase S
  | .early => .early
  | .done => .done
  | _ => .failed

/-- Whether round 3 was answered and round 4 was not. -/
def Phase.isSent3 : Phase S → Bool
  | .sent3 .. => true
  | _ => false

/-- Whether round 5 passed. -/
def Phase.isDone : Phase S → Bool
  | .done => true
  | _ => false

/-- What the reduction holds while it runs the real adversary: the honest party's state for
every ceremony, the number of start queries seen, the handle of the guessed ceremony once its
start query came, and where that ceremony stands. -/
structure RedState where
  /-- The honest party, as the reduction plays it. -/
  hon : HonestState S
  /-- The start queries seen so far. -/
  starts : ℕ
  /-- The handle of the guessed ceremony. -/
  chosen : Option ℕ
  /-- Where the guessed ceremony stands. -/
  ph : Phase S

/-- Whether the ceremony with the handle `n` is the guessed one. -/
def RedState.special {S : Scheme} (s : RedState S) (n : ℕ) : Bool :=
  decide (s.chosen = some n)

/-- Whether a ceremony is not started. -/
def cerIsIdle : CerState S → Bool
  | .idle => true
  | _ => false

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ) (rho : B32) (th : Option S.Rk)

/-- A ceremony query answered as the honest party answers it. -/
def honCer (q : CerQuery S) (s : RedState S) :
    StateT (RedTable S) m (CerQuery.Out S q × RedState S) :=
  inW S lf (cerStep S h lpk lsk q (s.hon.cer q.handle)) >>= fun ac =>
    pure (ac.1, { s with hon := { s.hon with cer := Function.update s.hon.cer q.handle ac.2 } })

/-- A query that does not fit where the guessed ceremony stands. -/
def refuseCer (q : CerQuery S) (s : RedState S) :
    StateT (RedTable S) m (CerQuery.Out S q × RedState S) :=
  pure (q.refuse, { s with ph := s.ph.afterRefusal })

/-- **The ceremony queries, as the reduction answers them.** `i` is the guessed start query,
`rho` the matrix seed of the ideal game, and `th` the honest partial public key of the ideal
game, which only the second stage holds. Every ceremony but the guessed one is played as the
honest party plays it. In the guessed one:

* the start query is answered with 32 uniform bytes, which are not written into the table;
* round 2 draws the honest random string, writes the bytes of round 1 at its commitment
  input, reads the two other strings from the table at the two commitments of the query, and
  when both are found writes `rho` at the input of the matrix seed the three strings form;
* round 3 checks the commitments, asks the table for the matrix seed as the honest party does,
  and answers with 32 uniform bytes; no piece is derived;
* round 4 writes those bytes at the commitment input of `th`, signs the transcript and answers
  with `th`;
* round 5 is the honest party's round 5 with `th` in its place. -/
def redCer : (q : CerQuery S) → RedState S →
    StateT (RedTable S) m (CerQuery.Out S q × RedState S)
  | .start n cid group lpks, s =>
    if s.special n = true then refuseCer S (.start n cid group lpks) s
    else if s.starts = i ∧ cerIsIdle S (s.hon.cer n) = true then
      inW S lf (ceremonyContext S ⟨cid, group, Function.update lpks h lpk⟩) >>= fun ctx =>
        (StateT.lift (lf _ (liftM ($ᵗ B32 : ProbComp B32))) :
            StateT (RedTable S) m B32) >>= fun c =>
          pure (some c, { s with
            starts := s.starts + 1
            chosen := some n
            ph := .sent1 (Function.update lpks h lpk) ctx c })
    else honCer S lf h lpk lsk (.start n cid group lpks) s >>= fun x =>
      pure (x.1, { x.2 with starts := s.starts + 1 })
  | .round2 n c, s =>
    if s.special n = true then
      match s.ph with
      | .sent1 lpks ctx cOwn =>
        (StateT.lift (lf _ (liftM ($ᵗ B32 : ProbComp B32))) :
            StateT (RedTable S) m B32) >>= fun r =>
          (modifyGet fun T : RedTable S =>
              (T.logR, T.write S (.commitR ctx h r) cOwn)) >>= fun logR =>
            (match extractR logR ctx (h + 1) (c (h + 1)),
                extractR logR ctx (h + 2) (c (h + 2)) with
              | some r1, some r2 =>
                modify fun T : RedTable S =>
                  T.write S (.rho ctx fun j => if j = h then r else if j = h + 1 then r1 else r2)
                    rho
              | _, _ => pure PUnit.unit) >>= fun _ =>
              pure (some r, { s with ph := .sent2 lpks ctx r (Function.update c h cOwn) })
      | _ => refuseCer S (.round2 n c) s
    else honCer S lf h lpk lsk (.round2 n c) s
  | .round3 n r, s =>
    if s.special n = true then
      match s.ph with
      | .sent2 lpks ctx rOwn c =>
        inW S lf (commitROpens S ctx c (Function.update r h rOwn)) >>= fun ok =>
          if ok = true then
            inW S lf (hRho S ctx (Function.update r h rOwn)) >>= fun _ =>
              (StateT.lift (lf _ (liftM ($ᵗ B32 : ProbComp B32))) :
                  StateT (RedTable S) m B32) >>= fun d =>
                pure (some d,
                  { s with ph := .sent3 lpks ctx c (Function.update r h rOwn) d })
          else pure (none, { s with ph := .failed })
      | _ => refuseCer S (.round3 n r) s
    else honCer S lf h lpk lsk (.round3 n r) s
  | .round4 n d, s =>
    if s.special n = true then
      match s.ph, th with
      | .sent3 lpks ctx c r dOwn, some t =>
        (modify fun T : RedTable S => T.write S (.commitT ctx h t) dOwn) >>= fun _ =>
          inW S lf (round4 S (lpks h) lsk ⟨ctx, c, r, Function.update d h dOwn⟩ h t) >>=
            fun sg =>
              pure (some (t, sg),
                { s with ph := .sent4 lpks ⟨ctx, c, r, Function.update d h dOwn⟩ t sg })
      | _, _ => refuseCer S (.round4 n d) s
    else honCer S lf h lpk lsk (.round4 n d) s
  | .round5 n t sg, s =>
    if s.special n = true then
      match s.ph with
      | .sent4 lpks tr tOwn sOwn =>
        inW S lf (round5 S lpks tr rho (Function.update t h tOwn)
            (Function.update sg h sOwn)) >>= fun o =>
          match o with
          | some pk => pure (some pk, { s with ph := .done })
          | none => pure (none, { s with ph := .failed })
      | _ => refuseCer S (.round5 n t sg) s
    else honCer S lf h lpk lsk (.round5 n t sg) s

/-- **The oracles of the real adversary, as the reduction answers them.** A query to an oracle
of the world goes to `worldSim`; a ceremony query to `redCer`; a signing query under the key of
the guessed ceremony, once round 5 passed there, to the signing oracle of the ideal game, and
every other signing query to the honest party's own signing. -/
def redImpl : QueryImpl (World S + honestSpec S)
    (StateT (RedState S) (StateT (RedTable S) m)) where
  toFun
    | .inl w => fun s => worldSim S lf w >>= fun u => pure (u, s)
    | .inr (.inl q) => redCer S lf h lpk lsk i rho th q
    | .inr (.inr (n, q)) => fun s =>
      if (decide (s.chosen = some n) && s.ph.isDone) = true then
        (StateT.lift (fwd q) : StateT (RedTable S) m _) >>= fun a => pure (a, s)
      else inW S lf (signStep S h n q s.hon) >>= fun x => pure (x.1, { s with hon := x.2 })

end Handler

/-- **Where the first stage ends**: at the round 4 query of the guessed ceremony, once round 3
was answered there. -/
def redStop : (World S + honestSpec S).Domain → RedState S → Bool
  | .inr (.inl (.round4 n _)), s => s.special n && s.ph.isSent3
  | _, _ => false

/-- What the reduction keeps between its two stages: the long-term key pair, the guess, the
matrix seed, where the run of the real adversary stopped, and its state and table. -/
structure RedSt where
  /-- The long-term public key of the honest party. -/
  lpk : S.PK
  /-- The long-term private key of the honest party. -/
  lsk : S.LSK
  /-- The guessed start query. -/
  i : ℕ
  /-- The matrix seed of the ideal game. -/
  rho : B32
  /-- Where the run stopped. -/
  stopped : Stopped (World S + honestSpec S) (ℕ × S.Msg × S.Ctx × S.Sig)
  /-- The reduction's state. -/
  rs : RedState S
  /-- The reduction's table. -/
  tbl : RedTable S

/-- **The extracted partial public keys.** When the run stopped at the round 4 query of the
guessed ceremony, each of the two commitments of the query is looked up in the list of answered
commitments. In every other case the zero vectors are given. -/
def chosenKeys (st : Stopped (World S + honestSpec S) (ℕ × S.Msg × S.Ctx × S.Sig))
    (rs : RedState S) (T : RedTable S) : Party → S.Rk :=
  match st, rs.ph with
  | .inr ⟨.inr (.inl (.round4 _ d)), _⟩, .sent3 _ ctx _ _ _ =>
    fun j => extractT S T.logT ctx j (d j)
  | _, _ => fun _ => 0

/-- The first stage, before the meter: the guess, the long-term key, and the run of the real
adversary until the round 4 query of the guessed ceremony. -/
def chooseRaw (A : Adversary S) (nC : ℕ) (rho : B32) :
    SchemeComp S ((Party → S.Rk) × RedSt S) :=
  (liftM (unifSpec.query (nC - 1)) : SchemeComp S _) >>= fun i =>
    S.mldsa.keygen >>= fun kp =>
      (runUntil
          (redImpl S (m := SchemeComp S) (fun _ x => x) (fun q => pure q.refuse) A.honest
            kp.1 kp.2 i.val rho none)
          (redStop S) (A.main kp.1) ⟨HonestState.init S, 0, none, .early⟩).run
        (RedTable.empty S) >>= fun z =>
          pure (chosenKeys S z.1.1 z.1.2 z.2, ⟨kp.1, kp.2, i.val, rho, z.1.1, z.1.2, z.2⟩)

/-- The oracles of the second stage of an adversary of the ideal game. -/
abbrev IdealSpec : OracleSpec.{0, 0} ((ℕ ⊕ S.ιRO) ⊕ SignQuery S) :=
  (unifSpec + S.roSpec) + signSpec S

/-- The second stage, before the meters: the round 4 query at which the first stage stopped is
answered with the honest partial public key of the ideal game, and the run goes on to its end.
A run that ended in the first stage gives its output. -/
def mainRaw (A : Adversary S) (st : RedSt S) (th : S.Rk) :
    OracleComp (IdealSpec S) (S.Msg × S.Ctx × S.Sig) :=
  match st.stopped with
  | .inl out => pure out.2
  | .inr ⟨t, k⟩ =>
    ((simulateQ
        (redImpl S (m := OracleComp (IdealSpec S)) (fun _ x => liftM x)
          (fun q => (liftM ((IdealSpec S).query (.inr q)) : OracleComp (IdealSpec S) _))
          A.honest st.lpk st.lsk st.i st.rho (some th))
        ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
          k)).run st.rs).run st.tbl >>= fun z => pure z.1.1.2

/-! ## The meters -/

/-- Past the ceiling of the first stage, a query to a hash function of the scheme is answered
by a draw. -/
def chooseAlt : (t : (unifSpec + S.roSpec).Domain) →
    SchemeComp S ((unifSpec + S.roSpec).Range t)
  | .inl n => liftM ((unifSpec + S.roSpec).query (.inl n))
  | .inr t => (liftM ($ᵗ (S.roSpec.Range t) : ProbComp (S.roSpec.Range t)) : SchemeComp S _)

/-- Past the ceiling of the second stage, a query to a hash function of the scheme is answered
by a draw. -/
def idealHashAlt : (t : (IdealSpec S).Domain) → OracleComp (IdealSpec S) ((IdealSpec S).Range t)
  | .inl (.inr t) =>
    (liftM ($ᵗ (S.roSpec.Range t) : ProbComp (S.roSpec.Range t)) : OracleComp (IdealSpec S) _)
  | .inl (.inl n) => liftM ((IdealSpec S).query (.inl (.inl n)))
  | .inr q => liftM ((IdealSpec S).query (.inr q))

/-- Past the ceiling of attempts, a query that would start one is refused. -/
def idealStartAlt : (t : (IdealSpec S).Domain) → OracleComp (IdealSpec S) ((IdealSpec S).Range t)
  | .inr q => pure q.refuse
  | .inl t => liftM ((IdealSpec S).query (.inl t))

/-- **The reduction.** `nC` is the number of start queries among which it guesses, `qS` the
ceiling on the signing attempts it starts with the signing oracle, and `B` the ceiling on the
queries to the hash functions of the scheme in each of its two stages. -/
def toIdeal (nC qS B : ℕ) (A : Adversary S) : IdealAdversary S where
  honest := A.honest
  St := RedSt S
  choose rho :=
    (simulateQ (meter (isChooseSchemeHash S) B (chooseAlt S)) (chooseRaw S A nC rho)).run' 0
  main st th _ :=
    (simulateQ (meter (isIdealAttemptStart S) qS (idealStartAlt S))
      ((simulateQ (meter (isIdealSchemeHash S) B (idealHashAlt S)) (mainRaw S A st th)).run'
        0)).run' 0

/-! ## The resources of the reduction -/

/-- A draw, brought among the computations of the scheme, asks no hash function. -/
theorem liftP_choose_bound {α : Type} (x : ProbComp α) :
    IsQueryBoundP (liftM x : SchemeComp S α) (fun t => isChooseSchemeHash S t = true) 0 := by
  have e : (liftM x : SchemeComp S α) = liftComp x (unifSpec + S.roSpec) := rfl
  rw [e, liftComp_eq_mapLens]
  refine IsQueryBoundP.mapLens _ ((isQueryBoundP_false x 0).of_imp ?_)
  rintro n h
  exact Bool.false_ne_true h

/-- A draw, brought among the computations of the second stage, asks nothing but coins. -/
theorem liftP_ideal_bound {α : Type} (x : ProbComp α) (p : (IdealSpec S).Domain → Prop)
    [DecidablePred p] (hp : ∀ n, ¬ p (.inl (.inl n))) :
    IsQueryBoundP (liftM x : OracleComp (IdealSpec S) α) p 0 := by
  have e : (liftM x : OracleComp (IdealSpec S) α) =
      liftComp (liftComp x (unifSpec + S.roSpec)) (IdealSpec S) := rfl
  rw [e, liftComp_eq_mapLens]
  refine IsQueryBoundP.mapLens _ ?_
  rw [liftComp_eq_mapLens]
  refine IsQueryBoundP.mapLens _ ((isQueryBoundP_false x 0).of_imp ?_)
  rintro n h
  exact hp n h

/-- **The reduction is within its budgets, whatever the real adversary is.** Under the relation
of the budgets, the adversary of the ideal game that `toIdeal` builds with the ceiling
`qRO + honestSchemeCost S c nC qS` starts at most `qS` signing attempts and makes at most `qROi`
queries to the hash functions of the scheme, from every state. The bound comes from the meters
and uses nothing of the real adversary. -/
theorem toIdeal_bounded (c : HashCost) (nC qS qRO qROi : ℕ)
    (hB : IdealBudget S c nC qS qRO qROi) (A : Adversary S) :
    (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A).Bounded qS qROi := by
  refine ⟨fun st th pk => ?_, qRO + honestSchemeCost S c nC qS,
    qRO + honestSchemeCost S c nC qS, ?_, fun rho => ?_, fun st th pk => ?_⟩
  · -- the attempts: the outer meter
    change IsQueryBoundP ((simulateQ (meter (isIdealAttemptStart S) qS (idealStartAlt S))
      _).run' 0) _ qS
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    refine (meter_bound _ qS _ (fun t ht => ?_) _ 0).mono (by omega)
    rcases t with t | q
    · exact absurd ht Bool.false_ne_true
    · exact isQueryBoundP_pure _ _ _
  · unfold IdealBudget at hB
    omega
  · -- the hash queries of the first stage
    change IsQueryBoundP ((simulateQ (meter (isChooseSchemeHash S) _ (chooseAlt S)) _).run' 0)
      _ _
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    refine (meter_bound _ _ _ (fun t ht => ?_) _ 0).mono (by omega)
    rcases t with n | t
    · exact absurd ht Bool.false_ne_true
    · exact liftP_choose_bound S _
  · -- the hash queries of the second stage: the inner meter, kept by the outer one
    change IsQueryBoundP ((simulateQ (meter (isIdealAttemptStart S) qS (idealStartAlt S))
      ((simulateQ (meter (isIdealSchemeHash S) _ (idealHashAlt S)) _).run' 0)).run' 0) _ _
    rw [StateT.run'_eq, isQueryBoundP_map_iff]
    refine meter_preserves _ qS _ _ (fun t ht => ?_) _ ?_ 0
    · rcases t with t | q
      · exact absurd ht Bool.false_ne_true
      · exact isQueryBoundP_pure _ _ _
    · rw [StateT.run'_eq, isQueryBoundP_map_iff]
      refine (meter_bound _ _ _ (fun t ht => ?_) _ 0).mono (by omega)
      rcases t with (n | t) | q
      · exact absurd ht Bool.false_ne_true
      · exact liftP_ideal_bound S _ _ fun n hn => Bool.false_ne_true hn
      · exact absurd ht Bool.false_ne_true

/-- **The step of the ceremony, reduced to the inequality of the advantages.** For the
reduction `toIdeal` with the ceilings of the statement's budget: if, under the three hypotheses
of the step, the real advantage of every adversary within its budgets is at most `nC` times
the ideal advantage of the adversary built from it plus the loss of the ceremony, then the step
of the ceremony holds. The other half of the step, the resources of the built adversary, is
`toIdeal_bounded`. -/
theorem ceremonyStep_of_advantage (R₀ : Reductions S) (c : HashCost) (qH nC qS qRO qROi : ℕ)
    (hadv : SeedPieceLaw S → HashCostBound S c → IdealBudget S c nC qS qRO qROi →
      ∀ A : Adversary S, A.Bounded qH nC qS qRO →
        realAdvantage S A ≤
          nC * idealAdvantage S (toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) A) +
            ceremonyLoss S qH nC) :
    ceremonyStep S { R₀ with toIdeal := toIdeal S nC qS (qRO + honestSchemeCost S c nC qS) }
      c qH nC qS qRO qROi :=
  fun h1 h2 h3 A hA => ⟨toIdeal_bounded S c nC qS qRO qROi h3 A, hadv h1 h2 h3 A hA⟩

end Group101Proof
