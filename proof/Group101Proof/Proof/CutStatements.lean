import Group101Proof.Proof.TailWin

/-!
# The five cuts of the comparison, as statements

`Proof/Plan.md`, section 13. The last game and the ideal game of the reduction are compared
stage by stage along the cuts of the last game. This file names the two sides of each stage
and states, as propositions, the five comparisons that remain before `tail_le`. Nothing is
proven here: each proposition is proven, or not, in a file of its own, and a statement
counts as proven only when a theorem of that type is listed in `scripts/results.txt`.

The sides.

* `logSide`: the rest of the run of the adversary in the game with the list, and the end of
  the game, won with the guessed number (`winIdx`).
* `mainSide`: the rest of the reduction's second stage, then the verification of the ideal
  game (`idealEnd`). `tail_le` is `logSide ≤ mainSide` after round 5.
* `idealTail`: what the ideal game does once the reduction's first stage has stopped: the
  extracted vectors (`chosenKeys`), the piece, the key (`idealKey`), the second stage
  (`stage2Prog`) and the verification. `firstSide`: the rest of the first stage, then
  `idealTail`.
* `g5Sent3`, `g5Sent2`, `g5Sent1`, `g5Pre`: the rest of the last game from the answer of
  round 3, of round 2, of the guessed start query, and from the beginning.

The statements, from the end backwards: `Cut5Stmt` (from the answer of round 4), `Cut4Stmt`
(from the answer of round 3; here the first stage ends), `Cut3Stmt` (from the answer of
round 2), `Cut2Stmt` (from the answer of the guessed start query; the matrix seed of the
ideal game is drawn on the way), `Cut1Stmt` (from the beginning).
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

section Sides

variable (h : Party) (lpk : S.PK) (lsk : S.LSK) (i : ℕ)

/-- A win of the last game with the guessed number. -/
def winIdx (a : LogRes S) : Prop := resWin S a ∧ resIdx S a = i

/-- The reduction's handler in its first stage. -/
abbrev red1 (rho : B32) :
    QueryImpl (World S + honestSpec S)
      (StateT (RedState S) (StateT (RedTable S) (SchemeComp S))) :=
  redImpl S (m := SchemeComp S) (fun _ x => x) (fun q => pure q.refuse) h lpk lsk i rho none

/-- The reduction's handler in its second stage. -/
abbrev red2 (rho : B32) (th : Option S.Rk) :
    QueryImpl (World S + honestSpec S)
      (StateT (RedState S) (StateT (RedTable S) (OracleComp (IdealSpec S)))) :=
  redImpl S (m := OracleComp (IdealSpec S)) (fun _ y => liftM y)
    (fun q => (liftM ((IdealSpec S).query (.inr q)) : OracleComp (IdealSpec S) _))
    h lpk lsk i rho th

/-- **The side of the last game, from a state of the game with the list**: the rest of the
run of the adversary and the end of the game, won with the guessed number. -/
def logSide (oa : AdvProg S) (ls : LogState S) (c : WCache S) : ProbComp Prop :=
  worldRun S ((simulateQ (logImpl S h lpk lsk) oa).run ls) c >>= fun z =>
    (fun w : LogRes S × WCache S => winIdx S i w.1) <$> worldRun S (logEnd S h z.1) z.2

/-- The verification of the ideal game on what the second stage returned, with the table of
the hash functions of the scheme: accepted, and no session started on the pair. -/
def idealEnd (key : SigningKey S)
    (y : ((AdvOut S × RedState S) × RedTable S) × (SignState S × S.roSpec.QueryCache)) :
    ProbComp Prop :=
  (fun v : Bool × S.roSpec.QueryCache =>
      (v.1 && !decide ((y.1.1.1.2.1, y.1.1.1.2.2.1) ∈ y.2.1.signed)) = true) <$>
    schemeRun S (S.mldsa.verify key.pk (y.1.1.1.2.1, y.1.1.1.2.2.1) y.1.1.1.2.2.2) y.2.2

/-- **The side of the ideal game, from a state of the reduction's second stage**: the rest
of its run under the handler of the ideal game, then the verification. -/
def mainSide (key : SigningKey S) (rho : B32) (th : Option S.Rk) (oa : AdvProg S)
    (s : RedState S) (T : RedTable S) (x : SignState S × S.roSpec.QueryCache) :
    ProbComp Prop :=
  mainRun S h key _ (((simulateQ (red2 S h lpk lsk i rho th) oa).run s).run T) x >>=
    idealEnd S key

/-- The key of the ideal game, from the matrix seed, the vectors the first stage returned
and the piece: the honest partial public key in the honest party's place. -/
def idealKey (rho : B32) (tx : Party → S.Rk) (piece : S.Piece) : SigningKey S :=
  ⟨rho,
    S.trOf (S.publicKey rho
      (Function.update tx h (S.partialKey rho piece) 0 +
        Function.update tx h (S.partialKey rho piece) 1 +
        Function.update tx h (S.partialKey rho piece) 2)),
    S.publicKey rho
      (Function.update tx h (S.partialKey rho piece) 0 +
        Function.update tx h (S.partialKey rho piece) 1 +
        Function.update tx h (S.partialKey rho piece) 2),
    piece⟩

/-- What a run of the reduction's first stage leaves, with the table of the hash functions
of the scheme. -/
abbrev Stop1 : Type :=
  ((Stopped (World S + honestSpec S) (AdvOut S) × RedState S) × RedTable S) ×
    S.roSpec.QueryCache

/-- The second stage of the reduction without its meters, from where the first stage
stopped. It is `mainRaw` with the fields of its state spelled out. -/
def stage2Prog (rho : B32) (th : S.Rk)
    (st : Stopped (World S + honestSpec S) (AdvOut S)) (rs : RedState S) (tbl : RedTable S) :
    OracleComp (IdealSpec S) (S.Msg × S.Ctx × S.Sig) :=
  match st with
  | .inl out => pure out.2
  | .inr ⟨t, k⟩ =>
    ((simulateQ (red2 S h lpk lsk i rho (some th))
        ((liftM ((World S + honestSpec S).query t) : OracleComp (World S + honestSpec S) _) >>=
          k)).run rs).run tbl >>= fun z => pure z.1.1.2

/-- **What the ideal game does once the first stage has stopped**: the piece is drawn as the
dealer draws it, the key is formed with the extracted vectors, the second stage runs under
the handler of the ideal game from no session, and its output is verified. -/
def idealTail (rho : B32) (z : Stop1 S) : ProbComp Prop :=
  S.dealerPiece >>= fun piece =>
    mainRun S h (idealKey S h rho (chosenKeys S z.1.1.1 z.1.1.2 z.1.2) piece) _
        (stage2Prog S h lpk lsk i rho (S.partialKey rho piece) z.1.1.1 z.1.1.2 z.1.2)
        (SignState.init S, z.2) >>= fun y =>
      (fun v : Bool × S.roSpec.QueryCache =>
          (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed)) = true) <$>
        schemeRun S
          (S.mldsa.verify (idealKey S h rho (chosenKeys S z.1.1.1 z.1.1.2 z.1.2) piece).pk
            (y.1.1, y.1.2.1) y.1.2.2) y.2.2

/-- **The side of the ideal game, from a state of the reduction's first stage**: the rest of
its run until the round 4 query of the guessed ceremony, then `idealTail`. -/
def firstSide (rho : B32) (oa : AdvProg S) (s : RedState S) (T : RedTable S)
    (c₁ : S.roSpec.QueryCache) : ProbComp Prop :=
  schemeRun S ((runUntil (red1 S h lpk lsk i rho) (redStop S) oa s).run T) c₁ >>=
    idealTail S h lpk lsk i rho

/-- **The rest of the last game from the answer of round 3 of the guessed ceremony `n`**:
the run until its round 4 query, the piece, the write of its commitment, the rest. -/
def g5Sent3 (n : ℕ) (rho : B32) (ctx : B64) (dc : B32) (oa : AdvProg S) (ls : LogState S)
    (c : WCache S) : ProbComp Prop :=
  worldRun S (runUntil (logImpl S h lpk lsk) (fun t _ => isRound4 S n t) oa ls) c >>= fun w =>
    S.dealerPiece >>= fun p =>
      (fun a : LogRes S × WCache S => winIdx S i a.1) <$>
        worldRun S (logTail S h lpk lsk
            (w.1.1, mapLog S n (setPiece S p (S.partialKey rho p)) w.1.2))
          (w.2.cacheQuery (commitTPieceInput S h ctx rho p) dc)

/-- **The rest of the last game from the answer of round 2 of the guessed ceremony `n`**:
the run until its round 3 query, the check and the matrix seed, and what follows. -/
def g5Sent2 (n : ℕ) (oa : AdvProg S) (ls : LogState S) (c : WCache S) : ProbComp Prop :=
  worldRun S (runUntil (logImpl S h lpk lsk) (fun t _ => isRound3 S n t) oa ls >>=
      atRound3 S h lpk lsk n) c >>= fun x =>
    (fun a : LogRes S => winIdx S i a) <$> pieceK S h x

/-- **The rest of the last game from the answer of the guessed start query**, with the data
`d` of the fourth hop and the bytes `c0` that were the answer: the run until the round 2
query, the string, the write of its commitment, and what follows. -/
def g5Sent1 (d : StrData S) (c0 : B32) (oa : AdvProg S) (ls : LogState S) (c : WCache S) :
    ProbComp Prop :=
  worldRun S (runUntil (logImpl S h d.lpk d.lsk) (fun t _ => stop23 S d.n t) oa ls) c >>=
    fun w => ($ᵗ B32 : ProbComp B32) >>= fun r =>
      (fun a : LogRes S => winIdx S i a) <$>
        rhoE S h (rhoPick S h) d (some w.1) r
          (w.2.cacheQuery (commitRInput S h d.ctx r) c0)

/-- **The last game from a state before the guess.** -/
def g5Pre (oa : AdvProg S) (ls : LogState S) (c : WCache S) : ProbComp Prop :=
  worldRun S (strStage S h lpk lsk i oa ls) c >>= fun x =>
    (fun a : LogRes S => winIdx S i a) <$> rhoK S h (rhoPick S h) x

/-! ## The five statements -/

/-- **The round 5 cut.** From a state `ls`, `c` of the game with the list and a state `s`,
`T`, `x` of the reduction's second stage with the same image in the middle, after the answer
of round 4 of the guessed ceremony `n`: the ceremony holds the matrix seed `rho` of the
ideal game, and the key `key` of the ideal game is formed with that seed, the honest piece
and partial public key the ceremony holds, and vectors `tx` that were extracted from a list
`l₄` recorded with the two commitments of the transcript. Then the rest of the last game is
won with the guessed number no more often than the rest of the ideal game. -/
def Cut5Stmt (n : ℕ) : Prop :=
  ∀ (rho : B32) (th : Option S.Rk) (key : SigningKey S) (oa : AdvProg S) (ls : LogState S)
    (c : WCache S) (s : RedState S) (T : RedTable S) (x : SignState S × S.roSpec.QueryCache)
    (lpks : Party → S.PK) (tr : Transcript) (o : Round3Out S) (sOwn : S.Sig)
    (tx : Party → S.Rk) (l₄ : HLog S),
    logMid S n i (ls, c) =
      redMid S (fun x : SignState S × S.roSpec.QueryCache => x.1) (fun x => x.2) i (s, T, x) →
    ls.hon.cer n = .sent4 lpks tr o sOwn →
    o.rho = rho →
    key = ⟨rho,
      S.trOf (S.publicKey rho (Function.update tx h o.t 0 + Function.update tx h o.t 1 +
        Function.update tx h o.t 2)),
      S.publicKey rho (Function.update tx h o.t 0 + Function.update tx h o.t 1 +
        Function.update tx h o.t 2), o.piece⟩ →
    (∀ j, j ≠ h → tx j = extractT S (logTOf S l₄) tr.ctx j (tr.d j)) →
    (∀ j, j ≠ h → (tr.d j, l₄) ∈ ls.vals) →
    (∀ e ∈ l₄, e ∈ ls.log) →
    GuessInv S i n ls →
    prEvent (logSide S h lpk lsk i oa ls c) ≤
      prEvent (mainSide S h lpk lsk i key rho th oa s T x)

/-- **The round 4 cut.** From states with the same image in the middle after the answer of
round 3 of the guessed ceremony `n`, the reduction in its first stage: the ceremony holds
the matrix seed `rho` of the ideal game (the piece and the partial public key it holds are
not read), the lists of each side agree with its table, and the guessed number belongs to
`n` alone. Then the rest of the last game is won with the guessed number no more often than
the rest of the first stage followed by the ideal game. -/
def Cut4Stmt (n : ℕ) : Prop :=
  ∀ (rho : B32) (oa : AdvProg S) (ls : LogState S) (c : WCache S) (s : RedState S)
    (T : RedTable S) (c₁ : S.roSpec.QueryCache) (lpks : Party → S.PK) (ctx : B64)
    (cc rr : Party → B32) (p0 : S.Piece) (t0 : S.Rk) (dc : B32),
    logMid S n i (ls, c) =
      redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i (s, T, c₁) →
    ls.hon.cer n = .sent3 lpks ctx cc rr ⟨rho, p0, t0, dc⟩ →
    RedTabInv S h T → LogTab S h ls.log c → GuessInv S i n ls →
    prEvent (g5Sent3 S h lpk lsk i n rho ctx dc oa ls c) ≤
      prEvent (firstSide S h lpk lsk i rho oa s T c₁)

/-- **The round 3 cut.** From states with the same image in the middle after the answer of
round 2 of the guessed ceremony `n`: the two commitments of the other parties were recorded
with a list `l₂` from which the strings `r1`, `r2` were extracted, and the table answers
the input of the matrix seed that they form with the honest string by the seed `rho` of the
ideal game. -/
def Cut3Stmt (n : ℕ) : Prop :=
  ∀ (rho : B32) (oa : AdvProg S) (ls : LogState S) (c : WCache S) (s : RedState S)
    (T : RedTable S) (c₁ : S.roSpec.QueryCache) (lpks : Party → S.PK) (ctx : B64)
    (kk r : B32) (cc : Party → B32) (r1 r2 : B32) (l₂ : HLog S),
    logMid S n i (ls, c) =
      redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i (s, T, c₁) →
    ls.hon.cer n = .sent2 lpks ctx kk r cc →
    extractR (logROf S l₂) ctx (h + 1) (cc (h + 1)) = some r1 →
    extractR (logROf S l₂) ctx (h + 2) (cc (h + 2)) = some r2 →
    (cc (h + 1), l₂) ∈ ls.vals → (cc (h + 2), l₂) ∈ ls.vals →
    (∀ e ∈ l₂, e ∈ ls.log) →
    c (Sum.inr (.rho ctx fun j => if j = h then r else if j = h + 1 then r1 else r2)) =
      some rho →
    RedTabInv S h T → LogTab S h ls.log c → GuessInv S i n ls →
    prEvent (g5Sent2 S h lpk lsk i n oa ls c) ≤
      prEvent (firstSide S h lpk lsk i rho oa s T c₁)

/-- **The round 2 cut.** From states with the same image in the middle after the answer of
the guessed start query, with the data `d` of the fourth hop: the ceremony `d.n` has round 1
sent with the bytes `c0`. The matrix seed of the ideal game is not drawn yet on the side of
the last game; on the side of the ideal game it is drawn first. -/
def Cut2Stmt : Prop :=
  ∀ (d : StrData S) (c0 : B32) (oa : AdvProg S) (ls : LogState S) (c : WCache S)
    (s : RedState S) (T : RedTable S) (c₁ : S.roSpec.QueryCache) (lpks : Party → S.PK)
    (kk r0 : B32),
    logMid S d.n i (ls, c) =
      redMid S (fun _ : S.roSpec.QueryCache => SignState.init S) (fun c => c) i (s, T, c₁) →
    ls.hon.cer d.n = .sent1 lpks d.ctx kk r0 c0 →
    RedTabInv S h T → LogTab S h ls.log c → GuessInv S i d.n ls →
    prEvent (g5Sent1 S h i d c0 oa ls c) ≤
      prEvent (($ᵗ B32 : ProbComp B32) >>= fun rho =>
        firstSide S h d.lpk d.lsk i rho oa s T c₁)

/-- **The start cut.** From a state of the game with the list and a state of the reduction
before its guess, with the same honest party's state, the same count of start queries and
the tables joined: every ceremony has its number, the count is at most the guessed number,
and no session was started under a ceremony that holds no key. -/
def Cut1Stmt : Prop :=
  ∀ (oa : AdvProg S) (ls : LogState S) (c : WCache S) (s : RedState S) (T : RedTable S)
    (c₁ : S.roSpec.QueryCache),
    logPre S (ls, c) = redPre S (fun c : S.roSpec.QueryCache => c) (s, T, c₁) →
    RecInv S ls → ls.sr.starts ≤ i →
    (∀ m, (∀ cx key, ls.hon.cer m ≠ .done cx key) → ls.hon.sign m = SignState.init S) →
    RedTabInv S h T → LogTab S h ls.log c →
    prEvent (g5Pre S h lpk lsk i oa ls c) ≤
      prEvent (($ᵗ B32 : ProbComp B32) >>= fun rho =>
        firstSide S h lpk lsk i rho oa s T c₁)

end Sides

end Group101Proof
