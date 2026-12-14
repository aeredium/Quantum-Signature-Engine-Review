import Group101Proof.Sim.Factor
import Group101Proof.Sim.Additive

/-!
# The games between the response at round 2 and the game before the factor

`Sim/Plan.md`, section 5, games G6 and G7 (the paper's Appendix G, Games 6 to 8). Every game
of this file is one program, `drawRun`, at a value of its slot draw: the simulated game for
the signer `drawSim`, which answers the signing queries by `simSignD` with that draw. The
draw is told the matrix seed and the piece of the game.

* `draw6`: a seed, a fresh mask, the full response to the challenge of the seed with the
  piece, tested; the vector of the slot is the commitment of the full response less the
  challenge times the honest partial public key, whether or not the slot is answered. The
  game `g6Run` is the game after the hop G6;
* `draw7`: the same where the challenge of the seed is `short` with the piece, and the draw of
  the simulator where it is not. The game `g7Run` is the game after the hop G7. It has no
  flag: where the plan raises a flag and gives the run up, this game goes on as the simulator
  does, and it is won at least as often as a game with the flag would be;
* `realDraw` (of `Sim/Factor.lean`): as `draw7`, with a uniform vector in a refused slot. Its
  game is `g8Run`.

Proven here: `g6_le_g7`. Under the law of the short challenges, the game `g6Run` is won at
most as often as the game `g7Run`, plus the term `negl`. The two draws differ only at a seed
whose challenge is not short with the piece; a run draws at most `K * qS` slots.
-/

open OracleSpec OracleComp ENNReal MeasureTheory

namespace Group101Proof

open Statement

variable {S : Scheme} (H : HashShape S) (F : RejShape S)

/-- **The signer that draws its slots by `D`.** It is the simulator of `Sim/Simulator.lean`
with another slot draw. A draw may use the piece; then this is a game of the proof and no
simulator of the statement's kind. -/
def drawSim (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) : SignSimulator S where
  St := SimState H
  init := SimState.init H
  ro := ⟨fun t => simHash H t⟩
  setup := fun h rho th pk => fun st =>
    pure ((), { st with key := some ⟨h, rho, th, S.trOf pk, pk⟩ })
  sign := simSignD H F D
  failed := fun st => st.failed

/-- The signer of the game before the factor is the signer that draws by `realDraw`. -/
theorem realSim_eq (coin : ProbComp Bool) (short : S.Chal → S.Piece → Prop) (p : S.Piece) :
    realSim H F coin short p = drawSim H F (fun _ => realDraw H F coin short p) := rfl

/-- The simulator is the signer that draws by `slotDraw`. -/
theorem paperSim_eq (coin : ProbComp Bool) :
    paperSim H F coin = drawSim H F (fun _ => slotDraw H coin) := rfl

/-- What follows the draw of the piece in a game with a slot draw: the second stage of the
adversary against the one handler, the verification on the simulator's oracles, and the test
of the win. -/
def drawTail (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) (A : IdealAdversary S)
    (rho : B32) (z : ((Party → S.Rk) × A.St) × SimState H) (piece : S.Piece) :
    ProbComp Bool := do
  let th := S.partialKey rho piece
  let pk := S.publicKey rho (keySum A z.1.1 th)
  let y ← (simulateQ (simRunImpl (drawSim H F D)) (A.main z.1.2 th pk)).run
    (⟨[], []⟩, { z.2 with key := some ⟨A.honest, rho, th, S.trOf pk, pk⟩ })
  let v ← (simulateQ (simBase H) (S.mldsa.verify pk (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2
  pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed) && !v.2.failed)

/-- **The game with a slot draw**, as one run: the matrix seed is drawn; the first stage of
the adversary runs on the simulator's oracles; the piece is drawn; the second stage runs
against the signer that draws its slots by `D rho piece`. -/
def drawRun (D : B32 → S.Piece → Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk))
    (A : IdealAdversary S) : ProbComp Bool := do
  let rho ← ($ᵗ B32 : ProbComp B32)
  let z ← (simulateQ (simBase H) (A.choose rho)).run (SimState.init H)
  let piece ← S.dealerPiece
  drawTail H F (D rho piece) A rho z piece

/-- The game before the factor is the game with the slot draw `realDraw`. -/
theorem g8Run_eq (coin : ProbComp Bool) (short : S.Chal → S.Piece → Prop)
    (A : IdealAdversary S) :
    g8Run H F coin short A = drawRun H F (fun _ p _ => realDraw H F coin short p) A := rfl

/-- **A slot as the signer with the piece draws it**, for a given seed: a fresh mask, its full
response to the challenge of the seed, tested, and the vector computed back from the full
response. -/
def shortSlot (rho : B32) (p : S.Piece) (seed : H.Seed) :
    ProbComp (H.Seed × Option S.Mask × S.Rk) := do
  let m ← S.sampleMask
  pure (seed,
    (if F.acc (F.zOf (H.ball seed) p m) then some (F.zOf (H.ball seed) p m) else none),
    S.commit rho (F.zOf (H.ball seed) p m) - F.mulc (H.ball seed) (S.partialKey rho p))

/-- **A slot as the simulator draws it**, for a given seed. -/
def simSlot (coin : ProbComp Bool) (seed : H.Seed) :
    ProbComp (H.Seed × Option S.Mask × S.Rk) := do
  let z ← idealRej S.sampleTarget coin
  let u ← ($ᵗ S.Rk : ProbComp S.Rk)
  pure (seed, z, u)

/-- **The draw of one slot in the game G6** (`Sim/Plan.md`, G6): a seed, and the slot as the
signer with the piece draws it. -/
def draw6 (rho : B32) (p : S.Piece) : ProbComp (H.Seed × Option S.Mask × S.Rk) :=
  ($ᵗ H.Seed : ProbComp H.Seed) >>= fun seed => shortSlot H F rho p seed

open Classical in
/-- **The draw of one slot in the game G7** (`Sim/Plan.md`, G7): a seed; where its challenge is
`short` with the piece, the slot as the signer with the piece draws it; where it is not, the
slot as the simulator draws it. -/
noncomputable def draw7 (coin : ProbComp Bool) (short : S.Chal → S.Piece → Prop) (rho : B32)
    (p : S.Piece) : ProbComp (H.Seed × Option S.Mask × S.Rk) :=
  ($ᵗ H.Seed : ProbComp H.Seed) >>= fun seed =>
    if short (H.ball seed) p then shortSlot H F rho p seed else simSlot H coin seed

/-- **The game G6** (`Sim/Plan.md`, G6; the paper's Games 6 and 7): the response of each slot
is computed at round 2, with the piece, and the vector of the slot is computed back from it. -/
def g6Run (A : IdealAdversary S) : ProbComp Bool :=
  drawRun H F (fun rho p _ => draw6 H F rho p) A

/-- **The game G7** (`Sim/Plan.md`, G7; the paper's Game 8, without its flag): as `g6Run`,
but a slot whose challenge is not short with the piece is drawn as the simulator draws it. -/
noncomputable def g7Run (coin : ProbComp Bool) (short : S.Chal → S.Piece → Prop)
    (A : IdealAdversary S) : ProbComp Bool :=
  drawRun H F (fun rho p _ => draw7 H F coin short rho p) A

/-- The chance that the challenge of a uniform seed is not short with a given piece. -/
noncomputable def notShortProb (short : S.Chal → S.Piece → Prop) (p : S.Piece) : ℝ≥0∞ :=
  prEvent (($ᵗ H.Seed : ProbComp H.Seed) >>= fun seed =>
    (pure (¬ short (H.ball seed) p) : ProbComp Prop))

/-- **One slot of G6 against one slot of G7**: they differ only at a seed whose challenge is
not short with the piece. -/
theorem draw6_addLe_draw7 (coin : ProbComp Bool) (short : S.Chal → S.Piece → Prop) (rho : B32)
    (p : S.Piece) :
    AddLe (draw6 H F rho p) (draw7 H F coin short rho p) (notShortProb H short p) := fun K => by
  classical
  unfold draw6 draw7 notShortProb
  rw [bind_assoc, bind_assoc]
  refine prEvent_bind_le_add_of_support _ _ _ _ fun seed _ => ?_
  by_cases h : short (H.ball seed) p
  · rw [ite_eq_left h]
    exact le_self_add
  · rw [prEvent_pure_prop, ite_eq_left h]
    exact (prEvent_le_one _).trans le_add_self

/-- **One signing query at two slot draws, additively.** If the draws of each slot compare
within `e`, the answers to a signing query compare within `K * e` where the query is a `round2`
on a session that waits for it, and are the same program elsewhere. -/
theorem simSignD_addLe (D₁ D₂ : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) {e : ℝ≥0∞}
    (hD : ∀ s, AddLe (D₁ s) (D₂ s) e) (q : SignQuery S) (st : SimState H) :
    AddLe ((simSignD H F D₁ q).run st) ((simSignD H F D₂ q).run st)
      ((signCost H q st : ℝ≥0∞) * ((S.slots : ℝ≥0∞) * e)) := by
  cases q with
  | round2 sid cmt =>
    change AddLe ((simSignD H F D₁ (.round2 sid cmt)) st)
      ((simSignD H F D₂ (.round2 sid cmt)) st) _
    unfold simSignD
    dsimp only
    split
    · rename_i k msg ctx n own hk hs
      have hc : signCost H (SignQuery.round2 sid cmt) st = 1 := by
        simp only [signCost, hs, hk, isCommitted, Option.isSome_some, and_self, ite_true]
      rw [hc, Nat.cast_one, one_mul]
      split
      · exact AddLe.bind_left (AddLe.slots _ _ _ _ hD) _
      · exact (AddLe.refl _).mono zero_le
    · exact (AddLe.refl _).mono zero_le
  | _ => exact (AddLe.of_eq rfl).mono zero_le

/-- **One query of the adversary against two signers with a slot draw, additively.** -/
theorem drawSim_addLe (D₁ D₂ : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk)) {e : ℝ≥0∞}
    (hD : ∀ s, AddLe (D₁ s) (D₂ s) e) (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H) :
    AddLe ((simRunImpl (drawSim H F D₁) t).run s) ((simRunImpl (drawSim H F D₂) t).run s)
      ((runCost H t s : ℝ≥0∞) * ((S.slots : ℝ≥0∞) * e)) := by
  rcases t with t | q
  · exact (AddLe.of_eq rfl).mono zero_le
  · change AddLe
      (flatSt <$> ((simSignD H F D₁ q).run s.2 >>= fun a => pure ((a.1, s.1.after q), a.2)))
      (flatSt <$> ((simSignD H F D₂ q).run s.2 >>= fun a => pure ((a.1, s.1.after q), a.2))) _
    exact (AddLe.bind_left (simSignD_addLe H F _ _ hD q s.2) _).map flatSt

/-- **The sessions that wait pay for the slots drawn**, for a query of the adversary against a
signer with any slot draw. -/
theorem drawSim_wait (D : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk))
    (t : (IdealSpec S).Domain) (s : SimTrack S × SimState H)
    (z : (IdealSpec S).Range t × (SimTrack S × SimState H))
    (hz : z ∈ support ((simRunImpl (drawSim H F D) t).run s)) :
    runCost H t s + waiting z.2.2.sess ≤
      waiting s.2.sess + if isIdealAttemptStart S t = true then 1 else 0 := by
  rcases t with (n | t) | q
  · change z ∈ support (flatSt <$> ((fun a => (a, s.2)) <$>
      (liftM (unifSpec.query n) : ProbComp _) >>= fun a => pure ((a.1, s.1), a.2))) at hz
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [support_map] at hw
    obtain ⟨a, -, rfl⟩ := hw
    rw [hy]
    change 0 + waiting s.2.sess ≤ waiting s.2.sess + 0
    omega
  · change z ∈ support (flatSt <$> ((simHash H t).run s.2 >>= fun a =>
      pure ((a.1, s.1), a.2))) at hz
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    have h1 := simHash_sess H t s.2 w hw
    rw [hy]
    change 0 + waiting w.2.sess ≤ waiting s.2.sess + 0
    rw [h1]
    omega
  · change z ∈ support (flatSt <$> ((simSignD H F D q).run s.2 >>=
      fun a => pure ((a.1, s.1.after q), a.2))) at hz
    rw [support_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨w, hw, hy⟩ := (mem_support_bind_iff _ _ _).mp hy
    rw [support_pure, Set.mem_singleton_iff] at hy
    rw [hy]
    exact simSignD_wait H F _ q s.2 w hw

/-- **Two slot draws over a run, additively.** If the draws of each slot compare within `e`,
then for a program that starts at most `qS` attempts, from a state in which no session waits
for its `round2`, the runs against the two signers compare within `qS * (K * e)`. -/
theorem drawSim_run_addLe (D₁ D₂ : Slot S → ProbComp (H.Seed × Option S.Mask × S.Rk))
    {e : ℝ≥0∞} (hD : ∀ s, AddLe (D₁ s) (D₂ s) e) {α : Type} (oa : OracleComp (IdealSpec S) α)
    {qS : ℕ} (hq : oa.IsQueryBoundP (fun t => isIdealAttemptStart S t = true) qS)
    (s₀ : SimTrack S × SimState H) (h0 : waiting s₀.2.sess = 0) :
    AddLe ((simulateQ (simRunImpl (drawSim H F D₁)) oa).run s₀)
      ((simulateQ (simRunImpl (drawSim H F D₂)) oa).run s₀)
      ((qS : ℝ≥0∞) * ((S.slots : ℝ≥0∞) * e)) := by
  have key := AddLe.simulateQ_run (simRunImpl (drawSim H F D₁)) (simRunImpl (drawSim H F D₂))
    ((S.slots : ℝ≥0∞) * e) (fun t => isIdealAttemptStart S t = true) (runCost H)
    (fun s => waiting s.2.sess) (fun t s => drawSim_addLe H F D₁ D₂ hD t s)
    (fun t s z hz => drawSim_wait H F D₁ t s z hz) oa hq s₀
  rwa [h0, zero_add] at key

/-- The mean, over the dealer's piece, of the chance that the challenge of a uniform seed is
not short with it, is the probability of the law of the short challenges. -/
theorem lintegral_notShortProb (short : S.Chal → S.Piece → Prop) :
    letI : MeasurableSpace S.Piece := ⊤
    ∫⁻ p, notShortProb H short p ∂𝒟[S.dealerPiece] =
      Pr{let x ← (do
          let seed ← ($ᵗ H.Seed : ProbComp H.Seed)
          let p ← S.dealerPiece
          return (seed, p) : ProbComp (H.Seed × S.Piece))}[¬ short (H.ball x.1) x.2] := by
  let : MeasurableSpace S.Piece := ⊤
  unfold notShortProb
  rw [← prEvent_bind_eq_lintegral', OracleComp.prEvent_bind_bind_swap]
  simp only [map_bind, map_pure]

/-- **The hop G7** (`Sim/Plan.md`, G7; the paper's Game 8). Under the law of the short
challenges, for an adversary that starts at most `qS` attempts: the game `g6Run`, in which
every slot is drawn with the piece, is won at most as often as the game `g7Run`, in which a
slot whose challenge is not short with the piece is drawn as the simulator draws it, plus the
term `negl`. -/
theorem g6_le_g7 (coin : ProbComp Bool) {T : Terms} {short : S.Chal → S.Piece → Prop}
    (A : IdealAdversary S) {qS qRO : ℕ} (hS : ShortLaw H T short (slotSessions S qS))
    (hA : A.Bounded qS qRO) :
    Pr{let b ← g6Run H F A}[b = true] ≤ Pr{let b ← g7Run H F coin short A}[b = true] + T.negl := by
  let : MeasurableSpace S.Piece := ⊤
  refine le_trans ?_ (add_le_add le_rfl hS)
  unfold g6Run g7Run drawRun
  simp only [map_bind]
  refine prEvent_bind_le_add_err _ _ _ _ fun rho _ =>
    prEvent_bind_le_add_err _ _ _ _ fun z hz => ?_
  have h0 : waiting z.2.sess = 0 := by
    rw [simBase_sess H _ _ z hz]
    exact waiting_none
  have key := prEvent_bind_le_add_lintegral S.dealerPiece
    (fun piece => (fun b => b = true) <$> drawTail H F (fun _ => draw6 H F rho piece) A rho z piece)
    (fun piece => (fun b => b = true) <$>
      drawTail H F (fun _ => draw7 H F coin short rho piece) A rho z piece)
    (fun piece => (qS : ℝ≥0∞) * ((S.slots : ℝ≥0∞) * notShortProb H short piece))
    fun piece _ => by
      unfold drawTail
      exact (AddLe.bind_left (drawSim_run_addLe H F (fun _ => draw6 H F rho piece)
        (fun _ => draw7 H F coin short rho piece)
        (fun _ => draw6_addLe_draw7 H F coin short rho piece)
        (A.main z.1.2 (S.partialKey rho piece)
          (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))
        (hA.1 _ _ _)
        (⟨[], []⟩, { z.2 with key := some ⟨A.honest, rho, S.partialKey rho piece,
          S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
          S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩ }) h0) _).prEvent_le _
  refine key.trans (add_le_add le_rfl (le_of_eq ?_))
  rw [lintegral_const_mul _ Measurable.of_discrete, lintegral_const_mul _ Measurable.of_discrete,
    lintegral_notShortProb, ← mul_assoc]
  unfold slotSessions
  rw [Nat.cast_mul, mul_comm (S.slots : ℝ≥0∞)]
  simp only [map_bind]

end Group101Proof
