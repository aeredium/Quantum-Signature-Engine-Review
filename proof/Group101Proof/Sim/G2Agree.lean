import Group101Proof.Sim.G2Games
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# The honest signer and G2b agree until the bad state

`Sim/Plan.md`, section 5, game G2, step 1 of the route by a bad state. The honest signer on
the state of G2b (`simL`) and the signer of G2b (`simB`) are two handlers on one state. This
file proves that they agree until the flag is raised:

* `AgreeG`: two programs give every event the same probability jointly with a result that is
  not bad. `AgreeG.refl`, `of_evalDistEq`, `of_bad`, `map`, `bind_pre`, `bind`: how the
  relation passes through a program;
* `hash2_agree`, `base2_agree`, `base2_run_agree`: a hash query, one query and a public
  operation of the scheme, from a state with the flag down;
* `openAt_agree`, `openCmt_agree`: the first message of an attempt. Where the input of the
  commitments is new, the honest signer draws a uniform answer and reads 32 bytes of it, and
  G2b draws 32 bytes and fills the answer; the two have one distribution (`cmtRead_joint`).
  Where the input is not new both raise the flag;
* `signWith_agree`, `simLB_agree`: a signing query, and a query of the adversary;
* `g1L_g2b_agree`: the two games give every event the same probability jointly with a last
  state in which the flag is down. It is proven with the library's theorem for two handlers
  that agree until a bad state (`prEvent_simulateQ_run_and_not_bad_eq`);
* `g1L_g2b_bad_eq`, `g1L_le_g2b`, `g2b_le_g1L`: the flag is raised equally often in the two
  games, and each game is won at most as often as the other with the flag down, plus the
  probability of the flag. Both directions are proven.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

/-- **Two programs agree away from a bad result**: every event has the same probability in
both, jointly with a result that is not bad. -/
def AgreeG {γ : Type} (bad : γ → Prop) (mx my : ProbComp γ) : Prop :=
  ∀ q : γ → Prop, Pr{let z ← mx}[q z ∧ ¬bad z] = Pr{let z ← my}[q z ∧ ¬bad z]

namespace AgreeG

variable {γ δ : Type}

/-- A program agrees with itself. -/
theorem refl (bad : γ → Prop) (mx : ProbComp γ) : AgreeG bad mx mx := fun _ => rfl

/-- Two programs with one distribution agree. -/
theorem of_evalDistEq (bad : γ → Prop) {mx my : ProbComp γ} (h : mx =ᵈ my) :
    AgreeG bad mx my := fun _ => h.prEvent_eq _

/-- Two programs all of whose results are bad agree. -/
theorem of_bad (bad : γ → Prop) {mx my : ProbComp γ} (hx : ∀ z ∈ support mx, bad z)
    (hy : ∀ z ∈ support my, bad z) : AgreeG bad mx my := fun q => by
  rw [prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 (hx z hz),
    prEvent_eq_zero_of_forall_mem_support _ _ fun z hz h => h.2 (hy z hz)]

/-- The relation passes through a function of the result that keeps what is bad. -/
theorem map {bad : γ → Prop} {bad' : δ → Prop} {mx my : ProbComp γ} (g : γ → δ)
    (hg : ∀ z, bad' (g z) ↔ bad z) (h : AgreeG bad mx my) :
    AgreeG bad' (g <$> mx) (g <$> my) := fun q => by
  rw [prEvent_map, prEvent_map]
  have e := h (fun z => q (g z))
  rw [prEvent_congr_of_support mx (fun z => q (g z) ∧ ¬bad' (g z)) (fun z => q (g z) ∧ ¬bad z)
      fun z _ => and_congr_right' (not_congr (hg z)),
    prEvent_congr_of_support my (fun z => q (g z) ∧ ¬bad' (g z)) (fun z => q (g z) ∧ ¬bad z)
      fun z _ => and_congr_right' (not_congr (hg z))]
  exact e

/-- The relation passes through a last step that computes a function of the result and keeps
what is bad. -/
theorem bind_pure {bad : γ → Prop} {bad' : δ → Prop} {mx my : ProbComp γ} (g : γ → δ)
    (hg : ∀ z, bad' (g z) ↔ bad z) (h : AgreeG bad mx my) :
    AgreeG bad' (mx >>= fun z => pure (g z)) (my >>= fun z => pure (g z)) := by
  have e := AgreeG.map g hg h
  rwa [map_eq_bind_pure_comp, map_eq_bind_pure_comp] at e

/-- Two programs that agree away from a bad result give a bad result equally often. -/
theorem bad_eq {bad : γ → Prop} {mx my : ProbComp γ} (h : AgreeG bad mx my) :
    Pr{let z ← mx}[bad z] = Pr{let z ← my}[bad z] := by
  have hgood := h fun _ => True
  simp only [true_and] at hgood
  have h₁ := prEvent_add_prEvent_not_eq_prEvent_true mx bad
  have h₂ := prEvent_add_prEvent_not_eq_prEvent_true my bad
  rw [OracleComp.prEvent_true_eq_one] at h₁ h₂
  have hne : Pr{let z ← my}[¬bad z] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)
  rw [ENNReal.eq_sub_of_add_eq (hgood ▸ hne) h₁, ENNReal.eq_sub_of_add_eq hne h₂, hgood]

/-- The relation passes under a first part that is the same program. -/
theorem bind_pre {α : Type} (bad : γ → Prop) (mx : ProbComp α) {f g : α → ProbComp γ}
    (h : ∀ a, AgreeG bad (f a) (g a)) : AgreeG bad (mx >>= f) (mx >>= g) := fun q => by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  exact tsum_congr fun a => by rw [h a q]

/-- **The relation passes along a bind.** The first parts agree away from a bad result; from
a result that is not bad the second parts agree; from a bad result both second parts give a
bad result only. -/
theorem bind {bad : γ → Prop} {bad' : δ → Prop} {mx my : ProbComp γ} {f g : γ → ProbComp δ}
    (h : AgreeG bad mx my) (hfg : ∀ z, ¬bad z → AgreeG bad' (f z) (g z))
    (hf : ∀ z, bad z → ∀ w ∈ support (f z), bad' w)
    (hg : ∀ z, bad z → ∀ w ∈ support (g z), bad' w) :
    AgreeG bad' (mx >>= f) (my >>= g) := fun q => by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_congr fun z => ?_
  by_cases hz : bad z
  · rw [prEvent_eq_zero_of_forall_mem_support (f z) _ fun w hw hq => hq.2 (hf z hz w hw),
      prEvent_eq_zero_of_forall_mem_support (g z) _ fun w hw hq => hq.2 (hg z hz w hw),
      mul_zero, mul_zero]
  · rw [hfg z hz q]
    congr 1
    have e := h (fun w => w = z)
    rwa [prEvent_congr_of_support mx (fun w => w = z ∧ ¬bad w) (fun w => w = z)
        fun w _ => ⟨fun hw => hw.1, fun hw => ⟨hw, hw ▸ hz⟩⟩,
      prEvent_congr_of_support my (fun w => w = z ∧ ¬bad w) (fun w => w = z)
        fun w _ => ⟨fun hw => hw.1, fun hw => ⟨hw, hw ▸ hz⟩⟩] at e

end AgreeG

variable {S : Scheme} (H : HashShape S)

/-- **The bad state** of the games on the state `G2St`: the flag is raised. -/
def Bad2 (x : G2St H) : Prop := x.bad = true

/-- **A hash query of the honest signer and of G2b, from a state with the flag down.** -/
theorem hash2_agree (t : S.ιRO) (x : G2St H) (hx : x.bad = false) :
    AgreeG (fun z : S.roSpec.Range t × G2St H => Bad2 H z.2) ((hash2 H true t).run x)
      ((hash2 H false t).run x) := by
  unfold hash2
  rw [keepBad_of_not _ x hx, keepBad_of_not _ x hx]
  split
  · refine AgreeG.of_bad _ (fun z hz => ?_) (fun z hz => ?_)
    · rw [ite_eq_left rfl, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      rfl
    · rw [ite_eq_right Bool.false_ne_true, support_map] at hz
      obtain ⟨r, -, rfl⟩ := hz
      rfl
  · exact AgreeG.refl _ _

/-- A hash query of either game keeps a raised flag raised. -/
theorem hash2_mono (lz : Bool) (t : S.ιRO) (x : G2St H) (hx : Bad2 H x)
    (z : S.roSpec.Range t × G2St H) (hz : z ∈ support ((hash2 H lz t).run x)) : Bad2 H z.2 :=
  keepBad_mono _ x hx z hz

/-- One query on the oracles of either game keeps a raised flag raised. -/
theorem base2_mono (lz : Bool) (t : (unifSpec + S.roSpec).Domain) (x : G2St H) (hx : Bad2 H x)
    (z : (unifSpec + S.roSpec).Range t × G2St H)
    (hz : z ∈ support ((baseOf H (hash2 H lz) t).run x)) : Bad2 H z.2 := by
  rcases t with n | t
  · change z ∈ support ((fun a => (a, x)) <$> (liftM (unifSpec.query n) : ProbComp _)) at hz
    rw [support_map] at hz
    obtain ⟨a, -, rfl⟩ := hz
    exact hx
  · exact hash2_mono H lz t x hx z hz

/-- **One query on the oracles of the two games, from a state with the flag down.** -/
theorem base2_agree (t : (unifSpec + S.roSpec).Domain) (x : G2St H) (hx : ¬Bad2 H x) :
    AgreeG (fun z : (unifSpec + S.roSpec).Range t × G2St H => Bad2 H z.2)
      ((baseOf H (hash2 H true) t).run x) ((baseOf H (hash2 H false) t).run x) := by
  rcases t with n | t
  · exact AgreeG.refl _ _
  · exact hash2_agree H t x (Bool.eq_false_iff.mpr hx)

/-- **A public operation of the scheme on the oracles of the two games**, from any state. -/
theorem base2_run_agree {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (x : G2St H) :
    AgreeG (fun z : α × G2St H => Bad2 H z.2)
      ((simulateQ (baseOf H (hash2 H true)) oa).run x)
      ((simulateQ (baseOf H (hash2 H false)) oa).run x) :=
  OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq
    (baseOf H (hash2 H true)) (baseOf H (hash2 H false)) (Bad2 H)
    (fun t s hs => base2_agree H t s hs) (base2_mono H true) (base2_mono H false) oa x

/-- A public operation of the scheme on the oracles of either game keeps a raised flag
raised. -/
theorem base2_run_mono (lz : Bool) {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α)
    (x : G2St H) (hx : Bad2 H x) (z : α × G2St H)
    (hz : z ∈ support ((simulateQ (baseOf H (hash2 H lz)) oa).run x)) : Bad2 H z.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (baseOf H (hash2 H lz)) (Bad2 H) (base2_mono H lz) oa hx z hz

/-- **The first message of an attempt, for given masks, in the two games**, from a state with
the flag down. -/
theorem openAt_agree (k : SimKey S) (sid : B32) (m : Slot S → S.Mask) (x : G2St H)
    (hx : x.bad = false) :
    AgreeG (fun z : B32 × G2St H => Bad2 H z.2) (openAt H true k sid m x)
      (openAt H false k sid m x) := by
  unfold openAt
  rw [ite_eq_left rfl, ite_eq_right Bool.false_ne_true]
  rcases ht : tabL x (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) with _ | u
  · dsimp only
    rw [hx]
    have h := (cmtRead_joint H k.tr k.h (fun s => S.commit k.rho (m s))).bind_left
      fun y : B32 × S.roSpec.Range (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) =>
        (pure (y.1, ({ x with
          kept := Function.update x.kept sid (some ⟨m, fun s => S.commit k.rho (m s), y.1⟩)
          pend := x.pend.cacheQuery (H.cmtIn k.tr k.h fun s => S.commit k.rho (m s)) y.2
          bad := false } : G2St H)) : ProbComp (B32 × G2St H))
    simp only [bind_assoc, pure_bind] at h
    refine AgreeG.of_evalDistEq _ ?_
    obtain ⟨st, kept, pend, bad⟩ := x
    dsimp only at hx ⊢
    subst hx
    simpa only [Option.isSome_none, Bool.or_false] using h
  · dsimp only
    refine AgreeG.of_bad _ (fun z hz => ?_) (fun z hz => ?_)
    · rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      rfl
    · obtain ⟨c, -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      obtain ⟨u', -, hz⟩ := (mem_support_bind_iff _ _ _).mp hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      rw [hz]
      change (x.bad || (some u).isSome) = true
      rw [Option.isSome_some, Bool.or_true]

/-- **The first message of an attempt in the two games**, from a state with the flag down. -/
theorem openCmt_agree (k : SimKey S) (sid : B32) (x : G2St H) (hx : x.bad = false) :
    AgreeG (fun z : B32 × G2St H => Bad2 H z.2) (openCmt H true k sid x)
      (openCmt H false k sid x) :=
  AgreeG.bind_pre _ _ fun m => openAt_agree H k sid m x hx

variable {H}

/-- **A signing query, for two signers whose oracles and first messages agree**, from a state
with the flag down. The reveal is the same program in both. -/
theorem signWith_agree
    (B₁ B₂ : QueryImpl (unifSpec + S.roSpec) (StateT (G2St H) ProbComp))
    (op₁ op₂ : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (hB : ∀ {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (x : G2St H),
      AgreeG (fun z : α × G2St H => Bad2 H z.2) ((simulateQ B₁ oa).run x)
        ((simulateQ B₂ oa).run x))
    (hop : ∀ k sid x, x.bad = false →
      AgreeG (fun z : B32 × G2St H => Bad2 H z.2) (op₁ k sid x) (op₂ k sid x))
    (p : S.Piece) (q : SignQuery S) (x : G2St H) (hx : x.bad = false) :
    AgreeG (fun z : (signSpec S).Range q × G2St H => Bad2 H z.2) (signWith B₁ op₁ rv p q x)
      (signWith B₂ op₂ rv p q x) := by
  cases q with
  | start sid msg ctx =>
    unfold signWith
    dsimp only
    split
    · exact AgreeG.bind_pure _ (fun _ => Iff.rfl) (hop _ sid x hx)
    · exact AgreeG.refl _ _
  | next sid =>
    unfold signWith
    dsimp only
    split
    · split
      · exact AgreeG.bind_pure _ (fun _ => Iff.rfl) (hop _ sid x hx)
      · exact AgreeG.refl _ _
    · exact AgreeG.refl _ _
  | round2 sid cmt => exact AgreeG.refl _ _
  | round3 sid w =>
    unfold signWith
    dsimp only
    split
    · exact AgreeG.bind_pure _ (fun _ => Iff.rfl) (hB _ x)
    · exact AgreeG.refl _ _
  | finish sid z =>
    unfold signWith
    dsimp only
    split
    · exact AgreeG.bind_pure _ (fun _ => Iff.rfl) (hB _ x)
    · exact AgreeG.refl _ _

variable (H)

/-- The oracles of a signer `sim2` are the oracles of its hash. -/
theorem sim2_base (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (p : S.Piece) : (sim2 hsh op rv p).base = baseOf H hsh := by
  ext t
  rcases t with n | t
  · rfl
  · rfl

/-- A sampling or hash query of the adversary against a signer `sim2`, written out. -/
theorem sim2_run_inl (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (p : S.Piece) (t : (unifSpec + S.roSpec).Domain) (s : SimTrack S × G2St H) :
    (simRunImpl (sim2 hsh op rv p) (Sum.inl t)).run s =
      (fun a : (unifSpec + S.roSpec).Range t × G2St H => (a.1, (s.1, a.2))) <$>
        (baseOf H hsh t).run s.2 := by
  change flatSt <$> (((sim2 hsh op rv p).base t).run s.2 >>= fun a =>
    pure ((a.1, s.1), a.2)) = _
  rw [sim2_base, map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- A signing query of the adversary against a signer `sim2`, written out. -/
theorem sim2_run_inr (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (p : S.Piece) (q : SignQuery S) (s : SimTrack S × G2St H) :
    (simRunImpl (sim2 hsh op rv p) (Sum.inr q)).run s =
      (fun a : (signSpec S).Range q × G2St H => (a.1, (s.1.after q, a.2))) <$>
        (keepBad (signWith (baseOf H hsh) op rv p q)).run s.2 := by
  change flatSt <$> ((keepBad (signWith (baseOf H hsh) op rv p q)).run s.2 >>= fun a =>
    pure ((a.1, s.1.after q), a.2)) = _
  rw [map_bind]
  simp only [map_pure]
  rw [map_eq_bind_pure_comp]
  rfl

/-- One query of the adversary against a signer `sim2` whose hash keeps a raised flag raised
keeps it raised. -/
theorem sim2_mono (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (hh : ∀ t x, Bad2 H x → ∀ z ∈ support ((baseOf H hsh t).run x), Bad2 H z.2)
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G2St H) (hs : Bad2 H s.2)
    (z : (IdealSpec S).Range t × (SimTrack S × G2St H))
    (hz : z ∈ support ((simRunImpl (sim2 hsh op rv p) t).run s)) : Bad2 H z.2.2 := by
  rcases t with t | q
  · rw [sim2_run_inl, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact hh t s.2 hs a ha
  · rw [sim2_run_inr, support_map] at hz
    obtain ⟨a, ha, rfl⟩ := hz
    exact keepBad_mono _ s.2 hs a ha

/-- **One query of the adversary against the honest signer and against the signer of G2b**,
from a state with the flag down. -/
theorem simLB_agree (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G2St H)
    (hs : ¬Bad2 H s.2) :
    AgreeG (fun z : (IdealSpec S).Range t × (SimTrack S × G2St H) => Bad2 H z.2.2)
      ((simRunImpl (simL H p) t).run s) ((simRunImpl (simB H p) t).run s) := by
  have hx : s.2.bad = false := Bool.eq_false_iff.mpr hs
  rcases t with t | q
  · rw [sim2_run_inl, sim2_run_inl]
    exact AgreeG.map _ (fun _ => Iff.rfl) (base2_agree H t s.2 hs)
  · rw [sim2_run_inr, sim2_run_inr, keepBad_of_not _ s.2 hx, keepBad_of_not _ s.2 hx]
    exact AgreeG.map _ (fun _ => Iff.rfl)
      (signWith_agree _ _ _ _ _ (fun oa x => base2_run_agree H oa x)
        (fun k sid x hx' => openCmt_agree H k sid x hx') p q s.2 hx)

/-- **The second stage against the honest signer and against the signer of G2b**, from any
state. -/
theorem simLB_run_agree (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α)
    (s : SimTrack S × G2St H) :
    AgreeG (fun z : α × (SimTrack S × G2St H) => Bad2 H z.2.2)
      ((simulateQ (simRunImpl (simL H p)) oa).run s)
      ((simulateQ (simRunImpl (simB H p)) oa).run s) :=
  OracleComp.ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq
    (simRunImpl (simL H p)) (simRunImpl (simB H p)) (fun s => Bad2 H s.2)
    (fun t s hs => simLB_agree H p t s hs)
    (fun t s hs z hz => sim2_mono H _ (base2_mono H true) _ _ p t s hs z hz)
    (fun t s hs z hz => sim2_mono H _ (base2_mono H false) _ _ p t s hs z hz) oa s

/-- The second stage against a signer `sim2` whose hash keeps a raised flag raised keeps it
raised. -/
theorem sim2_run_mono (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (hh : ∀ t x, Bad2 H x → ∀ z ∈ support ((baseOf H hsh t).run x), Bad2 H z.2)
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (p : S.Piece) {α : Type} (oa : OracleComp (IdealSpec S) α) (s : SimTrack S × G2St H)
    (hs : Bad2 H s.2) (z : α × (SimTrack S × G2St H))
    (hz : z ∈ support ((simulateQ (simRunImpl (sim2 hsh op rv p)) oa).run s)) :
    Bad2 H z.2.2 :=
  OracleComp.ProgramLogic.Relational.forall_mem_support_simulateQ_run_of_bad
    (simRunImpl (sim2 hsh op rv p)) (fun s => Bad2 H s.2)
    (fun t s hs z hz => sim2_mono H hsh hh op rv p t s hs z hz) oa hs z hz

/-- What follows the first stage in a game `game2`, from its outcome `z`. -/
def tail2 (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (A : IdealAdversary S) (rho : B32) (z : ((Party → S.Rk) × A.St) × G2St H) :
    ProbComp (Bool × G2St H) :=
  S.dealerPiece >>= fun piece =>
    (simulateQ (simRunImpl (sim2 hsh op rv piece))
        (A.main z.1.2 (S.partialKey rho piece)
          (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))))).run
      (⟨[], []⟩, z.2.setKey ⟨A.honest, rho, S.partialKey rho piece,
        S.trOf (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))),
        S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece))⟩) >>= fun y =>
    (simulateQ (baseOf H hsh)
        (S.mldsa.verify (S.publicKey rho (keySum A z.1.1 (S.partialKey rho piece)))
          (y.1.1, y.1.2.1) y.1.2.2)).run y.2.2 >>= fun v =>
    pure (v.1 && !decide ((y.1.1, y.1.2.1) ∈ y.2.1.signed), v.2)

/-- A game `game2` is its first stage followed by `tail2`. -/
theorem game2_eq (hsh : (t : S.ιRO) → StateT (G2St H) ProbComp (S.roSpec.Range t))
    (op : SimKey S → B32 → G2St H → ProbComp (B32 × G2St H))
    (rv : SimKey S → B32 → B32 → G2St H → ProbComp (Option ((Slot S → S.Rk) × B32) × G2St H))
    (A : IdealAdversary S) :
    game2 hsh op rv A = (($ᵗ B32 : ProbComp B32) >>= fun rho =>
      (simulateQ (baseOf H hsh) (A.choose rho)).run (G2St.init H) >>= fun z =>
        tail2 H hsh op rv A rho z) := rfl

/-- What follows the first stage keeps a raised flag raised. -/
theorem tail2_mono (lz : Bool) (A : IdealAdversary S) (rho : B32)
    (z : ((Party → S.Rk) × A.St) × G2St H) (hz : Bad2 H z.2) (w : Bool × G2St H)
    (hw : w ∈ support (tail2 H (hash2 H lz) (openCmt H lz) (revealKept H) A rho z)) :
    Bad2 H w.2 := by
  unfold tail2 at hw
  obtain ⟨piece, -, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  exact base2_run_mono H lz _ _
    (sim2_run_mono H _ (base2_mono H lz) _ _ piece _ _ hz y hy) v hv

/-- **The game of the honest signer on the state of G2b and the game G2b agree until the bad
state** (`Sim/Plan.md`, G2, step 1): every event of the outcome and of the last state has the
same probability in both, jointly with a last state in which the flag is down. -/
theorem g1L_g2b_agree (A : IdealAdversary S) :
    AgreeG (fun z : Bool × G2St H => Bad2 H z.2) (g1LRun H A) (g2bRun H A) := by
  unfold g1LRun g2bRun
  rw [game2_eq, game2_eq]
  refine AgreeG.bind_pre _ _ fun rho => ?_
  refine AgreeG.bind (base2_run_agree H (A.choose rho) (G2St.init H)) (fun z _ => ?_)
    (fun z hz w hw => tail2_mono H true A rho z hz w hw)
    (fun z hz w hw => tail2_mono H false A rho z hz w hw)
  unfold tail2
  refine AgreeG.bind_pre _ _ fun piece => ?_
  refine AgreeG.bind (bad := fun y : _ × (SimTrack S × G2St H) => Bad2 H y.2.2)
    (simLB_run_agree H piece _ _) (fun y _ => ?_) (fun y hy w hw => ?_) (fun y hy w hw => ?_)
  · exact AgreeG.bind_pure _ (fun _ => Iff.rfl) (base2_run_agree H _ y.2.2)
  · obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact base2_run_mono H true _ _ hy v hv
  · obtain ⟨v, hv, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
    rw [support_pure, Set.mem_singleton_iff] at hw
    rw [hw]
    exact base2_run_mono H false _ _ hy v hv

/-- **The flag is raised equally often in the game of the honest signer and in G2b.** -/
theorem g1L_g2b_bad_eq (A : IdealAdversary S) :
    Pr{let z ← g1LRun H A}[z.2.bad = true] = Pr{let z ← g2bRun H A}[z.2.bad = true] :=
  AgreeG.bad_eq (g1L_g2b_agree H A)

/-- **The honest signer against G2b, one direction** (`Sim/Plan.md`, G2, step 1): the game of
the honest signer is won at most as often as G2b is won with the flag down, plus the
probability that the flag is raised in G2b. -/
theorem g1L_le_g2b (A : IdealAdversary S) :
    Pr{let z ← g1LRun H A}[z.1 = true] ≤
      Pr{let z ← g2bRun H A}[z.1 = true ∧ ¬z.2.bad = true] +
        Pr{let z ← g2bRun H A}[z.2.bad = true] := by
  rw [prEvent_eq_prEvent_and_add_prEvent_and_not (g1LRun H A) (fun z => z.1 = true)
    (fun z => ¬z.2.bad = true)]
  refine add_le_add (le_of_eq (g1L_g2b_agree H A fun z => z.1 = true)) ?_
  rw [← g1L_g2b_bad_eq]
  exact prEvent_mono_of_support _ _ _ fun z _ hz => not_not.mp hz.2

/-- **The honest signer against G2b, the other direction**: G2b is won at most as often as
the game of the honest signer is won with the flag down, plus the probability that the flag
is raised in G2b. -/
theorem g2b_le_g1L (A : IdealAdversary S) :
    Pr{let z ← g2bRun H A}[z.1 = true] ≤
      Pr{let z ← g1LRun H A}[z.1 = true ∧ ¬z.2.bad = true] +
        Pr{let z ← g2bRun H A}[z.2.bad = true] := by
  rw [prEvent_eq_prEvent_and_add_prEvent_and_not (g2bRun H A) (fun z => z.1 = true)
    (fun z => ¬z.2.bad = true)]
  refine add_le_add (le_of_eq (g1L_g2b_agree H A fun z => z.1 = true).symm) ?_
  exact prEvent_mono_of_support _ _ _ fun z _ hz => not_not.mp hz.2

end Group101Proof
