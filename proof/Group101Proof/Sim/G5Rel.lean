import Group101Proof.Sim.G5Draws

/-!
# The map of a state of G4 onto a state of `g5Run`, and the oracles

`Sim/PlanG5.md`, sections 1 (c) and 3. The game G4 runs on the state `G3St`; the game `g5Run`
runs on the state of the simulator with the seeds and the masks kept between rounds 2 and 3.
This file gives the map and the relation of the two states, and proves that a hash query and
a public operation of the scheme keep it until the bad state `Bad5`:

* `conv5`, `sess5`, `projF`, `proj5`: the state of the simulator for a state of G4: the table,
  the list of the inputs asked, the list `seen` as the commitment hashes seen, the list
  `muSeen`, the key, the sessions with the vectors found put where the simulator keeps them,
  and the flag down;
* `KeptAt`, `KeptOK`: what ties the seeds and the masks kept in `g5Run` to a state of G4:
  for a session that has revealed with vectors found, the masks are those G4 keeps of round
  1, and the table holds the answer of the message hash and, at the challenge input of every
  slot, the seed written as an answer;
* `Rel5`: the relation of the two states;
* `Bad5.mono`, `Bad5.down`: the bad state stays, and what a state that is not bad has;
* `hash_rel5`, `base_rel5`, `base_run_rel5`: a hash query, one query and a public operation
  of the scheme on the oracles of G4 and on those of the simulator, from related states.

No hypothesis is used.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable {S : Scheme} {H : HashShape S}

/-- Two states of the simulator with the same seven parts are one state. -/
theorem simState_ext {a b : SimState H} (h1 : a.tab = b.tab) (h2 : a.asked = b.asked)
    (h3 : a.cmtSeen = b.cmtSeen) (h4 : a.muSeen = b.muSeen) (h5 : a.key = b.key)
    (h6 : a.sess = b.sess) (h7 : a.failed = b.failed) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := b
  dsimp only at h1 h2 h3 h4 h5 h6 h7
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

/-- **A session as the simulator keeps it**: a session that has revealed carries the vectors
found, which the game G4 keeps beside its state. -/
def conv5 (fd : Option (Party → Slot S → S.Rk)) : Option (SimSess S) → Option (SimSess S)
  | some ⟨msg, ctx, n, .revealed cmts _ own z⟩ => some ⟨msg, ctx, n, .revealed cmts fd own z⟩
  | v => v

/-- A session that has not revealed is kept as it is. -/
theorem conv5_of_not (fd : Option (Party → Slot S → S.Rk)) (v : Option (SimSess S))
    (h : isRevealed v = false) : conv5 fd v = v := by
  rcases v with _ | ⟨msg, ctx, n, ph⟩
  · rfl
  · rcases ph with c | ⟨cmts, f0, own, z⟩ | ⟨w, z⟩ | _
    · rfl
    · cases h
    · rfl
    · rfl

/-- Whether a session has revealed is not changed. -/
theorem isRevealed_conv5 (fd : Option (Party → Slot S → S.Rk)) (v : Option (SimSess S)) :
    isRevealed (conv5 fd v) = isRevealed v := by
  rcases v with _ | ⟨msg, ctx, n, ph⟩
  · rfl
  · rcases ph with c | ⟨cmts, f0, own, z⟩ | ⟨w, z⟩ | _ <;> rfl

/-- The sessions as the simulator keeps them. -/
def sess5 (y : G3St H) : B32 → Option (SimSess S) :=
  fun sid => conv5 (y.found sid) (y.g.st.sess sid)

/-- **The state of the simulator for a state of G4**, with given sessions and a given flag. -/
def projF (f : Bool) (ss : B32 → Option (SimSess S)) (y : G3St H) : SimState H :=
  ⟨y.g.st.tab, y.g.st.asked, y.seen, y.g.st.muSeen, y.g.st.key, ss, f⟩

/-- **The state of the simulator for a state of G4**: the flag down, and the sessions as the
simulator keeps them. -/
def proj5 (y : G3St H) : SimState H := projF false (sess5 y) y

/-- The sessions after one session is set, the vectors found of the others as they were. -/
theorem sess5_update {y y' : G3St H} (sid : B32) (v : Option (SimSess S))
    (hs : y'.g.st.sess = Function.update y.g.st.sess sid v)
    (hf : ∀ s, s ≠ sid → y'.found s = y.found s) :
    sess5 y' = Function.update (sess5 y) sid (conv5 (y'.found sid) v) := by
  funext s
  unfold sess5
  rcases eq_or_ne s sid with rfl | hne
  · rw [hs, Function.update_self, Function.update_self]
  · rw [hs, Function.update_of_ne hne, Function.update_of_ne hne, hf s hne]

/-- A state of G3 with nothing noted and its own flag of G2 kept is the state. -/
theorem G3St.see_none_kb (y : G3St H) : y.see none (y.g.kb y.g) = y := by
  obtain ⟨⟨st, kept, pend, bad⟩, seen, found, hit, late, seedBad, muBad⟩ := y
  change (⟨⟨st, kept, pend, bad || bad⟩, seen, found, hit, late, seedBad, muBad⟩ : G3St H) = _
  rw [Bool.or_self]

/-! ## The bad state -/

/-- The bad state stays where no flag is lost and the list `muSeen` only grows. -/
theorem Bad5.mono {y y' : G3St H} (hf : Flag4Le y y') (hm : MuLe y y') (h : Bad5 y) : Bad5 y' :=
  h.elim (fun h1 => Or.inl (hf.bad h1)) fun h2 => Or.inr (hm.clash h2)

/-- **What a state that is not bad has**: the four flags of G4 down, and no value twice on
the list `muSeen`. -/
theorem Bad5.down {y : G3St H} (h : ¬Bad5 y) :
    y.g.bad = false ∧ y.hit = false ∧ y.late = false ∧ y.seedBad = false ∧
      y.g.st.muSeen.Nodup := by
  have e : y.flag4 = false := Bool.eq_false_iff.mpr fun h' => h (Or.inl h')
  unfold G3St.flag4 G3St.flag at e
  simp only [Bool.or_eq_false_iff] at e
  exact ⟨e.1.1.1, e.1.1.2, e.1.2, e.2, not_not.1 fun hn => h (Or.inr hn)⟩

/-- One query on the oracles of G3 keeps the bad state. -/
theorem base3_bad5 (t : (unifSpec + S.roSpec).Domain) (y : G3St H) (hy : Bad5 y)
    (z : (unifSpec + S.roSpec).Range t × G3St H) (hz : z ∈ support ((base3 H t).run y)) :
    Bad5 z.2 :=
  Bad5.mono ⟨(base3_base3 H t y z hz).flagLe, fun h => (base3_seedBad H t y z hz).trans h⟩
    (base3_muLe H t y z hz) hy

/-- A public operation of the scheme on the oracles of G3 keeps the bad state. -/
theorem base3_run_bad5 {α : Type} (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H)
    (hy : Bad5 y) (z : α × G3St H) (hz : z ∈ support ((simulateQ (base3 H) oa).run y)) :
    Bad5 z.2 :=
  Bad5.mono ⟨(base3_run_base3 H oa y z hz).flagLe,
    fun h => (base3_run_seedBad H oa y z hz).trans h⟩ (base3_run_muLe H oa y z hz) hy

/-- One query of the adversary against the signer of G4 keeps the bad state. -/
theorem sim4_bad5 (p : S.Piece) (t : (IdealSpec S).Domain) (s : SimTrack S × G3St H)
    (hs : Bad5 s.2) (z : (IdealSpec S).Range t × (SimTrack S × G3St H))
    (hz : z ∈ support ((simRunImpl (sim4 H p) t).run s)) : Bad5 z.2.2 :=
  hs.elim (fun h1 => Or.inl (sim4_mono H p t s h1 z hz))
    fun h2 => Or.inr ((sim4_muLe H p t s z hz).clash h2)

/-! ## The oracles -/

/-- **A hash query of G4 and of the simulator**, from a state of G4 and the state of the
simulator for it, with any sessions: the same answer, and the state of the simulator for the
new state unless that state is bad. -/
theorem hash_rel5 (ss : B32 → Option (SimSess S)) (t : S.ιRO) (y : G3St H) :
    RelLe (fun (y' : G3St H) (st' : SimState H) => st' = projF false ss y') (Bad5 (H := H))
      ((hash3 H t).run y) ((simHash H t).run (projF false ss y)) := by
  rcases h : y.g.st.tab t with _ | u
  · rw [hash3_run_none H t y h, simHash_run_none H t (projF false ss y) h]
    refine RelLe.bind_same _ fun u _ => RelLe.pure _ _ _ fun hb => ?_
    obtain ⟨-, hhit, -, -, hnd⟩ := Bad5.down hb
    have hm' : ∀ m, H.muVal t u = some m → ¬m ∈ y.g.st.muSeen := fun m hm hmem => by
      rw [fresh3_st] at hnd
      change (match H.muVal t u with
        | some m => m :: y.g.st.muSeen
        | none => y.g.st.muSeen).Nodup at hnd
      rw [hm] at hnd
      exact (List.nodup_cons.1 hnd).1 hmem
    have hfm : (match H.muVal t u with
        | some m => decide (m ∈ y.g.st.muSeen)
        | none => false) = false := by
      rcases hm : H.muVal t u with _ | m
      · rfl
      · exact decide_eq_false (hm' m hm)
    rcases hv : H.cmtVal t u with _ | v
    · rw [fresh3_none H y t u hv]
      refine simState_ext rfl rfl ?_ rfl rfl rfl ?_
      · change (match H.cmtVal t u with
          | some v => v :: y.seen
          | none => y.seen) = y.seen
        rw [hv]
      · change (false || (match H.cmtVal t u with
          | some v => decide (v ∈ y.seen)
          | none => false) || (match H.muVal t u with
          | some m => decide (m ∈ y.g.st.muSeen)
          | none => false)) = false
        rw [hv, hfm]
        rfl
    · rw [fresh3_some H y t u v hv] at hhit ⊢
      change (y.hit || decide (v ∈ y.seen)) = false at hhit
      have hvn : decide (v ∈ y.seen) = false := (Bool.or_eq_false_iff.mp hhit).2
      refine simState_ext rfl rfl ?_ rfl rfl rfl ?_
      · change (match H.cmtVal t u with
          | some v => v :: y.seen
          | none => y.seen) = v :: y.seen
        rw [hv]
      · change (false || (match H.cmtVal t u with
          | some v => decide (v ∈ y.seen)
          | none => false) || (match H.muVal t u with
          | some m => decide (m ∈ y.g.st.muSeen)
          | none => false)) = false
        rw [hv, hfm]
        change (false || decide (v ∈ y.seen) || false) = false
        rw [hvn]
        rfl
  · rw [hash3_run_some H t y u h, simHash_of_some H t (projF false ss y) u h, G3St.see_none_kb]
    exact RelLe.pure _ _ _ fun _ => rfl

/-- One query on the oracles of G4 and on those of the simulator. -/
theorem base_rel5 (ss : B32 → Option (SimSess S)) (t : (unifSpec + S.roSpec).Domain)
    (y : G3St H) :
    RelLe (fun (y' : G3St H) (st' : SimState H) => st' = projF false ss y') (Bad5 (H := H))
      ((base3 H t).run y) ((simBase H t).run (projF false ss y)) := by
  rcases t with n | t
  · change RelLe _ _ ((fun a => (a, y)) <$> (liftM (unifSpec.query n) : ProbComp _))
      ((fun a => (a, projF false ss y)) <$> (liftM (unifSpec.query n) : ProbComp _))
    rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
    exact RelLe.bind_same _ fun a _ => RelLe.pure a _ _ fun _ => rfl
  · exact hash_rel5 ss t y

/-- **A public operation of the scheme on the oracles of G4 and on those of the simulator**,
from a state of G4 and the state of the simulator for it, with any sessions. -/
theorem base_run_rel5 (ss : B32 → Option (SimSess S)) {α : Type}
    (oa : OracleComp (unifSpec + S.roSpec) α) (y : G3St H) :
    RelLe (fun (y' : G3St H) (st' : SimState H) => st' = projF false ss y') (Bad5 (H := H))
      ((simulateQ (base3 H) oa).run y) ((simulateQ (simBase H) oa).run (projF false ss y)) :=
  RelLe.simulateQ_run (base3 H) (simBase H)
    (fun t s s' _ hR => by
      rw [hR]
      exact base_rel5 ss t s)
    (fun t s hs z hz => base3_bad5 t s hs z hz) oa y _ fun _ => rfl

/-! ## What is kept between rounds 2 and 3 -/

/-- **What ties what `g5Run` keeps for one session to a state of G4.** For a session that has
revealed: G4 keeps what the party holds after round 1, with the vectors of the phase; and
where the vectors of the two other parties were found, `g5Run` keeps for every slot the mask
that G4 keeps and a seed, and the table holds the answer of the message hash of the session
and, at the challenge input of every slot, that seed written as an answer. -/
def KeptAt (y : G3St H) (kp : Kept H) (sid : B32) : Prop :=
  ∀ msg ctx n cmts fd own z,
    y.g.st.sess sid = some ⟨msg, ctx, n, .revealed cmts fd own z⟩ →
    (∃ r1, y.g.kept sid = some r1 ∧ r1.w = own) ∧
      ∀ k ws, y.g.st.key = some k → y.found sid = some ws →
        ∃ d r1 a, kp sid = some d ∧ y.g.kept sid = some r1 ∧ (∀ s, r1.mask s = (d s).2) ∧
          y.g.st.tab (H.muIn k.tr msg ctx) = some a ∧
          ∀ s : Slot S, y.g.st.tab (H.chalIn (H.muRead k.tr msg ctx a)
              (H.high (ws 0 s + ws 1 s + ws 2 s))) =
            some (H.seedAns (H.muRead k.tr msg ctx a) (H.high (ws 0 s + ws 1 s + ws 2 s))
              (d s).1)

/-- The same for every session. -/
def KeptOK (y : G3St H) (kp : Kept H) : Prop := ∀ sid, KeptAt y kp sid

/-- **What keeps the tie of one session**: its phase, the key, its vectors found, what is
kept for it on both sides, and every answer of the table. -/
theorem KeptAt.frame {y y' : G3St H} {kp kp' : Kept H} {sid : B32} (h : KeptAt y kp sid)
    (hs : y'.g.st.sess sid = y.g.st.sess sid) (hk : y'.g.st.key = y.g.st.key)
    (hf : y'.found sid = y.found sid) (hkp : y'.g.kept sid = y.g.kept sid)
    (hkk : kp' sid = kp sid) (htab : ∀ t u, y.g.st.tab t = some u → y'.g.st.tab t = some u) :
    KeptAt y' kp' sid := by
  intro msg ctx n cmts fd own z hss
  rw [hs] at hss
  obtain ⟨⟨r1, e1, e2⟩, h2⟩ := h msg ctx n cmts fd own z hss
  refine ⟨⟨r1, by rw [hkp]; exact e1, e2⟩, fun k ws hkey hfd => ?_⟩
  rw [hk] at hkey
  rw [hf] at hfd
  obtain ⟨d, r1', a, d1, d2, d3, d4, d5⟩ := h2 k ws hkey hfd
  exact ⟨d, r1', a, by rw [hkk]; exact d1, by rw [hkp]; exact d2, d3, htab _ _ d4,
    fun s => htab _ _ (d5 s)⟩

/-- A session that has not revealed is tied. -/
theorem KeptAt.of_not {y : G3St H} {kp : Kept H} {sid : B32}
    (h : isRevealed (y.g.st.sess sid) = false) : KeptAt y kp sid := by
  intro msg ctx n cmts fd own z hss
  rw [hss] at h
  cases h

/-- A hash query and a public operation of the scheme keep the tie. -/
theorem KeptOK.base {y y' : G3St H} {kp : Kept H} (h : KeptOK y kp) (b : Base3 y y') :
    KeptOK y' kp := fun sid =>
  (h sid).frame (congrFun b.sess sid) b.key (congrFun b.found sid) (congrFun b.kept sid) rfl b.tab

/-- **The tie after one session is set to a phase that has not revealed**, in a later state
that has lost no answer of the table. -/
theorem KeptOK.setSess {y y' : G3St H} {kp : Kept H} (h : KeptOK y kp) (sid : B32)
    (v : Option (SimSess S)) (hv : isRevealed v = false)
    (hs : y'.g.st.sess = Function.update y.g.st.sess sid v) (hk : y'.g.st.key = y.g.st.key)
    (hf : y'.found = y.found) (hkp : y'.g.kept = y.g.kept)
    (htab : ∀ t u, y.g.st.tab t = some u → y'.g.st.tab t = some u) : KeptOK y' kp := by
  intro s
  rcases eq_or_ne s sid with rfl | hne
  · refine KeptAt.of_not ?_
    rw [hs, Function.update_self]
    exact hv
  · refine (h s).frame ?_ hk (congrFun hf s) (congrFun hkp s) rfl htab
    rw [hs, Function.update_of_ne hne]

/-- **The relation of a state of G4 and a state of `g5Run`** (`Sim/PlanG5.md`, 1 (c)): the
state of the simulator is the one of the state of G4, what is kept is tied to it, and the
signer was told the key. -/
def Rel5 (y : G3St H) (x : SimState H × Kept H) : Prop :=
  x.1 = proj5 y ∧ KeptOK y x.2 ∧ ∃ k, y.g.st.key = some k

end Group101Proof
