import Group101Proof.Proof.Monotone

/-!
# The differences between the last game and the reduction, checked

`Proof/Plan.md`, sections 9.5 and 10. The last game `G^5` and the program `toIdeal` differ in
four places that were found by reading. Each claim that the difference is harmless is put
here as a lemma about the lists and the states, before anything is built on it.

* The extraction against what the adversary opens (the second and third differences: the
  matrix seed formed with the extracted strings against the opened ones; the public key
  formed with the extracted vectors against the given ones). `extractR_of_opened`,
  `extractT_of_opened`: if a commitment was handed over with a list, and an opening of it
  stands in a later list, then outside the two bad events the extraction from the list of
  that moment gives exactly the opening.
* The list with repeats against the table with one entry for each input (the fourth
  difference). `extractR_congr`, `extractT_congr`: two lists with the same entries for a
  context, a party and an answer give the same extraction when no two of those entries
  differ; `logROf_unique`, `logTOf_unique`: the list of the game has no two such entries
  outside `LogCollision`.
* A ceremony at a fault (the first difference: the last game writes into the table at a cut
  also when the guessed ceremony is at a fault or the run has ended). `log_run_failed`,
  `logTail_failed`: a ceremony at a fault stays at a fault, and no forgery names it; and
  `logEnd_win_live`: a forgery names a ceremony that passed round 5.
-/

open OracleSpec OracleComp ENNReal

namespace Group101Proof

open Statement

variable (S : Scheme)

/-! ## The entries of the list, in the form the extraction reads -/

/-- The entries of the list under the label `COMMIT-T`, in the form the extraction reads:
context, party, vector, answer. -/
def logTOf (l : HLog S) : List (B64 × Party × S.Rk × B32) :=
  l.filterMap fun e =>
    match e with
    | ⟨.commitT ctx i t, u⟩ => some (ctx, i, t, u)
    | _ => none

/-- An entry read under the label `COMMIT-R` is an entry of the list. -/
theorem mem_logROf (l : HLog S) (ctx : B64) (i : Party) (r u : B32) :
    (ctx, i, r, u) ∈ logROf S l ↔
      (⟨.commitR ctx i r, u⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ l := by
  unfold logROf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, u'⟩, he, hf⟩
    cases q <;> first
      | (injection hf with hf
         injection hf with h1 hf
         injection hf with h2 hf
         injection hf with h3 h4
         subst h1 h2 h3 h4
         exact he)
      | cases hf
  · exact fun he => ⟨_, he, rfl⟩

/-- An entry read under the label `COMMIT-T` is an entry of the list. -/
theorem mem_logTOf (l : HLog S) (ctx : B64) (i : Party) (t : S.Rk) (u : B32) :
    (ctx, i, t, u) ∈ logTOf S l ↔
      (⟨.commitT ctx i t, u⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ l := by
  unfold logTOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, u'⟩, he, hf⟩
    cases q <;> first
      | (injection hf with hf
         injection hf with h1 hf
         injection hf with h2 hf
         injection hf with h3 h4
         subst h1 h2 h3 h4
         exact he)
      | cases hf
  · exact fun he => ⟨_, he, rfl⟩

/-! ## The extraction, as a search with one possible result -/

/-- **The extraction of a string, when every entry that fits holds the same string.** -/
theorem extractR_eq_some (L : List (B64 × Party × B32 × B32)) (ctx : B64) (j : Party)
    (c r : B32) (hmem : (ctx, j, r, c) ∈ L)
    (huniq : ∀ r', (ctx, j, r', c) ∈ L → r' = r) : extractR L ctx j c = some r := by
  unfold extractR
  rcases hf : L.find? (fun e => decide (e.1 = ctx ∧ e.2.1 = j ∧ e.2.2.2 = c)) with _ | e
  · have := List.find?_eq_none.mp hf _ hmem
    simp at this
  · have hp := List.find?_some hf
    have he := List.mem_of_find?_eq_some hf
    obtain ⟨ctx', j', r', c'⟩ := e
    simp only [decide_eq_true_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    subst h1 h2 h3
    rw [hf, Option.map_some]
    exact congrArg some (huniq r' he)

/-- **The extraction of a string finds nothing exactly when no entry fits.** -/
theorem extractR_eq_none (L : List (B64 × Party × B32 × B32)) (ctx : B64) (j : Party)
    (c : B32) (hnone : ∀ r', (ctx, j, r', c) ∉ L) : extractR L ctx j c = none := by
  unfold extractR
  rcases hf : L.find? (fun e => decide (e.1 = ctx ∧ e.2.1 = j ∧ e.2.2.2 = c)) with _ | e
  · rw [hf]
    rfl
  · have hp := List.find?_some hf
    have he := List.mem_of_find?_eq_some hf
    obtain ⟨ctx', j', r', c'⟩ := e
    simp only [decide_eq_true_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    subst h1 h2 h3
    exact absurd he (hnone r')

/-- **The extraction of a vector, when every entry that fits holds the same vector.** -/
theorem extractT_eq (L : List (B64 × Party × S.Rk × B32)) (ctx : B64) (j : Party)
    (d : B32) (t : S.Rk) (hmem : (ctx, j, t, d) ∈ L)
    (huniq : ∀ t', (ctx, j, t', d) ∈ L → t' = t) : extractT S L ctx j d = t := by
  unfold extractT
  rcases hf : L.find? (fun e => decide (e.1 = ctx ∧ e.2.1 = j ∧ e.2.2.2 = d)) with _ | e
  · have := List.find?_eq_none.mp hf _ hmem
    simp at this
  · have hp := List.find?_some hf
    have he := List.mem_of_find?_eq_some hf
    obtain ⟨ctx', j', t', d'⟩ := e
    simp only [decide_eq_true_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    subst h1 h2 h3
    rw [hf]
    exact huniq t' he

/-- **The extraction of a vector gives the zero vector when no entry fits.** -/
theorem extractT_eq_zero (L : List (B64 × Party × S.Rk × B32)) (ctx : B64) (j : Party)
    (d : B32) (hnone : ∀ t', (ctx, j, t', d) ∉ L) : extractT S L ctx j d = 0 := by
  unfold extractT
  rcases hf : L.find? (fun e => decide (e.1 = ctx ∧ e.2.1 = j ∧ e.2.2.2 = d)) with _ | e
  · rw [hf]
  · have hp := List.find?_some hf
    have he := List.mem_of_find?_eq_some hf
    obtain ⟨ctx', j', t', d'⟩ := e
    simp only [decide_eq_true_eq] at hp
    obtain ⟨h1, h2, h3⟩ := hp
    subst h1 h2 h3
    exact absurd he (hnone t')

/-! ## The fourth difference: a list with repeats against one entry for each input -/

/-- **Two lists with the same entries that fit give the same string**, when no two entries
of the first that fit hold different strings. The order of the entries and how often each
stands in its list do not matter. -/
theorem extractR_congr (L L' : List (B64 × Party × B32 × B32)) (ctx : B64) (j : Party) (c : B32)
    (hsame : ∀ r, (ctx, j, r, c) ∈ L ↔ (ctx, j, r, c) ∈ L')
    (huniq : ∀ r r', (ctx, j, r, c) ∈ L → (ctx, j, r', c) ∈ L → r' = r) :
    extractR L ctx j c = extractR L' ctx j c := by
  by_cases hex : ∃ r, (ctx, j, r, c) ∈ L
  · obtain ⟨r, hr⟩ := hex
    rw [extractR_eq_some L ctx j c r hr (fun r' hr' => huniq r r' hr hr'),
      extractR_eq_some L' ctx j c r ((hsame r).mp hr)
        (fun r' hr' => huniq r r' hr ((hsame r').mpr hr'))]
  · rw [extractR_eq_none L ctx j c (fun r' hr' => hex ⟨r', hr'⟩),
      extractR_eq_none L' ctx j c (fun r' hr' => hex ⟨r', (hsame r').mpr hr'⟩)]

/-- **Two lists with the same entries that fit give the same vector**, when no two entries of
the first that fit hold different vectors. -/
theorem extractT_congr (L L' : List (B64 × Party × S.Rk × B32)) (ctx : B64) (j : Party)
    (d : B32) (hsame : ∀ t, (ctx, j, t, d) ∈ L ↔ (ctx, j, t, d) ∈ L')
    (huniq : ∀ t t', (ctx, j, t, d) ∈ L → (ctx, j, t', d) ∈ L → t' = t) :
    extractT S L ctx j d = extractT S L' ctx j d := by
  by_cases hex : ∃ t, (ctx, j, t, d) ∈ L
  · obtain ⟨t, ht⟩ := hex
    rw [extractT_eq S L ctx j d t ht (fun t' ht' => huniq t t' ht ht'),
      extractT_eq S L' ctx j d t ((hsame t).mp ht)
        (fun t' ht' => huniq t t' ht ((hsame t').mpr ht'))]
  · rw [extractT_eq_zero S L ctx j d (fun t' ht' => hex ⟨t', ht'⟩),
      extractT_eq_zero S L' ctx j d (fun t' ht' => hex ⟨t', (hsame t').mpr ht'⟩)]

/-- **Outside a collision the list of the game has one string for a commitment.** -/
theorem logROf_unique (l : HLog S) (hnc : ¬ LogCollision S l) (ctx : B64) (j : Party)
    (c r r' : B32) (h1 : (ctx, j, r, c) ∈ logROf S l) (h2 : (ctx, j, r', c) ∈ logROf S l) :
    r' = r := by
  by_contra hne
  rw [mem_logROf] at h1 h2
  refine hnc ⟨_, h1, _, h2, fun e => hne ?_, c, rfl, rfl⟩
  have e' : HashQuery.commitR (S := S) ctx j r = HashQuery.commitR ctx j r' := e
  injection e' with _ _ e3
  exact e3.symm

/-- **Outside a collision the list of the game has one vector for a commitment.** -/
theorem logTOf_unique (l : HLog S) (hnc : ¬ LogCollision S l) (ctx : B64) (j : Party)
    (d : B32) (t t' : S.Rk) (h1 : (ctx, j, t, d) ∈ logTOf S l)
    (h2 : (ctx, j, t', d) ∈ logTOf S l) : t' = t := by
  by_contra hne
  rw [mem_logTOf] at h1 h2
  refine hnc ⟨_, h1, _, h2, fun e => hne ?_, d, rfl, rfl⟩
  have e' : HashQuery.commitT (S := S) ctx j t = HashQuery.commitT ctx j t' := e
  injection e' with _ _ e3
  exact e3.symm

/-! ## The second and third differences: the extraction is what the adversary opens -/

/-- **The extracted string is the opened one, outside the two bad events.** The commitment `c`
was handed over when the list was `l₂`; `l` is a later list in which an opening of `c` to the
string `r` stands, under a context and a party. If no two commitments collide in `l` and no
opening in `l` came after its commitment, the extraction from `l₂` gives `r`. -/
theorem extractR_of_opened (l₂ l : HLog S) (vals : List (B32 × HLog S)) (ctx : B64)
    (j : Party) (c r : B32) (hsub : ∀ e ∈ l₂, e ∈ l) (hval : (c, l₂) ∈ vals)
    (hopen : (⟨.commitR ctx j r, c⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ l)
    (hnc : ¬ LogCollision S l) (hno : ¬ LogOpened S vals l) :
    extractR (logROf S l₂) ctx j c = some r := by
  have hin : (⟨.commitR ctx j r, c⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ l₂ := by
    by_contra hnot
    exact hno ⟨(c, l₂), hval, _, hopen, hnot, rfl⟩
  refine extractR_eq_some (logROf S l₂) ctx j c r ((mem_logROf S l₂ ctx j r c).mpr hin)
    fun r' hr' => ?_
  have h1 : (ctx, j, r, c) ∈ logROf S l := (mem_logROf S l ctx j r c).mpr hopen
  have h2 : (ctx, j, r', c) ∈ logROf S l :=
    (mem_logROf S l ctx j r' c).mpr (hsub _ ((mem_logROf S l₂ ctx j r' c).mp hr'))
  exact logROf_unique S l hnc ctx j c r r' h1 h2

/-- **The extracted vector is the given one, outside the two bad events.** As
`extractR_of_opened`, for a commitment to a partial public key. -/
theorem extractT_of_opened (l₄ l : HLog S) (vals : List (B32 × HLog S)) (ctx : B64)
    (j : Party) (d : B32) (t : S.Rk) (hsub : ∀ e ∈ l₄, e ∈ l) (hval : (d, l₄) ∈ vals)
    (hopen : (⟨.commitT ctx j t, d⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ l)
    (hnc : ¬ LogCollision S l) (hno : ¬ LogOpened S vals l) :
    extractT S (logTOf S l₄) ctx j d = t := by
  have hin : (⟨.commitT ctx j t, d⟩ : (q : HashQuery S) × (cerSpec S).Range q) ∈ l₄ := by
    by_contra hnot
    exact hno ⟨(d, l₄), hval, _, hopen, hnot, rfl⟩
  refine extractT_eq S (logTOf S l₄) ctx j d t ((mem_logTOf S l₄ ctx j t d).mpr hin)
    fun t' ht' => ?_
  have h1 : (ctx, j, t, d) ∈ logTOf S l := (mem_logTOf S l ctx j t d).mpr hopen
  have h2 : (ctx, j, t', d) ∈ logTOf S l :=
    (mem_logTOf S l ctx j t' d).mpr (hsub _ ((mem_logTOf S l₄ ctx j t' d).mp ht'))
  exact logTOf_unique S l hnc ctx j d t t' h1 h2

/-! ## The first difference: a ceremony at a fault cannot be won with -/

/-- The honest party refuses every query of a ceremony at a fault, and the fault stays. -/
theorem cerStep_failed (h : Party) (lpk : S.PK) (lsk : S.LSK) (q : CerQuery S) :
    cerStep S h lpk lsk q .failed = pure (q.refuse, .failed) := by
  cases q <;> rfl

/-- **A ceremony at a fault stays at a fault through one step of the game with the list.** -/
theorem logImpl_step_failed (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ)
    (t : (World S + honestSpec S).Domain) (s : LogState S) :
    ∀ w ∈ support ((logImpl S h lpk lsk t).run s),
      s.hon.cer n = .failed → w.2.hon.cer n = .failed := by
  intro w hw hs
  rw [logImpl_apply] at hw
  obtain ⟨y, hy, hw⟩ := (mem_support_bind_iff _ _ _).mp hw
  rw [support_pure, Set.mem_singleton_iff] at hw
  rw [hw]
  change (logAfter S h t s y.1.2 y.2).hon.cer n = .failed
  rw [logAfter_hon]
  refine realImpl_step_keeps S h lpk lsk n (fun cs => cs = .failed) (fun q cs _ hJ out hout => ?_)
    t s.hon hs y.1 (mem_support_of_mem_support_simulateQ_run _ _ s.log hy)
  rw [hJ, cerStep_failed, support_pure, Set.mem_singleton_iff] at hout
  rw [hout]

/-- **A ceremony at a fault stays at a fault through a run of the game with the list.** -/
theorem log_run_failed (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) {α : Type}
    (oa : OracleComp (World S + honestSpec S) α) (s : LogState S)
    (hs : s.hon.cer n = .failed) :
    ∀ z ∈ support ((simulateQ (logImpl S h lpk lsk) oa).run s), z.2.hon.cer n = .failed :=
  fun z hz => run_keeps_rel (logImpl S h lpk lsk)
    (fun a b : LogState S => a.hon.cer n = .failed → b.hon.cer n = .failed)
    (fun _ hx => hx) (fun _ _ _ hab hbc hx => hbc (hab hx))
    (logImpl_step_failed S h lpk lsk n) oa s z hz hs

/-- **A forgery names a ceremony that the honest party finished**, read on the end of the
game: the result names the ceremony the adversary named, and the honest party's state is the
one the run left. -/
theorem logEnd_win_live (h : Party) (z : AdvOut S × LogState S) :
    ∀ a ∈ support (logEnd S h z), a.2.1 = z.1.1 ∧ a.2.2.hon = z.2.hon ∧
      (a.1 = true → cerLive S (z.2.hon.cer z.1.1) = true) := by
  intro a ha
  unfold logEnd at ha
  obtain ⟨w, hw, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
  rw [support_pure, Set.mem_singleton_iff] at ha
  rw [ha]
  refine ⟨rfl, rfl, fun htrue => ?_⟩
  exact isForgery_live S _ _ _ _ _ (mem_support_of_mem_support_simulateQ_run _ _ z.2.log hw) htrue

/-- **No forgery names a ceremony that is at a fault at a cut.** From a stopped run in which
the ceremony `n` is at a fault, the rest of the game never ends with a forgery that names
`n`. So a run of the last game that reaches a cut with the guessed ceremony at a fault is not
won with it, whatever is written into the table there. -/
theorem logTail_failed (h : Party) (lpk : S.PK) (lsk : S.LSK) (n : ℕ) (z : LogStop S)
    (hz : z.2.hon.cer n = .failed) :
    ∀ a ∈ support (logTail S h lpk lsk z), ¬ (a.1 = true ∧ a.2.1 = n) := by
  intro a ha
  unfold logTail at ha
  obtain ⟨y, hy, ha⟩ := (mem_support_bind_iff _ _ _).mp ha
  have hy' : y.2.hon.cer n = .failed := by
    obtain ⟨st, s⟩ := z
    rcases st with out | ⟨t, k⟩
    · change y ∈ support (pure (out, s) : OracleComp (World S) _) at hy
      rw [support_pure, Set.mem_singleton_iff] at hy
      rw [hy]
      exact hz
    · exact log_run_failed S h lpk lsk n _ s hz y hy
  obtain ⟨h1, -, h3⟩ := logEnd_win_live S h y a ha
  rintro ⟨htrue, hn⟩
  have hlive := h3 htrue
  rw [← h1, hn, hy'] at hlive
  cases hlive

end Group101Proof
