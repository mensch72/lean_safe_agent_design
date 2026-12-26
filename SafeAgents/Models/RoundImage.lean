import SafeAgents.Models.Round
import SafeAgents.Models.Waypoints

/-!
# The image of a model of the Round domain: its laws and its waypoint chain

The statements of the Round domain on the interpretation `RoundForm.toGame`
(`notes/model-design.md`, Sections 8.2 and 8.3; `notes/power-axiomatics.md`, Section 6.2): the
image of a well-formed form is a well-formed event game form in which every play ends with a
waypoint move; at every draw of a human the interpreted joint law is a probability; the image of a
well-formed model lies in the Round domain; and the kernel of its waypoint chain from the start of
a round is the weight of the duration 1 times the image of the paper's law of the next state.

Moved from `Trial/Power/Round.lean` in Phase A (plan task 3.8 (b)), with names, statements and
documentation comments unchanged except for their status lines; the proofs and the helpers
(prefix `domQB`) are new.

The chain rule behind the last statement: the product of the conditional laws of the humans'
sub-moves (`FinDist.condNext`) gives back the joint law.  It is proved as
`RoundForm.domQB_chain`: from a valid state inside a round, the mass of the recorded prefix times a
function of the state that obeys the recursion of the sub-moves is the expectation, over the joint
actions with that prefix, of its value at the landing.
-/

namespace SafeAgents

/-! ### Sums of filtered weighted lists -/

namespace FinDist

variable {α β K V : Type}

/-- The expectation of `f` under a weighted list with one more entry, filtered by `p`: the entry
contributes `w • f a` if it passes `p`.

* `α`, `K`, `V`: the points, the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the arithmetic of the expectation
* `p`: the test on the points
* `e`: the new entry, a point with its weight
* `L`: the other entries
* `f`: the integrand

The result is that equation of expectations. -/
theorem domQB_expect_filter_cons [Semiring K] [AddCommMonoid V] [Module K V] (p : α → Bool)
    (e : α × K) (L : List (α × K)) (f : α → V) :
    ((⟨e :: L⟩ : FinDist K α).filter p).expect f
      = (if p e.1 then e.2 • f e.1 else 0) + ((⟨L⟩ : FinDist K α).filter p).expect f := by
  by_cases h : p e.1 = true <;> simp [filter, expect, h]

/-- **A partition of the filtered points by a list without repetitions**: if every point that `d`
charges passes `p b` exactly for one `b = c` of `menu`, and then exactly if it passes `q`, the
expectations under the filters by `p b` add up over `menu` to the expectation under the filter by
`q`.  In a formula: `∑_{b ∈ menu} E_{d|p b}[f] = E_{d|q}[f]`.

* `α`, `β`, `K`, `V`: the points, the labels of the parts, the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the arithmetic of the expectation
* `[DecidableEq β]`: equality of labels
* `d`: the weighted list
* `menu`: the labels of the parts
* `hm`: `menu` has no repetitions
* `p`: the test of each part
* `q`: the test of the whole
* `f`: the integrand
* `h`: every entry with a weight other than 0 has a label `c` in `menu` such that it passes `p b`
  exactly for `b = c`, and then exactly when it passes `q`

The result is that equation of expectations. -/
theorem domQB_sum_expect_filter [Semiring K] [AddCommMonoid V] [Module K V] [DecidableEq β]
    (d : FinDist K α) (menu : List β) (hm : menu.Nodup) (p : β → α → Bool) (q : α → Bool)
    (f : α → V) (h : ∀ e ∈ d.entries, e.2 ≠ 0 →
      ∃ c ∈ menu, ∀ b, p b e.1 = true ↔ (b = c ∧ q e.1 = true)) :
    (menu.map fun b => (d.filter (p b)).expect f).sum = (d.filter q).expect f := by
  rw [← List.sum_toFinset _ hm]
  obtain ⟨L⟩ := d
  induction L with
  | nil => simp [filter, expect]
  | cons e L ih =>
    simp only [domQB_expect_filter_cons]
    rw [Finset.sum_add_distrib, ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    congr 1
    by_cases hw : e.2 = 0
    · simp [hw]
    · obtain ⟨c, h2, h1⟩ := h e (List.mem_cons_self) hw
      have : ∀ b, (if p b e.1 = true then e.2 • f e.1 else 0)
          = if c = b then (if q e.1 = true then e.2 • f e.1 else 0) else 0 := by
        intro b
        by_cases hb : p b e.1 = true
        · obtain ⟨rfl, hq⟩ := (h1 b).1 hb
          simp [hb, hq]
        · have : ¬ (b = c ∧ q e.1 = true) := fun h' => hb ((h1 b).2 h')
          by_cases hfb : c = b
          · subst hfb
            have hq : q e.1 = false := by simpa using this
            simp [hb, hq]
          · simp [hb, hfb]
      simp only [this]
      rw [Finset.sum_ite_eq]
      simp [List.mem_toFinset.2 h2]

/-- The mass of a weighted list given by its entries is the sum of their weights.

* `α`, `K`: the points and the scalars
* `[AddCommMonoid K]`: the sums of weights
* `L`: the entries

The result is that equation. -/
theorem domQB_mass_mk [AddCommMonoid K] (L : List (α × K)) :
    (⟨L⟩ : FinDist K α).mass = (L.map Prod.snd).sum := rfl

/-- **The masses of a partition add up**: `domQB_sum_expect_filter` for the integrand 1.

* `α`, `β`, `K`: the points, the labels of the parts and the scalars
* `[Semiring K]`: the sums of weights
* `[DecidableEq β]`: equality of labels
* `d`: the weighted list
* `menu`: the labels of the parts
* `hm`: `menu` has no repetitions
* `p`: the test of each part
* `q`: the test of the whole
* `h`: the hypothesis of `domQB_sum_expect_filter`

The result is `∑_{b ∈ menu} mass (d|p b) = mass (d|q)`. -/
theorem domQB_sum_mass_filter [Semiring K] [DecidableEq β] (d : FinDist K α)
    (menu : List β) (hm : menu.Nodup) (p : β → α → Bool) (q : α → Bool)
    (h : ∀ e ∈ d.entries, e.2 ≠ 0 →
      ∃ c ∈ menu, ∀ b, p b e.1 = true ↔ (b = c ∧ q e.1 = true)) :
    (menu.map fun b => (d.filter (p b)).mass).sum = (d.filter q).mass := by
  simp only [mass_eq_expect]
  exact domQB_sum_expect_filter d menu hm p q _ h

/-- The mass of a filter of a weighted list without negative weights is not negative.

* `α`, `K`: the points and the scalars
* `[AddCommMonoid K]`, `[PartialOrder K]`, `[IsOrderedAddMonoid K]`: an ordered monoid of weights
* `d`: the weighted list
* `hd`: `d` has no negative weight
* `p`: the test

The result is `0 ≤ (d.filter p).mass`. -/
theorem domQB_mass_filter_nonneg [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {d : FinDist K α} (hd : d.NonNeg) (p : α → Bool) : 0 ≤ (d.filter p).mass := by
  unfold mass filter
  apply List.sum_nonneg
  intro w hw
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
  exact hd e (List.mem_of_mem_filter he)

/-- A filter of a weighted list without negative weights has none.

* `α`, `K`: the points and the scalars
* `[Zero K]`, `[LE K]`: the weight 0 and the order
* `d`: the weighted list
* `hd`: `d` has no negative weight
* `p`: the test

The result is `(d.filter p).NonNeg`. -/
theorem domQB_filter_nonneg [Zero K] [LE K] {d : FinDist K α} (hd : d.NonNeg) (p : α → Bool) :
    (d.filter p).NonNeg := fun e he => hd e (List.mem_of_mem_filter he)

/-- **A list extends a prefix by one entry** exactly where it has the prefix and that entry at the
next index.

* `α`: the entries
* `l`: the list
* `as`: the prefix
* `a`: the next entry
* `hl`: `l` is longer than `as`

The result is `as ++ [a] <+: l ↔ (a = l[as.length] ∧ as <+: l)`. -/
theorem domQB_prefix_append_iff {l as : List α} {a : α} (hl : as.length < l.length) :
    (as ++ [a] <+: l) ↔ (a = l[as.length] ∧ as <+: l) := by
  rw [List.prefix_iff_eq_take, List.prefix_iff_eq_take (l₁ := as)]
  simp only [List.length_append, List.length_singleton]
  rw [List.take_add_one, List.getElem?_eq_getElem hl]
  simp only [Option.toList_some]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp; omega)
    simp at h2
    exact ⟨h2, h1⟩
  · rintro ⟨rfl, h⟩
    rw [← h]

/-- **The conditional law of the next entry is a probability** (`notes/model-design.md`, Section
11.2): where the joint law is a probability that charges only lists longer than the prefix whose
entry at the index of the next one lies in `menu`, and `menu` has no repetitions.

* `α`, `K`: the entries and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq α]`: equality of entries
* `d`: the joint law of the lists
* `hd`: `d` is a probability
* `as`: the earlier entries
* `menu`: the values listed for the next entry
* `hm`: `menu` has no repetitions
* `hc`: every list that `d` charges is longer than `as`, with its next entry in `menu`

The result is `(condNext d as menu).IsProb`. -/
theorem domQB_condNext_isProb [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq α]
    {d : FinDist K (List α)} (hd : d.IsProb) {as menu : List α} (hm : menu.Nodup)
    (hc : ∀ l, d.Charges l → ∃ h : as.length < l.length, l[as.length] ∈ menu) :
    (condNext d as menu).IsProb := by
  have hent : ∀ e ∈ d.entries, e.2 ≠ 0 → ∃ h : as.length < e.1.length, e.1[as.length] ∈ menu :=
    fun e he hw => hc e.1 ⟨e.2, he, hw⟩
  unfold condNext
  split_ifs with h0
  · refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
      exact domQB_mass_filter_nonneg hd.1 _
    · rw [domQB_mass_mk, List.map_map]
      have := domQB_sum_mass_filter d menu hm (fun a l => decide (l[as.length]? = some a))
        (fun _ => true) ?_
      · simp only [Function.comp_def]
        unfold coordMass
        rw [this]
        have : d.filter (fun _ => true) = d := by
          obtain ⟨L⟩ := d; simp [filter]
        rw [this]; exact hd.2
      · intro e he hw
        obtain ⟨hl, hmem⟩ := hent e he hw
        refine ⟨_, hmem, fun b => ?_⟩
        rw [List.getElem?_eq_getElem hl]
        simp [eq_comm]
  · refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
      exact div_nonneg (domQB_mass_filter_nonneg hd.1 _) (domQB_mass_filter_nonneg hd.1 _)
    · rw [domQB_mass_mk, List.map_map]
      have hsum := domQB_sum_mass_filter d menu hm (fun a l => decide (as ++ [a] <+: l))
        (fun l => decide (as <+: l)) ?_
      · simp only [Function.comp_def]
        rw [← List.sum_toFinset _ hm, ← Finset.sum_div, List.sum_toFinset _ hm]
        unfold prefixMass at h0 ⊢
        rw [hsum]
        exact div_self h0
      · intro e he hw
        obtain ⟨hl, hmem⟩ := hent e he hw
        refine ⟨_, hmem, fun b => ?_⟩
        simp only [decide_eq_true_eq]
        exact domQB_prefix_append_iff hl

/-- A scalar factor of every summand comes out of a sum over a list.

* `β`, `K`, `V`: the labels, the scalars and the values
* `[Monoid K]`, `[AddCommMonoid V]`, `[DistribMulAction K V]`: the action of the scalars
* `l`: the list
* `c`: the factor
* `f`: the summand

The result is `∑_{b ∈ l} c • f b = c • ∑_{b ∈ l} f b`. -/
theorem domQB_sum_map_smul [Monoid K] [AddCommMonoid V] [DistribMulAction K V] (l : List β)
    (c : K) (f : β → V) : (l.map fun b => c • f b).sum = c • (l.map f).sum := by
  rw [List.smul_sum, List.map_map]; rfl

/-- A scalar factor of the integrand comes out of an expectation, over commutative scalars.

* `α`, `K`, `V`: the points, the scalars and the values
* `[CommSemiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the arithmetic of the expectation
* `d`: the weighted list
* `c`: the factor
* `f`: the integrand

The result is `E_d[c • f] = c • E_d[f]`. -/
theorem domQB_expect_smul [CommSemiring K] [AddCommMonoid V] [Module K V] (d : FinDist K α)
    (c : K) (f : α → V) : (d.expect fun a => c • f a) = c • d.expect f := by
  unfold expect
  rw [List.smul_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro e _
  simp [smul_comm c e.2]

/-- The expectation of a constant is the mass times the constant.

* `α`, `K`, `V`: the points, the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the arithmetic of the expectation
* `d`: the weighted list
* `v`: the constant

The result is `E_d[v] = mass d • v`. -/
theorem domQB_expect_const [Semiring K] [AddCommMonoid V] [Module K V] (d : FinDist K α)
    (v : V) : (d.expect fun _ => v) = d.mass • v := by
  unfold expect mass
  rw [List.sum_smul, List.map_map]
  rfl

/-- Under a weighted list without negative weights and of mass 0 every expectation is 0.

* `α`, `K`, `V`: the points, the scalars and the values
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[AddCommMonoid V]`, `[Module K V]`: the values
* `d`: the weighted list
* `hd`: `d` has no negative weight
* `h0`: the mass of `d` is 0
* `f`: the integrand

The result is `E_d[f] = 0`. -/
theorem domQB_expect_eq_zero [Semiring K] [PartialOrder K] [IsOrderedRing K] [AddCommMonoid V]
    [Module K V] {d : FinDist K α} (hd : d.NonNeg) (h0 : d.mass = 0) (f : α → V) :
    d.expect f = 0 := by
  have hz : ∀ e ∈ d.entries, e.2 = 0 := by
    obtain ⟨L⟩ := d
    unfold mass at h0
    simp only at h0 hd ⊢
    induction L with
    | nil => simp
    | cons e L ih =>
      simp only [List.map_cons, List.sum_cons] at h0
      have he : 0 ≤ e.2 := hd e List.mem_cons_self
      have hL : 0 ≤ (L.map Prod.snd).sum := List.sum_nonneg fun w hw => by
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 hw
        exact hd e' (List.mem_cons_of_mem _ he')
      obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg he hL).1 h0
      intro e' he'
      rcases List.mem_cons.1 he' with rfl | he'
      · exact h1
      · exact ih (fun e'' he'' => hd e'' (List.mem_cons_of_mem _ he'')) h2 e' he'
  unfold expect
  apply List.sum_eq_zero
  intro v hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
  simp [hz e he]

end FinDist

/-! ### The draws and the moves of the image -/

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

omit [DecidableEq St] in
/-- A state inside a round is valid exactly where its round began in a state that is not
terminal, the robot's action is on its menu and the recorded actions are a prefix of a joint
action.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions, and the scalars
* `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of the actions
* `F`: the form
* `s`: the state in which the round began
* `ar`: the robot's action
* `as`: the humans' actions so far

The result is `F.validMid s ar as = true ↔ (F.terminal s = false ∧ ar ∈ F.robotMenu s ∧
F.OkPrefix s as)`. -/
theorem domQB_validMid_iff (F : RoundForm n St Ar Ah K) (s : St) (ar : Ar) (as : List Ah) :
    F.validMid s ar as = true ↔
      F.terminal s = false ∧ ar ∈ F.robotMenu s ∧ F.OkPrefix s as := by
  simp [validMid, okPrefix_iff, and_assoc]

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] in
/-- The sub-move of the next human, with an action of its menu, extends a prefix of a joint
action.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_validMid_iff`
* `F`: the form
* `s`: the state in which the round began
* `as`: the humans' actions so far
* `ah`: the next human's action
* `hok`: `as` is a prefix of a joint action at `s`
* `hl`: not every human has moved
* `ha`: `ah` is on the menu of the next human

The result is `F.OkPrefix s (as ++ [ah])`. -/
theorem domQB_okPrefix_append (F : RoundForm n St Ar Ah K) {s : St} {as : List Ah} {ah : Ah}
    (hok : F.OkPrefix s as) (hl : as.length < n) (ha : ah ∈ F.humanMenu ⟨as.length, hl⟩ s) :
    F.OkPrefix s (as ++ [ah]) := by
  refine ⟨by rw [List.length_append, List.length_singleton]; omega, fun h a hha => ?_⟩
  by_cases h1 : h.val < as.length
  · rw [List.getElem?_append_left h1] at hha
    exact hok.2 h a hha
  · rw [List.getElem?_append_right (by omega)] at hha
    by_cases heq : h.val = as.length
    · have : h = ⟨as.length, hl⟩ := Fin.ext heq
      subst this
      simp at hha
      exact hha ▸ ha
    · rw [List.getElem?_eq_none (by simp; omega)] at hha
      cases hha

/-- **The charged draws of the image**: the robot's at the start of a round at a state that is
not terminal, and at a valid state inside a round the next human's or, once every human has
moved, chance's; every draw keeps the state.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_validMid_iff`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`: the arithmetic of the weights
* `F`: the form
* `x`: the state
* `p`: the draw
* `hp`: `p` is charged at `x`

The result is the disjunction of the three cases. -/
theorem domQB_pre_charges [Semiring K] (F : RoundForm n St Ar Ah K)
    {x : RoundState St Ar Ah} {p : F.sig.E × RoundState St Ar Ah}
    (hp : (F.toGame.pre x).Charges p) :
    (∃ s, x = .round s ∧ F.terminal s = false ∧ p = (RoundMover.robot, .round s)) ∨
    (∃ s ar as, x = .mid s ar as ∧ F.validMid s ar as = true ∧
      ((∃ h : as.length < n, p = (RoundMover.human ⟨as.length, h⟩, .mid s ar as)) ∨
       (¬ as.length < n ∧ p = (RoundMover.chance, .mid s ar as)))) := by
  cases x with
  | round s =>
    left
    by_cases ht : F.terminal s = true
    · exfalso
      obtain ⟨w, hw, -⟩ := hp
      simp [toGame, ht, FinDist.zero] at hw
    · simp only [Bool.not_eq_true] at ht
      refine ⟨s, rfl, ht, ?_⟩
      have := FinDist.Charges.of_pure (by simpa [toGame, ht] using hp)
      exact this
  | mid s ar as =>
    right
    by_cases hv : F.validMid s ar as = true
    · refine ⟨s, ar, as, rfl, hv, ?_⟩
      by_cases hl : as.length < n
      · left
        refine ⟨hl, FinDist.Charges.of_pure (by simpa [toGame, hv, hl] using hp)⟩
      · right
        refine ⟨hl, FinDist.Charges.of_pure (by simpa [toGame, hv, hl] using hp)⟩
    · exfalso
      obtain ⟨w, hw, -⟩ := hp
      simp [toGame, hv, FinDist.zero] at hw

/-- **The moves of the image**: the robot's move at the start of a round, the sub-move of the next
human at a valid state inside a round, and the landing of chance once every human has moved.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_validMid_iff`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`: the arithmetic of the weights
* `F`: the form
* `m`: the move
* `hm`: `m` is a move of the image

The result is the disjunction of the three cases, with the move written out. -/
theorem domQB_isMove_cases [Semiring K] (F : RoundForm n St Ar Ah K)
    {m : Move F.sig (RoundState St Ar Ah)} (hm : F.toGame.IsMove m) :
    (∃ s ar, m = ⟨.round s, RoundMover.robot, .round s, RoundAct.r ar, .mid s ar []⟩ ∧
      F.terminal s = false ∧ ar ∈ F.robotMenu s) ∨
    (∃ s ar as ah, ∃ hl : as.length < n,
      m = ⟨.mid s ar as, RoundMover.human ⟨as.length, hl⟩, .mid s ar as, RoundAct.h ah,
        .mid s ar (as ++ [ah])⟩ ∧ F.validMid s ar as = true ∧
      ah ∈ F.humanMenu ⟨as.length, hl⟩ s) ∨
    (∃ s ar as s', m = ⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go, .round s'⟩ ∧
      F.validMid s ar as = true ∧ as.length = n ∧ (F.trans s ar as).Charges s') := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hp, ha, hl⟩ := hm
  simp only at hp ha hl
  rcases domQB_pre_charges F hp with ⟨s, rfl, ht, hpe⟩ | ⟨s, ar, as, rfl, hv, hc⟩
  · simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    simp only [EventGameForm.menuAt, EventGameForm.infoAt, toGame, RoundState.info,
      RoundState.base, List.mem_map] at ha
    obtain ⟨ar, har, rfl⟩ := ha
    have := FinDist.Charges.of_pure (by simpa [toGame] using hl)
    subst this
    exact Or.inl ⟨s, ar, rfl, ht, har⟩
  · rcases hc with ⟨hlt, hpe⟩ | ⟨hlt, hpe⟩
    · simp only [Prod.mk.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      simp only [EventGameForm.menuAt, EventGameForm.infoAt, toGame, RoundState.info,
        RoundState.base, List.mem_map] at ha
      obtain ⟨ah, hah, rfl⟩ := ha
      have := FinDist.Charges.of_pure (by simpa [toGame] using hl)
      subst this
      exact Or.inr (Or.inl ⟨s, ar, as, ah, hlt, rfl, hv, hah⟩)
    · simp only [Prod.mk.injEq] at hpe
      obtain ⟨rfl, rfl⟩ := hpe
      simp only [EventGameForm.menuAt, List.mem_singleton] at ha
      subst ha
      have hl' : (F.trans s ar as).map RoundState.round |>.Charges dst := by
        simpa [toGame] using hl
      obtain ⟨s', hs', rfl⟩ := FinDist.charges_map_iff.1 hl'
      have hle := ((domQB_validMid_iff F s ar as).1 hv).2.2.1
      exact Or.inr (Or.inr ⟨s, ar, as, s', rfl, hv, by omega, hs'⟩)

/-! ### Statement 1: the laws of the image -/

/-- **Statement 1.**  The image of a well-formed form is a well-formed event game form.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `F`: the form of the Round domain (its image `F.toGame` is an event game form)
* `hF`: the laws of the form (`F.WF`)

The result is `F.toGame.WF`. -/
theorem toGame_wf [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) : F.toGame.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x q hq
    cases x with
    | round s =>
      simp only [toGame] at hq
      split_ifs at hq <;> simp [FinDist.zero, FinDist.pure] at hq
      rw [hq]; exact zero_le_one
    | mid s ar as =>
      simp only [toGame] at hq
      split_ifs at hq <;> simp [FinDist.zero, FinDist.pure] at hq <;> rw [hq] <;> exact zero_le_one
  · intro x
    cases x with
    | round s =>
      by_cases ht : F.terminal s = true
      · left; simp [EventGameForm.isTerminal, toGame, ht, FinDist.zero]
      · right; simp [toGame, ht, FinDist.mass_pure]
    | mid s ar as =>
      by_cases hv : F.validMid s ar as = true
      · right
        by_cases hl : as.length < n
        · simp [toGame, hv, hl, FinDist.mass_pure]
        · simp [toGame, hv, hl, FinDist.mass_pure]
      · left; simp [EventGameForm.isTerminal, toGame, hv, FinDist.zero]
  · intro x p hp
    rcases domQB_pre_charges F hp with ⟨s, rfl, ht, rfl⟩ | ⟨s, ar, as, rfl, hv, hc⟩
    · obtain ⟨h1, h2⟩ := hF.robotMenu_ok s ht
      refine ⟨by simpa [EventGameForm.menuAt, EventGameForm.infoAt, toGame, RoundState.info,
        RoundState.base] using h1, ?_⟩
      simp only [EventGameForm.menuAt, EventGameForm.infoAt, toGame, RoundState.info,
        RoundState.base]
      exact h2.map fun a b h => by cases h; rfl
    · rw [domQB_validMid_iff] at hv
      rcases hc with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
      · obtain ⟨h1, h2⟩ := hF.humanMenu_ok s hv.1 ⟨as.length, hl⟩
        refine ⟨by simpa [EventGameForm.menuAt, EventGameForm.infoAt, toGame, RoundState.info,
          RoundState.base] using h1, ?_⟩
        simp only [EventGameForm.menuAt, EventGameForm.infoAt, toGame, RoundState.info,
          RoundState.base]
        exact h2.map fun a b h => by cases h; rfl
      · simp [EventGameForm.menuAt]
  · intro x p hp hk
    rcases domQB_pre_charges F hp with ⟨s, rfl, ht, rfl⟩ | ⟨s, ar, as, rfl, hv, hc⟩
    · simp at hk
    · rcases hc with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
      · simp at hk
      · simp [EventGameForm.menuAt]
  · intro x p hp a ha
    rcases domQB_pre_charges F hp with ⟨s, rfl, ht, rfl⟩ | ⟨s, ar, as, rfl, hv, hc⟩
    · simp only [EventGameForm.menuAt, EventGameForm.infoAt, toGame, RoundState.info,
        RoundState.base, List.mem_map] at ha
      obtain ⟨ar, -, rfl⟩ := ha
      exact FinDist.isProb_pure _
    · rcases hc with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
      · simp only [EventGameForm.menuAt, EventGameForm.infoAt, toGame, RoundState.info,
          RoundState.base, List.mem_map] at ha
        obtain ⟨ah, -, rfl⟩ := ha
        exact FinDist.isProb_pure _
      · simp only [EventGameForm.menuAt, List.mem_singleton] at ha
        subst ha
        rw [domQB_validMid_iff] at hv
        obtain ⟨ht, hr, hok⟩ := hv
        exact (hF.trans_prob s ht ar hr as ⟨by have := hok.1; omega, hok⟩).map _
  · intro m hm
    rcases domQB_isMove_cases F hm with ⟨s, ar, rfl, -, -⟩ |
      ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hs'⟩
    · simp [toGame]
    · simp [toGame]; omega
    · obtain ⟨ht, hr, hok⟩ := (domQB_validMid_iff F s ar as).1 hv
      have := hF.rank_lt s ht ar hr as ⟨hl, hok⟩ s' hs'
      simp only [toGame, hl, Nat.sub_self, add_zero]
      nlinarith
  · intro m _
    exact toGame_hold_wf F m

/-- **Statement 1, continued.**  Every play ends with a waypoint move.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `F`: the form of the Round domain (its image `F.toGame` is an event game form)
* `hF`: the laws of the form (`F.WF`)

The result is `F.toGame.WaypointBeforeEnd`. -/
theorem toGame_waypointBeforeEnd [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) : F.toGame.WaypointBeforeEnd := by
  have _ := hF
  intro m hm hterm
  by_contra hwp
  rcases domQB_isMove_cases F hm with ⟨s, ar, rfl, ht, har⟩ |
    ⟨s, ar, as, ah, hlt, rfl, hv, hah⟩ | ⟨s, ar, as, s', rfl, -, -, -⟩
  · have hv : F.validMid s ar [] = true :=
      (domQB_validMid_iff F s ar []).2 ⟨ht, har, by simp [OkPrefix]⟩
    simp only [EventGameForm.isTerminal, toGame, hv, ite_true] at hterm
    split_ifs at hterm <;> simp [FinDist.pure] at hterm
  · rw [domQB_validMid_iff] at hv
    have hv' : F.validMid s ar (as ++ [ah]) = true :=
      (domQB_validMid_iff F s ar _).2 ⟨hv.1, hv.2.1, domQB_okPrefix_append F hv.2.2 hlt hah⟩
    simp only [EventGameForm.isTerminal, toGame, hv', ite_true] at hterm
    split_ifs at hterm <;> simp [FinDist.pure] at hterm
  · simp [toGame] at hwp

/-- **The open obligation between `IsJoint` and the laws of the record**
(`notes/model-design.md`, Sections 8.2 and 11.2): at every draw of a human's sub-move the
conditional law of a joint law is a probability.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `F`: the form of the Round domain (its image `F.toGame` is an event game form)
* `hF`: the laws of the form (`F.WF`)
* `ν`: the joint law of the humans' joint action at each state
* `hν`: `ν` is a joint law of the form (`IsJoint`: a probability on joint actions at every state
  that is not terminal)

The result is `F.ProbAtDraws ν`. -/
theorem probAtDraws_of_isJoint [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) {ν : St → FinDist K (List Ah)}
    (hν : F.IsJoint ν) : F.ProbAtDraws ν := by
  intro x p hp hb
  rcases domQB_pre_charges F hp with ⟨s, rfl, ht, rfl⟩ | ⟨s, ar, as, rfl, hv, hc⟩
  · simp [believed] at hb
  · rcases hc with ⟨hl, rfl⟩ | ⟨hl, rfl⟩
    · rw [domQB_validMid_iff] at hv
      have hrec := F.recorded_infoTuple s ar as hl.le
      have hbel : roundBelieved F (RoundMover.human ⟨as.length, hl⟩) = true := by
        simp [believed]
      simp only [EventGameForm.liftInfo, toInfoPolicy]
      simp only [EventGameForm.infoTuple, hbel, ite_true] at hrec ⊢
      rw [hrec]
      refine FinDist.IsProb.map ?_ _
      simp only [toGame, RoundState.info, RoundState.base]
      obtain ⟨hp1, hp2⟩ := hν s hv.1
      refine FinDist.domQB_condNext_isProb hp1 (hF.humanMenu_ok s hv.1 _).2 fun l hlc => ?_
      obtain ⟨hlen, hok⟩ := hp2 l hlc
      refine ⟨by omega, hok.2 ⟨as.length, hl⟩ _ ?_⟩
      exact List.getElem?_eq_getElem _
    · simp [believed] at hb

end RoundForm

/-! ### Statement 3: the image lies in the Round domain -/

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **Statement 3, continued: the image lies in the domain.**  The witnesses are the robot, the
humans in their order and the number of sub-moves made.  Its clause on the laws of the record
needs `RoundForm.probAtDraws_of_isJoint`.

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `Γ`: the goal labels
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `M`: the model of the Round domain (as a type)
* `hM`: the laws of `M` (`M.WF`)

The result is `IsRound` of the image (`M.toWorld`, `M.toHumanModel`) with the robot, the humans
in their order and the stage `RoundState.stage`. -/
theorem toGame_isRound [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (hM : M.WF) :
    IsRound M.toWorld M.toHumanModel RoundMover.robot ((List.finRange n).map RoundMover.human)
      RoundState.stage := by
  have hF := hM.form
  have hlen : ((List.finRange n).map (RoundMover.human (n := n))).length = n := by simp
  have hwf : M.toHumanModel.WF M.toRoundForm.toGame GoalSet.toGoalFamily :=
    M.toHumanModel_wf (M.toRoundForm.probAtDraws_of_isJoint hF hM.joint_joint)
      fun h g hg => M.toRoundForm.probAtDraws_of_isJoint hF (hM.cond_joint h g hg)
  refine
    { gameWF := M.toRoundForm.toGame_wf hF
      dataWF := ⟨hwf, fun h hh => ?_⟩
      flat := M.toHumanModel_unweighted
      unitWeights := M.toHumanModel_unitWeights
      robot := fun i => by simp [toHumanModel]
      relevant_eq := fun _ => rfl
      listed := fun h hh => ?_
      draw_same := fun x p hp => ?_
      stage_le := fun x p hp => ?_
      owner_robot := fun x p hp h0 => ?_
      owner_human := fun x p hp k hk hkn => ?_
      owner_chance := fun x p hp hk => ?_
      wp_iff := fun x p hp => ?_
      stage_next := fun m hm => ?_
      observed := fun i x x' h0 h0' hi => ?_
      hidden := fun i m hm hwp hi => ?_
      reach := fun h hh g hg => ?_
      coverage := fun h hh x h0 => ?_
      time := fun m hm => ?_ }
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact ⟨fun g _ => zero_lt_one, fun g t _ _ => rfl, fun g cells _ hc => by
      simp [toHumanModel, GoalSet.listed] at hc⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact ⟨_, _, _, rfl⟩
  · rcases RoundForm.domQB_pre_charges M.toRoundForm hp with ⟨s, rfl, -, rfl⟩ |
      ⟨s, ar, as, rfl, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;> rfl
  · rw [hlen]
    rcases RoundForm.domQB_pre_charges M.toRoundForm hp with ⟨s, rfl, -, rfl⟩ |
      ⟨s, ar, as, rfl, hv, -⟩
    · simp [RoundState.stage]
    · have := ((RoundForm.domQB_validMid_iff _ s ar as).1 hv).2.2.1
      simp [RoundState.stage]; omega
  · rcases RoundForm.domQB_pre_charges M.toRoundForm hp with ⟨s, rfl, -, rfl⟩ |
      ⟨s, ar, as, rfl, -, -⟩
    · rfl
    · simp [RoundState.stage] at h0
  · rw [hlen] at hkn
    rcases RoundForm.domQB_pre_charges M.toRoundForm hp with ⟨s, rfl, -, rfl⟩ |
      ⟨s, ar, as, rfl, -, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · simp [RoundState.stage] at hk
    · simp only [RoundState.stage, Nat.add_right_cancel_iff] at hk
      subst hk
      simp [hkn]
    · simp only [RoundState.stage, Nat.add_right_cancel_iff] at hk
      omega
  · rw [hlen] at hk
    rcases RoundForm.domQB_pre_charges M.toRoundForm hp with ⟨s, rfl, -, rfl⟩ |
      ⟨s, ar, as, rfl, -, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · simp [RoundState.stage] at hk
    · simp only [RoundState.stage, Nat.add_right_cancel_iff] at hk
      omega
    · rfl
  · rw [hlen]
    rcases RoundForm.domQB_pre_charges M.toRoundForm hp with ⟨s, rfl, -, rfl⟩ |
      ⟨s, ar, as, rfl, hv, ⟨hl, rfl⟩ | ⟨hl, rfl⟩⟩
    · simp [toWorld, RoundForm.toGame, RoundState.stage]
    · simp [toWorld, RoundForm.toGame, RoundState.stage]; omega
    · have := ((RoundForm.domQB_validMid_iff _ s ar as).1 hv).2.2.1
      simp [toWorld, RoundForm.toGame, RoundState.stage]; omega
  · rw [hlen]
    rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, hl, -⟩
    · simp [RoundState.stage]
    · simp [RoundState.stage]; omega
    · simp [RoundState.stage, hl]
  · cases x with
    | mid => simp [RoundState.stage] at h0
    | round s =>
      cases x' with
      | mid => simp [RoundState.stage] at h0'
      | round s' =>
        have : s = s' := by
          cases i <;> simpa [toWorld, RoundForm.toGame, RoundState.info, RoundState.base,
            RoundState.subs] using hi
        rw [this]
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, hl, -⟩
    · cases i <;> simp [toWorld, RoundForm.toGame, RoundState.info, RoundState.base,
        RoundState.subs]
    · cases i with
      | human k =>
        have hk : k.val ≠ as.length := fun h => hi (by
          show RoundMover.human k = RoundMover.human ⟨as.length, hl⟩
          congr 1; exact Fin.ext h)
        exact RoundState.info_hidden k s ar as ah hk
      | robot => rfl
      | chance => rfl
    · simp [toWorld, RoundForm.toGame] at hwp
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact ⟨_, rfl⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    cases x with
    | mid => simp [RoundState.stage] at h0
    | round s =>
      obtain ⟨g, hg, ht⟩ := hM.coverage j s
      exact ⟨g, hg, _, rfl, by simp [RoundState.stage, RoundState.base, ht]⟩
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, hl, -⟩ <;>
      simp [toWorld, RoundForm.toGame]


/-- the image of a well-formed model is a member of the Round domain.


* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `Γ`: the goal labels
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `M`: the model of the Round domain (as a type)
* `hM`: the laws of `M` (`M.WF`)

The result is `InRoundDomain M.toWorld M.toHumanModel`. -/
theorem toGame_inRoundDomain [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (M : RoundModel n St Ar Ah Γ K) (hM : M.WF) : InRoundDomain M.toWorld M.toHumanModel :=
  ⟨_, _, _, M.toGame_isRound hM⟩

end RoundModel

/-! ### One move of the image under the closed policy -/

/-- **The law of one move, unfolded**: the expectation of `φ` under the weighted law of one move
from `x` is the iterated expectation over the draw, the action and the landing.

* `S`, `X`, `K`, `D`, `V`: the signature, the states, the scalars, the laws of waiting times and
  the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: the arithmetic of the expectation
* `G`: the event game form
* `w`: the weight of every move
* `σ`: the state policy
* `x`: the state
* `φ`: the integrand, a function of the move

The result is that equation of expectations. -/
theorem EventGameForm.domQB_expect_moveLawAt {S : GameSig} {X K D V : Type} [Semiring K]
    [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D) (w : Move S X → K)
    (σ : StatePolicy S X K) (x : X) (φ : Move S X → V) :
    (G.moveLawAt w σ x).expect φ
      = (G.pre x).expect fun p => (σ p.1 p.2).expect fun a =>
          (G.land p.1 p.2 a).expect fun x' =>
            w ⟨x, p.1, p.2, a, x'⟩ • φ ⟨x, p.1, p.2, a, x'⟩ := by
  simp only [EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.expect_reweight,
    FinDist.expect_bind, FinDist.expect_map]

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

section OneMove

variable [Field K] {V : Type} [AddCommMonoid V] [Module K V]

/-- **The closed policy of the image is on the menus** where the robot's policy is: the humans
follow the interpreted joint law, which lists actions of their menus only.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_validMid_iff`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`: the division of the conditional laws
* `[DecidableEq K]`: the test of the mass 0 in the conditional laws
* `F`: the form
* `πr`: the robot's policy
* `hr`: `πr` charges only actions of the robot's menu
* `πh`: the humans' part of the profile (not read)
* `ν`: the joint law of the humans at each state

The result is `StatePolicy.OnMenu` of the closed policy at `F.toGame`. -/
theorem domQB_closeWith_onMenu [DecidableEq K] (F : RoundForm n St Ar Ah K) {πr : St → FinDist K Ar}
    (hr : ∀ s a, (πr s).Charges a → a ∈ F.robotMenu s) (πh : Fin n → St → FinDist K Ah)
    (ν : St → FinDist K (List Ah)) :
    (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
      (F.toInfoPolicy ν)).OnMenu F.toGame := by
  intro e y a ha
  unfold EventGameForm.closeWith at ha
  split_ifs at ha with hb
  · exact F.toInfoPolicy_onMenu ν e hb y a ha
  · cases e with
    | robot =>
      obtain ⟨a', ha', rfl⟩ := FinDist.charges_map_iff.1 ha
      exact List.mem_map.2 ⟨a', hr _ a' ha', rfl⟩
    | human h => simp [believed] at hb
    | chance =>
      rw [FinDist.Charges.of_pure ha]
      exact List.mem_singleton.2 rfl

/-- **One move from the start of a round** at a state that is not terminal: the robot's move, by
its policy.  Stated for every form `G` that is the image with another law of the waiting times.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_validMid_iff`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`: the scalars
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: the values form a module
* `F`: the form
* `G`: the event game form
* `hG`: `G` is the image `F.toGame` with the waits `G.hold`
* `w`: the weight of every move
* `πr`: the robot's policy
* `πh`: the humans' part of the profile (not read)
* `τ`: the joint policy of the humans (not read here)
* `s`: the state at which the round starts
* `hs`: `s` is not terminal
* `φ`: the integrand

The result: the expectation of `φ` under one move is `E_{ar ∼ πr s}[w m • φ m]` with `m` the robot's
move with `ar`. -/
theorem domQB_moveLawAt_round (F : RoundForm n St Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (w : Move F.sig (RoundState St Ar Ah) → K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (τ : InfoPolicy F.sig K) {s : St} (hs : F.terminal s = false)
    (φ : Move F.sig (RoundState St Ar Ah) → V) :
    (G.moveLawAt w (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh) τ)
        (RoundState.round s)).expect φ
      = (πr s).expect fun ar =>
          w ⟨.round s, RoundMover.robot, .round s, RoundAct.r ar, .mid s ar []⟩ •
            φ ⟨.round s, RoundMover.robot, .round s, RoundAct.r ar, .mid s ar []⟩ := by
  rw [EventGameForm.domQB_expect_moveLawAt, hG]
  simp [toGame, hs, EventGameForm.closeWith, believed, toProfile, EventGameForm.infoAt,
    RoundState.info, RoundState.base, FinDist.expect_map]

/-- **One move from the start of a round at a terminal state**: there is none.

* `n`, `St`, `Ar`, `Ah`, `K`, `V`: as in `domQB_moveLawAt_round`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `domQB_moveLawAt_round`
* `F`, `G`, `hG`, `w`: as in `domQB_moveLawAt_round`
* `σ`: the state policy
* `s`: the state
* `hs`: `s` is terminal
* `φ`: the integrand

The result: the expectation is 0. -/
theorem domQB_moveLawAt_round_terminal (F : RoundForm n St Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (w : Move F.sig (RoundState St Ar Ah) → K) (σ : StatePolicy F.sig (RoundState St Ar Ah) K)
    {s : St} (hs : F.terminal s = true) (φ : Move F.sig (RoundState St Ar Ah) → V) :
    (G.moveLawAt w σ (RoundState.round s)).expect φ = 0 := by
  rw [EventGameForm.domQB_expect_moveLawAt, hG]
  simp [toGame, hs]

/-- **One move from a state inside a round that is not valid**: there is none.

* `n`, `St`, `Ar`, `Ah`, `K`, `V`: as in `domQB_moveLawAt_round`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `domQB_moveLawAt_round`
* `F`, `G`, `hG`, `w`: as in `domQB_moveLawAt_round`
* `σ`: the state policy
* `s`, `ar`, `as`: the state
* `hv`: it is not valid
* `φ`: the integrand

The result: the expectation is 0. -/
theorem domQB_moveLawAt_invalid (F : RoundForm n St Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (w : Move F.sig (RoundState St Ar Ah) → K) (σ : StatePolicy F.sig (RoundState St Ar Ah) K)
    {s : St} {ar : Ar} {as : List Ah} (hv : F.validMid s ar as = false)
    (φ : Move F.sig (RoundState St Ar Ah) → V) :
    (G.moveLawAt w σ (RoundState.mid s ar as)).expect φ = 0 := by
  rw [EventGameForm.domQB_expect_moveLawAt, hG]
  simp [toGame, hv]

/-- **One move of a human inside a round**: the sub-move of the next human, by the conditional law
of the joint law given the recorded sub-moves.

* `n`, `St`, `Ar`, `Ah`, `K`, `V`: as in `domQB_moveLawAt_round`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `domQB_moveLawAt_round`
* `[DecidableEq K]`: the test of the mass 0 in the conditional law
* `F`, `G`, `hG`, `w`, `πr`, `πh`: as in `domQB_moveLawAt_round`
* `ν`: the joint law of the humans at each state
* `s`, `ar`, `as`: the state inside the round
* `hv`: it is valid
* `hl`: not every human has moved
* `φ`: the integrand

The result: the expectation of `φ` under one move is `E_{a ∼ condNext (ν s) as menu}[w m • φ m]`
with `m` the next human's sub-move with `a`. -/
theorem domQB_moveLawAt_human [DecidableEq K] (F : RoundForm n St Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (w : Move F.sig (RoundState St Ar Ah) → K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (ν : St → FinDist K (List Ah)) {s : St} {ar : Ar}
    {as : List Ah} (hv : F.validMid s ar as = true) (hl : as.length < n)
    (φ : Move F.sig (RoundState St Ar Ah) → V) :
    (G.moveLawAt w (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν)) (RoundState.mid s ar as)).expect φ
      = (FinDist.condNext (ν s) as (F.humanMenu ⟨as.length, hl⟩ s)).expect fun a =>
          w ⟨.mid s ar as, RoundMover.human ⟨as.length, hl⟩, .mid s ar as, RoundAct.h a,
            .mid s ar (as ++ [a])⟩ •
          φ ⟨.mid s ar as, RoundMover.human ⟨as.length, hl⟩, .mid s ar as, RoundAct.h a,
            .mid s ar (as ++ [a])⟩ := by
  rw [EventGameForm.domQB_expect_moveLawAt, hG]
  have hrec := F.recorded_infoTuple s ar as hl.le
  have hbel : roundBelieved F (RoundMover.human ⟨as.length, hl⟩) = true := by
    simp [believed]
  have hpre : F.toGame.pre (RoundState.mid s ar as)
      = FinDist.pure (RoundMover.human ⟨as.length, hl⟩, RoundState.mid s ar as) := by
    simp [toGame, hv, hl]
  have hσ : ({ F.toGame with hold := G.hold } :
      EventGameForm F.sig (RoundState St Ar Ah) K).closeWith
      (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
      (F.toInfoPolicy ν) (RoundMover.human ⟨as.length, hl⟩) (RoundState.mid s ar as)
      = (FinDist.condNext (ν s) as (F.humanMenu ⟨as.length, hl⟩ s)).map RoundAct.h := by
    simp only [EventGameForm.closeWith]
    simp only [show believed F.sig (fun i => decide (i = RoundMover.robot))
      (F.sig.owner (RoundMover.human ⟨as.length, hl⟩)) = true from hbel, ↓reduceIte]
    show F.toInfoPolicy ν (RoundMover.human ⟨as.length, hl⟩)
      (F.toGame.infoTuple (roundBelieved F) (RoundState.mid s ar as)) = _
    generalize ht : F.toGame.infoTuple (roundBelieved F) (RoundState.mid s ar as) = t at hrec
    have ht' : t (RoundMover.human ⟨as.length, hl⟩) = some (s, as[as.length]?) := by
      rw [← ht]
      simp [EventGameForm.infoTuple, hbel, toGame, RoundState.info, RoundState.base,
        RoundState.subs]
    simp only [toInfoPolicy, ht', hrec]
  simp only
  rw [hpre, FinDist.expect_pure]
  simp only
  rw [hσ, FinDist.expect_map]
  simp [toGame]

/-- **The landing of chance**, once every human has moved: by the transition kernel.

* `n`, `St`, `Ar`, `Ah`, `K`, `V`: as in `domQB_moveLawAt_round`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[AddCommMonoid V]`, `[Module K V]`: as in `domQB_moveLawAt_round`
* `F`, `G`, `hG`, `w`, `πr`, `πh`, `τ`: as in `domQB_moveLawAt_round`
* `s`, `ar`, `as`: the state inside the round
* `hv`: it is valid
* `hl`: every human has moved
* `φ`: the integrand

The result: the expectation of `φ` under one move is `E_{s' ∼ T(s, ar, as)}[w m • φ m]` with `m`
the landing at `s'`. -/
theorem domQB_moveLawAt_chance (F : RoundForm n St Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (w : Move F.sig (RoundState St Ar Ah) → K) (πr : St → FinDist K Ar)
    (πh : Fin n → St → FinDist K Ah) (τ : InfoPolicy F.sig K) {s : St} {ar : Ar} {as : List Ah}
    (hv : F.validMid s ar as = true) (hl : as.length = n)
    (φ : Move F.sig (RoundState St Ar Ah) → V) :
    (G.moveLawAt w (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh) τ)
        (RoundState.mid s ar as)).expect φ
      = (F.trans s ar as).expect fun s' =>
          w ⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go, .round s'⟩ •
            φ ⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go, .round s'⟩ := by
  rw [EventGameForm.domQB_expect_moveLawAt, hG]
  have hl' : ¬ as.length < n := by omega
  simp [toGame, hv, hl', EventGameForm.closeWith, believed, toProfile, FinDist.expect_map]

end OneMove

/-! ### The chain rule of the conditional laws -/

section Chain

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] {V : Type} [AddCommMonoid V]
  [Module K V]

omit [DecidableEq St] in
/-- **The chain rule of the sub-moves**: let `f` be a function of the states inside the round
from `s` that obeys the recursion of the humans' sub-moves under the conditional laws of the joint
law `ν s` (`hstep`), and equals `Φ ar as` once every human has moved (`hlast`).  Then at every valid
state inside the round, the mass of the recorded prefix times `f` is the expectation of `Φ ar`
over the joint actions with that prefix.  In a formula:
`ν(as ⊑ ·) • f(s, ar, as) = E_ν[Φ(ar, l); as ⊑ l]`.  Stated by induction on the number `k` of
humans still to move.

* `k`: a natural number
* `ar`: the robot's action
* `as`: the humans' actions so far
* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_validMid_iff`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: the values form a module
* `F`: the form
* `hF`: the laws of the form
* `ν`: the joint law of the humans at each state
* `s`: the state at which the round began
* `hs`: `s` is not terminal
* `hν`: `ν s` is a joint law at `s`: a probability that charges only joint actions
* `f`: the function of the states
* `Φ`: its value once every human has moved, a function of the robot's action and the joint action
* `hstep`: the recursion of the sub-moves at the valid states where not every human has moved
* `hlast`: `f` is `Φ` at the valid states where every human has moved

The result: for every `k`, `ar` and `as` with `n − |as| = k`, `|as| ≤ n` and the state valid, the
equation above. -/
theorem domQB_chain (F : RoundForm n St Ar Ah K) (hF : F.WF) (ν : St → FinDist K (List Ah))
    {s : St} (hs : F.terminal s = false)
    (hν : (ν s).IsProb ∧ ∀ as, (ν s).Charges as → F.JointAction s as) (f : RoundState St Ar Ah → V)
    (Φ : Ar → List Ah → V)
    (hstep : ∀ ar as (hl : as.length < n), F.validMid s ar as = true →
      f (.mid s ar as) = (FinDist.condNext (ν s) as (F.humanMenu ⟨as.length, hl⟩ s)).expect
        fun a => f (.mid s ar (as ++ [a])))
    (hlast : ∀ ar as, F.validMid s ar as = true → as.length = n → f (.mid s ar as) = Φ ar as) :
    ∀ k (ar : Ar) (as : List Ah), n - as.length = k → as.length ≤ n →
      F.validMid s ar as = true →
      FinDist.prefixMass (ν s) as • f (.mid s ar as)
        = ((ν s).filter fun l => decide (as <+: l)).expect (Φ ar) := by
  obtain ⟨hp1, hp2⟩ := hν
  intro k
  induction k with
  | zero =>
    intro ar as hk hle hv
    have hl : as.length = n := by omega
    rw [hlast ar as hv hl]
    have : ((ν s).filter fun l => decide (as <+: l)).expect (Φ ar)
        = ((ν s).filter fun l => decide (as <+: l)).expect fun _ => Φ ar as := by
      apply FinDist.expect_congr
      intro e he hw
      obtain ⟨he1, he2⟩ := List.mem_filter.1 he
      have hpre : as <+: e.1 := by simpa using he2
      obtain ⟨hlen, -⟩ := hp2 e.1 ⟨e.2, he1, hw⟩
      rw [hpre.eq_of_length (by omega)]
    rw [this, FinDist.domQB_expect_const]
    rfl
  | succ k ih =>
    intro ar as hk hle hv
    have hl : as.length < n := by omega
    have hv' := (domQB_validMid_iff F s ar as).1 hv
    by_cases h0 : FinDist.prefixMass (ν s) as = 0
    · rw [h0, zero_smul, FinDist.domQB_expect_eq_zero (FinDist.domQB_filter_nonneg hp1.1 _) h0]
    · rw [hstep ar as hl hv]
      have hm := (hF.humanMenu_ok s hs ⟨as.length, hl⟩).2
      unfold FinDist.condNext
      simp only [h0, ↓reduceIte]
      simp only [FinDist.expect, List.map_map, Function.comp_def]
      rw [List.smul_sum, List.map_map]
      simp only [Function.comp_def]
      have step : ∀ a ∈ F.humanMenu ⟨as.length, hl⟩ s,
          (FinDist.prefixMass (ν s) as • (FinDist.prefixMass (ν s) (as ++ [a]) /
              FinDist.prefixMass (ν s) as) • f (.mid s ar (as ++ [a])))
          = ((ν s).filter fun l => decide (as ++ [a] <+: l)).expect (Φ ar) := by
        intro a ha
        rw [smul_smul, mul_div_cancel₀ _ h0]
        refine ih ar (as ++ [a]) (by simp; omega) (by simp; omega) ?_
        exact (domQB_validMid_iff F s ar _).2
          ⟨hv'.1, hv'.2.1, domQB_okPrefix_append F hv'.2.2 hl ha⟩
      rw [List.map_congr_left step]
      have := FinDist.domQB_sum_expect_filter (ν s) (F.humanMenu ⟨as.length, hl⟩ s) hm
        (fun a l => decide (as ++ [a] <+: l)) (fun l => decide (as <+: l)) (Φ ar) ?_
      · simpa [FinDist.expect] using this
      · intro e he hw
        obtain ⟨hlen, hok⟩ := hp2 e.1 ⟨e.2, he, hw⟩
        have hlt : as.length < e.1.length := by omega
        refine ⟨_, hok.2 ⟨as.length, hl⟩ _ (List.getElem?_eq_getElem hlt), fun b => ?_⟩
        simp only [decide_eq_true_eq]
        exact FinDist.domQB_prefix_append_iff hlt

omit [DecidableEq St] in
/-- **The chain rule from the start of the round**: under the hypotheses of `domQB_chain`, after
the robot's move with an action `ar` of its menu, `f` is the expectation of `Φ ar` under the joint
law: `f(s, ar, []) = E_{l ∼ ν s}[Φ(ar, l)]`.

* `n`, `St`, `Ar`, `Ah`, `K`, `V`: as in `domQB_chain`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[AddCommMonoid V]`, `[Module K V]`: the values form a module
* `F`, `hF`, `ν`, `s`, `hs`, `hν`, `f`, `Φ`, `hstep`, `hlast`: as in `domQB_chain`
* `ar`: the robot's action
* `har`: it is on the robot's menu at `s`

The result is that equation. -/
theorem domQB_chain_start (F : RoundForm n St Ar Ah K) (hF : F.WF)
    (ν : St → FinDist K (List Ah)) {s : St} (hs : F.terminal s = false)
    (hν : (ν s).IsProb ∧ ∀ as, (ν s).Charges as → F.JointAction s as)
    (f : RoundState St Ar Ah → V) (Φ : Ar → List Ah → V)
    (hstep : ∀ ar as (hl : as.length < n), F.validMid s ar as = true →
      f (.mid s ar as) = (FinDist.condNext (ν s) as (F.humanMenu ⟨as.length, hl⟩ s)).expect
        fun a => f (.mid s ar (as ++ [a])))
    (hlast : ∀ ar as, F.validMid s ar as = true → as.length = n → f (.mid s ar as) = Φ ar as)
    {ar : Ar} (har : ar ∈ F.robotMenu s) :
    f (.mid s ar []) = (ν s).expect (Φ ar) := by
  have hv : F.validMid s ar [] = true :=
    (domQB_validMid_iff F s ar []).2 ⟨hs, har, by simp [OkPrefix]⟩
  have hfil : ((ν s).filter fun l => decide ([] <+: l)) = ν s := by
    obtain ⟨L⟩ := ν s; simp [FinDist.filter]
  have hpm : FinDist.prefixMass (ν s) [] = 1 := by
    unfold FinDist.prefixMass; rw [hfil]; exact hν.1.2
  have := F.domQB_chain hF ν hs hν f Φ hstep hlast _ ar [] rfl (by simp) hv
  rwa [hpm, one_smul, hfil] at this

end Chain

/-! ### Statement 4: the correspondence at the level of the waypoint chain -/

/-- **Statement 4: the correspondence at the level of the waypoint chain** (plan task 3.1, point
(f)).  The robot follows its policy and the humans a joint law.  From the start of a round at a
state that is not terminal, the kernel of the waypoint chain of the image, with the weight of
every move given by a weight function `δ` on laws of waiting times that gives no wait the weight
1, is the weight of the duration 1 times the image of the paper's law of the next state.  The
humans' part `πh` of the profile is not read: the humans are believed players.
In a formula: `N((round s), ·) = 0` if `s` is terminal, else `δ(fixed 1) · (round)_* T(s, πr, ν)`,
with `N` the kernel of the waypoint chain (`nextWaypointAt`) of the image under the weight
`F.toGame.weight δ` and the policy that closes the image with the robot as the own mover
(`closeWith`), and `T` the paper's law of the next state (`stepLaw`).

* `n`: the number of humans
* `St`, `Ar`, `Ah`: the paper's states, the robot's actions and the humans' actions
* `K`: the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions, which the interpreted signature needs
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `F`: the form of the Round domain (its image `F.toGame` is an event game form)
* `hF`: the laws of the form (`F.WF`)
* `δ`: the weight of a law of waiting time; a move weighs `δ` of the law of its wait
* `hδ`: no wait weighs 1, `δ WaitLaw.none = 1`
* `πr`: the robot's policy, a finite law of its action at each state
* `hr`: `πr` is a policy on the robot's menu
* `πh`: the policy of each human (not read)
* `ν`: the joint law of the humans' joint action at each state
* `hν`: `ν` is a joint law of the form (`IsJoint`)
* `s`: the paper's state at which the round starts

The result is that equation of finite measures on the states of the image. -/
theorem toGame_nextWaypointAt [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) (δ : WaitLaw K → K) (hδ : δ WaitLaw.none = 1)
    {πr : St → FinDist K Ar} (hr : IsPolicy F.robotMenu πr) (πh : Fin n → St → FinDist K Ah)
    {ν : St → FinDist K (List Ah)} (hν : F.IsJoint ν) (s : St) :
    F.toGame.nextWaypointAt (F.toGame.weight δ)
        (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
          (F.toInfoPolicy ν)) (RoundState.round s)
      = if F.terminal s then 0
        else δ (WaitLaw.fixed 1) • ((F.stepLaw πr ν s).map RoundState.round).toFinsupp := by
  have hon := F.domQB_closeWith_onMenu (fun s a ha => (hr s).1 a ha) πh ν
  have hrank := (F.toGame_wf hF).rank_lt
  set N := F.toGame.nextWaypointAt (F.toGame.weight δ)
    (F.toGame.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
      (F.toInfoPolicy ν)) with hN
  have hNeq := fun x => F.toGame.nextWaypointAt_eq hrank (F.toGame.weight δ) _ hon x
  rw [← hN] at hNeq
  by_cases hs : F.terminal s = true
  · simp only [hs, ↓reduceIte]
    rw [hNeq, F.domQB_moveLawAt_round_terminal F.toGame rfl _ _ hs]
  · simp only [Bool.not_eq_true] at hs
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    rw [hNeq, F.domQB_moveLawAt_round F.toGame rfl _ πr πh _ hs]
    have key : ∀ ar, (πr s).Charges ar →
        N (RoundState.mid s ar [])
          = (ν s).expect fun l =>
            δ (WaitLaw.fixed 1) • ((F.trans s ar l).map RoundState.round).toFinsupp := by
      intro ar har
      refine F.domQB_chain_start hF ν hs (hν s hs) N
        (fun ar l => δ (WaitLaw.fixed 1) • ((F.trans s ar l).map RoundState.round).toFinsupp)
        (fun ar as hl hv => ?_) (fun ar as hv hl => ?_) ((hr s).1 ar har)
      · rw [hNeq, F.domQB_moveLawAt_human F.toGame rfl _ πr πh ν hv hl]
        simp [toGame, EventGameForm.weight, hδ]
      · rw [hNeq, F.domQB_moveLawAt_chance F.toGame rfl _ πr πh _ hv hl]
        simp [toGame, EventGameForm.weight, FinDist.toFinsupp, FinDist.domQB_expect_smul,
          FinDist.expect_map]
        rfl
    rw [FinDist.expect_congr _ _ (fun ar => (ν s).expect fun l =>
        δ (WaitLaw.fixed 1) • ((F.trans s ar l).map RoundState.round).toFinsupp)
      fun p hp hw => by
        simp only [toGame, EventGameForm.weight, reduceCtorEq, ↓reduceIte, decide_false,
          Bool.false_eq_true, hδ, one_smul]
        exact key p.1 ⟨p.2, hp, hw⟩]
    simp only [FinDist.domQB_expect_smul]
    congr 1
    simp only [stepLaw, FinDist.toFinsupp, FinDist.expect_map, FinDist.expect_bind]

end RoundForm

end SafeAgents
