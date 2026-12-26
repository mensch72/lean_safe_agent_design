import Trial.Power.VersionsLikenessAxioms

/-!
# Goals that are partly alike: when each axiom on the count holds

`Trial/Power/VersionsLikeness.lean` defines a count in which goals that are alike add less: each
goal has shares in features, and for each feature only the goal counts that adds most there. Five of
the axioms on the count hold for any shares (`Trial/Power/VersionsLikenessAxioms.lean`). Here is,
for each of the others, for which shares it holds. The shares are given, and the axiom is asked for
all data: for all chances, times, volumes and counts after the goals.

* **`oneByOne_iff`**, goals are counted one by one: exactly if the goal shares no feature with the
  others.
* **`likelier_iff`**, a larger chance counts more, and **`exchange_iff`**, laws that count alike may
  be exchanged: exactly if the goal has a feature that none of the others has.
* **`split_iff`**, a state that is split in two counts the same: exactly if the two halves share no
  feature and the shares of the state are the mixture of theirs, weighted by volume.
* **`path_iff`**, a goal is a path: exactly if the paths through a goal are alike as the goals after
  it are, and share no feature with this goal, and if the other goals share no feature with this
  goal and with the paths through it. Paths that are as alike as their steps are meet the first two
  conditions (`path_steps`).
* **`oneByOne_of_path`**, **`chances_of_oneByOne`**: the conditions are nested. Where a goal is a
  path it is also counted one by one, and then a larger chance counts more and laws that count alike
  may be exchanged. The converse fails: for the last two it is enough that the goal has something of
  its own, however much else it shares.

Definitions: `Likeness.others`, `Likeness.top`, `Likeness.OneByOneAxiom`, `Likeness.LikelierAxiom`,
`Likeness.ExchangeAxiom`, `Likeness.SplitAxiom`, `Likeness.PathAxiom`, `Likeness.atOnce`,
`Likeness.inSteps`.
-/

namespace SafeAgents.Likeness

open MeasureTheory WholeCount
open scoped ENNReal

variable {F G ι κ : Type} [Fintype F] [Fintype G] [Fintype ι] [Fintype κ] {ζ ω : ℝ}

/-! ### Lists of goals with given shares -/

/-- **the list of goals with given shares.**

* `F`: the features (implicit)
* `ι`, `[Fintype ι]`: the names of the goals, finitely many (implicit)
* `b`: the shares of each goal
* `d`: its data

The result is the list of the goals with their shares and data. -/
def others (b : ι → F → ℝ) (d : ι → TimeDatum) : Multiset (LikeWay F) :=
  Finset.univ.val.map fun i => (b i, d i)

/-- **what the best goal adds through a feature.**

* `F`: the features (implicit)
* `ι`, `[Fintype ι]`: the names of the goals, finitely many (implicit)
* `b`: the shares of each goal
* `u`: what each goal adds in the present count
* `f`: the feature

The result is the greatest product of a share in `f` and what the goal adds; without goals 0. -/
noncomputable def top (b : ι → F → ℝ) (u : ι → ℝ) (f : F) : ℝ :=
  Finset.univ.fold max 0 fun i => b i f * u i

omit [Fintype F] in
/-- the greatest product is at most a number exactly if no product is larger and the number is not
negative.

* `F`: the features (implicit)
* `ι`, `[Fintype ι]`: the names of the goals, finitely many (implicit)
* `b`, `u`, `f`: the shares, what the goals add, and the feature (implicit)
* `r`: the number (implicit)

The result is the equivalence. -/
theorem top_le {b : ι → F → ℝ} {u : ι → ℝ} {f : F} {r : ℝ} :
    top b u f ≤ r ↔ 0 ≤ r ∧ ∀ i, b i f * u i ≤ r := by
  simp [top, Finset.fold_max_le]

omit [Fintype F] in
/-- the greatest product is not negative.

* `F`: the features (implicit)
* `ι`, `[Fintype ι]`: the names of the goals, finitely many (implicit)
* `b`, `u`, `f`: the shares, what the goals add, and the feature

The result is the inequality. -/
theorem top_nonneg (b : ι → F → ℝ) (u : ι → ℝ) (f : F) : 0 ≤ top b u f := (top_le.1 le_rfl).1

omit [Fintype F] in
/-- each product is at most the greatest one.

* `F`: the features (implicit)
* `ι`, `[Fintype ι]`: the names of the goals, finitely many (implicit)
* `b`, `u`, `f`: the shares, what the goals add, and the feature
* `i`: a goal

The result is the inequality. -/
theorem le_top (b : ι → F → ℝ) (u : ι → ℝ) (f : F) (i : ι) : b i f * u i ≤ top b u f :=
  (top_le.1 le_rfl).2 i

omit [Fintype F] in
/-- through a feature that no goal has nothing is added.

* `F`: the features (implicit)
* `ι`, `[Fintype ι]`: the names of the goals, finitely many (implicit)
* `b`, `f`: the shares and the feature (implicit)
* `h`: no goal has a share in it
* `u`: what the goals add

The result is the equation. -/
theorem top_none {b : ι → F → ℝ} {f : F} (h : ∀ i, b i f = 0) (u : ι → ℝ) : top b u f = 0 :=
  (top_le.2 ⟨le_rfl, fun i => by rw [h i, zero_mul]⟩).antisymm (top_nonneg b u f)

omit [Fintype F] in
/-- if all goals add a multiple, so does the best one.

* `F`: the features (implicit)
* `ι`, `[Fintype ι]`: the names of the goals, finitely many (implicit)
* `b`, `u`, `f`: the shares, what the goals add, and the feature
* `s`: the factor (implicit)
* `hs`: it is not negative

The result is the equation. -/
theorem top_scale (b : ι → F → ℝ) (u : ι → ℝ) (f : F) {s : ℝ} (hs : 0 ≤ s) :
    top b (fun i => s * u i) f = s * top b u f := by
  rcases hs.eq_or_lt with rfl | hs
  · refine le_antisymm (top_le.2 ⟨by simp, fun i => by simp⟩) ?_
    rw [zero_mul]
    exact top_nonneg _ _ _
  · refine le_antisymm (top_le.2 ⟨mul_nonneg hs.le (top_nonneg _ _ _), fun i => ?_⟩) ?_
    · rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (le_top b u f i) hs.le
    · rw [← le_div_iff₀' hs]
      refine top_le.2 ⟨div_nonneg (top_nonneg _ _ _) hs.le, fun i => ?_⟩
      rw [le_div_iff₀' hs, mul_left_comm]
      exact le_top b (fun i => s * u i) f i

omit [Fintype F] in
/-- what a list of goals adds through a feature.

* `F`: the features (implicit)
* `ι`, `[Fintype ι]`: the names of the goals, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `b`, `d`: the shares and the data of the goals
* `f`: the feature

The result is the equation. -/
theorem topShare_others (ζ ω : ℝ) (b : ι → F → ℝ) (d : ι → TimeDatum) (f : F) :
    topShare ζ ω f (others b d) = top b (fun i => wayAdds ζ ω (d i)) f := by
  simp only [topShare, others, Multiset.map_map, Function.comp_def, top, Finset.fold]

omit [Fintype F] in
/-- what two lists of goals add together through a feature.

* `F`: the features (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `f`: the feature
* `m`, `n`: the two lists

The result is the equation. -/
theorem topShare_add (ζ ω : ℝ) (f : F) (m n : Multiset (LikeWay F)) :
    topShare ζ ω f (m + n) = max (topShare ζ ω f m) (topShare ζ ω f n) := by
  induction m using Multiset.induction_on with
  | empty => rw [zero_add, topShare_zero, max_eq_right (topShare_nonneg f n)]
  | cons e m ih => rw [Multiset.cons_add, topShare_cons, topShare_cons, ih, max_assoc]

/-- **the count of a goal beside others.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the goals, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `a`, `k`: the shares and the data of the goal
* `b`, `d`: the shares and the data of the others

The result is the equation. -/
theorem count_beside (ζ ω : ℝ) (a : F → ℝ) (k : TimeDatum) (b : ι → F → ℝ) (d : ι → TimeDatum) :
    likeCount ζ ω ((a, k) ::ₘ others b d)
      = 1 + ∑ f, max (a f * wayAdds ζ ω k) (top b (fun i => wayAdds ζ ω (d i)) f) := by
  simp only [likeCount_cons, topShare_others]

/-- the count of a list of goals.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the goals, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `b`, `d`: the shares and the data of the goals

The result is the equation. -/
theorem count_others (ζ ω : ℝ) (b : ι → F → ℝ) (d : ι → TimeDatum) :
    likeCount ζ ω (others b d) = 1 + ∑ f, top b (fun i => wayAdds ζ ω (d i)) f := by
  simp only [likeCount, topShare_others]

/-- **a goal can add any number that is not negative**: there are data with it.

* `ζ`: the exponent (implicit)
* `hζ`: it is positive
* `ω`: the discount rate
* `u`: the number (implicit)
* `hu`: it is not negative

The result is that there are good data with which the goal adds this number. -/
theorem exists_datum (hζ : 0 < ζ) (ω : ℝ) {u : ℝ} (hu : 0 ≤ u) : ∃ e : TimeDatum, e.Good ∧
    wayAdds ζ ω e = u := by
  have h1 : 0 < max u 1 := zero_lt_one.trans_le (le_max_right _ _)
  have h2 : 0 ≤ u / max u 1 := div_nonneg hu h1.le
  have h3 : 0 ≤ (u / max u 1) ^ ζ⁻¹ := Real.rpow_nonneg h2 _
  have h4 : (u / max u 1) ^ ζ⁻¹ ≤ 1 :=
    Real.rpow_le_one h2 ((div_le_one h1).2 (le_max_left _ _)) (inv_nonneg.2 hζ.le)
  refine ⟨⟨1, 1, ENNReal.ofReal ((u / max u 1) ^ ζ⁻¹) • Measure.dirac 0, max u 1⟩,
    ⟨one_pos, one_pos, (isTimeLaw_dirac le_rfl).smul (ENNReal.ofReal_le_one.2 h4),
      le_max_right _ _⟩, ?_⟩
  rw [wayAdds_now ζ ω h3, ← Real.rpow_mul h2, inv_mul_cancel₀ hζ.ne', Real.rpow_one,
    div_mul_cancel₀ _ h1.ne']

/-- a goal with weight and volume 1 that is reached at once and for sure adds the count after it.

* `ζ`, `ω`: the exponent and the discount rate
* `x`: the count after the goal

The result is the equation. -/
theorem wayAdds_sure (ζ ω x : ℝ) : wayAdds ζ ω ⟨1, 1, Measure.dirac 0, x⟩ = x := by
  have h := wayAdds_now ζ ω zero_le_one x
  rwa [ENNReal.ofReal_one, one_smul, Real.one_rpow, one_mul] at h

/-- what one goal alone adds.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `a`: the shares of the goal (implicit)
* `ha`: they are shares
* `k`: its data
* `hk`: what it adds is not negative

The result is the equation for the difference of the two counts. -/
theorem adds_alone (ζ ω : ℝ) {a : F → ℝ} (ha : IsShares a) (k : TimeDatum)
    (hk : 0 ≤ wayAdds ζ ω k) :
    likeCount ζ ω ((a, k) ::ₘ 0) - likeCount ζ ω (0 : Multiset (LikeWay F)) = wayAdds ζ ω k := by
  rw [likeCount_cons, likeCount_zero]
  simp only [topShare_zero, max_eq_left (mul_nonneg (ha.nonneg _) hk), sum_shares ha]
  ring

/-! ### The axioms for given shares -/

/-- **The axiom that goals are counted one by one, for given shares.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `a`: the shares of a goal
* `b`: the shares of the others

The result is a proposition: for all data `k` of the goal and `d` of the others, the goal adds
beside them what it adds alone. -/
def OneByOneAxiom (ζ ω : ℝ) (a : F → ℝ) (b : ι → F → ℝ) : Prop :=
  ∀ (k : TimeDatum) (d : ι → TimeDatum), k.Good → (∀ i, (d i).Good) →
    likeCount ζ ω ((a, k) ::ₘ others b d) - likeCount ζ ω (others b d)
      = likeCount ζ ω ((a, k) ::ₘ 0) - likeCount ζ ω (0 : Multiset (LikeWay F))

/-- **The axiom that a larger chance counts more, for given shares.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `a`: the shares of a goal
* `b`: the shares of the others

The result is a proposition: for all data `k` of the goal and `d` of the others, the count is larger
if the goal is reached at once with a larger chance (`p'` in the place of `p`). -/
def LikelierAxiom (ζ ω : ℝ) (a : F → ℝ) (b : ι → F → ℝ) : Prop :=
  ∀ (k : TimeDatum) (d : ι → TimeDatum) (p p' : ℝ), k.Good → (∀ i, (d i).Good) → 0 ≤ p → p < p' →
    p' ≤ 1 →
      likeCount ζ ω ((a, { k with law := ENNReal.ofReal p • Measure.dirac 0 }) ::ₘ others b d) <
        likeCount ζ ω ((a, { k with law := ENNReal.ofReal p' • Measure.dirac 0 }) ::ₘ others b d)

/-- **The axiom that laws that count alike may be exchanged, for given shares.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `a`: the shares of a goal
* `b`: the shares of the others

The result is a proposition: for all data `k` of the goal and `d` of the others, if the count is the
same with another law `μ` of the time of arrival, it is still the same if a law `ν` is added to
both. -/
def ExchangeAxiom (ζ ω : ℝ) (a : F → ℝ) (b : ι → F → ℝ) : Prop :=
  ∀ (k : TimeDatum) (μ ν : Measure ℝ) (d : ι → TimeDatum), k.Good → IsTimeLaw μ →
    IsTimeLaw (k.law + ν) → IsTimeLaw (μ + ν) → (∀ i, (d i).Good) →
      likeCount ζ ω ((a, k) ::ₘ others b d) =
          likeCount ζ ω ((a, { k with law := μ }) ::ₘ others b d) →
        likeCount ζ ω ((a, { k with law := k.law + ν }) ::ₘ others b d) =
          likeCount ζ ω ((a, { k with law := μ + ν }) ::ₘ others b d)

/-- **The axiom that a state that is split in two counts the same, for given shares.**

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `a`: the shares of the whole
* `b`, `b'`: the shares of the two halves
* `v`, `v'`: their volumes

The result is a proposition: for all data `k` of the state (without its volume) and beside all other
goals `n`, the whole counts what the two halves count together; each half is reached with its part
of the chance, by volume. -/
def SplitAxiom (ζ ω : ℝ) (a b b' : F → ℝ) (v v' : ℝ) : Prop :=
  ∀ (k : TimeDatum) (n : Multiset (LikeWay F)), k.Good → AllFit n →
    likeCount ζ ω ((a, { k with vol := v + v' }) ::ₘ n) = likeCount ζ ω
      ((b, { k with vol := v, law := ENNReal.ofReal (v / (v + v')) • k.law }) ::ₘ
        (b', { k with vol := v', law := ENNReal.ofReal (v' / (v + v')) • k.law }) ::ₘ n)

/-- **The axiom that a goal is a path, for given shares**: the goals after a goal may be listed as
paths beside it.

* `F`, `[Fintype F]`: the features of the goals and paths that are listed together, finitely many
  (implicit)
* `G`, `[Fintype G]`: the features of the goals after the first goal, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `κ`, `[Fintype κ]`: the names of the goals after the first goal, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `a`: the shares of the first goal
* `b`: the shares of the goals after it, among each other
* `p`: the shares of the paths through the first goal to each goal after it
* `g`: the shares of the other goals

The result is a proposition: for all data `k` of the first goal, `e` of the goals after it and `d`
of the others, both lists count the same. -/
def PathAxiom (ζ ω : ℝ) (a : F → ℝ) (b : κ → G → ℝ) (p : κ → F → ℝ) (g : ι → F → ℝ) : Prop :=
  ∀ (k : TimeDatum) (e : κ → TimeDatum) (d : ι → TimeDatum), k.Good → (∀ z, (e z).Good) →
    (∀ i, (d i).Good) →
      likeCount ζ ω ((a, { k with later := likeCount ζ ω (others b e) }) ::ₘ others g d) =
        likeCount ζ ω ((a, { k with later := likeCount ζ ω (0 : Multiset (LikeWay F)) }) ::ₘ
          (others p (fun z => k.after (e z)) + others g d))

/-! ### Goals are counted one by one -/

/-- **When goals are counted one by one**: a goal adds beside given others what it adds alone, for
all data, exactly if it shares no feature with any of them.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hω`: the discount rate is not negative
* `a`, `ha`: the shares of the goal, and that they are shares
* `b`, `hb`: the shares of the others, and that they are shares

The result is the equivalence. -/
theorem oneByOne_iff (hω : 0 ≤ ω) {a : F → ℝ} (ha : IsShares a) {b : ι → F → ℝ}
    (hb : ∀ i, IsShares (b i)) :
    OneByOneAxiom ζ ω a b ↔ ∀ i f, a f = 0 ∨ b i f = 0 := by
  constructor
  · intro h i f
    obtain ⟨hg, hu⟩ := stayGoal_facts ζ ω
    have h1 := h stayGoal (fun _ => stayGoal) hg fun _ => hg
    rw [adds_alone ζ ω ha _ (wayAdds_nonneg hω hg), count_beside, count_others, hu,
      add_sub_add_left_eq_sub, sub_eq_iff_eq_add] at h1
    simp only [mul_one] at h1
    have h2 : ∑ g, max (a g) (top b (fun _ => 1) g) = ∑ g, (a g + top b (fun _ => 1) g) := by
      rw [h1, Finset.sum_add_distrib, ha.sum_one]
    have h3 := (Finset.sum_eq_sum_iff_of_le fun g _ =>
      max_le_add_of_nonneg (ha.nonneg g) (top_nonneg b _ g)).1 h2 f (Finset.mem_univ f)
    rcases le_total (a f) (top b (fun _ => 1) f) with h4 | h4
    · rw [max_eq_right h4, right_eq_add] at h3
      exact Or.inl h3
    · rw [max_eq_left h4, left_eq_add] at h3
      have h5 := le_top b (fun _ => 1) f i
      rw [h3, mul_one] at h5
      exact Or.inr (h5.antisymm ((hb i).nonneg f))
  · intro h k d hk hd
    rw [adds_alone ζ ω ha k (wayAdds_nonneg hω hk),
      likeCount_cons_alone hω (e := (a, k)) ⟨ha, hk⟩ fun x hx f => ?_, add_sub_cancel_left]
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact h i f

/-! ### Chances -/

/-- a goal with a feature of its own counts more if it adds more.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `a`, `ha`: the shares of the goal, and that they are shares
* `T`: what the others add through each feature (implicit)
* `f`, `hf`, `h0`: a feature in which the goal has a share and through which the others add nothing
* `c`, `c'`, `hc`, `h`: two numbers, `0 ≤ c < c'`

The result is the inequality of the two sums over the features. -/
theorem beside_lt {a : F → ℝ} (ha : IsShares a) {T : F → ℝ} {f : F} (hf : 0 < a f) (h0 : T f = 0)
    {c c' : ℝ} (hc : 0 ≤ c) (h : c < c') :
    ∑ g, max (a g * c) (T g) < ∑ g, max (a g * c') (T g) := by
  refine Finset.sum_lt_sum (fun g _ => max_le_max_right _ (mul_le_mul_of_nonneg_left h.le
    (ha.nonneg g))) ⟨f, Finset.mem_univ f, ?_⟩
  rw [h0, max_eq_left (mul_nonneg hf.le hc), max_eq_left (mul_nonneg hf.le (hc.trans h.le))]
  exact mul_lt_mul_of_pos_left h hf

/-- if a goal has no feature of its own, the others can cover it.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `a`, `ha`: the shares of the goal, and that they are shares
* `b`, `hb`: the shares of the others, and that they are shares
* `h`: in each feature in which the goal has a share one of the others has one

The result is a number `x ≥ 1` such that, if each of the others adds `x`, they add through each
feature at least the share of the goal. -/
theorem covered {a : F → ℝ} (ha : IsShares a) {b : ι → F → ℝ} (hb : ∀ i, IsShares (b i))
    (h : ∀ f, 0 < a f → ∃ i, b i f ≠ 0) : ∃ x : ℝ, 1 ≤ x ∧ ∀ f, a f ≤ top b (fun _ => x) f := by
  have h0 : ∀ i f, 0 ≤ a f / b i f := fun i f => div_nonneg (ha.nonneg f) ((hb i).nonneg f)
  have h1 : ∀ i f, a f / b i f ≤ ∑ i, ∑ f, a f / b i f := fun i f =>
    (Finset.single_le_sum (fun g _ => h0 i g) (Finset.mem_univ f)).trans
      (Finset.single_le_sum (f := fun i => ∑ f, a f / b i f)
        (fun j _ => Finset.sum_nonneg fun g _ => h0 j g) (Finset.mem_univ i))
  refine ⟨1 + ∑ i, ∑ f, a f / b i f, le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun f _ => h0 i f), fun f => ?_⟩
  rcases (ha.nonneg f).eq_or_lt with h2 | h2
  · rw [← h2]
    exact top_nonneg _ _ _
  · obtain ⟨i, hi⟩ := h f h2
    have h3 : 0 < b i f := ((hb i).nonneg f).lt_of_ne' hi
    refine le_trans ?_ (le_top b _ f i)
    rw [← div_le_iff₀' h3]
    linarith [h1 i f]

/-- **When a larger chance counts more**: for given shares of a goal and of the others, a larger
chance to reach the goal at once counts more, for all data, exactly if the goal has a feature that
none of the others has.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `ζ`, `ω`, `hζ`, `hω`: the exponent and the discount rate; the first is positive, the second is not
  negative
* `a`, `ha`: the shares of the goal, and that they are shares
* `b`, `hb`: the shares of the others, and that they are shares

The result is the equivalence. -/
theorem likelier_iff (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : F → ℝ} (ha : IsShares a) {b : ι → F → ℝ}
    (hb : ∀ i, IsShares (b i)) :
    LikelierAxiom ζ ω a b ↔ ∃ f, 0 < a f ∧ ∀ i, b i f = 0 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨x, hx, hc⟩ := covered ha hb hn
    have h1 := h ⟨1, 1, 0, 1⟩ (fun _ => ⟨1, 1, Measure.dirac 0, x⟩) 0 1
      ⟨one_pos, one_pos, ⟨by simp, by simp⟩, le_rfl⟩
      (fun _ => ⟨one_pos, one_pos, isTimeLaw_dirac le_rfl, hx⟩) le_rfl one_pos le_rfl
    simp only [count_beside, wayAdds_sure, wayAdds_now ζ ω le_rfl, wayAdds_now ζ ω zero_le_one,
      Real.zero_rpow hζ.ne', Real.one_rpow, mul_one, mul_zero, max_eq_right (top_nonneg b _ _),
      max_eq_right (hc _), lt_irrefl] at h1
  · rintro ⟨f, hf, h0⟩ k d p p' hk hd hp hpp hp'
    have g : ∀ {q : ℝ}, q ≤ 1 →
        TimeDatum.Good { k with law := ENNReal.ofReal q • Measure.dirac 0 } := fun hq =>
      ⟨hk.act_pos, hk.vol_pos, (isTimeLaw_dirac le_rfl).smul (ENNReal.ofReal_le_one.2 hq),
        hk.one_le⟩
    have h1 := (timeCountAxioms_timeCount hζ hω).likelier k p p' 0 hp hpp hp' hk fun e he =>
      absurd he (Multiset.notMem_zero e)
    rw [timeCount_cons, timeCount_cons] at h1
    rw [count_beside, count_beside]
    exact add_lt_add_right (beside_lt ha hf (top_none h0 _)
      (wayAdds_nonneg hω (g (hpp.le.trans hp'))) (lt_of_add_lt_add_right h1)) 1

/-- **When laws that count alike may be exchanged**: for given shares of a goal and of the others,
two laws of the time of arrival that count alike still count alike if a third law is added to both,
for all data, exactly if the goal has a feature that none of the others has.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `ζ`, `ω`, `hζ`, `hω`: the exponent and the discount rate; the first is positive, the second is not
  negative
* `a`, `ha`: the shares of the goal, and that they are shares
* `b`, `hb`: the shares of the others, and that they are shares

The result is the equivalence. -/
theorem exchange_iff (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : F → ℝ} (ha : IsShares a) {b : ι → F → ℝ}
    (hb : ∀ i, IsShares (b i)) :
    ExchangeAxiom ζ ω a b ↔ ∃ f, 0 < a f ∧ ∀ i, b i f = 0 := by
  constructor
  · intro h
    by_contra hn
    push Not at hn
    obtain ⟨x, hx, hc⟩ := covered ha hb hn
    have hne : (Finset.univ.filter fun f => 0 < a f).Nonempty := by
      by_contra h0
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h0
      have h1 : ∑ f, a f ≤ 0 := Finset.sum_nonpos fun f hf => not_lt.1 (h0 hf)
      rw [ha.sum_one] at h1
      exact absurd h1 (by norm_num)
    obtain ⟨g, hg, hmin⟩ := (Finset.univ.filter fun f => 0 < a f).exists_min_image
      (fun f => top b (fun _ => x) f / a f) hne
    have hg0 : 0 < a g := (Finset.mem_filter.1 hg).2
    have hT : ∀ f, 0 ≤ top b (fun _ => x) f := fun f => top_nonneg b _ f
    obtain ⟨T, hTe⟩ : ∃ T : F → ℝ, T = top b fun _ => x := ⟨_, rfl⟩
    rw [← hTe] at hc hmin hT
    obtain ⟨c, hce⟩ : ∃ c, c = T g / a g := ⟨_, rfl⟩
    have h1 : 1 ≤ c := by rw [hce, one_le_div hg0]; exact hc g
    have h2 : 1 < (2 : ℝ) ^ ζ := Real.one_lt_rpow one_lt_two hζ
    have h3 : ∀ f, a f * c ≤ T f := fun f => by
      rcases (ha.nonneg f).eq_or_lt with h4 | h4
      · rw [← h4, zero_mul]
        exact hT f
      · rw [← le_div_iff₀' h4, hce]
        exact hmin f (Finset.mem_filter.2 ⟨Finset.mem_univ f, h4⟩)
    have hs : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    have hh : IsTimeLaw (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) :=
      (isTimeLaw_dirac le_rfl).smul (ENNReal.ofReal_le_one.2 (by norm_num))
    have e1 : wayAdds ζ ω ⟨1, 1, 0, 2 ^ ζ * c⟩ = 0 := by
      show termReal ζ (1 * 1) (laplace ω 0) * (2 ^ ζ * c) = 0
      rw [laplace, integral_zero_measure, termReal, Real.zero_rpow hζ.ne', mul_zero, zero_mul]
    have e2 : wayAdds ζ ω ⟨1, 1, ENNReal.ofReal (1 / 2) • Measure.dirac 0, 2 ^ ζ * c⟩ = c := by
      rw [wayAdds_now ζ ω (by norm_num), ← mul_assoc,
        ← Real.mul_rpow (by norm_num) (by norm_num)]
      norm_num
    have h5 := h ⟨1, 1, 0, 2 ^ ζ * c⟩ (ENNReal.ofReal (1 / 2) • Measure.dirac 0)
      (ENNReal.ofReal (1 / 2) • Measure.dirac 0) (fun _ => ⟨1, 1, Measure.dirac 0, x⟩)
      ⟨one_pos, one_pos, ⟨by simp, by simp⟩, one_le_mul_of_one_le_of_one_le h2.le h1⟩ hh
      (by rwa [zero_add]) (by rw [← add_smul, hs, one_smul]; exact isTimeLaw_dirac le_rfl)
      (fun _ => ⟨one_pos, one_pos, isTimeLaw_dirac le_rfl, hx⟩)
    simp only [count_beside, zero_add, ← add_smul, hs, one_smul, e1, e2, wayAdds_sure, ← hTe,
      mul_zero, max_eq_right (hT _), max_eq_right (h3 _), forall_const, add_right_inj] at h5
    refine absurd h5 (ne_of_lt (Finset.sum_lt_sum (fun f _ => le_max_right _ _)
      ⟨g, Finset.mem_univ g, lt_max_of_lt_left ?_⟩))
    have h6 : a g * c = T g := by rw [hce, mul_div_cancel₀ _ hg0.ne']
    have h7 : 0 < T g := hg0.trans_le (hc g)
    calc T g < 2 ^ ζ * T g := (lt_mul_iff_one_lt_left h7).2 h2
      _ = a g * (2 ^ ζ * c) := by rw [← h6]; ring
  · rintro ⟨f, hf, h0⟩ k μ ν d hk hμ h1 h2 hd h3
    have g := wayAdds_nonneg (ζ := ζ) hω hk
    have g' := wayAdds_nonneg (ζ := ζ) hω (e := { k with law := μ })
      ⟨hk.act_pos, hk.vol_pos, hμ, hk.one_le⟩
    rw [count_beside, count_beside, add_right_inj] at h3
    have h4 : wayAdds ζ ω k = wayAdds ζ ω { k with law := μ } := by
      rcases lt_trichotomy (wayAdds ζ ω k) (wayAdds ζ ω { k with law := μ }) with h4 | h4 | h4
      · exact absurd h3 (beside_lt ha hf (top_none h0 _) g h4).ne
      · exact h4
      · exact absurd h3 (beside_lt ha hf (top_none h0 _) g' h4).ne'
    have h5 := (timeCountAxioms_timeCount hζ hω).exchange k μ ν 0 hk hμ h1 h2
      (fun e he => absurd he (Multiset.notMem_zero e)) (by
        rw [timeCount_cons, timeCount_cons]
        exact congrArg (· + timeCount ζ ω 0) h4)
    rw [timeCount_cons, timeCount_cons] at h5
    rw [count_beside, count_beside]
    have h6 : wayAdds ζ ω { k with law := k.law + ν } = wayAdds ζ ω { k with law := μ + ν } :=
      add_right_cancel h5
    rw [h6]

/-! ### A state that is split in two -/

/-- half a state adds its part of what the whole adds.

* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hω`: the discount rate is not negative
* `k`, `hk`: the data of the state without its volume, and that they are good
* `v`, `v'`, `hv`, `hv'`: the volumes of the two halves; they are positive

The result is the equation for the half with the volume `v`. -/
theorem half_adds (hω : 0 ≤ ω) {k : TimeDatum} (hk : k.Good) {v v' : ℝ} (hv : 0 < v)
    (hv' : 0 < v') :
    wayAdds ζ ω { k with vol := v, law := ENNReal.ofReal (v / (v + v')) • k.law }
      = v / (v + v') * wayAdds ζ ω { k with vol := v + v' } := by
  have hs := add_pos hv hv'
  have h1 : 0 ≤ v / (v + v') := div_nonneg hv.le hs.le
  have h2 := termReal_split ζ (mul_pos hk.act_pos hs).le (laplace_mem hω hk.wait).1 h1
  have h3 : k.act * (v + v') * (v / (v + v')) = k.act * v := by
    rw [mul_assoc, mul_div_cancel₀ _ hs.ne']
  show termReal ζ (k.act * v) (laplace ω (ENNReal.ofReal (v / (v + v')) • k.law)) * k.later
    = v / (v + v') * (termReal ζ (k.act * (v + v')) (laplace ω k.law) * k.later)
  rw [laplace_smul, ENNReal.toReal_ofReal h1, ← h3, mul_comm (v / (v + v')) (laplace ω k.law), h2]
  ring

/-- **When a state that is split in two counts the same**: beside any other goals and for all data,
exactly if the two halves share no feature and the shares of the whole are the mixture of theirs,
weighted by volume.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`, `hω`: the exponent and the discount rate; the second is not negative
* `a`, `ha`: the shares of the whole, and that they are shares
* `b`, `b'`, `hb`, `hb'`: the shares of the two halves, and that they are shares
* `v`, `v'`, `hv`, `hv'`: the volumes of the two halves; they are positive

The result is the equivalence. -/
theorem split_iff (hω : 0 ≤ ω) {a b b' : F → ℝ} (ha : IsShares a) (hb : IsShares b)
    (hb' : IsShares b') {v v' : ℝ} (hv : 0 < v) (hv' : 0 < v') :
    SplitAxiom ζ ω a b b' v v' ↔ (∀ f, b f = 0 ∨ b' f = 0) ∧
      ∀ f, a f = v / (v + v') * b f + v' / (v + v') * b' f := by
  classical
  unfold SplitAxiom
  have hs := add_pos hv hv'
  have w0 : 0 < v / (v + v') := div_pos hv hs
  have w0' : 0 < v' / (v + v') := div_pos hv' hs
  have w1 : v / (v + v') + v' / (v + v') = 1 := by rw [← add_div, div_self hs.ne']
  have half' : ∀ {k : TimeDatum}, k.Good →
      wayAdds ζ ω { k with vol := v', law := ENNReal.ofReal (v' / (v + v')) • k.law }
        = v' / (v + v') * wayAdds ζ ω { k with vol := v + v' } := fun hk => by
    have h := half_adds (ζ := ζ) hω hk hv' hv
    rwa [add_comm v' v] at h
  generalize hw : v / (v + v') = w at *
  generalize hw' : v' / (v + v') = w' at *
  have m0 : ∀ f, 0 ≤ max (b f * w) (b' f * w') := fun f =>
    le_max_of_le_left (mul_nonneg (hb.nonneg f) w0.le)
  constructor
  · intro h
    obtain ⟨c, hc⟩ : ∃ c, c = wayAdds ζ ω { stayGoal with vol := v + v' } := ⟨_, rfl⟩
    have hc0 : 0 < c := by
      rw [hc]
      show 0 < termReal ζ (1 * (v + v')) (laplace ω (Measure.dirac 0)) * 1
      rw [laplace_dirac, expFactor_zero, termReal, Real.one_rpow, mul_one, mul_one, one_mul]
      exact Real.rpow_pos_of_pos hs _
    have hg := (stayGoal_facts ζ ω).1
    have e : ∀ n : Multiset (LikeWay F), AllFit n →
        ∑ f, max (a f * c) (topShare ζ ω f n)
          = ∑ f, max (max (b f * w) (b' f * w') * c) (topShare ζ ω f n) := fun n hn => by
      have h1 := h stayGoal n hg hn
      rw [likeCount_cons, likeCount_cons, add_right_inj] at h1
      simp only [topShare_cons] at h1
      have h2 := half_adds (ζ := ζ) hω hg hv hv'
      rw [hw] at h2
      rw [h2, half' hg, ← hc] at h1
      refine h1.trans (Finset.sum_congr rfl fun f _ => ?_)
      rw [← max_assoc, ← mul_assoc, ← mul_assoc, max_mul_of_nonneg _ _ hc0.le]
    have h0 : ∑ f, max (b f * w) (b' f * w') = 1 := by
      have h1 := e 0 fun x hx => absurd hx (Multiset.notMem_zero x)
      simp only [topShare_zero, max_eq_left (mul_nonneg (ha.nonneg _) hc0.le),
        max_eq_left (mul_nonneg (m0 _) hc0.le), ← Finset.sum_mul, ha.sum_one] at h1
      exact (mul_right_cancel₀ hc0.ne' h1).symm
    have h1 : ∀ f, a f = max (b f * w) (b' f * w') := fun f => by
      have hx : (1 : ℝ) ≤ 1 + c := le_add_of_nonneg_right hc0.le
      have hs1 : IsShares (Pi.single f (1 : ℝ)) := ⟨fun g => by
        rcases eq_or_ne g f with rfl | hgf
        · rw [Pi.single_eq_same]; exact zero_le_one
        · rw [Pi.single_eq_of_ne hgf], Finset.sum_pi_single' f 1 Finset.univ |>.trans (by simp)⟩
      have h2 := e ((Pi.single f 1, ⟨1, 1, Measure.dirac 0, 1 + c⟩) ::ₘ 0) fun x hx' => by
        rcases Multiset.mem_cons.1 hx' with rfl | h3
        · exact ⟨hs1, one_pos, one_pos, isTimeLaw_dirac le_rfl, hx⟩
        · exact absurd h3 (Multiset.notMem_zero x)
      have h3 : ∀ {r : F → ℝ}, (∀ g, 0 ≤ r g) → r f ≤ 1 →
          ∑ g, max (r g * c) (topShare ζ ω g
            ((Pi.single f 1, ⟨1, 1, Measure.dirac 0, 1 + c⟩) ::ₘ 0))
              = (∑ g, r g) * c + (1 + c - r f * c) := fun {r} hr hr1 => by
        have h4 : ∀ g, max (r g * c) (topShare ζ ω g
            ((Pi.single f 1, ⟨1, 1, Measure.dirac 0, 1 + c⟩) ::ₘ 0))
              = r g * c + (Pi.single f (1 + c - r f * c) : F → ℝ) g := fun g => by
          rw [topShare_cons, topShare_zero, wayAdds_sure]
          show max (r g * c) (max ((Pi.single f 1 : F → ℝ) g * (1 + c)) 0) = _
          rcases eq_or_ne g f with rfl | hgf
          · have h5 : r g * c ≤ 1 + c :=
              (mul_le_mul_of_nonneg_right hr1 hc0.le).trans (by linarith)
            rw [Pi.single_eq_same, Pi.single_eq_same, one_mul,
              max_eq_left (zero_le_one.trans hx), max_eq_right h5]
            ring
          · rw [Pi.single_eq_of_ne hgf, Pi.single_eq_of_ne hgf, zero_mul, max_self, add_zero,
              max_eq_left (mul_nonneg (hr g) hc0.le)]
        rw [Finset.sum_congr rfl fun g _ => h4 g, Finset.sum_add_distrib, Finset.sum_mul,
          Finset.sum_pi_single', ite_eq_left (Finset.mem_univ f)]
      have le1 : ∀ {r : F → ℝ}, (∀ g, 0 ≤ r g) → ∑ g, r g = 1 → r f ≤ 1 := fun hr hr1 =>
        (Finset.single_le_sum (fun g _ => hr g) (Finset.mem_univ f)).trans hr1.le
      rw [h3 ha.nonneg (le1 ha.nonneg ha.sum_one), h3 m0 (le1 m0 h0), ha.sum_one, h0] at h2
      exact mul_right_cancel₀ hc0.ne' (by linarith)
    have h2 : ∑ f, max (b f * w) (b' f * w') = ∑ f, (b f * w + b' f * w') := by
      rw [h0, Finset.sum_add_distrib, sum_shares hb, sum_shares hb', w1]
    have h3 : ∀ f, max (b f * w) (b' f * w') = b f * w + b' f * w' := fun f =>
      (Finset.sum_eq_sum_iff_of_le fun g _ => max_le_add_of_nonneg
        (mul_nonneg (hb.nonneg g) w0.le) (mul_nonneg (hb'.nonneg g) w0'.le)).1 h2 f
          (Finset.mem_univ f)
    refine ⟨fun f => ?_, fun f => by rw [h1 f, h3 f]; ring⟩
    have h4 := h3 f
    rcases le_total (b f * w) (b' f * w') with h5 | h5
    · rw [max_eq_right h5, right_eq_add] at h4
      exact Or.inl ((mul_eq_zero.1 h4).resolve_right w0.ne')
    · rw [max_eq_left h5, left_eq_add] at h4
      exact Or.inr ((mul_eq_zero.1 h4).resolve_right w0'.ne')
  · rintro ⟨h1, h2⟩ k n hk hn
    have hg : ({ k with vol := v + v' } : TimeDatum).Good :=
      ⟨hk.act_pos, hs, hk.wait, hk.one_le⟩
    have hc := wayAdds_nonneg (ζ := ζ) hω hg
    have h3 := half_adds (ζ := ζ) hω hk hv hv'
    rw [hw] at h3
    rw [likeCount_cons, likeCount_cons, add_right_inj]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [topShare_cons, h3, half' hk, ← max_assoc]
    dsimp only
    rw [h2 f]
    congr 1
    rcases h1 f with h4 | h4
    · rw [h4, mul_zero, zero_add, zero_mul, max_eq_right
        (mul_nonneg (hb'.nonneg f) (mul_nonneg w0'.le hc))]
      ring
    · rw [h4, mul_zero, add_zero, zero_mul, max_eq_left
        (mul_nonneg (hb.nonneg f) (mul_nonneg w0.le hc))]
      ring

/-! ### A goal is a path -/

/-- what a goal adds is proportional to the count after it.

* `ζ`, `ω`: the exponent and the discount rate
* `k`: the data of the goal
* `x`: the count after it

The result is the equation. -/
theorem wayAdds_later (ζ ω : ℝ) (k : TimeDatum) (x : ℝ) :
    wayAdds ζ ω { k with later := x } = x * wayAdds ζ ω { k with later := 1 } := by
  show termReal ζ (k.act * k.vol) (laplace ω k.law) * x
    = x * (termReal ζ (k.act * k.vol) (laplace ω k.law) * 1)
  ring

/-- what a path of two steps adds is the product of what the steps add, the first with nothing after
it.

* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `k`, `e`: the data of the two steps (implicit)
* `hk`, `he`: they are good

The result is the equation. -/
theorem wayAdds_path {k e : TimeDatum} (hk : k.Good) (he : e.Good) :
    wayAdds ζ ω (k.after e) = wayAdds ζ ω { k with later := 1 } * wayAdds ζ ω e := by
  have := hk.wait.finite
  have := he.wait.finite
  show termReal ζ (k.act * e.act * (k.vol * e.vol)) (laplace ω (k.law ∗ e.law)) * e.later
    = termReal ζ (k.act * k.vol) (laplace ω k.law) * 1 *
      (termReal ζ (e.act * e.vol) (laplace ω e.law) * e.later)
  have h0 : ∀ m : Measure ℝ, 0 ≤ laplace ω m := fun m =>
    integral_nonneg fun t => (Real.exp_pos _).le
  rw [laplace_conv, show k.act * e.act * (k.vol * e.vol) = k.act * k.vol * (e.act * e.vol) by ring,
    (termReal_termMul ζ).2 _ _ _ _ (mul_pos hk.act_pos hk.vol_pos).le
      (mul_pos he.act_pos he.vol_pos).le (h0 _) (h0 _)]
  ring

/-- the axiom in numbers: only what the goals add matters.

* `F`, `[Fintype F]`: the features of the goals and paths that are listed together, finitely many
  (implicit)
* `G`, `[Fintype G]`: the features of the goals after the first goal, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `κ`, `[Fintype κ]`: the names of the goals after the first goal, finitely many (implicit)
* `ζ`, `ω`, `hζ`, `hω`: the exponent and the discount rate; the first is positive, the second is not
  negative
* `a`, `b`, `p`, `g`: the shares of the first goal, of the goals after it, of the paths and of the
  others (implicit)

The result is an equivalence: the axiom holds exactly if an equation holds for all numbers `c` in
which the first goal can add, `u` for the goals after it and `t` for the others. -/
theorem path_numbers (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : F → ℝ} {b : κ → G → ℝ} {p : κ → F → ℝ}
    {g : ι → F → ℝ} :
    PathAxiom ζ ω a b p g ↔ ∀ (k : TimeDatum) (u : κ → ℝ) (t : ι → ℝ), k.Good → (∀ z, 0 ≤ u z) →
      (∀ i, 0 ≤ t i) →
        ∑ f, max (a f * ((1 + ∑ h, top b u h) * wayAdds ζ ω { k with later := 1 })) (top g t f) =
          ∑ f, max (a f * wayAdds ζ ω { k with later := 1 })
            (max (wayAdds ζ ω { k with later := 1 } * top p u f) (top g t f)) := by
  have hg : ∀ k : TimeDatum, k.Good → 0 ≤ wayAdds ζ ω { k with later := 1 } := fun k hk =>
    wayAdds_nonneg hω (e := { k with later := 1 }) ⟨hk.act_pos, hk.vol_pos, hk.wait, le_rfl⟩
  have key : ∀ (k : TimeDatum) (e : κ → TimeDatum) (d : ι → TimeDatum), k.Good →
      (∀ z, (e z).Good) → ((likeCount ζ ω
        ((a, { k with later := likeCount ζ ω (others b e) }) ::ₘ others g d) =
        likeCount ζ ω ((a, { k with later := likeCount ζ ω (0 : Multiset (LikeWay F)) }) ::ₘ
          (others p (fun z => k.after (e z)) + others g d))) ↔
        ∑ f, max (a f * ((1 + ∑ h, top b (fun z => wayAdds ζ ω (e z)) h) *
          wayAdds ζ ω { k with later := 1 })) (top g (fun i => wayAdds ζ ω (d i)) f) =
          ∑ f, max (a f * wayAdds ζ ω { k with later := 1 })
            (max (wayAdds ζ ω { k with later := 1 } * top p (fun z => wayAdds ζ ω (e z)) f)
              (top g (fun i => wayAdds ζ ω (d i)) f))) := fun k e d hk he => by
    have h1 : ∀ f, top p (fun z => wayAdds ζ ω (k.after (e z))) f
        = wayAdds ζ ω { k with later := 1 } * top p (fun z => wayAdds ζ ω (e z)) f := fun f => by
      rw [← top_scale p _ f (hg k hk)]
      simp only [wayAdds_path hk (he _)]
    rw [likeCount_zero, count_beside, likeCount_cons, add_right_inj, wayAdds_later, count_others]
    simp only [topShare_add, topShare_others, h1]
  constructor
  · intro h k u t hk hu ht
    choose e he heu using fun z => exists_datum hζ ω (hu z)
    choose d hd hdt using fun i => exists_datum hζ ω (ht i)
    have h1 := (key k e d hk he).1 (h k e d hk he hd)
    simpa only [heu, hdt] using h1
  · intro h k e d hk he hd
    exact (key k e d hk he).2 (h k _ _ hk (fun z => wayAdds_nonneg hω (he z))
      fun i => wayAdds_nonneg hω (hd i))

omit [Fintype F] in
/-- what the best goal adds if only one goal adds something.

* `F`: the features (implicit)
* `ι`, `[Fintype ι]`, `[DecidableEq ι]`: the names of the goals, finitely many (implicit)
* `g`, `hg`: the shares of the goals; they are not negative
* `i`, `s`, `hs`: the goal and what it adds; that is not negative
* `f`: the feature

The result is the equation. -/
theorem top_single [DecidableEq ι] {g : ι → F → ℝ} (hg : ∀ i f, 0 ≤ g i f) (i : ι) {s : ℝ}
    (hs : 0 ≤ s) (f : F) : top g (Pi.single i s) f = g i f * s := by
  refine le_antisymm (top_le.2 ⟨mul_nonneg (hg i f) hs, fun j => ?_⟩) ?_
  · rcases eq_or_ne j i with rfl | h
    · rw [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne h, mul_zero]
      exact mul_nonneg (hg i f) hs
  · have h := le_top g (Pi.single i s) f i
    rwa [Pi.single_eq_same] at h

/-- a goal beside a goal and its paths: it shares no feature that a path has alone.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `a`, `ha`: the shares of the first goal, and that they are shares
* `P`, `hP0`: what the paths add through each feature; it is not negative
* `B`, `hB`: what they add in all
* `h`: the paths share no feature with the first goal
* `g`, `hg`: the shares of the other goal; they are not negative
* `E`: whatever the other goal adds, both lists count the same
* `f`: a feature

The result is that the other goal has no share in this feature if the first goal has none in it, but
a path has one. -/
theorem path_others_first {a : F → ℝ} (ha : IsShares a) {P : F → ℝ} (hP0 : ∀ f, 0 ≤ P f) {B : ℝ}
    (hB : ∑ f, P f = B) (h : ∀ f, a f = 0 ∨ P f = 0) {g : F → ℝ} (hg : ∀ f, 0 ≤ g f)
    (E : ∀ s : ℝ, 0 ≤ s → ∑ f, max (a f * (1 + B)) (g f * s)
      = ∑ f, max (a f) (max (P f) (g f * s))) : ∀ f, a f = 0 → P f ≠ 0 → g f = 0 := by
  classical
  have hBn : 0 ≤ B := hB ▸ Finset.sum_nonneg fun f _ => hP0 f
  have q0 : ∀ f, 0 ≤ g f / (a f + P f) := fun f =>
    div_nonneg (hg f) (add_nonneg (ha.nonneg f) (hP0 f))
  obtain ⟨R, hR⟩ : ∃ R, R = 1 + ∑ f, g f / (a f + P f) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hR ▸ le_add_of_nonneg_right (Finset.sum_nonneg fun f _ => q0 f)
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have small : ∀ f, a f + P f ≠ 0 → g f * R⁻¹ ≤ a f + P f := fun f hf => by
    have h1 : 0 < a f + P f := (add_nonneg (ha.nonneg f) (hP0 f)).lt_of_ne' hf
    have h2 : g f / (a f + P f) ≤ R := by
      rw [hR]
      linarith [Finset.single_le_sum (fun f _ => q0 f) (Finset.mem_univ f)]
    rw [div_le_iff₀ h1] at h2
    rw [← div_eq_mul_inv, div_le_iff₀ hR0]
    linarith
  have e1 : ∀ f, max (a f) (max (P f) (g f * R⁻¹))
      = a f + P f + if a f + P f = 0 then g f * R⁻¹ else 0 := fun f => by
    have x := mul_nonneg (hg f) (inv_nonneg.2 hR0.le)
    have y := small f
    by_cases h1 : a f + P f = 0
    · have h2 : a f = 0 := by linarith [ha.nonneg f, hP0 f]
      have h3 : P f = 0 := by linarith
      rw [ite_eq_left h1, h1, h2, h3, max_eq_right x, max_eq_right x, zero_add]
    · rw [ite_eq_right h1, add_zero, ← max_assoc]
      have h2 : max (a f) (P f) = a f + P f := by
        rcases h f with h3 | h3
        · rw [h3, zero_add, max_eq_right (hP0 f)]
        · rw [h3, add_zero, max_eq_left (ha.nonneg f)]
      rw [h2, max_eq_left (y h1)]
  have e2 : ∀ f, a f * (1 + B) + (if a f = 0 then g f * R⁻¹ else 0)
      ≤ max (a f * (1 + B)) (g f * R⁻¹) := fun f => by
    by_cases h1 : a f = 0
    · rw [ite_eq_left h1, h1, zero_mul, zero_add]
      exact le_max_right _ _
    · rw [ite_eq_right h1, add_zero]
      exact le_max_left _ _
  have h1 := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) => e2 f
  rw [E _ (inv_nonneg.2 hR0.le), Finset.sum_congr rfl fun f _ => e1 f, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, sum_shares ha, ha.sum_one, hB,
    add_le_add_iff_left] at h1
  have e3 : ∀ f ∈ Finset.univ, (if a f + P f = 0 then g f * R⁻¹ else 0)
      ≤ if a f = 0 then g f * R⁻¹ else 0 := fun f _ => by
    have x := mul_nonneg (hg f) (inv_nonneg.2 hR0.le)
    by_cases h2 : a f + P f = 0
    · rw [ite_eq_left h2, ite_eq_left (by linarith [ha.nonneg f, hP0 f])]
    · rw [ite_eq_right h2]
      split_ifs
      · exact x
      · exact le_rfl
  intro f h2 h3
  have h4 := (Finset.sum_eq_sum_iff_of_le e3).1 ((Finset.sum_le_sum e3).antisymm h1) f
    (Finset.mem_univ f)
  rw [ite_eq_left h2, h2, zero_add, ite_eq_right h3] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_right (inv_pos.2 hR0).ne'

/-- a goal beside a goal and its paths: it shares no feature with the first goal.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `a`, `ha`: the shares of the first goal, and that they are shares
* `P`: what the paths add through each feature (implicit)
* `B`, `hB`, `hB1`: what they add in all; at least 1
* `h`: the paths share no feature with the first goal
* `g`, `hg`: the shares of the other goal; they are not negative
* `C`: the other goal has no share in a feature that a path has alone
* `E`: whatever the other goal adds, both lists count the same
* `f`: a feature

The result is that the other goal has no share in this feature if the first goal has one in it. -/
theorem path_others_second {a : F → ℝ} (ha : IsShares a) {P : F → ℝ} {B : ℝ}
    (hB : ∑ f, P f = B) (h : ∀ f, a f = 0 ∨ P f = 0) (hB1 : 1 ≤ B) {g : F → ℝ} (hg : ∀ f, 0 ≤ g f)
    (C : ∀ f, a f = 0 → P f ≠ 0 → g f = 0)
    (E : ∀ s : ℝ, 0 ≤ s → ∑ f, max (a f * (1 + B)) (g f * s)
      = ∑ f, max (a f) (max (P f) (g f * s))) : ∀ f, a f ≠ 0 → g f = 0 := by
  intro f hf
  by_contra hgf
  have ha0 : 0 < a f := (ha.nonneg f).lt_of_ne' hf
  have hg0 : 0 < g f := (hg f).lt_of_ne' hgf
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  obtain ⟨s, hs⟩ : ∃ s, s = (a f + 1) / g f := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ div_nonneg (add_nonneg ha0.le zero_le_one) hg0.le
  have hgs : g f * s = a f + 1 := by rw [hs, mul_div_cancel₀ _ hg0.ne']
  have e1 : ∀ x ∈ Finset.univ, max (a x * (1 + B)) (g x * s)
      ≤ max (a x) (max (P x) (g x * s)) + (a x * B - P x) := fun x _ => by
    have y := mul_nonneg (hg x) hs0
    by_cases h1 : a x = 0
    · by_cases h2 : P x = 0
      · rw [h1, h2, zero_mul, zero_mul, sub_zero, add_zero, max_eq_right y, max_eq_right y]
      · rw [h1, C x h1 h2, zero_mul, zero_mul, zero_mul, max_self, zero_sub, ← sub_eq_add_neg]
        exact sub_nonneg.2 ((le_max_left _ _).trans (le_max_right _ _))
    · rw [(h x).resolve_left h1, sub_zero, max_eq_right y, mul_add, mul_one]
      have z := mul_nonneg (ha.nonneg x) hB0.le
      exact max_le (add_le_add_left (le_max_left _ _) _)
        ((le_max_right _ _).trans (le_add_of_nonneg_right z))
  have e2 : ∑ x, max (a x * (1 + B)) (g x * s)
      = ∑ x, (max (a x) (max (P x) (g x * s)) + (a x * B - P x)) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_shares ha, hB, sub_self, add_zero,
      E s hs0]
  have e3 := (Finset.sum_eq_sum_iff_of_le e1).1 e2 f (Finset.mem_univ f)
  have z := mul_pos ha0 hB0
  rw [(h f).resolve_left hf, hgs, sub_zero, max_eq_right (by linarith : 0 ≤ a f + 1),
    max_eq_right (by linarith : a f ≤ a f + 1), mul_add, mul_one] at e3
  rcases max_cases (a f + a f * B) (a f + 1) with ⟨h1, -⟩ | ⟨h1, -⟩
  · rw [h1] at e3
    linarith
  · rw [h1] at e3
    linarith

/-- **When a goal is a path**: for given shares the goals after a goal may be listed as paths beside
it, for all data, exactly if three conditions hold. The paths share no feature with the first goal.
Another goal shares no feature with the first goal or with a path through it. And the paths are as
alike as the goals after the first goal are among each other: whatever these goals add, both lists
add up to the same.

* `F`, `[Fintype F]`: the features of the goals and paths that are listed together, finitely many
  (implicit)
* `G`, `[Fintype G]`: the features of the goals after the first goal, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `κ`, `[Fintype κ]`, `[Nonempty κ]`: the names of the goals after the first goal, finitely many and
  at least one (implicit)
* `ζ`, `ω`, `hζ`, `hω`: the exponent and the discount rate; the first is positive, the second is not
  negative
* `a`, `ha`: the shares of the first goal, and that they are shares
* `b`, `hb`: the shares of the goals after it, and that they are shares
* `p`, `hp`: the shares of the paths, and that they are shares
* `g`, `hg`: the shares of the other goals, and that they are shares

The result is the equivalence; in its last part `u` says what each goal after the first one adds. -/
theorem path_iff [Nonempty κ] (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : F → ℝ} (ha : IsShares a)
    {b : κ → G → ℝ} (hb : ∀ z, IsShares (b z)) {p : κ → F → ℝ} (hp : ∀ z, IsShares (p z))
    {g : ι → F → ℝ} (hg : ∀ i, IsShares (g i)) :
    PathAxiom ζ ω a b p g ↔ (∀ z f, a f = 0 ∨ p z f = 0) ∧
      (∀ i f, g i f = 0 ∨ a f = 0 ∧ ∀ z, p z f = 0) ∧
        ∀ u : κ → ℝ, (∀ z, 0 ≤ u z) → ∑ f, top p u f = ∑ h, top b u h := by
  classical
  rw [path_numbers hζ hω]
  constructor
  · intro h
    obtain ⟨hs, hs1⟩ := stayGoal_facts ζ ω
    have H : ∀ (u : κ → ℝ) (t : ι → ℝ), (∀ z, 0 ≤ u z) → (∀ i, 0 ≤ t i) →
        ∑ f, max (a f * (1 + ∑ h, top b u h)) (top g t f)
          = ∑ f, max (a f) (max (top p u f) (top g t f)) := fun u t hu ht => by
      have h1 := h stayGoal u t hs hu ht
      have h2 : wayAdds ζ ω { stayGoal with later := 1 } = 1 := hs1
      simpa only [h2, mul_one, one_mul] using h1
    have hB : ∀ u : κ → ℝ, 0 ≤ ∑ h, top b u h := fun u =>
      Finset.sum_nonneg fun h _ => top_nonneg b u h
    have hz : ∀ f, top g (fun _ => 0) f = 0 := fun f =>
      (top_le.2 ⟨le_rfl, fun i => by rw [mul_zero]⟩).antisymm (top_nonneg _ _ _)
    have H0 : ∀ u : κ → ℝ, (∀ z, 0 ≤ u z) →
        1 + ∑ h, top b u h = ∑ f, max (a f) (top p u f) := fun u hu => by
      have h1 := H u (fun _ => 0) hu fun _ => le_rfl
      simp only [hz, max_eq_left (top_nonneg p u _),
        max_eq_left (mul_nonneg (ha.nonneg _) (add_nonneg zero_le_one (hB u)))] at h1
      rwa [sum_shares ha] at h1
    have hA : ∀ u : κ → ℝ, (∀ z, 0 ≤ u z) → ∑ f, top p u f = ∑ h, top b u h := fun u hu => by
      refine le_antisymm (not_lt.1 fun h1 => ?_) ?_
      · have h2 : 0 < ∑ f, top p u f - ∑ h, top b u h := sub_pos.2 h1
        have h3 : 0 ≤ 2 / (∑ f, top p u f - ∑ h, top b u h) := div_nonneg zero_le_two h2.le
        have h4 := H0 (fun z => 2 / (∑ f, top p u f - ∑ h, top b u h) * u z)
          fun z => mul_nonneg h3 (hu z)
        simp only [top_scale _ _ _ h3, ← Finset.mul_sum] at h4
        have h5 : 2 / (∑ f, top p u f - ∑ h, top b u h) * ∑ f, top p u f ≤
            1 + 2 / (∑ f, top p u f - ∑ h, top b u h) * ∑ h, top b u h := by
          rw [h4, Finset.mul_sum]
          exact Finset.sum_le_sum fun f _ => le_max_right _ _
        have h6 : 2 / (∑ f, top p u f - ∑ h, top b u h) *
          (∑ f, top p u f - ∑ h, top b u h) = 2 := div_mul_cancel₀ _ h2.ne'
        rw [mul_sub] at h6
        linarith
      · have h1 := H0 u hu
        have h2 : ∑ f, max (a f) (top p u f) ≤ ∑ f, (a f + top p u f) :=
          Finset.sum_le_sum fun f _ => max_le_add_of_nonneg (ha.nonneg f) (top_nonneg p u f)
        rw [Finset.sum_add_distrib, ha.sum_one] at h2
        linarith
    have h1 : ∀ _ : κ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
    have hP : ∀ f, a f = 0 ∨ top p (fun _ => 1) f = 0 := fun f => by
      have h2 : ∑ f, max (a f) (top p (fun _ => 1) f) = ∑ f, (a f + top p (fun _ => 1) f) := by
        rw [← H0 _ h1, ← hA _ h1, Finset.sum_add_distrib, ha.sum_one]
      have h3 := (Finset.sum_eq_sum_iff_of_le fun f _ => max_le_add_of_nonneg (ha.nonneg f)
        (top_nonneg p (fun _ => 1) f)).1 h2 f (Finset.mem_univ f)
      rcases le_total (a f) (top p (fun _ => 1) f) with h4 | h4
      · rw [max_eq_right h4, right_eq_add] at h3
        exact Or.inl h3
      · rw [max_eq_left h4, left_eq_add] at h3
        exact Or.inr h3
    have hP0 : ∀ f, top p (fun _ => 1) f = 0 → ∀ z, p z f = 0 := fun f h2 z => by
      have h3 := le_top p (fun _ => 1) f z
      rw [h2, mul_one] at h3
      exact h3.antisymm ((hp z).nonneg f)
    refine ⟨fun z f => (hP f).imp_right fun h2 => hP0 f h2 z, fun i f => ?_, hA⟩
    -- the others
    obtain ⟨P, hPe⟩ : ∃ P : F → ℝ, P = top p fun _ => 1 := ⟨_, rfl⟩
    obtain ⟨B, hBe⟩ : ∃ B, B = ∑ h, top b (fun _ => 1) h := ⟨_, rfl⟩
    have hPn : ∀ f, 0 ≤ P f := fun f => hPe ▸ top_nonneg p _ f
    have hPB : ∑ f, P f = B := by rw [hPe, hBe]; exact hA _ h1
    have hB1 : 1 ≤ B := by
      obtain ⟨z⟩ := ‹Nonempty κ›
      rw [hBe]
      refine (hb z).sum_one.symm.le.trans (Finset.sum_le_sum fun h _ => ?_)
      have h2 := le_top b (fun _ => 1) h z
      rwa [mul_one] at h2
    have E : ∀ s : ℝ, 0 ≤ s → ∑ f, max (a f * (1 + B)) (g i f * s)
        = ∑ f, max (a f) (max (P f) (g i f * s)) := fun s hs' => by
      have h2 := H (fun _ => 1) (Pi.single i s) h1 fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hj]
      simpa only [top_single (fun i f => (hg i).nonneg f) i hs', ← hPe, ← hBe] using h2
    rw [← hPe] at hP hP0
    have gn := (hg i).nonneg
    have C1 : ∀ f, a f = 0 → P f ≠ 0 → g i f = 0 := path_others_first ha hPn hPB hP gn E
    have C2 : ∀ f, a f ≠ 0 → g i f = 0 := path_others_second ha hPB hP hB1 gn C1 E
    by_cases h2 : a f = 0
    · by_cases h3 : P f = 0
      · exact Or.inr ⟨h2, hP0 f h3⟩
      · exact Or.inl (C1 f h2 h3)
    · exact Or.inl (C2 f h2)
  · rintro ⟨h1, h2, h3⟩ k u t hk hu ht
    obtain ⟨c, hc⟩ : ∃ c, c = wayAdds ζ ω { k with later := 1 } := ⟨_, rfl⟩
    have hc0 : 0 ≤ c := hc ▸ wayAdds_nonneg hω (e := { k with later := 1 })
      ⟨hk.act_pos, hk.vol_pos, hk.wait, le_rfl⟩
    rw [← hc, ← h3 u hu]
    have hS : 0 ≤ ∑ h, top p u h := Finset.sum_nonneg fun h _ => top_nonneg p u h
    have e : ∀ f, max (a f * ((1 + ∑ h, top p u h) * c)) (top g t f)
          = a f * ((1 + ∑ h, top p u h) * c) + top g t f ∧
        max (a f * c) (max (c * top p u f) (top g t f))
          = a f * c + c * top p u f + top g t f := fun f => by
      have x1 : 0 ≤ a f * ((1 + ∑ h, top p u h) * c) :=
        mul_nonneg (ha.nonneg f) (mul_nonneg (add_nonneg zero_le_one hS) hc0)
      have x2 := mul_nonneg (ha.nonneg f) hc0
      have x3 := mul_nonneg hc0 (top_nonneg p u f)
      by_cases h4 : ∀ i, g i f = 0
      · rw [top_none h4, max_eq_left x1, max_eq_left x3, add_zero, add_zero]
        refine ⟨rfl, ?_⟩
        by_cases h5 : a f = 0
        · rw [h5, zero_mul, zero_add, max_eq_right x3]
        · rw [top_none (fun z => (h1 z f).resolve_left h5), mul_zero, add_zero, max_eq_left x2]
      · push Not at h4
        obtain ⟨i, hi⟩ := h4
        obtain ⟨h5, h6⟩ := (h2 i f).resolve_left hi
        rw [h5, top_none h6, mul_zero, zero_mul, zero_mul, zero_add, zero_add, zero_add,
          max_eq_right (top_nonneg g t f), max_eq_right (top_nonneg g t f)]
        exact ⟨rfl, rfl⟩
    rw [Finset.sum_congr rfl fun f _ => (e f).1, Finset.sum_congr rfl fun f _ => (e f).2,
      Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_shares ha,
      sum_shares ha, ← Finset.mul_sum]
    ring

/-- the shares of a goal, in the features of the goals and of the paths of two steps.

* `F`, `G`: the features of the first and of the second step (implicit)
* `a`: the shares of the goal

The result are the shares: a goal shares no feature with a path. -/
def atOnce {F G : Type} (a : F → ℝ) : F ⊕ F × G → ℝ := Sum.elim a 0

/-- **the shares of a path of two steps that is as alike to others as its steps are**: the products
of the shares of its steps.

* `F`, `G`: the features of the first and of the second step (implicit)
* `a`, `b`: the shares of the first and of the second step

The result are the shares in pairs of features. -/
def inSteps {F G : Type} (a : F → ℝ) (b : G → ℝ) : F ⊕ F × G → ℝ :=
  Sum.elim 0 fun x => a x.1 * b x.2

/-- the products are shares.

* `F`, `G`, `[Fintype F]`, `[Fintype G]`: the features of the two steps, finitely many (implicit)
* `a`, `b`, `ha`, `hb`: the shares of the two steps, and that they are shares

The result is a proposition. -/
theorem inSteps_shares {a : F → ℝ} (ha : IsShares a) {b : G → ℝ} (hb : IsShares b) :
    IsShares (inSteps a b) := by
  refine ⟨fun f => ?_, ?_⟩
  · rcases f with f | f
    · exact le_rfl
    · exact mul_nonneg (ha.nonneg _) (hb.nonneg _)
  · rw [Fintype.sum_sum_type]
    simp only [inSteps, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Finset.sum_const_zero, zero_add,
      Fintype.sum_prod_type, ← Finset.mul_sum, hb.sum_one, mul_one, ha.sum_one]

/-- the shares of a goal are shares in the features of goals and paths, too.

* `F`, `G`, `[Fintype F]`, `[Fintype G]`: the features of the two steps, finitely many (implicit)
* `a`, `ha`: the shares of the goal, and that they are shares

The result is a proposition. -/
theorem atOnce_shares {a : F → ℝ} (ha : IsShares a) : IsShares (atOnce a : F ⊕ F × G → ℝ) := by
  refine ⟨fun f => ?_, ?_⟩
  · rcases f with f | f
    · exact ha.nonneg f
    · exact le_rfl
  · rw [Fintype.sum_sum_type]
    simp only [atOnce, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Finset.sum_const_zero, add_zero,
      ha.sum_one]

/-- **If paths are as alike as their steps**, a goal is a path exactly if the first goal shares no
feature with the others.

* `F`, `G`, `[Fintype F]`, `[Fintype G]`: the features of the first and of the second step, finitely
  many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `κ`, `[Fintype κ]`, `[Nonempty κ]`: the names of the goals after the first goal, finitely many and
  at least one (implicit)
* `ζ`, `ω`, `hζ`, `hω`: the exponent and the discount rate; the first is positive, the second is not
  negative
* `a`, `ha`: the shares of the first goal, and that they are shares
* `b`, `hb`: the shares of the goals after it, and that they are shares
* `g`, `hg`: the shares of the other goals, and that they are shares

The result is the equivalence. -/
theorem path_steps [Nonempty κ] (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : F → ℝ} (ha : IsShares a)
    {b : κ → G → ℝ} (hb : ∀ z, IsShares (b z)) {g : ι → F → ℝ} (hg : ∀ i, IsShares (g i)) :
    PathAxiom ζ ω (atOnce a) b (fun z => inSteps a (b z)) (fun i => atOnce (g i)) ↔
      ∀ i f, a f = 0 ∨ g i f = 0 := by
  rw [path_iff hζ hω (atOnce_shares ha) hb (fun z => inSteps_shares ha (hb z))
    fun i => atOnce_shares (hg i)]
  constructor
  · rintro ⟨-, h, -⟩ i f
    exact (h i (Sum.inl f)).symm.imp_left fun h1 => h1.1
  · intro h
    refine ⟨fun z f => ?_, fun i f => ?_, fun u _ => ?_⟩
    · rcases f with f | f
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rcases f with f | f
      · exact (h i f).symm.imp_right fun h1 => ⟨h1, fun _ => rfl⟩
      · exact Or.inl rfl
    · have e : ∀ x : F × G, top (fun z => inSteps a (b z)) u (Sum.inr x)
          = a x.1 * top b u x.2 := fun x => by
        have h1 := top_scale b u x.2 (ha.nonneg x.1)
        rw [← h1]
        simp only [top, inSteps, Sum.elim_inr, mul_left_comm, mul_assoc]
      have e0 : ∀ x : F, top (fun z => inSteps a (b z)) u (Sum.inl x) = 0 := fun x =>
        top_none (fun _ => rfl) u
      rw [Fintype.sum_sum_type]
      simp only [e0, e, Finset.sum_const_zero, zero_add, Fintype.sum_prod_type, ← Finset.mul_sum]
      rw [sum_shares ha]

/-! ### The conditions are nested -/

/-- **where a goal is a path, it is also counted one by one** beside the same other goals.

* `F`, `[Fintype F]`: the features of the goals and paths that are listed together, finitely many
  (implicit)
* `G`, `[Fintype G]`: the features of the goals after the first goal, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `κ`, `[Fintype κ]`, `[Nonempty κ]`: the names of the goals after the first goal, finitely many and
  at least one (implicit)
* `ζ`, `ω`, `hζ`, `hω`: the exponent and the discount rate; the first is positive, the second is not
  negative
* `a`, `ha`: the shares of the first goal, and that they are shares
* `b`, `hb`: the shares of the goals after it, and that they are shares
* `p`, `hp`: the shares of the paths, and that they are shares
* `g`, `hg`: the shares of the other goals, and that they are shares
* `h`: the axiom that a goal is a path holds for these shares

The result is the other axiom. -/
theorem oneByOne_of_path [Nonempty κ] (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : F → ℝ} (ha : IsShares a)
    {b : κ → G → ℝ} (hb : ∀ z, IsShares (b z)) {p : κ → F → ℝ} (hp : ∀ z, IsShares (p z))
    {g : ι → F → ℝ} (hg : ∀ i, IsShares (g i)) (h : PathAxiom ζ ω a b p g) :
    OneByOneAxiom ζ ω a g :=
  (oneByOne_iff hω ha hg).2 fun i f => ((path_iff hζ hω ha hb hp hg).1 h).2.1 i f |>.symm.imp_left
    fun h1 => h1.1

/-- **where a goal is counted one by one, a larger chance counts more, and laws that count alike may
be exchanged**; these last two hold for the same shares.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ι`, `[Fintype ι]`: the names of the other goals, finitely many (implicit)
* `ζ`, `ω`, `hζ`, `hω`: the exponent and the discount rate; the first is positive, the second is not
  negative
* `a`, `ha`: the shares of the goal, and that they are shares
* `b`, `hb`: the shares of the others, and that they are shares

The result is the implication and the equivalence. -/
theorem chances_of_oneByOne (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : F → ℝ} (ha : IsShares a)
    {b : ι → F → ℝ} (hb : ∀ i, IsShares (b i)) :
    (OneByOneAxiom ζ ω a b → LikelierAxiom ζ ω a b) ∧
      (LikelierAxiom ζ ω a b ↔ ExchangeAxiom ζ ω a b) := by
  rw [oneByOne_iff hω ha hb, likelier_iff hζ hω ha hb, exchange_iff hζ hω ha hb]
  refine ⟨fun h => ?_, Iff.rfl⟩
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ha.sum_one.trans_ne one_ne_zero)
  exact ⟨f, (ha.nonneg f).lt_of_ne' hf, fun i => (h i f).resolve_left hf⟩

end SafeAgents.Likeness
