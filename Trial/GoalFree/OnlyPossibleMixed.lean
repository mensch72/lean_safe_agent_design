import Trial.GoalFree.OnlyPossibleValues

/-!
# Metrics for which only counts what is possible: a further rule from each rule

Let `A` be a rule for admissible weights that fits the ways in which situations are put together
(`WeightRule`), and let `q ≥ 1`. Then the following rule fits them as well (`WeightRule.mixed`):
weights are admissible if they are at least a mean of weights whose powers of order `q` are
admissible for `A` (`MixedWeights`).

So each metric for which only counts what is possible that comes from such a rule gives further
ones, one for each `q`. `OnlyPossibleOther.lean` applies this to `BlockWeights`.

Definitions: `RootWeights`, `MixedWeights`.
-/

namespace SafeAgents

open Pool Filter Topology

namespace GoalFree

variable {q ρ s : ℝ} {S T : Situation} {A : ∀ S : Situation, (S.Out → ℝ) → Prop}

/-- the weights whose powers of order `q` are admissible.

* `A`: the rule for the weights
* `q`: the exponent, meant to be at least 1
* `S`: the situation

The result is a set of weights. -/
def RootWeights (A : ∀ S : Situation, (S.Out → ℝ) → Prop) (q : ℝ) (S : Situation) :
    Set (S.Out → ℝ) :=
  {d | (∀ y, 0 ≤ d y) ∧ A S fun y => d y ^ q}

/-- **weights that are at least a mean of weights whose powers of order `q` are admissible.**

* `A`: the rule for the weights
* `q`: the exponent, meant to be at least 1
* `S`: the situation
* `b`: the weights

The result is a proposition. -/
def MixedWeights (A : ∀ S : Situation, (S.Out → ℝ) → Prop) (q : ℝ) (S : Situation)
    (b : S.Out → ℝ) : Prop :=
  ∃ d ∈ convexHull ℝ (RootWeights A q S), ∀ y, d y ≤ b y

/-- the means are not negative.

* `h`: `d ∈ (convexHull ℝ) (GoalFree.RootWeights A q S)`
* `A`: the rule for the weights (implicit)
* `q`: the exponent (implicit)
* `S`: the situation (implicit)
* `d`: the weights (implicit), with `h`: a mean of weights whose powers are admissible
* `y`: the outcome

The result is the inequality. -/
theorem mixed_nonneg {d : S.Out → ℝ} (h : d ∈ convexHull ℝ (RootWeights A q S)) (y : S.Out) :
    0 ≤ d y := by
  have : convexHull ℝ (RootWeights A q S) ⊆ {d | ∀ y, 0 ≤ d y} := by
    refine convexHull_min (fun d hd => hd.1) fun d hd e he x x' hx hx' _ y => ?_
    exact add_nonneg (mul_nonneg hx (hd y)) (mul_nonneg hx' (he y))
  exact this h y

/-- a linear map that keeps the property for single weights keeps it for their means.

* `hl`: `∀ (d e : S.Out → ℝ) (x x' : ℝ) (y : T.Out), l (fun z => x * d z + x' * e z) y = x * l d y +
  x' * l e y`
* `h`: `∀ d ∈ GoalFree.RootWeights A q S, l d ∈ (convexHull ℝ) (GoalFree.RootWeights A q T)`
* `hd`: `d ∈ (convexHull ℝ) (GoalFree.RootWeights A q S)`
* `A`: the rule for the weights (implicit)
* `q`: the exponent (implicit)
* `S`, `T`: the two situations (implicit)
* `l`: the map from weights on `S` to weights on `T` (implicit), with `hl`: it is linear, `h`: it
  keeps the property for single weights
* `d`: the weights on `S` (implicit), with `hd`: a mean of weights whose powers are admissible

The result is the property for the weights on `T`. -/
theorem mixed_map {l : (S.Out → ℝ) → T.Out → ℝ}
    (hl : ∀ (d e : S.Out → ℝ) (x x' : ℝ) (y : T.Out),
      l (fun z => x * d z + x' * e z) y = x * l d y + x' * l e y)
    (h : ∀ d ∈ RootWeights A q S, l d ∈ convexHull ℝ (RootWeights A q T)) {d : S.Out → ℝ}
    (hd : d ∈ convexHull ℝ (RootWeights A q S)) : l d ∈ convexHull ℝ (RootWeights A q T) := by
  have : convexHull ℝ (RootWeights A q S) ⊆ {d | l d ∈ convexHull ℝ (RootWeights A q T)} := by
    refine convexHull_min h fun d hd e he x x' hx hx' hxx => ?_
    have := convex_convexHull ℝ (RootWeights A q T) hd he hx hx' hxx
    refine (congrArg (· ∈ convexHull ℝ (RootWeights A q T)) (funext fun y => ?_)).mpr this
    exact hl d e x x' y
  exact this hd

/-- the weight 1 on every outcome has admissible powers.

* `hA`, `hS`: `GoalFree.WeightRule A`; `S.Ok`
* `A`: the rule (implicit), with `hA`: it fits the ways in which situations are put together
* `q`: the exponent
* `S`: the situation (implicit), with `hS`: its laws

The result is the property. -/
theorem root_one (hA : WeightRule A) (q : ℝ) (hS : S.Ok) :
    (fun _ => 1) ∈ RootWeights A q S := by
  refine ⟨fun _ => zero_le_one, ?_⟩
  simp only [Real.one_rpow]
  exact hA.one hS

/-- the power of order `q` of the root of order `q`.

* `hq`, `hx`: `1 ≤ q`; `0 ≤ x`
* `q`: the exponent (implicit), with `hq`: at least 1
* `x`: the number (implicit), with `hx`: not negative

The result is the equation. -/
theorem root_pow {q x : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x) : (x ^ (1 / q)) ^ q = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel (one_pos.trans_le hq).ne', Real.rpow_one]

/-- **the means for two situations one after the other** come from a mean for the first one and,
after each of its outcomes, a mean for the second one.

* `hA`, `hq`, `hS`, `hT`: `GoalFree.WeightRule A`; `1 ≤ q`; `S.Ok`; `T.Ok`
* `hd`: `d ∈ (convexHull ℝ) (GoalFree.RootWeights A q (S.andThen T))`
* `A`: the rule (implicit), with `hA`: it fits the ways in which situations are put together
* `q`: the exponent (implicit), with `hq`: at least 1
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws
* `d`: the weights on the pairs of outcomes (implicit), with `hd`: a mean of weights whose powers
  are admissible

The result is the existence of the means. -/
theorem mixed_split (hA : WeightRule A) (hq : 1 ≤ q) (hS : S.Ok) (hT : T.Ok)
    {d : S.Out × T.Out → ℝ} (hd : d ∈ convexHull ℝ (RootWeights A q (S.andThen T))) :
    ∃ m ∈ convexHull ℝ (RootWeights A q S), ∀ y, ∃ e ∈ convexHull ℝ (RootWeights A q T),
      ∀ z, m y * e z ≤ d (y, z) := by
  have q0 : 0 < q := one_pos.trans_le hq
  have : convexHull ℝ (RootWeights A q (S.andThen T)) ⊆ {d : S.Out × T.Out → ℝ |
      ∃ m ∈ convexHull ℝ (RootWeights A q S), ∀ y, ∃ e ∈ convexHull ℝ (RootWeights A q T),
        ∀ z, m y * e z ≤ d (y, z)} := by
    refine convexHull_min (fun d hd => ?_) fun d hd d' hd' x x' hx hx' hxx => ?_
    · obtain ⟨m, hm, h⟩ := hA.split hS hT hd.2
      have m0 := hA.nonneg hm
      refine ⟨fun y => m y ^ (1 / q), subset_convexHull ℝ _
        ⟨fun y => Real.rpow_nonneg (m0 y) _, ?_⟩, fun y => ?_⟩
      · simp only [root_pow hq (m0 _)]
        exact hm
      · rcases h y with h1 | h1
        · refine ⟨_, subset_convexHull ℝ _ (root_one hA q hT), fun z => ?_⟩
          show m y ^ (1 / q) * 1 ≤ _
          rw [h1, Real.zero_rpow (one_div_pos.2 q0).ne', zero_mul]
          exact hd.1 _
        · by_cases h2 : m y = 0
          · refine ⟨_, subset_convexHull ℝ _ (root_one hA q hT), fun z => ?_⟩
            show m y ^ (1 / q) * 1 ≤ _
            rw [h2, Real.zero_rpow (one_div_pos.2 q0).ne', zero_mul]
            exact hd.1 _
          · have p : 0 < m y ^ (1 / q) := Real.rpow_pos_of_pos ((m0 y).lt_of_ne' h2) _
            refine ⟨fun z => d (y, z) / m y ^ (1 / q), subset_convexHull ℝ _
              ⟨fun z => div_nonneg (hd.1 _) p.le, ?_⟩, fun z => (mul_div_cancel₀ _ p.ne').le⟩
            have e : (fun z => (d (y, z) / m y ^ (1 / q)) ^ q) = fun z => d (y, z) ^ q / m y :=
              funext fun z => (Real.div_rpow (hd.1 (y, z)) p.le _).trans
                (congrArg _ (root_pow hq (m0 y)))
            rw [e]
            exact h1
    · obtain ⟨m, hm, h⟩ := hd
      obtain ⟨m', hm', h'⟩ := hd'
      refine ⟨_, convex_convexHull ℝ _ hm hm' hx hx' hxx, fun y => ?_⟩
      obtain ⟨e, he, h1⟩ := h y
      obtain ⟨e', he', h1'⟩ := h' y
      have a0 : 0 ≤ x * m y := mul_nonneg hx (mixed_nonneg hm y)
      have a0' : 0 ≤ x' * m' y := mul_nonneg hx' (mixed_nonneg hm' y)
      have c : ∀ z, x * m y * e z + x' * m' y * e' z ≤ x * d (y, z) + x' * d' (y, z) :=
        fun z => add_le_add
          ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (h1 z) hx))
          ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (h1' z) hx'))
      rcases eq_or_lt_of_le (add_nonneg a0 a0') with h2 | h2
      · have b1 : x * m y = 0 := le_antisymm (by linarith) a0
        have b2 : x' * m' y = 0 := le_antisymm (by linarith) a0'
        refine ⟨e, he, fun z => le_trans (le_of_eq ?_) (c z)⟩
        show (x * m y + x' * m' y) * e z = _
        rw [b1, b2, zero_mul, zero_mul, add_zero, zero_mul]
      · refine ⟨_, convex_convexHull ℝ _ he he' (div_nonneg a0 h2.le) (div_nonneg a0' h2.le)
          (by rw [← add_div, div_self h2.ne']), fun z => le_trans (le_of_eq ?_) (c z)⟩
        show (x * m y + x' * m' y) * (x * m y / (x * m y + x' * m' y) * e z
          + x' * m' y / (x * m y + x' * m' y) * e' z) = _
        field_simp
  exact this hd

/-- **the means for a choice between two situations** come from two shares that add up to at least 1
and a mean for each of the two.

* `hA`, `hq`, `hS`, `hT`: `GoalFree.WeightRule A`; `1 ≤ q`; `S.Ok`; `T.Ok`
* `hd`: `d ∈ (convexHull ℝ) (GoalFree.RootWeights A q (S.choice T))`
* `A`: the rule (implicit), with `hA`: it fits the ways in which situations are put together
* `q`: the exponent (implicit), with `hq`: at least 1
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws
* `d`: the weights on the outcomes of both (implicit), with `hd`: a mean of weights whose powers are
  admissible

The result is the existence of the shares and the means. -/
theorem mixed_part (hA : WeightRule A) (hq : 1 ≤ q) (hS : S.Ok) (hT : T.Ok)
    {d : S.Out ⊕ T.Out → ℝ} (hd : d ∈ convexHull ℝ (RootWeights A q (S.choice T))) :
    ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ 1 ≤ l + m ∧
      (∃ e ∈ convexHull ℝ (RootWeights A q S), ∀ y, l * e y ≤ d (Sum.inl y)) ∧
      ∃ e ∈ convexHull ℝ (RootWeights A q T), ∀ y, m * e y ≤ d (Sum.inr y) := by
  have q0 : 0 < q := one_pos.trans_le hq
  have grow : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ≤ x ^ (1 / q) := fun x x0 x1 =>
    (Real.rpow_one x).ge.trans (Real.rpow_le_rpow_of_exponent_ge' x0 x1 (one_div_pos.2 q0).le
      ((div_le_one q0).2 hq))
  have one : ∀ {R : Situation}, R.Ok → ∀ {l : ℝ} {c : R.Out → ℝ}, 0 ≤ l → (∀ y, 0 ≤ c y) →
      (l = 0 ∨ A R fun y => c y ^ q / l) →
      ∃ e ∈ convexHull ℝ (RootWeights A q R), ∀ y, l ^ (1 / q) * e y ≤ c y := by
    intro R hR l c l0 c0 h
    by_cases h2 : l = 0
    · refine ⟨_, subset_convexHull ℝ _ (root_one hA q hR), fun z => ?_⟩
      rw [h2, Real.zero_rpow (one_div_pos.2 q0).ne', zero_mul]
      exact c0 _
    · have p : 0 < l ^ (1 / q) := Real.rpow_pos_of_pos (l0.lt_of_ne' h2) _
      refine ⟨fun z => c z / l ^ (1 / q), subset_convexHull ℝ _
        ⟨fun z => div_nonneg (c0 _) p.le, ?_⟩, fun z => (mul_div_cancel₀ _ p.ne').le⟩
      have e : (fun z => (c z / l ^ (1 / q)) ^ q) = fun z => c z ^ q / l :=
        funext fun z => by rw [Real.div_rpow (c0 _) p.le, root_pow hq l0]
      rw [e]
      exact h.resolve_left h2
  have mix : ∀ {R : Situation} {x x' l l' : ℝ} {c c' : R.Out → ℝ}, 0 ≤ x → 0 ≤ x' → 0 ≤ l →
      0 ≤ l' → (∃ e ∈ convexHull ℝ (RootWeights A q R), ∀ y, l * e y ≤ c y) →
      (∃ e ∈ convexHull ℝ (RootWeights A q R), ∀ y, l' * e y ≤ c' y) →
      ∃ e ∈ convexHull ℝ (RootWeights A q R), ∀ y,
        (x * l + x' * l') * e y ≤ x * c y + x' * c' y := by
    rintro R x x' l l' c c' hx hx' l0 l0' ⟨e, he, h1⟩ ⟨e', he', h1'⟩
    have a0 : 0 ≤ x * l := mul_nonneg hx l0
    have a0' : 0 ≤ x' * l' := mul_nonneg hx' l0'
    have c1 : ∀ z, x * l * e z + x' * l' * e' z ≤ x * c z + x' * c' z :=
      fun z => add_le_add
        ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (h1 z) hx))
        ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (h1' z) hx'))
    rcases eq_or_lt_of_le (add_nonneg a0 a0') with h2 | h2
    · have b1 : x * l = 0 := le_antisymm (by linarith) a0
      have b2 : x' * l' = 0 := le_antisymm (by linarith) a0'
      refine ⟨e, he, fun z => le_trans (le_of_eq ?_) (c1 z)⟩
      rw [b1, b2, zero_mul, zero_mul, add_zero, zero_mul]
    · refine ⟨_, convex_convexHull ℝ _ he he' (div_nonneg a0 h2.le) (div_nonneg a0' h2.le)
        (by rw [← add_div, div_self h2.ne']), fun z => le_trans (le_of_eq ?_) (c1 z)⟩
      show (x * l + x' * l') * (x * l / (x * l + x' * l') * e z
        + x' * l' / (x * l + x' * l') * e' z) = _
      field_simp
  have : convexHull ℝ (RootWeights A q (S.choice T)) ⊆ {d : S.Out ⊕ T.Out → ℝ |
      ∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ 1 ≤ l + m ∧
        (∃ e ∈ convexHull ℝ (RootWeights A q S), ∀ y, l * e y ≤ d (Sum.inl y)) ∧
        ∃ e ∈ convexHull ℝ (RootWeights A q T), ∀ y, m * e y ≤ d (Sum.inr y)} := by
    refine convexHull_min (fun d hd => ?_) ?_
    · obtain ⟨l, m, l0, m0, lm, h, h'⟩ := hA.part hS hT hd.2
      refine ⟨l ^ (1 / q), m ^ (1 / q), Real.rpow_nonneg l0 _, Real.rpow_nonneg m0 _,
        lm.ge.trans (add_le_add (grow l l0 (by linarith)) (grow m m0 (by linarith))),
        one hS l0 (fun y => hd.1 _) h, one hT m0 (fun y => hd.1 _) h'⟩
    · rintro d ⟨l, m, l0, m0, lm, h1, h2⟩ d' ⟨l', m', l0', m0', lm', h1', h2'⟩ x x' hx hx' hxx
      refine ⟨x * l + x' * l', x * m + x' * m', add_nonneg (mul_nonneg hx l0)
        (mul_nonneg hx' l0'), add_nonneg (mul_nonneg hx m0) (mul_nonneg hx' m0'), ?_,
        mix hx hx' l0 l0' h1 h1', mix hx hx' m0 m0' h2 h2'⟩
      have b1 := mul_le_mul_of_nonneg_left lm hx
      have b2 := mul_le_mul_of_nonneg_left lm' hx'
      linarith
  exact this hd

/-- **the further rule fits the ways in which situations are put together.**

* `hA`, `hq`: `GoalFree.WeightRule A`; `1 ≤ q`
* `A`: the rule (implicit), with `hA`: it fits the ways in which situations are put together
* `q`: the exponent (implicit), with `hq`: at least 1

The result is the property. -/
theorem WeightRule.mixed (hA : WeightRule A) (hq : 1 ≤ q) : WeightRule (MixedWeights A q) where
  nonneg {S b} h y := by
    obtain ⟨d, hd, h⟩ := h
    exact (mixed_nonneg hd y).trans (h y)
  large {S b} hS h := by
    obtain ⟨d, hd, h⟩ := h
    have : convexHull ℝ (RootWeights A q S) ⊆ {d | 1 ≤ ∑ y, d y} := by
      refine convexHull_min (fun d hd => ?_) fun d hd e he x x' hx hx' hxx => ?_
      · have h1 := (hA.large hS hd.2).trans (sum_rpow_le_rpow Finset.univ hd.1 hq)
        by_contra h2
        exact absurd h1 (not_le.2 (Real.rpow_lt_one (Finset.sum_nonneg fun y _ => hd.1 y)
          (not_le.1 h2) (one_pos.trans_le hq)))
      · show 1 ≤ ∑ y, (x * d y + x' * e y)
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have h1 := mul_le_mul_of_nonneg_left hd hx
        have h2 := mul_le_mul_of_nonneg_left he hx'
        linarith
    exact (this hd).trans (Finset.sum_le_sum fun y _ => h y)
  one {S} hS := ⟨_, subset_convexHull ℝ _ (root_one hA q hS), fun _ => le_rfl⟩
  relabel {S T b b'} f g h b0 hb := by
    classical
    obtain ⟨d, hd, h⟩ := h
    have q0 : 0 < q := one_pos.trans_le hq
    refine ⟨fun y => if ∃ j, S.menu.law (f j) y ≠ 0 then d (g y) else 0,
      mixed_map (l := fun d y => if ∃ j, S.menu.law (f j) y ≠ 0 then d (g y) else 0)
        (fun d e x x' y => ?_) (fun d hd => subset_convexHull ℝ _ ⟨fun y => ?_, ?_⟩) hd,
      fun y => ?_⟩
    · dsimp only
      split_ifs
      · rfl
      · rw [mul_zero, mul_zero, add_zero]
    · dsimp only
      split_ifs
      exacts [hd.1 _, le_rfl]
    · refine hA.relabel f g hd.2 (fun y => Real.rpow_nonneg ?_ _) fun j y hj =>
        ⟨(hb j y hj).1, ?_⟩
      · dsimp only
        split_ifs
        exacts [hd.1 _, le_rfl]
      · exact (congrArg (· ^ q) (ite_eq_left ⟨j, hj⟩)).ge
    · dsimp only
      split_ifs with h1
      · obtain ⟨j, hj⟩ := h1
        exact (h _).trans (hb j y hj).2
      · exact b0 y
  pair {S T b b'} h h' := by
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨d', hd', h'⟩ := h'
    refine ⟨fun z => d z.1 * d' z.2, ?_, fun z =>
      mul_le_mul (h _) (h' _) (mixed_nonneg hd' _) ((mixed_nonneg hd _).trans (h _))⟩
    refine mixed_map (S := S) (T := S.andThen T) (l := fun d z => d z.1 * d' z.2)
      (fun d e x x' y => by ring) (fun d hd => ?_) hd
    refine mixed_map (S := T) (T := S.andThen T) (l := fun d' z => d z.1 * d' z.2)
      (fun d' e x x' y => by ring) (fun d' hd' => ?_) hd'
    refine subset_convexHull ℝ _ ⟨fun z => mul_nonneg (hd.1 _) (hd'.1 _), ?_⟩
    simp only [Real.mul_rpow (hd.1 _) (hd'.1 _)]
    exact hA.pair hd.2 hd'.2
  split {S T b} hS hT h := by
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨m, hm, h1⟩ := mixed_split hA hq hS hT hd
    refine ⟨m, ⟨m, hm, fun _ => le_rfl⟩, fun y => ?_⟩
    rcases eq_or_lt_of_le (mixed_nonneg hm y) with h2 | h2
    · exact Or.inl h2.symm
    · obtain ⟨e, he, h3⟩ := h1 y
      exact Or.inr ⟨e, he, fun z => (le_div_iff₀' h2).2 ((h3 z).trans (h _))⟩
  join {S T b b' l m} h h' l0 m0 lm := by
    have q0 : 0 < q := one_pos.trans_le hq
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨d', hd', h'⟩ := h'
    obtain ⟨e, he⟩ : (RootWeights A q S).Nonempty := convexHull_nonempty_iff.1 ⟨d, hd⟩
    obtain ⟨e', he'⟩ : (RootWeights A q T).Nonempty := convexHull_nonempty_iff.1 ⟨d', hd'⟩
    have h1 : (Sum.elim d fun _ => 0) ∈ convexHull ℝ (RootWeights A q (S.choice T)) := by
      refine mixed_map (S := S) (T := S.choice T) (l := fun d => Sum.elim d fun _ => 0)
        (fun d e x x' y => ?_) (fun d hd => subset_convexHull ℝ _ ⟨fun y => ?_, ?_⟩) hd
      · rcases y with y | y
        · rfl
        · show (0 : ℝ) = x * 0 + x' * 0
          ring
      · rcases y with y | y
        exacts [hd.1 y, le_rfl]
      · refine (congrArg (A (S.choice T)) (funext fun y => ?_)).mpr
          (hA.join hd.2 he'.2 zero_le_one le_rfl (add_zero 1))
        rcases y with y | y
        · exact (one_mul _).symm
        · show (0 : ℝ) ^ q = 0 * _
          rw [Real.zero_rpow q0.ne', zero_mul]
    have h2 : (Sum.elim (fun _ => 0) d') ∈ convexHull ℝ (RootWeights A q (S.choice T)) := by
      refine mixed_map (S := T) (T := S.choice T) (l := fun d => Sum.elim (fun _ => 0) d)
        (fun d e x x' y => ?_) (fun d hd => subset_convexHull ℝ _ ⟨fun y => ?_, ?_⟩) hd'
      · rcases y with y | y
        · show (0 : ℝ) = x * 0 + x' * 0
          ring
        · rfl
      · rcases y with y | y
        exacts [le_rfl, hd.1 y]
      · refine (congrArg (A (S.choice T)) (funext fun y => ?_)).mpr
          (hA.join he.2 hd.2 le_rfl zero_le_one (zero_add 1))
        rcases y with y | y
        · show (0 : ℝ) ^ q = 0 * _
          rw [Real.zero_rpow q0.ne', zero_mul]
        · exact (one_mul _).symm
    refine ⟨_, convex_convexHull ℝ (RootWeights A q (S.choice T)) h1 h2 l0 m0 lm,
      fun y => ?_⟩
    rcases y with y | y
    · show l * d y + m * 0 ≤ l * b y
      rw [mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (h y) l0
    · show l * 0 + m * d' y ≤ m * b' y
      rw [mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_left (h' y) m0
  part {S T b} hS hT h := by
    obtain ⟨d, hd, h⟩ := h
    obtain ⟨l, m, l0, m0, lm, ⟨e, he, h1⟩, e', he', h2⟩ := mixed_part hA hq hS hT hd
    have p : 0 < l + m := one_pos.trans_le lm
    refine ⟨l / (l + m), m / (l + m), div_nonneg l0 p.le, div_nonneg m0 p.le, by
      rw [← add_div, div_self p.ne'], ?_, ?_⟩
    · rcases eq_or_lt_of_le l0 with h3 | h3
      · exact Or.inl (by rw [← h3, zero_div])
      · refine Or.inr ⟨e, he, fun y => (le_div_iff₀' (div_pos h3 p)).2
          (le_trans ?_ ((h1 y).trans (h _)))⟩
        exact mul_le_mul_of_nonneg_right (div_le_self l0 lm) (mixed_nonneg he y)
    · rcases eq_or_lt_of_le m0 with h3 | h3
      · exact Or.inl (by rw [← h3, zero_div])
      · refine Or.inr ⟨e', he', fun y => (le_div_iff₀' (div_pos h3 p)).2
          (le_trans ?_ ((h2 y).trans (h _)))⟩
        exact mul_le_mul_of_nonneg_right (div_le_self m0 lm) (mixed_nonneg he' y)
  ofLot {C _ γ S b} hγ h := by
    choose d hd h using h
    refine ⟨fun w => d w.1 w.2, ?_, fun w => h _ _⟩
    have h1 : d ∈ convexHull ℝ (Set.univ.pi fun c => RootWeights A q (S c)) :=
      mem_convexHull_pi fun c _ => hd c
    have : convexHull ℝ (Set.univ.pi fun c => RootWeights A q (S c)) ⊆
        {d | (fun w : Σ c, (S c).Out => d w.1 w.2) ∈
          convexHull ℝ (RootWeights A q (lot γ S))} := by
      refine convexHull_min (fun d hd => subset_convexHull ℝ _ ⟨fun w =>
        (hd w.1 (Set.mem_univ _)).1 w.2, hA.ofLot hγ fun c => (hd c (Set.mem_univ _)).2⟩)
        fun d hd e he x x' hx hx' hxx => convex_convexHull ℝ (RootWeights A q (lot γ S))
          hd he hx hx' hxx
    exact this h1

end GoalFree

end SafeAgents
