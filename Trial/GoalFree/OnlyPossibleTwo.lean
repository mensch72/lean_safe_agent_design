import Trial.GoalFree.OnlyPossible
import SafeAgents.GoalFree.OrderMeans

/-!
# Metrics for which only counts what is possible: two rules for the weights

* `PlanWeights`: draw a plan at random. The weight of an outcome is at least the chance that the
  drawn plan is one of those that can lead to this outcome.
* `BlockWeights`: call a set of outcomes a block if each plan can lead to an outcome in it, so that
  no plan is sure to avoid it. The weights of each block add up to at least 1.

Both fit the ways in which situations are put together (`planWeights_rule`, `blockWeights_rule`), so
both give metrics (`WeightRule.axioms`). Weights of the first kind are also of the second kind,
since each plan counts in each block at least once; so the second metric is at least the first. They
differ (`OnlyPossibleDiffer.lean`), and all metrics of this kind lie between them
(`OnlyPossibleIff.lean`).

Definitions: `Blocks`, `BlockWeights`, `PlanWeights`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-! ### Sets that no plan can avoid -/

/-- **No plan is sure to avoid the set:** each plan can lead to an outcome in it.

* `S`: the situation
* `C`: the set of outcomes

The result is a proposition. -/
def Blocks (S : Situation) (C : Finset S.Out) : Prop := ∀ i, ∃ y ∈ C, S.menu.law i y ≠ 0

/-- **The weights of each set that no plan is sure to avoid add up to at least 1**, and no weight is
negative.

* `S`: the situation
* `b`: the weights

The result is a proposition. -/
def BlockWeights (S : Situation) (b : S.Out → ℝ) : Prop :=
  (∀ y, 0 ≤ b y) ∧ ∀ C : Finset S.Out, Blocks S C → 1 ≤ ∑ y ∈ C, b y

/-- each plan can lead to some outcome.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* `i`: the plan

The result is the existence of the outcome. -/
theorem Situation.Ok.exists_possible {S : Situation} (hS : S.Ok) (i : S.menu.Opt) :
    ∃ y, S.menu.law i y ≠ 0 := by
  by_contra h
  push Not at h
  have := (hS.menu i).2
  rw [Finset.sum_eq_zero fun y _ => h y] at this
  exact zero_ne_one this

/-- no plan can avoid all outcomes.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws

The result is the property. -/
theorem Situation.Ok.blocks_univ {S : Situation} (hS : S.Ok) : Blocks S Finset.univ := fun i =>
  (hS.exists_possible i).imp fun _ h => ⟨Finset.mem_univ _, h⟩

/-- among the sets that no plan is sure to avoid there is one with the least sum.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* `b`: the numbers that are added up

The result is the existence of the set. -/
theorem exists_least_block {S : Situation} (hS : S.Ok) (b : S.Out → ℝ) :
    ∃ D, Blocks S D ∧ ∀ D', Blocks S D' → ∑ y ∈ D, b y ≤ ∑ y ∈ D', b y := by
  classical
  obtain ⟨D, hD, h⟩ := Finset.exists_min_image (Finset.univ.filter fun D => Blocks S D)
    (fun D => ∑ y ∈ D, b y) ⟨Finset.univ, by simpa using hS.blocks_univ⟩
  exact ⟨D, (Finset.mem_filter.1 hD).2, fun D' h' =>
    h D' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)⟩

/-- **these weights fit the ways in which situations are put together.** For two situations one
after the other: a set of pairs cannot be avoided exactly if the outcomes of the first after which
its section cannot be avoided form a set that cannot be avoided. For a choice: a set cannot be
avoided exactly if both its parts cannot be avoided.

The result is the property. -/
theorem blockWeights_rule : WeightRule BlockWeights where
  nonneg h := h.1
  large hS h := h.2 _ hS.blocks_univ
  one {S} hS := ⟨fun _ => zero_le_one, fun C hC => by
    obtain ⟨i⟩ : Nonempty S.menu.Opt := S.menu.ne
    obtain ⟨y, hy, -⟩ := hC i
    exact Finset.single_le_sum (f := fun _ : S.Out => (1 : ℝ)) (fun _ _ => zero_le_one) hy⟩
  relabel {S T b b'} f g h hb hfg := by
    classical
    refine ⟨hb, fun C hC => ?_⟩
    have h1 : Blocks T ((C.filter fun y => ∃ j, S.menu.law (f j) y ≠ 0).image g) := fun j => by
      obtain ⟨y, hy, hy'⟩ := hC (f j)
      exact ⟨g y, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hy, j, hy'⟩), (hfg j y hy').1⟩
    refine (h.2 _ h1).trans ((Finset.sum_image_le_of_nonneg fun z _ => h.1 z).trans ?_)
    refine (Finset.sum_le_sum fun y hy => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) fun y _ _ => hb y)
    obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hy).2
    exact (hfg j y hj).2
  pair {S T b b'} h h' := by
    classical
    refine ⟨fun z => mul_nonneg (h.1 _) (h'.1 _), fun C hC => ?_⟩
    have h1 : Blocks S (Finset.univ.filter fun y => Blocks T (Finset.univ.filter fun z =>
        (y, z) ∈ C)) := fun i => by
      by_contra h2
      push Not at h2
      have : ∀ y, ∃ j, S.menu.law i y ≠ 0 → ∀ z, (y, z) ∈ C → T.menu.law j z = 0 := fun y => by
        by_cases hy : S.menu.law i y = 0
        · exact ⟨T.menu.ne.some, fun h => absurd hy h⟩
        · have h3 : ¬ Blocks T (Finset.univ.filter fun z => (y, z) ∈ C) := fun h3 =>
            hy (h2 y (Finset.mem_filter.2 ⟨Finset.mem_univ _, h3⟩))
          rw [Blocks] at h3
          push Not at h3
          obtain ⟨j, hj⟩ := h3
          exact ⟨j, fun _ z hz => hj z (Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩)⟩
      choose j hj using this
      obtain ⟨⟨y, z⟩, hz, hz'⟩ := hC (i, j)
      exact (right_ne_zero_of_mul hz') (hj y (left_ne_zero_of_mul hz') z hz)
    calc 1 ≤ ∑ y ∈ Finset.univ.filter fun y => Blocks T (Finset.univ.filter fun z =>
        (y, z) ∈ C), b y := h.2 _ h1
      _ ≤ ∑ y ∈ Finset.univ.filter fun y => Blocks T (Finset.univ.filter fun z =>
          (y, z) ∈ C), b y * ∑ z ∈ Finset.univ.filter fun z => (y, z) ∈ C, b' z :=
        Finset.sum_le_sum fun y hy => le_mul_of_one_le_right (h.1 y)
          (h'.2 _ (Finset.mem_filter.1 hy).2)
      _ ≤ ∑ y, b y * ∑ z ∈ Finset.univ.filter fun z => (y, z) ∈ C, b' z :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
          mul_nonneg (h.1 y) (Finset.sum_nonneg fun z _ => h'.1 z)
      _ = ∑ w : S.Out × T.Out, if w ∈ C then b w.1 * b' w.2 else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
      _ = _ := (Finset.sum_filter _ _).symm.trans
          (Finset.sum_congr (Finset.ext fun w => ⟨fun h => (Finset.mem_filter.1 h).2,
              fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩) fun _ _ => rfl)
  split {S T b} hS hT h := by
    classical
    choose D hD hD' using fun y => exists_least_block hT fun z => b (y, z)
    refine ⟨fun y => ∑ z ∈ D y, b (y, z), ⟨fun y => Finset.sum_nonneg fun z _ => h.1 _,
      fun C hC => ?_⟩, fun y => ?_⟩
    · have h1 : Blocks (S.andThen T) ((C.sigma D).image fun w => (w.1, w.2)) := fun i => by
        obtain ⟨y, hy, hy'⟩ := hC i.1
        obtain ⟨z, hz, hz'⟩ := hD y (i.2 y)
        exact ⟨(y, z), Finset.mem_image.2 ⟨⟨y, z⟩, Finset.mem_sigma.2 ⟨hy, hz⟩, rfl⟩,
          mul_ne_zero hy' hz'⟩
      refine (h.2 _ h1).trans (le_of_eq ((Finset.sum_image ?_).trans (Finset.sum_sigma _ _ _)))
      rintro ⟨x, x'⟩ - ⟨y, y'⟩ - e
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      rfl
    · by_cases m0 : ∑ z ∈ D y, b (y, z) = 0
      · exact Or.inl m0
      · have m1 : 0 < ∑ z ∈ D y, b (y, z) :=
          lt_of_le_of_ne (Finset.sum_nonneg fun z _ => h.1 _) (Ne.symm m0)
        refine Or.inr ⟨fun z => div_nonneg (h.1 _) m1.le, fun D' h' => ?_⟩
        rw [← Finset.sum_div, le_div_iff₀ m1, one_mul]
        exact hD' y D' h'
  join {S T b b' l m} h h' l0 m0 lm := by
    classical
    refine ⟨fun y => ?_, fun C hC => ?_⟩
    · rcases y with y | y
      · exact mul_nonneg l0 (h.1 y)
      · exact mul_nonneg m0 (h'.1 y)
    · have h1 : Blocks S (Finset.univ.filter fun y => Sum.inl y ∈ C) := fun i => by
        obtain ⟨y | y, hy, hy'⟩ := hC (Sum.inl i)
        · exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, hy'⟩
        · exact absurd rfl hy'
      have h2 : Blocks T (Finset.univ.filter fun y => Sum.inr y ∈ C) := fun i => by
        obtain ⟨y | y, hy, hy'⟩ := hC (Sum.inr i)
        · exact absurd rfl hy'
        · exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩, hy'⟩
      calc 1 = l * 1 + m * 1 := by rw [mul_one, mul_one, lm]
        _ ≤ l * (∑ y ∈ Finset.univ.filter fun y => Sum.inl y ∈ C, b y)
            + m * ∑ y ∈ Finset.univ.filter fun y => Sum.inr y ∈ C, b' y :=
          add_le_add (mul_le_mul_of_nonneg_left (h.2 _ h1) l0)
            (mul_le_mul_of_nonneg_left (h'.2 _ h2) m0)
        _ = ∑ w : S.Out ⊕ T.Out, if w ∈ C then
              Sum.elim (fun y => l * b y) (fun y => m * b' y) w else 0 := by
          rw [Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter,
            Finset.sum_filter]
          rfl
        _ = _ := (Finset.sum_filter _ _).symm.trans
            (Finset.sum_congr (Finset.ext fun w => ⟨fun h => (Finset.mem_filter.1 h).2,
              fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩) fun _ _ => rfl)
  part {S T b} hS hT h := by
    classical
    obtain ⟨D, hD, hD'⟩ := exists_least_block hS fun y => b (Sum.inl y)
    obtain ⟨E, hE, hE'⟩ := exists_least_block hT fun y => b (Sum.inr y)
    obtain ⟨x, hx⟩ : ∃ x, x = ∑ y ∈ D, b (Sum.inl y) := ⟨_, rfl⟩
    obtain ⟨x', hx'⟩ : ∃ x, x = ∑ y ∈ E, b (Sum.inr y) := ⟨_, rfl⟩
    have x0 : 0 ≤ x := hx ▸ Finset.sum_nonneg fun y _ => h.1 _
    have x0' : 0 ≤ x' := hx' ▸ Finset.sum_nonneg fun y _ => h.1 _
    have h1 : 1 ≤ x + x' := by
      have hb : Blocks (S.choice T) (D.disjSum E) := fun i => by
        rcases i with i | i
        · obtain ⟨y, hy, hy'⟩ := hD i
          exact ⟨Sum.inl y, Finset.inl_mem_disjSum.2 hy, hy'⟩
        · obtain ⟨y, hy, hy'⟩ := hE i
          exact ⟨Sum.inr y, Finset.inr_mem_disjSum.2 hy, hy'⟩
      refine (h.2 _ hb).trans (le_of_eq ?_)
      rw [hx, hx']
      exact Finset.sum_disjSum _ _ _
    have p : 0 < x + x' := one_pos.trans_le h1
    have one : ∀ {u v : ℝ}, 0 < u → u ≤ v → 1 ≤ v / (u / (x + x')) := fun {u v} hu huv => by
      rw [le_div_iff₀ (div_pos hu p), one_mul]
      exact (div_le_self hu.le h1).trans huv
    refine ⟨x / (x + x'), x' / (x + x'), div_nonneg x0 p.le, div_nonneg x0' p.le, by
      rw [← add_div, div_self p.ne'], ?_, ?_⟩
    · rcases eq_or_lt_of_le x0 with h' | h'
      · exact Or.inl (by rw [← h', zero_div])
      · refine Or.inr ⟨fun y => div_nonneg (h.1 _) (div_nonneg x0 p.le), fun C hC => ?_⟩
        rw [← Finset.sum_div]
        exact one h' (hx ▸ hD' C hC)
    · rcases eq_or_lt_of_le x0' with h' | h'
      · exact Or.inl (by rw [← h', zero_div])
      · refine Or.inr ⟨fun y => div_nonneg (h.1 _) (div_nonneg x0' p.le), fun C hC => ?_⟩
        rw [← Finset.sum_div]
        exact one h' (hx' ▸ hE' C hC)
  ofLot {C _ γ S b} hγ h := by
    classical
    refine ⟨fun w => (h w.1).1 w.2, fun D hD => ?_⟩
    obtain ⟨c, hc⟩ : ∃ c, Blocks (S c)
        (Finset.univ.filter fun y => (⟨c, y⟩ : Σ c, (S c).Out) ∈ D) := by
      by_contra h'
      push Not at h'
      have : ∀ c, ∃ i, ∀ y, (⟨c, y⟩ : Σ c, (S c).Out) ∈ D → (S c).menu.law i y = 0 := fun c => by
        have := h' c
        rw [Blocks] at this
        push Not at this
        obtain ⟨i, hi⟩ := this
        exact ⟨i, fun y hy => hi y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)⟩
      choose f hf using this
      obtain ⟨⟨c, y⟩, hy, hy'⟩ := hD f
      exact (right_ne_zero_of_mul hy') (hf c y hy)
    refine ((h c).2 _ hc).trans ?_
    calc _ = ∑ w ∈ (Finset.univ.filter fun y => (⟨c, y⟩ : Σ c, (S c).Out) ∈ D).map
          ⟨fun y => (⟨c, y⟩ : Σ c, (S c).Out), fun _ _ e => eq_of_heq (Sigma.mk.inj e).2⟩, b w := by
            rw [Finset.sum_map]
            rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun w hw => by
          obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hw
          exact (Finset.mem_filter.1 hy).2) fun w _ _ => (h w.1).1 w.2

/-! ### Drawing a plan -/

open Classical in
/-- **Some way to draw the plan gives at most these weights:** the weight of each outcome is at
least the chance that the drawn plan is one of those that can lead to it.

* `S`: the situation
* `b`: the weights

The result is a proposition. -/
def PlanWeights (S : Situation) (b : S.Out → ℝ) : Prop :=
  ∃ p : S.menu.Opt → ℝ, IsLaw p ∧ ∀ y, ∑ i, (if S.menu.law i y = 0 then 0 else p i) ≤ b y

/-- the plan may also be drawn in two steps: first something else, then the plan that belongs to it.

* `[Fintype K]`: `K` is finite
* `hq`: `SafeAgents.IsLaw q`
* `h`: `∀ (y : S.Out), ∑ k, (if S.menu.law (φ k) y = 0 then 0 else q k) ≤ b y`
* `S`: the situation (implicit)
* `b`: the weights (implicit), with `h`: at least the chances of the first draw
* `K`: what is drawn first (implicit)
* `q`: its chances (implicit), with `hq`: a law
* `φ`: the plan that belongs to it

The result is the property. -/
theorem planWeights_of {S : Situation} {b : S.Out → ℝ} {K : Type} [Fintype K] {q : K → ℝ}
    (hq : IsLaw q) (φ : K → S.menu.Opt)
    (h : ∀ y, ∑ k, (if S.menu.law (φ k) y = 0 then 0 else q k) ≤ b y) : PlanWeights S b := by
  classical
  refine ⟨fun i => ∑ k, if φ k = i then q k else 0, ⟨fun i => Finset.sum_nonneg fun k _ => ?_, ?_⟩,
    fun y => le_trans (le_of_eq ?_) (h y)⟩
  · split_ifs
    · exact hq.1 k
    · exact le_rfl
  · rw [Finset.sum_comm, ← hq.2]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  · calc _ = ∑ i, ∑ k, if φ k = i then (if S.menu.law (φ k) y = 0 then 0 else q k) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with h0
          · refine (Finset.sum_eq_zero fun k _ => ?_).symm
            split_ifs with h1 h2
            · rfl
            · exact absurd (h1 ▸ h0) h2
            · rfl
          · refine Finset.sum_congr rfl fun k _ => ?_
            split_ifs with h1 h2
            · exact absurd (h1 ▸ h2) h0
            · rfl
            · rfl
      _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- **these weights fit the ways in which situations are put together.** For two situations one
after the other the chances on the second are those that remain after an outcome of the first; for a
seen lot the plans for the cases are drawn independently of each other.

The result is the property. -/
theorem planWeights_rule : WeightRule PlanWeights where
  nonneg {S b} h y := by
    obtain ⟨p, hp, h⟩ := h
    refine le_trans (Finset.sum_nonneg fun i _ => ?_) (h y)
    split_ifs
    · exact le_rfl
    · exact hp.1 i
  large {S b} hS h := by
    classical
    obtain ⟨p, hp, h⟩ := h
    refine le_trans ?_ (Finset.sum_le_sum fun y _ => h y)
    rw [Finset.sum_comm, ← hp.2]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨y, hy⟩ := hS.exists_possible i
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun y =>
      if S.menu.law i y = 0 then 0 else p i) (fun z _ => ?_) (Finset.mem_univ y))
    · show p i = if S.menu.law i y = 0 then 0 else p i
      rw [ite_eq_right hy]
    · show 0 ≤ if S.menu.law i z = 0 then 0 else p i
      split_ifs
      · exact le_rfl
      · exact hp.1 i
  one {S} hS := planWeights_of (K := Unit) (q := fun _ => 1) ⟨fun _ => zero_le_one, by simp⟩
    (fun _ => S.menu.ne.some) fun y => by
      rw [Fintype.sum_unique]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  relabel {S T b b'} f g h hb hfg := by
    classical
    obtain ⟨p, hp, h⟩ := h
    refine planWeights_of hp f fun y => ?_
    by_cases h0 : ∃ j, S.menu.law (f j) y ≠ 0
    · obtain ⟨j, hj⟩ := h0
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) ((h (g y)).trans (hfg j y hj).2)
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact hp.1 k
      · exact absurd h2 (hfg k y h1).1
      · exact le_rfl
    · push Not at h0
      rw [Finset.sum_eq_zero fun k _ => ite_eq_left (h0 k)]
      exact hb y
  pair {S T b b'} h h' := by
    classical
    obtain ⟨p, hp, h⟩ := h
    obtain ⟨q, hq, h'⟩ := h'
    refine planWeights_of (S := S.andThen T) (K := S.menu.Opt × T.menu.Opt)
      (q := fun w => p w.1 * q w.2) ⟨fun w => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩
      (fun w => (w.1, fun _ => w.2)) fun z => ?_
    · rw [Fintype.sum_prod_type, ← hp.2]
      refine Finset.sum_congr rfl fun i _ => ?_
      show ∑ j, p i * q j = p i
      rw [← Finset.mul_sum, hq.2, mul_one]
    · refine le_trans (le_of_eq ?_) (mul_le_mul (h z.1) (h' z.2) (Finset.sum_nonneg fun j _ => ?_)
        ((Finset.sum_nonneg fun i _ => ?_).trans (h z.1)))
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        show (if S.menu.law i z.1 * T.menu.law j z.2 = 0 then 0 else p i * q j) = _
        by_cases h1 : S.menu.law i z.1 = 0
        · simp [h1]
        · by_cases h2 : T.menu.law j z.2 = 0
          · simp [h2]
          · simp [h1, h2]
      · split_ifs
        · exact le_rfl
        · exact hq.1 j
      · split_ifs
        · exact le_rfl
        · exact hp.1 i
  split {S T b} hS hT h := by
    classical
    obtain ⟨P, hP, h⟩ := h
    refine ⟨fun y => ∑ w, if S.menu.law w.1 y = 0 then 0 else P w,
      planWeights_of hP Prod.fst fun y => le_rfl, fun y => ?_⟩
    have nn : ∀ w, 0 ≤ if S.menu.law w.1 y = 0 then 0 else P w := fun w => by
      split_ifs
      · exact le_rfl
      · exact hP.1 w
    by_cases m0 : (∑ w, if S.menu.law w.1 y = 0 then 0 else P w) = 0
    · exact Or.inl m0
    have m1 : 0 < ∑ w, if S.menu.law w.1 y = 0 then 0 else P w :=
      lt_of_le_of_ne (Finset.sum_nonneg fun w _ => nn w) (Ne.symm m0)
    refine Or.inr (planWeights_of (K := S.menu.Opt × (S.Out → T.menu.Opt))
      (q := fun w => (if S.menu.law w.1 y = 0 then 0 else P w)
        / ∑ w, if S.menu.law w.1 y = 0 then 0 else P w)
      ⟨fun w => div_nonneg (nn w) m1.le, ?_⟩ (fun w => w.2 y) fun z => ?_)
    · rw [← Finset.sum_div]
      exact div_self m0
    · rw [le_div_iff₀ m1, Finset.sum_mul]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun w _ => ?_)) (h (y, z))
      show _ = if S.menu.law w.1 y * T.menu.law (w.2 y) z = 0 then 0 else P w
      by_cases h1 : S.menu.law w.1 y = 0
      · simp [h1]
      · by_cases h2 : T.menu.law (w.2 y) z = 0
        · simp [h2]
        · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (mul_ne_zero h1 h2),
            div_mul_cancel₀ _ m0]
  join {S T b b' l m} h h' l0 m0 lm := by
    classical
    obtain ⟨p, hp, h⟩ := h
    obtain ⟨q, hq, h'⟩ := h'
    refine ⟨(Sum.elim (fun i => l * p i) fun j => m * q j : S.menu.Opt ⊕ T.menu.Opt → ℝ),
      ⟨fun w => ?_, ?_⟩, fun y => ?_⟩
    · rcases w with i | j
      · exact mul_nonneg l0 (hp.1 i)
      · exact mul_nonneg m0 (hq.1 j)
    · refine (Fintype.sum_sum_type _).trans ?_
      simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hp.2, hq.2, mul_one, lm]
    · refine (Fintype.sum_sum_type _).le.trans ?_
      rcases y with y | y
      · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h y) l0)
        refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun j _ => ite_eq_left rfl)).trans
          (add_zero _)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        show (if S.menu.law i y = 0 then 0 else l * p i) = _
        split_ifs
        · rw [mul_zero]
        · rfl
      · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h' y) m0)
        refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun j _ => ite_eq_left rfl) ?_).trans
          (zero_add _)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        show (if T.menu.law i y = 0 then 0 else m * q i) = _
        split_ifs
        · rw [mul_zero]
        · rfl
  part {S T b} hS hT h := by
    classical
    obtain ⟨P, hP, h⟩ := h
    have P0 : ∀ w : S.menu.Opt ⊕ T.menu.Opt, 0 ≤ P w := hP.1
    have P1 : ∑ i, P (Sum.inl i) + ∑ j, P (Sum.inr j) = 1 :=
      (Fintype.sum_sum_type _).symm.trans hP.2
    refine ⟨∑ i, P (Sum.inl i), ∑ j, P (Sum.inr j), Finset.sum_nonneg fun i _ => P0 _,
      Finset.sum_nonneg fun j _ => P0 _, P1, ?_, ?_⟩
    · rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => P0 (Sum.inl i))
        with h' | h'
      · exact Or.inl h'.symm
      refine Or.inr ⟨fun i => P (Sum.inl i) / ∑ i, P (Sum.inl i),
        ⟨fun i => div_nonneg (P0 _) h'.le, by rw [← Finset.sum_div, div_self h'.ne']⟩, fun y => ?_⟩
      rw [le_div_iff₀ h', Finset.sum_mul]
      refine le_trans (le_of_eq ?_) (h (Sum.inl y))
      refine Eq.trans ?_ (Fintype.sum_sum_type _).symm
      refine ((congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero fun j _ => ite_eq_left rfl)).trans
        (add_zero _)).symm
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      show _ = if S.menu.law i y = 0 then 0 else P (Sum.inl i)
      split_ifs
      · rw [zero_mul]
      · rw [div_mul_cancel₀ _ h'.ne']
    · rcases eq_or_lt_of_le (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => P0 (Sum.inr i))
        with h' | h'
      · exact Or.inl h'.symm
      refine Or.inr ⟨fun i => P (Sum.inr i) / ∑ i, P (Sum.inr i),
        ⟨fun i => div_nonneg (P0 _) h'.le, by rw [← Finset.sum_div, div_self h'.ne']⟩, fun y => ?_⟩
      rw [le_div_iff₀ h', Finset.sum_mul]
      refine le_trans (le_of_eq ?_) (h (Sum.inr y))
      refine Eq.trans ?_ (Fintype.sum_sum_type _).symm
      refine ((congrArg₂ (· + ·) (Finset.sum_eq_zero fun j _ => ite_eq_left rfl) ?_).trans
        (zero_add _)).symm
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      show _ = if T.menu.law i y = 0 then 0 else P (Sum.inr i)
      split_ifs
      · rw [zero_mul]
      · rw [div_mul_cancel₀ _ h'.ne']
  ofLot {C _ γ S b} hγ h := by
    classical
    choose p hp h using h
    obtain ⟨P, hP, key⟩ := exists_table hp
    refine ⟨P, hP, fun w => ?_⟩
    obtain ⟨c, y⟩ := w
    refine le_trans (le_of_eq ?_) (h c y)
    have k := key c fun i => if (S c).menu.law i y = 0 then 0 else 1
    simp only [mul_ite, mul_zero, mul_one] at k
    rw [← k]
    refine Finset.sum_congr rfl fun f _ => ?_
    show (if γ c * (S c).menu.law (f c) y = 0 then 0 else P f) = _
    by_cases h1 : (S c).menu.law (f c) y = 0
    · simp [h1]
    · rw [ite_eq_right h1, ite_eq_right (mul_ne_zero (hγ c).ne' h1)]

end GoalFree

end SafeAgents
