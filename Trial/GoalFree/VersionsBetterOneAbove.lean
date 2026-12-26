import Trial.GoalFree.VersionsBetterOneDraws

/-!
# The better of two situations: only the best plan counts

A list of axioms for goal-free metrics: a change of the outcome that nobody steers does not raise
power, nor does a loss of plans; over two separate matters power adds up; a seen lot is worth the
mean, in bits; and a choice between two situations is worth as much as the better one of them
(`BetterOneAxioms`). This file shows what is left.

* **`betterOne_iff`**: exactly the worth of the best plan, `bestWorth ζ r`, with `ζ ≥ 1` and `r ≥
  0`: how far its law stands out against the volumes, less the price of its mean delay. What the
  choice among plans tells about the outcome does not count.
* `SureValues.le_of_rate`: The main step, if volumes have a price. Many copies of a situation are
  imitated by candidates that are drawn at random; their number costs nothing.
* `SureValues.le_of_plans`: If volumes have no price, the plan may be remembered, and then
  forgotten.
-/

namespace SafeAgents.GoalFree

open Pool

variable {X : Situation → ℝ} {b ρ : ℝ} {S : Situation}

/-! ### Volumes without a price -/

/-- **if volumes have no price, no more counts than the best plan.**

* `X`, `ρ`: the metric and the price of a delay (implicit)
* `h`: `SureValues` holds with `b = 0`
* `hb`: the better of two situations counts
* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (implicit)
* `v`, `d`: their volumes and delays (implicit)
* `hv`, `hd`: the first is positive, the second is not negative
* `m`: a number (implicit)
* `ι`, `[Finite ι]`: the names of the plans, finitely many
* `[Fintype ι]`, `[Nonempty ι]`: their list, for the sums, and that there is at least one
* `P`: the law of the outcomes under each plan

The result says: if a situation with one of the plans only is worth at most `m`, for each plan, then
so is the situation with all of them. -/
theorem SureValues.le_of_plans (h : SureValues X 0 ρ) (hb : AxiomBetterOne X) {Ω : Type}
    [Fintype Ω] {v d : Ω → ℝ} (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y) {m : ℝ} (ι : Type)
    [Finite ι] : ∀ [Fintype ι] [Nonempty ι] (P : ι → Ω → ℝ), (∀ i, IsLaw (P i)) →
      (∀ i, X ⟨Ω, Menu.single (P i), v, d⟩ ≤ m) → X ⟨Ω, ⟨ι, P⟩, v, d⟩ ≤ m := by
  refine Finite.induction_empty_option (P := fun ι => ∀ [Fintype ι] [Nonempty ι]
    (P : ι → Ω → ℝ), (∀ i, IsLaw (P i)) → (∀ i, X ⟨Ω, Menu.single (P i), v, d⟩ ≤ m) →
      X ⟨Ω, ⟨ι, P⟩, v, d⟩ ≤ m) ?_ ?_ ?_ ι
  · intro α β e ih _ _ P hP hm
    let _ := Fintype.ofEquiv β e.symm
    have : Nonempty α := e.nonempty
    refine le_trans ?_ (ih (fun i => P (e i)) (fun i => hP _) fun i => hm _)
    exact h.shared.morePlans Ω v d ⟨β, P⟩ ⟨α, fun i => P (e i)⟩ hv hd hP (fun i => hP (e i))
      (Menu.Sub.within fun i => ⟨e.symm i, congrArg P (e.apply_symm_apply i)⟩)
  · intro _ hn
    exact (not_nonempty_pempty hn).elim
  · intro α _ ih _ _ P hP hm
    rcases isEmpty_or_nonempty α with hα | hα
    · refine le_trans ?_ (hm none)
      refine h.shared.morePlans Ω v d ⟨Option α, P⟩ (Menu.single (P none)) hv hd hP
        (Menu.ok_single (hP none).1 (hP none).2) (Menu.Sub.within fun i => ⟨(), ?_⟩)
      rcases i with _ | i
      exacts [rfl, hα.elim i]
    · have ok1 : (⟨Ω, ⟨α, fun i => P (some i)⟩, v, d⟩ : Situation).Ok := ⟨fun i => hP _, hv, hd⟩
      have ok2 : (⟨Ω, Menu.single (P none), v, d⟩ : Situation).Ok :=
        ⟨Menu.ok_single (hP none).1 (hP none).2, hv, hd⟩
      have half : (0 : ℝ) < 1 / 2 := one_half_pos
      have v' : ∀ y, 0 < 1 / 2 * v y := fun y => mul_pos half (hv y)
      have ok1' : (⟨Ω, ⟨α, fun i => P (some i)⟩, fun y => 1 / 2 * v y, d⟩ : Situation).Ok :=
        ⟨fun i => hP _, v', hd⟩
      have ok2' : (⟨Ω, Menu.single (P none), fun y => 1 / 2 * v y, d⟩ : Situation).Ok :=
        ⟨Menu.ok_single (hP none).1 (hP none).2, v', hd⟩
      have two : ∀ (x x' : Ω → ℝ) z, ∑ y : Ω ⊕ Ω, Sum.elim x x' y
          * mergeBy (Sum.elim id id) y z = x z + x' z := fun x x' z =>
        (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·)
          (sum_mergeBy (Equiv.refl Ω) x z) (sum_mergeBy (Equiv.refl Ω) x' z))
      have le1 : X ⟨Ω, ⟨Option α, P⟩, v, d⟩ ≤
          X ((⟨Ω, ⟨α, fun i => P (some i)⟩, fun y => 1 / 2 * v y, d⟩ : Situation).choice
            ⟨Ω, Menu.single (P none), fun y => 1 / 2 * v y, d⟩) := by
        refine le_of_merge h.shared (ok1'.choice ok2') ⟨hP, hv, hd⟩ (Sum.elim id id)
          (fun z => Eq.symm ((two _ _ z).trans (by ring)))
          (by rintro (y | y) <;> exact le_rfl) fun (i : Option α) => ?_
        rcases i with _ | i
        · exact ⟨Sum.inr (), fun z => Eq.symm ((two (fun _ => 0) (P none) z).trans (zero_add _))⟩
        · exact ⟨Sum.inl i, fun z => Eq.symm ((two (P (some i)) (fun _ => 0) z).trans
            (add_zero _))⟩
      rw [hb _ _ ok1' ok2'] at le1
      have r1 := h.rescale ok1 half
      have r2 := h.rescale ok2 half
      rw [zero_mul, sub_zero] at r1 r2
      refine le1.trans (max_le (r1.le.trans ?_) (r2.le.trans (hm none)))
      exact ih (fun i => P (some i)) (fun i => hP _) fun i => hm _

/-! ### Many copies -/

/-- each outcome of many copies, taken as a sure one, is worth at most as many times the best single
one.

* `X`: the metric (implicit)
* `h`: it meets the shared axioms
* `S`: the situation (implicit)
* `hS`: its laws hold
* `C`: a number (implicit)
* `hC`: each outcome is worth at most `C`
* `n`: the number of copies
* `z`: an outcome of the copies

The result is the bound for each outcome of the copies. -/
theorem copies_outcome_le (h : AxiomsShared X) (hS : S.Ok) {C : ℝ}
    (hC : ∀ y, X (sure (S.vol y) (S.delay y)) ≤ C) (n : ℕ) :
    ∀ z, X (sure ((copies S n).vol z) ((copies S n).delay z)) ≤ n * C := by
  induction n with
  | zero => exact fun _ => (sureWorld_of h).le.trans (by simp)
  | succ n ih =>
    intro (z : (copies S n).Out × S.Out)
    have e := sure_andThen h ((ok_copies hS n).vol z.1) (hS.vol z.2)
      ((ok_copies hS n).delay z.1) (hS.delay z.2)
    refine e.le.trans ((add_le_add (ih z.1) (hC z.2)).trans (le_of_eq ?_))
    push_cast
    ring

/-- **all menus on the outcomes of many copies are worth little per copy.**

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `hb`: the better of two situations counts
* `S`: the situation (implicit)
* `hS`: its laws hold

The result is a number that bounds the worth per copy, from above and below. -/
theorem SureValues.abs_copies_le (h : SureValues X b ρ) (hb : AxiomBetterOne X) (hS : S.Ok) :
    ∃ c, 0 ≤ c ∧ ∀ n (M : Menu (copies S n).Out), M.Ok →
      |X ((copies S n).withMenu M)| ≤ n * c := by
  have := nonempty_out hS.menu
  have V0 : 0 < ∑ y, S.vol y := Finset.sum_pos (fun y _ => hS.vol y) Finset.univ_nonempty
  obtain ⟨V, hV⟩ : ∃ V, b * Real.logb 2 (∑ y, S.vol y) + ρ * ∑ y, S.delay y = V := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, ∑ y, |X (GoalFree.sure (S.vol y) (S.delay y))| = C := ⟨_, rfl⟩
  have C0 : 0 ≤ C := hC ▸ Finset.sum_nonneg fun y _ => abs_nonneg _
  refine ⟨C + |V|, by positivity, fun n M hM => abs_le.2 ⟨?_, ?_⟩⟩
  · have ok := (ok_copies hS n).withMenu hM
    have d : ∀ z, (copies S n).delay z ≤ n * ∑ y, S.delay y := delay_copies_le
      (fun y => Finset.single_le_sum (fun y _ => hS.delay y) (Finset.mem_univ y)) n
    have e : ∑ z, (copies S n).vol z = (∑ y, S.vol y) ^ n :=
      (Finset.sum_congr rfl fun z _ => vol_copies n z).trans (sum_copiesProd _ n)
    have v0 : 0 < ∑ z, (copies S n).vol z := e ▸ pow_pos V0 n
    have d0 : 0 ≤ n * ∑ y, S.delay y :=
      mul_nonneg n.cast_nonneg (Finset.sum_nonneg fun y _ => hS.delay y)
    obtain ⟨i⟩ := M.ne
    have l : X (GoalFree.sure (∑ z, (copies S n).vol z) (n * ∑ y, S.delay y))
        ≤ X ((copies S n).withMenu M) :=
      le_of_merge h.shared ok (ok_sure v0 d0) (fun _ => ())
        (fun z => (sum_mergeBy_unit (copies S n).vol z).symm) d fun _ => ⟨i, fun z =>
          ((sum_mergeBy_unit (M.law i) z).trans (hM i).2).symm⟩
    refine le_trans ?_ l
    rw [h.sure v0 d0, e, Real.logb_pow, show -(b * (n * Real.logb 2 (∑ y, S.vol y)))
      - ρ * (n * ∑ y, S.delay y) = -(n * V) by rw [← hV]; ring]
    exact neg_le_neg (mul_le_mul_of_nonneg_left
      ((le_abs_self V).trans (le_add_of_nonneg_left C0)) n.cast_nonneg)
  · refine le_of_outcomes h.shared hb ((ok_copies hS n).withMenu hM) fun z =>
      (copies_outcome_le h.shared hS (C := C) (fun y => ?_) n z).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg V)) n.cast_nonneg)
    rw [← hC]
    exact (le_abs_self _).trans (Finset.single_le_sum
      (f := fun y => |X (GoalFree.sure (S.vol y) (S.delay y))|) (fun y _ => abs_nonneg _)
      (Finset.mem_univ y))

/-- a measure that is worth `m` at each outcome is worth `n m` at each outcome of `n` copies.

* `S`: the situation (implicit)
* `hS`: its laws hold
* `g`: the measure (implicit)
* `g0`: it is positive
* `b`, `ρ`, `m`: numbers (implicit)
* `hg`: `b log₂ (g / v) - ρ d = m` for each outcome
* `n`: the number of copies
* `z`: an outcome of the copies

The result is the equation for each outcome of the copies. -/
theorem copies_level (hS : S.Ok) {g : S.Out → ℝ} (g0 : ∀ y, 0 < g y) {m : ℝ}
    (hg : ∀ y, b * Real.logb 2 (g y / S.vol y) - ρ * S.delay y = m) (n : ℕ) :
    ∀ z, b * Real.logb 2 (copiesProd S g n z / (copies S n).vol z) - ρ * (copies S n).delay z
      = n * m := by
  induction n with
  | zero =>
    intro z
    show b * Real.logb 2 (1 / 1) - ρ * 0 = ((0 : ℕ) : ℝ) * m
    simp
  | succ n ih =>
    intro (z : (copies S n).Out × S.Out)
    show b * Real.logb 2 (copiesProd S g n z.1 * g z.2 / ((copies S n).vol z.1 * S.vol z.2))
      - ρ * ((copies S n).delay z.1 + S.delay z.2) = _
    rw [mul_div_mul_comm, Real.logb_mul
      (div_pos (copiesProd_pos g0 n z.1) ((ok_copies hS n).vol z.1)).ne'
      (div_pos (g0 z.2) (hS.vol z.2)).ne']
    push_cast
    linear_combination ih z.1 + hg z.2

/-! ### Volumes with a price -/

/-- **a measure that suits the plans.** Where volumes have a price, there is a measure that is worth
`m` at each outcome, and that exceeds the laws of all plans in the long run.

* `S`: the situation (implicit)
* `hS`: its laws hold
* `b`, `ρ`: the prices (implicit)
* `b0`: it is positive, so volumes have a price
* `m`: a number (implicit)
* `hm`: each plan is worth less

The result is the measure `g`, an exponent `θ` and a number `η`: all mean ratios are at most
`2^(-θ η)`. -/
theorem exists_levelMeasure (hS : S.Ok) (b0 : 0 < b) {m : ℝ}
    (hm : ∀ i, lawValue b ρ (S.menu.law i) S.vol S.delay < m) :
    ∃ g : S.Out → ℝ, (∀ y, 0 < g y) ∧
      (∀ y, b * Real.logb 2 (g y / S.vol y) - ρ * S.delay y = m) ∧ ∃ θ η : ℝ, 0 < θ ∧ 0 < η ∧
        ∀ i, ratioMean θ (S.menu.law i) g ≤ 2 ^ (θ * -η) := by
  obtain ⟨x, hx⟩ : ∃ x : S.Out → ℝ, ∀ y, x y = (m + ρ * S.delay y) / b := ⟨_, fun _ => rfl⟩
  have g0 : ∀ y, 0 < S.vol y * 2 ^ x y := fun y =>
    mul_pos (hS.vol y) (Real.rpow_pos_of_pos two_pos _)
  have rel : ∀ i, relEnt (S.menu.law i) (fun y => S.vol y * 2 ^ x y) < 0 := fun i => by
    have e : b * relEnt (S.menu.law i) (fun y => S.vol y * 2 ^ x y)
        = lawValue b ρ (S.menu.law i) S.vol S.delay - m := by
      have one := (hS.menu i).2
      have t : ∀ y, b * (S.menu.law i y * Real.logb 2 (S.menu.law i y / (S.vol y * 2 ^ x y)))
          = b * (S.menu.law i y * Real.logb 2 (S.menu.law i y / S.vol y))
            - ρ * (S.menu.law i y * S.delay y) - S.menu.law i y * m := fun y => by
        rcases ((hS.menu i).1 y).eq_or_lt with h0 | h0
        · rw [← h0]
          ring
        · rw [← div_div, Real.logb_div (div_pos h0 (hS.vol y)).ne'
            (Real.rpow_pos_of_pos two_pos _).ne', Real.logb_rpow two_pos (by norm_num), hx]
          field_simp
          ring
      rw [relEnt, Finset.mul_sum, Finset.sum_congr rfl fun y _ => t y, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, one, one_mul, ← Finset.mul_sum, ← Finset.mul_sum]
      rfl
    have : b * relEnt (S.menu.law i) (fun y => S.vol y * 2 ^ x y) < 0 := by
      rw [e]
      exact sub_neg.2 (hm i)
    by_contra hc
    exact absurd this (not_lt.2 (mul_nonneg b0.le (not_lt.1 hc)))
  refine ⟨_, g0, fun y => ?_, ?_⟩
  · rw [mul_div_cancel_left₀ _ (hS.vol y).ne', Real.logb_rpow two_pos (by norm_num), hx]
    field_simp
    ring
  · obtain ⟨i₁, h1⟩ := Finite.exists_max fun i =>
      relEnt (S.menu.law i) (fun y => S.vol y * 2 ^ x y)
    obtain ⟨η, hη⟩ : ∃ η, -(relEnt (S.menu.law i₁) (fun y => S.vol y * 2 ^ x y)) / 2 = η :=
      ⟨_, rfl⟩
    have η0 : 0 < η := by linarith [rel i₁]
    choose θ θ0 hθ using fun i => exists_ratioMean (hS.menu i) g0 (m := -η)
      (by linarith [h1 i, rel i₁])
    obtain ⟨i, hi⟩ := Finite.exists_min θ
    exact ⟨θ i, η, θ0 i, η0, fun j => hθ j (θ i) (θ0 i) (hi j)⟩

/-- **the main step, if volumes have a price**: no more counts than the best plan.

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `hb`: the better of two situations counts
* `b0`: volumes have a price
* `S`: the situation (implicit)
* `hS`: its laws hold
* `m`: a number (implicit)
* `m0`: it is not negative
* `hm`: each plan is worth less

The result is that the situation is worth at most `m`. -/
theorem SureValues.le_of_rate (h : SureValues X b ρ) (hb : AxiomBetterOne X) (b0 : 0 < b)
    (hS : S.Ok) {m : ℝ} (m0 : 0 ≤ m)
    (hm : ∀ i, lawValue b ρ (S.menu.law i) S.vol S.delay < m) : X S ≤ m := by
  obtain ⟨c, c0, hcB⟩ := h.abs_copies_le hb hS
  obtain ⟨g, g0, hg, θ, η, θ0, η0, hθ⟩ := exists_levelMeasure hS b0 hm
  refine le_of_forall_pos_le_add fun τ' hτ' => ?_
  obtain ⟨τ, hτ, hτ2⟩ : ∃ τ, 0 < τ ∧ 3 * τ = τ' := ⟨τ' / 3, by linarith, by ring⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ, (2 : ℝ) ^ (θ * -η) = e := ⟨_, rfl⟩
  have e0 : 0 < e := he ▸ Real.rpow_pos_of_pos two_pos _
  have e1 : e < 1 := he ▸ Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
  rw [he] at hθ
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one e0.le e1
  -- how rarely the imitation shall fail
  obtain ⟨s, hs, hsc⟩ : ∃ s : ℕ, 1 ≤ s ∧ c / (1 + s) ≤ τ := by
    obtain ⟨s, hs⟩ := exists_nat_ge (c / τ)
    refine ⟨s + 1, Nat.le_add_left 1 s, ?_⟩
    rw [div_le_iff₀ hτ] at hs
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  obtain ⟨K, hK⟩ : ∃ K, b / Real.log 2 + b * Real.logb 2 (4 * (2 * s + 1)) = K := ⟨_, rfl⟩
  -- how many copies are enough
  obtain ⟨n, hn, hen, hen', hnK⟩ :
      ∃ n : ℕ, 1 ≤ n ∧ e ^ n ≤ 1 / 2 ∧ 2 * e ^ n * c ≤ τ ∧ K ≤ τ * n := by
    have l2 := lim.eventually (Iic_mem_nhds (div_pos hτ (by linarith : 0 < 2 * (c + 1))))
    obtain ⟨n, h1, h2, h3, h4⟩ := ((Filter.eventually_ge_atTop 1).and
      ((lim.eventually (Iic_mem_nhds (one_half_pos (α := ℝ)))).and
        (l2.and (Filter.eventually_ge_atTop ⌈K / τ⌉₊)))).exists
    refine ⟨n, h1, h2, ?_, ?_⟩
    · have h3' : e ^ n * (2 * (c + 1)) ≤ τ := (le_div_iff₀ (by linarith)).1 h3
      nlinarith [pow_pos e0 n]
    · rw [mul_comm]
      exact (div_le_iff₀ hτ).1 (Nat.ceil_le.1 h4)
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have okC := ok_copies hS n
  have G0 := copiesProd_pos g0 n
  obtain ⟨A, hA, A2, le1⟩ := h.trimmed_le okC (fun z => (G0 z).le) (pow_pos e0 n) hen (fun i => by
    have t := tail_le (t := 1) (ε := e ^ n) (okC.menu i).1 G0 θ0 one_pos (by
      rw [Real.one_rpow, one_mul]
      exact ratioMean_copies hS g0 e0.le hθ n i)
    simpa only [one_mul] using t) (hcB n)
  obtain ⟨f, f0, fs, le2⟩ := h.below_measure hb (okC.withMenu hA) G0 A2
    (mul_nonneg n0.le m0) (fun z => (copies_level hS g0 hg n z).le) hs
  have a := abs_le.1 (hcB n A hA)
  have s0 : (0 : ℝ) < 1 + s := by positivity
  have le3 : f * X ((copies S n).withMenu A) ≤ n * (c / (1 + s)) := by
    rw [← mul_div_assoc, le_div_iff₀ s0]
    nlinarith [mul_le_mul_of_nonneg_left a.2 f0.le,
      mul_le_mul_of_nonneg_right fs (mul_nonneg n0.le c0)]
  rw [copies_power h.shared hS n] at le1
  refine le_of_mul_le_mul_left ?_ n0
  have h1 := mul_le_mul_of_nonneg_left hsc n0.le
  have h2 := mul_le_mul_of_nonneg_left hen' n0.le
  rw [← hτ2]
  linarith

/-! ### What is left -/

/-- **no more counts than the best plan.**

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `hb`: the better of two situations counts
* `S`: the situation (implicit)
* `hS`: its laws hold
* `m`: a number (implicit)
* `hm`: each plan is worth at most `m`

The result is that the situation is worth at most `m`. -/
theorem SureValues.le_of_lawValue (h : SureValues X b ρ) (hb : AxiomBetterOne X) (hS : S.Ok)
    {m : ℝ} (hm : ∀ i, lawValue b ρ (S.menu.law i) S.vol S.delay ≤ m) : X S ≤ m := by
  rcases h.vol.eq_or_lt with h0 | b0
  · subst h0
    exact h.le_of_plans hb hS.vol hS.delay S.menu.Opt S.menu.law hS.menu fun i =>
      (h.one_plan_le hb (hS.menu i) hS.vol hS.delay).trans (hm i)
  · refine le_of_forall_pos_le_add fun τ hτ => ?_
    -- smaller volumes, so that the bound is not negative
    obtain ⟨c, hc⟩ : ∃ c : ℝ, (2 : ℝ) ^ (-(|m| / b)) = c := ⟨_, rfl⟩
    have c0 : 0 < c := hc ▸ Real.rpow_pos_of_pos two_pos _
    have lc : b * Real.logb 2 c = -|m| := by
      rw [← hc, Real.logb_rpow two_pos (by norm_num)]
      field_simp
    have hS' : (⟨S.Out, S.menu, fun y => c * S.vol y, S.delay⟩ : Situation).Ok :=
      ⟨hS.menu, fun y => mul_pos c0 (hS.vol y), hS.delay⟩
    have le1 := h.le_of_rate hb b0 hS' (m := m + τ + |m|) (by linarith [neg_abs_le m]) fun i => by
      show b * relEnt (S.menu.law i) (fun y => c * S.vol y) - ρ * ∑ y, S.menu.law i y * S.delay y
        < _
      rw [relEnt_share (hS.menu i).2 (fun y hy => absurd hy (hS.vol y).ne') c0.ne', mul_sub, lc]
      have : b * relEnt (S.menu.law i) S.vol - ρ * ∑ y, S.menu.law i y * S.delay y ≤ m := hm i
      linarith
    rw [h.rescale hS c0, lc] at le1
    linarith

/-- the worth of a law and the worth of a plan are the same thing.

* `ζ`, `r`: the exponent and the rate
* `S`: the situation
* `i`: a plan

The result is the equation. -/
theorem planWorth_eq_lawValue (ζ r : ℝ) (S : Situation) (i : S.menu.Opt) :
    planWorth ζ r S i = lawValue (ζ - 1) (ζ * r / Real.log 2) (S.menu.law i) S.vol S.delay :=
  planWorth_eq ζ r S i

/-- **only the best plan counts**: the list with the better of two situations leaves just the worth
of the best plan.

* `X`: a metric

The result says that `X` meets the list exactly if it is `bestWorth ζ r` with some `ζ ≥ 1` and
`r ≥ 0`, on all situations with their laws. -/
theorem betterOne_iff (X : Situation → ℝ) : BetterOneAxioms X ↔ ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧
    ∀ S : Situation, S.Ok → X S = bestWorth ζ r S := by
  constructor
  · intro hX
    obtain ⟨b, ρ, h⟩ := exists_sureValues hX.shared hX.seenLotBits
    have l2 := (Real.log_pos one_lt_two).ne'
    have b1 : (0 : ℝ) < 1 + b := by linarith [h.vol]
    have e1 : 1 + b - 1 = b := by ring
    have e2 : (1 + b) * (ρ * Real.log 2 / (1 + b)) / Real.log 2 = ρ := by
      field_simp
    refine ⟨1 + b, ρ * Real.log 2 / (1 + b), by linarith [h.vol],
      div_nonneg (mul_nonneg h.rate (Real.log_pos one_lt_two).le) b1.le, fun S hS => ?_⟩
    have w : ∀ i, planWorth (1 + b) (ρ * Real.log 2 / (1 + b)) S i
        = lawValue b ρ (S.menu.law i) S.vol S.delay := fun i => by
      rw [planWorth_eq_lawValue, e1, e2]
    refine le_antisymm (h.le_of_lawValue hX.betterOne hS fun i => ?_) (ciSup_le fun i => ?_)
    · rw [← w i]
      exact planWorth_le _ _ S i
    · rw [w i]
      exact h.lawValue_le hS i
  · rintro ⟨ζ, r, hζ, hr, h⟩
    have hY := betterOne_bestWorth hζ hr
    have sh := hY.shared.congr h
    refine ⟨sh.unsteered, sh.morePlans, sh.oneAfterOther, fun C _ γ S h0 h1 hS => ?_,
      fun S T hS hT => ?_⟩
    · rw [h _ (ok_lot h0 h1 hS), hY.seenLotBits C γ S h0 h1 hS]
      exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]
    · rw [h _ (hS.choice hT), h _ hS, h _ hT]
      exact hY.betterOne S T hS hT

end SafeAgents.GoalFree
