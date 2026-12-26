import Trial.GoalFree.NoLotsLevels
import Trial.GoalFree.NoLotsTypes
import SafeAgents.GoalFree.BetweenFirst

/-!
# Prospects without the axiom on seen lots: finitely many plans, and fixed times

**`PointForm.timed_eq`**: two metrics that meet the five axioms and have the same three numbers `c`,
`χ`, `ρ` agree on every prospect with finitely many plans and outcomes and with fixed times. The
bounds from below (`NoLotsTypes.lean`) and from above (`NoLotsLevels.lean`) meet. With
`β = 1 / (χ - c)` and the number of options `u_y` that the outcome `y` would give if it were sure:

* if `β < 1`, then `(2^X)^β` is the greatest value of
  `∑_y u_y^β (∑_a p_a q_a(y)^(β χ / (1 - β)))^(1 - β)` over the laws `p` of the plans
  (`PointForm.lawSum_le`, `PointForm.exists_law_ge`);
* if `β = 1`, then `2^X = ∑_y u_y max_a q_a(y)^χ` (`PointForm.best_le` has the bound from below).
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {X Y : Prospect → ℝ} {c χ ρ β : ℝ} {A Ω : Type} [Fintype A] [Nonempty A] [Fintype Ω]
  {q : A → Ω → ℝ} {v d : Ω → ℝ}

open Classical in
/-- **From below, `β < 1`**: every law of the plans gives a bound.

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Fintype A]`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), finitely many and at
  least one; the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `p`, `hp`: a law on the plans (implicit)
* `β`, `hβ`, `h0`, `h1`: the number `1 / (χ - c)` (implicit), which is less than 1

The result is the inequality. -/
theorem PointForm.lawSum_le (h : PointForm X c χ ρ) (h' : TimedOk q v d) (hβ : β * (χ - c) = 1)
    (h0 : 0 < β) (h1 : β < 1) {p : A → ℝ} (hp : IsLaw p) :
    ∑ y, sureCount c ρ (v y) (d y) ^ β * (∑ a, p a * q a y ^ (β * χ / (1 - β))) ^ (1 - β) ≤
      (2 ^ X (timed q v d)) ^ β := by
  have e0 : 0 < 1 - β := sub_pos.2 h1
  obtain ⟨α, hα⟩ : ∃ α, α = β * χ / (1 - β) := ⟨_, rfl⟩
  have eα : α * (1 - β) = β * χ := by rw [hα, div_mul_cancel₀ _ e0.ne']
  rw [← hα]
  have S0 : ∀ y, 0 ≤ ∑ a, p a * q a y ^ α := fun y =>
    Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (Real.rpow_nonneg (h'.nonneg a y) _)
  refine h.le_of_counts h' hp hβ (fun y => mul_nonneg
    (Real.rpow_nonneg (sureCount_pos (h'.vol y) _).le _) (Real.rpow_nonneg (S0 y) _)) fun n y => ?_
  have u0 : 0 ≤ sureCount c ρ (∏ i, v (y i)) (∑ i, d (y i)) ^ β := Real.rpow_nonneg
    (sureCount_pos (Finset.prod_pos fun i _ => h'.vol _) _).le _
  -- the product of the sums, sorted by counts
  have e1 : ∏ i, ∑ a, p a * q a (y i) ^ α =
      ∑ t ∈ counts A Ω n, fits p t y * (t.map fun x => q x.1 x.2).prod ^ α := by
    rw [Fintype.prod_sum fun (i : Fin n) (a : A) => p a * q a (y i) ^ α,
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := counts A Ω n)
        (g := fun a : Fin n → A => pairs a y) fun a _ => mem_counts a y]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [fits, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs with ha
    · rw [Finset.prod_mul_distrib, Real.finsetProd_rpow _ _ (fun i _ => h'.nonneg _ _),
        ← prod_pairs q, ha]
    · rw [zero_mul]
  have w0 : ∀ t ∈ counts A Ω n, 0 ≤ (t.map fun x => q x.1 x.2).prod := fun t ht => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 ht
    rw [prod_pairs q]
    exact Finset.prod_nonneg fun i _ => h'.nonneg _ _
  rw [Finset.prod_mul_distrib,
    Real.finsetProd_rpow _ _ (fun i _ => (sureCount_pos (h'.vol _) _).le),
    Real.finsetProd_rpow _ _ (fun i _ => S0 _), sureCount_prod _ (fun i => h'.vol _), e1]
  have e2 : (∑ t ∈ counts A Ω n, fits p t y * (t.map fun x => q x.1 x.2).prod ^ α) ^ (1 - β) ≤
      ∑ t ∈ counts A Ω n, (if 0 < fits p t y then fits p t y ^ (1 - β) *
        (t.map fun x => q x.1 x.2).prod ^ (β * χ) else 0) := by
    rw [← Finset.sum_coe_sort (counts A Ω n), ← Finset.sum_coe_sort (counts A Ω n)]
    refine (rpow_sum_le_sum Finset.univ (fun t : counts A Ω n => mul_nonneg (fits_nonneg hp.1 y)
      (Real.rpow_nonneg (w0 t.1 t.2) _)) e0 (by linarith)).trans
        (Finset.sum_le_sum fun t _ => ?_)
    rw [Real.mul_rpow (fits_nonneg hp.1 y) (Real.rpow_nonneg (w0 t.1 t.2) _),
      ← Real.rpow_mul (w0 t.1 t.2), eα]
    split_ifs with hf
    · exact le_rfl
    · rw [le_antisymm (not_lt.1 hf) (fits_nonneg hp.1 y), Real.zero_rpow e0.ne', zero_mul]
  refine (mul_le_mul_of_nonneg_left e2 u0).trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs
  · ring
  · rw [mul_zero]

open Classical in
/-- **From below, `β = 1`**: for each outcome a plan of its own.

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Fintype A]`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), finitely many and at
  least one; the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `hχ`: `β` is 1
* `b`: the plan for each outcome

The result is the inequality. -/
theorem PointForm.best_le (h : PointForm X c χ ρ) (h' : TimedOk q v d) (hχ : χ = 1 + c)
    (b : Ω → A) :
    ∑ y, sureCount c ρ (v y) (d y) * q (b y) y ^ χ ≤ 2 ^ X (timed q v d) := by
  have N0 : (0 : ℝ) < (Fintype.card A : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hp : IsLaw fun _ : A => (Fintype.card A : ℝ)⁻¹ := ⟨fun _ => N0.le, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (inv_pos.1 N0).ne']⟩
  have key := h.le_of_counts h' hp (β := 1) (by rw [hχ]; ring)
    (m := fun y => sureCount c ρ (v y) (d y) * q (b y) y ^ χ)
    (fun y => mul_nonneg (sureCount_pos (h'.vol y) _).le (Real.rpow_nonneg (h'.nonneg _ _) _))
    fun n y => ?_
  · rwa [Real.rpow_one] at key
  have f0 : 0 < fits (fun _ : A => (Fintype.card A : ℝ)⁻¹) (pairs (b ∘ y) y) y := by
    refine Finset.sum_pos' (fun a _ => ?_) ⟨b ∘ y, Finset.mem_univ _, ?_⟩
    · split_ifs
      exacts [Finset.prod_nonneg fun i _ => N0.le, le_rfl]
    · rw [ite_eq_left rfl]
      exact Finset.prod_pos fun i _ => N0
  refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun t ht => ?_) (mem_counts (b ∘ y) y))
  · rw [ite_eq_left f0, sub_self, Real.rpow_zero, one_mul, Real.rpow_one, one_mul, prod_pairs q,
      ← sureCount_prod _ (fun i => h'.vol _), Finset.prod_mul_distrib,
      Real.finsetProd_rpow _ _ (fun i _ => h'.nonneg _ _)]
    rfl
  · split_ifs
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 ht
      rw [prod_pairs q]
      exact mul_nonneg (Real.rpow_nonneg (fits_nonneg hp.1 y) _) (mul_nonneg (Real.rpow_nonneg
        (sureCount_pos (Finset.prod_pos fun i _ => h'.vol _) _).le _) (Real.rpow_nonneg
          (Finset.prod_nonneg fun i _ => h'.nonneg _ _) _))
    · exact le_rfl

/-! ### The best law of the plans gives the bound from above -/

omit [Nonempty A] in
/-- for finitely many plans and outcomes one number of doublings is enough.

* `A`, `Ω`, `[Fintype A]`, `[Fintype Ω]`: the plans (implicit), finitely many; the outcomes
  (implicit), finitely many
* `q`: the chance of each outcome under each plan (implicit)
* `g`, `g0`: a bound for each outcome (implicit), not negative
* `hg`: it is positive where some plan can bring about the outcome

The result has the number. -/
theorem exists_top {g : Ω → ℝ} (g0 : ∀ y, 0 ≤ g y) (hg : ∀ a y, 0 < q a y → 0 < g y) :
    ∃ J : ℕ, ∀ a y, q a y ≤ 2 ^ J * g y := by
  have one : ∀ x : A × Ω, ∃ j : ℕ, q x.1 x.2 ≤ 2 ^ j * g x.2 := fun x => by
    rcases le_or_gt (q x.1 x.2) 0 with hx | hx
    · exact ⟨0, hx.trans (mul_nonneg (pow_nonneg two_pos.le _) (g0 _))⟩
    · have g1 := hg _ _ hx
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (q x.1 x.2 / g x.2) one_lt_two
      exact ⟨j, ((div_lt_iff₀ g1).1 hj).le⟩
  choose j hj using one
  refine ⟨Finset.univ.sup j, fun a y => (hj (a, y)).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ one_le_two (Finset.le_sup (Finset.mem_univ (a, y)))) (g0 y))⟩

omit [Nonempty A] in
/-- some law of the plans makes the sum of `PointForm.lawSum_le` greatest.

* `A`, `Ω`, `[Fintype A]`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), finitely many and at
  least one; the outcomes (implicit), finitely many
* `β`, `h1`: a number less than 1 (implicit)
* `w`: the weights of the outcomes
* `K`: a number for each plan and outcome (implicit)

The result has the law. -/
theorem exists_bestLaw [Nonempty A] (w : Ω → ℝ) {K : A → Ω → ℝ} (h1 : β < 1) :
    ∃ p : A → ℝ, IsLaw p ∧ ∀ p', IsLaw p' → ∑ y, w y * (∑ a, p' a * K a y) ^ (1 - β) ≤
      ∑ y, w y * (∑ a, p a * K a y) ^ (1 - β) := by
  classical
  have hcomp : IsCompact {p : A → ℝ | IsLaw p} := by
    refine (isCompact_univ_pi fun _ : A => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
      ?_ fun p hp a _ => ⟨hp.1 a, hp.2 ▸ Finset.single_le_sum (fun a _ => hp.1 a)
        (Finset.mem_univ a)⟩
    have e : {p : A → ℝ | IsLaw p} = (⋂ a, {p | 0 ≤ p a}) ∩ {p | ∑ a, p a = 1} := by
      ext p
      simp [IsLaw]
    rw [e]
    exact (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_finsetSum _ fun a _ => continuous_apply a) continuous_const)
  have hne : {p : A → ℝ | IsLaw p}.Nonempty :=
    ⟨fun a => if a = Classical.arbitrary A then 1 else 0, fun a => by
      show (0 : ℝ) ≤ if a = Classical.arbitrary A then 1 else 0
      split_ifs <;> norm_num, by simp⟩
  have hcont : ContinuousOn (fun p : A → ℝ => ∑ y, w y * (∑ a, p a * K a y) ^ (1 - β))
      {p : A → ℝ | IsLaw p} := by
    refine (continuous_finsetSum _ fun y _ => continuous_const.mul ?_).continuousOn
    exact (continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const).rpow_const
      fun _ => Or.inr (sub_pos.2 h1).le
  obtain ⟨p, hp, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨p, hp, fun p' hp' => hmax hp'⟩

/-- **From above, `β < 1`**: for the best law of the plans the sum is also a bound from above, for
every metric with these numbers. The bound `g` on the chances (`GoalFree.Cert`) comes from the
condition that no other law is better.

* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `A`, `Ω`, `[Fintype A]`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), finitely many and at
  least one; the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `β`, `hβ`, `h0`, `h1`: the number `1 / (χ - c)` (implicit), which is less than 1
* `c0`: more volume does not raise power

The result has the law and, for each such metric, the inequality. -/
theorem PointForm.exists_law_ge (h' : TimedOk q v d) (hβ : β * (χ - c) = 1) (h0 : 0 < β)
    (h1 : β < 1) (c0 : 0 ≤ c) : ∃ p : A → ℝ, IsLaw p ∧ ∀ X, PointForm X c χ ρ →
      2 ^ X (timed q v d) ≤ (∑ y, sureCount c ρ (v y) (d y) ^ β *
        (∑ a, p a * q a y ^ (β * χ / (1 - β))) ^ (1 - β)) ^ (1 / β) := by
  have e0 : 0 < 1 - β := sub_pos.2 h1
  have c1 : 0 < 1 + c := by linarith
  have bχ : β * χ = 1 + β * c := by linear_combination hβ
  obtain ⟨α, hα⟩ : ∃ α, α = β * χ / (1 - β) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = β * (1 + c) / (1 - β) := ⟨_, rfl⟩
  have θ0 : 0 < θ := hθ ▸ div_pos (mul_pos h0 c1) e0
  have αθ : α = 1 + θ := by
    rw [hα, hθ, bχ]
    field_simp
    ring
  have α0 : 0 < α := by linarith
  have θc : θ * (χ - (1 + c)) = 1 + c := by
    rw [hθ, div_mul_eq_mul_div, div_eq_iff e0.ne']
    linear_combination (1 + c) * hβ
  have ex1 : 1 / θ * (1 + c) = (1 - β) / β := by
    rw [hθ]
    field_simp
  rw [← hα]
  obtain ⟨w, hw⟩ : ∃ w : Ω → ℝ, ∀ y, w y = sureCount c ρ (v y) (d y) ^ β := ⟨_, fun _ => rfl⟩
  have u0 : ∀ y, 0 < sureCount c ρ (v y) (d y) := fun y => sureCount_pos (h'.vol y) _
  have w0 : ∀ y, 0 < w y := fun y => hw y ▸ Real.rpow_pos_of_pos (u0 y) _
  simp only [← hw]
  obtain ⟨p, hp, hmax⟩ := exists_bestLaw (A := A) w (K := fun a y => q a y ^ α) h1
  have K0 : ∀ a y, 0 ≤ q a y ^ α := fun a y => Real.rpow_nonneg (h'.nonneg a y) _
  have first := fun a => power_sum_first h0 h1 w0 (A := fun a y => q a y ^ α) K0 hp hmax a
  refine ⟨p, hp, fun X h => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S : Ω → ℝ, ∀ y, S y = ∑ a, p a * q a y ^ α := ⟨_, fun _ => rfl⟩
  simp only [← hS] at first ⊢
  have S0 : ∀ y, 0 ≤ S y := fun y =>
    hS y ▸ Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (K0 a y)
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ y, w y * S y ^ (1 - β) := ⟨_, rfl⟩
  rw [← hm] at first ⊢
  have qS : ∀ a y, 0 < q a y → 0 < S y := fun a y hy => (S0 y).lt_of_ne fun h2 =>
    (Real.rpow_pos_of_pos hy α).ne' ((first a).1 y h2.symm)
  have m0 : 0 < m := by
    obtain ⟨a, y, hy⟩ := h'.some
    rw [hm]
    exact Finset.sum_pos' (fun z _ => mul_nonneg (w0 z).le (Real.rpow_nonneg (S0 z) _))
      ⟨y, Finset.mem_univ y, mul_pos (w0 y) (Real.rpow_pos_of_pos (qS a y hy) _)⟩
  -- the bound on the chances
  obtain ⟨g, hg⟩ : ∃ g : Ω → ℝ, ∀ y, g y = (m * (w y)⁻¹ * S y ^ β) ^ (1 / θ) := ⟨_, fun _ => rfl⟩
  have b0 : ∀ y, 0 ≤ m * (w y)⁻¹ * S y ^ β := fun y =>
    mul_nonneg (mul_nonneg m0.le (inv_nonneg.2 (w0 y).le)) (Real.rpow_nonneg (S0 y) _)
  have g0 : ∀ y, 0 ≤ g y := fun y => hg y ▸ Real.rpow_nonneg (b0 y) _
  have gpos : ∀ y, 0 < S y → 0 < g y := fun y hy => hg y ▸ Real.rpow_pos_of_pos
    (mul_pos (mul_pos m0 (inv_pos.2 (w0 y))) (Real.rpow_pos_of_pos hy _)) _
  have gθ : ∀ y, g y ^ θ = m * (w y)⁻¹ * S y ^ β := fun y => by
    rw [hg, ← Real.rpow_mul (b0 y), one_div_mul_cancel θ0.ne', Real.rpow_one]
  obtain ⟨J, hJ⟩ := exists_top g0 fun a y hy => gpos y (qS a y hy)
  have cert : Cert θ J q g := ⟨g0, hJ, fun a => by
    have e : ∀ y, q a y * (q a y / g y) ^ θ = (w y * (q a y ^ α * S y ^ (-β))) / m := fun y => by
      rcases (h'.nonneg a y).eq_or_lt with h2 | h2
      · rw [← h2, zero_mul, Real.zero_rpow α0.ne', zero_mul, mul_zero, zero_div]
      · have s0 := qS a y h2
        rw [Real.div_rpow h2.le (g0 y), gθ, αθ, Real.rpow_add h2, Real.rpow_one,
          Real.rpow_neg s0.le]
        have := (Real.rpow_pos_of_pos s0 β).ne'
        have := (w0 y).ne'
        field_simp
    rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.sum_div, div_le_one₀ m0]
    exact (first a).2⟩
  refine (h.le_of_cert h' cert (fun _ => θc) θ0.le).trans (le_of_eq ?_)
  have e : ∀ y, g y ^ (1 + c) * sureCount c ρ (v y) (d y) =
      m ^ ((1 - β) / β) * (w y * S y ^ (1 - β)) := fun y => by
    have r0 : 0 < (1 - β) / β := div_pos e0 h0
    have e3 : β * ((1 - β) / β) = 1 - β := mul_div_cancel₀ _ h0.ne'
    have e4 : ((w y)⁻¹) ^ ((1 - β) / β) * sureCount c ρ (v y) (d y) = w y := by
      rw [hw, ← Real.rpow_neg (u0 y).le, ← Real.rpow_mul (u0 y).le, neg_mul, e3]
      nth_rewrite 2 [← Real.rpow_one (sureCount c ρ (v y) (d y))]
      rw [← Real.rpow_add (u0 y)]
      congr 1
      ring
    rw [hg, ← Real.rpow_mul (b0 y), ex1, Real.mul_rpow (mul_nonneg m0.le (inv_nonneg.2 (w0 y).le))
      (Real.rpow_nonneg (S0 y) _), Real.mul_rpow m0.le (inv_nonneg.2 (w0 y).le),
      ← Real.rpow_mul (S0 y), e3]
    linear_combination (m ^ ((1 - β) / β) * S y ^ (1 - β)) * e4
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, ← hm]
  nth_rewrite 2 [← Real.rpow_one m]
  rw [← Real.rpow_add m0]
  congr 1
  field_simp
  ring

/-- two metrics with the same numbers, on finitely many plans and outcomes with fixed times: one is
at most the other.

* `X`: the metric, in bits (implicit)
* `Y`: a second metric (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `h2`: `Y` meets them and has the same numbers
* `A`, `Ω`, `[Fintype A]`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), finitely many and at
  least one; the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)

The result is the inequality. -/
theorem PointForm.timed_le_other (h : PointForm X c χ ρ) (h2 : PointForm Y c χ ρ)
    (h' : TimedOk q v d) : X (timed q v d) ≤ Y (timed q v d) := by
  have g1 : 1 ≤ χ - c := by linarith [h.chance]
  have g0 : 0 < χ - c := one_pos.trans_le g1
  refine (Real.rpow_le_rpow_left_iff one_lt_two).1 ?_
  rcases g1.eq_or_lt with h1 | h1
  · -- `β = 1`
    have hχ : χ = 1 + c := by linarith
    choose b hb using fun y => Finite.exists_max fun a => q a y
    have cert : Cert 0 0 q fun y => q (b y) y := ⟨fun y => h'.nonneg _ _, fun a y => by
      simpa using hb y a, fun a => by simpa using h'.total a⟩
    refine (h.le_of_cert h' cert (fun hn => absurd hn (lt_irrefl 0)) le_rfl).trans ?_
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_)) (h2.best_le h' hχ b)
    rw [hχ, mul_comm]
  · obtain ⟨β, hβ⟩ : ∃ β, β = 1 / (χ - c) := ⟨_, rfl⟩
    have b0 : 0 < β := hβ ▸ one_div_pos.2 g0
    have b1 : β < 1 := hβ ▸ (div_lt_one g0).2 h1
    have eβ : β * (χ - c) = 1 := by rw [hβ, one_div_mul_cancel g0.ne']
    obtain ⟨p, hp, le⟩ := PointForm.exists_law_ge (ρ := ρ) h' eβ b0 b1 h.vol
    refine (le X h).trans ?_
    have low := h2.lawSum_le h' eβ b0 b1 hp
    have F0 : (0 : ℝ) ≤ 2 ^ Y (timed q v d) := Real.rpow_nonneg two_pos.le _
    refine (Real.rpow_le_rpow ?_ low (one_div_pos.2 b0).le).trans (le_of_eq ?_)
    · exact Finset.sum_nonneg fun y _ => mul_nonneg (Real.rpow_nonneg
        (sureCount_pos (h'.vol y) _).le _) (Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
          mul_nonneg (hp.1 a) (Real.rpow_nonneg (h'.nonneg a y) _)) _)
    · rw [← Real.rpow_mul F0, mul_one_div_cancel b0.ne', Real.rpow_one]

/-- **Two metrics with the same numbers agree on finitely many plans and outcomes with fixed
times.**

* `X`: the metric, in bits (implicit)
* `Y`: a second metric (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `h2`: `Y` meets them and has the same numbers
* `A`, `Ω`, `[Fintype A]`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), finitely many and at
  least one; the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)

The result is the equation. -/
theorem PointForm.timed_eq (h : PointForm X c χ ρ) (h2 : PointForm Y c χ ρ)
    (h' : TimedOk q v d) : X (timed q v d) = Y (timed q v d) :=
  (h.timed_le_other h2 h').antisymm (h2.timed_le_other h h')

end GoalFree

end SafeAgents
