import Trial.Rules.EndlessSelfReferentialMoveLaws
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quantitative scalar theory for the level-reading move law

This file develops the scalar algebra and the value-iteration theory for the
self-referential scalar map `selfRoomMap` of
`Trial/Rules/EndlessSelfReferentialMoveLaws.lean`.

It is deliberately independent of the concrete `Coupled` bridge: the results here
concern the scalar fixed-point equation

  `w = selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v w`

and the convergence of the natural value iteration `w_{n+1} = f w_n` with an explicit
geometric error bound.  The two main new facts are

* `eq_mixedLowStep_iff_eq_roomValueMap`: for unit discount rate the mixed low step is
  equivalent to the room value map, which is the algebraic form of the scalar equation;
* `dist_iterate_fixed_le` and `tendsto_iterate_fixed`: contractive iteration converges to
  the fixed point at an explicit geometric rate `K^n`.
-/

namespace SafeAgents.OpenHier.LevelReadingIteration

open SafeAgents
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.EndlessRoomDifferent
open SafeAgents.OpenHier.SelfReferential
open Set Filter Topology Function

/-! ### Scalar algebra of the fixed-point equation -/

/-- With unit discount rate the staying exponent is `1 - expFactor 1 d`. -/
theorem stayExp_one_eq (d : ℝ) : stayExp 1 d = 1 - expFactor 1 d := by
  simp [stayExp]

/-- The denominator of the room value map is nonzero for a convex combination of
discounts bounded by one. -/
theorem two_sub_mixedDiscount_ne_zero {q e₁ e₂ : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1) :
    2 - mixedDiscount q e₁ e₂ ≠ 0 := by
  have hle := mixedDiscount_le_one hq he₁ he₂
  linarith

/-- The algebraic core of the scalar fixed-point equation: clearing the denominator of
`roomValueMap` turns `w = mixedLowStep` into `w = roomValueMap`. -/
theorem two_sub_mul_sub_roomValueMap {q d₁ d₂ d₀ v w : ℝ}
    (hne : 2 - mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂) ≠ 0) :
    (2 - mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂)) *
        (w - roomValueMap (expFactor 1 d₀) v
          (mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂)))
      = 2 * w - 2 * mixedLowStep q d₁ d₂ d₀ v w := by
  have hne' : 2 - (q * expFactor 1 d₁ + (1 - q) * expFactor 1 d₂) ≠ 0 := by
    simpa [mixedDiscount] using hne
  simp only [roomValueMap, mixedLowStep, mixedDiscount, stayExp_one_eq]
  field_simp
  ring

/-- For unit discount rate, the mixed low step fixed-point equation is exactly the room
value fixed-point equation. -/
theorem eq_mixedLowStep_iff_eq_roomValueMap {q d₁ d₂ d₀ v w : ℝ}
    (hne : 2 - mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂) ≠ 0) :
    w = mixedLowStep q d₁ d₂ d₀ v w ↔
      w = roomValueMap (expFactor 1 d₀) v
        (mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂)) := by
  have hid := two_sub_mul_sub_roomValueMap (q := q) (d₁ := d₁) (d₂ := d₂)
    (d₀ := d₀) (v := v) (w := w) hne
  constructor
  · intro h
    have hz : (2 - mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂)) *
        (w - roomValueMap (expFactor 1 d₀) v
          (mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂))) = 0 := by
      rw [hid]
      linarith
    have hw : w - roomValueMap (expFactor 1 d₀) v
        (mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂)) = 0 :=
      (mul_eq_zero.mp hz).resolve_left hne
    linarith
  · intro h
    have hz : 2 * w - 2 * mixedLowStep q d₁ d₂ d₀ v w = 0 := by
      rw [← hid, h]
      ring
    linarith

/-- The scalar self-map with a constant mixture weight `q`. -/
theorem selfRoomMap_const (q e₀ e₁ e₂ v w : ℝ) :
    selfRoomMap (fun _ => q) e₀ e₁ e₂ v w =
      roomValueMap e₀ v (mixedDiscount q e₁ e₂) := rfl

/-- The scalar fixed-point equation for `selfRoomMap` is equivalent to the mixed low-step
equation at the weight `q = φ (levelL 1 w)`. -/
theorem isFixedPt_selfRoomMap_iff_mixedLowStep {φ : ℝ → ℝ} {d₁ d₂ d₀ v w q : ℝ}
    (hq : q = φ (levelL 1 w))
    (hne : 2 - mixedDiscount q (expFactor 1 d₁) (expFactor 1 d₂) ≠ 0) :
    IsFixedPt (selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v) w ↔
      w = mixedLowStep q d₁ d₂ d₀ v w := by
  have hiff := eq_mixedLowStep_iff_eq_roomValueMap (q := q) (d₁ := d₁) (d₂ := d₂)
    (d₀ := d₀) (v := v) (w := w) hne
  show selfRoomMap φ (expFactor 1 d₀) (expFactor 1 d₁) (expFactor 1 d₂) v w = w ↔
    w = mixedLowStep q d₁ d₂ d₀ v w
  unfold selfRoomMap levelDiscount
  rw [← hq]
  exact eq_comm.trans hiff.symm

/-- A fixed point of the constant-weight scalar map is the explicit room value. -/
theorem fixedPoint_const_selfRoomMap (q e₀ e₁ e₂ v : ℝ) :
    IsFixedPt (selfRoomMap (fun _ => q) e₀ e₁ e₂ v)
      (roomValueMap e₀ v (mixedDiscount q e₁ e₂)) := by
  rw [IsFixedPt, selfRoomMap_const]

/-! ### Contractive value iteration -/

section Iteration

variable {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ}

/-- Every iterate of a map that maps `s` into itself stays in `s`. -/
theorem iterate_mem_of_mapsTo (hmaps : MapsTo f s s) {x : ℝ} (hx : x ∈ s) (n : ℕ) :
    f^[n] x ∈ s :=
  hmaps.iterate n hx

/-- A contraction on `s` contracts all iterates with the explicit rate `K^n`. -/
theorem dist_iterate_le (hK0 : 0 ≤ K) (hmaps : MapsTo f s s)
    (hcontract : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (n : ℕ) :
    dist (f^[n] x) (f^[n] y) ≤ K ^ n * dist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hx' : f^[n] x ∈ s := iterate_mem_of_mapsTo hmaps hx n
      have hy' : f^[n] y ∈ s := iterate_mem_of_mapsTo hmaps hy n
      calc
        dist (f (f^[n] x)) (f (f^[n] y))
            ≤ K * dist (f^[n] x) (f^[n] y) := hcontract _ hx' _ hy'
        _ ≤ K * (K ^ n * dist x y) := mul_le_mul_of_nonneg_left ih hK0
        _ = K ^ (n + 1) * dist x y := by ring

/-- Distance from the `n`-th iterate to a fixed point is at most `K^n` times the initial
distance. -/
theorem dist_iterate_fixed_le (hK0 : 0 ≤ K) (hmaps : MapsTo f s s)
    (hcontract : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y)
    {x wstar : ℝ} (hx : x ∈ s) (hws : wstar ∈ s)
    (hfix : IsFixedPt f wstar) (n : ℕ) :
    dist (f^[n] x) wstar ≤ K ^ n * dist x wstar := by
  have hiter : f^[n] wstar = wstar := Function.iterate_fixed hfix.eq n
  calc
    dist (f^[n] x) wstar = dist (f^[n] x) (f^[n] wstar) := by rw [hiter]
    _ ≤ K ^ n * dist x wstar :=
      dist_iterate_le hK0 hmaps hcontract hx hws n

/-- **Convergence of contractive value iteration**: the iterates of any starting point in
`s` converge to a fixed point in `s` with geometric error bound `K^n`. -/
theorem tendsto_iterate_fixed (hK0 : 0 ≤ K) (hK1 : K < 1) (hmaps : MapsTo f s s)
    (hcontract : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y)
    {x wstar : ℝ} (hx : x ∈ s) (hws : wstar ∈ s)
    (hfix : IsFixedPt f wstar) :
    Tendsto (fun n : ℕ => f^[n] x) atTop (𝓝 wstar) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => K ^ n * dist x wstar) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).mul_const (dist x wstar)
  exact squeeze_zero (fun n => dist_nonneg)
    (fun n => dist_iterate_fixed_le hK0 hmaps hcontract hx hws hfix n) hlim

/-- The Cauchy-type bound for two iterates at different times. -/
theorem dist_iterate_sub_iterate_le (hK0 : 0 ≤ K) (hmaps : MapsTo f s s)
    (hcontract : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y)
    {x : ℝ} (hx : x ∈ s) (m n : ℕ) :
    dist (f^[m + n] x) (f^[m] x) ≤ K ^ m * dist (f^[n] x) x := by
  rw [Function.iterate_add_apply]
  exact dist_iterate_le hK0 hmaps hcontract
    (iterate_mem_of_mapsTo hmaps hx n) hx m

/-- **A posteriori error bound**: the distance from a starting point to a fixed point is at
most `dist x (f x) / (1 - K)`. -/
theorem dist_fixed_le_div (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y)
    {x wstar : ℝ} (hx : x ∈ s) (hws : wstar ∈ s)
    (hfix : IsFixedPt f wstar) :
    dist x wstar ≤ dist x (f x) / (1 - K) := by
  have hf : f wstar = wstar := hfix.eq
  have h1 : dist (f x) wstar ≤ K * dist x wstar := by
    calc
      dist (f x) wstar = dist (f x) (f wstar) := by rw [hf]
      _ ≤ K * dist x wstar := hcontract x hx wstar hws
  have htri : dist x wstar ≤ dist x (f x) + dist (f x) wstar := dist_triangle _ _ _
  have hpos : 0 < 1 - K := sub_pos.2 hK1
  rw [le_div_iff₀ hpos]
  nlinarith [dist_nonneg (x := x) (y := f x), htri, h1]

/-- The **a posteriori bound for iterates**: the `n`-th iterate is within
`K^n * dist x (f x) / (1 - K)` of the fixed point. -/
theorem dist_iterate_fixed_le_div (hK0 : 0 ≤ K) (hK1 : K < 1) (hmaps : MapsTo f s s)
    (hcontract : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist x y)
    {x wstar : ℝ} (hx : x ∈ s) (hws : wstar ∈ s)
    (hfix : IsFixedPt f wstar) (n : ℕ) :
    dist (f^[n] x) wstar ≤ K ^ n * dist x (f x) / (1 - K) := by
  calc
    dist (f^[n] x) wstar ≤ K ^ n * dist x wstar :=
      dist_iterate_fixed_le hK0 hmaps hcontract hx hws hfix n
    _ ≤ K ^ n * (dist x (f x) / (1 - K)) :=
      mul_le_mul_of_nonneg_left
        (dist_fixed_le_div hK0 hK1 hcontract hx hws hfix) (pow_nonneg hK0 n)
    _ = K ^ n * dist x (f x) / (1 - K) := by ring

end Iteration

/-! ### The self-referential map on the invariant interval -/

/-- The self-referential scalar map maps `[min 1 v, max 1 v]` into itself whenever the
mixture weights are probabilities and the discounts are in `(0,1]`. -/
theorem mapsTo_selfRoomMap_Icc {φ : ℝ → ℝ} (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {e₀ e₁ e₂ v : ℝ} (hv : 0 < v)
    (he₀0 : 0 < e₀) (he₀1 : e₀ ≤ 1)
    (he₁0 : 0 < e₁) (he₁1 : e₁ ≤ 1)
    (he₂0 : 0 < e₂) (he₂1 : e₂ ≤ 1) :
    MapsTo (selfRoomMap φ e₀ e₁ e₂ v) (Icc (min 1 v) (max 1 v))
      (Icc (min 1 v) (max 1 v)) := by
  intro w _
  unfold selfRoomMap
  exact roomValueMap_mem_Icc hv he₀0 he₀1
    (levelDiscount_pos (w := w) hφ he₁0 he₂0)
    (levelDiscount_le_one (w := w) hφ he₁1 he₂1)

/-- **Convergence of the self-referential value iteration.**  Under a contraction
hypothesis on the invariant interval, iteration from any point of the interval converges
to any fixed point in the interval, with geometric bound `K^n`. -/
theorem selfRoomMap_iterate_tendsto_fixedPoint {φ : ℝ → ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {e₀ e₁ e₂ v : ℝ} (hv : 0 < v)
    (he₀0 : 0 < e₀) (he₀1 : e₀ ≤ 1)
    (he₁0 : 0 < e₁) (he₁1 : e₁ ≤ 1)
    (he₂0 : 0 < e₂) (he₂1 : e₂ ≤ 1)
    {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ x ∈ Icc (min 1 v) (max 1 v),
      ∀ y ∈ Icc (min 1 v) (max 1 v),
        dist (selfRoomMap φ e₀ e₁ e₂ v x) (selfRoomMap φ e₀ e₁ e₂ v y) ≤
          K * dist x y)
    {w₀ wstar : ℝ} (hw₀ : w₀ ∈ Icc (min 1 v) (max 1 v))
    (hws : wstar ∈ Icc (min 1 v) (max 1 v))
    (hfix : IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) wstar) :
    Tendsto (fun n : ℕ => (selfRoomMap φ e₀ e₁ e₂ v)^[n] w₀) atTop (𝓝 wstar) :=
  tendsto_iterate_fixed hK0 hK1
    (mapsTo_selfRoomMap_Icc hφ hv he₀0 he₀1 he₁0 he₁1 he₂0 he₂1)
    hcontract hw₀ hws hfix

/-- **Existence and uniqueness of the scalar fixed point** under a contraction hypothesis
on the invariant interval. -/
theorem selfRoomMap_existsUnique_fixedPoint {φ : ℝ → ℝ} (hφc : Continuous φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {e₀ e₁ e₂ v : ℝ} (hv : 0 < v)
    (he₀0 : 0 < e₀) (he₀1 : e₀ ≤ 1)
    (he₁0 : 0 < e₁) (he₁1 : e₁ ≤ 1)
    (he₂0 : 0 < e₂) (he₂1 : e₂ ≤ 1)
    {K : ℝ} (hK0 : 0 ≤ K) (hK1 : K < 1)
    (hcontract : ∀ x ∈ Icc (min 1 v) (max 1 v),
      ∀ y ∈ Icc (min 1 v) (max 1 v),
        dist (selfRoomMap φ e₀ e₁ e₂ v x) (selfRoomMap φ e₀ e₁ e₂ v y) ≤
          K * dist x y) :
    ∃! w, w ∈ Icc (min 1 v) (max 1 v) ∧
      IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) w := by
  obtain ⟨w, hw, hfix⟩ := selfRoomMap_exists_fixedPoint hφc hφ hv
    he₀0 he₀1 he₁0 he₁1 he₂0 he₂1
  refine ⟨w, ⟨hw, hfix⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  exact fixedPoint_unique_of_contractionOn hK0 hK1 hcontract hy hw hfy hfix

/-- **Existence and uniqueness of the scalar fixed point** under strict monotonicity of
`w - selfRoomMap ... w` on the invariant interval. -/
theorem selfRoomMap_existsUnique_fixedPoint_of_strictMonoSub {φ : ℝ → ℝ}
    (hφc : Continuous φ) (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    {e₀ e₁ e₂ v : ℝ} (hv : 0 < v)
    (he₀0 : 0 < e₀) (he₀1 : e₀ ≤ 1)
    (he₁0 : 0 < e₁) (he₁1 : e₁ ≤ 1)
    (he₂0 : 0 < e₂) (he₂1 : e₂ ≤ 1)
    (hmono : StrictMonoOn
      (fun w => w - selfRoomMap φ e₀ e₁ e₂ v w) (Icc (min 1 v) (max 1 v))) :
    ∃! w, w ∈ Icc (min 1 v) (max 1 v) ∧
      IsFixedPt (selfRoomMap φ e₀ e₁ e₂ v) w := by
  obtain ⟨w, hw, hfix⟩ := selfRoomMap_exists_fixedPoint hφc hφ hv
    he₀0 he₀1 he₁0 he₁1 he₂0 he₂1
  refine ⟨w, ⟨hw, hfix⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  exact fixedPoint_unique_of_strictMono_sub hmono hy hw hfy hfix

end SafeAgents.OpenHier.LevelReadingIteration
