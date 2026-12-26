import Trial.GoalFree.ProspectsBounds

/-!
# The count of a prospect between two multiples of the note's count

Let `X` meet the five axioms on prospects, with its two numbers `ζ` and `r` (`HasNumbers`), and let
all outcomes of the prospect `S` come up to the time `N`, if at all. With
`K = 2 (N + 1) e^r` and the count `V` of the note's metric (`prospectValue`):

`V(S) / (2 K^ζ) ≤ 2^(ζ X(S)) ≤ K^ζ V(S)`.

* The upper bound (`HasNumbers.count_le`): let the plans of `S` be carried out with a small chance
  only. Then one plan, which brings the outcome `y` at each of the times `0, …, N` with a chance in
  proportion to `e^(r (j+1)) b_y`, does no less than each of them; it is a lot whose count is known.
* The lower bound (`HasNumbers.le_count`): `S` together with two doors gives at least a choice among
  targets, one for each outcome in reach and one for all the rest.

The factors do not matter in the end: `ProspectsRepeat.lean`.

**Status**: trial, all proved, no `sorry`. No new definitions.
-/

namespace SafeAgents

open Pool MeasureTheory Set

open scoped ENNReal Topology

namespace GoalFree

open Prospect

variable {X : Prospect → ℝ} {ζ r : ℝ}

/-! ### The upper bound -/

/-- the count of one part of an outcome that is spread evenly over `m` times.

* `m`, `v`, `ε`, `e`, `b`: a number (implicit)
* `n`: the number of parts of all outcomes, `m`: the number of times, `v`: the volume, `ε`: the
  chance that the plan is carried out, `e`: a factor, `b`: the discounted chance (implicit)
* `hn`, `hm`, `hv`, `hε`, `he`, `hb`: all of them are positive
* `ζ`: the exponent

The result is the equation. -/
theorem spread_term {n m v ε e b : ℝ} (hn : 0 < n) (hm : 0 < m) (hv : 0 < v) (hε : 0 < ε)
    (he : 0 < e) (hb : 0 < b) (ζ : ℝ) :
    1 / n * ((n * (v / m)) ^ (1 - ζ) * (n * (ε * (e * b))) ^ ζ) =
      ε ^ ζ * ((m * e) ^ ζ * (v ^ (1 - ζ) * b ^ ζ)) / m := by
  have h1 : n ^ (1 - ζ) * n ^ ζ = n := by
    rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
  have h2 : m ^ (1 - ζ) * m ^ ζ = m := by
    rw [← Real.rpow_add hm, sub_add_cancel, Real.rpow_one]
  have m1 : 0 < m ^ (1 - ζ) := Real.rpow_pos_of_pos hm _
  rw [Real.mul_rpow hn.le (div_pos hv hm).le, Real.div_rpow hv.le hm.le,
    Real.mul_rpow hn.le (by positivity), Real.mul_rpow hε.le (by positivity),
    Real.mul_rpow he.le hb.le, Real.mul_rpow hm.le he.le]
  have h3 : 1 / m ^ (1 - ζ) = m ^ ζ / m := by
    rw [div_eq_div_iff m1.ne' hm.ne', one_mul, mul_comm (m ^ ζ), h2]
  calc 1 / n * (n ^ (1 - ζ) * (v ^ (1 - ζ) / m ^ (1 - ζ)) * (n ^ ζ * (ε ^ ζ * (e ^ ζ * b ^ ζ))))
      = 1 / n * (n ^ (1 - ζ) * n ^ ζ) * (1 / m ^ (1 - ζ)) *
          (v ^ (1 - ζ) * ε ^ ζ * e ^ ζ * b ^ ζ) := by
        ring
    _ = ε ^ ζ * (m ^ ζ * e ^ ζ * (v ^ (1 - ζ) * b ^ ζ)) / m := by
        rw [h1, one_div_mul_cancel hn.ne', h3]
        ring

/-- the upper bound, with a little more than the best discounted chances.

* `h`, `hS`, `hN`, `hη`: `GoalFree.HasNumbers X ζ r`; `S.Ok`; `∀ (a : S.Opt) (y : S.Out), (S.law a
  y) (Set.Ioi ↑N) = 0`; `0 < η`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the last time (implicit), with `hN`: no outcome comes after it
* `η`: what is added to the chances (implicit), with `hη`: `0 < η`

The result is the inequality. -/
theorem HasNumbers.count_le_add (h : HasNumbers X ζ r) {S : Prospect} (hS : S.Ok) {N : ℕ}
    (hN : ∀ a y, S.law a y (Ioi (N : ℝ)) = 0) {η : ℝ} (hη : 0 < η) :
    (2 : ℝ) ^ (ζ * X S) ≤
      ((N + 1) * Real.exp r) ^ ζ * ∑ y, S.vol y ^ (1 - ζ) * (S.best r y + η) ^ ζ := by
  classical
  have hz := h.pos
  have hr := h.rate
  obtain ⟨_, y₀, _⟩ := hS.some
  have : Nonempty S.Out := ⟨y₀⟩
  set n : ℝ := (Fintype.card (S.Out × Fin (N + 1)) : ℝ) with hn
  have n1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (S.Out × Fin (N + 1)))
  have n0 : 0 < n := one_pos.trans_le n1
  have N0 : (0 : ℝ) < N + 1 := by positivity
  have b0 := S.best_nonneg r
  have b1 := fun y => hS.best_le_one hr y
  have b2 : ∀ y, 0 < S.best r y + η := fun y => by linarith [b0 y]
  set E : ℝ := Real.exp (r * (N + 1)) with hE
  have E1 : 1 ≤ E := Real.one_le_exp (by positivity)
  set ε : ℝ := (n * E * (1 + η))⁻¹ with hε
  have d1 : 1 ≤ n * E * (1 + η) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le n1 E1) (by linarith)
  have ε0 : 0 < ε := inv_pos.2 (one_pos.trans_le d1)
  have ε1 : ε ≤ 1 := inv_le_one_of_one_le₀ d1
  set q : S.Out × Fin (N + 1) → ℝ := fun z =>
    n * (ε * (Real.exp (r * ((z.2 : ℕ) + 1)) * (S.best r z.1 + η))) with hq
  set w : S.Out × Fin (N + 1) → ℝ := fun z => n * (S.vol z.1 / (N + 1)) with hw
  have q0 : ∀ z, 0 < q z := fun z =>
    mul_pos n0 (mul_pos ε0 (mul_pos (Real.exp_pos _) (b2 z.1)))
  have w0 : ∀ z, 0 < w z := fun z => mul_pos n0 (div_pos (hS.vol z.1) N0)
  have q1 : ∀ z, q z ≤ 1 := fun z => by
    have h1 : Real.exp (r * ((z.2 : ℕ) + 1)) ≤ E := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hr)
      have : ((z.2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 z.2.2
      linarith
    have h2 : S.best r z.1 + η ≤ 1 + η := by linarith [b1 z.1]
    calc q z ≤ n * (ε * (E * (1 + η))) := by
          simp only [hq]
          have := b2 z.1
          gcongr
      _ = ε * (n * E * (1 + η)) := by ring
      _ = 1 := inv_mul_cancel₀ (one_pos.trans_le d1).ne'
  have g0 : ∀ _ : S.Out × Fin (N + 1), 0 < 1 / n := fun _ => one_div_pos.2 n0
  have g1 : ∑ _z : S.Out × Fin (N + 1), 1 / n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn, mul_one_div_cancel n0.ne']
  have hp : ∀ z : S.Out × Fin (N + 1), (Prospect.point (q z) (w z) ((z.2 : ℕ) : ℝ)).Ok := fun z =>
    ok_point (q0 z) (q1 z) (w0 z) (Nat.cast_nonneg _)
  have le : X (S.thin ε) ≤ X (Prospect.lot (fun _ : S.Out × Fin (N + 1) => 1 / n)
      fun z => Prospect.point (q z) (w z) ((z.2 : ℕ) : ℝ)) := by
    refine h.ax.le_of_map (hS.thin ε0 ε1) (Prospect.ok_lot g0 g1 hp) (fun z => z.1.1)
      (fun y => ⟨⟨(y, 0), ()⟩, rfl⟩) (fun (y : S.Out) => ?_) fun a => ⟨fun _ => (), fun y t => ?_⟩
    · change (∑ z : Σ _ : S.Out × Fin (N + 1), Unit, if z.1.1 = y then 1 / n * w z.1 else 0) =
        S.vol y
      rw [Fintype.sum_sigma]
      simp only [Finset.univ_unique, Finset.sum_singleton]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single y (fun y' _ hy' => by
        simp only [ite_eq_right hy', Finset.sum_const_zero]) fun h' =>
          absurd (Finset.mem_univ _) h']
      simp only [hw, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      field_simp
    · have hS' : (S.thin ε).law a y (Iic t) = ENNReal.ofReal ε * S.law a y (Iic t) := rfl
      rw [hS']
      rcases lt_or_ge t 0 with ht | ht
      · have h0 : S.law a y (Iic t) = 0 :=
          measure_mono_null (fun x hx => mem_Iio.2 ((mem_Iic.1 hx).trans_lt ht)) (hS.later a y)
        rw [h0, mul_zero]
        exact zero_le
      · set j : Fin (N + 1) := ⟨min ⌊t⌋₊ N, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hj
        have jt : ((j : ℕ) : ℝ) ≤ t :=
          (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le ht)
        have h1 : S.law a y (Iic t) ≤ S.law a y (Iic (((j : ℕ) : ℝ) + 1)) := by
          have hsub : Iic t ⊆ Iic (((j : ℕ) : ℝ) + 1) ∪ Ioi (N : ℝ) := fun x hx => by
            rcases le_total ⌊t⌋₊ N with hc | hc
            · refine Or.inl ((mem_Iic.1 hx).trans ?_)
              have : (j : ℕ) = ⌊t⌋₊ := min_eq_left hc
              rw [this]
              exact (Nat.lt_floor_add_one t).le
            · have h3 : (j : ℕ) = N := min_eq_right hc
              rcases le_or_gt x (((j : ℕ) : ℝ) + 1) with h4 | h4
              · exact Or.inl h4
              · rw [h3] at h4
                exact Or.inr (mem_Ioi.2 (by linarith))
          refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
          rw [hN a y, add_zero]
        have h2 : S.law a y (Iic t) ≤
            ENNReal.ofReal (Real.exp (r * (((j : ℕ) : ℝ) + 1)) * (S.best r y + η)) := by
          refine h1.trans ((measure_Iic_le hr _ _).trans ?_)
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          gcongr
          refine (le_iSup (fun a => meanDisc r (S.law a y)) a).trans ?_
          rw [← hS.ofReal_best hr y]
          exact ENNReal.ofReal_le_ofReal (by linarith)
        refine le_trans ?_ (Finset.single_le_sum (fun z _ => zero_le)
          (Finset.mem_univ (⟨(y, j), ()⟩ : Σ _ : S.Out × Fin (N + 1), Unit)))
        rw [ite_eq_left rfl]
        change _ ≤ ENNReal.ofReal (1 / n) * (ENNReal.ofReal (q (y, j)) *
          Measure.dirac ((j : ℕ) : ℝ) (Iic t))
        rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (mem_Iic.2 jt), Pi.one_apply,
          mul_one, ← ENNReal.ofReal_mul (one_div_pos.2 n0).le]
        have h5 : 1 / n * q (y, j) =
            ε * (Real.exp (r * (((j : ℕ) : ℝ) + 1)) * (S.best r y + η)) := by
          simp only [hq]
          field_simp
        rw [h5, ENNReal.ofReal_mul ε0.le]
        gcongr
  have e1 := h.lot g0 g1 hp
  have e2 : ∀ z : S.Out × Fin (N + 1), 1 / n * (2 : ℝ) ^ (ζ * X (Prospect.point (q z) (w z)
      ((z.2 : ℕ) : ℝ))) = ε ^ ζ * (((N + 1) * Real.exp r) ^ ζ *
        (S.vol z.1 ^ (1 - ζ) * (S.best r z.1 + η) ^ ζ)) / (N + 1) := fun z => by
    rw [h.point (q0 z) (q1 z) (w0 z) (Nat.cast_nonneg _),
      ← spread_term n0 N0 (hS.vol z.1) ε0 (Real.exp_pos r) (b2 z.1) ζ]
    congr 3
    simp only [hq]
    have : Real.exp (r * ((z.2 : ℕ) + 1)) * Real.exp (-(r * ((z.2 : ℕ) : ℝ))) = Real.exp r := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination (n * ε * (S.best r z.1 + η)) * this
  have e3 : (2 : ℝ) ^ (ζ * X (Prospect.lot (fun _ : S.Out × Fin (N + 1) => 1 / n)
      fun z => Prospect.point (q z) (w z) ((z.2 : ℕ) : ℝ))) = ε ^ ζ * (((N + 1) * Real.exp r) ^ ζ *
        ∑ y, S.vol y ^ (1 - ζ) * (S.best r y + η) ^ ζ) := by
    rw [e1, Finset.sum_congr rfl fun z _ => e2 z, Fintype.sum_prod_type, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have l1 : (2 : ℝ) ^ (ζ * X (S.thin ε)) ≤ _ :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left le hz.le)
  rw [h.count_thin hS ε0 ε1, e3] at l1
  exact le_of_mul_le_mul_left l1 (Real.rpow_pos_of_pos ε0 _)

/-- **The upper bound**: `2^(ζ X(S)) ≤ ((N + 1) e^r)^ζ V(S)` if all outcomes come up to the time
`N`.

* `h`, `hS`, `hN`: `GoalFree.HasNumbers X ζ r`; `S.Ok`; `∀ (a : S.Opt) (y : S.Out), (S.law a y)
  (Set.Ioi ↑N) = 0`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the last time (implicit), with `hN`: no outcome comes after it

The result is the inequality. -/
theorem HasNumbers.count_le (h : HasNumbers X ζ r) {S : Prospect} (hS : S.Ok) {N : ℕ}
    (hN : ∀ a y, S.law a y (Ioi (N : ℝ)) = 0) :
    (2 : ℝ) ^ (ζ * X S) ≤ ((N + 1) * Real.exp r) ^ ζ * prospectValue ζ r S := by
  have hc : Continuous fun η : ℝ =>
      ((N + 1) * Real.exp r) ^ ζ * ∑ y, S.vol y ^ (1 - ζ) * (S.best r y + η) ^ ζ := by
    refine continuous_const.mul (continuous_finsetSum _ fun y _ => continuous_const.mul ?_)
    exact (continuous_const.add continuous_id).rpow_const fun _ => Or.inr h.pos.le
  have hl := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simp only [add_zero] at hl
  exact ge_of_tendsto hl (eventually_nhdsWithin_of_forall fun η hη => h.count_le_add hS hN hη)

/-! ### The lower bound -/

/-- **The lower bound**: `V(S) ≤ 2 (2 (N + 1) e^r)^ζ 2^(ζ X(S))` if all outcomes come up to the time
`N`.

* `h`, `hS`, `hN`: `GoalFree.HasNumbers X ζ r`; `S.Ok`; `∀ (a : S.Opt) (y : S.Out), (S.law a y)
  (Set.Ioi ↑N) = 0`
* `X`, `ζ`, `r`: the metric and its numbers (implicit), with `h`
* `S`: the prospect (implicit), with `hS`: its laws
* `N`: the last time (implicit), with `hN`: no outcome comes after it

The result is the inequality. -/
theorem HasNumbers.le_count (h : HasNumbers X ζ r) {S : Prospect} (hS : S.Ok) {N : ℕ}
    (hN : ∀ a y, S.law a y (Ioi (N : ℝ)) = 0) :
    prospectValue ζ r S ≤ 2 * (2 * (N + 1) * Real.exp r) ^ ζ * (2 : ℝ) ^ (ζ * X S) := by
  classical
  have hz := h.pos
  have hr := h.rate
  have N0 : (0 : ℝ) < N + 1 := by positivity
  set R := {y : S.Out // 0 < S.best r y} with hR
  choose a j hj hlt using fun y : R => exists_measure_Iic hS hr hN y.2
  obtain ⟨y₀, hy₀⟩ := hS.exists_best_pos hr
  set z₀ : R := ⟨y₀, hy₀⟩
  set p : R → ℝ := fun y => (S.law (a y) y.1 (Iic ((j y : ℝ) + 1))).toReal with hp
  have p0 : ∀ y, 0 < p y := fun y => by
    have h1 : 0 < Real.exp (-(r * j y)) * p y :=
      (div_pos y.2 (mul_pos two_pos N0)).trans (hlt y)
    exact pos_of_mul_pos_right h1 (Real.exp_pos _).le
  have p1 : ∀ y, p y ≤ 1 := fun y => by
    have h1 := ENNReal.toReal_mono ENNReal.one_ne_top
      ((measure_mono (subset_univ (Iic ((j y : ℝ) + 1)))).trans (hS.law_le (a y) y.1))
    rwa [ENNReal.toReal_one] at h1
  have o1 : (Prospect.point 1 1 0).Ok := ok_point one_pos le_rfl one_pos le_rfl
  have oD := o1.choice o1
  have cD : (2 : ℝ) ^ (ζ * X ((Prospect.point 1 1 0).choice (Prospect.point 1 1 0))) = 2 := by
    rw [h.choice o1 o1, h.sure one_pos le_rfl]
    norm_num
  have oS := hS.andThen oD
  set f : S.Out × (Unit ⊕ Unit) → Option R := fun z =>
    Sum.elim (fun _ => if h : 0 < S.best r z.1 then some ⟨z.1, h⟩ else none) (fun _ => none) z.2
    with hf
  have f1 : ∀ y : R, f (y.1, Sum.inl ()) = some y := fun y => dite_eq_left y.2
  have f2 : ∀ y, f (y, Sum.inr ()) = none := fun _ => rfl
  set w : ℝ := ∑ z : S.Out × (Unit ⊕ Unit), if f z = none then S.vol z.1 else 0 with hw
  have w0 : 0 < w := by
    refine Finset.sum_pos' (fun z _ => ?_) ⟨(y₀, Sum.inr ()), Finset.mem_univ _, ?_⟩
    · split_ifs
      exacts [(hS.vol z.1).le, le_rfl]
    · rw [ite_eq_left (f2 y₀)]
      exact hS.vol y₀
  set v' : Option R → ℝ := fun o => o.elim w fun y => S.vol y.1 with hv'
  set t' : Option R → ℝ := fun o => (j (o.getD z₀) : ℝ) + 1 with ht'
  set p' : Option R → ℝ := fun o => p (o.getD z₀) with hp'
  have v0 : ∀ o, 0 < v' o := by
    rintro (_ | y)
    exacts [w0, hS.vol y.1]
  have t0 : ∀ o, 0 ≤ t' o := fun o => by positivity
  have oT : (Prospect.targets v' t' p').Ok :=
    ok_targets v0 t0 (fun o => p0 _) fun o => p1 _
  have k : ∀ y : R, S.law (a y) y.1 ∗ (ENNReal.ofReal 1 • Measure.dirac 0) = S.law (a y) y.1 :=
    fun y => by
      have := hS.finite (a y) y.1
      rw [ENNReal.ofReal_one, one_smul, Measure.conv_dirac_zero]
  have hdom : ∀ (y : R) (t : ℝ), (ENNReal.ofReal (p y) • Measure.dirac ((j y : ℝ) + 1)) (Iic t) ≤
      S.law (a y) y.1 (Iic t) := fun y t => by
    have := hS.finite (a y) y.1
    rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iic]
    by_cases ht : (j y : ℝ) + 1 ≤ t
    · rw [indicator_of_mem (mem_Iic.2 ht), Pi.one_apply, smul_eq_mul, mul_one, hp,
        ENNReal.ofReal_toReal (measure_ne_top _ _)]
      exact measure_mono (Iic_subset_Iic.2 ht)
    · rw [indicator_of_notMem (by simpa using ht), smul_zero]
      exact zero_le
  have le : X (Prospect.targets v' t' p') ≤
      X (S.andThen ((Prospect.point 1 1 0).choice (Prospect.point 1 1 0))) := by
    refine h.ax.le_of_map oT oS f ?_ ?_ fun (o : Option R) => ?_
    · rintro (_ | y)
      · exact ⟨(y₀, Sum.inr ()), rfl⟩
      · exact ⟨(y.1, Sum.inl ()), f1 y⟩
    · have e : ∀ z : S.Out × (Unit ⊕ Unit),
          (S.andThen ((Prospect.point 1 1 0).choice (Prospect.point 1 1 0))).vol z = S.vol z.1 := by
        rintro ⟨y, _ | _⟩ <;> exact mul_one _
      rintro (_ | y)
      · refine Finset.sum_congr rfl fun z _ => ?_
        rw [e z]
        congr
      · refine (Finset.sum_eq_single (y.1, Sum.inl ()) ?_
          fun h' => absurd (Finset.mem_univ _) h').trans ((ite_eq_left (f1 y)).trans (e _))
        rintro ⟨y', u | u⟩ _ hne
        · refine ite_eq_right fun h' => hne ?_
          by_cases h2 : 0 < S.best r y'
          · have h3 : f (y', Sum.inl u) = some ⟨y', h2⟩ := dite_eq_left h2
            exact Prod.ext (congrArg Subtype.val (Option.some.inj (h3.symm.trans h'))) rfl
          · have h3 : f (y', Sum.inl u) = none := dite_eq_right h2
            exact (Option.some_ne_none _ (h3.symm.trans h').symm).elim
        · exact ite_eq_right fun h' => (Option.some_ne_none _ h'.symm).elim
    · refine ⟨(a (o.getD z₀), fun _ => o.elim (Sum.inr ()) fun _ => Sum.inl ()), fun o' t => ?_⟩
      by_cases ho : o = o'
      · subst ho
        rw [targets_law_self]
        refine (hdom (o.getD z₀) t).trans ?_
        refine le_trans ?_ (Finset.single_le_sum (fun z _ => zero_le) (Finset.mem_univ
          (((o.getD z₀).1, o.elim (Sum.inr ()) fun _ => Sum.inl ()) : S.Out × (Unit ⊕ Unit))))
        rcases o with _ | y
        · exact (congrArg (fun μ : Measure ℝ => μ (Iic t)) (k z₀)).ge.trans
            (ite_eq_left (f2 z₀.1)).ge
        · exact (congrArg (fun μ : Measure ℝ => μ (Iic t)) (k y)).ge.trans
            (ite_eq_left (f1 y)).ge
      · rw [targets_law_ne _ _ _ ho]
        exact zero_le
  have l1 : (2 : ℝ) ^ (ζ * X (Prospect.targets v' t' p')) ≤ 2 ^ (ζ * X S) * 2 := by
    have e : (2 : ℝ) ^ (ζ * X S) * 2 = 2 ^ (ζ * X (S.andThen
        ((Prospect.point 1 1 0).choice (Prospect.point 1 1 0)))) := by
      rw [h.ax.oneAfterOther _ _ hS oD, mul_add, Real.rpow_add two_pos, cD]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left le hz.le)
  rw [h.targets (Option R) v' t' p' v0 t0 (fun o => p0 _) fun o => p1 _, Fintype.sum_option] at l1
  set K : ℝ := 2 * (N + 1) * Real.exp r with hK
  have K0 : 0 < K := by positivity
  have l2 : ∀ y : R, S.vol y.1 ^ (1 - ζ) * S.best r y.1 ^ ζ ≤
      K ^ ζ * (v' (some y) ^ (1 - ζ) * (p' (some y) * Real.exp (-(r * t' (some y)))) ^ ζ) :=
    fun y => by
      have h1 : S.best r y.1 ≤ K * (p y * Real.exp (-(r * ((j y : ℝ) + 1)))) := by
        have h2 := (hlt y).le
        rw [div_le_iff₀ (by positivity)] at h2
        have h3 : Real.exp r * Real.exp (-(r * ((j y : ℝ) + 1))) = Real.exp (-(r * j y)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        calc S.best r y.1 ≤ Real.exp (-(r * j y)) * p y * (2 * (N + 1)) := h2
          _ = K * (p y * Real.exp (-(r * ((j y : ℝ) + 1)))) := by rw [hK, ← h3]; ring
      have h4 := Real.rpow_le_rpow (S.best_nonneg r y.1) h1 hz.le
      rw [Real.mul_rpow K0.le (mul_nonneg (p0 y).le (Real.exp_pos _).le)] at h4
      calc S.vol y.1 ^ (1 - ζ) * S.best r y.1 ^ ζ
          ≤ S.vol y.1 ^ (1 - ζ) * (K ^ ζ * (p y * Real.exp (-(r * ((j y : ℝ) + 1)))) ^ ζ) :=
            mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (hS.vol y.1).le _)
        _ = _ := by
            change _ = K ^ ζ * (S.vol y.1 ^ (1 - ζ) *
              (p y * Real.exp (-(r * ((j y : ℝ) + 1)))) ^ ζ)
            ring
  have l3 : prospectValue ζ r S = ∑ y : R, S.vol y.1 ^ (1 - ζ) * S.best r y.1 ^ ζ := by
    rw [prospectValue, ← Finset.sum_filter_of_ne (p := fun y => 0 < S.best r y) fun y _ hy => ?_]
    · exact Finset.sum_subtype _ (fun y => by simp) _
    · by_contra hn
      have : S.best r y = 0 := le_antisymm (not_lt.1 hn) (S.best_nonneg r y)
      rw [this, Real.zero_rpow hz.ne', mul_zero] at hy
      exact hy rfl
  have l4 : 0 ≤ v' none ^ (1 - ζ) * (p' none * Real.exp (-(r * t' none))) ^ ζ :=
    mul_nonneg (Real.rpow_nonneg (v0 _).le _)
      (Real.rpow_nonneg (mul_nonneg (p0 _).le (Real.exp_pos _).le) _)
  calc prospectValue ζ r S
      ≤ ∑ y : R, K ^ ζ *
          (v' (some y) ^ (1 - ζ) * (p' (some y) * Real.exp (-(r * t' (some y)))) ^ ζ) := by
        rw [l3]
        exact Finset.sum_le_sum fun y _ => l2 y
    _ = K ^ ζ * ∑ y : R,
          v' (some y) ^ (1 - ζ) * (p' (some y) * Real.exp (-(r * t' (some y)))) ^ ζ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ K ^ ζ * (2 ^ (ζ * X S) * 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg K0.le _)
    _ = 2 * K ^ ζ * 2 ^ (ζ * X S) := by ring

end GoalFree

end SafeAgents
