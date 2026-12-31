import Trial.Power.OwnReference.SwitchGeneral

/-!
# Comparative statics for scalar own-reference aggregations

A pointwise comparison of monotone self-maps compares their least and greatest
fixed points.  For the scalar own-reference equation we also identify when a
pointwise comparison of the aggregation functionals induces such a comparison
of the softmax maps.  The equality and strict-inequality criteria are exact:
only the value of the other map at the selected extremum is needed.
-/

namespace SafeAgents.SwitchOwnTopological.ComparativeStatics

open Set
open SafeAgents.Constrained.SwitchOwn (UnitInterval)
open scoped Topology

variable {α : Type*}

/-- If `f ≤ g` pointwise, the least fixed points agree exactly when `g` still
fixes the least fixed point of `f`. -/
theorem lfp_eq_iff_of_le [CompleteLinearOrder α] {f g : α →o α} (hfg : f ≤ g) :
    f.lfp = g.lfp ↔ g f.lfp = f.lfp := by
  constructor
  · intro h
    rw [h]
    exact g.map_lfp
  · intro h
    apply le_antisymm (OrderHom.lfp.monotone' hfg)
    exact g.lfp_le_fixed h

/-- Under `f ≤ g`, the least fixed point strictly increases exactly when `g`
strictly raises the old least fixed point. -/
theorem lfp_lt_iff_of_le [CompleteLinearOrder α] {f g : α →o α} (hfg : f ≤ g) :
    f.lfp < g.lfp ↔ f.lfp < g f.lfp := by
  constructor
  · intro h
    have hle : f.lfp ≤ g f.lfp := by
      calc
        f.lfp = f f.lfp := f.map_lfp.symm
        _ ≤ g f.lfp := hfg f.lfp
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact h.ne ((lfp_eq_iff_of_le hfg).2 heq.symm)
  · intro h
    have hle : f.lfp ≤ g.lfp := OrderHom.lfp.monotone' hfg
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact h.ne ((lfp_eq_iff_of_le hfg).1 heq).symm

/-- If `f ≤ g` pointwise, the greatest fixed points agree exactly when `f`
still fixes the greatest fixed point of `g`. -/
theorem gfp_eq_iff_of_le [CompleteLinearOrder α] {f g : α →o α} (hfg : f ≤ g) :
    f.gfp = g.gfp ↔ f g.gfp = g.gfp := by
  constructor
  · intro h
    rw [← h]
    exact f.map_gfp
  · intro h
    apply le_antisymm (OrderHom.gfp.monotone' hfg)
    exact OrderHom.le_gfp f h.ge

/-- Under `f ≤ g`, the greatest fixed point strictly increases exactly when
`f` lies strictly below the old greatest fixed point of `g`. -/
theorem gfp_lt_iff_of_le [CompleteLinearOrder α] {f g : α →o α} (hfg : f ≤ g) :
    f.gfp < g.gfp ↔ f g.gfp < g.gfp := by
  constructor
  · intro h
    have hle : f g.gfp ≤ g.gfp := by
      calc
        f g.gfp ≤ g g.gfp := hfg g.gfp
        _ = g.gfp := g.map_gfp
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact h.ne ((gfp_eq_iff_of_le hfg).2 heq)
  · intro h
    have hle : f.gfp ≤ g.gfp := OrderHom.gfp.monotone' hfg
    refine lt_of_le_of_ne hle ?_
    intro heq
    exact h.ne ((gfp_eq_iff_of_le hfg).1 heq)

/-- A scalar own-reference map with a proof of monotonicity on the unit
interval, bundled as a monotone self-map of `UnitInterval`. -/
noncomputable def unitNext (b A₀ A₁ : ℝ) (M : ℝ → ℝ)
    (hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)) :
    UnitInterval →o UnitInterval where
  toFun x := ⟨next b A₀ A₁ M x.1, (next_pos b A₀ A₁ M x.1).le,
    (next_lt_one b A₀ A₁ M x.1).le⟩
  monotone' x y hxy := hM x.property y.property hxy

/-- A scalar fixed point as a point of the unit interval. -/
noncomputable def fixedUnit {b A₀ A₁ x : ℝ} {M : ℝ → ℝ}
    (hx : FixedPoint b A₀ A₁ M x) : UnitInterval :=
  ⟨x, (fixedPoint_bounds hx).1.le, (fixedPoint_bounds hx).2.le⟩

theorem unitNext_fixedUnit {b A₀ A₁ x : ℝ} {M : ℝ → ℝ}
    (hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1))
    (hx : FixedPoint b A₀ A₁ M x) :
    unitNext b A₀ A₁ M hM (fixedUnit hx) = fixedUnit hx := by
  apply Subtype.ext
  change next b A₀ A₁ M x = x
  exact hx.symm

/-- The least scalar fixed point, obtained from the bundled monotone map. -/
noncomputable def least (b A₀ A₁ : ℝ) (M : ℝ → ℝ)
    (hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)) : ℝ :=
  (unitNext b A₀ A₁ M hM).lfp.val

/-- The greatest scalar fixed point, obtained from the bundled monotone map. -/
noncomputable def greatest (b A₀ A₁ : ℝ) (M : ℝ → ℝ)
    (hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)) : ℝ :=
  (unitNext b A₀ A₁ M hM).gfp.val

theorem least_fixedPoint {b A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)) :
    FixedPoint b A₀ A₁ M (least b A₀ A₁ M hM) := by
  have h := congrArg Subtype.val (unitNext b A₀ A₁ M hM).map_lfp
  exact h.symm

theorem greatest_fixedPoint {b A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)) :
    FixedPoint b A₀ A₁ M (greatest b A₀ A₁ M hM) := by
  have h := congrArg Subtype.val (unitNext b A₀ A₁ M hM).map_gfp
  exact h.symm

theorem least_mem {b A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)) :
    least b A₀ A₁ M hM ∈ Icc (0 : ℝ) 1 :=
  (unitNext b A₀ A₁ M hM).lfp.property

theorem greatest_mem {b A₀ A₁ : ℝ} {M : ℝ → ℝ}
    (hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)) :
    greatest b A₀ A₁ M hM ∈ Icc (0 : ℝ) 1 :=
  (unitNext b A₀ A₁ M hM).gfp.property

theorem least_le_of_fixedPoint {b A₀ A₁ x : ℝ} {M : ℝ → ℝ}
    (hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1))
    (hx : FixedPoint b A₀ A₁ M x) : least b A₀ A₁ M hM ≤ x := by
  exact (unitNext b A₀ A₁ M hM).lfp_le_fixed (unitNext_fixedUnit hM hx)

theorem le_greatest_of_fixedPoint {b A₀ A₁ x : ℝ} {M : ℝ → ℝ}
    (hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1))
    (hx : FixedPoint b A₀ A₁ M x) : x ≤ greatest b A₀ A₁ M hM := by
  exact OrderHom.le_gfp (unitNext b A₀ A₁ M hM) (unitNext_fixedUnit hM hx).ge

/-- A pointwise comparison of scalar maps lifts to their bundled unit-interval
maps. -/
theorem unitNext_le_unitNext_of_next_le {b A₀ A₁ : ℝ} {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, next b A₀ A₁ M x ≤ next b A₀ A₁ N x) :
    unitNext b A₀ A₁ M hM ≤ unitNext b A₀ A₁ N hN := by
  rw [OrderHom.le_def]
  intro x
  exact h x.1 x.property

/-- Pointwise larger scalar maps have larger least fixed points. -/
theorem least_le_least_of_next_le {b A₀ A₁ : ℝ} {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, next b A₀ A₁ M x ≤ next b A₀ A₁ N x) :
    least b A₀ A₁ M hM ≤ least b A₀ A₁ N hN := by
  exact OrderHom.lfp.monotone' (unitNext_le_unitNext_of_next_le h)

/-- Pointwise larger scalar maps have larger greatest fixed points. -/
theorem greatest_le_greatest_of_next_le {b A₀ A₁ : ℝ} {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, next b A₀ A₁ M x ≤ next b A₀ A₁ N x) :
    greatest b A₀ A₁ M hM ≤ greatest b A₀ A₁ N hN := by
  exact OrderHom.gfp.monotone' (unitNext_le_unitNext_of_next_le h)

/-- For pointwise ordered scalar maps, the least fixed points are equal
exactly when the larger map still fixes the smaller least fixed point. -/
theorem least_eq_iff_of_next_le {b A₀ A₁ : ℝ} {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, next b A₀ A₁ M x ≤ next b A₀ A₁ N x) :
    least b A₀ A₁ M hM = least b A₀ A₁ N hN ↔
      next b A₀ A₁ N (least b A₀ A₁ M hM) = least b A₀ A₁ M hM := by
  have hfg := unitNext_le_unitNext_of_next_le (hM := hM) (hN := hN) h
  constructor
  · intro heq
    have hs : (unitNext b A₀ A₁ M hM).lfp = (unitNext b A₀ A₁ N hN).lfp := by
      apply Subtype.ext
      exact heq
    have hf := (lfp_eq_iff_of_le hfg).1 hs
    exact congrArg Subtype.val hf
  · intro heq
    have hs : (unitNext b A₀ A₁ N hN) (unitNext b A₀ A₁ M hM).lfp =
        (unitNext b A₀ A₁ M hM).lfp := by
      apply Subtype.ext
      exact heq
    have hp := (lfp_eq_iff_of_le hfg).2 hs
    exact congrArg Subtype.val hp

/-- For pointwise ordered scalar maps, the least fixed point strictly grows
exactly when the larger map strictly raises the old least fixed point. -/
theorem least_lt_iff_of_next_le {b A₀ A₁ : ℝ} {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, next b A₀ A₁ M x ≤ next b A₀ A₁ N x) :
    least b A₀ A₁ M hM < least b A₀ A₁ N hN ↔
      least b A₀ A₁ M hM < next b A₀ A₁ N (least b A₀ A₁ M hM) := by
  have hfg := unitNext_le_unitNext_of_next_le (hM := hM) (hN := hN) h
  constructor
  · intro heq
    exact (lfp_lt_iff_of_le hfg).1 heq
  · intro heq
    exact (lfp_lt_iff_of_le hfg).2 heq

/-- For pointwise ordered scalar maps, the greatest fixed points are equal
exactly when the smaller map still fixes the larger greatest fixed point. -/
theorem greatest_eq_iff_of_next_le {b A₀ A₁ : ℝ} {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, next b A₀ A₁ M x ≤ next b A₀ A₁ N x) :
    greatest b A₀ A₁ M hM = greatest b A₀ A₁ N hN ↔
      next b A₀ A₁ M (greatest b A₀ A₁ N hN) = greatest b A₀ A₁ N hN := by
  have hfg := unitNext_le_unitNext_of_next_le (hM := hM) (hN := hN) h
  constructor
  · intro heq
    have hs : (unitNext b A₀ A₁ M hM).gfp = (unitNext b A₀ A₁ N hN).gfp := by
      apply Subtype.ext
      exact heq
    have hf := (gfp_eq_iff_of_le hfg).1 hs
    exact congrArg Subtype.val hf
  · intro heq
    have hs : (unitNext b A₀ A₁ M hM) (unitNext b A₀ A₁ N hN).gfp =
        (unitNext b A₀ A₁ N hN).gfp := by
      apply Subtype.ext
      exact heq
    have hp := (gfp_eq_iff_of_le hfg).2 hs
    exact congrArg Subtype.val hp

/-- For pointwise ordered scalar maps, the greatest fixed point strictly grows
exactly when the smaller map lies strictly below the old greatest fixed point. -/
theorem greatest_lt_iff_of_next_le {b A₀ A₁ : ℝ} {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (h : ∀ x ∈ Icc (0 : ℝ) 1, next b A₀ A₁ M x ≤ next b A₀ A₁ N x) :
    greatest b A₀ A₁ M hM < greatest b A₀ A₁ N hN ↔
      next b A₀ A₁ M (greatest b A₀ A₁ N hN) < greatest b A₀ A₁ N hN := by
  have hfg := unitNext_le_unitNext_of_next_le (hM := hM) (hN := hN) h
  constructor
  · intro heq
    exact (gfp_lt_iff_of_le hfg).1 heq
  · intro heq
    exact (gfp_lt_iff_of_le hfg).2 heq

/-- For ordered continuations `A₀ ≤ A₁`, the difference of the two truncated
charges is antitone in the aggregation value. -/
theorem charge_sub_charge_anti_of_le {A₀ A₁ m n : ℝ}
    (hA : A₀ ≤ A₁) (hmn : m ≤ n) :
    charge A₁ n - charge A₀ n ≤ charge A₁ m - charge A₀ m := by
  unfold charge
  simp only [max_def]
  split_ifs <;> linarith

/-- For ordered continuations `A₁ ≤ A₀`, the difference of the two truncated
charges is monotone in the aggregation value. -/
theorem charge_sub_charge_mono_of_le {A₀ A₁ m n : ℝ}
    (hA : A₁ ≤ A₀) (hmn : m ≤ n) :
    charge A₁ m - charge A₀ m ≤ charge A₁ n - charge A₀ n := by
  have h := charge_sub_charge_anti_of_le (A₀ := A₁) (A₁ := A₀) hA hmn
  linarith

/-- In the lower-half orientation, a pointwise larger aggregation functional
gives a pointwise smaller exponent gap. -/
theorem delta_anti_of_measure_le {A₀ A₁ x : ℝ} {M N : ℝ → ℝ}
    (hA : A₀ ≤ A₁) (hMN : M x ≤ N x) :
    delta A₀ A₁ N x ≤ delta A₀ A₁ M x := by
  exact charge_sub_charge_anti_of_le hA hMN

/-- In the upper-half orientation, a pointwise larger aggregation functional
gives a pointwise larger exponent gap. -/
theorem delta_mono_of_measure_le {A₀ A₁ x : ℝ} {M N : ℝ → ℝ}
    (hA : A₁ ≤ A₀) (hMN : M x ≤ N x) :
    delta A₀ A₁ M x ≤ delta A₀ A₁ N x := by
  exact charge_sub_charge_mono_of_le hA hMN

/-- The scalar softmax map is antitone in its exponent gap at nonnegative
strength. -/
theorem next_le_next_of_delta_le {b A₀ A₁ x : ℝ} {M N : ℝ → ℝ}
    (hb : 0 ≤ b) (hδ : delta A₀ A₁ M x ≤ delta A₀ A₁ N x) :
    next b A₀ A₁ N x ≤ next b A₀ A₁ M x := by
  have hmul : b * delta A₀ A₁ M x ≤ b * delta A₀ A₁ N x :=
    mul_le_mul_of_nonneg_left hδ hb
  have hexp := Real.exp_le_exp.mpr hmul
  have hden : 1 + Real.exp (b * delta A₀ A₁ M x) ≤
      1 + Real.exp (b * delta A₀ A₁ N x) := by linarith
  unfold next
  exact one_div_le_one_div_of_le (by positivity) hden

/-- The scalar softmax map is strictly antitone in its exponent gap at
positive strength. -/
theorem next_lt_next_of_delta_lt {b A₀ A₁ x : ℝ} {M N : ℝ → ℝ}
    (hb : 0 < b) (hδ : delta A₀ A₁ M x < delta A₀ A₁ N x) :
    next b A₀ A₁ N x < next b A₀ A₁ M x := by
  have hmul : b * delta A₀ A₁ M x < b * delta A₀ A₁ N x :=
    mul_lt_mul_of_pos_left hδ hb
  have hexp := Real.exp_lt_exp.mpr hmul
  have hden : 1 + Real.exp (b * delta A₀ A₁ M x) <
      1 + Real.exp (b * delta A₀ A₁ N x) := by linarith
  unfold next
  exact one_div_lt_one_div_of_lt (by positivity) hden

/-- If `A₀ ≤ A₁` and `M ≤ N` at `x`, the scalar map at `M` is below the
scalar map at `N` for nonnegative strength. -/
theorem next_le_next_of_measure_le_of_continuation_le {b A₀ A₁ x : ℝ}
    {M N : ℝ → ℝ} (hb : 0 ≤ b) (hA : A₀ ≤ A₁) (hMN : M x ≤ N x) :
    next b A₀ A₁ M x ≤ next b A₀ A₁ N x := by
  exact next_le_next_of_delta_le (M := N) (N := M) hb
    (delta_anti_of_measure_le hA hMN)

/-- If `A₁ ≤ A₀` and `M ≤ N` at `x`, the scalar map at `N` is below the
scalar map at `M` for nonnegative strength. -/
theorem next_le_next_of_measure_le_of_continuation_ge {b A₀ A₁ x : ℝ}
    {M N : ℝ → ℝ} (hb : 0 ≤ b) (hA : A₁ ≤ A₀) (hMN : M x ≤ N x) :
    next b A₀ A₁ N x ≤ next b A₀ A₁ M x := by
  exact next_le_next_of_delta_le hb (delta_mono_of_measure_le hA hMN)

/-- In the lower-half orientation, pointwise growth of the aggregation
functional raises the least fixed point. -/
theorem least_le_least_of_measure_le_of_continuation_le {b A₀ A₁ : ℝ}
    {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (hb : 0 ≤ b) (hA : A₀ ≤ A₁)
    (hMN : ∀ x ∈ Icc (0 : ℝ) 1, M x ≤ N x) :
    least b A₀ A₁ M hM ≤ least b A₀ A₁ N hN := by
  apply least_le_least_of_next_le
  intro x hx
  exact next_le_next_of_measure_le_of_continuation_le hb hA (hMN x hx)

/-- In the lower-half orientation, pointwise growth of the aggregation
functional raises the greatest fixed point. -/
theorem greatest_le_greatest_of_measure_le_of_continuation_le {b A₀ A₁ : ℝ}
    {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (hb : 0 ≤ b) (hA : A₀ ≤ A₁)
    (hMN : ∀ x ∈ Icc (0 : ℝ) 1, M x ≤ N x) :
    greatest b A₀ A₁ M hM ≤ greatest b A₀ A₁ N hN := by
  apply greatest_le_greatest_of_next_le
  intro x hx
  exact next_le_next_of_measure_le_of_continuation_le hb hA (hMN x hx)

/-- In the upper-half orientation, pointwise growth of the aggregation
functional lowers the least fixed point. -/
theorem least_le_least_of_measure_le_of_continuation_ge {b A₀ A₁ : ℝ}
    {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (hb : 0 ≤ b) (hA : A₁ ≤ A₀)
    (hMN : ∀ x ∈ Icc (0 : ℝ) 1, M x ≤ N x) :
    least b A₀ A₁ N hN ≤ least b A₀ A₁ M hM := by
  apply least_le_least_of_next_le (hM := hN) (hN := hM)
  intro x hx
  exact next_le_next_of_measure_le_of_continuation_ge hb hA (hMN x hx)

/-- In the upper-half orientation, pointwise growth of the aggregation
functional lowers the greatest fixed point. -/
theorem greatest_le_greatest_of_measure_le_of_continuation_ge {b A₀ A₁ : ℝ}
    {M N : ℝ → ℝ}
    {hM : MonotoneOn (next b A₀ A₁ M) (Icc (0 : ℝ) 1)}
    {hN : MonotoneOn (next b A₀ A₁ N) (Icc (0 : ℝ) 1)}
    (hb : 0 ≤ b) (hA : A₁ ≤ A₀)
    (hMN : ∀ x ∈ Icc (0 : ℝ) 1, M x ≤ N x) :
    greatest b A₀ A₁ N hN ≤ greatest b A₀ A₁ M hM := by
  apply greatest_le_greatest_of_next_le (hM := hN) (hN := hM)
  intro x hx
  exact next_le_next_of_measure_le_of_continuation_ge hb hA (hMN x hx)

end SafeAgents.SwitchOwnTopological.ComparativeStatics
