import SafeAgents.Power.Axioms.SMZ2Model
import SafeAgents.Power.Axioms.TickZ2Repair
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The powers `λ ld ∑ C^ζ`: the sum form, (I5a) and the sign of `λ`

The object `Z2Gadget.powIP` over the capability in time `levelCEndGAC ω`, on the SemiMarkov domain
(wave 12, task S3TC).  In `SafeAgents/Power/Axioms/SMZ2Model.lean` its powers add, for every `λ`
and `ζ`, at the pairs where the capabilities multiply.  Here:

* for `λ > 0`, `ζ > 1` the object has the sum form with `f x = x ^ ζ` and `F S = λ ld S`
  (`smIPSumForm_powIP`) and meets (I5a) (`axiomI5aSM_powIP_pos`): the parts of a model with
  `f ≥ 0`;
* for `λ < 0`, `0 < ζ < 1` it has the sum form with `f x = -x ^ ζ` and `F (-S) = λ ld S`
  (`smIPSumForm_negPow`) and meets (I5a) (`axiomI5aSM_powIP_neg`), while formula (2) with `λ > 0`
  fails (`not_logPow_of_neg`, at a gadget of the Tick domain): the parts of a counter-model
  without a sign condition on `f`.  The sum form asks nothing of `F` on the negative numbers,
  where all the sums lie.

The parts are not put together in one theorem, since (I7-Z) at these pairs is not yet stated as an
axiom.  The object `Z2Gadget.sumOfIP` is the aggregate `∑ I` for the claims at the level P.
-/

namespace SafeAgents

namespace Z2Gadget

open Set

/-! ### The value on a realised list of capabilities -/

/-- **The value of the object for a list of the goals without repetitions**: `λ ld` of the sum of
the powers of the capabilities.

* `σ`: the situation of the SemiMarkov domain
* `C`: the capability object
* `lam`, `ζ`: the factor and the exponent
* `h`: the human (implicit)
* `gl`: the list of the goals of `h` (implicit)
* `hnd`: it has no repetitions
* `hgl`: it lists the goal set of `h`
* `x`: the state

The result is the equation. -/
theorem ipv_powIP_of_list (σ : SemiMarkovSit ℝ) (C : GACObject ℝ) (lam ζ : ℝ) {h : σ.S.M}
    {gl : List σ.Γ} (hnd : gl.Nodup) (hgl : ∀ g, (σ.H.goals h).carrier g ↔ g ∈ gl) (x : σ.X) :
    σ.ipv (powIP C lam ζ) h x =
      lam * Real.logb 2 (gl.map fun g => (σ.capv C h g x) ^ ζ).sum := by
  classical
  show lam * Real.logb 2 (∑ᶠ g ∈ {g | (σ.H.goals h).carrier g},
    (C.val σ.W σ.H σ.π h g x) ^ ζ) = _
  simp only [hgl]
  rw [finsum_mem_listed, List.sum_toFinset _ hnd]
  rfl

/-- **On a realised list the capabilities are not negative, the sum of their powers is positive,
and the value of the object is `λ ld` of it.**

* `ω`: the rate of discount (implicit)
* `hω`: it is not negative
* `lam`, `ζ`: the factor and the exponent
* `m`: the list of the capabilities (implicit)
* `v`: the value of the power (implicit)
* `h`: the list is realised

The result is the conjunction of the three facts. -/
theorem value_powIP {ω : ℝ} (hω : 0 ≤ ω) (lam ζ : ℝ) {m : Multiset ℝ} {v : ℝ}
    (h : SMIPAt (levelCEndGAC ω) (powIP (levelCEndGAC ω) lam ζ) m v) :
    (∀ c ∈ m, 0 ≤ c) ∧ 0 < (m.map fun c => c ^ ζ).sum ∧
      v = lam * Real.logb 2 (m.map fun c => c ^ ζ).sum := by
  classical
  obtain ⟨σ, j, x, goals, tg, vol, hA, hj, hL, hnd, hx, rfl, rfl⟩ := h
  have hcar : ∀ g, (σ.H.goals j).carrier g ↔ g ∈ goals := fun g => by rw [hL]; exact Iff.rfl
  have hs : (((goals.map fun g => σ.capv (levelCEndGAC ω) j g x : List ℝ) : Multiset ℝ).map
      fun c => c ^ ζ).sum = (goals.map fun g => (σ.capv (levelCEndGAC ω) j g x) ^ ζ).sum := by
    rw [Multiset.map_coe, Multiset.sum_coe, List.map_map]
    rfl
  refine ⟨fun c hc => ?_, ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hc)
    exact levelCEnd_capv_nonneg hω hA ⟨hj, (hcar g).2 hg⟩ hx
  · rw [hs, ← List.sum_toFinset _ hnd]
    exact pow_sum_pos hω ζ hA hj hL hx
  · rw [hs]
    exact ipv_powIP_of_list σ _ lam ζ hnd hcar x

/-! ### The sum form -/

/-- **The object of formula (2) has the sum form** with `f x = x ^ ζ` and `F S = λ ld S`, for
`λ > 0` and `ζ > 0`.

* `ω`: the rate of discount (implicit)
* `hω`: it is not negative
* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`: `0 < lam`
* `hζ`: `0 < ζ`

The result is `SMIPSumForm` with these two functions. -/
theorem smIPSumForm_powIP {ω : ℝ} (hω : 0 ≤ ω) {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) :
    SMIPSumForm (levelCEndGAC ω) (powIP (levelCEndGAC ω) lam ζ) (fun x => x ^ ζ)
      (fun S => lam * Real.logb 2 S) := by
  refine ⟨(Real.continuous_rpow_const hζ.le).continuousOn, Real.zero_rpow hζ.ne',
    continuousOn_const.mul (Real.continuousOn_logb.mono fun t ht => ne_of_gt ht),
    fun x hx y hy hxy => mul_lt_mul_of_pos_left (Real.strictMonoOn_logb one_lt_two hx hy hxy) hlam,
    fun m v h => (value_powIP hω lam ζ h).2.2⟩

/-- **The outer function of the counter-model**: `λ ld (-t)` for `t < 0`, and `ld t` for `t ≥ 0`,
where the sum form asks for a strictly increasing function.

* `lam`: the factor `λ`
* `t`: the argument

The result is a real number. -/
noncomputable def signedLog (lam t : ℝ) : ℝ :=
  if t < 0 then lam * Real.logb 2 (-t) else Real.logb 2 t

/-- The outer function of the counter-model at the negative of a number `S ≥ 0`.

* `lam`: the factor
* `S`: the number (implicit)
* `hS`: it is not negative

The result is `λ ld S`. -/
theorem signedLog_neg (lam : ℝ) {S : ℝ} (hS : 0 ≤ S) :
    signedLog lam (-S) = lam * Real.logb 2 S := by
  rcases hS.eq_or_lt with h | h
  · simp [signedLog, ← h]
  · rw [signedLog, ite_eq_left (neg_neg_of_pos h), neg_neg]

/-- The sum of the values of `x ↦ -x ^ ζ` is the negative of the sum of the powers.

* `ζ`: the exponent
* `m`: the list of the numbers

The result is the equation. -/
theorem sum_negPow (ζ : ℝ) (m : Multiset ℝ) :
    (m.map fun x => -(x ^ ζ)).sum = -(m.map fun x => x ^ ζ).sum := by
  rw [Multiset.sum_map_neg]

/-- **The object with any factor has the sum form with a negative inner function**, `f x = -x ^ ζ`
and `F = signedLog λ`, for `ζ > 0`: the sums are negative, and there the sum form asks nothing of
`F`.

* `ω`: the rate of discount (implicit)
* `hω`: it is not negative
* `lam`: the factor
* `ζ`: the exponent (implicit)
* `hζ`: `0 < ζ`

The result is `SMIPSumForm` with these two functions. -/
theorem smIPSumForm_negPow {ω : ℝ} (hω : 0 ≤ ω) (lam : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    SMIPSumForm (levelCEndGAC ω) (powIP (levelCEndGAC ω) lam ζ) (fun x => -(x ^ ζ))
      (signedLog lam) := by
  have he : ∀ t ∈ Ioi (0 : ℝ), signedLog lam t = Real.logb 2 t := fun t ht =>
    ite_eq_right (not_lt.2 (le_of_lt ht))
  refine ⟨(Real.continuous_rpow_const hζ.le).neg.continuousOn, by simp [Real.zero_rpow hζ.ne'],
    (Real.continuousOn_logb.mono fun t ht => ne_of_gt ht).congr he, fun x hx y hy hxy => ?_,
    fun m v h => ?_⟩
  · rw [he x hx, he y hy]
    exact Real.strictMonoOn_logb one_lt_two hx hy hxy
  · obtain ⟨-, h2, h3⟩ := value_powIP hω lam ζ h
    rw [h3, sum_negPow, signedLog_neg lam h2.le]

/-! ### (I5a) -/

/-- **A strictly convex function rises under a transfer that spreads** two arguments, on the
numbers `≥ 0`.

* `φ`: the function (implicit)
* `hφ`: it is strictly convex on `[0, ∞)`
* `x`, `y`: the two arguments (implicit)
* `δ`: the transfer (implicit)
* `hxy`: `x < y`
* `hδ`: `0 < δ`
* `hxδ`: `0 ≤ x - δ`

The result is `φ x + φ y < φ (x - δ) + φ (y + δ)`. -/
theorem spread_lt {φ : ℝ → ℝ} (hφ : StrictConvexOn ℝ (Ici 0) φ) {x y δ : ℝ} (hxy : x < y)
    (hδ : 0 < δ) (hxδ : 0 ≤ x - δ) : φ x + φ y < φ (x - δ) + φ (y + δ) := by
  have hD : 0 < y - x + 2 * δ := by linarith
  have ht0 : 0 < δ / (y - x + 2 * δ) := div_pos hδ hD
  have ht1 : 0 < 1 - δ / (y - x + 2 * δ) := by
    rw [sub_pos, div_lt_one hD]
    linarith
  have hne : x - δ ≠ y + δ := by linarith
  have hb : y + δ ∈ Ici (0 : ℝ) := show 0 ≤ y + δ by linarith
  have h1 := hφ.2 (show x - δ ∈ Ici (0 : ℝ) from hxδ) hb hne ht1 ht0 (by ring)
  have h2 := hφ.2 (show x - δ ∈ Ici (0 : ℝ) from hxδ) hb hne ht0 ht1 (by ring)
  have e1 : (1 - δ / (y - x + 2 * δ)) • (x - δ) + (δ / (y - x + 2 * δ)) • (y + δ) = x := by
    simp only [smul_eq_mul]
    field_simp
    ring
  have e2 : (δ / (y - x + 2 * δ)) • (x - δ) + (1 - δ / (y - x + 2 * δ)) • (y + δ) = y := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [e1] at h1
  rw [e2] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- **The object of formula (2) meets (I5a)** on the SemiMarkov domain for `λ > 0` and `ζ > 1`.

* `ω`: the rate of discount (implicit)
* `hω`: it is not negative
* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`: `0 < lam`
* `hζ`: `1 < ζ`

The result is `AxiomI5aSM` for the object. -/
theorem axiomI5aSM_powIP_pos {ω : ℝ} (hω : 0 ≤ ω) {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 1 < ζ) :
    AxiomI5aSM (levelCEndGAC ω) (powIP (levelCEndGAC ω) lam ζ) := by
  intro r x y δ v₁ v₂ hxy hδ h₁ h₂
  obtain ⟨-, p1, e1⟩ := value_powIP hω lam ζ h₁
  obtain ⟨n2, -, e2⟩ := value_powIP hω lam ζ h₂
  have hsp := spread_lt (strictConvexOn_rpow hζ) hxy hδ (n2 _ (Multiset.mem_cons_self _ _))
  rw [e1, e2]
  refine mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two p1 ?_) hlam
  simp only [Multiset.map_cons, Multiset.sum_cons]
  linarith

/-- **The object meets (I5a) with a negative factor** on the SemiMarkov domain, for `λ < 0` and
`0 < ζ < 1`: the sum of the powers falls under a transfer that spreads.

* `ω`: the rate of discount (implicit)
* `hω`: it is not negative
* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`: `lam < 0`
* `hζ`: `0 < ζ`
* `hζ1`: `ζ < 1`

The result is `AxiomI5aSM` for the object. -/
theorem axiomI5aSM_powIP_neg {ω : ℝ} (hω : 0 ≤ ω) {lam ζ : ℝ} (hlam : lam < 0) (hζ : 0 < ζ)
    (hζ1 : ζ < 1) : AxiomI5aSM (levelCEndGAC ω) (powIP (levelCEndGAC ω) lam ζ) := by
  intro r x y δ v₁ v₂ hxy hδ h₁ h₂
  obtain ⟨-, -, e1⟩ := value_powIP hω lam ζ h₁
  obtain ⟨n2, p2, e2⟩ := value_powIP hω lam ζ h₂
  have hsp := spread_lt (Real.strictConcaveOn_rpow hζ hζ1).neg hxy hδ
    (n2 _ (Multiset.mem_cons_self _ _))
  simp only [Pi.neg_apply] at hsp
  rw [e1, e2]
  refine mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two p2 ?_) hlam
  simp only [Multiset.map_cons, Multiset.sum_cons]
  linarith

/-! ### The sign of the factor -/

/-- **Formula (2) with `λ > 0` fails for the object with a negative factor**: at a gadget with one
goal that is reached surely after one unit of time and one that is not reached, the power is
`λ ζ ld (a^s) > 0`, and formula (2) gives a negative number.

* `C`, `I`: the capability and the individual power (implicit)
* `hC`: the capability has the power form on the Tick domain
* `lam`, `ζ`: the factor and the exponent of the object (implicit)
* `hlam`: `lam < 0`
* `hζ`: `0 < ζ`
* `hI`: `I = lam * ld ∑ C ^ ζ` on every realised list of capabilities

The result is that formula (2) with a positive factor and an exponent above 1 fails. -/
theorem not_logPow_of_neg {C : GACObject ℝ} {I : IPObject ℝ} (hC : TickGACPowForm C)
    {lam ζ : ℝ} (hlam : lam < 0) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) :
    ¬ ∃ lam' ζ' : ℝ, 0 < lam' ∧ 1 < ζ' ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam' * Real.logb 2 (m.map fun a => a ^ ζ').sum := by
  rintro ⟨lam', ζ', hlam', hζ', hI'⟩
  obtain ⟨s, a, hs, ha, ha1, hform⟩ := hC
  have hA : (sit 1 true (famT false 1 1) (famP 1 1 1)).Adm :=
    fam_adm (Or.inr rfl) le_rfl ⟨zero_le_one, le_rfl⟩ (Or.inr ⟨le_rfl, one_pos⟩)
  have key : ∀ {l z : ℝ}, 0 < z → (∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = l * Real.logb 2 (m.map fun a => a ^ z).sum) →
      (sit 1 true (famT false 1 1) (famP 1 1 1)).ipv I Mv.human St.start =
        l * (z * Real.logb 2 (a ^ s)) := fun {l z} hz h => by
    rw [ipv_sit (G := fun q => q ^ s) (F := fun S => l * Real.logb 2 S) (f := fun c => c ^ z)
      hform h 1 hA]
    have e := fam_sum ha 1 hA fun E => (E ^ s) ^ z
    refine congrArg (fun S => l * Real.logb 2 S) e |>.trans ?_
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_one, one_mul, pow_one, mul_one]
    rw [Real.zero_rpow hs.ne', Real.zero_rpow hz.ne', zero_add,
      Real.logb_rpow_eq_mul_logb_of_pos (Real.rpow_pos_of_pos ha s)]
  have h := (key hζ hI).symm.trans (key (one_pos.trans hζ') hI')
  have hL : Real.logb 2 (a ^ s) < 0 := Real.logb_neg one_lt_two (Real.rpow_pos_of_pos ha s)
    (Real.rpow_lt_one ha.le ha1 hs)
  have h1 : 0 < lam * (ζ * Real.logb 2 (a ^ s)) :=
    mul_pos_of_neg_of_neg hlam (mul_neg_of_pos_of_neg hζ hL)
  have h2 : lam' * (ζ' * Real.logb 2 (a ^ s)) < 0 :=
    mul_neg_of_pos_of_neg hlam' (mul_neg_of_pos_of_neg (one_pos.trans hζ') hL)
  linarith

/-! ### An aggregate -/

/-- **The sum of the individual powers of the counted humans** as an aggregate, with the rule of
the individual power.

* `I`: the individual power object

The result is an aggregate object. -/
noncomputable def sumOfIP (I : IPObject ℝ) : PPObject ℝ where
  rule := I.rule
  val := fun {_ _ _ _} W H π who x => ((who x).map fun h => I.val W H π h x).sum

/-- With one counted human the aggregate is the power of that human.

* `I`: the individual power object
* `σ`: the situation of the SemiMarkov domain (implicit)
* `wc`: the states at which weak coverage is asked (implicit)
* `hA`: the situation is admissible with weak coverage at `wc`
* `h`: the human (implicit)
* `hh`: it is the only counted human
* `x`: the state

The result is the equation. -/
theorem ppv_sumOfIP (I : IPObject ℝ) {σ : SemiMarkovSit ℝ} {wc : σ.X → Bool} (hA : σ.AdmAt wc)
    {h : σ.S.M} (hh : σ.humans = [h]) (x : σ.X) : σ.ppv (sumOfIP I) x = σ.ipv I h x := by
  show ((σ.H.relevant x).map fun h => I.val σ.W σ.H σ.π h x).sum = _
  rw [hA.1.relevant_eq x, hh, List.map_singleton, List.sum_singleton]
  rfl

end Z2Gadget

end SafeAgents
