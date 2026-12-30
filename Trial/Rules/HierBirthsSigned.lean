import Trial.Rules.HierBirthsLevel
import Trial.Power.BirthsSignedBound

/-!
# The promise for long-term power with a critical level and different exponents

`Trial/Rules/HierBirthsLevel.lean` proves the promise of the accounts with a critical level `c`
when persons and times are added up with the same exponent, `η = ξ`: then the lack of power in a
situation less a credit is a sum over the persons. For `η ≠ ξ` the loss of a situation can have
either sign and is raised to the power `η / ξ` on both sides of zero (`Births.signedPow`). This
file proves that the accounts keep their promise for all positive `η` and `ξ`, with a number that
depends on the allowance and on the greatest total weight.

* `Tally.critical`, `realCritical`: the lack over time under the default plan, and for what the
  robot will really do, with a critical level and powers on both sides of zero.
* `byCritical`, **`planned_critical`**: the lack of a way to count with a critical level
  (`OpenHier.countingLevel`) is what the default plan adds up to.
* **`critical_pointwise_le`**: if every person keeps the share `1 - δ` of the number `V`, the
  signed power of the weighted loss in a situation is at most `(1 - δ)^(-η/ζ)` times the one under
  the plan, plus the number `criticalBound`.
* **`realCritical_le`**, **`KeepsLot.critical_le`**: the lack over time for what the robot will
  really do is at most `(1 - δ)^(-η/ζ)` times the one under the plan plus the allowance of the
  accounts, plus `criticalBound / ω`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

open WholeLow (lowOf lowOf_pos)

open Births

namespace OpenHier

variable {H A Ar ι M : Type} {St : ι → Type}

/-- **The added number in the promise with a critical level and `η ≠ ξ`**:
`γ^r (1 + b) (r (γ - 1) + (γ - 1)^r) M^r`, with `γ = (1 - δ)^(-ξ/ζ)`, `r = η/ξ` and `M` a
bound on the total weight in a situation.

* `r`: the exponent `η / ξ`
* `b`: how much a surplus counts against a shortfall
* `γ`: the factor by which the weighted powerlessness may rise, at least 1
* `M`: a bound on the sum of the weights in one situation, not negative

The result is a real number, not negative for `γ ≥ 1` and `M ≥ 0`. -/
noncomputable def criticalSlack (r b γ M : ℝ) : ℝ :=
  γ ^ r * (1 + b) * (r * (γ - 1) + (γ - 1) ^ r) * M ^ r

/-- the same number for a hierarchy and an allowance `δ`. -/
noncomputable def criticalBound (N : OpenHier H A Ar ι St) (b δ M : ℝ) : ℝ :=
  criticalSlack (N.par.η / N.par.ξ) b ((1 - δ) ^ (-(N.par.ξ / N.par.ζ))) M

/-- **What is added up under the default plan with a critical level and signs**: in each
situation the weighted losses of the persons against the level `c`, raised to the power `η / ξ`
on both sides of zero, discounted.

* `N`: the hierarchy of models
* `w`: the weight of each person in each situation, not negative
* `c`, `b`: the critical level, and how much a surplus counts against a shortfall
* `len`: how long the last situation counts
* `d`: the default plan; it is on the menu

The result says how costs are added up. -/
noncomputable def Tally.critical [Fintype H] (N : OpenHier H A Ar ι St) (w : Sit ι St → H → ℝ)
    (c b : ℝ) (len : Sit ι St → ℝ) (d : Sit ι St → Ar) : Tally ι St Ar where
  during s _ D := Births.signedPow (N.par.η / N.par.ξ) b
    (∑ h, w s h * (lowOf N.par.ξ (levelI N.par.ζ (N.V (keepTo d) h s)) - lowOf N.par.ξ c)) *
      stayExp N.par.ωr D
  fade D := expFactor N.par.ωr D
  atEnd s := Births.signedPow (N.par.η / N.par.ξ) b
    (∑ h, w s h * (lowOf N.par.ξ (levelI N.par.ζ (N.edgeV h s)) - lowOf N.par.ξ c)) * len s

/-- **The lack over time with a critical level for what the robot will really do**: in each
situation the persons' power is read as under the actual policy with memory.

* `N`: the hierarchy of models
* `w`: the weight of each person in each situation, not negative
* `c`, `b`: the critical level, and how much a surplus counts against a shortfall
* `len`: how long the last situation counts
* `up`: how the memory changes after a situation
* `q`: the lottery for each content of the memory and each situation

The result is a number for each situation and content of the memory. -/
noncomputable def realCritical [Fintype H] (N : OpenHier H A Ar ι St) (w : Sit ι St → H → ℝ)
    (c b : ℝ) (len : Sit ι St → ℝ) (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) :
    Sit ι St → M → ℝ :=
  N.along up
    (fun s => Births.signedPow (N.par.η / N.par.ξ) b
      (∑ h, w s h * (lowOf N.par.ξ (levelI N.par.ζ (N.edgeV h s)) - lowOf N.par.ξ c)) * len s)
    fun m s v => N.lackStep (q m s)
      (Births.signedPow (N.par.η / N.par.ξ) b
        (∑ h, w s h *
          (lowOf N.par.ξ (levelI N.par.ζ (N.realV up q h s m)) - lowOf N.par.ξ c))) s v

/-- **A way to count with a critical level and powers of negative numbers**, as the lack of
`Trial/Rules/HierBirths.lean`, with the weights of the situation in which the loss is taken.

* `N`: the hierarchy of models
* `hN`: it is well formed: every play ends, and the robot can always act
* `c`, `b`: the critical level, and how much a surplus counts against a shortfall
* `w`: the weight of each person in each situation, not negative
* `len`: how long the last situation counts

The result is a way to count. -/
noncomputable def byCritical [Fintype H] (N : OpenHier H A Ar ι St) (hN : N.Ok) (c b : ℝ)
    (w : Sit ι St → H → ℝ) (len : Sit ι St → ℝ) : N.Lack :=
  N.countingLevel hN c b (fun _ h u => w u h)
    (fun _ u => Births.signedPow (N.par.η / N.par.ξ) b
      (∑ h, w u h * (lowOf N.par.ξ (levelI N.par.ζ (N.edgeV h u)) - lowOf N.par.ξ c)) * len u)

variable {N : OpenHier H A Ar ι St}

/-- **Under the default plan** the critical tally of a situation is the long-term lack of the
way to count with that level.

* `N`: the hierarchy of models (implicit)
* `hN`: it is well formed: every play ends, and the robot can always act
* `c`, `b`: the critical level, and how much a surplus counts against a shortfall
* `w`: the weight of each person in each situation, not negative
* `len`: how long the last situation counts
* `d`, `hd`: the default plan; it is on the menu
* `s₀`: the situation of the judgement; it does not matter here
* `s`: the situation

The result is an equation. -/
theorem planned_critical [Fintype H] (hN : N.Ok) (c b : ℝ) (w : Sit ι St → H → ℝ)
    (len : Sit ι St → ℝ) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (s₀ s : Sit ι St) :
    N.planned (Tally.critical N w c b len d) d s =
      (N.byCritical hN c b w len).long (keepTo d) s₀ s := by
  refine hier_induction hN (T := fun s =>
    N.planned (Tally.critical N w c b len d) d s =
      (N.byCritical hN c b w len).long (keepTo d) s₀ s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [planned_hand hN hμ, Lack.long_hand _ hN _ _ hμ]
    exact Meas.expect_congr ih
  · rw [planned_edge hs he, Lack.long_edge _ _ _ hs he]
    rfl
  · match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: past, hs, ih =>
      rw [planned_move hN hs (hd _ hs), Lack.long_move _ hN _ _ hs.1 hs.2]
      refine Eq.trans ?_ (meanAct_keepTo (N := N) (d := d) (s := ix :: past) (hd _ hs) _).symm
      refine Meas.expect_congr fun m hm => congrArg₂ (· + ·) ?_
        (congrArg (expFactor N.par.ωr m.1 * ·) (ih _ (hN.act ix.1 ix.2 past hs.1 hs.2 _ (hd _ hs) m hm)))
      rfl

/-- Powerlessness is at most 1 for a non-negative power. -/
theorem lowOf_le_one_of_nonneg {ξ x : ℝ} (hξ : 0 < ξ) (hx : 0 ≤ x) : lowOf ξ x ≤ 1 := by
  have h : lowOf ξ x ≤ lowOf ξ 0 := (lowOf_le_iff hξ).2 hx
  rwa [WholeLow.lowOf_zero] at h

/-- The level of a number that is at least 1 is not negative. -/
theorem levelI_nonneg {ζ V : ℝ} (hζ : 0 < ζ) (hV : 1 ≤ V) : 0 ≤ levelI ζ V := by
  unfold levelI
  refine mul_nonneg (one_div_pos.2 hζ).le ?_
  exact Real.logb_nonneg one_lt_two hV

/-- **The weighted powerlessness under a loss of at most the factor `(1 - δ)`**: each person's
number `V` does not fall below `(1 - δ)` times the one under the plan. -/
theorem sum_lowOf_le [Fintype H] (hξ : 0 < N.par.ξ) (hζ : 0 < N.par.ζ)
    {w : H → ℝ} (hw : ∀ h, 0 ≤ w h) {δ : ℝ} (hδ : δ < 1)
    {V V' : H → ℝ} (hV : ∀ h, 0 < V h)
    (h : ∀ h, w h ≠ 0 → (1 - δ) * V h ≤ V' h) :
    ∑ h, w h * lowOf N.par.ξ (levelI N.par.ζ (V' h)) ≤
      (1 - δ) ^ (-(N.par.ξ / N.par.ζ)) *
        ∑ h, w h * lowOf N.par.ξ (levelI N.par.ζ (V h)) := by
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ
  have low : ∀ x : ℝ, 0 < x → lowOf N.par.ξ (levelI N.par.ζ x) = x ^ (-(N.par.ξ / N.par.ζ)) :=
    fun x hx => by
      rw [lowOf, levelI, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos two_pos]
      congr 1
      rw [Real.logb]
      have := (Real.log_pos one_lt_two).ne'
      field_simp
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun g _ => ?_
  by_cases hg : w g = 0
  · rw [hg, zero_mul, zero_mul, mul_zero]
  · have h2 : 0 < (1 - δ) * V g := mul_pos hδ' (hV g)
    rw [mul_left_comm, low _ (h2.trans_le (h g hg)), low _ (hV g),
      ← Real.mul_rpow hδ'.le (hV g).le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h2 (h g hg)
      (neg_nonpos.2 (div_pos hξ hζ).le)) (hw g)

/-- **One situation of the promise with a critical level and signs**: if each person's number
keeps the share `1 - δ`, the signed power of the weighted losses against the level `c` is at most
`(1 - δ)^(-η/ζ)` times the one under the plan, plus `criticalBound`.

* `N`: the hierarchy of models (implicit)
* `[Fintype H]`: finitely many players
* `hξ`, `hη`, `hζ`: the exponents are positive
* `w`, `hw`: the weight of each person, not negative
* `c`, `hc`: the critical level, not negative
* `b`, `hb`: how much a surplus counts against a shortfall, positive
* `δ`, `hδ0`, `hδ`: the share that may be lost, in `[0, 1)`
* `M`, `hM`, `hMw`: a bound on the total weight, not negative
* `V`, `hV1`: the numbers under the plan, at least 1
* `V'`, `hV'`: the numbers for what the robot will do; each person who counts keeps the share
  `1 - δ` of the one under the plan

The result is an inequality. -/
theorem critical_pointwise_le [Fintype H] (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η)
    (hζ : 0 < N.par.ζ) {w : H → ℝ} (hw : ∀ h, 0 ≤ w h) {c b δ M : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hM : 0 ≤ M)
    (hMw : ∑ h, w h ≤ M) {V V' : H → ℝ} (hV1 : ∀ h, 1 ≤ V h)
    (hV' : ∀ h, w h ≠ 0 → (1 - δ) * V h ≤ V' h) :
    Births.signedPow (N.par.η / N.par.ξ) b
      (∑ h, w h * (lowOf N.par.ξ (levelI N.par.ζ (V' h)) - lowOf N.par.ξ c)) ≤
    (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
      Births.signedPow (N.par.η / N.par.ξ) b
        (∑ h, w h * (lowOf N.par.ξ (levelI N.par.ζ (V h)) - lowOf N.par.ξ c)) +
    criticalBound (N := N) b δ M := by
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ
  set γ : ℝ := (1 - δ) ^ (-(N.par.ξ / N.par.ζ)) with hγdef
  set r : ℝ := N.par.η / N.par.ξ with hrdef
  have hr : 0 < r := by rw [hrdef]; exact div_pos hη hξ
  have hγ1 : 1 ≤ γ := by
    rw [hγdef]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (sub_pos.2 hδ) (sub_le_self 1 hδ0)
      (neg_nonpos.2 (div_pos hξ hζ).le)
  have hγpow : (1 - δ) ^ (-(N.par.η / N.par.ζ)) = γ ^ r := by
    rw [hγdef, hrdef, ← Real.rpow_mul hδ'.le]
    congr 1
    field_simp
  set T : ℝ := ∑ h, w h * lowOf N.par.ξ (levelI N.par.ζ (V h)) with hTdef
  set T' : ℝ := ∑ h, w h * lowOf N.par.ξ (levelI N.par.ζ (V' h)) with hT'def
  set K : ℝ := lowOf N.par.ξ c * ∑ h, w h with hKdef
  have hsum := sum_lowOf_le (N := N) hξ hζ hw hδ
    (fun h => lt_of_lt_of_le zero_lt_one (hV1 h)) hV'
  have hT'le : T' ≤ γ * T := by
    rw [hT'def, hTdef, hγdef]
    exact hsum
  have hS' : ∑ h, w h * (lowOf N.par.ξ (levelI N.par.ζ (V' h)) - lowOf N.par.ξ c) =
      T' - K := by
    rw [hT'def, hKdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  have hS : ∑ h, w h * (lowOf N.par.ξ (levelI N.par.ζ (V h)) - lowOf N.par.ξ c) =
      T - K := by
    rw [hTdef, hKdef, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [hS', hS]
  have hmono : Births.signedPow r b (T' - K) ≤ Births.signedPow r b (γ * T - K) :=
    (Births.signedPow_strictMono hr hb).monotone (sub_le_sub_right hT'le K)
  refine hmono.trans ?_
  have hT0 : 0 ≤ T := by
    rw [hTdef]
    exact Finset.sum_nonneg fun h _ => mul_nonneg (hw h) (lowOf_pos _ _).le
  have hTM : T ≤ M := by
    rw [hTdef]
    calc ∑ h, w h * lowOf N.par.ξ (levelI N.par.ζ (V h))
        ≤ ∑ h, w h * 1 := Finset.sum_le_sum fun h _ =>
            mul_le_mul_of_nonneg_left
              (lowOf_le_one_of_nonneg hξ (levelI_nonneg hζ (hV1 h))) (hw h)
      _ = ∑ h, w h := by simp
      _ ≤ M := hMw
  have hK0 : 0 ≤ K := mul_nonneg (lowOf_pos _ _).le (Finset.sum_nonneg fun h _ => hw h)
  have hKM : K ≤ M := by
    rw [hKdef]
    calc lowOf N.par.ξ c * ∑ h, w h ≤ 1 * ∑ h, w h :=
          mul_le_mul_of_nonneg_right (lowOf_le_one_of_nonneg hξ hc)
            (Finset.sum_nonneg fun h _ => hw h)
      _ = ∑ h, w h := one_mul _
      _ ≤ M := hMw
  have hshift := signedPow_shift_le (r := r) (b := b) (γ := γ) (M := M) (K := K) (T := T)
    hr hb hγ1 hM hK0 hKM hT0 hTM
  rw [hγpow, hrdef]
  unfold criticalBound criticalSlack
  rw [← hγdef, ← hrdef]
  exact hshift

variable {up : M → Sit ι St → M} {q : M → Sit ι St → Ar → ℝ}

/-- **What the robot will really do, with a critical level and signs**: if each person who counts
keeps the share `1 - δ` of the number `V` under the plan, the lack over time is at most
`(1 - δ)^(-η/ζ)` times the one under the default plan plus `criticalBound / ω`.

* `N`: the hierarchy of models (implicit)
* `hN`: it is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hξ`, `hη`: the signs of the parameters of the metric
* `w`, `hw`: the weight of each person in each situation, not negative
* `c`, `hc`: the critical level, not negative
* `b`, `hb`: how much a surplus counts against a shortfall, positive
* `len`, `hl`: how long the last situation counts, at most `1 / ω`
* `d`, `hd`: the default plan; it is on the menu
* `I`: which contents of the memory are admissible (implicit)
* `hq`: the robot chooses by lotteries over its menu
* `hI`: the memory stays admissible
* `δ`, `hδ0`, `hδ`, `hV`: the share of `V` that each person who counts may lose, less than 1
* `Mbound`, `hM0`, `hMw`: a bound on the total weight in each situation, not negative
* `s`: the situation

The result is an inequality. -/
theorem realCritical_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 < N.par.η) {w : Sit ι St → H → ℝ} (hw : ∀ s h, 0 ≤ w s h) {c b : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) {len : Sit ι St → ℝ}
    (hl : ∀ s, 0 ≤ len s ∧ len s ≤ 1 / N.par.ωr) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {I : M → Prop}
    (hq : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList)
    (hI : ∀ m s, I m → N.Moves s → I (up m s)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < 1)
    (hV : ∀ s m h, I m → w s h ≠ 0 →
      (1 - δ) * N.V (keepTo d) h s ≤ N.realV up q h s m)
    {Mbound : ℝ} (hM0 : 0 ≤ Mbound) (hMw : ∀ s, ∑ h, w s h ≤ Mbound) (s : Sit ι St) :
    ∀ m, I m → N.realCritical w c b len up q s m ≤
      (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
        N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q s m +
      criticalBound (N := N) b δ Mbound / N.par.ωr := by
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ
  have hG0 : 0 ≤ (1 - δ) ^ (-(N.par.η / N.par.ζ)) := Real.rpow_nonneg hδ'.le _
  have hD0 : 0 ≤ criticalBound (N := N) b δ Mbound := by
    unfold criticalBound criticalSlack
    have hγ1 : 1 ≤ (1 - δ) ^ (-(N.par.ξ / N.par.ζ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ' (sub_le_self 1 hδ0)
        (neg_nonpos.2 (div_pos hξ hS.zeta).le)
    have hr : 0 < N.par.η / N.par.ξ := div_pos hη hξ
    have hγm1 : 0 ≤ (1 - δ) ^ (-(N.par.ξ / N.par.ζ)) - 1 := by linarith
    refine mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg hδ'.le _) _) (by linarith))
      (add_nonneg (mul_nonneg hr.le hγm1) (Real.rpow_nonneg hγm1 _))) (Real.rpow_nonneg hM0 _)
  refine hier_induction hN (T := fun s => ∀ m, I m →
      N.realCritical w c b len up q s m ≤
        (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
          N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q s m +
        criticalBound (N := N) b δ Mbound / N.par.ωr)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m hm => ?_) (fun s hs ih m hm => ?_) s
  · rw [realCritical, along_hand hN hμ m, total_hand hN hμ m]
    have h1 := Meas.expect_mono (hS.handed s μ hμ).1
      (g := fun s' => (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
        N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q s' m +
        criticalBound (N := N) b δ Mbound / N.par.ωr)
      fun s' hs' => ih s' hs' m hm
    refine h1.trans (le_of_eq ?_)
    rw [Meas.expect_add_fun]
    have h2 := Meas.expect_smul_fun μ ((1 - δ) ^ (-(N.par.η / N.par.ζ)))
      (fun s' => N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q s' m)
    simp only [smul_eq_mul] at h2
    rw [h2, compound_expect_const, (hS.handed s μ hμ).2, mul_one]
  · rw [realCritical, along_edge hs he m, total_edge hs he m]
    change Births.signedPow (N.par.η / N.par.ξ) b
        (∑ h, w s h * (lowOf N.par.ξ (levelI N.par.ζ (N.edgeV h s)) - lowOf N.par.ξ c)) * len s ≤
      (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
        (Births.signedPow (N.par.η / N.par.ξ) b
          (∑ h, w s h * (lowOf N.par.ξ (levelI N.par.ζ (N.edgeV h s)) - lowOf N.par.ξ c)) * len s) +
      criticalBound (N := N) b δ Mbound / N.par.ωr
    have hp := critical_pointwise_le (N := N) (w := w s) hξ hη hS.zeta (hw s) hc hb hδ0 hδ hM0 (hMw s)
      (V := fun h => N.edgeV h s) (V' := fun h => N.edgeV h s)
      (fun h => hS.one_le_edge h s)
      (fun h _ => by
        have hpos : 0 ≤ N.edgeV h s := zero_le_one.trans (hS.one_le_edge h s)
        calc (1 - δ) * N.edgeV h s ≤ 1 * N.edgeV h s :=
              mul_le_mul_of_nonneg_right (sub_le_self 1 hδ0) hpos
          _ = N.edgeV h s := one_mul _)
    have h1 : Births.signedPow (N.par.η / N.par.ξ) b
          (∑ h, w s h * (lowOf N.par.ξ (levelI N.par.ζ (N.edgeV h s)) - lowOf N.par.ξ c)) * len s ≤
        ((1 - δ) ^ (-(N.par.η / N.par.ζ)) * Births.signedPow (N.par.η / N.par.ξ) b
          (∑ h, w s h * (lowOf N.par.ξ (levelI N.par.ζ (N.edgeV h s)) - lowOf N.par.ξ c)) +
          criticalBound (N := N) b δ Mbound) * len s :=
      mul_le_mul_of_nonneg_right hp (hl s).1
    have h2 : criticalBound (N := N) b δ Mbound * len s ≤
        criticalBound (N := N) b δ Mbound / N.par.ωr := by
      calc criticalBound (N := N) b δ Mbound * len s
          ≤ criticalBound (N := N) b δ Mbound * (1 / N.par.ωr) :=
            mul_le_mul_of_nonneg_left (hl s).2 hD0
        _ = criticalBound (N := N) b δ Mbound / N.par.ωr := by ring
    linarith
  · match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: past, hs, ih =>
      rw [realCritical, along_move (lackStep_later hN (fun s m =>
          Births.signedPow (N.par.η / N.par.ξ) b
            (∑ h, w s h *
              (lowOf N.par.ξ (levelI N.par.ζ (N.realV up q h s m)) - lowOf N.par.ξ c)))) hs m,
        total_move hN hs m]
      have hq := hq m (ix :: past) hm hs
      have hV1 : ∀ h, 1 ≤ N.V (keepTo d) h (ix :: past) :=
        fun h => one_le_V hN hS (keepTo_laws hd) h (ix :: past)
      have hpoint := critical_pointwise_le (N := N) (w := w (ix :: past)) hξ hη hS.zeta (hw (ix :: past))
        hc hb hδ0 hδ hM0 (hMw (ix :: past))
        (V := fun h => N.V (keepTo d) h (ix :: past))
        (V' := fun h => N.realV up q h (ix :: past) m)
        hV1 (fun h hg => hV (ix :: past) m h hm hg)
      have hconst : meanAct (N.base.menuAt (ix :: past)) (q m (ix :: past))
          (fun _ => criticalBound (N := N) b δ Mbound / N.par.ωr) =
          criticalBound (N := N) b δ Mbound / N.par.ωr := meanAct_const hq _
      rw [← hconst,
        ← one_mul (meanAct (N.base.menuAt (ix :: past)) (q m (ix :: past))
          (fun _ => criticalBound (N := N) b δ Mbound / N.par.ωr)),
        ← meanAct_lin (N.base.menuAt (ix :: past)) (q m (ix :: past)) _ _ _ _]
      simp only [one_mul, meanAct, lackStep]
      show ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
          q m (ix :: past) a * Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a)
            (fun x => Births.signedPow (N.par.η / N.par.ξ) b
                (∑ h, w (ix :: past) h *
                  (lowOf N.par.ξ (levelI N.par.ζ (N.realV up q h (ix :: past) m)) -
                    lowOf N.par.ξ c)) * stayExp N.par.ωr x.1 +
              expFactor N.par.ωr x.1 *
                N.realCritical w c b len up q ((⟨ix.1, x.2⟩ : Σ i, St i) :: past) (up m (ix :: past)))
        ≤ ∑ a ∈ (N.base.model ix.1).robotMenu ix.2,
          q m (ix :: past) a *
            ((1 - δ) ^ (-(N.par.η / N.par.ζ)) *
              N.moveMean (fun D s' =>
                (Tally.critical N w c b len d).during (ix :: past) a D +
                (Tally.critical N w c b len d).fade D *
                  N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q s' (up m (ix :: past)))
                (ix :: past) a +
              criticalBound (N := N) b δ Mbound / N.par.ωr)
      refine Finset.sum_le_sum fun a ha => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hq.1 a)
      have hmod := (hS.move ix.1 ix.2 hs.2 a ha).1
      let hf : ℝ × St ix.1 → ℝ := fun x =>
        Births.signedPow (N.par.η / N.par.ξ) b
          (∑ h, w (ix :: past) h *
            (lowOf N.par.ξ (levelI N.par.ζ (N.realV up q h (ix :: past) m)) -
              lowOf N.par.ξ c)) * stayExp N.par.ωr x.1 +
        expFactor N.par.ωr x.1 *
          N.realCritical w c b len up q ((⟨ix.1, x.2⟩ : Σ i, St i) :: past) (up m (ix :: past))
      let hg : ℝ × St ix.1 → ℝ := fun x =>
        (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
          ((Tally.critical N w c b len d).during (ix :: past) a x.1 +
            (Tally.critical N w c b len d).fade x.1 *
              N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q
                ((⟨ix.1, x.2⟩ : Σ i, St i) :: past) (up m (ix :: past))) +
        criticalBound (N := N) b δ Mbound / N.par.ωr
      change Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) hf ≤
        (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
          N.moveMean (fun D s' =>
            (Tally.critical N w c b len d).during (ix :: past) a D +
            (Tally.critical N w c b len d).fade D *
              N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q s' (up m (ix :: past)))
            (ix :: past) a +
          criticalBound (N := N) b δ Mbound / N.par.ωr
      refine (Meas.expect_mono hmod (f := hf) (g := hg) ?_).trans (le_of_eq ?_)
      · intro x hx
        have hstay := stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hs.2 a ha x hx)
        have hexp : 0 ≤ expFactor N.par.ωr x.1 := (Real.exp_pos _).le
        have h1 : Births.signedPow (N.par.η / N.par.ξ) b
              (∑ h, w (ix :: past) h *
                (lowOf N.par.ξ (levelI N.par.ζ (N.realV up q h (ix :: past) m)) -
                  lowOf N.par.ξ c)) * stayExp N.par.ωr x.1 ≤
            ((1 - δ) ^ (-(N.par.η / N.par.ζ)) * Births.signedPow (N.par.η / N.par.ξ) b
              (∑ h, w (ix :: past) h *
                (lowOf N.par.ξ (levelI N.par.ζ (N.V (keepTo d) h (ix :: past))) -
                  lowOf N.par.ξ c)) + criticalBound (N := N) b δ Mbound) *
              stayExp N.par.ωr x.1 :=
          mul_le_mul_of_nonneg_right hpoint hstay
        have h2 := ih ((⟨ix.1, x.2⟩ : Σ i, St i) :: past)
          (hN.act ix.1 ix.2 past hs.1 hs.2 a ha x hx) (up m (ix :: past)) (hI m (ix :: past) hm hs)
        have h3 := mul_le_mul_of_nonneg_left h2 hexp
        have h4 : criticalBound (N := N) b δ Mbound * stayExp N.par.ωr x.1 +
            expFactor N.par.ωr x.1 * (criticalBound (N := N) b δ Mbound / N.par.ωr) =
            criticalBound (N := N) b δ Mbound / N.par.ωr := by
          unfold stayExp
          field_simp
          ring
        show hf x ≤ hg x
        simp only [hf, hg]
        change Births.signedPow (N.par.η / N.par.ξ) b
              (∑ h, w (ix :: past) h *
                (lowOf N.par.ξ (levelI N.par.ζ (N.realV up q h (ix :: past) m)) -
                  lowOf N.par.ξ c)) * stayExp N.par.ωr x.1 +
            expFactor N.par.ωr x.1 *
              N.realCritical w c b len up q
                ((⟨ix.1, x.2⟩ : Σ i, St i) :: past) (up m (ix :: past)) ≤
          (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
            (Births.signedPow (N.par.η / N.par.ξ) b
                (∑ h, w (ix :: past) h *
                  (lowOf N.par.ξ (levelI N.par.ζ (N.V (keepTo d) h (ix :: past))) -
                    lowOf N.par.ξ c)) * stayExp N.par.ωr x.1 +
              expFactor N.par.ωr x.1 *
                N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q
                  ((⟨ix.1, x.2⟩ : Σ i, St i) :: past) (up m (ix :: past))) +
            criticalBound (N := N) b δ Mbound / N.par.ωr
        calc Births.signedPow (N.par.η / N.par.ξ) b
              (∑ h, w (ix :: past) h *
                (lowOf N.par.ξ (levelI N.par.ζ (N.realV up q h (ix :: past) m)) -
                  lowOf N.par.ξ c)) * stayExp N.par.ωr x.1 +
            expFactor N.par.ωr x.1 *
              N.realCritical w c b len up q
                ((⟨ix.1, x.2⟩ : Σ i, St i) :: past) (up m (ix :: past))
            ≤ ((1 - δ) ^ (-(N.par.η / N.par.ζ)) * Births.signedPow (N.par.η / N.par.ξ) b
                (∑ h, w (ix :: past) h *
                  (lowOf N.par.ξ (levelI N.par.ζ (N.V (keepTo d) h (ix :: past))) -
                    lowOf N.par.ξ c)) + criticalBound (N := N) b δ Mbound) *
                stayExp N.par.ωr x.1 +
              expFactor N.par.ωr x.1 *
                ((1 - δ) ^ (-(N.par.η / N.par.ζ)) *
                  N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q
                    ((⟨ix.1, x.2⟩ : Σ i, St i) :: past) (up m (ix :: past)) +
                  criticalBound (N := N) b δ Mbound / N.par.ωr) := add_le_add h1 h3
          _ = (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
                (Births.signedPow (N.par.η / N.par.ξ) b
                    (∑ h, w (ix :: past) h *
                      (lowOf N.par.ξ (levelI N.par.ζ (N.V (keepTo d) h (ix :: past))) -
                        lowOf N.par.ξ c)) * stayExp N.par.ωr x.1 +
                  expFactor N.par.ωr x.1 *
                    N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q
                      ((⟨ix.1, x.2⟩ : Σ i, St i) :: past) (up m (ix :: past))) +
                criticalBound (N := N) b δ Mbound / N.par.ωr := by
              linear_combination h4
      · rw [Meas.expect_add_fun]
        have h2 := Meas.expect_smul_fun ((N.base.model ix.1).moveLawOf ix.2 a)
          ((1 - δ) ^ (-(N.par.η / N.par.ζ)))
          (fun x => (Tally.critical N w c b len d).during (ix :: past) a x.1 +
            (Tally.critical N w c b len d).fade x.1 *
              N.total (Tally.critical N w c b len d) (fun m s _ => up m s) q
                ((⟨ix.1, x.2⟩ : Σ i, St i) :: past) (up m (ix :: past)))
        simp only [smul_eq_mul] at h2
        rw [h2, compound_expect_const, (hS.move ix.1 ix.2 hs.2 a ha).2, mul_one]
        rfl

/-- **The promise for long-term power with a critical level and `η ≠ ξ`**: if the robot pays from
the account of each person for what its lotteries take while the person lives, and from an account
for the excess of the critical tally over the default plan, then the lack over time for what it
will really do is at most `(1 - δ)^(-η/ζ)` times the one under the plan plus the rest of the
account for the long-term lack, plus `criticalBound / ω`.

* `N`: the hierarchy of models (implicit)
* `hN`: it is well formed: every step leads to a lower rank
* `hS`: its chances are probabilities, and the signs of the metric
* `hξ`, `hη`: the signs of the parameters of the metric
* `w`, `hw`: the weight of each person in each situation, not negative
* `c`, `hc`: the critical level, not negative
* `b`, `hb`: how much a surplus counts against a shortfall, positive
* `len`, `hl`: how long the last situation counts, at most `1 / ω`
* `d`, `hd`: the default plan; it is on the menu
* `Mbound`, `hM0`, `hMw`: a bound on the total weight in each situation, not negative
* `alive`, `h0`: who lives in which situation; whoever does not live has the weight 0
* `hG`: whoever does not live any more has no power left under the plan
* `I`: which contents of the memory are admissible (implicit)
* `left`, `hk`: what is left in the account of each person, at most `δ < 1`; the robot pays from it
  only while the person lives
* `long`, `hL`: what is left in the account for the critical tally over time
* `δ`, `hδ0`, `hδ`, `hle`: the greatest allowance of a person
* `s`: the situation
* `m`, `hm`: the content of the memory now, an admissible one

The result is an inequality. -/
theorem KeepsLot.critical_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 < N.par.η) {w : Sit ι St → H → ℝ} (hw : ∀ s h, 0 ≤ w s h) {c b : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) {len : Sit ι St → ℝ}
    (hl : ∀ s, 0 ≤ len s ∧ len s ≤ 1 / N.par.ωr) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    {Mbound : ℝ} (hM0 : 0 ≤ Mbound) (hMw : ∀ s, ∑ h, w s h ≤ Mbound)
    {alive : H → Sit ι St → Bool} (hG : ∀ h s s', alive h s = true → N.NextFor h s s' →
      alive h s' = true ∨ N.V (keepTo d) h s' = 1)
    (h0 : ∀ s h, alive h s = false → w s h = 0) {I : M → Prop} {left : H → M → ℝ} {long : M → ℝ}
    (hk : ∀ h, N.KeepsLot up q I
      (fun s p => if alive h s = true then N.personLoss d h s p else 0) (left h)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hle : ∀ h m, I m → left h m ≤ δ)
    (hL : N.KeepsLot up q I (fun s p => meanAct (N.base.menuAt s) p
      (N.excess (Tally.critical N w c b len d) d s)) long) (s : Sit ι St) {m : M} (hm : I m) :
    N.realCritical w c b len up q s m ≤
      (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
        (N.planned (Tally.critical N w c b len d) d s + long m) +
      criticalBound (N := N) b δ Mbound / N.par.ωr := by
  have hV : ∀ s m h, I m → w s h ≠ 0 →
      (1 - δ) * N.V (keepTo d) h s ≤ N.realV up q h s m := by
    intro s m h hm hg
    have ha : alive h s = true := by
      by_contra h'
      exact hg (h0 s h (Bool.eq_false_iff.2 h'))
    have hV : 0 ≤ N.V (keepTo d) h s :=
      zero_le_one.trans (one_le_V hN hS (keepTo_laws hd) h s)
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left (hle h m hm) 1) hV).trans
      ((hk h).person_ge_living hN hS hd (hG h) (fun m hm => (hle h m hm).trans hδ.le) ha hm)
  refine (realCritical_le hN hS hξ hη hw hc hb hl hd hL.laws hL.stays hδ0 hδ hV hM0 hMw s m
    hm).trans ?_
  have htot := hL.keepsAccount.planned_le hN hS (fun D hD => ⟨(Real.exp_pos _).le,
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hS.rate.le hD))⟩) s m hm
  have hG0 : 0 ≤ (1 - δ) ^ (-(N.par.η / N.par.ζ)) := Real.rpow_nonneg (sub_pos.2 hδ).le _
  have hmul := mul_le_mul_of_nonneg_left htot hG0
  linarith

/-- **The same promise, in terms of the long-term lack of the critical way to count**: replace the
value under the default plan by `(byCritical ...).long` with `planned_critical`. -/
theorem KeepsLot.critical_long_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ)
    (hη : 0 < N.par.η) {w : Sit ι St → H → ℝ} (hw : ∀ s h, 0 ≤ w s h) {c b : ℝ}
    (hc : 0 ≤ c) (hb : 0 < b) {len : Sit ι St → ℝ}
    (hl : ∀ s, 0 ≤ len s ∧ len s ≤ 1 / N.par.ωr) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    {Mbound : ℝ} (hM0 : 0 ≤ Mbound) (hMw : ∀ s, ∑ h, w s h ≤ Mbound)
    {alive : H → Sit ι St → Bool} (hG : ∀ h s s', alive h s = true → N.NextFor h s s' →
      alive h s' = true ∨ N.V (keepTo d) h s' = 1)
    (h0 : ∀ s h, alive h s = false → w s h = 0) {I : M → Prop} {left : H → M → ℝ} {long : M → ℝ}
    (hk : ∀ h, N.KeepsLot up q I
      (fun s p => if alive h s = true then N.personLoss d h s p else 0) (left h)) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ < 1) (hle : ∀ h m, I m → left h m ≤ δ)
    (hL : N.KeepsLot up q I (fun s p => meanAct (N.base.menuAt s) p
      (N.excess (Tally.critical N w c b len d) d s)) long) (s₀ s : Sit ι St) {m : M} (hm : I m) :
    N.realCritical w c b len up q s m ≤
      (1 - δ) ^ (-(N.par.η / N.par.ζ)) *
        ((N.byCritical hN c b w len).long (keepTo d) s₀ s + long m) +
      criticalBound (N := N) b δ Mbound / N.par.ωr := by
  rw [← planned_critical hN c b w len hd s₀ s]
  exact KeepsLot.critical_le hN hS hξ hη hw hc hb hl hd hM0 hMw hG h0 hk hδ0 hδ hle hL s hm

end OpenHier

end SafeAgents
