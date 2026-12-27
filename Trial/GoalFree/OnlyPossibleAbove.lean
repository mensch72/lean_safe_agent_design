import Trial.GoalFree.OnlyPossibleTwo
import Trial.GoalFree.EveryOrderIff
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Metrics for which only counts what is possible: an upper bound

**The idea.** Fix the plans, the outcomes and the delays, and let only the volumes vary. The loss is
proportional to the volumes, and for a sum of volumes it is at least the sum of the losses
(`SureForm.loss_add_le`). So there are numbers `g_y`, one for each outcome, such that the loss
is at most `∑_y u_y g_y` for all volumes `u`, and equal to it for the given ones (`exists_slope`).
Take a set of outcomes that no plan is sure to avoid. If only counts what is possible, then a free
choice among the outcomes in this set can be mixed into the situation without a change of what is
possible. So the loss of this free choice, for all its volumes, is at most the sum of these volumes
times the numbers `g_y`. Written with weights, `g_y = 2^(ρ s δ_y) b_y^(1 + ρ)`, this says that the
weights of the set add up to at least 1. So the weights are admissible for `BlockWeights`, and the
power is at most that which belongs to `BlockWeights`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-- **a supporting slope.** Let a number belong to each list of positive numbers, such that it is
multiplied by the same factor as the list, and that of a sum of two lists is at least the sum. Then
at each list it is touched from above by a linear function. The proof uses the extension theorem of
M. Riesz.

* `[Fintype Y]`, `[Nonempty Y]`: `Y` is finite; `Y` is not empty
* `hadd`: `∀ (u w : Y → ℝ), (∀ y, 0 < u y) → (∀ y, 0 < w y) → φ u + φ w ≤ φ (u + w)`
* `hsmul`: `∀ (c : ℝ) (u : Y → ℝ), 0 < c → (∀ y, 0 < u y) → φ (c • u) = c * φ u`
* `hv`: `∀ (y : Y), 0 < v y`
* `Y`: the places of a list (implicit)
* `φ`: the number that belongs to a list (implicit), with `hadd`, `hsmul`: the two properties
* `v`: the given list (implicit), with `hv`: positive

The result is the existence of the slopes `g`. -/
theorem exists_slope {Y : Type} [Fintype Y] [Nonempty Y] {φ : (Y → ℝ) → ℝ}
    (hadd : ∀ u w : Y → ℝ, (∀ y, 0 < u y) → (∀ y, 0 < w y) → φ u + φ w ≤ φ (u + w))
    (hsmul : ∀ (c : ℝ) (u : Y → ℝ), 0 < c → (∀ y, 0 < u y) → φ (c • u) = c * φ u) {v : Y → ℝ}
    (hv : ∀ y, 0 < v y) :
    ∃ g : Y → ℝ, ∑ y, v y * g y = φ v ∧ ∀ u : Y → ℝ, (∀ y, 0 < u y) → φ u ≤ ∑ y, u y * g y := by
  classical
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  let K : PointedCone ℝ ((Y → ℝ) × ℝ) :=
    { carrier := {p | p = 0 ∨ ((∀ y, 0 < p.1 y) ∧ p.2 ≤ φ p.1)}
      zero_mem' := Or.inl rfl
      add_mem' := fun {p q} hp hq => by
        rcases hp with rfl | hp
        · rwa [zero_add]
        rcases hq with rfl | hq
        · rw [add_zero]
          exact Or.inr hp
        exact Or.inr ⟨fun y => add_pos (hp.1 y) (hq.1 y),
          (add_le_add hp.2 hq.2).trans (hadd _ _ hp.1 hq.1)⟩
      smul_mem' := fun c p hp => by
        rcases hp with rfl | hp
        · exact Or.inl (smul_zero c)
        rcases eq_or_lt_of_le c.2 with h | h
        · refine Or.inl ?_
          have : c = 0 := Subtype.ext h.symm
          rw [this, zero_smul]
        · refine Or.inr ⟨fun y => mul_pos h (hp.1 y), ?_⟩
          show (c : ℝ) * p.2 ≤ φ ((c : ℝ) • p.1)
          rw [hsmul _ _ h hp.1]
          exact mul_le_mul_of_nonneg_left hp.2 h.le }
  let ι : ℝ × ℝ →ₗ[ℝ] (Y → ℝ) × ℝ :=
    ((LinearMap.toSpanSingleton ℝ (Y → ℝ) v).comp (LinearMap.fst ℝ ℝ ℝ)).prod (LinearMap.snd ℝ ℝ ℝ)
  have inj : Function.Injective ι := fun p q e => by
    have e1 : p.1 * v y₀ = q.1 * v y₀ := congrFun (Prod.mk.inj e).1 y₀
    have e2 : p.2 = q.2 := (Prod.mk.inj e).2
    exact Prod.ext (mul_right_cancel₀ (hv y₀).ne' e1) e2
  let e := LinearEquiv.ofInjective ι inj
  let f₀ : ℝ × ℝ →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).smulRight (φ v) - LinearMap.snd ℝ ℝ ℝ
  let f : ((Y → ℝ) × ℝ) →ₗ.[ℝ] ℝ := ⟨LinearMap.range ι, f₀.comp e.symm.toLinearMap⟩
  have fe : ∀ w : ℝ × ℝ, f (e w) = w.1 * φ v - w.2 := fun w => by
    show f₀ (e.symm (e w)) = _
    rw [e.symm_apply_apply]
    rfl
  obtain ⟨G, hG, hK⟩ := riesz_extension K f (fun x hx => by
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [fe]
    rcases hx with hx | hx
    · have : w = 0 := inj (hx.trans (map_zero ι).symm)
      rw [this]
      simp
    · have h1 : 0 < w.1 := (mul_pos_iff_of_pos_right (hv y₀)).1 (hx.1 y₀)
      have h2 : w.2 ≤ φ (w.1 • v) := hx.2
      rw [hsmul _ _ h1 hv] at h2
      linarith) fun q => by
    obtain ⟨a, ha⟩ : ∃ a, a = ∑ y, (|q.1 y| + 1) / v y := ⟨_, rfl⟩
    refine ⟨e (a, φ (a • v + q.1) - q.2), Or.inr ⟨fun y => ?_, ?_⟩⟩
    · show 0 < a * v y + q.1 y
      have h1 : (|q.1 y| + 1) / v y ≤ a := ha ▸ Finset.single_le_sum
        (f := fun y => (|q.1 y| + 1) / v y) (fun z _ => div_nonneg (by positivity) (hv z).le)
        (Finset.mem_univ y)
      have h2 := (div_le_iff₀ (hv y)).1 h1
      have h3 := neg_abs_le (q.1 y)
      linarith
    · show φ (a • v + q.1) - q.2 + q.2 ≤ φ (a • v + q.1)
      rw [sub_add_cancel]
  have g1 : G (0, 1) = -1 := by
    have h := (hG (e (0, 1))).trans (fe (0, 1))
    have h1 : ((e (0, 1) : LinearMap.range ι) : (Y → ℝ) × ℝ) = (0, 1) :=
      Prod.ext (zero_smul ℝ v) rfl
    rw [← h1, h]
    simp
  have g2 : ∀ (u : Y → ℝ) (r : ℝ),
      G (u, r) = ∑ y, u y * G (fun j => if y = j then 1 else 0, 0) - r := fun u r => by
    have h1 : ((u, r) : (Y → ℝ) × ℝ) = LinearMap.inl ℝ (Y → ℝ) ℝ u + r • (0, 1) := by
      refine Prod.ext ?_ ?_
      · show u = u + r • (0 : Y → ℝ)
        rw [smul_zero, add_zero]
      · show r = 0 + r * 1
        rw [mul_one, zero_add]
    rw [h1, map_add, map_smul, g1, ← LinearMap.comp_apply, LinearMap.pi_apply_eq_sum_univ,
      smul_eq_mul, mul_neg_one, sub_eq_add_neg]
    rfl
  refine ⟨fun y => G (fun j => if y = j then 1 else 0, 0), ?_, fun u hu => ?_⟩
  · have h := (hG (e (1, 0))).trans (fe (1, 0))
    have h1 : ((e (1, 0) : LinearMap.range ι) : (Y → ℝ) × ℝ) = (v, 0) :=
      Prod.ext (one_smul ℝ v) rfl
    rw [h1, g2] at h
    simpa using h
  · have h := hK (u, φ u) (Or.inr ⟨hu, le_rfl⟩)
    rw [g2] at h
    linarith

variable {X : Situation → ℝ} {ρ s : ℝ}

/-- the loss is proportional to the volumes.

* `h`, `h0`, `hS`, `ha`: `GoalFree.SureForm X (1 / ρ) s`; `0 < ρ`; `S.Ok`; `0 < a`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and the powers of sure outcomes
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays (implicit)
* `S`: the situation (implicit), with `hS`: its laws
* `a`: the factor (implicit), with `ha`: positive

The result is the equation. -/
theorem SureForm.loss_scale (h : SureForm X (1 / ρ) s) (h0 : 0 < ρ) {S : Situation} (hS : S.Ok)
    {a : ℝ} (ha : 0 < a) : (2 : ℝ) ^ (-ρ * X ⟨S.Out, S.menu, fun y => a * S.vol y, S.delay⟩)
      = a * 2 ^ (-ρ * X S) := by
  rw [rescale_vol h.shared hS ha, h.sure ha le_rfl, mul_add, Real.rpow_add two_pos, mul_comm]
  congr 1
  have : -ρ * (-(1 / ρ * Real.logb 2 a) - s * 0) = Real.logb 2 a := by
    field_simp
    ring
  rw [this, Real.rpow_logb two_pos (by norm_num) ha]

/-- **mixing in what does not change what is possible.** The outcomes of `T` are read as outcomes of
`S`. If for each plan of `S` there is a plan of `T` that leads only to what the plan of `S` can also
lead to, then a lot between the two, of which only the outcome is seen, has the same possible
outcomes as `S`, and the volumes add up.

* `h`, `h0`, `hr`, `ho`: `GoalFree.SureForm X (1 / ρ) s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean (-ρ)
  X`; `GoalFree.AxiomOnlyPossible X`
* `hS`, `hT`, `hd`: `S.Ok`; `T.Ok`; `∀ (z : T.Out), T.delay z ≤ S.delay (g z)`
* `hl`: `∀ i, ∃ j, ∀ z, T.menu.law j z ≠ 0 → S.menu.law i (g z) ≠ 0`
* `hw`: `∀ (F : S.Out → ℝ), ∑ y, w y * F y = ∑ y, S.vol y * F y + ∑ z, T.vol z * F (g z)`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and the powers of sure outcomes,
  `hr`: after a seen lot it takes the mean of order `−ρ`, `ho`: only counts what is possible
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays (implicit)
* `S`, `T`: the situation and what is mixed in (implicit), with `hS`, `hT`: their laws
* `g`: how the outcomes of `T` are read, with `hd`: nothing comes sooner, `hl`: each plan of `S` has
  a fitting plan of `T`
* `w`: the volumes together (implicit), with `hw`: their value

The result is the inequality for the losses `2^(−ρ X)`. -/
theorem SureForm.loss_add_le (h : SureForm X (1 / ρ) s)
    (h0 : 0 < ρ) (hr : AxiomSeenLotMean (-ρ) X) (ho : AxiomOnlyPossible X) {S T : Situation}
    (hS : S.Ok) (hT : T.Ok) (g : T.Out → S.Out) (hd : ∀ z, T.delay z ≤ S.delay (g z))
    (hl : ∀ i, ∃ j, ∀ z, T.menu.law j z ≠ 0 → S.menu.law i (g z) ≠ 0) {w : S.Out → ℝ}
    (hw : ∀ (F : S.Out → ℝ), ∑ y, w y * F y = ∑ y, S.vol y * F y + ∑ z, T.vol z * F (g z)) :
    (2 : ℝ) ^ (-ρ * X S) + 2 ^ (-ρ * X T) ≤ 2 ^ (-ρ * X ⟨S.Out, S.menu, w, S.delay⟩) := by
  classical
  choose j hj using hl
  have c0 : (0 : ℝ) < 1 / 2 := by norm_num
  have c1 : (1 / 2 : ℝ) < 1 := by norm_num
  have ok2 : ∀ {U : Situation}, U.Ok →
      (⟨U.Out, U.menu, fun y => 2 * U.vol y, U.delay⟩ : Situation).Ok := fun hU =>
    ⟨hU.menu, fun y => mul_pos two_pos (hU.vol y), hU.delay⟩
  have okE := ok_either (ok2 hS) (ok2 hT) c0 c1
  have w0 : ∀ y, 0 < w y := fun y => by
    have e := hw fun y' => if y' = y then 1 else 0
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
    rw [e]
    refine add_pos_of_pos_of_nonneg (hS.vol y) (Finset.sum_nonneg fun z _ => ?_)
    split_ifs
    exacts [(hT.vol z).le, le_rfl]
  have okS : (⟨S.Out, S.menu, w, S.delay⟩ : Situation).Ok := ⟨hS.menu, w0, hS.delay⟩
  obtain ⟨L, hL⟩ : ∃ L : S.menu.Opt → S.Out → ℝ, L = fun i y =>
    1 / 2 * S.menu.law i y + 1 / 2 * ∑ z, T.menu.law (j i) z * if g z = y then 1 else 0 := ⟨_, rfl⟩
  have m0 : ∀ i y, 0 ≤ ∑ z, T.menu.law (j i) z * if g z = y then (1 : ℝ) else 0 := fun i y =>
    Finset.sum_nonneg fun z _ => mul_nonneg ((hT.menu _).1 z) (by split_ifs <;> norm_num)
  have okL : (⟨S.menu.Opt, L⟩ : Menu S.Out).Ok := fun i => ⟨fun y => by
    rw [hL]
    exact add_nonneg (mul_nonneg c0.le ((hS.menu i).1 y)) (mul_nonneg c0.le (m0 i y)), by
    show ∑ y, L i y = 1
    have e1 : ∑ y, ∑ z, T.menu.law (j i) z * (if g z = y then (1 : ℝ) else 0) = 1 := by
      refine Finset.sum_comm.trans (Eq.trans ?_ (hT.menu (j i)).2)
      exact Finset.sum_congr rfl fun z _ => by simp
    rw [hL]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [e1, (hS.menu i).2]
    norm_num⟩
  have okR : (⟨S.Out, ⟨S.menu.Opt, L⟩, w, S.delay⟩ : Situation).Ok := ⟨okL, w0, hS.delay⟩
  have same : X ⟨S.Out, ⟨S.menu.Opt, L⟩, w, S.delay⟩ = X ⟨S.Out, S.menu, w, S.delay⟩ := by
    refine ho ⟨S.Out, S.menu, w, S.delay⟩ L okS okL fun i y => ?_
    show L i y = 0 ↔ S.menu.law i y = 0
    rw [hL]
    show 1 / 2 * S.menu.law i y + 1 / 2 * (∑ z, T.menu.law (j i) z * if g z = y then 1 else 0) = 0
      ↔ _
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := (hS.menu i).1 y
      have := m0 i y
      linarith
    · rw [e, Finset.sum_eq_zero fun z _ => ?_]
      · norm_num
      · split_ifs with hz
        · by_contra h'
          exact hj i z (left_ne_zero_of_mul h') (hz ▸ e)
        · rw [mul_zero]
  have le : X ⟨S.Out, ⟨S.menu.Opt, L⟩, w, S.delay⟩ ≤ X (Situation.either (1 / 2)
      ⟨S.Out, S.menu, fun y => 2 * S.vol y, S.delay⟩
      ⟨T.Out, T.menu, fun y => 2 * T.vol y, T.delay⟩) := by
    refine le_of_simulated h.shared okE okR (Sum.elim (fun y y' => if y = y' then 1 else 0)
      fun z y' => if g z = y' then 1 else 0) ⟨fun o y' => ?_, fun o => ?_⟩ (fun y' => ?_)
      (fun o y' ho' => ?_) fun i => ⟨(i, j i), fun y' => ?_⟩
    · rcases o with y | z
      · show (0 : ℝ) ≤ if y = y' then 1 else 0
        split_ifs <;> norm_num
      · show (0 : ℝ) ≤ if g z = y' then 1 else 0
        split_ifs <;> norm_num
    · rcases o with y | z
      · show ∑ y', (if y = y' then (1 : ℝ) else 0) = 1
        simp
      · show ∑ y', (if g z = y' then (1 : ℝ) else 0) = 1
        simp
    · refine Eq.trans ?_ (Fintype.sum_sum_type _).symm
      show w y' = ∑ y, 1 / 2 * (2 * S.vol y) * (if y = y' then 1 else 0)
        + ∑ z, (1 - 1 / 2) * (2 * T.vol z) * (if g z = y' then 1 else 0)
      have e := hw fun y => if y = y' then 1 else 0
      rw [Finset.sum_congr rfl fun y _ => by
          rw [← mul_assoc, one_div_mul_cancel two_ne_zero, one_mul],
        Finset.sum_congr (s₁ := (Finset.univ : Finset T.Out)) rfl fun z _ => by
          rw [show (1 - 1 / 2 : ℝ) * (2 * T.vol z) = T.vol z by ring], ← e]
      simp
    · rcases o with y | z
      · have : y = y' := by
          by_contra hc
          exact ho' (ite_eq_right hc)
        exact this ▸ le_rfl
      · have : g z = y' := by
          by_contra hc
          exact ho' (ite_eq_right hc)
        exact this ▸ hd z
    · refine Eq.trans ?_ (Fintype.sum_sum_type _).symm
      show L i y' = ∑ y, 1 / 2 * S.menu.law i y * (if y = y' then 1 else 0)
        + ∑ z, (1 - 1 / 2) * T.menu.law (j i) z * (if g z = y' then 1 else 0)
      rw [hL]
      simp only [mul_assoc, ← Finset.mul_sum]
      norm_num
  have key := (loss_le_iff h0).2 le
  rw [same, either_mean h.shared hr (ok2 hS) (ok2 hT) c0 c1, h.loss_scale h0 hS two_pos,
    h.loss_scale h0 hT two_pos] at key
  linarith

/-- **the upper bound: the power that belongs to `BlockWeights`.**

* `h`, `h0`, `hr`, `ho`, `hS`: `GoalFree.SureForm X (1 / ρ) s`; `0 < ρ`; `GoalFree.AxiomSeenLotMean
  (-ρ) X`; `GoalFree.AxiomOnlyPossible X`; `S.Ok`
* `X`: the metric (implicit), with `h`: it meets the shared axioms, and the powers of sure outcomes,
  `hr`: after a seen lot it takes the mean of order `−ρ`, `ho`: only counts what is possible
* `ρ`: minus the order of the mean after a seen lot (implicit), with `h0`: positive
* `s`: the rate of the delays (implicit)
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem SureForm.le_block (h : SureForm X (1 / ρ) s) (h0 : 0 < ρ)
    (hr : AxiomSeenLotMean (-ρ) X) (ho : AxiomOnlyPossible X) {S : Situation} (hS : S.Ok) :
    X S ≤ weightPower BlockWeights ρ s S := by
  classical
  have t0 : 0 < 1 + ρ := by linarith
  obtain ⟨i₀⟩ : Nonempty S.menu.Opt := S.menu.ne
  obtain ⟨y₁, -⟩ := hS.exists_possible i₀
  have neY : Nonempty S.Out := ⟨y₁⟩
  have okv : ∀ {u : S.Out → ℝ}, (∀ y, 0 < u y) → (⟨S.Out, S.menu, u, S.delay⟩ : Situation).Ok :=
    fun hu => ⟨hS.menu, hu, hS.delay⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (S.Out → ℝ) → ℝ, φ = fun u =>
    (2 : ℝ) ^ (-ρ * X ⟨S.Out, S.menu, u, S.delay⟩) := ⟨_, rfl⟩
  have φ0 : ∀ u, 0 < φ u := fun u => by
    rw [hφ]
    exact Real.rpow_pos_of_pos two_pos _
  -- a supporting slope
  obtain ⟨g, g1, g2⟩ := exists_slope (φ := φ) (fun u w hu hw => by
      rw [hφ]
      exact SureForm.loss_add_le h h0 hr ho (okv hu) (okv hw) id (fun _ => le_rfl)
        (fun i => ⟨i, fun _ hz => hz⟩) fun F => by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ => add_mul _ _ _)
    (fun c u hc hu => by
      rw [hφ]
      exact h.loss_scale h0 (okv hu) hc) hS.vol
  have gS : ∑ y, S.vol y * g y = 2 ^ (-ρ * X S) := g1.trans (by rw [hφ])
  have g0 : ∀ y, 0 ≤ g y := fun y => by
    by_contra hy
    push Not at hy
    obtain ⟨c, hc⟩ : ∃ c, c = (φ S.vol + 1) / -g y := ⟨_, rfl⟩
    have c0 : 0 < c := hc ▸ div_pos (add_pos (φ0 _) one_pos) (neg_pos.2 hy)
    have l := g2 (fun z => S.vol z + if z = y then c else 0) fun z => by
      have := hS.vol z
      split_ifs <;> linarith
    have e : ∑ z, (S.vol z + if z = y then c else 0) * g z = φ S.vol + c * g y := by
      simp only [add_mul, Finset.sum_add_distrib, g1, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [e] at l
    have e2 : c * g y = -(φ S.vol + 1) := by
      rw [hc, div_neg, neg_mul, div_mul_cancel₀ _ hy.ne]
    have := φ0 fun z => S.vol z + if z = y then c else 0
    linarith
  -- the weights
  obtain ⟨b, hb⟩ : ∃ b : S.Out → ℝ, b = fun y =>
    (g y * 2 ^ (-(ρ * (s * S.delay y)))) ^ (1 / (1 + ρ)) := ⟨_, rfl⟩
  have p0 : ∀ y, 0 ≤ g y * 2 ^ (-(ρ * (s * S.delay y))) := fun y =>
    mul_nonneg (g0 y) (Real.rpow_nonneg two_pos.le _)
  have b0 : ∀ y, 0 ≤ b y := fun y => by
    rw [hb]
    exact Real.rpow_nonneg (p0 y) _
  have bt : ∀ y, b y ^ (1 + ρ) = g y * 2 ^ (-(ρ * (s * S.delay y))) := fun y => by
    rw [hb]
    show ((g y * 2 ^ (-(ρ * (s * S.delay y)))) ^ (1 / (1 + ρ))) ^ (1 + ρ) = _
    rw [← Real.rpow_mul (p0 y), one_div_mul_cancel t0.ne', Real.rpow_one]
  have wS : weightSum ρ s S b = 2 ^ (-ρ * X S) := by
    rw [weightSum, ← gS]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [bt, lossWeight, mul_mul_mul_comm, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero,
      mul_one]
  refine (loss_le_iff h0).1 ?_
  rw [blockWeights_rule.two_rpow h0 s hS, ← wS]
  refine blockWeights_rule.loss_le hS ⟨b0, fun C hC => ?_⟩
  obtain ⟨y₀, hy₀, -⟩ := hC i₀
  have ne : Nonempty {y // y ∈ C} := ⟨⟨y₀, hy₀⟩⟩
  have main : ∀ ε : ℝ, 0 < ε → 1 ≤ ∑ y ∈ C, (b y + ε) := fun ε ε0 => by
    have be : ∀ y, 0 < b y + ε := fun y => add_pos_of_nonneg_of_pos (b0 y) ε0
    obtain ⟨a, ha⟩ : ∃ a : {y // y ∈ C} → ℝ, a = fun y : {y // y ∈ C} =>
      2 ^ (-(ρ * (s * S.delay y.1))) * (b y.1 + ε) ^ (-ρ) := ⟨_, rfl⟩
    have a0 : ∀ y, 0 < a y := fun y => by
      rw [ha]
      exact mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos (be y) _)
    have okT : (pick {y // y ∈ C} a fun y => S.delay y).Ok := ok_pick a0 fun y => hS.delay y
    obtain ⟨w, hw⟩ : ∃ w : S.Out → ℝ, w = fun y =>
      S.vol y + ∑ z : {y // y ∈ C}, if z.1 = y then a z else 0 := ⟨_, rfl⟩
    have hwF : ∀ F : S.Out → ℝ, ∑ y, w y * F y
        = ∑ y, S.vol y * F y + ∑ z : {y // y ∈ C}, a z * F z.1 := fun F => by
      rw [hw]
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp
    have w0 : ∀ y, 0 < w y := fun y => by
      rw [hw]
      refine add_pos_of_pos_of_nonneg (hS.vol y) (Finset.sum_nonneg fun z _ => ?_)
      split_ifs
      exacts [(a0 z).le, le_rfl]
    have l1 := SureForm.loss_add_le h h0 hr ho hS okT (fun z : {y // y ∈ C} => z.1)
      (fun _ => le_rfl) (fun i => by
        obtain ⟨y, hy, hy'⟩ := hC i
        refine ⟨(⟨y, hy⟩ : {y // y ∈ C}), fun z hz => ?_⟩
        have : z = (⟨y, hy⟩ : {y // y ∈ C}) := by
          by_contra hc
          exact hz (ite_eq_right hc)
        rw [this]
        exact hy') hwF
    have l2 := g2 w w0
    rw [hwF, gS] at l2
    have l3 : (2 : ℝ) ^ (-ρ * X (pick {y // y ∈ C} a fun y => S.delay y))
        ≤ ∑ z : {y // y ∈ C}, a z * g z.1 := by
      have : φ w = 2 ^ (-ρ * X ⟨S.Out, S.menu, w, S.delay⟩) := by rw [hφ]
      linarith
    have e1 : ∀ z : {y // y ∈ C}, sureCount (1 / ρ) s (a z) (S.delay z) = b z + ε := fun z => by
      rw [sureCount, ha]
      show (2 ^ (-(ρ * (s * S.delay z))) * (b z + ε) ^ (-ρ)) ^ (-(1 / ρ))
        * 2 ^ (-(s * S.delay z)) = _
      rw [Real.mul_rpow (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg (be z).le _),
        ← Real.rpow_mul two_pos.le, ← Real.rpow_mul (be z).le, neg_mul_neg, neg_mul_neg,
        mul_one_div_cancel h0.ne', Real.rpow_one, mul_right_comm, ← Real.rpow_add two_pos]
      have : ρ * (s * S.delay z) * (1 / ρ) + -(s * S.delay z) = 0 := by
        field_simp
        ring
      rw [this, Real.rpow_zero, one_mul]
    rw [two_rpow_neg_mul, h.two_rpow_pick _ _ _ a0 fun y => hS.delay y,
      Finset.sum_congr rfl fun z _ => e1 z] at l3
    have e2 : ∀ z : {y // y ∈ C}, a z * g z.1 ≤ b z + ε := fun z => by
      have : a z * g z.1 = (b z + ε) ^ (-ρ) * b z ^ (1 + ρ) := by
        rw [bt, ha]
        ring
      rw [this]
      calc _ ≤ (b z + ε) ^ (-ρ) * (b z + ε) ^ (1 + ρ) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (b0 z) (by linarith) t0.le) (Real.rpow_nonneg (be z).le _)
        _ = b z + ε := by
            rw [← Real.rpow_add (be z)]
            have : -ρ + (1 + ρ) = 1 := by ring
            rw [this, Real.rpow_one]
    have l4 := l3.trans (Finset.sum_le_sum fun z _ => e2 z)
    have e3 : ∑ z : {y // y ∈ C}, (b z + ε) = ∑ y ∈ C, (b y + ε) :=
      Finset.sum_coe_sort C fun y => b y + ε
    rw [e3] at l4
    obtain ⟨B, hB⟩ : ∃ B, B = ∑ y ∈ C, (b y + ε) := ⟨_, rfl⟩
    have B0 : 0 < B := hB ▸ Finset.sum_pos (fun y _ => be y) ⟨y₀, hy₀⟩
    rw [← hB] at l4 ⊢
    by_contra hc
    push Not at hc
    have : 1 < B ^ (-ρ) := Real.one_lt_rpow_of_pos_of_lt_one_of_neg B0 hc (neg_neg_of_pos h0)
    linarith
  have n0 : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.2 ⟨y₀, hy₀⟩
  refine le_of_forall_pos_le_add fun ε ε0 => (main (ε / C.card) (div_pos ε0 n0)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ n0.ne']

end GoalFree

end SafeAgents
