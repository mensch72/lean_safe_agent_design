import Trial.GoalFree.ProspectsFamilyList

/-!
# Prospects with fixed times are close to situations (trial, for review)

Steps on the way to `ProspectsAgree.lean`. A prospect all of whose outcomes have a fixed time each
(`Prospect.timed`) differs from a situation in two respects: there may be infinitely many plans, and
nothing may come of a plan. Neither matters much. Finitely many plans `g i` suffice up to a factor 2
in the chances (`exists_net`), and it can be shown at a bounded cost that nothing has come of a plan
(`Prospect.shown`).

**Main result.** `ProspectOptionAxioms.timed_le`: if two metrics `X` and `Y` meet the list
`ProspectOptionAxioms`, and `X` is at most `Y` on all situations, then for each prospect with fixed
times `X` is, up to a constant that does not depend on the prospect, at most `Y` of the choice
between the prospect and one sure outcome.

**Status**: proved with the standard axioms only; no `sorry`. New definitions, devices of the
proof: `Prospect.timed`, `Prospect.shown`.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

variable {X Y : Prospect → ℝ} {A Ω : Type} [Fintype Ω]

/-! ### Mixtures of finitely many plans -/

/-- a way to draw one of finitely many things, as a law on all things.

* `B`: the plans of the second prospect (implicit)
* `[Fintype I]`: `I` is finite
* `hw`: `GoalFree.IsLaw w`
* `I`: the names of the things that are drawn, finitely many (implicit)
* `w`: their chances (implicit), with `hw`: a law
* `g`: the things

The result is the law, with the rule for sums. -/
theorem exists_pmf {I B : Type} [Fintype I] {w : I → ℝ} (hw : IsLaw w) (g : I → B) :
    ∃ q : PMF B, ∀ F : B → ℝ≥0∞, ∑' b, q b * F b = ∑ i, ENNReal.ofReal (w i) * F (g i) := by
  classical
  have h1 : ∑ i, ENNReal.ofReal (w i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => hw.1 i, hw.2, ENNReal.ofReal_one]
  refine ⟨(PMF.ofFintype (fun i => ENNReal.ofReal (w i)) h1).map g, fun F => ?_⟩
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [tsum_comm, tsum_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tsum_eq_single (g i) fun b hb => by rw [ite_eq_right hb, zero_mul], ite_eq_left rfl]
  rfl

/-- **mixtures of finitely many plans add nothing.**

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`, `[Nonempty A]`, `[Nonempty B]`: `Ω` is finite; `A` is not empty; `B` is not empty
* `hX`: `GoalFree.Prospect.AxiomMorePlans X`
* `hP`: `{ Out := Ω, fin := inst✝², Opt := A, ne := inst✝¹, law := P, vol := v }.Ok`
* `hQ`: `{ Out := Ω, fin := inst✝², Opt := B, ne := inst✝, law := Q, vol := v }.Ok`
* `X`: the metric (implicit), with `hX`: the axiom on further plans
* `v`, `A`, `B`, `P`, `Q`: as in the axiom (implicit), with `hP`, `hQ`: the laws of the prospects
* `h`: to each plan of the first prospect a way to draw one of finitely many plans of the second

The result is the inequality. -/
theorem Prospect.AxiomMorePlans.mix (hX : Prospect.AxiomMorePlans X) {v : Ω → ℝ} {A B : Type}
    [Nonempty A] [Nonempty B] {P : A → Ω → Measure ℝ} {Q : B → Ω → Measure ℝ}
    (hP : (⟨Ω, A, P, v⟩ : Prospect).Ok) (hQ : (⟨Ω, B, Q, v⟩ : Prospect).Ok)
    (h : ∀ a, ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (g : I → B), IsLaw w ∧
      ∀ y t, P a y (Iic t) ≤ ∑ i, ENNReal.ofReal (w i) * Q (g i) y (Iic t)) :
    X ⟨Ω, A, P, v⟩ ≤ X ⟨Ω, B, Q, v⟩ := by
  refine hX Ω v A B P Q hP hQ fun a => ?_
  obtain ⟨I, _, w, g, hw, hb⟩ := h a
  obtain ⟨q, hq⟩ := exists_pmf hw g
  exact ⟨q, fun y t => (hb y t).trans (hq fun b => Q b y (Iic t)).ge⟩

/-! ### Finitely many plans suffice up to a factor -/

/-- **Finitely many plans suffice up to a factor 2 in the chances**: half of the chances of each
plan are at most those of a way to draw one of them.

* `[Fintype Ω]`, `[Nonempty A]`, `[Nonempty Ω]`: `Ω` is finite; `A` is not empty; `Ω` is not empty
* `h0`, `h1`: `∀ (a : A) (y : Ω), 0 ≤ q a y`; `∀ (a : A) (y : Ω), q a y ≤ 1`
* `A`, `Ω`: the plans, and the outcomes, finitely many (implicit), at least one of each
* `q`: the chances (implicit), with `h0`, `h1`: between 0 and 1

The result is the choice `g` of the finitely many plans, and for each plan the way to draw. -/
theorem exists_net [Nonempty A] [Nonempty Ω] {q : A → Ω → ℝ} (h0 : ∀ a y, 0 ≤ q a y)
    (h1 : ∀ a y, q a y ≤ 1) : ∃ (I : Type) (_ : Fintype I) (g : I → A), ∀ a, ∃ w : I → ℝ,
      IsLaw w ∧ ∀ y, q a y / 2 ≤ ∑ i, w i * q (g i) y := by
  classical
  -- for each outcome that can come a plan under which it can
  have hb : ∀ y, ∃ b, (∃ a, 0 < q a y) → 0 < q b y := fun y => by
    by_cases h : ∃ a, 0 < q a y
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨Classical.arbitrary A, fun h' => absurd h' h⟩
  choose b hb using hb
  have hc : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨δ, hδ, d0⟩ : ∃ δ : ℝ, (∀ y, (∃ a, 0 < q a y) → δ ≤ q (b y) y) ∧ 0 < δ := by
    have ev : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ y, (∃ a, 0 < q a y) → δ ≤ q (b y) y :=
      eventually_all.2 fun y => by
        by_cases h : ∃ a, 0 < q a y
        · filter_upwards [Ioo_mem_nhdsGT (hb y h)] with δ hδ _
          exact hδ.2.le
        · exact Eventually.of_forall fun δ h' => absurd h' h
    exact (ev.and self_mem_nhdsWithin).exists
  have hT : TotallyBounded (range q) :=
    (isCompact_univ_pi fun _ : Ω => isCompact_Icc (a := (0 : ℝ)) (b := 1)).totallyBounded.subset
      (by rintro _ ⟨a, rfl⟩ y _; exact ⟨h0 a y, h1 a y⟩)
  obtain ⟨t, ht, hf, hcov⟩ := Metric.finite_approx_of_totallyBounded hT _ (div_pos d0 hc)
  have := hf.fintype
  choose c hcq using fun u : t => ht u.2
  refine ⟨t ⊕ Ω, inferInstance, Sum.elim c b, fun a => ?_⟩
  obtain ⟨u, hu, hau⟩ := mem_iUnion₂.1 (hcov ⟨a, rfl⟩)
  refine ⟨Sum.elim (fun i => if i = ⟨u, hu⟩ then 1 / 2 else 0) fun _ =>
    1 / (2 * (Fintype.card Ω : ℝ)), ⟨fun i => ?_, ?_⟩, fun y => ?_⟩
  · rcases i with i | i
    · simp only [Sum.elim_inl]
      split_ifs <;> norm_num
    · simp only [Sum.elim_inr]
      positivity
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    norm_num
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    have e1 : q (c ⟨u, hu⟩) y = u y := congrFun (hcq ⟨u, hu⟩) y
    have hy : |q a y - u y| < δ / Fintype.card Ω :=
      (dist_pi_lt_iff (div_pos d0 hc)).1 (Metric.mem_ball.1 hau) y
    have hsum : 1 / (2 * (Fintype.card Ω : ℝ)) * q (b y) y
        ≤ ∑ y', 1 / (2 * (Fintype.card Ω : ℝ)) * q (b y') y :=
      Finset.single_le_sum (f := fun y' => 1 / (2 * (Fintype.card Ω : ℝ)) * q (b y') y)
        (fun y' _ => mul_nonneg (by positivity) (h0 _ _)) (Finset.mem_univ y)
    rw [e1]
    by_cases h : ∃ a, 0 < q a y
    · have h2 : 1 / (2 * (Fintype.card Ω : ℝ)) * δ
          ≤ 1 / (2 * (Fintype.card Ω : ℝ)) * q (b y) y :=
        mul_le_mul_of_nonneg_left (hδ y h) (by positivity)
      have h3 : 1 / (2 * (Fintype.card Ω : ℝ)) * δ = δ / Fintype.card Ω / 2 := by field_simp
      have h4 := (abs_lt.1 hy).2
      linarith
    · have h5 : q a y = 0 := le_antisymm (not_lt.1 fun h' => h ⟨a, h'⟩) (h0 a y)
      have h6 : 0 ≤ u y := e1 ▸ h0 _ _
      have h7 : 0 ≤ 1 / (2 * (Fintype.card Ω : ℝ)) * q (b y) y :=
        mul_nonneg (by positivity) (h0 _ _)
      rw [h5]
      linarith

/-! ### Fixed times, and a failure that is seen -/

namespace Prospect

/-- **A prospect with a fixed time for each outcome.** (A device of the proof.)

* `A`, `Ω`: the plans; the outcomes, finitely many (implicit)
* `[Fintype Ω]`, `[Nonempty A]`: `Ω` is finite; `A` is not empty
* `q`: the chance of each outcome under each plan
* `v`, `d`: the volumes and the times of the outcomes

The result is a prospect; the chances of a plan need not add up to 1. -/
noncomputable def timed [Nonempty A] (q : A → Ω → ℝ) (v d : Ω → ℝ) : Prospect where
  Out := Ω
  Opt := A
  law := fun a y => ENNReal.ofReal (q a y) • Measure.dirac (d y)
  vol := v

/-- **Finitely many of these plans, such that a failure is seen**: if nothing comes of a plan, a
further outcome of volume 1 comes at once. (A device of the proof.)

* `A`, `Ω`, `I`: the plans; the outcomes, finitely many; the names of the things that are drawn,
  finitely many (implicit)
* `[Fintype Ω]`, `[Fintype I]`, `[Nonempty I]`: `Ω` is finite; `I` is finite; `I` is not empty
* `q`, `v`, `d`: as in `Prospect.timed`
* `g`: the finitely many plans

The result is a situation. -/
noncomputable def shown {I : Type} [Fintype I] [Nonempty I] (q : A → Ω → ℝ) (v d : Ω → ℝ)
    (g : I → A) : Situation where
  Out := Ω ⊕ Unit
  menu := ⟨I, fun i => Sum.elim (q (g i)) fun _ => 1 - ∑ y, q (g i) y⟩
  vol := Sum.elim v fun _ => 1
  delay := Sum.elim d fun _ => 0

variable {q : A → Ω → ℝ} {v d : Ω → ℝ}

/-- the laws of a prospect with fixed times.

* `A`, `Ω`: the plans; the outcomes, finitely many (implicit)
* `[Fintype Ω]`, `[Nonempty A]`: `Ω` is finite; `A` is not empty
* `h0`, `h1`, `hv`, `hd`: `∀ (a : A) (y : Ω), 0 ≤ q a y`; `∀ (a : A), ∑ y, q a y ≤ 1`; `∀ (y : Ω), 0
  < v y`; `∀ (y : Ω), 0 ≤ d y`
* `hs`: `∃ a y, 0 < q a y`
* `q`, `v`, `d`: as in `Prospect.timed` (implicit), with `h0`: no negative chances, `h1`: of sum at
  most 1, `hv`: positive volumes, `hd`: nothing comes before now, `hs`: something can come

The result is `Prospect.Ok`. -/
theorem ok_timed [Nonempty A] (h0 : ∀ a y, 0 ≤ q a y) (h1 : ∀ a, ∑ y, q a y ≤ 1)
    (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y) (hs : ∃ a y, 0 < q a y) : (timed q v d).Ok where
  mass := fun a => by
    have e : ∀ y, (ENNReal.ofReal (q a y) • Measure.dirac (d y) : Measure ℝ) univ
        = ENNReal.ofReal (q a y) := fun y => by
      rw [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one]
    have h2 : ∑ y : Ω, ENNReal.ofReal (q a y) ≤ 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ => h0 a y]
      exact ENNReal.ofReal_le_one.2 (h1 a)
    exact (Finset.sum_congr rfl fun y _ => e y).le.trans h2
  later := fun a y => by
    show (ENNReal.ofReal (q a y) • Measure.dirac (d y) : Measure ℝ) (Iio 0) = 0
    rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
      indicator_of_notMem (by simpa using hd y), smul_zero]
  vol := hv
  some := by
    obtain ⟨a, y, h⟩ := hs
    refine ⟨a, y, fun h' => ?_⟩
    have h2 : (ENNReal.ofReal (q a y) • Measure.dirac (d y) : Measure ℝ) univ = 0 := by
      have h3 : (ENNReal.ofReal (q a y) • Measure.dirac (d y) : Measure ℝ) = 0 := h'
      rw [h3]
      rfl
    rw [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_eq_zero] at h2
    linarith

/-- the laws of the situation in which a failure is seen.

* `A`, `Ω`, `I`: the plans; the outcomes, finitely many; the names of the things that are drawn,
  finitely many (implicit)
* `[Fintype Ω]`, `[Fintype I]`, `[Nonempty I]`: `Ω` is finite; `I` is finite; `I` is not empty
* `q`: an element of `A → Ω → ℝ`
* `v`, `d`: a number for each outcome (implicit)
* `h0`, `h1`, `hv`, `hd`: `∀ (a : A) (y : Ω), 0 ≤ q a y`; `∀ (a : A), ∑ y, q a y ≤ 1`; `∀ (y : Ω), 0
  < v y`; `∀ (y : Ω), 0 ≤ d y`
* `q`, `v`, `d` (implicit), with `h0`, `h1`, `hv`, `hd` as in `ok_timed`
* `g`: the finitely many plans

The result is `Situation.Ok`. -/
theorem ok_shown {I : Type} [Fintype I] [Nonempty I] (h0 : ∀ a y, 0 ≤ q a y)
    (h1 : ∀ a, ∑ y, q a y ≤ 1) (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y) (g : I → A) :
    (shown q v d g).Ok where
  menu := fun i => ⟨fun y => by
      cases y with
      | inl y => exact h0 _ y
      | inr z => exact sub_nonneg.2 (h1 _), by
      refine (Fintype.sum_sum_type _).trans ?_
      have h2 : ∑ _u : Unit, (1 - ∑ y, q (g i) y) = 1 - ∑ y, q (g i) y := Fintype.sum_unique _
      show ∑ y, q (g i) y + ∑ _u : Unit, (1 - ∑ y, q (g i) y) = 1
      rw [h2, add_sub_cancel]⟩
  vol := fun y => by
    cases y with
    | inl y => exact hv y
    | inr z => exact one_pos
  delay := fun y => by
    cases y with
    | inl y => exact hd y
    | inr z => exact le_rfl

end Prospect

open Prospect

variable {q : A → Ω → ℝ} {v d : Ω → ℝ}

/-- **Finitely many plans, and a failure that is seen, cost at most what a failure with the chance
1/2 costs.**

* `A`, `Ω`, `I`: the plans; the outcomes, finitely many; the names of the things that are drawn,
  finitely many (implicit)
* `[Fintype Ω]`, `[Nonempty A]`, `[Fintype I]`, `[Nonempty I]`: `Ω` is finite; `A` is not empty; `I`
  is finite; `I` is not empty
* `q`: an element of `A → Ω → ℝ`
* `v`, `d`: a number for each outcome (implicit)
* `hX`, `h0`, `h1`, `hv`: `GoalFree.ProspectOptionAxioms X`; `∀ (a : A) (y : Ω), 0 ≤ q a y`; `∀ (a :
  A), ∑ y, q a y ≤ 1`; `∀ (y : Ω), 0 < v y`
* `hd`, `hs`: `∀ (y : Ω), 0 ≤ d y`; `∃ a y, 0 < q a y`
* `hg`: `∀ (a : A), ∃ w, GoalFree.IsLaw w ∧ ∀ (y : Ω), q a y / 2 ≤ ∑ i, w i * q (g i) y`
* `X`: the metric (implicit), with `hX`: the list of axioms
* `q`, `v`, `d` (implicit), with `h0`, `h1`, `hv`, `hd`, `hs` as in `ok_timed`
* `g`: the finitely many plans (implicit), with `hg`: the property from `exists_net`

The result is the inequality. -/
theorem ProspectOptionAxioms.timed_le_shown (hX : ProspectOptionAxioms X) [Nonempty A]
    (h0 : ∀ a y, 0 ≤ q a y) (h1 : ∀ a, ∑ y, q a y ≤ 1) (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y)
    (hs : ∃ a y, 0 < q a y) {I : Type} [Fintype I] [Nonempty I] {g : I → A}
    (hg : ∀ a, ∃ w : I → ℝ, IsLaw w ∧ ∀ y, q a y / 2 ≤ ∑ i, w i * q (g i) y) :
    X (timed q v d) + X (point (1 / 2) 1 0) ≤ X (shown q v d g).toProspect := by
  have hT := ok_timed h0 h1 hv hd hs
  have hT2 := hT.thin (p := 1 / 2) (by norm_num) (by norm_num)
  have u1 : ∀ _ : Unit, (0 : ℝ) < 1 := fun _ => one_pos
  rw [← hX.thin_eq hT (by norm_num) (by norm_num), ← hX.outOfReach _ Unit _ hT2 u1]
  refine hX.morePlans.mix (hT2.idle u1) (ok_shown h0 h1 hv hd g).toProspect fun a => ?_
  obtain ⟨w, hw, hle⟩ := hg a
  refine ⟨I, inferInstance, w, fun i => i, hw, fun y t => ?_⟩
  cases y with
  | inl y =>
    show (ENNReal.ofReal (1 / 2) • ENNReal.ofReal (q a y) • Measure.dirac (d y) : Measure ℝ)
      (Iic t) ≤ ∑ i, ENNReal.ofReal (w i)
        * (ENNReal.ofReal (q (g i) y) • Measure.dirac (d y) : Measure ℝ) (Iic t)
    simp only [_root_.smul_apply, smul_eq_mul, ← mul_assoc]
    rw [← Finset.sum_mul]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_mul (by norm_num)]
    simp only [← ENNReal.ofReal_mul (hw.1 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (hw.1 i) (h0 _ y)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hle y))
    ring
  | inr z =>
    show (0 : Measure ℝ) (Iic t) ≤ _
    simp

/-- **To see that nothing has come of a plan costs at most what a failure with the chance 1/2 costs,
if one sure outcome may be chosen instead.**

* `A`, `Ω`, `I`: the plans; the outcomes, finitely many; the names of the things that are drawn,
  finitely many (implicit)
* `[Fintype Ω]`, `[Nonempty A]`, `[Fintype I]`, `[Nonempty I]`: `Ω` is finite; `A` is not empty; `I`
  is finite; `I` is not empty
* `q`: an element of `A → Ω → ℝ`
* `v`, `d`: a number for each outcome (implicit)
* `hY`, `h0`, `h1`, `hv`: `GoalFree.ProspectOptionAxioms Y`; `∀ (a : A) (y : Ω), 0 ≤ q a y`; `∀ (a :
  A), ∑ y, q a y ≤ 1`; `∀ (y : Ω), 0 < v y`
* `hd`, `hs`: `∀ (y : Ω), 0 ≤ d y`; `∃ a y, 0 < q a y`
* `Y`: the metric (implicit), with `hY`: the list of axioms
* `q`, `v`, `d` (implicit), with `h0`, `h1`, `hv`, `hd`, `hs` as in `ok_timed`
* `g`: finitely many plans

The result is the inequality. -/
theorem ProspectOptionAxioms.shown_le (hY : ProspectOptionAxioms Y) [Nonempty A]
    (h0 : ∀ a y, 0 ≤ q a y) (h1 : ∀ a, ∑ y, q a y ≤ 1) (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y)
    (hs : ∃ a y, 0 < q a y) {I : Type} [Fintype I] [Nonempty I] (g : I → A) :
    Y (shown q v d g).toProspect + Y (point (1 / 2) 1 0)
      ≤ Y ((timed q v d).choice (point 1 1 0)) := by
  have hR := (ok_shown h0 h1 hv hd g).toProspect
  rw [← hY.thin_eq hR (by norm_num) (by norm_num)]
  refine hY.morePlans.mix (hR.thin (by norm_num) (by norm_num))
    ((ok_timed h0 h1 hv hd hs).choice (ok_point one_pos le_rfl one_pos le_rfl)) fun i => ?_
  refine ⟨Bool, inferInstance, fun _ => 1 / 2, fun b => cond b (Sum.inl (g i)) (Sum.inr ()),
    ⟨fun _ => by norm_num, by rw [Fintype.sum_bool]; norm_num⟩, fun y t => ?_⟩
  rw [Fintype.sum_bool]
  cases y with
  | inl y =>
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right zero_le)
    show (ENNReal.ofReal (1 / 2) • ENNReal.ofReal (q (g i) y) • Measure.dirac (d y) : Measure ℝ)
      (Iic t) = _
    rw [_root_.smul_apply, smul_eq_mul]
    rfl
  | inr z =>
    refine le_trans ?_ (le_add_of_nonneg_left zero_le)
    show (ENNReal.ofReal (1 / 2) • ENNReal.ofReal (1 - ∑ y, q (g i) y) • Measure.dirac 0 :
      Measure ℝ) (Iic t) ≤ ENNReal.ofReal (1 / 2)
        * (ENNReal.ofReal 1 • Measure.dirac 0 : Measure ℝ) (Iic t)
    simp only [_root_.smul_apply, smul_eq_mul]
    refine mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) _
    exact sub_le_self _ (Finset.sum_nonneg fun y _ => h0 _ y)

/-- **On prospects with fixed times two metrics that meet the list differ by at most a constant, up
to one further sure outcome, if they agree on situations.**

* `A`, `Ω`: the plans; the outcomes, finitely many (implicit)
* `[Fintype Ω]`, `[Nonempty A]`: `Ω` is finite; `A` is not empty
* `q`: an element of `A → Ω → ℝ`
* `v`, `d`: a number for each outcome (implicit)
* `hX`, `hY`, `h0`, `h1`: `GoalFree.ProspectOptionAxioms X`; `GoalFree.ProspectOptionAxioms Y`; `∀
  (a : A) (y : Ω), 0 ≤ q a y`; `∀ (a : A), ∑ y, q a y ≤ 1`
* `hv`, `hd`, `hs`: `∀ (y : Ω), 0 < v y`; `∀ (y : Ω), 0 ≤ d y`; `∃ a y, 0 < q a y`
* `X`, `Y`: the metrics (implicit), with `hX`, `hY`: the list of axioms
* `h`: on situations the first one is at most the second one
* `q`, `v`, `d` (implicit), with `h0`, `h1`, `hv`, `hd`, `hs` as in `ok_timed`

The result is the inequality; the constant is what a failure with the chance 1/2 costs. -/
theorem ProspectOptionAxioms.timed_le (hX : ProspectOptionAxioms X) (hY : ProspectOptionAxioms Y)
    (h : ∀ T : Situation, T.Ok → X T.toProspect ≤ Y T.toProspect) [Nonempty A]
    (h0 : ∀ a y, 0 ≤ q a y) (h1 : ∀ a, ∑ y, q a y ≤ 1) (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y)
    (hs : ∃ a y, 0 < q a y) :
    X (timed q v d) + X (point (1 / 2) 1 0) + Y (point (1 / 2) 1 0)
      ≤ Y ((timed q v d).choice (point 1 1 0)) := by
  obtain ⟨a₀, y₀, _⟩ := hs
  have : Nonempty Ω := ⟨y₀⟩
  obtain ⟨I, _, g, hg⟩ := exists_net h0 fun a y =>
    (Finset.single_le_sum (fun y _ => h0 a y) (Finset.mem_univ y)).trans (h1 a)
  have : Nonempty I := by
    obtain ⟨w, hw, _⟩ := hg a₀
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact zero_ne_one ((Finset.sum_of_isEmpty (f := w) Finset.univ).symm.trans hw.2)
  have hs : ∃ a y, 0 < q a y := ⟨a₀, y₀, by assumption⟩
  have e1 := hX.timed_le_shown h0 h1 hv hd hs hg
  have e2 := h _ (ok_shown h0 h1 hv hd g)
  have e3 := hY.shown_le h0 h1 hv hd hs g
  linarith

end GoalFree

end SafeAgents
