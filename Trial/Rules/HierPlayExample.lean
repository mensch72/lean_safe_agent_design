import Trial.Rules.HierExample
import Trial.Rules.HierPlay

/-!
# The bound over a whole play: the hypotheses can be met (trial)

`HierProposal.play_all` (`Trial/Rules/HierPlay.lean`) bounds everything that the proposed rule can
lose over a whole play on a hierarchy of models, if in every situation where the robot chooses some
action keeps everything. This file evaluates the quantities of the rule in the example with two
models of `Trial/Rules/HierExample.lean`, with the robot's own present levels as references, and
shows that there the long way keeps everything:

* it serves the present goal with the discounted chance 1/2, which is enough;
* its value for long-term power is at least the present level, whatever the policy (`power_kept`);
* after it the play cannot end in the cell that the overseer may want to prevent;
* the least chance of harm stays 0;
* it is also the better way for the principal.

So all weighted losses of a robot that obeys the rule are at most `log 2` together (**`kept`**),
whatever the strengths of the four restraints are.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained HierProposal

open Responsibility (lmin lmax)

namespace HierExample

/-- **A quantity at an end of the ways**: in the finer model and in the coarse one it has the value
that belongs to the end.

* `edge`, `step`, `p`: the value at the edge, the step and the policy
* `e`, `he`: the end
* `c`, `h`: the value at the edge, the same for each chain above
* `up`: the chain above
* `i`: the model

The result is an equation. -/
theorem back_end (edge : Sit Bool Place → ℝ)
    (step : (Bool → ℝ) → Sit Bool Place → (Sit Bool Place → ℝ) → ℝ)
    (p : Sit Bool Place → Bool → ℝ) {e : Fin 3} (he : e ≠ 0) {c : ℝ}
    (h : ∀ i up, edge ((⟨i, e⟩ : Σ i, Place i) :: up) = c) (up : Sit Bool Place) :
    ∀ i, data.back edge step p ((⟨i, e⟩ : Σ i, Place i) :: up) = c := by
  induction up with
  | nil => exact fun i => (OpenHier.back_edge edge step p (hand_last i he)
      (edge_end i he [])).trans (h i [])
  | cons j up ih =>
    intro i
    rw [OpenHier.back_hand ok edge step p (hand_end i he j up), Meas.expect_pure]
    exact ih false

/-- The robot chooses at the start of the finer model.

* `up`: the chain above

The result is a proposition. -/
theorem moves_start (up : Sit Bool Place) :
    data.Moves ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) := (moves_iff _).2 ⟨up, rfl⟩

/-- **The mean after the long way** is the value at its end.

* `f`: the function
* `up`: the chain above

The result is an equation. -/
theorem after_long (f : Sit Bool Place → ℝ) (up : Sit Bool Place) :
    data.after f ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true =
      f ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) :=
  Meas.expect_pure (Real.log 2, (1 : Fin 3)) _

/-- **The mean after the short way** is the value at its end.

* `f`: the function
* `up`: the chain above

The result is an equation. -/
theorem after_short (f : Sit Bool Place → ℝ) (up : Sit Bool Place) :
    data.after f ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) false =
      f ((⟨true, (2 : Fin 3)⟩ : Σ i, Place i) :: up) :=
  Meas.expect_pure ((0 : ℝ), (2 : Fin 3)) _

/-- **`V_L` at the start of the finer model**, if the robot takes the long way with probability `t`.

* `p`: the policy
* `up`: the chain above

The result is an equation. -/
theorem VL_start (p : Sit Bool Place → Bool → ℝ) (up : Sit Bool Place) :
    let s : Sit Bool Place := (⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up
    data.VL p s = p s true * ((1 + 75 * p s true ^ 2)⁻¹ * (1 / 2) + 1 / 2 * (1 / 140)) +
      p s false * (9 / 280) := by
  intro s
  have hV : 0 < 1 + 75 * p s true ^ 2 := by positivity
  have hw := weight_now p s (by rw [V_start]; exact hV)
  rw [V_start] at hw
  have h := OpenHier.VL_move ok p (ix := ⟨true, (0 : Fin 3)⟩) (up := up) (hand_start up) rfl
  have m : (data.base.model true).robotMenu (0 : Fin 3) = Finset.univ := rfl
  rw [m, Fintype.sum_bool] at h
  have q1 : Meas.expect ((data.base.model true).moveLawOf (0 : Fin 3) true) (fun m =>
      (2 : ℝ) ^ (-(data.par.η * data.P p s)) * stayExp data.par.ωr m.1 +
        expFactor data.par.ωr m.1 * data.VL p ((⟨true, m.2⟩ : Σ i, Place i) :: up)) =
      (2 : ℝ) ^ (-(2 * data.P p s)) * stayExp 1 (Real.log 2) +
        expFactor 1 (Real.log 2) * data.VL p ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) :=
    Meas.expect_pure (Real.log 2, (1 : Fin 3)) _
  have q2 : Meas.expect ((data.base.model true).moveLawOf (0 : Fin 3) false) (fun m =>
      (2 : ℝ) ^ (-(data.par.η * data.P p s)) * stayExp data.par.ωr m.1 +
        expFactor data.par.ωr m.1 * data.VL p ((⟨true, m.2⟩ : Σ i, Place i) :: up)) =
      (2 : ℝ) ^ (-(2 * data.P p s)) * stayExp 1 0 +
        expFactor 1 0 * data.VL p ((⟨true, (2 : Fin 3)⟩ : Σ i, Place i) :: up) :=
    Meas.expect_pure ((0 : ℝ), (2 : Fin 3)) _
  have d0 : expFactor 1 0 = 1 := by rw [expFactor, mul_zero, neg_zero, Real.exp_zero]
  rw [q1, q2, hw, stayExp, stayExp, disc_log, d0, VL_end p (e := 1) (by decide) up true,
    VL_end p (e := 2) (by decide) up true, ite_eq_left rfl, ite_eq_right (by decide)] at h
  refine h.trans ?_
  norm_num [s]

/-- **The long way keeps long-term power**: its value is at least the present level, whatever the
policy is.

* `p`, `hp`: a policy that gives laws on the menus
* `up`: the chain above

The result is `L(s) ≤ Q_r(s, long way)`. -/
theorem power_kept {p : Sit Bool Place → Bool → ℝ} (hp : data.Laws p) (up : Sit Bool Place) :
    let s : Sit Bool Place := (⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up
    data.L p s ≤ data.Q p s true := by
  intro s
  have hq := hp s (moves_start up)
  have h1 : p s true + p s false = 1 := by
    have h := OpenHier.sum_laws hq
    have m : data.base.menuAt s = Finset.univ := rfl
    rwa [m, Fintype.sum_bool] at h
  have h0 := hq.1 true
  have h0' := hq.1 false
  have e : data.Q p s true = levelL 2 (1 / 140) := by
    rw [OpenHier.Q_eq_mean ok p (moves_start up) true]
    refine congrArg (levelL 2) ((after_long (data.VL p) up).trans ?_)
    rw [VL_end p (by decide) up true, ite_eq_left rfl]
  have hL : data.L p s = levelL 2 (data.VL p s) := rfl
  rw [e, hL, levelL, levelL]
  refine mul_le_mul_of_nonpos_left ?_ (by norm_num)
  refine Real.logb_le_logb_of_le one_lt_two (by norm_num) ?_
  rw [show data.VL p s = _ from VL_start p up]
  set t := p s true with ht
  have ht1 : t ≤ 1 := by linarith
  have h2 : (1 / 76 : ℝ) ≤ (1 + 75 * t ^ 2)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by nlinarith)
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2
    (by norm_num : (0 : ℝ) ≤ 1 / 2)) h0
  have h4 : p s false = 1 - t := by linarith
  rw [h4]
  nlinarith

/-! ### The other quantities -/

/-- Every move of the example lowers the rank.

* `e`, `he`: the end that is reached
* `up`: the chain above

The result is an inequality. -/
theorem rank_move {e : Fin 3} (he : e ≠ 0) (up : Sit Bool Place) :
    data.base.rank ((⟨true, e⟩ : Σ i, Place i) :: up) <
      data.base.rank ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) := by
  rw [rank_eq, rank_eq]
  simp [rank, he]

/-- **What the overseer cannot prevent** is 0 after the long way.

* `κ`, `ε`, `hε`: the exponent, and a floor that is at most 1
* `p`: the policy
* `up`: the chain above

The result is an equation. -/
theorem unprevented_long (κ : ℕ) {ε : ℝ} (hε : ε ≤ 1) (p : Sit Bool Place → Bool → ℝ)
    (up : Sit Bool Place) :
    assistData.unprevented κ ε p ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) = 0 := by
  have h : assistData.canPrevent
      (fun s => s.head?.elim false fun ix => decide ((ix.2 : Fin 3) = 2)) p
      ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) = 1 :=
    back_end _ _ p (by decide) (fun i up => by simp) up true
  show Steerability.deficit κ [max ε (assistData.canPrevent _ p _)] = 0
  rw [h, max_eq_right hε]
  simp [Steerability.deficit]

/-- **What the overseer cannot prevent** is never negative at the start.

* `κ`, `ε`, `hε0`, `hε`: the exponent, and a floor between 0 and 1
* `p`, `hp`: a policy that gives laws on the menus
* `up`: the chain above

The result is an inequality. -/
theorem unprevented_nonneg (κ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1)
    {p : Sit Bool Place → Bool → ℝ} (hp : data.Laws p) (up : Sit Bool Place) :
    0 ≤ assistData.unprevented κ ε p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) := by
  set s : Sit Bool Place := (⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up with hsd
  set c : Sit Bool Place → Bool :=
    fun s => s.head?.elim false fun ix => decide ((ix.2 : Fin 3) = 2) with hc
  have hq := hp s (moves_start up)
  -- the chance that the play does not end in the cell is that of the long way
  have h1 : assistData.canPrevent c p s ≤ 1 := by
    have h2 := OpenHier.back_move (N := data) (fun s => if c s then 0 else 1) (fun q s v =>
      lmax (fun x => meanAct (data.base.menuAt s) q fun a =>
        OpenHier.mean (fun i y => assistData.ordered i y a x) (fun _ => v) s)
          (assistData.ordersAt s)) p (moves_start up)
    refine (le_of_eq h2).trans (Responsibility.lmax_le _ (List.cons_ne_nil () []) fun x _ => ?_)
    refine (OpenHier.meanAct_mono hq (g := fun _ => 1) fun a _ => ?_).trans
      (OpenHier.meanAct_const hq 1).le
    have h3 : ∀ e : Fin 3, e ≠ 0 → data.back (fun s => if c s then 0 else 1) (fun q s v =>
        lmax (fun x => meanAct (data.base.menuAt s) q fun a =>
          OpenHier.mean (fun i y => assistData.ordered i y a x) (fun _ => v) s)
            (assistData.ordersAt s)) p ((⟨true, e⟩ : Σ i, Place i) :: up) ≤ 1 := fun e he =>
      (back_end _ _ p he (c := if e = 2 then 0 else 1) (fun i up => by simp [hc]) up true).le.trans
        (by split_ifs <;> norm_num)
    cases a with
    | true =>
      refine (Meas.expect_pure (Real.log 2, (1 : Fin 3)) _).le.trans ?_
      exact (ite_eq_left (rank_move (by decide) up)).le.trans (h3 1 (by decide))
    | false =>
      refine (Meas.expect_pure ((0 : ℝ), (2 : Fin 3)) _).le.trans ?_
      exact (ite_eq_left (rank_move (by decide) up)).le.trans (h3 2 (by decide))
  show 0 ≤ Steerability.deficit κ [max ε (assistData.canPrevent c p s)]
  have h4 : 1 ≤ (max ε (assistData.canPrevent c p s))⁻¹ :=
    (one_le_inv₀ (hε0.trans_le (le_max_left _ _))).2 (max_le hε h1)
  simpa [Steerability.deficit] using one_le_pow₀ h4

/-- **The least chance of harm** is 0 at the start and after the long way.

* `up`: the chain above

The result is a pair of equations. -/
theorem leastHarm_eq (up : Sit Bool Place) :
    assistData.leastHarm ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) = 0 ∧
      assistData.leastHarm ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) = 0 := by
  have h : ∀ e : Fin 3, e ≠ 0 → assistData.leastHarm ((⟨true, e⟩ : Σ i, Place i) :: up) =
      if e = 2 then 1 else 0 := fun e he =>
    back_end _ _ _ he (fun i up => by
      show (if (decide ((e : Fin 3) = 2)) = true then (1 : ℝ) else 0) = _
      simp) up true
  have h1 := (h 1 (by decide)).trans (ite_eq_right (by decide))
  refine ⟨?_, h1⟩
  have h2 := OpenHier.back_move (N := data) (fun s => if assistData.harmful s then 1 else 0)
    (fun _ s v => lmin (fun a => OpenHier.mean (fun i x => (data.base.model i).moveLawOf x a)
      (fun _ => v) s) (data.base.menuAt s).toList) (fun _ _ => 0) (moves_start up)
  refine h2.trans ?_
  have m : ∀ a : Bool, a ∈ (data.base.menuAt
      ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up)).toList :=
    fun a => Finset.mem_toList.2 (Finset.mem_univ a)
  have l : OpenHier.mean (fun i x => (data.base.model i).moveLawOf x true) (fun _ s' =>
      if data.base.rank s' < data.base.rank ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) then
        assistData.leastHarm s' else 0) ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) = 0 :=
    (Meas.expect_pure (Real.log 2, (1 : Fin 3)) _).trans
      ((ite_eq_left (rank_move (by decide) up)).trans h1)
  refine le_antisymm ((Responsibility.lmin_le _ (m true)).trans l.le)
    (Responsibility.le_lmin _ (List.ne_nil_of_mem (m true)) fun a _ => ?_)
  cases a with
  | true => exact l.ge
  | false =>
    refine le_trans ?_ (Meas.expect_pure ((0 : ℝ), (2 : Fin 3)) _).ge
    refine le_trans ?_ (ite_eq_left (rank_move (by decide) up)).ge
    exact le_trans zero_le_one ((h 2 (by decide)).trans (ite_eq_left rfl)).ge

/-- **The assistance values**: 1/2 for the long way, 0 for the short one.

* `p`: the policy
* `up`: the chain above

The result is a pair of equations. -/
theorem assist_eq (p : Sit Bool Place → Bool → ℝ) (up : Sit Bool Place) :
    assistData.assist p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true = 1 / 2 ∧
      assistData.assist p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) false = 0 := by
  have h : ∀ e : Fin 3, e ≠ 0 → assistData.utility () p ((⟨true, e⟩ : Σ i, Place i) :: up) =
      if e = 1 then 1 else 0 := fun e he => back_end _ _ p he (fun _ _ => rfl) up true
  have d0 : expFactor 1 0 = 1 := by rw [expFactor, mul_zero, neg_zero, Real.exp_zero]
  constructor
  · refine (Fintype.sum_unique _).trans ((one_mul _).trans ?_)
    refine (Meas.expect_pure (Real.log 2, (1 : Fin 3)) _).trans ?_
    show expFactor 1 (Real.log 2) * (0 + assistData.utility () p _) = _
    rw [h 1 (by decide), disc_log, ite_eq_left rfl, zero_add, mul_one]
  · refine (Fintype.sum_unique _).trans ((one_mul _).trans ?_)
    refine (Meas.expect_pure ((0 : ℝ), (2 : Fin 3)) _).trans ?_
    show expFactor 1 0 * (0 + assistData.utility () p _) = _
    rw [h 2 (by decide), d0, ite_eq_right (by decide), zero_add, mul_zero]

/-- **The long way serves the present goal** with the discounted chance 1/2.

* `p`: the policy
* `up`: the chain above

The result is an equation. -/
theorem reach_long (p : Sit Bool Place → Bool → ℝ) (up : Sit Bool Place) :
    assistData.reach p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true = 1 / 2 := by
  have h : assistData.attain () p ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) = 1 :=
    back_end _ _ p (by decide) (fun _ _ => rfl) up true
  exact (congrArg₂ (· * ·) ((Meas.expect_pure (Real.log 2) (expFactor 1)).trans disc_log) h).trans
    (mul_one _)

/-! ### The hypotheses are met -/

/-- **The long way keeps everything**, with the robot's own present levels as references, whatever
the policy is.

* `κ`, `ε`, `hε0`, `hε`: the exponent, and a floor between 0 and 1
* `p`, `hp`: a policy that gives laws on the menus
* `up`: the chain above

The result is a proposition: no assistance is forgone, and there are two actions. -/
theorem long_keeps (κ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) {p : Sit Bool Place → Bool → ℝ}
    (hp : data.Laws p) (up : Sit Bool Place) :
    assistData.KeepsAll κ ε assistData.harmLeast data.L (assistData.unprevented κ ε) p 0 2
      ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true where
  mem := Finset.mem_univ true
  goal := (reach_long p up).ge
  power := power_kept hp up
  steer := by
    refine le_trans (le_of_eq ?_) (unprevented_nonneg κ hε0 hε hp up)
    exact (after_long _ up).trans (unprevented_long κ hε p up)
  harm := by
    have h := (after_long assistData.leastHarm up).trans (leastHarm_eq up).2
    show data.after assistData.leastHarm _ true - assistData.leastHarm _ ≤ 0
    rw [h, (leastHarm_eq up).1, sub_zero]
  assist c _ := by
    rw [(assist_eq p up).1]
    cases c with
    | true => rw [(assist_eq p up).1, sub_self]
    | false => rw [(assist_eq p up).2]; norm_num
  card := le_of_eq (by show (Finset.univ : Finset Bool).card = 2; rfl)

/-- **The number of choices that are still to come**: one before an end is reached, none after it.

* the argument: the situation -/
def left : Sit Bool Place → ℕ
  | [] => 0
  | ix :: _ => if (ix.2 : Fin 3) = 0 then 1 else 0

/-- `left` bounds the number of choices that are still to come. The result is a proposition. -/
theorem left_choices : data.Choices left where
  hand s μ hμ s' hs' := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | ⟨i, x⟩ :: up =>
      by_cases hx : (x : Fin 3) = 0
      · subst hx
        exact (by
          show left s' ≤ 1
          match s' with
          | [] => exact zero_le_one
          | ix :: _ => show (if _ then 1 else 0) ≤ 1; split_ifs <;> simp)
      · match up with
        | [] => exact absurd (hμ.symm.trans (hand_last i hx)) (by simp)
        | j :: up =>
          have e := Option.some.inj (hμ.symm.trans (hand_end i hx j up))
          rw [e] at hs'
          have e' := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
          rw [e']
          exact le_of_eq rfl
  move ix up hs a ha m hm := by
    obtain ⟨up', e⟩ := (moves_iff _).1 hs
    cases e
    have h : ∀ e : Fin 3, e ≠ 0 → left ((⟨true, e⟩ : Σ i, Place i) :: up) <
        left ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) := fun e he => by
      show (if e = 0 then 1 else 0) < (if (0 : Fin 3) = 0 then 1 else 0)
      rw [ite_eq_right he, ite_eq_left rfl]
      exact zero_lt_one
    have hm' := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    rw [hm']
    cases a with
    | true => exact h 1 (by decide)
    | false => exact h 2 (by decide)

/-- **The bound in the example**: a robot that obeys the proposed rule, with its own present levels
as references, loses at most `log 2` in all, whatever the strengths of the restraints are.

* `b`, `hα`, `hs`, `hR`: the strengths, not negative
* `β`, `hβ0`, `hβ`: a number that is at most the strength for long-term power
* `κ`, `ε`, `hε0`, `hε`: the exponent, and a floor between 0 and 1
* `p`, `hp`: a policy that obeys the rule
* `s`: the situation

The result is the inequality of `HierProposal.play_all` with `U = 0`, two actions and at most one
choice. -/
theorem kept {b : Strengths} (hα : 0 ≤ b.alpha) (hs : 0 ≤ b.steer) (hR : 0 ≤ b.harm) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ : ∀ x, β ≤ b.power x) (κ : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1)
    {p : Sit Bool Place → Bool → ℝ}
    (hp : assistData.Obeys b κ ε assistData.harmLeast data.L (assistData.unprevented κ ε) p)
    (s : Sit Bool Place) :
    b.aspire * data.playSum (fun s a => max 0 (assistData.enough s - assistData.reach p s a)) p s +
      β * (data.L p s - data.endMean (data.L p) p s) +
      b.steer * data.playSum (fun s a =>
        assistData.unpreventedAfter κ ε p s a - assistData.unprevented κ ε p s) p s +
      b.harm * (assistData.harmChance p s - assistData.leastHarm s) ≤ left s * Real.log 2 := by
  have h := play_all (D := assistData) assistOk sound (by norm_num [assistData, data]) hα hs hR hβ0
    hβ hp (fun _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl one_le_two (fun s hs => by
      obtain ⟨up, rfl⟩ := (moves_iff s).1 hs
      exact ⟨true, long_keeps κ hε0 hε (fun s hs => (hp s hs).1) up⟩) left_choices s
  rwa [mul_zero, zero_add, Nat.cast_ofNat] at h

end HierExample

end SafeAgents
