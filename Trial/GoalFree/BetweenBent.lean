import Trial.GoalFree.Bent
import Trial.GoalFree.BetweenFirst
import Trial.GoalFree.Family

/-!
# The whole family as Klyubin's empowerment with chances changed at a price (trial, for review)

`power_bent` (`Trial/GoalFree/Bent.lean`) shows that `ζ` times the individual power is the greatest
`regKlyubin ζ r` over all changes of the chances, if each bit of change costs `ζ`. This file
treats the metrics between the two, `betweenPower β ζ r` with `0 < β < 1`: they come out in the same
way with the price `κ = 1/β + ζ − 1`. This price falls from arbitrarily high values to `ζ` when `β`
runs from 0 to 1. So the number `β` can be read as a price for luck.

**Main results.**

* `betweenPower_bent`: the metric of order `β` is the greatest value over all changes at the price
  `1/β + ζ − 1`;
* `familyPower_bent`: the same for all `β` with `0 < β ≤ 1`, with `ζ` times the individual power at
  `β = 1`;
* `price_iff`: the greatest value at the price `κ` gives a metric that meets the shared axioms iff
  `κ ≥ ζ`. At a lower price a change that nobody steers would raise it (`price_ge`).

The best change is explicit. With a best law `p` on the plans, `t = (1 + (ζ − 1) β) / (1 − β)`, the
weights `u_y` and `B_y = ∑_j p_j M_j(y)^t`, a plan that is drawn gets the chances
`M_i(y)^t u_y^β B_y^(−β)`, divided by their sum. The first-order condition of
`Trial/GoalFree/BetweenFirst.lean` says that this sum is the same for all plans that are drawn.

**Status**: proved with the standard axioms only; no `sorry`. The definition `bentValues` is for
review.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {β ζ : ℝ}

/-- **The values that changes of the chances can reach at the price `κ`.** The change `Q` consists
of a law for each plan and makes no outcome possible that was not; its value is the greatest sum of
information and mean worth, the worth being less by `κ` for each bit of change.

* `κ`: the price of a bit of change
* `ζ`, `r`: the exponent and the rate of time
* `S`: the situation, with the true chances

The result is a set of reals, in bits. -/
def bentValues (κ ζ r : ℝ) (S : Situation) : Set ℝ :=
  {x | ∃ Q : S.menu.Opt → S.Out → ℝ, (∀ i, IsLaw (Q i)) ∧ (∀ i, Covers (S.menu.law i) (Q i)) ∧
    x = planCapacity (S.withLaws Q).menu (bentWorth κ ζ r S Q)}

/-- relative entropy is not negative if the second argument sums to at most 1.

* `[Fintype Ω]`: `Ω` is finite
* `p`, `q`: a number for each outcome (implicit)
* `hp`, `hq`, `h1`, `hc`: `GoalFree.IsLaw p`; `∀ (y : Ω), 0 ≤ q y`; `∑ y, q y ≤ 1`; `GoalFree.Covers
  q p`
* `Ω`: the outcomes, finitely many (implicit)
* `p`, `q` (implicit), with `hp`: a law, `hq`: not negative, `h1`: the sum is at most 1, `hc`: `q`
  covers `p`

The result is the inequality. -/
theorem relEnt_nonneg_of_sum_le {Ω : Type} [Fintype Ω] {p q : Ω → ℝ} (hp : IsLaw p)
    (hq : ∀ y, 0 ≤ q y) (h1 : ∑ y, q y ≤ 1) (hc : Covers q p) : 0 ≤ relEnt p q := by
  have h : ∑ y, (p y - q y) / Real.log 2 ≤ relEnt p q := Finset.sum_le_sum fun y _ => by
    have := tangent (hp.1 y) (hq y) (hc y) one_pos
    simpa using this
  refine le_trans ?_ h
  rw [← Finset.sum_div, Finset.sum_sub_distrib, hp.2]
  exact div_nonneg (sub_nonneg.2 h1) log_two_pos.le

/-- **relative entropy and worth of a plan with changed chances**, at the price `1/β + ζ − 1`. The
law to compare with is `u_y^β B_y^(1−β) / F`. All terms cancel but `log₂ F` and the relative entropy
to the best change of the plan.

* `β`: a number (implicit)
* `S`: the situation, with the true chances (implicit)
* `h0`, `h1`, `hS`, `hQ`: `0 < β`; `β < 1`; `S.Ok`; `GoalFree.IsLaw (Q i)`
* `hc`, `hB`, `hF`: `GoalFree.Covers (S.menu.law i) (Q i)`; `∀ (y : S.Out), Q i y ≠ 0 → 0 < B y`; `0
  < F`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ`, `r`: the exponent and the rate of time
* `S` (implicit), with `hS`: a proper situation
* `Q`: the new chances (implicit)
* `i`: the plan, with `hQ`: its new chances are a law, `hc`: they make nothing possible that was not
* `B`: the means (implicit), with `hB`: positive where the plan leads
* `F`: the sum (implicit), with `hF`: positive

The result is the equation. -/
theorem relEnt_add_bentWorth_between (h0 : 0 < β) (h1 : β < 1) (ζ r : ℝ) {S : Situation}
    (hS : S.Ok) {Q : S.menu.Opt → S.Out → ℝ} (i : S.menu.Opt) (hQ : IsLaw (Q i))
    (hc : Covers (S.menu.law i) (Q i)) {B : S.Out → ℝ} (hB : ∀ y, Q i y ≠ 0 → 0 < B y) {F : ℝ}
    (hF : 0 < F) :
    relEnt (Q i) (fun y => outWeight ζ r S y ^ β * B y ^ (1 - β) / F)
        + bentWorth (1 / β + ζ - 1) ζ r S Q i
      = Real.logb 2 F / β - (1 - β) / β * relEnt (Q i) (fun y => outWeight ζ r S y ^ β
          * (S.menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β)) * B y ^ (-β)) / F) := by
  have e0 : 0 < 1 - β := sub_pos.2 h1
  have key : ∀ y, Q i y * Real.logb 2 (Q i y / (outWeight ζ r S y ^ β * B y ^ (1 - β) / F))
      + ((ζ - 1) * (Q i y * Real.logb 2 (Q i y / S.vol y))
        + Q i y * (-(ζ * r / Real.log 2) * S.delay y)
        - (1 / β + ζ - 1) * (Q i y * Real.logb 2 (Q i y / S.menu.law i y)))
      = Q i y * (Real.logb 2 F / β) - (1 - β) / β * (Q i y * Real.logb 2 (Q i y
          / (outWeight ζ r S y ^ β
            * (S.menu.law i y ^ ((1 + (ζ - 1) * β) / (1 - β)) * B y ^ (-β)) / F))) := fun y => by
    by_cases h : Q i y = 0
    · simp [h]
    have q0 : 0 < Q i y := lt_of_le_of_ne (hQ.1 y) (Ne.symm h)
    have w0 : 0 < S.menu.law i y :=
      lt_of_le_of_ne ((hS.menu i).1 y) fun e => h (hc y e.symm)
    have b0 := hB y h
    have u0 := outWeight_pos ζ r hS y
    have ub := Real.rpow_pos_of_pos u0 β
    have wt := Real.rpow_pos_of_pos w0 ((1 + (ζ - 1) * β) / (1 - β))
    have bb := Real.rpow_pos_of_pos b0 (-β)
    have bc := Real.rpow_pos_of_pos b0 (1 - β)
    rw [Real.logb_div q0.ne' (div_pos (mul_pos ub bc) hF).ne',
      Real.logb_div (mul_pos ub bc).ne' hF.ne', Real.logb_mul ub.ne' bc.ne',
      Real.logb_div q0.ne' (div_pos (mul_pos ub (mul_pos wt bb)) hF).ne',
      Real.logb_div (mul_pos ub (mul_pos wt bb)).ne' hF.ne', Real.logb_mul ub.ne'
        (mul_pos wt bb).ne', Real.logb_mul wt.ne' bb.ne',
      Real.logb_rpow_eq_mul_logb_of_pos u0, Real.logb_rpow_eq_mul_logb_of_pos b0,
      Real.logb_rpow_eq_mul_logb_of_pos b0, Real.logb_rpow_eq_mul_logb_of_pos w0,
      logb_outWeight ζ r hS y, Real.logb_div q0.ne' (hS.vol y).ne', Real.logb_div q0.ne' w0.ne']
    field_simp
    ring
  have s := Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => key y
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hQ.2,
    one_mul] at s
  exact s

/-- **The metric of order `β` is the greatest `regKlyubin ζ r` over all changes of the
chances, if each bit of change costs `1/β + ζ − 1`.**

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `S`: the situation, with the true chances (implicit)
* `h0`, `h1`, `hζ`, `hS`: `0 < β`; `β < 1`; `1 ≤ ζ`; `S.Ok`
* `β` (implicit), with `h0`, `h1`: between 0 and 1
* `ζ` (implicit), with `hζ`: at least 1
* `r`: the rate of time, any real
* `S` (implicit), with `hS`: a proper situation

The result: some change of the chances reaches the value of the metric, and none gives more. -/
theorem betweenPower_bent (h0 : 0 < β) (h1 : β < 1) (hζ : 1 ≤ ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) : IsGreatest (bentValues (1 / β + ζ - 1) ζ r S) (betweenPower β ζ r S) := by
  classical
  have e0 : 0 < 1 - β := sub_pos.2 h1
  obtain ⟨p, hp, eF, first⟩ := exists_betweenFirst h0 h1 hζ r hS
  have hF := betweenValue_pos h0 h1 hζ r hS
  have t0 := one_pos.trans (one_lt_betweenOrder h0 h1 hζ)
  have eX : betweenPower β ζ r S = Real.logb 2 (betweenValue β ζ r S) / β := by
    rw [betweenPower, one_div, inv_mul_eq_div]
  unfold betweenSum at eF
  rw [eX]
  set t := (1 + (ζ - 1) * β) / (1 - β) with ht
  set F := betweenValue β ζ r S with hFd
  set B : S.Out → ℝ := fun y => ∑ j, p j * S.menu.law j y ^ t with hBd
  have W0 : ∀ i y, 0 ≤ S.menu.law i y := fun i y => law_nonneg hS y i
  have B0 : ∀ y, 0 ≤ B y := fun y =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hp.1 j) (Real.rpow_nonneg (W0 j y) _)
  have u0 : ∀ y, 0 < outWeight ζ r S y ^ β := fun y =>
    Real.rpow_pos_of_pos (outWeight_pos ζ r hS y) _
  -- the law to compare with
  set q : S.Out → ℝ := fun y => outWeight ζ r S y ^ β * B y ^ (1 - β) / F with hq
  have hqL : IsLaw q := by
    refine ⟨fun y => div_nonneg (mul_nonneg (u0 y).le (Real.rpow_nonneg (B0 y) _)) hF.le, ?_⟩
    rw [hq, ← Finset.sum_div]
    exact (div_eq_one_iff_eq hF.ne').2 eF.symm
  -- the best change of each plan
  set T : S.menu.Opt → S.Out → ℝ := fun i y =>
    outWeight ζ r S y ^ β * (S.menu.law i y ^ t * B y ^ (-β)) / F with hT
  have T0 : ∀ i y, 0 ≤ T i y := fun i y => div_nonneg (mul_nonneg (u0 y).le
    (mul_nonneg (Real.rpow_nonneg (W0 i y) _) (Real.rpow_nonneg (B0 y) _))) hF.le
  have T1 : ∀ i, ∑ y, T i y ≤ 1 := fun i => by
    rw [hT, ← Finset.sum_div]
    exact (div_le_one hF).2 (first i).2
  have posB : ∀ i y, S.menu.law i y ≠ 0 → 0 < B y := fun i y h =>
    lt_of_le_of_ne (B0 y) fun e => h ((first i).1 y e.symm)
  -- the upper bound
  have upper : ∀ Q : S.menu.Opt → S.Out → ℝ, (∀ i, IsLaw (Q i)) →
      (∀ i, Covers (S.menu.law i) (Q i)) →
      planCapacity (S.withLaws Q).menu (bentWorth (1 / β + ζ - 1) ζ r S Q)
        ≤ Real.logb 2 F / β := by
    intro Q hQ hc
    have hw : ∀ i y, Q i y ≠ 0 → S.menu.law i y ≠ 0 := fun i y h e => h (hc i y e)
    refine planCapacity_le (M := (S.withLaws Q).menu) hQ hqL (fun i y hy => ?_) fun i => ?_
    · by_contra h
      exact (div_pos (mul_pos (u0 y) (Real.rpow_pos_of_pos (posB i y (hw i y h)) _)) hF).ne' hy
    · refine (relEnt_add_bentWorth_between h0 h1 ζ r hS i (hQ i) (hc i)
        (fun y h => posB i y (hw i y h)) hF).trans_le (sub_le_self _ ?_)
      refine mul_nonneg (div_nonneg e0.le h0.le)
        (relEnt_nonneg_of_sum_le (hQ i) (T0 i) (T1 i) fun y hy => ?_)
      by_contra h
      have w := lt_of_le_of_ne (W0 i y) (Ne.symm (hw i y h))
      exact (div_pos (mul_pos (u0 y) (mul_pos (Real.rpow_pos_of_pos w _)
        (Real.rpow_pos_of_pos (posB i y (hw i y h)) _))) hF).ne' hy
  refine ⟨?_, fun x ⟨Q, hQ, hc, hx⟩ => hx ▸ upper Q hQ hc⟩
  -- the mean of the best changes is the law to compare with
  have mean : ∀ y, ∑ i, p i * T i y = q y := fun y => by
    have : ∑ i, p i * T i y = outWeight ζ r S y ^ β * (B y * B y ^ (-β)) / F := by
      rw [hBd, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [hT]; ring
    rw [this, hq]
    rcases (B0 y).eq_or_lt with hb | hb
    · simp only [← hb, zero_mul, Real.zero_rpow e0.ne']
    · show _ = outWeight ζ r S y ^ β * B y ^ (1 - β) / F
      rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_one]
  -- plans that are drawn meet the condition with equality
  have T2 : ∀ i, p i ≠ 0 → ∑ y, T i y = 1 := by
    have s : ∑ i, p i * ∑ y, T i y = ∑ i, p i * 1 := by
      simp only [mul_one, hp.2, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mean, hqL.2]
    have := (Finset.sum_eq_sum_iff_of_le fun i _ => mul_le_mul_of_nonneg_left (T1 i) (hp.1 i)).1 s
    exact fun i hi => mul_left_cancel₀ hi (this i (Finset.mem_univ i))
  set Q : S.menu.Opt → S.Out → ℝ := fun i => if p i = 0 then S.menu.law i else T i with hQd
  have Qe : ∀ i, p i ≠ 0 → Q i = T i := fun i h => ite_eq_right h
  have hQ : ∀ i, IsLaw (Q i) := fun i => by
    by_cases h : p i = 0
    · rw [hQd]
      simp only [h, ite_true]
      exact hS.menu i
    · rw [Qe i h]
      exact ⟨T0 i, T2 i h⟩
  have hc : ∀ i, Covers (S.menu.law i) (Q i) := fun i y hy => by
    by_cases h : p i = 0
    · rw [hQd]
      simp only [h, ite_true]
      exact hy
    · rw [Qe i h, hT]
      simp only [hy, Real.zero_rpow t0.ne', zero_mul, mul_zero, zero_div]
  refine ⟨Q, hQ, hc, le_antisymm ?_ (upper Q hQ hc)⟩
  have hw : ∀ i y, Q i y ≠ 0 → S.menu.law i y ≠ 0 := fun i y h e => h (hc i y e)
  have ePlay : play (S.withLaws Q).menu p = q := funext fun y => by
    rw [← mean y]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : p i = 0
    · rw [h, zero_mul, zero_mul]
    · show p i * Q i y = _
      rw [Qe i h]
  have hcov : ∀ i, Covers q (Q i) := fun i y hy => by
    by_contra h
    exact (div_pos (mul_pos (u0 y) (Real.rpow_pos_of_pos (posB i y (hw i y h)) _)) hF).ne' hy
  have comp := compensation (M := (S.withLaws Q).menu) hQ hp.1 (q := q) fun i _ => hcov i
  rw [ePlay, relEnt_self, add_zero] at comp
  refine le_trans (le_of_eq ?_)
    (le_planCapacity (M := (S.withLaws Q).menu) hQ (bentWorth (1 / β + ζ - 1) ζ r S Q) hp)
  have one : ∑ i, p i * (Real.logb 2 F / β) = Real.logb 2 F / β := by
    rw [← Finset.sum_mul, hp.2, one_mul]
  rw [← comp, ← Finset.sum_add_distrib, ← one]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i = 0
  · simp only [h, zero_mul, add_zero]
  · have id := relEnt_add_bentWorth_between h0 h1 ζ r hS i (hQ i) (hc i)
      (fun y h => posB i y (hw i y h)) hF
    have z : relEnt (Q i) (T i) = 0 := by rw [Qe i h, relEnt_self]
    rw [← mul_add]
    refine congrArg _ (Eq.symm (id.trans ?_))
    refine (congrArg _ (congrArg _ z)).trans ?_
    rw [mul_zero, sub_zero]

/-- **The whole family at the price for luck.** For `0 < β ≤ 1` the metric with the numbers `β`,
`ζ`, `r` is the greatest `regKlyubin ζ r` over all changes of the chances, if each bit of
change costs `1/β + ζ − 1`.

* `β`: a number (implicit)
* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `S`: the situation, with the true chances (implicit)
* `h0`, `h1`, `hζ`, `hS`: `0 < β`; `β ≤ 1`; `1 ≤ ζ`; `S.Ok`
* `β` (implicit), with `h0`: positive, `h1`: at most 1
* `ζ` (implicit), with `hζ`: at least 1
* `r`: the rate of time, any real
* `S` (implicit), with `hS`: a proper situation

The result: some change of the chances reaches the value of the metric, and none gives more. -/
theorem familyPower_bent (h0 : 0 < β) (h1 : β ≤ 1) (hζ : 1 ≤ ζ) (r : ℝ) {S : Situation}
    (hS : S.Ok) : IsGreatest (bentValues (1 / β + ζ - 1) ζ r S) (familyPower β ζ r S) := by
  rcases h1.eq_or_lt with rfl | h1
  · rw [familyPower_one, one_div_one, add_sub_cancel_left]
    exact power_bent (one_pos.trans_le hζ) r hS
  · rw [familyPower_between h0 h1]
    exact betweenPower_bent h0 h1 hζ r hS

/-! ### Which prices the axioms allow -/

/-- two plans with the same sure outcome: the situation of the counterexample. -/
abbrev twoAlike : Situation where
  Out := Unit
  menu := ⟨Bool, fun _ _ => 1⟩
  vol := fun _ => 1
  delay := fun _ => 0

/-- its laws hold. -/
theorem twoAlike_ok : twoAlike.Ok :=
  ⟨fun _ => ⟨fun _ => zero_le_one, by simp⟩, fun _ => one_pos, fun _ => le_rfl⟩

/-- the same two plans, and afterwards a fair coin that splits the outcome into two. -/
noncomputable abbrev splitCoin : Situation := twoAlike.noise (fun _ (_ : Bool) => 1 / 2) fun _ => 0

/-- **a price below `ζ` breaks the axiom on changes that nobody steers.** Two plans have the same
sure outcome, and then a fair coin splits it into two. At the price `κ` each plan can take one side
of the coin for sure; this gives `1` bit of information, `ζ − 1` for the smaller volumes and costs
`κ`.

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `κ`: the price of a bit of change (implicit)
* `r`: the rate of time, any real (implicit)
* `X`: a metric (implicit)
* `h`: `GoalFree.AxiomUnsteered X`
* `hX`: `∀ (S : GoalFree.Situation), S.Ok → IsLUB (GoalFree.bentValues κ ζ r S) (X S)`
* `κ`, `ζ`, `r` (implicit): the price, the exponent and the rate of time
* `X` (implicit), with `hX`: the metric is the least upper bound of the values at the price `κ`,
  `h`: a change that nobody steers does not raise it

The result is the inequality. -/
theorem price_ge {κ r : ℝ} {X : Situation → ℝ}
    (hX : ∀ S : Situation, S.Ok → IsLUB (bentValues κ ζ r S) (X S)) (h : AxiomUnsteered X) :
    ζ ≤ κ := by
  have half : IsChannel fun (_ : twoAlike.Out) (_ : Bool) => (1 / 2 : ℝ) :=
    ⟨fun _ _ => by norm_num, fun _ => by simp⟩
  have hN : splitCoin.Ok :=
    twoAlike_ok.noise half (fun _ => ⟨(), by norm_num⟩) fun _ _ _ => le_rfl
  have up := h twoAlike Bool (fun _ _ => 1 / 2) (fun _ => 0) twoAlike_ok half
    (fun _ => ⟨(), by norm_num⟩) fun _ _ _ => le_rfl
  have zero : X twoAlike ≤ 0 := by
    refine (hX _ twoAlike_ok).2 ?_
    rintro x ⟨Q, hQ, -, rfl⟩
    have e : ∀ i, Q i = fun _ => 1 := fun i => funext fun y => by
      have := (hQ i).2
      simpa using this
    refine planCapacity_le (M := (twoAlike.withLaws Q).menu) hQ (q := fun _ => 1)
      ⟨fun _ => zero_le_one, by simp⟩ (fun i y hy => absurd hy one_ne_zero) fun i => ?_
    show relEnt (Q i) (fun _ => 1) + bentWorth κ ζ r twoAlike Q i ≤ 0
    simp [bentWorth, planWorth, relEnt, e]
  -- after the coin: each plan takes one side
  obtain ⟨side, hside⟩ : ∃ f : Bool → Bool → ℝ, ∀ i z, f i z = if i = z then 1 else 0 :=
    ⟨fun i z => if i = z then 1 else 0, fun _ _ => rfl⟩
  have sideL : ∀ i, IsLaw (side i) := fun i => by
    refine ⟨fun z => ?_, ?_⟩
    · rw [hside]
      split_ifs <;> norm_num
    · simp [hside]
  have bit : ∀ (i : Bool) (q : Bool → ℝ), (∀ z, q z = 1 / 2) → relEnt (side i) q = 1 :=
    fun i q hq => by cases i <;> simp [relEnt, hside, hq]
  have eL : ∀ i z, splitCoin.menu.law i z = 1 / 2 := fun i z => by
    show ∑ _y : Unit, (1 : ℝ) * (1 / 2) = 1 / 2
    simp
  have eV : ∀ z, splitCoin.vol z = 1 / 2 := fun z => by
    show ∑ _y : Unit, (1 : ℝ) * (1 / 2) = 1 / 2
    simp
  have low := le_planCapacity (M := (splitCoin.withLaws side).menu) sideL
    (bentWorth κ ζ r splitCoin side) (p := fun _ => 1 / 2)
    ⟨fun _ => by norm_num, by show ∑ _i : Bool, (1 / 2 : ℝ) = 1; simp⟩
  have all := (low.trans ((hX _ hN).1 ⟨side, sideL, fun i z hz => absurd hz (by
    rw [eL]; norm_num), rfl⟩)).trans (up.trans zero)
  have worth : ∀ i : Bool, bentWorth κ ζ r splitCoin side i = ζ - 1 - κ := fun i => by
    show (ζ - 1) * relEnt (side i) _ + ∑ z : Bool, side i z * (-(ζ * r / Real.log 2) * 0)
      - κ * relEnt (side i) _ = _
    rw [bit i _ eV, bit i _ (eL i)]
    simp
  have inf : info (splitCoin.withLaws side).menu (fun _ => 1 / 2) = 1 := by
    have one : ∀ i : Bool,
        relEnt (side i) (play (splitCoin.withLaws side).menu fun _ => 1 / 2) = 1 :=
      fun i => bit i _ fun z => by
        show ∑ i : Bool, (1 / 2 : ℝ) * side i z = 1 / 2
        cases z <;> simp [hside]
    refine (Finset.sum_congr rfl fun i _ => congrArg ((1 / 2 : ℝ) * ·) (one i)).trans ?_
    show ∑ _i : Bool, (1 / 2 : ℝ) * 1 = 1
    simp
  have s : ∑ i : Bool, (1 / 2 : ℝ) * bentWorth κ ζ r splitCoin side i = ζ - 1 - κ := by
    simp only [worth]
    simp
  have fin : 1 + (ζ - 1 - κ) ≤ 0 := (congrArg₂ (· + ·) inf s).symm.trans_le all
  linarith

/-- **the prices for luck that the axioms allow are exactly those of at least `ζ`.** With such a
price the greatest value is the metric of the family with `β = 1 / (κ + 1 − ζ)`.

* `ζ`: how strongly unreliable outcomes are discounted (implicit)
* `r`: the rate of time, any real (implicit)
* `hζ`, `hr`: `1 ≤ ζ`; `0 ≤ r`
* `ζ` (implicit), with `hζ`: at least 1
* `r` (implicit), with `hr`: not negative
* `κ`: the price of a bit of change

The result: some metric is the least upper bound of the values at the price `κ` and meets the axioms
shared by all metrics of the family iff `ζ ≤ κ`. -/
theorem price_iff {r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) (κ : ℝ) :
    (∃ X : Situation → ℝ, AxiomsShared X ∧
      ∀ S : Situation, S.Ok → IsLUB (bentValues κ ζ r S) (X S)) ↔ ζ ≤ κ := by
  refine ⟨fun ⟨X, h, hX⟩ => price_ge hX h.unsteered, fun h => ?_⟩
  have k1 : 1 ≤ κ + 1 - ζ := by linarith
  have k0 := one_pos.trans_le k1
  have b0 : 0 < 1 / (κ + 1 - ζ) := one_div_pos.2 k0
  have b1 : 1 / (κ + 1 - ζ) ≤ 1 := (div_le_one k0).2 k1
  obtain ⟨ho, hl, -⟩ := familyPower_axioms b0.le b1 hζ hr
  refine ⟨_, ho.shared hl, fun S hS => ?_⟩
  have := (familyPower_bent b0 b1 hζ r hS).isLUB
  rwa [one_div_one_div, show κ + 1 - ζ + ζ - 1 = κ by ring] at this

end GoalFree

end SafeAgents
