import Trial.GoalFree.ProspectsRows
import Trial.GoalFree.ProspectsBits
import Trial.GoalFree.Family

/-!
# Metrics between Klyubin's empowerment and individual power, for random times (trial, for review)

`Between.lean` has for each order `β` between 0 and 1 a metric on situations, where each outcome
comes after one fixed delay and each plan brings exactly one outcome. This file has the metric for
prospects (`Prospects.lean`): the time at which an outcome comes may be random, nothing may come of
a plan, and there may be any number of plans. With `z = 1 + (ζ − 1) β` and `s = β ζ r / z`,

`2^(β X) = sup_p ∑_y v_y^(1−z) (∑_a p_a q_a(y)^(z/(1−β)))^(1−β)`, `q_a(y) = E_a[e^(−s D); y]`,

where `p` draws one of finitely many plans. So a random delay `D` enters through the mean of
`e^(−s D)`, with a rate `s` that depends on `β`. A fixed delay `d` counts `e^(−s d)` in `q`, and so
`e^(−ζ r d)` in `2^X`, whatever `β` is.

**What is here.** The two axioms that the files on prospects did not have yet, the list
`ProspectOptionAxioms`, the metric `prospectBetween`, and the first two properties of its sums: a
change of the outcome that nobody steers does not raise them (`Prospect.Ok.bestSum_noise_le`), and
mixtures of plans, and plans that are no sooner and no surer, add nothing
(`Prospect.bestSum_within_le`). That the metric meets the list is in `ProspectsFamilyList.lean`, and
that no metrics other than those of the family do is in `ProspectsFamilyIff.lean`.

**Status**: proved with the standard axioms only; no `sorry`. Definitions for review:
`Prospect.idle`, `Prospect.AxiomOutOfReach`, `ProspectOptionAxioms`, `Prospect.disc`,
`Prospect.bestSum`, `prospectBetween`.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

/-! ### Axioms -/

namespace Prospect

/-- **Further outcomes that no plan can bring about**, added to a prospect.

* `[Fintype Ω]`: `Ω` is finite
* `S`: the prospect
* `Ω`: the further outcomes, finitely many (implicit)
* `v`: their volumes

The result is a prospect with the same plans. -/
noncomputable def idle (S : Prospect) {Ω : Type} [Fintype Ω] (v : Ω → ℝ) : Prospect where
  Out := S.Out ⊕ Ω
  Opt := S.Opt
  law := fun a => Sum.elim (S.law a) fun _ => 0
  vol := Sum.elim S.vol v

/-- **What no plan can bring about does not matter** (`AxiomOutOfReach` for prospects).

* `X`: the metric

The axiom quantifies over the prospect `S` and the further outcomes `Ω` with their volumes `v`. The
result is a proposition. -/
def AxiomOutOfReach (X : Prospect → ℝ) : Prop := ∀ (S : Prospect) (Ω : Type) [Fintype Ω]
  (v : Ω → ℝ), S.Ok → (∀ y, 0 < v y) → X (S.idle v) = X S

end Prospect

/-- **The axioms of the family on situations, asked of prospects**: the four shared ones, that
outcomes out of reach do not matter, and that over a choice the numbers of options add up.

* `X`: the metric

The result is a proposition, the conjunction of the fields. -/
structure ProspectOptionAxioms (X : Prospect → ℝ) : Prop extends ProspectShared X where
  /-- what no plan can bring about does not matter

  * `X`: the metric (implicit)
  * `self`: `GoalFree.ProspectOptionAxioms X` -/
  outOfReach : Prospect.AxiomOutOfReach X
  /-- over a choice the numbers of options add up -/
  optionsAdd : Prospect.AxiomOptionsAdd X

/-! ### The metric -/

namespace Prospect

/-- **The discounted chance** of an outcome under a plan: the mean of `e^(−s D)` where the outcome
comes.

* `S`: the prospect
* `s`: the rate
* `a`: the plan
* `y`: the outcome

The result is a real; it is in `[0, 1]` if `S.Ok` and `0 ≤ s`. -/
noncomputable def disc (S : Prospect) (s : ℝ) (a : S.Opt) (y : S.Out) : ℝ :=
  (meanDisc s (S.law a y)).toReal

/-- **The greatest sum** `∑_y v_y^(1−z) (∑_a p_a q_a(y)^α)^(z/α)` over all ways to draw one of
finitely many plans, with the discounted chances `q_a(y)`: a supremum.

* `α`: the order of the mean over the plans
* `z`: the exponent of the chances
* `s`: the rate of the discount
* `S`: the prospect

The result is a real. -/
noncomputable def bestSum (α z s : ℝ) (S : Prospect) : ℝ :=
  sSup {t | ∃ (n : ℕ) (h : Fin n → S.Opt) (w : Fin n → ℝ), IsLaw w ∧
    t = rowSum α z S.vol (fun i => S.disc s (h i)) w}

end Prospect

/-- **The metric of order `β` between Klyubin's empowerment and individual power, for prospects**,
in bits.

* `β`: the order of the mean after a seen lot, meant to lie between 0 and 1
* `ζ`, `r`: the exponent of the chances and the rate of time, as in `power ζ r`
* `S`: the prospect

The result is the number of bits. -/
noncomputable def prospectBetween (β ζ r : ℝ) (S : Prospect) : ℝ :=
  1 / β * Real.logb 2 (S.bestSum ((1 + (ζ - 1) * β) / (1 - β)) (1 + (ζ - 1) * β)
    (ζ * r * β / (1 + (ζ - 1) * β)))

namespace Prospect

variable {S T : Prospect} {α z s : ℝ}

/-! ### Discounted chances -/

/-- the mean discount is at most 1.

* `S`: the prospect (implicit)
* `s`: the rate (implicit)
* `hS`, `hs`: `S.Ok`; `0 ≤ s`
* `S` (implicit), with `hS`: its laws, `hs`: a rate that is not negative
* `a`, `y`: a plan and an outcome

The result is the inequality. -/
theorem Ok.meanDisc_le_one (hS : S.Ok) (hs : 0 ≤ s) (a : S.Opt) (y : S.Out) :
    meanDisc s (S.law a y) ≤ 1 := (meanDisc_le_mass hs (hS.later a y)).trans (hS.law_le a y)

/-- the discounted chance is not negative.

* `S`: the prospect
* `s`: the rate
* `a`, `y`: a plan and an outcome

The result is the inequality. -/
theorem disc_nonneg (S : Prospect) (s : ℝ) (a : S.Opt) (y : S.Out) : 0 ≤ S.disc s a y :=
  ENNReal.toReal_nonneg

/-- the discounted chance is at most 1.

* `S`: the prospect (implicit)
* `s`: the rate (implicit)
* `hS`, `hs`: `S.Ok`; `0 ≤ s`
* `S` (implicit), with `hS`: its laws, `hs`: a rate that is not negative
* `a`, `y`: a plan and an outcome

The result is the inequality. -/
theorem Ok.disc_le_one (hS : S.Ok) (hs : 0 ≤ s) (a : S.Opt) (y : S.Out) : S.disc s a y ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hS.meanDisc_le_one hs a y)

/-! ### The supremum -/

/-- the sums are bounded.

* `S`: the prospect (implicit)
* `α`: the order of the mean over the plans (implicit)
* `z`: the exponent of the chances (implicit)
* `s`: the rate (implicit)
* `hS`, `hs`, `hα`, `hz`: `S.Ok`; `0 ≤ s`; `0 < α`; `0 ≤ z`
* `S` (implicit), with `hS`: its laws, `hs`: a rate that is not negative
* `α`, `z` (implicit), with `hα`: positive, `hz`: not negative

The result is the property. -/
theorem Ok.bddAbove_sums (hS : S.Ok) (hs : 0 ≤ s) (hα : 0 < α) (hz : 0 ≤ z) :
    BddAbove {t | ∃ (n : ℕ) (h : Fin n → S.Opt) (w : Fin n → ℝ), IsLaw w ∧
      t = rowSum α z S.vol (fun i => S.disc s (h i)) w} := by
  refine ⟨∑ y, S.vol y ^ (1 - z), ?_⟩
  rintro _ ⟨n, h, w, hw, rfl⟩
  refine Finset.sum_le_sum fun y _ => ?_
  have h1 : ∑ i, w i * S.disc s (h i) y ^ α ≤ 1 := by
    rw [← hw.2]
    exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw.1 i)
      (Real.rpow_le_one (S.disc_nonneg s _ y) (hS.disc_le_one hs _ y) hα.le)
  refine mul_le_of_le_one_right (Real.rpow_nonneg (hS.vol y).le _) (Real.rpow_le_one
    (meanOrder_nonneg hw.1 fun i => S.disc_nonneg s _ y) (Real.rpow_le_one
      (meanOrder_sum_nonneg hw.1 fun i => S.disc_nonneg s _ y) h1 (one_div_pos.2 hα).le) hz)

/-- each way to draw one of finitely many plans gives at most the greatest sum.

* `[Fintype J]`: `J` is finite
* `S`: the prospect (implicit)
* `α`: the order of the mean over the plans (implicit)
* `z`: the exponent of the chances (implicit)
* `s`: the rate (implicit)
* `h`: an element of `J → S.Opt`
* `hS`, `hs`, `hα`, `hz`: `S.Ok`; `0 ≤ s`; `0 < α`; `0 ≤ z`
* `hw`: `GoalFree.IsLaw w`
* `S` (implicit), with `hS`: its laws, `hs`: a rate that is not negative
* `α`, `z` (implicit), with `hα`: positive, `hz`: not negative
* `J`: names of the plans, finitely many (implicit), `h`: the plans
* `w`: their chances (implicit), with `hw`: a law

The result is the inequality. -/
theorem Ok.rowSum_le (hS : S.Ok) (hs : 0 ≤ s) (hα : 0 < α) (hz : 0 ≤ z) {J : Type} [Fintype J]
    (h : J → S.Opt) {w : J → ℝ} (hw : IsLaw w) :
    rowSum α z S.vol (fun j => S.disc s (h j)) w ≤ S.bestSum α z s := by
  refine le_csSup (hS.bddAbove_sums hs hα hz) ⟨Fintype.card J,
    fun i => h ((Fintype.equivFin J).symm i), fun i => w ((Fintype.equivFin J).symm i),
    ⟨fun i => hw.1 _, ?_⟩, ?_⟩
  · rw [Equiv.sum_comp (Fintype.equivFin J).symm w]
    exact hw.2
  · refine Finset.sum_congr rfl fun y _ => congrArg (fun m => S.vol y ^ (1 - z) * m ^ z) ?_
    exact congrArg (· ^ (1 / α)) (Equiv.sum_comp (Fintype.equivFin J).symm
      fun j => w j * S.disc s (h j) y ^ α).symm

/-- a common bound of all multiples of the sums is a bound of this multiple of the greatest one.

* `S`: the prospect (implicit)
* `α`: the order of the mean over the plans (implicit)
* `z`: the exponent of the chances (implicit)
* `s`: the rate (implicit)
* `hc`: `0 ≤ c`
* `h`: `∀ (n : ℕ) (h : Fin n → S.Opt) (w : Fin n → ℝ), GoalFree.IsLaw w → c * GoalFree.rowSum α z
  S.vol (fun i ↦ S.disc s (h i)) w ≤ b`
* `S`, `α`, `z`, `s` (implicit)
* `c`: the factor (implicit), with `hc`: not negative
* `b`: the bound (implicit), with `h`: it holds for each way to draw one of finitely many plans

The result is the inequality. -/
theorem mul_bestSum_le {c b : ℝ} (hc : 0 ≤ c) (h : ∀ (n : ℕ) (h : Fin n → S.Opt) (w : Fin n → ℝ),
    IsLaw w → c * rowSum α z S.vol (fun i => S.disc s (h i)) w ≤ b) :
    c * S.bestSum α z s ≤ b := by
  have a := S.ne.some
  have one : IsLaw fun _ : Fin 1 => (1 : ℝ) := ⟨fun _ => zero_le_one, by simp⟩
  rcases hc.eq_or_lt with rfl | hc
  · have := h 1 (fun _ => a) _ one
    rw [zero_mul] at this ⊢
    exact this
  · rw [← le_div_iff₀' hc]
    refine csSup_le ⟨_, 1, fun _ => a, _, one, rfl⟩ ?_
    rintro _ ⟨n, k, w, hw, rfl⟩
    rw [le_div_iff₀' hc]
    exact h n k w hw

/-- a bound of all sums is a bound of the greatest one.

* `S`: the prospect (implicit)
* `α`: the order of the mean over the plans (implicit)
* `z`: the exponent of the chances (implicit)
* `s`: the rate (implicit)
* `h`: `∀ (n : ℕ) (h : Fin n → S.Opt) (w : Fin n → ℝ), GoalFree.IsLaw w → GoalFree.rowSum α z S.vol
  (fun i ↦ S.disc s (h i)) w ≤ b`
* `S`, `α`, `z`, `s` (implicit)
* `b`: the bound (implicit), with `h`: it holds for each way to draw one of finitely many plans

The result is the inequality. -/
theorem bestSum_le {b : ℝ} (h : ∀ (n : ℕ) (h : Fin n → S.Opt) (w : Fin n → ℝ),
    IsLaw w → rowSum α z S.vol (fun i => S.disc s (h i)) w ≤ b) : S.bestSum α z s ≤ b := by
  have := mul_bestSum_le (S := S) (α := α) (z := z) (s := s) (b := b) zero_le_one
    fun n k w hw => by rw [one_mul]; exact h n k w hw
  rwa [one_mul] at this

/-- below the greatest sum there is always a sum that is greater.

* `S`: the prospect (implicit)
* `α`: the order of the mean over the plans (implicit)
* `z`: the exponent of the chances (implicit)
* `s`: the rate (implicit)
* `ht`: `t < GoalFree.Prospect.bestSum α z s S`
* `S`, `α`, `z`, `s` (implicit)
* `t`: a number (implicit), with `ht`: smaller than the greatest sum

The result is the way to draw one of finitely many plans. -/
theorem exists_lt_rowSum {t : ℝ} (ht : t < S.bestSum α z s) :
    ∃ (n : ℕ) (h : Fin n → S.Opt) (w : Fin n → ℝ), IsLaw w ∧
      t < rowSum α z S.vol (fun i => S.disc s (h i)) w := by
  have a := S.ne.some
  obtain ⟨_, ⟨n, h, w, hw, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (⟨_, 1, fun _ => a, fun _ => 1,
    ⟨fun _ => zero_le_one, by simp⟩, rfl⟩ : Set.Nonempty {t | ∃ (n : ℕ) (h : Fin n → S.Opt)
      (w : Fin n → ℝ), IsLaw w ∧ t = rowSum α z S.vol (fun i => S.disc s (h i)) w}) ht
  exact ⟨n, h, w, hw, hlt⟩

/-- the greatest sum is positive.

* `S`: the prospect (implicit)
* `α`: the order of the mean over the plans (implicit)
* `z`: the exponent of the chances (implicit)
* `s`: the rate (implicit)
* `hS`, `hs`, `hα`, `hz`: `S.Ok`; `0 ≤ s`; `0 < α`; `0 ≤ z`
* `S` (implicit), with `hS`: its laws, `hs`: a rate that is not negative
* `α`, `z` (implicit), with `hα`: positive, `hz`: not negative

The result is the inequality. -/
theorem Ok.bestSum_pos (hS : S.Ok) (hs : 0 ≤ s) (hα : 0 < α) (hz : 0 ≤ z) :
    0 < S.bestSum α z s := by
  obtain ⟨a, y, h⟩ := hS.some
  have hw : IsLaw fun _ : Unit => (1 : ℝ) := ⟨fun _ => zero_le_one, by simp⟩
  refine lt_of_lt_of_le ?_ (hS.rowSum_le hs hα hz (fun _ : Unit => a) hw)
  have hd : 0 < S.disc s a y := ENNReal.toReal_pos (fun h' => h ((meanDisc_eq_zero_iff s _).1 h'))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (hS.meanDisc_le_one hs a y))
  refine Finset.sum_pos' (fun y _ => mul_nonneg (Real.rpow_nonneg (hS.vol y).le _)
    (Real.rpow_nonneg (meanOrder_nonneg hw.1 fun _ => S.disc_nonneg s a y) _))
    ⟨y, Finset.mem_univ y, mul_pos (Real.rpow_pos_of_pos (hS.vol y) _) (Real.rpow_pos_of_pos
      (Real.rpow_pos_of_pos ?_ _) _)⟩
  rw [Fintype.sum_unique, one_mul]
  exact Real.rpow_pos_of_pos hd _

/-! ### What nobody steers, and more plans -/

/-- a change of the outcome that nobody steers does not raise the greatest sum.

* `Ω`: the further outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `S`: the prospect (implicit)
* `α`: the order of the mean over the plans (implicit)
* `z`: the exponent of the chances (implicit)
* `s`: the rate (implicit)
* `hS`, `hs`, `hα`, `hz`: `S.Ok`; `0 ≤ s`; `1 ≤ α`; `1 ≤ z`
* `hκ`: `Pool.IsChannel κ`
* `S` (implicit), with `hS`: its laws, `hs`: a rate that is not negative
* `α`, `z` (implicit), with `hα`, `hz`: at least 1
* `κ`: the channel (implicit), with `hκ`: its laws

The result is the inequality. -/
theorem Ok.bestSum_noise_le (hS : S.Ok) (hs : 0 ≤ s) (hα : 1 ≤ α) (hz : 1 ≤ z) {Ω : Type}
    [Fintype Ω] {κ : S.Out → Ω → ℝ} (hκ : IsChannel κ) :
    (S.noise κ).bestSum α z s ≤ S.bestSum α z s := by
  have e : ∀ a t, (S.noise κ).disc s a t = ∑ y, κ y t * S.disc s a y := fun a t => by
    show (meanDisc s (∑ y, ENNReal.ofReal (κ y t) • S.law a y)).toReal = _
    rw [meanDisc_sum, ENNReal.toReal_sum fun y _ => by
      rw [meanDisc_smul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.one_ne_top (hS.meanDisc_le_one hs a y))]
    exact Finset.sum_congr rfl fun y _ => by
      rw [meanDisc_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hκ.1 y t)]
      rfl
  refine bestSum_le fun n h w hw => ?_
  refine le_trans (le_of_eq ?_) ((rowSum_noise_le hα hz hS.vol (fun i y => S.disc_nonneg s (h i) y)
    hw.1 hκ).trans (hS.rowSum_le hs (one_pos.trans_le hα) (zero_le_one.trans hz) h hw))
  exact congrArg (fun x => rowSum α z (through κ S.vol) x w) (funext fun i => funext (e (h i)))

/-- **mixtures of plans, and plans that are no sooner and no surer, add nothing.**

* `[Fintype Ω]`, `[Nonempty A]`, `[Nonempty B]`: `Ω` is finite; `A` is not empty; `B` is not empty
* `α`: the order of the mean over the plans (implicit)
* `z`: the exponent of the chances (implicit)
* `s`: the rate (implicit)
* `P`: an element of `A → Ω → MeasureTheory.Measure ℝ`
* `Q`: an element of `B → Ω → MeasureTheory.Measure ℝ`
* `hs`, `hα`, `hz`: `0 ≤ s`; `1 ≤ α`; `1 ≤ z`
* `hP`: `{ Out := Ω, fin := inst✝², Opt := A, ne := inst✝¹, law := P, vol := v }.Ok`
* `hQ`: `{ Out := Ω, fin := inst✝², Opt := B, ne := inst✝, law := Q, vol := v }.Ok`
* `Ω`, `A`, `B`: the outcomes and the two sets of plans (implicit)
* `v`: the volumes, `P`, `Q`: the laws of the times (implicit), with `hP`, `hQ`: both prospects have
  their laws
* `h`: to each plan of the first a mixture of plans of the second, as in `AxiomMorePlans`
* `α`, `z`, `s` (implicit), with `hs`: not negative, `hα`, `hz`: at least 1

The result is the inequality. -/
theorem bestSum_within_le (hs : 0 ≤ s) (hα : 1 ≤ α) (hz : 1 ≤ z) {Ω A B : Type} [Fintype Ω]
    [Nonempty A] [Nonempty B] {v : Ω → ℝ} {P : A → Ω → Measure ℝ} {Q : B → Ω → Measure ℝ}
    (hP : (⟨Ω, A, P, v⟩ : Prospect).Ok) (hQ : (⟨Ω, B, Q, v⟩ : Prospect).Ok)
    (h : ∀ a, ∃ q : PMF B, ∀ y t, P a y (Iic t) ≤ ∑' b, q b * Q b y (Iic t)) :
    (⟨Ω, A, P, v⟩ : Prospect).bestSum α z s ≤ (⟨Ω, B, Q, v⟩ : Prospect).bestSum α z s := by
  have a0 := one_pos.trans_le hα
  have z0 := zero_le_one.trans hz
  choose q hq using h
  have hm : ∀ a y, meanDisc s (P a y) ≤ ∑' b, q a b * meanDisc s (Q b y) := fun a y => by
    refine (meanDisc_mono (ν := Measure.sum fun b => q a b • Q b y) hs fun t => ?_).trans
      (le_of_eq ?_)
    · rw [Measure.sum_apply _ measurableSet_Iic]
      exact hq a y t
    · unfold meanDisc
      rw [lintegral_sum_measure]
      exact tsum_congr fun b => lintegral_smul_measure _ _
  have qt : ∀ a b, q a b ≠ ⊤ := fun a b =>
    ne_top_of_le_ne_top ENNReal.one_ne_top ((q a).coe_le_one b)
  have mass : ∀ a (F : Finset B), ∑ b ∈ F, (q a b).toReal ≤ 1 := fun a F => by
    rw [← ENNReal.toReal_sum fun b _ => qt a b]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
    rw [ENNReal.ofReal_one, ← (q a).tsum_coe]
    exact sum_le_tsum F
  -- finitely many plans of the second prospect come close to the mixture
  have near : ∀ δ : ℝ, 0 < δ → ∀ a y, ∀ᶠ F : Finset B in atTop, (1 - δ) *
      (⟨Ω, A, P, v⟩ : Prospect).disc s a y
        ≤ ∑ b ∈ F, (q a b).toReal * (⟨Ω, B, Q, v⟩ : Prospect).disc s b y := fun δ hδ a y => by
    have fin : ∑' b, q a b * meanDisc s (Q b y) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (tsum_le_tsum fun b =>
        mul_le_of_le_one_right' (hQ.meanDisc_le_one hs b y)) (q a).tsum_coe.le)
    have hsum := ENNReal.hasSum_toReal fin
    rw [← ENNReal.tsum_toReal_eq fun b => ne_top_of_tsum_ne_top fin b] at hsum
    have le : (⟨Ω, A, P, v⟩ : Prospect).disc s a y ≤ (∑' b, q a b * meanDisc s (Q b y)).toReal :=
      ENNReal.toReal_mono fin (hm a y)
    rcases (disc_nonneg (⟨Ω, A, P, v⟩ : Prospect) s a y).eq_or_lt with h0 | h0
    · refine Eventually.of_forall fun F => ?_
      rw [← h0, mul_zero]
      exact Finset.sum_nonneg fun b _ => mul_nonneg ENNReal.toReal_nonneg
        (disc_nonneg (⟨Ω, B, Q, v⟩ : Prospect) s b y)
    · have lt : (1 - δ) * (⟨Ω, A, P, v⟩ : Prospect).disc s a y
          < (∑' b, q a b * meanDisc s (Q b y)).toReal := lt_of_lt_of_le (by nlinarith) le
      filter_upwards [hsum.eventually (lt_mem_nhds lt)] with F hF
      refine hF.le.trans (le_of_eq (Finset.sum_congr rfl fun b _ => ?_))
      exact ENNReal.toReal_mul
  refine bestSum_le fun n k w hw => ?_
  have key : ∀ δ : ℝ, 0 < δ → δ < 1 → (1 - δ) ^ z * rowSum α z v
      (fun i => (⟨Ω, A, P, v⟩ : Prospect).disc s (k i)) w
        ≤ (⟨Ω, B, Q, v⟩ : Prospect).bestSum α z s := fun δ h0 h1 => by
    obtain ⟨F, hF⟩ := (eventually_all.2 fun i : Fin n => eventually_all.2 fun y : Ω =>
      near δ h0 (k i) y).exists
    have hd : 0 ≤ 1 - δ := (sub_pos.2 h1).le
    have hw' : IsLaw fun j : Option F => j.elim (1 - ∑ b : F, ∑ i, w i * (q (k i) b).toReal)
        fun b => ∑ i, w i * (q (k i) b).toReal := by
      refine ⟨fun j => ?_, by rw [Fintype.sum_option]; exact sub_add_cancel _ _⟩
      cases j with
      | none =>
        refine sub_nonneg.2 ?_
        rw [Finset.sum_comm, ← hw.2]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_coe_sort F fun b => (q (k i) b).toReal]
        exact mul_le_of_le_one_right (hw.1 i) (mass (k i) F)
      | some b => exact Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) ENNReal.toReal_nonneg
    refine le_trans ?_ (hQ.rowSum_le hs a0 z0
      (fun j : Option F => j.elim (Classical.arbitrary B) fun b => b.1) hw')
    rw [← rowSum_smul a0 (fun i y => disc_nonneg _ s (k i) y) hw.1 hd]
    refine rowSum_le_of a0 z0 hP.vol (fun i y => mul_nonneg hd (disc_nonneg _ s (k i) y)) hw.1
      fun y => ?_
    rw [Fintype.sum_option]
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg (hw'.1 none)
      (Real.rpow_nonneg (disc_nonneg (⟨Ω, B, Q, v⟩ : Prospect) s _ y) _)))
    show _ ≤ ∑ b : F, (∑ i, w i * (q (k i) b).toReal)
      * (⟨Ω, B, Q, v⟩ : Prospect).disc s b.1 y ^ α
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw.1 i)
    refine (Real.rpow_le_rpow (mul_nonneg hd (disc_nonneg _ s (k i) y)) (hF i y) a0.le).trans ?_
    rw [← Finset.sum_coe_sort F fun b => (q (k i) b).toReal * (⟨Ω, B, Q, v⟩ : Prospect).disc s b y]
    refine sub_jensen hα (fun b => ENNReal.toReal_nonneg) ?_
      fun b => disc_nonneg (⟨Ω, B, Q, v⟩ : Prospect) s b.1 y
    rw [Finset.sum_coe_sort F fun b => (q (k i) b).toReal]
    exact mass (k i) F
  have lim : Tendsto (fun δ : ℝ => (1 - δ) ^ z * rowSum α z v
      (fun i => (⟨Ω, A, P, v⟩ : Prospect).disc s (k i)) w) (𝓝[>] 0) (𝓝 (rowSum α z v
        (fun i => (⟨Ω, A, P, v⟩ : Prospect).disc s (k i)) w)) := by
    have c : Continuous fun δ : ℝ => (1 - δ) ^ z * rowSum α z v
        (fun i => (⟨Ω, A, P, v⟩ : Prospect).disc s (k i)) w :=
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr z0).mul continuous_const
    have := c.tendsto 0
    rw [sub_zero, Real.one_rpow, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (one_pos (α := ℝ))] with δ hδ
  exact key δ hδ.1 hδ.2

end Prospect

end GoalFree

end SafeAgents
