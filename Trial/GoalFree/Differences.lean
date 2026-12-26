import Trial.GoalFree.Own
import Trial.GoalFree.Capacity

/-!
# Power without goals: axioms on which the two metrics part (trial, for review)

Further axioms that name no goal, with the verdict for the metric of the published note, `power ζ r`
with `ζ > 0` and any real `r`, and for Klyubin's empowerment, `klyubin`. Every verdict is proved.

| Axiom | `power ζ r` | `klyubin` |
|---|---|---|
| `AxiomNowhereBest`: a further plan that is nowhere the surest changes nothing | holds | fails |
| `AxiomNoChoice`: with one plan only, power is 0 | iff `ζ = 1` and `r = 0` | holds |
| `AxiomSeenLotBits`: after a seen lot, power is the mean, in bits | fails | holds |
| `AxiomPlanBound`: at most `log₂` of the number of plans | iff `ζ = 1` and `r ≥ 0` | holds |
| `AxiomPlanBoundLarge`: the same, for volumes of at least 1 | iff `ζ ≥ 1` and `r ≥ 0` | holds |
| `AxiomLosesHalf`: if half the time nothing comes of the plan, power is halved | fails | holds |
| `AxiomSmallTarget`: a sure outcome of smaller volume gives more power | iff `ζ > 1` | fails |
| `AxiomSooner`: a sure outcome that comes later gives less power | iff `r > 0` | fails |

The theorems, in the order of the rows:

* for `power ζ r`: `power_nowhereBest`, `noChoice_iff`, `not_seenLotBits_power`, `planBound_iff`,
  `planBoundLarge_iff`, `not_losesHalf_power`, and in `Own.lean`, where the last two axioms are
  defined, `smallTarget_iff`, `sooner_iff`;
* for `klyubin`: `not_nowhereBest_klyubin`, `klyubin_noChoice`, `klyubin_seenLotBits`,
  `klyubin_planBound`, `klyubin_planBoundLarge`, `klyubin_losesHalf`, and for the last two rows
  `not_smallTarget_sooner_klyubin`.

Two results with more detail:

* `klyubin_twoOfThree`: the example for the first row. With the plans `(1/2, 1/2, 0)` and
  `(0, 1/2, 1/2)` Klyubin's empowerment is 1/2; the further plan `(1/2, 0, 1/2)` raises it to
  `log₂ (3/2)`.
* `value_losesHalf`: what happens to the note's metric in the sixth row. The part of the count that
  comes from the outcomes of the situation falls by the factor `2^(−ζ)`; "nothing" adds a part of
  its own.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: the six axioms of this file, `twoOfThree`, `thirdPlan`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-- `log₂ (3/2)` is not 1/2.

The result is the inequality. -/
theorem logb_three_halves_ne : Real.logb 2 (3 / 2) ≠ 1 / 2 := fun h => by
  have h1 : Real.logb 2 ((3 / 2 : ℝ) ^ 2) = 1 := by
    rw [Real.logb_pow, h]
    norm_num
  have h2 := Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1)
    (by norm_num : (0 : ℝ) < (3 / 2) ^ 2)
  rw [h1] at h2
  norm_num at h2

/-! ### A further plan that is nowhere the surest -/

/-- **A further plan that is for no outcome the surest way to bring it about changes nothing.** For
each outcome, some other plan of the menu makes it at least as likely.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `v` and delays `d`, the menu `M`, and the
law `p` of the further plan. The result is a proposition. -/
def AxiomNowhereBest (X : Situation → ℝ) : Prop := ∀ (Ω : Type) [Fintype Ω] (v d : Ω → ℝ)
  (M : Menu Ω) (p : Ω → ℝ), (∀ y, 0 < v y) → (∀ y, 0 ≤ d y) → M.Ok → IsLaw p →
    (∀ y, ∃ i, p y ≤ M.law i y) → X ⟨Ω, M.add p, v, d⟩ = X ⟨Ω, M, v, d⟩

/-- **a further plan that is nowhere the surest changes nothing in the note's metric**, which reads
only the greatest chance of each outcome.

* `ζ`, `r`: the exponent and the rate, any reals

The result is the axiom for this metric. -/
theorem power_nowhereBest (ζ r : ℝ) : AxiomNowhereBest (power ζ r) := by
  intro Ω _ v d M p _ _ _ _ h
  have hr : ∀ y, (M.add p).reach y = M.reach y := fun y => by
    refine le_antisymm (Menu.reach_le fun (i : Option M.Opt) => ?_)
      (Menu.reach_le fun i => (M.add p).le_reach y (some i))
    cases i with
    | none =>
      obtain ⟨i, hi⟩ := h y
      exact hi.trans (M.le_reach y i)
    | some i => exact M.le_reach y i
  have e : value ζ r ⟨Ω, M.add p, v, d⟩ = value ζ r ⟨Ω, M, v, d⟩ :=
    Finset.sum_congr rfl fun y _ => by
      show v y ^ (1 - ζ) * (Real.exp (-(r * d y)) * (M.add p).reach y) ^ ζ = _
      rw [hr]
  rw [power, power, e]

/-- **a way to play against which all plans stand out equally gives Klyubin's empowerment.**

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hp`, `hq`, `hc`: `M.Ok`; `GoalFree.IsLaw p`; `GoalFree.play M p = q`; `∀ (i : M.Opt),
  GoalFree.Covers q (M.law i)`
* `h`: `∀ (i : M.Opt), GoalFree.relEnt (M.law i) q = c`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu, with `hM`: its laws are probability laws
* `p`: the chance with which each plan is taken, with `hp`: a probability law
* `q`: the law of the outcome that comes of it, with `hq`: the equation, `hc`: it covers every plan
* `c`: the common value of the relative entropies, with `h`: the equations

The result is the equation. -/
theorem klyubin_eq_of_equal {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ}
    (hp : IsLaw p) {q : Ω → ℝ} (hq : play M p = q) (hc : ∀ i, Covers q (M.law i)) {c : ℝ}
    (h : ∀ i, relEnt (M.law i) q = c) : klyubinEmpowerment M = c := by
  subst hq
  refine le_antisymm (klyubin_le hM (play_law hM hp) hc fun i => (h i).le) ?_
  have h2 : info M p = c := by
    unfold info
    simp only [h]
    rw [← Finset.sum_mul, hp.2, one_mul]
  exact h2 ▸ info_le_klyubin hM hp

/-- **the two plans of the example**: each brings about one of two outcomes by a fair toss, and the
two pairs have the middle outcome in common. The laws are `(1/2, 1/2, 0)` and `(0, 1/2, 1/2)`.

The result is a menu on three outcomes. -/
noncomputable def twoOfThree : Menu (Fin 3) :=
  acts fun b : Bool => cond b ![1 / 2, 1 / 2, 0] ![0, 1 / 2, 1 / 2]

/-- **the further plan of the example**, `(1/2, 0, 1/2)`: a fair toss between the two outer
outcomes, each of which one of the two plans brings about as surely.

The result is a law on three outcomes. -/
noncomputable def thirdPlan : Fin 3 → ℝ := ![1 / 2, 0, 1 / 2]

/-- the example has probability laws.

The result is the pair of the two properties. -/
theorem twoOfThree_ok : twoOfThree.Ok ∧ IsLaw thirdPlan := by
  refine ⟨fun (b : Bool) => ?_, fun y => ?_, ?_⟩
  · show (∀ y, 0 ≤ (cond b ![1 / 2, 1 / 2, 0] ![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) y)
      ∧ ∑ y, (cond b ![1 / 2, 1 / 2, 0] ![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) y = 1
    refine ⟨fun y => ?_, ?_⟩
    · cases b <;> fin_cases y <;> norm_num
    · rw [Fin.sum_univ_three]
      cases b <;> norm_num
  · fin_cases y <;> norm_num [thirdPlan]
  · rw [Fin.sum_univ_three]
    norm_num [thirdPlan]

/-- **the two values of the example**: 1/2 with the two plans, `log₂ (3/2)` with the further one.

The result is the pair of the equations. -/
theorem klyubin_twoOfThree : klyubinEmpowerment twoOfThree = 1 / 2 ∧
    klyubinEmpowerment (twoOfThree.add thirdPlan) = Real.logb 2 (3 / 2) := by
  obtain ⟨h1, h2⟩ := twoOfThree_ok
  have l2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  constructor
  · refine klyubin_eq_of_equal h1 (p := fun _ => 1 / 2) (q := ![1 / 4, 1 / 2, 1 / 4])
      ⟨fun _ => one_half_pos.le, ?_⟩ ?_ ?_ ?_
    · show ∑ _ : Bool, (1 / 2 : ℝ) = 1
      norm_num
    · funext y
      show ∑ b : Bool, (1 / 2 : ℝ)
        * (cond b ![1 / 2, 1 / 2, 0] ![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) y = _
      rw [Fintype.sum_bool]
      fin_cases y <;> norm_num
    · intro i y h
      exfalso
      revert h
      fin_cases y <;> norm_num
    · intro (b : Bool)
      show ∑ y, (cond b ![1 / 2, 1 / 2, 0] ![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) y * Real.logb 2
        ((cond b ![1 / 2, 1 / 2, 0] ![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) y
          / (![1 / 4, 1 / 2, 1 / 4] : Fin 3 → ℝ) y) = 1 / 2
      rw [Fin.sum_univ_three]
      have e : Real.logb 2 (2⁻¹ * 4) = 1 := by
        rw [← l2]
        norm_num
      cases b <;> simp [e]
  · refine klyubin_eq_of_equal (h1.add h2.1 h2.2) (p := fun _ => 1 / 3) (q := fun _ => 1 / 3)
      ⟨fun _ => by norm_num, ?_⟩ ?_ ?_ ?_
    · show ∑ _ : Option Bool, (1 / 3 : ℝ) = 1
      rw [Fintype.sum_option, Fintype.sum_bool]
      norm_num
    · funext y
      show ∑ i : Option Bool, (1 / 3 : ℝ) * (twoOfThree.add thirdPlan).law i y = _
      rw [Fintype.sum_option, Fintype.sum_bool]
      show 1 / 3 * thirdPlan y + (1 / 3 * (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) y
        + 1 / 3 * (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) y) = 1 / 3
      fin_cases y <;> norm_num [thirdPlan]
    · intro i y h
      norm_num at h
    · have key : ∀ x : Fin 3 → ℝ, (∀ y, x y = 0 ∨ x y = 1 / 2) → ∑ y, x y = 1 →
          relEnt x (fun _ => 1 / 3) = Real.logb 2 (3 / 2) := fun x hx h => by
        have t : ∀ y, x y * Real.logb 2 (x y / (1 / 3)) = x y * Real.logb 2 (3 / 2) := fun y => by
          rcases hx y with h | h
          · rw [h, zero_mul, zero_mul]
          · rw [h]
            norm_num
        show ∑ y, x y * Real.logb 2 (x y / (1 / 3)) = _
        rw [Finset.sum_congr rfl fun y _ => t y, ← Finset.sum_mul, h, one_mul]
      intro (i : Option Bool)
      refine key _ (fun y => ?_) ((h1.add h2.1 h2.2) i).2
      rcases i with _ | b
      · show thirdPlan y = 0 ∨ thirdPlan y = 1 / 2
        fin_cases y <;> norm_num [thirdPlan]
      · show (cond b ![1 / 2, 1 / 2, 0] ![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) y = 0
          ∨ (cond b ![1 / 2, 1 / 2, 0] ![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) y = 1 / 2
        cases b <;> fin_cases y <;> norm_num

/-- **a further plan that is nowhere the surest can raise Klyubin's empowerment**
(`klyubin_twoOfThree`).

The result is the negation of the axiom. -/
theorem not_nowhereBest_klyubin : ¬ AxiomNowhereBest klyubin := fun H => by
  obtain ⟨h1, h2⟩ := twoOfThree_ok
  obtain ⟨e1, e2⟩ := klyubin_twoOfThree
  have h : klyubinEmpowerment (twoOfThree.add thirdPlan) = klyubinEmpowerment twoOfThree :=
    H (Fin 3) (fun _ => 1) (fun _ => 0) twoOfThree thirdPlan (fun _ => one_pos) (fun _ => le_rfl)
      h1 h2 fun y => by
        fin_cases y
        · exact ⟨true, by show thirdPlan 0 ≤ (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 0
                          norm_num [thirdPlan]⟩
        · exact ⟨true, by show thirdPlan 1 ≤ (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) 1
                          norm_num [thirdPlan]⟩
        · exact ⟨false, by show thirdPlan 2 ≤ (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) 2
                           norm_num [thirdPlan]⟩
  rw [e1, e2] at h
  exact logb_three_halves_ne h

/-! ### One plan only -/

/-- **With one plan only, power is 0**: who has nothing to choose has no power, whatever comes.

* `X`: the metric

The axiom quantifies over the situation `S`, whose plans are all the same one. The result is a
proposition. -/
def AxiomNoChoice (X : Situation → ℝ) : Prop :=
  ∀ S : Situation, S.Ok → (∀ i j : S.menu.Opt, i = j) → X S = 0

/-- **with one plan only Klyubin's empowerment is 0.**

The result is the axiom for this metric. -/
theorem klyubin_noChoice : AxiomNoChoice klyubin := fun _ hS h =>
  klyubin_const hS.menu fun i j => by rw [h i j]

/-- **with one plan only the note's metric is always 0 exactly for `ζ = 1` and `r = 0`.** Otherwise
the volume or the delay of one sure outcome changes it.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the equivalence. -/
theorem noChoice_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomNoChoice (power ζ r) ↔ ζ = 1 ∧ r = 0 := by
  constructor
  · intro H
    have h1 := H (sure 2 0) (ok_sure two_pos le_rfl) fun _ _ => rfl
    have h2 := H (sure 1 1) (ok_sure one_pos zero_le_one) fun _ _ => rfl
    rw [power_sure hζ r two_pos, Real.logb_self_eq_one one_lt_two, mul_zero, zero_div, sub_zero,
      mul_one] at h1
    rw [power_sure hζ r one_pos, Real.logb_one, mul_zero, zero_sub, mul_one, neg_eq_zero] at h2
    have h3 := (div_eq_zero_iff.1 h1).resolve_right hζ.ne'
    exact ⟨by linarith, (div_eq_zero_iff.1 h2).resolve_right log_two_pos.ne'⟩
  · rintro ⟨rfl, rfl⟩ S hS h
    obtain ⟨i⟩ := S.menu.ne
    have hr : ∀ y, S.menu.reach y = S.menu.law i y := fun y =>
      le_antisymm (Menu.reach_le fun j => by rw [h j i]) (S.menu.le_reach y i)
    have e : value 1 0 S = 1 := by
      unfold value
      simp only [hr, sub_self, Real.rpow_zero, zero_mul, neg_zero, Real.exp_zero, one_mul,
        Real.rpow_one]
      exact (hS.menu i).2
    rw [power, e, Real.logb_one, mul_zero]

/-! ### A lot that is seen, in bits -/

/-- **After a lot that is seen, power is the mean of the powers, in bits**: the reading of
`AxiomSeenLot` in which the scale is that of the metric itself.

* `X`: the metric

The axiom quantifies over the results `C` of the lot, their chances `γ` and the situation `S` after
each result. The result is a proposition. -/
def AxiomSeenLotBits (X : Situation → ℝ) : Prop := ∀ (C : Type) [Fintype C] (γ : C → ℝ)
  (S : C → Situation), (∀ c, 0 < γ c) → ∑ c, γ c = 1 → (∀ c, (S c).Ok) →
    X (lot γ S) = ∑ c, γ c * X (S c)

/-- **after a lot that is seen Klyubin's empowerment is the mean, in bits.**

The result is the axiom for this metric. -/
theorem klyubin_seenLotBits : AxiomSeenLotBits klyubin :=
  fun _ _ _ _ h0 h1 hS => klyubin_lot h0 h1 hS

/-- the choice between two sure outcomes of volume 1 that come at once has the count 2.

* `ζ`, `r`: the exponent and the rate

The result is the pair of the laws of this situation and the equation. -/
theorem value_two_sure (ζ r : ℝ) : ((sure 1 0).choice (sure 1 0)).Ok ∧
    value ζ r ((sure 1 0).choice (sure 1 0)) = 2 := by
  have o : (sure 1 0).Ok := ok_sure one_pos le_rfl
  refine ⟨o.choice o, ?_⟩
  rw [value_choice ζ r o o, value_sure]
  norm_num

/-- **after a lot that is seen the note's metric is not always the mean in bits**, for any `ζ > 0`:
a fair lot between one sure outcome and the choice between two gives `(1/ζ) log₂ (3/2)`, and the
mean is `1/(2ζ)`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the negation of the axiom. -/
theorem not_seenLotBits_power {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : ¬ AxiomSeenLotBits (power ζ r) := by
  intro H
  obtain ⟨o2, e2⟩ := value_two_sure ζ r
  have o1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  have hS : ∀ b : Bool, (cond b (sure 1 0) ((sure 1 0).choice (sure 1 0))).Ok := fun b => by
    cases b
    exacts [o2, o1]
  have h0 : ∀ _ : Bool, (0 : ℝ) < 1 / 2 := fun _ => one_half_pos
  have h := H Bool (fun _ => 1 / 2) (fun b => cond b (sure 1 0) ((sure 1 0).choice (sure 1 0))) h0
    (by norm_num) hS
  have e1 : value ζ r (sure 1 0) = 1 := by
    rw [value_sure]
    norm_num
  rw [power, value_lot ζ r h0 hS, Fintype.sum_bool, Fintype.sum_bool, Bool.cond_true,
    Bool.cond_false,
    power, power, e1, e2, Real.logb_one, Real.logb_self_eq_one one_lt_two,
    show (1 / 2 : ℝ) * 1 + 1 / 2 * 2 = 3 / 2 by norm_num] at h
  refine logb_three_halves_ne (mul_left_cancel₀ (one_div_pos.2 hζ).ne' (h.trans ?_))
  ring

/-! ### The number of plans as a bound -/

/-- **Power is at most `log₂` of the number of plans.**

* `X`: the metric

The axiom quantifies over the situation `S`. The result is a proposition. -/
def AxiomPlanBound (X : Situation → ℝ) : Prop :=
  ∀ S : Situation, S.Ok → X S ≤ Real.logb 2 (Fintype.card S.menu.Opt)

/-- **Power is at most `log₂` of the number of plans, if every volume is at least 1.**

* `X`: the metric

The axiom quantifies over the situation `S`. The result is a proposition. -/
def AxiomPlanBoundLarge (X : Situation → ℝ) : Prop := ∀ S : Situation, S.Ok →
  (∀ y, 1 ≤ S.vol y) → X S ≤ Real.logb 2 (Fintype.card S.menu.Opt)

/-- **Klyubin's empowerment is at most `log₂` of the number of plans**: the outcome is a noisy sign
of the plan.

The result is the axiom for this metric. -/
theorem klyubin_planBound : AxiomPlanBound klyubin := by
  classical
  intro S hS
  have hκ : IsChannel S.menu.law := ⟨fun i => (hS.menu i).1, fun i => (hS.menu i).2⟩
  have hP := (pickOne_ok S.menu.Opt).1
  have h1 : S.menu.Sub ((pickOne S.menu.Opt).garble S.menu.law) := fun i => ⟨i, funext fun y => by
    show ∑ j, (if j = i then (1 : ℝ) else 0) * S.menu.law j y = S.menu.law i y
    simp⟩
  exact (klyubin_within_le hS.menu (hP.garble hκ.1 hκ.2) h1.within).trans
    ((klyubin_garble_le hP hκ).trans (klyubin_pickOne _).le)

/-- the count of the note's metric is at most the number of plans, for `ζ ≥ 1` and `r ≥ 0`, if no
volume makes an outcome count for more than its chance.

* `hζ`, `hr`, `hS`, `hv`: `1 ≤ ζ`; `0 ≤ r`; `S.Ok`; `∀ (y : S.Out), S.vol y ^ (1 - ζ) ≤ 1`
* `ζ`: the exponent, with `hζ`: at least 1
* `r`: the rate, with `hr`: not negative
* `S`: the situation, with `hS`: its laws, `hv`: the factors of the volumes are at most 1

The result is the inequality. -/
theorem value_le_card {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {S : Situation} (hS : S.Ok)
    (hv : ∀ y, S.vol y ^ (1 - ζ) ≤ 1) : value ζ r S ≤ Fintype.card S.menu.Opt := by
  calc value ζ r S ≤ ∑ y, ∑ i, S.menu.law i y := Finset.sum_le_sum fun y _ => by
        have h0 := chance_nonneg r hS y
        have h1 : Real.exp (-(r * S.delay y)) ≤ 1 :=
          Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hr (hS.delay y)))
        have h2 := mul_le_of_le_one_left (Menu.reach_nonneg hS.menu y) h1
        have h3 := Real.rpow_le_rpow_of_exponent_ge' h0
          (h2.trans (Menu.reach_le_one hS.menu y)) zero_le_one hζ
        rw [Real.rpow_one] at h3
        obtain ⟨i, hi⟩ := S.menu.exists_reach y
        calc _ ≤ 1 * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ :=
              mul_le_mul_of_nonneg_right (hv y) (Real.rpow_nonneg h0 _)
          _ ≤ S.menu.law i y := by
              rw [one_mul, ← hi]
              exact h3.trans h2
          _ ≤ _ := Finset.single_le_sum (f := fun i => S.menu.law i y)
              (fun j _ => (hS.menu j).1 y) (Finset.mem_univ i)
    _ = Fintype.card S.menu.Opt := by
        rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => (hS.menu i).2]
        simp

/-- a count that is at most the number of plans keeps power within `log₂` of this number.

* `hζ`, `hS`, `h`: `1 ≤ ζ`; `S.Ok`; `GoalFree.value ζ r S ≤ ↑(Fintype.card S.menu.Opt)`
* `ζ`: the exponent, with `hζ`: at least 1
* `r`: the rate
* `S`: the situation, with `hS`: its laws, `h`: the bound of the count

The result is the inequality. -/
theorem power_le_card {ζ r : ℝ} (hζ : 1 ≤ ζ) {S : Situation} (hS : S.Ok)
    (h : value ζ r S ≤ Fintype.card S.menu.Opt) :
    power ζ r S ≤ Real.logb 2 (Fintype.card S.menu.Opt) := by
  have h0 := zero_lt_one.trans_le hζ
  have n1 : (1 : ℝ) ≤ Fintype.card S.menu.Opt := Nat.one_le_cast.2 Fintype.card_pos
  have h1 := (Real.logb_le_logb one_lt_two (value_pos ζ r hS) (zero_lt_one.trans_le n1)).2 h
  calc power ζ r S ≤ 1 / ζ * Real.logb 2 (Fintype.card S.menu.Opt) :=
        mul_le_mul_of_nonneg_left h1 (one_div_pos.2 h0).le
    _ ≤ _ := mul_le_of_le_one_left (Real.logb_nonneg one_lt_two n1) ((div_le_one h0).2 hζ)

/-- **the note's metric is at most `log₂` of the number of plans exactly for `ζ = 1` and `r ≥ 0`.**
With one plan the bound is 0. For `ζ ≠ 1` one sure outcome of small or of large volume exceeds it,
for `r < 0` one of volume 1 that comes later.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the equivalence. -/
theorem planBound_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomPlanBound (power ζ r) ↔ ζ = 1 ∧ 0 ≤ r := by
  constructor
  · intro H
    have key : ∀ a δ : ℝ, 0 < a → 0 ≤ δ →
        (1 - ζ) / ζ * Real.logb 2 a - r * δ / Real.log 2 ≤ 0 := fun a δ ha hδ => by
      rw [← power_sure hζ r ha]
      refine (H (sure a δ) (ok_sure ha hδ)).trans (le_of_eq ?_)
      show Real.logb 2 (Fintype.card Unit) = 0
      simp
    have h1 := key 2 0 two_pos le_rfl
    have h2 := key (2⁻¹) 0 (inv_pos.2 two_pos) le_rfl
    have h3 := key 1 1 one_pos zero_le_one
    rw [Real.logb_self_eq_one one_lt_two, mul_zero, zero_div, sub_zero, mul_one] at h1
    rw [Real.logb_inv, Real.logb_self_eq_one one_lt_two, mul_zero, zero_div, sub_zero] at h2
    rw [Real.logb_one, mul_zero, zero_sub, mul_one, neg_nonpos] at h3
    have h4 : (1 - ζ) / ζ = 0 := by linarith
    have h5 := (div_eq_zero_iff.1 h4).resolve_right hζ.ne'
    refine ⟨by linarith, ?_⟩
    by_contra hn
    exact absurd h3 (div_neg_of_neg_of_pos (not_le.1 hn) log_two_pos).not_ge
  · rintro ⟨rfl, hr⟩ S hS
    refine power_le_card le_rfl hS (value_le_card le_rfl hr hS fun y => ?_)
    rw [sub_self, Real.rpow_zero]

/-- **with volumes of at least 1 this bound holds exactly for `ζ ≥ 1` and `r ≥ 0`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the equivalence. -/
theorem planBoundLarge_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomPlanBoundLarge (power ζ r) ↔ 1 ≤ ζ ∧ 0 ≤ r := by
  constructor
  · intro H
    have key : ∀ a δ : ℝ, 1 ≤ a → 0 ≤ δ →
        (1 - ζ) / ζ * Real.logb 2 a - r * δ / Real.log 2 ≤ 0 := fun a δ ha hδ => by
      have ha0 := zero_lt_one.trans_le ha
      rw [← power_sure hζ r ha0]
      refine (H (sure a δ) (ok_sure ha0 hδ) fun _ => ha).trans (le_of_eq ?_)
      show Real.logb 2 (Fintype.card Unit) = 0
      simp
    have h1 := key 2 0 one_le_two le_rfl
    have h3 := key 1 1 le_rfl zero_le_one
    rw [Real.logb_self_eq_one one_lt_two, mul_zero, zero_div, sub_zero, mul_one] at h1
    rw [Real.logb_one, mul_zero, zero_sub, mul_one, neg_nonpos] at h3
    constructor <;> by_contra hn
    · exact absurd h1 (div_pos (by linarith [not_le.1 hn]) hζ).not_ge
    · exact absurd h3 (div_neg_of_neg_of_pos (not_le.1 hn) log_two_pos).not_ge
  · rintro ⟨h, hr⟩ S hS hv
    exact power_le_card h hS (value_le_card h hr hS fun y =>
      Real.rpow_le_one_of_one_le_of_nonpos (hv y) (by linarith))

/-- Klyubin's empowerment meets the bound with volumes of at least 1 too.

The result is the axiom for this metric. -/
theorem klyubin_planBoundLarge : AxiomPlanBoundLarge klyubin :=
  fun S hS _ => klyubin_planBound S hS

/-! ### With chance one half nothing comes of the plan -/

/-- **If with chance one half nothing comes of the plan, power is halved.** "Nothing" is a further
outcome, of given volume and delay. The situation is written as the fair lot between the old one and
one sure outcome, `S.coin (sure a δ)`: since nothing is to be planned after "nothing", it does not
matter whether the human sees the result of the lot before the plan is made.

* `X`: the metric

The axiom quantifies over the situation `S`, and the volume `a` and the delay `δ` of "nothing". The
result is a proposition. -/
def AxiomLosesHalf (X : Situation → ℝ) : Prop := ∀ (S : Situation) (a δ : ℝ), S.Ok → 0 < a →
  0 ≤ δ → X (S.coin (sure a δ)) = X S / 2

/-- **if with chance one half nothing comes of the plan, Klyubin's empowerment is halved.**

The result is the axiom for this metric. -/
theorem klyubin_losesHalf : AxiomLosesHalf klyubin := fun S a δ hS ha hδ => by
  rw [klyubin_coin hS (ok_sure ha hδ), klyubin_sure, add_zero]

/-- **what the same loss does to the note's metric**: the part of the count that comes from the old
outcomes falls by the factor `2^(−ζ)`, and "nothing" adds a part that does not depend on the
situation.

* `hS`, `ha`, `hδ`: `S.Ok`; `0 < a`; `0 ≤ δ`
* `ζ`, `r`: the exponent and the rate, any reals
* `S`: the situation, with `hS`: its laws
* `a`, `δ`: the volume and the delay of "nothing", with `ha`: positive, `hδ`: not negative

The result is the equation. -/
theorem value_losesHalf (ζ r : ℝ) {S : Situation} (hS : S.Ok) {a δ : ℝ} (ha : 0 < a)
    (hδ : 0 ≤ δ) : value ζ r (S.coin (sure a δ))
      = 2 ^ (-ζ) * value ζ r S + 2 ^ (-ζ) * (a ^ (1 - ζ) * Real.exp (-(r * δ)) ^ ζ) := by
  rw [value_coin ζ r hS (ok_sure ha hδ), value_sure, mul_add]

/-- **the note's metric is not always halved by this loss**, for any `ζ > 0`. For one sure outcome
the axiom asks for `ζ = 1`; for the choice between two it then asks for `log₂ (3/2) = 1/2`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate, any real

The result is the negation of the axiom. -/
theorem not_losesHalf_power {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : ¬ AxiomLosesHalf (power ζ r) := by
  intro H
  obtain ⟨o2, e2⟩ := value_two_sure ζ r
  have o1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  have e1 : value ζ r (sure 1 0) = 1 := by
    rw [value_sure]
    norm_num
  have lg : ∀ x : ℝ, 0 < x → Real.logb 2 (2 ^ (-ζ) * x) = -ζ + Real.logb 2 x := fun x hx => by
    rw [Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hx.ne',
      Real.logb_rpow two_pos (by norm_num)]
  have h1 := H (sure 1 0) 1 0 o1 one_pos le_rfl
  have h2 := H ((sure 1 0).choice (sure 1 0)) 1 0 o2 one_pos le_rfl
  have l2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  rw [power, power, value_coin ζ r o1 o1, e1, one_add_one_eq_two, lg 2 two_pos, l2, Real.logb_one,
    mul_zero, zero_div] at h1
  have z : ζ = 1 := by
    have := (mul_eq_zero.1 h1).resolve_left (one_div_pos.2 hζ).ne'
    linarith
  subst z
  rw [power, power, value_coin 1 r o2 o1, e1, e2, show (2 : ℝ) + 1 = 3 by norm_num,
    lg 3 (by norm_num), l2] at h2
  refine logb_three_halves_ne ?_
  rw [Real.logb_div (by norm_num) two_ne_zero, l2]
  linarith

/-! ### Volume and delay of one sure outcome -/

/-- **Klyubin's empowerment reads neither the volume nor the delay of a sure outcome.** So of two
sure outcomes neither the one of smaller volume nor the one that comes sooner gives more of it.

The result is the pair of the negations of `AxiomSmallTarget` and `AxiomSooner`. -/
theorem not_smallTarget_sooner_klyubin : ¬ AxiomSmallTarget klyubin ∧ ¬ AxiomSooner klyubin := by
  refine ⟨fun H => ?_, fun H => ?_⟩
  · have h := H 1 2 0 one_pos one_lt_two le_rfl
    rw [klyubin_sure, klyubin_sure] at h
    exact lt_irrefl _ h
  · have h := H 1 0 1 one_pos le_rfl one_pos
    rw [klyubin_sure, klyubin_sure] at h
    exact lt_irrefl _ h

end GoalFree

end SafeAgents
