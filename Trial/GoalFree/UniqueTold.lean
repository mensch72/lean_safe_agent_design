import Trial.GoalFree.UniqueForm

/-!
# Power without goals: to be told more adds at most a fixed amount (trial, for review)

`told_of`: to be told in addition which of two cases occurred adds at most the power of a free
choice between two sure outcomes, each of volume 1/2. This need not be an axiom. It follows from two
axioms of `Situations.lean`: more plans do not lower power, and of two unrelated situations, one
after the other, the powers add up. For the plan of the second situation may depend on the outcome
of the first; so the choice between the two sure outcomes can report any case, also with a chance
(`told_within`).

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `twoHalves`,
`sayAfter`, devices of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

/-- **a free choice between two sure outcomes**, each of volume 1/2 and at once. -/
noncomputable def twoHalves : Situation where
  Out := Bool
  menu := pickOne Bool
  vol := fun _ => 1 / 2
  delay := fun _ => 0

/-- it is a situation with its laws. -/
theorem ok_twoHalves : twoHalves.Ok :=
  ⟨(pickOne_ok Bool).1, fun _ => half_pos one_pos, fun _ => le_rfl⟩

/-- **the chance with which a plan reports the case `b` after the outcome `y`**, if outcome and case
have a given law.

* `Ω`: the outcomes (implicit)
* `p`: the law of the outcome together with the case
* `y`: the outcome
* `b`: the case

The result is a real, the chance of `b` given `y`; if `y` has the chance 0, the case `true` is
reported. -/
noncomputable def sayAfter {Ω : Type} (p : Ω × Bool → ℝ) (y : Ω) (b : Bool) : ℝ :=
  if p (y, true) + p (y, false) = 0 then cond b 1 0 else p (y, b) / (p (y, true) + p (y, false))

/-- the chance is not negative.

* `hp`: `∀ (z : Ω × Bool), 0 ≤ p z`
* `Ω`: the outcomes (implicit)
* `p`: the law (implicit), with `hp`: no negative chances
* `y`, `b`: the outcome and the case

The result is the inequality. -/
theorem sayAfter_nonneg {Ω : Type} {p : Ω × Bool → ℝ} (hp : ∀ z, 0 ≤ p z) (y : Ω) (b : Bool) :
    0 ≤ sayAfter p y b := by
  unfold sayAfter
  split_ifs
  · cases b
    exacts [le_rfl, zero_le_one]
  · exact div_nonneg (hp _) (add_nonneg (hp _) (hp _))

/-- some case is reported.

* `Ω`: the outcomes (implicit)
* `p`: the law
* `y`: the outcome

The result is the equation: the chances of the two cases add up to 1. -/
theorem sayAfter_sum {Ω : Type} (p : Ω × Bool → ℝ) (y : Ω) : ∑ b, sayAfter p y b = 1 := by
  rw [Fintype.sum_bool]
  unfold sayAfter
  split_ifs with h
  · exact add_zero _
  · rw [← add_div, div_self h]

/-- the chance of the outcome times the chance of the report is the chance of both.

* `hp`: `∀ (z : Ω × Bool), 0 ≤ p z`
* `Ω`: the outcomes (implicit)
* `p`: the law (implicit), with `hp`: no negative chances
* `y`, `b`: the outcome and the case

The result is the equation. -/
theorem sayAfter_mul {Ω : Type} {p : Ω × Bool → ℝ} (hp : ∀ z, 0 ≤ p z) (y : Ω) (b : Bool) :
    (p (y, true) + p (y, false)) * sayAfter p y b = p (y, b) := by
  unfold sayAfter
  split_ifs with h
  · have h1 : p (y, true) = 0 := by linarith [hp (y, true), hp (y, false)]
    have h2 : p (y, false) = 0 := by linarith [hp (y, true), hp (y, false)]
    cases b
    · rw [h, zero_mul, h2]
    · rw [h, zero_mul, h1]
  · exact mul_div_cancel₀ _ h

/-- the sum over all tables of a product with one factor for each outcome.

* `[Fintype Ω]`, `[DecidableEq Ω]`: `Ω` is finite; equality in `Ω` can be decided
* `Ω`: the outcomes, finitely many (implicit)
* `f`: the factor for each outcome and each entry of the table

The result is the equation: it is the product of the sums. -/
theorem sum_tables {Ω : Type} [Fintype Ω] [DecidableEq Ω] (f : Ω → Bool → ℝ) :
    ∑ g : Ω → Bool, ∏ y, f y (g y) = ∏ y, ∑ b, f y b := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- the chance that a table drawn at random, independently for each outcome, has the entry `b` at
`y`.

* `[Fintype Ω]`, `[DecidableEq Ω]`: `Ω` is finite; equality in `Ω` can be decided
* `hf`: `∀ (y : Ω), ∑ b, f y b = 1`
* `Ω`: the outcomes, finitely many (implicit)
* `f`: the chance of each entry for each outcome (implicit), with `hf`: they add up to 1
* `y`, `b`: the outcome and the entry

The result is the equation. -/
theorem sum_tables_at {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Ω → Bool → ℝ}
    (hf : ∀ y, ∑ b, f y b = 1) (y : Ω) (b : Bool) :
    ∑ g : Ω → Bool, (∏ x, f x (g x)) * (pickOne Bool).law (g y) b = f y b := by
  have e : ∀ g : Ω → Bool, (∏ x, f x (g x)) * (pickOne Bool).law (g y) b
      = ∏ x, (f x (g x) * if x = y then (pickOne Bool).law (g x) b else 1) := fun g => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ y]
    simp
  rw [Finset.sum_congr rfl fun g _ => e g,
    sum_tables fun x c => f x c * if x = y then (pickOne Bool).law c b else 1,
    Finset.prod_eq_single y]
  · simp only [ite_true]
    rw [Fintype.sum_eq_single b fun c hc => by rw [pickOne_law_ne hc.symm, mul_zero],
      pickOne_law_self, mul_one]
  · intro x _ hx
    simp only [ite_eq_right hx, mul_one]
    exact hf x
  · simp

/-- **a menu that tells which of two cases occurred is a mixture of plans that first follow the menu
without the case and then choose between two sure outcomes.**

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `v`, `d`: volumes and delays (implicit); they do not matter here
* `M`: the menu on the outcomes together with the case (implicit), with `hM`: probability laws

The result is the property. -/
theorem told_within {Ω : Type} [Fintype Ω] {v d : Ω → ℝ} {M : Menu (Ω × Bool)} (hM : M.Ok) :
    M.Within ((⟨Ω, forget M, v, d⟩ : Situation).andThen twoHalves).menu := by
  classical
  intro i
  have s1 : ∀ y, ∑ b, sayAfter (M.law i) y b = 1 := sayAfter_sum _
  have split : ∀ F : M.Opt → (Ω → Bool) → ℝ,
      ∑ j : M.Opt × (Ω → Bool), (if j.1 = i then F j.1 j.2 else 0) = ∑ g, F i g := fun F => by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single i fun a ha => ?_]
    · simp only [ite_true]
    · exact Finset.sum_eq_zero fun g _ => ite_eq_right ha
  refine ⟨fun (j : M.Opt × (Ω → Bool)) =>
    if j.1 = i then ∏ y, sayAfter (M.law i) y (j.2 y) else 0, ?_, ?_, ?_⟩
  · intro (j : M.Opt × (Ω → Bool))
    show 0 ≤ ite _ _ _
    split_ifs
    · exact Finset.prod_nonneg fun y _ => sayAfter_nonneg (hM i).1 y _
    · exact le_rfl
  · refine (split fun _ g => ∏ y, sayAfter (M.law i) y (g y)).trans ?_
    rw [sum_tables, Finset.prod_congr rfl fun y _ => s1 y, Finset.prod_const_one]
  · rintro ⟨y, b⟩
    have e : ∀ j : M.Opt × (Ω → Bool),
        (if j.1 = i then ∏ x, sayAfter (M.law i) x (j.2 x) else 0)
          * ((forget M).law j.1 y * (pickOne Bool).law (j.2 y) b)
        = if j.1 = i then (forget M).law i y * ((∏ x, sayAfter (M.law i) x (j.2 x))
          * (pickOne Bool).law (j.2 y) b) else 0 := fun j => by
      split_ifs with h
      · rw [h]
        ring
      · rw [zero_mul]
    refine Eq.symm ((Finset.sum_congr rfl fun j _ => e j).trans ((split fun _ g =>
      (forget M).law i y * ((∏ x, sayAfter (M.law i) x (g x))
        * (pickOne Bool).law (g y) b)).trans ?_))
    rw [← Finset.mul_sum, sum_tables_at s1]
    refine Eq.trans ?_ (sayAfter_mul (hM i).1 y b)
    exact congrArg (· * sayAfter (M.law i) y b) (Fintype.sum_bool fun c => M.law i (y, c))

/-- **to be told in addition which of two cases occurred adds at most the power of the choice
between two sure outcomes of volume 1/2.**

* `hX`: `GoalFree.AxiomsShared X`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms (two of them are used, on more
  plans and on one situation after the other)

The result is the axiom `AxiomToldAtMost` with this bound. -/
theorem told_of (hX : AxiomsShared X) : AxiomToldAtMost (X twoHalves) X := by
  intro Ω _ v d M hv hd hM
  have hS : (⟨Ω, forget M, v, d⟩ : Situation).Ok := ⟨ok_forget hM, hv, hd⟩
  rw [← hX.oneAfterOther _ _ hS ok_twoHalves]
  have ev : (((⟨Ω, forget M, v, d⟩ : Situation).andThen twoHalves).vol)
      = fun z : Ω × Bool => v z.1 / 2 := funext fun z => mul_one_div (v z.1) 2
  have ed : (((⟨Ω, forget M, v, d⟩ : Situation).andThen twoHalves).delay)
      = fun z : Ω × Bool => d z.1 := funext fun z => add_zero (d z.1)
  refine (hX.morePlans (Ω × Bool) (fun z => v z.1 / 2) (fun z => d z.1) M
    ((⟨Ω, forget M, v, d⟩ : Situation).andThen twoHalves).menu (fun z => half_pos (hv z.1))
    (fun z => hd z.1) hM (hS.andThen ok_twoHalves).menu (told_within hM)).trans_eq ?_
  show X ⟨Ω × Bool, _, _, _⟩ = X ⟨Ω × Bool, _, _, _⟩
  rw [← ev, ← ed]
  rfl

end GoalFree

end SafeAgents
