import Trial.AxiomPool.TradesLives
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Power now and later, and lives that begin later (trial, for review)

Two axioms on time in a world without chance.

* `AxiomSmoothing`: if a group of humans has more power in a later period than in an earlier one of
  the same length, the value rises if some power is moved from the later to the earlier period, as
  long as the later period keeps at least the power of the earlier one.
* `AxiomLaterLife r`: numbers of humans are the currency in which times are compared. A change in
  the lives of `ω` humans is worth as much as the same change, later by the time `t`, in the lives
  of `ω e^(r t)` humans, where `r` is the rate at which the metric discounts.

**Verdicts** (`note`: the metric of the published note, which is `humansTimeChance` with `θ = η`):

| | `note`, `humansTimeChance` | `timeHumansChance` | `timeChanceHumans` |
|---|---|---|---|
| `AxiomSmoothing` | holds | holds | holds |
| `AxiomLaterLife r` | iff `ξ = η` | iff `ξ = η` | iff `ξ = η` |

`AxiomSmoothing` is about one group alone. With others beside it, `humansTimeChance` also looks at
what these have in the two periods.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Course.Once`, `Course.at` and the two axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births MeasureTheory

namespace Pool

variable {S : Type}

/-! ### Moving power from a later to an earlier period -/

/-- **A course is exactly once in the situation `s`, from the time `t` on, for the time `d`.**

* `S`: the situations (implicit)
* `s`: the situation
* first number: the time `t` at which the stay in `s` begins
* second number: its length `d`
* the course

The result is a proposition: either the course begins with this stay and does not come back to `s`,
or it begins with another situation for a time `e`, and the rest meets `s` once, from `t − e` on. -/
inductive Course.Once (s : S) : ℝ → ℝ → Course S → Prop
  /-- the stay is at the beginning, and `s` does not occur in the rest `c`

  * `d`: a number
  * `c`: the course of the situations
  * `h`: `s ∉ c.sits` -/
  | here (d : ℝ) (c : Course S) (h : s ∉ c.sits) : Course.Once s 0 d (.move d s c)
  /-- first there is another situation `u` for the time `e`

  * `e`, `d`: a number
  * `t`: the delay
  * `u`: a situation
  * `c`: the course of the situations
  * `hu`, `h`: `u ≠ s`; `Pool.Course.Once s t d c` -/
  | there (e t d : ℝ) (u : S) (c : Course S) (hu : u ≠ s) (h : Course.Once s t d c) :
      Course.Once s (e + t) d (.move e u c)

/-- **Moving power from a later period with more to an earlier one with less raises the metric.**

* `L`: the metric

The result is a proposition: there is no chance, and one group of `ω` humans; the course is once in
`s₁`, from `t₁` on, and once in `s₂`, from the later time `t₂` on, both for the time `d`. If each
human gets `δ` bits more in `s₁` and `δ` bits less in `s₂`, and has at least as much in `s₂` as in
`s₁` also afterwards, the value rises. -/
def AxiomSmoothing (L : LongMetric) : Prop :=
  ∀ (S : Type) (c : Course S) (s₁ s₂ : S) (t₁ t₂ d δ ω : ℝ) (x x' : S → ℝ), c.Ok →
    c.Once s₁ t₁ d → c.Once s₂ t₂ d → t₁ + d ≤ t₂ → 0 < d → 0 < δ → 0 < ω →
    x' s₁ = x s₁ + δ → x' s₂ = x s₂ - δ → (∀ s, s ≠ s₁ → s ≠ s₂ → x' s = x s) →
    x s₁ + δ ≤ x s₂ - δ → L S (Meas.pure c) {(ω, x)} < L S (Meas.pure c) {(ω, x')}

/-- nothing is discounted at the time 0. The argument is the discount rate `r`; the result is
`e^(−r 0) = 1`.

* `r`: a number -/
theorem disc_begin (r : ℝ) : discExp r 0 = 1 := by
  rw [discExp, mul_zero, neg_zero, Real.exp_zero]

/-- the discount factor of two times after each other.

* `r`: the discount rate
* `t`, `d`: the two times

The result: `e^(−r (t + d)) = e^(−r t) e^(−r d)`. -/
theorem disc_two (r t d : ℝ) : discExp r (t + d) = discExp r t * discExp r d := by
  rw [discExp, discExp, discExp, ← Real.exp_add, mul_add, neg_add]

/-- the total along a course if only the value in a situation changes that is met once.

* `S`: the situations (implicit)
* `hz`: `∀ (u : S), u ≠ s → z u = y u`
* `s`, `t`, `d`, `c`: the situation, begin and length of the stay, the course (implicit)
* `h`: the course is once in `s`
* `r`, `κ`: the discount rate and the factor
* `y`, `z`: the values before and after (implicit), `hz`: they agree outside `s`

The result: the total changes by `κ e^(−r t)(1 − e^(−r d))` times the change in `s`. -/
theorem Course.Once.total_sub {s : S} {t d : ℝ} {c : Course S} (h : c.Once s t d) (r κ : ℝ)
    {y z : S → ℝ} (hz : ∀ u, u ≠ s → z u = y u) : c.total r κ z - c.total r κ y =
      κ * discExp r t * (1 - discExp r d) * (z s - y s) := by
  induction h with
  | here d c h =>
    rw [Course.total, Course.total, total_congr fun u hu => hz u fun e => h (e ▸ hu), disc_begin]
    ring
  | there e t d u c hu h ih =>
    rw [Course.total, Course.total, hz u hu, disc_two]
    linear_combination discExp r e * ih

/-- **Moving power from a later to an earlier period raises a human's own long-term power.**

* `S`: the situations (implicit)
* `s₁`, `s₂`: a situation (implicit)
* `t₁`, `t₂`, `d`, `δ`: a number (implicit)
* `x`, `x'`: a number for each situation (implicit)
* `hc`, `h1`, `h2`, `ht`: `c.Ok`; `Pool.Course.Once s₁ t₁ d c`; `Pool.Course.Once s₂ t₂ d c`; `t₁ +
  d ≤ t₂`
* `hd`, `hδ`, `e1`, `e2`: `0 < d`; `0 < δ`; `x' s₁ = x s₁ + δ`; `x' s₂ = x s₂ - δ`
* `e`, `hx`: `∀ (s : S), s ≠ s₁ → s ≠ s₂ → x' s = x s`; `x s₁ + δ ≤ x s₂ - δ`
* `p`: the numbers
* `c`: the course (implicit), `hc`: no time is negative
* the other arguments are those of `AxiomSmoothing`

The result is the strict inequality for the step over time. -/
theorem overTime_smoothing (p : Exps) {c : Course S} (hc : c.Ok) {s₁ s₂ : S} {t₁ t₂ d δ : ℝ}
    {x x' : S → ℝ} (h1 : c.Once s₁ t₁ d) (h2 : c.Once s₂ t₂ d) (ht : t₁ + d ≤ t₂) (hd : 0 < d)
    (hδ : 0 < δ) (e1 : x' s₁ = x s₁ + δ) (e2 : x' s₂ = x s₂ - δ)
    (e : ∀ s, s ≠ s₁ → s ≠ s₂ → x' s = x s) (hx : x s₁ + δ ≤ x s₂ - δ) :
    overTime p.η p.r p.κ x c < overTime p.η p.r p.κ x' c := by
  classical
  have hne : s₁ ≠ s₂ := fun h => by rw [h] at hx; linarith
  rw [← lowOf_lt_iff p.η_pos, lowOf_overTime p x hc, lowOf_overTime p x' hc]
  -- first the earlier period changes, then the later one
  have a1 := h1.total_sub p.r p.κ (y := fun s => lowOf p.η (x s))
    (z := fun s => lowOf p.η (if s = s₁ then x' s else x s)) fun u hu => by
      simp only [ite_eq_right hu]
  have a2 := h2.total_sub p.r p.κ (y := fun s => lowOf p.η (if s = s₁ then x' s else x s))
    (z := fun s => lowOf p.η (x' s)) fun u hu => by
      by_cases h : u = s₁
      · simp only [ite_eq_left h]
      · simp only [ite_eq_right h, e u h hu]
  simp only [ite_true, ite_eq_right hne.symm, e1, e2] at a1 a2
  have h3 := transfer_lt p.η_pos one_pos one_pos hδ hδ rfl hx
  simp only [one_mul] at h3
  have h4 : lowOf p.η (x s₁ + δ) < lowOf p.η (x s₁) :=
    (lowOf_lt_iff p.η_pos).2 (lt_add_of_pos_right _ hδ)
  have h5 : discExp p.r t₂ ≤ discExp p.r t₁ :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (by linarith) p.r_pos.le))
  have h6 : discExp p.r d < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos p.r_pos hd))
  have h7 := mul_pos p.κ_pos (sub_pos.2 h6)
  have h8 := mul_pos h7 (Real.exp_pos (-(p.r * t₂)))
  have h9 := mul_lt_mul_of_pos_left (by linarith : lowOf p.η (x s₂ - δ) - lowOf p.η (x s₂) <
    lowOf p.η (x s₁) - lowOf p.η (x s₁ + δ)) h8
  have h10 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h5 (sub_pos.2 h4).le) h7.le
  change _ * discExp p.r t₂ * _ < _ * discExp p.r t₂ * _ at h9
  linarith

/-- **All three orders have `AxiomSmoothing`**, for all numbers of the family.

* `p`: the numbers

The result is the axiom for the three orders. -/
theorem orders_smoothing (p : Exps) : AxiomSmoothing (humansTimeChance p) ∧
    AxiomSmoothing (timeHumansChance p) ∧ AxiomSmoothing (timeChanceHumans p) := by
  have h : ∀ (S : Type) (c : Course S) (s₁ s₂ : S) (t₁ t₂ d δ : ℝ) (x x' : S → ℝ), c.Ok →
      c.Once s₁ t₁ d → c.Once s₂ t₂ d → t₁ + d ≤ t₂ → 0 < d → 0 < δ →
      x' s₁ = x s₁ + δ → x' s₂ = x s₂ - δ → (∀ s, s ≠ s₁ → s ≠ s₂ → x' s = x s) →
      x s₁ + δ ≤ x s₂ - δ → ownPower p (Meas.pure c) x < ownPower p (Meas.pure c) x' :=
    fun S c s₁ s₂ t₁ t₂ d δ x x' hc h1 h2 ht hd hδ e1 e2 e hx => by
      rw [ownPower, ownPower, overChance_pure p.θ_pos.ne', overChance_pure p.θ_pos.ne']
      exact overTime_smoothing p hc h1 h2 ht hd hδ e1 e2 e hx
  refine ⟨fun S c s₁ s₂ t₁ t₂ d δ ω x x' hc h1 h2 ht hd hδ hω e1 e2 e hx => ?_,
    fun S c s₁ s₂ t₁ t₂ d δ ω x x' hc h1 h2 ht hd hδ hω e1 e2 e hx => ?_,
    fun S c s₁ s₂ t₁ t₂ d δ ω x x' hc h1 h2 ht hd hδ hω e1 e2 e hx => ?_⟩
  · rw [group_htc p (pure_ok hc) hω, group_htc p (pure_ok hc) hω, add_lt_add_iff_right]
    exact h S c s₁ s₂ t₁ t₂ d δ x x' hc h1 h2 ht hd hδ e1 e2 e hx
  · rw [group_thc p (pure_ok hc) hω, group_thc p (pure_ok hc) hω, add_lt_add_iff_right]
    exact h S c s₁ s₂ t₁ t₂ d δ x x' hc h1 h2 ht hd hδ e1 e2 e hx
  · rw [group_tch p _ hω, group_tch p _ hω, add_lt_add_iff_right]
    exact h S c s₁ s₂ t₁ t₂ d δ x x' hc h1 h2 ht hd hδ e1 e2 e hx

/-! ### Time along a course -/

/-- **The situation at the time `τ`** of a course.

* `S`: the situations (implicit)
* the course, and the time `τ`

The result: the situation in which the course is after the time `τ`. -/
noncomputable def Course.at : Course S → ℝ → S
  | .stay s, _ => s
  | .move d s c, τ => if τ < d then s else c.at (τ - d)

/-- the discounted value of `y` at each time of a course, and 0 before the beginning.

* `S`: the situations (implicit)
* `r`: the discount rate
* `y`: a value for each situation
* `c`: the course
* `τ`: the time

The result: `e^(−r τ) y(c at τ)` for `τ ≥ 0`, and 0 for `τ < 0`. -/
noncomputable def path (r : ℝ) (y : S → ℝ) (c : Course S) (τ : ℝ) : ℝ :=
  if 0 ≤ τ then discExp r τ * y (c.at τ) else 0

/-- **The discounted total along a course is an integral over time.**

* `S`: the situations (implicit)
* `hr`, `hc`: `0 < r`; `c.Ok`
* `r`: the discount rate (implicit), `hr`: positive
* `y`: a value for each situation
* `c`: the course (implicit), `hc`: no time is negative

The result: `e^(−r τ) y(c at τ)` is integrable over all times `τ ≥ 0`, and `κ r` times its integral
is `c.total r κ y`, for every `κ`. -/
theorem total_eq_integral {r : ℝ} (hr : 0 < r) (y : S → ℝ) {c : Course S} (hc : c.Ok) :
    Integrable (path r y c) ∧ ∀ κ, c.total r κ y = κ * (r * ∫ τ, path r y c τ) := by
  let e : ℝ → ℝ := fun τ => if 0 ≤ τ then discExp r τ else 0
  have e0 : e = (Set.Ici 0).indicator fun τ => Real.exp (-r * τ) := funext fun τ => by
    simp only [e, Set.indicator_apply, Set.mem_Ici, discExp, neg_mul]
  have he : Integrable e := by
    rw [e0, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_exp_mul_Ioi (neg_lt_zero.2 hr) 0
  have hi : r * ∫ τ, e τ = 1 := by
    rw [e0, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
      integral_exp_mul_Ioi (neg_lt_zero.2 hr) 0, mul_zero, Real.exp_zero]
    field_simp
  induction c with
  | stay s =>
    have h : path r y (.stay s) = fun τ => y s * e τ := funext fun τ => by
      by_cases h : 0 ≤ τ
      · simp only [path, e, ite_eq_left h, Course.at, mul_comm]
      · simp only [path, e, ite_eq_right h, mul_zero]
    rw [h]
    refine ⟨he.const_mul _, fun κ => ?_⟩
    rw [integral_const_mul, Course.total]
    linear_combination (-(κ * y s)) * hi
  | move d s c ih =>
    obtain ⟨ih1, ih2⟩ := ih hc.2
    have hd := hc.1
    have h : path r y (.move d s c) = fun τ => y s * (e τ - discExp r d * e (τ - d)) +
        discExp r d * path r y c (τ - d) := funext fun τ => by
      have hD : discExp r τ = discExp r d * discExp r (τ - d) := by
        rw [← disc_two, add_sub_cancel]
      rcases lt_or_ge τ 0 with h0 | h0
      · simp only [path, e, ite_eq_right h0.not_ge, ite_eq_right (by linarith : ¬ 0 ≤ τ - d)]
        ring
      · rcases lt_or_ge τ d with h1 | h1
        · simp only [path, e, ite_eq_left h0, Course.at, ite_eq_left h1,
            ite_eq_right (by linarith : ¬ 0 ≤ τ - d)]
          ring
        · simp only [path, e, ite_eq_left h0, Course.at, ite_eq_right h1.not_gt,
            ite_eq_left (sub_nonneg.2 h1), hD]
          ring
    have i1 := (he.comp_sub_right d).const_mul (discExp r d)
    have i2 := (ih1.comp_sub_right d).const_mul (discExp r d)
    rw [h]
    refine ⟨((he.sub i1).const_mul _).add i2, fun κ => ?_⟩
    rw [integral_add (f := fun τ => y s * (e τ - discExp r d * e (τ - d)))
      (g := fun τ => discExp r d * path r y c (τ - d)) ((he.sub i1).const_mul _) i2,
      integral_const_mul, integral_const_mul,
      integral_sub (f := e) (g := fun τ => discExp r d * e (τ - d)) he i1, integral_const_mul,
      integral_sub_right_eq_self e, integral_sub_right_eq_self (path r y c), Course.total, ih2 κ]
    linear_combination (-(κ * (1 - discExp r d) * y s)) * hi

/-- **A change that comes later by `t` changes the total by `e^(−r t)` times as much.**

* `S`: the situations (implicit)
* `hr`, `hc`, `ht`: `0 < r`; `c.Ok`; `0 ≤ t`
* `r`: the discount rate (implicit), `hr`: positive
* `c`: the course (implicit), `hc`: no time is negative
* `t`: the delay (implicit)
* `x`, `x'`, `y`, `y'`: values for each situation (implicit)
* `h`: `y` and `y'` are `x` and `x'`, later by `t`
* `h0`: before the time `t`, `y` and `y'` agree
* `κ`: the factor

The result: `total y' − total y = e^(−r t)(total x' − total x)`. -/
theorem later_total {r : ℝ} (hr : 0 < r) {c : Course S} (hc : c.Ok) {t : ℝ} {x x' y y' : S → ℝ}
    (h : ∀ τ, 0 ≤ τ → y (c.at (τ + t)) = x (c.at τ) ∧ y' (c.at (τ + t)) = x' (c.at τ))
    (h0 : ∀ τ, 0 ≤ τ → τ < t → y (c.at τ) = y' (c.at τ)) (ht : 0 ≤ t) (κ : ℝ) :
    c.total r κ y' - c.total r κ y = discExp r t * (c.total r κ x' - c.total r κ x) := by
  have hI := fun z : S → ℝ => total_eq_integral hr z hc
  have e : (fun τ => path r y' c τ - path r y c τ) =
      fun τ => discExp r t * (path r x' c (τ - t) - path r x c (τ - t)) := funext fun τ => by
    rcases lt_or_ge τ 0 with h1 | h1
    · simp only [path, ite_eq_right h1.not_ge, ite_eq_right (by linarith : ¬ 0 ≤ τ - t), sub_self,
        mul_zero]
    · rcases lt_or_ge τ t with h2 | h2
      · simp only [path, ite_eq_left h1, ite_eq_right (by linarith : ¬ 0 ≤ τ - t), h0 τ h1 h2,
          sub_self, mul_zero]
      · obtain ⟨h3, h4⟩ := h (τ - t) (sub_nonneg.2 h2)
        have hD : discExp r τ = discExp r t * discExp r (τ - t) := by
          rw [← disc_two, add_sub_cancel]
        rw [sub_add_cancel] at h3 h4
        simp only [path, ite_eq_left h1, ite_eq_left (sub_nonneg.2 h2), h3, h4, hD]
        ring
  have h1 := congrArg (∫ τ, · τ) e
  simp only at h1
  rw [integral_sub (hI y').1 (hI y).1, integral_const_mul,
    integral_sub_right_eq_self fun τ => path r x' c τ - path r x c τ,
    integral_sub (hI x').1 (hI x).1] at h1
  rw [(hI y').2, (hI y).2, (hI x').2, (hI x).2]
  linear_combination κ * r * h1

/-! ### Lives that begin later -/

/-- **A change in the lives of `ω` humans is worth as much as the same change, later by `t`, in the
lives of `ω e^(r t)` humans.**

* `r`: the rate at which later times are discounted
* `L`: the metric

The result is a proposition: there is no chance; the lives `y` and `y'` are the lives `x` and `x'`,
later by `t`, and agree before the time `t`. Then it makes no difference whether `ω` humans get
`x'` in the place of `x`, or `ω e^(r t)` humans get `y'` in the place of `y`, whatever the others
have. -/
def AxiomLaterLife (r : ℝ) (L : LongMetric) : Prop :=
  ∀ (S : Type) (c : Course S) (t ω : ℝ) (x x' y y' : S → ℝ) (m : Population (S → ℝ)), c.Ok →
    0 ≤ t → 0 < ω → PosNumbers m →
    (∀ τ, 0 ≤ τ → y (c.at (τ + t)) = x (c.at τ) ∧ y' (c.at (τ + t)) = x' (c.at τ)) →
    (∀ τ, 0 ≤ τ → τ < t → y (c.at τ) = y' (c.at τ)) →
      L S (Meas.pure c) ((ω, x) ::ₘ (ω * Real.exp (r * t), y') ::ₘ m) =
        L S (Meas.pure c) ((ω, x') ::ₘ (ω * Real.exp (r * t), y) ::ₘ m)

/-- **Through the lives, with `ξ = η`, `AxiomLaterLife` holds.** This covers all three orders.

* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives
* `e`: `ξ = η`

The result is the axiom for the rate `r` of the numbers. -/
theorem LivesSure.laterLife {p : Exps} {L : LongMetric} (h : LivesSure p L) (e : p.ξ = p.η) :
    AxiomLaterLife p.r L := fun S c t ω x x' y y' m hc ht hω hm h1 h0 => by
  have hE := mul_pos hω (Real.exp_pos (p.r * t))
  have hP := fun u v : S → ℝ => peopled_cons hω u (peopled_cons hE v hm).pos
  have h2 := later_total p.r_pos hc (x := fun s => lowOf p.η (x s))
    (x' := fun s => lowOf p.η (x' s)) (y := fun s => lowOf p.η (y s))
    (y' := fun s => lowOf p.η (y' s))
    (fun τ hτ => ⟨congrArg (lowOf p.η) (h1 τ hτ).1, congrArg (lowOf p.η) (h1 τ hτ).2⟩)
    (fun τ hτ hτ' => congrArg (lowOf p.η) (h0 τ hτ hτ')) ht p.κ
  have hD : Real.exp (p.r * t) * discExp p.r t = 1 := by
    rw [discExp, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [h S c _ hc (hP _ _), h S c _ hc (hP _ _), e]
  refine congrArg (levelL p.η) ?_
  simp only [Multiset.map_cons, aggLow_cons, lowOf_overTime p _ hc]
  linear_combination ω * Real.exp (p.r * t) * h2 + ω * (c.total p.r p.κ
    (fun s => lowOf p.η (x' s)) - c.total p.r p.κ fun s => lowOf p.η (x s)) * hD

/-- `AxiomLaterLife` in the world with a clock: one human now, and two in the later situation, count
the same.

* `hr`: `0 < r`
* `r`: the discount rate (implicit), `hr`: positive
* `L`: the metric (implicit)
* `h`: the axiom

The result: a gain of one bit in both situations for one human is worth as much as a gain of one bit
in the later situation for two humans. -/
theorem AxiomLaterLife.at_clock {r : ℝ} (hr : 0 < r) {L : LongMetric} (h : AxiomLaterLife r L) :
    L Bool (Meas.pure (clock r)) ((1, two 0 0) ::ₘ (2, two 1 1) ::ₘ 0) =
      L Bool (Meas.pure (clock r)) ((1, two 1 1) ::ₘ (2, two 1 0) ::ₘ 0) := by
  have h1 := h Bool (clock r) (Real.log 2 / r) 1 (two 0 0) (two 1 1) (two 1 0) (two 1 1) 0
    (clock_ok hr) (div_nonneg (Real.log_nonneg one_le_two) hr.le) one_pos posNumbers_zero
    (fun τ hτ => by
      have e : (clock r).at (τ + Real.log 2 / r) = true := ite_eq_right (by linarith)
      rw [e]
      exact ⟨by cases (clock r).at τ <;> rfl, by cases (clock r).at τ <;> rfl⟩)
    (fun τ _ hτ => by
      have e : (clock r).at τ = false := ite_eq_left hτ
      rw [e]
      rfl)
  rwa [mul_div_cancel₀ _ hr.ne', Real.exp_log two_pos, one_mul] at h1

/-- **Through the lives, `AxiomLaterLife` holds exactly for `ξ = η`.** This covers
`timeHumansChance` and `timeChanceHumans`.

* `p`, `L`: the numbers and the metric (implicit)
* `h`: without chance it goes through the lives

The result is the equivalence. -/
theorem LivesSure.laterLife_iff {p : Exps} {L : LongMetric} (h : LivesSure p L) :
    AxiomLaterLife p.r L ↔ p.ξ = p.η := by
  refine ⟨fun hA => ?_, h.laterLife⟩
  obtain ⟨k, hk, hL⟩ := h.clock
  have hP := fun x y : Bool → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x
    (peopled_cons (two_pos : (0 : ℝ) < 2) y posNumbers_zero).pos
  have h1 := congrArg (lowOf p.ξ) (AxiomLaterLife.at_clock p.r_pos hA)
  rw [hL _ (hP _ _), hL _ (hP _ _)] at h1
  replace h1 := mul_left_cancel₀ hk.ne' h1
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, two_false,
    two_true, lowOf_zero] at h1
  have hq := lowOf_pos p.η 1
  have hq1 := (lowOf_lt_iff p.η_pos).2 one_pos
  rw [lowOf_zero] at hq1
  refine (div_eq_one_iff_eq p.η_pos.ne').1 (eq_one_of_mean (a := 1 / 2) (b := lowOf p.η 1 / 2)
    (div_pos p.ξ_pos p.η_pos) one_half_pos (half_pos hq) (by linarith) ?_)
  rw [← add_div, ← add_div, ← add_div, add_comm (1 : ℝ) (lowOf p.η 1)]
  linarith

/-- **First over the humans, `AxiomLaterLife` holds exactly for `ξ = η`**, whatever `θ` is.

* `p`: the numbers

The result is the equivalence. -/
theorem htc_laterLife_iff (p : Exps) :
    AxiomLaterLife p.r (humansTimeChance p) ↔ p.ξ = p.η := by
  refine ⟨fun hA => ?_, fun h => (htc_livesSure h).laterLife h⟩
  obtain ⟨k, hk, hL⟩ := htc_clock p
  have hP := fun x y : Bool → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x
    (peopled_cons (two_pos : (0 : ℝ) < 2) y posNumbers_zero).pos
  have h1 := congrArg (lowOf p.η) (AxiomLaterLife.at_clock p.r_pos hA)
  rw [hL _ (hP _ _), hL _ (hP _ _)] at h1
  replace h1 := mul_left_cancel₀ hk.ne' h1
  have h0 : ∀ s : Bool, aggLow p.ξ (profile (0 : Population (Bool → ℝ)) s) = 0 := fun s => rfl
  simp only [aggLow_pair, h0, two_false, two_true, lowOf_zero, one_mul, add_zero, mul_one] at h1
  have hq := lowOf_pos p.ξ 1
  have hq1 := (lowOf_lt_iff p.ξ_pos).2 one_pos
  rw [lowOf_zero] at hq1
  refine ((div_eq_one_iff_eq p.ξ_pos.ne').1 (eq_one_of_mean (a := 3 / 2 * lowOf p.ξ 1)
    (b := lowOf p.ξ 1 / 2 + 1) (div_pos p.η_pos p.ξ_pos) (by linarith) (by linarith)
    (by linarith) ?_)).symm
  convert h1 using 3 <;> ring

/-- **The metric of the published note**: `AxiomSmoothing` holds for all its numbers, and
`AxiomLaterLife` holds exactly for `ξ = η`.

* `p`: the numbers `ξ`, `η`, `κ`, `r`

The result is the two verdicts. -/
theorem noteLong_time (p : LongPar) : AxiomSmoothing (noteLong p) ∧
    (AxiomLaterLife p.r (noteLong p) ↔ p.ξ = p.η) :=
  ⟨(orders_smoothing (noteExps p)).1, htc_laterLife_iff (noteExps p)⟩

end Pool

end SafeAgents
