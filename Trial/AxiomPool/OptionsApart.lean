import Trial.AxiomPool.OptionsNamed
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The pool of axioms: options that are drawn apart (trial, for review)

`AxiomFurther` (`Options.lean`) moves one of two options away from the other. If the goals read the
own act too, this can lower power, as the option that moves can become less reliable. Here both
options move, by the same share and around the same middle.

* `AxiomDrawnApart`: **two options that are drawn apart around the same middle give more power.**

| Axiom | goals on the landing | goals on act and landing |
|---|---|---|
| `AxiomDrawnApart` | holds for every `ζ > 0` | exactly for `ζ > 1` |

The second verdict is for two landings or more.

It excludes a human who chooses blindly (`blind_not_drawnApart`), and the number of different
options.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Menu.drawn` and the axiom.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type} [Fintype Ω]

omit [Fintype Ω] in
/-- **two options, drawn towards their middle.**

* `Ω`: the outcomes (implicit)
* `p`, `q`: the laws of the two options
* `c`: how far they are apart, as a share of the distance of `p` and `q`: at 1 they are `p` and `q`,
  at 0 both are the middle

The result is a menu with two options. -/
noncomputable def Menu.drawn (p q : Ω → ℝ) (c : ℝ) : Menu Ω :=
  (Menu.single fun ω => (1 + c) / 2 * p ω + (1 - c) / 2 * q ω).add
    fun ω => (1 - c) / 2 * p ω + (1 + c) / 2 * q ω

/-- **Two options that are drawn apart around the same middle give more power.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the laws `p` and `q` of two options, which differ, and the share `c`, less
than 1, to which they are drawn together. The result is a proposition. -/
def AxiomDrawnApart (X : Menu Ω → ℝ) : Prop := ∀ (p q : Ω → ℝ) (c : ℝ), (Menu.single p).Ok →
  (Menu.single q).Ok → p ≠ q → 0 ≤ c → c < 1 → X (Menu.drawn p q c) < X ((Menu.single p).add q)

/-- the two options are probability laws. The arguments: the two laws (implicit) with `hp`, `hq`,
and the share `c` (implicit) with `h0`, `h1`: between 0 and 1.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `p`, `q`: a number for each outcome (implicit)
* `c`: a number (implicit)
* `hp`, `hq`, `h0`, `h1`: `(Pool.Menu.single p).Ok`; `(Pool.Menu.single q).Ok`; `0 ≤ c`; `c ≤ 1` -/
theorem ok_drawn {p q : Ω → ℝ} (hp : (Menu.single p).Ok) (hq : (Menu.single q).Ok) {c : ℝ}
    (h0 : 0 ≤ c) (h1 : c ≤ 1) : (Menu.drawn p q c).Ok := by
  have mix : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      (Menu.single fun ω => a * p ω + b * q ω).Ok := fun a b ha hb hab _ =>
    ⟨fun ω => add_nonneg (mul_nonneg ha ((hp ()).1 ω)) (mul_nonneg hb ((hq ()).1 ω)), by
      show ∑ ω, (a * p ω + b * q ω) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        show ∑ ω, p ω = 1 from (hp ()).2, show ∑ ω, q ω = 1 from (hq ()).2, mul_one, mul_one, hab]⟩
  exact ok_add (mix _ _ (by linarith) (by linarith) (by ring)) (mix _ _ (by linarith) (by linarith)
    (by ring))

/-- **Goals on the landing: the axiom holds.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hw`, `ht`: `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y`
* `ζ`, `hζ`: the exponent (implicit), positive
* `w`, `t`: the volumes and the discount factors (implicit), with `hw`, `ht`: positive

The result is `AxiomDrawnApart` for the metric of the published note. -/
theorem note_drawnApart {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y) : AxiomDrawnApart (noteMenu ζ w t) := fun p q c hp hq hpq h0 h1 => by
  have hM := ok_drawn hp hq h0 h1.le
  have hL := ok_add hp hq
  have ht0 := fun y => (ht y).le
  have p0 : ∀ y, 0 ≤ p y := (hp ()).1
  have q0 : ∀ y, 0 ≤ q y := (hq ()).1
  -- the greatest chance of each outcome
  have r1 : ∀ y, (Menu.drawn p q c).reach y =
      max ((1 + c) / 2 * p y + (1 - c) / 2 * q y) ((1 - c) / 2 * p y + (1 + c) / 2 * q y) :=
    fun y => by rw [Menu.drawn, reach_add, reach_single]
  have r2 : ∀ y, ((Menu.single p).add q).reach y = max (p y) (q y) := fun y => by
    rw [reach_add, reach_single]
  have le : ∀ y, (Menu.drawn p q c).reach y ≤ ((Menu.single p).add q).reach y := fun y => by
    rw [r1, r2]
    have a := le_max_left (p y) (q y)
    have b := le_max_right (p y) (q y)
    exact max_le (by nlinarith) (by nlinarith)
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hpq
  have lt : (Menu.drawn p q c).reach z < ((Menu.single p).add q).reach z := by
    rw [r1, r2]
    rcases lt_or_gt_of_ne hz with h | h
    · rw [max_eq_right h.le]
      exact max_lt (by nlinarith) (by nlinarith)
    · rw [max_eq_left h.le]
      exact max_lt (by nlinarith) (by nlinarith)
  rw [noteMenu, noteMenu, goalPower, goalPower]
  refine mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two (one_pos.trans_le
    (one_le_goalCount_step ζ hw ht0 hM)) ?_) (one_div_pos.2 hζ)
  rw [goalCount_step ζ w ht0 hM, goalCount_step ζ w ht0 hL]
  refine add_lt_add_right (Finset.sum_lt_sum (fun y _ => ?_) ⟨z, Finset.mem_univ z, ?_⟩) 1
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (ht0 y)
      (Menu.reach_nonneg hM y)) (mul_le_mul_of_nonneg_left (le y) (ht0 y)) hζ.le)
      (Real.rpow_nonneg (hw y).le _)
  · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (mul_nonneg (ht0 z)
      (Menu.reach_nonneg hM z)) (mul_lt_mul_of_pos_left lt (ht z)) hζ)
      (Real.rpow_pos_of_pos (hw z) _)

/-- **Goals on act and landing: the axiom holds exactly for `ζ > 1`.**

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hw`, `ht`: `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y`
* `Ω`: the landings (implicit), two or more
* `ζ`, `hζ`: the exponent (implicit), positive
* `w`, `t`: the volumes and the discount factors (implicit), with `hw`, `ht`: positive

The result is an equivalence. -/
theorem acts_drawnApart_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y) : AxiomDrawnApart (noteActs ζ w t) ↔ 1 < ζ := by
  have ht0 := fun y => (ht y).le
  have v0 : ∀ y, 0 < w y ^ (1 - ζ) * t y ^ ζ := fun y =>
    mul_pos (Real.rpow_pos_of_pos (hw y) _) (Real.rpow_pos_of_pos (ht y) _)
  have share : ∀ f : Ω → ℝ, (∀ y, 0 ≤ f y) →
      actShare ζ w t f = ∑ y, w y ^ (1 - ζ) * t y ^ ζ * f y ^ ζ := fun f hf =>
    Finset.sum_congr rfl fun y _ => by rw [Real.mul_rpow (ht0 y) (hf y), mul_assoc]
  -- the comparison in numbers
  have key : ∀ {p q : Ω → ℝ} {c : ℝ}, (Menu.single p).Ok → (Menu.single q).Ok → 0 ≤ c → c ≤ 1 →
      (noteActs ζ w t (Menu.drawn p q c) < noteActs ζ w t ((Menu.single p).add q) ↔
        ∑ y, w y ^ (1 - ζ) * t y ^ ζ * (((1 + c) / 2 * p y + (1 - c) / 2 * q y) ^ ζ +
          ((1 - c) / 2 * p y + (1 + c) / 2 * q y) ^ ζ) <
        ∑ y, w y ^ (1 - ζ) * t y ^ ζ * (p y ^ ζ + q y ^ ζ)) := fun {p q c} hp hq h0 h1 => by
    have p0 : ∀ y, 0 ≤ p y := (hp ()).1
    have q0 : ∀ y, 0 ≤ q y := (hq ()).1
    have two : ∀ f g : Ω → ℝ, (∀ y, 0 ≤ f y) → (∀ y, 0 ≤ g y) →
        ∑ i, actShare ζ w t (((Menu.single f).add g).law i) =
          ∑ y, w y ^ (1 - ζ) * t y ^ ζ * (f y ^ ζ + g y ^ ζ) := fun f g hf hg => by
      rw [show ∑ i, actShare ζ w t (((Menu.single f).add g).law i) =
        actShare ζ w t f + actShare ζ w t g by
          rw [sum_add_law, (sum_laws f (Menu.single f) (Menu.single f) 0 _).1, add_comm],
        share f hf, share g hg,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y _ => (mul_add _ _ _).symm
    rw [(acts_value hζ hw ht0 (ok_drawn hp hq h0 h1) (ok_add hp hq)).2.1, two p q p0 q0, Menu.drawn,
      two (fun y => (1 + c) / 2 * p y + (1 - c) / 2 * q y)
        (fun y => (1 - c) / 2 * p y + (1 + c) / 2 * q y)
        (fun y => add_nonneg (mul_nonneg (by linarith) (p0 y)) (mul_nonneg (by linarith) (q0 y)))
        fun y => add_nonneg (mul_nonneg (by linarith) (p0 y)) (mul_nonneg (by linarith) (q0 y))]
  constructor
  · -- two sure landings, drawn together to their middle
    intro H
    by_contra h1
    obtain ⟨y, z, hyz⟩ := exists_pair_ne Ω
    have k := (key (ok_sureOf y) (ok_sureOf z) le_rfl zero_le_one).1
      (H _ _ 0 (ok_sureOf y) (ok_sureOf z) (fun e => by
        have := congrFun e y
        simp [sureOf, hyz] at this) le_rfl one_pos)
    refine k.not_ge (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (v0 x).le)
    have hz := hζ.ne'
    have half : 1 ≤ (1 / 2 : ℝ) ^ ζ + (1 / 2 : ℝ) ^ ζ := by
      have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        (not_lt.1 h1)
      rw [Real.rpow_one] at this
      linarith
    by_cases e1 : x = y
    · subst e1
      simpa [sureOf, hyz, hyz.symm, Real.zero_rpow hz] using half
    · by_cases e2 : x = z
      · subst e2
        simpa [sureOf, hyz, hyz.symm, Real.zero_rpow hz] using half
      · simp [sureOf, e1, e2, Real.zero_rpow hz]
  · intro h1 p q c hp hq hpq h0 hc
    rw [key hp hq h0 hc.le]
    have p0 : ∀ y, 0 ≤ p y := (hp ()).1
    have q0 : ∀ y, 0 ≤ q y := (hq ()).1
    have cv := strictConvexOn_rpow h1
    have a1 : 0 < (1 + c) / 2 := by linarith
    have a2 : 0 < (1 - c) / 2 := by linarith
    have le : ∀ y, ((1 + c) / 2 * p y + (1 - c) / 2 * q y) ^ ζ +
        ((1 - c) / 2 * p y + (1 + c) / 2 * q y) ^ ζ ≤ p y ^ ζ + q y ^ ζ := fun y => by
      have b1 := cv.convexOn.2 (p0 y) (q0 y) a1.le a2.le (by ring)
      have b2 := cv.convexOn.2 (p0 y) (q0 y) a2.le a1.le (by ring)
      simp only [smul_eq_mul] at b1 b2
      linarith
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hpq
    refine Finset.sum_lt_sum (fun y _ => mul_le_mul_of_nonneg_left (le y) (v0 y).le)
      ⟨z, Finset.mem_univ z, mul_lt_mul_of_pos_left ?_ (v0 z)⟩
    have b1 := cv.2 (p0 z) (q0 z) hz a1 a2 (by ring)
    have b2 := cv.2 (p0 z) (q0 z) hz a2 a1 (by ring)
    simp only [smul_eq_mul] at b1 b2
    linarith

/-- **A human who chooses blindly has the same power however far two options are apart**, so the
axiom excludes this metric.

* `X`: the metric for a human who aims well

The result is a proposition: the axiom fails, for two outcomes. -/
theorem blind_not_drawnApart (X : Menu Bool → ℝ) : ¬ AxiomDrawnApart (blind X) := fun H => by
  have k := H (sureOf true) (sureOf false) 0 (ok_sureOf true) (ok_sureOf false) (fun e => by
    have := congrFun e true
    simp [sureOf] at this) le_rfl one_pos
  rw [Menu.drawn, blind_two, blind_two] at k
  refine k.ne (congrArg X (congrArg Menu.single (funext fun ω => ?_)))
  ring

/-- **The number of different options does not read how far apart they are**, so the axiom excludes
it. -/
theorem lawCount_not_drawnApart : ¬ AxiomDrawnApart (lawCount : Menu Bool → ℝ) := fun H => by
  have ne : sureOf true ≠ sureOf false := fun e => by
    have := congrFun e true
    simp [sureOf] at this
  have two : ∀ f g : Bool → ℝ, f ≠ g → (Set.range ((Menu.single f).add g).law).ncard = 2 :=
    fun f g h => by
      rw [show Set.range ((Menu.single f).add g).law = {g, f} from Set.ext fun l =>
        ⟨by
          rintro ⟨_ | _, rfl⟩
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ rfl, by
          rintro (rfl | rfl)
          · exact ⟨none, rfl⟩
          · exact ⟨some (), rfl⟩⟩, Set.ncard_pair h.symm]
  have k := H (sureOf true) (sureOf false) (1 / 2) (ok_sureOf true) (ok_sureOf false) ne
    (by norm_num) (by norm_num)
  rw [lawCount, lawCount, Menu.drawn, two _ _ ne, two _ _ fun e => by
    have := congrFun e true
    norm_num [sureOf] at this] at k
  exact lt_irrefl _ k

end Pool

end SafeAgents
