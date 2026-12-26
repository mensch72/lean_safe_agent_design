import Trial.AxiomPool.ChannelsNumbers
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# The pool of axioms without goals: chance, seen and unseen (trial, for review)

| Axiom | the note's metric, for `ζ > 0` | another version |
|---|---|---|
| `AxiomAverage` | holds exactly for `ζ ≥ 1` | |
| `AxiomAverageBits` | fails | |
| `AxiomUncertainPower` (`Others.lean`) | holds exactly for `ζ ≥ 1` (`uncertain_iff`) | |
| `AxiomChanceSeen` | holds | fails for the number of reachable outcomes |
| `AxiomChanceSeenBits` | fails | |
| `AxiomProportion` | holds exactly for `ζ ≥ 1` | |

* `AxiomAverage`: **if the others draw, unseen by the person, between two behaviours, the person has
  at most the average of the powers under each.** The reading: the average on one fixed scale; for
  the note's metric it is the scale of the count. `AxiomAverageBits` asks for it on the scale of
  bits.
* `AxiomChanceSeen`: **if chance first draws one of several situations, and the person sees which,
  power is the average of the powers in them.** The reading: again on one fixed scale, and the
  results of the draw share the volume of an outcome in proportion to their chances, as the parts of
  a hand-over do in the note.
* `AxiomProportion`: **a change of the chances by at most `ε` changes power by at most a constant
  times `ε`.** The constant may depend on the outcomes, the volumes and the times, but not on the
  chances.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `chanceSeen`, the axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type} [Fintype Ω]

/-- the count of a menu of one option, for volumes 1 and no waiting.

* `[Fintype Ω]`: `Ω` is finite
* `h0`, `h1`: `∀ (y : Ω), 0 ≤ p y`; `∑ y, p y = 1`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent
* `p`: the law of the outcome, with `h0`, `h1`: it is a probability law

The result is the equation. -/
theorem count_single (ζ : ℝ) {p : Ω → ℝ} (h0 : ∀ y, 0 ≤ p y) (h1 : ∑ y, p y = 1) :
    goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) (Menu.single p) = 1 + ∑ y, p y ^ ζ := by
  rw [goalCount_step ζ _ (fun _ => zero_le_one) (Menu.ok_single h0 h1)]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  have : (Menu.single p).reach y = p y :=
    le_antisymm (Menu.reach_le fun _ => le_rfl) ((Menu.single p).le_reach y ())
  rw [this, Real.one_rpow, one_mul, one_mul]

/-! ### A draw that the person does not see -/

/-- **if the others draw, unseen by the person, between two behaviours, the person has at most the
average of the powers under each.** The reading: the average on one strictly increasing scale.

* `X`: the metric

The axiom asks for the scale `φ`, and quantifies over the options `B`, the outcomes `Ω`, the laws
`κ`, `κ'` of the outcome under the two behaviours, the probability `c` of the first, the volumes `w`
and the discount factors `t`. The result is a proposition. -/
def AxiomAverage (X : MenuMetric) : Prop := ∃ φ : ℝ → ℝ, StrictMono φ ∧ ∀ (B Ω : Type) [Fintype B]
  [Nonempty B] [Fintype Ω] (κ κ' : B → Ω → ℝ) (c : ℝ) (w t : Ω → ℝ), (acts κ).Ok → (acts κ').Ok →
    0 ≤ c → c ≤ 1 → (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) →
      φ (X Ω w t (acts fun b y => c * κ b y + (1 - c) * κ' b y))
        ≤ c * φ (X Ω w t (acts κ)) + (1 - c) * φ (X Ω w t (acts κ'))

/-- the reading on the scale of bits.

* `X`: the metric

The axiom quantifies over the options `B`, the outcomes `Ω`, the laws `κ`, `κ'` of the outcome under
the two behaviours, the probability `c` of the first, the volumes `w` and the discount factors `t`.
The result is a proposition. -/
def AxiomAverageBits (X : MenuMetric) : Prop := ∀ (B Ω : Type) [Fintype B] [Nonempty B] [Fintype Ω]
  (κ κ' : B → Ω → ℝ) (c : ℝ) (w t : Ω → ℝ), (acts κ).Ok → (acts κ').Ok → 0 ≤ c → c ≤ 1 →
    (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) →
      X Ω w t (acts fun b y => c * κ b y + (1 - c) * κ' b y)
        ≤ c * X Ω w t (acts κ) + (1 - c) * X Ω w t (acts κ')

/-- a mixture of laws is a law.

* `[Fintype Ω]`, `[Fintype B]`, `[Nonempty B]`: `Ω` is finite; `B` is finite; `B` is not empty
* `h`, `h'`, `h0`, `h1`: `(Pool.acts κ).Ok`; `(Pool.acts κ').Ok`; `0 ≤ c`; `c ≤ 1`
* `Ω`: the outcomes, finitely many (implicit)
* `B`: the options, finite and not empty (implicit)
* `κ`, `κ'`: the laws for each option, with `h`, `h'`: they are probability laws
* `c`: the weight of the first, with `h0`, `h1`: between 0 and 1

The result is the property. -/
theorem acts_mix {B : Type} [Fintype B] [Nonempty B] {κ κ' : B → Ω → ℝ} (h : (acts κ).Ok)
    (h' : (acts κ').Ok) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    (acts fun b y => c * κ b y + (1 - c) * κ' b y).Ok := fun b =>
  ⟨fun y => add_nonneg (mul_nonneg h0 ((h b).1 y)) (mul_nonneg (sub_nonneg.2 h1) ((h' b).1 y)), by
    have e1 : ∑ y, κ b y = 1 := (h b).2
    have e2 : ∑ y, κ' b y = 1 := (h' b).2
    show ∑ y, (c * κ b y + (1 - c) * κ' b y) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
    ring⟩

/-- **a draw that the person does not see, exactly for `ζ ≥ 1`**: on the scale of the count the
note's metric is at most the average.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem average_iff {ζ : ℝ} (hζ : 0 < ζ) : AxiomAverage (noteMetric ζ) ↔ 1 ≤ ζ := by
  constructor
  · rintro ⟨φ, hφ, H⟩
    have s1 : ∀ y : Bool, (0 : ℝ) ≤ if y then 1 else 0 := fun y => by cases y <;> simp
    have s2 : ∀ y : Bool, (0 : ℝ) ≤ if y then 0 else 1 := fun y => by cases y <;> simp
    have s1' : ∑ y : Bool, (if y then (1 : ℝ) else 0) = 1 := by simp
    have s2' : ∑ y : Bool, (if y then (0 : ℝ) else 1) = 1 := by simp
    have h := H Unit Bool (fun _ y => if y then 1 else 0) (fun _ y => if y then 0 else 1) (1 / 2)
      (fun _ => 1) (fun _ => 1) (fun _ => ⟨s1, s1'⟩) (fun _ => ⟨s2, s2'⟩) (by norm_num)
      (by norm_num) (fun _ => one_pos) fun _ => ⟨one_pos, le_rfl⟩
    have e1 : (acts fun (_ : Unit) (y : Bool) => 1 / 2 * (if y then (1 : ℝ) else 0)
        + (1 - 1 / 2) * (if y then 0 else 1)) = coinMenu := by
      unfold acts coinMenu Menu.single
      congr 1
      funext _ y
      cases y <;> norm_num
    have e2 : noteMenu ζ (fun _ => 1) (fun _ => 1) (acts fun (_ : Unit) (y : Bool) =>
        if y then (0 : ℝ) else 1) = noteMenu ζ (fun _ => 1) (fun _ => 1) sureTrue := by
      show 1 / ζ * Real.logb 2 _ = 1 / ζ * Real.logb 2 _
      rw [(count_luck hζ).1]
      refine congrArg (fun x => 1 / ζ * Real.logb 2 x) ((count_single ζ s2 (by simp)).trans ?_)
      simp [Real.zero_rpow hζ.ne']
      norm_num
    rw [e1] at h
    change φ (noteMenu ζ _ _ coinMenu) ≤ 1 / 2 * φ (noteMenu ζ _ _ sureTrue)
      + (1 - 1 / 2) * φ (noteMenu ζ _ _ _) at h
    rw [e2] at h
    exact (coin_sure_iff hζ).1.1 (hφ.le_iff_le.1 (h.trans (by linarith)))
  · intro h
    refine ⟨_, scale_strict hζ, fun B Ω _ _ _ κ κ' c w t hk hk' h0 h1 hw ht => ?_⟩
    have ht0 : ∀ y, 0 ≤ t y := fun y => (ht y).1.le
    have hm := acts_mix hk hk' h0 h1
    show (2 : ℝ) ^ (ζ * noteMenu ζ w t _) ≤ c * 2 ^ (ζ * noteMenu ζ w t _)
      + (1 - c) * 2 ^ (ζ * noteMenu ζ w t _)
    rw [scale_note hζ (fun y => (hw y).le) ht0 hm, scale_note hζ (fun y => (hw y).le) ht0 hk,
      scale_note hζ (fun y => (hw y).le) ht0 hk', goalCount_step ζ w ht0 hm,
      goalCount_step ζ w ht0 hk, goalCount_step ζ w ht0 hk']
    have key : ∀ y, w y ^ (1 - ζ) * (t y
        * (acts fun b y => c * κ b y + (1 - c) * κ' b y).reach y) ^ ζ
        ≤ c * (w y ^ (1 - ζ) * (t y * (acts κ).reach y) ^ ζ)
          + (1 - c) * (w y ^ (1 - ζ) * (t y * (acts κ').reach y) ^ ζ) := fun y => by
      have a0 := mul_nonneg (ht0 y) (Menu.reach_nonneg hk y)
      have b0 := mul_nonneg (ht0 y) (Menu.reach_nonneg hk' y)
      have r : (acts fun b y => c * κ b y + (1 - c) * κ' b y).reach y
          ≤ c * (acts κ).reach y + (1 - c) * (acts κ').reach y :=
        Menu.reach_le fun b => add_le_add (mul_le_mul_of_nonneg_left ((acts κ).le_reach y b) h0)
          (mul_le_mul_of_nonneg_left ((acts κ').le_reach y b) (sub_nonneg.2 h1))
      have j := (convexOn_rpow h).2 (Set.mem_Ici.2 a0) (Set.mem_Ici.2 b0) h0 (sub_nonneg.2 h1)
        (by ring)
      simp only [smul_eq_mul] at j
      have m := Real.rpow_le_rpow (mul_nonneg (ht0 y) (Menu.reach_nonneg hm y))
        ((mul_le_mul_of_nonneg_left r (ht0 y)).trans (le_of_eq (by ring) :
          _ ≤ c * (t y * (acts κ).reach y) + (1 - c) * (t y * (acts κ').reach y))) hζ.le
      calc _ ≤ w y ^ (1 - ζ) * (c * (t y * (acts κ).reach y) ^ ζ
            + (1 - c) * (t y * (acts κ').reach y) ^ ζ) :=
              mul_le_mul_of_nonneg_left (m.trans j) (Real.rpow_nonneg (hw y).le _)
        _ = _ := by ring
    refine (add_le_add le_rfl (Finset.sum_le_sum fun y _ => key y)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring

/-- **a draw that the person does not see never gives more than the greater of the two powers,
exactly for `ζ ≥ 1`** (the axiom `AxiomUncertainPower`, with the converse of `note_uncertain`).

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem uncertain_iff {ζ : ℝ} (hζ : 0 < ζ) : (∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ),
    (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → AxiomUncertainPower (noteMenu ζ w t)) ↔ 1 ≤ ζ := by
  constructor
  · intro H
    have hb : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (∀ j, 0 ≤ toss x j) ∧ ∑ j, toss x j = 1 := fun x => toss_law
    have e : ∀ x : ℝ, (Duel.fixed Unit Bool fun _ j => j).against (toss x)
        = Menu.single (toss x) := fun x => by
      have hl : ((Duel.fixed Unit Bool fun _ j => j).against (toss x)).law = fun _ => toss x := by
        funext i ω
        refine (Duel.against_fixed (fun (_ : Unit) (j : Bool) => j) (toss x) i ω).trans ?_
        rw [Finset.sum_eq_single ω (fun j _ hj => by simp [hj.symm]) (by simp)]
        simp
      unfold Duel.against Duel.fixed at hl ⊢
      unfold Menu.single
      congr 1
    have h := H Bool (fun _ => 1) (fun _ => 1) (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩)
      (Duel.fixed Unit Bool fun _ j => j) (toss 1) (toss 0) (1 / 2) (Duel.fixed_ok _)
      (hb 1 zero_le_one le_rfl) (hb 0 le_rfl zero_le_one) (by norm_num) (by norm_num)
    change noteMenu ζ _ _ ((Duel.fixed Unit Bool fun _ j => j).against
      fun j : Bool => 1 / 2 * toss 1 j + (1 - 1 / 2) * toss 0 j) ≤ _ at h
    have e1 : (fun j : Bool => 1 / 2 * toss 1 j + (1 - 1 / 2) * toss 0 j) = toss (1 / 2) := by
      funext j
      cases j <;> norm_num [toss]
    have c1 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → goalCount ζ (stepGoals (fun _ => 1) fun _ => 1)
        (Menu.single (toss x)) = 1 + (x ^ ζ + (1 - x) ^ ζ) := fun x h0 h1 => by
      rw [count_single ζ (hb x h0 h1).1 (hb x h0 h1).2, Fintype.sum_bool]
      simp [toss]
    have s : ∀ x : ℝ, x = 0 ∨ x = 1 → noteMenu ζ (fun _ => 1) (fun _ => 1) (Menu.single (toss x))
        = noteMenu ζ (fun _ => 1) (fun _ => 1) sureTrue := fun x hx => by
      show 1 / ζ * Real.logb 2 _ = 1 / ζ * Real.logb 2 _
      rw [(count_luck hζ).1]
      rcases hx with rfl | rfl
      · rw [c1 0 le_rfl zero_le_one, Real.zero_rpow hζ.ne', sub_zero, Real.one_rpow]
        norm_num
      · rw [c1 1 zero_le_one le_rfl, sub_self, Real.zero_rpow hζ.ne', Real.one_rpow]
        norm_num
    rw [e1, e, e, e, s 1 (Or.inr rfl), s 0 (Or.inl rfl), max_self] at h
    refine (coin_sure_iff hζ).1.1 ((le_of_eq ?_).trans h)
    show 1 / ζ * Real.logb 2 _ = 1 / ζ * Real.logb 2 _
    rw [(count_luck hζ).2, c1 _ (by norm_num) (by norm_num),
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, two_mul]
  · exact fun h Ω _ w t hw ht => note_uncertain h hw fun y => ⟨(ht y).1.le, (ht y).2⟩

/-- **on the scale of bits the note's metric can exceed the average**, for every positive `ζ`: a
draw between a choice among many sure outcomes and no choice at all.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the negation of the axiom. -/
theorem not_note_averageBits {ζ : ℝ} (hζ : 0 < ζ) : ¬ AxiomAverageBits (noteMetric ζ) := by
  intro H
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * 2 ^ ζ : ℝ)
  have hz : (1 : ℝ) < 2 ^ ζ := Real.one_lt_rpow one_lt_two hζ
  let B := Option (Fin (k * k))
  let p : B → ℝ := fun y => y.elim 1 fun _ => 0
  have hN : (acts fun _ : B => p).Ok := fun _ =>
    ⟨fun y => by cases y; exacts [zero_le_one, le_rfl], by
      rw [Fintype.sum_option]
      show (1 : ℝ) + ∑ _ : Fin (k * k), (0 : ℝ) = 1
      simp⟩
  have h1 : ∀ _ : B, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hP : (acts (pickOne B).law).Ok := (pickOne_ok B).1
  have hM := acts_mix hP hN (c := 1 / 2) (by norm_num) (by norm_num)
  have h := H B B (pickOne B).law (fun _ => p) (1 / 2) (fun _ => 1) (fun _ => 1) hP hN
    (by norm_num) (by norm_num) (fun _ => one_pos) fun _ => ⟨one_pos, le_rfl⟩
  set N : Menu B := acts fun b y => 1 / 2 * (pickOne B).law b y + (1 - 1 / 2) * p y with hNdef
  change 1 / ζ * Real.logb 2 (goalCount ζ _ N) ≤ 1 / 2 * (1 / ζ * Real.logb 2 (goalCount ζ _
    (pickOne B))) + (1 - 1 / 2) * (1 / ζ * Real.logb 2 (goalCount ζ _ (acts fun _ : B => p))) at h
  have c1 : goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) (pickOne B) = 2 + k * k := by
    rw [count_pickOne, Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  have c2 : goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) (acts fun _ : B => p) = 2 := by
    have hr : ∀ y : B, (acts fun _ : B => p).reach y = p y := fun y =>
      le_antisymm (Menu.reach_le fun _ => le_rfl) (Menu.le_reach (acts fun _ : B => p) y none)
    have p0 : p none = 1 := rfl
    have p1 : ∀ x, p (some x) = 0 := fun _ => rfl
    rw [goalCount_step ζ _ h1 hN, Fintype.sum_option]
    simp only [hr, p0, p1, mul_zero, Real.zero_rpow hζ.ne', mul_one, Real.one_rpow,
      Finset.sum_const_zero, add_zero]
    norm_num
  have c3 : 2 + 2 * (k : ℝ) ≤ goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) N := by
    have q : ∀ b : B, (pickOne B).law b b = 1 := fun b => by
      unfold pickOne acts
      simp
    have p0 : ∀ y : B, 0 ≤ p y := (hN none).1
    rw [goalCount_step ζ _ h1 hM, Fintype.sum_option]
    have r0 : (1 : ℝ) ≤ N.reach none := by
      refine le_trans (le_of_eq ?_) (N.le_reach none (none : B))
      show (1 : ℝ) = 1 / 2 * (pickOne B).law none none + (1 - 1 / 2) * 1
      rw [q]
      norm_num
    have r1 : ∀ x, (1 / 2 : ℝ) ≤ N.reach (some x) := fun x => by
      refine le_trans ?_ (N.le_reach (some x) (some x : B))
      show (1 / 2 : ℝ) ≤ 1 / 2 * (pickOne B).law (some x) (some x) + (1 - 1 / 2) * p (some x)
      rw [q]
      linarith [p0 (some x)]
    have a0 := Real.one_le_rpow r0 hζ.le
    have a1 : ∑ x : Fin (k * k), (1 / 2 : ℝ) ^ ζ ≤ ∑ x, N.reach (some x) ^ ζ :=
      Finset.sum_le_sum fun x _ => Real.rpow_le_rpow (by norm_num) (r1 x) hζ.le
    have a2 : 2 * (k : ℝ) ≤ ∑ x : Fin (k * k), (1 / 2 : ℝ) ^ ζ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.div_rpow zero_le_one zero_le_two, Real.one_rpow]
      push_cast
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    simp only [Real.one_rpow, one_mul]
    linarith
  rw [c1, c2] at h
  have hk0 : (2 : ℝ) < k := by linarith
  have h3 : Real.logb 2 (2 + 2 * k) ≤ (Real.logb 2 (2 + k * k) + Real.logb 2 2) / 2 := by
    refine (Real.logb_le_logb_of_le one_lt_two (by positivity) c3).trans ?_
    refine le_of_mul_le_mul_left ?_ (show 0 < 1 / ζ by positivity)
    linarith
  have h4 : Real.logb 2 ((2 + 2 * (k : ℝ)) ^ 2) ≤ Real.logb 2 ((2 + k * k) * 2) := by
    rw [Real.logb_pow, Real.logb_mul (by positivity) two_ne_zero]
    push_cast
    linarith
  have h5 := (Real.logb_le_logb one_lt_two (by positivity) (by positivity)).1 h4
  nlinarith

/-! ### A draw that the person sees -/

open Classical in
/-- **chance draws one of several situations, the person sees which, and then chooses.**

* `[Fintype C]`: `C` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `C`: the results of the draw (implicit)
* `γ`: the probability of each
* `M`: the menu in each situation

The result is a menu on the pairs (result of the draw, outcome); its options are the plans, one
option for each result. -/
noncomputable def chanceSeen {C : Type} [Fintype C] (γ : C → ℝ) (M : C → Menu Ω) :
    Menu (C × Ω) where
  Opt := ∀ c, (M c).Opt
  law := fun f z => γ z.1 * (M z.1).law (f z.1) z.2

/-- the draw gives a menu, which reaches an outcome with the chance of the draw times the greatest
chance after it.

* `[Fintype Ω]`, `[Fintype C]`: `Ω` is finite; `C` is finite
* `h0`, `h1`, `hM`: `∀ (c : C), 0 ≤ γ c`; `∑ c, γ c = 1`; `∀ (c : C), (M c).Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `C`: the results of the draw (implicit)
* `γ`: the probability of each result, with `h0`, `h1`: it is a probability law
* `M`: the menu in each situation, with `hM`: the laws are probability laws

The result is the pair of the two properties. -/
theorem chanceSeen_ok {C : Type} [Fintype C] {γ : C → ℝ} (h0 : ∀ c, 0 ≤ γ c) (h1 : ∑ c, γ c = 1)
    {M : C → Menu Ω} (hM : ∀ c, (M c).Ok) :
    (chanceSeen γ M).Ok ∧ ∀ c y, (chanceSeen γ M).reach (c, y) = γ c * (M c).reach y := by
  classical
  refine ⟨fun (f : ∀ c, (M c).Opt) => ⟨fun z => mul_nonneg (h0 _) ((hM _ _).1 _), ?_⟩,
    fun c y => le_antisymm (Menu.reach_le fun (f : ∀ c, (M c).Opt) =>
      mul_le_mul_of_nonneg_left ((M c).le_reach y (f c)) (h0 c)) ?_⟩
  · rw [Fintype.sum_prod_type]
    show ∑ c, ∑ y, γ c * (M c).law (f c) y = 1
    simp only [← Finset.mul_sum, (hM _ _).2, mul_one, h1]
  · obtain ⟨i, hi⟩ := (M c).exists_reach y
    have h := (chanceSeen γ M).le_reach (c, y)
      (Function.update (fun c => Classical.arbitrary (M c).Opt) c i)
    rw [hi]
    refine le_trans (le_of_eq ?_) h
    show _ = γ c * (M c).law (Function.update (fun c => Classical.arbitrary (M c).Opt) c i c) y
    rw [Function.update_self]

/-- **if chance first draws one of several situations, and the person sees which, power is the
average of the powers in them.** The reading: the average on one strictly increasing scale; the
results of the draw share the volume of an outcome in proportion to their chances.

* `X`: the metric

The axiom asks for the scale `φ`, and quantifies over the results `C` of the draw, their chances
`γ`, the outcomes `Ω`, the volumes `w`, the discount factors `t` and the menu `M` in each situation.
The result is a proposition. -/
def AxiomChanceSeen (X : MenuMetric) : Prop := ∃ φ : ℝ → ℝ, StrictMono φ ∧ ∀ (C Ω : Type)
  [Fintype C] [Fintype Ω] (γ : C → ℝ) (w t : C → Ω → ℝ) (M : C → Menu Ω), (∀ c, 0 < γ c) →
    ∑ c, γ c = 1 → (∀ c y, 0 < w c y) → (∀ c y, 0 < t c y ∧ t c y ≤ 1) → (∀ c, (M c).Ok) →
      φ (X (C × Ω) (fun z => w z.1 z.2 * γ z.1) (fun z => t z.1 z.2) (chanceSeen γ M))
        = ∑ c, γ c * φ (X Ω (w c) (t c) (M c))

/-- the reading on the scale of bits.

* `X`: the metric

The axiom quantifies over the results `C` of the draw, their chances `γ`, the outcomes `Ω`, the
volumes `w`, the discount factors `t` and the menu `M` in each situation. The result is a
proposition. -/
def AxiomChanceSeenBits (X : MenuMetric) : Prop := ∀ (C Ω : Type) [Fintype C] [Fintype Ω]
  (γ : C → ℝ) (w t : C → Ω → ℝ) (M : C → Menu Ω), (∀ c, 0 < γ c) → ∑ c, γ c = 1 →
    (∀ c y, 0 < w c y) → (∀ c y, 0 < t c y ∧ t c y ≤ 1) → (∀ c, (M c).Ok) →
      X (C × Ω) (fun z => w z.1 z.2 * γ z.1) (fun z => t z.1 z.2) (chanceSeen γ M)
        = ∑ c, γ c * X Ω (w c) (t c) (M c)

/-- **the count after a draw that the person sees is the average of the counts.**

* `[Fintype Ω]`, `[Fintype C]`: `Ω` is finite; `C` is finite
* `hζ`, `h0`, `h1`, `hw`: `0 < ζ`; `∀ (c : C), 0 ≤ γ c`; `∑ c, γ c = 1`; `∀ (c : C) (y : Ω), 0 ≤ w c
  y`
* `ht`, `hM`: `∀ (c : C) (y : Ω), 0 ≤ t c y`; `∀ (c : C), (M c).Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `C`: the results of the draw (implicit)
* `ζ`: the exponent, with `hζ`: positive
* `γ`: the chance of each result, with `h0`, `h1`: it is a probability law
* `w`: the volumes in each situation, with `hw`: not negative
* `t`: the discount factors in each situation, with `ht`: not negative
* `M`: the menu in each situation, with `hM`: the laws are probability laws

The result is the equation. -/
theorem count_chanceSeen {C : Type} [Fintype C] {ζ : ℝ} (hζ : 0 < ζ) {γ : C → ℝ}
    (h0 : ∀ c, 0 ≤ γ c) (h1 : ∑ c, γ c = 1) {w t : C → Ω → ℝ} (hw : ∀ c y, 0 ≤ w c y)
    (ht : ∀ c y, 0 ≤ t c y) {M : C → Menu Ω} (hM : ∀ c, (M c).Ok) :
    goalCount ζ (stepGoals (fun z : C × Ω => w z.1 z.2 * γ z.1) fun z => t z.1 z.2) (chanceSeen γ M)
      = ∑ c, γ c * goalCount ζ (stepGoals (w c) (t c)) (M c) := by
  obtain ⟨ho, hr⟩ := chanceSeen_ok h0 h1 hM
  rw [goalCount_step ζ _ (fun z => ht z.1 z.2) ho, Fintype.sum_prod_type]
  have e : ∀ c, ∑ y, (w c y * γ c) ^ (1 - ζ) * (t c y * (chanceSeen γ M).reach (c, y)) ^ ζ
      = γ c * (goalCount ζ (stepGoals (w c) (t c)) (M c) - 1) := fun c => by
    rw [goalCount_step ζ _ (ht c) (hM c), add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hr, ← share_term hζ (h0 c) (hw c y) (mul_nonneg (ht c y) (Menu.reach_nonneg (hM c) y))]
    congr 2
    ring
  simp only [e, mul_sub, mul_one, Finset.sum_sub_distrib, h1]
  ring

/-- **a draw that the person sees: the note's metric is the average on the scale of the count**, for
every positive `ζ`, and for no `ζ` on the scale of bits. The number of reachable outcomes is an
average on no scale.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the triple of the verdicts. -/
theorem chanceSeen_verdicts {ζ : ℝ} (hζ : 0 < ζ) : AxiomChanceSeen (noteMetric ζ) ∧
    ¬ AxiomChanceSeenBits (noteMetric ζ) ∧ ¬ AxiomChanceSeen reachMetric := by
  have hh : ∑ _ : Bool, (1 / 2 : ℝ) = 1 := by simp
  refine ⟨⟨_, scale_strict hζ, fun C Ω _ _ γ w t M hγ hγ' hw ht hM => ?_⟩, fun H => ?_, ?_⟩
  · have ho := (chanceSeen_ok (fun c => (hγ c).le) hγ' hM).1
    show (2 : ℝ) ^ (ζ * noteMenu ζ _ _ _) = ∑ c, γ c * 2 ^ (ζ * noteMenu ζ _ _ _)
    rw [scale_note hζ (fun z => (mul_pos (hw z.1 z.2) (hγ z.1)).le) (fun z => (ht z.1 z.2).1.le) ho,
      count_chanceSeen hζ (fun c => (hγ c).le) hγ' (fun c y => (hw c y).le)
        (fun c y => (ht c y).1.le) hM]
    exact Finset.sum_congr rfl fun c _ => by
      rw [scale_note hζ (fun y => (hw c y).le) (fun y => (ht c y).1.le) (hM c)]
  · have hM : ∀ c : Bool, (if c then pickOne Bool else sureTrue).Ok := fun c => by
      cases c
      exacts [sureTrue_ok, (pickOne_ok Bool).1]
    have h := H Bool Bool (fun _ => 1 / 2) (fun _ _ => 1) (fun _ _ => 1)
      (fun c => if c then pickOne Bool else sureTrue) (fun _ => by norm_num) hh
      (fun _ _ => one_pos) (fun _ _ => ⟨one_pos, le_rfl⟩) hM
    change 1 / ζ * Real.logb 2 (goalCount ζ _ _)
      = ∑ c : Bool, 1 / 2 * (1 / ζ * Real.logb 2 (goalCount ζ _ _)) at h
    rw [count_chanceSeen hζ (fun _ => by norm_num) hh (fun _ _ => zero_le_one)
      (fun _ _ => zero_le_one) hM, Fintype.sum_bool, Fintype.sum_bool] at h
    have e1 : goalCount ζ (stepGoals (fun _ => 1) fun _ => 1)
        (if true = true then pickOne Bool else sureTrue) = 3 := by
      show goalCount ζ _ (pickOne Bool) = 3
      rw [count_pickOne, Fintype.card_bool]
      norm_num
    have e2 : goalCount ζ (stepGoals (fun _ => 1) fun _ => 1)
        (if false = true then pickOne Bool else sureTrue) = 2 := (count_luck hζ).1
    rw [e1, e2] at h
    have := eq_of_log_mid (a := 3) (b := 2) (by norm_num) (by norm_num) (by
      have hz : 1 / ζ ≠ 0 := by positivity
      refine mul_left_cancel₀ hz ?_
      rw [show ((3 : ℝ) + 2) / 2 = 1 / 2 * 3 + 1 / 2 * 2 by norm_num, h]
      ring)
    norm_num at this
  · rintro ⟨φ, hφ, H⟩
    have h := H Bool Unit (fun _ => 1 / 2) (fun _ _ => 1) (fun _ _ => 1) (fun _ => sureUnit)
      (fun _ => by norm_num) hh (fun _ _ => one_pos) (fun _ _ => ⟨one_pos, le_rfl⟩)
      fun _ => sureUnit_ok
    obtain ⟨-, hr⟩ := chanceSeen_ok (γ := fun _ : Bool => 1 / 2) (fun _ => by norm_num) hh
      (M := fun _ => sureUnit) fun _ => sureUnit_ok
    have r1 : sureUnit.reach () = 1 := reach_eq_one sureUnit_ok ⟨(), rfl⟩
    have e1 : (chanceSeen (fun _ : Bool => 1 / 2) fun _ => sureUnit).reachable = Finset.univ := by
      ext z
      rw [Menu.reachable, Finset.mem_filter_univ, show z = (z.1, ()) from rfl, hr, r1]
      norm_num
    have e2 : sureUnit.reachable = Finset.univ := by
      ext z
      rw [Menu.reachable, Finset.mem_filter_univ, r1]
      norm_num
    unfold reachMetric at h
    rw [e1, e2] at h
    simp at h
    exact absurd (hφ zero_lt_one) (by rw [h]; exact lt_irrefl _)

/-! ### Small changes of the chances -/

/-- **a change of the chances by at most `ε` changes power by at most a constant times `ε`.** The
constant may depend on the options, the outcomes, their volumes and times, but not on the chances.

* `X`: the metric

The axiom quantifies over the options `B`, the outcomes `Ω`, their volumes `w` and discount factors
`t`; it asks for the constant `L`, for all pairs `κ`, `κ'` of laws whose rows differ by at most `ε`
in total. The result is a proposition. -/
def AxiomProportion (X : MenuMetric) : Prop := ∀ (B Ω : Type) [Fintype B] [Nonempty B] [Fintype Ω]
  (w t : Ω → ℝ), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → ∃ L : ℝ, ∀ (κ κ' : B → Ω → ℝ) (ε : ℝ),
    (acts κ).Ok → (acts κ').Ok → (∀ b, ∑ y, |κ b y - κ' b y| ≤ ε) →
      |X Ω w t (acts κ) - X Ω w t (acts κ')| ≤ L * ε

/-- a power with an exponent of at least 1 grows at most at the rate of the exponent below 1.

* `hζ`, `ha`, `ha'`, `hb`: `1 ≤ ζ`; `0 ≤ a`; `a ≤ 1`; `0 ≤ b`
* `hδ`, `h`: `0 ≤ δ`; `a ≤ b + δ`
* `ζ`: the exponent, with `hζ`: at least 1
* `a`, `b`: the numbers, with `ha`, `ha'`: `a` is between 0 and 1, and `hb`: `b` is not negative
* `δ`: the difference, with `hδ`: not negative, and `h`: `a` is at most `b + δ`

The result is the inequality. -/
theorem pow_rate {ζ : ℝ} (hζ : 1 ≤ ζ) {a b δ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hδ : 0 ≤ δ) (h : a ≤ b + δ) : a ^ ζ ≤ b ^ ζ + ζ * δ := by
  have hz : 0 < ζ := zero_lt_one.trans_le hζ
  rcases le_or_gt a b with hab | hab
  · exact (Real.rpow_le_rpow ha hab hz.le).trans (le_add_of_nonneg_right (mul_nonneg hz.le hδ))
  · have ha0 : 0 < a := hb.trans_lt hab
    have h1 := one_add_mul_self_le_rpow_one_add (s := b / a - 1) (by
      linarith [div_nonneg hb ha]) hζ
    rw [add_sub_cancel, Real.div_rpow hb ha] at h1
    have hp : 0 < a ^ ζ := Real.rpow_pos_of_pos ha0 _
    have h2 := mul_le_mul_of_nonneg_left h1 hp.le
    rw [mul_div_cancel₀ _ hp.ne'] at h2
    have h3 : a ^ ζ ≤ a := by
      have := Real.rpow_le_rpow_of_exponent_ge ha0 ha' hζ
      rwa [Real.rpow_one] at this
    have h4 : a ^ ζ * (1 - b / a) ≤ a - b := by
      have h5 : 0 ≤ 1 - b / a := sub_nonneg.2 ((div_le_one ha0).2 hab.le)
      refine (mul_le_mul_of_nonneg_right h3 h5).trans (le_of_eq ?_)
      field_simp
    nlinarith

/-- **the note's metric changes in proportion to the chances exactly for `ζ ≥ 1`.** For `ζ < 1` a
new outcome of the small probability `ε` adds about `ε^ζ` to the count, which is far more than `ε`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem proportion_iff {ζ : ℝ} (hζ : 0 < ζ) : AxiomProportion (noteMetric ζ) ↔ 1 ≤ ζ := by
  constructor
  · intro H
    by_contra hc
    have hz : ζ < 1 := not_le.1 hc
    obtain ⟨L, hL⟩ := H Unit Bool (fun _ => 1) (fun _ => 1) (fun _ => one_pos)
      fun _ => ⟨one_pos, le_rfl⟩
    set C : ℝ := 4 * ζ * |L| + 1 with hC
    have hC1 : 1 ≤ C := le_add_of_nonneg_left (by positivity)
    set ε : ℝ := (2 * C) ^ (-(1 - ζ)⁻¹) with hε
    have h1z : 0 < 1 - ζ := by linarith
    have e0 : 0 < ε := Real.rpow_pos_of_pos (by linarith) _
    have e1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
      (neg_nonpos.2 (inv_nonneg.2 h1z.le))
    have e2 : ε ^ ζ = 2 * C * ε := by
      have a1 : ε ^ (ζ - 1) = 2 * C := by
        rw [hε, ← Real.rpow_mul (by linarith), show -(1 - ζ)⁻¹ * (ζ - 1) = 1 by
          field_simp
          ring, Real.rpow_one]
      rw [← a1, ← Real.rpow_add_one e0.ne', sub_add_cancel]
    have t1 := toss_law e0.le e1
    have t0 := toss_law (le_refl (0 : ℝ)) zero_le_one
    have h := hL (fun _ => toss ε) (fun _ => toss 0) (2 * ε) (fun _ => t1) (fun _ => t0) fun _ => by
      rw [Fintype.sum_bool]
      simp only [toss]
      norm_num [abs_of_pos e0]
      linarith
    change |1 / ζ * Real.logb 2 (goalCount ζ _ (Menu.single (toss ε)))
      - 1 / ζ * Real.logb 2 (goalCount ζ _ (Menu.single (toss 0)))| ≤ _ at h
    rw [count_single ζ t1.1 t1.2, count_single ζ t0.1 t0.2, Fintype.sum_bool, Fintype.sum_bool] at h
    simp only [toss] at h
    norm_num [Real.zero_rpow hζ.ne'] at h
    set x : ℝ := (ε ^ ζ + (1 - ε) ^ ζ - 1) / 2 with hx
    have hp : ∀ a : ℝ, 0 ≤ a → a ≤ 1 → a ≤ a ^ ζ ∧ a ^ ζ ≤ 1 := fun a h0 h1 => by
      have := Real.rpow_le_rpow_of_exponent_ge' h0 h1 hζ.le hz.le
      rw [Real.rpow_one] at this
      exact ⟨this, Real.rpow_le_one h0 h1 hζ.le⟩
    have p1 := hp ε e0.le e1
    have p2 := hp (1 - ε) (by linarith) (by linarith)
    have x0 : 0 ≤ x := by rw [hx]; linarith [p1.1, p2.1]
    have x1 : x ≤ 1 := by rw [hx]; linarith [p1.2, p2.2]
    have hb : x ≤ Real.logb 2 (1 + x) := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
      have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) x0 x1
      norm_num at this
      linarith
    have h2 : Real.logb 2 (1 + (ε ^ ζ + (1 - ε) ^ ζ)) = 1 + Real.logb 2 (1 + x) := by
      rw [show 1 + (ε ^ ζ + (1 - ε) ^ ζ) = 2 * (1 + x) by rw [hx]; ring,
        Real.logb_mul two_ne_zero (by linarith), Real.logb_self_eq_one one_lt_two]
    rw [h2] at h
    have h3 := (le_abs_self _).trans h
    have h4 : ζ⁻¹ * x ≤ |L| * (2 * ε) := by
      have h5 : ζ⁻¹ * x ≤ ζ⁻¹ * Real.logb 2 (1 + x) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hζ.le)
      have h6 : L * (2 * ε) ≤ |L| * (2 * ε) :=
        mul_le_mul_of_nonneg_right (le_abs_self L) (by linarith)
      linarith
    have h7 : x ≤ ζ * (|L| * (2 * ε)) := by
      have := mul_le_mul_of_nonneg_left h4 hζ.le
      rwa [mul_inv_cancel_left₀ hζ.ne'] at this
    have h8 : ε ^ ζ - ε ≤ 2 * x := by rw [hx]; linarith [p2.1]
    rw [e2] at h8
    have : 2 * C * ε ≤ C * ε := by rw [hC] at h8 ⊢; nlinarith
    nlinarith
  · intro h B Ω _ _ _ w t hw ht
    have ht0 : ∀ y, 0 ≤ t y := fun y => (ht y).1.le
    have hv : ∀ y, 0 ≤ w y ^ (1 - ζ) := fun y => Real.rpow_nonneg (hw y).le _
    set K : ℝ := ∑ y, w y ^ (1 - ζ) * ζ with hK
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    refine ⟨1 / ζ * (K / Real.log 2), fun κ κ' ε hk hk' he => ?_⟩
    have key : ∀ κ κ' : B → Ω → ℝ, (acts κ).Ok → (acts κ').Ok →
        (∀ b, ∑ y, |κ b y - κ' b y| ≤ ε) →
          noteMenu ζ w t (acts κ) - noteMenu ζ w t (acts κ') ≤ 1 / ζ * (K / Real.log 2) * ε := by
      intro κ κ' hk hk' he
      have he0 : 0 ≤ ε := (Finset.sum_nonneg fun y _ => abs_nonneg _).trans
        (he (Classical.arbitrary B))
      have hr : ∀ y, (acts κ).reach y ≤ (acts κ').reach y + ε := fun y => by
        refine Menu.reach_le fun b => ?_
        have a1 := (acts κ').le_reach y b
        have a2 := (Finset.single_le_sum (f := fun y => |κ b y - κ' b y|)
          (fun y _ => abs_nonneg _) (Finset.mem_univ y)).trans (he b)
        have a3 := le_abs_self (κ b y - κ' b y)
        show κ b y ≤ _
        change κ' b y ≤ _ at a1
        linarith
      have h1 : goalCount ζ (stepGoals w t) (acts κ)
          ≤ goalCount ζ (stepGoals w t) (acts κ') + K * ε := by
        rw [goalCount_step ζ w ht0 hk, goalCount_step ζ w ht0 hk', hK, Finset.sum_mul, add_assoc,
          ← Finset.sum_add_distrib]
        refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => ?_)
        have b1 := pow_rate h (mul_nonneg (ht0 y) (Menu.reach_nonneg hk y))
          ((mul_le_of_le_one_left (Menu.reach_nonneg hk y) (ht y).2).trans
            (Menu.reach_le_one hk y))
          (mul_nonneg (ht0 y) (Menu.reach_nonneg hk' y)) he0
          (show t y * (acts κ).reach y ≤ t y * (acts κ').reach y + ε by
            have c1 := mul_le_mul_of_nonneg_left (hr y) (ht0 y)
            have c2 := mul_le_of_le_one_left he0 (ht y).2
            linarith)
        calc _ ≤ w y ^ (1 - ζ) * ((t y * (acts κ').reach y) ^ ζ + ζ * ε) :=
              mul_le_mul_of_nonneg_left b1 (hv y)
          _ = _ := by ring
      have hV := one_le_count_of_nonneg ζ (fun y => (hw y).le) ht0 hk
      have hV' := one_le_count_of_nonneg ζ (fun y => (hw y).le) ht0 hk'
      show 1 / ζ * Real.logb 2 _ - 1 / ζ * Real.logb 2 _ ≤ _
      set V := goalCount ζ (stepGoals w t) (acts κ)
      set V' := goalCount ζ (stepGoals w t) (acts κ')
      rw [← mul_sub, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.logb_div (by linarith) (by linarith), Real.logb, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hl.le
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      have hKe : 0 ≤ K * ε := mul_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hv y) hζ.le) he0
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
      nlinarith
    rw [abs_le]
    constructor
    · have := key κ' κ hk' hk fun b => by simpa only [abs_sub_comm] using he b
      show _ ≤ noteMenu ζ w t (acts κ) - noteMenu ζ w t (acts κ')
      linarith
    · exact key κ κ' hk hk' he

end Pool

end SafeAgents
