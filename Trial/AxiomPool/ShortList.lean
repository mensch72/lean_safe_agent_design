import Trial.AxiomPool.ChannelsNumbers
import Trial.AxiomPool.OptionsGoals
import Trial.AxiomPool.RoundsPlans
import Trial.Power.WholeCountCore
import SafeAgents.Axiomatics.ClassicalProofsScale

/-!
# A short list of axioms that singles out the formula for one round (trial, for review)

The metric gives a number to each family of goals (with volumes) and each menu of options
(`GoalMetric`, `RoundsPlans.lean`). Four axioms:

* `AxiomContributions`: power is a strictly increasing function of a sum over the goals. What a goal
  adds reads its volume and the greatest expected degree to which it can be attained, and grows
  strictly with this degree from 0.
* `AxiomProduct` (`OptionsGoals.lean`): the power over two unrelated situations is the sum of the
  powers over each, if the goals are the pairs of goals and to stay is a goal of each situation.
* `AxiomSplitGoals`: a goal that a lot, which nobody influences, divides into two parts counts as
  before, if the parts share the volume in proportion to their chances.
* `AxiomHalf`: if every goal can be attained half as well only, power falls by one bit.

**`shortList_iff`**: a metric meets the four axioms if and only if it is
`(1/ζ) log₂ ∑_g vol(g)^(1−ζ) cap(g)^ζ` for some `ζ > 0`, on all families of goals of which one can
be attained at all; and then there is only one such `ζ` (`goalPower_inj`). This is the formula of
the published note for one round (`goalPower ζ`). No continuity is assumed.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Goals.Capable`, `Goals.split`, `Goals.half`, `AxiomContributions`, `AxiomSplitGoals`,
`AxiomHalf`.
-/

namespace SafeAgents.Pool

open WholeCount

/-! ### Lemmas on real numbers -/

/-- a product of two numbers that are at most 1 is at most 1, if the second is not negative.

* `ha`, `hb`, `hb'`: `a ≤ 1`; `0 ≤ b`; `b ≤ 1`
* `a`, `b`: the numbers (implicit), with `ha`, `hb'`: at most 1, `hb`: not negative

The result is the inequality. -/
theorem mul_at_most_one {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb'

/-- **two quotients that compare alike with all fractions are equal.**

* `hx`, `hy`, `hp`, `hq`: `0 ≤ x`; `0 < y`; `0 ≤ p`; `0 < q`
* `x`, `y`, `p`, `q`: the numbers (implicit), with `hx`, `hp`: not negative, `hy`, `hq`: positive
* `h`: `k x ≤ l y` if and only if `k p ≤ l q`, for all natural numbers `k, l > 0`

The result is `p y = x q`. -/
theorem eq_of_nat_compare {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hp : 0 ≤ p) (hq : 0 < q)
    (h : ∀ k l : ℕ, 0 < k → 0 < l → ((k : ℝ) * x ≤ l * y ↔ (k : ℝ) * p ≤ l * q)) :
    p * y = x * q := by
  have key : ∀ r : ℚ, 0 < r → (x / y ≤ r ↔ p / q ≤ r) := fun r hr => by
    obtain ⟨k, l, hk, e⟩ := exists_nat_div_of_pos_rat r hr
    have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
    have hl : 0 < l := by
      rcases Nat.eq_zero_or_pos l with h0 | h0
      · rw [h0, Nat.cast_zero, zero_div] at e
        exact absurd (Rat.cast_eq_zero.1 e) hr.ne'
      · exact h0
    rw [e, div_le_div_iff₀ hy hk', div_le_div_iff₀ hq hk', mul_comm x, mul_comm p]
    exact h k l hk hl
  have e : x / y = p / q := by
    rcases lt_trichotomy (x / y) (p / q) with h1 | h1 | h1
    · obtain ⟨r, h2, h3⟩ := exists_rat_btwn h1
      have h0 : 0 < r := Rat.cast_pos.1 ((div_nonneg hx hy.le).trans_lt h2)
      exact absurd ((key r h0).1 h2.le) (not_le.2 h3)
    · exact h1
    · obtain ⟨r, h2, h3⟩ := exists_rat_btwn h1
      have h0 : 0 < r := Rat.cast_pos.1 ((div_nonneg hp hq.le).trans_lt h2)
      exact absurd ((key r h0).2 h2.le) (not_le.2 h3)
  exact ((div_eq_div_iff hy.ne' hq.ne').1 e).symm

/-- **the form of the contributions**: if the contribution `ψ v c` of a goal of volume `v` and
capability `c` grows strictly with `c` from 0, a factor of the capability is a factor of the
contribution, and a goal can be divided into two parts in proportion to their volumes, then
`ψ v c = ψ 1 1 · v^(1−ζ) c^ζ` for some `ζ > 0`.

* `ψ`: the contributions (implicit)
* `h0`: they grow strictly on `[0, 1]`, and are 0 at 0
* `hmul`: `ψ v (d c) · ψ 1 1 = ψ v c · ψ 1 d`
* `hsplit`: `ψ v (v/(v+v')) + ψ v' (v'/(v+v')) = ψ (v+v') 1`

The result is the exponent with the equation. -/
theorem contribution_form {ψ : ℝ → ℝ → ℝ}
    (h0 : ∀ v, 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0)
    (hmul : ∀ v c d, 0 < v → 0 ≤ c → c ≤ 1 → 0 ≤ d → d ≤ 1 →
      ψ v (d * c) * ψ 1 1 = ψ v c * ψ 1 d)
    (hsplit : ∀ v v', 0 < v → 0 < v' → ψ v (v / (v + v')) + ψ v' (v' / (v + v')) = ψ (v + v') 1) :
    0 < ψ 1 1 ∧ ∃ ζ : ℝ, 0 < ζ ∧ ∀ v c, 0 < v → 0 ≤ c → c ≤ 1 →
      ψ v c = ψ 1 1 * (v ^ (1 - ζ) * c ^ ζ) := by
  have pos : ∀ v, 0 < v → 0 < ψ v 1 := fun v hv =>
    (h0 v hv).2.symm.trans_lt ((h0 v hv).1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos)
  have ha := pos 1 one_pos
  refine ⟨ha, ?_⟩
  obtain ⟨ζ, hζ, hB⟩ := rpow_of_mul_strict (B := fun c => ψ 1 c / ψ 1 1) (div_self ha.ne')
    (fun c c' h1 h2 h3 => div_lt_div_of_pos_right
      ((h0 1 one_pos).1 ⟨h1, h2.le.trans h3⟩ ⟨h1.trans h2.le, h3⟩ h2) ha)
    (fun c c' h1 h2 h3 h4 => by
      have := hmul 1 c' c one_pos h3 h4 h1 h2
      field_simp
      linarith)
  have form : ∀ v d, 0 < v → 0 ≤ d → d ≤ 1 → ψ v d = ψ v 1 * d ^ ζ := fun v d hv hd hd' => by
    have e := hmul v 1 d hv zero_le_one le_rfl hd hd'
    have e' : ψ 1 d = d ^ ζ * ψ 1 1 := (div_eq_iff ha.ne').1 (hB d hd hd')
    rw [mul_one, e', ← mul_assoc] at e
    exact mul_right_cancel₀ ha.ne' e
  have lin := fun v (hv : 0 < v) => eq_mul_of_add (G := fun v => ψ v 1 * v ^ ζ)
    (fun v hv => (mul_pos (pos v hv) (Real.rpow_pos_of_pos hv _)).le) (fun v v' hv hv' => by
      have hs := add_pos hv hv'
      have e := hsplit v v' hv hv'
      rw [form v _ hv (div_pos hv hs).le ((div_le_one hs).2 (by linarith)),
        form v' _ hv' (div_pos hv' hs).le ((div_le_one hs).2 (by linarith)),
        Real.div_rpow hv.le hs.le, Real.div_rpow hv'.le hs.le] at e
      have hp := Real.rpow_pos_of_pos hs ζ
      rw [← e]
      field_simp) hv
  refine ⟨ζ, hζ, fun v c hv hc hc' => ?_⟩
  have e := lin v hv
  beta_reduce at e
  rw [Real.one_rpow, mul_one] at e
  have hp := Real.rpow_pos_of_pos hv ζ
  rw [form v c hv hc hc', Real.rpow_sub hv, Real.rpow_one, eq_div_of_mul_eq hp.ne' e]
  ring

/-! ### The axioms -/

variable {Ω : Type}

/-- **some goal can be attained** to a positive degree in expectation.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `G`: the goals
* `M`: the menu

The result is a proposition. -/
def Goals.Capable [Fintype Ω] (G : Goals Ω) (M : Menu Ω) : Prop := ∃ g, 0 < M.best (G.util g)

/-- **each goal divided into two by a lot that nobody influences**: if the goal is attained, then
its first part with the probability `ρ g`, its second with `1 − ρ g`. The parts share the volume in
the same proportion.

* `Ω`: the outcomes (implicit)
* `G`: the goals
* `ρ`: the share of the first part of each goal

The result is the family of the parts. -/
def Goals.split (G : Goals Ω) (ρ : G.Goal → ℝ) : Goals Ω where
  Goal := G.Goal × Bool
  vol := fun g => (if g.2 then ρ g.1 else 1 - ρ g.1) * G.vol g.1
  util := fun g ω => (if g.2 then ρ g.1 else 1 - ρ g.1) * G.util g.1 ω

/-- **every goal is attained half as well**, by every outcome.

* `Ω`: the outcomes (implicit)
* `G`: the goals

The result is the family of goals. -/
noncomputable def Goals.half (G : Goals Ω) : Goals Ω where
  Goal := G.Goal
  vol := G.vol
  util := fun g ω => 1 / 2 * G.util g ω

/-- **power is a strictly increasing function of a sum of contributions of the goals.** What a goal
adds reads its volume and its capability: the greatest expected degree to which it can be attained.
It grows strictly with the capability, and is 0 for a goal that cannot be attained.

* `X`: the metric

The axiom asks for the function `Φ` and the contributions `ψ`, and quantifies over the outcomes `Ω`,
the goals `G`, one of which can be attained, and the menu `M`. The result is a proposition. -/
def AxiomContributions (X : GoalMetric) : Prop := ∃ (Φ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ),
  StrictMonoOn Φ (Set.Ioi 0) ∧
    (∀ v, 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0) ∧
    ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → M.Ok → G.Capable M →
      X Ω G M = Φ (∑ g, ψ (G.vol g) (M.best (G.util g)))

/-- **a division of goals by a lot that nobody influences changes nothing**, if the parts of a goal
share its volume in proportion to their chances.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, the goals `G`, one of which can be attained, the shares
`ρ` strictly between 0 and 1, and the menu `M`. The result is a proposition. -/
def AxiomSplitGoals (X : GoalMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω)
  (ρ : G.Goal → ℝ) (M : Menu Ω), G.Ok → M.Ok → G.Capable M → (∀ g, 0 < ρ g ∧ ρ g < 1) →
    X Ω (G.split ρ) M = X Ω G M

/-- **if every goal can be attained half as well only, power falls by one bit.** This fixes the
unit.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, the goals `G`, one of which can be attained, and the
menu `M`. The result is a proposition. -/
def AxiomHalf (X : GoalMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω),
  G.Ok → M.Ok → G.Capable M → X Ω G.half M = X Ω G M - 1

/-! ### From the axioms to the formula -/

/-- **goals with given volumes and capabilities**, whatever happens.

* `[Fintype ι]`: `ι` is finite
* `ι`: the names of the goals, finitely many (implicit)
* `v`: the volumes
* `c`: the capabilities

The result is a family of goals on one outcome. -/
def tableGoals {ι : Type} [Fintype ι] (v c : ι → ℝ) : Goals Unit where
  Goal := ι
  vol := v
  util := fun i _ => c i

/-- what the axiom on contributions says about a table of goals, and about the pairs of the goals of
two tables.

* `[Fintype ι]`, `[Fintype ι']`: `ι` is finite; `ι'` is finite
* `i`, `j`: an index (implicit)
* `hv`, `hc`, `hv'`, `hc'`: `∀ (i : ι), 0 < v i`; `∀ (i : ι), 0 ≤ c i ∧ c i ≤ 1`; `∀ (i : ι'), 0 <
  v' i`; `∀ (i : ι'), 0 ≤ c' i ∧ c' i ≤ 1`
* `hi`, `hj`: `0 < c i`; `0 < c' j`
* `hX`: `∀ (Ω : Type) [inst : Fintype Ω] (G : Pool.Goals Ω) (M : Pool.Menu Ω), G.Ok → M.Ok →
  G.Capable M → X Ω G M = Φ (∑ g, ψ (G.vol g) (M.best (G.util g)))`
* `X`: the metric (implicit)
* `Φ`, `ψ`: the function and the contributions (implicit), with `hX`: they give the metric
* `ι`, `ι'`: the names of the goals, finitely many (implicit)
* `v`, `c`, `v'`, `c'`: the volumes and the capabilities (implicit), with `hv`, `hv'`: positive,
  `hc`, `hc'`: between 0 and 1, `i`, `hi`, `j`, `hj`: a goal of each table that can be attained

The result: the values of the metric for the first table, and for the pairs. -/
theorem table_values {X : GoalMetric} {Φ : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hX : ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → M.Ok → G.Capable M →
      X Ω G M = Φ (∑ g, ψ (G.vol g) (M.best (G.util g)))) {ι ι' : Type} [Fintype ι] [Fintype ι']
    {v c : ι → ℝ} {v' c' : ι' → ℝ} (hv : ∀ i, 0 < v i) (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1)
    (hv' : ∀ i, 0 < v' i) (hc' : ∀ i, 0 ≤ c' i ∧ c' i ≤ 1) {i : ι} (hi : 0 < c i) {j : ι'}
    (hj : 0 < c' j) :
    X Unit (tableGoals v c) sureUnit = Φ (∑ i, ψ (v i) (c i)) ∧
      X (Unit × Unit) ((tableGoals v c).prod (tableGoals v' c')) (sureUnit.prod sureUnit) =
        Φ (∑ i, ∑ j, ψ (v i * v' j) (c i * c' j)) := by
  have hb : ∀ r : ℝ, sureUnit.best (fun _ => r) = r := Menu.best_const sureUnit_ok
  have hb' : ∀ r : ℝ, (sureUnit.prod sureUnit).best (fun _ => r) = r :=
    Menu.best_const (sureUnit_ok.prod sureUnit_ok)
  constructor
  · rw [hX Unit (tableGoals v c) sureUnit ⟨hv, fun i _ => hc i⟩ sureUnit_ok
      ⟨i, hi.trans_eq (hb _).symm⟩]
    exact congrArg Φ (Finset.sum_congr rfl fun i _ => congrArg _ (hb _))
  · rw [hX (Unit × Unit) ((tableGoals v c).prod (tableGoals v' c')) (sureUnit.prod sureUnit)
      ⟨fun g => mul_pos (hv g.1) (hv' g.2), fun g _ =>
        ⟨mul_nonneg (hc g.1).1 (hc' g.2).1, mul_at_most_one (hc g.1).2 (hc' g.2).1 (hc' g.2).2⟩⟩
      (sureUnit_ok.prod sureUnit_ok) ⟨(i, j), (mul_pos hi hj).trans_eq (hb' _).symm⟩]
    refine congrArg Φ (Eq.trans ?_ (Fintype.sum_prod_type'
      fun (i : ι) (j : ι') => ψ (v i * v' j) (c i * c' j)))
    exact Finset.sum_congr rfl fun g _ => congrArg _ (hb' _)

/-- **unrelated situations make the contributions multiply**: with the axioms on contributions and
on products, `ψ v (d c) · ψ 1 1 = ψ v c · ψ 1 d`.

* `hP`, `hΦ`, `hv`, `h1`: `Pool.AxiomProduct X`; `StrictMonoOn Φ (Set.Ioi 0)`; `0 < v`; `0 ≤ c`
* `h2`, `h3`, `h4`: `c ≤ 1`; `0 ≤ d`; `d ≤ 1`
* `h0`: `∀ (v : ℝ), 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0`
* `hX`: `∀ (Ω : Type) [inst : Fintype Ω] (G : Pool.Goals Ω) (M : Pool.Menu Ω), G.Ok → M.Ok →
  G.Capable M → X Ω G M = Φ (∑ g, ψ (G.vol g) (M.best (G.util g)))`
* `X`: the metric (implicit), with `hP`: it meets `AxiomProduct`
* `Φ`, `ψ`: the function and the contributions (implicit), with `hΦ`: strictly increasing, `h0`:
  they grow strictly from 0, `hX`: they give the metric
* `v`, `c`, `d`: a volume and two capabilities (implicit), with `hv`: positive, `h1`, `h2`, `h3`,
  `h4`: between 0 and 1

The result is the equation. -/
theorem contributions_mul {X : GoalMetric} (hP : AxiomProduct X) {Φ : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hΦ : StrictMonoOn Φ (Set.Ioi 0))
    (h0 : ∀ v, 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0)
    (hX : ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → M.Ok → G.Capable M →
      X Ω G M = Φ (∑ g, ψ (G.vol g) (M.best (G.util g)))) {v c d : ℝ} (hv : 0 < v) (h1 : 0 ≤ c)
    (h2 : c ≤ 1) (h3 : 0 ≤ d) (h4 : d ≤ 1) : ψ v (d * c) * ψ 1 1 = ψ v c * ψ 1 d := by
  have nn : ∀ {v c : ℝ}, 0 < v → 0 ≤ c → c ≤ 1 → 0 ≤ ψ v c := fun {v c} hv hc hc' =>
    (h0 v hv).2.symm.le.trans ((h0 v hv).1.monotoneOn ⟨le_rfl, zero_le_one⟩ ⟨hc, hc'⟩ hc)
  have ha : 0 < ψ 1 1 := (h0 1 one_pos).2.symm.trans_lt
    ((h0 1 one_pos).1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos)
  -- a sure goal of volume 1, and `k` goals of volume `v` and capability `c`; and the pairs of
  -- these goals with a sure goal and a goal of volume 1 and capability `d`
  have val : ∀ (k : ℕ) {v c : ℝ}, 0 < v → 0 ≤ c → c ≤ 1 →
      Φ (ψ 1 1 + ψ 1 d + k * (ψ v c + ψ v (d * c))) =
        Φ (ψ 1 1 + k * ψ v c) + Φ (ψ 1 1 + ψ 1 d) := fun k v c hv hc hc' => by
    let V : Option (Fin k) → ℝ := fun i => i.elim 1 fun _ => v
    let C : Option (Fin k) → ℝ := fun i => i.elim 1 fun _ => c
    let W : Option Unit → ℝ := fun _ => 1
    let D : Option Unit → ℝ := fun i => i.elim 1 fun _ => d
    have hV : ∀ i, 0 < V i := fun i => by cases i <;> simp [V, hv]
    have hC : ∀ i, 0 ≤ C i ∧ C i ≤ 1 := fun i => by cases i <;> simp [C, hc, hc']
    have hW : ∀ i, 0 < W i := fun _ => one_pos
    have hD : ∀ i, 0 ≤ D i ∧ D i ≤ 1 := fun i => by cases i <;> simp [D, h3, h4]
    have s1 : 0 < C none := one_pos
    have s2 : 0 < D none := one_pos
    have e1 := table_values hX hV hC hW hD s1 s2
    have e2 := table_values hX hW hD hV hC s2 s1
    have p := hP Unit Unit (tableGoals V C) (tableGoals W D) sureUnit sureUnit
      ⟨hV, fun i _ => hC i⟩ ⟨hW, fun i _ => hD i⟩ ⟨none, fun _ => rfl⟩ ⟨none, fun _ => rfl⟩
      sureUnit_ok sureUnit_ok
    rw [e1.1, e1.2, e2.1] at p
    simp only [Fintype.sum_option, V, C, W, D, Option.elim, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_unit, Nat.cast_one, nsmul_eq_mul, mul_one, one_mul] at p
    rw [← p]
    congr 1
    rw [mul_comm d c]
  have hd := nn one_pos h3 h4
  have hx := nn hv h1 h2
  have hdc : 0 ≤ ψ v (d * c) := nn hv (mul_nonneg h3 h1) (mul_at_most_one h4 h1 h2)
  have e := eq_of_nat_compare hx ha (add_nonneg hx hdc) (add_pos_of_pos_of_nonneg ha hd)
    fun k l _ _ => by
      have a1 := val k hv h1 h2
      have a2 := val l one_pos zero_le_one le_rfl
      rw [mul_one] at a2
      have m : ∀ (n : ℕ) {z : ℝ}, 0 ≤ z → (0 : ℝ) ≤ n * z := fun n z hz =>
        mul_nonneg n.cast_nonneg hz
      have q1 := hΦ.le_iff_le (a := ψ 1 1 + k * ψ v c) (b := ψ 1 1 + l * ψ 1 1)
        (add_pos_of_pos_of_nonneg ha (m k hx)) (add_pos_of_pos_of_nonneg ha (m l ha.le))
      have q2 := hΦ.le_iff_le (a := ψ 1 1 + ψ 1 d + k * (ψ v c + ψ v (d * c)))
        (b := ψ 1 1 + ψ 1 d + l * (ψ 1 1 + ψ 1 d))
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha hd) (m k (add_nonneg hx hdc)))
        (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ha hd) (m l (add_nonneg ha.le hd)))
      rw [a1, a2, add_le_add_iff_right, q1, add_le_add_iff_left, add_le_add_iff_left] at q2
      exact q2
  linarith

/-- **a division by a lot makes the contributions add up** in proportion to the volumes.

* `hS`, `hΦ`, `hv`, `hv'`: `Pool.AxiomSplitGoals X`; `StrictMonoOn Φ (Set.Ioi 0)`; `0 < v`; `0 < v'`
* `h0`: `∀ (v : ℝ), 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0`
* `hX`: `∀ (Ω : Type) [inst : Fintype Ω] (G : Pool.Goals Ω) (M : Pool.Menu Ω), G.Ok → M.Ok →
  G.Capable M → X Ω G M = Φ (∑ g, ψ (G.vol g) (M.best (G.util g)))`
* `X`: the metric (implicit), with `hS`: it meets `AxiomSplitGoals`
* `Φ`, `ψ`: the function and the contributions (implicit), with `hΦ`: strictly increasing, `h0`:
  they grow strictly from 0, `hX`: they give the metric
* `v`, `v'`: two volumes (implicit), with `hv`, `hv'`: positive

The result is the equation. -/
theorem contributions_split {X : GoalMetric} (hS : AxiomSplitGoals X) {Φ : ℝ → ℝ} {ψ : ℝ → ℝ → ℝ}
    (hΦ : StrictMonoOn Φ (Set.Ioi 0))
    (h0 : ∀ v, 0 < v → StrictMonoOn (ψ v) (Set.Icc 0 1) ∧ ψ v 0 = 0)
    (hX : ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → M.Ok → G.Capable M →
      X Ω G M = Φ (∑ g, ψ (G.vol g) (M.best (G.util g)))) {v v' : ℝ} (hv : 0 < v) (hv' : 0 < v') :
    ψ v (v / (v + v')) + ψ v' (v' / (v + v')) = ψ (v + v') 1 := by
  have hs := add_pos hv hv'
  have hr0 := div_pos hv hs
  have hr1 : v / (v + v') < 1 := (div_lt_one hs).2 (by linarith)
  have hr' : 1 - v / (v + v') = v' / (v + v') := by field_simp; ring
  have hr2 := div_pos hv' hs
  have hr3 : v' / (v + v') ≤ 1 := (div_le_one hs).2 (by linarith)
  have pos : ∀ {v c : ℝ}, 0 < v → 0 < c → c ≤ 1 → 0 < ψ v c := fun {v c} hv hc hc' =>
    (h0 v hv).2.symm.trans_lt ((h0 v hv).1 ⟨le_rfl, zero_le_one⟩ ⟨hc.le, hc'⟩ hc)
  let G : Goals Unit := tableGoals (ι := Unit) (fun _ => v + v') fun _ => 1
  let ρ : G.Goal → ℝ := fun _ => v / (v + v')
  have hb : ∀ r : ℝ, sureUnit.best (fun _ => r) = r := Menu.best_const sureUnit_ok
  have hG : G.Ok := ⟨fun _ => hs, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have hcap : G.Capable sureUnit := ⟨(), one_pos.trans_eq (hb 1).symm⟩
  have e := hS Unit G ρ sureUnit hG sureUnit_ok hcap fun _ => ⟨hr0, hr1⟩
  have hG' : (G.split ρ).Ok := by
    refine ⟨fun g => ?_, fun g _ => ?_⟩
    · show 0 < (if g.2 then v / (v + v') else 1 - v / (v + v')) * (v + v')
      split_ifs
      · exact mul_pos hr0 hs
      · exact mul_pos (sub_pos.2 hr1) hs
    · show 0 ≤ (if g.2 then v / (v + v') else 1 - v / (v + v')) * 1 ∧
        (if g.2 then v / (v + v') else 1 - v / (v + v')) * 1 ≤ 1
      split_ifs <;> constructor <;> linarith
  have hcap' : (G.split ρ).Capable sureUnit := ⟨((), true), by
    show 0 < sureUnit.best fun _ => (if (true : Bool) then v / (v + v') else _) * 1
    rw [hb]
    simpa using hr0⟩
  rw [hX Unit (G.split ρ) sureUnit hG' sureUnit_ok hcap', hX Unit G sureUnit hG sureUnit_ok hcap]
    at e
  have s1 : ∑ g, ψ (G.vol g) (sureUnit.best (G.util g)) = ψ (v + v') 1 := by
    show ∑ _ : Unit, ψ (v + v') (sureUnit.best fun _ => 1) = _
    rw [hb]
    simp
  have s2 : ∑ g, ψ ((G.split ρ).vol g) (sureUnit.best ((G.split ρ).util g)) =
      ψ v (v / (v + v')) + ψ v' (v' / (v + v')) := by
    show ∑ g : Unit × Bool, ψ ((if g.2 then v / (v + v') else 1 - v / (v + v')) * (v + v'))
      (sureUnit.best fun _ => (if g.2 then v / (v + v') else 1 - v / (v + v')) * 1) = _
    simp only [hb, mul_one, Fintype.sum_prod_type, Fintype.sum_bool, Finset.univ_unique,
      Finset.sum_singleton, ite_true, Bool.false_eq_true, ite_false, hr', div_mul_cancel₀ _ hs.ne']
  rw [s1, s2] at e
  exact hΦ.injOn (Set.mem_Ioi.2 (add_pos (pos hv hr0 hr1.le) (pos hv' hr2 hr3)))
    (Set.mem_Ioi.2 (pos hs one_pos le_rfl)) e

/-- **the scale**: a strictly increasing function on the positive numbers that takes products of
numbers from 1 on to sums, and falls by 1 at the factor `(1/2)^ζ`, is `(1/ζ) log₂`.

* `hφ`, `hmul`, `hζ`, `hhalf`: `StrictMonoOn φ (Set.Ioi 0)`; `∀ (x y : ℝ), 1 ≤ x → 1 ≤ y → φ (x * y)
  = φ x + φ y`; `0 < ζ`; `∀ (x : ℝ), 0 < x → φ ((1 / 2) ^ ζ * x) = φ x - 1`
* `hx`: `0 < x`
* `φ`: the function (implicit), with `hφ`: strictly increasing, `hmul`: the property on products,
  `hhalf`: the property at the factor
* `ζ`: the exponent (implicit), with `hζ`: positive
* `x`: a number (implicit), with `hx`: positive

The result is the equation. -/
theorem scale_form {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Set.Ioi 0))
    (hmul : ∀ x y, 1 ≤ x → 1 ≤ y → φ (x * y) = φ x + φ y) {ζ : ℝ} (hζ : 0 < ζ)
    (hhalf : ∀ x, 0 < x → φ ((1 / 2) ^ ζ * x) = φ x - 1) {x : ℝ} (hx : 0 < x) :
    φ x = 1 / ζ * Real.logb 2 x := by
  have two : ∀ t : ℝ, 0 < (2 : ℝ) ^ t := fun t => Real.rpow_pos_of_pos two_pos t
  have hinv : (1 / 2 : ℝ) ^ ζ * 2 ^ ζ = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨-, lin⟩ := halfline_additive_linear (fun t => φ (2 ^ t))
    (fun a _ b _ hab => hφ (two a) (two b) (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hab))
    fun a b ha hb => by
      rw [Real.rpow_add two_pos]
      exact hmul _ _ (Real.one_le_rpow one_le_two ha) (Real.one_le_rpow one_le_two hb)
  have h1 : φ 1 = 0 := by
    have := lin 0 le_rfl
    simpa using this
  have hk : φ (2 ^ (1 : ℝ)) * ζ = 1 := by
    have e1 := hhalf _ (two ζ)
    rw [hinv, h1] at e1
    have e2 := lin ζ hζ.le
    beta_reduce at e2
    linarith
  have big : ∀ x : ℝ, 1 ≤ x → φ x = 1 / ζ * Real.logb 2 x := fun x hx => by
    have e := lin (Real.logb 2 x) (Real.logb_nonneg one_lt_two hx)
    beta_reduce at e
    rw [Real.rpow_logb two_pos (by norm_num) (by linarith)] at e
    rw [e, eq_div_of_mul_eq hζ.ne' hk]
  have down : ∀ (n : ℕ) (x : ℝ), 0 < x → 1 ≤ ((2 : ℝ) ^ ζ) ^ n * x →
      φ x = 1 / ζ * Real.logb 2 x := fun n => by
    induction n with
    | zero => exact fun x _ h => big x (by simpa using h)
    | succ n ih =>
      intro x hx h
      have hx' : 0 < 2 ^ ζ * x := mul_pos (two ζ) hx
      have e1 := ih (2 ^ ζ * x) hx' (by rwa [← mul_assoc, ← pow_succ])
      have e2 := hhalf _ hx'
      rw [← mul_assoc, hinv, one_mul, e1, Real.logb_mul (two ζ).ne' hx.ne',
        Real.logb_rpow two_pos (by norm_num)] at e2
      rw [e2]
      field_simp
      ring
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / x) (Real.one_lt_rpow one_lt_two hζ)
  exact down n x hx (((div_lt_iff₀ hx).1 hn).le)

/-! ### The formula meets the axioms -/

/-- the pairs of the goals of two proper families are proper.

* `hG`, `hG'`: `G.Ok`; `G'.Ok`
* `Ω`, `Ω'`: the outcomes (implicit)
* `G`, `G'`: the goals (implicit), with `hG`, `hG'`: proper

The result is that they are proper. -/
theorem pairs_ok {Ω Ω' : Type} {G : Goals Ω} {G' : Goals Ω'} (hG : G.Ok) (hG' : G'.Ok) :
    (G.prod G').Ok := ⟨fun g => mul_pos (hG.1 g.1) (hG'.1 g.2), fun g ω =>
  ⟨mul_nonneg (hG.2 g.1 ω.1).1 (hG'.2 g.2 ω.2).1,
    mul_at_most_one (hG.2 g.1 ω.1).2 (hG'.2 g.2 ω.2).1 (hG'.2 g.2 ω.2).2⟩⟩

/-- a family that contains to stay has a goal that can be attained.

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hs`: `M.Ok`; `G.HasSure`
* `Ω`: the outcomes, finitely many (implicit)
* `G`: the goals (implicit), with `hs`: to stay is one of them
* `M`: the menu (implicit), with `hM`: its options are probability laws

The result is that some goal can be attained. -/
theorem capable_of_stays [Fintype Ω] {G : Goals Ω} {M : Menu Ω} (hM : M.Ok) (hs : G.HasSure) :
    G.Capable M := by
  obtain ⟨g, hg⟩ := hs
  refine ⟨g, ?_⟩
  rw [show G.util g = fun _ => 1 from funext hg, Menu.best_const hM]
  exact one_pos

/-- the goals attained half as well are proper, and one of them can be attained if one could before.

* `[Fintype Ω]`: `Ω` is finite
* `hG`, `hc`: `G.Ok`; `G.Capable M`
* `Ω`: the outcomes, finitely many (implicit)
* `G`: the goals (implicit), with `hG`: proper
* `M`: the menu (implicit), with `hc`: some goal can be attained

The result is the pair of the two facts. -/
theorem half_ok [Fintype Ω] {G : Goals Ω} (hG : G.Ok) {M : Menu Ω} (hc : G.Capable M) :
    G.half.Ok ∧ G.half.Capable M := by
  refine ⟨⟨hG.1, fun g ω => ⟨mul_nonneg (by norm_num) (hG.2 g ω).1,
    mul_at_most_one (by norm_num) (hG.2 g ω).1 (hG.2 g ω).2⟩⟩, ?_⟩
  obtain ⟨g, hg⟩ := hc
  refine ⟨g, ?_⟩
  show 0 < M.best fun ω => 1 / 2 * G.util g ω
  rw [Menu.best_smul M (by norm_num)]
  exact mul_pos (by norm_num) hg

/-- the count is positive if some goal can be attained.

* `[Fintype Ω]`: `Ω` is finite
* `hG`, `hM`, `h`: `G.Ok`; `M.Ok`; `G.Capable M`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent
* `G`: the goals (implicit), with `hG`: proper
* `M`: the menu (implicit), with `hM`: its options are probability laws, `h`: some goal can be
  attained

The result is the inequality. -/
theorem goalCount_pos_of_capable [Fintype Ω] (ζ : ℝ) {G : Goals Ω} {M : Menu Ω} (hG : G.Ok)
    (hM : M.Ok) (h : G.Capable M) : 0 < goalCount ζ G M := by
  obtain ⟨g, hg⟩ := h
  exact Finset.sum_pos' (fun g _ => mul_nonneg (Real.rpow_nonneg (hG.1 g).le _)
    (Real.rpow_nonneg (Menu.best_nonneg hM fun ω => (hG.2 g ω).1) _))
    ⟨g, Finset.mem_univ g, mul_pos (Real.rpow_pos_of_pos (hG.1 g) _) (Real.rpow_pos_of_pos hg _)⟩

/-- the count of the goals divided by a lot is the count of the goals.

* `[Fintype Ω]`: `Ω` is finite
* `hG`, `hρ`, `hM`: `G.Ok`; `∀ (g : G.Goal), 0 < ρ g ∧ ρ g < 1`; `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent
* `G`: the goals (implicit), with `hG`: proper
* `ρ`: the shares (implicit), with `hρ`: strictly between 0 and 1
* `M`: the menu (implicit), with `hM`: its options are probability laws

The result is the equation. -/
theorem count_split [Fintype Ω] (ζ : ℝ) {G : Goals Ω} (hG : G.Ok) {ρ : G.Goal → ℝ}
    (hρ : ∀ g, 0 < ρ g ∧ ρ g < 1) {M : Menu Ω} (hM : M.Ok) :
    goalCount ζ (G.split ρ) M = goalCount ζ G M := by
  have part : ∀ (r v : ℝ) (u : Ω → ℝ), 0 < r → 0 < v → (∀ ω, 0 ≤ u ω) →
      (r * v) ^ (1 - ζ) * M.best (fun ω => r * u ω) ^ ζ = r * (v ^ (1 - ζ) * M.best u ^ ζ) :=
    fun r v u hr hv hu => by
      rw [Menu.best_smul M hr.le, Real.mul_rpow hr.le hv.le,
        Real.mul_rpow hr.le (Menu.best_nonneg hM hu)]
      have : r ^ (1 - ζ) * r ^ ζ = r := by
        rw [← Real.rpow_add hr, sub_add_cancel, Real.rpow_one]
      calc _ = r ^ (1 - ζ) * r ^ ζ * (v ^ (1 - ζ) * M.best u ^ ζ) := by ring
        _ = _ := by rw [this]
  show ∑ g : G.Goal × Bool, ((if g.2 then ρ g.1 else 1 - ρ g.1) * G.vol g.1) ^ (1 - ζ) *
    M.best (fun ω => (if g.2 then ρ g.1 else 1 - ρ g.1) * G.util g.1 ω) ^ ζ = _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hu := fun ω => (hG.2 g ω).1
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  rw [part _ _ _ (hρ g).1 (hG.1 g) hu, part _ _ _ (sub_pos.2 (hρ g).2) (hG.1 g) hu]
  ring

/-- the count if every goal is attained half as well.

* `[Fintype Ω]`: `Ω` is finite
* `hG`, `hM`: `G.Ok`; `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `ζ`: the exponent
* `G`: the goals (implicit), with `hG`: proper
* `M`: the menu (implicit), with `hM`: its options are probability laws

The result is the equation. -/
theorem count_half [Fintype Ω] (ζ : ℝ) {G : Goals Ω} (hG : G.Ok) {M : Menu Ω} (hM : M.Ok) :
    goalCount ζ G.half M = (1 / 2) ^ ζ * goalCount ζ G M := by
  show ∑ g : G.Goal, G.vol g ^ (1 - ζ) * M.best (fun ω => 1 / 2 * G.util g ω) ^ ζ = _
  rw [goalCount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Menu.best_smul M (by norm_num), Real.mul_rpow (by norm_num)
    (Menu.best_nonneg hM fun ω => (hG.2 g ω).1)]
  ring

/-- **the formula of the note meets the four axioms**, for every `ζ > 0`; so does every metric that
agrees with it on the families of goals of which one can be attained.

* `hζ`: `0 < ζ`
* `h`: `∀ (Ω : Type) [inst : Fintype Ω] (G : Pool.Goals Ω) (M : Pool.Menu Ω), G.Ok → M.Ok →
  G.Capable M → X Ω G M = Pool.goalPower ζ G M`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `X`: the metric (implicit), with `h`: it agrees with `goalPower ζ`

The result is the four axioms. -/
theorem shortList_holds {ζ : ℝ} (hζ : 0 < ζ) {X : GoalMetric}
    (h : ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → M.Ok → G.Capable M →
      X Ω G M = goalPower ζ G M) :
    AxiomContributions X ∧ AxiomProduct X ∧ AxiomSplitGoals X ∧ AxiomHalf X := by
  refine ⟨⟨fun x => 1 / ζ * Real.logb 2 x, fun v c => v ^ (1 - ζ) * c ^ ζ, ?_, fun v hv => ⟨?_, ?_⟩,
    h⟩, ?_, ?_, ?_⟩
  · exact fun a ha b _ hab => mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two ha hab)
      (one_div_pos.2 hζ)
  · exact fun a ha b _ hab => mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.1 hab hζ)
      (Real.rpow_pos_of_pos hv _)
  · beta_reduce
    rw [Real.zero_rpow hζ.ne', mul_zero]
  · intro Ω Ω' _ _ G G' M L hG hG' hs hs' hM hL
    obtain ⟨g, hg⟩ := hs
    obtain ⟨g', hg'⟩ := hs'
    have hPs : (G.prod G').HasSure := ⟨(g, g'), fun ω => by
      show G.util g ω.1 * G'.util g' ω.2 = 1
      rw [hg, hg', one_mul]⟩
    rw [h _ _ _ (pairs_ok hG hG') (hM.prod hL) (capable_of_stays (hM.prod hL) hPs),
      h _ _ _ hG hM (capable_of_stays hM ⟨g, hg⟩), h _ _ _ hG' hL (capable_of_stays hL ⟨g', hg'⟩)]
    exact goals_product ζ Ω Ω' G G' M L hG hG' ⟨g, hg⟩ ⟨g', hg'⟩ hM hL
  · intro Ω _ G ρ M hG hM hc hρ
    have hG' : (G.split ρ).Ok := by
      refine ⟨fun g => ?_, fun g ω => ?_⟩
      · show 0 < (if g.2 then ρ g.1 else 1 - ρ g.1) * G.vol g.1
        split_ifs
        · exact mul_pos (hρ g.1).1 (hG.1 g.1)
        · exact mul_pos (sub_pos.2 (hρ g.1).2) (hG.1 g.1)
      · show 0 ≤ (if g.2 then ρ g.1 else 1 - ρ g.1) * G.util g.1 ω ∧
          (if g.2 then ρ g.1 else 1 - ρ g.1) * G.util g.1 ω ≤ 1
        have hu := hG.2 g.1 ω
        split_ifs
        · exact ⟨mul_nonneg (hρ g.1).1.le hu.1, mul_at_most_one (hρ g.1).2.le hu.1 hu.2⟩
        · exact ⟨mul_nonneg (sub_pos.2 (hρ g.1).2).le hu.1,
            mul_at_most_one (by linarith [(hρ g.1).1]) hu.1 hu.2⟩
    have hc' : (G.split ρ).Capable M := by
      obtain ⟨g, hg⟩ := hc
      refine ⟨(g, true), ?_⟩
      show 0 < M.best fun ω => (if (true : Bool) then ρ g else 1 - ρ g) * G.util g ω
      simp only [ite_true]
      rw [Menu.best_smul M (hρ g).1.le]
      exact mul_pos (hρ g).1 hg
    rw [h _ _ _ hG' hM hc', h _ _ _ hG hM hc, goalPower, goalPower, count_split ζ hG hρ hM]
  · intro Ω _ G M hG hM hc
    obtain ⟨hG', hc'⟩ := half_ok hG hc
    rw [h _ _ _ hG' hM hc', h _ _ _ hG hM hc, goalPower, goalPower, count_half ζ hG hM,
      Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
        (goalCount_pos_of_capable ζ hG hM hc).ne', Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      one_div 2, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    field_simp
    ring

/-! ### The equivalence -/

/-- the count for a table of goals.

* `[Fintype ι]`: `ι` is finite
* `ζ`: the exponent
* `ι`: the names of the goals, finitely many (implicit)
* `v`, `c`: the volumes and the capabilities

The result is the equation. -/
theorem count_table (ζ : ℝ) {ι : Type} [Fintype ι] (v c : ι → ℝ) :
    goalCount ζ (tableGoals v c) sureUnit = ∑ i, v i ^ (1 - ζ) * c i ^ ζ := by
  show ∑ i, v i ^ (1 - ζ) * sureUnit.best (fun _ => c i) ^ ζ = _
  exact Finset.sum_congr rfl fun i _ => by rw [Menu.best_const sureUnit_ok]

/-- every number from 0 on is a count of goals of volume 1 and equal capability.

* `hζ`, `hy`: `0 < ζ`; `0 ≤ y`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `y`: the number (implicit), with `hy`: not negative

The result: a number `n > 0` of goals, and their capability `c`, which is positive if `y` is. -/
theorem exists_count {ζ : ℝ} (hζ : 0 < ζ) {y : ℝ} (hy : 0 ≤ y) :
    ∃ (n : ℕ) (c : ℝ), 0 < n ∧ 0 ≤ c ∧ c ≤ 1 ∧ (n : ℝ) * c ^ ζ = y ∧ (0 < y → 0 < c) := by
  have hn : (0 : ℝ) < (⌈y⌉₊ + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have h1 : y ≤ (⌈y⌉₊ + 1 : ℕ) := (Nat.le_ceil y).trans (by push_cast; linarith)
  have h0 := div_nonneg hy hn.le
  refine ⟨⌈y⌉₊ + 1, (y / (⌈y⌉₊ + 1 : ℕ)) ^ ζ⁻¹, Nat.succ_pos _, Real.rpow_nonneg h0 _,
    Real.rpow_le_one h0 ((div_le_one hn).2 h1) (inv_nonneg.2 hζ.le), ?_, fun h =>
      Real.rpow_pos_of_pos (div_pos h hn) _⟩
  rw [Real.rpow_inv_rpow h0 hζ.ne', mul_div_cancel₀ _ hn.ne']

/-- **the metric tells its exponent**: the formulas for two different `ζ` differ.

* `ζ`, `ζ'`: the exponents (implicit)
* `h`: the formulas agree on the families of goals of which one can be attained

The result is the equality of the exponents. -/
theorem goalPower_inj {ζ ζ' : ℝ}
    (h : ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → M.Ok → G.Capable M →
      goalPower ζ G M = goalPower ζ' G M) : ζ = ζ' := by
  have e := h Unit (tableGoals (fun _ : Bool => 1) fun _ => 1) sureUnit
    ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩ sureUnit_ok
    ⟨true, one_pos.trans_eq (Menu.best_const sureUnit_ok 1).symm⟩
  rw [goalPower, goalPower, count_table, count_table] at e
  simp only [Real.one_rpow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] at e
  exact inv_injective (by simpa using e)

/-- **The four axioms single out the formula of the note**: a metric meets them if and only if it is
`(1/ζ) log₂ ∑_g vol(g)^(1−ζ) cap(g)^ζ`, with exactly one `ζ > 0`, on all families of goals of which
one can be attained.

* `X`: the metric (implicit)

The result is the equivalence. -/
theorem shortList_iff {X : GoalMetric} :
    (AxiomContributions X ∧ AxiomProduct X ∧ AxiomSplitGoals X ∧ AxiomHalf X) ↔
      ∃! ζ : ℝ, 0 < ζ ∧ ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → M.Ok →
        G.Capable M → X Ω G M = goalPower ζ G M := by
  constructor
  · rintro ⟨⟨Φ, ψ, hΦ, h0, hX⟩, hP, hS, hH⟩
    obtain ⟨ha, ζ, hζ, form⟩ := contribution_form h0
      (fun v c d hv h1 h2 h3 h4 => contributions_mul hP hΦ h0 hX hv h1 h2 h3 h4)
      fun v v' hv hv' => contributions_split hS hΦ h0 hX hv hv'
    -- the metric is a function of the count
    have key : ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → M.Ok → G.Capable M →
        X Ω G M = Φ (ψ 1 1 * goalCount ζ G M) := fun Ω _ G M hG hM hc => by
      rw [hX Ω G M hG hM hc, goalCount, Finset.mul_sum]
      exact congrArg Φ (Finset.sum_congr rfl fun g _ => form _ _ (hG.1 g)
        (Menu.best_nonneg hM fun ω => (hG.2 g ω).1) (Menu.best_le_one hM fun ω => (hG.2 g ω).2))
    have scale : ∀ z, 0 < z → Φ (ψ 1 1 * z) = 1 / ζ * Real.logb 2 z := fun z hz =>
      scale_form (φ := fun x => Φ (ψ 1 1 * x))
      (fun a ha' b hb hab => hΦ (mul_pos ha ha') (mul_pos ha hb) (mul_lt_mul_of_pos_left hab ha))
      (fun x y hx hy => by
        -- two tables with a sure goal and the counts `x` and `y`
        obtain ⟨n, c, -, hc, hc', hn, -⟩ := exists_count hζ (sub_nonneg.2 hx)
        obtain ⟨m, d, -, hd, hd', hm, -⟩ := exists_count hζ (sub_nonneg.2 hy)
        have ok : ∀ {n : ℕ} {c : ℝ}, 0 ≤ c → c ≤ 1 → (tableGoals (fun _ : Option (Fin n) => 1)
            fun i => i.elim 1 fun _ => c).Ok := fun {n c} hc hc' =>
          ⟨fun _ => one_pos, fun (i : Option (Fin n)) _ => by
            cases i
            · exact ⟨zero_le_one, le_rfl⟩
            · exact ⟨hc, hc'⟩⟩
        have cnt : ∀ {n : ℕ} {c x : ℝ}, (n : ℝ) * c ^ ζ = x - 1 →
            goalCount ζ (tableGoals (fun _ : Option (Fin n) => 1) fun i => i.elim 1 fun _ => c)
              sureUnit = x := fun {n c x} h => by
          rw [count_table, Fintype.sum_option]
          simp only [Option.elim, Real.one_rpow, one_mul, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, h]
          ring
        have cap : ∀ {n : ℕ} {c : ℝ}, (tableGoals (fun _ : Option (Fin n) => 1)
            fun i => i.elim 1 fun _ => c).Capable sureUnit := fun {n c} =>
          ⟨none, one_pos.trans_eq (Menu.best_const sureUnit_ok 1).symm⟩
        have p := hP Unit Unit _ _ sureUnit sureUnit (ok (n := n) hc hc') (ok (n := m) hd hd')
          ⟨none, fun _ => rfl⟩ ⟨none, fun _ => rfl⟩ sureUnit_ok sureUnit_ok
        have hPs : ((tableGoals (fun _ : Option (Fin n) => 1) fun i => i.elim 1 fun _ => c).prod
            (tableGoals (fun _ : Option (Fin m) => 1) fun i => i.elim 1 fun _ => d)).HasSure :=
          ⟨(none, none), fun _ => one_mul 1⟩
        rw [key _ _ _ (ok hc hc') sureUnit_ok cap, key _ _ _ (ok hd hd') sureUnit_ok cap,
          key _ _ _ (pairs_ok (ok hc hc') (ok hd hd')) (sureUnit_ok.prod sureUnit_ok)
            (capable_of_stays (sureUnit_ok.prod sureUnit_ok) hPs),
          count_prod ζ (ok hc hc') (ok hd hd') sureUnit_ok sureUnit_ok, cnt hn, cnt hm] at p
        exact p) hζ
      (fun x hx => by
        -- a table with the count `x`
        obtain ⟨n, c, hn0, hc, hc', hn, hpos⟩ := exists_count hζ hx.le
        have hG : (tableGoals (fun _ : Fin n => 1) fun _ => c).Ok :=
          ⟨fun _ => one_pos, fun _ _ => ⟨hc, hc'⟩⟩
        have hcap : (tableGoals (fun _ : Fin n => 1) fun _ => c).Capable sureUnit :=
          ⟨⟨0, hn0⟩, (hpos hx).trans_eq (Menu.best_const sureUnit_ok c).symm⟩
        have cnt : goalCount ζ (tableGoals (fun _ : Fin n => 1) fun _ => c) sureUnit = x := by
          rw [count_table]
          simp only [Real.one_rpow, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, hn]
        have p := hH Unit _ sureUnit hG sureUnit_ok hcap
        obtain ⟨hG', hcap'⟩ := half_ok hG hcap
        rw [key _ _ _ hG' sureUnit_ok hcap', count_half ζ hG sureUnit_ok,
          key _ _ _ hG sureUnit_ok hcap, cnt] at p
        exact p) hz
    have main : ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → M.Ok →
        G.Capable M → X Ω G M = goalPower ζ G M := fun Ω _ G M hG hM hc =>
      (key Ω G M hG hM hc).trans (scale _ (goalCount_pos_of_capable ζ hG hM hc))
    exact ⟨ζ, ⟨hζ, main⟩, fun ζ' h' => goalPower_inj fun Ω _ G M hG hM hc =>
      (h'.2 Ω G M hG hM hc).symm.trans (main Ω G M hG hM hc)⟩
  · rintro ⟨ζ, ⟨hζ, h⟩, -⟩
    exact shortList_holds hζ h

end SafeAgents.Pool
