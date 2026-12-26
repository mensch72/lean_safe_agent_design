import Trial.AxiomPool.Rounds

/-!
# The pool of axioms: waiting (trial, for review)

Axioms on what happens to the power of one person if everything comes later. The wait can be written
in two ways: the time until the first waypoints grows (`Tree.delay`), or the wait is a move of its
own, which ends at a waypoint (`Tree.pass`). In the published note every move ends at a waypoint; so
the first way describes the wait as a part of the move that follows.

* `AxiomImpatient`: **if everything comes later, there is strictly less power.**
* `AxiomDelayOrder`: **a common wait does not change which of two situations has more power.**
* `AxiomDelayShift`: it changes the power of all situations by the same amount.
* `AxiomCutRound`: **a stretch in which nothing is decided may be described as an event of its
  own**: only the total time counts (`Timeline`).

**Verdicts** for the metric of the published note over several rounds, `Tree.power ζ r` with
`ζ > 0`:

| Axiom | the wait is a part of the next move | the wait is a move of its own |
|---|---|---|
| `AxiomImpatient` | holds exactly for `r > 0` | fails |
| `AxiomDelayOrder` | holds | holds |
| `AxiomDelayShift` | holds exactly for `r = 0` | fails |
| `AxiomCutRound` | holds | fails |

`powerBy_delayOrder_iff`: if the discount factor `D d` of a time `d` is any positive function, the
order is kept exactly if `D (δ + a) D b = D (δ + b) D a`; this holds for `e^(−r d)` and fails for
`1/(1 + d)`. A discount for each event instead of each unit of time fails `AxiomCutRound`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Tree.countBy`, `Tree.powerBy`, `Timeline` and its three metrics, the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

/-! ### Less power if everything comes later -/

/-- **If everything comes later, there is strictly less power.**

* `op`: how the wait is written: `Tree.delay` (a part of the next move) or `Tree.pass v` (a move of
  its own, which ends at a waypoint of volume `v`)
* `X`: the power of a tree

The axiom quantifies over the tree `T`, which has at least one round, and the wait `δ > 0`. The
result is a proposition. -/
def AxiomImpatient (op : ℝ → Tree → Tree) (X : Tree → ℝ) : Prop := ∀ (T : Tree) (δ : ℝ), T.Ok →
  T ≠ .stop → 0 < δ → X (op δ T) < X T

/-- **the note's metric meets it exactly if later goals count less**, if the wait is a part of the
next move.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting

The result is the equivalence with `r > 0`. -/
theorem note_impatient_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomImpatient Tree.delay (Tree.power ζ r) ↔ 0 < r := by
  constructor
  · intro H
    by_contra hr
    have k : (Tree.stop.pass 1 0).Ok := Tree.Ok.pass (T := .stop) trivial one_pos le_rfl
    have hn : Tree.stop.pass 1 0 ≠ .stop := fun h => by cases h
    have h := (Tree.power_lt_iff hζ r (k.delay zero_le_one) k).1 (H _ 1 k hn one_pos)
    have h1 := Tree.one_lt_count ζ r k hn
    have h2 : 1 ≤ expFactor r 1 ^ ζ :=
      Real.one_le_rpow (Real.one_le_exp (by linarith [not_lt.1 hr])) hζ.le
    rw [Tree.count_delay ζ r 1 k] at h
    nlinarith
  · intro hr T δ hT h hδ
    refine (Tree.power_lt_iff hζ r (hT.delay hδ.le) hT).2 ?_
    have h1 := Tree.one_lt_count ζ r hT h
    have h2 : expFactor r δ ^ ζ < 1 := Real.rpow_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hr hδ))) hζ
    rw [Tree.count_delay ζ r δ hT]
    nlinarith

/-- **a wait that ends at a waypoint of its own fails it**, whatever the volume of this waypoint and
the rate: after a short wait the further waypoint counts for at least as much as the wait costs.

* `hζ`, `hv`: `0 < ζ`; `0 < v`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting
* `v`: the volume of the waypoint at the end of the wait, with `hv`: positive

The result is the negation of the axiom. -/
theorem not_pass_impatient {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {v : ℝ} (hv : 0 < v) :
    ¬ AxiomImpatient (Tree.pass v) (Tree.power ζ r) := fun H => by
  have ha : 0 < v ^ (1 - ζ) := Real.rpow_pos_of_pos hv _
  have k : (Tree.stop.pass v 0).Ok := Tree.Ok.pass (T := .stop) trivial hv le_rfl
  obtain ⟨δ, hδ, h1⟩ : ∃ δ, 0 < δ ∧ 1 ≤ expFactor r δ ^ ζ * (1 + v ^ (1 - ζ)) := by
    rcases le_or_gt r 0 with hr | hr
    · have h2 : 1 ≤ expFactor r 1 ^ ζ := Real.one_le_rpow (Real.one_le_exp (by linarith)) hζ.le
      exact ⟨1, one_pos, by nlinarith⟩
    · refine ⟨Real.log (1 + v ^ (1 - ζ)) / (r * ζ),
        div_pos (Real.log_pos (by linarith)) (mul_pos hr hζ), ?_⟩
      have e : expFactor r (Real.log (1 + v ^ (1 - ζ)) / (r * ζ)) ^ ζ = (1 + v ^ (1 - ζ))⁻¹ := by
        rw [expFactor, ← Real.exp_mul, show -(r * (Real.log (1 + v ^ (1 - ζ)) / (r * ζ))) * ζ
          = -Real.log (1 + v ^ (1 - ζ)) by field_simp, Real.exp_neg, Real.exp_log (by linarith)]
      rw [e, inv_mul_cancel₀ (by linarith)]
  have h := (Tree.power_lt_iff hζ r (k.pass hv hδ.le) k).1
    (H _ δ k (fun h => by cases h) hδ)
  rw [Tree.count_pass, Tree.count_pass, Tree.count, expFactor_zero, Real.one_rpow, mul_one,
    mul_one] at h
  nlinarith

/-! ### The order after a common wait -/

/-- **A common wait does not change which of two situations has more power.**

* `op`: how the wait is written: `Tree.delay` or `Tree.pass v`, see `AxiomImpatient`
* `X`: the power of a tree

The axiom quantifies over the two trees and the wait `δ`, which is not negative. The result is a
proposition. -/
def AxiomDelayOrder (op : ℝ → Tree → Tree) (X : Tree → ℝ) : Prop := ∀ (T T' : Tree) (δ : ℝ), T.Ok →
  T'.Ok → 0 ≤ δ → (X (op δ T) ≤ X (op δ T') ↔ X T ≤ X T')

/-- **A common wait changes the power of all situations by the same amount.**

* `op`: how the wait is written: `Tree.delay` or `Tree.pass v`, see `AxiomImpatient`
* `X`: the power of a tree

The axiom quantifies over the wait `δ`, which is not negative, asks for the amount `c`, and
quantifies then over the trees with at least one round. The result is a proposition. -/
def AxiomDelayShift (op : ℝ → Tree → Tree) (X : Tree → ℝ) : Prop := ∀ δ : ℝ, 0 ≤ δ → ∃ c : ℝ,
  ∀ T : Tree, T.Ok → T ≠ .stop → X (op δ T) = X T - c

/-- **the note's metric keeps the order**, however the wait is written: the count after the wait is
an increasing function of the count before it.

* `hζ`, `hv`: `0 < ζ`; `0 < v`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting
* `v`: the volume of the waypoint at the end of the wait, with `hv`: positive

The result is the conjunction of the axiom for the two ways. -/
theorem note_delayOrder {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {v : ℝ} (hv : 0 < v) :
    AxiomDelayOrder Tree.delay (Tree.power ζ r) ∧
      AxiomDelayOrder (Tree.pass v) (Tree.power ζ r) := by
  have hk : ∀ δ, 0 < expFactor r δ ^ ζ := fun δ => Real.rpow_pos_of_pos (Real.exp_pos _) _
  constructor
  · intro T T' δ hT hT' hδ
    rw [Tree.power_le_iff hζ r (hT.delay hδ) (hT'.delay hδ), Tree.power_le_iff hζ r hT hT',
      Tree.count_delay ζ r δ hT, Tree.count_delay ζ r δ hT', add_le_add_iff_left,
      mul_le_mul_iff_right₀ (hk δ), sub_le_sub_iff_right]
  · intro T T' δ hT hT' hδ
    rw [Tree.power_le_iff hζ r (hT.pass hv hδ) (hT'.pass hv hδ), Tree.power_le_iff hζ r hT hT',
      Tree.count_pass, Tree.count_pass, add_le_add_iff_left,
      mul_le_mul_iff_right₀ (mul_pos (Real.rpow_pos_of_pos hv _) (hk δ))]

/-- if a change of two trees shifts their powers by the same amount, it multiplies their counts by
the same number.

* `hζ`, `hT`, `hT'`, `hS`: `0 < ζ`; `T.Ok`; `T'.Ok`; `S.Ok`
* `hS'`, `h`, `h'`: `S'.Ok`; `Pool.Tree.power ζ r S = Pool.Tree.power ζ r T - c`; `Pool.Tree.power ζ
  r S' = Pool.Tree.power ζ r T' - c`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting
* `T`, `T'`: the two trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time
* `S`, `S'`: the changed ones, with `hS`, `hS'`: the same properties
* `c`: the amount, with `h`, `h'`: the powers are shifted by it

The result is the equation between the products of the counts. -/
theorem counts_of_shift {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T T' S S' : Tree} (hT : T.Ok) (hT' : T'.Ok)
    (hS : S.Ok) (hS' : S'.Ok) {c : ℝ} (h : S.power ζ r = T.power ζ r - c)
    (h' : S'.power ζ r = T'.power ζ r - c) :
    S.count ζ r * T'.count ζ r = S'.count ζ r * T.count ζ r := by
  have p := fun (U : Tree) (hU : U.Ok) => Tree.count_pos ζ r hU
  have e : 1 / ζ * Real.logb 2 (S.count ζ r * T'.count ζ r)
      = 1 / ζ * Real.logb 2 (S'.count ζ r * T.count ζ r) := by
    rw [Real.logb_mul (p S hS).ne' (p T' hT').ne', Real.logb_mul (p S' hS').ne' (p T hT).ne',
      mul_add, mul_add]
    simp only [Tree.power] at h h'
    linarith
  exact Real.logb_injOn_pos one_lt_two (mul_pos (p S hS) (p T' hT')) (mul_pos (p S' hS') (p T hT))
    (mul_left_cancel₀ (one_div_ne_zero hζ.ne') e)

/-- **the note's metric shifts all powers by the same amount exactly if it does not discount**; a
wait that ends at a waypoint of its own never does. The two situations are a hall with one door and
a hall with two.

* `hζ`, `hv`: `0 < ζ`; `0 < v`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting
* `v`: the volume of the waypoint at the end of the wait, with `hv`: positive

The result is the equivalence for the one way and the negation for the other. -/
theorem note_delayShift {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {v : ℝ} (hv : 0 < v) :
    (AxiomDelayShift Tree.delay (Tree.power ζ r) ↔ r = 0) ∧
      ¬ AxiomDelayShift (Tree.pass v) (Tree.power ζ r) := by
  have k1 : (Tree.hall Unit 0).Ok := Tree.ok_hall Unit le_rfl
  have k2 : (Tree.hall Bool 0).Ok := Tree.ok_hall Bool le_rfl
  have c1 : (Tree.hall Unit 0).count ζ r = 2 := by
    rw [Tree.count_hall, expFactor_zero]; norm_num
  have c2 : (Tree.hall Bool 0).count ζ r = 3 := by
    rw [Tree.count_hall, expFactor_zero]; norm_num
  refine ⟨⟨fun H => ?_, fun hr δ hδ => ⟨0, fun T hT _ => ?_⟩⟩, fun H => ?_⟩
  · obtain ⟨c, h⟩ := H 1 zero_le_one
    have e := counts_of_shift hζ r k1 k2 (k1.delay zero_le_one) (k2.delay zero_le_one)
      (h _ k1 fun h => by cases h) (h _ k2 fun h => by cases h)
    rw [Tree.count_delay ζ r 1 k1, Tree.count_delay ζ r 1 k2, c1, c2] at e
    have e1 : expFactor r 1 ^ ζ = 1 := by linarith
    rw [expFactor, ← Real.exp_mul, Real.exp_eq_one_iff] at e1
    have e2 : r * ζ = 0 := by linarith
    exact (mul_eq_zero.1 e2).resolve_right hζ.ne'
  · subst hr
    rw [sub_zero, Tree.power_eq_iff hζ 0 (hT.delay hδ) hT, Tree.count_delay ζ 0 δ hT]
    simp [expFactor]
  · obtain ⟨c, h⟩ := H 1 zero_le_one
    have e := counts_of_shift hζ r k1 k2 (k1.pass hv zero_le_one) (k2.pass hv zero_le_one)
      (h _ k1 fun h => by cases h) (h _ k2 fun h => by cases h)
    rw [Tree.count_pass, Tree.count_pass, c1, c2] at e
    linarith

/-! ### Other ways to discount -/

namespace Tree

/-- **the note's count with another discount factor of time.**

* `D`: the discount factor of each time
* `ζ`: the exponent
* the last argument: the tree

The result is a real number; with `D d = e^(−r d)` it is `Tree.count ζ r` (`countBy_exp`). -/
noncomputable def countBy (D : ℝ → ℝ) (ζ : ℝ) : Tree → ℝ
  | .stop => 1
  | @round _ _ M w d next =>
    1 + ∑ y, w y ^ (1 - ζ) * (D (d y) * M.reach y) ^ ζ * (next y).countBy D ζ

/-- **the note's metric with another discount factor of time**, in bits.

* `D`: the discount factor of each time
* `ζ`: the exponent
* `T`: the tree

The result is a real number. -/
noncomputable def powerBy (D : ℝ → ℝ) (ζ : ℝ) (T : Tree) : ℝ := 1 / ζ * Real.logb 2 (T.countBy D ζ)

/-- with the discount factor of the note it is the note's metric.

* `r`: the rate of discounting
* `ζ`: the exponent
* `T`: the tree

The result is the pair of equations for the count and the power. -/
theorem countBy_exp (r ζ : ℝ) (T : Tree) :
    T.countBy (expFactor r) ζ = T.count ζ r ∧ T.powerBy (expFactor r) ζ = T.power ζ r := by
  have h : T.countBy (expFactor r) ζ = T.count ζ r := by
    induction T with
    | stop => rfl
    | round Y M w d next ih => simp only [countBy, count, ih]
  exact ⟨h, by rw [powerBy, power, h]⟩

variable {D : ℝ → ℝ} (hD : ∀ a, 0 ≤ a → 0 < D a) (ζ : ℝ)

include hD in
/-- the count is at least 1.

* `hD`, `hT`: `∀ (a : ℝ), 0 ≤ a → 0 < D a`; `T.Ok`
* `D`: the discount factor (implicit), with `hD`: positive
* `ζ`: the exponent
* `T`: the tree, with `hT`: probability laws, positive volumes, no negative time

The result is the inequality. -/
theorem one_le_countBy {T : Tree} (hT : T.Ok) : 1 ≤ T.countBy D ζ := by
  induction T with
  | stop => exact le_rfl
  | round Y M w d next ih =>
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _ => mul_nonneg (mul_nonneg
      (Real.rpow_nonneg (hT.2.1 y).le _) (Real.rpow_nonneg (mul_nonneg (hD _ (hT.2.2.1 y)).le
        (Menu.reach_nonneg hT.1 y)) _)) (zero_le_one.trans (ih y (hT.2.2.2 y))))

include hD in
/-- the power ranks trees as the count does.

* `hD`, `hζ`, `hT`, `hT'`: `∀ (a : ℝ), 0 ≤ a → 0 < D a`; `0 < ζ`; `T.Ok`; `T'.Ok`
* `D`: the discount factor (implicit), with `hD`: positive
* `ζ`: the exponent, with `hζ`: positive
* `T`, `T'`: the trees, with `hT`, `hT'`: probability laws, positive volumes, no negative time

The result is the equivalence. -/
theorem powerBy_le_iff (hζ : 0 < ζ) {T T' : Tree} (hT : T.Ok) (hT' : T'.Ok) :
    T.powerBy D ζ ≤ T'.powerBy D ζ ↔ T.countBy D ζ ≤ T'.countBy D ζ := by
  rw [powerBy, powerBy, mul_le_mul_iff_right₀ (one_div_pos.2 hζ), Real.logb_le_logb one_lt_two
    (one_pos.trans_le (one_le_countBy hD ζ hT)) (one_pos.trans_le (one_le_countBy hD ζ hT'))]

end Tree

/-- **which ways to discount keep the order**: with a positive discount factor `D d` of the time
`d`, a common wait keeps the order of all situations exactly if it makes a goal at each time less
valuable by the same factor.

* `hD`, `hζ`, `h1`: `∀ (a : ℝ), 0 ≤ a → 0 < D a`; `0 < ζ`; `ζ ≠ 1`
* `D`: the discount factor, with `hD`: positive
* `ζ`: the exponent, with `hζ`: positive, and `h1`: not 1

The result is the equivalence. -/
theorem powerBy_delayOrder_iff {D : ℝ → ℝ} (hD : ∀ a, 0 ≤ a → 0 < D a) {ζ : ℝ} (hζ : 0 < ζ)
    (h1 : ζ ≠ 1) : AxiomDelayOrder Tree.delay (Tree.powerBy D ζ) ↔
      ∀ a b δ, 0 ≤ a → 0 ≤ b → 0 ≤ δ → D (δ + a) * D b = D (δ + b) * D a := by
  have hc : ∀ v a : ℝ, 0 ≤ a → (Tree.stop.pass v a).countBy D ζ = 1 + v ^ (1 - ζ) * D a ^ ζ :=
    fun v a _ => by
      show 1 + ∑ y : Unit, v ^ (1 - ζ) * (D a * only.reach y) ^ ζ * 1 = _
      rw [Fintype.sum_unique, only_spec.2, mul_one, mul_one]
  constructor
  · intro H a b δ ha hb hδ
    have hq : 0 < D a / D b := div_pos (hD a ha) (hD b hb)
    have hv : 0 < (D a / D b) ^ (ζ / (1 - ζ)) := Real.rpow_pos_of_pos hq _
    have hw : ((D a / D b) ^ (ζ / (1 - ζ))) ^ (1 - ζ) = (D a / D b) ^ ζ := by
      rw [← Real.rpow_mul hq.le, div_mul_cancel₀ ζ (sub_ne_zero.2 h1.symm)]
    have k1 : (Tree.stop.pass 1 a).Ok := Tree.Ok.pass (T := .stop) trivial one_pos ha
    have k2 : (Tree.stop.pass ((D a / D b) ^ (ζ / (1 - ζ))) b).Ok :=
      Tree.Ok.pass (T := .stop) trivial hv hb
    have e : (Tree.stop.pass 1 a).countBy D ζ
        = (Tree.stop.pass ((D a / D b) ^ (ζ / (1 - ζ))) b).countBy D ζ := by
      rw [hc _ _ ha, hc _ _ hb, hw, Real.one_rpow, one_mul,
        ← Real.mul_rpow hq.le (hD b hb).le, div_mul_cancel₀ _ (hD b hb).ne']
    have hle := fun (T T' : Tree) (hT : T.Ok) (hT' : T'.Ok) =>
      (Tree.powerBy_le_iff hD ζ hζ (hT.delay hδ) (hT'.delay hδ)).symm.trans
        ((H T T' δ hT hT' hδ).trans (Tree.powerBy_le_iff hD ζ hζ hT hT'))
    have e' : (Tree.stop.pass 1 (δ + a)).countBy D ζ
        = (Tree.stop.pass ((D a / D b) ^ (ζ / (1 - ζ))) (δ + b)).countBy D ζ :=
      le_antisymm ((hle _ _ k1 k2).2 e.le) ((hle _ _ k2 k1).2 e.ge)
    have pa := hD _ (add_nonneg hδ ha)
    have pb := hD _ (add_nonneg hδ hb)
    rw [hc _ _ (add_nonneg hδ ha), hc _ _ (add_nonneg hδ hb), hw, Real.one_rpow, one_mul,
      ← Real.mul_rpow hq.le pb.le, add_right_inj,
      Real.rpow_left_inj pa.le (mul_pos hq pb).le hζ.ne'] at e'
    rw [e', mul_right_comm, div_mul_cancel₀ _ (hD b hb).ne', mul_comm]
  · intro H T T' δ hT hT' hδ
    have hk : 0 < (D δ / D 0) ^ ζ := Real.rpow_pos_of_pos (div_pos (hD δ hδ) (hD 0 le_rfl)) _
    have e : ∀ T : Tree, T.Ok →
        (T.delay δ).countBy D ζ = 1 + (D δ / D 0) ^ ζ * (T.countBy D ζ - 1) := fun T hT => by
      cases T with
      | stop => simp [Tree.delay, Tree.countBy]
      | round Y M w d next =>
        rw [Tree.delay, Tree.countBy, Tree.countBy, add_sub_cancel_left, Finset.mul_sum]
        refine congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_)
        have h0 := hD 0 le_rfl
        have h2 : D (δ + d y) = D δ / D 0 * D (d y) := by
          have h3 := H (d y) 0 δ (hT.2.2.1 y) le_rfl hδ
          rw [add_zero] at h3
          field_simp
          exact h3
        rw [h2, mul_assoc (D δ / D 0), Real.mul_rpow (div_pos (hD δ hδ) h0).le
          (mul_nonneg (hD _ (hT.2.2.1 y)).le (Menu.reach_nonneg hT.1 y))]
        ring
    rw [Tree.powerBy_le_iff hD ζ hζ (hT.delay hδ) (hT'.delay hδ),
      Tree.powerBy_le_iff hD ζ hζ hT hT', e T hT, e T' hT', add_le_add_iff_left,
      mul_le_mul_iff_right₀ hk, sub_le_sub_iff_right]

/-- **the discount factor `1/(1 + d)` fails it**: a goal that comes at once loses half of its value
by a wait of 1, a goal at the time 1 only a third.

* `hζ`, `h1`: `0 < ζ`; `ζ ≠ 1`
* `ζ`: the exponent, with `hζ`: positive, and `h1`: not 1

The result is the negation of the axiom. -/
theorem not_hyperbolic_delayOrder {ζ : ℝ} (hζ : 0 < ζ) (h1 : ζ ≠ 1) :
    ¬ AxiomDelayOrder Tree.delay (Tree.powerBy (fun d => 1 / (1 + d)) ζ) := fun H => by
  have h := (powerBy_delayOrder_iff (fun a ha => one_div_pos.2 (by linarith)) hζ h1).1 H 0 1 1
    le_rfl zero_le_one zero_le_one
  norm_num at h

/-! ### A stretch in which nothing is decided -/

/-- **A tree in which a stretch where nothing is decided may stand as an event of its own.** -/
inductive Timeline : Type 1
  /-- the end: nothing comes any more -/
  | stop : Timeline
  /-- a stretch in which nothing is chosen and nothing is random.

  * `δ`: its length
  * `L`: how it goes on -/
  | wait (δ : ℝ) (L : Timeline) : Timeline
  /-- one round, as in `Tree`.

  * `[Fintype Y]`: `Y` is finite
  * `Y`: the waypoints that can come next, finitely many
  * `M`: the menu
  * `w`: the volume of each waypoint
  * `d`: the time until each waypoint
  * `next`: how it goes on after each waypoint -/
  | round (Y : Type) [Fintype Y] (M : Menu Y) (w d : Y → ℝ) (next : Y → Timeline) : Timeline

namespace Timeline

/-- **each wait as a part of the move that follows**: it ends at no waypoint.

The argument is the timeline; the result is a tree. -/
def moves : Timeline → Tree
  | .stop => .stop
  | .wait δ L => L.moves.delay δ
  | @round Y _ M w d next => @Tree.round Y _ M w d fun y => (next y).moves

/-- **each wait as a move of its own**, which ends at a waypoint.

* `v`: the volume of these waypoints
* the last argument: the timeline

The result is a tree. -/
noncomputable def marked (v : ℝ) : Timeline → Tree
  | .stop => .stop
  | .wait δ L => (L.marked v).pass v δ
  | @round Y _ M w d next => @Tree.round Y _ M w d fun y => (next y).marked v

/-- **the note's count with a discount for each event** instead of each unit of time: every wait and
every round multiplies the capability of all later goals by the same factor.

* `γ`: the factor
* `ζ`: the exponent
* the last argument: the timeline

The result is a real number. -/
noncomputable def eventCount (γ ζ : ℝ) : Timeline → ℝ
  | .stop => 1
  | .wait _ L => 1 + γ ^ ζ * (L.eventCount γ ζ - 1)
  | @round _ _ M w _ next =>
    1 + ∑ y, w y ^ (1 - ζ) * (γ * M.reach y) ^ ζ * (next y).eventCount γ ζ

end Timeline

/-- **A stretch in which nothing is decided may be described as an event of its own**: if a round is
described as a wait and then the round with the rest of its time, power stays the same.

* `X`: the power of a timeline

The axiom quantifies over the length `δ` of the stretch and the round `Y`, `M`, `w`, `d`, `next`.
The result is a proposition. -/
def AxiomCutRound (X : Timeline → ℝ) : Prop := ∀ (δ : ℝ) (Y : Type) [Fintype Y] (M : Menu Y)
  (w d : Y → ℝ) (next : Y → Timeline), 0 ≤ δ → (Timeline.round Y M w d next).moves.Ok →
    X (.wait δ (.round Y M w d next)) = X (.round Y M w (fun y => δ + d y) next)

/-- **the note's metric meets it, if the stretch is a part of the move that follows**: it reads only
the total time of a move.

* `ζ`, `r`: the exponent and the rate of discounting

The result is the axiom. -/
theorem note_cutRound (ζ r : ℝ) : AxiomCutRound fun L => L.moves.power ζ r :=
  fun _ _ _ _ _ _ _ _ _ => rfl

/-- **if the stretch ends at a waypoint of its own, the note's metric fails it**, whatever the
volume of this waypoint. The round is a hall with one door or with two.

* `hζ`, `hv`: `0 < ζ`; `0 < v`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the rate of discounting
* `v`: the volume of the waypoint at the end of the stretch, with `hv`: positive

The result is the negation of the axiom. -/
theorem not_marked_cutRound {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {v : ℝ} (hv : 0 < v) :
    ¬ AxiomCutRound fun L => (L.marked v).power ζ r := fun H => by
  have k : 0 < expFactor r 1 ^ ζ := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have h : ∀ (Y : Type) [Fintype Y] [Nonempty Y],
      v ^ (1 - ζ) * (1 + Fintype.card Y) = Fintype.card Y := fun Y _ _ => by
    have hY : (Tree.hall Y 0).Ok := Tree.ok_hall Y le_rfl
    have e : ((Tree.hall Y 0).pass v 1).power ζ r = ((Tree.hall Y 0).delay 1).power ζ r :=
      H 1 Y (doors Y) (fun _ => 1) (fun _ => 0) (fun _ => .stop) zero_le_one hY
    rw [Tree.power_eq_iff hζ r (hY.pass hv zero_le_one) (hY.delay zero_le_one), Tree.count_pass,
      Tree.count_delay ζ r 1 hY, Tree.count_hall, expFactor_zero, Real.one_rpow] at e
    refine mul_left_cancel₀ k.ne' ?_
    linarith
  have h1 := h Unit
  have h2 := h Bool
  norm_num at h1 h2
  linarith

/-- **a discount for each event fails it**: the described stretch costs one more factor.

* `hζ`, `h0`, `h1`: `0 < ζ`; `0 < γ`; `γ < 1`
* `ζ`: the exponent, with `hζ`: positive
* `γ`: the factor, with `h0`, `h1`: between 0 and 1

The result is the negation of the axiom. -/
theorem not_eventCount_cutRound {ζ : ℝ} (hζ : 0 < ζ) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    ¬ AxiomCutRound fun L => 1 / ζ * Real.logb 2 (L.eventCount γ ζ) := fun H => by
  have k : 0 < γ ^ ζ := Real.rpow_pos_of_pos h0 _
  have k1 : γ ^ ζ < 1 := Real.rpow_lt_one h0.le h1 hζ
  have h := H 1 Unit only (fun _ => 1) (fun _ => 0) (fun _ => .stop) zero_le_one
    (Tree.Ok.pass (T := .stop) trivial one_pos le_rfl)
  have e : ∀ δ : ℝ, (Timeline.round Unit only (fun _ => 1) (fun _ => δ)
      fun _ => .stop).eventCount γ ζ = 1 + γ ^ ζ := fun δ => by
    show 1 + ∑ y : Unit, (1 : ℝ) ^ (1 - ζ) * (γ * only.reach y) ^ ζ * 1 = _
    rw [Fintype.sum_unique, only_spec.2, Real.one_rpow, one_mul, mul_one, mul_one]
  beta_reduce at h
  rw [Timeline.eventCount, e, e, add_sub_cancel_left] at h
  have h2 : 1 + γ ^ ζ * γ ^ ζ = 1 + γ ^ ζ := Real.logb_injOn_pos one_lt_two
    (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))
    (mul_left_cancel₀ (one_div_ne_zero hζ.ne') h)
  nlinarith

end Pool

end SafeAgents
