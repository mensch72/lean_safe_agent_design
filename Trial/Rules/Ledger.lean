import SafeAgents.Models.Basics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Help that keeps a record of what each person has got

The robot helps several persons in a row of choices. In each choice there is a lot over the actions,
for example the lot that decides whom the robot serves, and each action gives each person a gain
between `0` and `G` (`Offer`). If the robot draws this lot in every choice, each person gets on
average the mean of the lot. But in a single play somebody can have bad luck. This file shows that
no lot has to be drawn. The robot can keep a record: for each person what the lots would have given
on average (`due`), and what the person has really got (`got`).

* `ledger lam θ`: the way to help with this record. In each choice it takes an action after which
  `lack lam θ due got = ∑_j exp(lam · (θ due_j − got_j))` is least. The number `lam` says how
  strongly a lack counts, and `θ` which part of what is due is to be reached.
* `ledger_share`: in every play each of the `N` persons gets at least `θ due_j − G ln N / (2(1−θ))`,
  for every number `θ < 1` and with `lam = 2(1−θ)/G`.
* `ledger_loss`: for plays of at most `n` choices there is a `lam` with which, for `θ = 1`, nobody
  gets less than `due_j − G √(n ln N / 2)`.
* `ledger_alone`: if in each choice a lot with the chances `w_j` decides whom the robot serves,
  person `j` gets in every play at least the part `θ w_j` of what they would get on average if the
  robot served them alone in each of these choices, up to the same constant.

The offers may depend in any way on what has happened before. Then `due` is the mean of the lots in
the choices that have really come about. The proof replaces the lot in each choice by the action
that keeps the mean of the lack small. This method is known from algorithms (Raghavan 1988). What
one choice adds is bounded by Hoeffding's lemma (`exp_mean_le_eighth`).

`LedgerLimits.lean` shows that the order `√n` of the loss cannot be avoided without a lot, and
`LedgerMany.lean` that it has to grow like `√(n log N)` with the number of persons.
`LedgerSoft.lean` has a version with probabilities. `LedgerEven.lean` compares this way with ways
that keep the totals of all persons close to each other.
-/

namespace SafeAgents.Ledger

open Finset

variable {A P : Type}

/-- **what the robot can do in one choice.** There is a lot over the actions, and each action gives
each person a gain.

* `A`: the robot's actions
* `P`: the persons

The result is a type. -/
structure Offer (A P : Type) where
  /-- the chance of each action in the lot -/
  lot : A → ℝ
  /-- `gain a j`: what the action `a` gives person `j` -/
  gain : A → P → ℝ

/-- what a person gets on average if the lot is drawn.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `o`: the offer
* `j`: the person

The result is a number. -/
def Offer.mean [Fintype A] (o : Offer A P) (j : P) : ℝ := ∑ a, o.lot a * o.gain a j

/-- the chances of the lot add up to 1, and all gains lie between `0` and `G`.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `o`: the offer
* `G`: the greatest gain in one choice

The result is a statement on the offer. -/
structure Offer.Within [Fintype A] (o : Offer A P) (G : ℝ) : Prop where
  /-- the chances of the lot are not negative and add up to 1 -/
  law : IsLaw o.lot
  /-- no action takes anything away -/
  nonneg : ∀ a j, 0 ≤ o.gain a j
  /-- no gain is greater than `G` -/
  le : ∀ a j, o.gain a j ≤ G

/-- **what a person has got so far**, if the robot helps in the way `w`. The way is given the list
of all offers, with the present one first, and says which action the robot takes.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `w`: the way to help

The result is the sum of the gains of this person. -/
def got (w : List (Offer A P) → A) : List (Offer A P) → P → ℝ
  | [], _ => 0
  | o :: l, j => got w l j + o.gain (w (o :: l)) j

/-- **what is due to a person**: the sum of what the lots of the choices so far give this person on
average.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions

The result is a number. -/
def due [Fintype A] : List (Offer A P) → P → ℝ
  | [], _ => 0
  | o :: l, j => due l j + o.mean j

/-- one choice and one person: if an action is drawn by the lot, the mean of `exp(2(1−θ)/G · (θ m −
X))` is at most 1. Here `X` is the gain and `m` its mean.

* `A`: the robot's actions (implicit)
* `[Fintype A]`: finitely many actions
* `p`: the lot (implicit)
* `X`: the gain of this person for each action (implicit)
* `hp`: `IsLaw p`
* `G`: the greatest gain in one choice (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `hG`: `0 < G`
* `h1`: `θ ≤ 1`
* `hX`: `∀ (a : A), 0 ≤ X a`
* `hX'`: `∀ (a : A), X a ≤ G`

The result is the inequality. -/
theorem exp_mean_le [Fintype A] {p X : A → ℝ} (hp : IsLaw p) {G θ : ℝ} (hG : 0 < G)
    (h1 : θ ≤ 1) (hX : ∀ a, 0 ≤ X a) (hX' : ∀ a, X a ≤ G) :
    ∑ a, p a * Real.exp (2 * (1 - θ) / G * (θ * ∑ b, p b * X b - X a)) ≤ 1 := by
  set x := 2 * (1 - θ) with hx
  set m := ∑ b, p b * X b with hm
  set κ := 1 - Real.exp (-x) with hκ
  have x0 : 0 ≤ x := by linarith
  have m0 : 0 ≤ m := sum_nonneg fun a _ => mul_nonneg (hp.1 a) (hX a)
  clear_value m
  have k1 : x * θ ≤ κ := by
    have e1 := Real.quadratic_le_exp_of_nonneg x0
    have e2 : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have e3 : 0 ≤ 1 - x + x ^ 2 / 2 := by nlinarith [sq_nonneg (x - 1)]
    have e4 : 1 ≤ (1 - x + x ^ 2 / 2) * Real.exp x := by
      have := mul_le_mul_of_nonneg_left e1 e3
      nlinarith [sq_nonneg (x ^ 2)]
    have e5 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_left e4 (Real.exp_pos (-x)).le
      calc Real.exp (-x) = Real.exp (-x) * 1 := (mul_one _).symm
        _ ≤ Real.exp (-x) * ((1 - x + x ^ 2 / 2) * Real.exp x) := this
        _ = (1 - x + x ^ 2 / 2) * (Real.exp (-x) * Real.exp x) := by ring
        _ = 1 - x + x ^ 2 / 2 := by rw [e2, mul_one]
    have : x * θ = x - x ^ 2 / 2 := by rw [hx]; ring
    rw [this, hκ]
    linarith
  have one : ∀ a, Real.exp (-(x / G * X a)) ≤ 1 - X a / G * κ := fun a => by
    have t0 : 0 ≤ X a / G := div_nonneg (hX a) hG.le
    have t1 : X a / G ≤ 1 := (div_le_one hG).2 (hX' a)
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-x)) (sub_nonneg.2 t1) t0
      (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    calc Real.exp (-(x / G * X a)) = Real.exp (X a / G * -x) := by ring_nf
      _ ≤ 1 - X a / G + X a / G * Real.exp (-x) := h
      _ = 1 - X a / G * κ := by rw [hκ]; ring
  calc ∑ a, p a * Real.exp (x / G * (θ * m - X a))
      = Real.exp (x / G * (θ * m)) * ∑ a, p a * Real.exp (-(x / G * X a)) := by
        rw [mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
    _ ≤ Real.exp (x / G * (θ * m)) * ∑ a, p a * (1 - X a / G * κ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (one a) (hp.1 a)) (Real.exp_pos _).le
    _ = Real.exp (x / G * (θ * m)) * (1 - m / G * κ) := by
        congr 1
        have e : ∀ a, p a * (1 - X a / G * κ) = p a - p a * X a * (κ / G) := fun a => by ring
        simp only [e, sum_sub_distrib, hp.2, ← sum_mul, ← hm]
        ring
    _ ≤ Real.exp (x / G * (θ * m)) * Real.exp (-(m / G * κ)) :=
        mul_le_mul_of_nonneg_left (by
          have := Real.add_one_le_exp (-(m / G * κ))
          linarith) (Real.exp_pos _).le
    _ = Real.exp (m / G * (x * θ - κ)) := by
        rw [← Real.exp_add]
        ring_nf
    _ ≤ 1 := Real.exp_le_one_iff.2
        (mul_nonpos_of_nonneg_of_nonpos (div_nonneg m0 hG.le) (by linarith))

/-- one choice and one person, for any strength: if an action is drawn by the lot, the mean of
`exp(lam (m − X))` is at most `exp(lam² G²/8)`. Here `X` is the gain and `m` its mean, and two gains
differ by at most `G`. This is Hoeffding's lemma for a law on finitely many actions.

* `A`: the robot's actions (implicit)
* `[Fintype A]`: finitely many actions
* `p`: the lot (implicit)
* `X`: the gain of this person for each action (implicit)
* `hp`: `IsLaw p`
* `G`: by how much two gains can differ (implicit)
* `hX`: `∀ (a b : A), X a - X b ≤ G`
* `lam`: how strongly a lack counts

The result is the inequality. -/
theorem exp_mean_le_eighth [Fintype A] {p X : A → ℝ} (hp : IsLaw p) {G : ℝ}
    (hX : ∀ a b, X a - X b ≤ G) (lam : ℝ) :
    ∑ a, p a * Real.exp (lam * (∑ b, p b * X b - X a)) ≤ Real.exp (lam ^ 2 * G ^ 2 / 8) := by
  classical
  let _ : MeasurableSpace A := ⊤
  have _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have ne : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.2
    simp at this
  have G0 : 0 ≤ G := by simpa using hX (Classical.arbitrary A) (Classical.arbitrary A)
  let q : PMF A := PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => hp.1 a, hp.2, ENNReal.ofReal_one])
  have hq : ∀ f : A → ℝ, ∫ a, f a ∂q.toMeasure = ∑ a, p a * f a := fun f => by
    rw [PMF.integral_eq_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hp.1 a), smul_eq_mul]
  set m := univ.inf' univ_nonempty X with hm
  have h1 : ∀ a, X a ∈ Set.Icc m (m + G) := fun a => by
    refine ⟨inf'_le X (mem_univ a), ?_⟩
    obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' univ_nonempty X
    have := hX a b
    rw [hm, hb]
    linarith
  have h2 := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := q.toMeasure)
    (measurable_from_top (f := X)).aemeasurable (Filter.Eventually.of_forall h1)).mgf_le (-lam)
  rw [ProbabilityTheory.mgf, hq, hq] at h2
  have h3 : ∀ a, Real.exp (lam * (∑ b, p b * X b - X a)) =
      Real.exp (-lam * (X a - ∑ b, p b * X b)) := fun a => by congr 1; ring
  simp only [h3]
  refine h2.trans (Real.exp_le_exp.2 (le_of_eq ?_))
  have h4 : ((‖m + G - m‖₊ / 2 : NNReal) ^ 2 : NNReal) = (G / 2) ^ 2 := by
    push_cast
    rw [add_sub_cancel_left, Real.norm_of_nonneg G0]
  rw [h4]
  ring

variable [Fintype A] [Fintype P]

/-- **how much all persons together lack.** Each person counts by the exponential of the shortfall
`θ due − got`, so a great shortfall counts far more than several small ones.

* `P`: the persons (implicit)
* `[Fintype P]`: finitely many persons
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached
* `D`: what is due to each person so far
* `T`: what each person has got so far

The result is a positive number. -/
noncomputable def lack (lam θ : ℝ) (D T : P → ℝ) : ℝ :=
  ∑ j, Real.exp (lam * (θ * D j - T j))

/-- one of the actions leaves the least lack.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer

The result is such an action. -/
theorem exists_least [Nonempty A] (lam θ : ℝ) (D T : P → ℝ) (o : Offer A P) :
    ∃ a, ∀ b, lack lam θ (fun j => D j + o.mean j) (fun j => T j + o.gain a j) ≤
      lack lam θ (fun j => D j + o.mean j) (fun j => T j + o.gain b j) :=
  Finite.exists_min _

/-- an action that leaves the least lack.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer

The result is an action. -/
noncomputable def pick [Nonempty A] (lam θ : ℝ) (D T : P → ℝ) (o : Offer A P) : A :=
  (exists_least lam θ D T o).choose

/-- what a person has got so far if the robot always takes an action that leaves the least lack.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached

The result is a number. -/
noncomputable def kept [Nonempty A] (lam θ : ℝ) : List (Offer A P) → P → ℝ
  | [], _ => 0
  | o :: l, j => kept lam θ l j + o.gain (pick lam θ (due l) (kept lam θ l) o) j

/-- **the way to help with a record**: always an action that leaves the least lack. The record
consists of `due` and of what each person has got.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached

The result is an action, given the list of all offers with the present one first. -/
noncomputable def ledger [Nonempty A] (lam θ : ℝ) : List (Offer A P) → A
  | [] => Classical.arbitrary A
  | o :: l => pick lam θ (due l) (kept lam θ l) o

/-- the record of the robot is right.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `lam`: how strongly a lack counts
* `θ`: the part of what is due that is to be reached
* `l`: the offers of the play so far, the newest first
* `j`: the person

The result is the equation. -/
theorem got_ledger [Nonempty A] (lam θ : ℝ) : ∀ (l : List (Offer A P)) (j : P),
    got (ledger lam θ) l j = kept lam θ l j
  | [], _ => rfl
  | o :: l, j => by
    show got (ledger lam θ) l j + o.gain (ledger lam θ (o :: l)) j = _
    rw [got_ledger lam θ l j]
    rfl

/-- with an action that leaves the least lack, the lack grows by at most the factor `c`, if this
holds for each person on average when the lot is drawn.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `lam`: how strongly a lack counts (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `c`: the factor (implicit)
* `D`: what is due to each person so far
* `T`: what each person has got so far
* `o`: the offer (implicit)
* `ho`: `IsLaw o.lot`
* `hc`: with the lot the exponential of what a person lacks grows on average by at most `c`

The result is the inequality. -/
theorem lack_pick [Nonempty A] {lam θ c : ℝ} (D T : P → ℝ) {o : Offer A P} (ho : IsLaw o.lot)
    (hc : ∀ j, ∑ a, o.lot a * Real.exp (lam * (θ * o.mean j - o.gain a j)) ≤ c) :
    lack lam θ (fun j => D j + o.mean j) (fun j => T j + o.gain (pick lam θ D T o) j) ≤
      lack lam θ D T * c := by
  have hm := (exists_least lam θ D T o).choose_spec
  set a₀ := pick lam θ D T o
  calc lack lam θ (fun j => D j + o.mean j) (fun j => T j + o.gain a₀ j)
      = ∑ a, o.lot a * lack lam θ (fun j => D j + o.mean j) (fun j => T j + o.gain a₀ j) := by
        rw [← sum_mul, ho.2, one_mul]
    _ ≤ ∑ a, o.lot a * lack lam θ (fun j => D j + o.mean j) (fun j => T j + o.gain a j) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hm a) (ho.1 a)
    _ = ∑ j, Real.exp (lam * (θ * D j - T j)) *
          ∑ a, o.lot a * Real.exp (lam * (θ * o.mean j - o.gain a j)) := by
        simp only [lack, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf
    _ ≤ ∑ j, Real.exp (lam * (θ * D j - T j)) * c :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hc j) (Real.exp_pos _).le
    _ = lack lam θ D T * c := by rw [← sum_mul, lack]

/-- so after some choices the lack is at most the number of persons, its value at the start, times
the factor `c` for each choice.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `lam`: how strongly a lack counts (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `c`, `h0`: a factor, not negative (the number is implicit)
* `l`: the offers of the play so far, the newest first

The result is the inequality, for offers of which each one has a law as its lot and for which the
exponential of what a person lacks grows on average by at most `c`. -/
theorem lack_kept [Nonempty A] {lam θ c : ℝ} (h0 : 0 ≤ c) :
    ∀ l : List (Offer A P), (∀ o ∈ l, IsLaw o.lot ∧
      ∀ j, ∑ a, o.lot a * Real.exp (lam * (θ * o.mean j - o.gain a j)) ≤ c) →
      lack lam θ (due l) (kept lam θ l) ≤ Fintype.card P * c ^ l.length
  | [], _ => by simp [lack, due, kept]
  | o :: l, h => by
    have ho := h o (List.mem_cons_self ..)
    refine (lack_pick (due l) (kept lam θ l) ho.1 ho.2).trans ?_
    rw [List.length_cons, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (lack_kept h0 l fun o' ho' => h o' (List.mem_cons_of_mem _ ho')) h0

/-- **with the record nobody lacks much**, for any strength `lam`.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `lam`, `hl`: how strongly a lack counts, a positive number (the number is implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `c`, `h0`: a positive factor (the number is implicit)
* `l`: the offers of the play, the newest first (implicit)
* `h`: each offer has a law as its lot, and with it the exponential of what a person lacks grows on
  average by at most `c`
* `j`: the person

The result is the inequality. -/
theorem ledger_lack [Nonempty A] {lam θ c : ℝ} (hl : 0 < lam) (h0 : 0 < c) {l : List (Offer A P)}
    (h : ∀ o ∈ l, IsLaw o.lot ∧
      ∀ j, ∑ a, o.lot a * Real.exp (lam * (θ * o.mean j - o.gain a j)) ≤ c) (j : P) :
    θ * due l j - (Real.log (Fintype.card P) + l.length * Real.log c) / lam ≤
      got (ledger lam θ) l j := by
  have a1 : Real.exp (lam * (θ * due l j - kept lam θ l j)) ≤ Fintype.card P * c ^ l.length :=
    (single_le_sum (f := fun j => Real.exp (lam * (θ * due l j - kept lam θ l j)))
      (fun j _ => (Real.exp_pos _).le) (mem_univ j)).trans (lack_kept h0.le l h)
  have N0 : (0 : ℝ) < Fintype.card P := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  have a2 := (Real.le_log_iff_exp_le (mul_pos N0 (pow_pos h0 _))).2 a1
  rw [Real.log_mul N0.ne' (pow_pos h0 _).ne', Real.log_pow] at a2
  have a3 : θ * due l j - kept lam θ l j ≤
      (Real.log (Fintype.card P) + l.length * Real.log c) / lam := by
    rw [le_div_iff₀ hl, mul_comm]
    exact a2
  rw [got_ledger]
  linarith

/-- **with the record everybody gets in every play nearly the mean of the lot**, up to the part `1 −
θ` and a constant that does not depend on the length of the play. Nothing is left to luck.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `G`: the greatest gain in one choice (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `hG`: `0 < G`
* `h1`: `θ < 1`
* `l`: the offers of the play, the newest first (implicit)
* `h`: `∀ o ∈ l, o.Within G`
* `j`: the person

The result is the inequality. -/
theorem ledger_share [Nonempty A] {G θ : ℝ} (hG : 0 < G) (h1 : θ < 1)
    {l : List (Offer A P)} (h : ∀ o ∈ l, o.Within G) (j : P) :
    θ * due l j - G * Real.log (Fintype.card P) / (2 * (1 - θ)) ≤
      got (ledger (2 * (1 - θ) / G) θ) l j := by
  have hl : 0 < 2 * (1 - θ) / G := div_pos (by linarith) hG
  have a := ledger_lack (θ := θ) hl one_pos (l := l) (fun o ho => ⟨(h o ho).law, fun j =>
    exp_mean_le (h o ho).law hG h1.le (fun a => (h o ho).nonneg a j) fun a => (h o ho).le a j⟩) j
  rw [Real.log_one, mul_zero, add_zero, div_div_eq_mul_div, mul_comm (Real.log _)] at a
  exact a

/-- **in plays of at most `n` choices nobody lacks more than `G √(n ln N / 2)`**, for `N` persons
and with the right strength `lam`. So in long plays the loss is a small part of what is due.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `G`: the greatest gain in one choice (implicit)
* `hG`: `0 < G`
* `hP`: `2 ≤ Fintype.card P`
* `n`: the greatest number of choices (implicit)
* `hn`: `0 < n`

The result is a way to help, and the bound for every play. -/
theorem ledger_loss [Nonempty A] {G : ℝ} (hG : 0 < G) (hP : 2 ≤ Fintype.card P) {n : ℕ}
    (hn : 0 < n) : ∃ w : List (Offer A P) → A, ∀ l, (∀ o ∈ l, o.Within G) → l.length ≤ n →
      ∀ j, due l j - G * √(n * Real.log (Fintype.card P) / 2) ≤ got w l j := by
  set L := Real.log (Fintype.card P) with hL
  have L0 : 0 < L := Real.log_pos (by exact_mod_cast hP)
  have n0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set r := √(n * L / 2) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : r * r = n * L / 2 := Real.mul_self_sqrt (by positivity)
  set lam := 4 * r / (n * G) with hlam
  have l0 : 0 < lam := by positivity
  refine ⟨ledger lam 1, fun l hl hln j => ?_⟩
  have a := ledger_lack (θ := 1) l0 (Real.exp_pos (lam ^ 2 * G ^ 2 / 8)) (l := l)
    (fun o ho => ⟨(hl o ho).law, fun j => by
      simp only [one_mul]
      exact exp_mean_le_eighth (hl o ho).law (fun a b => by
        linarith [(hl o ho).le a j, (hl o ho).nonneg b j]) lam⟩) j
  rw [Real.log_exp, one_mul, ← hL] at a
  have h1 : (l.length : ℝ) ≤ n := Nat.cast_le.2 hln
  have h2 : (L + l.length * (lam ^ 2 * G ^ 2 / 8)) / lam ≤ (L + n * (lam ^ 2 * G ^ 2 / 8)) / lam :=
    div_le_div_of_nonneg_right (by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ lam ^ 2 * G ^ 2 / 8)
      linarith) l0.le
  have h3 : (L + n * (lam ^ 2 * G ^ 2 / 8)) / lam = G * r := by
    have e : L = 2 * (r * r) / n := by rw [r2]; field_simp
    rw [e, hlam]
    field_simp
    ring
  linarith

/-- one choice in which the robot could serve each person alone. For each person there is a law over
the actions, with which it would do so.

* `A`: the robot's actions
* `P`: the persons

The result is a type. -/
structure Turn (A P : Type) where
  /-- `wish j a`: the probability of the action `a` if the robot serves person `j` alone -/
  wish : P → A → ℝ
  /-- `gain a j`: what the action `a` gives person `j` -/
  gain : A → P → ℝ

/-- the offer in which a lot decides whom the robot serves in this choice. This is the third rule of
`Principals.lean`, the lottery, with any laws for the single persons.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype P]`: finitely many persons
* `w`: the chance of each person in the lot
* `u`: the choice

The result is an offer. -/
def Turn.offer (w : P → ℝ) (u : Turn A P) : Offer A P where
  lot a := ∑ i, w i * u.wish i a
  gain := u.gain

/-- what a person would get on average if the robot served them alone in each of the choices.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions

The result is a number. -/
def aloneGets : List (Turn A P) → P → ℝ
  | [], _ => 0
  | u :: l, j => aloneGets l j + ∑ a, u.wish j a * u.gain a j

/-- the offer meets the conditions of `Offer.Within`.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `w`: the chance of each person in the lot (implicit)
* `hw`: `IsLaw w`
* `u`: the choice (implicit)
* `hu`: `∀ (i : P), IsLaw (u.wish i)`
* `G`: the greatest gain in one choice (implicit)
* `h0`: `∀ (a : A) (j : P), 0 ≤ u.gain a j`
* `h1`: `∀ (a : A) (j : P), u.gain a j ≤ G`

The result is this statement. -/
theorem offer_within {w : P → ℝ} (hw : IsLaw w) {u : Turn A P} (hu : ∀ i, IsLaw (u.wish i)) {G : ℝ}
    (h0 : ∀ a j, 0 ≤ u.gain a j) (h1 : ∀ a j, u.gain a j ≤ G) : (u.offer w).Within G where
  law := by
    refine ⟨fun a => sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hu i).1 a), ?_⟩
    show ∑ a, ∑ i, w i * u.wish i a = 1
    rw [sum_comm]
    simp only [← mul_sum, (hu _).2, mul_one, hw.2]
  nonneg := h0
  le := h1

/-- at least the part `w_j` of what person `j` would get if served alone is due to them, since the
actions for the others do not harm.

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `w`: the chance of each person in the lot (implicit)
* `hw`: `IsLaw w`
* `j`: the person
* `l`: the offers of the play so far, the newest first (implicit)

The result is the inequality. -/
theorem alone_le_due {w : P → ℝ} (hw : IsLaw w) (j : P) : ∀ {l : List (Turn A P)},
    (∀ u ∈ l, (∀ i, IsLaw (u.wish i)) ∧ ∀ a j, 0 ≤ u.gain a j) →
      w j * aloneGets l j ≤ due (l.map (Turn.offer w)) j
  | [], _ => by simp [aloneGets, due]
  | u :: l, h => by
    have ih := alone_le_due hw j (l := l) fun u' hu' => h u' (List.mem_cons_of_mem _ hu')
    obtain ⟨hu, hg⟩ := h u (List.mem_cons_self ..)
    have h1 : w j * ∑ a, u.wish j a * u.gain a j ≤ (u.offer w).mean j := by
      show _ ≤ ∑ a, (∑ i, w i * u.wish i a) * u.gain a j
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (single_le_sum (f := fun i => w i * u.wish i a)
        (fun i _ => mul_nonneg (hw.1 i) ((hu i).1 a)) (mem_univ j)) (hg a j)
    show w j * (aloneGets l j + ∑ a, u.wish j a * u.gain a j) ≤
      due (l.map (Turn.offer w)) j + (u.offer w).mean j
    rw [mul_add]
    exact add_le_add ih h1

/-- **with the record, person `j` gets in every play nearly the part `w_j` of what they would get if
the robot served them alone in each of these choices.**

* `A`: the robot's actions (implicit)
* `P`: the persons (implicit)
* `[Fintype A]`: finitely many actions
* `[Fintype P]`: finitely many persons
* `[Nonempty A]`: there is at least one action
* `w`: the chance of each person in the lot (implicit)
* `hw`: `IsLaw w`
* `G`: the greatest gain in one choice (implicit)
* `θ`: the part of what is due that is to be reached (implicit)
* `hG`: `0 < G`
* `h0`: `0 ≤ θ`
* `h1`: `θ < 1`
* `l`: the choices of the play, the newest first (implicit)
* `hu`: `∀ u ∈ l, ∀ (i : P), IsLaw (u.wish i)`
* `hg`: `∀ u ∈ l, ∀ (a : A) (j : P), 0 ≤ u.gain a j ∧ u.gain a j ≤ G`
* `j`: the person

The result is the inequality. -/
theorem ledger_alone [Nonempty A] {w : P → ℝ} (hw : IsLaw w) {G θ : ℝ} (hG : 0 < G) (h0 : 0 ≤ θ)
    (h1 : θ < 1) {l : List (Turn A P)} (hu : ∀ u ∈ l, ∀ i, IsLaw (u.wish i))
    (hg : ∀ u ∈ l, ∀ a j, 0 ≤ u.gain a j ∧ u.gain a j ≤ G) (j : P) :
    θ * (w j * aloneGets l j) - G * Real.log (Fintype.card P) / (2 * (1 - θ)) ≤
      got (ledger (2 * (1 - θ) / G) θ) (l.map (Turn.offer w)) j := by
  have h2 := ledger_share hG h1 (l := l.map (Turn.offer w)) (fun o ho => by
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 ho
    exact offer_within hw (hu u hu') (fun a j => (hg u hu' a j).1) fun a j => (hg u hu' a j).2) j
  have h3 := mul_le_mul_of_nonneg_left (alone_le_due hw j (l := l) fun u hu' =>
    ⟨hu u hu', fun a j => (hg u hu' a j).1⟩) h0
  linarith

end SafeAgents.Ledger
