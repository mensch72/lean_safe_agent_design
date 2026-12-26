import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# How the losses of several people are charged together

A choice of the robot may change something for several people `o`: what each overseer cannot
prevent, or how far each person falls short of what they try to reach. Let `x_o` be the change for
person `o`, where a positive number is a loss. A *charge* turns the changes `x = (x_o)` into one
number, which then lowers the probability of the action. Three charges stand side by side.

| | formula |
|---|---|
| `eachLoss b` | `Σ_o b_o·max(0, x_o)`: each loss for itself |
| `netLoss b` | `max(0, Σ_o b_o·x_o)`: the sum of the changes, if it is a loss |
| `greatestLoss b` | `max_o b_o·max(0, x_o)`: only the greatest loss |

**Common axioms**, `SumsUp`: no charge is negative; where nobody loses, nothing is charged; changes
that are `t` times as great cost `t` times as much; and two steps in one cost at most as much as the
two steps one by one.

**One more axiom singles out each charge.**

* `Splits`: changes for different people are charged separately, and the charges are added up. With
  the common axioms this holds for `eachLoss` only (`each_iff`).
* `OneWay`: a change and its reversal are never both charged. This holds for `netLoss` only
  (`net_iff`).
* `OnlyGreatest`: of two profiles of changes, the one that is made of the worse change for each
  person costs as much as the dearer of the two. This holds for `greatestLoss` only
  (`greatest_iff`).

**They exclude each other.** With the common axioms, two of the three hold together if and only if
at most one person counts (`losses_exclude`). `SeesEach`, that every loss of anybody is charged,
holds for the first and the third if everybody counts (`eachLoss_sees`, `greatestLoss_sees`), and
excludes `OneWay` as soon as there are two people (`sees_oneWay`): with `netLoss` the gain of one
person makes up for the loss of another.

The three are versions; nothing is adopted (rulings 109 and 119).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Finset

variable {O : Type}

/-! ### The axioms -/

/-- **The common axioms of a charge.**

* `O`: the people
* `C`: the charge: a number for each profile of changes

The result is a proposition. -/
structure SumsUp (C : (O → ℝ) → ℝ) : Prop where
  /-- no charge is negative

  * `x`: the changes -/
  nonneg : ∀ x, 0 ≤ C x
  /-- where nobody loses, nothing is charged

  * `x`: the changes, none of them positive -/
  free : ∀ x, (∀ o, x o ≤ 0) → C x = 0
  /-- changes that are `t` times as great cost `t` times as much

  * `t`: a factor that is not negative
  * `x`: the changes -/
  scale : ∀ t : ℝ, 0 ≤ t → ∀ x, C (t • x) = t * C x
  /-- two steps in one cost at most as much as the two one by one

  * `x`, `y`: the changes of the two steps -/
  steps : ∀ x y, C (x + y) ≤ C x + C y

/-- **Changes for different people are charged separately.**

* `O`: the people (implicit)
* `C`: the charge

The result is a proposition: if nobody is concerned by both `x` and `y`, the charge for the two
together is the sum of the charges. -/
def Splits (C : (O → ℝ) → ℝ) : Prop :=
  ∀ x y : O → ℝ, (∀ o, x o = 0 ∨ y o = 0) → C (x + y) = C x + C y

/-- **A change and its reversal are never both charged.**

* `O`: the people (implicit)
* `C`: the charge

The result is a proposition. -/
def OneWay (C : (O → ℝ) → ℝ) : Prop := ∀ x : O → ℝ, C x = 0 ∨ C (-x) = 0

/-- **Only the greatest loss counts**: the profile that is made of the worse change for each person
costs as much as the dearer of two profiles.

* `O`: the people (implicit)
* `C`: the charge

The result is a proposition. -/
def OnlyGreatest (C : (O → ℝ) → ℝ) : Prop := ∀ x y : O → ℝ, C (x ⊔ y) = max (C x) (C y)

/-- **Every loss of anybody is charged**, whatever happens to the others.

* `O`: the people (implicit)
* `C`: the charge

The result is a proposition. -/
def SeesEach (C : (O → ℝ) → ℝ) : Prop := ∀ (x : O → ℝ) (o : O), 0 < x o → 0 < C x

/-! ### The three charges -/

/-- **Each loss for itself**: `Σ_o b_o·max(0, x_o)`.

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`: how much one unit of the loss of each person costs
* `x`: the changes

The result is the charge, a real number. -/
noncomputable def eachLoss [Fintype O] (b x : O → ℝ) : ℝ := ∑ o, b o * max 0 (x o)

/-- **The sum of the changes, if it is a loss**: `max(0, Σ_o b_o·x_o)`.

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`: the exchange rates between the people
* `x`: the changes

The result is the charge, a real number. -/
noncomputable def netLoss [Fintype O] (b x : O → ℝ) : ℝ := max 0 (∑ o, b o * x o)

/-- **The greatest loss**: `max_o b_o·max(0, x_o)`.

* `O`: the people (implicit)
* `b`: how much one unit of the loss of each person costs
* `x`: the changes

The result is the charge, a real number; 0 if there is nobody. -/
noncomputable def greatestLoss (b x : O → ℝ) : ℝ := ⨆ o, b o * max 0 (x o)

/-! ### Small facts -/

/-- a positive factor may be taken out of `max(0, ·)`.

* `t`, `ht`: the factor, not negative
* `u`: a number

The result is the equation. -/
theorem max_zero_scale {t : ℝ} (ht : 0 ≤ t) (u : ℝ) : max 0 (t * u) = t * max 0 u := by
  rw [mul_max_of_nonneg _ _ ht, mul_zero]

section

variable [Fintype O]

/-- one term is at most the greatest loss.

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`, `x`: the strengths and the changes
* `o`: the person

The result is the inequality. -/
theorem le_greatestLoss (b x : O → ℝ) (o : O) : b o * max 0 (x o) ≤ greatestLoss b x :=
  le_ciSup (f := fun o => b o * max 0 (x o)) (Set.finite_range _).bddAbove o

omit [Fintype O] in
/-- a bound of all terms that is not negative bounds the greatest loss.

* `O`: the people (implicit)
* `b`, `x`: the strengths and the changes
* `c`, `hc`: the bound, not negative
* `h`: it bounds every term

The result is the inequality. -/
theorem greatestLoss_le {b x : O → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ o, b o * max 0 (x o) ≤ c) :
    greatestLoss b x ≤ c := Real.iSup_le h hc

omit [Fintype O] in
/-- the greatest loss is not negative.

* `O`: the people (implicit)
* `b`, `hb`: the strengths, not negative
* `x`: the changes

The result is `0 ≤ greatestLoss b x`. -/
theorem greatestLoss_nonneg {b : O → ℝ} (hb : ∀ o, 0 ≤ b o) (x : O → ℝ) : 0 ≤ greatestLoss b x :=
  Real.iSup_nonneg fun o => mul_nonneg (hb o) (le_max_left _ _)

/-- `max(0, ·)` of a sum is at most the sum of both.

* `u`, `v`: two numbers

The result is the inequality. -/
theorem max_zero_add (u v : ℝ) : max 0 (u + v) ≤ max 0 u + max 0 v :=
  max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

/-! ### The three charges meet the common axioms -/

/-- **Each loss for itself meets the common axioms.**

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`, `hb`: the strengths, not negative

The result is `SumsUp`. -/
theorem eachLoss_sumsUp {b : O → ℝ} (hb : ∀ o, 0 ≤ b o) : SumsUp (eachLoss b) where
  nonneg x := sum_nonneg fun o _ => mul_nonneg (hb o) (le_max_left _ _)
  free x h := sum_eq_zero fun o _ => by rw [max_eq_left (h o), mul_zero]
  scale t ht x := by
    rw [eachLoss, eachLoss, mul_sum]
    refine sum_congr rfl fun o _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, max_zero_scale ht]
    ring
  steps x y := by
    rw [eachLoss, eachLoss, eachLoss, ← sum_add_distrib]
    refine sum_le_sum fun o _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (max_zero_add _ _) (hb o)

/-- **The sum of the changes meets the common axioms.**

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`, `hb`: the exchange rates, not negative

The result is `SumsUp`. -/
theorem netLoss_sumsUp {b : O → ℝ} (hb : ∀ o, 0 ≤ b o) : SumsUp (netLoss b) where
  nonneg x := le_max_left _ _
  free x h := max_eq_left (sum_nonpos fun o _ => mul_nonpos_of_nonneg_of_nonpos (hb o) (h o))
  scale t ht x := by
    rw [netLoss, netLoss, ← max_zero_scale ht, mul_sum]
    refine congrArg _ (sum_congr rfl fun o _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul]
    ring
  steps x y := by
    rw [netLoss, netLoss, netLoss]
    refine le_trans (le_of_eq (congrArg _ ?_)) (max_zero_add _ _)
    rw [← sum_add_distrib]
    exact sum_congr rfl fun o _ => by rw [Pi.add_apply]; ring

/-- **The greatest loss meets the common axioms.**

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`, `hb`: the strengths, not negative

The result is `SumsUp`. -/
theorem greatestLoss_sumsUp {b : O → ℝ} (hb : ∀ o, 0 ≤ b o) : SumsUp (greatestLoss b) where
  nonneg := greatestLoss_nonneg hb
  free x h := by
    refine le_antisymm (greatestLoss_le le_rfl fun o => ?_) (greatestLoss_nonneg hb x)
    rw [max_eq_left (h o), mul_zero]
  scale t ht x := by
    rw [greatestLoss, greatestLoss, Real.mul_iSup_of_nonneg ht]
    refine congrArg _ (funext fun o => ?_)
    rw [Pi.smul_apply, smul_eq_mul, max_zero_scale ht]
    ring
  steps x y := by
    refine greatestLoss_le (add_nonneg (greatestLoss_nonneg hb x) (greatestLoss_nonneg hb y))
      fun o => ?_
    refine le_trans (mul_le_mul_of_nonneg_left (max_zero_add (x o) (y o)) (hb o)) ?_
    rw [mul_add]
    exact add_le_add (le_greatestLoss b x o) (le_greatestLoss b y o)

/-! ### The axioms that single out each charge -/

/-- each loss for itself is charged separately.

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`: the strengths

The result is `Splits`. -/
theorem eachLoss_splits (b : O → ℝ) : Splits (eachLoss b) := fun x y h => by
  rw [eachLoss, eachLoss, eachLoss, ← sum_add_distrib]
  refine sum_congr rfl fun o _ => ?_
  rw [Pi.add_apply]
  rcases h o with h | h <;> rw [h] <;> simp

/-- the sum of the changes charges a change or its reversal, not both.

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`: the exchange rates

The result is `OneWay`. -/
theorem netLoss_oneWay (b : O → ℝ) : OneWay (netLoss b) := fun x => by
  rcases le_total (∑ o, b o * x o) 0 with h | h
  · exact Or.inl (max_eq_left h)
  · refine Or.inr (max_eq_left ?_)
    have e : ∑ o, b o * (-x) o = -∑ o, b o * x o := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun o _ => by rw [Pi.neg_apply, mul_neg]
    rw [e]
    exact neg_nonpos.2 h

/-- the greatest loss reads the worse change for each person.

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`, `hb`: the strengths, not negative

The result is `OnlyGreatest`. -/
theorem greatestLoss_only {b : O → ℝ} (hb : ∀ o, 0 ≤ b o) : OnlyGreatest (greatestLoss b) := by
  intro x y
  have mono : ∀ {x y : O → ℝ}, x ≤ y → greatestLoss b x ≤ greatestLoss b y := fun {x y} h =>
    greatestLoss_le (greatestLoss_nonneg hb y) fun o =>
      (mul_le_mul_of_nonneg_left (max_le_max le_rfl (h o)) (hb o)).trans (le_greatestLoss b y o)
  refine le_antisymm (greatestLoss_le (le_max_of_le_left (greatestLoss_nonneg hb x)) fun o => ?_)
    (max_le (mono le_sup_left) (mono le_sup_right))
  rcases le_total (x o) (y o) with h | h
  · rw [Pi.sup_apply, sup_eq_right.2 h]
    exact le_max_of_le_right (le_greatestLoss b y o)
  · rw [Pi.sup_apply, sup_eq_left.2 h]
    exact le_max_of_le_left (le_greatestLoss b x o)

/-! ### Characterisations -/

variable [DecidableEq O]

/-- **A charge that is split between the people** is the sum of the charges for the change of each
person alone.

* `O`: the people (implicit)
* `[Fintype O]`, `[DecidableEq O]`: `O` is finite; equality in `O` can be decided
* `C`, `hC`, `hs`: a charge with the common axioms that is split
* `x`: the changes

The result is the equation, with `C (single o 1)` the charge for one unit of the loss of `o`. -/
theorem split_sum {C : (O → ℝ) → ℝ} (hC : SumsUp C) (hs : Splits C) (x : O → ℝ) :
    C x = ∑ o, C (Pi.single o (x o)) := by
  have h0 : C 0 = 0 := hC.free 0 fun _ => le_rfl
  have key : ∀ t : Finset O, C (∑ o ∈ t, Pi.single o (x o)) = ∑ o ∈ t, C (Pi.single o (x o)) := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [sum_empty, sum_empty, h0]
    | insert a t ha ih =>
      rw [sum_insert ha, sum_insert ha, ← ih]
      refine hs _ _ fun o => ?_
      by_cases h : o = a
      · subst h
        refine Or.inr ?_
        rw [Finset.sum_apply]
        exact sum_eq_zero fun c hc => Pi.single_eq_of_ne (fun e => ha (by rw [e]; exact hc)) _
      · exact Or.inl (Pi.single_eq_of_ne h _)
  rw [← key univ, Finset.univ_sum_single]

omit [Fintype O] in
/-- the charge for the change of one person alone.

* `O`: the people (implicit)
* `[DecidableEq O]`: equality in `O` can be decided
* `C`, `hC`: a charge with the common axioms
* `o`: the person
* `u`: the change

The result: it is `max(0, u)` times the charge for one unit of loss. -/
theorem single_charge {C : (O → ℝ) → ℝ} (hC : SumsUp C) (o : O) (u : ℝ) :
    C (Pi.single o u) = C (Pi.single o 1) * max 0 u := by
  rcases le_total u 0 with h | h
  · rw [max_eq_left h, mul_zero]
    refine hC.free _ fun c => ?_
    by_cases hc : c = o
    · subst hc
      rw [Pi.single_eq_same]
      exact h
    · rw [Pi.single_eq_of_ne hc]
  · rw [max_eq_right h, mul_comm, ← hC.scale u h]
    refine congrArg C ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]

/-- **Each loss for itself, by axioms.** A charge meets the common axioms and is split between the
people if and only if it is `Σ_o b_o·max(0, x_o)` with `b_o ≥ 0`.

* `O`: the people (implicit)
* `[Fintype O]`, `[DecidableEq O]`: `O` is finite; equality in `O` can be decided
* `C`: the charge

The strengths are the charges for one unit of the loss of each person. -/
theorem each_iff (C : (O → ℝ) → ℝ) :
    (SumsUp C ∧ Splits C) ↔ ∃ b : O → ℝ, (∀ o, 0 ≤ b o) ∧ C = eachLoss b := by
  constructor
  · rintro ⟨hC, hs⟩
    refine ⟨fun o => C (Pi.single o 1), fun o => hC.nonneg _, funext fun x => ?_⟩
    rw [split_sum hC hs]
    exact sum_congr rfl fun o _ => single_charge hC o (x o)
  · rintro ⟨b, hb, rfl⟩
    exact ⟨eachLoss_sumsUp hb, eachLoss_splits b⟩

omit [DecidableEq O] in
/-- a finite maximum of changes, one for each person.

* `O`: the people (implicit)
* `[Fintype O]`, `[DecidableEq O]`: `O` is finite; equality in `O` can be decided
* `c`: a number (implicit)
* `hc`, `h`: `0 ≤ c`; `∀ (o : O), C (Pi.single o (max 0 (x o))) ≤ c`
* `C`, `hC`, `ho`: a charge with the common axioms that reads the greatest loss only
* `x`: the changes

The result: the charge is at most `c ≥ 0` if the charge for the loss of each person alone is. -/
theorem only_le [DecidableEq O] {C : (O → ℝ) → ℝ} (hC : SumsUp C) (ho : OnlyGreatest C)
    (x : O → ℝ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ o, C (Pi.single o (max 0 (x o))) ≤ c) : C x ≤ c := by
  have h0 : C 0 = 0 := hC.free 0 fun _ => le_rfl
  have key : ∀ t : Finset O,
      C (fun o => if o ∈ t then max 0 (x o) else 0) ≤ c := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine (le_of_eq ?_).trans hc
      refine Eq.trans (congrArg C (funext fun o => ?_)) h0
      exact ite_eq_right (Finset.notMem_empty o)
    | insert a t ha ih =>
      have e : (fun o => if o ∈ insert a t then max 0 (x o) else 0) =
          (Pi.single a (max 0 (x a)) : O → ℝ) ⊔ fun o => if o ∈ t then max 0 (x o) else 0 := by
        funext o
        rw [Pi.sup_apply]
        by_cases hoa : o = a
        · subst hoa
          rw [Pi.single_eq_same, ite_eq_left (Finset.mem_insert_self _ _), ite_eq_right ha]
          exact (sup_eq_left.2 (le_max_left _ _)).symm
        · rw [Pi.single_eq_of_ne hoa]
          by_cases hot : o ∈ t
          · rw [ite_eq_left (Finset.mem_insert_of_mem hot), ite_eq_left hot]
            exact (sup_eq_right.2 (le_max_left _ _)).symm
          · rw [ite_eq_right hot, ite_eq_right fun h => (Finset.mem_insert.1 h).elim hoa hot]
            exact (sup_idem _).symm
      rw [e, ho]
      exact max_le (h a) ih
  have h1 : C x ≤ C (x ⊔ 0) := (le_max_left _ _).trans (ho x 0).ge
  refine h1.trans ((le_of_eq (congrArg C (funext fun o => ?_))).trans (key univ))
  rw [ite_eq_left (mem_univ o), Pi.sup_apply, sup_comm]
  rfl

/-- **The greatest loss, by axioms.** A charge meets the common axioms and reads only the greatest
loss if and only if it is `max_o b_o·max(0, x_o)` with `b_o ≥ 0`.

* `O`: the people (implicit)
* `[Fintype O]`, `[DecidableEq O]`: `O` is finite; equality in `O` can be decided
* `C`: the charge

The strengths are the charges for one unit of the loss of each person. -/
theorem greatest_iff (C : (O → ℝ) → ℝ) :
    (SumsUp C ∧ OnlyGreatest C) ↔ ∃ b : O → ℝ, (∀ o, 0 ≤ b o) ∧ C = greatestLoss b := by
  constructor
  · rintro ⟨hC, ho⟩
    have hb : ∀ o, 0 ≤ C (Pi.single o 1) := fun o => hC.nonneg _
    refine ⟨fun o => C (Pi.single o 1), hb, funext fun x => le_antisymm ?_ ?_⟩
    · refine only_le hC ho x (greatestLoss_nonneg hb x) fun o => ?_
      rw [single_charge hC, max_eq_right (le_max_left _ _)]
      exact le_greatestLoss (fun o => C (Pi.single o 1)) x o
    · refine greatestLoss_le (hC.nonneg x) fun o => ?_
      rw [← single_charge hC]
      have mono : ∀ y z : O → ℝ, y ≤ z → C y ≤ C z := fun y z h => by
        rw [← sup_eq_right.2 h, ho]
        exact le_max_left _ _
      have h0 : C (x ⊔ 0) = C x := by
        rw [ho, hC.free 0 fun _ => le_rfl]
        exact max_eq_left (hC.nonneg x)
      rw [← h0]
      refine (mono _ (Pi.single o (max 0 (x o))) ?_).trans (mono _ _ fun c => ?_)
      · exact Pi.single_mono o (le_max_right _ _)
      · by_cases hc : c = o
        · subst hc
          rw [Pi.single_eq_same, Pi.sup_apply, sup_comm]
          exact le_rfl
        · rw [Pi.single_eq_of_ne hc]
          exact le_sup_right
  · rintro ⟨b, hb, rfl⟩
    exact ⟨greatestLoss_sumsUp hb, greatestLoss_only hb⟩

/-! ### The sum of the changes -/

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {C : E → ℝ}

/-- if two changes are charged, the first one, taken as often as the second one costs, and the
second one, taken as often as the first one costs, may be exchanged for each other for free.

* `[AddCommGroup E]`, `[Module ℝ E]`: `E` is a commutative group; vectors with scalars
* `h0`, `h1`, `h2`, `h3`: `∀ (x : E), 0 ≤ C x`; `∀ (t : ℝ), 0 ≤ t → ∀ (x : E), C (t • x) = t * C x`;
  `∀ (x y : E), C (x + y) ≤ C x + C y`; `∀ (x : E), C x = 0 ∨ C (-x) = 0`
* `E`: a real vector space (implicit)
* `C`: the charge (implicit), with `h0`: not negative, `h1`: `t` times the change costs `t` times as
  much, `h2`: two steps in one cost at most as much as both, `h3`: a change and its reversal are
  never both charged
* `x`, `y`, `hx`, `hy`: two changes that are charged

The result: the exchange costs nothing. -/
theorem exchange_free (h0 : ∀ x, 0 ≤ C x) (h1 : ∀ t : ℝ, 0 ≤ t → ∀ x, C (t • x) = t * C x)
    (h2 : ∀ x y, C (x + y) ≤ C x + C y) (h3 : ∀ x, C x = 0 ∨ C (-x) = 0) {x y : E}
    (hx : 0 < C x) (hy : 0 < C y) : C (C x • y - C y • x) = 0 := by
  by_contra hne
  set a := C x
  set b := C y with hb
  set z := a • y - b • x with hz
  have hc : 0 < C z := lt_of_le_of_ne (h0 z) (Ne.symm hne)
  obtain ⟨t, ht0, hta, htb⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ a ∧ t * b < C z := by
    refine ⟨min a (C z / (2 * b)), lt_min hx (by positivity), min_le_left _ _, ?_⟩
    calc min a (C z / (2 * b)) * b ≤ C z / (2 * b) * b :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hy.le
      _ = C z / 2 := by field_simp
      _ < C z := half_lt_self hc
  have e1 : C z ≤ C (z - t • y) + t * b := by
    have h := h2 (z - t • y) (t • y)
    rwa [sub_add_cancel, h1 t ht0.le] at h
  have e2 : C (-(z - t • y)) = 0 := (h3 _).resolve_left (by linarith)
  have e3 : b * a ≤ 0 + (a - t) * b := by
    have h := h2 (-(z - t • y)) ((a - t) • y)
    rw [e2, h1 _ (sub_nonneg.2 hta), ← hb] at h
    have e : -(z - t • y) + (a - t) • y = b • x := by
      rw [hz, sub_smul]
      abel
    rwa [e, h1 b hy.le] at h
  nlinarith [mul_pos ht0 hy]

/-- the charges of two changes that are charged add up.

* `E`: a real vector space (implicit)
* `[AddCommGroup E]`, `[Module ℝ E]`: `E` is a commutative group; vectors with scalars
* `C`: an element of `E → ℝ`
* `h0`, `h1`, `h2`, `h3`: as in `exchange_free`
* `x`, `y`, `hx`, `hy`: two changes that are charged

The result is the equation. -/
theorem charged_add (h0 : ∀ x, 0 ≤ C x) (h1 : ∀ t : ℝ, 0 ≤ t → ∀ x, C (t • x) = t * C x)
    (h2 : ∀ x y, C (x + y) ≤ C x + C y) (h3 : ∀ x, C x = 0 ∨ C (-x) = 0) {x y : E}
    (hx : 0 < C x) (hy : 0 < C y) : C (x + y) = C x + C y := by
  refine le_antisymm (h2 x y) ?_
  have h := h2 (C y • (x + y)) (C x • y - C y • x)
  have e : C y • (x + y) + (C x • y - C y • x) = (C x + C y) • y := by
    rw [smul_add, add_smul]
    abel
  rw [exchange_free h0 h1 h2 h3 hx hy, e, h1 _ (add_nonneg hx.le hy.le), h1 _ hy.le, add_zero,
    mul_comm (C y)] at h
  exact le_of_mul_le_mul_right h hy

/-- **A charge that never charges a change and its reversal is the positive part of a linear
function.**

* `E`: a real vector space (implicit)
* `[AddCommGroup E]`, `[Module ℝ E]`: `E` is a commutative group; vectors with scalars
* `C`: an element of `E → ℝ`
* `h0`, `h1`, `h2`, `h3`: as in `exchange_free`

The result is a linear function `f` with `C x = max(0, f x)`. -/
theorem oneWay_linear (h0 : ∀ x, 0 ≤ C x) (h1 : ∀ t : ℝ, 0 ≤ t → ∀ x, C (t • x) = t * C x)
    (h2 : ∀ x y, C (x + y) ≤ C x + C y) (h3 : ∀ x, C x = 0 ∨ C (-x) = 0) :
    ∃ f : E →ₗ[ℝ] ℝ, ∀ x, C x = max 0 (f x) := by
  have still : ∀ x y : E, C x = 0 → C (-x) = 0 → C (x + y) = C y := fun x y hx hx' => by
    refine le_antisymm ((h2 x y).trans (by rw [hx, zero_add])) ?_
    have h := h2 (-x) (x + y)
    rwa [neg_add_cancel_left, hx', zero_add] at h
  have both := fun {x y : E} => charged_add (x := x) (y := y) h0 h1 h2 h3
  have tri : ∀ x : E, (0 < C x ∧ C (-x) = 0) ∨ (C x = 0 ∧ 0 < C (-x)) ∨ (C x = 0 ∧ C (-x) = 0) :=
    fun x => by
      rcases (h0 x).lt_or_eq with h | h
      · exact Or.inl ⟨h, (h3 x).resolve_left h.ne'⟩
      · rcases (h0 (-x)).lt_or_eq with h' | h'
        · exact Or.inr (Or.inl ⟨h.symm, h'⟩)
        · exact Or.inr (Or.inr ⟨h.symm, h'.symm⟩)
  -- one change is charged, the other one is charged when reversed
  have mixed : ∀ x y : E, 0 < C x → 0 < C (-y) → C (x + y) - C (-(x + y)) = C x - C (-y) :=
    fun x y hx hy => by
      rcases tri (x + y) with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · have e := both h hy
        rw [add_neg_cancel_right] at e
        linarith
      · have e := both h' hx
        rw [show -(x + y) + x = -y by abel] at e
        linarith
      · have e := still (x + y) (-y) h h'
        rw [add_neg_cancel_right] at e
        linarith
  have add : ∀ x y : E, C (x + y) - C (-(x + y)) = (C x - C (-x)) + (C y - C (-y)) := fun x y => by
    have hn : -(x + y) = -x + -y := neg_add x y
    rcases tri x with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ | ⟨hx, hx'⟩
    · rcases tri y with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ | ⟨hy, hy'⟩
      · have e : C (-(x + y)) = 0 := le_antisymm (by rw [hn]; linarith [h2 (-x) (-y)]) (h0 _)
        linarith [both hx hy]
      · linarith [mixed x y hx hy']
      · have e1 := still y x hy hy'
        have e2 := still (-y) (-x) hy' (by rwa [neg_neg])
        rw [add_comm] at e1 e2
        rw [hn]
        linarith
    · rcases tri y with ⟨hy, hy'⟩ | ⟨hy, hy'⟩ | ⟨hy, hy'⟩
      · have e := mixed y x hy hx'
        rw [add_comm y x] at e
        linarith
      · have e : C (x + y) = 0 := le_antisymm (by linarith [h2 x y]) (h0 _)
        rw [hn]
        rw [hn] at *
        linarith [both hx' hy']
      · have e1 := still y x hy hy'
        have e2 := still (-y) (-x) hy' (by rwa [neg_neg])
        rw [add_comm] at e1 e2
        rw [hn]
        linarith
    · have e1 := still x y hx hx'
      have e2 := still (-x) (-y) hx' (by rwa [neg_neg])
      rw [hn]
      linarith
  refine ⟨{ toFun := fun x => C x - C (-x), map_add' := add, map_smul' := fun t x => ?_ },
    fun x => ?_⟩
  · show C (t • x) - C (-(t • x)) = t * (C x - C (-x))
    rcases le_total 0 t with ht | ht
    · rw [← smul_neg, h1 t ht, h1 t ht]
      ring
    · have e1 : t • x = (-t) • (-x) := by rw [neg_smul_neg]
      have e2 : -(t • x) = (-t) • x := (neg_smul t x).symm
      rw [e2, e1, h1 _ (neg_nonneg.2 ht), h1 _ (neg_nonneg.2 ht)]
      ring
  · show C x = max 0 (C x - C (-x))
    rcases h3 x with h | h
    · rw [h, max_eq_left (by linarith [h0 (-x)])]
    · rw [h, sub_zero, max_eq_right (h0 x)]

end

/-- **The sum of the changes, by axioms.** A charge meets the common axioms and never charges both a
change and its reversal if and only if it is `max(0, Σ_o b_o·x_o)` with `b_o ≥ 0`.

* `O`: the people (implicit)
* `[Fintype O]`, `[DecidableEq O]`: `O` is finite; equality in `O` can be decided
* `C`: the charge

The exchange rates are the charges for one unit of the loss of each person. -/
theorem net_iff (C : (O → ℝ) → ℝ) :
    (SumsUp C ∧ OneWay C) ↔ ∃ b : O → ℝ, (∀ o, 0 ≤ b o) ∧ C = netLoss b := by
  constructor
  · rintro ⟨hC, ho⟩
    obtain ⟨f, hf⟩ := oneWay_linear hC.nonneg hC.scale hC.steps ho
    refine ⟨fun o => f (Pi.single o 1), fun o => ?_, funext fun x => ?_⟩
    · have h : C (-Pi.single o 1) = 0 := hC.free _ fun c => by
        rw [Pi.neg_apply]
        by_cases hc : c = o
        · subst hc
          rw [Pi.single_eq_same]
          norm_num
        · rw [Pi.single_eq_of_ne hc, neg_zero]
      rw [hf, map_neg] at h
      linarith [max_eq_left_iff.1 h]
    · rw [hf, netLoss]
      refine congrArg _ ?_
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum]
      refine sum_congr rfl fun o _ => ?_
      rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  · rintro ⟨b, hb, rfl⟩
    exact ⟨netLoss_sumsUp hb, netLoss_oneWay b⟩

/-! ### What excludes what -/

/-- **At most one person counts**: of two different people, the loss of one costs nothing.

* `O`: the people (implicit)
* `[DecidableEq O]`: equality in `O` can be decided
* `C`: the charge

The result is a proposition. -/
def OneCounts (C : (O → ℝ) → ℝ) : Prop :=
  ∀ o o' : O, o ≠ o' → C (Pi.single o 1) = 0 ∨ C (Pi.single o' 1) = 0

omit [Fintype O] in
/-- the change in which `o` loses one unit and `o'` gains one unit.

* `O`: the people (implicit)
* `[DecidableEq O]`: equality in `O` can be decided
* `o`, `o'`, `h`: two different people

The result: the worse of this change and of no change, for each person, is the loss of `o` alone.
-/
theorem swap_eq {o o' : O} (h : o ≠ o') :
    ((Pi.single o 1 - Pi.single o' 1 : O → ℝ) ⊔ 0 = Pi.single o 1) := by
  funext c
  rw [Pi.sup_apply, Pi.sub_apply, Pi.zero_apply]
  by_cases h1 : c = o
  · subst h1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne h]
    norm_num
  · rw [Pi.single_eq_of_ne h1]
    by_cases h2 : c = o'
    · subst h2
      rw [Pi.single_eq_same]
      norm_num
    · rw [Pi.single_eq_of_ne h2]
      norm_num

omit [Fintype O] in
/-- **Split between the people, and a change and its reversal never both charged**: then at most
one person counts.

* `O`: the people (implicit)
* `[DecidableEq O]`: equality in `O` can be decided
* `C`, `hC`: a charge with the common axioms
* `h1`, `h2`: it is split, and one way

The result is `OneCounts`. -/
theorem splits_oneWay {C : (O → ℝ) → ℝ} (hC : SumsUp C) (h1 : Splits C) (h2 : OneWay C) :
    OneCounts C := by
  have key : ∀ o o' : O, o ≠ o' → C (Pi.single o 1 - Pi.single o' 1) = C (Pi.single o 1) :=
    fun o o' h => by
      rw [sub_eq_add_neg, h1 _ _ fun c => ?_, hC.free (-Pi.single o' 1) fun c => ?_, add_zero]
      · rw [Pi.neg_apply]
        by_cases hc : c = o'
        · subst hc
          rw [Pi.single_eq_same]
          norm_num
        · rw [Pi.single_eq_of_ne hc, neg_zero]
      · by_cases hc : c = o
        · subst hc
          exact Or.inr (by rw [Pi.neg_apply, Pi.single_eq_of_ne h, neg_zero])
        · exact Or.inl (Pi.single_eq_of_ne hc _)
  intro o o' h
  have h3 := h2 (Pi.single o 1 - Pi.single o' 1)
  rwa [neg_sub, key o o' h, key o' o h.symm] at h3

omit [Fintype O] in
/-- **Only the greatest loss, and a change and its reversal never both charged**: then at most one
person counts.

* `O`: the people (implicit)
* `[DecidableEq O]`: equality in `O` can be decided
* `C`, `hC`: a charge with the common axioms
* `h1`, `h2`: it reads the greatest loss only, and is one way

The result is `OneCounts`. -/
theorem oneWay_greatest {C : (O → ℝ) → ℝ} (hC : SumsUp C) (h1 : OnlyGreatest C) (h2 : OneWay C) :
    OneCounts C := by
  have key : ∀ o o' : O, o ≠ o' → C (Pi.single o 1 - Pi.single o' 1) = C (Pi.single o 1) :=
    fun o o' h => by
      have e := h1 (Pi.single o 1 - Pi.single o' 1) 0
      rw [swap_eq h, hC.free 0 fun _ => le_rfl, max_eq_left (hC.nonneg _)] at e
      exact e.symm
  intro o o' h
  have h3 := h2 (Pi.single o 1 - Pi.single o' 1)
  rwa [neg_sub, key o o' h, key o' o h.symm] at h3

omit [Fintype O] in
/-- **Split between the people, and only the greatest loss**: then at most one person counts.

* `O`: the people (implicit)
* `[DecidableEq O]`: equality in `O` can be decided
* `C`: the charge
* `h1`, `h2`: it is split, and reads the greatest loss only

The result is `OneCounts`. -/
theorem splits_greatest {C : (O → ℝ) → ℝ} (h1 : Splits C) (h2 : OnlyGreatest C) :
    OneCounts C := by
  intro o o' h
  have e1 : C (Pi.single o 1 + Pi.single o' 1) = C (Pi.single o 1) + C (Pi.single o' 1) :=
    h1 _ _ fun c => by
      by_cases hc : c = o
      · subst hc
        exact Or.inr (Pi.single_eq_of_ne h _)
      · exact Or.inl (Pi.single_eq_of_ne hc _)
  have e2 : (Pi.single o 1 + Pi.single o' 1 : O → ℝ) = Pi.single o 1 ⊔ Pi.single o' 1 := by
    funext c
    rw [Pi.sup_apply, Pi.add_apply]
    by_cases hc : c = o
    · subst hc
      rw [Pi.single_eq_same, Pi.single_eq_of_ne h]
      norm_num
    · rw [Pi.single_eq_of_ne hc, zero_add]
      by_cases hc' : c = o'
      · subst hc'
        rw [Pi.single_eq_same]
        norm_num
      · rw [Pi.single_eq_of_ne hc', max_self]
  rw [e2, h2] at e1
  rcases max_cases (C (Pi.single o 1)) (C (Pi.single o' 1)) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at e1
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

/-- **If at most one person counts, there is only one charge**, and it meets all axioms.

* `O`: the people (implicit)
* `[Fintype O]`, `[DecidableEq O]`: `O` is finite; equality in `O` can be decided
* `C`, `hC`: a charge with the common axioms
* `h`: at most one person counts

The result is that the three axioms hold. -/
theorem oneCounts_all {C : (O → ℝ) → ℝ} (hC : SumsUp C) (h : OneCounts C) :
    Splits C ∧ OneWay C ∧ OnlyGreatest C := by
  -- the charge is that of the one person who counts
  have key : ∃ b : O → ℝ, (∀ o, 0 ≤ b o) ∧ (∀ o o', o ≠ o' → b o = 0 ∨ b o' = 0) ∧
      ∀ x, C x = ∑ o, b o * max 0 (x o) := by
    refine ⟨fun o => C (Pi.single o 1), fun o => hC.nonneg _, h, fun x => le_antisymm ?_ ?_⟩
    · have h1 : ∀ t : Finset O, C (∑ o ∈ t, Pi.single o (x o)) ≤ ∑ o ∈ t, C (Pi.single o (x o)) :=
        fun t => by
          induction t using Finset.induction_on with
          | empty => rw [sum_empty, sum_empty, hC.free 0 fun _ => le_rfl]
          | insert a t ha ih =>
            rw [sum_insert ha, sum_insert ha]
            exact (hC.steps _ _).trans (add_le_add le_rfl ih)
      have h2 := h1 univ
      rw [Finset.univ_sum_single] at h2
      exact h2.trans (le_of_eq (sum_congr rfl fun o _ => single_charge hC o (x o)))
    · by_cases h0 : ∃ o, C (Pi.single o 1) ≠ 0
      · obtain ⟨o, ho⟩ := h0
        have h1 : ∀ c, c ≠ o → C (Pi.single c 1) = 0 := fun c hc => (h c o hc).resolve_right ho
        refine le_trans (le_of_eq ((sum_eq_single o (fun c _ hc => ?_)
          fun ho' => absurd (mem_univ o) ho').trans (single_charge hC o (x o)).symm)) ?_
        · exact mul_eq_zero_of_left (h1 c hc) _
        -- the changes of the others cost nothing
        have h2 : ∀ t : Finset O, o ∉ t → C (-∑ c ∈ t, Pi.single c (x c)) = 0 := fun t => by
          induction t using Finset.induction_on with
          | empty => exact fun _ => by rw [sum_empty, neg_zero, hC.free 0 fun _ => le_rfl]
          | insert a t ha ih =>
            intro hoa
            rw [Finset.mem_insert, not_or] at hoa
            refine le_antisymm ?_ (hC.nonneg _)
            rw [sum_insert ha, neg_add]
            refine (hC.steps _ _).trans (le_of_eq ?_)
            rw [ih hoa.2, add_zero, ← Pi.single_neg, single_charge hC, h1 a (Ne.symm hoa.1),
              zero_mul]
        have h3 := hC.steps x (-∑ c ∈ univ.erase o, Pi.single c (x c))
        rw [h2 _ (Finset.notMem_erase o _), add_zero] at h3
        refine (le_of_eq (congrArg C ?_)).trans h3
        conv_rhs => lhs; rw [← Finset.univ_sum_single x]
        rw [← Finset.add_sum_erase _ _ (mem_univ o), add_neg_cancel_right]
      · refine (sum_eq_zero fun o _ => ?_).le.trans (hC.nonneg x)
        exact mul_eq_zero_of_left (not_not.1 fun h => h0 ⟨o, h⟩) _
  obtain ⟨b, hb, h1, hx⟩ := key
  have eC : C = eachLoss b := funext hx
  refine ⟨eC ▸ eachLoss_splits b, ?_, ?_⟩
  · have e : C = netLoss b := funext fun x => by
      rw [hx, netLoss]
      by_cases h0 : ∃ o, b o ≠ 0
      · obtain ⟨o, ho⟩ := h0
        have h2 : ∀ c, c ≠ o → b c = 0 := fun c hc => (h1 c o hc).resolve_right ho
        rw [sum_eq_single o (fun c _ hc => by rw [h2 c hc, zero_mul])
          (fun ho' => absurd (mem_univ o) ho'), sum_eq_single o
          (fun c _ hc => by rw [h2 c hc, zero_mul]) (fun ho' => absurd (mem_univ o) ho'),
          max_zero_scale (hb o)]
      · have h2 : ∀ o, b o = 0 := fun o => not_not.1 fun h => h0 ⟨o, h⟩
        rw [sum_eq_zero fun o _ => by rw [h2, zero_mul],
          sum_eq_zero fun o _ => by rw [h2, zero_mul], max_self]
    exact e ▸ netLoss_oneWay b
  · have e : C = greatestLoss b := funext fun x => by
      rw [hx]
      refine le_antisymm ?_ (greatestLoss_le (sum_nonneg fun o _ => mul_nonneg (hb o)
        (le_max_left _ _)) fun o => single_le_sum (f := fun o => b o * max 0 (x o))
          (fun o _ => mul_nonneg (hb o) (le_max_left _ _)) (mem_univ o))
      by_cases h0 : ∃ o, b o ≠ 0
      · obtain ⟨o, ho⟩ := h0
        rw [sum_eq_single o (fun c _ hc => by rw [(h1 c o hc).resolve_right ho, zero_mul])
          fun ho' => absurd (mem_univ o) ho']
        exact le_greatestLoss b x o
      · refine (sum_eq_zero fun o _ => ?_).le.trans (greatestLoss_nonneg hb x)
        rw [not_not.1 fun h => h0 ⟨o, h⟩, zero_mul]
    exact e ▸ greatestLoss_only hb

/-- **The three axioms exclude each other in pairs**, unless at most one person counts.

* `O`: the people (implicit)
* `[Fintype O]`, `[DecidableEq O]`: `O` is finite; equality in `O` can be decided
* `C`, `hC`: a charge with the common axioms

The result: each two of the three axioms hold together if and only if at most one person counts. -/
theorem losses_exclude {C : (O → ℝ) → ℝ} (hC : SumsUp C) :
    ((Splits C ∧ OneWay C) ↔ OneCounts C) ∧ ((Splits C ∧ OnlyGreatest C) ↔ OneCounts C) ∧
      ((OneWay C ∧ OnlyGreatest C) ↔ OneCounts C) :=
  ⟨⟨fun h => splits_oneWay hC h.1 h.2, fun h => ⟨(oneCounts_all hC h).1, (oneCounts_all hC h).2.1⟩⟩,
    ⟨fun h => splits_greatest h.1 h.2,
      fun h => ⟨(oneCounts_all hC h).1, (oneCounts_all hC h).2.2⟩⟩,
    ⟨fun h => oneWay_greatest hC h.2 h.1, fun h => (oneCounts_all hC h).2⟩⟩

/-! ### Whose loss is seen -/

omit [DecidableEq O] in
/-- each loss for itself sees every loss, if everybody counts.

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`, `hb`: the strengths, all of them positive

The result is `SeesEach`. -/
theorem eachLoss_sees {b : O → ℝ} (hb : ∀ o, 0 < b o) : SeesEach (eachLoss b) := fun x o h =>
  (mul_pos (hb o) (lt_max_of_lt_right h)).trans_le (single_le_sum (f := fun o => b o * max 0 (x o))
    (fun o _ => mul_nonneg (hb o).le (le_max_left _ _)) (mem_univ o))

omit [DecidableEq O] in
/-- the greatest loss sees every loss, if everybody counts.

* `O`: the people (implicit)
* `[Fintype O]`: `O` is finite
* `b`, `hb`: the strengths, all of them positive

The result is `SeesEach`. -/
theorem greatestLoss_sees {b : O → ℝ} (hb : ∀ o, 0 < b o) : SeesEach (greatestLoss b) :=
  fun x o h => (mul_pos (hb o) (lt_max_of_lt_right h)).trans_le (le_greatestLoss b x o)

omit [Fintype O] in
/-- **Whoever charges every loss of anybody charges some changes in both directions**, as soon as
there are two people.

* `O`: the people (implicit)
* `[DecidableEq O]`: equality in `O` can be decided
* `C`: the charge
* `h1`, `h2`: every loss is seen, and a change and its reversal are never both charged
* `o`, `o'`: two people

The result is `o = o'`. -/
theorem sees_oneWay {C : (O → ℝ) → ℝ} (h1 : SeesEach C) (h2 : OneWay C) (o o' : O) : o = o' := by
  by_contra h
  have e1 : 0 < C (Pi.single o 1 - Pi.single o' 1) := h1 _ o (by
    rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne h]
    norm_num)
  have e2 : 0 < C (-(Pi.single o 1 - Pi.single o' 1)) := h1 _ o' (by
    rw [neg_sub, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h)]
    norm_num)
  rcases h2 (Pi.single o 1 - Pi.single o' 1) with h3 | h3
  · exact e1.ne' h3
  · exact e2.ne' h3

end

end SafeAgents.Constrained
