import Mathlib.Topology.Sion
import SafeAgents.Models.Basics

/-!
# What a person can make sure of, whatever the others do

A person has a goal and finitely many options. The others, that is, all other people and the robot,
have finitely many options, too. A table `M` says for each option `a` of the person and each option
`b` of the others how probable it is that the goal is reached. The person may draw a lot over the
own options (`ownMix`), and the others may do so as well (`otherMix`).

**The minimax theorem** (`exists_value`, due to von Neumann): there is one number that some lot of
the person makes sure against everything that the others can do, and that some lot of the others
does not let the person exceed. This is `sureHidden M`. Nobody has to see the lot of the other side;
that is why the number is called hidden.

* `sureHidden_opposite`: what the others can make sure of for the opposite goal is what is left.
* `sureHidden_scale`, `sureHidden_side`: a common factor goes through, and if two games are played
  side by side and both goals are wanted, the sure chances are multiplied. The metric of the
  published note multiplies chances in the same way.

`OthersReadings.lean` says which axioms leave this number, and which ones leave others.
-/

namespace SafeAgents.Others

open Finset

variable {A B : Type} [Fintype A] [Fintype B]

/-- the mean of the column `b` of a table, taken with weights `x` for the rows: what a lot of the
person gives against one option of the others.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `x`: the lot of the person: a weight for each own option
* `M`: a number for each pair of options, such as the chance of the goal
* `b`: an option of the others

The result is a number. -/
noncomputable def ownMix (x : A → ℝ) (M : A → B → ℝ) (b : B) : ℝ := ∑ a, x a * M a b

/-- the mean of the row `a` of a table, taken with weights `y` for the columns: what a lot of the
others gives against one option of the person.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype B]`: finitely many options of the others
* `y`: the lot of the others: a weight for each of their options
* `M`: a number for each pair of options, such as the chance of the goal
* `a`: an option of the person

The result is a number. -/
noncomputable def otherMix (y : B → ℝ) (M : A → B → ℝ) (a : A) : ℝ := ∑ b, y b * M a b

/-- if both sides draw a lot, it does not matter over which of the two lots one takes the mean
first.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `x`: the lot of the person: a weight for each own option
* `y`: the lot of the others: a weight for each of their options
* `M`: a number for each pair of options, such as the chance of the goal

The result is an equation. -/
theorem mix_swap (x : A → ℝ) (y : B → ℝ) (M : A → B → ℝ) :
    ∑ b, y b * ownMix x M b = ∑ a, x a * otherMix y M a := by
  simp only [ownMix, otherMix, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring

/-- a mean of numbers that are all at least `c` is at least `c`.

* `I`: a finite list (implicit)
* `[Fintype I]`: the list is finite
* `p`: the weights (implicit)
* `hp`: `IsLaw p`
* `z`: numbers (implicit)
* `c`: a number (implicit)
* `h`: `∀ (i : I), c ≤ z i`

The result is an inequality. -/
theorem le_mean {I : Type} [Fintype I] {p : I → ℝ} (hp : IsLaw p) {z : I → ℝ} {c : ℝ}
    (h : ∀ i, c ≤ z i) : c ≤ ∑ i, p i * z i := by
  calc c = ∑ i, p i * c := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

/-- a mean of numbers that are all at most `c` is at most `c`.

* `I`: a finite list (implicit)
* `[Fintype I]`: the list is finite
* `p`: the weights (implicit)
* `hp`: `IsLaw p`
* `z`: numbers (implicit)
* `c`: a number (implicit)
* `h`: `∀ (i : I), z i ≤ c`

The result is an inequality. -/
theorem mean_le {I : Type} [Fintype I] {p : I → ℝ} (hp : IsLaw p) {z : I → ℝ} {c : ℝ}
    (h : ∀ i, z i ≤ c) : ∑ i, p i * z i ≤ c := by
  calc _ ≤ ∑ i, p i * c := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
    _ = c := by rw [← sum_mul, hp.2, one_mul]

/-- what one lot of the person makes sure of is at most what some lot of the others still allows.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `M`: a number for each pair of options, such as the chance of the goal (implicit)
* `x`: the lot of the person: a weight for each own option (implicit)
* `y`: the lot of the others: a weight for each of their options (implicit)
* `v`: what the lot of the person makes sure of (implicit)
* `w`: what the lot of the others allows at most (implicit)
* `hx`: `IsLaw x`
* `h1`: `∀ (b : B), v ≤ ownMix x M b`
* `hy`: `IsLaw y`
* `h2`: `∀ (a : A), otherMix y M a ≤ w`

The result is the inequality `v ≤ w`. -/
theorem sure_le_prevented {M : A → B → ℝ} {x : A → ℝ} {y : B → ℝ} {v w : ℝ} (hx : IsLaw x)
    (h1 : ∀ b, v ≤ ownMix x M b) (hy : IsLaw y) (h2 : ∀ a, otherMix y M a ≤ w) : v ≤ w :=
  (le_mean hy h1).trans ((mix_swap x y M).trans_le (mean_le hx h2))

/-- a mixture of two laws is a law.

* `I`: a finite list (implicit)
* `[Fintype I]`: the list is finite

The result: the laws on `I` form a convex set. -/
theorem laws_convex {I : Type} [Fintype I] : Convex ℝ {p : I → ℝ | IsLaw p} :=
  fun p hp q hq s t hs ht hst => ⟨fun i => add_nonneg (mul_nonneg hs (hp.1 i))
    (mul_nonneg ht (hq.1 i)), by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum, hp.2, hq.2,
        mul_one, hst]⟩

/-- the laws on a finite set form a closed and bounded set.

* `I`: a finite list (implicit)
* `[Fintype I]`: the list is finite

The result: the set of all laws on `I` is compact. -/
theorem laws_compact {I : Type} [Fintype I] : IsCompact {p : I → ℝ | IsLaw p} := by
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun p hp i _ => ⟨hp.1 i, hp.2 ▸ single_le_sum (fun j _ => hp.1 j) (mem_univ i)⟩
  have e : {p : I → ℝ | IsLaw p} = (⋂ i, {p | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
    ext p
    simp [IsLaw]
  rw [e]
  exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- the law that picks the point `i` for certain is a law.

* `I`: a finite list (implicit)
* `[Fintype I]`: the list is finite
* `[DecidableEq I]`: it can be decided whether two entries are the same
* `i`: the point

The result: `Pi.single i 1` is a law. -/
theorem point_law {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    IsLaw (Pi.single i (1 : ℝ) : I → ℝ) :=
  ⟨fun j => by by_cases h : j = i <;> simp [h], by simp⟩

/-- **The minimax theorem.** There is a number that some lot of the person makes sure against each
option of the others, and that some lot of the others does not let the person exceed with any
option.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `M`: a number for each pair of options, such as the chance of the goal

The result: a number `v`, a lot `x` of the person and a lot `y` of the others with these two
properties. -/
theorem exists_value [Nonempty A] [Nonempty B] (M : A → B → ℝ) :
    ∃ v : ℝ, (∃ x : A → ℝ, IsLaw x ∧ ∀ b, v ≤ ownMix x M b) ∧
      ∃ y : B → ℝ, IsLaw y ∧ ∀ a, otherMix y M a ≤ v := by
  classical
  let f : (B → ℝ) → (A → ℝ) → ℝ := fun y x => ∑ a, x a * ∑ b, y b * M a b
  have e : ∀ y x, f y x = ∑ b, y b * ∑ a, x a * M a b := fun y x => (mix_swap x y M).symm
  have c1 : ∀ x, Continuous fun y => f y x := fun x => by fun_prop
  have c2 : ∀ y, Continuous fun x => f y x := fun y => by fun_prop
  have q1 : ∀ x, QuasiconvexOn ℝ {p | IsLaw p} fun y => f y x := fun x =>
    ConvexOn.quasiconvexOn ⟨laws_convex, fun p _ q _ s t _ _ _ => by
      simp only [e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum]
      exact le_of_eq (congrArg₂ _ (sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring)
        (sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring))⟩
  have q2 : ∀ y, QuasiconcaveOn ℝ {p | IsLaw p} fun x => f y x := fun y =>
    ConcaveOn.quasiconcaveOn ⟨laws_convex, fun p _ q _ s t _ _ _ => by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_sum]
      exact le_of_eq (congrArg₂ _ (sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring)
        (sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring))⟩
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨b₀⟩ := ‹Nonempty B›
  obtain ⟨y, hy, x, hx, h⟩ := Sion.exists_isSaddlePointOn (f := f)
    ⟨_, point_law b₀⟩ laws_convex laws_compact
    (fun x _ => (c1 x).lowerSemicontinuous.lowerSemicontinuousOn _) (fun x _ => q1 x)
    laws_convex ⟨_, point_law a₀⟩ laws_compact
    (fun y _ => (c2 y).upperSemicontinuous.upperSemicontinuousOn _) (fun y _ => q2 y)
  refine ⟨f y x, ⟨x, hx, fun b => ?_⟩, y, hy, fun a => ?_⟩
  · have := h (Pi.single b 1) (point_law b) x hx
    rwa [e (Pi.single b 1), Finset.sum_eq_single b (fun c _ hc => by simp [hc])
      (fun hb => absurd (mem_univ b) hb), Pi.single_eq_same, one_mul] at this
  · have := h y hy (Pi.single a 1) (point_law a)
    simp only [f] at this ⊢
    rwa [Finset.sum_eq_single a (fun c _ hc => by simp [hc])
      (fun hb => absurd (mem_univ a) hb), Pi.single_eq_same, one_mul] at this

variable [Nonempty A] [Nonempty B]

/-- **the sure chance if nobody sees what the other side chooses**: the greatest number that a lot
of the person makes sure of, whatever the others do.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `M`: a number for each pair of options, such as the chance of the goal

The result is a number. -/
noncomputable def sureHidden (M : A → B → ℝ) : ℝ := (exists_value M).choose

/-- what defines the sure chance: a lot of the person that makes it sure, and a lot of the others
that allows no more.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `M`: a number for each pair of options, such as the chance of the goal

The result: the two lots with their properties. -/
theorem sureHidden_spec (M : A → B → ℝ) :
    (∃ x : A → ℝ, IsLaw x ∧ ∀ b, sureHidden M ≤ ownMix x M b) ∧
      ∃ y : B → ℝ, IsLaw y ∧ ∀ a, otherMix y M a ≤ sureHidden M := (exists_value M).choose_spec

/-- what some lot of the person makes sure of is at most the sure chance.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `M`: a number for each pair of options, such as the chance of the goal (implicit)
* `x`: the lot of the person: a weight for each own option (implicit)
* `hx`: `IsLaw x`
* `v`: a number (implicit)
* `h`: `∀ (b : B), v ≤ ownMix x M b`

The result is an inequality. -/
theorem le_sureHidden {M : A → B → ℝ} {x : A → ℝ} (hx : IsLaw x) {v : ℝ}
    (h : ∀ b, v ≤ ownMix x M b) : v ≤ sureHidden M :=
  let ⟨_, _, hy, h2⟩ := sureHidden_spec M
  sure_le_prevented hx h hy h2

/-- what some lot of the others does not let the person exceed is at least the sure chance.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `M`: a number for each pair of options, such as the chance of the goal (implicit)
* `y`: the lot of the others: a weight for each of their options (implicit)
* `hy`: `IsLaw y`
* `w`: a number (implicit)
* `h`: `∀ (a : A), otherMix y M a ≤ w`

The result is an inequality. -/
theorem sureHidden_le {M : A → B → ℝ} {y : B → ℝ} (hy : IsLaw y) {w : ℝ}
    (h : ∀ a, otherMix y M a ≤ w) : sureHidden M ≤ w :=
  let ⟨⟨_, hx, h1⟩, _⟩ := sureHidden_spec M
  sure_le_prevented hx h1 hy h

/-- a number is the sure chance if some lot of the person makes it sure and some lot of the others
allows no more.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `M`: a number for each pair of options, such as the chance of the goal (implicit)
* `x`: the lot of the person: a weight for each own option (implicit)
* `hx`: `IsLaw x`
* `y`: the lot of the others: a weight for each of their options (implicit)
* `hy`: `IsLaw y`
* `v`: a number (implicit)
* `h1`: `∀ (b : B), v ≤ ownMix x M b`
* `h2`: `∀ (a : A), otherMix y M a ≤ v`

The result is an equation. -/
theorem sureHidden_eq {M : A → B → ℝ} {x : A → ℝ} (hx : IsLaw x) {y : B → ℝ} (hy : IsLaw y) {v : ℝ}
    (h1 : ∀ b, v ≤ ownMix x M b) (h2 : ∀ a, otherMix y M a ≤ v) : sureHidden M = v :=
  le_antisymm (sureHidden_le hy h2) (le_sureHidden hx h1)

/-- **the sure chance is the greatest number that some lot of the person makes sure of.**

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `M`: a number for each pair of options, such as the chance of the goal

The result: it is one of these numbers, and none of them is greater. -/
theorem sureHidden_isGreatest (M : A → B → ℝ) :
    IsGreatest {v | ∃ x : A → ℝ, IsLaw x ∧ ∀ b, v ≤ ownMix x M b} (sureHidden M) :=
  ⟨(sureHidden_spec M).1, fun _ ⟨_, hx, h⟩ => le_sureHidden hx h⟩

/-- the sure chance is also the least number that some lot of the others does not let the person
exceed.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `M`: a number for each pair of options, such as the chance of the goal

The result: it is one of these numbers, and none of them is less. -/
theorem sureHidden_isLeast (M : A → B → ℝ) :
    IsLeast {w | ∃ y : B → ℝ, IsLaw y ∧ ∀ a, otherMix y M a ≤ w} (sureHidden M) :=
  ⟨(sureHidden_spec M).2, fun _ ⟨_, hy, h⟩ => sureHidden_le hy h⟩

/-- **what is left for the opposite goal**: if the others want that the goal is missed, their sure
chance is 1 minus the sure chance of the person.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `M`: a number for each pair of options, such as the chance of the goal

The result is an equation. -/
theorem sureHidden_opposite (M : A → B → ℝ) :
    sureHidden (fun b a => 1 - M a b) = 1 - sureHidden M := by
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := sureHidden_spec M
  have e1 : ∀ a, ownMix y (fun b a => 1 - M a b) a = 1 - otherMix y M a := fun a => by
    simp only [ownMix, otherMix, mul_sub, mul_one, sum_sub_distrib, hy.2]
  have e2 : ∀ b, otherMix x (fun b a => 1 - M a b) b = 1 - ownMix x M b := fun b => by
    simp only [ownMix, otherMix, mul_sub, mul_one, sum_sub_distrib, hx.2]
  exact sureHidden_eq hy hx (fun a => by rw [e1]; linarith [h2 a]) fun b => by
    rw [e2]; linarith [h1 b]

/-- a factor that all entries have in common goes through.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `c`: the factor (implicit)
* `hc`: `0 ≤ c`
* `M`: a number for each pair of options, such as the chance of the goal

The result is an equation. -/
theorem sureHidden_scale {c : ℝ} (hc : 0 ≤ c) (M : A → B → ℝ) :
    sureHidden (fun a b => c * M a b) = c * sureHidden M := by
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := sureHidden_spec M
  have e1 : ∀ b, ownMix x (fun a b => c * M a b) b = c * ownMix x M b := fun b => by
    simp only [ownMix, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have e2 : ∀ a, otherMix y (fun a b => c * M a b) a = c * otherMix y M a := fun a => by
    simp only [otherMix, mul_sum]
    exact sum_congr rfl fun b _ => by ring
  exact sureHidden_eq hx hy (fun b => by rw [e1]; exact mul_le_mul_of_nonneg_left (h1 b) hc)
    fun a => by rw [e2]; exact mul_le_mul_of_nonneg_left (h2 a) hc

/-- two lots that are drawn independently form one lot over the pairs.

* `I`: a first finite list (implicit)
* `J`: a second finite list (implicit)
* `[Fintype I]`: the list is finite
* `[Fintype J]`: the second list is finite
* `p`: a law on the first list (implicit)
* `q`: a law on the second list (implicit)
* `hp`: `IsLaw p`
* `hq`: `IsLaw q`

The result: the products are a law on the pairs. -/
theorem prodLaw {I J : Type} [Fintype I] [Fintype J] {p : I → ℝ} {q : J → ℝ} (hp : IsLaw p)
    (hq : IsLaw q) : IsLaw fun k : I × J => p k.1 * q k.2 := by
  refine ⟨fun k => mul_nonneg (hp.1 _) (hq.1 _), ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, hq.2, mul_one, hp.2]

/-- **two games side by side**: if a person plays two games at the same time and wants both goals,
the sure chances are multiplied. The others may tie their play in one game to their play in the
other one; this does not help them.

* `A`: the options of the person in the first game (implicit)
* `B`: the options of the others in the first game (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `[Nonempty A]`: the person has at least one option
* `[Nonempty B]`: the others have at least one option
* `A'`: the options of the person in the second game (implicit)
* `B'`: the options of the others in the second game (implicit)
* `[Fintype A']`: the second list of the person is finite
* `[Fintype B']`: the second list of the others is finite
* `[Nonempty A']`: the second list of the person has an entry
* `[Nonempty B']`: the second list of the others has an entry
* `M`: the table of the first game (implicit)
* `hM`: `∀ (a : A) (b : B), 0 ≤ M a b`
* `N`: the table of the second game (implicit)
* `hN`: `∀ (a : A') (b : B'), 0 ≤ N a b`

The result is an equation. -/
theorem sureHidden_side {A' B' : Type} [Fintype A'] [Fintype B'] [Nonempty A'] [Nonempty B']
    {M : A → B → ℝ} (hM : ∀ a b, 0 ≤ M a b) {N : A' → B' → ℝ} (hN : ∀ a b, 0 ≤ N a b) :
    sureHidden (fun (a : A × A') (b : B × B') => M a.1 b.1 * N a.2 b.2) =
      sureHidden M * sureHidden N := by
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := sureHidden_spec M
  obtain ⟨⟨x', hx', h1'⟩, y', hy', h2'⟩ := sureHidden_spec N
  have m0 : 0 ≤ sureHidden M := by
    obtain ⟨a⟩ := ‹Nonempty A›
    exact (sum_nonneg fun b _ => mul_nonneg (hy.1 b) (hM a b)).trans (h2 a)
  have n0 : 0 ≤ sureHidden N := by
    obtain ⟨a⟩ := ‹Nonempty A'›
    exact (sum_nonneg fun b _ => mul_nonneg (hy'.1 b) (hN a b)).trans (h2' a)
  have e1 : ∀ b : B × B', ownMix (fun k : A × A' => x k.1 * x' k.2)
      (fun a b => M a.1 b.1 * N a.2 b.2) b = ownMix x M b.1 * ownMix x' N b.2 := fun b => by
    simp only [ownMix, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by ring
  have e2 : ∀ a : A × A', otherMix (fun k : B × B' => y k.1 * y' k.2)
      (fun a b => M a.1 b.1 * N a.2 b.2) a = otherMix y M a.1 * otherMix y' N a.2 := fun a => by
    simp only [otherMix, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring
  refine sureHidden_eq (prodLaw hx hx') (prodLaw hy hy') (fun b => ?_) fun a => ?_
  · rw [e1]
    exact mul_le_mul (h1 _) (h1' _) n0 (m0.trans (h1 _))
  · rw [e2]
    exact mul_le_mul (h2 _) (h2' _) (sum_nonneg fun b _ => mul_nonneg (hy'.1 b) (hN _ b)) m0

end SafeAgents.Others
