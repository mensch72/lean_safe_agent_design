import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions that several topics share

* `IsLaw`: a probability law on finitely many things, as a function; mixtures of laws are laws;
* `players`: a group of players, each with the number of humans it stands for;
* `leastOf`: the entries of a list at which a function is least.

They stand here so that each is defined once; until batch 73 every topic had its own copy.

**Status**: definitions, for review.
-/

namespace SafeAgents

/-- **A probability law on finitely many things**: the numbers are not negative, their sum is 1.

* `ι`: the points of the law, finitely many (implicit)
* `[Fintype ι]`: `ι` is finite
* `p`: the numbers

The result is a proposition. -/
def IsLaw {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

/-- a mixture of laws is a law.

* `ι`, `K`: the points of the laws, and the parts of the mixture (implicit)
* `[Fintype ι]`, `[Fintype K]`: both are finite
* `w`: the weights of the mixture (implicit), with `hw`: a law
* `hw`, `hs`: `IsLaw w`; `∀ (k : K), IsLaw (s k)`
* `s`: the laws that are mixed (implicit), with `hs`: each is a law

The result is the claim about the mixture. -/
theorem IsLaw.mix {ι K : Type*} [Fintype ι] [Fintype K] {w : K → ℝ} (hw : IsLaw w)
    {s : K → ι → ℝ} (hs : ∀ k, IsLaw (s k)) : IsLaw fun i => ∑ k, w k * s k i :=
  ⟨fun i => Finset.sum_nonneg fun k _ => mul_nonneg (hw.1 k) ((hs k).1 i), by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (hs _).2, mul_one, hw.2]⟩

/-- a mixture of two laws is a law.

* `ι`: the points of the laws (implicit)
* `[Fintype ι]`: `ι` is finite
* `b`, `b'`: the two, with `hb`, `hb'`: laws
* `hb`, `hb'`, `h0`, `h1`: `IsLaw b`; `IsLaw b'`; `0 ≤ c`; `c ≤ 1`
* `c`: the weight of the first, with `h0`, `h1`: between 0 and 1

The result is the claim about the mixture. -/
theorem IsLaw.mix_two {ι : Type*} [Fintype ι] {b b' : ι → ℝ} (hb : IsLaw b) (hb' : IsLaw b')
    {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : IsLaw fun j => c * b j + (1 - c) * b' j :=
  ⟨fun j => add_nonneg (mul_nonneg h0 (hb.1 j)) (mul_nonneg (sub_nonneg.2 h1) (hb'.1 j)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hb.2, hb'.2]; ring⟩

/-- some point of a law has a positive chance.

* `ι`: the points of the law (implicit)
* `[Fintype ι]`: `ι` is finite
* `p`: the chances (implicit), with `hp`: a law
* `hp`: `IsLaw p`

The result is the existence of the point. -/
theorem IsLaw.exists_ne {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsLaw p) : ∃ i, 0 < p i := by
  by_contra! h
  have h1 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h i
  rw [hp.2] at h1
  linarith

/-- **A group, given as a family**: each player with the number of humans it stands for and with
what each of these humans has.

* `H`: the players, finitely many (implicit)
* `X`: what a human can have: a power, a situation, a whole life (implicit)
* `[Fintype H]`: `H` is finite
* `ω`: how many humans each player stands for
* `x`: what each player has

The result is a multiset of pairs (number of humans, what they have); the names are gone. -/
def players {H X : Type*} [Fintype H] (ω : H → ℝ) (x : H → X) : Multiset (ℝ × X) :=
  Finset.univ.val.map fun h => (ω h, x h)

/-- **The entries of a list at which a function is least**, in the order of the list.

* `K`: the values
* `α`: the entries, for example actions
* `[LinearOrder K]`: values are compared
* `l`: the list
* `f`: the function

The result is the sublist of the entries `a` with `f a ≤ f b` for all `b` in `l`. -/
def leastOf {K : Type*} [LinearOrder K] {α : Type*} (l : List α) (f : α → K) : List α :=
  l.filter fun a => l.all fun b => decide (f a ≤ f b)

end SafeAgents
