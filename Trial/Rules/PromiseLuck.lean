import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Handing a promised level on after luck: the same fraction

The robot has promised the principal a chance `y` of attaining a goal (`Trial/Rules/Promise.lean`).
Then chance decides between several branches, and everybody sees the result. In branch `i`, which
comes with probability `p_i`, the best chance that the robot can still give is `B_i`. Which level
`y_i` does the promise have there? The levels must have the mean `y`, and `0 ≤ y_i ≤ B_i`. That
leaves many ways. This file and `Trial/Rules/PromiseLuckLevel.lean` say which properties lead to
which way; nothing here says which properties a promise should have.

The properties (a rule is a function `R` from lots, levels and branches to levels, `HandOn`):

| property | what it says |
|---|---|
| `AxiomKeeps` | the mean of the levels after the lot is the level before it |
| `AxiomPossible` | no level is negative, and none is greater than what is possible in its branch |
| `AxiomOwnBranch` | the level of a branch reads only `B̄`, `y` and its own `B_i` |
| `AxiomAlike` | branches with the same best chance get the same level |
| `AxiomStages` | luck at once, or first a group and then a branch in it: no difference |

**The theorems.**

* `fraction_iff_own`: the first three hold iff `y_i = (y/B̄)·B_i`: in every branch the same
  fraction of what is possible.
* `fraction_iff_stages`: the same with `AxiomAlike` and `AxiomStages` in place of `AxiomOwnBranch`.
* `ownBranch_iff`: without `AxiomPossible` one number stays free, `y_i = y + c(B̄,y)·(B_i − B̄)`.
  With `c = 0` every branch keeps the level, with `c = 1` it keeps the shortfall `B̄ − y`; both can
  promise what is not possible.

The second file has two other ways: the same level wherever it is possible, and the same shortfall
wherever something is promised.
-/

namespace SafeAgents.Constrained

/-! ### Lots whose result is seen -/

/-- **A lot whose result is seen**, before the robot acts on.

* `ι`: the branches -/
@[ext]
structure Luck (ι : Type) where
  /-- the probability of each branch -/
  prob : ι → ℝ
  /-- the best chance of attaining the goal that the robot can still give in each branch -/
  best : ι → ℝ

/-- **A rule for handing a level on**: for every finite set of branches, every lot and every level
before the lot, a level for each branch. -/
abbrev HandOn := ∀ (ι : Type) [Fintype ι], Luck ι → ℝ → ι → ℝ

namespace Luck

section

variable {ι κ : Type} [Fintype ι]

/-- **The laws of a lot**: positive probabilities with sum 1, and chances between 0 and 1.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`: the lot

The result is a proposition. -/
structure Ok (L : Luck ι) : Prop where
  /-- every branch can come

  * `i`: the branch -/
  prob_pos : ∀ i, 0 < L.prob i
  /-- the probabilities add up to 1 -/
  prob_sum : ∑ i, L.prob i = 1
  /-- no best chance is negative

  * `i`: the branch -/
  best_nonneg : ∀ i, 0 ≤ L.best i
  /-- no best chance is greater than 1

  * `i`: the branch -/
  best_le_one : ∀ i, L.best i ≤ 1

/-- **The best chance before the lot**: the mean `B̄` of the best chances after it.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`: the lot

The result is a real number. -/
def mean (L : Luck ι) : ℝ := ∑ i, L.prob i * L.best i

/-- **A lot and a level that can be promised before it.**

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`: the lot
* `y`: the level

The result is a proposition. -/
structure Fits (L : Luck ι) (y : ℝ) : Prop where
  /-- the lot obeys its laws -/
  ok : L.Ok
  /-- the level is not negative -/
  nonneg : 0 ≤ y
  /-- the level is at most the best chance before the lot -/
  le_mean : y ≤ L.mean

/-- **Luck in stages, first stage**: which group of branches comes.

* `ι`, `[Fintype ι]`, `κ`, `[DecidableEq κ]`: the branches, finitely many, and the groups, which can
  be compared (implicit)
* `L`: the lot
* `g`: the group of each branch

The result is a lot between the groups; the best chance of a group is the mean of the best chances
of its branches. -/
noncomputable def groups [DecidableEq κ] (L : Luck ι) (g : ι → κ) : Luck κ where
  prob := fun k => ∑ i with g i = k, L.prob i
  best := fun k => (∑ i with g i = k, L.prob i * L.best i) / ∑ i with g i = k, L.prob i

/-- **Luck in stages, second stage**: which branch of the group comes.

* `ι`, `[Fintype ι]`, `κ`, `[DecidableEq κ]`: the branches, finitely many, and the groups, which can
  be compared (implicit)
* `L`: the lot
* `g`: the group of each branch
* `k`: the group that has come

The result is a lot between the branches of the group. -/
noncomputable def inside [DecidableEq κ] (L : Luck ι) (g : ι → κ) (k : κ) :
    Luck {j // g j = k} where
  prob := fun j => L.prob j / ∑ i with g i = k, L.prob i
  best := fun j => L.best j

end

end Luck

/-! ### Properties of a rule for handing a level on -/

/-- **The level is kept on average.**

* `R`: the rule for handing a level on

The result is a proposition. -/
def AxiomKeeps (R : HandOn) : Prop := ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y →
  ∑ i, L.prob i * R ι L y i = y

/-- **No branch gets less than nothing or more than is possible.**

* `R`: the rule for handing a level on

The result is a proposition. -/
def AxiomPossible (R : HandOn) : Prop := ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y →
  ∀ i, 0 ≤ R ι L y i ∧ R ι L y i ≤ L.best i

/-- **The level of a branch reads only its own best chance**, next to the best chance and the level
before the lot.

* `R`: the rule for handing a level on

The result is a proposition. -/
def AxiomOwnBranch (R : HandOn) : Prop := ∃ f : ℝ → ℝ → ℝ → ℝ,
  ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y → ∀ i, R ι L y i = f L.mean y (L.best i)

/-- **Branches with the same best chance get the same level.**

* `R`: the rule for handing a level on

The result is a proposition. -/
def AxiomAlike (R : HandOn) : Prop := ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y →
  ∀ i j, L.best i = L.best j → R ι L y i = R ι L y j

/-- **Luck in stages or at once makes no difference.** The level of a branch is the one that it gets
if first the group is drawn and the level handed on to it, and then the branch within the group.
This is asked where the level of the group can be promised there.

* `R`: the rule for handing a level on

The result is a proposition. -/
def AxiomStages (R : HandOn) : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq κ] (L : Luck ι) (g : ι → κ),
    Function.Surjective g → ∀ y, L.Fits y → ∀ i,
      (L.inside g (g i)).Fits (R κ (L.groups g) y (g i)) →
        R ι L y i = R {j // g j = g i} (L.inside g (g i)) (R κ (L.groups g) y (g i)) ⟨i, rfl⟩

/-- **The same fraction in every branch**: `y_i = (y/B̄)·B_i`. If nothing is possible, nothing is
promised.

The result is a rule for handing a level on. -/
noncomputable def fractionRule : HandOn := fun _ _ L y i => y / L.mean * L.best i

/-! ### Sums over a lot -/

namespace Luck

variable {ι κ : Type} [Fintype ι]

/-- the best chance before a lot lies between 0 and 1.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`, `h`: a lot that obeys its laws

The result is both inequalities. -/
theorem Ok.mean_range {L : Luck ι} (h : L.Ok) : 0 ≤ L.mean ∧ L.mean ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg (h.prob_pos i).le (h.best_nonneg i), ?_⟩
  rw [mean, ← h.prob_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (h.prob_pos i).le (h.best_le_one i)

/-- if nothing is possible before the lot, nothing is possible after it.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`, `h`: a lot that obeys its laws
* `h0`: its mean is 0
* `i`: a branch

The result is that the best chance of the branch is 0. -/
theorem Ok.best_eq_zero {L : Luck ι} (h : L.Ok) (h0 : L.mean = 0) (i : ι) : L.best i = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (h.prob_pos i).le (h.best_nonneg i)).1 h0 i (Finset.mem_univ i)
  exact (mul_eq_zero.1 h1).resolve_left (h.prob_pos i).ne'

/-- a level that is the mean of possible levels can be promised.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`, `h`: a lot that obeys its laws
* `x`, `hx`: a level for each branch, possible there
* `y`, `hy`: their mean

The result is that the lot and the level fit. -/
theorem Ok.fits {L : Luck ι} (h : L.Ok) {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ L.best i) {y : ℝ}
    (hy : ∑ i, L.prob i * x i = y) : L.Fits y where
  ok := h
  nonneg := hy ▸ Finset.sum_nonneg fun i _ => mul_nonneg (h.prob_pos i).le (hx i).1
  le_mean := hy ▸ Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (h.prob_pos i).le

section

variable [DecidableEq κ] {L : Luck ι} {g : ι → κ}

/-- every group can come.

* `ι`, `[Fintype ι]`, `κ`, `[DecidableEq κ]`: the branches, finitely many, and the groups, which can
  be compared (implicit)
* `L`, `h`: a lot that obeys its laws
* `g`, `hg`: the group of each branch; no group is empty
* `k`: the group

The result is that its probability is positive. -/
theorem Ok.group_pos (h : L.Ok) (hg : Function.Surjective g) (k : κ) :
    0 < ∑ i with g i = k, L.prob i := by
  obtain ⟨i, hi⟩ := hg k
  exact Finset.sum_pos (fun i _ => h.prob_pos i) ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩

/-- the probability of a group times its best chance.

* `ι`, `[Fintype ι]`, `κ`, `[DecidableEq κ]`: the branches, finitely many, and the groups, which can
  be compared (implicit)
* `L`, `h`: a lot that obeys its laws
* `g`, `hg`: the group of each branch; no group is empty
* `k`: the group

The result is that the product is the part of the mean that belongs to the group. -/
theorem Ok.group_mul (h : L.Ok) (hg : Function.Surjective g) (k : κ) :
    (L.groups g).prob k * (L.groups g).best k = ∑ i with g i = k, L.prob i * L.best i :=
  mul_div_cancel₀ _ (h.group_pos hg k).ne'

/-- the lot between the groups has the same mean.

* `ι`, `[Fintype ι]`, `κ`, `[Fintype κ]`, `[DecidableEq κ]`: the branches and the groups, finitely
  many each; groups can be compared
* `L`, `h`: a lot that obeys its laws
* `g`, `hg`: the group of each branch; no group is empty

The result is the equation. -/
theorem Ok.groups_mean [Fintype κ] (h : L.Ok) (hg : Function.Surjective g) :
    (L.groups g).mean = L.mean := by
  rw [mean, Finset.sum_congr rfl fun k _ => h.group_mul hg k, mean]
  exact Finset.sum_fiberwise _ g _

/-- the lot between the groups obeys the laws.

* `ι`, `[Fintype ι]`, `κ`, `[Fintype κ]`, `[DecidableEq κ]`: the branches and the groups, finitely
  many each; groups can be compared
* `L`, `h`: a lot that obeys its laws
* `g`, `hg`: the group of each branch; no group is empty

The result is the proposition. -/
theorem Ok.groups_ok [Fintype κ] (h : L.Ok) (hg : Function.Surjective g) : (L.groups g).Ok where
  prob_pos := h.group_pos hg
  prob_sum := (Finset.sum_fiberwise _ g _).trans h.prob_sum
  best_nonneg := fun k => div_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (h.prob_pos i).le (h.best_nonneg i))
    (h.group_pos hg k).le
  best_le_one := fun k => (div_le_one (h.group_pos hg k)).2 (Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_right (h.prob_pos i).le (h.best_le_one i))

/-- the lot within a group obeys the laws, and its mean is the best chance of the group.

* `ι`, `[Fintype ι]`, `κ`, `[DecidableEq κ]`: the branches, finitely many, and the groups, which can
  be compared (implicit)
* `L`, `h`: a lot that obeys its laws
* `g`, `hg`: the group of each branch; no group is empty
* `k`: the group

The result is both. -/
theorem Ok.inside_ok (h : L.Ok) (hg : Function.Surjective g) (k : κ) :
    (L.inside g k).Ok ∧ (L.inside g k).mean = (L.groups g).best k := by
  have hp := h.group_pos hg k
  have hs : ∀ f : ι → ℝ, ∑ j : {j // g j = k}, f j = ∑ i with g i = k, f i := fun f =>
    (Finset.sum_subtype (Finset.univ.filter fun i => g i = k) (fun i => by simp) f).symm
  refine ⟨⟨fun j => div_pos (h.prob_pos j) hp, ?_, fun j => h.best_nonneg j,
    fun j => h.best_le_one j⟩, ?_⟩
  · show ∑ j : {j // g j = k}, L.prob j / _ = 1
    rw [← Finset.sum_div, hs L.prob, div_self hp.ne']
  · show ∑ j : {j // g j = k}, L.prob j / (∑ i with g i = k, L.prob i) * L.best j =
      (∑ i with g i = k, L.prob i * L.best i) / _
    rw [← hs fun i => L.prob i * L.best i, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => div_mul_eq_mul_div _ _ _

end

/-! ### Lots with two branches -/

/-- **A lot with two branches.**

* `p`: the probability of the first branch
* `b`, `c`: the best chances of the first and of the second branch

The result is a lot between `true`, the first branch, and `false`. -/
def two (p b c : ℝ) : Luck Bool where
  prob := fun i => cond i p (1 - p)
  best := fun i => cond i b c

/-- the mean of a lot with two branches.

* `p`, `b`, `c`: the probability of the first branch and the best chances

The result is `p·b + (1 − p)·c`. -/
theorem two_mean (p b c : ℝ) : (two p b c).mean = p * b + (1 - p) * c := by
  rw [mean, Fintype.sum_bool]
  rfl

/-- a lot with two branches obeys the laws.

* `p`, `h0`, `h1`: the probability of the first branch, strictly between 0 and 1
* `b`, `c`, `hb`, `hc`: the best chances, between 0 and 1

The result is the proposition. -/
theorem two_ok {p b c : ℝ} (h0 : 0 < p) (h1 : p < 1) (hb : 0 ≤ b ∧ b ≤ 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    (two p b c).Ok where
  prob_pos := by rintro (_ | _); exacts [sub_pos.2 h1, h0]
  prob_sum := by
    rw [Fintype.sum_bool]
    exact add_sub_cancel p 1
  best_nonneg := by rintro (_ | _); exacts [hc.1, hb.1]
  best_le_one := by rintro (_ | _); exacts [hc.2, hb.2]

/-- what the laws say about a lot with two branches.

* `p`, `b`, `c`: the probability of the first branch and the best chances
* `h`: the lot obeys the laws

The result: `0 < p < 1`, and both chances lie between 0 and 1. -/
theorem of_two_ok {p b c : ℝ} (h : (two p b c).Ok) :
    (0 < p ∧ p < 1) ∧ (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) :=
  ⟨⟨h.prob_pos true, sub_pos.1 (h.prob_pos false)⟩,
    ⟨h.best_nonneg true, h.best_le_one true⟩, ⟨h.best_nonneg false, h.best_le_one false⟩⟩

/-- the same lot with the branches in the other order.

* `p`, `b`, `c`: the probability of the first branch and the best chances

The result is the equation between the lots, up to the names of the branches. -/
theorem two_swap (p b c : ℝ) : (two p b c).prob ∘ not = (two (1 - p) c b).prob ∧
    (two p b c).best ∘ not = (two (1 - p) c b).best := by
  refine ⟨funext ?_, funext ?_⟩ <;> rintro (_ | _) <;>
    simp only [two, Function.comp_apply, Bool.not_true, Bool.not_false, Bool.cond_true,
      Bool.cond_false, sub_sub_cancel]

/-- **One branch against all others**: the lot that tells only whether branch `i` comes.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`: the lot
* `i`: the branch

The result is a lot with two branches: `i`, and the rest with its mean best chance. -/
noncomputable def pair (L : Luck ι) (i : ι) : Luck Bool :=
  two (L.prob i) (L.best i) ((L.mean - L.prob i * L.best i) / (1 - L.prob i))

/-- the parts of the sums that belong to one branch and to the others.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `[DecidableEq ι]`: branches can be compared
* `f`: a number for each branch
* `i`: the branch

The result is both sums. -/
theorem sum_is [DecidableEq ι] (f : ι → ℝ) (i : ι) :
    ∑ j with decide (j = i) = true, f j = f i ∧
      ∑ j with decide (j = i) = false, f j = ∑ j, f j - f i := by
  have h1 : (Finset.univ.filter fun j => decide (j = i) = true) = {i} := by
    ext j
    simp
  have h2 : (Finset.univ.filter fun j => decide (j = i) = false) = Finset.univ.erase i := by
    ext j
    simp
  rw [h1, h2, Finset.sum_singleton]
  exact ⟨rfl, (Finset.sum_erase_eq_sub (Finset.mem_univ i))⟩

/-- grouping one branch against all others gives that lot with two branches.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `[DecidableEq ι]`: branches can be compared
* `L`, `h`: a lot that obeys its laws
* `i`: the branch

The result is the equation. -/
theorem Ok.groups_is [DecidableEq ι] {L : Luck ι} (h : L.Ok) (i : ι) :
    L.groups (fun j => decide (j = i)) = L.pair i := by
  have h1 := sum_is L.prob i
  have h2 := sum_is (fun j => L.prob j * L.best j) i
  rw [h.prob_sum] at h1
  refine Luck.ext (funext ?_) (funext ?_)
  · rintro (_ | _)
    · exact h1.2
    · exact h1.1
  · rintro (_ | _)
    · show _ / _ = _
      rw [h1.2, h2.2]
      rfl
    · show _ / _ = _
      rw [h1.1, h2.1]
      exact mul_div_cancel_left₀ _ (h.prob_pos i).ne'

/-- with two different branches, one of them against the rest is a lot that obeys the laws and has
the same mean.

* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`, `h`: a lot that obeys its laws
* `i`, `j`, `hij`: two different branches

The result is both. -/
theorem Ok.pair_ok {L : Luck ι} (h : L.Ok) {i j : ι} (hij : j ≠ i) :
    (L.pair i).Ok ∧ (L.pair i).mean = L.mean := by
  classical
  have hs : Function.Surjective fun j => decide (j = i) := by
    rintro (_ | _)
    · exact ⟨j, decide_eq_false hij⟩
    · exact ⟨i, decide_eq_true rfl⟩
  rw [← h.groups_is i]
  exact ⟨h.groups_ok hs, h.groups_mean hs⟩

end Luck

open Luck

/-! ### The core of both characterisations -/

section

variable {R : HandOn}

/-- if a branch is the only one, it keeps the level.

* `R`, `hK`: a rule that keeps the level on average
* `ι`, `[Fintype ι]`, `L`, `y`, `h`: a lot and a level that fit
* `i`, `hi`: the only branch

The result is the equation. -/
theorem alone (hK : AxiomKeeps R) {ι : Type} [Fintype ι] {L : Luck ι} {y : ℝ} (h : L.Fits y) {i : ι}
    (hi : ∀ j, j = i) : R ι L y i = y ∧ L.best i = L.mean := by
  have hu : (Finset.univ : Finset ι) = {i} := Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_univ i, fun j _ => hi j⟩
  have h1 := hK ι L y h
  have h2 := h.ok.prob_sum
  rw [hu, Finset.sum_singleton] at h1 h2
  rw [h2, one_mul] at h1
  refine ⟨h1, ?_⟩
  rw [mean, hu, Finset.sum_singleton, h2, one_mul]

/-- **The core**: a rule that keeps the level on average, gives only what is possible, tells a
branch by comparing it with the rest (`hV`), and does not read how probable it is (`hW`), gives the
same fraction in every branch.

* `R`: the rule
* `hK`, `hP`: it keeps the level on average and gives only what is possible
* `hV`: a branch gets what it gets in the lot of this branch against the rest
* `hW`: in lots with two branches and the same mean, a first branch with the same best chance gets
  the same level, whatever its probability
* `ι`, `[Fintype ι]`: the branches, finitely many (implicit)
* `L`, `y`, `h`: a lot and a level that fit
* `i`: the branch

The result is `y_i = (y/B̄)·B_i`. -/
theorem fraction_core (hK : AxiomKeeps R) (hP : AxiomPossible R)
    (hV : ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y → ∀ i j, j ≠ i →
      R ι L y i = R Bool (L.pair i) y true)
    (hW : ∀ p q b c d y, p < q → (two p b c).Fits y → (two q b d).Fits y →
      (two p b c).mean = (two q b d).mean →
        R Bool (two p b c) y true = R Bool (two q b d) y true)
    (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ) (h : L.Fits y) (i : ι) :
    R ι L y i = fractionRule ι L y i := by
  -- two branches: the second branch is the first one of the lot in the other order
  have hS : ∀ p b c y, (two p b c).Fits y →
      R Bool (two p b c) y false = R Bool (two (1 - p) c b) y true := fun p b c y hf => by
    rw [hV Bool _ y hf false true (by decide)]
    refine congrArg (fun L => R Bool L y true) ?_
    obtain ⟨⟨h0, h1⟩, -, -⟩ := of_two_ok hf.ok
    show two (1 - p) c (((two p b c).mean - (1 - p) * c) / (1 - (1 - p))) = _
    rw [two_mean, add_sub_cancel_right, sub_sub_cancel, mul_div_cancel_left₀ _ h0.ne']
  have hsum : ∀ p b c y, (two p b c).Fits y → p * R Bool (two p b c) y true +
      (1 - p) * R Bool (two p b c) y false = y := fun p b c y hf => by
    have h1 := hK Bool _ y hf
    rw [Fintype.sum_bool] at h1
    exact h1
  -- the first branch, if at least the mean is possible in it
  have hA : ∀ p b c y, (two p b c).Fits y → 0 < (two p b c).mean → (two p b c).mean ≤ b →
      R Bool (two p b c) y true = y / (two p b c).mean * b := by
    intro p b c y hf hm hb
    obtain ⟨⟨h0, h1⟩, ⟨hb0, hb1⟩, ⟨hc0, hc1⟩⟩ := of_two_ok hf.ok
    set m := (two p b c).mean with hmd
    have hm' : m = p * b + (1 - p) * c := two_mean p b c
    have hbp : 0 < b := hm.trans_le hb
    rcases hb.eq_or_lt with e | hlt
    · -- the best chance is the mean: then it is the same in both branches
      have hcb : c = b := by
        have h2 : (1 - p) * (c - b) = 0 := by linear_combination e - hm'
        exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (sub_pos.2 h1).ne')
      subst hcb
      have h3 : R Bool (two p c c) y true = R Bool (two (1 - p) c c) y true := by
        have hf' : (two (1 - p) c c).Fits y :=
          ⟨two_ok (sub_pos.2 h1) (by linarith) ⟨hb0, hb1⟩ ⟨hc0, hc1⟩, hf.nonneg, by
            have h4 := hf.le_mean
            rw [two_mean] at h4 ⊢
            linarith⟩
        have h5 : (two p c c).mean = (two (1 - p) c c).mean := by
          rw [two_mean, two_mean]
          ring
        rcases lt_trichotomy p (1 - p) with h6 | h6 | h6
        · exact hW p (1 - p) c c c y h6 hf hf' h5
        · rw [← h6]
        · exact (hW (1 - p) p c c c y h6 hf' hf h5.symm).symm
      have h7 := hsum p c c y hf
      rw [hS p c c y hf, ← h3] at h7
      rw [e, div_mul_cancel₀ _ hbp.ne']
      linarith
    · -- more than the mean is possible: compare with the lot in which the rest gets nothing
      have hq0 : 0 < m / b := div_pos hm hbp
      have hq1 : m / b < 1 := (div_lt_one hbp).2 hlt
      have hz : ∀ q y, (two q b 0).Fits y → R Bool (two q b 0) y true = y / (q * b) * b := by
        intro q y hf0
        obtain ⟨⟨h2, -⟩, -, -⟩ := of_two_ok hf0.ok
        have h3 := hsum q b 0 y hf0
        have h4 : R Bool (two q b 0) y false = 0 :=
          le_antisymm (hP Bool _ y hf0 false).2 (hP Bool _ y hf0 false).1
        rw [h4, mul_zero, add_zero, mul_comm] at h3
        rw [eq_div_of_mul_eq h2.ne' h3]
        field_simp
      have hmb : m / b * b = m := div_mul_cancel₀ _ hbp.ne'
      have hf2 : (two (m / b) b 0).Fits y :=
        ⟨two_ok hq0 hq1 ⟨hb0, hb1⟩ ⟨le_rfl, zero_le_one⟩, hf.nonneg, by
          rw [two_mean, hmb, mul_zero, add_zero]
          exact hf.le_mean⟩
      have h5 := hz (m / b) y hf2
      rw [hmb] at h5
      rcases hc0.eq_or_lt with e | hc
      · subst e
        have h6 : m = p * b := by rw [hm', mul_zero, add_zero]
        rw [hz p y hf, h6]
      · have hpq : p < m / b := by
          rw [lt_div_iff₀ hbp, hm']
          linarith [mul_pos (sub_pos.2 h1) hc]
        rw [← h5]
        refine hW p (m / b) b c 0 y hpq hf hf2 ?_
        rw [two_mean _ b 0, hmb, mul_zero, add_zero]
  -- the first branch in general
  have hB : ∀ p b c y, (two p b c).Fits y → 0 < (two p b c).mean →
      R Bool (two p b c) y true = y / (two p b c).mean * b := by
    intro p b c y hf hm
    rcases le_total (two p b c).mean b with hb | hb
    · exact hA p b c y hf hm hb
    obtain ⟨⟨h0, h1⟩, hb', hc'⟩ := of_two_ok hf.ok
    have hm' := two_mean p b c
    have hsw : (two (1 - p) c b).mean = (two p b c).mean := by
      rw [two_mean, two_mean]
      ring
    have hf' : (two (1 - p) c b).Fits y :=
      ⟨two_ok (sub_pos.2 h1) (by linarith) hc' hb', hf.nonneg, hsw ▸ hf.le_mean⟩
    have hc : (two p b c).mean ≤ c := by
      have h2 : 0 ≤ p * ((two p b c).mean - b) := mul_nonneg h0.le (sub_nonneg.2 hb)
      have h3 : (1 - p) * ((two p b c).mean) ≤ (1 - p) * c := by linarith
      exact le_of_mul_le_mul_left h3 (sub_pos.2 h1)
    have h4 := hA (1 - p) c b y hf' (hsw ▸ hm) (hsw ▸ hc)
    rw [hsw] at h4
    have h5 := hsum p b c y hf
    rw [hS p b c y hf, h4] at h5
    have h6 : p * R Bool (two p b c) y true = p * (y / (two p b c).mean * b) := by
      have h7 : y = y / (two p b c).mean * (two p b c).mean := (div_mul_cancel₀ _ hm.ne').symm
      have h8 : y / (two p b c).mean * (two p b c).mean =
          y / (two p b c).mean * (p * b + (1 - p) * c) := by rw [← hm']
      linear_combination h5 + h7 + h8
    exact mul_left_cancel₀ h0.ne' h6
  -- any lot
  show R ι L y i = y / L.mean * L.best i
  rcases h.ok.mean_range.1.eq_or_lt with e | hm
  · have h0 := h.ok.best_eq_zero e.symm i
    rw [h0, mul_zero]
    have h1 := hP ι L y h i
    rw [h0] at h1
    exact le_antisymm h1.2 h1.1
  by_cases hi : ∀ j, j = i
  · obtain ⟨h1, h2⟩ := alone hK h hi
    rw [h1, h2, div_mul_cancel₀ _ hm.ne']
  · obtain ⟨j, hj⟩ := not_forall.1 hi
    obtain ⟨h1, h2⟩ := h.ok.pair_ok hj
    have hf : (L.pair i).Fits y := ⟨h1, h.nonneg, h2 ▸ h.le_mean⟩
    have hm' : 0 < (L.pair i).mean := h2.symm ▸ hm
    rw [hV ι L y h i j hj, ← h2]
    exact hB _ _ _ y hf hm'

/-! ### The same fraction, by the first list -/

/-- the same fraction keeps the level on average.

The result is the proposition for `fractionRule`. -/
theorem fraction_keeps : AxiomKeeps fractionRule := fun ι _ L y h => by
  have h1 : ∑ i, L.prob i * fractionRule ι L y i = y / L.mean * L.mean := by
    conv_rhs => rw [mean, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [h1]
  rcases h.ok.mean_range.1.eq_or_lt with e | hm
  · rw [← e, mul_zero]
    exact le_antisymm h.nonneg (e ▸ h.le_mean)
  · exact div_mul_cancel₀ _ hm.ne'

/-- the same fraction is possible everywhere.

The result is the proposition for `fractionRule`. -/
theorem fraction_possible : AxiomPossible fractionRule := fun _ _ _ _ h i =>
  ⟨mul_nonneg (div_nonneg h.nonneg h.ok.mean_range.1) (h.ok.best_nonneg i),
    mul_le_of_le_one_left (h.ok.best_nonneg i) (div_le_one_of_le₀ h.le_mean h.ok.mean_range.1)⟩

/-- the same fraction reads only the best chance of the branch, next to what was before.

The result is the proposition for `fractionRule`. -/
theorem fraction_ownBranch : AxiomOwnBranch fractionRule :=
  ⟨fun m y b => y / m * b, fun _ _ _ _ _ _ => rfl⟩

/-- the same fraction treats branches with the same best chance alike.

The result is the proposition for `fractionRule`. -/
theorem fraction_alike : AxiomAlike fractionRule := fun _ _ _ _ _ _ _ h =>
  congrArg (_ * ·) h

/-- **The same fraction, first characterisation.** The level is kept on average, only what is
possible is promised, and a branch is told only by its own best chance, iff every branch gets the
fraction `y/B̄` of what is possible in it.

* `R`: a rule for handing a level on

The result is the equivalence; the equation is claimed for lots and levels that fit. -/
theorem fraction_iff_own (R : HandOn) : (AxiomKeeps R ∧ AxiomPossible R ∧ AxiomOwnBranch R) ↔
    ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y → ∀ i,
      R ι L y i = y / L.mean * L.best i := by
  constructor
  · rintro ⟨hK, hP, f, hf⟩ ι _ L y h i
    refine fraction_core hK hP (fun ι _ L y h i j hj => ?_)
      (fun p q b c d y _ h1 h2 e => ?_) ι L y h i
    · obtain ⟨h1, h2⟩ := h.ok.pair_ok hj
      rw [hf ι L y h i, hf Bool _ y ⟨h1, h.nonneg, h2 ▸ h.le_mean⟩ true, h2]
      rfl
    · rw [hf Bool _ y h1 true, hf Bool _ y h2 true, e]
      rfl
  · intro hR
    refine ⟨fun ι _ L y h => ?_, fun ι _ L y h i => ?_, fun m y b => y / m * b, hR⟩
    · rw [Finset.sum_congr rfl fun i _ => congrArg (L.prob i * ·) (hR ι L y h i)]
      exact fraction_keeps ι L y h
    · rw [hR ι L y h i]
      exact fraction_possible ι L y h i

/-! ### The same fraction, by the second list -/

/-- **A lot with three branches** in which the first two have the same best chance.

* `t`: the part of the first branch in the probability of the first two
* `p`: the probability of the first two branches together
* `b`: the best chance of the first two branches
* `c`: the best chance of the third branch

The result is a lot between three branches. -/
def Luck.three (t p b c : ℝ) : Luck (Fin 3) where
  prob := ![t * p, (1 - t) * p, 1 - p]
  best := ![b, b, c]

/-- **The same fraction does not depend on whether luck comes at once or in stages.**

The result is the proposition for `fractionRule`. -/
theorem fraction_stages : AxiomStages fractionRule := by
  intro ι κ _ _ _ L g hg y h i _
  obtain ⟨-, h1⟩ := h.ok.inside_ok hg (g i)
  show y / L.mean * L.best i =
    y / (L.groups g).mean * (L.groups g).best (g i) / (L.inside g (g i)).mean * L.best i
  rw [h1, h.ok.groups_mean hg]
  rcases eq_or_ne ((L.groups g).best (g i)) 0 with e | e
  · have h2 : L.best i = 0 := (h.ok.inside_ok hg (g i)).1.best_eq_zero (h1.trans e) ⟨i, rfl⟩
    rw [h2, mul_zero, mul_zero]
  · rw [mul_div_cancel_right₀ _ e]

/-- with luck in stages, a branch gets what it gets in the lot of this branch against the rest.

* `R`, `hK`, `hP`, `hS`: a rule that keeps the level on average, gives only what is possible, and
  does not depend on stages
* `ι`, `[Fintype ι]`, `L`, `y`, `h`: a lot and a level that fit
* `i`, `j`, `hj`: the branch, and another one

The result is the equation. -/
theorem stages_pair (hK : AxiomKeeps R) (hP : AxiomPossible R) (hS : AxiomStages R) {ι : Type}
    [Fintype ι] {L : Luck ι} {y : ℝ} (h : L.Fits y) {i j : ι} (hj : j ≠ i) :
    R ι L y i = R Bool (L.pair i) y true := by
  classical
  have hs : Function.Surjective fun j => decide (j = i) := by
    rintro (_ | _)
    · exact ⟨j, decide_eq_false hj⟩
    · exact ⟨i, decide_eq_true rfl⟩
  have hd : decide (i = i) = true := decide_eq_true rfl
  have hf : (L.groups fun j => decide (j = i)).Fits y :=
    ⟨h.ok.groups_ok hs, h.nonneg, (h.ok.groups_mean hs).symm ▸ h.le_mean⟩
  obtain ⟨h1, h2⟩ := h.ok.inside_ok hs (decide (i = i))
  have h3 := hP Bool _ y hf (decide (i = i))
  have hf' : (L.inside (fun j => decide (j = i)) (decide (i = i))).Fits
      (R Bool (L.groups fun j => decide (j = i)) y (decide (i = i))) :=
    ⟨h1, h3.1, h2.symm ▸ h3.2⟩
  have h4 := hS ι Bool L (fun j => decide (j = i)) hs y h i hf'
  rw [(alone hK hf' fun j => Subtype.ext (of_decide_eq_true (j.2.trans hd))).1, hd,
    h.ok.groups_is i] at h4
  exact h4

/-- **The same fraction, second characterisation.** The level is kept on average, only what is
possible is promised, branches with the same best chance get the same level, and luck in stages is
the same as luck at once, iff every branch gets the fraction `y/B̄` of what is possible in it.

* `R`: a rule for handing a level on

The result is the equivalence; the equation is claimed for lots and levels that fit. -/
theorem fraction_iff_stages (R : HandOn) :
    (AxiomKeeps R ∧ AxiomPossible R ∧ AxiomAlike R ∧ AxiomStages R) ↔
      ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y → ∀ i,
        R ι L y i = y / L.mean * L.best i := by
  constructor
  · rintro ⟨hK, hP, hA, hS⟩ ι _ L y h i
    refine fraction_core hK hP (fun ι _ L y h i j hj => stages_pair hK hP hS h hj)
      (fun p q b c d y hpq h1 h2 e => ?_) ι L y h i
    -- split the first branch of the second lot in two alike branches
    obtain ⟨⟨hp0, -⟩, hb, -⟩ := of_two_ok h1.ok
    obtain ⟨⟨hq0, hq1⟩, -, hd⟩ := of_two_ok h2.ok
    have ht0 : 0 < p / q := div_pos hp0 hq0
    have ht1 : p / q < 1 := (div_lt_one hq0).2 hpq
    have htq : p / q * q = p := div_mul_cancel₀ _ hq0.ne'
    set T := three (p / q) q b d with hT
    have hTm : T.mean = (two q b d).mean := by
      rw [two_mean, mean, Fin.sum_univ_three]
      show p / q * q * b + (1 - p / q) * q * b + (1 - q) * d = _
      ring
    have hTo : T.Ok := by
      refine ⟨fun i => ?_, ?_, fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · exact mul_pos ht0 hq0
        · exact mul_pos (sub_pos.2 ht1) hq0
        · exact sub_pos.2 hq1
      · rw [Fin.sum_univ_three]
        show p / q * q + (1 - p / q) * q + (1 - q) = 1
        ring
      · fin_cases i
        exacts [hb.1, hb.1, hd.1]
      · fin_cases i
        exacts [hb.2, hb.2, hd.2]
    have hTf : T.Fits y := ⟨hTo, h2.nonneg, hTm.symm ▸ h2.le_mean⟩
    -- the first branch against the rest is the first lot
    have h3 : R (Fin 3) T y 0 = R Bool (two p b c) y true := by
      rw [stages_pair hK hP hS hTf (i := 0) (j := 1) (by decide)]
      refine congrArg (fun L => R Bool L y true) ?_
      show two (p / q * q) b ((T.mean - p / q * q * b) / (1 - p / q * q)) = _
      have h4 : (1 - p) ≠ 0 := (sub_pos.2 (hpq.trans hq1)).ne'
      rw [hTm, ← e, htq, two_mean, add_sub_cancel_left, mul_div_cancel_left₀ _ h4]
    -- the first two branches against the third are the second lot
    let g : Fin 3 → Bool := ![true, true, false]
    have hg : Function.Surjective g := by
      rintro (_ | _)
      exacts [⟨2, rfl⟩, ⟨0, rfl⟩]
    have hG : T.groups g = two q b d := by
      have hu1 : (Finset.univ.filter fun i => g i = true) = {0, 1} := by decide
      have hu2 : (Finset.univ.filter fun i => g i = false) = {2} := by decide
      have e1 : T.prob 0 = p / q * q := rfl
      have e2 : T.prob 1 = (1 - p / q) * q := rfl
      have e3 : T.prob 2 = 1 - q := rfl
      have e4 : T.best 0 = b := rfl
      have e5 : T.best 1 = b := rfl
      have e6 : T.best 2 = d := rfl
      refine Luck.ext (funext ?_) (funext ?_)
      · rintro (_ | _)
        · show ∑ i with g i = false, T.prob i = 1 - q
          rw [hu2, Finset.sum_singleton, e3]
        · show ∑ i with g i = true, T.prob i = q
          rw [hu1, Finset.sum_pair (by decide), e1, e2]
          ring
      · rintro (_ | _)
        · show (∑ i with g i = false, T.prob i * T.best i) / ∑ i with g i = false, T.prob i = d
          rw [hu2, Finset.sum_singleton, Finset.sum_singleton, e3, e6]
          exact mul_div_cancel_left₀ _ (sub_pos.2 hq1).ne'
        · show (∑ i with g i = true, T.prob i * T.best i) / ∑ i with g i = true, T.prob i = b
          rw [hu1, Finset.sum_pair (by decide), Finset.sum_pair (by decide), e1, e2, e4, e5]
          field_simp
    obtain ⟨h5, h6⟩ := hTo.inside_ok hg true
    have h7 := hP Bool _ y (hG.symm ▸ h2) true
    have hf' : (T.inside g true).Fits (R Bool (T.groups g) y true) := ⟨h5, h7.1, h6.symm ▸ h7.2⟩
    have h8 := hS (Fin 3) Bool T g hg y hTf 0 hf'
    -- within the group both branches are alike, so they keep the level of the group
    have h9 : ∀ j, R {j // g j = true} (T.inside g true) (R Bool (T.groups g) y true) j =
        R {j // g j = true} (T.inside g true) (R Bool (T.groups g) y true) ⟨0, rfl⟩ := fun j =>
      hA _ _ _ hf' j ⟨0, rfl⟩ (by
        show T.best j = T.best 0
        obtain ⟨j, hj⟩ := j
        fin_cases j
        · rfl
        · rfl
        · exact absurd hj (by decide))
    have h10 := hK _ _ _ hf'
    rw [Finset.sum_congr rfl fun j _ => congrArg ((T.inside g true).prob j * ·) (h9 j),
      ← Finset.sum_mul, h5.prob_sum, one_mul] at h10
    rw [← h3, h8]
    exact h10.trans (by rw [hG])
  · intro hR
    have e : ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y → R ι L y =
        fractionRule ι L y := fun ι _ L y h => funext (hR ι L y h)
    obtain ⟨h1, h2, -⟩ := (fraction_iff_own R).2 hR
    refine ⟨h1, h2, fun ι _ L y h i j hij => ?_, fun ι κ _ _ _ L g hg y h i hf => ?_⟩
    · rw [e ι L y h]
      exact fraction_alike ι L y h i j hij
    · have hf1 : (L.groups g).Fits y :=
        ⟨h.ok.groups_ok hg, h.nonneg, (h.ok.groups_mean hg).symm ▸ h.le_mean⟩
      rw [e _ _ _ hf, e ι L y h]
      rw [e κ _ y hf1] at hf ⊢
      exact fraction_stages ι κ L g hg y h i hf

/-! ### Without the bounds: one number stays free -/

/-- **Without the bounds one number stays free.** The level is kept on average, and a branch is told
only by its own best chance, iff `y_i = y + c·(B_i − B̄)` with a number `c` that may depend on the
best chance `B̄` and the level `y` before the lot.

* `R`: a rule for handing a level on

The result is the equivalence; the equation is claimed for lots and levels that fit. -/
theorem ownBranch_iff (R : HandOn) : (AxiomKeeps R ∧ AxiomOwnBranch R) ↔ ∃ c : ℝ → ℝ → ℝ,
    ∀ (ι : Type) [Fintype ι] (L : Luck ι) (y : ℝ), L.Fits y → ∀ i,
      R ι L y i = y + c L.mean y * (L.best i - L.mean) := by
  constructor
  · rintro ⟨hK, f, hf⟩
    -- two chances around the mean
    have h2 : ∀ m y b c, 0 ≤ y → y ≤ m → 0 ≤ b → b < m → m < c → c ≤ 1 →
        (c - m) * f m y b + (m - b) * f m y c = (c - b) * y := by
      intro m y b c hy hym hb hbm hmc hc
      have hcb : 0 < c - b := by linarith
      have hm : (two ((c - m) / (c - b)) b c).mean = m := by
        rw [two_mean]
        field_simp
        ring
      have hfit : (two ((c - m) / (c - b)) b c).Fits y :=
        ⟨two_ok (div_pos (by linarith) hcb) ((div_lt_one hcb).2 (by linarith))
          ⟨hb, by linarith⟩ ⟨by linarith, hc⟩, hy, hm.symm ▸ hym⟩
      have h3 := hK Bool _ y hfit
      rw [Fintype.sum_bool, hf Bool _ y hfit true, hf Bool _ y hfit false, hm] at h3
      have h4 : (c - m) / (c - b) * f m y b + (1 - (c - m) / (c - b)) * f m y c = y := h3
      field_simp at h4
      linear_combination h4
    refine ⟨fun m y => (y - f m y 0) / m, fun ι _ L y h i => ?_⟩
    rw [hf ι L y h i]
    obtain ⟨hm0, hm1⟩ := h.ok.mean_range
    have hb0 := h.ok.best_nonneg i
    have hb1 := h.ok.best_le_one i
    have hself : L.best i = L.mean → f L.mean y (L.best i) = y := fun e => by
      have hone : (⟨fun _ => 1, fun _ => L.mean⟩ : Luck Unit).mean = L.mean := by
        simp only [mean, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul,
          one_mul]
      have hfit : (⟨fun _ => 1, fun _ => L.mean⟩ : Luck Unit).Fits y :=
        ⟨⟨fun _ => one_pos, by simp, fun _ => hm0, fun _ => hm1⟩, h.nonneg, hone.symm ▸ h.le_mean⟩
      have h3 := (alone hK hfit (i := ()) fun _ => rfl).1
      rw [hf Unit _ y hfit (), hone] at h3
      rw [e]
      exact h3
    rcases eq_or_ne (L.best i) L.mean with e | e
    · rw [hself e, e, sub_self, mul_zero, add_zero]
    -- a branch differs from the mean, so the mean lies strictly between 0 and 1
    have hm0' : 0 < L.mean := hm0.lt_of_ne fun e' => e ((h.ok.best_eq_zero e'.symm i).trans e')
    have hm1' : L.mean < 1 := by
      refine hm1.lt_of_ne fun e' => e ?_
      have h3 : ∑ i, L.prob i * (1 - L.best i) = 0 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h.ok.prob_sum]
        exact sub_eq_zero.2 e'.symm
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (h.ok.prob_pos i).le
        (sub_nonneg.2 (h.ok.best_le_one i))).1 h3 i (Finset.mem_univ i)
      have h5 := (mul_eq_zero.1 h4).resolve_left (h.ok.prob_pos i).ne'
      rw [e', ← sub_eq_zero.1 h5]
    -- above the mean, compared with the chance 0
    have hup : ∀ c, L.mean < c → c ≤ 1 →
        f L.mean y c = y + (y - f L.mean y 0) / L.mean * (c - L.mean) := fun c hc hc1 => by
      have h3 := h2 L.mean y 0 c h.nonneg h.le_mean le_rfl hm0' hc hc1
      field_simp
      linear_combination h3
    rcases e.lt_or_gt with hlt | hgt
    · -- below the mean, compared with the chance 1
      have h3 := h2 L.mean y (L.best i) 1 h.nonneg h.le_mean hb0 hlt hm1' le_rfl
      rw [hup 1 hm1' le_rfl] at h3
      have h4 : (1 - L.mean) * f L.mean y (L.best i) = (1 - L.mean) *
          (y + (y - f L.mean y 0) / L.mean * (L.best i - L.mean)) := by linear_combination h3
      exact mul_left_cancel₀ (sub_pos.2 hm1').ne' h4
    · exact hup _ hgt hb1
  · rintro ⟨c, hc⟩
    refine ⟨fun ι _ L y h => ?_, fun m y b => y + c m y * (b - m), hc⟩
    rw [Finset.sum_congr rfl fun i _ => congrArg (L.prob i * ·) (hc ι L y h i)]
    have h1 : ∀ i, L.prob i * (y + c L.mean y * (L.best i - L.mean)) =
        L.prob i * (y - c L.mean y * L.mean) + c L.mean y * (L.prob i * L.best i) := fun i => by
      ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, h.ok.prob_sum, ← mean]
    ring

end

end SafeAgents.Constrained
