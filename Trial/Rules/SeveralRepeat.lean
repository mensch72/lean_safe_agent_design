import Trial.Rules.SeveralPlay
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# No protection for ever without a memory (trial, for review)

`SeveralPlay.lean` keeps the margin of long-term power from being used up **for ever** if the shares
that the single choices may take add up to less than 1. This file shows that some condition of this
kind is needed, for every rule and not only for the exponential one.

**The play** (`sameChoice q`): the same choice comes again and again. To *keep* leaves the margin 1
as it is. To *risk* gives one unit more of assistance and uses up the margin with the probability
`q`. Once it is used up, it stays so.

**The result** (`sameChoice_lost`). Take any rule that reads the margin and the data of the
available actions only, and gives the risk a positive probability `π` in this choice, however small.
The margin survives `k` choices with probability `(1 − q π)^k`, which tends to 0. So these three
exclude each other:

* the probabilities are read off the present margin and the data of the present choice alone;
* every available action has a positive probability (axiom (D3));
* the margin survives for ever with a positive probability, in every play in which some action
  always keeps it.

A rule that protects for ever must therefore give some action probability 0, or read something
beyond these: the past, a clock, or how long the play can still last. In
`ManyPlay.stay_forever` the number `K(s)` reads the state, which may hold all of these.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `sameChoice`.
-/

namespace SafeAgents.Constrained

open Filter Topology

/-- **The same choice again and again.** The states: `true`, the margin is 1; `false`, it is used
up. The actions: `false`, keep; `true`, risk.

* `q`: the probability that a risk uses up the margin

The result is a play with one constraint, long-term power. -/
noncomputable def sameChoice (q : ℝ) : ManyPlay Unit Bool Bool where
  ended _ := false
  menu _ := [false, true]
  next s a := match s, a with
    | false, _ => FinDist.ofFn [false] fun _ => 1
    | true, false => FinDist.ofFn [true] fun _ => 1
    | true, true => FinDist.ofFn [false, true] fun s' => if s' then 1 - q else q
  data s a := match s, a with
    | false, _ => (fun _ => 0, 0)
    | true, false => (fun _ => 1, 0)
    | true, true => (fun _ => 1 - q, 1)

/-- the margin in that play: 1, or 0 once it is used up.

* the state

The result is the number. -/
def sameMargin : Bool → ℝ := fun s => if s then 1 else 0

/-- the play is one.

* `h0`, `h1`: `0 ≤ q`; `q ≤ 1`
* `q`: the probability (implicit), with `h0`, `h1`: between 0 and 1

The result is the laws of a play. -/
theorem sameChoice_ok {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : (sameChoice q).Ok where
  nodup _ _ := by simp [sameChoice]
  ne_nil _ _ := by simp [sameChoice]
  isProb s _ a _ := by
    cases s <;> cases a <;>
      simp [sameChoice, FinDist.IsProb, FinDist.NonNeg, FinDist.mass, FinDist.ofFn, h0, h1]

/-- in that play the action *keep* keeps the margin and leaves no other shortfall.

* `q`: the probability (implicit)
* `t`: the targets of other constraints; there are none

The result is what `ManyPlay.stay_play` asks, with the bounds 1 for the assistance forgone and 2 for
the number of actions. -/
theorem sameChoice_keeps {q : ℝ} (t : Bool → Unit → ℝ) :
    (sameChoice q).Keeps () t sameMargin (fun _ => 0) 1 2 fun _ => false where
  level s _ _ a _ := by
    cases s <;> cases a <;>
      simp [sameChoice, sameMargin, FinDist.expect, FinDist.ofFn]
  mem s _ _ := by simp [sameChoice]
  keep s _ hm := by
    cases s
    · simp [sameMargin] at hm
    · simp [sameChoice, sameMargin]
  short _ _ _ j hj := absurd (Subsingleton.elim j ()) hj
  assist s _ _ a _ := by cases s <;> cases a <;> simp [sameChoice]
  card _ _ _ := by simp [sameChoice]

/-- **The margin survives `k` choices with probability `(1 − q π)^k`**, where `π` is the probability
of the risk in the choice.

* `h0`, `h1`, `hR`: `0 ≤ q`; `q ≤ 1`; `∀ (s : Bool), DataRule.IsRuleOn Set.univ (R s)`
* `q`: the probability that a risk uses up the margin (implicit), with `h0`, `h1`: between 0 and 1
* `R`: the rule at each state (implicit), with `hR`: its laws
* `k`: the number of choices

The result is the equation. -/
theorem sameChoice_stays {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    {R : Bool → DataRule (ManyData Unit) Bool} (hR : ∀ s, (R s).IsRuleOn Set.univ) (k : ℕ) :
    staysOf (sameChoice q).ended ((sameChoice q).step R) sameMargin k true =
      (1 - q * actProb (R true) [false, true] ((sameChoice q).data true) true) ^ k := by
  have hG := sameChoice_ok h0 h1
  have used : ∀ k, staysOf (sameChoice q).ended ((sameChoice q).step R) sameMargin k false =
      0 := fun k => by cases k <;> simp [staysOf, sameMargin]
  have hs := (hR true).sum_actProb (l := [false, true]) (x := (sameChoice q).data true)
    ⟨by simp, by simp, fun _ _ => Set.mem_univ _⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
  induction k with
  | zero => simp [staysOf, sameMargin]
  | succ k ih =>
    have e : staysOf (sameChoice q).ended ((sameChoice q).step R) sameMargin (k + 1) true =
        ((sameChoice q).step R true).expect
          (staysOf (sameChoice q).ended ((sameChoice q).step R) sameMargin k) := by
      simp [staysOf, sameMargin, sameChoice]
    rw [e, ManyPlay.step_mean hG hR (s := true) rfl]
    have e2 : ∀ a, ((sameChoice q).next true a).expect
        (staysOf (sameChoice q).ended ((sameChoice q).step R) sameMargin k) =
          (if a then 1 - q else 1) *
            staysOf (sameChoice q).ended ((sameChoice q).step R) sameMargin k true := fun a => by
      cases a
      · simp [sameChoice, FinDist.expect, FinDist.ofFn]
      · have := used k
        simp only [sameChoice, FinDist.expect, FinDist.ofFn, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, smul_eq_mul, add_zero, ite_true, Bool.false_eq_true,
          ite_false] at this ⊢
        rw [this]
        ring
    show meanOn [false, true] _ _ = _
    simp only [meanOn, e2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Bool.false_eq_true, ite_false, ite_true, one_mul]
    rw [ih, pow_succ]
    have e3 : actProb (R true) [false, true] ((sameChoice q).data true) false =
        1 - actProb (R true) [false, true] ((sameChoice q).data true) true := by linarith
    show actProb (R true) [false, true] ((sameChoice q).data true) false * _ +
      actProb (R true) [false, true] ((sameChoice q).data true) true * _ = _
    rw [e3]
    ring

/-- **No protection for ever**: the probability that the margin survives `k` choices tends to 0, for
every rule that gives the risk a positive probability.

* `h0`, `h1`, `hR`, `hp`: `0 < q`; `q ≤ 1`; `∀ (s : Bool), DataRule.IsRuleOn Set.univ (R s)`;
  `AxiomD3 Set.univ (R true)`
* `q`: the probability that a risk uses up the margin (implicit), with `h0`, `h1`: `0 < q ≤ 1`
* `R`: the rule at each state (implicit), with `hR`: its laws, and `hp`: axiom (D3) while the margin
  lasts, every available action has a positive probability

The result is the limit. -/
theorem sameChoice_lost {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) {R : Bool → DataRule (ManyData Unit) Bool}
    (hR : ∀ s, (R s).IsRuleOn Set.univ) (hp : AxiomD3 Set.univ (R true)) :
    Tendsto (fun k => staysOf (sameChoice q).ended ((sameChoice q).step R) sameMargin k true)
      atTop (𝓝 0) := by
  have hm : IsMenu Set.univ [false, true] ((sameChoice q).data true) :=
    ⟨by simp, by simp, fun _ _ => Set.mem_univ _⟩
  have h2 : 0 < actProb (R true) [false, true] ((sameChoice q).data true) true :=
    hp _ _ hm true (by simp)
  have h3 : 0 < actProb (R true) [false, true] ((sameChoice q).data true) false :=
    hp _ _ hm false (by simp)
  have hs := (hR true).sum_actProb hm
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
  simp only [sameChoice_stays h0.le h1 hR]
  have h4 : q * actProb (R true) [false, true] ((sameChoice q).data true) true ≤
      1 * actProb (R true) [false, true] ((sameChoice q).data true) true :=
    mul_le_mul_of_nonneg_right h1 h2.le
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith [mul_pos h0 h2])

end SafeAgents.Constrained
