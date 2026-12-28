import SafeAgents.Rules.StepRule
import SafeAgents.Rules.FixedPoint
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# A pick among the solutions that depends measurably on the state

At each state `x` an equation has solutions in a compact space: the zeros of a function `G x ≥ 0`. A
list of criteria picks among them: the greatest value of the first one, among these the greatest
value of the second one, and so on. The pick can jump from state to state. This file shows that all
that the criteria determine is still a measurable function of the state.

* `measurableSet_exists_zero`: the states at which a zero exists form a measurable set. *Reason:* a
  continuous function on a compact space has a zero if it comes as close to 0 as one likes on a
  countable dense set.
* `measurable_greatest`: the greatest value of a function among the zeros is measurable.
* **`measurable_picked`**: so is, at the picked zero, every value that the criteria determine.

The pick itself is not supposed to be measurable, and no theorem on measurable selections is used.
-/

namespace SafeAgents.Constrained

open Set TopologicalSpace

variable {X K : Type} [MeasurableSpace X] [TopologicalSpace K] [CompactSpace K] [SeparableSpace K]

/-- The states at which a function on a compact space has a zero form a measurable set.

* `X`: the states (implicit)
* `K`: the candidates (implicit)
* `[MeasurableSpace X]`: the measurable sets of states
* `[TopologicalSpace K]`, `[CompactSpace K]`, `[TopologicalSpace.SeparableSpace K]`: the candidates
  form a compact space with a countable dense set
* `F`, `h0`, `hc`, `hm`: the function; it is not negative, continuous in the candidate and
  measurable in the state

The result is a measurable set. -/
theorem measurableSet_exists_zero {F : X → K → ℝ} (h0 : ∀ x k, 0 ≤ F x k)
    (hc : ∀ x, Continuous (F x)) (hm : ∀ k, Measurable fun x => F x k) :
    MeasurableSet {x | ∃ k, F x k = 0} := by
  obtain ⟨D, hD, hd⟩ := exists_countable_dense K
  have e : {x | ∃ k, F x k = 0} = ⋂ n : ℕ, ⋃ k ∈ D, {x | F x k < 1 / ((n : ℝ) + 1)} := by
    ext x
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨k, hk⟩ n
      obtain ⟨k', h1, h2⟩ := hd.exists_mem_open
        (isOpen_lt (hc x) (continuous_const (y := 1 / ((n : ℝ) + 1)))) ⟨k, by
          show F x k < _
          rw [hk]
          exact Nat.one_div_pos_of_nat⟩
      exact ⟨k', h1, h2⟩
    · intro h
      obtain ⟨k₁, -⟩ := h 0
      obtain ⟨k, -, hk⟩ := isCompact_univ.exists_isMinOn ⟨k₁, mem_univ _⟩ (hc x).continuousOn
      refine ⟨k, le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) (h0 x k)⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨k', -, h2⟩ := h n
      rw [zero_add]
      exact ((hk (mem_univ k')).trans_lt h2).trans hn
  rw [e]
  exact MeasurableSet.iInter fun n => MeasurableSet.biUnion hD fun k _ =>
    measurableSet_lt (hm k) measurable_const

/-- The greatest value of a function among the zeros is a measurable function of the state.

* `X`, `K`, `[MeasurableSpace X]`, `[TopologicalSpace K]`, `[CompactSpace K]`,
  `[TopologicalSpace.SeparableSpace K]`: as in `measurableSet_exists_zero`
* `G`, `h0`, `hc`, `hm`: the function whose zeros count; it is not negative, continuous in the
  candidate and measurable in the state
* `f`, `fc`, `fm`: what is as great as possible; it is continuous in the candidate and measurable in
  the state
* `pick`, `hp`: a zero at each state where it is greatest

The result is a measurable function. -/
theorem measurable_greatest {G f : X → K → ℝ} (h0 : ∀ x k, 0 ≤ G x k)
    (hc : ∀ x, Continuous (G x)) (hm : ∀ k, Measurable fun x => G x k)
    (fc : ∀ x, Continuous (f x)) (fm : ∀ k, Measurable fun x => f x k) {pick : X → K}
    (hp : ∀ x, G x (pick x) = 0 ∧ ∀ k, G x k = 0 → f x k ≤ f x (pick x)) :
    Measurable fun x => f x (pick x) := by
  refine measurable_of_Ici fun c => ?_
  have e : (fun x => f x (pick x)) ⁻¹' Ici c = {x | ∃ k, G x k + max (c - f x k) 0 = 0} := by
    ext x
    constructor
    · intro h
      exact ⟨pick x, by rw [(hp x).1, zero_add, max_eq_right (sub_nonpos.2 h)]⟩
    · rintro ⟨k, hk⟩
      have h1 := (add_eq_zero_iff_of_nonneg (h0 x k) (le_max_right _ _)).1 hk
      exact (sub_nonpos.1 ((le_max_left _ _).trans h1.2.le)).trans ((hp x).2 k h1.1)
  rw [e]
  exact measurableSet_exists_zero (fun x k => add_nonneg (h0 x k) (le_max_right _ _))
    (fun x => (hc x).add ((continuous_const.sub (fc x)).max continuous_const))
    fun k => (hm k).add ((measurable_const.sub (fm k)).max measurable_const)

/-- **A value that the criteria determine is, at the picked zero, a measurable function of the
state.** Zeros are compared by a list of criteria, the first one first (`AtLeast`).

* `X`: the states (implicit)
* `K`: the candidates (implicit)
* `[MeasurableSpace X]`: the measurable sets of states
* `[TopologicalSpace K]`, `[CompactSpace K]`, `[TopologicalSpace.SeparableSpace K]`: the candidates
  form a compact space with a countable dense set
* `φ`, `φc`, `φm`: what is read at the pick; it is continuous in the candidate and measurable in the
  state
* `pick`: the picked candidate at each state (implicit)
* `cs`: the criteria
* `G`: the function whose zeros count; it is not negative, continuous in the candidate and
  measurable in the state (implicit)

The other arguments say that `G` is not negative, continuous in the candidate and measurable in the
state; that the criteria are continuous and measurable, too; that the pick is a zero and at least as
good as every other zero; and that `φ` is the same at two zeros if all criteria are. The result is a
measurable function. -/
theorem measurable_picked {φ : X → K → ℝ} (φc : ∀ x, Continuous (φ x))
    (φm : ∀ k, Measurable fun x => φ x k) {pick : X → K} :
    ∀ (cs : List (X → K → ℝ)) {G : X → K → ℝ}, (∀ x k, 0 ≤ G x k) → (∀ x, Continuous (G x)) →
      (∀ k, Measurable fun x => G x k) →
      (∀ c ∈ cs, (∀ x, Continuous (c x)) ∧ ∀ k, Measurable fun x => c x k) →
      (∀ x, G x (pick x) = 0 ∧
        ∀ k, G x k = 0 → AtLeast (cs.map fun c k => c x k) (pick x) k) →
      (∀ x k, G x k = 0 → (∀ c ∈ cs, c x k = c x (pick x)) → φ x k = φ x (pick x)) →
      Measurable fun x => φ x (pick x)
  | [], G, h0, hc, hm, _, hp, hs =>
    measurable_greatest h0 hc hm φc φm fun x =>
      ⟨(hp x).1, fun k hk => (hs x k hk fun c hc => absurd hc List.not_mem_nil).le⟩
  | c :: cs, G, h0, hc, hm, hcs, hp, hs => by
    obtain ⟨c1, c2⟩ := hcs c List.mem_cons_self
    have h1 : Measurable fun x => c x (pick x) := measurable_greatest h0 hc hm c1 c2 fun x =>
      ⟨(hp x).1, fun k hk => ((hp x).2 k hk).elim le_of_lt fun h => h.1.le⟩
    refine measurable_picked φc φm cs (G := fun x k => G x k + |c x k - c x (pick x)|)
      (fun x k => add_nonneg (h0 x k) (abs_nonneg _))
      (fun x => (hc x).add ((c1 x).sub continuous_const).abs)
      (fun k => (hm k).add ((c2 k).sub h1).abs)
      (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) (fun x => ⟨?_, fun k hk => ?_⟩)
      fun x k hk h => ?_
    · rw [(hp x).1, sub_self, abs_zero, add_zero]
    · have h2 := (add_eq_zero_iff_of_nonneg (h0 x k) (abs_nonneg _)).1 hk
      have h3 : c x k = c x (pick x) := sub_eq_zero.1 (abs_eq_zero.1 h2.2)
      exact ((hp x).2 k h2.1).elim (fun h => absurd h (not_lt.2 h3.ge)) fun h => h.2
    · have h2 := (add_eq_zero_iff_of_nonneg (h0 x k) (abs_nonneg _)).1 hk
      refine hs x k h2.1 fun d hd => ?_
      rcases List.mem_cons.1 hd with rfl | hd
      · exact sub_eq_zero.1 (abs_eq_zero.1 h2.2)
      · exact h d hd

end SafeAgents.Constrained
