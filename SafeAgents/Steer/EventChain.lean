import SafeAgents.Steer.SequentialReal

/-!
# A greedy overseer over a chain of steps: the recursion against the sum over the goals

The recursion of the steerability note for the sum over the goals of a greedy overseer reads little
of the sequential model: for each state `s` and each cell `c`, the law `κ s c` of the next state on
the event that the cell is avoided in the step.  The mass of `κ s c` is the note's `q(s, c)`, and
`κ s c` divided by its mass is the note's `σ̃(s, c)` (`condLaw`).  This file defines the
capabilities of goals (`chainCap`), the recursion (`chainRec`) and the worst path (`chainWorst`) of
such a chain and proves for them, with the number `n` of steps as a parameter:

* `chainRec_eq_sum_of_determined`: part (b) if each next state is determined;
* `sum_le_chainRec`, `chainRec_le_sum`: part (c), for every power with Jensen's inequality;
* `chainWorst_le`: the first inequality of part (e).

The hypotheses hold only along the chain, in the next `n` steps (`ChainAlong`); no layers and no
rank are needed.  `SafeAgents/Steer/EventChainPow.lean` treats integer and real powers, with the
rest of part (b) and part (d); `SafeAgents/Steer/EventProp3.lean` applies the results to goals read
event by event.
-/

namespace SafeAgents

namespace Steerability

variable {K St C : Type}

/-! ### Laws restricted to an event -/

section CondLaw

variable [Field K]

/-- the law conditional on an event, computed from the law `d` restricted to the event: `d` divided
by its mass.

* `St`: the points of the law
* `K`, `[Field K]`: the scalars
* `d`: the restricted law, whose mass is the probability of the event

The result is a list of weighted points; at mass 0 all its weights are 0. -/
def condLaw (d : FinDist K St) : FinDist K St := d.reweight fun _ => (d.mass)⁻¹

/-- the expectation under the conditional law.

* `St`: the points of the law
* `K`, `[Field K]`: the scalars
* `d`: the restricted law
* `f`: the function

The result is the equation with the expectation under `d`, divided by the mass of `d`. -/
theorem expect_condLaw (d : FinDist K St) (f : St → K) :
    (condLaw d).expect f = (d.mass)⁻¹ * d.expect f := by
  rw [condLaw, FinDist.expect_reweight]
  exact FinDist.expect_const_mul d f _

/-- the expectation under the restricted law is the probability times the conditional expectation.

* `St`: the points of the law
* `K`, `[Field K]`: the scalars
* `d`: the restricted law
* `hd`: the hypothesis that its mass is not 0
* `f`: the function

The result is the equation. -/
theorem expect_eq_mass_mul (d : FinDist K St) (hd : d.mass ≠ 0) (f : St → K) :
    d.expect f = d.mass * (condLaw d).expect f := by
  rw [expect_condLaw, mul_inv_cancel_left₀ hd]

/-- the conditional law charges only points that the restricted law charges.

* `St`: the points of the law
* `K`, `[Field K]`: the scalars
* `d`: the restricted law
* `s`: the point
* `h`: the hypothesis that the conditional law charges `s`

The result: `d` charges `s`. -/
theorem condLaw_charges {d : FinDist K St} {s : St} (h : (condLaw d).Charges s) : d.Charges s :=
  FinDist.charges_reweight h

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- the conditional law is a probability if the event has positive probability.

* `St`: the points of the law
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `d`: the restricted law
* `h0`: the hypothesis that its weights are not negative
* `hd`: the hypothesis that its mass is positive

The result is that `condLaw d` is a probability. -/
theorem condLaw_isProb (d : FinDist K St) (h0 : d.NonNeg) (hd : 0 < d.mass) :
    (condLaw d).IsProb := by
  constructor
  · intro p hp
    simp only [condLaw, FinDist.reweight, List.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    exact mul_nonneg (h0 p' hp') (inv_nonneg.2 hd.le)
  · rw [FinDist.mass_eq_expect, expect_condLaw, ← FinDist.mass_eq_expect, inv_mul_cancel₀ hd.ne']

end CondLaw

/-! ### Capabilities, recursion and worst path of a chain -/

/-- the capabilities of the goals of a chain: the probability to avoid the listed cells one after
the other.

* `St`, `C`: the states and the cells
* `K`, `[Semiring K]`: the scalars
* `κ`: the law of the next state on the event that a cell is avoided

The two unnamed arguments are the goal, a list of cells, and the state.  The result is a scalar. -/
def chainCap [Semiring K] (κ : St → C → FinDist K St) : List C → St → K
  | [], _ => 1
  | c :: g, s => (κ s c).expect (chainCap κ g)

/-- **the recursion of the steerability note** (the display before Proposition 3) for a chain:
`R(s) = 1 + ∑_c φ(q(s, c)) ∑_{s'} σ̃(s, c)(s') R(s')`, with the power `φ`.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`: the scalars
* `κ`: the law of the next state on the event that a cell is avoided
* `cells`: the cells that goals list
* `φ`: the power, for example `fun x => x ^ e`

The two unnamed arguments are the number of steps and the state.  The result is a scalar. -/
def chainRec [Field K] (κ : St → C → FinDist K St) (cells : List C) (φ : K → K) : ℕ → St → K
  | 0, _ => 1
  | n + 1, s => 1 + (cells.map fun c =>
      φ (κ s c).mass * (condLaw (κ s c)).expect (chainRec κ cells φ n)).sum

/-- **the worst path** (steerability note, Proposition 3 (e)) of a chain: the product of the
probabilities `q(s, c)` along the worst choice of cells and next states.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars
* `κ`: the law of the next state on the event that a cell is avoided
* `cells`: the cells that goals list

The two unnamed arguments are the number of steps and the state.  The result is a scalar. -/
def chainWorst [Field K] [LinearOrder K] (κ : St → C → FinDist K St) (cells : List C) : ℕ → St → K
  | 0, _ => 1
  | n + 1, s => minD 1 (cells.map fun c =>
      (κ s c).mass * minD 1 ((κ s c).support.map (chainWorst κ cells n)))

/-- a condition on states and listed cells holds along the chain in the next steps.

* `St`, `C`: the states and the cells
* `K`, `[Zero K]`: the scalars, whose 0 decides which states are charged
* `κ`: the law of the next state on the event that a cell is avoided
* `cells`: the cells that goals list
* `P`: the condition

The two unnamed arguments are the number of steps and the state.  The result is a proposition: `P`
holds at the state for every listed cell, and again at every next state that is charged. -/
def ChainAlong [Zero K] (κ : St → C → FinDist K St) (cells : List C) (P : St → C → Prop) :
    ℕ → St → Prop
  | 0, _ => True
  | n + 1, s => ∀ c ∈ cells, P s c ∧ ∀ s', (κ s c).Charges s' → ChainAlong κ cells P n s'

/-- a condition holds along the chain if it holds on an invariant set of states.

* `St`, `C`: the states and the cells
* `K`, `[Zero K]`: the scalars
* `κ`: the law of the next state on the event that a cell is avoided
* `cells`: the cells that goals list
* `P`: the condition
* `I`: the invariant, for each number of steps
* `hI`: the hypothesis that at a state in `I (n + 1)` the condition holds for every listed cell and
  every next state is in `I n`
* `n`: the number of steps
* `s`: the state, which is in `I n` by the unnamed hypothesis

The result is the condition along the chain. -/
theorem ChainAlong.of_invariant [Zero K] {κ : St → C → FinDist K St} {cells : List C}
    {P : St → C → Prop} (I : ℕ → St → Prop) (hI : ∀ n s, I (n + 1) s → ∀ c ∈ cells,
      P s c ∧ ∀ s', (κ s c).Charges s' → I n s') : ∀ n s, I n s → ChainAlong κ cells P n s
  | 0, _, _ => trivial
  | n + 1, s, h => fun c hc => ⟨(hI n s h c hc).1, fun s' hs' =>
      ChainAlong.of_invariant I hI n s' ((hI n s h c hc).2 s' hs')⟩

section Bounds

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the condition that a cell is avoided with positive probability: the note's `q(s, c) > 0`.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`: the scalars
* `κ`: the law of the next state on the event that a cell is avoided
* `s`: the state
* `c`: the cell

The result is a proposition. -/
def CanAvoid (κ : St → C → FinDist K St) (s : St) (c : C) : Prop := 0 < (κ s c).mass

/-- the condition that the next state is determined, given that the cell is avoided.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`: the scalars
* `κ`: the law of the next state on the event that a cell is avoided
* `s`: the state
* `c`: the cell

The result is the proposition that `κ s c` charges at most one state. -/
def NextDetermined (κ : St → C → FinDist K St) (s : St) (c : C) : Prop :=
  ∀ t t', (κ s c).Charges t → (κ s c).Charges t' → t = t'

/-- the capabilities of a chain lie between 0 and 1.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `h1`: the hypothesis that its mass is at most 1
* `g`: the goal
* `s`: the state

The result is the pair of bounds. -/
theorem chainCap_bounds (κ : St → C → FinDist K St) (h0 : ∀ s c, (κ s c).NonNeg)
    (h1 : ∀ s c, (κ s c).mass ≤ 1) : ∀ g s, 0 ≤ chainCap κ g s ∧ chainCap κ g s ≤ 1
  | [], _ => ⟨zero_le_one, le_rfl⟩
  | c :: g, s => by
      have ih := chainCap_bounds κ h0 h1 g
      constructor
      · refine le_trans ?_ (expect_mono_of_charges _ (h0 s c) (fun _ => 0) _ fun s' _ => (ih s').1)
        rw [expect_const', mul_zero]
      · refine (expect_mono_of_charges _ (h0 s c) _ (fun _ => 1) fun s' _ => (ih s').2).trans ?_
        rw [expect_const', mul_one]
        exact h1 s c

/-- the capability of a goal of listed cells is positive if every listed cell can be avoided along
the chain.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `cells`: the cells that goals list
* `g`: the goal
* `n`: the number of steps
* `s`: the state

The unnamed hypotheses say that `g` lists cells of `cells`, that it has at most `n` of them, and
that along the next `n` steps every listed cell is avoided with positive probability.  The result is
the positivity. -/
theorem chainCap_pos (κ : St → C → FinDist K St) (h0 : ∀ s c, (κ s c).NonNeg) (cells : List C) :
    ∀ (g : List C) (n : ℕ) (s : St), (∀ c ∈ g, c ∈ cells) → g.length ≤ n →
      ChainAlong κ cells (CanAvoid κ) n s → 0 < chainCap κ g s
  | [], _, _, _, _, _ => zero_lt_one
  | _ :: _, 0, _, _, h, _ => by simp at h
  | c :: g, n + 1, s, hg, hn, hpos => by
      obtain ⟨hm, hnext⟩ := hpos c (hg c List.mem_cons_self)
      rw [CanAvoid] at hm
      rw [chainCap, expect_eq_mass_mul _ hm.ne']
      refine mul_pos hm (expect_pos_of_isProb _ (condLaw_isProb _ (h0 s c) hm) _ fun s' hs' => ?_)
      exact chainCap_pos κ h0 cells g n s' (fun d hd => hg d (List.mem_cons_of_mem _ hd))
        (by simpa using hn) (hnext s' (condLaw_charges hs'))

/-- the worst path lies between 0 and 1.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `h1`: the hypothesis that its mass is at most 1
* `cells`: the cells that goals list
* `n`: the number of steps
* `s`: the state

The result is the pair of bounds. -/
theorem chainWorst_bounds (κ : St → C → FinDist K St) (h0 : ∀ s c, (κ s c).NonNeg)
    (h1 : ∀ s c, (κ s c).mass ≤ 1) (cells : List C) :
    ∀ n s, 0 ≤ chainWorst κ cells n s ∧ chainWorst κ cells n s ≤ 1
  | 0, _ => ⟨zero_le_one, le_rfl⟩
  | n + 1, s => by
      refine LayeredModel.minD_one_bounds _ fun x hx => ?_
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
      have hm := LayeredModel.minD_one_bounds ((κ s c).support.map (chainWorst κ cells n))
        fun y hy => by
          obtain ⟨s', -, rfl⟩ := List.mem_map.1 hy
          exact chainWorst_bounds κ h0 h1 cells n s'
      have hq : 0 ≤ (κ s c).mass := by
        rw [FinDist.mass_eq_expect]
        refine le_trans ?_ (expect_mono_of_charges _ (h0 s c) (fun _ => 0) _ fun _ _ => zero_le_one)
        rw [expect_const', mul_zero]
      exact ⟨mul_nonneg hq hm.1, (mul_le_of_le_one_left hm.1 (h1 s c)).trans hm.2⟩

omit [IsStrictOrderedRing K] in
/-- the minimum of a list of positive numbers, with 1 for the empty list, is positive.

* `K`, `[Field K]`, `[LinearOrder K]`: the scalars
* `h01`: the hypothesis that 1 is positive
* `l`: the list
* `h`: the hypothesis that its members are positive

The result is `0 < minD 1 l`. -/
theorem minD_one_pos (h01 : (0 : K) < 1) (l : List K) (h : ∀ x ∈ l, 0 < x) : 0 < minD 1 l := by
  by_cases hl : l = []
  · subst hl
    exact h01
  · exact h _ (minD_mem 1 l hl)

/-- the worst path is positive if every listed cell can be avoided along the chain.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `cells`: the cells that goals list
* `n`: the number of steps
* `s`: the state

The unnamed hypothesis says that each listed cell can be avoided along the next `n` steps.  The
result is `0 < chainWorst κ cells n s`. -/
theorem chainWorst_pos (κ : St → C → FinDist K St) (cells : List C) :
    ∀ n s, ChainAlong κ cells (CanAvoid κ) n s → 0 < chainWorst κ cells n s
  | 0, _, _ => zero_lt_one
  | n + 1, s, h => by
      refine minD_one_pos zero_lt_one _ fun x hx => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      refine mul_pos (h c hc).1 (minD_one_pos zero_lt_one _ fun y hy => ?_)
      obtain ⟨s', hs', rfl⟩ := List.mem_map.1 hy
      exact chainWorst_pos κ cells n s' ((h c hc).2 s' ((FinDist.mem_support_iff _ _).1 hs'))

/-- **Proposition 3 (e), first inequality, for a chain**: the worst path is a lower bound of the
capability of every goal.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `h1`: the hypothesis that its mass is at most 1
* `cells`: the cells that goals list
* `g`: the goal
* `n`: the number of steps
* `s`: the state

The unnamed hypotheses say that `g` lists cells of `cells` and has at most `n` of them.  The result
is `chainWorst κ cells n s ≤ chainCap κ g s`. -/
theorem chainWorst_le (κ : St → C → FinDist K St) (h0 : ∀ s c, (κ s c).NonNeg)
    (h1 : ∀ s c, (κ s c).mass ≤ 1) (cells : List C) :
    ∀ (g : List C) (n : ℕ) (s : St), (∀ c ∈ g, c ∈ cells) → g.length ≤ n →
      chainWorst κ cells n s ≤ chainCap κ g s
  | [], n, s, _, _ => (chainWorst_bounds κ h0 h1 cells n s).2
  | _ :: _, 0, _, _, h => by simp at h
  | c :: g, n + 1, s, hg, hn => by
      rw [chainWorst, chainCap]
      refine (minD_le_of_mem 1 _ (List.mem_map_of_mem (hg c List.mem_cons_self))).trans ?_
      rw [← expect_const']
      refine expect_mono_of_charges _ (h0 s c) _ _ fun s' hs' => ?_
      refine (minD_le_of_mem 1 _ (List.mem_map_of_mem ((FinDist.mem_support_iff _ _).2 hs'))).trans
        (chainWorst_le κ h0 h1 cells g n s' (fun d hd => hg d (List.mem_cons_of_mem _ hd)) ?_)
      simpa using hn

/-! ### The recursion and the sum over the goals -/

/-- one step of the sum over the goals: the goals that begin with the cell `c`.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `cells`: the cells that goals list
* `φ`: the power
* `hmul`: the hypothesis that `φ` is multiplicative on positive numbers
* `n`: the number of steps after this one
* `s`: the state
* `hpos`: the hypothesis that along the next `n + 1` steps every listed cell is avoided with
  positive probability
* `c`: the cell
* `hc`: the hypothesis that it is listed
* `g`: the rest of the goal
* `hg`: the hypothesis that `g` is a goal of at most `n` listed cells

The result: the conditional law is a probability; the capability of `g` is positive at every state
that it charges; and `φ` of the capability of `c :: g` is `φ` of the probability to avoid `c` times
`φ` of the conditional expectation of the capability of `g`. -/
theorem chain_step (κ : St → C → FinDist K St) (h0 : ∀ s c, (κ s c).NonNeg) (cells : List C)
    (φ : K → K) (hmul : ∀ a b, 0 < a → 0 < b → φ (a * b) = φ a * φ b) (n : ℕ) (s : St)
    (hpos : ChainAlong κ cells (CanAvoid κ) (n + 1) s) (c : C) (hc : c ∈ cells)
    (g : List C) (hg : g ∈ goalsUpTo cells n) :
    (condLaw (κ s c)).IsProb ∧
      (∀ s', (condLaw (κ s c)).Charges s' → 0 < chainCap κ g s') ∧
        φ (chainCap κ (c :: g) s)
          = φ (κ s c).mass * φ ((condLaw (κ s c)).expect (chainCap κ g)) := by
  obtain ⟨hm, hnext⟩ := hpos c hc
  rw [CanAvoid] at hm
  obtain ⟨hl, hcg⟩ := (mem_goalsUpTo _ _ _).1 hg
  have hp := condLaw_isProb _ (h0 s c) hm
  have hcap : ∀ s', (condLaw (κ s c)).Charges s' → 0 < chainCap κ g s' := fun s' hs' =>
    chainCap_pos κ h0 cells g n s' hcg hl (hnext s' (condLaw_charges hs'))
  refine ⟨hp, hcap, ?_⟩
  rw [chainCap, expect_eq_mass_mul _ hm.ne',
    hmul _ _ hm (expect_pos_of_isProb _ hp _ hcap)]

/-- **the recursion is an upper bound of the sum over the goals** where the power satisfies
Jensen's inequality for convex functions (steerability note, Proposition 3 (c)).

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `cells`: the cells that goals list
* `φ`: the power
* `hone`, `hmul`, `hnn`: the hypotheses that `φ 1 = 1`, that `φ` is multiplicative on positive
  numbers, and that it is not negative there
* `P`: a further condition on states and cells, for example that the next state is determined
* `hJ`: Jensen's inequality for `φ`, positive functions and the conditional laws at which `P` holds
* `n`: the number of steps
* `s`: the state

The unnamed hypotheses say that along the next `n` steps every listed cell is avoided with positive
probability and satisfies `P`.  The result is the inequality. -/
theorem sum_le_chainRec (κ : St → C → FinDist K St) (h0 : ∀ s c, (κ s c).NonNeg) (cells : List C)
    (φ : K → K) (hone : φ 1 = 1) (hmul : ∀ a b, 0 < a → 0 < b → φ (a * b) = φ a * φ b)
    (hnn : ∀ a, 0 < a → 0 ≤ φ a) (P : St → C → Prop)
    (hJ : ∀ s c (f : St → K), P s c → (condLaw (κ s c)).IsProb →
      (∀ s', (condLaw (κ s c)).Charges s' → 0 < f s') →
        φ ((condLaw (κ s c)).expect f) ≤ (condLaw (κ s c)).expect fun s' => φ (f s')) :
    ∀ n s, ChainAlong κ cells (CanAvoid κ) n s → ChainAlong κ cells P n s →
      ((goalsUpTo cells n).map fun g => φ (chainCap κ g s)).sum ≤ chainRec κ cells φ n s
  | 0, _, _, _ => by simp [goalsUpTo, goalsOfLength, chainCap, chainRec, hone]
  | n + 1, s, hpos, hP => by
      rw [sum_goalsUpTo_succ, chainRec]
      refine add_le_add hone.le (List.sum_le_sum fun c hc => ?_)
      have hm : 0 < (κ s c).mass := (hpos c hc).1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (expect_mono_of_charges _
        (condLaw_isProb _ (h0 s c) hm).1 _ _ fun s' hs' =>
          sum_le_chainRec κ h0 cells φ hone hmul hnn P hJ n s' ((hpos c hc).2 s'
            (condLaw_charges hs')) ((hP c hc).2 s' (condLaw_charges hs'))) (hnn _ hm))
      rw [expect_sum_map, ← List.sum_map_mul_left]
      refine List.sum_le_sum fun g hg => ?_
      obtain ⟨hp, hcap, heq⟩ := chain_step κ h0 cells φ hmul n s hpos c hc g hg
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hJ s c _ (hP c hc).1 hp hcap) (hnn _ hm)

/-- **the recursion is a lower bound of the sum over the goals** where the power satisfies Jensen's
inequality for concave functions (steerability note, Proposition 3 (c)).

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `cells`: the cells that goals list
* `φ`: the power
* `hone`, `hmul`, `hnn`: the hypotheses that `φ 1 = 1`, that `φ` is multiplicative on positive
  numbers, and that it is not negative there
* `P`: a further condition on states and cells, for example that the next state is determined
* `hJ`: Jensen's inequality for `φ`, positive functions and the conditional laws at which `P` holds
* `n`: the number of steps
* `s`: the state

The unnamed hypotheses say that along the next `n` steps every listed cell is avoided with positive
probability and satisfies `P`.  The result is the inequality. -/
theorem chainRec_le_sum (κ : St → C → FinDist K St) (h0 : ∀ s c, (κ s c).NonNeg) (cells : List C)
    (φ : K → K) (hone : φ 1 = 1) (hmul : ∀ a b, 0 < a → 0 < b → φ (a * b) = φ a * φ b)
    (hnn : ∀ a, 0 < a → 0 ≤ φ a) (P : St → C → Prop)
    (hJ : ∀ s c (f : St → K), P s c → (condLaw (κ s c)).IsProb →
      (∀ s', (condLaw (κ s c)).Charges s' → 0 < f s') →
        ((condLaw (κ s c)).expect fun s' => φ (f s')) ≤ φ ((condLaw (κ s c)).expect f)) :
    ∀ n s, ChainAlong κ cells (CanAvoid κ) n s → ChainAlong κ cells P n s →
      chainRec κ cells φ n s ≤ ((goalsUpTo cells n).map fun g => φ (chainCap κ g s)).sum
  | 0, _, _, _ => by simp [goalsUpTo, goalsOfLength, chainCap, chainRec, hone]
  | n + 1, s, hpos, hP => by
      rw [sum_goalsUpTo_succ, chainRec]
      refine add_le_add hone.ge (List.sum_le_sum fun c hc => ?_)
      have hm : 0 < (κ s c).mass := (hpos c hc).1
      refine (mul_le_mul_of_nonneg_left (expect_mono_of_charges _
        (condLaw_isProb _ (h0 s c) hm).1 _ _ fun s' hs' =>
          chainRec_le_sum κ h0 cells φ hone hmul hnn P hJ n s' ((hpos c hc).2 s'
            (condLaw_charges hs')) ((hP c hc).2 s' (condLaw_charges hs'))) (hnn _ hm)).trans ?_
      rw [expect_sum_map, ← List.sum_map_mul_left]
      refine List.sum_le_sum fun g hg => ?_
      obtain ⟨hp, hcap, heq⟩ := chain_step κ h0 cells φ hmul n s hpos c hc g hg
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hJ s c _ (hP c hc).1 hp hcap) (hnn _ hm)

/-- **Proposition 3 (b) for a chain, second case**: the recursion is the sum over the goals, for
every power, if each next state is determined, given that the cell is avoided.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `cells`: the cells that goals list
* `φ`: the power
* `hone`, `hmul`, `hnn`: the hypotheses that `φ 1 = 1`, that `φ` is multiplicative on positive
  numbers, and that it is not negative there
* `n`: the number of steps
* `s`: the state
* `hpos`: the hypothesis that along the next `n` steps every listed cell is avoided with positive
  probability
* `hdet`: the hypothesis that along the next `n` steps the next state is determined

The result is the equation. -/
theorem chainRec_eq_sum_of_determined (κ : St → C → FinDist K St) (h0 : ∀ s c, (κ s c).NonNeg)
    (cells : List C) (φ : K → K) (hone : φ 1 = 1)
    (hmul : ∀ a b, 0 < a → 0 < b → φ (a * b) = φ a * φ b) (hnn : ∀ a, 0 < a → 0 ≤ φ a) (n : ℕ)
    (s : St) (hpos : ChainAlong κ cells (CanAvoid κ) n s)
    (hdet : ChainAlong κ cells (NextDetermined κ) n s) :
    chainRec κ cells φ n s = ((goalsUpTo cells n).map fun g => φ (chainCap κ g s)).sum := by
  have key : ∀ s c (f : St → K), NextDetermined κ s c → (condLaw (κ s c)).IsProb →
      φ ((condLaw (κ s c)).expect f) = (condLaw (κ s c)).expect fun s' => φ (f s') := by
    intro s c f hd hp
    obtain ⟨t, ht⟩ : ∃ t, (condLaw (κ s c)).Charges t := by
      by_contra hno
      have h1 := (expect_congr_of_charges (condLaw (κ s c)) (fun _ => 1) (fun _ => 0)
        fun t ht => absurd ⟨t, ht⟩ hno)
      rw [expect_const_of_mass _ hp.2, expect_const_of_mass _ hp.2] at h1
      exact one_ne_zero h1
    have hE : ∀ f : St → K, (condLaw (κ s c)).expect f = f t := fun f =>
      (expect_congr_of_charges _ f (fun _ => f t) fun t' ht' => by
        rw [hd t' t (condLaw_charges ht') (condLaw_charges ht)]).trans
        (expect_const_of_mass _ hp.2 _)
    rw [hE, hE]
  exact le_antisymm
    (chainRec_le_sum κ h0 cells φ hone hmul hnn _ (fun s c f hd hp _ => (key s c f hd hp).ge) n s
      hpos hdet)
    (sum_le_chainRec κ h0 cells φ hone hmul hnn _ (fun s c f hd hp _ => (key s c f hd hp).le) n s
      hpos hdet)

end Bounds

end Steerability

end SafeAgents
