import SafeAgents.Steer.EventChain

/-!
# A greedy overseer over a chain of steps: the comparison for integer and real exponents

`SafeAgents/Steer/EventChain.lean` compares the recursion of a chain of steps with the sum over the
goals, for every power with Jensen's inequality.  Here the powers are `x ^ e`:

* `chainRec_zpow_eq_sum`, `chainRec_rpow_eq_sum`: Proposition 3 (b) of the steerability note, for
  `e = 1` or determined next states;
* `sum_le_chainRec_zpow`, `chainRec_rpow`: Proposition 3 (c);
* `steer_mono`: the steerability functional is monotone in the capabilities;
* `chain_steer`: the first inequality of Proposition 3 (d).
-/

namespace SafeAgents

namespace Steerability

variable {K St C : Type}

/-- the empty condition holds along every chain.

* `St`, `C`: the states and the cells
* `K`, `[Zero K]`: the scalars
* `κ`: the law of the next state on the event that a cell is avoided
* `cells`: the cells that goals list
* `n`: the number of steps
* `s`: the state

The result is the condition along the chain. -/
theorem chainAlong_true [Zero K] (κ : St → C → FinDist K St) (cells : List C) (n : ℕ) (s : St) :
    ChainAlong κ cells (fun _ _ => True) n s :=
  ChainAlong.of_invariant (fun _ _ => True) (fun _ _ _ _ _ => ⟨trivial, fun _ _ => trivial⟩) n s
    trivial

section Zpow

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Proposition 3 (c) for a chain, integer exponents**: the recursion is an upper bound of the sum
over the goals.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `cells`: the cells that goals list
* `e`: the exponent, any integer
* `n`: the number of steps
* `s`: the state
* `hpos`: the hypothesis that along the next `n` steps every listed cell is avoided with positive
  probability

The result is the inequality. -/
theorem sum_le_chainRec_zpow (κ : St → C → FinDist K St) (h0 : ∀ s c, (κ s c).NonNeg)
    (cells : List C) (e : ℤ) (n : ℕ) (s : St) (hpos : ChainAlong κ cells (CanAvoid κ) n s) :
    ((goalsUpTo cells n).map fun g => chainCap κ g s ^ e).sum
      ≤ chainRec κ cells (fun x => x ^ e) n s :=
  sum_le_chainRec κ h0 cells (fun x => x ^ e) (one_zpow e) (fun a b _ _ => mul_zpow a b e)
    (fun _ ha => zpow_nonneg ha.le e) (fun _ _ => True)
    (fun _ _ f _ hp hf => jensen_expect (convexOn_zpow e) _ hp f hf) n s hpos
    (chainAlong_true κ cells n s)

/-- **Proposition 3 (b) for a chain, integer exponents**: the recursion is the sum over the goals if
the exponent is 1 or each next state is determined, given that the cell is avoided.

* `St`, `C`: the states and the cells
* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `cells`: the cells that goals list
* `e`: the exponent
* `n`: the number of steps
* `s`: the state
* `hpos`: the hypothesis that along the next `n` steps every listed cell is avoided with positive
  probability
* `h`: the hypothesis of part (b)

The result is the equation. -/
theorem chainRec_zpow_eq_sum (κ : St → C → FinDist K St) (h0 : ∀ s c, (κ s c).NonNeg)
    (cells : List C) (e : ℤ) (n : ℕ) (s : St) (hpos : ChainAlong κ cells (CanAvoid κ) n s)
    (h : e = 1 ∨ ChainAlong κ cells (NextDetermined κ) n s) :
    chainRec κ cells (fun x => x ^ e) n s
      = ((goalsUpTo cells n).map fun g => chainCap κ g s ^ e).sum := by
  rcases h with rfl | h
  · refine le_antisymm ?_ (sum_le_chainRec_zpow κ h0 cells 1 n s hpos)
    refine chainRec_le_sum κ h0 cells (fun x => x ^ (1 : ℤ)) (one_zpow 1)
      (fun a b _ _ => mul_zpow a b 1) (fun _ ha => zpow_nonneg ha.le 1) (fun _ _ => True)
      (fun _ _ f _ _ _ => ?_) n s hpos (chainAlong_true κ cells n s)
    simp only [zpow_one]
    exact le_rfl
  · exact chainRec_eq_sum_of_determined κ h0 cells (fun x => x ^ e) (one_zpow e)
      (fun a b _ _ => mul_zpow a b e) (fun _ ha => zpow_nonneg ha.le e) n s hpos h

end Zpow

/-! ### Real exponents and the steerability functional -/

/-- **Proposition 3 (c) for a chain, real exponents**: the recursion is an upper bound of the sum
over the goals for `e ≥ 1` and for `e < 0`, and a lower bound for `0 < e ≤ 1`.

* `St`, `C`: the states and the cells
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `cells`: the cells that goals list
* `e`: the exponent
* `n`: the number of steps
* `s`: the state
* `hpos`: the hypothesis that along the next `n` steps every listed cell is avoided with positive
  probability

The result is the pair of inequalities. -/
theorem chainRec_rpow (κ : St → C → FinDist ℝ St) (h0 : ∀ s c, (κ s c).NonNeg) (cells : List C)
    (e : ℝ) (n : ℕ) (s : St) (hpos : ChainAlong κ cells (CanAvoid κ) n s) :
    ((1 ≤ e ∨ e < 0) → ((goalsUpTo cells n).map fun g => chainCap κ g s ^ e).sum
        ≤ chainRec κ cells (fun x => x ^ e) n s) ∧
      ((0 < e ∧ e ≤ 1) → chainRec κ cells (fun x => x ^ e) n s
        ≤ ((goalsUpTo cells n).map fun g => chainCap κ g s ^ e).sum) := by
  constructor
  · intro he
    have hconv : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ e := by
      rcases he with he | he
      · exact (convexOn_rpow he).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
      · exact convexOn_rpow_of_nonpos he.le
    exact sum_le_chainRec κ h0 cells (fun x => x ^ e) (Real.one_rpow e)
      (fun _ _ ha hb => Real.mul_rpow ha.le hb.le) (fun _ ha => Real.rpow_nonneg ha.le e)
      (fun _ _ => True) (fun _ _ f _ hp hf => jensen_expect hconv _ hp f hf) n s hpos
      (chainAlong_true κ cells n s)
  · rintro ⟨he0, he1⟩
    exact chainRec_le_sum κ h0 cells (fun x => x ^ e) (Real.one_rpow e)
      (fun _ _ ha hb => Real.mul_rpow ha.le hb.le) (fun _ ha => Real.rpow_nonneg ha.le e)
      (fun _ _ => True) (fun _ _ f _ hp hf => jensen_expect_concave
        (Real.concaveOn_rpow he0.le he1) _ hp f fun s' hs' => (hf s' hs').le) n s hpos
      (chainAlong_true κ cells n s)

/-- **Proposition 3 (b) for a chain, real exponents**: the recursion is the sum over the goals if
the exponent is 1 or each next state is determined, given that the cell is avoided.

* `St`, `C`: the states and the cells
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `cells`: the cells that goals list
* `e`: the exponent
* `n`: the number of steps
* `s`: the state
* `hpos`: the hypothesis that along the next `n` steps every listed cell is avoided with positive
  probability
* `h`: the hypothesis of part (b)

The result is the equation. -/
theorem chainRec_rpow_eq_sum (κ : St → C → FinDist ℝ St) (h0 : ∀ s c, (κ s c).NonNeg)
    (cells : List C) (e : ℝ) (n : ℕ) (s : St) (hpos : ChainAlong κ cells (CanAvoid κ) n s)
    (h : e = 1 ∨ ChainAlong κ cells (NextDetermined κ) n s) :
    chainRec κ cells (fun x => x ^ e) n s
      = ((goalsUpTo cells n).map fun g => chainCap κ g s ^ e).sum := by
  rcases h with rfl | h
  · obtain ⟨h1, h2⟩ := chainRec_rpow κ h0 cells 1 n s hpos
    exact le_antisymm (h2 ⟨one_pos, le_rfl⟩) (h1 (Or.inl le_rfl))
  · exact chainRec_eq_sum_of_determined κ h0 cells (fun x => x ^ e) (Real.one_rpow e)
      (fun _ _ ha hb => Real.mul_rpow ha.le hb.le) (fun _ ha => Real.rpow_nonneg ha.le e) n s hpos h

/-- each term of the steerability functional is not negative at a capability in `(0, 1]`.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis that it is positive
* `x`: the capability
* `h0`, `h1`: the hypotheses that `0 < x` and `x ≤ 1`

The result is `0 ≤ x ^ (-1 / ζ') - 1`. -/
theorem steer_term_nonneg {ζ' : ℝ} (hζ : 0 < ζ') {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    0 ≤ x ^ (-1 / ζ') - 1 :=
  sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1
    (div_neg_of_neg_of_pos (by norm_num) hζ).le)

/-- **the steerability functional is monotone**: larger capabilities, goal by goal, give a larger
steerability.

* `α`: the type of the goals
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis that it is positive
* `l`: the goals
* `f`, `g`: the two families of capabilities
* `h`: the hypothesis that `0 < f a ≤ g a ≤ 1` for every listed goal `a`

The result is `steer ζ' (l.map f) ≤ steer ζ' (l.map g)`. -/
theorem steer_mono {α : Type} {ζ' : ℝ} (hζ : 0 < ζ') (l : List α) (f g : α → ℝ)
    (h : ∀ a ∈ l, 0 < f a ∧ f a ≤ g a ∧ g a ≤ 1) : steer ζ' (l.map f) ≤ steer ζ' (l.map g) := by
  have he : -1 / ζ' < 0 := div_neg_of_neg_of_pos (by norm_num) hζ
  refine mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two ?_ ?_) (by linarith)
  · refine add_pos_of_pos_of_nonneg one_pos (List.sum_nonneg fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact steer_term_nonneg hζ ((h a ha).1.trans_le (h a ha).2.1) (h a ha).2.2
  · rw [List.map_map, List.map_map]
    refine add_le_add le_rfl (List.sum_le_sum fun a ha => ?_)
    exact sub_le_sub_right (Real.rpow_le_rpow_of_nonpos (h a ha).1 (h a ha).2.1 he.le) 1

/-- **Proposition 3 (d) for a chain, first inequality**: the recursion with the exponent `-1 / ζ'`
gives a lower bound of the steerability of the greedy overseer.

* `St`, `C`: the states and the cells
* `κ`: the law of the next state on the event that a cell is avoided
* `h0`: the hypothesis that its weights are not negative
* `h1`: the hypothesis that its mass is at most 1
* `cells`: the cells that goals list
* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis that it is positive
* `n`: the number of steps
* `s`: the state
* `hpos`: the hypothesis that along the next `n` steps every listed cell is avoided with positive
  probability

The result is the inequality. -/
theorem chain_steer (κ : St → C → FinDist ℝ St) (h0 : ∀ s c, (κ s c).NonNeg)
    (h1 : ∀ s c, (κ s c).mass ≤ 1) (cells : List C) (ζ' : ℝ) (hζ : 0 < ζ') (n : ℕ) (s : St)
    (hpos : ChainAlong κ cells (CanAvoid κ) n s) :
    -ζ' * Real.logb 2 (1 + chainRec κ cells (fun x => x ^ (-1 / ζ')) n s
        - (goalsUpTo cells n).length)
      ≤ steer ζ' ((goalsUpTo cells n).map fun g => chainCap κ g s) := by
  have he : -1 / ζ' < 0 := div_neg_of_neg_of_pos (by norm_num) hζ
  refine mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two ?_ ?_) (by linarith)
  · refine add_pos_of_pos_of_nonneg one_pos (List.sum_nonneg fun y hy => ?_)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hl, hc⟩ := (mem_goalsUpTo _ _ _).1 hg
    exact steer_term_nonneg hζ (chainCap_pos κ h0 cells g n s hc hl hpos)
      (chainCap_bounds κ h0 h1 g s).2
  · have h := (chainRec_rpow κ h0 cells (-1 / ζ') n s hpos).1 (Or.inr he)
    rw [List.map_map, Function.comp_def, sum_map_sub_one fun g => chainCap κ g s ^ (-1 / ζ')]
    linarith

end Steerability

end SafeAgents
