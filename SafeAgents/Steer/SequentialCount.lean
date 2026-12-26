import SafeAgents.Steer.SequentialProp3
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul

/-!
# The note's sequential model: the greedy recursion against the sum over the goals

`notes/steerability.md`, Section 3; the objects are those of `SafeAgents/Steer/Sequential.lean`.
Proved as stated there: `prop3b` (R_e = N̂_e for e = 1 or point masses σ̃), `prop3c_count`
(N̂_e ≤ R_e) and `prop3d_count` (N_{−κ} ≤ N̂_{−κ} ≤ R_{−κ}).  Two hypotheses are not needed:
`prop3b` holds without `q > 0`, and N̂_e ≤ R_e holds for every integer e (`goalSum_le_prevRec`).

The route is the same for all exponents, so it is written for a function `φ` in place of the
power `x ↦ x ^ e` (technical devices: `powKernel`, `goalSumOf`; the real exponents of
`SafeAgents/Steer/SequentialReal.lean` use it too).

* `capGreedy_sum_le`, `le_capGreedy_sum`: Σ_g φ(Ĉ^g) is a sub-solution (super-solution) of
  `V = 1 + K_φ V` if `φ(q · E f) ≤ φ(q) · E φ(f)` (`≥`) at every step.
* `le_of_subsolution`: a sub-solution is at most a super-solution, by the rank `T`.
* `jensen_expect`: Jensen's inequality for a `FinDist` over an ordered field.
-/

namespace SafeAgents

namespace Steerability

/-! ### Jensen's inequality for finitely supported laws -/

/-- an expectation as a finite sum over charged points.

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `d`: the finitely supported weights

The result is a finite set `t` of indices with weights `w` and points `p` such that every `p i`,
`i ∈ t`, is charged, `w` is non-negative on `t` if `d` is, and `E_d g = Σ_{i ∈ t} w i • g (p i)`
for every integrand `g`. -/
theorem expect_eq_sum_charged {K α : Type} [Field K] [LinearOrder K] (d : FinDist K α) :
    ∃ (n : ℕ) (t : Finset (Fin n)) (w : Fin n → K) (p : Fin n → α),
      (∀ i ∈ t, d.Charges (p i)) ∧ (d.NonNeg → ∀ i ∈ t, 0 ≤ w i) ∧
      ∀ g : α → K, d.expect g = ∑ i ∈ t, w i • g (p i) := by
  classical
  obtain ⟨l⟩ := d
  refine ⟨l.length, Finset.univ.filter fun i => (l[i.1]).2 ≠ 0, fun i => (l[i.1]).2,
    fun i => (l[i.1]).1, fun i hi => ⟨_, List.getElem_mem _, (Finset.mem_filter.1 hi).2⟩,
    fun h i _ => h _ (List.getElem_mem _), fun g => ?_⟩
  have hs : ∑ i ∈ Finset.univ.filter (fun i : Fin l.length => (l[i.1]).2 ≠ 0),
      (l[i.1]).2 • g (l[i.1]).1 = ∑ i : Fin l.length, (l[i.1]).2 • g (l[i.1]).1 :=
    Finset.sum_filter_of_ne fun i _ h h0 => h (by rw [h0, zero_smul])
  exact (Fin.sum_univ_fun_getElem l fun p => p.2 • g p.1).symm.trans hs.symm

/-- **Jensen's inequality** for a finitely supported probability law and a convex function.

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `I`: the set on which `φ` is convex
* `φ`: the convex function
* `hφ`: the convexity of `φ` on `I`
* `d`: the law
* `hd`: the hypothesis that `d` is a probability law
* `f`: the integrand
* `hf`: the hypothesis that `f` has its values in `I` at the charged points

The result is `φ(E_d f) ≤ E_d φ(f)`. -/
theorem jensen_expect {K α : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {I : Set K}
    {φ : K → K} (hφ : ConvexOn K I φ) (d : FinDist K α) (hd : d.IsProb) (f : α → K)
    (hf : ∀ a, d.Charges a → f a ∈ I) : φ (d.expect f) ≤ d.expect fun a => φ (f a) := by
  obtain ⟨n, t, w, p, hc, h0, hE⟩ := expect_eq_sum_charged d
  rw [hE, hE]
  refine hφ.map_sum_le (h0 hd.1) ?_ fun i hi => hf _ (hc i hi)
  have h1 := hd.2
  rw [FinDist.mass_eq_expect, hE] at h1
  simpa using h1

namespace LayeredModel

variable {K C St Ah Ar : Type}

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq C]

/-! ### The recursion (13) for a general function of q -/

omit [IsStrictOrderedRing K] in
/-- auxiliary: the kernel of (13) with `φ(q)` in place of the power `q^e`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `φ`: the function of `q`

The result is the kernel `s ↦ Σ_c φ(q(s, c)) σ̃(s, c)`, zero where `T s = 0`. -/
def powKernel (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (φ : K → K) :
    FinKernel K St St := fun s =>
  if M.T s = 0 then FinDist.zero
  else (FinDist.ofFn M.cells fun c => φ (M.prevCap s c)).bind (M.sigTilde greedy s)

/-- auxiliary: the sum over the goals `G(s)` of `φ` of the capability.

* `K`: the scalars
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`: the sums of the scalars
* `M`: the model
* `cap`: the capability of each goal at each state
* `φ`: the function of the capability
* `s`: the state

The result is `Σ_{g ∈ G(s)} φ(cap(g, s))`. -/
def goalSumOf {K : Type} [Field K] (M : LayeredModel K St Ah Ar C) (cap : List C → St → K)
    (φ : K → K) (s : St) : K :=
  ((goalsUpTo M.cells (M.T s)).map fun g => φ (cap g s)).sum

omit [IsStrictOrderedRing K] in
/-- the expectation under `powKernel`, written out.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `φ`: the function of `q`
* `s`: the state
* `f`: the integrand

The result is `E_{K_φ(s)} f = Σ_c φ(q(s, c)) E_{σ̃(s, c)} f`, and 0 where `T s = 0`. -/
theorem expect_powKernel (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (φ : K → K)
    (s : St) (f : St → K) :
    (M.powKernel greedy φ s).expect f = if M.T s = 0 then 0 else
      (M.cells.map fun c => φ (M.prevCap s c) * (M.sigTilde greedy s c).expect f).sum := by
  unfold powKernel
  split_ifs
  · rfl
  · rw [FinDist.expect_bind, expect_ofFn]

/-- **the comparison principle** of `V = 1 + K_φ V`: a sub-solution is at most a super-solution.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `φ`: the function of `q`
* `hφ`: the hypothesis `φ(q(s, c)) ≥ 0` for listed cells wherever a step is left
* `U`: the sub-solution
* `V`: the super-solution
* `hU`: the hypothesis `U ≤ 1 + K_φ U`
* `hV`: the hypothesis `1 + K_φ V ≤ V`
* `s`: the state

The result is `U s ≤ V s`. -/
theorem le_of_subsolution (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c)
    (φ : K → K) (hφ : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 ≤ φ (M.prevCap s c)) (U V : St → K)
    (hU : ∀ s, U s ≤ 1 + (M.powKernel greedy φ s).expect U)
    (hV : ∀ s, 1 + (M.powKernel greedy φ s).expect V ≤ V s) (s : St) : U s ≤ V s := by
  induction hn : M.T s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    refine (hU s).trans (le_trans ?_ (hV s))
    rw [expect_powKernel, expect_powKernel]
    split_ifs with hT
    · exact le_rfl
    have hs := Nat.pos_of_ne_zero hT
    refine add_le_add le_rfl (List.sum_le_sum fun c hc => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (hφ s hs c hc)
    refine expect_mono_of_charges _ (sigTilde_isProb M hM greedy hgr hs (hq s hs c hc)).1 _ _
      fun s' hs' => ?_
    have hT' := sigTilde_T M hM greedy hgr hs hs'
    exact ih (M.T s') (by omega) s' rfl

omit [IsStrictOrderedRing K] in
/-- the sum over the goals one step before, by the first cell.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `greedy`: the greedy actions
* `φ`: the function of the capability
* `s`: the state
* `n`: the number of steps left after one step
* `hn`: the hypothesis `T s = n + 1`

The result is `Σ_{g ∈ G(s)} φ(Ĉ^g(s)) = φ(1) + Σ_c Σ_{|g| ≤ n} φ(Ĉ^{c::g}(s))`. -/
theorem goalSumOf_succ (M : LayeredModel K St Ah Ar C) (greedy : St → C → Ah) (φ : K → K)
    (s : St) (n : ℕ) (hn : M.T s = n + 1) :
    M.goalSumOf (M.capGreedy greedy) φ s = φ 1 + (M.cells.map fun c =>
      ((goalsUpTo M.cells n).map fun g => φ (M.capGreedy greedy (c :: g) s)).sum).sum := by
  rw [goalSumOf, hn, sum_goalsUpTo_succ]
  rfl

omit [IsStrictOrderedRing K] in
/-- the image of the goal sum under the kernel, by the first cell.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `φ`: the function of the capability
* `s`: the state
* `n`: the number of steps left after one step
* `hn`: the hypothesis `T s = n + 1`

The result is `K_φ (Σ_g φ(Ĉ^g)) (s) = Σ_c Σ_{|g| ≤ n} φ(q(s, c)) · E_{σ̃(s, c)} φ(Ĉ^g)`. -/
theorem expect_powKernel_goalSumOf (M : LayeredModel K St Ah Ar C) (hM : M.WF)
    (greedy : St → C → Ah) (hgr : M.IsGreedy greedy) (φ : K → K) (s : St) (n : ℕ)
    (hn : M.T s = n + 1) :
    (M.powKernel greedy φ s).expect (M.goalSumOf (M.capGreedy greedy) φ)
      = (M.cells.map fun c => ((goalsUpTo M.cells n).map fun g => φ (M.prevCap s c)
          * (M.sigTilde greedy s c).expect fun s' => φ (M.capGreedy greedy g s')).sum).sum := by
  have hs : 0 < M.T s := by omega
  rw [expect_powKernel, ite_eq_right hs.ne']
  congr 1
  refine List.map_congr_left fun c _ => ?_
  rw [List.sum_map_mul_left, ← expect_sum_map]
  congr 1
  refine expect_congr_of_charges _ _ _ fun s' hs' => ?_
  have hT := sigTilde_T M hM greedy hgr hs hs'
  rw [goalSumOf, show M.T s' = n by omega]

/-- the goal sum is a sub-solution where `φ` satisfies the one-step inequality `≤`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `φ`: the function of the capability
* `h1`: the hypothesis `φ(1) = 1`
* `h`: the one-step inequality `φ(Ĉ^{c::g}(s)) ≤ φ(q(s, c)) · E_{σ̃(s, c)} φ(Ĉ^g)` for listed
  cells and goals that fit the horizon
* `s`: the state

The result is `N ≤ 1 + K_φ N` at `s` for `N = Σ_g φ(Ĉ^g)`. -/
theorem capGreedy_sum_le (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (φ : K → K) (h1 : φ 1 = 1)
    (h : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, ∀ g : List C, (∀ d ∈ g, d ∈ M.cells) →
      g.length + 1 ≤ M.T s → φ (M.capGreedy greedy (c :: g) s)
        ≤ φ (M.prevCap s c) * (M.sigTilde greedy s c).expect fun s' => φ (M.capGreedy greedy g s'))
    (s : St) : M.goalSumOf (M.capGreedy greedy) φ s
      ≤ 1 + (M.powKernel greedy φ s).expect (M.goalSumOf (M.capGreedy greedy) φ) := by
  by_cases hT : M.T s = 0
  · rw [expect_powKernel, ite_eq_left hT]
    simp [goalSumOf, hT, goalsUpTo, goalsOfLength, capGreedy, h1]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hT
  rw [goalSumOf_succ M greedy φ s n hn, expect_powKernel_goalSumOf M hM greedy hgr φ s n hn]
  refine add_le_add h1.le (List.sum_le_sum fun c hc => List.sum_le_sum fun g hg => ?_)
  obtain ⟨hl, hg'⟩ := (mem_goalsUpTo _ _ _).1 hg
  exact h s (Nat.pos_of_ne_zero hT) c hc g hg' (by omega)

/-- the goal sum is a super-solution where `φ` satisfies the one-step inequality `≥`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `φ`: the function of the capability
* `h1`: the hypothesis `φ(1) = 1`
* `h`: the one-step inequality `φ(q(s, c)) · E_{σ̃(s, c)} φ(Ĉ^g) ≤ φ(Ĉ^{c::g}(s))` for listed
  cells and goals that fit the horizon
* `s`: the state

The result is `1 + K_φ N ≤ N` at `s` for `N = Σ_g φ(Ĉ^g)`. -/
theorem le_capGreedy_sum (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (φ : K → K) (h1 : φ 1 = 1)
    (h : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, ∀ g : List C, (∀ d ∈ g, d ∈ M.cells) →
      g.length + 1 ≤ M.T s → φ (M.prevCap s c)
          * ((M.sigTilde greedy s c).expect fun s' => φ (M.capGreedy greedy g s'))
        ≤ φ (M.capGreedy greedy (c :: g) s))
    (s : St) : 1 + (M.powKernel greedy φ s).expect (M.goalSumOf (M.capGreedy greedy) φ)
      ≤ M.goalSumOf (M.capGreedy greedy) φ s := by
  by_cases hT : M.T s = 0
  · rw [expect_powKernel, ite_eq_left hT]
    simp [goalSumOf, hT, goalsUpTo, goalsOfLength, capGreedy, h1]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hT
  rw [goalSumOf_succ M greedy φ s n hn, expect_powKernel_goalSumOf M hM greedy hgr φ s n hn]
  refine add_le_add h1.ge (List.sum_le_sum fun c hc => List.sum_le_sum fun g hg => ?_)
  obtain ⟨hl, hg'⟩ := (mem_goalsUpTo _ _ _).1 hg
  exact h s (Nat.pos_of_ne_zero hT) c hc g hg' (by omega)

/-! ### Proposition 3 (b), (c), (d) for integer exponents -/

/-- **Prop. 3(b).**  If e = 1, or if every σ̃(s, c) is a point mass, then R_e = N̂_e.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `e`: the integer exponent
* `h`: the hypothesis `e = 1` or that every `σ̃(s, c)` is a point mass
* `s`: the state

The result is `R_e(s) = N̂_e(s)`. -/
theorem prop3b (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) (e : ℤ)
    (h : e = 1 ∨ ∀ s, 0 < M.T s → ∀ c ∈ M.cells,
      ∃ s', (M.sigTilde greedy s c).toFinsupp = (FinDist.pure s' : FinDist K St).toFinsupp)
    (s : St) : M.prevRec greedy e s = M.goalSum (M.capGreedy greedy) e s := by
  have _ := hq
  have key : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, ∀ g : List C, (M.capGreedy greedy (c :: g) s) ^ e
      = M.prevCap s c ^ e
        * (M.sigTilde greedy s c).expect fun s' => (M.capGreedy greedy g s') ^ e := by
    intro s hs c hc g
    rw [capGreedy, mul_zpow]
    congr 1
    rcases h with rfl | h
    · simp only [zpow_one]
    · obtain ⟨s', hs'⟩ := h s hs c hc
      have hE : ∀ f : St → K, (M.sigTilde greedy s c).expect f = f s' := fun f => by
        rw [← FinDist.expect_toFinsupp, hs', FinDist.expect_toFinsupp, FinDist.expect_pure]
      rw [hE, hE]
  refine (congrFun (prevRec_unique M hM greedy hgr e (M.goalSum (M.capGreedy greedy) e)
    fun s => ?_) s).symm
  exact le_antisymm
    (capGreedy_sum_le M hM greedy hgr (fun x => x ^ e) (one_zpow e)
      (fun s hs c hc g _ _ => (key s hs c hc g).le) s)
    (le_capGreedy_sum M hM greedy hgr (fun x => x ^ e) (one_zpow e)
      (fun s hs c hc g _ _ => (key s hs c hc g).ge) s)

/-- the statement of `prop3c_count` for every integer exponent: N̂_e ≤ R_e.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `e`: the integer exponent
* `s`: the state

The result is `N̂_e(s) ≤ R_e(s)`; for `e = 0` and `e = 1` it is an equality
(`prevRec_zero_eq_card`, `prop3b`). -/
theorem goalSum_le_prevRec (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) (e : ℤ)
    (s : St) : M.goalSum (M.capGreedy greedy) e s ≤ M.prevRec greedy e s := by
  refine le_of_subsolution M hM greedy hgr hq (fun x => x ^ e)
    (fun s hs c hc => zpow_nonneg (hq s hs c hc).le e) _ _
    (capGreedy_sum_le M hM greedy hgr (fun x => x ^ e) (one_zpow e)
      fun s hs c hc g hg hl => ?_)
    (fun s => (prevRec_eq M hM greedy hgr e s).ge) s
  have hp := sigTilde_isProb M hM greedy hgr hs (hq s hs c hc)
  show M.capGreedy greedy (c :: g) s ^ e ≤ M.prevCap s c ^ e * _
  rw [capGreedy, mul_zpow]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (hq s hs c hc).le e)
  refine jensen_expect (convexOn_zpow e) _ hp _ fun s' hs' => ?_
  have hT := sigTilde_T M hM greedy hgr hs hs'
  exact (capGreedy_bounds M hM greedy hgr hq g hg s' (by omega)).1

/-- **Prop. 3(c) at count level.**  N̂_e ≤ R_e for integers e ≥ 1 and e ≤ −1.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `e`: the integer exponent
* `he`: the hypothesis `1 ≤ e` or `e ≤ −1`
* `s`: the state

The result is `N̂_e(s) ≤ R_e(s)`. -/
theorem prop3c_count (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) (e : ℤ)
    (he : 1 ≤ e ∨ e ≤ -1) (s : St) :
    M.goalSum (M.capGreedy greedy) e s ≤ M.prevRec greedy e s := by
  have _ := he
  exact goalSum_le_prevRec M hM greedy hgr hq e s

/-- **Prop. 3(d) at count level** (κ = 1/ζ′ natural): N_{−κ} ≤ N̂_{−κ} ≤ R_{−κ}, which is (14).

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[DecidableEq C]`: cells are compared
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `κ`: the natural number `1/ζ′`
* `hκ`: the hypothesis `1 ≤ κ`
* `s`: the state

The result is `N_{−κ}(s) ≤ N̂_{−κ}(s) ∧ N̂_{−κ}(s) ≤ R_{−κ}(s)`. -/
theorem prop3d_count (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) (κ : ℕ)
    (hκ : 1 ≤ κ) (s : St) :
    M.goalSum M.capNote (-(κ : ℤ)) s ≤ M.goalSum (M.capGreedy greedy) (-(κ : ℤ)) s ∧
      M.goalSum (M.capGreedy greedy) (-(κ : ℤ)) s ≤ M.prevRec greedy (-(κ : ℤ)) s := by
  refine ⟨List.sum_le_sum fun g hg => ?_, prop3c_count M hM greedy hgr hq _ (Or.inr (by omega)) s⟩
  obtain ⟨hl, hc⟩ := (mem_goalsUpTo _ _ _).1 hg
  have h0 := (capGreedy_bounds M hM greedy hgr hq g hc s hl).1
  have h1 := prop3a M hM greedy hgr hq g hc s hl
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos h0 κ) (pow_le_pow_left₀ h0.le h1 κ)

end LayeredModel

end Steerability

end SafeAgents
