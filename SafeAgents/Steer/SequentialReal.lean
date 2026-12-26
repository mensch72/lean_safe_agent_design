import SafeAgents.Steer.SequentialCount
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities

/-!
# The note's sequential model: the same comparison for real exponents, and steerability

`notes/steerability.md`, Section 3; the objects are those of `SafeAgents/Steer/Sequential.lean`.
Proved as stated there: `prop3c_real` (N̂_e ≤ R_e for e ≥ 1 and e < 0, R_e ≤ N̂_e for 0 < e ≤ 1)
and `prop3d_real` (the lower bound (14) of the steerability for every ζ′ > 0).

The route is that of `SafeAgents/Steer/SequentialCount.lean` with `φ(x) = x ^ e` for a real `e`;
`convexOn_rpow_of_nonpos` is the convexity of the powers with exponents `e ≤ 0`.
-/

namespace SafeAgents

namespace Steerability

/-- the real power with an exponent at most 0 is convex on the positive numbers.

* `e`: the exponent
* `he`: the hypothesis `e ≤ 0`

The result is the convexity of `x ↦ x ^ e` on `(0, ∞)`. -/
theorem convexOn_rpow_of_nonpos {e : ℝ} (he : e ≤ 0) :
    ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ e := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab => ?_⟩
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  have h1 := Real.geom_mean_le_arith_mean2_weighted ha hb hx'.le hy'.le hab
  have h2 := Real.geom_mean_le_arith_mean2_weighted ha hb (Real.rpow_nonneg hx'.le e)
    (Real.rpow_nonneg hy'.le e) hab
  have h0 : 0 < x ^ a * y ^ b :=
    mul_pos (Real.rpow_pos_of_pos hx' _) (Real.rpow_pos_of_pos hy' _)
  calc (a * x + b * y) ^ e ≤ (x ^ a * y ^ b) ^ e :=
        Real.rpow_le_rpow_of_nonpos h0 h1 he
    _ = (x ^ e) ^ a * (y ^ e) ^ b := by
        rw [Real.mul_rpow (Real.rpow_nonneg hx'.le _) (Real.rpow_nonneg hy'.le _),
          ← Real.rpow_mul hx'.le, ← Real.rpow_mul hy'.le, ← Real.rpow_mul hx'.le,
          ← Real.rpow_mul hy'.le, mul_comm a e, mul_comm b e]
    _ ≤ a * x ^ e + b * y ^ e := h2

/-- **Jensen's inequality** for a finitely supported probability law and a concave function.

* `K`: the scalars
* `α`: the points
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `I`: the set on which `φ` is concave
* `φ`: the concave function
* `hφ`: the concavity of `φ` on `I`
* `d`: the law
* `hd`: the hypothesis that `d` is a probability law
* `f`: the integrand
* `hf`: the hypothesis that `f` has its values in `I` at the charged points

The result is `E_d φ(f) ≤ φ(E_d f)`. -/
theorem jensen_expect_concave {K α : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {I : Set K} {φ : K → K} (hφ : ConcaveOn K I φ) (d : FinDist K α) (hd : d.IsProb)
    (f : α → K) (hf : ∀ a, d.Charges a → f a ∈ I) :
    (d.expect fun a => φ (f a)) ≤ φ (d.expect f) := by
  obtain ⟨n, t, w, p, hc, h0, hE⟩ := expect_eq_sum_charged d
  rw [hE, hE]
  refine hφ.le_map_sum (h0 hd.1) ?_ fun i hi => hf _ (hc i hi)
  have h1 := hd.2
  rw [FinDist.mass_eq_expect, hE] at h1
  simpa using h1

/-- auxiliary: a sum of `f a − 1` over a list.

* `l`: a list
* `α`: the points
* `f`: the summand

The leading ∀ binds the list `l`.  The result is `Σ (f a − 1) = Σ f a − |l|`. -/
theorem sum_map_sub_one {α : Type} (f : α → ℝ) : ∀ l : List α,
    (l.map fun a => f a - 1).sum = (l.map f).sum - l.length
  | [] => by simp
  | a :: l => by
      simp only [List.map_cons, List.sum_cons, sum_map_sub_one f l, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      ring

namespace LayeredModel

variable {C St Ah Ar : Type} [DecidableEq C]

/-- the kernel of (13) with a general function of `q` lowers `T`.

* `K`: the scalars, the type of the weights and probabilities
* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[DecidableEq C]`: cells are compared
* `[Field K]`, `[LinearOrder K]`: the scalars form a field with a linear order
* `M`: the model
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `φ`: the function of `q`

The result is `RankDecreasingL M.T (M.powKernel greedy φ)`. -/
theorem powKernel_rankDecreasing {K : Type} [Field K] [LinearOrder K]
    (M : LayeredModel K St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (φ : K → K) : RankDecreasingL M.T (M.powKernel greedy φ) := by
  intro s s' h
  unfold powKernel at h
  split_ifs at h with hT
  · obtain ⟨w, hw, -⟩ := h
    simp [FinDist.zero] at hw
  · obtain ⟨c, -, hc⟩ := FinDist.Charges.of_bind h
    have := sigTilde_T M hM greedy hgr (Nat.pos_of_ne_zero hT) hc
    omega

/-- the defining equation of `R_e` (13) for a real exponent.

* `C`: the cells of the robot's actions
* `St`: the states of the model
* `Ah`, `Ar`: the overseer's and the robot's actions
* `[DecidableEq C]`: cells are compared
* `M`: the model over ℝ
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `e`: the real exponent
* `s`: the state

The result is `R_e(s) = 1 + E_{K_e(s)} R_e`, with the kernel written as `powKernel`. -/
theorem prevRecRpow_eq (M : LayeredModel ℝ St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (e : ℝ) (s : St) : M.prevRecRpow greedy e s
      = 1 + (M.powKernel greedy (fun x => x ^ e) s).expect (M.prevRecRpow greedy e) := by
  have hk : M.prevKernelRpow greedy e = M.powKernel greedy fun x => x ^ e := rfl
  rw [prevRecRpow, hk, linSolve_eq (powKernel_rankDecreasing M hM greedy hgr _).toKern]
  simp only [FinKernel.toKern, FinDist.expect_toFinsupp]

/-- **Prop. 3(c) over ℝ.**  N̂_e ≤ R_e for e ≥ 1 and e < 0; R_e ≤ N̂_e for 0 < e ≤ 1.

* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq C]`: cells are compared
* `M`: the model over ℝ
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `e`: the real exponent
* `s`: the state

The result is the two displayed implications. -/
theorem prop3c_real (M : LayeredModel ℝ St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c) (e : ℝ)
    (s : St) :
    ((1 ≤ e ∨ e < 0) → M.goalSumRpow (M.capGreedy greedy) e s ≤ M.prevRecRpow greedy e s) ∧
      ((0 < e ∧ e ≤ 1) → M.prevRecRpow greedy e s ≤ M.goalSumRpow (M.capGreedy greedy) e s) := by
  have hcap : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, ∀ g : List C, (∀ d ∈ g, d ∈ M.cells) →
      g.length + 1 ≤ M.T s → (M.sigTilde greedy s c).IsProb ∧
        (∀ s', (M.sigTilde greedy s c).Charges s' → 0 < M.capGreedy greedy g s') ∧
        M.capGreedy greedy (c :: g) s ^ e = M.prevCap s c ^ e
          * (M.sigTilde greedy s c).expect (M.capGreedy greedy g) ^ e := by
    intro s hs c hc g hg hl
    have hp := sigTilde_isProb M hM greedy hgr hs (hq s hs c hc)
    have h0 : ∀ s', (M.sigTilde greedy s c).Charges s' → 0 < M.capGreedy greedy g s' := by
      intro s' hs'
      have hT := sigTilde_T M hM greedy hgr hs hs'
      exact (capGreedy_bounds M hM greedy hgr hq g hg s' (by omega)).1
    refine ⟨hp, h0, ?_⟩
    rw [capGreedy, Real.mul_rpow (hq s hs c hc).le (expect_pos_of_isProb _ hp _ h0).le]
  have hφ : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 ≤ M.prevCap s c ^ e := fun s hs c hc =>
    Real.rpow_nonneg (hq s hs c hc).le e
  constructor
  · intro he
    have hconv : ConvexOn ℝ (Set.Ioi 0) fun x : ℝ => x ^ e := by
      rcases he with he | he
      · exact (convexOn_rpow he).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
      · exact convexOn_rpow_of_nonpos he.le
    refine le_of_subsolution M hM greedy hgr hq (fun x => x ^ e) hφ _ _
      (capGreedy_sum_le M hM greedy hgr (fun x => x ^ e) (Real.one_rpow e)
        fun s hs c hc g hg hl => ?_)
      (fun s => (prevRecRpow_eq M hM greedy hgr e s).ge) s
    obtain ⟨hp, h0, heq⟩ := hcap s hs c hc g hg hl
    show M.capGreedy greedy (c :: g) s ^ e ≤ _
    rw [heq]
    exact mul_le_mul_of_nonneg_left (jensen_expect hconv _ hp _ h0) (hφ s hs c hc)
  · rintro ⟨he0, he1⟩
    refine le_of_subsolution M hM greedy hgr hq (fun x => x ^ e) hφ _ _
      (fun s => (prevRecRpow_eq M hM greedy hgr e s).le)
      (le_capGreedy_sum M hM greedy hgr (fun x => x ^ e) (Real.one_rpow e)
        fun s hs c hc g hg hl => ?_) s
    obtain ⟨hp, h0, heq⟩ := hcap s hs c hc g hg hl
    show _ ≤ M.capGreedy greedy (c :: g) s ^ e
    rw [heq]
    exact mul_le_mul_of_nonneg_left (jensen_expect_concave (Real.concaveOn_rpow he0.le he1) _ hp _
      fun s' hs' => (h0 s' hs').le) (hφ s hs c hc)

/-- **Prop. 3(d) over ℝ** for every ζ′ ∈ (0, ∞):
−ζ′ log₂(1 + R_{−1/ζ′}(s) − |G(s)|) ≤ Ŝ_r(s) ≤ S_r(s) (14).

* `C`: the cells into which the actions are partitioned
* `St`: the states of the model
* `Ah`: the overseer's actions
* `Ar`: the robot's actions
* `[DecidableEq C]`: cells are compared
* `M`: the model over ℝ
* `hM`: the laws of the model
* `greedy`: the greedy actions
* `hgr`: the hypothesis that `greedy` is greedy
* `hq`: the hypothesis `q(s, c) > 0` for listed cells wherever a step is left
* `ζ'`: the parameter ζ′
* `hζ`: the hypothesis `0 < ζ'`
* `s`: the state

The result is the two displayed inequalities (14). -/
theorem prop3d_real (M : LayeredModel ℝ St Ah Ar C) (hM : M.WF) (greedy : St → C → Ah)
    (hgr : M.IsGreedy greedy) (hq : ∀ s, 0 < M.T s → ∀ c ∈ M.cells, 0 < M.prevCap s c)
    (ζ' : ℝ) (hζ : 0 < ζ') (s : St) :
    -ζ' * Real.logb 2 (1 + M.prevRecRpow greedy (-1 / ζ') s
        - (goalsUpTo M.cells (M.T s)).length)
      ≤ steer ζ' ((goalsUpTo M.cells (M.T s)).map fun g => M.capGreedy greedy g s) ∧
    steer ζ' ((goalsUpTo M.cells (M.T s)).map fun g => M.capGreedy greedy g s)
      ≤ steer ζ' ((goalsUpTo M.cells (M.T s)).map fun g => M.capNote g s) := by
  have he : -1 / ζ' < 0 := div_neg_of_neg_of_pos (by norm_num) hζ
  have hb : ∀ g ∈ goalsUpTo M.cells (M.T s), 0 < M.capGreedy greedy g s ∧
      M.capGreedy greedy g s ≤ 1 ∧ M.capGreedy greedy g s ≤ M.capNote g s ∧
      M.capNote g s ≤ 1 := by
    intro g hg
    obtain ⟨hl, hc⟩ := (mem_goalsUpTo _ _ _).1 hg
    have h1 := capGreedy_bounds M hM greedy hgr hq g hc s hl
    exact ⟨h1.1, h1.2, prop3a M hM greedy hgr hq g hc s hl, (capNote_bounds M hM g s hl).2⟩
  have hge : ∀ x : ℝ, 0 < x → x ≤ 1 → 0 ≤ x ^ (-1 / ζ') - 1 := fun x h0 h1 =>
    sub_nonneg.2 (Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1 he.le)
  constructor
  · refine mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two ?_ ?_) (by linarith)
    · refine add_pos_of_pos_of_nonneg one_pos (List.sum_nonneg fun y hy => ?_)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact hge _ (hb g hg).1 (hb g hg).2.1
    · have h := (prop3c_real M hM greedy hgr hq (-1 / ζ') s).1 (Or.inr he)
      rw [goalSumRpow] at h
      rw [List.map_map, Function.comp_def, sum_map_sub_one fun g =>
        M.capGreedy greedy g s ^ (-1 / ζ')]
      linarith
  · refine mul_le_mul_of_nonpos_left (Real.logb_le_logb_of_le one_lt_two ?_ ?_) (by linarith)
    · refine add_pos_of_pos_of_nonneg one_pos (List.sum_nonneg fun y hy => ?_)
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
      exact hge _ ((hb g hg).1.trans_le (hb g hg).2.2.1) (hb g hg).2.2.2
    · rw [List.map_map, List.map_map]
      refine add_le_add le_rfl (List.sum_le_sum fun g hg => ?_)
      exact sub_le_sub_right (Real.rpow_le_rpow_of_nonpos (hb g hg).1 (hb g hg).2.2.1
        he.le) 1

end LayeredModel

end Steerability

end SafeAgents
