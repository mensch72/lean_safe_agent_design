import Trial.Power.Axioms.TwoRatesStockOwnRegularity

/-!
# Joint continuity of the stock own-reference map

The physical parameter domain has positive `γh`, `ζ` and `η`, nonnegative `γr`,
arbitrary `β`, and hold probability in `[0,1]`.  On this domain all powers have
positive bases and all logarithms have positive arguments, so the scalar map is
jointly continuous in all six arguments.  No fixed-point uniqueness is needed.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.JointContinuity

open Set Filter
open scoped Topology

/-- The six real coordinates of the stock own-reference map. -/
abbrev StockOwnJointTuple := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

/-- The scalar map on a tuple `(γh, ζ, γr, η, β, x)`. -/
noncomputable def stockOwnJointNext (p : StockOwnJointTuple) : ℝ :=
  stockOwnNext p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2

/-- The physical domain on which all the scalar operations are continuous. -/
def stockOwnJointDomain : Set StockOwnJointTuple :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 < p.2.2.2.1 ∧
    p.2.2.2.2.2 ∈ Set.Icc 0 1}

/-- A point of the physical joint domain, with its subspace topology. -/
abbrev StockOwnJointPoint := stockOwnJointDomain

/-- Joint continuity at every point of the physical domain.  The proof is in the
ambient real tuple space, so it also applies before restricting to a subtype. -/
theorem continuousAt_stockOwnJointNext {p : StockOwnJointTuple}
    (hp : p ∈ stockOwnJointDomain) : ContinuousAt stockOwnJointNext p := by
  change 0 < p.1 ∧ 0 < p.2.1 ∧ 0 ≤ p.2.2.1 ∧ 0 < p.2.2.2.1 ∧
    p.2.2.2.2.2 ∈ Set.Icc 0 1 at hp
  rcases hp with ⟨hγh, hζ, hγr, hη, hx⟩
  have hγh' : ContinuousAt (fun q : StockOwnJointTuple => q.1) p := by fun_prop
  have hζ' : ContinuousAt (fun q : StockOwnJointTuple => q.2.1) p := by fun_prop
  have hγr' : ContinuousAt (fun q : StockOwnJointTuple => q.2.2.1) p := by fun_prop
  have hη' : ContinuousAt (fun q : StockOwnJointTuple => q.2.2.2.1) p := by fun_prop
  have hβ' : ContinuousAt (fun q : StockOwnJointTuple => q.2.2.2.2.1) p := by fun_prop
  have hx' : ContinuousAt (fun q : StockOwnJointTuple => q.2.2.2.2.2) p := by fun_prop
  have hpow : ContinuousAt (fun q : StockOwnJointTuple => q.1 ^ q.2.1) p :=
    hγh'.rpow hζ' (Or.inl hγh.ne')
  have hstart : ContinuousAt
      (fun q : StockOwnJointTuple => stockStartCount q.1 q.2.1) p := by
    unfold stockStartCount
    exact continuousAt_const.add hpow
  have hexponent : ContinuousAt
      (fun q : StockOwnJointTuple => -(q.2.2.2.1 / q.2.1)) p :=
    (hη'.div hζ' hζ.ne').neg
  have hS : ContinuousAt (fun q : StockOwnJointTuple =>
      (stockStartCount q.1 q.2.1) ^ (-(q.2.2.2.1 / q.2.1))) p :=
    hstart.rpow hexponent
      (Or.inl (stockStartCount_pos (γh := p.1) (ζ := p.2.1) hγh.le).ne')
  have htwo : ContinuousAt
      (fun q : StockOwnJointTuple => (2 : ℝ) ^ (-(q.2.2.2.1 / q.2.1))) p :=
    continuousAt_const.rpow hexponent (Or.inl (by norm_num))
  have hTail : ContinuousAt
      (fun q : StockOwnJointTuple =>
        stockHoldTailLoss q.1 q.2.1 q.2.2.1 q.2.2.2.1) p := by
    unfold stockHoldTailLoss
    exact hS.add (hγr'.mul htwo)
  have hH : ContinuousAt
      (fun q : StockOwnJointTuple => stockHoldLoss q.1 q.2.1 q.2.2.1 q.2.2.2.1) p := by
    unfold stockHoldLoss
    exact hS.add (hγr'.mul hTail)
  have hU : ContinuousAt
      (fun q : StockOwnJointTuple => stockUseLoss q.1 q.2.1 q.2.2.1 q.2.2.2.1) p := by
    unfold stockUseLoss stockUseTailLoss
    exact hS.add (hγr'.mul (continuousAt_const.add hγr'))
  have hL : ContinuousAt (fun q : StockOwnJointTuple =>
      stockOwnLoss q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2) p := by
    unfold stockOwnLoss
    exact (hx'.mul hH).add ((continuousAt_const.sub hx').mul hU)
  have hloss : stockOwnLoss p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.2 ≠ 0 :=
    (stockOwnLoss_pos_of_mem_Icc hγh.le hγr hx).ne'
  have hr : ContinuousAt (fun q : StockOwnJointTuple =>
      stockOwnRef q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2) p := by
    unfold stockOwnRef
    exact (hL.logb (b := 2) hloss).neg
  have hhold : stockHoldTailLoss p.1 p.2.1 p.2.2.1 p.2.2.2.1 ≠ 0 :=
    (stockHoldTailLoss_pos hγh.le hγr).ne'
  have hha : ContinuousAt (fun q : StockOwnJointTuple =>
      stockHoldAfter q.1 q.2.1 q.2.2.1 q.2.2.2.1) p := by
    unfold stockHoldAfter
    exact (hTail.logb (b := 2) hhold).neg
  have huse : stockUseTailLoss p.2.2.1 ≠ 0 :=
    (stockUseTailLoss_pos hγr).ne'
  have htu : ContinuousAt
      (fun q : StockOwnJointTuple => stockUseTailLoss q.2.2.1) p := by
    unfold stockUseTailLoss
    exact continuousAt_const.add hγr'
  have hua : ContinuousAt
      (fun q : StockOwnJointTuple => stockUseAfter q.2.2.1) p := by
    unfold stockUseAfter
    exact (htu.logb (b := 2) huse).neg
  have hs (ℓ : StockOwnJointTuple → ℝ) (hℓ : ContinuousAt ℓ p) :
      ContinuousAt (fun q : StockOwnJointTuple => stockPowerScore q.2.2.2.2.1
        (stockOwnRef q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2) (ℓ q)) p := by
    have hsub : ContinuousAt (fun q : StockOwnJointTuple =>
        stockOwnRef q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2 - ℓ q) p :=
      hr.sub hℓ
    have hmax : ContinuousAt (fun q : StockOwnJointTuple => max 0
        (stockOwnRef q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2 - ℓ q)) p :=
      continuousAt_const.max hsub
    unfold stockPowerScore
    exact hβ'.neg.mul hmax
  have hsh := (hs (fun q : StockOwnJointTuple =>
    stockHoldAfter q.1 q.2.1 q.2.2.1 q.2.2.2.1) hha).rexp
  have hsu := (hs (fun q : StockOwnJointTuple => stockUseAfter q.2.2.1) hua).rexp
  unfold stockOwnJointNext stockOwnNext
  exact hsh.div (hsh.add hsu) (by positivity)

/-- The explicit six-coordinate version, convenient for composition with
parameter-projection maps. -/
theorem continuousAt_stockOwnNext_joint {γh ζ γr η β x : ℝ}
    (hγh : 0 < γh) (hζ : 0 < ζ) (hγr : 0 ≤ γr) (hη : 0 < η)
    (hx : x ∈ Set.Icc 0 1) :
    ContinuousAt (fun p : StockOwnJointTuple =>
      stockOwnNext p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (γh, ζ, γr, η, β, x) := by
  change ContinuousAt stockOwnJointNext (γh, ζ, γr, η, β, x)
  exact continuousAt_stockOwnJointNext ⟨hγh, hζ, hγr, hη, hx⟩

/-- Joint continuity on the whole physical domain. -/
theorem continuousOn_stockOwnJointNext :
    ContinuousOn stockOwnJointNext stockOwnJointDomain := by
  intro p hp
  exact (continuousAt_stockOwnJointNext hp).continuousWithinAt

/-- Restriction to any subset, in particular to a compact parameter rectangle. -/
theorem continuousOn_stockOwnJointNext_of_subset {s : Set StockOwnJointTuple}
    (hs : s ⊆ stockOwnJointDomain) : ContinuousOn stockOwnJointNext s :=
  continuousOn_stockOwnJointNext.mono hs

/-- The packaged scalar map is continuous on the physical subtype. -/
theorem continuous_stockOwnJointNext_subtype :
    Continuous (fun p : StockOwnJointPoint => stockOwnJointNext p.1) := by
  exact continuousOn_stockOwnJointNext.domRestrict

/-- The original `stockOwnNext`, with all six arguments varying jointly on the
physical subtype. -/
theorem continuous_stockOwnNext_joint :
    Continuous (fun p : StockOwnJointPoint =>
      stockOwnNext p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1
        p.1.2.2.2.2.1 p.1.2.2.2.2.2) := by
  exact continuous_stockOwnJointNext_subtype

/-- Compose the joint scalar map with a continuous tuple-valued map whose range
lies in the physical domain. -/
theorem continuousAt_stockOwnJointNext_comp {α : Type*} [TopologicalSpace α]
    {f : α → StockOwnJointTuple} {a : α} (hf : ContinuousAt f a)
    (ha : f a ∈ stockOwnJointDomain) :
    ContinuousAt (fun b => stockOwnJointNext (f b)) a := by
  simpa only [Function.comp_def] using
    (continuousAt_stockOwnJointNext ha).comp hf

/-- Global version of `continuousAt_stockOwnJointNext_comp`. -/
theorem continuous_stockOwnJointNext_comp {α : Type*} [TopologicalSpace α]
    {f : α → StockOwnJointTuple} (hf : Continuous f)
    (hfmem : ∀ a, f a ∈ stockOwnJointDomain) :
    Continuous (fun a => stockOwnJointNext (f a)) := by
  rw [continuous_iff_continuousAt]
  intro a
  exact continuousAt_stockOwnJointNext_comp hf.continuousAt (hfmem a)

end SafeAgents.StockChain.OwnFixedPoint.JointContinuity
