import Trial.Power.OwnReference.ParOwnBranch

/-!
# Further explicit OWN-reference branches for the constrained family

`ParOwnBranch` treats two two-action choice points: `highPoint`, where every own
reference is in the high-weight region and the equal continuations cancel every
shortfall, and `lowPoint`, where it is in the low-weight region and every
shortfall vanishes.  This file adds three explicit choice points beyond those
two, all with active shortfall penalties:

* `penaltyHighPoint`: the own reference lies in the high-weight region, but the
  continuations differ (`2` and `0`) and the penalty and shortfall terms cancel
  to the constant `1`.  The own reference is `1 + sigmoid (β_A + 1) / 2` for
  every pair of real strengths.
* `penaltyLowPoint`: the own reference lies in the low-weight region, but the
  continuations differ (`-1` and `-2`) and the penalty and shortfall terms
  cancel to the constant `1`.  The own reference is
  `-1 + sigmoid (β_P + 1) / 2` for every pair of real strengths.
* `midPoint`: the own reference lies strictly inside the weight band `(0,1)`,
  where the assistance weight is `r` itself and the penalty is active.  Along
  the explicit strength curve `β_A = 2 t - 1`, `β_P = t` the own reference is
  `sigmoid (2 t) / 2`, strictly between `0` and `1/2`; in particular it never
  reaches a boundary of the weight band.

We also record the general affine-present reduction on a two-action menu.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open Set Filter Topology
open SafeAgents.Constrained

variable {A : Type}

/-! ### General affine-present reduction on a two-action menu -/

/-- On a two-action menu with an affine present function `p ↦ α + δ * p a`, the
own-reference equation reduces to the scalar logistic equation
`r = α + δ * sigmoid (net a - net b)`. -/
theorem own_iff_pair_affine {P : Par} (hbeta : 0 < P.beta) {c : ChoicePoint A}
    {a b : A} (hab : a ≠ b) (hm : c.menu = [a, b]) (α δ : ℝ)
    (hpres : ∀ p ∈ lawsOn c.menu, c.present p = α + δ * p a) (r : ℝ) :
    own P c r ↔ r = α + δ * Real.sigmoid (P.net c r a - P.net c r b) := by
  have hn : c.menu.Nodup := by
    rw [hm]; simp [hab]
  have hl : c.menu ≠ [] := by
    rw [hm]; simp
  have hmem := law_mem (P := P) (c := c) hbeta hl hn r
  rw [own, hpres (P.law c r) hmem, law_two hbeta hab hm r]
  exact eq_comm

/-! ### A high-weight point with an active penalty -/

/-- Different continuations (`2` and `0`), assistance only for `true`, and
affine present level above one. -/
noncomputable def penaltyHighPoint : ChoicePoint Bool where
  menu := [true, false]
  after := fun a => if a then 2 else 0
  assist := fun a => if a then 1 else 0
  present := fun p => 1 + p true / 2
  level := 0

/-- The penalised high-reference choice point is valid. -/
theorem penaltyHighPoint_ok : penaltyHighPoint.Ok where
  ne_nil := by simp [penaltyHighPoint]
  nodup := by simp [penaltyHighPoint]
  cont := (continuous_const.add ((continuous_apply true).div_const 2)).continuousOn

/-- The explicit closed-form own reference of the penalised high point. -/
noncomputable def penaltyHighRef (betaA : ℝ) : ℝ :=
  1 + Real.sigmoid (betaA + 1) / 2

/-- In the region containing the own reference, the net-score difference of
`penaltyHighPoint` is the constant `β_A + 1`. -/
theorem penaltyHigh_net_sub {betaA betaP r : ℝ}
    (h0 : 1 ≤ r) (h1 : r ≤ 3 / 2) :
    ((strengthPar.withStrengths betaA betaP).net penaltyHighPoint r true -
      (strengthPar.withStrengths betaA betaP).net penaltyHighPoint r false) =
      betaA + 1 := by
  rw [Par.net_eq, Par.net_eq]
  have hw : (strengthPar.withStrengths betaA betaP).weight r = 1 := by
    rw [Par.weight]
    change min 1 (max 0 ((r - 0) / 1)) = 1
    rw [sub_zero, div_one, max_eq_right (by linarith : (0 : ℝ) ≤ r),
      min_eq_left (by linarith : (1 : ℝ) ≤ r)]
  have hpen : (strengthPar.withStrengths betaA betaP).penalty r = 1 / r := by
    rw [Par.penalty]
    change 1 * 1 / max (r - 0) 1 = 1 / r
    rw [sub_zero, max_eq_left h0]
    ring
  have hpos : 0 < r := by linarith
  rw [hw, hpen]
  simp [penaltyHighPoint, Par.withStrengths, strengthPar]
  rw [max_eq_left (by linarith : r - 2 ≤ 0), max_eq_right (by linarith : (0 : ℝ) ≤ r)]
  field_simp [hpos.ne']
  ring

/-- At every reference in the high region of `penaltyHighPoint`, the probability
of `true` is `sigmoid (β_A + 1)`, independently of `β_P`. -/
theorem penaltyHigh_law_true {betaA betaP r : ℝ}
    (h0 : 1 ≤ r) (h1 : r ≤ 3 / 2) :
    (strengthPar.withStrengths betaA betaP).law penaltyHighPoint r true =
      Real.sigmoid (betaA + 1) := by
  rw [law_two (a := true) (b := false) (strengthPar_beta_pos betaA betaP) (by decide) rfl r,
    penaltyHigh_net_sub h0 h1]

/-- **Explicit penalised high-reference OWN equation.**  For all real strengths,
the own-reference relation holds exactly at `1 + sigmoid (β_A + 1) / 2`. -/
theorem penaltyHigh_own_iff (betaA betaP r : ℝ) :
    own (strengthPar.withStrengths betaA betaP) penaltyHighPoint r ↔
      r = penaltyHighRef betaA := by
  constructor
  · intro h
    have hmem := law_mem (P := strengthPar.withStrengths betaA betaP)
      (c := penaltyHighPoint) (strengthPar_beta_pos betaA betaP)
      (by simp [penaltyHighPoint]) (by simp [penaltyHighPoint]) r
    have hp0 : 0 ≤ (strengthPar.withStrengths betaA betaP).law penaltyHighPoint r true :=
      hmem.1 true
    have hp1 := lawsOn_le_one hmem true
    change 1 + (strengthPar.withStrengths betaA betaP).law penaltyHighPoint r true / 2 = r at h
    have hr0 : 1 ≤ r := by linarith
    have hr1 : r ≤ 3 / 2 := by linarith
    rw [penaltyHigh_law_true (betaA := betaA) (betaP := betaP) hr0 hr1] at h
    dsimp [penaltyHighRef]
    linarith
  · intro hr
    have hs0 : 0 < Real.sigmoid (betaA + 1) := Real.sigmoid_pos _
    have hs1 : Real.sigmoid (betaA + 1) ≤ 1 := Real.sigmoid_le_one _
    have hr0 : 1 ≤ r := by rw [hr]; dsimp [penaltyHighRef]; linarith
    have hr1 : r ≤ 3 / 2 := by rw [hr]; dsimp [penaltyHighRef]; linarith
    change 1 + (strengthPar.withStrengths betaA betaP).law penaltyHighPoint r true / 2 = r
    rw [penaltyHigh_law_true (betaA := betaA) (betaP := betaP) hr0 hr1, hr]
    rfl

/-- The penalised high example has exactly one own solution for each pair of
real strengths. -/
theorem penaltyHigh_existsUnique (betaA betaP : ℝ) :
    ∃! r, own (strengthPar.withStrengths betaA betaP) penaltyHighPoint r := by
  refine ⟨penaltyHighRef betaA, (penaltyHigh_own_iff betaA betaP _).2 rfl, ?_⟩
  intro r hr
  exact (penaltyHigh_own_iff betaA betaP r).1 hr

/-- Uniqueness makes the closed-form solution the least own solution. -/
theorem penaltyHigh_ownLeast_iff (betaA betaP r : ℝ) :
    ownLeast (strengthPar.withStrengths betaA betaP) penaltyHighPoint r ↔
      r = penaltyHighRef betaA := by
  constructor
  · intro h; exact (penaltyHigh_own_iff betaA betaP r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (penaltyHigh_own_iff betaA betaP _).2 rfl
    · intro y hy
      rw [(penaltyHigh_own_iff betaA betaP y).1 hy]

/-- Uniqueness makes the closed-form solution the greatest own solution. -/
theorem penaltyHigh_ownGreatest_iff (betaA betaP r : ℝ) :
    ownGreatest (strengthPar.withStrengths betaA betaP) penaltyHighPoint r ↔
      r = penaltyHighRef betaA := by
  constructor
  · intro h; exact (penaltyHigh_own_iff betaA betaP r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (penaltyHigh_own_iff betaA betaP _).2 rfl
    · intro y hy
      rw [(penaltyHigh_own_iff betaA betaP y).1 hy]

/-- The penalised high reference depends strictly on the assistance strength. -/
theorem penaltyHighRef_strictMono : StrictMono penaltyHighRef := by
  intro a b hab
  dsimp [penaltyHighRef]
  have h := Real.sigmoid_strictMono (by linarith : a + 1 < b + 1)
  linarith

/-- The closed-form penalised high reference is continuous. -/
theorem continuous_penaltyHighRef : Continuous penaltyHighRef := by
  exact continuous_const.add
    ((continuous_sigmoid.comp (continuous_id.add continuous_const)).div_const 2)

/-- The own-reference graph of `penaltyHighPoint` as the assistance strength
varies, with `β_P` fixed. -/
def penaltyHighGraph (betaP : ℝ) : Set (ℝ × ℝ) :=
  {p | own (strengthPar.withStrengths p.1 betaP) penaltyHighPoint p.2}

/-- The penalised high graph is the graph of the explicit continuous branch. -/
theorem penaltyHighGraph_eq (betaP : ℝ) :
    penaltyHighGraph betaP =
      (fun betaA : ℝ => (betaA, penaltyHighRef betaA)) '' univ := by
  ext p
  rcases p with ⟨betaA, r⟩
  constructor
  · intro h
    refine ⟨betaA, mem_univ _, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact ((penaltyHigh_own_iff betaA betaP r).1 h).symm
  · rintro ⟨t, -, h⟩
    have hts : t = betaA := congrArg Prod.fst h
    have htr : penaltyHighRef t = r := congrArg Prod.snd h
    subst t; subst r
    exact (penaltyHigh_own_iff betaA betaP _).2 rfl

/-- **Connected penalised high-strength homotopy.** -/
theorem isConnected_penaltyHighGraph (betaP : ℝ) :
    IsConnected (penaltyHighGraph betaP) := by
  rw [penaltyHighGraph_eq]
  exact isConnected_univ.image (fun betaA : ℝ => (betaA, penaltyHighRef betaA))
    (continuous_id.prodMk continuous_penaltyHighRef).continuousOn

/-- Every real assistance strength occurs on the penalised high branch. -/
theorem fst_penaltyHighGraph (betaP : ℝ) :
    Prod.fst '' penaltyHighGraph betaP = univ := by
  ext betaA
  constructor
  · intro _; exact mem_univ betaA
  · intro _
    exact ⟨(betaA, penaltyHighRef betaA),
      (penaltyHigh_own_iff betaA betaP _).2 rfl, rfl⟩

/-! ### A low-weight point with an active penalty -/

/-- Different continuations (`-1` and `-2`), assistance only for `true`, and
affine present level below zero. -/
noncomputable def penaltyLowPoint : ChoicePoint Bool where
  menu := [true, false]
  after := fun a => if a then (-1 : ℝ) else (-2 : ℝ)
  assist := fun a => if a then 1 else 0
  present := fun p => -1 + p true / 2
  level := 0

/-- The penalised low-reference choice point is valid. -/
theorem penaltyLowPoint_ok : penaltyLowPoint.Ok where
  ne_nil := by simp [penaltyLowPoint]
  nodup := by simp [penaltyLowPoint]
  cont := (continuous_const.add ((continuous_apply true).div_const 2)).continuousOn

/-- The explicit closed-form own reference of the penalised low point. -/
noncomputable def penaltyLowRef (betaP : ℝ) : ℝ :=
  -1 + Real.sigmoid (1 + betaP) / 2

/-- In the region containing the own reference, the net-score difference of
`penaltyLowPoint` is the constant `1 + β_P`. -/
theorem penaltyLow_net_sub {betaA betaP r : ℝ}
    (h0 : -1 ≤ r) (h1 : r ≤ -1 / 2) :
    ((strengthPar.withStrengths betaA betaP).net penaltyLowPoint r true -
      (strengthPar.withStrengths betaA betaP).net penaltyLowPoint r false) =
      1 + betaP := by
  rw [Par.net_eq, Par.net_eq]
  have hw : (strengthPar.withStrengths betaA betaP).weight r = 0 := by
    rw [Par.weight]
    change min 1 (max 0 ((r - 0) / 1)) = 0
    rw [sub_zero, div_one, max_eq_left (by linarith : r ≤ 0),
      min_eq_right zero_le_one]
  have hpen : (strengthPar.withStrengths betaA betaP).penalty r = 1 := by
    rw [Par.penalty]
    change 1 * 1 / max (r - 0) 1 = 1
    rw [sub_zero, max_eq_right (by linarith : r ≤ 1)]
    norm_num
  rw [hw, hpen]
  simp [penaltyLowPoint, Par.withStrengths, strengthPar]
  rw [max_eq_right (by linarith : (0 : ℝ) ≤ r + 1),
    max_eq_right (by linarith : (0 : ℝ) ≤ r + 2)]
  ring

/-- At every reference in the low region of `penaltyLowPoint`, the probability
of `true` is `sigmoid (1 + β_P)`, independently of `β_A`. -/
theorem penaltyLow_law_true {betaA betaP r : ℝ}
    (h0 : -1 ≤ r) (h1 : r ≤ -1 / 2) :
    (strengthPar.withStrengths betaA betaP).law penaltyLowPoint r true =
      Real.sigmoid (1 + betaP) := by
  rw [law_two (a := true) (b := false) (strengthPar_beta_pos betaA betaP) (by decide) rfl r,
    penaltyLow_net_sub h0 h1]

/-- **Explicit penalised low-reference OWN equation.**  For all real strengths,
the own-reference relation holds exactly at `-1 + sigmoid (1 + β_P) / 2`. -/
theorem penaltyLow_own_iff (betaA betaP r : ℝ) :
    own (strengthPar.withStrengths betaA betaP) penaltyLowPoint r ↔
      r = penaltyLowRef betaP := by
  constructor
  · intro h
    have hmem := law_mem (P := strengthPar.withStrengths betaA betaP)
      (c := penaltyLowPoint) (strengthPar_beta_pos betaA betaP)
      (by simp [penaltyLowPoint]) (by simp [penaltyLowPoint]) r
    have hp0 : 0 ≤ (strengthPar.withStrengths betaA betaP).law penaltyLowPoint r true :=
      hmem.1 true
    have hp1 := lawsOn_le_one hmem true
    change -1 + (strengthPar.withStrengths betaA betaP).law penaltyLowPoint r true / 2 = r at h
    have hr0 : -1 ≤ r := by linarith
    have hr1 : r ≤ -1 / 2 := by linarith
    rw [penaltyLow_law_true (betaA := betaA) (betaP := betaP) hr0 hr1] at h
    dsimp [penaltyLowRef]
    linarith
  · intro hr
    have hs0 : 0 < Real.sigmoid (1 + betaP) := Real.sigmoid_pos _
    have hs1 : Real.sigmoid (1 + betaP) ≤ 1 := Real.sigmoid_le_one _
    have hr0 : -1 ≤ r := by rw [hr]; dsimp [penaltyLowRef]; linarith
    have hr1 : r ≤ -1 / 2 := by rw [hr]; dsimp [penaltyLowRef]; linarith
    change -1 + (strengthPar.withStrengths betaA betaP).law penaltyLowPoint r true / 2 = r
    rw [penaltyLow_law_true (betaA := betaA) (betaP := betaP) hr0 hr1, hr]
    rfl

/-- The penalised low example has exactly one own solution for each pair of
real strengths. -/
theorem penaltyLow_existsUnique (betaA betaP : ℝ) :
    ∃! r, own (strengthPar.withStrengths betaA betaP) penaltyLowPoint r := by
  refine ⟨penaltyLowRef betaP, (penaltyLow_own_iff betaA betaP _).2 rfl, ?_⟩
  intro r hr
  exact (penaltyLow_own_iff betaA betaP r).1 hr

/-- Uniqueness makes the closed-form solution the least own solution. -/
theorem penaltyLow_ownLeast_iff (betaA betaP r : ℝ) :
    ownLeast (strengthPar.withStrengths betaA betaP) penaltyLowPoint r ↔
      r = penaltyLowRef betaP := by
  constructor
  · intro h; exact (penaltyLow_own_iff betaA betaP r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (penaltyLow_own_iff betaA betaP _).2 rfl
    · intro y hy
      rw [(penaltyLow_own_iff betaA betaP y).1 hy]

/-- Uniqueness makes the closed-form solution the greatest own solution. -/
theorem penaltyLow_ownGreatest_iff (betaA betaP r : ℝ) :
    ownGreatest (strengthPar.withStrengths betaA betaP) penaltyLowPoint r ↔
      r = penaltyLowRef betaP := by
  constructor
  · intro h; exact (penaltyLow_own_iff betaA betaP r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (penaltyLow_own_iff betaA betaP _).2 rfl
    · intro y hy
      rw [(penaltyLow_own_iff betaA betaP y).1 hy]

/-- The penalised low reference depends strictly on the power strength. -/
theorem penaltyLowRef_strictMono : StrictMono penaltyLowRef := by
  intro a b hab
  dsimp [penaltyLowRef]
  have h := Real.sigmoid_strictMono (by linarith : 1 + a < 1 + b)
  linarith

/-- The closed-form penalised low reference is continuous. -/
theorem continuous_penaltyLowRef : Continuous penaltyLowRef := by
  exact continuous_const.add
    ((continuous_sigmoid.comp (continuous_const.add continuous_id)).div_const 2)

/-- The own-reference graph of `penaltyLowPoint` as the power strength varies,
with `β_A` fixed. -/
def penaltyLowGraph (betaA : ℝ) : Set (ℝ × ℝ) :=
  {p | own (strengthPar.withStrengths betaA p.1) penaltyLowPoint p.2}

/-- The penalised low graph is the graph of the explicit continuous branch. -/
theorem penaltyLowGraph_eq (betaA : ℝ) :
    penaltyLowGraph betaA =
      (fun betaP : ℝ => (betaP, penaltyLowRef betaP)) '' univ := by
  ext p
  rcases p with ⟨betaP, r⟩
  constructor
  · intro h
    refine ⟨betaP, mem_univ _, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact ((penaltyLow_own_iff betaA betaP r).1 h).symm
  · rintro ⟨t, -, h⟩
    have hts : t = betaP := congrArg Prod.fst h
    have htr : penaltyLowRef t = r := congrArg Prod.snd h
    subst t; subst r
    exact (penaltyLow_own_iff betaA betaP _).2 rfl

/-- **Connected penalised low-strength homotopy.** -/
theorem isConnected_penaltyLowGraph (betaA : ℝ) :
    IsConnected (penaltyLowGraph betaA) := by
  rw [penaltyLowGraph_eq]
  exact isConnected_univ.image (fun betaP : ℝ => (betaP, penaltyLowRef betaP))
    (continuous_id.prodMk continuous_penaltyLowRef).continuousOn

/-- Every real power strength occurs on the penalised low branch. -/
theorem fst_penaltyLowGraph (betaA : ℝ) :
    Prod.fst '' penaltyLowGraph betaA = univ := by
  ext betaP
  constructor
  · intro _; exact mem_univ betaP
  · intro _
    exact ⟨(betaP, penaltyLowRef betaP),
      (penaltyLow_own_iff betaA betaP _).2 rfl, rfl⟩

/-! ### A middle-band point with active weight and penalty -/

/-- Different continuations (`2` and `0`), assistance only for `true`, and
present level `p true / 2` inside the weight band. -/
noncomputable def midPoint : ChoicePoint Bool where
  menu := [true, false]
  after := fun a => if a then 2 else 0
  assist := fun a => if a then 1 else 0
  present := fun p => p true / 2
  level := 0

/-- The middle-band choice point is valid. -/
theorem midPoint_ok : midPoint.Ok where
  ne_nil := by simp [midPoint]
  nodup := by simp [midPoint]
  cont := ((continuous_apply true).div_const 2).continuousOn

/-- The strength curve along which the middle-band own reference is explicit:
`β_A = 2 t - 1`, `β_P = t`. -/
def midFamily (t : ℝ) : Par :=
  strengthPar.withStrengths (2 * t - 1) t

/-- For `t > 1/2` the middle-band family satisfies all sign conditions. -/
theorem midFamily_ok {t : ℝ} (ht : 1 / 2 < t) : (midFamily t).Ok := by
  exact withStrengths_ok (by linarith : 0 < 2 * t - 1) (by linarith : 0 < t)

/-- The middle-band own reference along the explicit curve. -/
noncomputable def midRef (t : ℝ) : ℝ :=
  Real.sigmoid (2 * t) / 2

/-- On the middle band `[0, 1/2]` the weight of `midFamily t` at `r` is `r`
itself, the penalty is `1`, and the net-score difference is `2 t`. -/
theorem mid_net_sub (t r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    (midFamily t).net midPoint r true - (midFamily t).net midPoint r false = 2 * t := by
  rw [Par.net_eq, Par.net_eq]
  have hw : (midFamily t).weight r = r := by
    rw [Par.weight]
    change min 1 (max 0 ((r - 0) / 1)) = r
    rw [sub_zero, div_one, max_eq_right h0, min_eq_right (by linarith : r ≤ 1)]
  have hpen : (midFamily t).penalty r = 1 := by
    rw [Par.penalty]
    change 1 * 1 / max (r - 0) 1 = 1
    rw [sub_zero, max_eq_right (by linarith : r ≤ 1)]
    norm_num
  rw [hw, hpen]
  simp [midPoint, midFamily, Par.withStrengths, strengthPar]
  rw [max_eq_left (by linarith : r - 2 ≤ 0), max_eq_right h0]
  ring

/-- At every reference in the middle band `[0, 1/2]`, the probability of `true`
at `midPoint` is `sigmoid (2 t)`. -/
theorem mid_law_true (t r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    (midFamily t).law midPoint r true = Real.sigmoid (2 * t) := by
  have h := law_two (a := true) (b := false) (P := midFamily t) (c := midPoint)
    (strengthPar_beta_pos (2 * t - 1) t) (by decide) rfl r
  rw [h, mid_net_sub t r h0 h1]

/-- **Explicit middle-band OWN equation.**  Along the curve `β_A = 2 t - 1`,
`β_P = t` the own reference of `midPoint` is exactly `sigmoid (2 t) / 2`. -/
theorem mid_own_iff (t r : ℝ) :
    own (midFamily t) midPoint r ↔ r = midRef t := by
  constructor
  · intro h
    have hmem := law_mem (P := midFamily t) (c := midPoint)
      (strengthPar_beta_pos (2 * t - 1) t)
      (by simp [midPoint]) (by simp [midPoint]) r
    have hp0 : 0 ≤ (midFamily t).law midPoint r true := hmem.1 true
    have hp1 := lawsOn_le_one hmem true
    change (midFamily t).law midPoint r true / 2 = r at h
    have hr0 : 0 ≤ r := by linarith
    have hr1 : r ≤ 1 / 2 := by linarith
    rw [mid_law_true t r hr0 hr1] at h
    dsimp [midRef]
    linarith
  · intro hr
    have hs0 : 0 < Real.sigmoid (2 * t) := Real.sigmoid_pos _
    have hs1 : Real.sigmoid (2 * t) ≤ 1 := Real.sigmoid_le_one _
    have hr0 : 0 ≤ r := by rw [hr]; dsimp [midRef]; linarith
    have hr1 : r ≤ 1 / 2 := by rw [hr]; dsimp [midRef]; linarith
    change (midFamily t).law midPoint r true / 2 = r
    rw [mid_law_true t r hr0 hr1, hr]
    rfl

/-- The middle-band example has exactly one own solution along every parameter
value of the explicit curve. -/
theorem mid_existsUnique (t : ℝ) :
    ∃! r, own (midFamily t) midPoint r := by
  refine ⟨midRef t, (mid_own_iff t _).2 rfl, ?_⟩
  intro r hr
  exact (mid_own_iff t r).1 hr

/-- Uniqueness makes the closed-form solution the least own solution. -/
theorem mid_ownLeast_iff (t r : ℝ) :
    ownLeast (midFamily t) midPoint r ↔ r = midRef t := by
  constructor
  · intro h; exact (mid_own_iff t r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (mid_own_iff t _).2 rfl
    · intro y hy
      rw [(mid_own_iff t y).1 hy]

/-- Uniqueness makes the closed-form solution the greatest own solution. -/
theorem mid_ownGreatest_iff (t r : ℝ) :
    ownGreatest (midFamily t) midPoint r ↔ r = midRef t := by
  constructor
  · intro h; exact (mid_own_iff t r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (mid_own_iff t _).2 rfl
    · intro y hy
      rw [(mid_own_iff t y).1 hy]

/-- Every middle-band own reference lies strictly inside `(0, 1/2)`, hence in
the open weight band `(0, 1)` where the weight is not saturated. -/
theorem midRef_pos (t : ℝ) : 0 < midRef t := by
  dsimp [midRef]
  exact div_pos (Real.sigmoid_pos (2 * t)) (by norm_num : (0 : ℝ) < 2)

/-- Every middle-band own reference is strictly below `1/2`. -/
theorem midRef_lt_half (t : ℝ) : midRef t < 1 / 2 := by
  dsimp [midRef]
  have h := Real.sigmoid_lt_one (2 * t)
  linarith

/-- At the middle-band own reference the assistance weight equals the reference
itself (and is strictly between `0` and `1`). -/
theorem mid_weight_at_own (t : ℝ) :
    (midFamily t).weight (midRef t) = midRef t := by
  rw [Par.weight]
  change min 1 (max 0 ((midRef t - 0) / 1)) = midRef t
  rw [sub_zero, div_one, max_eq_right (midRef_pos t).le,
    min_eq_right (by linarith [midRef_lt_half t] : midRef t ≤ 1)]

/-- At the middle-band own reference the penalty equals `1`. -/
theorem mid_penalty_at_own (t : ℝ) :
    (midFamily t).penalty (midRef t) = 1 := by
  rw [Par.penalty]
  change 1 * 1 / max (midRef t - 0) 1 = 1
  rw [sub_zero, max_eq_right (by linarith [midRef_lt_half t] : midRef t ≤ 1)]
  norm_num

/-- The middle-band reference depends strictly on the curve parameter. -/
theorem midRef_strictMono : StrictMono midRef := by
  intro a b hab
  dsimp [midRef]
  have h := Real.sigmoid_strictMono (by linarith : 2 * a < 2 * b)
  linarith

/-- The middle-band reference is continuous. -/
theorem continuous_midRef : Continuous midRef := by
  exact (continuous_sigmoid.comp (continuous_const.mul continuous_id)).div_const 2

/-- At parameter `0` the explicit middle-band reference is `1/4`. -/
theorem midRef_zero : midRef 0 = 1 / 4 := by
  norm_num [midRef, Real.sigmoid_zero]

/-- The own-reference graph of the middle-band example along the curve. -/
def midGraph : Set (ℝ × ℝ) :=
  {p | own (midFamily p.1) midPoint p.2}

/-- The middle-band graph is precisely the graph of the explicit continuous
branch. -/
theorem midGraph_eq :
    midGraph = (fun t : ℝ => (t, midRef t)) '' univ := by
  ext p
  rcases p with ⟨t, r⟩
  constructor
  · intro h
    refine ⟨t, mem_univ _, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact ((mid_own_iff t r).1 h).symm
  · rintro ⟨u, -, h⟩
    have htu : u = t := congrArg Prod.fst h
    have hur : midRef u = r := congrArg Prod.snd h
    subst u; subst r
    exact (mid_own_iff t _).2 rfl

/-- **Connected middle-band strength homotopy.** -/
theorem isConnected_midGraph : IsConnected midGraph := by
  rw [midGraph_eq]
  exact isConnected_univ.image (fun t : ℝ => (t, midRef t))
    (continuous_id.prodMk continuous_midRef).continuousOn

/-- Every real curve parameter occurs on the middle-band branch. -/
theorem fst_midGraph : Prod.fst '' midGraph = univ := by
  ext t
  constructor
  · intro _; exact mem_univ t
  · intro _
    exact ⟨(t, midRef t), (mid_own_iff t _).2 rfl, rfl⟩

/-- The middle-band family on its valid half-line `t > 1/2`. -/
def midValidGraph : Set (ℝ × ℝ) :=
  {p | 1 / 2 < p.1 ∧ own (midFamily p.1) midPoint p.2}

/-- The valid middle-band graph is the curve over `(1/2, ∞)`. -/
theorem midValidGraph_eq :
    midValidGraph = (fun t : ℝ => (t, midRef t)) '' Ioi (1 / 2) := by
  ext p
  rcases p with ⟨t, r⟩
  constructor
  · rintro ⟨ht, hown⟩
    refine ⟨t, ht, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact ((mid_own_iff t r).1 hown).symm
  · rintro ⟨u, hu, h⟩
    have htu : u = t := congrArg Prod.fst h
    have hur : midRef u = r := congrArg Prod.snd h
    subst u; subst r
    exact ⟨hu, (mid_own_iff t _).2 rfl⟩

/-- The valid middle-band graph is connected. -/
theorem isConnected_midValidGraph : IsConnected midValidGraph := by
  rw [midValidGraph_eq]
  exact isConnected_Ioi.image (fun t : ℝ => (t, midRef t))
    (continuous_id.prodMk continuous_midRef).continuousOn

/-- Its parameter projection is exactly `(1/2, ∞)`. -/
theorem fst_midValidGraph : Prod.fst '' midValidGraph = Ioi (1 / 2) := by
  rw [midValidGraph_eq]
  simp [image_image]

/-- The middle-band reference tends to `1/2` as the curve parameter tends to
`+∞`. -/
theorem tendsto_midRef_atTop : Tendsto midRef atTop (nhds (1 / 2)) := by
  show Tendsto (fun t : ℝ => Real.sigmoid (2 * t) / 2) atTop (nhds (1 / 2))
  have h : Tendsto (fun t : ℝ => Real.sigmoid (2 * t)) atTop (nhds 1) :=
    Real.tendsto_sigmoid_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
  have h' := h.div_const 2
  simpa using h'

/-- The middle-band reference tends to `0` as the curve parameter tends to
`-∞`. -/
theorem tendsto_midRef_atBot : Tendsto midRef atBot (nhds 0) := by
  show Tendsto (fun t : ℝ => Real.sigmoid (2 * t) / 2) atBot (nhds 0)
  have h : Tendsto (fun t : ℝ => Real.sigmoid (2 * t)) atBot (nhds 0) :=
    Real.tendsto_sigmoid_atBot.comp
      (Filter.Tendsto.const_mul_atBot (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
  have h' := h.div_const 2
  simpa using h'

end SafeAgents.Constrained.ParOwnBranch
