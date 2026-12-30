import SafeAgents.Rules.ConstrainedDoor
import SafeAgents.Rules.ConstrainedNumbers
import Trial.Power.OwnReference.ParContinuity

/-!
# Explicit OWN-reference branches for the constrained family

Two affine two-action choice points make the own-reference equation explicit.  At `highPoint`
the present level is `1 + p true / 2`; every solution is in the high-weight region and the
continuation values agree, so the probability of `true` is `sigmoid β_A`.  At `lowPoint` the
present level is `-1 + p true / 2`; every solution is below `crit`, the shortfalls vanish, and
the probability of `true` is `sigmoid β_P`.  In both cases the OWN solution is unique and its
graph over the varying strength is connected.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open Set Topology
open SafeAgents.Constrained

/-- Fixed positive parameters around which the two strengths vary. -/
def strengthPar : Par where
  beta := 1
  betaA := 1
  betaL := 1
  betaP := 1
  crit := 0
  band := 1
  floor := 1
  scale := 1

/-- The base parameters are non-vacuous. -/
theorem strengthPar_ok : strengthPar.Ok := by
  constructor <;> norm_num [strengthPar]

/-- The varied parameters are valid whenever both strengths are positive. -/
theorem withStrengths_ok {betaA betaP : ℝ} (hA : 0 < betaA) (hP : 0 < betaP) :
    (strengthPar.withStrengths betaA betaP).Ok := by
  refine ⟨by norm_num [strengthPar, Par.withStrengths], hA,
    by norm_num [strengthPar, Par.withStrengths], hP,
    by norm_num [strengthPar, Par.withStrengths],
    by norm_num [strengthPar, Par.withStrengths],
    by norm_num [strengthPar, Par.withStrengths]⟩

/-- Equal continuations, assistance only for `true`, and affine present level above one. -/
noncomputable def highPoint : ChoicePoint Bool where
  menu := [true, false]
  after := fun _ => 0
  assist := fun a => if a then 1 else 0
  present := fun p => 1 + p true / 2
  level := 0

/-- The high-reference choice point is a valid choice point. -/
theorem highPoint_ok : highPoint.Ok where
  ne_nil := by simp [highPoint]
  nodup := by simp [highPoint]
  cont := (continuous_const.add ((continuous_apply true).div_const 2)).continuousOn

/-- The closed-form OWN reference in the high-weight example. -/
noncomputable def highRef (betaA : ℝ) : ℝ := 1 + Real.sigmoid betaA / 2

/-- The soft-max sharpness stays positive when the strengths vary. -/
theorem strengthPar_beta_pos (betaA betaP : ℝ) :
    0 < (strengthPar.withStrengths betaA betaP).beta := by
  norm_num [strengthPar, Par.withStrengths]

/-- Above one, the varied family has assistance weight one. -/
theorem high_weight (betaA betaP r : ℝ) (hr : 1 ≤ r) :
    (strengthPar.withStrengths betaA betaP).weight r = 1 := by
  rw [Par.weight]
  change min 1 (max 0 ((r - 0) / 1)) = 1
  rw [sub_zero, div_one, max_eq_right (by linarith : (0 : ℝ) ≤ r),
    min_eq_left (by linarith : (1 : ℝ) ≤ r)]

/-- In the high-weight region the difference of the two net scores is exactly `β_A`. -/
theorem high_net_sub (betaA betaP r : ℝ) (hr : 1 ≤ r) :
    (strengthPar.withStrengths betaA betaP).net highPoint r true -
      (strengthPar.withStrengths betaA betaP).net highPoint r false = betaA := by
  rw [Par.net_eq, Par.net_eq, high_weight betaA betaP r hr]
  simp [highPoint, strengthPar, Par.withStrengths]

/-- At every reference above one, the high example chooses `true` with probability
`sigmoid β_A`, independently of `β_P` and of the reference. -/
theorem high_law_true (betaA betaP r : ℝ) (hr : 1 ≤ r) :
    (strengthPar.withStrengths betaA betaP).law highPoint r true = Real.sigmoid betaA := by
  rw [law_two (a := true) (b := false) (strengthPar_beta_pos betaA betaP) (by decide) rfl r,
    high_net_sub betaA betaP r hr]

/-- **Explicit high-reference OWN equation.**  For all real strengths, including zero, the
own-reference relation holds exactly at `1 + sigmoid β_A / 2`. -/
theorem high_own_iff (betaA betaP r : ℝ) :
    own (strengthPar.withStrengths betaA betaP) highPoint r ↔ r = highRef betaA := by
  constructor
  · intro h
    have hmem := law_mem (P := strengthPar.withStrengths betaA betaP) (c := highPoint)
      (strengthPar_beta_pos betaA betaP) (by simp [highPoint]) (by simp [highPoint]) r
    have hp0 : 0 ≤ (strengthPar.withStrengths betaA betaP).law highPoint r true := hmem.1 true
    have hp1 := lawsOn_le_one hmem true
    change 1 + (strengthPar.withStrengths betaA betaP).law highPoint r true / 2 = r at h
    have hr : 1 ≤ r := by linarith
    rw [high_law_true betaA betaP r hr] at h
    dsimp [highRef]
    linarith
  · intro hr
    have hrge : 1 ≤ r := by
      rw [hr]
      dsimp [highRef]
      linarith [Real.sigmoid_nonneg betaA]
    change 1 + (strengthPar.withStrengths betaA betaP).law highPoint r true / 2 = r
    rw [high_law_true betaA betaP r hrge, hr]
    rfl

/-- The high example has exactly one OWN solution for each pair of real strengths. -/
theorem high_existsUnique (betaA betaP : ℝ) :
    ∃! r, own (strengthPar.withStrengths betaA betaP) highPoint r := by
  refine ⟨highRef betaA, (high_own_iff betaA betaP (highRef betaA)).2 rfl, ?_⟩
  intro r hr
  exact (high_own_iff betaA betaP r).1 hr

/-- Uniqueness makes the closed-form solution the least OWN solution. -/
theorem high_ownLeast_iff (betaA betaP r : ℝ) :
    ownLeast (strengthPar.withStrengths betaA betaP) highPoint r ↔ r = highRef betaA := by
  constructor
  · intro h
    exact (high_own_iff betaA betaP r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (high_own_iff betaA betaP (highRef betaA)).2 rfl
    · intro y hy
      rw [(high_own_iff betaA betaP y).1 hy]

/-- Uniqueness also makes the closed-form solution the greatest OWN solution. -/
theorem high_ownGreatest_iff (betaA betaP r : ℝ) :
    ownGreatest (strengthPar.withStrengths betaA betaP) highPoint r ↔ r = highRef betaA := by
  constructor
  · intro h
    exact (high_own_iff betaA betaP r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (high_own_iff betaA betaP (highRef betaA)).2 rfl
    · intro y hy
      rw [(high_own_iff betaA betaP y).1 hy]

/-- At zero assistance strength the high OWN reference is `5/4`. -/
theorem highRef_zero : highRef 0 = 5 / 4 := by
  norm_num [highRef, Real.sigmoid_zero]

/-- The high OWN reference depends strictly on the assistance strength. -/
theorem highRef_strictMono : StrictMono highRef := by
  intro a b hab
  dsimp [highRef]
  linarith [Real.sigmoid_strictMono hab]

/-- In particular, the high branch is not constant. -/
theorem highRef_nonconstant : highRef 0 ≠ highRef 1 :=
  ne_of_lt (highRef_strictMono (by norm_num))

/-- The closed-form high reference is continuous. -/
theorem continuous_highRef : Continuous highRef := by
  exact continuous_const.add (continuous_sigmoid.div_const 2)

/-- The OWN solution graph as the assistance strength varies, with `β_P` fixed. -/
def highGraph (betaP : ℝ) : Set (ℝ × ℝ) :=
  {p | own (strengthPar.withStrengths p.1 betaP) highPoint p.2}

/-- The high OWN graph is precisely the graph of the closed-form continuous branch. -/
theorem highGraph_eq (betaP : ℝ) :
    highGraph betaP = (fun betaA : ℝ => (betaA, highRef betaA)) '' univ := by
  ext p
  rcases p with ⟨betaA, r⟩
  constructor
  · intro h
    change own (strengthPar.withStrengths betaA betaP) highPoint r at h
    refine ⟨betaA, mem_univ _, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact ((high_own_iff betaA betaP r).1 h).symm
  · rintro ⟨t, -, h⟩
    have hts : t = betaA := congrArg Prod.fst h
    have htr : highRef t = r := congrArg Prod.snd h
    subst t
    subst r
    change own (strengthPar.withStrengths betaA betaP) highPoint (highRef betaA)
    exact (high_own_iff betaA betaP (highRef betaA)).2 rfl

/-- **Connected high-strength homotopy.**  The OWN solution graph is connected. -/
theorem isConnected_highGraph (betaP : ℝ) : IsConnected (highGraph betaP) := by
  rw [highGraph_eq]
  exact isConnected_univ.image (fun betaA : ℝ => (betaA, highRef betaA))
    (continuous_id.prodMk continuous_highRef).continuousOn

/-- Every real assistance strength occurs on the connected high OWN branch. -/
theorem fst_highGraph (betaP : ℝ) : Prod.fst '' highGraph betaP = univ := by
  ext betaA
  constructor
  · intro _
    exact mem_univ betaA
  · intro _
    refine ⟨(betaA, highRef betaA), ?_, rfl⟩
    exact (high_own_iff betaA betaP (highRef betaA)).2 rfl

/-- Different continuations and affine present level below zero. -/
noncomputable def lowPoint : ChoicePoint Bool where
  menu := [true, false]
  after := fun a => if a then 1 else 0
  assist := fun a => if a then 1 else 0
  present := fun p => -1 + p true / 2
  level := 0

/-- The low-reference choice point is a valid choice point. -/
theorem lowPoint_ok : lowPoint.Ok where
  ne_nil := by simp [lowPoint]
  nodup := by simp [lowPoint]
  cont := (continuous_const.add ((continuous_apply true).div_const 2)).continuousOn

/-- The closed-form OWN reference in the low-weight example. -/
noncomputable def lowRef (betaP : ℝ) : ℝ := -1 + Real.sigmoid betaP / 2

/-- Below zero, the varied family has assistance weight zero. -/
theorem low_weight (betaA betaP r : ℝ) (hr : r ≤ 0) :
    (strengthPar.withStrengths betaA betaP).weight r = 0 := by
  rw [Par.weight]
  change min 1 (max 0 ((r - 0) / 1)) = 0
  rw [sub_zero, div_one, max_eq_left hr, min_eq_right zero_le_one]

/-- Below zero the shortfalls vanish at both actions, so the net-score difference is `β_P`. -/
theorem low_net_sub (betaA betaP r : ℝ) (hr : r ≤ 0) :
    (strengthPar.withStrengths betaA betaP).net lowPoint r true -
      (strengthPar.withStrengths betaA betaP).net lowPoint r false = betaP := by
  rw [Par.net_eq, Par.net_eq, low_weight betaA betaP r hr]
  have ht : r - 1 ≤ 0 := by linarith
  simp [lowPoint, strengthPar, Par.withStrengths, max_eq_left ht, max_eq_left hr]

/-- At every reference below zero, the low example chooses `true` with probability
`sigmoid β_P`, independently of `β_A` and of the reference. -/
theorem low_law_true (betaA betaP r : ℝ) (hr : r ≤ 0) :
    (strengthPar.withStrengths betaA betaP).law lowPoint r true = Real.sigmoid betaP := by
  rw [law_two (a := true) (b := false) (strengthPar_beta_pos betaA betaP) (by decide) rfl r,
    low_net_sub betaA betaP r hr]

/-- **Explicit low-reference OWN equation.**  For all real strengths, including zero, the
own-reference relation holds exactly at `-1 + sigmoid β_P / 2`. -/
theorem low_own_iff (betaA betaP r : ℝ) :
    own (strengthPar.withStrengths betaA betaP) lowPoint r ↔ r = lowRef betaP := by
  constructor
  · intro h
    have hmem := law_mem (P := strengthPar.withStrengths betaA betaP) (c := lowPoint)
      (strengthPar_beta_pos betaA betaP) (by simp [lowPoint]) (by simp [lowPoint]) r
    have hp1 := lawsOn_le_one hmem true
    change -1 + (strengthPar.withStrengths betaA betaP).law lowPoint r true / 2 = r at h
    have hr : r ≤ 0 := by linarith
    rw [low_law_true betaA betaP r hr] at h
    dsimp [lowRef]
    linarith
  · intro hr
    have hrle : r ≤ 0 := by
      rw [hr]
      dsimp [lowRef]
      linarith [Real.sigmoid_le_one betaP]
    change -1 + (strengthPar.withStrengths betaA betaP).law lowPoint r true / 2 = r
    rw [low_law_true betaA betaP r hrle, hr]
    rfl

/-- The low example has exactly one OWN solution for each pair of real strengths. -/
theorem low_existsUnique (betaA betaP : ℝ) :
    ∃! r, own (strengthPar.withStrengths betaA betaP) lowPoint r := by
  refine ⟨lowRef betaP, (low_own_iff betaA betaP (lowRef betaP)).2 rfl, ?_⟩
  intro r hr
  exact (low_own_iff betaA betaP r).1 hr

/-- Uniqueness makes the closed-form solution the least OWN solution. -/
theorem low_ownLeast_iff (betaA betaP r : ℝ) :
    ownLeast (strengthPar.withStrengths betaA betaP) lowPoint r ↔ r = lowRef betaP := by
  constructor
  · intro h
    exact (low_own_iff betaA betaP r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (low_own_iff betaA betaP (lowRef betaP)).2 rfl
    · intro y hy
      rw [(low_own_iff betaA betaP y).1 hy]

/-- Uniqueness also makes the closed-form solution the greatest OWN solution. -/
theorem low_ownGreatest_iff (betaA betaP r : ℝ) :
    ownGreatest (strengthPar.withStrengths betaA betaP) lowPoint r ↔ r = lowRef betaP := by
  constructor
  · intro h
    exact (low_own_iff betaA betaP r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (low_own_iff betaA betaP (lowRef betaP)).2 rfl
    · intro y hy
      rw [(low_own_iff betaA betaP y).1 hy]

/-- At zero long-term-power strength the low OWN reference is `-3/4`. -/
theorem lowRef_zero : lowRef 0 = -3 / 4 := by
  norm_num [lowRef, Real.sigmoid_zero]

/-- The low OWN reference depends strictly on the long-term-power strength. -/
theorem lowRef_strictMono : StrictMono lowRef := by
  intro a b hab
  dsimp [lowRef]
  linarith [Real.sigmoid_strictMono hab]

/-- In particular, the low branch is not constant. -/
theorem lowRef_nonconstant : lowRef 0 ≠ lowRef 1 :=
  ne_of_lt (lowRef_strictMono (by norm_num))

/-- The closed-form low reference is continuous. -/
theorem continuous_lowRef : Continuous lowRef := by
  exact continuous_const.add (continuous_sigmoid.div_const 2)

/-- The OWN solution graph as the long-term-power strength varies, with `β_A` fixed. -/
def lowGraph (betaA : ℝ) : Set (ℝ × ℝ) :=
  {p | own (strengthPar.withStrengths betaA p.1) lowPoint p.2}

/-- The low OWN graph is precisely the graph of the closed-form continuous branch. -/
theorem lowGraph_eq (betaA : ℝ) :
    lowGraph betaA = (fun betaP : ℝ => (betaP, lowRef betaP)) '' univ := by
  ext p
  rcases p with ⟨betaP, r⟩
  constructor
  · intro h
    change own (strengthPar.withStrengths betaA betaP) lowPoint r at h
    refine ⟨betaP, mem_univ _, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact ((low_own_iff betaA betaP r).1 h).symm
  · rintro ⟨t, -, h⟩
    have hts : t = betaP := congrArg Prod.fst h
    have htr : lowRef t = r := congrArg Prod.snd h
    subst t
    subst r
    change own (strengthPar.withStrengths betaA betaP) lowPoint (lowRef betaP)
    exact (low_own_iff betaA betaP (lowRef betaP)).2 rfl

/-- **Connected low-strength homotopy.**  The OWN solution graph is connected. -/
theorem isConnected_lowGraph (betaA : ℝ) : IsConnected (lowGraph betaA) := by
  rw [lowGraph_eq]
  exact isConnected_univ.image (fun betaP : ℝ => (betaP, lowRef betaP))
    (continuous_id.prodMk continuous_lowRef).continuousOn

/-- Every real long-term-power strength occurs on the connected low OWN branch. -/
theorem fst_lowGraph (betaA : ℝ) : Prod.fst '' lowGraph betaA = univ := by
  ext betaP
  constructor
  · intro _
    exact mem_univ betaP
  · intro _
    refine ⟨(betaP, lowRef betaP), ?_, rfl⟩
    exact (low_own_iff betaA betaP (lowRef betaP)).2 rfl

end SafeAgents.Constrained.ParOwnBranch
