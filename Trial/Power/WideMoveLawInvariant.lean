import Trial.Power.WideMoveContinuity

/-!
# Positive-duration Move behaviours when present power is law-invariant

A one-state update changes the stay-inclusive action values only through present power:
all strictly lower-rank choices are unchanged.  We isolate the resulting invariance
hypothesis, prove that it makes every action-value map constant on the probability
simplex, and construct a following behaviour directly by rank recursion.  In particular,
the hypothesis holds when the aggregate exponent `ξ` is zero, even with arbitrarily many
humans and strictly positive durations.
-/

namespace SafeAgents.WideOpen.LawInvariantMove

open MeasureTheory Constrained

variable {H A Ar J S Y : Type} [MeasurableSpace Y]
variable (O : WideOpen H A Ar J S Y) [Fintype Ar] [Fintype H] [Fintype A]

/-- Present power does not depend on the present or higher-rank choices: behaviours with
the same strictly lower-rank choices have the same present power. -/
def PresentPowerInvariant (m : MetricPar) (Vbar : H → S → ℝ) : Prop :=
  ∀ p p' : S → Ar → ℝ, IsBehaviour p → IsBehaviour p' → ∀ x : S,
    (∀ y, O.rank y < O.rank x → p y = p' y) →
    (O.under p).wideP m Vbar x = (O.under p').wideP m Vbar x

/-- A uniform reference behaviour, used outside the strict lower-rank cut. -/
noncomputable def invReference (m : MetricPar) : S → Ar → ℝ :=
  fun _ => softRule Finset.univ m.β (fun _ => 0)

/-- The reference law is a behaviour. -/
theorem invReference_isBehaviour [Nonempty Ar] (m : MetricPar) :
    IsBehaviour (invReference (S := S) (Ar := Ar) m) := by
  exact ⟨fun _ b => softRule_nonneg _ _ _ b,
    fun _ => softRule_sum Finset.univ_nonempty _ _⟩

/-- Restrict a candidate behaviour to the strict lower ranks of `x`. -/
noncomputable def invCut (m : MetricPar) (x : S) (v : S → Ar → ℝ) : S → Ar → ℝ :=
  fun y => if O.rank y < O.rank x then v y else invReference m y

/-- A lower-rank cut of a behaviour is still a behaviour. -/
theorem invCut_isBehaviour [Nonempty Ar] {m : MetricPar} {x : S} {v : S → Ar → ℝ}
    (hv : IsBehaviour v) : IsBehaviour (invCut O m x v) := by
  constructor
  · intro y b
    unfold invCut
    split_ifs
    · exact hv.nonneg y b
    · exact (invReference_isBehaviour (S := S) (Ar := Ar) m).nonneg y b
  · intro y
    unfold invCut
    split_ifs
    · exact hv.sum_one y
    · exact (invReference_isBehaviour (S := S) (Ar := Ar) m).sum_one y

/-- One rank-recursion step: the soft Move law computed from the lower-rank cut. -/
noncomputable def invStep (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ)
    (x : S) (v : S → Ar → ℝ) : Ar → ℝ :=
  softRule Finset.univ m.β ((O.under (invCut O m x v)).wideQMove m Vbar VLbar x)

/-- The recursion step reads only strict lower ranks. -/
theorem invStep_local (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    RankLocal O.rank (invStep O m Vbar VLbar) := by
  intro x v v' h
  unfold invStep
  have hc : invCut O m x v = invCut O m x v' := by
    funext y
    unfold invCut
    by_cases hy : O.rank y < O.rank x
    · simp only [hy, ite_true]
      exact h y hy
    · simp only [hy, ite_false]
  rw [hc]

/-- The directly constructed behaviour, by backward induction on rank. -/
noncomputable def invBehaviour (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    S → Ar → ℝ :=
  rankFix O.rank (invStep O m Vbar VLbar) (invReference m)

/-- The defining equation of the directly constructed behaviour. -/
theorem invBehaviour_eq_invStep (m : MetricPar) (Vbar : H → S → ℝ) (VLbar : S → ℝ) (x : S) :
    invBehaviour O m Vbar VLbar x = invStep O m Vbar VLbar x (invBehaviour O m Vbar VLbar) := by
  exact rankFix_eq (invStep_local O m Vbar VLbar) (invReference m) x

/-- The directly constructed behaviour is a behaviour. -/
theorem invBehaviour_isBehaviour [Nonempty Ar] (m : MetricPar)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    IsBehaviour (invBehaviour O m Vbar VLbar) := by
  constructor
  · intro x b
    rw [invBehaviour_eq_invStep O m Vbar VLbar x]
    exact softRule_nonneg _ _ _ b
  · intro x
    rw [invBehaviour_eq_invStep O m Vbar VLbar x]
    exact softRule_sum Finset.univ_nonempty _ _

/-- Law-invariant present power makes the rank-recursive witness follow the Move rule. -/
theorem followsMove_invBehaviour_of_presentPowerInvariant [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits) (hζ : 0 < m.ζ) :
    O.FollowsMove m Vbar VLbar (invBehaviour O m Vbar VLbar) := by
  have hbeh := invBehaviour_isBehaviour O m Vbar VLbar
  refine ⟨hbeh, fun x hx b => ?_⟩
  rw [invBehaviour_eq_invStep O m Vbar VLbar x]
  have hcut : IsBehaviour (invCut O m x (invBehaviour O m Vbar VLbar)) :=
    invCut_isBehaviour O hbeh
  have hlower : ∀ y, O.rank y < O.rank x →
      invCut O m x (invBehaviour O m Vbar VLbar) y = invBehaviour O m Vbar VLbar y := by
    intro y hy
    simp only [invCut, hy, ite_true]
  have hP : (O.under (invCut O m x (invBehaviour O m Vbar VLbar))).wideP m Vbar x =
      (O.under (invBehaviour O m Vbar VLbar)).wideP m Vbar x :=
    hInv _ _ hcut hbeh x hlower
  have hQ : (O.under (invCut O m x (invBehaviour O m Vbar VLbar))).wideQMove m Vbar VLbar x =
      (O.under (invBehaviour O m Vbar VLbar)).wideQMove m Vbar VLbar x := by
    funext a
    exact wideQMove_congr_now hO hζ hcut hbeh hx hlower hP a
  show softRule Finset.univ m.β
    ((O.under (invCut O m x (invBehaviour O m Vbar VLbar))).wideQMove m Vbar VLbar x) b = _
  rw [hQ]
  rfl

/-- **Existence for arbitrary positive durations when present power is law-invariant.**
No topology, measurability, or decidable equality on states is needed. -/
theorem exists_followsMove_of_presentPowerInvariant [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits) (hζ : 0 < m.ζ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ :=
  ⟨invBehaviour O m Vbar VLbar, followsMove_invBehaviour_of_presentPowerInvariant O hInv hO hζ⟩

/-- Under the same invariance hypothesis, a one-state update leaves each action value
unchanged. -/
theorem wideQMove_update_eq_of_presentPowerInvariant [DecidableEq S]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits) (hζ : 0 < m.ζ)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S} (hx : x ∉ O.terminal)
    {q : Ar → ℝ} (hq : q ∈ lawsOn (Finset.univ.toList : List Ar)) (b : Ar) :
    (O.under p).wideQMove m Vbar VLbar x b =
      (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b := by
  classical
  have hp' : IsBehaviour (Function.update p x q) := isBehaviour_update_of_lawsOn hp hq
  have hlower : ∀ y, O.rank y < O.rank x → p y = Function.update p x q y := by
    intro y hy
    have hyx : y ≠ x := by
      intro e
      subst y
      exact Nat.lt_irrefl _ hy
    rw [Function.update_of_ne hyx]
  exact wideQMove_congr_later hO hζ hp hp' hx
    (fun y _ hy => hlower y hy) (hInv p _ hp hp' x hlower) b

/-- The exact continuity hypothesis of `exists_followsMove_of_continuous` follows from
law-invariant present power: every action-value map is constant on the simplex. -/
theorem wideQMove_contOn_of_presentPowerInvariant [DecidableEq S]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits) (hζ : 0 < m.ζ)
    {p : S → Ar → ℝ} (hp : IsBehaviour p) {x : S} (hx : x ∉ O.terminal) (b : Ar) :
    ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn Finset.univ.toList) := by
  classical
  let f : (Ar → ℝ) → ℝ := fun _ => (O.under p).wideQMove m Vbar VLbar x b
  let g : (Ar → ℝ) → ℝ := fun q =>
    (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b
  have hc : ContinuousOn f (lawsOn (Finset.univ.toList : List Ar)) := continuousOn_const
  have heq : Set.EqOn g f (lawsOn (Finset.univ.toList : List Ar)) := by
    intro q hq
    exact (wideQMove_update_eq_of_presentPowerInvariant O hInv hO hζ hp hx hq b).symm
  exact hc.congr heq

/-- The general fixed-point existence theorem also applies under law-invariant present power. -/
theorem exists_followsMove_of_continuous_of_presentPowerInvariant [DecidableEq S] [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hInv : PresentPowerInvariant O m Vbar) (hO : O.Fits) (hζ : 0 < m.ζ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  apply O.exists_followsMove_of_continuous hO hζ
  intro p hp x hx b
  exact wideQMove_contOn_of_presentPowerInvariant O hInv hO hζ hp hx b

/-- If every behaviour has zero present power, the invariance hypothesis is automatic. -/
theorem presentPowerInvariant_of_wideP_eq_zero {m : MetricPar} {Vbar : H → S → ℝ}
    (hP : ∀ p : S → Ar → ℝ, IsBehaviour p → ∀ x, (O.under p).wideP m Vbar x = 0) :
    PresentPowerInvariant O m Vbar := by
  intro p p' hp hp' x _
  rw [hP p hp x, hP p' hp' x]

/-- At aggregate exponent zero, `levelP` and hence present power are identically zero. -/
theorem wideP_eq_zero_of_xi_eq_zero (W : WideModel H A Ar J S Y)
    {m : MetricPar} (hξ : m.ξ = 0) (Vbar : H → S → ℝ) (x : S) :
    W.wideP m Vbar x = 0 := by
  simp [WideModel.wideP, levelP, hξ]

/-- Zero aggregate exponent gives law-invariant present power for every model. -/
theorem presentPowerInvariant_of_xi_eq_zero {m : MetricPar} {Vbar : H → S → ℝ}
    (hξ : m.ξ = 0) : PresentPowerInvariant O m Vbar := by
  apply presentPowerInvariant_of_wideP_eq_zero
  intro p _ x
  exact wideP_eq_zero_of_xi_eq_zero (O.under p) hξ Vbar x

/-- **Positive-duration existence at zero aggregate exponent**, with arbitrary finite human,
action, state, and landing types and no analytic hypotheses beyond `Fits`. -/
theorem exists_followsMove_of_xi_eq_zero [Nonempty Ar]
    {m : MetricPar} (hξ : m.ξ = 0) (hO : O.Fits) (hζ : 0 < m.ζ)
    (Vbar : H → S → ℝ) (VLbar : S → ℝ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  exact exists_followsMove_of_presentPowerInvariant O
    (presentPowerInvariant_of_xi_eq_zero O hξ) hO hζ

/-- If human aim is independent of the robot action, any two behaviours induce the same
player counts.  Normalization of both behaviours is what removes the action average. -/
theorem wideV_eq_of_aimIf_independent [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {p p' : S → Ar → ℝ}
    (hAim : ∀ (h : H) (a : Option A) (j : J) (b₁ b₂ : Ar) (x : S) (y : Y),
      O.aimIf h a j b₁ x y = O.aimIf h a j b₂ x y)
    (hp : IsBehaviour p) (hp' : IsBehaviour p') (h : H) :
    (O.under p).wideV m Vbar h = (O.under p').wideV m Vbar h := by
  classical
  let c : Ar := Classical.arbitrary Ar
  have haim (a : Option A) (j : J) (x : S) (y : Y) :
      (O.under p).aim h a j x y = (O.under p').aim h a j x y := by
    change (∑ b, p x b * O.aimIf h a j b x y) =
      ∑ b, p' x b * O.aimIf h a j b x y
    calc
      (∑ b, p x b * O.aimIf h a j b x y) =
          ∑ b, p x b * O.aimIf h a j c x y := by
        apply Finset.sum_congr rfl
        intro b _
        rw [hAim h a j b c x y]
      _ = (∑ b, p x b) * O.aimIf h a j c x y := by rw [Finset.sum_mul]
      _ = O.aimIf h a j c x y := by rw [hp.sum_one x, one_mul]
      _ = (∑ b, p' x b) * O.aimIf h a j c x y := by rw [hp'.sum_one x, one_mul]
      _ = ∑ b, p' x b * O.aimIf h a j c x y := by rw [Finset.sum_mul]
      _ = ∑ b, p' x b * O.aimIf h a j b x y := by
        apply Finset.sum_congr rfl
        intro b _
        rw [hAim h a j c b x y]
  have hcount (x : S) (y : Y) :
      (O.under p).countDens m h x y = (O.under p').countDens m h x y := by
    unfold WideModel.countDens
    apply Finset.sum_congr rfl
    intro a _
    have hr : (O.under p).reach h a x y = (O.under p').reach h a x y := by
      unfold WideModel.reach
      exact iSup_congr fun j => haim a j x y
    rw [hr]
    rfl
  have hstep : (O.under p).countStep m Vbar h = (O.under p').countStep m Vbar h := by
    funext x u
    change (if x ∈ O.terminal then Vbar h x else
      1 + ∫ y, (O.under p).countDens m h x y * u (O.next x y) ∂O.vol x) =
      (if x ∈ O.terminal then Vbar h x else
        1 + ∫ y, (O.under p').countDens m h x y * u (O.next x y) ∂O.vol x)
    split_ifs with hx
    · rfl
    · apply congrArg (fun z : ℝ => 1 + z)
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      exact congrArg (fun z : ℝ => z * u (O.next x y)) (hcount x y)
  unfold WideModel.wideV
  rw [hstep]
  rfl

/-- Action-independent human aim gives the present-power invariance hypothesis, without
requiring zero aggregate exponent or zero present power. -/
theorem presentPowerInvariant_of_aimIf_independent [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ}
    (hAim : ∀ (h : H) (a : Option A) (j : J) (b₁ b₂ : Ar) (x : S) (y : Y),
      O.aimIf h a j b₁ x y = O.aimIf h a j b₂ x y) :
    PresentPowerInvariant O m Vbar := by
  intro p p' hp hp' x _
  have hfun : (fun h => (O.under p).wideI m Vbar h x) =
      (fun h => (O.under p').wideI m Vbar h x) := by
    funext h
    exact congrArg (levelI m.ζ) (congrFun (wideV_eq_of_aimIf_independent O hAim hp hp' h) x)
  unfold WideModel.wideP
  rw [hfun]
  rfl

/-- **Positive-duration existence when human aim is action-independent.**  The robot may
have several actions and its long-term values may still depend on its behaviour. -/
theorem exists_followsMove_of_aimIf_independent [Nonempty Ar]
    {m : MetricPar} {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (hAim : ∀ (h : H) (a : Option A) (j : J) (b₁ b₂ : Ar) (x : S) (y : Y),
      O.aimIf h a j b₁ x y = O.aimIf h a j b₂ x y)
    (hO : O.Fits) (hζ : 0 < m.ζ) :
    ∃ φ, O.FollowsMove m Vbar VLbar φ := by
  exact exists_followsMove_of_presentPowerInvariant O
    (presentPowerInvariant_of_aimIf_independent O hAim) hO hζ

end SafeAgents.WideOpen.LawInvariantMove
