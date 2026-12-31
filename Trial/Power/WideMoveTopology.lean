import Trial.Power.WideMoveSound
import Trial.Rules.WideOwnPick

/-!
# The topology of the full-menu law domain

On the full finite menu, `lawsOn` is the probability simplex `probs Ar`.  It is convex,
hence preconnected, and therefore discrete exactly when it is a subsingleton.  In particular,
the requested continuity is automatic for a subsingleton action type, while for a nontrivial
action type the domain is not discrete and no topology-only proof of `hcont` is possible.
-/

namespace SafeAgents.WideOpen.MoveTopology

open Set Constrained Filter
open SafeAgents WideRule

variable {Ar : Type} [Fintype Ar]

/-- The point mass at an action, as a function on all actions. -/
def pointProb [DecidableEq Ar] (a : Ar) : Ar → ℝ :=
  fun b => if b = a then 1 else 0

@[simp] theorem pointProb_same [DecidableEq Ar] (a : Ar) : pointProb a a = 1 := by
  simp [pointProb]

@[simp] theorem pointProb_of_ne [DecidableEq Ar] {a b : Ar} (h : b ≠ a) :
    pointProb a b = 0 := by
  simp [pointProb, h]

theorem pointProb_mem [DecidableEq Ar] (a : Ar) : pointProb a ∈ probs Ar := by
  constructor
  · intro b
    by_cases h : b = a <;> simp [pointProb, h]
  · simp only [pointProb]
    rw [Finset.sum_ite_eq' Finset.univ a fun _ => (1 : ℝ)]
    simp

theorem pointProb_ne_pointProb [DecidableEq Ar] {a b : Ar} (h : a ≠ b) :
    pointProb a ≠ pointProb b := by
  intro heq
  have ha := congrFun heq a
  simp [pointProb, h] at ha

/-- With at least two actions, the probability simplex has at least two points. -/
theorem not_subsingleton_probs [Nontrivial Ar] : ¬ (probs Ar).Subsingleton := by
  classical
  intro hs
  obtain ⟨a, b, hab⟩ := exists_pair_ne Ar
  exact pointProb_ne_pointProb hab (hs (pointProb_mem a) (pointProb_mem b))

/-- The full-menu law domain is not discrete when there are at least two actions. -/
theorem not_isDiscrete_probs [Nontrivial Ar] : ¬ IsDiscrete (probs Ar) := by
  rw [WideRule.convex_probs.isPreconnected.isDiscrete_iff_subsingleton]
  exact not_subsingleton_probs

/-- The same non-discreteness statement for `lawsOn` on the full finite menu. -/
theorem not_isDiscrete_lawsOn_univ [Nontrivial Ar] :
    ¬ IsDiscrete (lawsOn (Finset.univ.toList : List Ar)) := by
  rw [lawsOn_univ_eq_probs]
  exact not_isDiscrete_probs

/-- On a nonempty subsingleton action type, the normalization equation forces every
probability vector to be the constant function `1`. -/
theorem eq_one_of_mem_probs_of_subsingleton [Subsingleton Ar] [Nonempty Ar]
    {q : Ar → ℝ} (hq : q ∈ probs Ar) : q = fun _ => 1 := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty Ar)
  funext b
  have hba : b = a := Subsingleton.elim _ _
  subst b
  have hsum := hq.2
  rw [Fintype.sum_eq_single a (fun x hx => (hx (Subsingleton.elim x a)).elim)] at hsum
  simpa using hsum

/-- For a subsingleton action type, the probability simplex is a subsingleton (and is empty
when the action type is empty). -/
theorem subsingleton_probs_of_subsingleton [Subsingleton Ar] : (probs Ar).Subsingleton := by
  classical
  cases isEmpty_or_nonempty Ar with
  | inl h =>
      letI := h
      intro q hq
      simp [probs] at hq
  | inr h =>
      letI := h
      intro q hq r hr
      rw [eq_one_of_mem_probs_of_subsingleton hq, eq_one_of_mem_probs_of_subsingleton hr]

/-- Every real-valued map is continuous on the full-menu law domain when the action type is
a subsingleton. -/
theorem continuousOn_lawsOn_univ_of_subsingleton [Subsingleton Ar]
    (f : (Ar → ℝ) → ℝ) : ContinuousOn f (lawsOn (Finset.univ.toList : List Ar)) := by
  rw [lawsOn_univ_eq_probs]
  exact (subsingleton_probs_of_subsingleton (Ar := Ar)).continuousOn f

/-- The exact continuity hypothesis `hcont` of `exists_followsMove_of_continuous`, proved
without any measurability hypothesis when the action type is a subsingleton. -/
theorem hcont_of_subsingleton
    {H A Ar J S Y : Type} [MeasurableSpace Y]
    {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]
    [Subsingleton Ar] [DecidableEq S] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ} :
    ∀ p : S → Ar → ℝ, IsBehaviour p → ∀ x ∉ O.terminal, ∀ b : Ar,
      ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
        (lawsOn Finset.univ.toList) := by
  intro p _ x _ b
  exact continuousOn_lawsOn_univ_of_subsingleton _

/-- A continuous-on map preserves every convergent sequence lying in its domain. -/
theorem tendsto_comp_of_continuousOn
    {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℝ}
    (hf : ContinuousOn f s) {q : X} (hq : q ∈ s)
    (u : ℕ → X) (hu : Tendsto u atTop (nhds q)) (hum : ∀ n, u n ∈ s) :
    Tendsto (fun n => f (u n)) atTop (nhds (f q)) := by
  have hu' : Tendsto u atTop (nhdsWithin q s) :=
    tendsto_nhdsWithin_iff.2 ⟨hu, Filter.Eventually.of_forall hum⟩
  simpa only [Function.comp_def] using
    (hf.continuousWithinAt hq).tendsto.comp hu'

section Accumulation

variable [DecidableEq Ar]

/-- The weight on the second point mass in the explicit accumulating sequence. -/
noncomputable def seqWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem seqWeight_pos (n : ℕ) : 0 < seqWeight n := by
  unfold seqWeight
  positivity

theorem seqWeight_le_one (n : ℕ) : seqWeight n ≤ 1 := by
  unfold seqWeight
  rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

theorem seqWeight_mem_Icc (n : ℕ) : seqWeight n ∈ Icc (0 : ℝ) 1 :=
  ⟨(seqWeight_pos n).le, seqWeight_le_one n⟩

/-- The secant between two point masses, parametrized by the second weight. -/
def mixProb (a b : Ar) (t : ℝ) : Ar → ℝ :=
  fun c => (1 - t) * pointProb a c + t * pointProb b c

theorem continuous_mixProb (a b : Ar) : Continuous (mixProb a b) := by
  apply continuous_pi
  intro c
  dsimp [mixProb]
  fun_prop

@[simp] theorem mixProb_zero (a b : Ar) : mixProb a b 0 = pointProb a := by
  funext c
  simp [mixProb]

theorem mixProb_mem (a b : Ar) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mixProb a b t ∈ probs Ar := by
  rcases ht with ⟨ht0, ht1⟩
  constructor
  · intro c
    change 0 ≤ (1 - t) * pointProb a c + t * pointProb b c
    exact add_nonneg
      (mul_nonneg (sub_nonneg.2 ht1) ((pointProb_mem a).1 c))
      (mul_nonneg ht0 ((pointProb_mem b).1 c))
  · change ∑ c, ((1 - t) * pointProb a c + t * pointProb b c) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      (pointProb_mem a).2, (pointProb_mem b).2, mul_one, mul_one]
    ring

/-- Every nontrivial secant point with positive second weight differs from the first
point mass. -/
theorem mixProb_ne_pointProb_left {a b : Ar} (hab : a ≠ b) {t : ℝ} (ht : 0 < t) :
    mixProb a b t ≠ pointProb a := by
  intro heq
  have hb := congrFun heq b
  have hmix : mixProb a b t b = t := by
    simp [mixProb, pointProb, hab, Ne.symm hab]
  have hp : pointProb a b = 0 := pointProb_of_ne (Ne.symm hab)
  rw [hmix, hp] at hb
  exact (ne_of_gt ht) hb

/-- The explicit secant sequence converges to the first point mass. -/
theorem tendsto_mixProb_seq (a b : Ar) :
    Tendsto (fun n : ℕ => mixProb a b (seqWeight n)) atTop (nhds (pointProb a)) := by
  have hc : ContinuousAt (mixProb a b) 0 := (continuous_mixProb a b).continuousAt
  have h := hc.tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa only [seqWeight, mixProb_zero, Function.comp_def] using h

/-- For distinct actions, the first point mass is an accumulation point of the probability
simplex; the witnessing sequence consists of points different from the limit. -/
theorem accPt_pointProb_probs {a b : Ar} (hab : a ≠ b) :
    AccPt (pointProb a) (𝓟 (probs Ar)) := by
  rw [accPt_iff_nhds]
  intro U hU
  obtain ⟨n, hn⟩ := ((tendsto_mixProb_seq a b).eventually hU).exists
  refine ⟨mixProb a b (seqWeight n),
    ⟨hn, mixProb_mem a b (seqWeight_mem_Icc n)⟩, ?_⟩
  exact mixProb_ne_pointProb_left hab (seqWeight_pos n)

/-- Every point mass is an accumulation point of the simplex when the action type is
nontrivial. -/
theorem accPt_pointProb_probs_of_nontrivial [Nontrivial Ar] (a : Ar) :
    AccPt (pointProb a) (𝓟 (probs Ar)) := by
  obtain ⟨b, hba⟩ := exists_ne a
  exact accPt_pointProb_probs hba.symm

end Accumulation

/-- A concrete necessary condition for the requested `wideQMove` continuity: its values must
converge along every explicit secant sequence in the full-menu law domain. -/
theorem tendsto_wideQMove_seq_of_continuousOn
    {H A Ar J S Y : Type} [MeasurableSpace Y]
    {O : WideOpen H A Ar J S Y} [Fintype Ar] [Fintype H] [Fintype A]
    [DecidableEq Ar] [DecidableEq S] {m : MetricPar}
    {Vbar : H → S → ℝ} {VLbar : S → ℝ}
    (p : S → Ar → ℝ) (x : S) (b : Ar)
    (hcont : ContinuousOn (fun q => (O.under (Function.update p x q)).wideQMove m Vbar VLbar x b)
      (lawsOn Finset.univ.toList)) (a₀ a₁ : Ar) :
    Tendsto
      (fun n : ℕ => (O.under (Function.update p x
        (mixProb a₀ a₁ (seqWeight n)))).wideQMove m Vbar VLbar x b)
      atTop
      (nhds ((O.under (Function.update p x (pointProb a₀))).wideQMove m Vbar VLbar x b)) := by
  rw [lawsOn_univ_eq_probs] at hcont
  exact tendsto_comp_of_continuousOn hcont (pointProb_mem a₀)
    (fun n => mixProb a₀ a₁ (seqWeight n)) (tendsto_mixProb_seq a₀ a₁)
    (fun n => mixProb_mem a₀ a₁ (seqWeight_mem_Icc n))

end SafeAgents.WideOpen.MoveTopology
