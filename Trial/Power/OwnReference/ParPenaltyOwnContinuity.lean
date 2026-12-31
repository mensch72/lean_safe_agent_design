import Trial.Power.OwnReference.ParStrengthOwnContinuity
import Trial.Power.OwnReference.ParNegativeLimits

/-!
# Continuity of finite Boltzmann laws and own references in penalty coefficients

The first theorem allows both the inverse temperature and the residual scores of an
affine finite Boltzmann law to vary.  The rest of the file extends the independent-
strength own-reference selection theorem to the penalty coefficients `(betaL, scale)`.
The reference coordinate remains bounded by the present-level bounds, so the same
closed-graph argument applies without compactness of the parameter plane.
-/

namespace SafeAgents.SoftmaxHomotopy

open Topology
open SafeAgents.Constrained

variable {A : Type}

/-- Joint continuity of an affine-score finite Boltzmann law in its inverse temperature
and its residual score vector. -/
theorem continuous_boltz_affine {l : List A} (hl : l ≠ []) (hn : l.Nodup) (α : A → ℝ) :
    Continuous fun z : ℝ × (A → ℝ) => fun a =>
      (boltz l (fun b => z.1 * α b + z.2 b)).toFinsupp a := by
  have hscore : Continuous (fun z : ℝ × (A → ℝ) =>
      fun b => z.1 * α b + z.2 b) := by
    refine continuous_pi fun b => ?_
    exact (continuous_fst.mul continuous_const).add
      ((continuous_apply b).comp continuous_snd)
  simpa only [Function.comp_def] using (continuous_policy hl hn).comp hscore

end SafeAgents.SoftmaxHomotopy

namespace SafeAgents.Constrained.ParPenaltyOwnContinuity

open Set Filter Topology
open scoped Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParHomotopy
open SafeAgents.Constrained.ParGeneralOwnProjection

variable {A : Type}

/-- The own-reference graph over independent penalty coefficients. -/
def parPenaltyOwnGraph (P : Par) (c : ChoicePoint A) : Set ((ℝ × ℝ) × ℝ) :=
  {p | own (P.withPenaltyCoeff p.1.1 p.1.2) c p.2}

/-- Joint continuity of the present level in both penalty coefficients and the reference. -/
theorem continuous_present_parPenalty_law {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok) :
    Continuous fun p : (ℝ × ℝ) × ℝ =>
      c.present ((P.withPenaltyCoeff p.1.1 p.1.2).law c p.2) := by
  have hmap : Continuous fun p : (ℝ × ℝ) × ℝ => (p.2, p.1.1, p.1.2) :=
    continuous_snd.prodMk
      ((continuous_fst.comp continuous_fst).prodMk (continuous_snd.comp continuous_fst))
  have hlaw₀ := (continuous_law_ref_penaltyCoeff hβ hfloor c hc.ne_nil hc.nodup).comp hmap
  have hlaw : Continuous fun p : (ℝ × ℝ) × ℝ =>
      fun a => (P.withPenaltyCoeff p.1.1 p.1.2).law c p.2 a :=
    hlaw₀.congr fun p => by funext a; rfl
  apply hc.cont.comp_continuous hlaw
  intro p
  apply law_mem (P := P.withPenaltyCoeff p.1.1 p.1.2) ?_ hc.ne_nil hc.nodup p.2
  simpa only [Par.withPenaltyCoeff] using hβ

/-- The penalty-coefficient own-reference graph is closed. -/
theorem isClosed_parPenaltyOwnGraph {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok) :
    IsClosed (parPenaltyOwnGraph P c) := by
  have heq : parPenaltyOwnGraph P c =
      {p : (ℝ × ℝ) × ℝ |
        c.present ((P.withPenaltyCoeff p.1.1 p.1.2).law c p.2) = p.2} := by
    ext p
    simp only [parPenaltyOwnGraph, own, mem_ofPred_eq]
  rw [heq]
  exact isClosed_eq (continuous_present_parPenalty_law hβ hfloor hc) continuous_snd

/-- All own references lie in one compact interval, uniformly in both penalty coefficients. -/
theorem parPenaltyOwnGraph_subset_prod_Icc {P : Par} (hβ : 0 < P.beta)
    {c : ChoicePoint A} (hc : c.Ok) :
    ∃ m M : ℝ, parPenaltyOwnGraph P c ⊆ univ ×ˢ Icc m M := by
  obtain ⟨m, M, hbound⟩ := present_bounded hc
  refine ⟨m, M, ?_⟩
  rintro ⟨s, r⟩ hp
  refine ⟨mem_univ _, ?_⟩
  have hβ' : 0 < (P.withPenaltyCoeff s.1 s.2).beta := by
    simpa only [Par.withPenaltyCoeff] using hβ
  have hmem := law_mem hβ' hc.ne_nil hc.nodup r
  have hb := hbound _ hmem
  have hown : own (P.withPenaltyCoeff s.1 s.2) c r := hp
  change c.present ((P.withPenaltyCoeff s.1 s.2).law c r) = r at hown
  rw [hown] at hb
  exact hb

/-- The unique own reference selected at each pair of penalty coefficients. -/
noncomputable def parPenaltyOwnUniqueSelection (P : Par) (c : ChoicePoint A)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withPenaltyCoeff s.1 s.2) c r)
    (s : ℝ × ℝ) : ℝ :=
  Classical.choose (h s)

/-- The selected reference satisfies the own-reference equation. -/
theorem parPenaltyOwnUniqueSelection_isOwn (P : Par) (c : ChoicePoint A)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withPenaltyCoeff s.1 s.2) c r)
    (s : ℝ × ℝ) :
    own (P.withPenaltyCoeff s.1 s.2) c (parPenaltyOwnUniqueSelection P c h s) :=
  (Classical.choose_spec (h s)).1

/-- Every own reference agrees with the unique selection in its fibre. -/
theorem eq_parPenaltyOwnUniqueSelection_of_isOwn (P : Par) (c : ChoicePoint A)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withPenaltyCoeff s.1 s.2) c r)
    {s : ℝ × ℝ} {r : ℝ} (hr : own (P.withPenaltyCoeff s.1 s.2) c r) :
    r = parPenaltyOwnUniqueSelection P c h s :=
  (Classical.choose_spec (h s)).2 r hr

/-- Under fibre-wise uniqueness the penalty-coefficient graph is the selection graph. -/
theorem parPenaltyOwnGraph_eq_graphOn_parPenaltyOwnUniqueSelection
    (P : Par) (c : ChoicePoint A)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withPenaltyCoeff s.1 s.2) c r) :
    parPenaltyOwnGraph P c =
      univ.graphOn (parPenaltyOwnUniqueSelection P c h) := by
  ext p
  simp only [parPenaltyOwnGraph, mem_ofPred_eq, mem_graphOn, mem_univ, true_and]
  constructor
  · intro hp
    exact (eq_parPenaltyOwnUniqueSelection_of_isOwn P c h hp).symm
  · intro hp
    rw [← hp]
    exact parPenaltyOwnUniqueSelection_isOwn P c h p.1

/-- **Continuity of the unique own reference in both penalty coefficients.**  No
compactness or boundedness assumption on the coefficient plane is needed. -/
theorem continuous_parPenaltyOwnUniqueSelection {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withPenaltyCoeff s.1 s.2) c r) :
    Continuous (parPenaltyOwnUniqueSelection P c h) := by
  obtain ⟨m, M, hsub⟩ := parPenaltyOwnGraph_subset_prod_Icc hβ hc
  apply continuous_of_isClosed_graphOn_of_subset_prod_compact (K := Icc m M) isCompact_Icc
  · rw [← parPenaltyOwnGraph_eq_graphOn_parPenaltyOwnUniqueSelection P c h]
    exact isClosed_parPenaltyOwnGraph hβ hfloor hc
  · rw [← parPenaltyOwnGraph_eq_graphOn_parPenaltyOwnUniqueSelection P c h]
    exact hsub

/-- The finite law evaluated at the selected own reference is jointly continuous in
the two penalty coefficients. -/
theorem continuous_parPenaltyOwnUniqueLaw {P : Par} (hβ : 0 < P.beta)
    (hfloor : 0 < P.floor) {c : ChoicePoint A} (hc : c.Ok)
    (h : ∀ s : ℝ × ℝ, ∃! r, own (P.withPenaltyCoeff s.1 s.2) c r) :
    Continuous fun s : ℝ × ℝ => fun a =>
      (P.withPenaltyCoeff s.1 s.2).law c (parPenaltyOwnUniqueSelection P c h s) a := by
  have hmap : Continuous fun s : ℝ × ℝ =>
      (parPenaltyOwnUniqueSelection P c h s, s.1, s.2) :=
    (continuous_parPenaltyOwnUniqueSelection hβ hfloor hc h).prodMk
      (continuous_fst.prodMk continuous_snd)
  have hlaw := (continuous_law_ref_penaltyCoeff hβ hfloor c hc.ne_nil hc.nodup).comp hmap
  exact hlaw.congr fun s => by funext a; rfl

end SafeAgents.Constrained.ParPenaltyOwnContinuity

namespace SafeAgents.Constrained.ParHomotopy

open Filter Topology
open SafeAgents.Constrained

variable {A : Type}

/-- When all assistance values agree, changing `betaA` alone does not change the law,
even if `betaP` is changed at the same time. -/
theorem law_withStrengths_eq_of_assist_const {P : Par} (hbeta : 0 < P.beta)
    (c : ChoicePoint A) (r betaA betaP : ℝ) {q₀ : ℝ}
    (hq : ∀ b ∈ c.menu, c.assist b = q₀) :
    (P.withStrengths betaA betaP).law c r =
      (P.withStrengths P.betaA betaP).law c r := by
  let Q := P.withStrengths P.betaA betaP
  have hQ : 0 < Q.beta := by
    simpa only [Q, Par.withStrengths] using hbeta
  have h₁ := law_withBetaA_eq_of_assist_const (P := Q) hQ c r hq betaA
  have h₂ := law_withBetaA_eq_of_assist_const (P := Q) hQ c r hq Q.betaA
  simpa only [Q, Par.withStrengths] using h₁.trans h₂.symm

/-- If assistance is constant and long-term power has a strict maximiser, the strict
`betaP` limit remains valid when `betaA` and `betaP` tend independently to `+∞`. -/
theorem tendsto_law_strengths_atTop_of_assist_const {P : Par} (hP : P.Ok)
    (c : ChoicePoint A) (hc : c.menu.Nodup) (r : ℝ) (hr : r < P.crit + P.band)
    {q₀ : ℝ} (hq : ∀ b ∈ c.menu, c.assist b = q₀)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ → c.after b < c.after a₀) :
    Tendsto (fun z : ℝ × ℝ => (P.withStrengths z.1 z.2).law c r a₀)
      (atTop ×ˢ atTop) (nhds 1) := by
  have hbase : Tendsto (fun t : ℝ => (P.withStrengths P.betaA t).law c r a₀)
      atTop (nhds 1) := by
    simpa only [Par.withStrengths] using
      (tendsto_law_betaP_atTop_of_strict hP c hc r hr ha₀ hstrict)
  have hcomp := hbase.comp (tendsto_snd (f := (atTop : Filter ℝ)) (g := atTop))
  have heq : (fun z : ℝ × ℝ => (P.withStrengths z.1 z.2).law c r a₀) =
      (fun z : ℝ × ℝ => (P.withStrengths P.betaA z.2).law c r a₀) := by
    funext z
    exact congrFun (law_withStrengths_eq_of_assist_const hP.beta_pos c r z.1 z.2 hq) a₀
  rw [heq]
  simpa only [Function.comp_def] using hcomp

/-- If assistance is constant and long-term power has a strict minimiser, the strict
`betaP` limit remains valid when `betaA` and `betaP` tend independently to `−∞`. -/
theorem tendsto_law_strengths_atBot_of_assist_const {P : Par} (hP : P.Ok)
    (c : ChoicePoint A) (hc : c.menu.Nodup) (r : ℝ) (hr : r < P.crit + P.band)
    {q₀ : ℝ} (hq : ∀ b ∈ c.menu, c.assist b = q₀)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ → c.after a₀ < c.after b) :
    Tendsto (fun z : ℝ × ℝ => (P.withStrengths z.1 z.2).law c r a₀)
      (atBot ×ˢ atBot) (nhds 1) := by
  have hbase : Tendsto (fun t : ℝ => (P.withStrengths P.betaA t).law c r a₀)
      atBot (nhds 1) := by
    simpa only [Par.withStrengths] using
      (tendsto_law_betaP_atBot_of_strict hP c hc r hr ha₀ hstrict)
  have hcomp := hbase.comp (tendsto_snd (f := (atBot : Filter ℝ)) (g := atBot))
  have heq : (fun z : ℝ × ℝ => (P.withStrengths z.1 z.2).law c r a₀) =
      (fun z : ℝ × ℝ => (P.withStrengths P.betaA z.2).law c r a₀) := by
    funext z
    exact congrFun (law_withStrengths_eq_of_assist_const hP.beta_pos c r z.1 z.2 hq) a₀
  rw [heq]
  simpa only [Function.comp_def] using hcomp

end SafeAgents.Constrained.ParHomotopy
