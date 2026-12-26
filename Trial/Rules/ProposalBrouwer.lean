import FixedPointTheorems.brouwer
import Trial.Rules.ProposalCont

/-!
# The proposed rule has a solution for every continuous version (trial)

In the formula of `Trial/Rules/Proposal.lean` both references may be the robot's own values,
`r(s) = L(s)` and `m(s) = M(s)`. Then the present choice stands on both sides of the equation twice,
and the argument with one number of `Trial/Rules/ProposalExists.lean` does not suffice. Brouwer's
fixed-point theorem does: the behaviours form a compact convex set, the scores are continuous in the
behaviour, and the rule sends every behaviour to a behaviour.

**`obeys_exists`**: with finitely many states and robot actions, every version that is continuous in
the behaviour has a behaviour that follows the rule. **`own_obeys_exists`** says this for the user's
formula with the project's measures. The theorem also covers references that read a fixed start
state (`refOwn_cont`). It says nothing on uniqueness. **`obeys_exists_in`** finds a solution in a
given set of behaviours that the rule does not leave; `Trial/Rules/ProposalExampleTwo.lean` uses it
to find two solutions of the user's formula in one example.

**For the merging session**: Mathlib has no Brouwer theorem. This file is the only one that imports
the package `fixed-point-theorems`, which `lake-manifest.json` lists already (it is inherited from
GameTheory). `Trial/Rules/ProposalExampleTwo.lean` and `EndlessRuleExists.lean` import this one.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ Θ A : Type}

/-- The laws on a menu form a convex set.

* `A`: the actions
* `l`: the menu

The result is the convexity of `lawsOn l`. -/
theorem convex_lawsOn (l : List A) : Convex ℝ (lawsOn l) := by
  rintro p ⟨p1, p2, p3⟩ q ⟨q1, q2, q3⟩ x y hx hy hxy
  refine ⟨fun a => add_nonneg (mul_nonneg hx (p1 a)) (mul_nonneg hy (q1 a)), fun a ha => ?_, ?_⟩
  · show x * p a + y * q a = 0
    rw [p2 a ha, q2 a ha, mul_zero, mul_zero, add_zero]
  · show (l.map fun a => x * p a + y * q a).sum = 1
    rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
    show x * (l.map p).sum + y * (l.map q).sum = 1
    rw [p3, q3, mul_one, mul_one, hxy]

/-- **Some behaviour in a given set follows the proposed rule**, if the rule never leads out of the
set. So one can look for several solutions, one in each of several sets.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `[Finite St]`, `[Finite Ar]`: finitely many states and robot actions
* `D`, `hD`: the data and their laws
* `b`, `hb`: how strongly each part counts; the strength of the restraint of power depends
  continuously on the reference
* `v`, `hv`: a version that is continuous in the behaviour
* `C`, `hC`, `hC'`: a convex and closed set of behaviours
* `p₀`, `h₀`, `h₀'`: a behaviour in the set; `h₀'`: it gives a law on the menu at every state that
  is not terminal
* `h`: if the scores are computed for a behaviour in the set, the choice probabilities that the rule
  gives for these scores are a behaviour in the set again

The result is a behaviour in the set that follows the rule. -/
theorem obeys_exists_in [Finite St] [Finite Ar] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {b : Strengths} (hb : Continuous b.power) {v : Versions St Ar} (hv : v.ContIn D)
    {C : Set (St → Ar → ℝ)} (hC : Convex ℝ C) (hC' : IsClosed C) {p₀ : St → Ar → ℝ} (h₀ : p₀ ∈ C)
    (h₀' : ∀ s, D.model.terminal s = false → p₀ s ∈ lawsOn (D.model.robotMenu s))
    (h : ∀ p ∈ C, (∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s)) →
      ∀ p' : St → Ar → ℝ, (∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
        p' s a = Real.exp (D.score b v (D.policy p) s a) / ((D.model.robotMenu s).map fun c =>
          Real.exp (D.score b v (D.policy p) s c)).sum) → p' ∈ C) :
    ∃ p ∈ C, D.Obeys b v p := by
  cases nonempty_fintype St
  cases nonempty_fintype Ar
  -- the behaviours, with the value 0 at terminal states
  let K : St → Set (Ar → ℝ) := fun s =>
    if D.model.terminal s then {fun _ => 0} else lawsOn (D.model.robotMenu s)
  have hK : ∀ s, D.model.terminal s = false → K s = lawsOn (D.model.robotMenu s) := fun s hs => by
    simp [K, hs]
  let S : Set (St → Ar → ℝ) := Set.pi Set.univ K
  have hconv : Convex ℝ S := convex_pi fun s _ => by
    by_cases h : D.model.terminal s = true
    · simp only [K, h, ite_true]
      exact convex_singleton _
    · simp only [K, h]
      exact convex_lawsOn _
  have hcomp : IsCompact S := isCompact_univ_pi fun s => by
    by_cases h : D.model.terminal s = true
    · simp only [K, h, ite_true]
      exact isCompact_singleton
    · simp only [K, h]
      exact isCompact_lawsOn _
  -- the rule as a map on behaviours
  let F : (St → Ar → ℝ) → St → Ar → ℝ := fun p s => if D.model.terminal s then fun _ => 0 else
    fun a => (boltz (D.model.robotMenu s) (D.score b v (D.policy p) s)).toFinsupp a
  have hF : ∀ p, F p ∈ S := fun p s _ => by
    by_cases h : D.model.terminal s = true
    · simp only [K, F, h, ite_true]
      exact Set.mem_singleton _
    · have hs : D.model.terminal s = false := Bool.eq_false_iff.2 h
      simp only [K, F, h]
      exact boltz_mem (hD.wf.form.robotMenu_ok s hs).1 (hD.wf.form.robotMenu_ok s hs).2 _
  have hFe : ∀ p s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      F p s a = Real.exp (D.score b v (D.policy p) s a) / ((D.model.robotMenu s).map fun c =>
        Real.exp (D.score b v (D.policy p) s c)).sum := fun p s hs a ha => by
    have e : F p s a =
        (boltz (D.model.robotMenu s) (D.score b v (D.policy p) s)).toFinsupp a := by
      simp [F, hs]
    rw [e, boltz_apply (hD.wf.form.robotMenu_ok s hs).2 _ ha]
  have hS : ∀ p ∈ S, ∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s) :=
    fun p hp s hs => hK s hs ▸ hp s (Set.mem_univ _)
  have hFC : ∀ p ∈ C, (∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s)) →
      F p ∈ S ∩ C := fun p hp hl => ⟨hF p, h p hp hl _ (hFe p)⟩
  have hcont : Continuous fun p : ↥(S ∩ C) => F p.1 := by
    refine continuous_pi fun s => ?_
    by_cases h : D.model.terminal s = true
    · simp only [F, h, ite_true]
      exact continuous_const
    · have hs : D.model.terminal s = false := Bool.eq_false_iff.2 h
      simp only [F, h]
      refine continuous_pi fun a => continuous_boltz (hD.wf.form.robotMenu_ok s hs).1
        (hD.wf.form.robotMenu_ok s hs).2 (fun c _ => Proposal.score_cont hD hb hv hs c
          (fun p : ↥(S ∩ C) => p.1) (fun p s' hs' => hS p.1 p.2.1 s' hs') fun s' c => ?_) a
      exact (continuous_apply c).comp ((continuous_apply s').comp continuous_subtype_val)
  obtain ⟨p, hp⟩ := brouwer_fixed_point (S ∩ C) (hconv.inter hC) (hcomp.inter_right hC')
    ⟨F p₀, hFC p₀ h₀ h₀'⟩ ⟨fun p => ⟨F p.1, hFC p.1 p.2.2 (hS p.1 p.2.1)⟩, hcont.subtype_mk _⟩
  have hp' : F p.1 = p.1 := congrArg Subtype.val hp
  exact ⟨p.1, p.2.2, fun s hs => ⟨hS p.1 p.2.1 s hs, fun a ha =>
    (congrFun (congrFun hp' s) a).symm.trans (hFe p.1 s hs a ha)⟩⟩

/-- **Some behaviour follows the proposed rule**, for every version that is continuous in the
behaviour, in a model with finitely many states and robot actions.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `[Finite St]`, `[Finite Ar]`: finitely many states and robot actions
* `D`, `hD`: the data and their laws
* `b`, `hb`, `v`, `hv`: as in `obeys_exists_in`

The result is a behaviour that follows the rule. -/
theorem obeys_exists [Finite St] [Finite Ar] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {b : Strengths} (hb : Continuous b.power) {v : Versions St Ar} (hv : v.ContIn D) :
    ∃ p, D.Obeys b v p := by
  obtain ⟨p, -, hp⟩ := obeys_exists_in hD hb hv (C := Set.univ) convex_univ isClosed_univ
    (p₀ := fun s => (boltz (D.model.robotMenu s) fun _ => 0).toFinsupp) (Set.mem_univ _)
    (fun s hs => boltz_mem (hD.wf.form.robotMenu_ok s hs).1 (hD.wf.form.robotMenu_ok s hs).2 _)
    fun _ _ _ _ _ => Set.mem_univ _
  exact ⟨p, hp⟩

/-- **The user's formula with the project's measures has a solution**: long-term power is the
paper's metric with `ρ = 1`, what the overseer cannot prevent is the deficit, the references are the
robot's own values `L(s)` and `M(s)`, and the contribution to harm is one of the two readings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `[Finite St]`, `[Finite Ar]`: as in `obeys_exists`
* `D`, `hD`: the data and their laws
* `γh`, `ζ`, `ξ`, `γr`, `η`, `hγh`, `hζ`, `hγ`: the parameters of the paper's metric, with
  `0 ≤ γh`, `0 < ζ` and `0 ≤ γr`
* `κ`, `ε`, `hε`: the exponent and the floor of the deficit, `0 < ε`
* `α`, `bG`, `bL`, `bS`, `bR`: the five strengths, any real numbers
* `ρ`, `hρ`: the contribution to harm, one of the two readings

The result is a behaviour that follows the rule. -/
theorem own_obeys_exists [Finite St] [Finite Ar] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {γh ζ : ℝ} (hγh : 0 ≤ γh) (hζ : 0 < ζ) (ξ : ℝ) {γr : ℝ} (hγ : 0 ≤ γr) (η : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (α bG bL bS bR : ℝ) {ρ : (St → FinDist ℝ Ar) → St → Ar → ℝ}
    (hρ : ρ = D.harmLeast ∨ ρ = D.harmGiven) :
    ∃ p, D.Obeys ⟨α, bG, fun _ => bL, bS, bR⟩ ⟨paperLP γh ζ ξ γr η 1,
      D.refOwn (paperLP γh ζ ξ γr η 1), D.unprevented κ ε, D.unprevented κ ε, ρ⟩ p :=
  obeys_exists hD continuous_const
    (measures_cont hD (paperLP_cont hγh hζ ξ hγ η) rfl hε rfl rfl hρ)

end SafeAgents.Constrained
