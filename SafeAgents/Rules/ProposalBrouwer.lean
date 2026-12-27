import SafeAgents.Rules.FixedPoint
import SafeAgents.Rules.ProposalCont

/-!
# The proposed rule has a solution for every continuous version

In the formula of `SafeAgents/Rules/Proposal.lean` both references may be the robot's own values,
`r(s) = L(s)` and `m(s) = M(s)`. Then the present choice stands on both sides of the equation twice,
and the argument with one number of `SafeAgents/Rules/ProposalExists.lean` does not suffice.
Brouwer's fixed-point theorem does: the behaviours form a compact convex set, the scores are
continuous in the behaviour, and the rule sends every behaviour to a behaviour.

**`obeys_exists`**: with finitely many states, every version that is continuous in the behaviour has
a behaviour that follows the rule. **`own_obeys_exists`** says this for the
proposed formula with the project's measures. The theorem also covers references that read a fixed
start state (`refOwn_cont`). It says nothing on uniqueness. **`obeys_exists_in`** finds a solution
in a given set of behaviours that the rule does not leave; `Trial/Rules/ProposalExampleTwo.lean`
uses it to find two solutions of the proposed formula in one example.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ Θ A : Type}

/-- **Some behaviour in a given set follows the proposed rule**, if the rule never leads out of the
set. So one can look for several solutions, one in each of several sets.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `[Finite St]`: finitely many states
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
theorem obeys_exists_in [Finite St] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {b : Strengths} (hb : Continuous b.power) {v : Versions St Ar} (hv : v.ContIn D)
    {C : Set (St → Ar → ℝ)} (hC : Convex ℝ C) (hC' : IsClosed C) {p₀ : St → Ar → ℝ} (h₀ : p₀ ∈ C)
    (h₀' : ∀ s, D.model.terminal s = false → p₀ s ∈ lawsOn (D.model.robotMenu s))
    (h : ∀ p ∈ C, (∀ s, D.model.terminal s = false → p s ∈ lawsOn (D.model.robotMenu s)) →
      ∀ p' : St → Ar → ℝ, (∀ s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
        p' s a = Real.exp (D.score b v (D.policy p) s a) / ((D.model.robotMenu s).map fun c =>
          Real.exp (D.score b v (D.policy p) s c)).sum) → p' ∈ C) :
    ∃ p ∈ C, D.Obeys b v p := by
  let c : St → Prop := fun s => D.model.terminal s = false
  have hl : ∀ p ∈ behaviours c D.model.robotMenu, ∀ s, D.model.terminal s = false →
      p s ∈ lawsOn (D.model.robotMenu s) := fun p hp s hs => (hp s).1 hs
  -- the rule as a map on behaviours
  let F : (St → Ar → ℝ) → St → Ar → ℝ := fun p s => if D.model.terminal s = false then
    (boltz (D.model.robotMenu s) (D.score b v (D.policy p) s)).toFinsupp else 0
  have hFs : ∀ p s, D.model.terminal s = false →
      F p s = (boltz (D.model.robotMenu s) (D.score b v (D.policy p) s)).toFinsupp :=
    fun p s hs => ite_eq_left hs
  have hF : ∀ p, F p ∈ behaviours c D.model.robotMenu := fun p s => ⟨fun hs => by
    rw [hFs p s hs]
    exact boltz_mem (hD.wf.form.robotMenu_ok s hs).1 (hD.wf.form.robotMenu_ok s hs).2 _,
    fun hs => ite_eq_right hs⟩
  have hFe : ∀ p s, D.model.terminal s = false → ∀ a ∈ D.model.robotMenu s,
      F p s a = Real.exp (D.score b v (D.policy p) s a) / ((D.model.robotMenu s).map fun c =>
        Real.exp (D.score b v (D.policy p) s c)).sum := fun p s hs a ha => by
    rw [hFs p s hs, boltz_apply (hD.wf.form.robotMenu_ok s hs).2 _ ha]
  have hcont : Continuous fun p : ↥(behaviours c D.model.robotMenu ∩ C) => F p.1 := by
    refine continuous_pi fun s => ?_
    by_cases hs : D.model.terminal s = false
    · refine (continuous_pi fun a => continuous_boltz (hD.wf.form.robotMenu_ok s hs).1
        (hD.wf.form.robotMenu_ok s hs).2 (fun a _ => Proposal.score_cont hD hb hv hs a
          (fun p : ↥(behaviours c D.model.robotMenu ∩ C) => p.1) (fun p => hl p.1 p.2.1)
          fun s' a => ?_) a).congr fun p => (hFs p.1 s hs).symm
      exact (continuous_apply a).comp ((continuous_apply s').comp continuous_subtype_val)
    · exact continuous_const.congr fun p => (ite_eq_right hs).symm
  obtain ⟨p, hp⟩ := fixed_in_behaviours hC hC'
    (fun p => ⟨hF p.1, h p.1 p.2.2 (hl p.1 p.2.1) _ (hFe p.1)⟩) hcont
    ⟨hF p₀, h p₀ h₀ h₀' _ (hFe p₀)⟩
  exact ⟨p.1, p.2.2, fun s hs => ⟨hl p.1 p.2.1 s hs, fun a ha =>
    (congrFun (congrFun hp s) a).symm.trans (hFe p.1 s hs a ha)⟩⟩

/-- **Some behaviour follows the proposed rule**, for every version that is continuous in the
behaviour, in a model with finitely many states.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`: as in `Proposal`
* `[Finite St]`: finitely many states
* `D`, `hD`: the data and their laws
* `b`, `hb`, `v`, `hv`: as in `obeys_exists_in`

The result is a behaviour that follows the rule. -/
theorem obeys_exists [Finite St] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {b : Strengths} (hb : Continuous b.power) {v : Versions St Ar} (hv : v.ContIn D) :
    ∃ p, D.Obeys b v p := by
  obtain ⟨p, -, hp⟩ := obeys_exists_in hD hb hv (C := Set.univ) convex_univ isClosed_univ
    (p₀ := fun s => (boltz (D.model.robotMenu s) fun _ => 0).toFinsupp) (Set.mem_univ _)
    (fun s hs => boltz_mem (hD.wf.form.robotMenu_ok s hs).1 (hD.wf.form.robotMenu_ok s hs).2 _)
    fun _ _ _ _ _ => Set.mem_univ _
  exact ⟨p, hp⟩

/-- **The proposed formula with the project's measures has a solution**: long-term power is the
paper's metric with `ρ = 1`, what the overseer cannot prevent is the deficit, the references are the
robot's own values `L(s)` and `M(s)`, and the contribution to harm is one of the two readings.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `Θ`, `[Finite St]`: as in `obeys_exists`
* `D`, `hD`: the data and their laws
* `γh`, `ζ`, `ξ`, `γr`, `η`, `hγh`, `hζ`, `hγ`: the parameters of the paper's metric, with
  `0 ≤ γh`, `0 < ζ` and `0 ≤ γr`
* `κ`, `ε`, `hε`: the exponent and the floor of the deficit, `0 < ε`
* `α`, `bG`, `bL`, `bS`, `bR`: the five strengths, any real numbers
* `ρ`, `hρ`: the contribution to harm, one of the two readings

The result is a behaviour that follows the rule. -/
theorem own_obeys_exists [Finite St] {D : Proposal n St Ar Ah Γ Θ} (hD : D.Ok)
    {γh ζ : ℝ} (hγh : 0 ≤ γh) (hζ : 0 < ζ) (ξ : ℝ) {γr : ℝ} (hγ : 0 ≤ γr) (η : ℝ) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (α bG bL bS bR : ℝ) {ρ : (St → FinDist ℝ Ar) → St → Ar → ℝ}
    (hρ : ρ = D.harmLeast ∨ ρ = D.harmGiven) :
    ∃ p, D.Obeys ⟨α, bG, fun _ => bL, bS, bR⟩ ⟨paperLP γh ζ ξ γr η 1,
      D.refOwn (paperLP γh ζ ξ γr η 1), D.unprevented κ ε, D.unprevented κ ε, ρ⟩ p :=
  obeys_exists hD continuous_const
    (measures_cont hD (paperLP_cont hγh hζ ξ hγ η) rfl hε rfl rfl hρ)

end SafeAgents.Constrained
