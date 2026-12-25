import Trial.Rules.ReferenceWholeLP

/-!
# Long-term power depends continuously on the whole behaviour (trial)

A family of behaviours `p x` of the robot in one model, with a parameter `x`, for example the number
that the rule reads off the start state (`Trial/Rules/ReferenceStart.lean`).

* `LPCont L`: if the choices at a state and at the states of lower rank depend continuously on the
  parameter, then so does the long-term power at that state;
* **`paperLP_cont`**: the paper's metric with `ρ = 1` has this property, by induction in the rank;
* `lp_bounded`: it follows that the long-term power at a state is bounded over all behaviours,
  because the behaviours form a compact set.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. The definition is for
review.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ X : Type}

/-- An expectation is continuous in a parameter if the values at the charged points are.

* `β`, `X`: the points and the parameters
* `[TopologicalSpace X]`: the topology of the parameters
* `d`: a weighted list
* `f`: a function of the point, for each parameter
* `h`: at every charged point it is continuous in the parameter

The result is the continuity of `x ↦ E f_x`. -/
theorem continuous_expect {β : Type} [TopologicalSpace X] (d : FinDist ℝ β) {f : X → β → ℝ}
    (h : ∀ y, d.Charges y → Continuous fun x => f x y) : Continuous fun x => d.expect (f x) := by
  show Continuous fun x => (d.entries.map fun y => y.2 • f x y.1).sum
  refine continuous_list_sum _ fun y hy => ?_
  by_cases h0 : y.2 = 0
  · simp only [h0, zero_smul]
    exact continuous_const
  · exact (h y.1 ⟨y.2, hy, h0⟩).const_smul y.2

/-- The expectation over the next state under a behaviour, action by action.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `W`, `p`: the situation and the behaviour
* `ν`: a joint law of the humans
* `s`: a state that is not terminal
* `hs`: the state is not terminal
* `f`: a function of the next state

The result is `E f(s′) = Σ_a p(s, a) E[f(s′) ∣ s, a]`. -/
theorem expect_policy (W : Whole n St Ar Ah Γ) (p : St → Ar → ℝ) (ν : St → FinDist ℝ (List Ah))
    {s : St} (hs : W.model.terminal s = false) (f : St → ℝ) :
    (W.model.stepLaw (W.policy p) ν s).expect f =
      ((W.model.robotMenu s).map fun a => p s a * (nextLaw W.model ν s a).expect f).sum := by
  have e : W.policy p s = FinDist.ofFn (W.model.robotMenu s) (p s) := by simp [Whole.policy, hs]
  show ((W.policy p s).bind fun a => nextLaw W.model ν s a).expect f = _
  rw [e, FinDist.expect_bind]
  show (((W.model.robotMenu s).map fun a => (a, p s a)).map fun x =>
    x.2 • (nextLaw W.model ν s x.1).expect f).sum = _
  rw [List.map_map]
  rfl

/-- **Long-term power depends continuously on the choices** at a state and at the states of lower
rank, for every family of behaviours with a parameter.

* `L`: the object of long-term power

The result is a proposition. -/
def LPCont (L : RoundLPObject ℝ) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {n : ℕ} {St Ar Ah Γ : Type} (W : Whole n St Ar Ah Γ),
    W.model.WF → W.who.Nodup → W.who ≠ [] → ∀ p : X → St → Ar → ℝ, (∀ x, W.Behaviour (p x)) →
    ∀ s, (∀ s', W.model.rank s' < W.model.rank s ∨ s' = s → W.model.terminal s' = false →
      ∀ a, Continuous fun x => p x s' a) →
    Continuous fun x => L.val W.model (W.policy (p x)) W.who s

/-- The capability depends continuously on the choices at a state and at states of lower rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `X`, `[TopologicalSpace X]`: the parameters and their topology
* `W`: the situation, whose model lies in the Round domain
* `hW`: that hypothesis
* `γh`: the human's discount factor
* `p`: a behaviour for each parameter
* `hp`: each of them is a behaviour
* `i`, `g`: the human and a listed goal
* `hg`: the goal is listed
* `s`: the state; the unnamed hypothesis after it says that the choices there and at states of lower
  rank are continuous in the parameter

The result is the continuity of the capability at `s` in the parameter. -/
theorem paperC_cont [TopologicalSpace X] {W : Whole n St Ar Ah Γ} (hW : W.model.WF) (γh : ℝ)
    {p : X → St → Ar → ℝ} (hp : ∀ x, W.Behaviour (p x)) {i : Fin n} {g : Γ}
    (hg : g ∈ W.model.goals i) (s : St) :
    (∀ s', W.model.rank s' < W.model.rank s ∨ s' = s → W.model.terminal s' = false →
      ∀ a, Continuous fun x => p x s' a) →
    Continuous fun x => (paperC γh).val W.model (W.policy (p x)) i g s := by
  induction hr : W.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    intro hc
    have hA := fun x => Whole.policy_adm hW (hp x)
    by_cases ht : W.model.target g s = true
    · exact continuous_const.congr fun x => (paperC_target (hA x) hg ht).symm
    · have ht' : W.model.target g s = false := Bool.eq_false_iff.2 ht
      cases hte : W.model.terminal s
      · refine Continuous.congr ?_ fun x => ((paperC_step (hA x) hg hte ht').trans
          (congrArg (fun z => γh * z) (expect_policy W (p x) (W.model.cond i g) hte _))).symm
        refine continuous_const.mul (continuous_list_sum _ fun a ha =>
          (hc s (Or.inr rfl) hte a).mul (continuous_expect _ fun y hy => ?_))
        have hlt := nextLaw_rank_lt hW (hW.cond_joint i g hg) hte ha hy
        exact ih _ hlt y rfl fun s' hs' => hc s' (Or.inl (hs'.elim (fun h => h.trans hlt)
          fun h => h ▸ hlt))
      · exact continuous_const.congr fun x => (paperC_terminal hte ht').symm

/-- **The paper's metric with `ρ = 1` depends continuously on the whole behaviour.**

* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of the metric
* `hγh`: `0 ≤ γh`
* `hζ`: `0 < ζ`
* `hγ`: `0 ≤ γr`

The result is `LPCont (paperLP γh ζ ξ γr η 1)`. -/
theorem paperLP_cont {γh ζ : ℝ} (hγh : 0 ≤ γh) (hζ : 0 < ζ) (ξ : ℝ) {γr : ℝ} (hγ : 0 ≤ γr) (η : ℝ) :
    LPCont (paperLP γh ζ ξ γr η 1) := by
  intro X _ n St Ar Ah Γ W hW hwho hne p hp s
  induction hr : W.model.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    intro hc
    have hA := fun x => Whole.policy_adm hW (hp x)
    -- individual power
    have hX : ∀ i, Continuous fun x => ((W.model.goals i).map fun g =>
        (paperC γh).val W.model (W.policy (p x)) i g s ^ ζ).sum := fun i =>
      continuous_list_sum _ fun g hg =>
        (paperC_cont hW γh hp hg s hc).rpow_const fun _ => Or.inr hζ.le
    have hX1 : ∀ i x, 1 ≤ ((W.model.goals i).map fun g =>
        (paperC γh).val W.model (W.policy (p x)) i g s ^ ζ).sum := by
      intro i x
      obtain ⟨g, hg, ht⟩ := hW.coverage i s
      have h1 : (paperC γh).val W.model (W.policy (p x)) i g s ^ ζ = 1 := by
        rw [paperC_target (hA x) hg ht, Real.one_rpow]
      rw [← h1]
      refine List.single_le_sum (fun y hy => ?_) _ (List.mem_map.2 ⟨g, hg, rfl⟩)
      obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hy
      exact Real.rpow_nonneg (paperC_nonneg (hA x) hg' hγh s) ζ
    have hI : ∀ i, Continuous fun x => (paperIP γh ζ).val W.model (W.policy (p x)) i s := fun i =>
      (hX i).logb fun x => (one_pos.trans_le (hX1 i x)).ne'
    -- present aggregate power
    have hY : Continuous fun x => (W.who.map fun i =>
        (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val W.model (W.policy (p x)) i s))).sum :=
      continuous_list_sum _ fun i _ =>
        (Real.continuous_const_rpow two_ne_zero).comp (continuous_const.mul (hI i)).neg
    have hY0 : ∀ x, 0 < (W.who.map fun i =>
        (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val W.model (W.policy (p x)) i s))).sum := fun x => by
      refine List.sum_pos _ (fun y hy => ?_) fun h => hne (List.map_eq_nil_iff.1 h)
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      exact Real.rpow_pos_of_pos two_pos _
    have hP : Continuous fun x => (paperPP γh ζ ξ).val W.model (W.policy (p x)) W.who s :=
      (hY.logb fun x => (hY0 x).ne').neg
    -- long-term power
    have hF : Continuous fun x => if W.model.terminal s then (0 : ℝ) else
        γr * (W.model.stepLaw (W.policy (p x)) W.model.joint s).expect fun s' =>
          (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val W.model (W.policy (p x)) W.who s')) := by
      cases hte : W.model.terminal s
      · simp only [Bool.false_eq_true, ite_false]
        refine Continuous.congr ?_ fun x => (congrArg (fun z => γr * z)
          (expect_policy W (p x) W.model.joint hte _)).symm
        refine continuous_const.mul (continuous_list_sum _ fun a ha =>
          (hc s (Or.inr rfl) hte a).mul (continuous_expect _ fun y hy => ?_))
        have hlt := nextLaw_rank_lt hW hW.joint_joint hte ha hy
        exact (Real.continuous_const_rpow two_ne_zero).comp (ih _ hlt y rfl fun s' hs' =>
          hc s' (Or.inl (hs'.elim (fun h => h.trans hlt) fun h => h ▸ hlt))).neg
      · simp only [ite_true]
        exact continuous_const
    have hG : Continuous fun x =>
        (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val W.model (W.policy (p x)) W.who s)) := by
      refine Continuous.congr ?_ fun x => (paperLP_low (hA x) γh ζ ξ hγ η hwho hne s).symm
      exact ((Real.continuous_const_rpow two_ne_zero).comp (continuous_const.mul hP).neg).add hF
    have hL : Continuous fun x => -Real.logb 2
        ((2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val W.model (W.policy (p x)) W.who s))) :=
      (hG.logb fun x => (Real.rpow_pos_of_pos two_pos _).ne').neg
    refine hL.congr fun x => ?_
    rw [Real.logb_rpow two_pos (by norm_num), neg_neg]

/-- **The long-term power at a state is bounded over all behaviours**, for every object that
depends continuously on the behaviour.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `L`: the object of long-term power
* `hL`: `LPCont L`
* `W`: the situation: its model lies in the Round domain, and the counted humans are listed without
  repetitions, at least one of them
* `hW`, `hwho`, `hne`: these hypotheses
* `s`: the state

The result is a number `B` with `|L(s)| ≤ B` under every behaviour. -/
theorem lp_bounded {L : RoundLPObject ℝ} (hL : LPCont L) {W : Whole n St Ar Ah Γ}
    (hW : W.model.WF) (hwho : W.who.Nodup) (hne : W.who ≠ []) (s : St) :
    ∃ B : ℝ, ∀ p, W.Behaviour p → |L.val W.model (W.policy p) W.who s| ≤ B := by
  let K : St → Set (Ar → ℝ) := fun s =>
    if W.model.terminal s then {fun _ => 0} else lawsOn (W.model.robotMenu s)
  have hK : ∀ s, IsCompact (K s) := fun s => by
    by_cases h : W.model.terminal s = true
    · simp only [K, h, ite_true]
      exact isCompact_singleton
    · simp only [K, h]
      exact isCompact_lawsOn _
  have hc : IsCompact (Set.pi Set.univ K) := isCompact_univ_pi hK
  let Y := {p : St → Ar → ℝ // p ∈ Set.pi Set.univ K}
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hc
  have hY : ∀ y : Y, W.Behaviour y.1 := fun y s hs => by
    have h := y.2 s (Set.mem_univ s)
    simpa only [K, hs, Bool.false_eq_true, ite_false] using h
  have hcont : Continuous fun y : Y => L.val W.model (W.policy y.1) W.who s :=
    hL W hW hwho hne (fun y : Y => y.1) hY s fun s' _ _ a =>
      (continuous_apply a).comp ((continuous_apply s').comp continuous_subtype_val)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨B, fun p hp => ?_⟩
  have hm : (fun s => if W.model.terminal s then fun _ => 0 else p s) ∈ Set.pi Set.univ K :=
    fun s _ => by
      by_cases h : W.model.terminal s = true
      · simp only [K, h, ite_true]
        exact Set.mem_singleton _
      · simp only [K, h]
        exact hp s (Bool.eq_false_iff.2 h)
  have e : W.policy (fun s => if W.model.terminal s then fun _ => 0 else p s) = W.policy p := by
    funext s'
    unfold Whole.policy
    by_cases h : W.model.terminal s' = true <;> simp [h]
  have h := hB ⟨_, hm⟩ (Set.mem_univ _)
  rw [Real.norm_eq_abs] at h
  exact e ▸ h

end SafeAgents.Constrained
