import Trial.Rules.ReferenceWholeVersions

/-!
# States at which the robot's action has no effect (trial)

`Idle M s`: at the state `s` the transition kernel does not read the robot's action. Then the
quantities at `s` do not depend on the robot's choice there.

* `paperLP_agree`: if two policies agree, or the robot is idle, at a state and at all states of
  lower rank, then the paper's long-term power (`ρ = 1`) at the state is the same under both;
* `follows_update_top`: at a state that no other state has below it, a behaviour that follows a rule
  can be changed to any other law that the rule allows there.

These are the tools for the examples in whole models, `Trial/Rules/ReferenceStartDoor.lean`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- **The robot is idle at a state**: the next state does not depend on its action.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `M`: the model
* `s`: the state

The result is a proposition. -/
def Idle (M : RoundModel n St Ar Ah Γ ℝ) (s : St) : Prop :=
  ∀ a ∈ M.robotMenu s, ∀ a' ∈ M.robotMenu s, M.trans s a = M.trans s a'

/-- The expectation over the next state is the same under two policies that agree at a state, or if
the robot is idle there.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `M`: the model
* `hM`: it lies in the Round domain
* `π`, `π'`: two policies
* `hπ`, `hπ'`: both are policies on the menus
* `ν`: a joint law of the humans
* `s`: a state that is not terminal
* `hs`: the state is not terminal
* `h`: the policies agree at `s`, or the robot is idle there
* `f`: a function of the next state

The result is the equality of the two expectations. -/
theorem expect_agree {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {π π' : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu π) (hπ' : IsPolicy M.robotMenu π') (ν : St → FinDist ℝ (List Ah))
    {s : St} (hs : M.terminal s = false) (h : π s = π' s ∨ Idle M s) (f : St → ℝ) :
    (M.stepLaw π ν s).expect f = (M.stepLaw π' ν s).expect f := by
  rcases h with h | h
  · rw [stepLaw_local M ν h]
  · obtain ⟨hne, -⟩ := hM.form.robotMenu_ok s hs
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hne
    have key : ∀ {ρ : St → FinDist ℝ Ar}, IsPolicy M.robotMenu ρ →
        (M.stepLaw ρ ν s).expect f = (nextLaw M ν s a).expect f := by
      intro ρ hρ
      have e1 : (M.stepLaw ρ ν s).expect f = (ρ s).expect fun b => (nextLaw M ν s b).expect f :=
        FinDist.expect_bind _ _ _
      have e2 : ((ρ s).expect fun b => (nextLaw M ν s b).expect f) =
          (ρ s).expect fun _ => (nextLaw M ν s a).expect f :=
        FinDist.expect_congr _ _ _ fun y hy hy0 => by
          have hb := (hρ s).1 y.1 ⟨y.2, hy, hy0⟩
          unfold nextLaw
          rw [h y.1 hb a ha]
      have e3 : ((ρ s).expect fun _ => (nextLaw M ν s a).expect f) =
          ((ρ s).entries.map Prod.snd).sum * (nextLaw M ν s a).expect f := by
        show ((ρ s).entries.map fun y => y.2 • (nextLaw M ν s a).expect f).sum = _
        exact List.sum_map_mul_right _ _ _
      have e4 : ((ρ s).entries.map Prod.snd).sum = 1 := ((hρ s).2 hne).2
      rw [e1, e2, e3, e4, one_mul]
    rw [key hπ, key hπ']

/-- The capability is the same under two policies that agree at a state and at all states of lower
rank, wherever the robot is not idle.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `M`: the model
* `π`, `π'`: two policies
* `hM`, `hM'`: both are admissible with `M`
* `γ`: the human's discount factor
* `i`, `g`: the human and a listed goal
* `hg`: the goal is listed
* `s`: the state; the unnamed hypothesis after it says that the policies agree, or the robot is
  idle, at `s` and at the states of lower rank that are not terminal

The result is the equality of the two capabilities at `s`. -/
theorem paperC_agree {M : RoundModel n St Ar Ah Γ ℝ} {π π' : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (hM' : Adm (roundDomain ℝ) M π') (γ : ℝ) {i : Fin n} {g : Γ}
    (hg : g ∈ M.goals i) (s : St) :
    (∀ s', M.rank s' < M.rank s ∨ s' = s → M.terminal s' = false → π s' = π' s' ∨ Idle M s') →
    (paperC γ).val M π i g s = (paperC γ).val M π' i g s := by
  induction hr : M.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    intro h
    by_cases ht : M.target g s = true
    · rw [paperC_target hM hg ht, paperC_target hM' hg ht]
    · have ht' : M.target g s = false := Bool.eq_false_iff.2 ht
      cases hte : M.terminal s
      · rw [paperC_step hM hg hte ht', paperC_step hM' hg hte ht',
          expect_agree hM.1 hM.2 hM'.2 _ hte (h s (Or.inr rfl) hte)]
        refine congrArg _ (FinDist.expect_congr _ _ _ fun y hy hy0 => ?_)
        have hlt : M.rank y.1 < M.rank s :=
          RoundModel.stepLaw_rank_lt hM'.1 hM'.2 (hM'.1.cond_joint i g hg) hte ⟨y.2, hy, hy0⟩
        exact ih _ hlt y.1 rfl fun s' hs' => h s' (Or.inl (hs'.elim (fun e => e.trans hlt)
          fun e => e ▸ hlt))
      · rw [paperC_terminal hte ht', paperC_terminal hte ht']

/-- **The paper's long-term power at `ρ = 1` does not read choices without effect.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `π`, `π'`, `hM`, `hM'`: as in `paperC_agree`
* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of the metric
* `hγ`: `0 ≤ γr`
* `who`: the counted humans
* `hwho`, `hne`: without repetitions, and not empty
* `s`: the state; the unnamed hypothesis after it is that of `paperC_agree`

The result is the equality of the two values at `s`. -/
theorem paperLP_agree {M : RoundModel n St Ar Ah Γ ℝ} {π π' : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (hM' : Adm (roundDomain ℝ) M π') (γh ζ ξ : ℝ) {γr : ℝ}
    (hγ : 0 ≤ γr) (η : ℝ) {who : List (Fin n)} (hwho : who.Nodup) (hne : who ≠ []) (s : St) :
    (∀ s', M.rank s' < M.rank s ∨ s' = s → M.terminal s' = false → π s' = π' s' ∨ Idle M s') →
    (paperLP γh ζ ξ γr η 1).val M π who s = (paperLP γh ζ ξ γr η 1).val M π' who s := by
  induction hr : M.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    subst hr
    intro h
    have hI : ∀ i, (paperIP γh ζ).val M π i s = (paperIP γh ζ).val M π' i s := fun i =>
      congrArg (fun z => Real.logb 2 z) (congrArg List.sum (List.map_congr_left fun g hg =>
        congrArg (fun z : ℝ => z ^ ζ) (paperC_agree hM hM' γh hg s h)))
    have hP : (paperPP γh ζ ξ).val M π who s = (paperPP γh ζ ξ).val M π' who s :=
      congrArg (fun z => -Real.logb 2 z) (congrArg List.sum (List.map_congr_left fun i _ =>
        congrArg (fun z : ℝ => (2 : ℝ) ^ (-(ξ * z))) (hI i)))
    have e : (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π who s)) =
        (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π' who s)) := by
      rw [paperLP_low hM γh ζ ξ hγ η hwho hne, paperLP_low hM' γh ζ ξ hγ η hwho hne, hP]
      cases hte : M.terminal s
      · have e1 : ((M.stepLaw π' M.joint s).expect fun s' =>
            (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π who s'))) =
            (M.stepLaw π' M.joint s).expect fun s' =>
              (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π' who s')) := by
          refine FinDist.expect_congr _ _ _ fun y hy hy0 => ?_
          have hlt : M.rank y.1 < M.rank s :=
            RoundModel.stepLaw_rank_lt hM'.1 hM'.2 hM'.1.joint_joint hte ⟨y.2, hy, hy0⟩
          exact congrArg (fun z => (2 : ℝ) ^ (-z)) (ih _ hlt y.1 rfl fun s' hs' =>
            h s' (Or.inl (hs'.elim (fun e => e.trans hlt) fun e => e ▸ hlt)))
        rw [expect_agree hM.1 hM.2 hM'.2 _ hte (h s (Or.inr rfl) hte), e1]
      · rw [ite_eq_left rfl, ite_eq_left rfl]
    exact neg_inj.1 ((Real.rpow_right_inj two_pos (by norm_num)).1 e)

/-- **At a state above all others any allowed law can be put in.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `[DecidableEq St]`: as in `Whole.point`
* `L`: the object of long-term power
* `hL`: `LPFits L`
* `W`: the situation
* `hW`: its laws
* `T`: a regular rule
* `hT`: it is regular
* `p`: a behaviour that follows it
* `hp`: that hypothesis
* `s₀`: a state that is not terminal and has a rank that is not below the rank of any other state
  that is not terminal
* `hs`, `htop`: these hypotheses
* `r`, `x`: a reference and a law that the rule allows at `s₀`
* `hx`: that hypothesis

The result is that the behaviour with the law `x` at `s₀` follows the rule. -/
theorem follows_update_top [DecidableEq St] {L : RoundLPObject ℝ} (hL : LPFits L)
    {W : Whole n St Ar Ah Γ} (hW : W.Ok) {T : RuleAt Ar} (hT : T.Regular) {p : St → Ar → ℝ}
    (hp : Follows T L W p) {s₀ : St} (hs : W.model.terminal s₀ = false)
    (htop : ∀ s, W.model.terminal s = false → ¬ W.model.rank s₀ < W.model.rank s) {r : ℝ}
    {x : Ar → ℝ} (hx : T (W.point L p s₀) r x) : Follows T L W (Function.update p s₀ x) := by
  have hok := point_ok hL hW hp.1 hs
  have hB : W.Behaviour (Function.update p s₀ x) := fun s h => by
    by_cases e : s = s₀
    · subst e
      rw [Function.update_self]
      exact hT.law _ hok r x hx
    · rw [Function.update_of_ne e]
      exact hp.1 s h
  have hsame : ∀ s, W.model.terminal s = false →
      (W.point L p s).Same (W.point L (Function.update p s₀ x) s) := fun s h =>
    point_same hL hW hp.1 hB h fun s' hs' _ => (Function.update_of_ne (fun e => by
      rw [e] at hs'
      exact htop s h hs') _ _).symm
  refine ⟨hB, fun s h => ?_⟩
  by_cases e : s = s₀
  · subst e
    rw [Function.update_self]
    exact ⟨r, hT.reads _ _ hok (hsame s h) r x hx⟩
  · rw [Function.update_of_ne e]
    obtain ⟨r', hr'⟩ := hp.2 s h
    exact ⟨r', hT.reads _ _ (point_ok hL hW hp.1 h) (hsame s h) r' _ hr'⟩

end SafeAgents.Constrained
