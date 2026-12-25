import Trial.Rules.ReferenceWhole

/-!
# The paper's metric in whole models (trial)

`paperLP_fits`: the paper's long-term power with `ρ = 1` meets `LPFits`
(`Trial/Rules/ReferenceWhole.lean`), so every statement on whole models holds for it. The new part
is the exact locality `paperLP_reads`: at a state `L` reads the robot's choices at that state and at
states of lower rank, but not at other states of the same rank. `paperLP_local` asks the policies to
agree at all states of a rank below a bound.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- The capability at a state reads the robot's choices there and at states of lower rank.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `Whole`
* `M`: the model
* `π`, `π'`: two policies
* `hM`, `hM'`: both are admissible with `M`
* `γ`: the human's discount factor
* `s`: the state
* `h`: the policies agree at `s`
* `h'`: they agree at the states of lower rank
* `i`, `g`: the human and a listed goal
* `hg`: the goal is listed

The result is the equality of the two capabilities at `s`. -/
theorem paperC_reads {M : RoundModel n St Ar Ah Γ ℝ} {π π' : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (hM' : Adm (roundDomain ℝ) M π') (γ : ℝ) {s : St}
    (h : π s = π' s) (h' : ∀ s', M.rank s' < M.rank s → π s' = π' s') {i : Fin n} {g : Γ}
    (hg : g ∈ M.goals i) : (paperC γ).val M π i g s = (paperC γ).val M π' i g s := by
  by_cases ht : M.target g s = true
  · rw [paperC_target hM hg ht, paperC_target hM' hg ht]
  · have ht' : M.target g s = false := Bool.eq_false_iff.2 ht
    cases hte : M.terminal s
    · rw [paperC_step hM hg hte ht', paperC_step hM' hg hte ht', stepLaw_local M (M.cond i g) h]
      refine congrArg _ (FinDist.expect_congr _ _ _ fun y hy hy0 => ?_)
      exact paperC_local hM hM' γ h' hg y.1
        (RoundModel.stepLaw_rank_lt hM'.1 hM'.2 (hM'.1.cond_joint i g hg) hte ⟨y.2, hy, hy0⟩)
    · rw [paperC_terminal hte ht', paperC_terminal hte ht']

/-- **The paper's long-term power at `ρ = 1` at a state reads the robot's choices there and at
states of lower rank only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`, `M`, `π`, `π'`, `hM`, `hM'`, `s`, `h`, `h'`: as in `paperC_reads`
* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of the metric
* `hγ`: `0 ≤ γr`
* `who`: the counted humans
* `hwho`, `hne`: without repetitions, and not empty

The result is the equality of the two values at `s`. -/
theorem paperLP_reads {M : RoundModel n St Ar Ah Γ ℝ} {π π' : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (hM' : Adm (roundDomain ℝ) M π') (γh ζ ξ : ℝ) {γr : ℝ}
    (hγ : 0 ≤ γr) (η : ℝ) {who : List (Fin n)} (hwho : who.Nodup) (hne : who ≠ []) {s : St}
    (h : π s = π' s) (h' : ∀ s', M.rank s' < M.rank s → π s' = π' s') :
    (paperLP γh ζ ξ γr η 1).val M π who s = (paperLP γh ζ ξ γr η 1).val M π' who s := by
  have hI : ∀ i, (paperIP γh ζ).val M π i s = (paperIP γh ζ).val M π' i s := fun i =>
    congrArg (fun z => Real.logb 2 z) (congrArg List.sum (List.map_congr_left fun g hg =>
      congrArg (fun z : ℝ => z ^ ζ) (paperC_reads hM hM' γh h h' hg)))
  have hP : (paperPP γh ζ ξ).val M π who s = (paperPP γh ζ ξ).val M π' who s :=
    congrArg (fun z => -Real.logb 2 z) (congrArg List.sum (List.map_congr_left fun i _ =>
      congrArg (fun z : ℝ => (2 : ℝ) ^ (-(ξ * z))) (hI i)))
  have e : (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π who s)) =
      (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π' who s)) := by
    rw [paperLP_low hM γh ζ ξ hγ η hwho hne, paperLP_low hM' γh ζ ξ hγ η hwho hne, hP,
      stepLaw_local M M.joint h]
    cases hte : M.terminal s
    · have e1 : ((M.stepLaw π' M.joint s).expect fun s' =>
          (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π who s'))) =
          (M.stepLaw π' M.joint s).expect fun s' =>
            (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π' who s')) :=
        FinDist.expect_congr _ _ _ fun y hy hy0 => congrArg (fun z => (2 : ℝ) ^ (-z))
          (paperLP_local hM hM' γh ζ ξ hγ η h' hwho hne y.1
            (RoundModel.stepLaw_rank_lt hM'.1 hM'.2 hM'.1.joint_joint hte ⟨y.2, hy, hy0⟩))
      rw [e1]
    · rw [ite_eq_left rfl, ite_eq_left rfl]
  exact neg_inj.1 ((Real.rpow_right_inj two_pos (by norm_num)).1 e)

/-- **The paper's long-term power with `ρ = 1` meets `LPFits`.**

* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of the metric
* `hγh`: `0 ≤ γh`
* `hζ`: `0 < ζ`
* `hγ`: `0 ≤ γr`

The result is `LPFits (paperLP γh ζ ξ γr η 1)`. -/
theorem paperLP_fits {γh ζ : ℝ} (hγh : 0 ≤ γh) (hζ : 0 < ζ) (ξ : ℝ) {γr : ℝ} (hγ : 0 ≤ γr) (η : ℝ) :
    LPFits (paperLP γh ζ ξ γr η 1) where
  reads hM hM' _ hwho hne _ h h' := paperLP_reads hM hM' γh ζ ξ hγ η hwho hne h h'
  ok hM _ hwho hne q v _ hs := roundPoint_ok hM hγh hζ ξ hγ η hwho hne q v hs

end SafeAgents.Constrained
