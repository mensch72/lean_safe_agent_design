import Trial.Power.Axioms.PaperC
import Trial.Power.LPBellman

/-!
# The metric at later states does not read the choice at a state (trial)

Models of the Round domain are acyclic: every transition lowers a rank. So the paper's quantities at
a state read the robot's policy at that state and at states of lower rank only. This file proves it
for the two quantities that the rules of `Trial/Rules/ReferenceRound.lean` need, by induction in the
rank and the recursions of the quantities:

* `paperC_local`: the capability; `paperPP_local`: present aggregate power;
* `paperLP_low`: the recursion of long-term power at `ρ = 1` in the form
  `2^(−L(s)) = 2^(−η P(s)) + 1[s not terminal] γ_r E 2^(−L(s′))` (`paperLP_bellman` without the
  signs), and `paperLP_local`: long-term power.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- The step law at a state reads the policy at that state only.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans' actions
  and the goal labels (implicit)
* `M`: the model
* `π`, `π'`: two policies of the robot
* `ν`: the joint law of the humans
* `s`: a state at which the policies agree
* `h`: the policies agree at `s`

The result is the equality of the two step laws. -/
theorem stepLaw_local (M : RoundModel n St Ar Ah Γ ℝ) {π π' : St → FinDist ℝ Ar}
    (ν : St → FinDist ℝ (List Ah)) {s : St} (h : π s = π' s) :
    M.stepLaw π ν s = M.stepLaw π' ν s := by
  unfold RoundForm.stepLaw
  rw [h]

/-- **The paper's capability reads the policy at states of lower or equal rank only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `stepLaw_local`
* `M`: the model
* `π`, `π'`: two policies, admissible with `M`, that agree at the states of a rank below `N`
* `hM`: `M` lies in the Round domain, and `π` is a policy on its menus
* `hM'`: `π'` is a policy on the menus of `M` as well
* `γ`: the human's discount factor
* `N`: the bound of the rank
* `h`: the policies agree at the states of a rank below `N`
* `i`, `g`: the human and a listed goal
* `hg`: the goal is listed
* `s`: the state

The result is the equality of the capabilities at every state of a rank below `N`. -/
theorem paperC_local {M : RoundModel n St Ar Ah Γ ℝ} {π π' : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (hM' : Adm (roundDomain ℝ) M π') (γ : ℝ) {N : ℕ}
    (h : ∀ s, M.rank s < N → π s = π' s) {i : Fin n} {g : Γ} (hg : g ∈ M.goals i) (s : St) :
    M.rank s < N → (paperC γ).val M π i g s = (paperC γ).val M π' i g s := by
  induction hr : M.rank s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro hs
    by_cases ht : M.target g s = true
    · rw [paperC_target hM hg ht, paperC_target hM' hg ht]
    · have ht' : M.target g s = false := Bool.eq_false_iff.2 ht
      cases hte : M.terminal s
      · rw [paperC_step hM hg hte ht', paperC_step hM' hg hte ht',
          stepLaw_local M (M.cond i g) (h s (hr.trans_lt hs))]
        refine congrArg _ (FinDist.expect_congr _ _ _ fun y hy hy0 => ?_)
        have hlt : M.rank y.1 < M.rank s :=
          RoundModel.stepLaw_rank_lt hM'.1 hM'.2 (hM'.1.cond_joint i g hg) hte ⟨y.2, hy, hy0⟩
        exact ih (M.rank y.1) (hlt.trans_eq hr) y.1 rfl ((hlt.trans_eq hr).trans hs)
      · rw [paperC_terminal hte ht', paperC_terminal hte ht']

/-- **The paper's present aggregate power reads the policy at states of lower or equal rank only.**

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `stepLaw_local`
* `M`, `π`, `π'`, `hM`, `hM'`, `N`, `h`: as in `paperC_local`
* `γh`, `ζ`, `ξ`: the parameters of present aggregate power
* `who`: the counted humans
* `s`: a state of a rank below `N`
* `hs`: the rank of `s` is below `N`

The result is the equality of the two values at `s`. -/
theorem paperPP_local {M : RoundModel n St Ar Ah Γ ℝ} {π π' : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (hM' : Adm (roundDomain ℝ) M π') (γh ζ ξ : ℝ) {N : ℕ}
    (h : ∀ s, M.rank s < N → π s = π' s) (who : List (Fin n)) {s : St} (hs : M.rank s < N) :
    (paperPP γh ζ ξ).val M π who s = (paperPP γh ζ ξ).val M π' who s := by
  have hI : ∀ i, (paperIP γh ζ).val M π i s = (paperIP γh ζ).val M π' i s := fun i =>
    congrArg (fun z => Real.logb 2 z) (congrArg List.sum (List.map_congr_left fun g hg =>
      congrArg (fun z : ℝ => z ^ ζ) (paperC_local hM hM' γh h hg s hs)))
  exact congrArg (fun z => -Real.logb 2 z) (congrArg List.sum (List.map_congr_left fun i _ =>
    congrArg (fun z : ℝ => (2 : ℝ) ^ (-(ξ * z))) (hI i)))

/-- **The recursion of the paper's long-term power at `ρ = 1`**, without the signs of
`paperLP_bellman`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `stepLaw_local`
* `M`, `π`: the model and the robot's policy, admissible
* `hM`: `M` lies in the Round domain, and `π` is a policy on its menus
* `γh`, `ζ`, `ξ`, `η`: the parameters of the metric
* `γr`: the robot's discount factor, not negative
* `hγ`: `0 ≤ γr`
* `who`: the counted humans, without repetitions and not empty
* `hwho`: no human is counted twice
* `hne`: at least one human is counted
* `s`: the state

The result is `2^(−L(s)) = 2^(−η P(s)) + 1[s not terminal] γ_r E 2^(−L(s′))`. -/
theorem paperLP_low {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (γh ζ ξ : ℝ) {γr : ℝ} (hγ : 0 ≤ γr) (η : ℝ)
    {who : List (Fin n)} (hwho : who.Nodup) (hne : who ≠ []) (s : St) :
    (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π who s)) =
      (2 : ℝ) ^ (-(η * (paperPP γh ζ ξ).val M π who s)) + (if M.terminal s then 0 else
        γr * (M.stepLaw π M.joint s).expect fun s' =>
          (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π who s'))) := by
  have h := paperLP_bellman (𝒟 := roundDomain ℝ) (fun _ _ _ _ _ _ h => h) γh ζ ξ hγ η hM hwho hne s
  cases hs : M.terminal s
  · rw [hs] at h
    have e : ((M.stepLaw π M.joint s).expect fun s' =>
        -((2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π who s')))) =
        -1 * (M.stepLaw π M.joint s).expect fun s' =>
          (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π who s')) := by
      rw [← FinDist.expect_const_mul]
      exact congrArg _ (funext fun s' => (neg_one_mul _).symm)
    simp only [Bool.false_eq_true, ite_false] at h ⊢
    rw [e] at h
    linarith
  · rw [hs] at h
    simp only [ite_true] at h ⊢
    linarith

/-- Two functions with the same recursion at the states of a rank below `N` agree there.

* `St`: the states
* `rank`, `term`: the rank and the terminal states
* `d`, `d'`: two step laws that agree at the states of a rank below `N`; at a state that is not
  terminal the second one charges states of lower rank only
* `c`, `c'`: two present terms that agree there
* `L`, `L'`: two functions with `2^(−L s) = c s + 1[s not terminal] γ_r E 2^(−L s′)` for their data
* `γr`: the discount factor
* `N`: the bound of the rank
* `hL`: the recursion of `L`
* `hL'`: the recursion of `L'`
* `hc`: the present terms agree at the states of a rank below `N`
* `hd`: the step laws agree at these states
* `hr`: at a state that is not terminal `d'` charges states of lower rank only
* `s`: a state

The result is `L s = L' s` if the rank of `s` is below `N`. -/
theorem eq_of_low_rec {rank : St → ℕ} {term : St → Bool} {d d' : St → FinDist ℝ St}
    {c c' L L' : St → ℝ} {γr : ℝ} {N : ℕ}
    (hL : ∀ s, (2 : ℝ) ^ (-(L s)) =
      c s + (if term s then 0 else γr * (d s).expect fun s' => (2 : ℝ) ^ (-(L s'))))
    (hL' : ∀ s, (2 : ℝ) ^ (-(L' s)) =
      c' s + (if term s then 0 else γr * (d' s).expect fun s' => (2 : ℝ) ^ (-(L' s'))))
    (hc : ∀ s, rank s < N → c s = c' s) (hd : ∀ s, rank s < N → d s = d' s)
    (hr : ∀ s, term s = false → ∀ y, (d' s).Charges y → rank y < rank s) (s : St) :
    rank s < N → L s = L' s := by
  induction hm : rank s using Nat.strong_induction_on generalizing s with
  | _ m ih =>
    intro hs
    have hs' : rank s < N := hm.trans_lt hs
    have e : (2 : ℝ) ^ (-(L s)) = (2 : ℝ) ^ (-(L' s)) := by
      rw [hL s, hL' s, hc s hs', hd s hs']
      cases hte : term s
      · have e1 : ((d' s).expect fun s' => (2 : ℝ) ^ (-(L s'))) =
            (d' s).expect fun s' => (2 : ℝ) ^ (-(L' s')) := by
          refine FinDist.expect_congr _ _ _ fun y hy hy0 => ?_
          have hlt : rank y.1 < rank s := hr s hte y.1 ⟨y.2, hy, hy0⟩
          exact congrArg (fun z => (2 : ℝ) ^ (-z))
            (ih (rank y.1) (hlt.trans_eq hm) y.1 rfl ((hlt.trans_eq hm).trans hs))
        rw [e1]
      · rw [ite_eq_left rfl, ite_eq_left rfl]
    exact neg_inj.1 ((Real.rpow_right_inj two_pos (by norm_num)).1 e)

/-- **The paper's long-term power at `ρ = 1` reads the policy at states of lower or equal rank
only**, so that at later states it does not depend on the choice at the present one.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `stepLaw_local`
* `M`, `π`, `π'`, `hM`, `hM'`, `N`, `h`: as in `paperC_local`
* `γh`, `ζ`, `ξ`, `γr`, `hγ`, `η`, `who`, `hwho`, `hne`: as in `paperLP_low`
* `s`: the state
* `hs`: the rank of `s` is below `N`

The result is the equality of the two values at every state of a rank below `N`. -/
theorem paperLP_local {M : RoundModel n St Ar Ah Γ ℝ} {π π' : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (hM' : Adm (roundDomain ℝ) M π') (γh ζ ξ : ℝ) {γr : ℝ}
    (hγ : 0 ≤ γr) (η : ℝ) {N : ℕ} (h : ∀ s, M.rank s < N → π s = π' s) {who : List (Fin n)}
    (hwho : who.Nodup) (hne : who ≠ []) (s : St) (hs : M.rank s < N) :
    (paperLP γh ζ ξ γr η 1).val M π who s = (paperLP γh ζ ξ γr η 1).val M π' who s :=
  eq_of_low_rec (paperLP_low hM γh ζ ξ hγ η hwho hne) (paperLP_low hM' γh ζ ξ hγ η hwho hne)
    (fun _ ht => congrArg (fun z => (2 : ℝ) ^ (-(η * z))) (paperPP_local hM hM' γh ζ ξ h who ht))
    (fun s ht => stepLaw_local M M.joint (h s ht))
    (fun _ ht _ hy => RoundModel.stepLaw_rank_lt hM'.1 hM'.2 hM'.1.joint_joint ht hy) s hs

end SafeAgents.Constrained
