import Trial.Rules.VersionsEndless

/-!
# The proposed rule where situations recur: the utility and the present goal are determined

`Trial/Rules/VersionsEndless.lean` states the recursions for the utility that the principal will
still get and for the discounted chance that they attain a goal, on a finite set of situations that
a play does not leave. Here it is proved that each has exactly one solution for every policy of the
robot, and that the solution depends continuously on the policy, if time goes on in the forecasts
(`HierProposal.Fades`).

* `utility_exists`, `utility_unique`, `utility_continuous`: for the utility of one type.
* `attain_exists`, `attain_unique`, `attain_continuous`: for one goal.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

variable {D : HierProposal H A Ar B Γ Θ ι St} {F : Finset (Sit ι St)}

/-! ### Utility -/

/-- **The part of the recursion for the utility that is given**: 0 at a hand-over, the given utility
at the edge, and the mean discounted gain where the robot chooses.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `θ`: the type
* `p`: the policy
* `s`: the situation

The result is a number. -/
noncomputable def utilityGiven (D : HierProposal H A Ar B Γ Θ ι St) (θ : Θ)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  match D.hier.base.hand s with
  | some _ => 0
  | none => if D.hier.base.atEdge s = true then D.edgeGain θ s else
      meanAct (D.hier.base.menuAt s) (p s) fun a => OpenHier.mean (fun i x => D.given θ i x a)
        (fun d s' => expFactor D.rate d * D.gain θ s') s

/-- The step is the given part plus the linear part.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `θ`, `p`, `U`, `s`: the type, the policy, the values from the next situations on, the situation

The result is an equation. -/
theorem utilityStep_eq (θ : Θ) (p : Sit ι St → Ar → ℝ) (U : Sit ι St → ℝ) (s : Sit ι St) :
    D.utilityStep θ p U s = D.utilityGiven θ p s +
      D.hier.discStep (fun a f s => OpenHier.mean (fun i x => D.given θ i x a)
        (fun d s' => expFactor D.rate d * f s') s) p U s := by
  unfold utilityStep utilityGiven OpenHier.discStep
  cases D.hier.base.hand s with
  | some μ => exact (zero_add _).symm
  | none =>
    cases D.hier.base.atEdge s with
    | true => exact (add_zero _).symm
    | false =>
      simp only [Bool.false_eq_true, ite_false, meanAct]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_add]
      refine congrArg _ ?_
      have h := OpenHier.mean_lin (fun i x => D.given θ i x a) 1
        (fun d s' => expFactor D.rate d * D.gain θ s') (fun d s' => expFactor D.rate d * U s') s
      rw [one_mul] at h
      rw [← h]
      refine congrArg (fun k => OpenHier.mean (fun i x => D.given θ i x a) k s) ?_
      funext d s'
      ring

section

variable (hH : D.hier.base.HandLaw) (hS : D.hier.Sound) (hF : D.Remains F) (hD : D.Fades F)

include hH hS hF hD

/-- **The utility that is still to come exists for every policy.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hH`, `hS`: hand-overs lower the rank; the signs of the data of the metric
* `hF`, `hD`: a play does not leave the set; time goes on in the forecasts
* `θ`, `hθ`: a type that the robot thinks possible (the first implicit)
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)

The result is a solution of the recursion on the set. -/
theorem utility_exists {θ : Θ} (hθ : θ ∈ D.types) {p : Sit ι St → Ar → ℝ}
    (hp : D.hier.LawsIn F p) : ∃ U, ∀ s ∈ F, U s = D.utilityStep θ p U s := by
  obtain ⟨U, hU⟩ := (OpenHier.discStep_linear hH hS hF.hier (given_shrinks hF hD hθ)
    hp).exists_solution (D.utilityGiven θ p)
  exact ⟨U, fun s hs => (hU s hs).trans (utilityStep_eq θ p U s).symm⟩

/-- **There is only one.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hH`, `hS`: hand-overs lower the rank; the signs of the data of the metric
* `hF`, `hD`: a play does not leave the set; time goes on in the forecasts
* `θ`, `hθ`: a type that the robot thinks possible (the first implicit)
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)
* `U`, `U'`, `h`, `h'`: two solutions (the first two implicit)
* `s`: a situation of the set

The result is an equation at every situation of the set. -/
theorem utility_unique {θ : Θ} (hθ : θ ∈ D.types) {p : Sit ι St → Ar → ℝ}
    (hp : D.hier.LawsIn F p) {U U' : Sit ι St → ℝ} (h : ∀ s ∈ F, U s = D.utilityStep θ p U s)
    (h' : ∀ s ∈ F, U' s = D.utilityStep θ p U' s) : ∀ s ∈ F, U s = U' s :=
  (OpenHier.discStep_linear hH hS hF.hier (given_shrinks hF hD hθ) hp).unique
    (fun s hs => (h s hs).trans (utilityStep_eq θ p U s))
    fun s hs => (h' s hs).trans (utilityStep_eq θ p U' s)

/-- **It depends continuously on the policy.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hH`, `hS`: hand-overs lower the rank; the signs of the data of the metric
* `hF`, `hD`: a play does not leave the set; time goes on in the forecasts
* `θ`, `hθ`: a type that the robot thinks possible (the first implicit)
* `X`, `[TopologicalSpace X]`: the parameters and their topology (implicit)
* `q`, `hq`, `hc`: a policy for each parameter, with laws on the menus, continuous in the parameter
  (the first implicit)
* `U`, `hU`: the solution for each parameter (the first implicit)
* `s`: a situation of the set

The result is continuity in the parameter at every situation of the set. -/
theorem utility_continuous {θ : Θ} (hθ : θ ∈ D.types) {X : Type} [TopologicalSpace X]
    {q : X → Sit ι St → Ar → ℝ} (hq : ∀ x, D.hier.LawsIn F (q x))
    (hc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a) {U : X → Sit ι St → ℝ}
    (hU : ∀ x, ∀ s ∈ F, U x s = D.utilityStep θ (q x) (U x) s) :
    ∀ s ∈ F, Continuous fun x => U x s := by
  refine OpenHier.discStep_continuous hH hS hF.hier (given_shrinks hF hD hθ) hq hc
    (b := fun x => D.utilityGiven θ (q x)) (fun s hs => ?_)
    fun x s hs => (hU x s hs).trans (utilityStep_eq θ (q x) (U x) s)
  unfold utilityGiven
  cases D.hier.base.hand s with
  | some μ => exact continuous_const
  | none =>
    cases D.hier.base.atEdge s with
    | true => exact continuous_const
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact continuous_finsetSum _ fun a _ => (hc s hs a).mul continuous_const

end

/-! ### The present goal -/

/-- The step is the given part plus the linear part; the given part is 1 where the goal is attained.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `γ`, `p`, `G`, `s`: the goal, the policy, the values from the next waypoint on, the situation

The result is an equation. -/
theorem attainStep_eq (γ : Γ) (p : Sit ι St → Ar → ℝ) (G : Sit ι St → ℝ) (s : Sit ι St) :
    D.attainStep γ p G s =
      (if (D.hier.base.hand s).isNone && D.met γ s then 1 else 0) +
        D.hier.discStep (fun a f s => if D.met γ s = true then 0 else D.step γ a f s) p G s := by
  unfold attainStep OpenHier.discStep
  cases D.hier.base.hand s with
  | some μ => exact (zero_add _).symm
  | none =>
    cases hγ : D.met γ s with
    | true => simp [hγ, meanAct]
    | false => simp [hγ]

/-- The discounted chance of the next waypoint shrinks a bound.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`: the signs of the data of the metric
* `hF`, `hD`: a play does not leave the set, and time goes on in the forecasts
* `γ`: the goal

The result is `Shrinks`. -/
theorem step_shrinks (hS : D.hier.Sound) (hF : D.Remains F) (hD : D.Fades F) (γ : Γ) :
    D.hier.Shrinks F fun a f s => if D.met γ s = true then 0 else D.step γ a f s where
  lin := fun s _ _ a _ c f g => by
    cases D.met γ s with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      match s with
      | [] => simp [step]
      | ix :: up =>
        show _ * (c * f _ + g _) = c * (_ * f _) + _ * g _
        ring
  loc := fun s hs hm a _ f g h => by
    cases D.met γ s with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      match s, hs, hm with
      | [], _, _ => rfl
      | ix :: up, hs, hm =>
        exact congrArg (Meas.expect (D.hier.aimOf ix.1 D.principal ix.2 (D.aim γ ix.1 ix.2 up) a)
          (expFactor D.hier.par.ωH) * ·) (h _ (hF.aim γ ix up hs hm))
  lt := fun s hs hm a ha c hc f h1 h2 => by
    cases D.met γ s with
    | true => simpa using hc
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      match s, hs, hm, ha, h2 with
      | [], _, hm, _, _ => exact absurd hm.2 (by simp [atEdge])
      | ix :: up, hs, hm, ha, h2 =>
        have h0 : 0 ≤ Meas.expect (D.hier.aimOf ix.1 D.principal ix.2 (D.aim γ ix.1 ix.2 up) a)
            (expFactor D.hier.par.ωH) :=
          Finset.sum_nonneg fun d _ => mul_nonneg (hS.aim _ _ _ _ _ d) (Real.exp_pos _).le
        have hin := hF.aim γ ix up hs hm
        show Meas.expect (D.hier.aimOf ix.1 D.principal ix.2 (D.aim γ ix.1 ix.2 up) a)
          (expFactor D.hier.par.ωH) * f _ < c
        rcases hD.way γ ix up hs hm a ha with h3 | ⟨h3, h4⟩
        · calc _ ≤ _ * c := mul_le_mul_of_nonneg_left (h1 _ hin) h0
            _ < 1 * c := mul_lt_mul_of_pos_right h3 hc
            _ = c := one_mul c
        · rcases h0.eq_or_lt with h5 | h5
          · rw [← h5, zero_mul]
            exact hc
          · calc _ < _ * c := mul_lt_mul_of_pos_left (h2 _ hin h4) h5
              _ ≤ 1 * c := mul_le_mul_of_nonneg_right h3 hc.le
              _ = c := one_mul c

section

variable (hH : D.hier.base.HandLaw) (hS : D.hier.Sound) (hF : D.Remains F) (hD : D.Fades F) (γ : Γ)

include hH hS hF hD

/-- **The discounted chance of a goal exists for every policy.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hH`, `hS`: hand-overs lower the rank; the signs of the data of the metric
* `hF`, `hD`: a play does not leave the set; time goes on in the forecasts
* `γ`: the goal
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)

The result is a solution of the recursion on the set. -/
theorem attain_exists {p : Sit ι St → Ar → ℝ} (hp : D.hier.LawsIn F p) :
    ∃ G, ∀ s ∈ F, G s = D.attainStep γ p G s := by
  obtain ⟨G, hG⟩ := (OpenHier.discStep_linear hH hS hF.hier (step_shrinks hS hF hD γ)
    hp).exists_solution fun s => if (D.hier.base.hand s).isNone && D.met γ s then 1 else 0
  exact ⟨G, fun s hs => (hG s hs).trans (attainStep_eq γ p G s).symm⟩

/-- **There is only one.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hH`, `hS`: hand-overs lower the rank; the signs of the data of the metric
* `hF`, `hD`: a play does not leave the set; time goes on in the forecasts
* `γ`: the goal
* `p`, `hp`: a policy that gives laws on the menus (the first implicit)
* `G`, `G'`, `h`, `h'`: two solutions (the first two implicit)
* `s`: a situation of the set

The result is an equation at every situation of the set. -/
theorem attain_unique {p : Sit ι St → Ar → ℝ} (hp : D.hier.LawsIn F p) {G G' : Sit ι St → ℝ}
    (h : ∀ s ∈ F, G s = D.attainStep γ p G s) (h' : ∀ s ∈ F, G' s = D.attainStep γ p G' s) :
    ∀ s ∈ F, G s = G' s :=
  (OpenHier.discStep_linear hH hS hF.hier (step_shrinks hS hF hD γ) hp).unique
    (fun s hs => (h s hs).trans (attainStep_eq γ p G s))
    fun s hs => (h' s hs).trans (attainStep_eq γ p G' s)

/-- **It depends continuously on the policy.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hH`, `hS`: hand-overs lower the rank; the signs of the data of the metric
* `hF`, `hD`: a play does not leave the set; time goes on in the forecasts
* `γ`: the goal
* `X`, `[TopologicalSpace X]`: the parameters and their topology (implicit)
* `q`, `hq`, `hc`: a policy for each parameter, with laws on the menus, continuous in the parameter
  (the first implicit)
* `G`, `hG`: the solution for each parameter (the first implicit)
* `s`: a situation of the set

The result is continuity in the parameter at every situation of the set. -/
theorem attain_continuous {X : Type} [TopologicalSpace X] {q : X → Sit ι St → Ar → ℝ}
    (hq : ∀ x, D.hier.LawsIn F (q x)) (hc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a)
    {G : X → Sit ι St → ℝ} (hG : ∀ x, ∀ s ∈ F, G x s = D.attainStep γ (q x) (G x) s) :
    ∀ s ∈ F, Continuous fun x => G x s :=
  OpenHier.discStep_continuous hH hS hF.hier (step_shrinks hS hF hD γ) hq hc
    (b := fun _ s => if (D.hier.base.hand s).isNone && D.met γ s then 1 else 0)
    (fun _ _ => continuous_const) fun x s hs => (hG x s hs).trans (attainStep_eq γ (q x) (G x) s)

end

end HierProposal

end SafeAgents
