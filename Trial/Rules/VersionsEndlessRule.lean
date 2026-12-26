import Trial.Rules.VersionsEndlessPrevent

/-!
# The proposed rule on a hierarchy of models where situations recur

The proposed rule weighs assistance, the present goal of the principal, the long-term power of the
humans, the means of the overseer, and contributions to harm. `SafeAgents/Rules/HierProposal.lean`
states it on a hierarchy of models where every play ends. Here the play stays in a finite set `F`
of situations, in which it may come back to a situation it has been in. Then the quantities are
solutions of recursions that lead in circles, and so is the policy: it gives every action a
probability in proportion to `exp` of a score that is computed from the policy itself.

* **`HierProposal.scoreOn`**: the score, from given values of the quantities. The reference for
  long-term power may be a fixed level or the present level, and so may the cap of what the overseer
  cannot prevent.
* **`HierProposal.FitsOn`**: a policy, together with the values that belong to it, fits the rule.
* **`scoreOn_continuous`**: the score depends continuously on the values.

Some policy fits (`Trial/Rules/VersionsEndlessExists.lean`), and several may
(`Trial/Rules/VersionsEndlessThree.lean`).

Definitions: `HierProposal.scoreOn`, `HierProposal.FitsOn`.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St) (F : Finset (Sit ι St))

/-- **The score of an action, from given values of the quantities.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `b`: how strongly each part counts
* `harm`: the contribution to harm of each action in each situation; it reads no policy
* `r`: the reference of long-term power, from the situation and the present value of `V_L`: a fixed
  level (`fun s _ => R s`), or the present one (`fun _ w => levelL η w`)
* `m`: the cap of what the overseer cannot prevent, from the situation and the present value: a
  fixed number, or the present one (`fun _ x => x`)
* `U`: the utility that is still to come, for each type
* `G`: the discounted chance that the principal attains each goal
* `W`: the values of `V_L`, from which long-term power is computed
* `M`: what the overseer cannot prevent
* `s`, `a`: the situation and the action

The result is `α·Q(s,a) − b_G·(y − G(s,a))⁺ − b_R·ρ(s,a) − b_L(r)·(r − Q_r(s,a))⁺
− b_S·(M(s,a) − m)⁺`. -/
noncomputable def scoreOn (b : Strengths) (harm : Sit ι St → Ar → ℝ) (r m : Sit ι St → ℝ → ℝ)
    (U : Θ → Sit ι St → ℝ) (G : Γ → Sit ι St → ℝ) (W M : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    ℝ :=
  b.alpha * (∑ θ ∈ D.types, D.belief s θ * OpenHier.mean (fun i x => D.given θ i x a)
      (fun d s' => expFactor D.rate d * (D.gain θ s' + U θ s')) s) -
    b.aspire * max 0 (D.enough s - D.step (D.goal s) a (G (D.goal s)) s) - b.harm * harm s a -
    b.power (r s (W s)) * max 0 (r s (W s) - levelL D.hier.par.η (D.hier.after W s a)) -
    b.steer * max 0 (OpenHier.mean (fun i x => (D.hier.base.model i).moveLawOf x a)
      (fun _ => M) s - m s (M s))

/-- **A policy fits the proposed rule where situations recur**, with the values that belong to it.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `D`: the data
* `F`: the set
* `b`, `harm`, `r`, `m`: as in `scoreOn`
* `κ`, `ε`: the exponent and the floor in what the overseer cannot prevent
* `p`: the policy
* `V`: the weighted numbers of goals of each human
* `W`, `U`, `G`: as in `scoreOn`

The result is a proposition on the situations of the set. -/
structure FitsOn [Fintype H] (b : Strengths) (harm : Sit ι St → Ar → ℝ) (r m : Sit ι St → ℝ → ℝ)
    (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ) (V : H → Sit ι St → ℝ) (W : Sit ι St → ℝ)
    (U : Θ → Sit ι St → ℝ) (G : Γ → Sit ι St → ℝ) : Prop where
  /-- the numbers of goals belong to the policy -/
  counts : D.hier.CountsOn F p V
  /-- the values of `V_L` belong to it -/
  lows : D.hier.LowsOn F p V W
  /-- the utility belongs to it

  * `θ`: a type that the robot thinks possible -/
  util : ∀ θ ∈ D.types, ∀ s ∈ F, U θ s = D.utilityStep θ p (U θ) s
  /-- the chances to attain a goal belong to it

  * `γ`: the goal -/
  att : ∀ γ, ∀ s ∈ F, G γ s = D.attainStep γ p (G γ) s
  /-- the rule gives the policy back

  * `s`: a situation of the set where the robot chooses -/
  rule : ∀ s ∈ F, D.hier.Moves s → p s = expLaw (D.hier.base.menuAt s)
    (D.scoreOn b harm r m U G W (D.holdLack F κ ε p) s)

variable {D F}

/-- **The score reads the values on the set only**, as far as the overseer is concerned.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hF`: a play does not leave the set
* `b`, `harm`, `r`, `m`, `U`, `G`, `W`: as in `scoreOn`
* `M`, `M'`, `h`: two versions of what the overseer cannot prevent, equal on the set (the first two
  implicit)
* `s`, `hs`, `hm`, `a`, `ha`: a situation of the set where the robot chooses, and an action of its
  menu (`s`, `a` implicit)

The result is an equation. -/
theorem scoreOn_congr (hF : D.Remains F) (b : Strengths) (harm : Sit ι St → Ar → ℝ)
    (r m : Sit ι St → ℝ → ℝ) (U : Θ → Sit ι St → ℝ) (G : Γ → Sit ι St → ℝ) (W : Sit ι St → ℝ)
    {M M' : Sit ι St → ℝ} (h : ∀ s ∈ F, M s = M' s) {s : Sit ι St} (hs : s ∈ F)
    (hm : D.hier.Moves s) {a : Ar} (ha : a ∈ D.hier.base.menuAt s) :
    D.scoreOn b harm r m U G W M s a = D.scoreOn b harm r m U G W M' s a := by
  unfold scoreOn
  rw [h s hs]
  refine congrArg (fun z => _ - b.steer * max 0 (z - _)) ?_
  match s, hs, hm, ha with
  | [], _, _, _ => rfl
  | ix :: up, hs, hm, ha =>
    exact Meas.expect_congr fun n hn => h _ (hF.hier.move ix up hs hm a ha n hn)

/-- **The score depends continuously on the values**, if they depend continuously on a parameter.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`, `hF`: the signs of the data of the metric; a play does not leave the set
* `b`, `hb`: the strengths; that of long-term power is continuous in the reference
* `harm`: the contribution to harm
* `r`, `hr`: the reference, continuous in the present value of `V_L` where that is positive
* `m`, `hm'`: the cap, continuous in the present value
* `X`, `[TopologicalSpace X]`: the parameters and their topology (implicit)
* `U`, `G`, `W`, `M`, `hU`, `hG`, `hW`, `hW0`, `hM`: the values for each parameter, continuous in
  the parameter, those of `V_L` positive (the first four implicit)
* `s`, `hs`, `hm`, `a`, `ha`: a situation of the set where the robot chooses, and an action of its
  menu (`s`, `a` implicit)

The result is continuity in the parameter. -/
theorem scoreOn_continuous (hS : D.hier.Sound) (hF : D.Remains F) {b : Strengths}
    (hb : Continuous b.power) (harm : Sit ι St → Ar → ℝ) {r m : Sit ι St → ℝ → ℝ}
    (hr : ∀ s, ContinuousOn (r s) (Set.Ioi 0)) (hm' : ∀ s, Continuous (m s)) {X : Type}
    [TopologicalSpace X] {U : X → Θ → Sit ι St → ℝ} {G : X → Γ → Sit ι St → ℝ}
    {W M : X → Sit ι St → ℝ} (hU : ∀ θ ∈ D.types, ∀ s ∈ F, Continuous fun x => U x θ s)
    (hG : ∀ γ, ∀ s ∈ F, Continuous fun x => G x γ s) (hW : ∀ s ∈ F, Continuous fun x => W x s)
    (hW0 : ∀ x, ∀ s ∈ F, 0 < W x s) (hM : ∀ s ∈ F, Continuous fun x => M x s) {s : Sit ι St}
    (hs : s ∈ F) (hm : D.hier.Moves s) {a : Ar} (ha : a ∈ D.hier.base.menuAt s) :
    Continuous fun x => D.scoreOn b harm r m (U x) (G x) (W x) (M x) s a := by
  have h1 : Continuous fun x => r s (W x s) :=
    (hr s).comp_continuous (hW s hs) fun x => hW0 x s hs
  have h2 : Continuous fun x => D.hier.after (W x) s a := by
    match s, hs, hm, ha with
    | [], _, _, _ => exact continuous_const
    | ix :: up, hs, hm, ha =>
      exact OpenHier.expect_continuous fun n hn => hW _ (hF.hier.move ix up hs hm a ha n hn)
  have h3 : Continuous fun x => levelL D.hier.par.η (D.hier.after (W x) s a) :=
    continuous_const.mul ((h2.log fun x =>
      (OpenHier.after_pos hS hF.hier (hW0 x) hs hm ha).ne').div_const _)
  have h4 : Continuous fun x => ∑ θ ∈ D.types, D.belief s θ *
      OpenHier.mean (fun i x => D.given θ i x a)
        (fun d s' => expFactor D.rate d * (D.gain θ s' + U x θ s')) s := by
    refine continuous_finsetSum _ fun θ hθ => continuous_const.mul ?_
    match s, hs, hm, ha with
    | [], _, _, _ => exact continuous_const
    | ix :: up, hs, hm, ha =>
      exact OpenHier.expect_continuous fun n hn => continuous_const.mul
        (continuous_const.add (hU θ hθ _ (hF.given θ hθ ix up hs hm a ha n hn)))
  have h5 : Continuous fun x => D.step (D.goal s) a (G x (D.goal s)) s := by
    match s, hs, hm with
    | [], _, _ => exact continuous_const
    | ix :: up, hs, hm => exact continuous_const.mul (hG _ _ (hF.aim _ ix up hs hm))
  have h6 : Continuous fun x => OpenHier.mean (fun i x => (D.hier.base.model i).moveLawOf x a)
      (fun _ => M x) s := by
    match s, hs, hm, ha with
    | [], _, _, _ => exact continuous_const
    | ix :: up, hs, hm, ha =>
      exact OpenHier.expect_continuous fun n hn => hM _ (hF.hier.move ix up hs hm a ha n hn)
  have h7 : Continuous fun x => m s (M x s) := (hm' s).comp (hM s hs)
  have h8 : Continuous fun x => b.power (r s (W x s)) := hb.comp h1
  have pos : ∀ {f : X → ℝ}, Continuous f → Continuous fun x => max 0 (f x) :=
    fun hf => continuous_const.max hf
  exact ((((continuous_const.mul h4).sub (continuous_const.mul
    (pos (continuous_const.sub h5)))).sub continuous_const).sub (h8.mul (pos (h1.sub h3)))).sub
      (continuous_const.mul (pos (h6.sub h7)))

end HierProposal

end SafeAgents
