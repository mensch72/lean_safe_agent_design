import Trial.Power.IPPointwiseLog
import Trial.Power.TrajCountTree

/-!
# Trial: the weighted trajectory count and individual power, `2^(I_h) = V_h` (task 3.2 (b))

* **Definition, for review** (plan rule 37): `GoalSet.IsIndividualPowerReal`, the EMPO paper's
  individual power of a goal set with a real exponent (the real form of
  `GoalSet.IsIndividualPower`, `GoalSet.isIndividualPowerReal_natCast`).
* **The special case on a tree** (plan, task 3.2 (b) and Section 5.6): for the state goals `{s}` on
  a tree, under Assumption T and with volume 1, the count is `∑_s C_h({s})(x₀)^ζ`
  (`HumanModel.trajCount_tree` for a natural exponent, `HumanModel.trajCount_tree_real` for a real
  one), and individual power exists with `2^(I_h/lam) = V_h`
  (`HumanModel.two_rpow_individualPower_tree`).
* **On any graph** the same holds for the trajectory goals themselves
  (`HumanModel.two_rpow_individualPower_trajectory`): the tree is needed only to replace a
  trajectory by its last state.
* `HumanModel.one_le_trajCount`: the count is at least 1.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions are for review.
-/

namespace SafeAgents

variable {S : GameSig} {X K Γ A F : Type}

/-! ## Individual power with a real exponent -/

/-- **Individual power of a goal set on the scale `lam`, with a real exponent, as a relation**:
`i = lam · ld v`, where `v > 0` is the count of the goal set for the capabilities `cap` at one state
(`GoalSet.IsPowerCountReal`).  With `lam = 1` it is the EMPO paper's `I_h = ld ∑_g C^ζ` (for an
unweighted goal set); with `lam = 1/ζ` it is the rescaled individual power of ruling 70.  At a
natural exponent it is `GoalSet.IsIndividualPower` (`GoalSet.isIndividualPowerReal_natCast`).

* `X`: the states
* `Γ`, `A`: the goal labels and the aim labels
* `𝒢`: the goal set
* `lam`: the scale factor
* `ζ`: the exponent, a real number
* `cap`: the capability for each goal label, at one state
* `i`: the value

The result is a proposition. -/
def GoalSet.IsIndividualPowerReal (𝒢 : GoalSet Γ A X ℝ) (lam ζ : ℝ) (cap : Γ → ℝ) (i : ℝ) :
    Prop :=
  ∃ v, 𝒢.IsPowerCountReal ζ cap v ∧ 0 < v ∧ i = lam * Real.logb 2 v

/-- **At a natural exponent individual power is that of the exact layer.**

* `X`, `Γ`, `A`: the states, the goal labels and the aim labels
* `𝒢`: the goal set (implicit)
* `lam`: the scale factor (implicit)
* `z`: the exponent, a natural number (implicit)
* `cap`: the capabilities (implicit)
* `i`: the value (implicit)

The result is the equivalence of the two relations. -/
theorem GoalSet.isIndividualPowerReal_natCast {𝒢 : GoalSet Γ A X ℝ} {lam : ℝ} {z : ℕ}
    {cap : Γ → ℝ} {i : ℝ} :
    𝒢.IsIndividualPowerReal lam (z : ℝ) cap i ↔ 𝒢.IsIndividualPower lam z cap i := by
  unfold GoalSet.IsIndividualPowerReal GoalSet.IsIndividualPower
  simp only [GoalSet.isPowerCountReal_natCast]

/-- **The count is recovered from individual power** as a power of two: `2^(i/lam) = v`.

* `X`, `Γ`, `A`: the states, the goal labels and the aim labels
* `𝒢`: the goal set (implicit)
* `lam`, `ζ`: the scale factor and the exponent (implicit)
* `cap`: the capabilities (implicit)
* `i`, `v`: the individual power and the count (implicit)
* `hlam`: `lam ≠ 0`
* `h`: `i` is the individual power
* `hv`: `v` is the count

The result is `(2 : ℝ) ^ (i / lam) = v`. -/
theorem GoalSet.IsIndividualPowerReal.two_rpow {𝒢 : GoalSet Γ A X ℝ} {lam ζ : ℝ} {cap : Γ → ℝ}
    {i v : ℝ} (hlam : lam ≠ 0) (h : 𝒢.IsIndividualPowerReal lam ζ cap i)
    (hv : 𝒢.IsPowerCountReal ζ cap v) : (2 : ℝ) ^ (i / lam) = v := by
  obtain ⟨v', hv', hpos, rfl⟩ := h
  rw [mul_div_cancel_left₀ _ hlam, Real.rpow_logb two_pos (by norm_num) hpos]
  exact hv'.unique hv

/-! ## The count is at least 1 -/

/-- **The weighted trajectory count is at least 1**, for step weights that are not negative: the
empty trajectory counts 1.

* `S`, `X`, `K`, `F`: the signature, the states, the scalars and the goal families of the record
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq X]`: equality of states is decidable
* `H`, `W`, `w`, `π`, `h`, `κ`, `p₀`: as in `HumanModel.trajCount`
* `hG`: the rank law of `W`
* `hσ`: every aimed policy charges menu actions only
* `hκ0`: `κ` is 0 at the capability 0
* `hk`: no step weight towards a state of positive importance is negative
* `x`: the state

The result is `1 ≤ H.trajCount W w π h κ p₀ x`. -/
theorem HumanModel.one_le_trajCount [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq X] (H : HumanModel S F X X K) (W : WorldModel S X K) (w : Move S X → K)
    (π : Profile S K) (h : S.M) (κ : K → K → K) (p₀ : K) (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    (hκ0 : ∀ μ, κ μ 0 = 0)
    (hk : ∀ x a, 0 < W.importance.weight a → 0 ≤ H.trajStep W w π h κ p₀ x a) (x : X) :
    1 ≤ H.trajCount W w π h κ p₀ x := by
  obtain ⟨N, hN⟩ : ∃ N, W.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [H.trajCount_eq W w π h κ p₀ hG hσ hκ0 x]
    refine le_add_of_nonneg_right (List.sum_nonneg fun b hb => ?_)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    by_cases h0 : H.trajStep W w π h κ p₀ x a = 0
    · rw [h0, zero_mul]
    · have hlt := H.trajStep_rank_lt W w π h κ p₀ hG hσ hκ0 x a h0
      exact mul_nonneg (hk x a (W.mem_posStates.1 ha))
        (zero_le_one.trans (ih (W.rank a) (by rw [← hN]; exact hlt) a rfl))

/-! ## The special case on a tree, with an exponent -/

/-- **The special case of the agreement theorem on a tree, for a natural exponent `ζ ≥ 1`** (plan,
task 3.2 (b)): if the goals of `h` are the state goals `{s}`, the waypoints from `x₀` form a tree,
Assumption T holds for these goals below `x₀`, and every state reached from `x₀` has the volume 1,
then the weighted trajectory count at `x₀` is the count of the EMPO paper's individual power,
`V_h(x₀) = ∑_s C_h({s})(x₀)^ζ`, with the boundary values 0.

* `hp₀`, `hζ`, `hT`: `0 < p₀`; `1 ≤ ζ`; `(W.toEventGameForm (WaitLaw K)).WaypointTree x₀`
* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq X]`: the scalars with an order, and decidable
  equality of states
* `H`: the record, whose goal sets are listed state goals with the states as aims
* `W`, `w`, `π`, `h`: the world model, the weight of every move, the profile of the own movers and
  the human
* `p₀`, `ζ`: the reference mass and the exponent (implicit), `hp₀`: `0 < p₀`, `hζ`: `1 ≤ ζ`
* `hG`, `hσ`: the rank law, and aimed policies on the menus
* `x₀`: the root (implicit), `hT`: the waypoints from `x₀` form a tree
* `hA`: Assumption T for the state goals below `x₀`
* `hvol`: every state reached from `x₀` has the importance `p₀`
* `hH`: the goal set of `h` is `GoalSet.statePoints W p₀`

The result is `GoalFamily.HasIntegral` over the goals of `h` of `fun s => C({s})(x₀) ^ ζ` with the
value `H.trajCount W w π h (goalContribution ζ) p₀ x₀`. -/
theorem HumanModel.trajCount_tree [Field K] [LinearOrder K] [DecidableEq X]
    (H : HumanModel S (GoalSet X X X K) X X K) (W : WorldModel S X K) (w : Move S X → K)
    (π : Profile S K) (h : S.M) {p₀ : K} {ζ : ℕ} (hp₀ : 0 < p₀) (hζ : 1 ≤ ζ)
    (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm) {x₀ : X}
    (hT : W.toEventGameForm.WaypointTree x₀) (hA : H.OneTargetAt W.toEventGameForm w π h x₀)
    (hvol : ∀ a, W.toEventGameForm.WaypointReach x₀ a → W.importance.weight a = p₀)
    (hH : H.goals h = GoalSet.statePoints W p₀) :
    (H.goals h).HasIntegral (fun s => H.cap W.toEventGameForm w π h (fun _ _ => 0) s x₀ ^ ζ)
      (H.trajCount W w π h (goalContribution ζ) p₀ x₀) := by
  have hcap : ∀ s, H.cap W.toEventGameForm w π h (fun _ _ => 0) s x₀ =
      H.stateCap W.toEventGameForm w π h s x₀ := fun s => by
    unfold HumanModel.cap
    rw [hH]
    rfl
  rw [← H.trajCount_tree_of W w π h (goalContribution ζ) hp₀ hG hσ hT hA hvol
    (Q := fun _ => True) trivial trivial (fun _ _ _ _ => trivial) (fun _ _ => trivial)
    (goalContribution_zero hζ) (goalContribution_one_one ζ)
    (fun a b _ _ => by rw [← goalContribution_mul, one_mul]) x₀ Relation.ReflTransGen.refl]
  simp only [hcap]
  have hl : (W.posStates.map fun s => goalContribution ζ (W.importance.weight s / p₀)
      (H.stateCap W.toEventGameForm w π h s x₀)) =
      W.posStates.map fun s => H.stateCap W.toEventGameForm w π h s x₀ ^ ζ := by
    refine List.map_congr_left fun s _ => ?_
    by_cases h0 : H.stateCap W.toEventGameForm w π h s x₀ = 0
    · rw [h0, goalContribution_zero hζ, zero_pow (by omega)]
    · rw [hvol s (W.toEventGameForm.waypointReach_of_gac_ne_zero hG w _ (hσ s) s x₀ h0),
        div_self hp₀.ne', goalContribution, one_mul, div_one]
  rw [hl, hH]
  exact GoalSet.listed_hasIntegral W.posStates_nodup _ _ _

/-- **The special case of the agreement theorem on a tree, for a real exponent `ζ > 0`**, with the
contributions of the state goals: the weighted trajectory count at `x₀` is the count of the goal set
`{s}`, `s` a state of positive importance (`GoalSet.IsPowerCountReal`).

* `hp₀`, `hζ`, `hT`: `0 < p₀`; `0 < ζ`; `(W.toEventGameForm (WaitLaw ℝ)).WaypointTree x₀`
* `S`, `X`, `[DecidableEq X]`: the signature and the states, with decidable equality
* `H`: the record, whose goal sets are listed state goals with the states as aims
* `W`, `w`, `π`, `h`: the world model, the weight of every move, the profile of the own movers and
  the human
* `p₀`, `ζ`: the reference mass and the exponent (implicit), `hp₀`: `0 < p₀`, `hζ`: `0 < ζ`
* `hW`: the laws of the game form of `W`
* `hw`: no move has a negative weight
* `hσ`: for every aim the closed policy is a policy at the draws
* `x₀`: the root (implicit), `hT`: the waypoints from `x₀` form a tree
* `hA`: Assumption T for the state goals below `x₀`
* `hvol`: every state reached from `x₀` has the importance `p₀`
* `hH`: the goal set of `h` is `GoalSet.statePoints W p₀`

The result is `IsPowerCountReal` of the goal set of `h` for the exponent `ζ`, the capabilities at
`x₀` and the value `H.trajCount W w π h (goalContributionReal ζ) p₀ x₀`. -/
theorem HumanModel.trajCount_tree_isPowerCountReal [DecidableEq X]
    (H : HumanModel S (GoalSet X X X ℝ) X X ℝ) (W : WorldModel S X ℝ) (w : Move S X → ℝ)
    (π : Profile S ℝ) (h : S.M) {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ)
    (hW : W.toEventGameForm.WF) (hw : ∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).IsPolicyAtDraws W.toEventGameForm) {x₀ : X}
    (hT : W.toEventGameForm.WaypointTree x₀) (hA : H.OneTargetAt W.toEventGameForm w π h x₀)
    (hvol : ∀ a, W.toEventGameForm.WaypointReach x₀ a → W.importance.weight a = p₀)
    (hH : H.goals h = GoalSet.statePoints W p₀) :
    (H.goals h).IsPowerCountReal ζ
      (fun s => H.cap W.toEventGameForm w π h (fun _ _ => 0) s x₀)
      (H.trajCount W w π h (goalContributionReal ζ) p₀ x₀) := by
  have hcap : ∀ s, H.cap W.toEventGameForm w π h (fun _ _ => 0) s x₀ =
      H.stateCap W.toEventGameForm w π h s x₀ := fun s => by
    unfold HumanModel.cap
    rw [hH]
    rfl
  rw [← H.trajCount_tree_of W w π h (goalContributionReal ζ) hp₀ hW.rank_lt
    (fun a => (hσ a).onMenu) hT hA hvol (Q := fun c => 0 ≤ c) le_rfl zero_le_one
    (fun _ _ => mul_nonneg) (fun x a => H.aimStep_nonneg hW hw π h x a (hσ a))
    (goalContributionReal_zero hζ.ne') ((goalContributionReal_one ζ 1).trans (Real.one_rpow ζ))
    (fun a b ha hb => by rw [← goalContributionReal_mul ζ one_pos one_pos ha hb, one_mul]) x₀
    Relation.ReflTransGen.refl]
  unfold GoalSet.IsPowerCountReal
  simp only [hcap]
  rw [hH]
  exact GoalSet.listed_hasIntegral W.posStates_nodup _ _ _

/-- **The special case on a tree, for a real exponent `ζ > 0`**: `V_h(x₀) = ∑_s C_h({s})(x₀)^ζ`, the
sum over the state goals, with the boundary values 0.

* `S`, `X`, `[DecidableEq X]`, `H`, `W`, `w`, `π`, `h`, `p₀`, `ζ`, `hp₀`, `hζ`, `hW`, `hw`, `hσ`,
  `x₀`, `hT`, `hA`, `hvol`, `hH`: as in `HumanModel.trajCount_tree_isPowerCountReal`

The result is `GoalFamily.HasIntegral` over the goals of `h` of `fun s => C({s})(x₀) ^ ζ` with the
value `H.trajCount W w π h (goalContributionReal ζ) p₀ x₀`. -/
theorem HumanModel.trajCount_tree_real [DecidableEq X]
    (H : HumanModel S (GoalSet X X X ℝ) X X ℝ) (W : WorldModel S X ℝ) (w : Move S X → ℝ)
    (π : Profile S ℝ) (h : S.M) {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ)
    (hW : W.toEventGameForm.WF) (hw : ∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).IsPolicyAtDraws W.toEventGameForm) {x₀ : X}
    (hT : W.toEventGameForm.WaypointTree x₀) (hA : H.OneTargetAt W.toEventGameForm w π h x₀)
    (hvol : ∀ a, W.toEventGameForm.WaypointReach x₀ a → W.importance.weight a = p₀)
    (hH : H.goals h = GoalSet.statePoints W p₀) :
    (H.goals h).HasIntegral (fun s => H.cap W.toEventGameForm w π h (fun _ _ => 0) s x₀ ^ ζ)
      (H.trajCount W w π h (goalContributionReal ζ) p₀ x₀) := by
  refine GoalFamily.HasIntegral.congr
    (H.trajCount_tree_isPowerCountReal W w π h hp₀ hζ hW hw hσ hT hA hvol hH) fun s _ => ?_
  have hcap : H.cap W.toEventGameForm w π h (fun _ _ => 0) s x₀ =
      H.stateCap W.toEventGameForm w π h s x₀ := by
    unfold HumanModel.cap
    rw [hH]
    rfl
  have hv : (H.goals h).volume s = W.importance.weight s / p₀ := by rw [hH]; rfl
  beta_reduce
  rw [hcap, hv]
  by_cases h0 : H.stateCap W.toEventGameForm w π h s x₀ = 0
  · rw [h0, goalContributionReal_zero hζ.ne', Real.zero_rpow hζ.ne']
  · rw [hvol s (W.toEventGameForm.waypointReach_of_gac_ne_zero hW.rank_lt w _ (hσ s).onMenu s x₀
      h0), div_self hp₀.ne', goalContributionReal_one]

/-- the count with a real exponent is at least 1, under the laws of the model.

* `hp₀`, `hζ`: `0 < p₀`; `0 < ζ`
* `S`, `X`, `F`, `[DecidableEq X]`: the signature, the states and the goal families of the record
* `H`, `W`, `w`, `π`, `h`: the record, the world model, the weight of every move, the profile of the
  own movers and the human
* `p₀`, `ζ`: the reference mass and the exponent (implicit), `hp₀`: `0 < p₀`, `hζ`: `0 < ζ`
* `hW`, `hw`, `hσ`: as in `HumanModel.trajCount_isPowerCountReal`
* `x`: the state

The result is `1 ≤ H.trajCount W w π h (goalContributionReal ζ) p₀ x`. -/
theorem HumanModel.one_le_trajCount_real [DecidableEq X] (H : HumanModel S F X X ℝ)
    (W : WorldModel S X ℝ) (w : Move S X → ℝ) (π : Profile S ℝ) (h : S.M) {p₀ ζ : ℝ}
    (hp₀ : 0 < p₀) (hζ : 0 < ζ) (hW : W.toEventGameForm.WF)
    (hw : ∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).IsPolicyAtDraws W.toEventGameForm) (x : X) :
    1 ≤ H.trajCount W w π h (goalContributionReal ζ) p₀ x :=
  H.one_le_trajCount W w π h (goalContributionReal ζ) p₀ hW.rank_lt (fun a => (hσ a).onMenu)
    (goalContributionReal_zero hζ.ne') (fun x a ha =>
      mul_nonneg (div_pos ha hp₀).le (Real.rpow_nonneg (div_nonneg
        (H.aimStep_nonneg hW hw π h x a (hσ a)) (div_pos ha hp₀).le) ζ)) x

/-! ## `2^(I_h) = V_h` -/

/-- **`2^(I_h) = V_h` on a tree** (plan, task 3.2 (b) and Section 5.6): for the goal set of all
trajectories on a tree, that is, the state goals `{s}`, under Assumption T and with volume 1, the
EMPO paper's individual power `I_h` at `x₀` on the scale `lam` (`lam = 1` in the paper) exists and
satisfies `2^(I_h/lam) = V_h(x₀)`, with `V_h` the weighted trajectory count for the same real
exponent `ζ > 0` and with the boundary values 0.

* `hlam`: `lam ≠ 0`
* `S`, `X`, `[DecidableEq X]`, `H`, `W`, `w`, `π`, `h`, `p₀`, `ζ`, `hp₀`, `hζ`, `hW`, `hw`, `hσ`,
  `x₀`, `hT`, `hA`, `hvol`, `hH`: as in `HumanModel.trajCount_tree_isPowerCountReal`
* `lam`: the scale factor (implicit), `hlam`: `lam ≠ 0`

The result is a value `i` of individual power (`GoalSet.IsIndividualPowerReal`) for the goal set of
`h`, and the equation for every such value. -/
theorem HumanModel.two_rpow_individualPower_tree [DecidableEq X]
    (H : HumanModel S (GoalSet X X X ℝ) X X ℝ) (W : WorldModel S X ℝ) (w : Move S X → ℝ)
    (π : Profile S ℝ) (h : S.M) {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ)
    (hW : W.toEventGameForm.WF) (hw : ∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).IsPolicyAtDraws W.toEventGameForm) {x₀ : X}
    (hT : W.toEventGameForm.WaypointTree x₀) (hA : H.OneTargetAt W.toEventGameForm w π h x₀)
    (hvol : ∀ a, W.toEventGameForm.WaypointReach x₀ a → W.importance.weight a = p₀)
    (hH : H.goals h = GoalSet.statePoints W p₀) {lam : ℝ} (hlam : lam ≠ 0) :
    (∃ i, (H.goals h).IsIndividualPowerReal lam ζ
      (fun s => H.cap W.toEventGameForm w π h (fun _ _ => 0) s x₀) i) ∧
    ∀ i, (H.goals h).IsIndividualPowerReal lam ζ
      (fun s => H.cap W.toEventGameForm w π h (fun _ _ => 0) s x₀) i →
      (2 : ℝ) ^ (i / lam) = H.trajCount W w π h (goalContributionReal ζ) p₀ x₀ :=
  have hv := H.trajCount_tree_isPowerCountReal W w π h hp₀ hζ hW hw hσ hT hA hvol hH
  ⟨⟨_, _, hv, one_pos.trans_le (H.one_le_trajCount_real W w π h hp₀ hζ hW hw hσ x₀), rfl⟩,
    fun _ hi => hi.two_rpow hlam hv⟩

/-- **`2^(I_h) = V_h` for the trajectory goals themselves**, whatever the shape of the graph, for
every model that meets its laws (`hW`) and `p₀ > 0`, `ζ > 0`: the individual power of the
trajectory goal set at the finest resolution (the logarithm of the integral of the contributions
`μ(g)^(1−ζ) · C(g)^ζ`) exists and satisfies `2^(I_h/lam) = V_h(x)`.  No tree and no volume 1 is
needed; for volumes 1 the integral is `∑_g C(g)^ζ`
(`HumanModel.trajCount_hasIntegral_real_unweighted`).

* `hlam`: `lam ≠ 0`
* `S`, `X`, `[DecidableEq X]`, `H`, `W`, `w`, `π`, `h`, `p₀`, `ζ`, `hp₀`, `hζ`, `hW`, `hw`, `hσ`,
  `hH`, `x`: as in `HumanModel.trajCount_isPowerCountReal`
* `lam`: the scale factor (implicit), `hlam`: `lam ≠ 0`

The result is a value of individual power for the trajectory goal set, and the equation for every
such value. -/
theorem HumanModel.two_rpow_individualPower_trajectory [DecidableEq X]
    (H : HumanModel S (GoalSet (List X) X X ℝ) X X ℝ) (W : WorldModel S X ℝ)
    (w : Move S X → ℝ) (π : Profile S ℝ) (h : S.M) {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ)
    (hW : W.toEventGameForm.WF) (hw : ∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).IsPolicyAtDraws W.toEventGameForm)
    (hH : H.goals h = GoalSet.trajectory W (fun s y => decide (y = s)) p₀) (x : X) {lam : ℝ}
    (hlam : lam ≠ 0) :
    (∃ i, (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).IsIndividualPowerReal lam ζ
      (fun l => H.cap W.toEventGameForm w π h (fun _ _ => 0) l x) i) ∧
    ∀ i, (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).IsIndividualPowerReal lam ζ
      (fun l => H.cap W.toEventGameForm w π h (fun _ _ => 0) l x) i →
      (2 : ℝ) ^ (i / lam) = H.trajCount W w π h (goalContributionReal ζ) p₀ x :=
  have hv := H.trajCount_isPowerCountReal W w π h hp₀ hζ hW hw hσ hH x
  ⟨⟨_, _, hv, one_pos.trans_le (H.one_le_trajCount_real W w π h hp₀ hζ hW hw hσ x), rfl⟩,
    fun _ hi => hi.two_rpow hlam hv⟩

end SafeAgents
