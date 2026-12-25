import SafeAgents.Power.TrajCountNonneg
import Trial.Power.TrajCountAgree
import Trial.Power.IPPointwiseGen

/-!
# Trial: contributions with a real exponent, and the agreement theorem over ℝ (Phase B, task 3.2)

The plan's task 3.2 states the contribution of a goal, `μ(g)^(1−ζ) · C(g)^ζ`, for a real exponent
`ζ > 0`; the exact layer has natural exponents (`goalContribution`, `powContribution`).

* **Definitions, for review** (plan rule 37), one real form for the two parts of the task:
  `goalContributionReal` (the contribution `μ · (c/μ)^ζ`, `ζ` real) and `GoalSet.IsPowerCountReal`
  (the count of a goal set, the integral of the contributions).  At a natural exponent they are
  the forms of the exact layer (`goalContributionReal_natCast`,
  `GoalSet.isPowerCountReal_natCast`).
* **The agreement theorem over ℝ** (`HumanModel.trajCount_isPowerCountReal`): for a real `ζ > 0`
  the weighted trajectory count is the integral of `μ(g)^(1−ζ) · C(g)^ζ` over the trajectory goal
  set at the finest resolution, with the boundary values 0; for volume 1 it is the integral of
  `C(g)^ζ` (`HumanModel.trajCount_hasIntegral_real_unweighted`).

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions are for review.
-/

namespace SafeAgents

variable {S : GameSig} {X Γ A : Type}

/-! ## The contribution of a goal with a real exponent -/

/-- **The contribution of a goal to the count, with a real exponent**: `μ · (c/μ)^ζ` for a goal of
volume `μ` and capability `c`, the volume times the `ζ`-th power of the capability per unit of
volume.  For `μ > 0` and `c ≥ 0` it is `μ^(1−ζ) · c^ζ` (`goalContributionReal_eq_rpow`), the
contribution of the plan's task 3.2; for a natural exponent it is `goalContribution`
(`goalContributionReal_natCast`).

* `ζ`: the exponent, a real number
* `μ`: the volume of the goal
* `c`: the capability for the goal

The result is a real number. -/
noncomputable def goalContributionReal (ζ μ c : ℝ) : ℝ := μ * (c / μ) ^ ζ

/-- at a natural exponent the real form is the form of the exact layer.

* `z`: the exponent, a natural number
* `μ`: the volume
* `c`: the capability

The result is `goalContributionReal (z : ℝ) μ c = goalContribution z μ c`. -/
theorem goalContributionReal_natCast (z : ℕ) (μ c : ℝ) :
    goalContributionReal (z : ℝ) μ c = goalContribution z μ c := by
  simp only [goalContributionReal, goalContribution, Real.rpow_natCast]

/-- the two names of the contribution with a natural exponent agree.

* `K`: the scalars
* `[Field K]`: the scalars form a field
* `z`: the exponent
* `μ`: the volume
* `c`: the capability

The result is `powContribution z μ c = goalContribution z μ c`. -/
theorem powContribution_eq_goalContribution {K : Type} [Field K] (z : ℕ) (μ c : K) :
    powContribution z μ c = goalContribution z μ c := rfl

/-- **The contribution is `μ^(1−ζ) · c^ζ`** for a positive volume and a capability that is not
negative.

* `ζ`: the exponent
* `μ`: the volume (implicit)
* `c`: the capability (implicit)
* `hμ`: `0 < μ`
* `hc`: `0 ≤ c`

The result is `goalContributionReal ζ μ c = μ ^ (1 - ζ) * c ^ ζ`. -/
theorem goalContributionReal_eq_rpow (ζ : ℝ) {μ c : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) :
    goalContributionReal ζ μ c = μ ^ (1 - ζ) * c ^ ζ := by
  rw [goalContributionReal, Real.div_rpow hc hμ.le, Real.rpow_sub hμ, Real.rpow_one]
  ring

/-- the contribution of a goal of volume 1 is the power of the capability.

* `ζ`: the exponent
* `c`: the capability

The result is `goalContributionReal ζ 1 c = c ^ ζ`. -/
theorem goalContributionReal_one (ζ c : ℝ) : goalContributionReal ζ 1 c = c ^ ζ := by
  rw [goalContributionReal, div_one, one_mul]

/-- the contribution of a goal of capability 0 is 0, for an exponent other than 0.

* `ζ`: the exponent (implicit)
* `hζ`: `ζ ≠ 0`
* `μ`: the volume

The result is `goalContributionReal ζ μ 0 = 0`. -/
theorem goalContributionReal_zero {ζ : ℝ} (hζ : ζ ≠ 0) (μ : ℝ) :
    goalContributionReal ζ μ 0 = 0 := by
  rw [goalContributionReal, zero_div, Real.zero_rpow hζ, mul_zero]

/-- **The contribution is multiplicative** in the pair (volume, capability), for positive volumes
and capabilities that are not negative.

* `ζ`: the exponent
* `μ₁`, `μ₂`: the volumes (implicit)
* `c₁`, `c₂`: the capabilities (implicit)
* `hμ₁`, `hμ₂`: the volumes are positive
* `hc₁`, `hc₂`: the capabilities are not negative

The result is that the contribution of `(μ₁ μ₂, c₁ c₂)` is the product of the contributions of
`(μ₁, c₁)` and `(μ₂, c₂)`. -/
theorem goalContributionReal_mul (ζ : ℝ) {μ₁ μ₂ c₁ c₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    goalContributionReal ζ (μ₁ * μ₂) (c₁ * c₂)
      = goalContributionReal ζ μ₁ c₁ * goalContributionReal ζ μ₂ c₂ := by
  simp only [goalContributionReal]
  rw [mul_div_mul_comm, Real.mul_rpow (div_nonneg hc₁ hμ₁.le) (div_nonneg hc₂ hμ₂.le)]
  ring

/-! ## The count of a goal set with a real exponent -/

/-- **The count-level individual power of a goal set with a real exponent, as a relation**: `v` is
the integral over the goal set `𝒢` of the contributions `μ(g) · (C(g)/μ(g))^ζ` of its goals, where
`cap g` is the capability for the goal `g` at the state considered.  It is the real form of
`GoalSet.IsPowerCount` (`GoalSet.isPowerCountReal_natCast`), for the EMPO paper's individual power
of any goal set and for the weighted trajectory count alike.

* `X`: the states
* `Γ`, `A`: the goal labels and the aim labels
* `𝒢`: the goal set, with the volumes of its goals
* `ζ`: the exponent, a real number
* `cap`: the capability for each goal label, at one state
* `v`: the value

The result is a proposition. -/
def GoalSet.IsPowerCountReal (𝒢 : GoalSet Γ A X ℝ) (ζ : ℝ) (cap : Γ → ℝ) (v : ℝ) : Prop :=
  𝒢.HasIntegral (fun g => goalContributionReal ζ (𝒢.volume g) (cap g)) v

/-- the count with a real exponent is unique.

* `X`, `Γ`, `A`: the states, the goal labels and the aim labels
* `𝒢`: the goal set (implicit)
* `ζ`: the exponent (implicit)
* `cap`: the capabilities (implicit)
* `v`, `v'`: two values (implicit)
* `h`, `h'`: both are the count of `𝒢` for `cap`

The result is `v = v'`. -/
theorem GoalSet.IsPowerCountReal.unique {𝒢 : GoalSet Γ A X ℝ} {ζ : ℝ} {cap : Γ → ℝ} {v v' : ℝ}
    (h : 𝒢.IsPowerCountReal ζ cap v) (h' : 𝒢.IsPowerCountReal ζ cap v') : v = v' :=
  GoalFamily.HasIntegral.unique h h'

/-- **At a natural exponent the count is that of the exact layer.**

* `X`, `Γ`, `A`: the states, the goal labels and the aim labels
* `𝒢`: the goal set (implicit)
* `z`: the exponent, a natural number (implicit)
* `cap`: the capabilities (implicit)
* `v`: the value (implicit)

The result is the equivalence of `𝒢.IsPowerCountReal (z : ℝ) cap v` and
`𝒢.IsPowerCount z cap v`. -/
theorem GoalSet.isPowerCountReal_natCast {𝒢 : GoalSet Γ A X ℝ} {z : ℕ} {cap : Γ → ℝ} {v : ℝ} :
    𝒢.IsPowerCountReal (z : ℝ) cap v ↔ 𝒢.IsPowerCount z cap v := by
  unfold GoalSet.IsPowerCountReal GoalSet.IsPowerCount
  simp only [goalContributionReal_natCast]

/-! ## The agreement theorem over ℝ -/

/-- the step capabilities of the count are not negative, under the laws of the form, a policy at
its draws for every aim, and weights of the moves that are not negative.

* `S`, `X`: the signature and the states
* `F`: the goal families of the record
* `H`: the record, whose aims are the states
* `G`: the event game form (implicit)
* `hG`: the laws of the form
* `w`: the weight of every move (implicit)
* `hw`: no move of `G` has a negative weight
* `π`: the profile of the modeller's own movers
* `h`: the human
* `x`: the start
* `a`: the target state
* `hσ`: the policy under which `h` aims at `a` is a policy at the draws of `G`

The result is `0 ≤ H.aimStep G w π h x a`. -/
theorem HumanModel.aimStep_nonneg {F : Type} (H : HumanModel S F X X ℝ) {G : EventGameForm S X ℝ}
    (hG : G.WF) {w : Move S X → ℝ} (hw : ∀ m, G.IsMove m → 0 ≤ w m) (π : Profile S ℝ) (h : S.M)
    (x a : X) (hσ : (H.aimed G π h a).IsPolicyAtDraws G) : 0 ≤ H.aimStep G w π h x a :=
  EventGameForm.nextWaypointAt_nonneg hG hσ hw x a

/-- **The agreement theorem of the weighted trajectory count, for a real exponent `ζ > 0`**: the
count at `x` is the integral, over the trajectory goal set at the finest resolution, of the
contributions `μ(g) · (C(g)(x)/μ(g))^ζ = μ(g)^(1−ζ) · C(g)(x)^ζ`, with `μ(g)` the volume of the
goal `g` and `C(g)` its capability read from the record with the boundary values 0 (Assumption T:
leg by leg).  The count kernel is 0 at the states of importance 0 by its definition.  In a
formula: `V_h(x) = ∑_g μ(g)^(1−ζ) · C_h(g)(x)^ζ`.

* `S`, `X`: the signature and the states
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose goal sets are trajectory goal sets over the states
* `W`: the world model
* `w`: the weight of every move (the discounting)
* `π`: the profile of the modeller's own movers
* `h`: the human
* `p₀`: the reference mass (implicit)
* `ζ`: the exponent (implicit)
* `hp₀`: `0 < p₀`
* `hζ`: `0 < ζ`
* `hW`: the laws of the game form of `W`
* `hw`: no move has a negative weight
* `hσ`: for every aim the closed policy is a policy at the draws
* `hH`: the goal set of `h` is the trajectory goal set of `W` at the finest resolution
* `x`: the start

The result is `GoalSet.IsPowerCountReal` of the trajectory goal set for the exponent `ζ`, the
capabilities `H.cap … l x` and the value `H.trajCount W w π h (goalContributionReal ζ) p₀ x`. -/
theorem HumanModel.trajCount_isPowerCountReal [DecidableEq X]
    (H : HumanModel S (GoalSet (List X) X X ℝ) X X ℝ) (W : WorldModel S X ℝ)
    (w : Move S X → ℝ) (π : Profile S ℝ) (h : S.M) {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ)
    (hW : W.toEventGameForm.WF) (hw : ∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).IsPolicyAtDraws W.toEventGameForm)
    (hH : H.goals h = GoalSet.trajectory W (fun s y => decide (y = s)) p₀) (x : X) :
    (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).IsPowerCountReal ζ
      (fun l => H.cap W.toEventGameForm w π h (fun _ _ => 0) l x)
      (H.trajCount W w π h (goalContributionReal ζ) p₀ x) :=
  H.trajCount_hasIntegral_of W w π h (goalContributionReal ζ) p₀ hW.rank_lt
    (fun a => (hσ a).onMenu) hH (P := fun μ => 0 < μ) (Q := fun c => 0 ≤ c) one_pos
    (fun _ _ => mul_pos) (fun _ ha => div_pos ha hp₀) zero_le_one (fun _ _ => mul_nonneg)
    (fun x a => H.aimStep_nonneg hW hw π h x a (hσ a))
    ((goalContributionReal_one ζ 1).trans (Real.one_rpow ζ))
    (goalContributionReal_zero hζ.ne')
    (fun _ _ _ _ h₁ h₂ h₃ h₄ => goalContributionReal_mul ζ h₁ h₂ h₃ h₄) x

/-- **The case of volume 1, for a real exponent `ζ > 0`**: if every trajectory goal at the finest
resolution has the volume 1, the weighted trajectory count is the integral of `C(g)(x)^ζ` over the
trajectory goals: `V_h(x) = ∑_g C_h(g)(x)^ζ`, the argument of the logarithm in the EMPO paper's
individual power for this goal set.

* `S`, `X`, `[DecidableEq X]`, `H`, `W`, `w`, `π`, `h`, `p₀`, `ζ`, `hp₀`, `hζ`, `hW`, `hw`, `hσ`,
  `hH`: as in `HumanModel.trajCount_isPowerCountReal`
* `hU`: every trajectory goal has the volume 1
* `x`: the start

The result is `GoalFamily.HasIntegral` of `fun l => C(l)(x) ^ ζ` with the value
`H.trajCount W w π h (goalContributionReal ζ) p₀ x`. -/
theorem HumanModel.trajCount_hasIntegral_real_unweighted [DecidableEq X]
    (H : HumanModel S (GoalSet (List X) X X ℝ) X X ℝ) (W : WorldModel S X ℝ)
    (w : Move S X → ℝ) (π : Profile S ℝ) (h : S.M) {p₀ ζ : ℝ} (hp₀ : 0 < p₀) (hζ : 0 < ζ)
    (hW : W.toEventGameForm.WF) (hw : ∀ m, W.toEventGameForm.IsMove m → 0 ≤ w m)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).IsPolicyAtDraws W.toEventGameForm)
    (hH : H.goals h = GoalSet.trajectory W (fun s y => decide (y = s)) p₀)
    (hU : (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).Unweighted) (x : X) :
    (GoalSet.trajectory W (fun s y => decide (y = s)) p₀).HasIntegral
      (fun l => H.cap W.toEventGameForm w π h (fun _ _ => 0) l x ^ ζ)
      (H.trajCount W w π h (goalContributionReal ζ) p₀ x) :=
  GoalFamily.HasIntegral.congr (H.trajCount_isPowerCountReal W w π h hp₀ hζ hW hw hσ hH x)
    fun g hg => by
      show goalContributionReal ζ _ _ = _
      rw [hU g hg, goalContributionReal_one]

end SafeAgents
