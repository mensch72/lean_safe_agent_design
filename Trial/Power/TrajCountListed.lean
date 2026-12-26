import Trial.Examples.PowerCount
import Trial.Power.IPPointwise
import Trial.Power.TrajCountPower

/-!
# Trial: the counts of listed goals are one quantity (task 3.2 (b))

Two files of the trial library write the sum `∑_{g ∈ 𝒢_h} C_h^g(s)^ζ` for the listed goals of a
model of the Round domain: `RoundGACObject.powerCount` (`Trial/Power/IPPointwise.lean`) and
`PowerCount.countPower` (`Trial/Examples/PowerCount.lean`).  The form with volumes and a real
exponent is `GoalSet.IsPowerCountReal`, in which the agreement theorem of the weighted trajectory
count is stated.

* `RoundGACObject.powerCount_eq_countPower`: the first two are equal, over any scalars.
* `GoalSet.listed_isPowerCountReal`: for listed goals with volumes, a real exponent and any
  capability, the power count is the sum over the list.
* `PowerCount.countPower_isPowerCountReal`: with volume 1 and a natural exponent it is `countPower`.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions they use are for review.
-/

namespace SafeAgents

variable {n : ℕ} {St Ar Ah Γ X K : Type}

/-- **The two sums of powers over the listed goals are equal.**

* `[Semiring K]`: `K` is a semiring
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars (implicit), `[Semiring K]`: the scalars form a semiring
* `C`: goal-attainment capability on the Round domain
* `z`: the exponent, a natural number
* `M`, `πr`, `h`, `s`: the model, the robot's policy, the human and the state

The result is `C.powerCount z M πr h s = countPower M (C.val M πr) z h s`. -/
theorem RoundGACObject.powerCount_eq_countPower [Semiring K] (C : RoundGACObject K) (z : ℕ)
    (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (h : Fin n) (s : St) :
    C.powerCount z M πr h s = PowerCount.countPower M (C.val M πr) z h s := rfl

/-- **The power count of listed goals with volumes** is the sum over the list, for a real exponent.

* `hg`: `goals.Nodup`
* `Γ`, `X`: the goal labels and the states (implicit)
* `goals`: the listed goals (implicit), `hg`: no goal is listed twice
* `target`, `volume`: the target set and the volume of each goal
* `ζ`: the exponent
* `cap`: the capability of each goal

The result is `IsPowerCountReal` for the sum of the contributions `μ(g) (C(g)/μ(g))^ζ`. -/
theorem GoalSet.listed_isPowerCountReal {goals : List Γ} (hg : goals.Nodup)
    (target : Γ → X → Bool) (volume : Γ → ℝ) (ζ : ℝ) (cap : Γ → ℝ) :
    (GoalSet.listed goals target volume).IsPowerCountReal ζ cap
      (goals.map fun g => goalContributionReal ζ (volume g) (cap g)).sum :=
  GoalSet.listed_hasIntegral hg target volume _

/-- **`countPower` is the power count of the goal set with volume 1**, at a natural exponent.

* `X`: the states (implicit)
* `hg`: `(M.goals h).Nodup`
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `RoundGACObject.powerCount_eq_countPower` (implicit), `X`: the
  states of the target sets (implicit)
* `M`: the model
* `C`: the capability, `C h g s` for the human `h`, the goal `g` and the state `s`
* `z`: the exponent, a natural number
* `h`, `s`: the human and the state, `hg`: no goal of `h` is listed twice
* `target`: the target set of each goal

The result is `IsPowerCountReal` for `countPower M C z h s`, at the exponent `z`. -/
theorem PowerCount.countPower_isPowerCountReal (M : RoundModel n St Ar Ah Γ ℝ)
    (C : Fin n → Γ → St → ℝ) (z : ℕ) (h : Fin n) (s : St) (hg : (M.goals h).Nodup)
    (target : Γ → X → Bool) :
    (GoalSet.listed (M.goals h) target fun _ => (1 : ℝ)).IsPowerCountReal z (fun g => C h g s)
      (PowerCount.countPower M C z h s) := by
  have h1 := GoalSet.listed_isPowerCountReal hg target (fun _ => (1 : ℝ)) z fun g => C h g s
  simp only [goalContributionReal_one, Real.rpow_natCast] at h1
  exact h1

end SafeAgents
