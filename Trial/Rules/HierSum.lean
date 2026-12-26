import Trial.Rules.HierDegree

/-!
# The avoidable part of the chance of harm, on a hierarchy of models (trial)

In the first reading the contributions to a harm say by how much each choice of the robot raises the
least chance of harm that it can still reach (`HierProposal.harmLeast`). Over a whole play on a
hierarchy of models their expected sum is **exactly** the chance of harm less the least chance at
the start (`HierProposal.harmChance_eq_sum`). So the expected degree of responsibility of
`HierProposal.predicted_degree` is the part of the chance of harm that the robot could have avoided.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Nothing is adopted.
-/

namespace SafeAgents

open Hierarchy Constrained
open HierProposal (meanAct)

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St}

/-- **A function whose rises are the costs of the choices.** Suppose that at the edge it is the
number that is read there, that a hand-over does not change it on average, and that with a move it
rises on average by `ℓ(s,a)`. Then the mean of the number at the end is its value at the start plus
the expected sum of `ℓ`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the open hierarchy of models (implicit)
* `hN`: the laws of the data
* `p`, `hp`: a policy that gives laws on the menus
* `f`, `e`: the function, and the number that is read at the end
* `ℓ`: what a choice costs
* `h0`, `h1`, `h2`: the three assumptions
* `s`: the situation

The result is an equation. -/
theorem endMean_eq_add (hN : N.Ok) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) {f e : Sit ι St → ℝ}
    {ℓ : Sit ι St → Ar → ℝ} (h0 : ∀ s, N.base.hand s = none → N.base.atEdge s = true → e s = f s)
    (h1 : ∀ s μ, N.base.hand s = some μ → f s = Meas.expect μ f)
    (h2 : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, N.after f s a = f s + ℓ s a) (s : Sit ι St) :
    N.endMean e p s = f s + N.playSum ℓ p s := by
  refine hier_induction hN (T := fun s => N.endMean e p s = f s + N.playSum ℓ p s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [endMean, playSum, back_hand hN _ _ p hμ, back_hand hN _ _ p hμ, h1 s μ hμ,
      ← Meas.expect_add_fun]
    exact Meas.expect_congr ih
  · rw [endMean, playSum, back_edge _ _ p hs he, back_edge _ _ p hs he, add_zero, h0 s hs he]
  · have hq := hp s hs
    rw [endMean_move hN e p hs, playSum_move hN ℓ p hs]
    refine Eq.trans ?_ ((OpenHier.meanAct_lin _ _ (fun _ => f s)
      (fun a => ℓ s a + N.after (N.playSum ℓ p) s a) 1 1).trans
        (by rw [one_mul, one_mul, OpenHier.meanAct_const hq]))
    refine Finset.sum_congr rfl fun a ha => congrArg (p s a * ·) ?_
    have h3 : N.after (N.endMean e p) s a =
        N.after (fun s' => 1 * f s' + 1 * N.playSum ℓ p s') s a :=
      mean_congr (leads_move hN hs ha) fun _ s' h => (ih s' h).trans (by rw [one_mul, one_mul])
    rw [h3, after_lin, h2 s hs a ha]
    ring

end OpenHier

namespace HierProposal

variable {B Γ Θ : Type} {D : HierProposal H A Ar B Γ Θ ι St}

/-- **The avoidable part of the chance of harm is the expected sum of the contributions**, in the
first reading: over the whole play the chance of harm under a policy exceeds the least chance that
the robot could reach by exactly this sum. It holds for every policy.

* `H`, `A`, `Ar`, `ι`, `St`, `B`, `Γ`, `Θ`: the players, the players' actions, the robot's actions,
  the names of the models, the states of each model, what the overseer can do, the goals that the
  principal may have at present, the types that the principal may have (implicit)
* `D`: the data of the rule on the hierarchy (implicit)
* `hD`: the laws of the data
* `p`, `hp`: a policy that gives laws on the menus
* `s`: the situation

The result is `P(harm) = V(s) + E[Σ ρ]`. -/
theorem harmChance_eq_sum (hD : D.Ok) {p : Sit ι St → Ar → ℝ} (hp : D.hier.Laws p) (s : Sit ι St) :
    D.harmChance p s = D.leastHarm s + D.hier.playSum (D.harmLeast p) p s :=
  OpenHier.endMean_eq_add hD.hier hp (fun _ hs he => (OpenHier.back_edge _ _ _ hs he).symm)
    (fun _ _ hμ => OpenHier.back_hand hD.hier _ _ _ hμ)
    (fun s _ a _ => by
      show D.hier.after D.leastHarm s a =
        D.leastHarm s + (D.hier.after D.leastHarm s a - D.leastHarm s)
      ring) s

end HierProposal

end SafeAgents
