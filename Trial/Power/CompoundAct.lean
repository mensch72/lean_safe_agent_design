import Trial.Power.CompoundLow

/-!
# Trial: the value of the robot's actions on the compound model, at count level

The count-level part of `Q_r` of the candidate metric (the public note "A candidate power metric
for a hierarchy of models", section "The robot's rule"), over any field; `Q_r` itself and the soft
rule are in `Trial/Power/CompoundMetric.lean`.

* `Hierarchy.afterLow v a s`: the expectation inside the logarithm of the note's `Q_r(s, a)`, the
  value `v` (here `V_L`) expected at the settled situation after the move, given the action `a`.
* `Hierarchy.actLow low tw discR v a s`: the variant that counts the move itself, its
  powerlessness and its discount.
* `lowCount_mix`: if the behaviour of a model at `s` is the mean of its behaviours given the
  robot's actions with weights `p`, then `V_L(s) = ∑_a p(a) actLow … a s`. So `actLow` is the value
  of the action in the recursion of `V_L`; `afterLow` leaves out the duration of the move.
* `actLow_of_duration`: if every move given `a` has the duration `d`, then
  `actLow = low(s) tw(d) + discR(d) afterLow`. So with one duration for all actions the two order
  the actions alike. With different durations they need not: `afterLow` depends on the law of the
  landing only (`afterLow_congr`), while `actLow` also weighs the time that the move takes.
* The rule of the note reads `afterLow` (ruling 118). Where the time that an action takes passes in
  the state after the choice, the value of that state counts it, and nothing is left out.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace Hierarchy

variable {K D H A Ar ι : Type} {St : ι → Type} [Field K] (Hy : Hierarchy K D H A Ar ι St)

/-- **The value expected after an action**, the expectation in the note's
`Q_r(s, a) = −(1/η) log₂ E[∑_s′ R(s′ | s, x′) V_L(s′) | a]`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `v`: a value of the situations, `V_L` in the note
* `a`: the action of the robot
* the last argument: the situation

The result is a scalar (0 for the empty list, which is no situation). -/
noncomputable def afterLow (v : Sit ι St → K) (a : Ar) : Sit ι St → K
  | [] => 0
  | ix :: up => Meas.expect ((Hy.model ix.1).moveLawOf ix.2 a) fun m =>
      Meas.expect (Hy.settle ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) v

/-- **The value of an action with its move**: the powerlessness of the move and the discounted
value after it, `E[low(s) tw(D) + discR(D) ∑_s′ R(s′ | s, x′) v(s′) | a]`, a variant of the note's
expectation beside `afterLow`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `low`, `tw`, `discR`: as in `Hierarchy.lowCount`
* `v`: a value of the situations, `V_L` in the note
* `a`: the action of the robot
* the last argument: the situation

The result is a scalar (0 for the empty list, which is no situation). -/
noncomputable def actLow (low : Sit ι St → K) (tw discR : D → K) (v : Sit ι St → K) (a : Ar) :
    Sit ι St → K
  | [] => 0
  | ix :: up => Meas.expect ((Hy.model ix.1).moveLawOf ix.2 a) fun m => low (ix :: up) * tw m.1 +
      discR m.1 * Meas.expect (Hy.settle ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) v

/-- **`V_L` is the mean of the values of the actions with their moves**: at a settled situation off
the edge at which the behaviour under `π⁰_H` and `π_r` is the mean of the behaviours given the
robot's action, with the probabilities `p` of the actions.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `hh`, `hf`: the rank laws
* `low`, `tw`, `discR`, `VLbar`: as in `Hierarchy.lowCount`
* `ix`: the state of the finest model (implicit)
* `up`: the chain above (implicit)
* `hs`: the situation `ix :: up` is settled
* `ht`: the state of the finest model is not terminal
* `p`: the probabilities of the robot's actions
* `hp`: `moveLaw` is the mean of `moveLawOf` over the menu with the weights `p`

The result is `V_L(s) = ∑ a ∈ menu, p a * Hy.actLow … a s`. -/
theorem lowCount_mix (hh : Hy.HandLaw) (hf : Hy.FlowLaw) (low : Sit ι St → K)
    (tw discR : D → K) (VLbar : Sit ι St → K) {ix : Σ i, St i} {up : Sit ι St}
    (hs : Hy.hand (ix :: up) = none) (ht : (Hy.model ix.1).terminal ix.2 = false) (p : Ar → K)
    (hp : (Hy.model ix.1).moveLaw ix.2 =
      ∑ a ∈ (Hy.model ix.1).robotMenu ix.2, p a • (Hy.model ix.1).moveLawOf ix.2 a) :
    Hy.lowCount low tw discR VLbar (ix :: up) =
      ∑ a ∈ (Hy.model ix.1).robotMenu ix.2,
        p a * Hy.actLow low tw discR (Hy.lowCount low tw discR VLbar) a (ix :: up) := by
  rw [Hy.lowCount_handover hh hf low tw discR VLbar hs ht, hp, compound_expect_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Meas.expect_smul, smul_eq_mul]
  rfl

/-- **The two values of an action when its move has a fixed duration `d`**: the value with the move
is `low(s) tw(d) + discR(d)` times the value after the move. For `discR d > 0` this is increasing
in the value after the move.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `low`, `tw`, `discR`: as in `Hierarchy.lowCount`
* `v`: a value of the situations
* `a`: the action of the robot
* `ix`: the state of the finest model
* `up`: the chain above
* `hm`: the law of the move given `a` has the mass 1
* `d`: the duration
* `hd`: every move given `a` has the duration `d`

The result is that equation. -/
theorem actLow_of_duration (low : Sit ι St → K) (tw discR : D → K) (v : Sit ι St → K) (a : Ar)
    (ix : Σ i, St i) (up : Sit ι St) (hm : Meas.mass ((Hy.model ix.1).moveLawOf ix.2 a) = 1)
    (d : D) (hd : ∀ m ∈ ((Hy.model ix.1).moveLawOf ix.2 a).support, m.1 = d) :
    Hy.actLow low tw discR v a (ix :: up) =
      low (ix :: up) * tw d + discR d * Hy.afterLow v a (ix :: up) := by
  have e : Hy.actLow low tw discR v a (ix :: up) =
      Meas.expect ((Hy.model ix.1).moveLawOf ix.2 a) fun m => low (ix :: up) * tw d +
        discR d * Meas.expect (Hy.settle ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) v :=
    Meas.expect_congr fun m hm' => by rw [hd m hm']
  have e1 := Meas.expect_smul_fun (V := K) ((Hy.model ix.1).moveLawOf ix.2 a) (discR d)
    (fun m => Meas.expect (Hy.settle ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) v)
  simp only [smul_eq_mul] at e1
  rw [e, Meas.expect_add_fun, compound_expect_const, hm, mul_one, e1]
  rfl

/-- **`afterLow` does not see the duration of the move**: two actions with the same law of the
landing have the same expected value after them, whatever their durations. So under the note's `Q_r`
such actions are alike, also when one of them takes ten times as long.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `v`: the values of the settled situations
* `a`, `b`: two actions of the robot (implicit)
* `ix`, `up`: the finest state and the chain above it (implicit)
* `hab`: the laws of the landing under the two actions agree

The result is `Hy.afterLow v a (ix :: up) = Hy.afterLow v b (ix :: up)`. -/
theorem afterLow_congr (v : Sit ι St → K) {a b : Ar} {ix : Σ i, St i} {up : Sit ι St}
    (hab : Meas.map Prod.snd ((Hy.model ix.1).moveLawOf ix.2 a) =
      Meas.map Prod.snd ((Hy.model ix.1).moveLawOf ix.2 b)) :
    Hy.afterLow v a (ix :: up) = Hy.afterLow v b (ix :: up) := by
  have e : ∀ c, Hy.afterLow v c (ix :: up) =
      Meas.expect (Meas.map Prod.snd ((Hy.model ix.1).moveLawOf ix.2 c)) fun x' =>
        Meas.expect (Hy.settle ((⟨ix.1, x'⟩ : Σ i, St i) :: up)) v := fun c => by
    rw [Meas.expect_map]
    rfl
  rw [e, e, hab]

end Hierarchy

end SafeAgents
