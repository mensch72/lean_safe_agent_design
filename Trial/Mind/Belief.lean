import Trial.Aspiration.Rule
import Trial.Models.Inputs

/-!
# Trial: the AI player's memory and its updating rules (plan task 2.5)

The specification is `notes/mind.md`, Sections 1.1 and 2.  Nothing here changes the core or
another trial file.  The updating rule is a parameter of the AI player, as the decision rule is;
the Bayes filter is one candidate rule (`bayes`), studied together with other candidates against
candidate axioms.

* **Sensors and views.**  `Sensor`, `Sensor.ofMove`, `view`, `ownSensor`, `SeesOwnPlay`.
* **The occupation measure** (L14).  `occ` through `linValue` with values in `Meas K X`; its
  defining equation `occ_eq`; `occ_eq_pathLaw` (statement, task 5.2).
* **The Bayes candidate in forward form.**  `bayesStep`, `fwd`, `fwdNormal` with
  `fwdNormal_toFinsupp`; `viewMass`; `fwd_eq_viewMass` (statement, task 5.2).
* **The posterior in product form** (L9 (c)).  `IsPosteriorOf`, `normalise`,
  `normalise_isPosteriorOf`, `normalise_isProb`, `normalise_zero`, `normalise_fold`.
* **The memory as a state component** (L2).  `MemoryOf`, `RecordsView`, `MemTicks`, `fibre`,
  `IsBeliefAt`, `fibre_mass_le_one`, `fwd_eq_fibre` (statement, task 5.2), `withMind`,
  `augment_wf`, `mindPolicy`, `ReadsMind`; `Filter`, `Filter.IsBayes`, `Filter.history`,
  `Filter.exact` (statement, task 5.2); `reachableBeliefs`.
* **The own policy** (question C19).  `bayesStepFree`, `fwdFree`, `fwdFree_update`, `WithinMem`,
  `fwd_factor` (statement, task 5.2), `posterior_update`; the example `Forgetful`.
* **Updating rules.**  `UpdateRule`, `UpdateRule.run`, `Filter.Implements`; candidates `bayes`,
  `noUpdate`, `predictOnly`, `resetAt`, `partialBayes`; candidate axioms `AgreesAtPositive`,
  `ProductForm`, `StaysProb`, `OrderIndependent`, `PathConsistent`, `Filter.Ticks`; which
  candidates satisfy which (proofs, and counterexamples on `Forgetful` by the kernel).
* **Route I.**  `GameSig.withInfo`, `augmentInfo`, `augmentInfo_isMove`, `augmentInfo_rankLaw`,
  `augmentInfo_step`, `perfectRecall_of_recordsView`.
* **Hypotheses ϑ.**  `HypFixed`, `withRoot`, `withRoot_wf`, `pathLawFrom_withRoot`,
  `fwd_withRoot`; the example `Coin`, by the kernel.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem Y : Type}

/-! ### Small facts on weighted lists (list level) -/

namespace FD

variable {α β γ : Type}

/-- mapping twice is mapping by the composite: `(d.map f).map g = d.map (g ∘ f)`.

* `K`: the weights
* `α`, `β`, `γ`: the points before, between and after the two maps
* `f`, `g`: the first and the second map
* `d`: the weighted list

The result is the equation of the two weighted lists. -/
theorem map_map (f : α → β) (g : β → γ) (d : FinDist K α) :
    (d.map f).map g = d.map (g ∘ f) := by
  simp [FinDist.map, List.map_map, Function.comp_def]

/-- binding after a map is binding with the composite:
`(d.map f).bind k = d.bind (k ∘ f)`.

* `K`: the weights
* `α`, `β`, `γ`: the points of `d`, of its image and of the kernel's lists
* `[Mul K]`: the product of weights in `bind`
* `f`: the map
* `d`: the weighted list
* `k`: the kernel, a weighted list for each point of `β`

The result is the equation of the two weighted lists. -/
theorem bind_map [Mul K] (f : α → β) (d : FinDist K α) (k : β → FinDist K γ) :
    (d.map f).bind k = d.bind (k ∘ f) := by
  simp [FinDist.map, FinDist.bind, List.flatMap_map]

/-- mapping after a bind is binding with mapped lists:
`(d.bind k).map f = d.bind (fun a => (k a).map f)`.

* `K`: the weights
* `α`, `β`, `γ`: the points of `d`, of the kernel's lists and of the image
* `[Mul K]`: the product of weights in `bind`
* `d`: the weighted list
* `k`: the kernel
* `f`: the map

The result is the equation of the two weighted lists. -/
theorem map_bind [Mul K] (d : FinDist K α) (k : α → FinDist K β) (f : β → γ) :
    (d.bind k).map f = d.bind fun a => (k a).map f := by
  simp [FinDist.map, FinDist.bind, List.map_flatMap, List.map_map, Function.comp_def]

/-- filtering after a bind is binding with filtered lists:
`(d.bind k).filter p = d.bind (fun a => (k a).filter p)`.

* `K`: the weights
* `α`, `β`: the points of `d` and of the kernel's lists
* `[Mul K]`: the product of weights in `bind`
* `d`: the weighted list
* `k`: the kernel
* `p`: the test that keeps an entry

The result is the equation of the two weighted lists. -/
theorem filter_bind [Mul K] (d : FinDist K α) (k : α → FinDist K β) (p : β → Bool) :
    (d.bind k).filter p = d.bind fun a => (k a).filter p := by
  simp [FinDist.filter, FinDist.bind, List.filter_flatMap, List.filter_map, Function.comp_def]

/-- filtering after a map is mapping after filtering by the composite test:
`(d.map f).filter p = (d.filter (p ∘ f)).map f`.

* `K`: the weights
* `α`, `β`: the points of `d` and of its image
* `f`: the map
* `d`: the weighted list
* `p`: the test on the image

The result is the equation of the two weighted lists. -/
theorem filter_map (f : α → β) (d : FinDist K α) (p : β → Bool) :
    (d.map f).filter p = (d.filter (p ∘ f)).map f := by
  simp [FinDist.filter, FinDist.map, List.filter_map, Function.comp_def]

/-- binding with pointwise equal kernels gives equal lists.

* `K`: the weights
* `α`, `β`: the points of `d` and of the kernels' lists
* `[Mul K]`: the product of weights in `bind`
* `d`: the weighted list
* `k`, `k'`: the two kernels
* `h`: `k a = k' a` for every `a`

The result is `d.bind k = d.bind k'`. -/
theorem bind_congr [Mul K] (d : FinDist K α) {k k' : α → FinDist K β} (h : ∀ a, k a = k' a) :
    d.bind k = d.bind k' := by
  rw [funext h]

/-- a map keeps the mass: `(d.map f).mass = d.mass`.

* `K`: the weights
* `α`, `β`: the points of `d` and of its image
* `[AddMonoid K]`: the sum of the weights
* `f`: the map
* `d`: the weighted list

The result is the equation of the masses. -/
theorem mass_map [AddMonoid K] (f : α → β) (d : FinDist K α) : (d.map f).mass = d.mass := by
  simp [FinDist.mass, FinDist.map, List.map_map, Function.comp_def]

/-- a map of a non-negative list is non-negative.

* `K`: the weights
* `α`, `β`: the points of `d` and of its image
* `[Zero K]`, `[LE K]`: the order in which the weights are non-negative
* `f`: the map
* `d`: the weighted list
* `h`: `d` is non-negative

The result is that `d.map f` is non-negative. -/
theorem nonNeg_map [Zero K] [LE K] (f : α → β) {d : FinDist K α} (h : d.NonNeg) :
    (d.map f).NonNeg := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact h q hq

/-- a filter of a non-negative list is non-negative.

* `K`: the weights
* `α`: the points
* `[Zero K]`, `[LE K]`: the order of the weights
* `p`: the test that keeps an entry
* `d`: the weighted list
* `h`: `d` is non-negative

The result is that `d.filter p` is non-negative. -/
theorem nonNeg_filter [Zero K] [LE K] (p : α → Bool) {d : FinDist K α} (h : d.NonNeg) :
    (d.filter p).NonNeg := fun q hq => h q (List.mem_filter.1 hq).1

/-- a bind of non-negative lists is non-negative.

* `K`: the weights
* `α`, `β`: the points of `d` and of the kernel's lists
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `d`: the weighted list
* `k`: the kernel
* `hd`: `d` is non-negative
* `hk`: every list `k a` is non-negative

The result is that `d.bind k` is non-negative. -/
theorem nonNeg_bind [Semiring K] [PartialOrder K] [IsOrderedRing K] {d : FinDist K α}
    {k : α → FinDist K β} (hd : d.NonNeg) (hk : ∀ a, (k a).NonNeg) : (d.bind k).NonNeg := by
  intro q hq
  obtain ⟨p, hp, r, hr, rfl⟩ := FinDist.mem_entries_bind.1 hq
  exact mul_nonneg (hd p hp) (hk p.1 r hr)

/-- reweighting by a constant multiplies the mass by it:
`(d.reweight fun _ => c).mass = d.mass * c`.

* `K`: the weights
* `α`: the points
* `[NonUnitalNonAssocSemiring K]`: sums and products of weights
* `c`: the constant
* `d`: the weighted list

The result is the equation of the masses. -/
theorem mass_reweight_const [NonUnitalNonAssocSemiring K] (c : K) (d : FinDist K α) :
    (d.reweight fun _ => c).mass = d.mass * c := by
  simp [FinDist.mass, FinDist.reweight, List.map_map, Function.comp_def, List.sum_map_mul_right]

/-- reweighting by a constant multiplies every weight by it:
`(d.reweight fun _ => c).weight a = d.weight a * c`.

* `K`: the weights
* `α`: the points
* `[DecidableEq α]`: the weight of a point sums its entries
* `[NonUnitalNonAssocSemiring K]`: sums and products of weights
* `c`: the constant
* `d`: the weighted list
* `a`: the point

The result is the equation of the weights. -/
theorem weight_reweight_const [DecidableEq α] [NonUnitalNonAssocSemiring K] (c : K)
    (d : FinDist K α) (a : α) : (d.reweight fun _ => c).weight a = d.weight a * c := by
  simp [FinDist.weight, FinDist.reweight, List.filter_map, Function.comp_def, List.map_map,
    List.sum_map_mul_right]

/-- a non-negative list of mass zero has only weights zero.

* `K`: the weights
* `α`: the points
* `[AddCommMonoid K]`, `[PartialOrder K]`, `[IsOrderedAddMonoid K]`: an ordered monoid of weights
* `d`: the weighted list
* `hd`: `d` is non-negative
* `hm`: the mass of `d` is 0
* `p`: an entry of `d`

The result is that every entry `p` of `d` has the weight `p.2 = 0`. -/
theorem weight_zero_of_mass_zero [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K]
    {d : FinDist K α} (hd : d.NonNeg) (hm : d.mass = 0) : ∀ p ∈ d.entries, p.2 = 0 := by
  intro p hp
  refine List.all_zero_of_le_zero_le_of_sum_eq_zero (l := d.entries.map Prod.snd) ?_ hm
    (List.mem_map.2 ⟨p, hp, rfl⟩)
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact hd q hq

/-- a non-negative list has a non-negative mass.

* `K`: the weights
* `α`: the points
* `[AddCommMonoid K]`, `[PartialOrder K]`, `[IsOrderedAddMonoid K]`: an ordered monoid of weights
* `d`: the weighted list
* `hd`: `d` is non-negative

The result is `0 ≤ d.mass`. -/
theorem mass_nonneg [AddCommMonoid K] [PartialOrder K] [IsOrderedAddMonoid K] {d : FinDist K α}
    (hd : d.NonNeg) : 0 ≤ d.mass := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  exact hd q hq

/-- reweighting by the constant `1` changes nothing.

* `K`: the weights
* `α`: the points
* `[MulOneClass K]`: the product and the 1 of the weights
* `d`: the weighted list

The result is `(d.reweight fun _ => 1) = d`, as lists. -/
theorem reweight_one [MulOneClass K] (d : FinDist K α) : (d.reweight fun _ => (1 : K)) = d := by
  obtain ⟨l⟩ := d
  simp [FinDist.reweight]

/-- binding the point mass at `a` with `k` gives `k a`.

* `K`: the weights
* `α`, `β`: the points of the point mass and of the kernel's lists
* `[MulOneClass K]`: the product and the 1 of the weights
* `a`: the point
* `k`: the kernel

The result is `(FinDist.pure a).bind k = k a`. -/
theorem pure_bind [MulOneClass K] (a : α) (k : α → FinDist K β) :
    (FinDist.pure a : FinDist K α).bind k = k a := by
  cases h : k a with
  | mk l => simp [FinDist.pure, FinDist.bind, h]

/-- binding with the empty kernel gives the empty list.

* `K`: the weights
* `α`, `β`: the points of `d` and of the (empty) kernel's lists
* `[Mul K]`: the product of weights in `bind`
* `d`: the weighted list

The result is `d.bind (fun _ => FinDist.zero) = FinDist.zero`. -/
theorem bind_zero [Mul K] (d : FinDist K α) :
    (d.bind fun _ => (FinDist.zero : FinDist K β)) = FinDist.zero := by
  simp [FinDist.bind, FinDist.zero]

end FD

/-! ### Sensors and views (Section 2.1) -/

/-- **a sensor**: what is perceived of a complete move, read from the event type, the pre-event
state, the action and the landing state (the arguments of the landing update of `augment`).

Mathematically a map `(e, y, a, x') ↦ ω`.

* `S`: the signature (event types and actions)
* `X`: the states
* `Ω`: the readings

The result is the type `S.E → X → S.A → X → Ω`. -/
abbrev Sensor (S : GameSig) (X Ω : Type) : Type := S.E → X → S.A → X → Ω

/-- the reading of a recorded move.

* `S`, `X`, `Ω`: the signature, the states and the readings
* `see`: the sensor
* `m`: the move

The result is `see m.e m.y m.a m.dst`. -/
def Sensor.ofMove (see : Sensor S X Ω) (m : Move S X) : Ω := see m.e m.y m.a m.dst

/-- a sensor read through a map of states (for a form whose states carry more).

* `S`, `X`, `Ω`: the signature, the states and the readings of `see`
* `X'`: the richer states
* `see`: the sensor on `X`
* `f`: the map from `X'` to `X`

The result is the sensor on `X'` with `(e, y, a, x') ↦ see e (f y) a (f x')`. -/
def Sensor.comap {X' : Type} (see : Sensor S X Ω) (f : X' → X) : Sensor S X' Ω :=
  fun e y a x' => see e (f y) a (f x')

/-- the view of a history: the list of its readings, of the length of the history.

* `S`, `X`, `Ω`: the signature, the states and the readings
* `see`: the sensor
* `h`: the history, a list of moves

The result is the list `h.map see.ofMove`. -/
def view (see : Sensor S X Ω) (h : List (Move S X)) : List Ω := h.map see.ofMove

/-- the sensor that the core alone gives to mover `r`: its label and action at its own moves
(`none` elsewhere), and its information state at the landing.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `G`: the form (its labels and information states)
* `r`: the mover

The result is a sensor with the readings `Option (S.Label × S.A) × S.B`. -/
def ownSensor (G : EventGameForm S X K D) (r : S.M) :
    Sensor S X (Option (S.Label × S.A) × S.B) :=
  fun e y a x' => (if S.owner e = r then some (G.label e y, a) else none, G.info r x')

/-- **the sensor shows `r` its own play**: `dec` returns `r`'s label and action from the reading
of every move of `r`, and `none` from the reading of every other move (moves are read as the
quadruples a sensor reads).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `G`: the form (its labels)
* `r`: the mover
* `see`: the sensor
* `dec`: the decoding of a reading

The result is a proposition. -/
def SeesOwnPlay (G : EventGameForm S X K D) (r : S.M) (see : Sensor S X Ω)
    (dec : Ω → Option (S.Label × S.A)) : Prop :=
  ∀ e y a x', dec (see e y a x') = if S.owner e = r then some (G.label e y, a) else none

/-- the sensor that the core gives `r` shows `r` its own play, decoded by
the first component.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `G`: the form
* `r`: the mover

The result is `SeesOwnPlay G r (ownSensor G r) Prod.fst`. -/
theorem seesOwnPlay_ownSensor (G : EventGameForm S X K D) (r : S.M) :
    SeesOwnPlay G r (ownSensor G r) Prod.fst := fun _ _ _ _ => rfl

/-! ### The occupation measure (L14) -/

/-- **the occupation measure** from `x` in `Meas K X`: the point mass at `x` plus the linear
metric with weight 1, contribution the point mass at the landing state, factor 1 and
continuation 0.

Mathematically `occ x = δ_x + Σ_m P(m | x) · occ m.dst`, the expected number of
visits of each state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the state policy of all movers
* `x`: the start state

The result is a measure on the states. -/
noncomputable def occ [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (x : X) :
    Meas K X :=
  Meas.pure x + G.linValue (fun _ => 1) σ (fun m => Meas.pure m.dst) (fun _ => 1) (fun _ => 0) x

/-- **the defining equation of the occupation measure**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ is on the menus
* `x`: the start state

The result is `occ G σ x = δ_x + (G.moveLaw σ x).expect (fun m => occ G σ m.dst)`. -/
theorem occ_eq [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hG : G.RankLaw) (hσ : σ.OnMenu G) (x : X) :
    occ G σ x = Meas.pure x + (G.moveLaw σ x).expect fun m => occ G σ m.dst := by
  unfold occ
  rw [G.linValue_eq hG _ σ hσ]
  simp [moveLawAt, FD.reweight_one]

/-- the states along a history from `x₀`: the start state and every landing state.

* `S`, `X`: the signature and the states
* `x₀`: the start state
* `c`: the history

The result is the list `x₀ :: c.map Move.dst`. -/
def visits (x₀ : X) (c : List (Move S X)) : List X := x₀ :: c.map Move.dst

/-- statement (task 5.2): the occupation measure at `x` is the mass of the complete histories
from `x₀` that pass through `x` (by the rank law, at most once).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq X]`: the test `x ∈ visits x₀ c`
* `G`: the form
* `σ`: the state policy
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `x₀`: the start state
* `x`: the state counted

The result is the equation of `occ G σ x₀ x` and the mass of those histories (stated, not proved).
-/
theorem occ_eq_pathLaw [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D] [DecidableEq X]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (x₀ x : X) :
    occ G σ x₀ x = ((G.pathLawFrom σ x₀).filter fun c => decide (x ∈ visits x₀ c)).mass := by
  sorry

/-! ### The filter in forward form (Section 2.2) -/

section Forward

variable [Semiring K] [DecidableEq Ω]

/-- **one step of the filter** in forward form: bind with the law of one move, keep the moves
whose reading is `ω`, map to the landing state; no division.

Mathematically `b'(x') = Σ_{m : see m = ω, m.dst = x'} b(m.src) · P(m | m.src)`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy of all movers
* `see`: the sensor
* `b`: the current (unnormalised) belief, a weighted list of states
* `ω`: the reading

The result is the next unnormalised belief. -/
def bayesStep (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (b : FinDist K X) (ω : Ω) : FinDist K X :=
  ((b.bind (G.moveLaw σ)).filter fun m => decide (see.ofMove m = ω)).map Move.dst

/-- the filter along a list of readings.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b₀`: the start belief
* `o`: the readings, in order

The result is `o.foldl (bayesStep G σ see) b₀`. -/
def fwd (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (b₀ : FinDist K X) (o : List Ω) : FinDist K X :=
  o.foldl (bayesStep G σ see) b₀

/-- the computing form: equal points merged after every step (L1).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `[DecidableEq Ω]`: the test of the reading
* `[DecidableEq K]`, `[DecidableEq X]`: merging equal points (`FinDist.normal`)
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b₀`: the start belief
* `o`: the readings

The result is the filter with `normal` applied after every step. -/
def fwdNormal [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (b₀ : FinDist K X) (o : List Ω) :
    FinDist K X :=
  o.foldl (fun b ω => (bayesStep G σ see b ω).normal) b₀

variable (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)

/-- the filter along `ω :: o` is the filter along `o` after one step.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `b`: the start belief
* `ω`: the first reading
* `o`: the other readings

The result is `fwd G σ see b (ω :: o) = fwd G σ see (bayesStep G σ see b ω) o`. -/
theorem fwd_cons (b : FinDist K X) (ω : Ω) (o : List Ω) :
    fwd G σ see b (ω :: o) = fwd G σ see (bayesStep G σ see b ω) o := rfl

/-- the filter along `o ++ o'` is the filter along `o'` after that along `o`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `b`: the start belief
* `o`, `o'`: the first and the later readings

The result is the equation of the two lists. -/
theorem fwd_append (b : FinDist K X) (o o' : List Ω) :
    fwd G σ see b (o ++ o') = fwd G σ see (fwd G σ see b o) o' := by
  simp [fwd, List.foldl_append]

/-- one step of the filter reads its argument only through its denotation.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `b`, `b'`: the two beliefs
* `h`: `b` and `b'` have the same denotation
* `ω`: the reading

The result is that the two steps have the same denotation. -/
theorem bayesStep_congr {b b' : FinDist K X} (h : b.toFinsupp = b'.toFinsupp) (ω : Ω) :
    (bayesStep G σ see b ω).toFinsupp = (bayesStep G σ see b' ω).toFinsupp := by
  simp only [bayesStep, FinDist.toFinsupp_map, FinDist.toFinsupp_filter, FinDist.toFinsupp_bind, h]

/-- the filter reads its start belief only through its denotation.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `b`, `b'`: the two start beliefs
* `h`: `b` and `b'` have the same denotation
* `o`: the readings

The result is that the two filters have the same denotation. -/
theorem fwd_congr {b b' : FinDist K X} (h : b.toFinsupp = b'.toFinsupp) (o : List Ω) :
    (fwd G σ see b o).toFinsupp = (fwd G σ see b' o).toFinsupp := by
  induction o generalizing b b' with
  | nil => exact h
  | cons ω o ih => exact ih (bayesStep_congr G σ see h ω)

/-- **the computing form denotes the filter**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `[DecidableEq K]`, `[DecidableEq X]`: merging equal points
* `b₀`: the start belief
* `o`: the readings

The result is `(fwdNormal G σ see b₀ o).toFinsupp = (fwd G σ see b₀ o).toFinsupp`. -/
theorem fwdNormal_toFinsupp [DecidableEq K] [DecidableEq X] (b₀ : FinDist K X) (o : List Ω) :
    (fwdNormal G σ see b₀ o).toFinsupp = (fwd G σ see b₀ o).toFinsupp := by
  induction o generalizing b₀ with
  | nil => rfl
  | cons ω o ih =>
    show (fwdNormal G σ see (bayesStep G σ see b₀ ω).normal o).toFinsupp = _
    rw [ih, fwd_cons]
    exact fwd_congr G σ see (FinDist.toFinsupp_normal _) o

/-- the mass under the path law from `x₀` of the complete histories `c` of length at least
`|o|` whose first `|o|` moves have the view `o` and end at `x`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `[DecidableEq X]`: the test of the end state
* `x₀`: the start state
* `o`: the view
* `x`: the end state

The result is a scalar. -/
def viewMass [DecidableEq X] (x₀ : X) (o : List Ω) (x : X) : K :=
  ((G.pathLawFrom σ x₀).filter fun c =>
    decide (o.length ≤ c.length ∧ view see (c.take o.length) = o ∧
      EventGameForm.endState x₀ (c.take o.length) = x)).mass

end Forward

/-- **the filter theorem, forward form** (statement, task 5.2).

The filter from the point mass at `x₀` gives `x` the mass `viewMass`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`, `[DecidableEq X]`: the tests of the readings and of the end state
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `x₀`: the start state
* `o`: the readings
* `x`: the state

The result is `(fwd G σ see (FinDist.pure x₀) o) x = viewMass G σ see x₀ o x`. -/
theorem fwd_eq_viewMass [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    [DecidableEq Ω] [DecidableEq X] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (x₀ : X) (o : List Ω) (x : X) :
    (fwd G σ see (FinDist.pure x₀) o).toFinsupp x = viewMass G σ see x₀ o x := by
  sorry

/-! ### The posterior in product form (Section 2.3; L9) -/

/-- **`b` is a posterior of `j`**: `b x · mass j = j x` for every `x` (product form; no
division).

* `X`, `K`: the points and the scalars
* `[Semiring K]`: products of weights
* `b`: the candidate posterior, a measure
* `j`: the joint measure (unnormalised)

The result is a proposition. -/
def IsPosteriorOf [Semiring K] (b j : Meas K X) : Prop := ∀ x, b x * Meas.mass j = j x

/-- Boolean checker for `IsPosteriorOf` on two weighted lists, at their listed points.

* `X`, `K`: the points and the weights
* `[Semiring K]`: products of weights
* `[DecidableEq K]`, `[DecidableEq X]`: the tests of the equations and the weights of points
* `b`: the candidate posterior
* `j`: the joint list

The result is `true` iff `b.weight x * j.mass = j.weight x` at every listed `x`. -/
def isPosteriorOfB [Semiring K] [DecidableEq K] [DecidableEq X] (b j : FinDist K X) : Bool :=
  (b.points ++ j.points).all fun x => decide (b.weight x * j.mass = j.weight x)

/-- agreement of the checker with the proposition.

* `X`, `K`: the points and the weights
* `[Semiring K]`: products of weights
* `[DecidableEq K]`, `[DecidableEq X]`: as for `isPosteriorOfB`
* `b`, `j`: the candidate posterior and the joint list
* `h`: the checker returns `true`

The result is `IsPosteriorOf b.toFinsupp j.toFinsupp`. -/
theorem isPosteriorOf_of_B [Semiring K] [DecidableEq K] [DecidableEq X] {b j : FinDist K X}
    (h : isPosteriorOfB b j = true) : IsPosteriorOf b.toFinsupp j.toFinsupp := by
  intro x
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp]
  by_cases hx : x ∈ b.points ++ j.points
  · exact of_decide_eq_true (List.all_eq_true.1 h x hx)
  · rw [List.mem_append, not_or] at hx
    rw [FinDist.weight_eq_zero_of_not_mem_points b x hx.1,
      FinDist.weight_eq_zero_of_not_mem_points j x hx.2, zero_mul]

/-- the normalisation, over a division ring.

Mathematically `d / mass d`, and `0` if the mass is 0 (`0⁻¹ = 0`).

* `X`, `K`: the points and the weights
* `[DivisionRing K]`: the inverse of the mass
* `d`: the weighted list

The result is `d` reweighted by `d.mass⁻¹`. -/
def normalise [DivisionRing K] (d : FinDist K X) : FinDist K X := d.reweight fun _ => d.mass⁻¹

section Normalise

variable [Field K]

/-- the weight of a point is divided by the mass.

* `X`, `K`: the points and the weights
* `[Field K]`: the inverse
* `[DecidableEq X]`: the weight of a point
* `d`: the weighted list
* `x`: the point

The result is `(normalise d).weight x = d.weight x * d.mass⁻¹`. -/
theorem normalise_weight [DecidableEq X] (d : FinDist K X) (x : X) :
    (normalise d).weight x = d.weight x * d.mass⁻¹ :=
  FD.weight_reweight_const _ d x

/-- the mass of the normalisation is 1, or 0 at mass zero.

* `X`, `K`: the points and the weights
* `[Field K]`: the inverse
* `d`: the weighted list

The result is `(normalise d).mass = d.mass * d.mass⁻¹`. -/
theorem normalise_mass (d : FinDist K X) : (normalise d).mass = d.mass * d.mass⁻¹ :=
  FD.mass_reweight_const _ d

/-- **at mass zero the normalisation denotes the zero measure** (the inverse of 0 is 0).

* `X`, `K`: the points and the weights
* `[Field K]`: the inverse
* `d`: the weighted list
* `h`: the mass of `d` is 0

The result is `(normalise d).toFinsupp = 0`. -/
theorem normalise_zero (d : FinDist K X) (h : d.mass = 0) : (normalise d).toFinsupp = 0 := by
  classical
  ext x
  rw [FinDist.toFinsupp_apply, normalise_weight, h, inv_zero, mul_zero]
  rfl

/-- reweighting by a non-zero constant does not change the normalisation.

* `X`, `K`: the points and the weights
* `[Field K]`: the inverse
* `d`: the weighted list
* `c`: the constant
* `hc`: `c ≠ 0`

The result is `normalise (d.reweight fun _ => c) = normalise d`, as lists. -/
theorem normalise_reweight_const (d : FinDist K X) {c : K} (hc : c ≠ 0) :
    normalise (d.reweight fun _ => c) = normalise d := by
  unfold normalise
  rw [FD.mass_reweight_const]
  obtain ⟨l⟩ := d
  simp only [FinDist.reweight, List.map_map, Function.comp_def, FinDist.mk.injEq]
  apply List.map_congr_left
  intro p _
  simp only [Prod.mk.injEq, true_and]
  rw [mul_inv, mul_assoc]
  congr 1
  rw [mul_left_comm, mul_inv_cancel₀ hc, mul_one]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- a non-negative list of mass zero is its own normalisation.

* `X`, `K`: the points and the weights
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `d`: the weighted list
* `hd`: `d` is non-negative
* `h`: the mass of `d` is 0

The result is `normalise d = d`, as lists. -/
theorem normalise_of_mass_zero {d : FinDist K X} (hd : d.NonNeg) (h : d.mass = 0) :
    normalise d = d := by
  have hw := FD.weight_zero_of_mass_zero hd h
  obtain ⟨l⟩ := d
  simp only [normalise, FinDist.reweight, FinDist.mk.injEq]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro p hp
  exact Prod.ext rfl (by simp [hw p hp])

/-- **the normalisation is a posterior** of every non-negative list, also at mass zero.

* `X`, `K`: the points and the weights
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `d`: the weighted list
* `hd`: `d` is non-negative

The result is `IsPosteriorOf (normalise d).toFinsupp d.toFinsupp`. -/
theorem normalise_isPosteriorOf {d : FinDist K X} (hd : d.NonNeg) :
    IsPosteriorOf (normalise d).toFinsupp d.toFinsupp := by
  classical
  intro x
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp,
    normalise_weight]
  by_cases h : d.mass = 0
  · have : d.weight x = 0 := by
      unfold FinDist.weight
      apply List.sum_eq_zero
      intro w hw
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
      exact FD.weight_zero_of_mass_zero hd h p (List.mem_filter.1 hp).1
    simp [this]
  · rw [mul_assoc, inv_mul_cancel₀ h, mul_one]

/-- **the normalisation is a probability iff the mass is not zero**, for non-negative data.

* `X`, `K`: the points and the weights
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `d`: the weighted list
* `hd`: `d` is non-negative

The result is `(normalise d).IsProb ↔ d.mass ≠ 0`. -/
theorem normalise_isProb {d : FinDist K X} (hd : d.NonNeg) :
    (normalise d).IsProb ↔ d.mass ≠ 0 := by
  have hnn : (normalise d).NonNeg := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact mul_nonneg (hd q hq) (inv_nonneg.2 (FD.mass_nonneg hd))
  constructor
  · rintro ⟨-, h⟩ h0
    rw [normalise_mass, h0, zero_mul] at h
    exact zero_ne_one h
  · intro h
    exact ⟨hnn, by rw [normalise_mass, mul_inv_cancel₀ h]⟩

end Normalise

/-! ### Normalising after every step (Section 2.3) -/

section Fold

variable [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
  (see : Sensor S X Ω)

/-- one step of the filter commutes with reweighting by a constant.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[DecidableEq Ω]`: the test of the reading
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `[CommSemiring K]`: commuting products of weights
* `b`: the belief
* `c`: the constant
* `ω`: the reading

The result is the equation of the two lists. -/
theorem bayesStep_reweight_const [CommSemiring K] (b : FinDist K X) (c : K) (ω : Ω) :
    bayesStep G σ see (b.reweight fun _ => c) ω = (bayesStep G σ see b ω).reweight fun _ => c := by
  obtain ⟨l⟩ := b
  simp only [bayesStep, FinDist.bind, FinDist.reweight, FinDist.filter, FinDist.map,
    FinDist.mk.injEq, List.flatMap_map, List.filter_flatMap, List.map_flatMap, List.filter_map,
    List.map_map, Function.comp_def]
  apply List.flatMap_congr
  intro p _
  apply List.map_congr_left
  intro q _
  simp [mul_right_comm]

/-- the filter normalised after every step, the start belief included.

Mathematically `b_{k+1} = normalise (bayesStep b_k ω_k)`, `b_0 = normalise b₀`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[DecidableEq Ω]`: the test of the reading
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `[Field K]`: the inverse in `normalise`
* `b₀`: the start belief
* `o`: the readings

The result is the last normalised belief. -/
def fwdPost [Field K] (b₀ : FinDist K X) (o : List Ω) : FinDist K X :=
  o.foldl (fun b ω => normalise (bayesStep G σ see b ω)) (normalise b₀)

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the law of one move is non-negative for a well-formed form and a policy at the
draws.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `G`: the form
* `σ`: the state policy
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `x`: the state

The result is that `G.moveLaw σ x` is non-negative. -/
theorem moveLaw_nonNeg [WaitWF D] (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (x : X) :
    (G.moveLaw σ x).NonNeg :=
  (G.moveLaw_isSubProb hG hσ x).1

/-- one step of the filter keeps non-negativity.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[DecidableEq Ω]`: the test of the reading
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `hm`: every law of one move is non-negative
* `b`: the belief
* `hb`: `b` is non-negative
* `ω`: the reading

The result is that `bayesStep G σ see b ω` is non-negative. -/
theorem bayesStep_nonNeg (hm : ∀ x, (G.moveLaw σ x).NonNeg) {b : FinDist K X} (hb : b.NonNeg)
    (ω : Ω) : (bayesStep G σ see b ω).NonNeg :=
  FD.nonNeg_map _ (FD.nonNeg_filter _ (FD.nonNeg_bind hb hm))

/-- normalising before the step changes nothing after normalising.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[DecidableEq Ω]`: the test of the reading
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `b`: the belief
* `hb`: `b` is non-negative
* `ω`: the reading

The result is the equation of the two lists. -/
theorem normalise_bayesStep_normalise {b : FinDist K X} (hb : b.NonNeg) (ω : Ω) :
    normalise (bayesStep G σ see (normalise b) ω) = normalise (bayesStep G σ see b ω) := by
  by_cases h : b.mass = 0
  · rw [normalise_of_mass_zero hb h]
  · have hn : normalise b = b.reweight fun _ => b.mass⁻¹ := rfl
    rw [hn, bayesStep_reweight_const, normalise_reweight_const _ (inv_ne_zero h)]

/-- normalising after every step and normalising once at the end give the same list.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[DecidableEq Ω]`: the test of the reading
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `hm`: every law of one move is non-negative
* `b₀`: the start belief
* `hb`: `b₀` is non-negative
* `o`: the readings

The result is `fwdPost G σ see b₀ o = normalise (fwd G σ see b₀ o)`. -/
theorem fwdPost_eq (hm : ∀ x, (G.moveLaw σ x).NonNeg) {b₀ : FinDist K X} (hb : b₀.NonNeg)
    (o : List Ω) : fwdPost G σ see b₀ o = normalise (fwd G σ see b₀ o) := by
  induction o generalizing b₀ with
  | nil => rfl
  | cons ω o ih =>
    show o.foldl _ (normalise (bayesStep G σ see (normalise b₀) ω)) = _
    rw [normalise_bayesStep_normalise G σ see hb]
    exact ih (bayesStep_nonNeg G σ see hm hb ω)

/-- **normalising after every step and normalising once at the end give the same
denotation**, for non-negative data.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[DecidableEq Ω]`: the test of the reading
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `b₀`: the start belief
* `hb`: `b₀` is non-negative
* `o`: the readings

The result is the equation of the two denotations. -/
theorem normalise_fold [WaitWF D] (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) {b₀ : FinDist K X}
    (hb : b₀.NonNeg) (o : List Ω) :
    (fwdPost G σ see b₀ o).toFinsupp = (normalise (fwd G σ see b₀ o)).toFinsupp := by
  rw [fwdPost_eq G σ see (moveLaw_nonNeg G σ hG hσ) hb]

end Fold

/-- the filter keeps non-negativity.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[DecidableEq Ω]`: the test of the reading
* `G`, `σ`, `see`: the form, the state policy and the sensor
* `hm`: every law of one move is non-negative
* `b`: the start belief
* `hb`: `b` is non-negative
* `o`: the readings

The result is that `fwd G σ see b o` is non-negative. -/
theorem fwd_nonNeg [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Ω]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (hm : ∀ x, (G.moveLaw σ x).NonNeg) {b : FinDist K X} (hb : b.NonNeg) (o : List Ω) :
    (fwd G σ see b o).NonNeg := by
  induction o generalizing b with
  | nil => exact hb
  | cons ω o ih => exact ih (bayesStep_nonNeg G σ see hm hb ω)

/-- a posterior of a list is a posterior of the list reweighted by a constant.

* `X`, `K`: the points and the weights
* `[CommSemiring K]`: commuting products of weights
* `b`: the posterior, a measure
* `d`: the joint list
* `h`: `b` is a posterior of `d`
* `c`: the constant

The result is that `b` is a posterior of `d` reweighted by `c`. -/
theorem isPosteriorOf_reweight_const [CommSemiring K] {b : Meas K X} {d : FinDist K X}
    (h : IsPosteriorOf b d.toFinsupp) (c : K) :
    IsPosteriorOf b (d.reweight fun _ => c).toFinsupp := by
  classical
  intro x
  have hx := h x
  rw [FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at hx ⊢
  rw [FD.weight_reweight_const, FD.mass_reweight_const, ← mul_assoc, hx]

/-! ### The belief at a decision -/

/-- the belief at a decision: `b` bound with the pre-event kernel, restricted to the draws of
the event type `e` whose owner's information state is `β`; a measure on pre-event states.

Mathematically `x ↦ Σ_y b(y) · pre y (e, x)` over the draws with `infoAt e x = β`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `b`: the belief before the draw
* `e`: the event type drawn
* `β`: the information state of `e`'s owner

The result is a weighted list of pre-event states. -/
def pendingBelief [Semiring K] (G : EventGameForm S X K D) (b : FinDist K X) (e : S.E)
    (β : S.B) : FinDist K X :=
  ((b.bind G.pre).filter fun p => decide (p.1 = e ∧ G.infoAt p.1 p.2 = β)).map Prod.snd

/-! ### The memory as a state component (Section 2.4; L2) -/

/-- **`mem` is a memory written by perception**: every move keeps the memory at the draw and
lands with `upd` applied to the memory and the reading.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Zero K]`: the 0 of the weights (for `IsMove`)
* `G`: the form
* `see`: the sensor
* `mem`: the memory read in each state
* `upd`: the update of a memory by a reading

The result is the proposition: for every move `m`, `mem m.y = mem m.src` and
`mem m.dst = upd (mem m.y) (see.ofMove m)`. -/
def MemoryOf [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (mem : X → Mem)
    (upd : Mem → Ω → Mem) : Prop :=
  ∀ m, G.IsMove m → mem m.y = mem m.src ∧ mem m.dst = upd (mem m.y) (see.ofMove m)

/-- **the memory records the view**: `MemoryOf` with the appending of the reading, empty at the
start state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `see`: the sensor
* `mem`: the memory read in each state, a list of readings
* `x₀`: the start state

The result is a proposition. -/
def RecordsView [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (mem : X → List Ω)
    (x₀ : X) : Prop :=
  MemoryOf G see mem (fun μ ω => μ ++ [ω]) ∧ mem x₀ = []

/-- **the memory ticks** from `x₀`: no history has a proper prefix that ends with the same
memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `x₀`: the start state
* `mem`: the memory read in each state

The result is a proposition. -/
def MemTicks [Zero K] (G : EventGameForm S X K D) (x₀ : X) (mem : X → Mem) : Prop :=
  ∀ h h', G.IsHistory x₀ h' → h <+: h' →
    mem (EventGameForm.endState x₀ h) = mem (EventGameForm.endState x₀ h') → h = h'

/-- a prefix of a history is a history.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `h`, `t`: the history and its continuation
* `x`: the start state

The result is: for all `h`, `t` and `x`, if `h ++ t` is a history from `x` then so is `h`. -/
theorem isHistory_of_append [Zero K] (G : EventGameForm S X K D) :
    ∀ (h t : List (Move S X)) (x : X), G.IsHistory x (h ++ t) → G.IsHistory x h
  | [], _, _, _ => trivial
  | m :: h, t, _, ⟨h1, h2, h3⟩ => ⟨h1, h2, isHistory_of_append G h t m.dst h3⟩

/-- along a history the memory that records the view is the view.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `see`: the sensor
* `mem`: the memory, a list of readings
* `hm`: `mem` is written by appending the reading
* `h`: the history
* `x`: its start state

The result is: for every history `h` from `x`, `mem` at its end is `mem x ++ view see h`. -/
theorem mem_endState_of_memoryOf [Zero K] {G : EventGameForm S X K D} {see : Sensor S X Ω}
    {mem : X → List Ω} (hm : MemoryOf G see mem fun μ ω => μ ++ [ω]) :
    ∀ (h : List (Move S X)) (x : X), G.IsHistory x h →
      mem (EventGameForm.endState x h) = mem x ++ view see h
  | [], x, _ => by simp [EventGameForm.endState, view]
  | m :: t, x, ⟨hs, hmv, ht⟩ => by
    rw [EventGameForm.endState_cons, mem_endState_of_memoryOf hm t m.dst ht,
      (hm m hmv).2, (hm m hmv).1, hs]
    simp [view]

/-- **the memory that records the view ticks**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `see`: the sensor
* `mem`: the memory
* `x₀`: the start state
* `hr`: `mem` records the view from `x₀`

The result is `MemTicks G x₀ mem`. -/
theorem memTicks_of_recordsView [Zero K] {G : EventGameForm S X K D} {see : Sensor S X Ω}
    {mem : X → List Ω} {x₀ : X} (hr : RecordsView G see mem x₀) : MemTicks G x₀ mem := by
  intro h h' hh' hpre heq
  obtain ⟨t, rfl⟩ := hpre
  have hh := isHistory_of_append G h t x₀ hh'
  rw [mem_endState_of_memoryOf hr.1 _ _ hh, mem_endState_of_memoryOf hr.1 _ _ hh', hr.2] at heq
  have hl := congrArg List.length heq
  simp [view] at hl
  simp [hl]

/-- the measure `j` restricted to the states with memory `μ`.

Mathematically `j · 1[mem = μ]`.

* `X`, `K`: the states and the scalars
* `Mem`: the memories
* `[Semiring K]`: the measures
* `[DecidableEq Mem]`: the test `mem y = μ`
* `mem`: the memory read in each state
* `j`: the measure
* `μ`: the memory

The result is a measure on the states. -/
noncomputable def fibre [Semiring K] [DecidableEq Mem] (mem : X → Mem) (j : Meas K X)
    (μ : Mem) : Meas K X :=
  j.filter fun y => mem y = μ

/-- **`bel` is the belief given the memory**: for every `μ`, `bel μ` is a posterior of the image
under `about` of the occupation measure restricted to the states with memory `μ`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `Y`: what the belief is about
* `[Semiring K]`: the measures
* `[DecidableEq Mem]`: the fibres
* `G`: the form
* `σ`: the state policy
* `x₀`: the start state
* `mem`: the memory read in each state
* `about`: the part of the state that the belief is about
* `bel`: the meaning of each memory, a belief

The result is a proposition. -/
def IsBeliefAt [Semiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (x₀ : X) (mem : X → Mem) (about : X → Y)
    (bel : Mem → FinDist K Y) : Prop :=
  ∀ μ, IsPosteriorOf (bel μ).toFinsupp (Meas.map about (fibre mem (occ G σ x₀) μ))

/-- the mass of a fibre of the occupation measure as a scalar linear metric (for the table
evaluator).

Mathematically `1[mem x = μ] + linValue` with the contribution `1[mem m.dst = μ]`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Semiring K]`: sums and products of weights
* `[DecidableEq Mem]`: the test `mem x = μ`
* `G`: the form
* `σ`: the state policy
* `mem`: the memory read in each state
* `μ`: the memory
* `x`: the start state

The result is a scalar. -/
noncomputable def fibreMass [Semiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (mem : X → Mem) (μ : Mem) (x : X) : K :=
  (if mem x = μ then 1 else 0) +
    G.linValue (fun _ => 1) σ (fun m => if mem m.dst = μ then (1 : K) else 0) (fun _ => 1)
      (fun _ => 0) x

/-- a linear map commutes with the expectation over a weighted list.

* `K`: the scalars
* `[Semiring K]`: the scalars of the modules
* `α`: the points
* `V`, `W`: the modules of the values before and after the map
* `[AddCommMonoid V]`, `[Module K V]`, `[AddCommMonoid W]`, `[Module K W]`: their structure
* `f`: the linear map
* `d`: the weighted list
* `g`: the values at the points

The result is `f (d.expect g) = d.expect (fun a => f (g a))`. -/
theorem FD.map_expect [Semiring K] {α V W : Type} [AddCommMonoid V] [Module K V]
    [AddCommMonoid W] [Module K W] (f : V →ₗ[K] W) (d : FinDist K α) (g : α → V) :
    f (d.expect g) = d.expect fun a => f (g a) := by
  simp [FinDist.expect, map_list_sum, List.map_map, Function.comp_def]

/-- **the mass of a fibre of the occupation measure is a scalar linear metric**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[CommSemiring K]`: commuting products of weights
* `[DecidableEq Mem]`: the fibres
* `G`: the form
* `σ`: the state policy
* `mem`: the memory read in each state
* `μ`: the memory
* `x`: the start state

The result is `Meas.mass (fibre mem (occ G σ x) μ) = fibreMass G σ mem μ x`. -/
theorem mass_fibre_occ [CommSemiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (mem : X → Mem) (μ : Mem) (x : X) :
    Meas.mass (fibre mem (occ G σ x) μ) = fibreMass G σ mem μ x := by
  classical
  let ind : X → K := fun x => if mem x = μ then 1 else 0
  have hψ : ∀ j : Meas K X, Meas.mass (fibre mem j μ) = Finsupp.linearCombination K ind j := by
    intro j
    rw [Finsupp.linearCombination_apply, fibre, Meas.mass, Finsupp.sum_filter_index,
      Finsupp.support_filter, Finset.sum_filter, Finsupp.sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp [ind, smul_eq_mul]
  rw [hψ, occ, map_add, show Meas.pure x = Finsupp.single x (1 : K) from rfl,
    Finsupp.linearCombination_single, one_smul, fibreMass, linValue, linValue]
  congr 1
  rw [← linSolve_mapK (RingHom.id K) (Finsupp.linearCombination K ind)]
  congr 1
  · funext y
    simp only [linConst, map_add, FD.map_expect]
    congr 1
    · split_ifs <;> simp
    · congr 1
      funext m
      simp [ind, Meas.pure, Finsupp.linearCombination_single]
  · funext y
    ext z
    simp [Meas.mapK_apply]

/-- the mass of a fibre of the occupation measure by the table evaluator, after the check
`closedB` on the listed states.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[CommSemiring K]`: commuting products of weights
* `[DecidableEq K]`, `[DecidableEq X]`, `[DecidableEq Mem]`: the table and the tests
* `G`: the form
* `σ`: the state policy
* `hσ`: σ is on the menus
* `mem`: the memory read in each state
* `μ`: the memory
* `xs`: the listed states
* `h`: `xs` passes `closedB`
* `x`: the start state
* `hx`: `x ∈ xs`

The result is the equation of `fibreMass` and the table value. -/
theorem fibreMass_eq_table [CommSemiring K] [DecidableEq K] [DecidableEq X] [DecidableEq Mem]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (mem : X → Mem)
    (μ : Mem) (xs : List X) (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    fibreMass G σ mem μ x = (if mem x = μ then 1 else 0) +
      tableValue (Staged.linear G σ (fun m => (1 : K) • if mem m.dst = μ then (1 : K) else 0)
        (fun _ => (1 : K) * 1) (fun _ => 0)).step 0 xs x := by
  rw [fibreMass, ← Staged.linear_value,
    ← Staged.table_eq (Staged.linear_local G σ hσ _ _ _) 0 xs h x hx]

/-- statement (expected): under `MemTicks`, well-formedness and a policy at the draws, the mass of a
fibre of the occupation measure is at most 1 (it is the mass of the complete histories that reach
the memory `μ`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Mem]`: the fibres
* `G`: the form
* `σ`: the state policy
* `x₀`: the start state
* `mem`: the memory read in each state
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `ht`: the memory ticks from `x₀`
* `μ`: the memory

The result is `Meas.mass (fibre mem (occ G σ x₀) μ) ≤ 1` (stated, not proved). -/
theorem fibre_mass_le_one [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Mem] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (x₀ : X)
    (mem : X → Mem) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (ht : MemTicks G x₀ mem) (μ : Mem) :
    Meas.mass (fibre mem (occ G σ x₀) μ) ≤ 1 := by
  sorry

/-- **the filter theorem, rank form** (statement, task 5.2): for a memory that records the view,
the filter from `x₀` is the fibre of the occupation measure at the readings.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`, `[DecidableEq X]`: the tests of readings and states
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `mem`: the memory, a list of readings
* `x₀`: the start state
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `hr`: `mem` records the view from `x₀`
* `o`: the readings

The result is `(fwd G σ see (FinDist.pure x₀) o).toFinsupp = fibre mem (occ G σ x₀) o`. -/
theorem fwd_eq_fibre [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D] [DecidableEq Ω]
    [DecidableEq X] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (mem : X → List Ω) (x₀ : X) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hr : RecordsView G see mem x₀) (o : List Ω) :
    (fwd G σ see (FinDist.pure x₀) o).toFinsupp = fibre mem (occ G σ x₀) o := by
  sorry

/-! ### The form with a mind (plan Section 5.10) -/

/-- **the form with a mind**: `augment` with the identity at the draw and the sensor at the
landing.

Its states are pairs `(x, μ)`; a move of `G` keeps `μ` at the draw and lands with
`upd μ (see e y a x')`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory

The result is a form on the states `X × Mem`. -/
def withMind (G : EventGameForm S X K D) (see : Sensor S X Ω) (upd : Mem → Ω → Mem) :
    EventGameForm S (X × Mem) K D :=
  G.augment (fun μ _ _ _ => μ) fun μ e y a x' => upd μ (see e y a x')

/-- the second component of the form with a mind is a memory in the sense of `MemoryOf`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory

The result is `MemoryOf (withMind G see upd) (see.comap Prod.fst) Prod.snd upd`. -/
theorem withMind_memoryOf [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) : MemoryOf (withMind G see upd) (see.comap Prod.fst) Prod.snd upd := by
  intro m hm
  obtain ⟨-, h1, h2⟩ := (G.augment_isMove _ _ m).1 hm
  exact ⟨h1, h2⟩

/-- the form with a mind satisfies the rank law if `G` does.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory
* `hG`: `G` satisfies the rank law

The result is `(withMind G see upd).RankLaw`. -/
theorem withMind_rankLaw [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (hG : G.RankLaw) : (withMind G see upd).RankLaw :=
  G.augment_rankLaw _ _ hG

/-- **the augmented form of a well-formed form is well formed** (L2).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Semiring K]`, `[PartialOrder K]`: ordered weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `updDraw`: the update of the memory at the draw
* `updLand`: the update of the memory at the landing
* `hG`: `G` is well formed

The result is `(G.augment updDraw updLand).WF`. -/
theorem augment_wf [Semiring K] [PartialOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (updDraw : Mem → X → S.E → X → Mem) (updLand : Mem → S.E → X → S.A → X → Mem)
    (hG : G.WF) : (G.augment updDraw updLand).WF where
  pre_nonneg z := FD.nonNeg_map _ (hG.pre_nonneg z.1)
  pre_mass z := by
    rw [augment_isTerminal]
    rcases hG.pre_mass z.1 with h | h
    · exact Or.inl h
    · right
      show ((G.pre z.1).map _).mass = 1
      rw [FD.mass_map]
      exact h
  menu_ok z p hp := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact hG.menu_ok z.1 q hq
  chance_forced z p hp := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact hG.chance_forced z.1 q hq
  land_prob z p hp a ha := by
    obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    exact (hG.land_prob z.1 q hq a ha).map _
  rank_lt := G.augment_rankLaw _ _ hG.rank_lt
  hold_wf m hm := hG.hold_wf _ ((G.augment_isMove _ _ m).1 hm).1

/-- the form with a mind of a well-formed form is well formed.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Semiring K]`, `[PartialOrder K]`: ordered weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory
* `hG`: `G` is well formed

The result is `(withMind G see upd).WF`. -/
theorem withMind_wf [Semiring K] [PartialOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (hG : G.WF) : (withMind G see upd).WF :=
  augment_wf G _ _ hG

/-- **the decision procedure as a state policy** of the form with a mind: `pol μ e b` at the
moves of `r`, `σ` elsewhere (plan Section 5.7: π_r(· | m_r)).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `G`: the form (the information states of `r`)
* `r`: the AI player
* `pol`: the decision procedure, `pol μ e β` a law of actions
* `σ`: the state policy of the other movers

The result is a state policy on `X × Mem`. -/
def mindPolicy (G : EventGameForm S X K D) (r : S.M) (pol : Mem → S.E → S.B → FinDist K S.A)
    (σ : StatePolicy S X K) : StatePolicy S (X × Mem) K :=
  fun e z => if S.owner e = r then pol z.2 e (G.info r z.1) else σ e z.1

/-- **σ reads the mind**: at the moves of `r`, σ reads the pre-event state only through the
memory and `r`'s information state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `G`: the form
* `r`: the AI player
* `mem`: the memory read in each state
* `σ`: the state policy

The result is a proposition. -/
def ReadsMind (G : EventGameForm S X K D) (r : S.M) (mem : X → Mem) (σ : StatePolicy S X K) :
    Prop :=
  ∀ e, S.owner e = r → ∀ y y', mem y = mem y' → G.info r y = G.info r y' → σ e y = σ e y'

/-- the decision procedure reads the mind.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory
* `r`: the AI player
* `pol`: the decision procedure
* `σ`: the state policy of the other movers

The result is `ReadsMind (withMind G see upd) r Prod.snd (mindPolicy G r pol σ)`. -/
theorem mindPolicy_readsMind (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (r : S.M) (pol : Mem → S.E → S.B → FinDist K S.A)
    (σ : StatePolicy S X K) : ReadsMind (withMind G see upd) r Prod.snd (mindPolicy G r pol σ) := by
  intro e he z z' hμ hi
  change G.info r z.1 = G.info r z'.1 at hi
  simp only [mindPolicy, he, ↓reduceIte]
  rw [hμ, hi]

/-- the procedure is a policy at the draws if `pol` is one on the menus and σ is one.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Semiring K]`, `[PartialOrder K]`: ordered weights
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory
* `r`: the AI player
* `pol`: the decision procedure
* `σ`: the state policy of the other movers
* `hpol`: `pol μ` is a policy on the menus for every memory `μ`
* `hσ`: σ is a policy at the draws of `G`

The result is that `mindPolicy G r pol σ` is a policy at the draws of `withMind G see upd`. -/
theorem mindPolicy_isPolicyAtDraws [Semiring K] [PartialOrder K] (G : EventGameForm S X K D)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (r : S.M) (pol : Mem → S.E → S.B → FinDist K S.A)
    (σ : StatePolicy S X K) (hpol : ∀ μ, Profile.IsPolicy (pol μ)) (hσ : σ.IsPolicyAtDraws G) :
    (mindPolicy G r pol σ).IsPolicyAtDraws (withMind G see upd) := by
  refine ⟨fun e z a ha => ?_, fun z p hp hne => ?_⟩
  · unfold mindPolicy at ha
    split_ifs at ha with he
    · have := (hpol z.2).onMenu e _ a ha
      show a ∈ S.menu e (G.info (S.owner e) z.1)
      rw [he]
      exact this
    · exact hσ.onMenu e z.1 a ha
  · obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
    unfold mindPolicy
    split_ifs with he
    · apply (hpol _).prob
      change S.menu q.1 (G.info (S.owner q.1) q.2) ≠ [] at hne
      rwa [he] at hne
    · exact hσ.prob z.1 q hq hne

/-! ### Filters: memories with a meaning (L6) -/

/-- **a filter**: a memory with a meaning `bel` and an update `upd`.

* `Ω`: the readings
* `Mem`: the memories
* `K`: the weights
* `Y`: what the beliefs are about

The result is the type of such filters. -/
structure Filter (Ω Mem K Y : Type) where
  /-- the meaning of a memory: a belief -/
  bel : Mem → FinDist K Y
  /-- the update of the memory by a reading -/
  upd : Mem → Ω → Mem

/-- **a Bayes filter**: the meaning of the updated memory is a posterior of `bayesStep` applied
to the meaning of the memory, for every memory and reading.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Semiring K]`: sums and products of weights
* `[DecidableEq Ω]`: the test of the reading
* `F`: the filter
* `G`: the form
* `σ`: the state policy
* `see`: the sensor

The result is a proposition. -/
def Filter.IsBayes [Semiring K] [DecidableEq Ω] (F : Filter Ω Mem K X)
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) : Prop :=
  ∀ μ ω, IsPosteriorOf (F.bel (F.upd μ ω)).toFinsupp (bayesStep G σ see (F.bel μ) ω).toFinsupp

/-- the observation history as the memory, with the normalised filter as its meaning.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b₀`: the start belief

The result is the filter with memory `o`, meaning `normalise (fwd G σ see b₀ o)` and update
`o ++ [ω]`. -/
def Filter.history [Field K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (b₀ : FinDist K X) : Filter Ω (List Ω) K X where
  bel o := normalise (fwd G σ see b₀ o)
  upd o ω := o ++ [ω]

/-- the history filter is a Bayes filter, for non-negative data.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hm`: every law of one move is non-negative
* `b₀`: the start belief
* `hb`: `b₀` is non-negative

The result is `(Filter.history G σ see b₀).IsBayes G σ see`. -/
theorem Filter.history_isBayes [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq Ω]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (hm : ∀ x, (G.moveLaw σ x).NonNeg) {b₀ : FinDist K X} (hb : b₀.NonNeg) :
    (Filter.history G σ see b₀).IsBayes G σ see := by
  intro o ω
  simp only [Filter.history]
  rw [fwd_append]
  have hn : normalise (fwd G σ see b₀ o)
      = (fwd G σ see b₀ o).reweight fun _ => (fwd G σ see b₀ o).mass⁻¹ := rfl
  rw [hn, bayesStep_reweight_const]
  exact isPosteriorOf_reweight_const
    (normalise_isPosteriorOf (bayesStep_nonNeg G σ see hm (fwd_nonNeg G σ see hm hb o) ω)) _

/-- statement (task 5.2): a Bayes filter whose first meaning is the point mass at the start
state is the belief given the memory on the form with this memory, under the policy that does
not read the memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`, `[DecidableEq Mem]`: the test of the reading and the fibres
* `F`: the filter
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `hF`: `F` is a Bayes filter
* `x₀`: the start state
* `μ₀`: the start memory
* `h₀`: the meaning of `μ₀` is a posterior of the point mass at `x₀`

The result is `IsBeliefAt` on `withMind G see F.upd` from `(x₀, μ₀)`, about the first component,
with the meaning `F.bel` (stated, not proved). -/
theorem Filter.exact [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] [DecidableEq Mem] (F : Filter Ω Mem K X) (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hF : F.IsBayes G σ see) (x₀ : X) (μ₀ : Mem)
    (h₀ : IsPosteriorOf (F.bel μ₀).toFinsupp (Meas.pure x₀)) :
    IsBeliefAt (withMind G see F.upd) (fun e z => σ e z.1) (x₀, μ₀) Prod.snd Prod.fst F.bel := by
  sorry

/-- the reachable beliefs: the meanings of the memories at the reachable states.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `Y`: what the beliefs are about
* `[Zero K]`, `[DecidableEq K]`, `[DecidableEq X]`: the search of the reachable states
* `G`: the form
* `x₀`: the start state
* `mem`: the memory read in each state
* `bel`: the meaning of each memory

The result is the list of `bel (mem y)` over the reachable `y`. -/
def reachableBeliefs [Zero K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K D)
    (x₀ : X) (mem : X → Mem) (bel : Mem → FinDist K Y) : List (FinDist K Y) :=
  (G.reachableStates x₀).map (bel ∘ mem)

/-- the list holds the belief at every reachable state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `Y`: what the beliefs are about
* `[Zero K]`, `[DecidableEq K]`, `[DecidableEq X]`: the search of the reachable states
* `G`: the form
* `hG`: `G` satisfies the rank law
* `x₀`: the start state
* `mem`: the memory read in each state
* `bel`: the meaning of each memory
* `y`: the state
* `hy`: `y` is reachable from `x₀`

The result is `bel (mem y) ∈ reachableBeliefs G x₀ mem bel`. -/
theorem mem_reachableBeliefs [Zero K] [DecidableEq K] [DecidableEq X]
    {G : EventGameForm S X K D} (hG : G.RankLaw) (x₀ : X) (mem : X → Mem)
    (bel : Mem → FinDist K Y) (y : X) (hy : Relation.ReflTransGen G.Succ x₀ y) :
    bel (mem y) ∈ reachableBeliefs G x₀ mem bel :=
  List.mem_map.2 ⟨y, (mem_reachableStates hG x₀ y).2 hy, rfl⟩

/-! ### The AI player's own policy (Section 2.6; question C19) -/

section Own

variable [Semiring K] [DecidableEq Ω]

/-- **one step of the filter with the own action as an input**: where `dec ω` shows an action `a`
of `r`, `bayesStep` under σ with `r`'s part replaced by the point mass at `a`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`: the form
* `σ`: the state policy
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding of a reading
* `b`: the belief
* `ω`: the reading

The result is the next unnormalised belief. -/
def bayesStepFree (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (b : FinDist K X) (ω : Ω) :
    FinDist K X :=
  match dec ω with
  | some (_, a) => bayesStep G (σ.update r fun _ _ => FinDist.pure a) see b ω
  | none => bayesStep G σ see b ω

/-- the filter with the own actions as inputs, along a list of readings.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`: the form
* `σ`: the state policy
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding of a reading
* `b₀`: the start belief
* `o`: the readings

The result is `o.foldl (bayesStepFree G σ r see dec) b₀`. -/
def fwdFree (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (see : Sensor S X Ω)
    (dec : Ω → Option (S.Label × S.A)) (b₀ : FinDist K X) (o : List Ω) : FinDist K X :=
  o.foldl (bayesStepFree G σ r see dec) b₀

omit [Semiring K] in
/-- replacing `r`'s part twice is replacing it by the second.

* `S`, `X`, `K`: the signature, the states and the weights
* `σ`: the state policy
* `σ'`, `τ`: the first and the second replacement of `r`'s part
* `r`: the mover

The result is `(σ.update r σ').update r τ = σ.update r τ`. -/
theorem update_update (σ σ' τ : StatePolicy S X K) (r : S.M) :
    (σ.update r σ').update r τ = σ.update r τ := by
  funext e
  simp only [StatePolicy.update]
  split_ifs <;> rfl

/-- one step with the own action as an input does not depend on `r`'s part.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`: the form
* `σ`: the state policy
* `σ'`: the replacement of `r`'s part
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `b`: the belief
* `ω`: the reading

The result is the equation of the two steps. -/
theorem bayesStepFree_update (G : EventGameForm S X K D) (σ σ' : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (hsee : SeesOwnPlay G r see dec)
    (b : FinDist K X) (ω : Ω) :
    bayesStepFree G (σ.update r σ') r see dec b ω = bayesStepFree G σ r see dec b ω := by
  unfold bayesStepFree
  rcases hd : dec ω with _ | ⟨l, a⟩
  · simp only
    unfold bayesStep
    rw [FD.filter_bind, FD.filter_bind]
    congr 1
    apply FD.bind_congr
    intro x
    unfold moveLaw
    rw [FD.filter_bind, FD.filter_bind]
    apply FD.bind_congr
    intro p
    by_cases hp : S.owner p.1 = r
    · have h0 : ∀ a, ((G.land p.1 p.2 a).map fun x' => (⟨x, p.1, p.2, a, x'⟩ : Move S X)).filter
          (fun m => decide (see.ofMove m = ω)) = FinDist.zero := by
        intro a
        rw [FD.filter_map]
        have : (G.land p.1 p.2 a).filter
            ((fun m => decide (see.ofMove m = ω)) ∘ fun x' => (⟨x, p.1, p.2, a, x'⟩ : Move S X))
            = FinDist.zero := by
          simp only [FinDist.filter, FinDist.zero, FinDist.mk.injEq, List.filter_eq_nil_iff,
            Function.comp_apply, decide_eq_true_eq]
          intro q _ heq
          have h1 := hsee p.1 p.2 a q.1
          simp only [Sensor.ofMove] at heq
          rw [heq, hd] at h1
          simp [hp] at h1
        rw [this]
        rfl
      rw [FD.filter_bind, FD.filter_bind]
      simp only [h0, FD.bind_zero]
    · simp [StatePolicy.update, hp]
  · simp only [update_update]

/-- **the filter with the own actions as inputs does not depend on `r`'s part of σ**, if the
sensor shows `r` its own play.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`: the form
* `σ`: the state policy
* `σ'`: the replacement of `r`'s part
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `hsee`: the sensor shows `r` its own play, decoded by `dec`
* `b`: the start belief
* `o`: the readings

The result is `fwdFree G (σ.update r σ') r see dec b o = fwdFree G σ r see dec b o`. -/
theorem fwdFree_update (G : EventGameForm S X K D) (σ σ' : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (hsee : SeesOwnPlay G r see dec)
    (b : FinDist K X) (o : List Ω) :
    fwdFree G (σ.update r σ') r see dec b o = fwdFree G σ r see dec b o := by
  induction o generalizing b with
  | nil => rfl
  | cons ω o ih =>
    show fwdFree G _ r see dec (bayesStepFree G _ r see dec b ω) o = _
    rw [bayesStepFree_update G σ σ' r see dec hsee, ih]
    rfl

end Own

/-- **the memory is the same at all states that the belief `b` charges**.

* `X`, `K`: the states and the weights
* `Mem`: the memories
* `[Zero K]`: the charged states
* `mem`: the memory read in each state
* `b`: the belief

The result is a proposition. -/
def WithinMem [Zero K] (mem : X → Mem) (b : FinDist K X) : Prop :=
  ∀ x x', b.Charges x → b.Charges x' → mem x = mem x'

/-- the product of the weights that the procedure `pol` gives to the own actions shown along the
readings, the memory updated by `upd` from `μ`.

Mathematically `Π_k pol μ_k l_k a_k` over the readings `ω_k` with `dec ω_k = some (l_k, a_k)`,
`μ_{k+1} = upd μ_k ω_k`.

* `S`: the signature
* `K`: the weights
* `Ω`: the readings
* `Mem`: the memories
* `[Semiring K]`: products of weights
* `pol`: the decision procedure
* `upd`: the update of the memory
* `dec`: the decoding of a reading

The result is a map from a start memory and a list of readings to a weight. -/
def ownWeight [Semiring K] (pol : Mem → S.E → S.B → FinDist K S.A) (upd : Mem → Ω → Mem)
    (dec : Ω → Option (S.Label × S.A)) : Mem → List Ω → K
  | _, [] => 1
  | μ, ω :: o =>
    (match dec ω with
      | some (l, a) => (pol μ l.1 l.2).weight a
      | none => 1) * ownWeight pol upd dec (upd μ ω) o

/-- a policy of the form `pol (mem y) e (info r y)` at the moves of `r` reads the mind.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `G`: the form
* `r`: the AI player
* `mem`: the memory read in each state
* `σ`: the state policy
* `pol`: the decision procedure
* `hpol`: σ is `pol (mem y) e (info r y)` at the moves of `r`

The result is `ReadsMind G r mem σ`. -/
theorem readsMind_of_eq (G : EventGameForm S X K D) (r : S.M) (mem : X → Mem)
    (σ : StatePolicy S X K) (pol : Mem → S.E → S.B → FinDist K S.A)
    (hpol : ∀ e, S.owner e = r → ∀ y, σ e y = pol (mem y) e (G.info r y)) :
    ReadsMind G r mem σ := by
  intro e he y y' hm hi
  rw [hpol e he, hpol e he, hm, hi]

/-- **factorisation** (statement, task 5.2): if the sensor shows `r` its own play, the memory is
written from the readings, `r`'s policy reads the state through the memory and its information
only (in the form `pol (mem y) e (info r y)`), and the start belief lies within the memory `μ₀`,
then the filter is the filter with the own actions as inputs times the product of the weights
that `pol` gives to the actions shown.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `mem`: the memory read in each state
* `upd`: the update of the memory
* `pol`: the decision procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `hsee`: the sensor shows `r` its own play
* `hmem`: `mem` is a memory with the update `upd`
* `hpol`: σ is `pol` at the moves of `r`
* `b`: the start belief
* `μ₀`: the start memory
* `hb`: every state charged by `b` has the memory `μ₀`
* `o`: the readings

The result is `fwd G σ see b o = ownWeight pol upd dec μ₀ o • fwdFree G σ r see dec b o`,
as measures (stated, not proved). -/
theorem fwd_factor [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq Ω]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (see : Sensor S X Ω)
    (dec : Ω → Option (S.Label × S.A)) (mem : X → Mem) (upd : Mem → Ω → Mem)
    (pol : Mem → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hsee : SeesOwnPlay G r see dec) (hmem : MemoryOf G see mem upd)
    (hpol : ∀ e, S.owner e = r → ∀ y, σ e y = pol (mem y) e (G.info r y))
    (b : FinDist K X) (μ₀ : Mem) (hb : ∀ x, b.Charges x → mem x = μ₀) (o : List Ω) :
    (fwd G σ see b o).toFinsupp
      = ownWeight pol upd dec μ₀ o • (fwdFree G σ r see dec b o).toFinsupp := by
  sorry

/-- the normalisation denotes the measure divided by the mass.

* `X`, `K`: the points and the weights
* `[Field K]`: the inverse
* `d`: the weighted list

The result is `(normalise d).toFinsupp = d.mass⁻¹ • d.toFinsupp`. -/
theorem normalise_toFinsupp [Field K] (d : FinDist K X) :
    (normalise d).toFinsupp = d.mass⁻¹ • d.toFinsupp := by
  classical
  ext x
  rw [FinDist.toFinsupp_apply, normalise_weight, Finsupp.smul_apply, FinDist.toFinsupp_apply,
    smul_eq_mul, mul_comm]

/-- the mass is linear in a scalar factor.

* `X`, `K`: the points and the scalars
* `[Semiring K]`: products of scalars
* `c`: the scalar
* `j`: the measure

The result is `Meas.mass (c • j) = c * Meas.mass j`. -/
theorem mass_smul [Semiring K] (c : K) (j : Meas K X) : Meas.mass (c • j) = c * Meas.mass j := by
  unfold Meas.mass
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
  rfl

/-- a list whose denotation is a non-zero multiple of `F` has the normalisation of `F`.

* `X`, `K`: the points and the weights
* `[Field K]`: the inverse
* `d`: the weighted list
* `c`: the factor
* `F`: the measure
* `h`: `d` denotes `c • F`
* `hd`: the mass of `d` is not 0

The result is `(normalise d).toFinsupp = (Meas.mass F)⁻¹ • F`. -/
theorem normalise_toFinsupp_of_smul [Field K] {d : FinDist K X} {c : K} {F : Meas K X}
    (h : d.toFinsupp = c • F) (hd : d.mass ≠ 0) :
    (normalise d).toFinsupp = (Meas.mass F)⁻¹ • F := by
  have hm : d.mass = c * Meas.mass F := by rw [← FinDist.mass_toFinsupp, h, mass_smul]
  have hc : c ≠ 0 := fun h0 => hd (by rw [hm, h0, zero_mul])
  rw [normalise_toFinsupp, h, smul_smul, hm, mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc,
    mul_one]

/-- **the posterior does not depend on the own policy** (from `fwd_factor` and
`fwdFree_update`): for two policies that differ at the moves of `r` only, both of the form of
`fwd_factor`, the normalised filters have the same denotation wherever both give the readings a
non-zero mass.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ₁`, `σ₂`: the two state policies
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `mem`: the memory read in each state
* `upd`: the update of the memory
* `pol₁`, `pol₂`: the two decision procedures
* `hG`: `G` is well formed
* `hσ₁`, `hσ₂`: σ₁ and σ₂ are policies at the draws
* `h₁₂`: σ₂ is σ₁ at the moves of the other movers
* `hsee`: the sensor shows `r` its own play
* `hmem`: `mem` is a memory with the update `upd`
* `hpol₁`, `hpol₂`: σ₁ is `pol₁` and σ₂ is `pol₂` at the moves of `r`
* `b`: the start belief
* `μ₀`: the start memory
* `hb`: every state charged by `b` has the memory `μ₀`
* `o`: the readings
* `hm₁`, `hm₂`: the two filters have non-zero mass

The result is the equation of the denotations of the two normalised filters. -/
theorem posterior_update [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Ω] (G : EventGameForm S X K D) (σ₁ σ₂ : StatePolicy S X K) (r : S.M)
    (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A)) (mem : X → Mem) (upd : Mem → Ω → Mem)
    (pol₁ pol₂ : Mem → S.E → S.B → FinDist K S.A) (hG : G.WF) (hσ₁ : σ₁.IsPolicyAtDraws G)
    (hσ₂ : σ₂.IsPolicyAtDraws G) (h₁₂ : ∀ e, S.owner e ≠ r → σ₂ e = σ₁ e)
    (hsee : SeesOwnPlay G r see dec) (hmem : MemoryOf G see mem upd)
    (hpol₁ : ∀ e, S.owner e = r → ∀ y, σ₁ e y = pol₁ (mem y) e (G.info r y))
    (hpol₂ : ∀ e, S.owner e = r → ∀ y, σ₂ e y = pol₂ (mem y) e (G.info r y))
    (b : FinDist K X) (μ₀ : Mem) (hb : ∀ x, b.Charges x → mem x = μ₀) (o : List Ω)
    (hm₁ : (fwd G σ₁ see b o).mass ≠ 0) (hm₂ : (fwd G σ₂ see b o).mass ≠ 0) :
    (normalise (fwd G σ₁ see b o)).toFinsupp = (normalise (fwd G σ₂ see b o)).toFinsupp := by
  have he : σ₂ = σ₁.update r σ₂ := by
    funext e
    simp only [StatePolicy.update]
    split_ifs with h
    · rfl
    · exact h₁₂ e h
  have hf : fwdFree G σ₂ r see dec b o = fwdFree G σ₁ r see dec b o := by
    conv_lhs => rw [he]
    exact fwdFree_update G σ₁ σ₂ r see dec hsee b o
  rw [normalise_toFinsupp_of_smul
      (fwd_factor G σ₁ r see dec mem upd pol₁ hG hσ₁ hsee hmem hpol₁ b μ₀ hb o) hm₁,
    normalise_toFinsupp_of_smul
      (fwd_factor G σ₂ r see dec mem upd pol₂ hG hσ₂ hsee hmem hpol₂ b μ₀ hb o) hm₂, hf]

/-! ### Example: a sensor that does not show the own action -/

namespace Forgetful

/-- states: the AI player's move at `s0`, the two outcomes.  It has no parameters; the result is
the type of states. -/
inductive St
  /-- the start state, where the AI player moves -/
  | s0
  /-- the outcome of the action `L` -/
  | sL
  /-- the outcome of the action `R` -/
  | sR
  deriving DecidableEq, Repr

/-- actions.  It has no parameters; the result is the type of the AI player's actions. -/
inductive Ac
  /-- the action that lands at `sL` -/
  | L
  /-- the action that lands at `sR` -/
  | R
  deriving DecidableEq, Repr

/-- the listing of the three states.  It has no parameters; the result is an `Enum St`. -/
instance : Enum St := ⟨[.s0, .sL, .sR], fun x => by cases x <;> decide, by decide⟩

/-- one mover, one event type, one information state.
It has no parameters; the result is the signature `sig`. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Ac
  kind := fun _ => .player
  owner := fun _ => ()
  menu := fun _ _ => [.L, .R]

/-- the AI player moves once and lands at the state of its action.
It has no parameters; the result is a form on `St` over `sig`, weights in `ℚ`. -/
def game : EventGameForm sig St ℚ where
  info := fun _ _ => ()
  pre := fun
    | .s0 => ⟨[(((), .s0), 1)]⟩
    | _ => ⟨[]⟩
  land := fun _ y a =>
    match y, a with
    | .s0, .L => ⟨[(.sL, 1)]⟩
    | .s0, .R => ⟨[(.sR, 1)]⟩
    | _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .s0 => 1
    | _ => 0

/-- the sensor shows nothing.
It has no parameters; the result is a sensor with the readings `Unit`. -/
def blind : Sensor sig St Unit := fun _ _ _ _ => ()

/-- two policies of the AI player; this one, `even`, plays `L` and `R` with 1/2 each.  It has no
parameters; the result is a state policy. -/
def even : StatePolicy sig St ℚ := fun _ _ => ⟨[(.L, 1 / 2), (.R, 1 / 2)]⟩

/-- the second policy, which plays `L`.  It has no parameters; the result is a state policy. -/
def left : StatePolicy sig St ℚ := fun _ _ => FinDist.pure .L

/-- the form is well formed, by the checker.  It has no parameters; the result is `game.WF`. -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the two policies differ at the moves of the AI player only (it owns every move).
It has no parameters; the result is `left = even.update () left`. -/
theorem left_eq_update : left = even.update () left := by
  funext e
  simp [StatePolicy.update]

/-- the sensor does not show the AI player its own play, for any decoding.

* `dec`: the decoding of a reading

The result is `¬ SeesOwnPlay game () blind dec`. -/
theorem not_seesOwnPlay (dec : Unit → Option (sig.Label × sig.A)) :
    ¬ SeesOwnPlay game () blind dec := by
  intro h
  have h1 := h () .s0 .L .sL
  have h2 := h () .s0 .R .sR
  simp only [blind, ↓reduceIte] at h1 h2
  rw [h1] at h2
  simp at h2

/-- after the blind reading under `even` the posterior is 1/2 at `sL` and at `sR`.
It has no parameters; the result is the equation of the normalised list's entries. -/
theorem posterior_even :
    (normalise (fwd game even blind (FinDist.pure .s0) [()])).normal.entries
      = [(.sL, 1 / 2), (.sR, 1 / 2)] := by
  decide +kernel

/-- after the blind reading under `left` the posterior is the point mass at `sL`.
It has no parameters; the result is the equation of the normalised list's entries. -/
theorem posterior_left :
    (normalise (fwd game left blind (FinDist.pure .s0) [()])).normal.entries = [(.sL, 1)] := by
  decide +kernel

/-- **the posterior of the state depends on the AI player's own policy**.
It has no parameters; the result is the inequality of the two denotations. -/
theorem posterior_depends :
    (normalise (fwd game even blind (FinDist.pure .s0) [()])).toFinsupp
      ≠ (normalise (fwd game left blind (FinDist.pure .s0) [()])).toFinsupp := by
  intro h
  have h' := (FinDist.equivB_iff _ _).2 h
  revert h'
  decide +kernel

end Forgetful

/-! ### Updating rules as parameters (ruling 54)

No updating rule is fixed by the framework, as no decision rule is: an AI player's updating rule
is a parameter.  `UpdateRule` is the type of rules on beliefs; a `Filter` is a rule on memories
with a meaning (`Filter.Implements`).  The Bayes filter of the sections above is the candidate
`bayes` (its forward form is `bayesStep`); `noUpdate`, `predictOnly`, `resetAt b₀` and
`partialBayes λ` are further candidates.  The candidate axioms are predicates; the theorems below
state which candidates satisfy which.  No axiom or candidate is preferred, required or chosen. -/

/-- **a belief-updating rule**: from the model (a form, the full state policy, the sensor), the
current belief and the reading, the next belief.

Mathematically a map `(G, σ, see, b, ω) ↦ b'`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings

The result is the type of such rules. -/
abbrev UpdateRule (S : GameSig) (X K D Ω : Type) : Type :=
  EventGameForm S X K D → StatePolicy S X K → Sensor S X Ω → FinDist K X → Ω → FinDist K X

/-- the run of a rule along a list of readings.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `U`: the rule
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b₀`: the start belief
* `o`: the readings

The result is `o.foldl (U G σ see) b₀`. -/
def UpdateRule.run (U : UpdateRule S X K D Ω) (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (b₀ : FinDist K X) (o : List Ω) :
    FinDist K X :=
  o.foldl (U G σ see) b₀

/-- the prediction step: the belief moved by the closed kernel, no reading used.

Mathematically `b'(x') = Σ_m b(m.src) · P(m | m.src)` over the moves `m` landing at `x'`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `σ`: the state policy
* `b`: the belief

The result is the predicted belief (not normalised). -/
def predict [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (b : FinDist K X) :
    FinDist K X :=
  (b.bind (G.moveLaw σ)).map Move.dst

/-- **candidate `bayes`**: the forward step, normalised.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading

The result is the rule `(G, σ, see, b, ω) ↦ normalise (bayesStep G σ see b ω)`. -/
def bayes [Field K] [DecidableEq Ω] : UpdateRule S X K D Ω :=
  fun G σ see b ω => normalise (bayesStep G σ see b ω)

/-- candidate: no update.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings

The result is the rule `(G, σ, see, b, ω) ↦ b`. -/
def noUpdate : UpdateRule S X K D Ω := fun _ _ _ b _ => b

/-- candidate: prediction only (the reading is not used).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`

The result is the rule `(G, σ, see, b, ω) ↦ normalise (predict G σ b)`. -/
def predictOnly [Field K] : UpdateRule S X K D Ω := fun G σ _ b _ => normalise (predict G σ b)

/-- candidate: `bayes`, reset to `b₀` after a reading of probability zero.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq K]`: the test of mass zero
* `[DecidableEq Ω]`: the test of the reading
* `b₀`: the belief after a reading of probability zero

The result is a rule. -/
def resetAt [Field K] [DecidableEq K] [DecidableEq Ω] (b₀ : FinDist K X) : UpdateRule S X K D Ω :=
  fun G σ see b ω =>
    if (bayesStep G σ see b ω).mass = 0 then b₀ else normalise (bayesStep G σ see b ω)

/-- candidate: partial Bayes with the weight `lam` on the evidence: the normalised mixture of the
forward step and the prediction.

Mathematically `normalise (λ · bayesStep b ω + (1 - λ) · predict b)`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading
* `lam`: the weight λ on the evidence

The result is a rule. -/
def partialBayes [Field K] [DecidableEq Ω] (lam : K) : UpdateRule S X K D Ω :=
  fun G σ see b ω => normalise (((bayesStep G σ see b ω).reweight fun _ => lam).add
    ((predict G σ b).reweight fun _ => 1 - lam))

/-- a rule on beliefs as a filter whose memory is the belief itself.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `U`: the rule
* `G`: the form
* `σ`: the state policy
* `see`: the sensor

The result is the filter `⟨id, U G σ see⟩` with the beliefs as memories. -/
def UpdateRule.toFilter (U : UpdateRule S X K D Ω) (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) : Filter Ω (FinDist K X) K X :=
  ⟨id, U G σ see⟩

/-- **a filter implements a rule**: the meaning of the updated memory is the rule applied to the
meaning of the memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Semiring K]`: the measures
* `F`: the filter
* `U`: the rule
* `G`: the form
* `σ`: the state policy
* `see`: the sensor

The result is a proposition. -/
def Filter.Implements [Semiring K] (F : Filter Ω Mem K X) (U : UpdateRule S X K D Ω)
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω) : Prop :=
  ∀ μ ω, (F.bel (F.upd μ ω)).toFinsupp = (U G σ see (F.bel μ) ω).toFinsupp

/-- the law of the state after the first `|o|` moves, restricted to the histories with the view
`o`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: sums and products of weights
* `[DecidableEq Ω]`: the test of the view
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `x₀`: the start state
* `o`: the view

The result is a weighted list of states, not normalised. -/
def viewLaw [Semiring K] [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (x₀ : X) (o : List Ω) : FinDist K X :=
  ((G.pathLawFrom σ x₀).filter fun c =>
    decide (o.length ≤ c.length ∧ view see (c.take o.length) = o)).map fun c =>
      EventGameForm.endState x₀ (c.take o.length)

section Axioms

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq Ω]

/-- **axiom candidate: agreement with conditional probability where the reading has positive
mass** (M1 (a)).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `U`: the rule

The result is a proposition. -/
def AgreesAtPositive (U : UpdateRule S X K D Ω) : Prop :=
  ∀ G σ see b ω, G.WF → σ.IsPolicyAtDraws G → b.NonNeg → (bayesStep G σ see b ω).mass ≠ 0 →
    IsPosteriorOf (U G σ see b ω).toFinsupp (bayesStep G σ see b ω).toFinsupp

/-- **axiom candidate: the product form at every reading** (M1 (c)).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `U`: the rule

The result is a proposition. -/
def ProductForm (U : UpdateRule S X K D Ω) : Prop :=
  ∀ G σ see b ω, G.WF → σ.IsPolicyAtDraws G → b.NonNeg →
    IsPosteriorOf (U G σ see b ω).toFinsupp (bayesStep G σ see b ω).toFinsupp

/-- **axiom candidate: a probability after every reading**, also after readings of probability
zero (M1 (b), (d)).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `U`: the rule

The result is a proposition. -/
def StaysProb (U : UpdateRule S X K D Ω) : Prop :=
  ∀ G σ see b ω, G.WF → σ.IsPolicyAtDraws G → b.IsProb → (U G σ see b ω).IsProb

/-- **axiom candidate: order independence** for two readings whose forward steps commute.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `U`: the rule

The result is a proposition. -/
def OrderIndependent (U : UpdateRule S X K D Ω) : Prop :=
  ∀ G σ see b ω₁ ω₂, G.WF → σ.IsPolicyAtDraws G → b.NonNeg →
    (bayesStep G σ see (bayesStep G σ see b ω₁) ω₂).toFinsupp
      = (bayesStep G σ see (bayesStep G σ see b ω₂) ω₁).toFinsupp →
    (U G σ see (U G σ see b ω₁) ω₂).toFinsupp = (U G σ see (U G σ see b ω₂) ω₁).toFinsupp

/-- **axiom candidate: consistency with the path law** (the filter theorem as a property of a
rule): the run from a start state is a posterior of the law of the state given the view.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `U`: the rule

The result is a proposition. -/
def PathConsistent (U : UpdateRule S X K D Ω) : Prop :=
  ∀ G σ see x₀ o, G.WF → σ.IsPolicyAtDraws G →
    IsPosteriorOf (U.run G σ see (FinDist.pure x₀) o).toFinsupp (viewLaw G σ see x₀ o).toFinsupp

end Axioms

/-- **axiom candidate on a memory: the memory ticks** (M2 (c)).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `Mem`: the memories
* `[Zero K]`: the 0 of the weights
* `F`: the filter
* `G`: the form
* `see`: the sensor
* `x₀`: the start state
* `μ₀`: the start memory

The result is `MemTicks (withMind G see F.upd) (x₀, μ₀) Prod.snd`. -/
def Filter.Ticks [Zero K] (F : Filter Ω Mem K X) (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (x₀ : X) (μ₀ : Mem) : Prop :=
  MemTicks (withMind G see F.upd) (x₀, μ₀) Prod.snd

/-! #### Which candidates satisfy which axioms -/

/-- a non-negative list of mass zero denotes the zero measure.

* `X`, `K`: the points and the weights
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `d`: the weighted list
* `hd`: `d` is non-negative
* `h`: the mass of `d` is 0

The result is `d.toFinsupp = 0`. -/
theorem toFinsupp_eq_zero_of_mass_zero [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {d : FinDist K X} (hd : d.NonNeg) (h : d.mass = 0) : d.toFinsupp = 0 := by
  classical
  ext x
  rw [FinDist.toFinsupp_apply]
  unfold FinDist.weight
  apply List.sum_eq_zero
  intro w hw
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  exact FD.weight_zero_of_mass_zero hd h p (List.mem_filter.1 hp).1

/-- the normalisation reads its argument only through its denotation.

* `X`, `K`: the points and the weights
* `[Field K]`: the inverse
* `d`, `d'`: the two lists
* `h`: `d` and `d'` have the same denotation

The result is the equation of the two denotations. -/
theorem normalise_congr [Field K] {d d' : FinDist K X} (h : d.toFinsupp = d'.toFinsupp) :
    (normalise d).toFinsupp = (normalise d').toFinsupp := by
  rw [normalise_toFinsupp, normalise_toFinsupp, ← FinDist.mass_toFinsupp,
    ← FinDist.mass_toFinsupp d', h]

/-- the point mass is its own normalisation.

* `X`, `K`: the points and the weights
* `[Field K]`: the inverse
* `x`: the point

The result is `normalise (FinDist.pure x) = FinDist.pure x`. -/
theorem normalise_pure [Field K] (x : X) :
    normalise (FinDist.pure x : FinDist K X) = FinDist.pure x := by
  simp [normalise, FinDist.reweight, FinDist.pure, FinDist.mass]

/-- reweighting a measure by 1 changes nothing.

* `X`, `K`: the points and the scalars
* `[Semiring K]`: the measures
* `d`: the measure

The result is `Meas.reweight (fun _ => 1) d = d`. -/
theorem meas_reweight_one [Semiring K] (d : Meas K X) : Meas.reweight (fun _ => 1) d = d :=
  Meas.bind_pure d

/-- reweighting a measure by 0 gives the zero measure.

* `X`, `K`: the points and the scalars
* `[Semiring K]`: the measures
* `d`: the measure

The result is `Meas.reweight (fun _ => 0) d = 0`. -/
theorem meas_reweight_zero [Semiring K] (d : Meas K X) : Meas.reweight (fun _ => 0) d = 0 := by
  simp [Meas.reweight, Meas.bind]

section Candidates

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] [DecidableEq Ω]

/-- **the product form and agreement at positive mass are the same axiom** (for non-negative
data the forward step of mass zero denotes the zero measure, and every measure is a posterior of
it).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `U`: the rule

The result is `ProductForm U ↔ AgreesAtPositive U`. -/
theorem productForm_iff_agreesAtPositive (U : UpdateRule S X K D Ω) :
    ProductForm U ↔ AgreesAtPositive U := by
  constructor
  · intro h G σ see b ω hG hσ hb _
    exact h G σ see b ω hG hσ hb
  · intro h G σ see b ω hG hσ hb
    by_cases hm : (bayesStep G σ see b ω).mass = 0
    · rw [toFinsupp_eq_zero_of_mass_zero
        (bayesStep_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) hb ω) hm]
      intro x
      simp [Meas.mass]
    · exact h G σ see b ω hG hσ hb hm

/-- `bayes` has the product form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading

The result is `ProductForm bayes`. -/
theorem bayes_productForm : ProductForm (bayes : UpdateRule S X K D Ω) :=
  fun G σ see _ ω hG hσ hb =>
    normalise_isPosteriorOf (bayesStep_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) hb ω)

/-- `bayes` agrees with conditional probability at positive mass.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading

The result is `AgreesAtPositive bayes`. -/
theorem bayes_agreesAtPositive : AgreesAtPositive (bayes : UpdateRule S X K D Ω) :=
  (productForm_iff_agreesAtPositive _).1 bayes_productForm

/-- `bayes` is order independent.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading

The result is `OrderIndependent bayes`. -/
theorem bayes_orderIndependent : OrderIndependent (bayes : UpdateRule S X K D Ω) := by
  intro G σ see b ω₁ ω₂ hG hσ hb h
  have hm := moveLaw_nonNeg G σ hG hσ
  simp only [bayes]
  rw [normalise_bayesStep_normalise G σ see (bayesStep_nonNeg G σ see hm hb ω₁),
    normalise_bayesStep_normalise G σ see (bayesStep_nonNeg G σ see hm hb ω₂)]
  exact normalise_congr h

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- the run of `bayes` from a normalised start belief is `fwdPost`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b₀`: the start belief
* `o`: the readings

The result is `bayes.run G σ see (normalise b₀) o = fwdPost G σ see b₀ o`. -/
theorem bayes_run (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (b₀ : FinDist K X) (o : List Ω) :
    (bayes : UpdateRule S X K D Ω).run G σ see (normalise b₀) o = fwdPost G σ see b₀ o := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- the law given the view, at a state, is `viewMass`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the weights
* `[DecidableEq Ω]`: the test of the view
* `[DecidableEq X]`: the weight of a state
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `x₀`: the start state
* `o`: the view
* `x`: the state

The result is `(viewLaw G σ see x₀ o).toFinsupp x = viewMass G σ see x₀ o x`. -/
theorem viewLaw_apply [DecidableEq X] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (x₀ : X) (o : List Ω) (x : X) :
    (viewLaw G σ see x₀ o).toFinsupp x = viewMass G σ see x₀ o x := by
  rw [FinDist.toFinsupp_apply]
  obtain ⟨l⟩ := G.pathLawFrom σ x₀
  simp only [viewLaw, viewMass, FinDist.weight, FinDist.filter, FinDist.map, FinDist.mass,
    List.filter_map, List.map_map, Function.comp_def, List.filter_filter]
  congr 2
  apply List.filter_congr
  intro c _
  simp only [Bool.decide_and]
  rw [Bool.and_comm (decide (EventGameForm.endState x₀ _ = x))]
  simp [Bool.and_assoc]

/-- **`bayes` is consistent with the path law** (from the filter theorem `fwd_eq_viewMass`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading

The result is `PathConsistent bayes`. -/
theorem bayes_pathConsistent : PathConsistent (bayes : UpdateRule S X K D Ω) := by
  classical
  intro G σ see x₀ o hG hσ
  have hm := moveLaw_nonNeg G σ hG hσ
  have hp : (FinDist.pure x₀ : FinDist K X).NonNeg := (FinDist.isProb_pure _).1
  have hv : (fwd G σ see (FinDist.pure x₀) o).toFinsupp = (viewLaw G σ see x₀ o).toFinsupp := by
    ext x
    rw [fwd_eq_viewMass G σ see hG hσ, viewLaw_apply]
  rw [← normalise_pure x₀, bayes_run, fwdPost_eq G σ see hm hp, ← hv]
  exact normalise_isPosteriorOf (fwd_nonNeg G σ see hm hp o)

omit [IsStrictOrderedRing K] [DecidableEq Ω] in
/-- no update stays a probability.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: ordered weights
* `[WaitWF D]`: well-formedness of the laws of waiting times

The result is `StaysProb noUpdate`. -/
theorem noUpdate_staysProb : StaysProb (noUpdate : UpdateRule S X K D Ω) :=
  fun _ _ _ _ _ _ _ hb => hb

omit [IsStrictOrderedRing K] in
/-- no update is order independent.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: ordered weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading

The result is `OrderIndependent noUpdate`. -/
theorem noUpdate_orderIndependent : OrderIndependent (noUpdate : UpdateRule S X K D Ω) :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

omit [IsStrictOrderedRing K] in
/-- prediction only is order independent.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`: ordered weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading

The result is `OrderIndependent predictOnly`. -/
theorem predictOnly_orderIndependent : OrderIndependent (predictOnly : UpdateRule S X K D Ω) :=
  fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- `resetAt b₀` agrees with conditional probability at positive mass.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `[DecidableEq K]`: the test of mass zero
* `b₀`: the belief after a reading of probability zero

The result is `AgreesAtPositive (resetAt b₀)`. -/
theorem resetAt_agreesAtPositive [DecidableEq K] (b₀ : FinDist K X) :
    AgreesAtPositive (resetAt b₀ : UpdateRule S X K D Ω) := by
  intro G σ see b ω hG hσ hb hm
  simp only [resetAt, hm, ↓reduceIte]
  exact normalise_isPosteriorOf (bayesStep_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) hb ω)

/-- `resetAt b₀` has the product form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `[DecidableEq K]`: the test of mass zero
* `b₀`: the belief after a reading of probability zero

The result is `ProductForm (resetAt b₀)`. -/
theorem resetAt_productForm [DecidableEq K] (b₀ : FinDist K X) :
    ProductForm (resetAt b₀ : UpdateRule S X K D Ω) :=
  (productForm_iff_agreesAtPositive _).2 (resetAt_agreesAtPositive b₀)

/-- `resetAt b₀` stays a probability if `b₀` is one.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `[DecidableEq K]`: the test of mass zero
* `b₀`: the belief after a reading of probability zero
* `h₀`: `b₀` is a probability

The result is `StaysProb (resetAt b₀)`. -/
theorem resetAt_staysProb [DecidableEq K] {b₀ : FinDist K X} (h₀ : b₀.IsProb) :
    StaysProb (resetAt b₀ : UpdateRule S X K D Ω) := by
  intro G σ see b ω hG hσ hb
  unfold resetAt
  split_ifs with hm
  · exact h₀
  · exact (normalise_isProb (bayesStep_nonNeg G σ see (moveLaw_nonNeg G σ hG hσ) hb.1 ω)).2 hm

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- one step from the zero measure gives the zero measure.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the weights
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b`: the belief
* `hb`: `b` denotes 0
* `ω`: the reading

The result is `(bayesStep G σ see b ω).toFinsupp = 0`. -/
theorem bayesStep_toFinsupp_zero (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) {b : FinDist K X} (hb : b.toFinsupp = 0) (ω : Ω) :
    (bayesStep G σ see b ω).toFinsupp = 0 := by
  simp only [bayesStep, FinDist.toFinsupp_map, FinDist.toFinsupp_filter, FinDist.toFinsupp_bind,
    hb]
  simp [Meas.bind, Meas.map, Finsupp.filter_zero, Finsupp.mapDomain_zero]

/-- the run of `resetAt` from a start state is a normalised forward step wherever the view has
positive mass.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `[DecidableEq K]`: the test of mass zero
* `b₀`: the belief after a reading of probability zero
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `x₀`: the start state
* `o`: the readings

The result is: the forward filter has mass 0, or the run denotes its normalisation. -/
theorem resetAt_run [DecidableEq K] (b₀ : FinDist K X) (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (x₀ : X)
    (o : List Ω) :
    (fwd G σ see (FinDist.pure x₀) o).mass = 0
      ∨ ((resetAt b₀ : UpdateRule S X K D Ω).run G σ see (FinDist.pure x₀) o).toFinsupp
        = (normalise (fwd G σ see (FinDist.pure x₀) o)).toFinsupp := by
  have hm := moveLaw_nonNeg G σ hG hσ
  have hp : (FinDist.pure x₀ : FinDist K X).NonNeg := (FinDist.isProb_pure _).1
  induction o using List.reverseRecOn with
  | nil =>
    refine Or.inr ?_
    show (FinDist.pure x₀).toFinsupp = (normalise (FinDist.pure x₀)).toFinsupp
    rw [normalise_pure]
  | append_singleton o ω ih =>
    have hf := fwd_nonNeg G σ see hm hp o
    have hs : fwd G σ see (FinDist.pure x₀) (o ++ [ω])
        = bayesStep G σ see (fwd G σ see (FinDist.pure x₀) o) ω := by
      rw [fwd_append]; rfl
    have hr : (resetAt b₀ : UpdateRule S X K D Ω).run G σ see (FinDist.pure x₀) (o ++ [ω])
        = resetAt b₀ G σ see ((resetAt b₀ : UpdateRule S X K D Ω).run G σ see
          (FinDist.pure x₀) o) ω := by
      simp [UpdateRule.run, List.foldl_append]
    rw [hs, hr]
    rcases ih with h0 | h1
    · left
      rw [← FinDist.mass_toFinsupp, bayesStep_toFinsupp_zero G σ see
        (toFinsupp_eq_zero_of_mass_zero hf h0)]
      simp [Meas.mass]
    · have hc := bayesStep_congr G σ see h1 ω
      by_cases hz : (fwd G σ see (FinDist.pure x₀) o).mass = 0
      · left
        rw [← FinDist.mass_toFinsupp, bayesStep_toFinsupp_zero G σ see
          (toFinsupp_eq_zero_of_mass_zero hf hz)]
        simp [Meas.mass]
      have hn : normalise (fwd G σ see (FinDist.pure x₀) o)
          = (fwd G σ see (FinDist.pure x₀) o).reweight fun _ => (fwd G σ see _ o).mass⁻¹ := rfl
      rw [hn, bayesStep_reweight_const] at hc
      have hmass : (bayesStep G σ see ((resetAt b₀ : UpdateRule S X K D Ω).run G σ see
          (FinDist.pure x₀) o) ω).mass
          = (fwd G σ see (FinDist.pure x₀) o).mass⁻¹
            * (bayesStep G σ see (fwd G σ see (FinDist.pure x₀) o) ω).mass := by
        rw [← FinDist.mass_toFinsupp, hc, FinDist.mass_toFinsupp, FD.mass_reweight_const, mul_comm]
      by_cases hz' : (bayesStep G σ see (fwd G σ see (FinDist.pure x₀) o) ω).mass = 0
      · exact Or.inl hz'
      right
      have hne : (bayesStep G σ see ((resetAt b₀ : UpdateRule S X K D Ω).run G σ see
          (FinDist.pure x₀) o) ω).mass ≠ 0 := by
        rw [hmass]; exact mul_ne_zero (inv_ne_zero hz) hz'
      simp only [resetAt, hne, ↓reduceIte]
      rw [normalise_congr hc, normalise_reweight_const _ (inv_ne_zero hz)]

/-- **`resetAt` is consistent with the path law**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`: the test of the reading
* `[DecidableEq K]`: the test of mass zero
* `b₀`: the belief after a reading of probability zero

The result is `PathConsistent (resetAt b₀)`. -/
theorem resetAt_pathConsistent [DecidableEq K] (b₀ : FinDist K X) :
    PathConsistent (resetAt b₀ : UpdateRule S X K D Ω) := by
  classical
  intro G σ see x₀ o hG hσ
  have hm := moveLaw_nonNeg G σ hG hσ
  have hp : (FinDist.pure x₀ : FinDist K X).NonNeg := (FinDist.isProb_pure _).1
  have hv : (fwd G σ see (FinDist.pure x₀) o).toFinsupp = (viewLaw G σ see x₀ o).toFinsupp := by
    ext x
    rw [fwd_eq_viewMass G σ see hG hσ, viewLaw_apply]
  rw [← hv]
  rcases resetAt_run b₀ G σ see hG hσ x₀ o with h0 | h1
  · rw [toFinsupp_eq_zero_of_mass_zero (fwd_nonNeg G σ see hm hp o) h0]
    intro x
    simp [Meas.mass]
  · intro x
    rw [h1]
    exact normalise_isPosteriorOf (fwd_nonNeg G σ see hm hp o) x

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- partial Bayes with the weight 1 on the evidence is `bayes`, up to denotation.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b`: the belief
* `ω`: the reading

The result is the equation of the two denotations. -/
theorem partialBayes_one (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (b : FinDist K X) (ω : Ω) :
    ((partialBayes 1 : UpdateRule S X K D Ω) G σ see b ω).toFinsupp
      = ((bayes : UpdateRule S X K D Ω) G σ see b ω).toFinsupp := by
  apply normalise_congr
  rw [FinDist.toFinsupp_add, FinDist.toFinsupp_reweight, FinDist.toFinsupp_reweight, sub_self,
    meas_reweight_one, meas_reweight_zero, add_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- partial Bayes with the weight 0 on the evidence is prediction only, up to denotation.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b`: the belief
* `ω`: the reading

The result is the equation of the two denotations. -/
theorem partialBayes_zero (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (b : FinDist K X) (ω : Ω) :
    ((partialBayes 0 : UpdateRule S X K D Ω) G σ see b ω).toFinsupp
      = ((predictOnly : UpdateRule S X K D Ω) G σ see b ω).toFinsupp := by
  apply normalise_congr
  rw [FinDist.toFinsupp_add, FinDist.toFinsupp_reweight, FinDist.toFinsupp_reweight, sub_zero,
    meas_reweight_one, meas_reweight_zero, zero_add]

omit [WaitWF D] in
/-- the history filter implements `bayes`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hm`: every law of one move is non-negative
* `b₀`: the start belief
* `hb`: `b₀` is non-negative

The result is `(Filter.history G σ see b₀).Implements bayes G σ see`. -/
theorem Filter.history_implements (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (hm : ∀ x, (G.moveLaw σ x).NonNeg) {b₀ : FinDist K X} (hb : b₀.NonNeg) :
    (Filter.history G σ see b₀).Implements bayes G σ see := by
  intro o ω
  simp only [Filter.history, bayes]
  rw [normalise_bayesStep_normalise G σ see (fwd_nonNeg G σ see hm hb o), fwd_append]
  rfl

end Candidates

/-- the history filter ticks.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b₀`: the start belief
* `x₀`: the start state

The result is `(Filter.history G σ see b₀).Ticks G see x₀ []`. -/
theorem Filter.history_ticks [Field K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (b₀ : FinDist K X) (x₀ : X) :
    (Filter.history G σ see b₀).Ticks G see x₀ [] :=
  memTicks_of_recordsView ⟨withMind_memoryOf G see _, rfl⟩

/-- a memory that some move from the start state keeps does not tick (for example the unit
memory).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `x₀`: the start state
* `mem`: the memory read in each state
* `m`: the move
* `hm`: `m` is a move of `G`
* `hs`: `m` starts at `x₀`
* `hk`: `m` lands with the memory of `x₀`

The result is `¬ MemTicks G x₀ mem`. -/
theorem not_memTicks_of_keep [Zero K] (G : EventGameForm S X K D) (x₀ : X) (mem : X → Mem)
    (m : Move S X) (hm : G.IsMove m) (hs : m.src = x₀) (hk : mem m.dst = mem x₀) :
    ¬ MemTicks G x₀ mem := by
  intro h
  have := h [] [m] ⟨hs, hm, trivial⟩ (List.nil_prefix) (by simp [EventGameForm.endState, hk])
  simp at this

/-- the filter with the unit memory.

* `X`, `K`: the states and the weights
* `Ω`: the readings
* `b`: the fixed belief

The result is the filter with the memory `()`, the meaning `b` and the update `fun _ _ => ()`. -/
def Filter.unit (b : FinDist K X) : Filter Ω Unit K X := ⟨fun _ => b, fun _ _ => ()⟩

/-- the unit memory does not tick.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `see`: the sensor
* `b`: the belief
* `x₀`: the start state
* `m`: the move
* `hm`: `m` is a move of `G`
* `hs`: `m` starts at `x₀`

The result is `¬ (Filter.unit b).Ticks G see x₀ ()`. -/
theorem Filter.unit_not_ticks [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (b : FinDist K X) (x₀ : X) (m : Move S X) (hm : G.IsMove m) (hs : m.src = x₀) :
    ¬ (Filter.unit (Ω := Ω) b).Ticks G see x₀ () := by
  apply not_memTicks_of_keep _ _ _ ⟨(x₀, ()), m.e, (m.y, ()), m.a, (m.dst, ())⟩
  · exact (G.augment_isMove _ _ _).2 ⟨by rw [← hs]; exact hm, rfl, rfl⟩
  · rfl
  · rfl

namespace Forgetful

/-- a sensor that shows whether the play landed at `sL`.
It has no parameters; the result is a sensor with the readings `Bool`. -/
def showsL : Sensor sig St Bool := fun _ _ _ x' => decide (x' = .sL)

/-- `even` is a policy at the draws.  It has no parameters; the result is
`even.IsPolicyAtDraws game`. -/
theorem even_isPolicy : even.IsPolicyAtDraws game := by
  refine ⟨fun e y a _ => ?_, fun _ _ _ _ => ?_⟩
  · cases a <;> simp [EventGameForm.menuAt, sig]
  · show FinDist.IsProb (⟨[(.L, 1 / 2), (.R, 1 / 2)]⟩ : FinDist ℚ Ac)
    refine ⟨fun p hp => ?_, by norm_num [FinDist.mass]⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num

/-- `left` is a policy at the draws.  It has no parameters; the result is
`left.IsPolicyAtDraws game`. -/
theorem left_isPolicy : left.IsPolicyAtDraws game := by
  refine ⟨fun e y a _ => ?_, fun _ _ _ _ => FinDist.isProb_pure _⟩
  cases a <;> simp [EventGameForm.menuAt, sig]

/-- **`bayes` does not stay a probability**: after a reading of probability zero it denotes the
zero measure.
It has no parameters; the result is `¬ StaysProb bayes` on this signature, over `ℚ`. -/
theorem bayes_not_staysProb :
    ¬ StaysProb (bayes : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := (h game left showsL (FinDist.pure .s0) false game_wf left_isPolicy
    (FinDist.isProb_pure _)).2
  revert this
  decide +kernel

/-- **no update does not agree with conditional probability**.
It has no parameters; the result is `¬ AgreesAtPositive noUpdate` on this signature. -/
theorem noUpdate_not_agreesAtPositive :
    ¬ AgreesAtPositive (noUpdate : UpdateRule sig St ℚ (WaitLaw ℚ) Unit) := by
  intro h
  have := h game even blind (FinDist.pure .s0) () game_wf even_isPolicy
    (FinDist.isProb_pure _).1 (by decide +kernel) .sL
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at this
  revert this
  decide +kernel

/-- **prediction only does not agree with conditional probability**.
It has no parameters; the result is `¬ AgreesAtPositive predictOnly` on this signature. -/
theorem predictOnly_not_agreesAtPositive :
    ¬ AgreesAtPositive (predictOnly : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := h game even showsL (FinDist.pure .s0) true game_wf even_isPolicy
    (FinDist.isProb_pure _).1 (by decide +kernel) .sL
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at this
  revert this
  decide +kernel

/-- **partial Bayes with the weight 1/2 does not agree with conditional probability**.
It has no parameters; the result is `¬ AgreesAtPositive (partialBayes (1 / 2))`. -/
theorem partialBayes_not_agreesAtPositive :
    ¬ AgreesAtPositive (partialBayes (1 / 2) : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := h game even showsL (FinDist.pure .s0) true game_wf even_isPolicy
    (FinDist.isProb_pure _).1 (by decide +kernel) .sL
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at this
  revert this
  decide +kernel

/-- **no update is not consistent with the path law**.
It has no parameters; the result is `¬ PathConsistent noUpdate` on this signature. -/
theorem noUpdate_not_pathConsistent :
    ¬ PathConsistent (noUpdate : UpdateRule sig St ℚ (WaitLaw ℚ) Unit) := by
  intro h
  have := h game even blind .s0 [()] game_wf even_isPolicy .s0
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at this
  revert this
  decide +kernel

/-- **prediction only is not consistent with the path law**.
It has no parameters; the result is `¬ PathConsistent predictOnly` on this signature. -/
theorem predictOnly_not_pathConsistent :
    ¬ PathConsistent (predictOnly : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := h game even showsL .s0 [true] game_wf even_isPolicy .sR
  rw [FinDist.toFinsupp_apply, FinDist.toFinsupp_apply, FinDist.mass_toFinsupp] at this
  revert this
  decide +kernel

/-- **prediction only does not stay a probability**: at a terminal state the prediction has
mass zero.  It has no parameters; the result is `¬ StaysProb predictOnly` on this signature. -/
theorem predictOnly_not_staysProb :
    ¬ StaysProb (predictOnly : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := (h game left showsL (FinDist.pure .sL) true game_wf left_isPolicy
    (FinDist.isProb_pure _)).2
  revert this
  decide +kernel

/-- **partial Bayes with the weight 1/2 does not stay a probability**.
It has no parameters; the result is `¬ StaysProb (partialBayes (1 / 2))`. -/
theorem partialBayes_not_staysProb :
    ¬ StaysProb (partialBayes (1 / 2) : UpdateRule sig St ℚ (WaitLaw ℚ) Bool) := by
  intro h
  have := (h game left showsL (FinDist.pure .sL) true game_wf left_isPolicy
    (FinDist.isProb_pure _)).2
  revert this
  decide +kernel

end Forgetful

/-! ### Route I: the memory in the information states (Section 2.5) -/

/-- the signature whose information states carry a second component, read off by the menus
through the first.

Mathematically `S` with `B × Λ` for `B`.

* `S`: the signature
* `Λ`: the second component of an information state
* `[DecidableEq Λ]`: equality of information states, which a signature carries

The result is a signature. -/
@[reducible] def _root_.SafeAgents.GameSig.withInfo (S : GameSig) (Λ : Type) [DecidableEq Λ] :
    GameSig :=
  { S with
    B := S.B × Λ
    decB := inferInstance
    menu := fun e b => S.menu e b.1 }

/-- the move of the underlying form.

* `S`, `X`: the signature and the states of the underlying form
* `Mem`: the memories
* `Λ`: what each mover sees of the memory
* `[DecidableEq Λ]`: as `GameSig.withInfo` asks
* `m`: the move of the form with route I

The result is `m` without the memories and the second components. -/
def Move.forgetInfo {Λ : Type} [DecidableEq Λ] (m : Move (S.withInfo Λ) (X × Mem)) : Move S X :=
  ⟨m.src.1, m.e, m.y.1, m.a, m.dst.1⟩

/-- **the form augmented by a memory that the movers see** (route I): `augment` over
`S.withInfo Λ`, each mover seeing `look i` of the memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `Λ`: what each mover sees of the memory
* `[DecidableEq Λ]`: as `GameSig.withInfo` asks
* `G`: the form
* `look`: what mover `i` sees of the memory `μ`, `look i μ`
* `updDraw`: the update of the memory at the draw
* `updLand`: the update of the memory at the landing

The result is a form on `X × Mem` over `S.withInfo Λ`. -/
def augmentInfo {Λ : Type} [DecidableEq Λ] (G : EventGameForm S X K D) (look : S.M → Mem → Λ)
    (updDraw : Mem → X → S.E → X → Mem) (updLand : Mem → S.E → X → S.A → X → Mem) :
    EventGameForm (S.withInfo Λ) (X × Mem) K D where
  info i z := (G.info i z.1, look i z.2)
  pre z := (G.pre z.1).map fun p => (p.1, (p.2, updDraw z.2 z.1 p.1 p.2))
  land e z a := (G.land e z.1 a).map fun x' => (x', updLand z.2 e z.1 a x')
  hold m := G.hold (Move.forgetInfo m)
  wp e z := G.wp e z.1
  rank z := G.rank z.1

section RouteI

variable {Λ : Type} [DecidableEq Λ] (G : EventGameForm S X K D) (look : S.M → Mem → Λ)
  (updDraw : Mem → X → S.E → X → Mem) (updLand : Mem → S.E → X → S.A → X → Mem)

/-- the menus of the form with route I are those of `G`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `Λ`: what each mover sees of the memory
* `[DecidableEq Λ]`: as `GameSig.withInfo` asks
* `G`: the form
* `look`: what mover `i` sees of the memory `μ`, `look i μ`
* `updDraw`: the update of the memory at the draw
* `updLand`: the update of the memory at the landing
* `e`: the event type
* `z`: the state

The result is the equation of the menus. -/
theorem augmentInfo_menuAt (e : S.E) (z : X × Mem) :
    (augmentInfo G look updDraw updLand).menuAt e z = G.menuAt e z.1 := rfl

/-- the moves of the form with route I project to moves of the underlying form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `Λ`: what each mover sees of the memory
* `[DecidableEq Λ]`: as `GameSig.withInfo` asks
* `G`: the form
* `look`: what mover `i` sees of the memory `μ`, `look i μ`
* `updDraw`: the update of the memory at the draw
* `updLand`: the update of the memory at the landing
* `[Zero K]`: the 0 of the weights
* `m`: the move

The result is: `m` is a move iff it forgets to a move of `G` and its memories follow `updDraw` and
`updLand`. -/
theorem augmentInfo_isMove [Zero K] (m : Move (S.withInfo Λ) (X × Mem)) :
    (augmentInfo G look updDraw updLand).IsMove m ↔
      G.IsMove (Move.forgetInfo m) ∧ m.y.2 = updDraw m.src.2 m.src.1 m.e m.y.1 ∧
        m.dst.2 = updLand m.y.2 m.e m.y.1 m.a m.dst.1 := by
  obtain ⟨⟨x, μ⟩, e, ⟨y, μ'⟩, a, ⟨x', μ''⟩⟩ := m
  simp only [IsMove, augmentInfo, FinDist.charges_map_iff, Move.forgetInfo]
  constructor
  · rintro ⟨⟨p, hp, hpe⟩, ha, ⟨x₁, hx₁, hx₁e⟩⟩
    simp only [Prod.mk.injEq] at hpe hx₁e
    obtain ⟨rfl, rfl, rfl⟩ := hpe
    obtain ⟨rfl, rfl⟩ := hx₁e
    exact ⟨⟨hp, ha, hx₁⟩, rfl, rfl⟩
  · rintro ⟨⟨hp, ha, hx⟩, rfl, rfl⟩
    exact ⟨⟨(e, y), hp, rfl⟩, ha, ⟨x', hx, rfl⟩⟩

/-- the form with route I satisfies the rank law if `G` does.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `Λ`: what each mover sees of the memory
* `[DecidableEq Λ]`: as `GameSig.withInfo` asks
* `G`: the form
* `look`: what mover `i` sees of the memory `μ`, `look i μ`
* `updDraw`: the update of the memory at the draw
* `updLand`: the update of the memory at the landing
* `[Zero K]`: the 0 of the weights
* `hG`: `G` satisfies the rank law

The result is `(augmentInfo G look updDraw updLand).RankLaw`. -/
theorem augmentInfo_rankLaw [Zero K] (hG : G.RankLaw) :
    (augmentInfo G look updDraw updLand).RankLaw :=
  fun m hm => hG _ ((augmentInfo_isMove G look updDraw updLand m).1 hm).1

/-- **the closed chain of route I is that of route M** when the policies correspond (they are
the same function).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `Λ`: what each mover sees of the memory
* `[DecidableEq Λ]`: as `GameSig.withInfo` asks
* `G`: the form
* `look`: what mover `i` sees of the memory `μ`, `look i μ`
* `updDraw`: the update of the memory at the draw
* `updLand`: the update of the memory at the landing
* `[Semiring K]`: sums and products of weights
* `σ`: the state policy on `X × Mem`
* `z`: the state

The result is the equation of the two steps. -/
theorem augmentInfo_step [Semiring K] (σ : StatePolicy S (X × Mem) K) (z : X × Mem) :
    (augmentInfo G look updDraw updLand).step σ z = (G.augment updDraw updLand).step σ z := by
  simp only [step, moveLaw, FD.map_bind, FD.map_map]
  rfl

end RouteI

/-- statement (expected): on route I, with the view as the memory, shown to `r` alone, and a
sensor that shows `r` its own play, `r` has perfect recall and is not absent-minded from the
start state with the empty memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights
* `[DecidableEq Ω]`: the readings in the memory
* `G`: the form
* `r`: the AI player
* `see`: the sensor
* `dec`: the decoding
* `hsee`: the sensor shows `r` its own play
* `x₀`: the start state

The result is perfect recall of `r` and no absent-mindedness, both from
`(x₀, [])` (stated, not proved). -/
theorem perfectRecall_of_recordsView [Zero K] [DecidableEq Ω] (G : EventGameForm S X K D)
    (r : S.M) (see : Sensor S X Ω) (dec : Ω → Option (S.Label × S.A))
    (hsee : SeesOwnPlay G r see dec) (x₀ : X) :
    (augmentInfo G (fun i (μ : List Ω) => if i = r then some μ else none) (fun μ _ _ _ => μ)
        (fun μ e y a x' => μ ++ [see e y a x'])).PerfectRecall (x₀, []) r ∧
      (augmentInfo G (fun i (μ : List Ω) => if i = r then some μ else none) (fun μ _ _ _ => μ)
        (fun μ e y a x' => μ ++ [see e y a x'])).NoAbsentMindedness (fun i => decide (i = r))
        (x₀, []) := by
  sorry

/-! ### Hypotheses ϑ and the root (Section 2.7) -/

/-- **ϑ is fixed**: every move keeps the component `hyp`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Θ`: the hypotheses ϑ
* `[Zero K]`: the 0 of the weights
* `G`: the form
* `hyp`: the hypothesis held in each state

The result is a proposition. -/
def HypFixed {Θ : Type} [Zero K] (G : EventGameForm S X K D) (hyp : X → Θ) : Prop :=
  ∀ m, G.IsMove m → hyp m.dst = hyp m.src ∧ hyp m.y = hyp m.src

/-- a move of `G` as a move of the form with a root.

* `S`, `X`: the signature and the states
* `m`: the move

The result is `m` with `some` on its three states. -/
def liftMove (m : Move S X) : Move S (Option X) := ⟨some m.src, m.e, some m.y, m.a, some m.dst⟩

/-- the root move with the action `a` landing at `x`.

* `S`, `X`: the signature and the states
* `e₀`: the event type of the root draw
* `a`: the root action
* `x`: the landing state

The result is `⟨none, e₀, none, a, some x⟩`. -/
def rootMove (e₀ : S.E) (a : S.A) (x : X) : Move S (Option X) := ⟨none, e₀, none, a, some x⟩

/-- **the form with a root** on `Option X`: at the root `none` one draw of the event type `e₀`,
whose action `a` lands by `priors a`; the root's information states, rank, waiting law and
waypoint flag are arguments.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[One K]`: the weight 1 of the root draw
* `G`: the form
* `e₀`: the event type of the root draw
* `priors`: the prior `priors a` of the start state of `G` after the root action `a`
* `rootInfo`: the information state of each mover at the root
* `rootRank`: the rank of the root
* `rootHold`: the law of the waiting time of a root move
* `rootWp`: the waypoint flag of the root draw

The result is a form on `Option X`. -/
def withRoot [One K] (G : EventGameForm S X K D) (e₀ : S.E) (priors : S.A → FinDist K X)
    (rootInfo : S.M → S.B) (rootRank : ℕ) (rootHold : Move S (Option X) → D) (rootWp : Bool) :
    EventGameForm S (Option X) K D where
  info i z := match z with
    | none => rootInfo i
    | some x => G.info i x
  pre z := match z with
    | none => FinDist.pure (e₀, none)
    | some x => (G.pre x).map fun p => (p.1, some p.2)
  land e z a := match z with
    | none => (priors a).map some
    | some y => (G.land e y a).map some
  hold m := match m.src, m.y, m.dst with
    | some x, some y, some x' => G.hold ⟨x, m.e, y, m.a, x'⟩
    | _, _, _ => rootHold m
  wp e z := match z with
    | none => rootWp
    | some y => G.wp e y
  rank z := match z with
    | none => rootRank
    | some x => G.rank x

section Root

variable [Semiring K] (G : EventGameForm S X K D) (e₀ : S.E) (priors : S.A → FinDist K X)
  (rootInfo : S.M → S.B) (rootRank : ℕ) (rootHold : Move S (Option X) → D) (rootWp : Bool)

/-- the moves of the form with a root: root moves and lifted moves of `G`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `e₀`: the event type of the root draw
* `priors`: the prior `priors a` of the start state of `G` after the root action `a`
* `rootInfo`: the information state of each mover at the root
* `rootRank`: the rank of the root
* `rootHold`: the law of the waiting time of a root move
* `rootWp`: the waypoint flag of the root draw
* `m`: the move
* `hm`: `m` is a move of the form with a root

The result is: `m` is a root move to a state charged by `priors m.a`, or a lifted move of `G`. -/
theorem withRoot_isMove {m : Move S (Option X)}
    (hm : (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).IsMove m) :
    (∃ x, m = rootMove e₀ m.a x ∧ m.a ∈ S.menu e₀ (rootInfo (S.owner e₀)) ∧
        (priors m.a).Charges x) ∨
      ∃ m', m = liftMove m' ∧ G.IsMove m' := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hp, ha, hl⟩ := hm
  cases src with
  | none =>
    have hpe := FinDist.Charges.of_pure hp
    simp only [Prod.mk.injEq] at hpe
    obtain ⟨rfl, rfl⟩ := hpe
    obtain ⟨x, hx, rfl⟩ := FinDist.charges_map_iff.1 hl
    exact Or.inl ⟨x, rfl, ha, hx⟩
  | some x =>
    obtain ⟨q, hq, hqe⟩ := FinDist.charges_map_iff.1 hp
    simp only [Prod.mk.injEq] at hqe
    obtain ⟨rfl, rfl⟩ := hqe
    obtain ⟨x', hx', rfl⟩ := FinDist.charges_map_iff.1 hl
    exact Or.inr ⟨⟨x, q.1, q.2, a, x'⟩, rfl, hq, ha, hx'⟩

/-- **well-formedness of the form with a root**, from that of `G` and of the priors.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form
* `e₀`: the event type of the root draw
* `priors`: the prior `priors a` of the start state of `G` after the root action `a`
* `rootInfo`: the information state of each mover at the root
* `rootRank`: the rank of the root
* `rootHold`: the law of the waiting time of a root move
* `rootWp`: the waypoint flag of the root draw
* `[PartialOrder K]`, `[IsOrderedRing K]`: the order of the weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `hG`: `G` is well formed
* `hmenu`: the root menu is not empty and has no duplicates
* `hchance`: a chance root has one action
* `hprior`: every prior on the root menu is a probability
* `hrank`: every state charged by a prior has a rank below `rootRank`
* `hhold`: the waiting laws of the root moves are well formed

The result is `(withRoot G e₀ priors rootInfo rootRank rootHold rootWp).WF`. -/
theorem withRoot_wf [PartialOrder K] [IsOrderedRing K] [WaitWF D] (hG : G.WF)
    (hmenu : S.menu e₀ (rootInfo (S.owner e₀)) ≠ [] ∧ (S.menu e₀ (rootInfo (S.owner e₀))).Nodup)
    (hchance : S.kind (S.owner e₀) = Kind.chance → (S.menu e₀ (rootInfo (S.owner e₀))).length = 1)
    (hprior : ∀ a ∈ S.menu e₀ (rootInfo (S.owner e₀)), (priors a).IsProb)
    (hrank : ∀ a ∈ S.menu e₀ (rootInfo (S.owner e₀)), ∀ x, (priors a).Charges x →
      G.rank x < rootRank)
    (hhold : ∀ a x, WaitWF.WF (rootHold (rootMove e₀ a x))) :
    (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).WF where
  pre_nonneg z := by
    cases z with
    | none => exact (FinDist.isProb_pure _).1
    | some x => exact FD.nonNeg_map _ (hG.pre_nonneg x)
  pre_mass z := by
    cases z with
    | none => exact Or.inr (FinDist.mass_pure _)
    | some x =>
      rcases hG.pre_mass x with h | h
      · left
        simpa [isTerminal, withRoot, FinDist.map] using h
      · right
        show ((G.pre x).map _).mass = 1
        rw [FD.mass_map]
        exact h
  menu_ok z p hp := by
    cases z with
    | none =>
      obtain rfl := FinDist.Charges.of_pure hp
      exact hmenu
    | some x =>
      obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
      exact hG.menu_ok x q hq
  chance_forced z p hp := by
    cases z with
    | none =>
      obtain rfl := FinDist.Charges.of_pure hp
      exact hchance
    | some x =>
      obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
      exact hG.chance_forced x q hq
  land_prob z p hp a ha := by
    cases z with
    | none =>
      obtain rfl := FinDist.Charges.of_pure hp
      exact (hprior a ha).map _
    | some x =>
      obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 hp
      exact (hG.land_prob x q hq a ha).map _
  rank_lt m hm := by
    rcases withRoot_isMove G e₀ priors rootInfo rootRank rootHold rootWp hm with
      ⟨x, he, ha, hx⟩ | ⟨m', rfl, hm'⟩
    · rw [he]
      exact hrank _ ha x hx
    · exact hG.rank_lt m' hm'
  hold_wf m hm := by
    rcases withRoot_isMove G e₀ priors rootInfo rootRank rootHold rootWp hm with
      ⟨x, he, -, -⟩ | ⟨m', rfl, hm'⟩
    · rw [he]
      exact hhold _ x
    · exact hG.hold_wf m' hm'

variable {G e₀ priors rootInfo rootRank rootHold rootWp}

/-- the law of one move from `some x` is that of `G`, lifted.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form (implicit here)
* `e₀`: the event type of the root draw
* `priors`: the prior `priors a` of the start state of `G` after the root action `a`
* `rootInfo`: the information state of each mover at the root
* `rootRank`: the rank of the root
* `rootHold`: the law of the waiting time of a root move
* `rootWp`: the waypoint flag of the root draw
* `σ`: the state policy on `Option X`
* `σ'`: the state policy on `X`
* `hσ`: σ is σ' at the states `some y`
* `x`: the state

The result is the equation of the two laws. -/
theorem withRoot_moveLaw_some (σ : StatePolicy S (Option X) K) (σ' : StatePolicy S X K)
    (hσ : ∀ e y, σ e (some y) = σ' e y) (x : X) :
    (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).moveLaw σ (some x)
      = (G.moveLaw σ' x).map liftMove := by
  simp only [moveLaw, withRoot, FD.bind_map, FD.map_bind, FD.map_map]
  apply FD.bind_congr
  intro p
  simp only [Function.comp_apply, hσ, FD.map_map]
  rfl

/-- the law of the root move under the root action `a₀`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form (implicit here)
* `e₀`: the event type of the root draw
* `priors`: the prior `priors a` of the start state of `G` after the root action `a`
* `rootInfo`: the information state of each mover at the root
* `rootRank`: the rank of the root
* `rootHold`: the law of the waiting time of a root move
* `rootWp`: the waypoint flag of the root draw
* `σ`: the state policy on `Option X`
* `a₀`: the root action
* `hroot`: σ plays `a₀` at the root

The result is `moveLaw σ none = (priors a₀).map (rootMove e₀ a₀)`. -/
theorem withRoot_moveLaw_none (σ : StatePolicy S (Option X) K) (a₀ : S.A)
    (hroot : σ e₀ none = FinDist.pure a₀) :
    (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).moveLaw σ none
      = (priors a₀).map (rootMove e₀ a₀) := by
  simp only [moveLaw, withRoot, FD.pure_bind, hroot, FD.map_map]
  rfl

/-- `some x` is terminal iff `x` is terminal in `G`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form (implicit here)
* `e₀`: the event type of the root draw
* `priors`: the prior `priors a` of the start state of `G` after the root action `a`
* `rootInfo`: the information state of each mover at the root
* `rootRank`: the rank of the root
* `rootHold`: the law of the waiting time of a root move
* `rootWp`: the waypoint flag of the root draw
* `x`: the state

The result is the equation of the two flags. -/
theorem withRoot_isTerminal_some (x : X) :
    (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).isTerminal (some x)
      = G.isTerminal x := by
  simp [isTerminal, withRoot, FinDist.map]

/-- the path law from `some x` is that of `G`, lifted.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: sums and products of weights
* `G`: the form (implicit here)
* `e₀`: the event type of the root draw
* `priors`: the prior `priors a` of the start state of `G` after the root action `a`
* `rootInfo`: the information state of each mover at the root
* `rootRank`: the rank of the root
* `rootHold`: the law of the waiting time of a root move
* `rootWp`: the waypoint flag of the root draw
* `σ`: the state policy on `Option X`
* `σ'`: the state policy on `X`
* `hσ`: σ is σ' at the states `some y`
* `n`: the fuel
* `x`: the start state

The result is the equation of the path laws, for every fuel `n` and state `x`. -/
theorem withRoot_pathLaw_some (σ : StatePolicy S (Option X) K) (σ' : StatePolicy S X K)
    (hσ : ∀ e y, σ e (some y) = σ' e y) :
    ∀ n x, (withRoot G e₀ priors rootInfo rootRank rootHold rootWp).pathLaw σ n (some x)
      = (G.pathLaw σ' n x).map (List.map liftMove)
  | 0, x => rfl
  | n + 1, x => by
    simp only [pathLaw, withRoot_isTerminal_some]
    split_ifs
    · rfl
    · rw [withRoot_moveLaw_some σ σ' hσ, FD.bind_map, FD.map_bind]
      apply FD.bind_congr
      intro m
      simp only [Function.comp_apply, liftMove]
      rw [withRoot_pathLaw_some σ σ' hσ n m.dst, FD.map_map, FD.map_map]
      rfl

end Root

/-- under the rank law and a policy at the draws, the path law does not depend on fuel beyond the
rank.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[NoZeroDivisors K]`, `[Nontrivial K]`: products of non-zero weights are not 0
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `σ`: the state policy
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `n`, `n'`: the two fuels
* `x`: the start state

The result is: for fuels `n`, `n'` at least the rank of `x`, the two path laws have the same
denotation. -/
theorem pathLaw_fuel [Semiring K] [PartialOrder K] [IsOrderedRing K] [NoZeroDivisors K]
    [Nontrivial K] [WaitWF D] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) :
    ∀ n n' x, G.rank x ≤ n → G.rank x ≤ n' →
      (G.pathLaw σ n x).toFinsupp = (G.pathLaw σ n' x).toFinsupp := by
  have hterm : ∀ x, G.rank x = 0 → G.isTerminal x = true := by
    intro x h0
    by_contra ht
    obtain ⟨m, hm, hs⟩ := G.exists_move hG hσ (by simpa using ht)
    have := hG.rank_lt m hm
    rw [hs] at this
    omega
  intro n
  induction n with
  | zero =>
    intro n' x h0 _
    have ht := hterm x (by omega)
    cases n' with
    | zero => rfl
    | succ k => simp [pathLaw, ht]
  | succ k ih =>
    intro n' x hn hn'
    cases n' with
    | zero =>
      have ht := hterm x (by omega)
      simp [pathLaw, ht]
    | succ k' =>
      simp only [pathLaw]
      split_ifs with ht
      · rfl
      · apply FinDist.toFinsupp_bind_congr
        intro m hm
        obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
        have hr := hG.rank_lt m hmv
        rw [hs] at hr
        rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, ih k' m.dst (by omega) (by omega)]

/-- **the path law from the root** under the action `a₀` is the mixture over `priors a₀` of the
path laws of `G`, each history with the root move in front.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[NoZeroDivisors K]`, `[Nontrivial K]`: as for `pathLaw_fuel`
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `G`: the form
* `e₀`: the event type of the root draw
* `priors`: the prior `priors a` of the start state of `G` after the root action `a`
* `rootInfo`: the information state of each mover at the root
* `rootRank`: the rank of the root
* `rootHold`: the law of the waiting time of a root move
* `rootWp`: the waypoint flag of the root draw
* `σ`: the state policy on `Option X`
* `σ'`: the state policy on `X`
* `a₀`: the root action
* `hG`: `G` is well formed
* `hσ'`: σ' is a policy at the draws
* `hσ`: σ is σ' at the states `some y`
* `hroot`: σ plays `a₀` at the root
* `hrank`: the states charged by `priors a₀` have ranks below `rootRank`
* `hpos`: `rootRank` is positive

The result is the equation of the two denotations. -/
theorem pathLawFrom_withRoot [Semiring K] [PartialOrder K] [IsOrderedRing K] [NoZeroDivisors K]
    [Nontrivial K] [WaitWF D] (G : EventGameForm S X K D) (e₀ : S.E)
    (priors : S.A → FinDist K X) (rootInfo : S.M → S.B) (rootRank : ℕ)
    (rootHold : Move S (Option X) → D) (rootWp : Bool) (σ : StatePolicy S (Option X) K)
    (σ' : StatePolicy S X K) (a₀ : S.A) (hG : G.WF) (hσ' : σ'.IsPolicyAtDraws G)
    (hσ : ∀ e y, σ e (some y) = σ' e y) (hroot : σ e₀ none = FinDist.pure a₀)
    (hrank : ∀ x, (priors a₀).Charges x → G.rank x < rootRank) (hpos : 0 < rootRank) :
    ((withRoot G e₀ priors rootInfo rootRank rootHold rootWp).pathLawFrom σ none).toFinsupp
      = ((priors a₀).bind fun x =>
          (G.pathLawFrom σ' x).map fun h => rootMove e₀ a₀ x :: h.map liftMove).toFinsupp := by
  obtain ⟨k, rfl⟩ : ∃ k, rootRank = k + 1 := ⟨rootRank - 1, by omega⟩
  have hnt : (withRoot G e₀ priors rootInfo (k + 1) rootHold rootWp).isTerminal none = false :=
    rfl
  show ((withRoot G e₀ priors rootInfo (k + 1) rootHold rootWp).pathLaw σ (k + 1) none).toFinsupp
    = _
  simp only [pathLaw, hnt, Bool.false_eq_true, ↓reduceIte]
  rw [withRoot_moveLaw_none σ a₀ hroot, FD.bind_map]
  apply FinDist.toFinsupp_bind_congr
  intro x hx
  simp only [Function.comp_apply, rootMove]
  rw [withRoot_pathLaw_some σ σ' hσ k x, FD.map_map, FinDist.toFinsupp_map, FinDist.toFinsupp_map,
    pathLaw_fuel G σ' hG hσ' k (G.rank x) x (by have := hrank x hx; omega) le_rfl]
  rfl

/-- **the filter from the root agrees with the filter of `G` started at the prior**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[DecidableEq Ω]`: as for `bayesStep`
* `G`: the form
* `e₀`: the event type of the root draw
* `priors`: the prior `priors a` of the start state of `G` after the root action `a`
* `rootInfo`: the information state of each mover at the root
* `rootRank`: the rank of the root
* `rootHold`: the law of the waiting time of a root move
* `rootWp`: the waypoint flag of the root draw
* `σ`: the state policy on `Option X`
* `σ'`: the state policy on `X`
* `a₀`: the root action
* `see`: the sensor on `G`
* `seeR`: the sensor on the form with a root
* `ω₀`: the reading of the root move
* `hσ`: σ is σ' at the states `some y`
* `hroot`: σ plays `a₀` at the root
* `hsee`: `seeR` reads the lifted moves as `see`
* `hsee₀`: `seeR` reads the root move as `ω₀`
* `o`: the readings after the root

The result is `fwd (withRoot …) σ seeR (pure none) (ω₀ :: o) = (fwd G σ' see (priors a₀) o).map
some`. -/
theorem fwd_withRoot [Semiring K] [DecidableEq Ω] (G : EventGameForm S X K D) (e₀ : S.E)
    (priors : S.A → FinDist K X) (rootInfo : S.M → S.B) (rootRank : ℕ)
    (rootHold : Move S (Option X) → D) (rootWp : Bool) (σ : StatePolicy S (Option X) K)
    (σ' : StatePolicy S X K) (a₀ : S.A) (see : Sensor S X Ω) (seeR : Sensor S (Option X) Ω)
    (ω₀ : Ω) (hσ : ∀ e y, σ e (some y) = σ' e y) (hroot : σ e₀ none = FinDist.pure a₀)
    (hsee : ∀ e y a x', seeR e (some y) a (some x') = see e y a x')
    (hsee₀ : ∀ x', seeR e₀ none a₀ (some x') = ω₀) (o : List Ω) :
    fwd (withRoot G e₀ priors rootInfo rootRank rootHold rootWp) σ seeR (FinDist.pure none)
        (ω₀ :: o) = (fwd G σ' see (priors a₀) o).map some := by
  have hstep : ∀ (b : FinDist K X) ω,
      bayesStep (withRoot G e₀ priors rootInfo rootRank rootHold rootWp) σ seeR (b.map some) ω
        = (bayesStep G σ' see b ω).map some := by
    intro b ω
    simp only [bayesStep, FD.bind_map]
    have hk : ((withRoot G e₀ priors rootInfo rootRank rootHold rootWp).moveLaw σ ∘ some)
        = fun x => (G.moveLaw σ' x).map liftMove :=
      funext fun x => withRoot_moveLaw_some σ σ' hσ x
    have hP : ((fun m => decide (seeR.ofMove m = ω)) ∘ liftMove)
        = fun m => decide (see.ofMove m = ω) := by
      funext m
      show decide (seeR m.e (some m.y) m.a (some m.dst) = ω) = decide (see m.e m.y m.a m.dst = ω)
      rw [hsee]
    rw [hk, ← FD.map_bind, FD.filter_map, FD.map_map, FD.map_map, hP]
    rfl
  have h0 : bayesStep (withRoot G e₀ priors rootInfo rootRank rootHold rootWp) σ seeR
      (FinDist.pure none) ω₀ = (priors a₀).map some := by
    simp only [bayesStep, FD.pure_bind]
    rw [withRoot_moveLaw_none σ a₀ hroot, FD.filter_map, FD.map_map]
    have : (priors a₀).filter ((fun m => decide (seeR.ofMove m = ω₀)) ∘ rootMove e₀ a₀)
        = priors a₀ := by
      obtain ⟨l⟩ := priors a₀
      simp [FinDist.filter, Sensor.ofMove, rootMove, hsee₀]
    rw [this]
    rfl
  rw [fwd_cons, h0]
  clear h0
  generalize priors a₀ = b
  induction o generalizing b with
  | nil => rfl
  | cons ω o ih =>
    rw [fwd_cons, hstep, ih]
    rfl

/-! ### The example `Coin` (Section 2.7), by the kernel

Two hypotheses with the biases 1/4 and 3/4 and the prior 1/2 each; after the root, n throws
each show heads or tails.  The state of `world` is (ϑ, number of throws left); a throw is a
chance draw of the event type `heads` or `tails`.  The examples use explicit lists of states,
written when `reachableStates` sorted by well-founded recursion, which the kernel did not
evaluate; since ruling 76 it is a listing by rank that the kernel evaluates. -/

namespace Coin

/-- event types: the root and the two faces.  It has no parameters; the result is the type of
event types. -/
inductive Ev
  /-- the draw of ϑ at the root -/
  | root
  /-- a throw that shows heads -/
  | heads
  /-- a throw that shows tails -/
  | tails
  deriving DecidableEq, Repr

/-- chance owns every event type; one information state, one action.
It has no parameters; the result is the signature `sig`. -/
@[reducible] def sig : GameSig where
  M := Unit
  E := Ev
  B := Unit
  A := Unit
  kind := fun _ => .chance
  owner := fun _ => ()
  menu := fun _ _ => [()]

/-- the bias of the coin under ϑ.
Its argument (unnamed) is ϑ; the result is the probability of heads, 1/4 or 3/4. -/
def bias : Bool → ℚ
  | false => 1 / 4
  | true => 3 / 4

/-- the model given ϑ.
Its state `(ϑ, k)` has `k` throws left.  It has no parameters; the result is a form on `Bool × ℕ`
over `sig`. -/
def world : EventGameForm sig (Bool × ℕ) ℚ where
  info := fun _ _ => ()
  pre := fun
    | (θ, k + 1) => ⟨[((.heads, (θ, k + 1)), bias θ), ((.tails, (θ, k + 1)), 1 - bias θ)]⟩
    | (_, 0) => ⟨[]⟩
  land := fun _ y _ =>
    match y with
    | (θ, k + 1) => FinDist.pure (θ, k)
    | (_, 0) => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun y => y.2

/-- the prior, with `n` throws left.

* `n`: the number of throws

The result is 1/2 at `(false, n)` and at `(true, n)`. -/
def prior (n : ℕ) : FinDist ℚ (Bool × ℕ) := ⟨[((false, n), 1 / 2), ((true, n), 1 / 2)]⟩

/-- the form with the root in front.

* `n`: the number of throws

The result is `withRoot world` with the prior `prior n`, the rank
`n + 1` and the waiting time 1. -/
def game (n : ℕ) : EventGameForm sig (Option (Bool × ℕ)) ℚ :=
  withRoot world .root (fun _ => prior n) (fun _ => ()) (n + 1) (fun _ => WaitLaw.fixed 1) true

/-- the reading of an event type: the face, nothing at the root.
Its argument (unnamed) is the event type; the result is the reading. -/
def readOf : Ev → Option Bool
  | .root => none
  | .heads => some true
  | .tails => some false

/-- the sensor on `game`: it shows the outcome.
It has no parameters; the result is a sensor with the readings `Option Bool`. -/
def sees : Sensor sig (Option (Bool × ℕ)) (Option Bool) := fun e _ _ _ => readOf e

/-- the sensor on `world`.
It has no parameters; the result is a sensor with the readings `Option Bool`. -/
def seesW : Sensor sig (Bool × ℕ) (Option Bool) := fun e _ _ _ => readOf e

/-- the policy: the one action.

* `X`: the states

The result is the state policy with the point mass at `()`. -/
def chance {X : Type} : StatePolicy sig X ℚ := fun _ _ => FinDist.pure ()

/-- the waiting time 1 is well formed.  It has no parameters; the result is `WaitLaw.WF
(WaitLaw.fixed 1)`. -/
theorem fixed_wf : WaitLaw.WF (WaitLaw.fixed (1 : ℚ)) := (WaitLaw.wfB_iff _).1 (by decide +kernel)

/-- the model given ϑ is well formed.  It has no parameters; the result is `world.WF`. -/
theorem world_wf : world.WF where
  pre_nonneg x := by
    obtain ⟨θ, _ | k⟩ := x
    · intro p hp
      simp [world] at hp
    · intro p hp
      simp only [world, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> cases θ <;> norm_num [bias]
  pre_mass x := by
    obtain ⟨θ, _ | k⟩ := x
    · exact Or.inl rfl
    · exact Or.inr (by simp [world, FinDist.mass])
  menu_ok _ _ _ := by simp [EventGameForm.menuAt]
  chance_forced _ _ _ _ := by simp [EventGameForm.menuAt]
  land_prob x p hp a _ := by
    obtain ⟨w, hw, -⟩ := hp
    obtain ⟨θ, _ | k⟩ := x
    · simp [world] at hw
    · simp only [world, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
      rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact FinDist.isProb_pure _
  rank_lt := by
    rintro ⟨⟨θ, _ | k⟩, e, y, a, dst⟩ ⟨⟨w, hw, -⟩, -, hl⟩
    · simp [world] at hw
    · simp only [world, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
      have hy : y = (θ, k + 1) := by rcases hw with h | h <;> exact h.1.2
      subst hy
      have hd := FinDist.Charges.of_pure (a := (θ, k)) hl
      subst hd
      show k < k + 1
      omega
  hold_wf _ _ := fixed_wf

/-- the prior is a probability.

* `n`: the number of throws

The result is `(prior n).IsProb`. -/
theorem prior_isProb (n : ℕ) : (prior n).IsProb := by
  refine ⟨fun p hp => ?_, by norm_num [prior, FinDist.mass]⟩
  simp only [prior, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> norm_num

/-- the form with the root is well formed.

* `n`: the number of throws

The result is `(game n).WF`. -/
theorem game_wf (n : ℕ) : (game n).WF := by
  refine withRoot_wf world .root (fun _ => prior n) (fun _ => ()) (n + 1) (fun _ => WaitLaw.fixed 1)
    true world_wf (by simp) (fun _ => rfl) (fun _ _ => prior_isProb n) ?_
    (fun _ _ => fixed_wf)
  rintro _ _ x ⟨w, hw, -⟩
  simp only [prior, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hw
  rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact Nat.lt_succ_self n

/-- the views of `n` throws.  Its argument (unnamed) is the number of throws `n`; the result is
the list of the 2ⁿ views. -/
def throws : ℕ → List (List (Option Bool))
  | 0 => [[]]
  | n + 1 => (throws n).flatMap fun o => [o ++ [some true], o ++ [some false]]

/-- the states of `game n`, by decreasing rank.

* `n`: the number of throws

The result is the list of states. -/
def states (n : ℕ) : List (Option (Bool × ℕ)) :=
  none :: (List.range (n + 1)).flatMap fun d => [some (false, n - d), some (true, n - d)]

/-- **`fwd` and `viewMass` agree** (n = 3): on every view of the root and three throws, and at
every state.  It has no parameters; the check returns `true`. -/
example : (throws 3).all (fun o => (states 3).all fun x =>
    decide ((fwd (game 3) chance sees (FinDist.pure none) (none :: o)).weight x
      = viewMass (game 3) chance sees none (none :: o) x)) = true := by
  decide +kernel

/-! #### Three memories: the view, the pair of counts, the unit memory -/

/-- the update of the pair of counts (heads, tails).
Its arguments (unnamed) are the pair of counts and the reading; the result is the next pair. -/
def updC : ℕ × ℕ → Option Bool → ℕ × ℕ
  | (h, t), some true => (h + 1, t)
  | (h, t), some false => (h, t + 1)
  | c, none => c

/-- the meaning of a pair of counts: the posterior after `h` heads and `t` tails of `n` throws.

* `n`: the number of throws
* `μ`: the pair of counts (heads, tails)

The result is the normalised list of `1/2 · bias ϑ ^ h · (1 - bias ϑ) ^ t` at `(ϑ, n - (h + t))`. -/
def countsBel (n : ℕ) (μ : ℕ × ℕ) : FinDist ℚ (Bool × ℕ) :=
  normalise ⟨[((false, n - (μ.1 + μ.2)), 1 / 2 * bias false ^ μ.1 * (1 - bias false) ^ μ.2),
    ((true, n - (μ.1 + μ.2)), 1 / 2 * bias true ^ μ.1 * (1 - bias true) ^ μ.2)]⟩

/-- the filter with the pair of counts as memory.

* `n`: the number of throws

The result is the filter `⟨countsBel n, updC⟩`. -/
def counts (n : ℕ) : Filter (Option Bool) (ℕ × ℕ) ℚ (Bool × ℕ) := ⟨countsBel n, updC⟩

/-- the pairs of counts of at most `n + 1` throws.

* `n`: the number of throws

The result is the list of the pairs `(h, t)` with
`h + t ≤ n + 1`. -/
def countsMems (n : ℕ) : List (ℕ × ℕ) :=
  (List.range (n + 2)).flatMap fun h => (List.range (n + 2 - h)).map fun t => (h, t)

/-- **the counts are `IsBayes`** on the model given the prior (n = 3), at every pair of counts
of at most four throws and every reading.

* `μ`: a pair of counts; the unnamed hypothesis after it says that `μ` is listed in
  `countsMems 3`, and the statement goes on with the reading `ω`

The result is the posterior equation at `μ` and `ω`. -/
theorem counts_isBayes_three : ∀ μ ∈ countsMems 3, ∀ ω : Option Bool,
    IsPosteriorOf ((counts 3).bel ((counts 3).upd μ ω)).toFinsupp
      (bayesStep world chance seesW ((counts 3).bel μ) ω).toFinsupp := by
  have h : (countsMems 3).all (fun μ => [none, some true, some false].all fun ω =>
      isPosteriorOfB ((counts 3).bel ((counts 3).upd μ ω))
        (bayesStep world chance seesW ((counts 3).bel μ) ω)) = true := by
    decide +kernel
  intro μ hμ ω
  apply isPosteriorOf_of_B
  exact List.all_eq_true.1 (List.all_eq_true.1 h μ hμ) ω (by rcases ω with _ | _ | _ <;> simp)

/-- **the numbers of reachable memories and beliefs** after n = 3 throws: 2ⁿ views, n + 1 pairs
of counts, n + 1 beliefs.
It has no parameters; the result is the equation of the three numbers 8, 4 and 4. -/
example : (throws 3).length = 8 ∧ ((throws 3).map fun o => o.foldl updC (0, 0)).dedup.length = 4
    ∧ ((throws 3).map fun o =>
      (normalise (fwd world chance seesW (prior 3) o)).entries).dedup.length = 4 := by
  decide +kernel

/-- the form with the pair of counts as memory.

* `n`: the number of throws

The result is `withMind (game n) sees updC`. -/
def countsForm (n : ℕ) : EventGameForm sig (Option (Bool × ℕ) × (ℕ × ℕ)) ℚ :=
  withMind (game n) sees updC

/-- its states: 1 + 2 · (n + 1)(n + 2)/2.

* `n`: the number of throws

The result is the list of states. -/
def countsStates (n : ℕ) : List (Option (Bool × ℕ) × (ℕ × ℕ)) :=
  (none, (0, 0)) :: (List.range (n + 1)).flatMap fun d =>
    (List.range (d + 1)).flatMap fun h => [false, true].map fun θ => (some (θ, n - d), (h, d - h))

/-- the form with the unit memory.

* `n`: the number of throws

The result is `withMind (game n) sees (fun _ _ => ())`. -/
def unitForm (n : ℕ) : EventGameForm sig (Option (Bool × ℕ) × Unit) ℚ :=
  withMind (game n) sees fun _ _ => ()

/-- the policy `chance` is on the menus.

* `X`, `D`: the states and the laws of
  waiting times of the form
* `G`: the form

The result is `chance.OnMenu G`. -/
theorem chance_onMenu {X D : Type} (G : EventGameForm sig X ℚ D) :
    (chance : StatePolicy sig X ℚ).OnMenu G :=
  fun _ _ _ _ => List.mem_singleton.2 rfl

/-- **the fibre of the unit memory has mass n + 2** (n = 3): the expected number of states on a
history, with the root; the unit memory does not tick.
It has no parameters; the result is the equation of the mass and 5. -/
theorem unit_fibre_mass :
    Meas.mass (fibre Prod.snd (occ (unitForm 3) chance (none, ())) ()) = 5 := by
  rw [mass_fibre_occ, fibreMass_eq_table _ chance (chance_onMenu _) Prod.snd ()
    ((states 3).map fun x => (x, ())) (by decide +kernel) _ (by decide +kernel)]
  decide +kernel

/-! #### n = 30 -/

/-- **the posterior of ϑ after 20 heads and 10 tails**, by `fwdNormal` (about 1 s): the odds are
3¹⁰ : 1.  It has no parameters; the result is the equation of the weight and 59049/59050. -/
example : (normalise (fwdNormal world chance seesW (prior 30)
    (List.replicate 20 (some true) ++ List.replicate 10 (some false)))).weight (true, 0)
      = 59049 / 59050 := by
  decide +kernel

/-- **the likelihood of a count** by the table evaluator, as the mass of a fibre of the counts:
4 heads of 10 throws.  For n = 30 the same evaluation (count (20, 10), 993 states) took about
35 s in the kernel; it is not kept in the file.
It has no parameters; the result is the equation of the mass and 42525/524288. -/
theorem counts_likelihood_ten :
    Meas.mass (fibre Prod.snd (occ (countsForm 10) chance (none, (0, 0))) (4, 6))
      = 42525 / 524288 := by
  rw [mass_fibre_occ, fibreMass_eq_table _ chance (chance_onMenu _) Prod.snd (4, 6)
    (countsStates 10) (by decide +kernel) _ (by decide +kernel)]
  decide +kernel

end Coin

end Mind
end SafeAgents
