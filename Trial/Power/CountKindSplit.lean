import Trial.Power.CountSMCounts

/-!
# Trial: A round played in two sub-rounds, such as two agents who move one after the other

Question B4 for events of different kinds within one model (step (g) of
`notes/phase-a-g-semimarkov.md`, Section 5). First kind: the sub-rounds of one round, for example
two agents who move one after the other. In the models with durations of step G3 a sub-round is a
state with the wait 0.

* **The relation** `RoundModel.SubRounds M M' e S`: the model `M'` plays the rounds of `M` from the
  states of `S` in two sub-rounds and every other round as `M` does. It is a relation between two
  models along the map `e` of the states, not an operation on models (ruling 107).
* **Three conditions**, each stated on its own: the aims agree (`SubRoundAims`), the successors
  record the outcome of the first sub-round (`SubRoundRecorded`), and the place of the wait
  (`SubRoundWaits`, with `u` the part of the wait at the second sub-round).
* **The meaning of the aims** (`RoundModel.aimProb_two_steps`): the sum over the outcomes of the
  first sub-round is the probability of the two sub-rounds while the human aims at the successor.
* **The kernel** (`RoundModel.SubRounds.sum_eq`): under the relation and the first two conditions
  the two sub-rounds have the kernel `q^ζ` of the whole round, for every `ζ`.

The counts of the two models are in `Trial/Power/CountKindSplitCount.lean`; numbers that show each
condition needed are in the note, Section 5.4a (by hand).

**Status**: every claim is proved in Lean, with the standard axioms only; the definitions are for
review.
-/

namespace SafeAgents

open Set

namespace RoundModel

/- `n`: the number of humans; `St`, `Ar`, `Ah`, `Γ`: the states, the robot's actions, the humans'
actions and the goal labels of the model with the whole rounds; with a prime: those of the model
with the sub-rounds. -/
variable {n : ℕ} {St Ar Ah Γ St' Ar' Ah' Γ' : Type}

/-! ### The relation and its conditions -/

/-- **`M'` plays the rounds of `M` from the states of `S` in two sub-rounds**, and every other round
as `M` does. The first sub-round leads from the state to an outcome that is no state of `M` (what
the first movers did); the second leads from there to a successor of the whole round. A sub-round is
a round of `M'`, with a wait of its own (`SubRoundWaits`). This is about the graphs only; the
probabilities are the subject of `SubRoundAims`. More than two sub-rounds: the relation once more.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: the humans, states, actions and goal labels
  of the two models (implicit)
* `M`: the model with the whole rounds
* `M'`: the model with the sub-rounds
* `e`: the state of `M'` that stands for a state of `M`
* `S`: the states of `M` whose round is split

The result is a proposition, the conjunction of the fields. -/
structure SubRounds (M : RoundModel n St Ar Ah Γ ℝ) (M' : RoundModel n St' Ar' Ah' Γ' ℝ)
    (e : St → St') (S : Set St) : Prop where
  /-- two states of `M` are two states of `M'` -/
  inj : Function.Injective e
  /-- a round that is not split has the same successors in both models -/
  kept : ∀ s, s ∉ S → ∀ y, M'.IsChild (e s) y ↔ ∃ x, M.IsChild s x ∧ e x = y
  /-- the outcome of a first sub-round is no state of `M`, and the second sub-round starts there -/
  middle : ∀ s ∈ S, ∀ y, M'.IsChild (e s) y → y ∉ range e ∧ M'.terminal y = false
  /-- the two sub-rounds together lead exactly to the successors of the whole round -/
  outcome : ∀ s ∈ S, ∀ x', (∃ y, M'.IsChild (e s) y ∧ M'.IsChild y x') ↔
    ∃ x, M.IsChild s x ∧ e x = x'

/-- **The aims of the human `h` agree** in a model and in its version with sub-rounds, under the
robot's policies `πr` and `πr'`: where the round is not split the aim probabilities are the same,
and where it is split the aim probability at a successor `x` of the whole round is the probability
of reaching `x` in the two sub-rounds, summed over the outcomes `y` of the first,
`q(s, x) = Σ_y q'(s, y) q'(y, x)` (by Assumption T these are the probabilities while `h` aims at
`x`, `aimProb_two_steps`). It fails, for example, where a second mover sees the first move in `M'`
and reacts, and the whole round of `M` has no such reaction.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: as in `SubRounds` (implicit)
* `M`, `πr`: the model with the whole rounds and its robot's policy
* `M'`, `πr'`: the model with the sub-rounds and its robot's policy
* `h`: the human
* `e`, `S`: as in `SubRounds`

The result is a proposition, the conjunction of the fields. -/
structure SubRoundAims (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (M' : RoundModel n St' Ar' Ah' Γ' ℝ) (πr' : St' → FinDist ℝ Ar') (h : Fin n) (e : St → St')
    (S : Set St) : Prop where
  /-- a round that is not split has the same aim probabilities -/
  kept : ∀ s, s ∉ S → ∀ x, M.IsChild s x →
    M'.aimProb πr' h (e s) (e x) = M.aimProb πr h s x
  /-- the two sub-rounds together have the aim probabilities of the whole round -/
  split : ∀ s ∈ S, ∀ x, M.IsChild s x →
    ∑ y ∈ M'.children (e s), M'.aimProb πr' h (e s) y * M'.aimProb πr' h y (e x) =
      M.aimProb πr h s x

/-- **The successors record the outcome of the first sub-round**: a state that the second
sub-round reaches is reached after one outcome of the first only. It fails where two outcomes of
the first sub-round lead to one state, so that what the first movers did is forgotten.

* `n`, `St`, `St'`, `Ar'`, `Ah'`, `Γ'`: as in `SubRounds` (implicit)
* `M'`: the model with the sub-rounds
* `e`, `S`: as in `SubRounds`

The result is that proposition. -/
def SubRoundRecorded (M' : RoundModel n St' Ar' Ah' Γ' ℝ) (e : St → St') (S : Set St) : Prop :=
  ∀ s ∈ S, ∀ y y' x', M'.IsChild (e s) y → M'.IsChild (e s) y' → M'.IsChild y x' →
    M'.IsChild y' x' → y = y'

/-- **The waits of the sub-rounds**: of the wait `d s` of the whole round the part `u s` lies at the
second sub-round and the rest at the first; a round that is not split keeps its wait. With `u = 0`
the wait is at the first sub-round (the second movers act at the end of the wait, at the same time
as the first), with `u = d` at the last (both act first, then the time passes).

* `n`, `St`, `St'`, `Ar'`, `Ah'`, `Γ'`: as in `SubRounds` (implicit)
* `M'`: the model with the sub-rounds
* `d`, `d'`: the durations of the rounds of the two models
* `e`, `S`: as in `SubRounds`
* `u`: the part of the wait at the second sub-round, by the state of the whole round

The result is a proposition, the conjunction of the fields. -/
structure SubRoundWaits (M' : RoundModel n St' Ar' Ah' Γ' ℝ) (d : St → ℝ) (d' : St' → ℝ)
    (e : St → St') (S : Set St) (u : St → ℝ) : Prop where
  /-- a round that is not split keeps its wait -/
  kept : ∀ s, s ∉ S → d' (e s) = d s
  /-- the first sub-round has the rest of the wait -/
  first : ∀ s ∈ S, d' (e s) = d s - u s
  /-- every second sub-round has the wait `u s` -/
  second : ∀ s ∈ S, ∀ y, M'.IsChild (e s) y → d' y = u s

/-! ### The kernel of the two sub-rounds -/

/-- the aim probability at a state that is no successor is 0, at a state that is not terminal.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human (implicit)
* `s`, `c`: the two states (implicit)
* `hs`: `s` is not terminal
* `hc`: `c` is no successor of `s`

The result is `M.aimProb πr h s c = 0`. -/
theorem aimProb_eq_zero_of_not_isChild {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) {h : Fin n} {s c : St}
    (hs : M.terminal s = false) (hc : ¬ M.IsChild s c) : M.aimProb πr h s c = 0 := by
  unfold aimProb
  split_ifs with hg
  · by_contra hne
    exact hc (isChild_of_stepLaw hπ (hM.cond_joint h _ hg.choose_spec.1) hs
      (FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 hne)))
  · rfl

/-- **The meaning of the sum in `SubRoundAims`**: in a model of 𝒟₁ the sum over the successors `y`
of `s` of `q(s, y) q(y, x)` is the probability that the state after two rounds from `s` is `x` while
`h` aims at `x`, if no successor of `s` is terminal.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `M`: the model (implicit)
* `hM`: `M.SingletonDag`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `h`: the human (implicit)
* `s`, `x`: the state and the state after two rounds (implicit)
* `hs`: `s` is not terminal
* `hy`: no successor of `s` is terminal
* `g`: a goal label (implicit)
* `hg`, `hgx`: `g` is a goal of `h` and the singleton `{x}`

The result is the equality of the sum with the weight of `x` in the law after two rounds. -/
theorem aimProb_two_steps {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.SingletonDag)
    {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) {h : Fin n} {s x : St}
    (hs : M.terminal s = false) (hy : ∀ y, M.IsChild s y → M.terminal y = false) {g : Γ}
    (hg : g ∈ M.goals h) (hgx : M.IsSingletonOf g x) :
    ∑ y ∈ M.children s, M.aimProb πr h s y * M.aimProb πr h y x =
      ((M.stepLaw πr (M.cond h g) s).bind (M.stepLaw πr (M.cond h g))).toFinsupp x := by
  rw [FinDist.toFinsupp_bind, Meas.bind_apply, Meas.expect, Finsupp.sum]
  symm
  refine (Finset.sum_subset (fun y hc => mem_children.2 (isChild_of_stepLaw hπ
    (hM.1.cond_joint h g hg) hs (FinDist.charges_of_mem_support hc)))
    fun y _ hc => ?_).trans (Finset.sum_congr rfl fun y hc => ?_)
  · rw [Finsupp.notMem_support_iff.1 hc, zero_smul]
  · have hyc := mem_children.1 hc
    rw [smul_eq_mul, ← aimProb_eq hM.2.1 hg hgx]
    by_cases hx : M.IsChild y x
    · rw [hM.2.2 πr hπ h g hg x hgx s y hyc (Relation.ReflTransGen.single hx)]
    · rw [aimProb_eq_zero_of_not_isChild hM.1 hπ (hy y hyc) hx, mul_zero, mul_zero]

/-- **The two sub-rounds have the kernel of the whole round, for every power `ζ`**: if the aims
agree and the successors record the outcome of the first sub-round, then for every function `W` on
the states `Σ_y q₁(y)^ζ Σ_x' q₂(y, x')^ζ W(x') = Σ_x q(x)^ζ W(x)`. Each successor is reached along
one outcome `y`, so its probability is a product, and the power of a product is the product of the
powers.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: as in `SubRounds` (implicit)
* `M`, `M'`, `e`, `S`: the two models, the map of the states and the split states (implicit)
* `hR`: `M.SubRounds M' e S`
* `hM'`: `M'.WF`
* `πr`, `πr'`, `h`: the robots' policies and the human (implicit)
* `hπ'`: `πr'` is a policy on the robot's menus
* `hA`: the aims agree
* `hrec`: the successors record the outcome of the first sub-round
* `ζ`: the exponent
* `s`: the state (implicit)
* `hs`: its round is split
* `W`: the function

The result is that equality. -/
theorem SubRounds.sum_eq {M : RoundModel n St Ar Ah Γ ℝ} {M' : RoundModel n St' Ar' Ah' Γ' ℝ}
    {e : St → St'} {S : Set St} (hR : M.SubRounds M' e S) (hM' : M'.WF) {πr : St → FinDist ℝ Ar}
    {πr' : St' → FinDist ℝ Ar'} (hπ' : IsPolicy M'.robotMenu πr') {h : Fin n}
    (hA : M.SubRoundAims πr M' πr' h e S) (hrec : M'.SubRoundRecorded e S) (ζ : ℝ) {s : St}
    (hs : s ∈ S) (W : St' → ℝ) :
    ∑ y ∈ M'.children (e s), M'.aimProb πr' h (e s) y ^ ζ *
        ∑ x' ∈ M'.children y, M'.aimProb πr' h y x' ^ ζ * W x' =
      ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ * W (e x) := by
  classical
  let Q : St' → ℝ := fun x' =>
    ∑ y ∈ M'.children (e s), M'.aimProb πr' h (e s) y * M'.aimProb πr' h y x'
  have hQ : ∀ y ∈ M'.children (e s), ∀ x' ∈ M'.children y,
      Q x' = M'.aimProb πr' h (e s) y * M'.aimProb πr' h y x' := by
    intro y hy x' hx'
    refine Finset.sum_eq_single_of_mem y hy fun y' hy' hne => ?_
    have hn : ¬ M'.IsChild y' x' := fun hc => hne (hrec s hs y' y x' (mem_children.1 hy')
      (mem_children.1 hy) hc (mem_children.1 hx'))
    rw [aimProb_eq_zero_of_not_isChild hM' hπ' (hR.middle s hs y' (mem_children.1 hy')).2 hn,
      mul_zero]
  have hset : (M'.children (e s)).biUnion M'.children = (M.children s).image e := by
    ext x'
    simp only [Finset.mem_biUnion, Finset.mem_image, mem_children]
    exact hR.outcome s hs x'
  have hdisj : (↑(M'.children (e s)) : Set St').PairwiseDisjoint M'.children := by
    intro y hy y' hy' hne
    refine Finset.disjoint_left.2 fun x' hx hx' => hne ?_
    exact hrec s hs y y' x' (mem_children.1 hy) (mem_children.1 hy') (mem_children.1 hx)
      (mem_children.1 hx')
  calc _ = ∑ y ∈ M'.children (e s), ∑ x' ∈ M'.children y, Q x' ^ ζ * W x' := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' hx' => ?_
        rw [hQ y hy x' hx', Real.mul_rpow (aimProb_nonneg hM' hπ' (mem_children.1 hy))
          (aimProb_nonneg hM' hπ' (mem_children.1 hx')), mul_assoc]
    _ = ∑ x' ∈ (M.children s).image e, Q x' ^ ζ * W x' := by
        rw [← hset, Finset.sum_biUnion hdisj]
    _ = ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ * W (e x) := by
        rw [Finset.sum_image fun x _ x' _ hx => hR.inj hx]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← hA.split s hs x (mem_children.1 hx)]

/-- a round that is not split has the same kernel in both models, for every power `ζ`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `St'`, `Ar'`, `Ah'`, `Γ'`: as in `SubRounds` (implicit)
* `M`, `M'`, `e`, `S`: the two models, the map of the states and the split states (implicit)
* `hR`: `M.SubRounds M' e S`
* `πr`, `πr'`, `h`: the robots' policies and the human (implicit)
* `hA`: the aims agree
* `ζ`: the exponent
* `s`: the state (implicit)
* `hs`: its round is not split
* `W`: a function on the states of `M'`

The result is `Σ_y q'(y)^ζ W(y) = Σ_x q(x)^ζ W(e x)` over the successors of `e s` and of `s`. -/
theorem SubRounds.sum_eq_kept {M : RoundModel n St Ar Ah Γ ℝ}
    {M' : RoundModel n St' Ar' Ah' Γ' ℝ} {e : St → St'} {S : Set St} (hR : M.SubRounds M' e S)
    {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'} {h : Fin n}
    (hA : M.SubRoundAims πr M' πr' h e S) (ζ : ℝ) {s : St} (hs : s ∉ S) (W : St' → ℝ) :
    ∑ y ∈ M'.children (e s), M'.aimProb πr' h (e s) y ^ ζ * W y =
      ∑ x ∈ M.children s, M.aimProb πr h s x ^ ζ * W (e x) := by
  classical
  have hset : M'.children (e s) = (M.children s).image e := by
    ext y
    simp only [Finset.mem_image, mem_children]
    exact hR.kept s hs y
  rw [hset, Finset.sum_image fun x _ x' _ hx => hR.inj hx]
  exact Finset.sum_congr rfl fun x hx => by rw [hA.kept s hs x (mem_children.1 hx)]

end RoundModel

end SafeAgents
