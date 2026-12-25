import SafeAgents.Power.EmbeddingEvent

/-!
# The embedding theorem, point (b): `PaperSetting` on the embedded model

Plan task 3.1 (Phase B), point (b): the paper's setting is the special case in which the believed
behaviour of the humans is a product at every state, and the humans other than `h` do not react to
the goal of `h`.  This file proves that such a model of the Round domain is carried to a record
with the property `PaperSetting` of the general layer.

* `RoundModel.toHumanModel_othersIgnoreAim`: `RoundModel.OthersIgnoreGoal h` gives
  `HumanModel.OthersIgnoreAim` for the human `h`, for every profile and at every event start.
* `RoundModel.toHumanModel_paperSetting`: product laws and `OthersIgnoreGoal` for every human give
  `PaperSetting`.
* `RoundModel.othersIgnoreGoal_of_product`: if under the goal `g` of `h` the human `h` follows
  `π_h(g)` and every other human the goal-free policy, all independently, then the humans other
  than `h` do not react to the goal of `h`.
* `RoundModel.toHumanModel_paperSetting_of_product`: **the EMPO paper's data give `PaperSetting`**.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace FinDist

/-- The law of the entries other than number `i` of a product of laws is the product of the other
laws, if the law of entry `i` is a probability.

* `α`, `K`, `V`: the entries, the scalars and the values (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and order of a probability
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `i`: the number of the entry
* `ds`: the laws of the entries
* `hl`: `i` is the number of an entry
* `hd`: the law of that entry is a probability
* `f`: the integrand, a function of the other entries

The result is that equation of means. -/
theorem embPS_sequence_eraseIdx {α K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [Module K V] : ∀ (i : ℕ) (ds : List (FinDist K α)) (hl : i < ds.length) (_ : (ds[i]).IsProb)
    (f : List α → V),
    ((sequence ds).expect fun as => f (as.eraseIdx i)) = (sequence (ds.eraseIdx i)).expect f
  | 0, d :: ds, _, hd, f => by
    simp only [sequence, FinDist.expect_bind, FinDist.expect_map, List.eraseIdx_cons_zero]
    rw [FinDist.domQB_expect_const, show d.mass = 1 from hd.2, one_smul]
  | i + 1, d :: ds, hl, hd, f => by
    simp only [sequence, FinDist.expect_bind, FinDist.expect_map, List.eraseIdx_cons_succ]
    refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
    exact embPS_sequence_eraseIdx i ds (by simpa using hl) (by simpa using hd)
      fun as => f (p.1 :: as)

end FinDist

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]

/-- **The humans other than `h` do not react to the goal of `h`: the property carries over to the
embedded model.**  `RoundModel.OthersIgnoreGoal h`, stated on the paper's data, gives
`HumanModel.OthersIgnoreAim` for the human `h` of the image: for every profile of the robot (not
only policies), every two goals of `h` and every state at which an event starts, the law of what
the other players do in the event is the same.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: the scalars, an
  ordered field
* `M`: the model of the Round domain
* `hM`: the laws of the model
* `h`: the human
* `ho`: the humans other than `h` do not react to the goal of `h`

The result is `OthersIgnoreAim` of the record of the image for the mover `human h`. -/
theorem toHumanModel_othersIgnoreAim (M : RoundModel n St Ar Ah Γ K) (hM : M.WF) (h : Fin n)
    (ho : M.OthersIgnoreGoal h) :
    M.toHumanModel.OthersIgnoreAim M.toRoundForm.toGame GoalSet.toGoalFamily
      (RoundMover.human h) := by
  intro π g g' hg hg' a ha a' ha' x hx ht
  obtain rfl : a = g := List.mem_singleton.1 ha
  obtain rfl : a' = g' := List.mem_singleton.1 ha'
  cases x with
  | mid s ar as =>
    rw [M.toRoundForm.embPS_eventStart hx] at ht
    exact absurd ht (by simp)
  | round s =>
    have hs : M.terminal s = false := by
      by_contra hs
      have hs' : M.terminal s = true := by simpa using hs
      simp [EventGameForm.isTerminal, RoundForm.toGame, hs', FinDist.zero] at ht
    exact M.toRoundForm.embPS_othersLaw_congr hM.form π hs (hM.cond_joint h a hg s hs)
      (hM.cond_joint h a' hg' s hs) h (ho a hg a' hg' s hs)

/-- **The paper's setting on the embedded model** (plan task 3.1, point (b)).  If the believed
behaviour of the humans is a product of individual policies at every state that is not terminal, up
to denotation, without a goal and under every goal of every human, and the humans other than `h` do
not react to the goal of `h`, then the record of the image has the property `PaperSetting`: the
believed behaviour is uncorrelated at the draws, and the players other than `h` do not react to the
aim of `h`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: the scalars, an
  ordered field
* `M`: the model of the Round domain
* `hM`: the laws of the model
* `hj`: the goal-free behaviour is a product of policies
* `hc`: so is the behaviour under each goal of each human
* `ho`: no human reacts to the goal of another

The result is `PaperSetting` of the record of the image. -/
theorem toHumanModel_paperSetting (M : RoundModel n St Ar Ah Γ K) (hM : M.WF)
    (hj : ∃ πh : Fin n → St → FinDist K Ah, (∀ h, IsPolicy (M.humanMenu h) (πh h)) ∧
      ∀ s, M.terminal s = false → (M.joint s).toFinsupp = (prodJoint πh s).toFinsupp)
    (hc : ∀ h, ∀ g ∈ M.goals h, ∃ πh : Fin n → St → FinDist K Ah,
      (∀ h, IsPolicy (M.humanMenu h) (πh h)) ∧
        ∀ s, M.terminal s = false → (M.cond h g s).toFinsupp = (prodJoint πh s).toFinsupp)
    (ho : ∀ h, M.OthersIgnoreGoal h) :
    M.toHumanModel.PaperSetting M.toRoundForm.toGame GoalSet.toGoalFamily := by
  refine ⟨⟨?_, fun x i hi g hg a ha => ?_⟩, fun x i hi => ?_⟩
  · obtain ⟨πh, hh, hν⟩ := hj
    exact M.toRoundForm.embPS_uncorrelatedAtDraws hM.form hh hν
  · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi
    obtain rfl : a = g := List.mem_singleton.1 ha
    obtain ⟨πh, hh, hν⟩ := hc h a hg
    exact M.toRoundForm.embPS_uncorrelatedAtDraws hM.form hh hν
  · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi
    exact M.toHumanModel_othersIgnoreAim hM h (ho h)

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] [IsStrictOrderedRing K]
  [DecidableEq K] in
/-- **The humans other than `h` do not react to the goal of `h` in the paper's data.**  If under
each goal `g` of `h` the joint law at every state that is not terminal is, up to denotation, the
product in which `h` follows `π_h(g)` and every other human the policy `π⁰` without a goal, then
`RoundModel.OthersIgnoreGoal h` holds.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars (implicit)
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `M`: the model of the Round domain
* `hM`: the laws of the model
* `πo`: the goal-free policies (implicit)
* `h`: the human
* `πg`: the policy of `h` under each goal (implicit)
* `hg`: under each goal of `h` it is a policy on the menus of `h`
* `hc`: the joint law under each goal of `h` is that product

The result is `M.OthersIgnoreGoal h`. -/
theorem othersIgnoreGoal_of_product (M : RoundModel n St Ar Ah Γ K) (hM : M.WF)
    {πo : Fin n → St → FinDist K Ah} (h : Fin n) {πg : Γ → St → FinDist K Ah}
    (hg : ∀ g ∈ M.goals h, IsPolicy (M.humanMenu h) (πg g))
    (hc : ∀ g ∈ M.goals h, ∀ s, M.terminal s = false →
      (M.cond h g s).toFinsupp = (prodJoint (Function.update πo h (πg g)) s).toFinsupp) :
    M.OthersIgnoreGoal h := by
  intro g hgg g' hgg' s hs
  have e : ∀ (p p' : St → FinDist K Ah) (i : ℕ), i ≠ h.val →
      ((List.finRange n).map fun k => Function.update πo h p k s)[i]?
        = ((List.finRange n).map fun k => Function.update πo h p' k s)[i]? := by
    intro p p' i hi
    rw [List.getElem?_map, List.getElem?_map]
    by_cases hin : i < n
    · have h1 : (List.finRange n)[i]? = some ⟨i, hin⟩ := by
        rw [List.getElem?_eq_getElem (by simpa using hin)]; simp
      have hne : (⟨i, hin⟩ : Fin n) ≠ h := fun e => hi (congrArg Fin.val e)
      simp [h1, Function.update_of_ne hne]
    · rw [List.getElem?_eq_none (by simpa using hin)]
      rfl
  have key : ∀ g ∈ M.goals h, (dropHuman h (M.cond h g s)).toFinsupp
      = (FinDist.sequence (((List.finRange n).map fun k =>
          Function.update πo h (πg g) k s).eraseIdx h.val)).toFinsupp := by
    intro g hgg
    rw [dropHuman, FinDist.toFinsupp, FinDist.expect_map, ← FinDist.expect_toFinsupp,
      hc g hgg s hs, FinDist.expect_toFinsupp]
    refine FinDist.embPS_sequence_eraseIdx h.val _ (by simp) ?_ fun as => Finsupp.single as (1 : K)
    simpa using (hg g hgg s).2 (hM.form.humanMenu_ok s hs h).1
  rw [key g hgg, key g' hgg']
  congr 2
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_eraseIdx, List.getElem?_eraseIdx]
  split_ifs with hj
  · exact e _ _ j (by omega)
  · exact e _ _ (j + 1) (by omega)

/-- **The EMPO paper's data give `PaperSetting` on the embedded model** (plan task 3.1, point (b)):
if every human has a policy `π⁰_h` without a goal and a policy `π_h(g)` under each own goal, the
goal-free joint law is the product of the `π⁰_h`, and under the goal `g` of `h` the joint law is
the product of `π_h(g)` and the `π⁰_k` of the other humans, then the record of the image has the
property `PaperSetting`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the robot's and the humans'
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of states and
  actions
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: the scalars, an
  ordered field
* `M`: the model of the Round domain
* `hM`: the laws of the model
* `πo`: the goal-free policies (implicit)
* `ho`: they are policies on the humans' menus
* `πg`: the policy of each human under each goal (implicit)
* `hg`: under each goal of a human it is a policy on that human's menus
* `hj`: the goal-free joint law is the product of the goal-free policies
* `hc`: the joint law under a goal of `h` is the product with the policy of `h` replaced

The result is `PaperSetting` of the record of the image. -/
theorem toHumanModel_paperSetting_of_product (M : RoundModel n St Ar Ah Γ K) (hM : M.WF)
    {πo : Fin n → St → FinDist K Ah} (ho : ∀ h, IsPolicy (M.humanMenu h) (πo h))
    {πg : Fin n → Γ → St → FinDist K Ah}
    (hg : ∀ h, ∀ g ∈ M.goals h, IsPolicy (M.humanMenu h) (πg h g))
    (hj : ∀ s, M.terminal s = false → (M.joint s).toFinsupp = (prodJoint πo s).toFinsupp)
    (hc : ∀ h, ∀ g ∈ M.goals h, ∀ s, M.terminal s = false →
      (M.cond h g s).toFinsupp = (prodJoint (Function.update πo h (πg h g)) s).toFinsupp) :
    M.toHumanModel.PaperSetting M.toRoundForm.toGame GoalSet.toGoalFamily := by
  refine M.toHumanModel_paperSetting hM ⟨πo, ho, hj⟩ (fun h g hgg =>
    ⟨Function.update πo h (πg h g), fun k => ?_, hc h g hgg⟩)
    fun h => M.othersIgnoreGoal_of_product hM h (hg h) (hc h)
  by_cases hk : k = h
  · subst hk
    rw [Function.update_self]
    exact hg k g hgg
  · rw [Function.update_of_ne hk]
    exact ho k

end RoundModel

end SafeAgents
