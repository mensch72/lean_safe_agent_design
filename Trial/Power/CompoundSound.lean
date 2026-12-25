import Trial.Power.CompoundRec

/-!
# Trial: sound data of a hierarchy, and counts that are at least 1

For the definitions of `Trial/Power/Compound.lean`. The structures there hold data; the laws that
the public note "A candidate power metric for a hierarchy of models" states about them are
collected here, for the theorems that need them.

* `WayModel.Sound`: the weights `Ψ`, `Ψ_h` are positive, the laws of the moves are probabilities,
  the laws of the aimed moves have mass at most 1.
* `Hierarchy.Lawful`: hand-overs, moves and the moves inside each model lower their ranks, so that
  the counts are well defined.
* `Hierarchy.Sound`: every model is sound, every `ω_h` is positive, entry and exit laws are
  probabilities.
* `Hierarchy.one_le_count`: with sound data and continuation counts at least 1 the count is at
  least 1 at every situation (the empty goal), so its logarithm, level I, is not negative.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {K D H A Ar : Type} [Field K] [LinearOrder K]

/-- **Sound data of one model**: positive weights and laws that are probabilities.

* `K`, `D`, `H`, `A`, `Ar`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`: the scalars, with their order
* `X`: the states (implicit)
* `M`: the model

The result is a proposition, the conjunction of the fields. -/
structure WayModel.Sound {X : Type} (M : WayModel K D H A Ar X) : Prop where
  /-- the weight `Ψ(x)` of every state is positive -/
  stateW_pos : ∀ x, 0 < M.stateW x
  /-- the weight `Ψ_h(a)` of every action is positive -/
  actW_pos : ∀ h a, 0 < M.actW h a
  /-- the law of the duration on the event that the move ends at the waypoint aimed at has
  weights that are not negative and at most the mass 1 -/
  aim_sub : ∀ h x y, Meas.IsSubProb (M.aimLaw h x y)
  /-- the law of the move under `π⁰_H` is a probability -/
  move_prob : ∀ x, M.terminal x = false → Meas.IsProb (M.moveLaw x)
  /-- the robot can do something at every state that is not terminal -/
  menu_nonempty : ∀ x, M.terminal x = false → (M.robotMenu x).Nonempty
  /-- the law of the move is a probability given each action of the menu -/
  moveOf_prob : ∀ x, M.terminal x = false → ∀ a ∈ M.robotMenu x, Meas.IsProb (M.moveLawOf x a)

namespace Hierarchy

variable {ι : Type} {St : ι → Type} (Hy : Hierarchy K D H A Ar ι St)

omit [LinearOrder K] in
/-- **The rank laws of the count**: hand-overs and moves lower the rank of the compound model, and
the moves of each model lower the rank of the model.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy

The result is a proposition, the conjunction of the fields. -/
structure Lawful : Prop where
  /-- hand-overs lower the rank of the compound model -/
  hand : Hy.HandLaw
  /-- moves lower the rank of the compound model -/
  way : Hy.WayLaw
  /-- the moves of each model lower its own rank -/
  model_rank : ∀ i, (Hy.model i).RankLaw

/-- **Sound data of a hierarchy**: sound models, positive numbers of humans, and entry and exit
laws that are probabilities.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`, `[LinearOrder K]`: the scalars, with their order
* `Hy`: the hierarchy

The result is a proposition, the conjunction of the fields. -/
structure Sound : Prop where
  /-- the data of every model are sound -/
  model : ∀ i, (Hy.model i).Sound
  /-- every player stands for a positive number of humans -/
  humans_pos : ∀ h, 0 < Hy.humans h
  /-- the entry laws are probabilities -/
  enter_prob : ∀ i x cμ, Hy.enter i x = some cμ → Meas.IsProb cμ.2
  /-- the exit laws are probabilities at the exits -/
  exit_prob : ∀ c e, (Hy.model c).terminal e = true → Meas.IsProb (Hy.exit c e)

variable [IsStrictOrderedRing K]

variable {Hy}

/-- the law of a hand-over is a probability when the data are sound.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `Hy`: the hierarchy (implicit)
* `hs`: its data are sound
* `s`: the situation (implicit)
* `μ`: the law of the hand-over (implicit)
* `hμ`: the hand-over at `s` has the law `μ`

The result is `Meas.IsProb μ`. -/
theorem Sound.hand_prob (hs : Hy.Sound) {s : Sit ι St} {μ : Meas K (Sit ι St)}
    (hμ : Hy.hand s = some μ) : Meas.IsProb μ := by
  cases s with
  | nil => exact absurd hμ (by simp [hand])
  | cons ix up =>
    rw [hand_cons] at hμ
    split_ifs at hμ with ht
    · cases up with
      | nil => exact absurd hμ (by simp [exitStep])
      | cons jy up =>
        have e : Meas.map (fun x' => (⟨Hy.parent ix.1, x'⟩ : Σ i, St i) :: up)
            (Hy.exit ix.1 ix.2) = μ := Option.some.inj hμ
        rw [← e]
        exact (hs.exit_prob ix.1 ix.2 ht).map _
    · unfold enterStep at hμ
      cases hc : Hy.enter ix.1 ix.2 with
      | none => rw [hc] at hμ; exact absurd hμ (by simp)
      | some cμ =>
        rw [hc] at hμ
        have e : Meas.map (fun z => (⟨cμ.1, z⟩ : Σ i, St i) :: ⟨ix.1, ix.2⟩ :: up) cμ.2 = μ :=
          Option.some.inj hμ
        rw [← e]
        exact (hs.enter_prob ix.1 ix.2 cμ hc).map _

/-- **The count is at least 1**: with sound data, a term that is not negative and continuation
counts at least 1, the count is at least 1 at every situation.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `Hy`: the hierarchy (implicit)
* `hl`: its rank laws
* `hs`: its data are sound
* `term`: the term of a waypoint
* `ht`: `term` is not negative on arguments that are not negative
* `p₀`: the yardstick
* `hp`: `p₀` is not negative
* `disc`: the discount of a duration
* `hd`: `disc` is not negative
* `Vbar`: the continuation counts
* `hV`: the values of `Vbar` are at least 1
* `h`: the human
* `s`: the situation

The result is `1 ≤ Hy.count term p₀ disc Vbar h s`. -/
theorem one_le_count (hl : Hy.Lawful) (hs : Hy.Sound) {term : K → K → K}
    (ht : ∀ w q, 0 ≤ w → 0 ≤ q → 0 ≤ term w q) {p₀ : K} (hp : 0 ≤ p₀) {disc : D → K}
    (hd : ∀ d, 0 ≤ disc d) {Vbar : H → Sit ι St → K} (hV : ∀ h s, 1 ≤ Vbar h s) (h : H)
    (s : Sit ι St) : 1 ≤ Hy.count term p₀ disc Vbar h s := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    cases hμ : Hy.hand s with
    | some μ =>
      have hpr := hs.hand_prob hμ
      rw [Hy.count_hand hl.hand hl.way term p₀ disc Vbar h hμ, ← hpr.2, Meas.mass_eq_expect]
      exact Meas.expect_mono hpr.1 fun s' hs' => ih _ (hn ▸ hl.hand s μ hμ s' hs') s' rfl
    | none =>
      cases he : Hy.atEdge s with
      | true =>
        rw [Hy.count_edge term p₀ disc Vbar h hμ he]
        exact hV h s
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have hte : (Hy.model ix.1).terminal ix.2 = false := he
          rw [Hy.count_move hl.hand hl.way term p₀ disc Vbar h hμ hte]
          refine le_add_of_nonneg_right (Finset.sum_nonneg fun y hy => mul_nonneg ?_ ?_)
          · refine ht _ _ (div_nonneg ?_ hp) (Meas.expect_nonneg
              ((hs.model ix.1).aim_sub h ix.2 y).1 fun d _ => hd d)
            refine mul_nonneg ?_ ((hs.model ix.1).stateW_pos y.2).le
            cases ha : y.1 with
            | none => exact zero_le_one
            | some a => exact ((hs.model ix.1).actW_pos h a).le
          · exact zero_le_one.trans
              (ih _ (hn ▸ hl.way ix.1 ix.2 up hμ hte h y hy) _ rfl)

end Hierarchy

end SafeAgents
