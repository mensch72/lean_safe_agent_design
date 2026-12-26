import Trial.Power.CompoundCut

/-!
# Trial: Counterexample: a refinement with proportional capabilities can change the count

The public note "A candidate power metric for a hierarchy of models" claims (H1), "no gain from
consistent detail": a consistent refinement whose capabilities are proportional to the volumes
"leaves the value unchanged". It does not, because a goal may end at an intermediate state of the
new model, and each such goal is counted.

**The example** (`h1Tree`). The coarse model has one move `x → T`, after which the edge is reached.
The new model refines the stretch at `x` by two moves `z → m → e`; the exit `e` leads to `T`. All
volumes and capabilities are 1, there is one itinerary per coarse waypoint, so the refinement is
consistent and proportional. The count at `x` is `1 + 1 = 2` before and `1 + 1 + 1 = 3` after: the
goal "be at `m`" is new. The tree, the laws, the weights and the ranks are in order.

* `not_axiomH1`: for every term with `term 1 1 = 1`, every positive yardstick, and every discount
  that is 1 at some duration, the count does not meet `AxiomH1`.
* `not_axiomH1_real`: the case of the note, for every `ζ`, `p₀ > 0` and `ω`.
* What is true: `AxiomH1Step`, for stretches of one fine move (`Trial/Power/CompoundRefine.lean`).
  In the note's variant (C) of the count, in which only coarse waypoints and goals that end at a
  coarse event count, intermediate goals are not counted.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {K D : Type} [Field K]

/-- a model with the states 0, 1, 2, in which the only action of the only human leads from `x` to
`x + 1`, for sure and in the duration `d₀`.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`: the weight of every state (the yardstick, so that every volume is 1)
* `d₀`: the duration of every move
* `T`: which states are terminal

The result is the model. -/
noncomputable def h1Model (p₀ : K) (d₀ : D) (T : Fin 3 → Bool) :
    WayModel K D Unit Unit Unit (Fin 3) where
  terminal := T
  stateW _ := p₀
  actW _ _ := 1
  ways _ x := if T x then ∅ else {(some (), x + 1)}
  aimLaw _ _ _ := Meas.pure d₀
  moveLaw x := Meas.pure (d₀, x + 1)
  robotMenu _ := {()}
  moveLawOf x _ := Meas.pure (d₀, x + 1)
  rank x := 2 - x.val

/-- which states are terminal: in the coarse model all but 0, in the fine model the state 2 only.

* the first argument: the model, `false` for the coarse one, `true` for the fine one
* the second argument: the state

The result is a Boolean. -/
def h1End : Bool → Fin 3 → Bool
  | false, x => x != 0
  | true, x => x == 2

/-- **The two hierarchies of the example**: the coarse model `false` with the states `x = 0` and
`T = 1`, and the fine model `true` with the states `z = 0`, `m = 1`, `e = 2`; the exit leads to `T`.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`, `d₀`: as in `h1Model`
* `en`: whether the stretch at `x` is refined by the fine model

The result is the hierarchy. -/
noncomputable def h1Tree (p₀ : K) (d₀ : D) (en : Bool) :
    Hierarchy K D Unit Unit Unit Bool (fun _ => Fin 3) where
  model i := h1Model p₀ d₀ (h1End i)
  humans _ := 1
  root := false
  parent _ := false
  depth i := if i then 1 else 0
  enter i x := if en = true ∧ i = false ∧ x = 0 then some ⟨true, Meas.pure 0⟩ else none
  exit _ _ := Meas.pure 1
  rank
    | [] => 0
    | ⟨false, x⟩ :: up => 8 * up.length + if x = 0 then 5 else 0
    | ⟨true, z⟩ :: up => 8 * (up.length - 1) + (4 - z.val)

/-- the models of the example meet the rank law.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`, `d₀`: as in `h1Model`
* `i`: the model

The result is `(h1Model p₀ d₀ (h1End i)).RankLaw`. -/
theorem h1Model_rankLaw (p₀ : K) (d₀ : D) (i : Bool) : (h1Model p₀ d₀ (h1End i)).RankLaw := by
  intro x hx h y hy
  have hT : h1End i x = false := hx
  have hy' : y ∈ (if h1End i x then ∅ else {(some (), x + 1)} : Finset (Option Unit × Fin 3)) := hy
  rw [hT] at hy'
  have e : y = (some (), x + 1) := by simpa using hy'
  subst e
  have key : ∀ (i : Bool) (x : Fin 3), h1End i x = false → 2 - (x + 1).val < 2 - x.val := by
    decide
  exact key i x hT

/-- the two hierarchies of the example meet the rank laws.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`, `d₀`, `en`: as in `h1Tree`

The result is `(h1Tree p₀ d₀ en).Lawful`. -/
theorem h1Tree_lawful (p₀ : K) (d₀ : D) (en : Bool) : (h1Tree p₀ d₀ en).Lawful := by
  classical
  refine ⟨fun s μ hμ s' hs' => ?_, fun i x up _ ht h y hy => ?_, h1Model_rankLaw p₀ d₀⟩
  · cases s with
    | nil => exact absurd hμ (by simp [Hierarchy.hand])
    | cons ix up =>
      obtain ⟨i, x⟩ := ix
      rw [Hierarchy.hand_cons] at hμ
      split_ifs at hμ with ht
      · cases up with
        | nil => exact absurd hμ (by simp [Hierarchy.exitStep])
        | cons jy up =>
          have e : Meas.map (fun x' => (⟨false, x'⟩ : Σ _ : Bool, Fin 3) :: up)
              (Meas.pure 1) = μ := Option.some.inj hμ
          rw [← e] at hs'
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
          have hx1 : x' = 1 := by simpa using Finsupp.support_single_subset hx'
          subst hx1
          cases i with
          | false => simp only [h1Tree, List.length_cons]; split_ifs <;> omega
          | true =>
            have hx2 : x = 2 := by simpa [h1Tree, h1Model, h1End] using ht
            subst hx2
            simp [h1Tree]
      · by_cases hc : en = true ∧ i = false ∧ x = 0
        · obtain ⟨h1, rfl, rfl⟩ := hc
          have e : Meas.map (fun z => (⟨true, z⟩ : Σ _ : Bool, Fin 3) :: ⟨false, 0⟩ :: up)
              (Meas.pure 0) = μ := by
            have := hμ
            simp only [Hierarchy.enterStep, h1Tree, h1, true_and, ite_true] at this
            exact Option.some.inj this
          rw [← e] at hs'
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
          have hz0 : z = 0 := by simpa using Finsupp.support_single_subset hz
          subst hz0
          simp [h1Tree]
        · exact absurd hμ (by simp [Hierarchy.enterStep, h1Tree, hc])
  · have hT : h1End i x = false := ht
    have hy' : y ∈ (if h1End i x then ∅ else {(some (), x + 1)} :
        Finset (Option Unit × Fin 3)) := hy
    rw [hT] at hy'
    have e : y = (some (), x + 1) := by simpa using hy'
    subst e
    cases i with
    | false =>
      have hx : x = 0 := by simpa [h1End] using hT
      subst hx
      simp [h1Tree]
    | true =>
      have hx : x ≠ 2 := by simpa [h1End] using hT
      have key : ∀ x : Fin 3, x ≠ 2 → 4 - (x + 1).val < 4 - x.val := by decide
      have := key x hx
      change 8 * (up.length - 1) + (4 - (x + 1).val) < 8 * (up.length - 1) + (4 - x.val)
      omega

/-- the two hierarchies of the example are trees.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`, `d₀`, `en`: as in `h1Tree`

The result is `(h1Tree p₀ d₀ en).IsTree`. -/
theorem h1Tree_isTree (p₀ : K) (d₀ : D) (en : Bool) : (h1Tree p₀ d₀ en).IsTree := by
  refine ⟨rfl, fun c hc => ?_, fun i x cμ hcμ => ?_⟩
  · cases c with
    | false => exact absurd rfl hc
    | true => exact Nat.zero_lt_one
  · by_cases hc : en = true ∧ i = false ∧ x = 0
    · have e : some (⟨true, Meas.pure 0⟩ : Σ _ : Bool, Meas K (Fin 3)) = some cμ := by
        rw [← hcμ]; simp [h1Tree, hc]
      obtain rfl := Option.some.inj e
      exact ⟨hc.2.1.symm, (by decide : (true : Bool) ≠ false)⟩
    · exact absurd hcμ (by simp [h1Tree, hc])

/-- the second hierarchy of the example is the first with the fine model added.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`, `d₀`: as in `h1Tree`

The result is `AddsModel (h1Tree p₀ d₀ false) (h1Tree p₀ d₀ true) true`. -/
theorem h1Tree_adds (p₀ : K) (d₀ : D) :
    AddsModel (h1Tree p₀ d₀ false) (h1Tree p₀ d₀ true) true := by
  refine ⟨⟨(h1Tree p₀ d₀ true).enter, (h1Tree p₀ d₀ true).rank, rfl⟩, fun j => by simp [h1Tree],
    fun z => by simp [h1Tree], fun j x μ => by simp [h1Tree], fun j x cμ hc => ?_,
    fun j x cμ hc => Or.inr ?_⟩
  · exact absurd hc (by simp [h1Tree])
  · by_cases hj : j = false ∧ x = 0
    · have e : some (⟨true, Meas.pure 0⟩ : Σ _ : Bool, Meas K (Fin 3)) = some cμ := by
        rw [← hc]; simp [h1Tree, hj]
      obtain rfl := Option.some.inj e
      exact ⟨rfl, hj.1⟩
    · exact absurd hc (by simp [h1Tree, hj])

section Order

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- the data of the example are sound.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `p₀`, `d₀`, `en`: as in `h1Tree` (`p₀` implicit)
* `hp`: the yardstick is positive

The result is `(h1Tree p₀ d₀ en).Sound`. -/
theorem h1Tree_sound {p₀ : K} (hp : 0 < p₀) (d₀ : D) (en : Bool) : (h1Tree p₀ d₀ en).Sound := by
  refine ⟨fun i => ⟨fun _ => hp, fun _ _ => zero_lt_one, fun _ _ _ => ?_, fun _ _ => ?_,
    fun _ _ => ⟨(), Finset.mem_singleton_self _⟩, fun _ _ _ _ => ?_⟩, fun _ => zero_lt_one,
    fun i x cμ hcμ => ?_, fun _ _ _ => Meas.isProb_pure _⟩
  · exact ⟨(Meas.isProb_pure d₀).1, (Meas.isProb_pure (K := K) d₀).2.le⟩
  · exact Meas.isProb_pure _
  · exact Meas.isProb_pure _
  · by_cases hc : en = true ∧ i = false ∧ x = 0
    · have e : some (⟨true, Meas.pure 0⟩ : Σ _ : Bool, Meas K (Fin 3)) = some cμ := by
        rw [← hcμ]; simp [h1Tree, hc]
      obtain rfl := Option.some.inj e
      exact Meas.isProb_pure _
    · exact absurd hcμ (by simp [h1Tree, hc])

end Order

section Values

variable (p₀ : K) (d₀ : D) (disc : D → K) (term : K → K → K)

omit [Field K] in
/-- the capability of every waypoint of the example is the discount of the duration `d₀`.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`, `d₀`: as in `h1Tree`
* `disc`: the discount
* `T`: the terminal states of the model
* `x`: the state
* `y`: the waypoint

The result is `(h1Model p₀ d₀ T).aimQ disc () x y = disc d₀`. -/
theorem h1Model_aimQ [Field K] (p₀ : K) (d₀ : D) (disc : D → K) (T : Fin 3 → Bool) (x : Fin 3)
    (y : Option Unit × Fin 3) : (h1Model p₀ d₀ T).aimQ disc () x y = disc d₀ :=
  Meas.expect_pure d₀ disc

/-- the volume of every waypoint of the example is 1.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`, `d₀`: as in `h1Tree`
* `hp`: the yardstick is not 0
* `T`: the terminal states of the model
* `y`: the waypoint

The result is `(h1Model p₀ d₀ T).wayW () y / p₀ = 1`. -/
theorem h1Model_wayW (hp : p₀ ≠ 0) (T : Fin 3 → Bool) (y : Option Unit × Fin 3) :
    (h1Model p₀ d₀ T).wayW () y / p₀ = 1 := by
  obtain ⟨_ | a, x⟩ := y
  · change 1 * p₀ / p₀ = 1
    rw [one_mul, div_self hp]
  · change 1 * p₀ / p₀ = 1
    rw [one_mul, div_self hp]

/-- the equation of the count of the example at a settled chain with a next state: one more than
the count at the next state.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`, `d₀`: as in `h1Tree`
* `hp`: the yardstick is not 0
* `disc`: the discount
* `hd`: `disc` is 1 at the duration `d₀`
* `term`: the term
* `ht`: `term` is 1 at 1 and 1
* `en`: whether the stretch is refined
* `Vbar`: the continuation counts
* `i`: the finest model
* `x`: its state
* `hx`: `x` is not terminal
* `up`: the chain above
* `hh`: the chain is settled

The result is that equation. -/
theorem h1Tree_count_move (hp : p₀ ≠ 0) (hd : disc d₀ = 1) (ht : term 1 1 = 1) (en : Bool)
    (Vbar : Unit → Sit Bool (fun _ => Fin 3) → K) (i : Bool) (x : Fin 3)
    (hx : h1End i x = false) (up : Sit Bool (fun _ => Fin 3))
    (hh : (h1Tree p₀ d₀ en).hand (⟨i, x⟩ :: up) = none) :
    (h1Tree p₀ d₀ en).count term p₀ disc Vbar () (⟨i, x⟩ :: up) =
      1 + (h1Tree p₀ d₀ en).count term p₀ disc Vbar () (⟨i, x + 1⟩ :: up) := by
  have hl := h1Tree_lawful p₀ d₀ en
  rw [Hierarchy.count_move _ hl.hand hl.way term p₀ disc Vbar () hh hx]
  have hw : ((h1Tree p₀ d₀ en).model i).ways () x = {(some (), x + 1)} := by
    change (if h1End i x then ∅ else {(some (), x + 1)} : Finset (Option Unit × Fin 3)) = _
    rw [hx]
    rfl
  change 1 + ∑ y ∈ ((h1Tree p₀ d₀ en).model i).ways () x, _ = _
  rw [hw, Finset.sum_singleton]
  have e : (h1Model p₀ d₀ (h1End i)).wayTerm term p₀ disc () x (some (), x + 1) = 1 := by
    rw [WayModel.wayTerm, h1Model_wayW p₀ d₀ hp, h1Model_aimQ, hd, ht]
  exact congrArg (1 + ·) ((congrArg (· * _) e).trans (one_mul _))

/-- **The count of the example without the fine model** is one more than the continuation count.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`, `d₀`, `disc`, `term`, `hp`, `hd`, `ht`, `Vbar`: as in `h1Tree_count_move`

The result is the value at the situation `x`. -/
theorem h1Tree_count_coarse (hp : p₀ ≠ 0) (hd : disc d₀ = 1) (ht : term 1 1 = 1)
    (Vbar : Unit → Sit Bool (fun _ => Fin 3) → K) :
    (h1Tree p₀ d₀ false).count term p₀ disc Vbar () [⟨false, 0⟩] =
      1 + Vbar () [⟨false, 1⟩] := by
  rw [h1Tree_count_move p₀ d₀ disc term hp hd ht false Vbar false 0 rfl []
    (by simp [Hierarchy.hand_cons, h1Tree, h1Model, h1End, Hierarchy.enterStep])]
  exact congrArg (1 + ·) (Hierarchy.count_edge _ term p₀ disc Vbar () rfl rfl)

/-- **The count of the example with the fine model** is two more than the continuation count.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`: the scalars form a field
* `p₀`, `d₀`, `disc`, `term`, `hp`, `hd`, `ht`, `Vbar`: as in `h1Tree_count_move`

The result is the value at the situation `x`. -/
theorem h1Tree_count_fine (hp : p₀ ≠ 0) (hd : disc d₀ = 1) (ht : term 1 1 = 1)
    (Vbar : Unit → Sit Bool (fun _ => Fin 3) → K) :
    (h1Tree p₀ d₀ true).count term p₀ disc Vbar () [⟨false, 0⟩] =
      1 + (1 + Vbar () [⟨false, 1⟩]) := by
  have hl := h1Tree_lawful p₀ d₀ true
  have he : (h1Tree p₀ d₀ true).enter false (0 : Fin 3) = some ⟨true, Meas.pure 0⟩ := by
    simp [h1Tree]
  have hc : ∀ z : Fin 3, (h1Tree p₀ d₀ true).enter true z = none := fun z => by simp [h1Tree]
  rw [Hierarchy.count_enter hl term p₀ disc Vbar () (i := false) (x := (0 : Fin 3)) rfl he [],
    Meas.expect_pure,
    h1Tree_count_move p₀ d₀ disc term hp hd ht true Vbar true 0 rfl _
      (Hierarchy.hand_leaf hc rfl _),
    h1Tree_count_move p₀ d₀ disc term hp hd ht true Vbar true (0 + 1) rfl _
      (Hierarchy.hand_leaf hc rfl _)]
  refine congrArg (fun v => 1 + (1 + v)) ?_
  refine (Hierarchy.count_exit hl term p₀ disc Vbar () (c := true) (e := (0 + 1 + 1 : Fin 3)) rfl
    ⟨false, (0 : Fin 3)⟩ []).trans ?_
  change Meas.expect (Meas.pure (1 : Fin 3)) _ = _
  rw [Meas.expect_pure]
  exact Hierarchy.count_edge _ term p₀ disc Vbar () rfl rfl

end Values

section Verdict

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- **(H1) as the note words it is false for the count of the candidate metric**, for every term
with the value 1 at 1 and 1, every positive yardstick and every discount that is 1 at some
duration: in the example the count is 2 without and 3 with the refinement.

* `K`, `D`: the scalars and the durations (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `term`: the term (implicit)
* `ht`: `term` is 1 at 1 and 1
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is positive
* `disc`: the discount (implicit)
* `d₀`: a duration (implicit)
* `hd`: the discount of `d₀` is 1

The result is the negation of `AxiomH1` for this count. -/
theorem not_axiomH1 {term : K → K → K} (ht : term 1 1 = 1) {p₀ : K} (hp : 0 < p₀)
    {disc : D → K} {d₀ : D} (hd : disc d₀ = 1) :
    ¬ AxiomH1 p₀ disc (compoundCount term p₀ disc : HierCount K D Unit Unit Unit) := by
  classical
  intro H
  have hvol : ∀ g, (h1Model p₀ d₀ (h1End true)).goalVol p₀ () g = 1 := fun g => by
    induction g with
    | nil => rfl
    | cons y g ih => rw [WayModel.goalVol, ih, h1Model_wayW p₀ d₀ hp.ne', one_mul]
  have hcap : ∀ g x, (h1Model p₀ d₀ (h1End true)).goalCap disc () x g = 1 := fun g => by
    induction g with
    | nil => exact fun _ => rfl
    | cons y g ih => exact fun x => by rw [WayModel.goalCap, ih, h1Model_aimQ, hd, one_mul]
  have hpass : ∀ t : K → K → K, t 1 1 = 1 → ∀ y ∈ (h1Model p₀ d₀ (h1End false)).ways () 0,
      Meas.expect (Meas.pure (0 : Fin 3) : Meas K (Fin 3))
        ((h1Model p₀ d₀ (h1End true)).passage t p₀ disc
          (exitShare (fun _ => Meas.pure (1 : Fin 3)) (fun _ => some ()) y) ()) = 1 := by
    intro t ht y hy
    have hy1 : y = (some (), 1) := by simpa [h1Model, h1End] using hy
    subst hy1
    rw [Meas.expect_pure]
    have hM := h1Model_rankLaw p₀ d₀ true
    have hstep : ∀ x : Fin 3, h1End true x = false →
        (h1Model p₀ d₀ (h1End true)).passage t p₀ disc
          (exitShare (fun _ => Meas.pure (1 : Fin 3)) (fun _ => some ()) (some (), 1)) () x =
        (h1Model p₀ d₀ (h1End true)).passage t p₀ disc
          (exitShare (fun _ => Meas.pure (1 : Fin 3)) (fun _ => some ()) (some (), 1)) ()
            (x + 1) := by
      intro x hx
      have hx' : (h1Model p₀ d₀ (h1End true)).terminal x = false := hx
      have hw : (h1Model p₀ d₀ (h1End true)).ways () x = {(some (), x + 1)} := by
        change (if h1End true x then ∅ else {(some (), x + 1)} :
          Finset (Option Unit × Fin 3)) = _
        rw [hx]
        rfl
      unfold WayModel.passage
      rw [linSolve_eq (WayModel.countKern_rankDecreasing hM t p₀ disc ()) _ x]
      have hk : (h1Model p₀ d₀ (h1End true)).countKern t p₀ disc () x = Meas.pure (x + 1) := by
        rw [WayModel.countKern, hx', hw]
        simp only [Bool.false_eq_true, ite_false, Finset.sum_singleton]
        rw [WayModel.wayTerm, h1Model_wayW p₀ d₀ hp.ne', h1Model_aimQ, hd, ht, one_smul]
      rw [hk, Meas.expect_pure]
      simp [WayModel.endVal, hx']
    rw [hstep 0 rfl, hstep (0 + 1) rfl, show (0 + 1 + 1 : Fin 3) = 2 from rfl]
    have ht2 : (h1Model p₀ d₀ (h1End true)).terminal 2 = true := rfl
    have hk : (h1Model p₀ d₀ (h1End true)).countKern t p₀ disc () 2 = 0 := by
      simp [WayModel.countKern, ht2]
    refine (linSolve_of_zero _ _ hk).trans ?_
    simp [WayModel.endVal, ht2, exitShare, Meas.pure]
  have hV : ∀ (_ : Unit) (_ : Sit Bool fun _ => Fin 3), (1 : K) ≤ (1 : K) := fun _ _ => le_rfl
  have h23 := H Bool (fun _ => Fin 3) (h1Tree p₀ d₀ false) (h1Tree p₀ d₀ true) true
    (h1Tree_adds p₀ d₀) (h1Tree_isTree p₀ d₀ false) (h1Tree_isTree p₀ d₀ true)
    (h1Tree_lawful p₀ d₀ false) (h1Tree_lawful p₀ d₀ true) (h1Tree_sound hp d₀ false)
    (h1Tree_sound hp d₀ true) (fun x μ _ hμ => ?_) (fun _ _ => 1) hV () [⟨false, 0⟩]
    (fun ix hix => by
      have e : ix = ⟨false, 0⟩ := by simpa using hix
      subst e
      exact Bool.false_ne_true)
  · have e2 := h1Tree_count_coarse p₀ d₀ disc term hp.ne' hd ht (fun _ _ => 1)
    have e3 := h1Tree_count_fine p₀ d₀ disc term hp.ne' hd ht (fun _ _ => 1)
    have : (1 : K) + 1 = 1 + (1 + 1) := e2.symm.trans (h23.trans e3)
    have h1 : (1 : K) = 1 + 1 := add_left_cancel this
    exact absurd h1 (by simp)
  · by_cases hx : x = 0
    · subst hx
      have e : some (⟨true, Meas.pure 0⟩ : Σ _ : Bool, Meas K (Fin 3)) = some ⟨true, μ⟩ := by
        rw [← hμ]; simp [h1Tree]
      have e' : μ = Meas.pure 0 := by simpa using e.symm
      subst e'
      refine ⟨fun _ _ => some (), ⟨fun z hz => ?_, fun _ e _ x' hx' => ?_, fun _ y hy => ?_,
        fun _ y hy => ?_⟩, fun _ y _ z _ g _ _ _ => ?_⟩
      · have : z = 0 := by simpa using Finsupp.support_single_subset hz
        subst this
        rfl
      · have : x' = 1 := by simpa using Finsupp.support_single_subset hx'
        subst this
        exact Finset.mem_singleton_self _
      · exact (h1Model_wayW p₀ d₀ hp.ne' (h1End false) y).trans
          (hpass (fun w _ => w) rfl y hy).symm
      · exact ((h1Model_aimQ p₀ d₀ disc (h1End false) 0 y).trans hd).trans
          (hpass (fun _ q => q) rfl y hy).symm
      · have e1 := hcap g z
        have e2 := hvol g
        have e3 := h1Model_wayW p₀ d₀ hp.ne' (h1End false) y
        have e4 := (h1Model_aimQ p₀ d₀ disc (h1End false) 0 y).trans hd
        change (h1Model p₀ d₀ (h1End true)).goalCap disc () z g *
          ((h1Model p₀ d₀ (h1End false)).wayW () y / p₀) =
          (h1Model p₀ d₀ (h1End true)).goalVol p₀ () g *
            (h1Model p₀ d₀ (h1End false)).aimQ disc () 0 y
        rw [e1, e2, e3, e4]
    · exact absurd hμ (by simp [h1Tree, hx])

/-- **The case of the note**: for every exponent `ζ`, every positive yardstick and every discount
rate `ω`, with real durations.

* `ζ`: the exponent
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is positive
* `ω`: the discount rate

The result is the negation of `AxiomH1` for `compoundCount (termReal ζ) p₀ (exp(−ω·))`. -/
theorem not_axiomH1_real (ζ : ℝ) {p₀ : ℝ} (hp : 0 < p₀) (ω : ℝ) :
    ¬ AxiomH1 p₀ (fun d : ℝ => Real.exp (-(ω * d)))
      (compoundCount (termReal ζ) p₀ (fun d : ℝ => Real.exp (-(ω * d))) :
        HierCount ℝ ℝ Unit Unit Unit) :=
  not_axiomH1 (by simp [termReal]) hp (d₀ := 0) (by simp)

end Verdict

end SafeAgents
