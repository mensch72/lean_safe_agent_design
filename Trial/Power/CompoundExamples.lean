import SafeAgents.Power.CompoundMerge
import SafeAgents.Power.CompoundMetric
import Trial.Power.CompoundCut

/-!
# A coarse move and the model that refines it: three examples

* **When the two readings of a waypoint agree** (`Hierarchy.mergedCount_eq_count`): if no two
  landings of a move with one action can lead to the same settled situation, the count with the
  waypoints `(a, x′, s′)` is that with the waypoints `(a, s′)`.
* **The examples** (`TwoTab`): one person with one action, a coarse move of two units of time, and a
  fine model of it with moves of one unit; all volumes are 1. `count_coarse`, `count_fine` and
  `lowCount_eqs` give the counts and the powerlessness, `consistent` says when the refinement is
  consistent with capabilities in proportion to the volumes.
* **`both`**: two exits, reached with 9/10 and 1/10, lead to one coarse state. With `ζ = 2` the two
  readings give 91/50 and 3/2 (`both_counts`).
* **The level L under a consistent refinement.** The coarse and the fine model have the same total
  duration and the same default landing in both examples:
  * **`chain`**: the fine model shows an event in the middle of the move. L rises, for all
    parameters (`chain_level`).
  * **`fork`**: two coarse landings, one of them worth much; the fine model shows that the choice is
    made in the first half of the move. L falls, for all parameters, if that landing is worth
    enough (`fork_level`).

  So (H3) has no counterpart for L, neither as it stands nor reversed: a coarse model says for the
  whole move what can be reached at its start, a fine one shows that this ends earlier.
-/

namespace SafeAgents

/-! ### When the two readings of a waypoint agree -/

/-- **The two readings of the waypoints agree** if no two landings of a move with one action can
lead to the same settled situation.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `Hy`, `hl`, `hs`: the hierarchy, lawful and with sound data (`Hy` implicit)
* `term`, `hsp`: the term, which splits (`term` implicit)
* `p₀`, `hp`, `disc`, `hd`: the unit of volume and the discount, not negative (`p₀`, `disc`
  implicit)
* `Vbar`, `h`: the values at the edge and the human
* `hsep`: two landings with one action lead to different settled situations

The result is an equality of functions. -/
theorem Hierarchy.mergedCount_eq_count {K D H A Ar ι : Type} {St : ι → Type} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {Hy : Hierarchy K D H A Ar ι St} (hl : Hy.Lawful)
    (hs : Hy.Sound) {term : K → K → K} (hsp : TermSplits term) {p₀ : K} (hp : 0 ≤ p₀)
    {disc : D → K} (hd : ∀ d, 0 ≤ disc d) (Vbar : H → Sit ι St → K) (h : H)
    (hsep : ∀ (ix : Σ i, St i) (up : Sit ι St), Hy.hand (ix :: up) = none →
      (Hy.model ix.1).terminal ix.2 = false → ∀ y ∈ (Hy.model ix.1).ways h ix.2,
      ∀ y' ∈ (Hy.model ix.1).ways h ix.2, y'.1 = y.1 → y' ≠ y → ∀ s',
      s' ∈ (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support →
      s' ∉ (Hy.settle ((⟨ix.1, y'.2⟩ : Σ i, St i) :: up)).support) :
    Hy.mergedCount term p₀ disc Vbar h = Hy.count term p₀ disc Vbar h := by
  classical
  refine (linSolve_unique (mergedKern_rankDecreasing hl term p₀ disc h) _ _ fun s => ?_).symm
  cases hμ : Hy.hand s with
  | some μ =>
    rw [Hy.count_hand hl.hand hl.way term p₀ disc Vbar h hμ,
      show Hy.countConst (Vbar h) s = 0 by simp [countConst, hμ], zero_add, Option.getD_some]
  | none =>
    rw [Option.getD_none]
    cases s with
    | nil =>
      rw [Hy.count_edge term p₀ disc Vbar h hμ rfl]
      simp [countConst, hμ, atEdge, mergedMove]
    | cons ix up =>
      cases ht : (Hy.model ix.1).terminal ix.2 with
      | true =>
        rw [Hy.count_edge term p₀ disc Vbar h hμ ht]
        simp [countConst, hμ, atEdge, mergedMove, ht]
      | false =>
        have hS := hsep ix up hμ ht
        rw [count_split hl hs hsp hp hd Vbar h hμ ht,
          show Hy.countConst (Vbar h) (ix :: up) = 1 by simp [countConst, hμ, atEdge, ht]]
        refine congrArg (1 + ·) ?_
        simp only [mergedMove, ht, Bool.false_eq_true, ite_false, compound_expect_sum,
          Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
        unfold mergedWays
        rw [Finset.sum_biUnion fun y hy y' hy' hne => Finset.disjoint_left.2 fun z hz hz' => ?_]
        · refine Finset.sum_congr rfl fun y hy => ?_
          rw [Finset.sum_image fun a _ b _ hab => (Prod.mk.inj hab).2]
          refine Finset.sum_congr rfl fun s' hs' => ?_
          have key : ∀ f : Option A × St ix.1 → K, Hy.mergedSum h ix up f (y.1, s') =
              Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) s' * f y := fun f => by
            unfold mergedSum
            rw [Finset.sum_eq_single_of_mem y hy fun y' hy' hne => ?_]
            · simp [exitShare]
            · unfold exitShare
              split_ifs with he
              · rw [Finsupp.notMem_support_iff.1 (hS y hy y' hy' he hne s' hs'), zero_mul]
              · exact zero_mul _
          rw [key, key, mul_comm (Hy.settle _ s'), mul_comm (Hy.settle _ s')]
        · obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨s₂, hs₂, he⟩ := Finset.mem_image.1 hz'
          obtain ⟨h1, h2⟩ := Prod.mk.inj he
          subst h2
          exact hS y hy y' hy' h1 (Ne.symm hne) _ hs₁ hs₂

/-- The waypoints `(a, s′)` of a move, spelled out.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `h`, `ix`, `up`, `z`: the human, the finest state with the chain above it, and a waypoint
  (implicit)

The result is an equivalence. -/
theorem Hierarchy.mem_mergedWays {K D H A Ar ι : Type} {St : ι → Type} [Field K]
    {Hy : Hierarchy K D H A Ar ι St} {h : H} {ix : Σ i, St i} {up : Sit ι St}
    {z : Option A × Sit ι St} : z ∈ Hy.mergedWays h ix up ↔ ∃ y ∈ (Hy.model ix.1).ways h ix.2,
      z.1 = y.1 ∧ z.2 ∈ (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support := by
  classical
  constructor
  · intro hz
    obtain ⟨y, hy, hy'⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.1 hy'
    exact ⟨y, hy, rfl, hs₁⟩
  · rintro ⟨y, hy, h1, h2⟩
    exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_image.2 ⟨z.2, h2, Prod.ext h1.symm rfl⟩⟩

/-! ### Examples with two models -/

/-- **The tables of an example with two models**, each with the states 0 to 4. The only move of the
coarse model starts at 0. The fine model may refine it: it starts at 0, and its states without
landings are its exits.

The result is the type of such tables. -/
structure TwoTab where
  /-- the landings of the coarse move -/
  land : Finset (Fin 5)
  /-- the landing of the coarse move if nobody aims at anything -/
  go₀ : Fin 5
  /-- the landings from each state of the fine model -/
  next : Fin 5 → Finset (Fin 5)
  /-- the probability of a landing of the fine model for a person who aims at it -/
  prob : Fin 5 → ℝ
  /-- the landing from each state of the fine model if nobody aims at anything -/
  go : Fin 5 → Fin 5
  /-- the coarse state after each exit -/
  out : Fin 5 → Fin 5

namespace TwoTab

/-- The tables fit together: moves lead to states with a higher number, and coarse landings and
states after an exit are not the start.

* `T`: the tables

The result is a proposition with six parts. -/
structure Ok (T : TwoTab) : Prop where
  /-- a coarse landing is not the start -/
  land_ne : ∀ y ∈ T.land, y ≠ 0
  /-- nor is the one to which the move leads if nobody aims -/
  go₀_ne : T.go₀ ≠ 0
  /-- a landing of the fine model has a higher number -/
  next_lt : ∀ z, ∀ y ∈ T.next z, z < y
  /-- so has the one to which the move leads if nobody aims -/
  go_lt : ∀ z, T.next z ≠ ∅ → z < T.go z
  /-- no exit leads to the start -/
  out_ne : ∀ e, T.out e ≠ 0
  /-- the numbers `prob` are probabilities -/
  prob_mem : ∀ y, 0 ≤ T.prob y ∧ T.prob y ≤ 1

/-- The two models of the example. The coarse move takes two units of time, a fine move one. Every
state has the weight `p₀`, so every volume is 1.

* `T`: the tables
* `p₀`: the unit of volume
* the last argument: `false` for the coarse and `true` for the fine model

The result is the model. -/
noncomputable def mod (T : TwoTab) (p₀ : ℝ) : Bool → WayModel ℝ ℝ Unit Unit Unit (Fin 5)
  | false =>
    { terminal := fun x => x != 0
      stateW := fun _ => p₀
      actW := fun _ _ => 1
      ways := fun _ x => if x = 0 then T.land.map ⟨Prod.mk (some ()), Prod.mk_right_injective _⟩
        else ∅
      aimLaw := fun _ _ _ => Meas.pure 2
      moveLaw := fun _ => Meas.pure (2, T.go₀)
      robotMenu := fun _ => {()}
      moveLawOf := fun _ _ => Meas.pure (2, T.go₀)
      rank := fun x => if x = 0 then 1 else 0 }
  | true =>
    { terminal := fun z => decide (T.next z = ∅)
      stateW := fun _ => p₀
      actW := fun _ _ => 1
      ways := fun _ z => (T.next z).map ⟨Prod.mk (some ()), Prod.mk_right_injective _⟩
      aimLaw := fun _ _ y => T.prob y.2 • Meas.pure 1
      moveLaw := fun z => Meas.pure (1, T.go z)
      robotMenu := fun _ => {()}
      moveLawOf := fun z _ => Meas.pure (1, T.go z)
      rank := fun z => 4 - z.val }

/-- **The two hierarchies of the example**, without and with the fine model.

* `T`, `p₀`: the tables and the unit of volume
* `en`: whether the coarse move is refined by the fine model

The result is the hierarchy. -/
noncomputable def tree (T : TwoTab) (p₀ : ℝ) (en : Bool) :
    Hierarchy ℝ ℝ Unit Unit Unit Bool (fun _ => Fin 5) where
  model := T.mod p₀
  humans _ := 1
  root := false
  parent _ := false
  depth i := if i then 1 else 0
  enter i x := if en = true ∧ i = false ∧ x = 0 then some ⟨true, Meas.pure 0⟩ else none
  exit _ e := Meas.pure (T.out e)
  rank
    | [] => 0
    | ⟨false, x⟩ :: up => 8 * up.length + if x = 0 then 7 else 0
    | ⟨true, z⟩ :: up => 8 * (up.length - 1) + (5 - z.val)

/-- The hierarchies of the example are lawful.

* `T`, `hT`: the tables, which fit together (`T` implicit)
* `p₀`, `en`: as in `TwoTab.tree`

The result has two parts: `Lawful` and `FlowLaw`. -/
theorem tree_lawful {T : TwoTab} (hT : T.Ok) (p₀ : ℝ) (en : Bool) :
    (T.tree p₀ en).Lawful ∧ (T.tree p₀ en).FlowLaw := by
  classical
  have hw : ∀ (i : Bool) (x : Fin 5) (y : Option Unit × Fin 5), y ∈ (T.mod p₀ i).ways () x →
      (i = false → x = 0 ∧ y.2 ≠ 0) ∧ (i = true → x < y.2) := by
    intro i x y hy
    cases i with
    | false =>
      change y ∈ (if x = 0 then T.land.map _ else ∅) at hy
      split_ifs at hy with hx
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
        exact ⟨fun _ => ⟨hx, hT.land_ne z hz⟩, fun h => absurd h (by simp)⟩
      · exact absurd hy (by simp)
    | true =>
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hy
      exact ⟨fun h => absurd h (by simp), fun _ => hT.next_lt x z hz⟩
  refine ⟨⟨fun s μ hμ s' hs' => ?_, fun i x up _ _ h y hy => ?_, fun i x _ h y hy => ?_⟩,
    fun i x up _ ht m hm => ?_⟩
  · cases s with
    | nil => exact absurd hμ (by simp [Hierarchy.hand])
    | cons ix up =>
      obtain ⟨i, x⟩ := ix
      rw [Hierarchy.hand_cons] at hμ
      split_ifs at hμ with ht
      · cases up with
        | nil => exact absurd hμ (by simp [Hierarchy.exitStep])
        | cons jy up =>
          have e : Meas.map (fun x' => (⟨false, x'⟩ : Σ _ : Bool, Fin 5) :: up)
              (Meas.pure (T.out x)) = μ := Option.some.inj hμ
          rw [← e] at hs'
          obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
          have hx1 : x' = T.out x := by simpa using Finsupp.support_single_subset hx'
          subst hx1
          have h0 := hT.out_ne x
          cases i with
          | false => simp only [tree, List.length_cons, h0, ite_false]; split_ifs <;> omega
          | true => simp only [tree, List.length_cons, h0, ite_false]; omega
      · by_cases hc : en = true ∧ i = false ∧ x = 0
        · obtain ⟨h1, rfl, rfl⟩ := hc
          have e : Meas.map (fun z => (⟨true, z⟩ : Σ _ : Bool, Fin 5) :: ⟨false, 0⟩ :: up)
              (Meas.pure 0) = μ := by
            have := hμ
            simp only [Hierarchy.enterStep, tree, h1, true_and, ite_true] at this
            exact Option.some.inj this
          rw [← e] at hs'
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs')
          have hz0 : z = 0 := by simpa using Finsupp.support_single_subset hz
          subst hz0
          simp [tree]
        · exact absurd hμ (by simp [Hierarchy.enterStep, tree, hc])
  · obtain ⟨h1, h2⟩ := hw i x y hy
    cases i with
    | false =>
      obtain ⟨hx, hy0⟩ := h1 rfl
      simp [tree, hx, hy0]
    | true =>
      have h3 : x.val < y.2.val := h2 rfl
      change 8 * (up.length - 1) + (5 - y.2.val) < 8 * (up.length - 1) + (5 - x.val)
      omega
  · obtain ⟨h1, h2⟩ := hw i x y hy
    cases i with
    | false =>
      obtain ⟨hx, hy0⟩ := h1 rfl
      simp [tree, mod, hx, hy0]
    | true =>
      have h3 : x.val < y.2.val := h2 rfl
      change 4 - y.2.val < 4 - x.val
      omega
  · cases i with
    | false =>
      have hx : x = 0 := by simpa [tree, mod] using ht
      have hm' : m = (2, T.go₀) := by simpa using Finsupp.support_single_subset hm
      subst hm'
      simp [tree, hx, hT.go₀_ne]
    | true =>
      have hx : T.next x ≠ ∅ := by simpa [tree, mod] using ht
      have hm' : m = (1, T.go x) := by simpa using Finsupp.support_single_subset hm
      subst hm'
      have h3 : x.val < (T.go x).val := hT.go_lt x hx
      change 8 * (up.length - 1) + (5 - (T.go x).val) < 8 * (up.length - 1) + (5 - x.val)
      omega

/-- The data of the example are sound.

* `T`, `hT`: the tables, which fit together (`T` implicit)
* `p₀`, `hp`, `en`: as in `TwoTab.tree`, with a positive unit of volume (`p₀` implicit)

The result is `(T.tree p₀ en).Sound`. -/
theorem tree_sound {T : TwoTab} (hT : T.Ok) {p₀ : ℝ} (hp : 0 < p₀) (en : Bool) :
    (T.tree p₀ en).Sound := by
  refine ⟨fun i => ?_, fun _ => zero_lt_one, fun i x cμ hcμ => ?_, fun _ _ _ =>
    Meas.isProb_pure _⟩
  · cases i with
    | false => exact ⟨fun _ => hp, fun _ _ => zero_lt_one, fun _ _ _ =>
        ⟨(Meas.isProb_pure _).1, (Meas.isProb_pure (K := ℝ) _).2.le⟩, fun _ _ => Meas.isProb_pure _,
        fun _ _ => ⟨(), Finset.mem_singleton_self _⟩, fun _ _ _ _ => Meas.isProb_pure _⟩
    | true => exact ⟨fun _ => hp, fun _ _ => zero_lt_one, fun _ _ y =>
        ⟨smul_nonneg (hT.prob_mem y.2).1 (Meas.isProb_pure (K := ℝ) (1 : ℝ)).1, by
          show Meas.mass (T.prob y.2 • (Meas.pure 1 : Meas ℝ ℝ)) ≤ 1
          rw [Meas.mass_eq_expect, Meas.expect_smul, Meas.expect_pure, smul_eq_mul, mul_one]
          exact (hT.prob_mem y.2).2⟩, fun _ _ => Meas.isProb_pure _,
        fun _ _ => ⟨(), Finset.mem_singleton_self _⟩, fun _ _ _ _ => Meas.isProb_pure _⟩
  · by_cases hc : en = true ∧ i = false ∧ x = 0
    · have e : some (⟨true, Meas.pure 0⟩ : Σ _ : Bool, Meas ℝ (Fin 5)) = some cμ := by
        rw [← hcμ]; simp [tree, hc]
      obtain rfl := Option.some.inj e
      exact Meas.isProb_pure _
    · exact absurd hcμ (by simp [tree, hc])

/-- the start of the coarse move, as a situation -/
abbrev start : Sit Bool (fun _ => Fin 5) := [⟨false, 0⟩]

/-- a state of the fine model during that move, as a situation.

* `z`: the state

The result is the situation. -/
abbrev inner (z : Fin 5) : Sit Bool (fun _ => Fin 5) := [⟨true, z⟩, ⟨false, 0⟩]

/-- a coarse state, as a situation.

* `x`: the state

The result is the situation. -/
abbrev outer (x : Fin 5) : Sit Bool (fun _ => Fin 5) := [⟨false, x⟩]

variable (T : TwoTab) (p₀ : ℝ)

/-- The term of a coarse landing: the discount of two units of time, to the power `ζ`.

* `T`, `p₀`, `hp`: the tables and the unit of volume, not 0
* `ζ`, `disc`: the exponent and the discount
* `x`, `y`: a state and a waypoint

The result is an equality. -/
theorem wayTerm_coarse (hp : p₀ ≠ 0) (ζ : ℝ) (disc : ℝ → ℝ) (x : Fin 5) (y : Option Unit × Fin 5) :
    (T.mod p₀ false).wayTerm (termReal ζ) p₀ disc () x y = disc 2 ^ ζ := by
  have h1 : (T.mod p₀ false).wayW () y / p₀ = 1 := by
    cases y with
    | mk a z => cases a <;> exact (congrArg (· / p₀) (one_mul p₀)).trans (div_self hp)
  have h2 : (T.mod p₀ false).aimQ disc () x y = disc 2 := Meas.expect_pure _ _
  rw [WayModel.wayTerm, h1, h2, termReal, Real.one_rpow, one_mul]

/-- The volume of a landing of the fine model is 1, and its discounted probability is the
probability times the discount of one unit of time.

* `T`, `p₀`, `hp`: the tables and the unit of volume, not 0
* `disc`: the discount
* `x`, `y`: a state and a waypoint

The result has two parts. -/
theorem way_fine (hp : p₀ ≠ 0) (disc : ℝ → ℝ) (x : Fin 5) (y : Option Unit × Fin 5) :
    (T.mod p₀ true).wayW () y / p₀ = 1 ∧
      (T.mod p₀ true).aimQ disc () x y = T.prob y.2 * disc 1 := by
  constructor
  · cases y with
    | mk a z => cases a <;> exact (congrArg (· / p₀) (one_mul p₀)).trans (div_self hp)
  · show Meas.expect (T.prob y.2 • Meas.pure 1) disc = _
    rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

variable {T p₀}

/-- **The count without the fine model**, at the start of the coarse move.

* `T`, `hT`, `p₀`, `hp`: the tables, which fit together, and the unit of volume, positive (`T`, `p₀`
  implicit)
* `ζ`, `disc`, `Vbar`: the exponent, the discount and the values at the edge

The result is an equality. -/
theorem count_coarse (hT : T.Ok) (hp : 0 < p₀) (ζ : ℝ) (disc : ℝ → ℝ)
    (Vbar : Unit → Sit Bool (fun _ => Fin 5) → ℝ) :
    (T.tree p₀ false).count (termReal ζ) p₀ disc Vbar () start =
      1 + ∑ y ∈ T.land, disc 2 ^ ζ * Vbar () (outer y) := by
  have hl := (tree_lawful hT p₀ false).1
  have hh : (T.tree p₀ false).hand start = none := by
    simp [Hierarchy.hand_cons, tree, mod, Hierarchy.enterStep]
  rw [Hierarchy.count_move _ hl.hand hl.way (termReal ζ) p₀ disc Vbar () hh rfl]
  refine congrArg (1 + ·) ((Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun y hy => ?_))
  refine congrArg₂ (· * ·) (wayTerm_coarse T p₀ hp.ne' ζ disc 0 _) ?_
  have hy0 : (T.mod p₀ false).terminal y = true := by simp [mod, hT.land_ne y hy]
  refine Hierarchy.count_edge _ (termReal ζ) p₀ disc Vbar () ?_ hy0
  rw [Hierarchy.hand_cons]
  exact ite_eq_left (show (T.mod p₀ false).terminal y = true from hy0)

/-- **The count with the fine model**: the value at the start is that at the start of the fine
model; inside there is the recursion, and at an exit the value after it.

* `T`, `hT`, `p₀`, `hp`: the tables, which fit together, and the unit of volume, positive (`T`, `p₀`
  implicit)
* `ζ`, `disc`, `Vbar`: the exponent, the discount and the values at the edge

The result has three parts. -/
theorem count_fine (hT : T.Ok) (hp : 0 < p₀) (ζ : ℝ) (disc : ℝ → ℝ)
    (Vbar : Unit → Sit Bool (fun _ => Fin 5) → ℝ) :
    (T.tree p₀ true).count (termReal ζ) p₀ disc Vbar () start =
        (T.tree p₀ true).count (termReal ζ) p₀ disc Vbar () (inner 0) ∧
      (∀ z, T.next z ≠ ∅ → (T.tree p₀ true).count (termReal ζ) p₀ disc Vbar () (inner z) =
        1 + ∑ y ∈ T.next z, (T.prob y * disc 1) ^ ζ *
          (T.tree p₀ true).count (termReal ζ) p₀ disc Vbar () (inner y)) ∧
      ∀ e, T.next e = ∅ → (T.tree p₀ true).count (termReal ζ) p₀ disc Vbar () (inner e) =
        Vbar () (outer (T.out e)) := by
  have hl := (tree_lawful hT p₀ true).1
  have hc : ∀ z : Fin 5, (T.tree p₀ true).enter true z = none := fun z => by simp [tree]
  refine ⟨?_, fun z hz => ?_, fun e he => ?_⟩
  · have h1 : (T.tree p₀ true).enter false (0 : Fin 5) = some ⟨true, Meas.pure 0⟩ := by simp [tree]
    exact (Hierarchy.count_enter hl (termReal ζ) p₀ disc Vbar () (i := false) (x := (0 : Fin 5)) rfl
      h1 []).trans (Meas.expect_pure _ _)
  · have ht : ((T.tree p₀ true).model true).terminal z = false := by simp [tree, mod, hz]
    rw [Hierarchy.count_move _ hl.hand hl.way (termReal ζ) p₀ disc Vbar ()
      (Hierarchy.hand_leaf hc ht _) ht]
    refine congrArg (1 + ·) ((Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_))
    refine congrArg (· * _) ?_
    obtain ⟨h1, h2⟩ := way_fine T p₀ hp.ne' disc z (some (), y)
    show (T.mod p₀ true).wayTerm (termReal ζ) p₀ disc () z (some (), y) = _
    rw [WayModel.wayTerm, h1, h2, termReal, Real.one_rpow, one_mul]
  · have ht : ((T.tree p₀ true).model true).terminal e = true := by simp [tree, mod, he]
    refine (Hierarchy.count_exit hl (termReal ζ) p₀ disc Vbar () (c := true) (e := e) ht
      ⟨false, (0 : Fin 5)⟩ []).trans ?_
    refine (Meas.expect_pure _ _).trans ?_
    have h0 : (T.mod p₀ false).terminal (T.out e) = true := by simp [mod, hT.out_ne e]
    refine Hierarchy.count_edge _ (termReal ζ) p₀ disc Vbar () ?_ h0
    rw [Hierarchy.hand_cons]
    exact ite_eq_left (show (T.mod p₀ false).terminal (T.out e) = true from h0)

/-- **The powerlessness count of the example**, without and with the fine model: at the start of the
coarse move; at the start with the fine model; inside the fine model; at an exit.

* `T`, `hT`, `p₀`: the tables, which fit together, and the unit of volume (`T`, `p₀` implicit)
* `low`, `tw`, `discR`, `VLbar`: as in `Hierarchy.lowCount`

The result has four parts. -/
theorem lowCount_eqs (hT : T.Ok) (low : Sit Bool (fun _ => Fin 5) → ℝ) (tw discR : ℝ → ℝ)
    (VLbar : Sit Bool (fun _ => Fin 5) → ℝ) :
    (T.tree p₀ false).lowCount low tw discR VLbar start =
        low start * tw 2 + discR 2 * VLbar (outer T.go₀) ∧
      (T.tree p₀ true).lowCount low tw discR VLbar start =
        (T.tree p₀ true).lowCount low tw discR VLbar (inner 0) ∧
      (∀ z, T.next z ≠ ∅ → (T.tree p₀ true).lowCount low tw discR VLbar (inner z) =
        low (inner z) * tw 1 + discR 1 *
          (T.tree p₀ true).lowCount low tw discR VLbar (inner (T.go z))) ∧
      ∀ e, T.next e = ∅ → (T.tree p₀ true).lowCount low tw discR VLbar (inner e) =
        VLbar (outer (T.out e)) := by
  have hedge : ∀ (en : Bool) (x : Fin 5), x ≠ 0 →
      (T.tree p₀ en).lowCount low tw discR VLbar (outer x) = VLbar (outer x) := fun en x hx => by
    have h0 : (T.mod p₀ false).terminal x = true := by simp [mod, hx]
    refine Hierarchy.lowCount_edge _ low tw discR VLbar ?_ h0
    rw [Hierarchy.hand_cons]
    exact ite_eq_left (show (T.mod p₀ false).terminal x = true from h0)
  have hc : ∀ z : Fin 5, (T.tree p₀ true).enter true z = none := fun z => by simp [tree]
  obtain ⟨hl, hf⟩ := tree_lawful hT p₀ true
  refine ⟨?_, ?_, fun z hz => ?_, fun e he => ?_⟩
  · obtain ⟨hl, hf⟩ := tree_lawful hT p₀ false
    have hh : (T.tree p₀ false).hand start = none := by
      simp [Hierarchy.hand_cons, tree, mod, Hierarchy.enterStep]
    refine (Hierarchy.lowCount_move _ hl.hand hf low tw discR VLbar hh rfl).trans ?_
    refine (Meas.expect_pure _ _).trans ?_
    exact congrArg (fun v => low start * tw 2 + discR 2 * v) (hedge false _ hT.go₀_ne)
  · have h1 : (T.tree p₀ true).hand start = some (Meas.pure (inner 0)) := by
      refine (show (T.tree p₀ true).hand start = some (Meas.map (fun z =>
        (⟨true, z⟩ : Σ _ : Bool, Fin 5) :: start) (Meas.pure 0)) from ?_).trans
          (congrArg some Finsupp.mapDomain_single)
      simp [Hierarchy.hand_cons, tree, mod, Hierarchy.enterStep]
    exact (Hierarchy.lowCount_hand _ hl.hand hf low tw discR VLbar h1).trans (Meas.expect_pure _ _)
  · have ht : ((T.tree p₀ true).model true).terminal z = false := by simp [tree, mod, hz]
    exact (Hierarchy.lowCount_move _ hl.hand hf low tw discR VLbar (Hierarchy.hand_leaf hc ht _)
      ht).trans (Meas.expect_pure _ _)
  · have ht : ((T.tree p₀ true).model true).terminal e = true := by simp [tree, mod, he]
    have h1 : (T.tree p₀ true).hand (inner e) = some (Meas.pure (outer (T.out e))) := by
      rw [Hierarchy.hand_cons]
      refine (ite_eq_left ht).trans ?_
      exact congrArg some Finsupp.mapDomain_single
    refine ((Hierarchy.lowCount_hand _ hl.hand hf low tw discR VLbar h1).trans
      (Meas.expect_pure _ _)).trans (hedge true _ (hT.out_ne e))

/-- **Every coarse landing is reached by one path of two sure moves** of the fine model.

* `T`: the tables

The result is a proposition with four parts. -/
structure TwoSteps (T : TwoTab) : Prop where
  /-- the first move ends inside the fine model, the second at an exit -/
  two : T.next 0 ≠ ∅ ∧ ∀ m ∈ T.next 0, T.next m ≠ ∅ ∧ ∀ e ∈ T.next m, T.next e = ∅
  /-- to every coarse landing leads one path -/
  one : ∀ y ∈ T.land, ∑ m ∈ T.next 0, ∑ e ∈ T.next m, (if T.out e = y then 1 else 0 : ℕ) = 1
  /-- every exit leads to a coarse landing -/
  into : ∀ e, T.next e = ∅ → T.out e ∈ T.land
  /-- who aims at a landing reaches it for sure -/
  sure : ∀ y, T.prob y = 1

/-- **Such a refinement is consistent, with capabilities in proportion to the volumes**, in the
sense of the axioms (H1) and (H3), for a discount that multiplies over time.

* `T`, `hT`, `hO`: the tables, with `TwoSteps` and `Ok` (`T` implicit)
* `p₀`, `hp`: the unit of volume, not 0 (`p₀` implicit)
* `disc`, `hd`: the discount; that of two units of time is the square of that of one (`disc`
  implicit)

The result has two parts. -/
theorem consistent (hT : T.TwoSteps) (hO : T.Ok) (hp : p₀ ≠ 0) {disc : ℝ → ℝ}
    (hd : disc 2 = disc 1 * disc 1) :
    Consistent (T.mod p₀ false) (T.mod p₀ true) p₀ disc 0 (Meas.pure 0)
        (fun e => Meas.pure (T.out e)) (fun _ _ => some ()) ∧
      Proportional (T.mod p₀ false) (T.mod p₀ true) p₀ disc 0 (Meas.pure 0)
        (fun e => Meas.pure (T.out e)) (fun _ _ => some ()) := by
  have hM : (T.mod p₀ true).RankLaw := (tree_lawful hO p₀ true).1.model_rank true
  -- the passage sums
  have pmove : ∀ (t : ℝ → ℝ → ℝ) (g : Fin 5 → ℝ) (z : Fin 5), T.next z ≠ ∅ →
      (T.mod p₀ true).passage t p₀ disc g () z =
        ∑ y ∈ T.next z, t 1 (disc 1) * (T.mod p₀ true).passage t p₀ disc g () y := by
    intro t g z hz
    have ht : (T.mod p₀ true).terminal z = false := by simp [mod, hz]
    refine (linSolve_eq (WayModel.countKern_rankDecreasing hM t p₀ disc ()) _ z).trans ?_
    rw [WayModel.countKern, ht]
    simp only [WayModel.endVal, ht, Bool.false_eq_true, ite_false, zero_add, compound_expect_sum,
      Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
    refine (Finset.sum_map _ _ _).trans (Finset.sum_congr rfl fun y _ => ?_)
    refine congrArg (· * _) ?_
    obtain ⟨h1, h2⟩ := way_fine T p₀ hp disc z (some (), y)
    show (T.mod p₀ true).wayTerm t p₀ disc () z (some (), y) = _
    rw [WayModel.wayTerm, h1, h2, hT.sure, one_mul]
  have pend : ∀ (t : ℝ → ℝ → ℝ) (g : Fin 5 → ℝ) (e : Fin 5), T.next e = ∅ →
      (T.mod p₀ true).passage t p₀ disc g () e = g e := by
    intro t g e he
    have ht : (T.mod p₀ true).terminal e = true := by simp [mod, he]
    refine (linSolve_of_zero _ _ ?_).trans ?_
    · simp [WayModel.countKern, ht]
    · simp [WayModel.endVal, ht]
  have pass : ∀ (t : ℝ → ℝ → ℝ) (y : Fin 5), y ∈ T.land →
      (T.mod p₀ true).passage t p₀ disc (exitShare (fun e => Meas.pure (T.out e))
        (fun _ => some ()) (some (), y)) () 0 = t 1 (disc 1) * t 1 (disc 1) := by
    intro t y hy
    rw [pmove t _ 0 hT.two.1]
    have e1 : ∀ m ∈ T.next 0, t 1 (disc 1) * (T.mod p₀ true).passage t p₀ disc
        (exitShare (fun e => Meas.pure (T.out e)) (fun _ => some ()) (some (), y)) () m =
        t 1 (disc 1) * t 1 (disc 1) *
          ((∑ e ∈ T.next m, (if T.out e = y then 1 else 0 : ℕ) : ℕ) : ℝ) := by
      intro m hm
      rw [pmove t _ m (hT.two.2 m hm).1, mul_assoc, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [pend t _ e ((hT.two.2 m hm).2 e he)]
      simp [exitShare, Meas.pure, Finsupp.single_apply]
    rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, ← Nat.cast_sum, hT.one y hy, Nat.cast_one,
      mul_one]
  have hway : ∀ y ∈ (T.mod p₀ false).ways () 0, ∃ x ∈ T.land, y = (some (), x) := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
    exact ⟨x, hx, rfl⟩
  have hw0 : ∀ y, (T.mod p₀ false).wayW () y / p₀ = 1 := fun y => by
    cases y with
    | mk a z => cases a <;> exact (congrArg (· / p₀) (one_mul p₀)).trans (div_self hp)
  have ha0 : ∀ y, (T.mod p₀ false).aimQ disc () 0 y = disc 2 := fun y => Meas.expect_pure _ _
  refine ⟨⟨fun z hz => ?_, fun _ e he x' hx' => ?_, fun _ y hy => ?_, fun _ y hy => ?_⟩,
    fun _ y hy z hz g hg hge _ => ?_⟩
  · have e : z = 0 := by simpa using Finsupp.support_single_subset hz
    subst e
    simp [mod, hT.two.1]
  · have e : x' = T.out e := by simpa using Finsupp.support_single_subset hx'
    subst e
    exact Finset.mem_map.2 ⟨_, hT.into e (by simpa [mod] using he), rfl⟩
  · obtain ⟨x, hx, rfl⟩ := hway y hy
    rw [Meas.expect_pure]
    exact (hw0 _).trans ((pass (fun w _ => w) x hx).trans (one_mul 1)).symm
  · obtain ⟨x, hx, rfl⟩ := hway y hy
    rw [Meas.expect_pure]
    exact (ha0 _).trans (hd.trans (pass (fun _ q => q) x hx).symm)
  · have e : z = 0 := by simpa using Finsupp.support_single_subset hz
    subst e
    have hnx : ∀ (z : Fin 5) (y : Option Unit × Fin 5), y ∈ (T.mod p₀ true).ways () z →
        y.2 ∈ T.next z := fun z y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      exact hx
    have hend : ∀ z, (T.mod p₀ true).terminal z = true → T.next z = ∅ := fun z hz => by
      simpa [mod] using hz
    show (T.mod p₀ true).goalCap disc () 0 g * ((T.mod p₀ false).wayW () y / p₀) =
      (T.mod p₀ true).goalVol p₀ () g * (T.mod p₀ false).aimQ disc () 0 y
    rw [hw0, ha0]
    have hv : ∀ g, (T.mod p₀ true).goalVol p₀ () g = 1 := fun g => by
      induction g with
      | nil => rfl
      | cons y g ih => rw [WayModel.goalVol, ih, (way_fine T p₀ hp disc 0 y).1, one_mul]
    rw [hv, mul_one, one_mul]
    match g, hg, hge with
    | [], _, hge => exact absurd (hend _ hge) hT.two.1
    | [y₁], hg, hge => exact absurd (hend _ hge) (hT.two.2 _ (hnx _ _ hg.2.1)).1
    | [y₁, y₂], _, _ =>
      simp only [WayModel.goalCap, (way_fine T p₀ hp disc _ _).2, hT.sure, one_mul, mul_one]
      exact hd.symm
    | y₁ :: y₂ :: y₃ :: g, hg, _ =>
      have h1 := hnx _ _ hg.2.1
      have h2 := hnx _ _ hg.2.2.2.1
      have h3 := hnx _ _ hg.2.2.2.2.2.1
      rw [(hT.two.2 _ h1).2 _ h2] at h3
      exact absurd h3 (by simp)

/-! ### First example: two exits that lead to the same coarse state -/

/-- One fine move with two exits, reached with the probabilities 9/10 and 1/10; both lead to the
coarse state 1. -/
noncomputable def both : TwoTab where
  land := {1}
  go₀ := 1
  next z := if z = 0 then {3, 4} else ∅
  prob y := if y = 3 then 9 / 10 else 1 / 10
  go _ := 3
  out _ := 1

/-- The tables of the first example fit together. -/
theorem both_ok : both.Ok where
  land_ne := by decide
  go₀_ne := by decide
  next_lt := by decide
  go_lt := by decide
  out_ne := by decide
  prob_mem y := by
    unfold both
    dsimp only
    split_ifs <;> norm_num

/-- **The two readings of the waypoints differ** in the first example, with the exponent 2, no
discount and the value 1 at the edge: 91/50 if every landing of the fine model is a waypoint of its
own, 3/2 if the two landings that lead to one coarse state are one waypoint.

* `p₀`, `hp`: the unit of volume, positive (`p₀` implicit)

The result has two parts. -/
theorem both_counts {p₀ : ℝ} (hp : 0 < p₀) :
    (both.tree p₀ true).count (termReal 2) p₀ (fun _ => 1) (fun _ _ => 1) () (inner 0) = 91 / 50 ∧
      (both.tree p₀ true).mergedCount (termReal 2) p₀ (fun _ => 1) (fun _ _ => 1) () (inner 0) =
        3 / 2 := by
  have h34 : ({3, 4} : Finset (Fin 5)) = insert 3 {4} := rfl
  constructor
  · obtain ⟨-, h1, h2⟩ := count_fine both_ok hp 2 (fun _ => 1) (fun _ _ => 1)
    rw [h1 0 (by decide), show both.next 0 = {3, 4} from rfl,
      Finset.sum_pair (by decide), h2 3 (by decide), h2 4 (by decide),
      show both.prob 3 = 9 / 10 from rfl, show both.prob 4 = 1 / 10 from rfl, Real.rpow_two,
      Real.rpow_two]
    norm_num
  · obtain ⟨hl, -⟩ := tree_lawful both_ok p₀ true
    have hc : ∀ z : Fin 5, (both.tree p₀ true).enter true z = none := fun z => by simp [tree]
    have hh : (both.tree p₀ true).hand (inner 0) = none := Hierarchy.hand_leaf hc (by rfl) _
    have hs : ∀ e : Fin 5, e ≠ 0 → (both.tree p₀ true).settle (inner e) = Meas.pure (outer 1) := by
      intro e he
      have ht : ((both.tree p₀ true).model true).terminal e = true := by
        simp [tree, mod, both, he]
      have h1 : (both.tree p₀ true).hand (inner e) = some (Meas.pure (outer 1)) := by
        rw [Hierarchy.hand_cons]
        exact (ite_eq_left ht).trans (congrArg some Finsupp.mapDomain_single)
      rw [Hierarchy.settle_some _ hl.hand h1, Meas.pure_bind]
      exact Hierarchy.settle_none _ rfl
    have hways : ((both.tree p₀ true).model true).ways () 0 = {(some (), 3), (some (), 4)} := rfl
    have hsum : ∀ f : Option Unit × Fin 5 → ℝ, (both.tree p₀ true).mergedSum () ⟨true, 0⟩ start f
        (some (), outer 1) = f (some (), 3) + f (some (), 4) := fun f => by
      unfold Hierarchy.mergedSum
      show ∑ y ∈ ((both.tree p₀ true).model true).ways () 0, _ = _
      rw [hways, Finset.sum_pair (by decide)]
      show exitShare (fun _ => (both.tree p₀ true).settle (inner 3)) _ _ _ * _ +
        exitShare (fun _ => (both.tree p₀ true).settle (inner 4)) _ _ _ * _ = _
      rw [hs 3 (by decide), hs 4 (by decide)]
      simp [exitShare, Meas.pure]
    have hmw : (both.tree p₀ true).mergedWays () ⟨true, 0⟩ start = {(some (), outer 1)} := by
      have hsup : ∀ e : Fin 5, e ≠ 0 → ∀ s, s ∈ ((both.tree p₀ true).settle (inner e)).support ↔
          s = outer 1 := fun e he s => by
        rw [hs e he, Meas.pure, Finsupp.support_single _ one_ne_zero, Finset.mem_singleton]
      ext z
      rw [Hierarchy.mem_mergedWays, Finset.mem_singleton]
      constructor
      · rintro ⟨y, hy, h1, h2⟩
        change y ∈ ((both.tree p₀ true).model true).ways () 0 at hy
        rw [hways, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact Prod.ext h1 ((hsup 3 (by decide) _).1 h2)
        · exact Prod.ext h1 ((hsup 4 (by decide) _).1 h2)
      · rintro rfl
        refine ⟨(some (), 3), ?_, rfl, (hsup 3 (by decide) _).2 rfl⟩
        show (some (), (3 : Fin 5)) ∈ ((both.tree p₀ true).model true).ways () 0
        rw [hways]
        exact Finset.mem_insert_self _ _
    have hedge : (both.tree p₀ true).mergedCount (termReal 2) p₀ (fun _ => 1) (fun _ _ => 1) ()
        (outer 1) = 1 := by
      refine (linSolve_of_zero _ _ ?_).trans rfl
      rfl
    refine (linSolve_eq (Hierarchy.mergedKern_rankDecreasing hl (termReal 2) p₀ (fun _ => 1) ()) _
      (inner 0)).trans ?_
    rw [hh, Option.getD_none]
    have hmv : (both.tree p₀ true).mergedMove (termReal 2) p₀ (fun _ => 1) () (inner 0) =
        termReal 2 2 1 • Meas.pure (outer 1) := by
      show ∑ z ∈ (both.tree p₀ true).mergedWays () ⟨true, 0⟩ start, _ = _
      rw [hmw, Finset.sum_singleton, hsum, hsum]
      have w := way_fine both p₀ hp.ne' (fun _ => 1) 0
      show termReal 2 ((both.mod p₀ true).wayW () (some (), 3) / p₀ +
        (both.mod p₀ true).wayW () (some (), 4) / p₀) ((both.mod p₀ true).aimQ (fun _ => 1) () 0
          (some (), 3) + (both.mod p₀ true).aimQ (fun _ => 1) () 0 (some (), 4)) • _ = _
      rw [(w _).1, (w _).1, (w _).2, (w _).2, show both.prob 3 = 9 / 10 from rfl,
        show both.prob 4 = 1 / 10 from rfl]
      norm_num
    rw [hmv, Meas.expect_smul, Meas.expect_pure]
    refine (congrArg (fun v => 1 + termReal 2 2 1 • v) hedge).trans ?_
    unfold termReal
    norm_num [Real.rpow_neg_one]

/-! ### Second and third example: the level L -/

/-- Two coarse landings. The fine model shows that the choice between them is made in the first half
of the move: after it, only one of them can still be reached. If nobody aims at anything, the move
leads to the landing 2. -/
def fork : TwoTab where
  land := {1, 2}
  go₀ := 2
  next z := if z = 0 then {1, 2} else if z = 1 then {3} else if z = 2 then {4} else ∅
  prob _ := 1
  go z := if z = 0 then 2 else 4
  out e := if e = 4 then 2 else 1

/-- One coarse landing, with a fine model that shows an event in the middle of the move. -/
def chain : TwoTab where
  land := {1}
  go₀ := 1
  next z := if z = 0 then {1} else if z = 1 then {2} else ∅
  prob _ := 1
  go z := if z = 0 then 1 else 2
  out _ := 1

/-- The tables of the fork fit together, and each coarse landing is reached by one path of two sure
moves. -/
theorem fork_ok : fork.Ok ∧ fork.TwoSteps :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, fun _ => ⟨zero_le_one, le_rfl⟩⟩,
    ⟨by decide, by decide, by decide, fun _ => rfl⟩⟩

/-- The tables of the chain fit together, and the coarse landing is reached by one path of two sure
moves. -/
theorem chain_ok : chain.Ok ∧ chain.TwoSteps :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide, fun _ => ⟨zero_le_one, le_rfl⟩⟩,
    ⟨by decide, by decide, by decide, fun _ => rfl⟩⟩

/-- Facts on the discount factors of one and of two units of time.

* `ω`, `hω`: the rate, not negative (`ω` implicit)

The result has three parts. -/
theorem expFactor_facts {ω : ℝ} (hω : 0 ≤ ω) :
    0 < expFactor ω 1 ∧ expFactor ω 1 ≤ 1 ∧ expFactor ω 2 = expFactor ω 1 * expFactor ω 1 := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · exact (Real.exp_le_exp.2 (show -(ω * 1) ≤ 0 by linarith)).trans_eq Real.exp_zero
  · unfold expFactor
    rw [← Real.exp_add]
    congr 1
    ring

/-- Facts on the weights of stays of one and of two units of time.

* `ω`, `hω`: the rate, positive (`ω` implicit)

The result has two parts. -/
theorem stayExp_facts {ω : ℝ} (hω : 0 < ω) :
    0 < stayExp ω 1 ∧ stayExp ω 2 = stayExp ω 1 + expFactor ω 1 * stayExp ω 1 := by
  constructor
  · exact div_pos (sub_pos.2 ((Real.exp_lt_exp.2 (show -(ω * 1) < 0 by linarith)).trans_eq
      Real.exp_zero)) hω
  · unfold stayExp
    rw [(expFactor_facts hω.le).2.2]
    field_simp
    ring

/-- **The powerlessness of the example without logarithms**: the weight of a moment with the count
`V` is `V^(−η/ζ)`, as there is one player.

* `T`, `hT`, `en`: the tables, which fit together, and whether the move is refined (`T` implicit)
* `m`, `hξ`, `hp`: the parameters, with `ξ` and the unit of volume positive (`m` implicit)
* `Vbar`, `hV`: the values at the edge, at least 1 (`Vbar` implicit)
* `VLbar`: the powerlessness beyond the edge

The result is an equality of functions. -/
theorem metricVL_tree {T : TwoTab} (hT : T.Ok) (en : Bool) {m : MetricPar} (hξ : 0 < m.ξ)
    (hp : 0 < m.p₀) {Vbar : Unit → Sit Bool (fun _ => Fin 5) → ℝ} (hV : ∀ h s, 1 ≤ Vbar h s)
    (VLbar : Sit Bool (fun _ => Fin 5) → ℝ) : (T.tree m.p₀ en).metricVL m Vbar VLbar =
      (T.tree m.p₀ en).lowCount
        (fun s => (T.tree m.p₀ en).metricV m Vbar () s ^ (-(m.η / m.ζ))) (stayExp m.ωr)
        (expFactor m.ωr) VLbar := by
  have hl := (tree_lawful hT m.p₀ en).1
  have hs := tree_sound hT hp en
  rw [Hierarchy.metricVL_eq hl hs hp.le hV]
  congr 1
  funext s
  have h1 : 0 < (T.tree m.p₀ en).metricV m Vbar () s :=
    zero_lt_one.trans_le (Hierarchy.one_le_metricV hl hs hp.le hV () s)
  unfold lowWeight lowAgg
  rw [Fintype.sum_unique]
  show (1 * (T.tree m.p₀ en).metricV m Vbar () s ^ (-(m.ξ / m.ζ))) ^ (m.η / m.ξ) = _
  rw [one_mul, ← Real.rpow_mul h1.le]
  congr 1
  field_simp

/-- **In the chain the fine model raises the level L**, whatever the parameters are: it shows that
the person has more goals during the first half of the move than the coarse model says, and during
the second half at least as many.

* `m`, `hζ`, `hξ`, `hη`, `hp`, `hr`, `hH`: the parameters, positive; the humans' discount rate may
  be 0 (`m` implicit)
* `Vbar`, `hV`: the values at the edge, at least 1 (`Vbar` implicit)
* `VLbar`, `hL`: the powerlessness beyond the edge, not negative (`VLbar` implicit)

The result is a strict inequality. -/
theorem chain_level {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀)
    (hr : 0 < m.ωr) (hH : 0 ≤ m.ωH) {Vbar : Unit → Sit Bool (fun _ => Fin 5) → ℝ}
    (hV : ∀ h s, 1 ≤ Vbar h s) {VLbar : Sit Bool (fun _ => Fin 5) → ℝ} (hL : ∀ s, 0 ≤ VLbar s) :
    (chain.tree m.p₀ false).metricL m Vbar VLbar start <
      (chain.tree m.p₀ true).metricL m Vbar VLbar start := by
  obtain ⟨hq0, hq1, hq2⟩ := expFactor_facts hH
  obtain ⟨hδ0, -, hδ2⟩ := expFactor_facts hr.le
  obtain ⟨ha, ha2⟩ := stayExp_facts hr
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = expFactor m.ωH 1 ^ m.ζ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ Real.rpow_pos_of_pos hq0 _
  have hτ1 : τ ≤ 1 := hτ ▸ Real.rpow_le_one hq0.le hq1 hζ.le
  have hττ : expFactor m.ωH 2 ^ m.ζ = τ * τ := by rw [hq2, Real.mul_rpow hq0.le hq0.le, hτ]
  obtain ⟨v, hv⟩ : ∃ v, v = Vbar () (outer 1) := ⟨_, rfl⟩
  have hv1 : 1 ≤ v := hv ▸ hV _ _
  -- the counts
  have cx : (chain.tree m.p₀ false).metricV m Vbar () start = 1 + τ * τ * v := by
    refine (count_coarse chain_ok.1 hp m.ζ (expFactor m.ωH) Vbar).trans ?_
    rw [show chain.land = {1} from rfl, Finset.sum_singleton, hττ, hv]
  obtain ⟨-, c1, c2⟩ := count_fine chain_ok.1 hp m.ζ (expFactor m.ωH) Vbar
  have cm : (chain.tree m.p₀ true).metricV m Vbar () (inner 1) = 1 + τ * v := by
    refine (c1 1 (by decide)).trans ?_
    rw [show chain.next 1 = {2} from rfl, Finset.sum_singleton, c2 2 (by decide),
      show chain.prob 2 = 1 from rfl, one_mul, ← hτ, show chain.out 2 = 1 from rfl, hv]
  have cz : (chain.tree m.p₀ true).metricV m Vbar () (inner 0) = 1 + τ * (1 + τ * v) := by
    refine (c1 0 (by decide)).trans ?_
    rw [show chain.next 0 = {1} from rfl, Finset.sum_singleton, show chain.prob 1 = 1 from rfl,
      one_mul, ← hτ]
    exact congrArg (fun u => 1 + τ * u) cm
  -- the powerlessness
  have l0 : (chain.tree m.p₀ false).metricVL m Vbar VLbar start =
      (1 + τ * τ * v) ^ (-(m.η / m.ζ)) * (stayExp m.ωr 1 + expFactor m.ωr 1 * stayExp m.ωr 1) +
        expFactor m.ωr 1 * expFactor m.ωr 1 * VLbar (outer 1) := by
    rw [metricVL_tree chain_ok.1 false hξ hp hV, (lowCount_eqs chain_ok.1 _ _ _ _).1, cx, ha2, hδ2]
    rfl
  have l1 : (chain.tree m.p₀ true).metricVL m Vbar VLbar start =
      (1 + τ * (1 + τ * v)) ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 + expFactor m.ωr 1 *
        ((1 + τ * v) ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 + expFactor m.ωr 1 * VLbar (outer 1)) := by
    obtain ⟨-, e1, e2, e3⟩ := lowCount_eqs (p₀ := m.p₀) chain_ok.1
      (fun s => (chain.tree m.p₀ true).metricV m Vbar () s ^ (-(m.η / m.ζ))) (stayExp m.ωr)
        (expFactor m.ωr) VLbar
    rw [metricVL_tree chain_ok.1 true hξ hp hV, e1, e2 0 (by decide), cz,
      show chain.go 0 = 1 from rfl, e2 1 (by decide), cm, show chain.go 1 = 2 from rfl,
      e3 2 (by decide)]
    rfl
  -- the comparison
  have hκ : -(m.η / m.ζ) < 0 := neg_lt_zero.2 (div_pos hη hζ)
  have hvτ : 0 < τ * v := mul_pos hτ0 (zero_lt_one.trans_le hv1)
  have hvττ : 0 < τ * τ * v := by rw [mul_assoc]; exact mul_pos hτ0 hvτ
  have f1 : (1 + τ * (1 + τ * v)) ^ (-(m.η / m.ζ)) < (1 + τ * τ * v) ^ (-(m.η / m.ζ)) :=
    Real.rpow_lt_rpow_of_neg (by linarith) (by nlinarith) hκ
  have f2 : (1 + τ * v) ^ (-(m.η / m.ζ)) ≤ (1 + τ * τ * v) ^ (-(m.η / m.ζ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith) hκ.le
  have hw := hL (outer 1)
  have hlt : (chain.tree m.p₀ true).metricVL m Vbar VLbar start <
      (chain.tree m.p₀ false).metricVL m Vbar VLbar start := by
    rw [l0, l1]
    have g1 := mul_lt_mul_of_pos_right f1 ha
    have g2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right f2 ha.le) hδ0.le
    linarith
  have hpos : 0 < (chain.tree m.p₀ true).metricVL m Vbar VLbar start := by
    rw [l1]
    have g1 : 0 < (1 + τ * (1 + τ * v)) ^ (-(m.η / m.ζ)) := Real.rpow_pos_of_pos (by nlinarith) _
    have g2 : 0 < (1 + τ * v) ^ (-(m.η / m.ζ)) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  unfold Hierarchy.metricL levelL
  have hlog := Real.logb_lt_logb one_lt_two hpos hlt
  have hη' : 0 < 1 / m.η := one_div_pos.2 hη
  nlinarith

/-- **In the fork the fine model lowers the level L if one of the two landings is worth enough**,
whatever the parameters are: the coarse model says for the whole move that the person can have this
landing, while the fine model shows that it is lost after half of the move if nobody aims at it.

* `m`, `hζ`, `hξ`, `hη`, `hp`, `hr`, `hH`: the parameters, positive; the humans' discount rate may
  be 0 (`m` implicit)
* `v`, `hv1`: the value of the other landing, at least 1 (`v` implicit)

The result: there is a number such that for all values at the edge, at least 1, with `v` at the
landing 2 and at least this number at the landing 1, and for every powerlessness beyond the edge
that is not negative, the inequality is strict. -/
theorem fork_level {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp : 0 < m.p₀)
    (hr : 0 < m.ωr) (hH : 0 ≤ m.ωH) {v : ℝ} (hv1 : 1 ≤ v) :
    ∃ B₀ : ℝ, ∀ Vbar : Unit → Sit Bool (fun _ => Fin 5) → ℝ, (∀ h s, 1 ≤ Vbar h s) →
      Vbar () (outer 2) = v → B₀ ≤ Vbar () (outer 1) →
      ∀ VLbar : Sit Bool (fun _ => Fin 5) → ℝ, (∀ s, 0 ≤ VLbar s) →
        (fork.tree m.p₀ true).metricL m Vbar VLbar start <
          (fork.tree m.p₀ false).metricL m Vbar VLbar start := by
  obtain ⟨hq0, hq1, hq2⟩ := expFactor_facts hH
  obtain ⟨hδ0, -, hδ2⟩ := expFactor_facts hr.le
  obtain ⟨ha, ha2⟩ := stayExp_facts hr
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = expFactor m.ωH 1 ^ m.ζ := ⟨_, rfl⟩
  have hτ0 : 0 < τ := hτ ▸ Real.rpow_pos_of_pos hq0 _
  have hττ : expFactor m.ωH 2 ^ m.ζ = τ * τ := by rw [hq2, Real.mul_rpow hq0.le hq0.le, hτ]
  have hκ : 0 < m.η / m.ζ := div_pos hη hζ
  have hv0 : 0 < v := zero_lt_one.trans_le hv1
  -- one landing that is worth enough
  have hc : 0 < (1 + τ * v) ^ (-(m.η / m.ζ)) := Real.rpow_pos_of_pos (by positivity) _
  have hlim : Filter.Tendsto (fun B : ℝ => (1 + τ * τ * (B + v)) ^ (-(m.η / m.ζ))) Filter.atTop
      (nhds 0) := by
    refine (tendsto_rpow_neg_atTop hκ).comp ?_
    refine Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.const_mul_atTop
      (mul_pos hτ0 hτ0) (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id))
  have hε : 0 < expFactor m.ωr 1 * (1 + τ * v) ^ (-(m.η / m.ζ)) / (1 + expFactor m.ωr 1) := by
    positivity
  obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨B₀, fun Vbar hV v2 hB VLbar hL => ?_⟩
  obtain ⟨B, hBv⟩ : ∃ B, B = Vbar () (outer 1) := ⟨_, rfl⟩
  have hB0 : 1 ≤ B := hBv ▸ hV _ _
  have v1 : Vbar () (outer 1) = B := hBv.symm
  have hB1 := hB₀ B (hB.trans_eq v1)
  rw [lt_div_iff₀ (by positivity)] at hB1
  -- the counts
  have cx : (fork.tree m.p₀ false).metricV m Vbar () start = 1 + τ * τ * (B + v) := by
    refine (count_coarse fork_ok.1 hp m.ζ (expFactor m.ωH) Vbar).trans ?_
    rw [show fork.land = {1, 2} from rfl, Finset.sum_pair (by decide), hττ, v1, v2]
    ring
  obtain ⟨-, c1, c2⟩ := count_fine fork_ok.1 hp m.ζ (expFactor m.ωH) Vbar
  have cm : (fork.tree m.p₀ true).metricV m Vbar () (inner 2) = 1 + τ * v := by
    refine (c1 2 (by decide)).trans ?_
    rw [show fork.next 2 = {4} from rfl, Finset.sum_singleton, c2 4 (by decide),
      show fork.prob 4 = 1 from rfl, one_mul, ← hτ, show fork.out 4 = 2 from rfl, v2]
  have cz : 0 < (fork.tree m.p₀ true).metricV m Vbar () (inner 0) :=
    zero_lt_one.trans_le (Hierarchy.one_le_metricV (tree_lawful fork_ok.1 _ true).1
      (tree_sound fork_ok.1 hp true) hp.le hV () _)
  -- the powerlessness
  have l0 : (fork.tree m.p₀ false).metricVL m Vbar VLbar start = (1 + τ * τ * (B + v)) ^
      (-(m.η / m.ζ)) * (stayExp m.ωr 1 + expFactor m.ωr 1 * stayExp m.ωr 1) +
        expFactor m.ωr 1 * expFactor m.ωr 1 * VLbar (outer 2) := by
    rw [metricVL_tree fork_ok.1 false hξ hp hV, (lowCount_eqs fork_ok.1 _ _ _ _).1, cx, ha2, hδ2]
    rfl
  have l1 : (fork.tree m.p₀ true).metricVL m Vbar VLbar start =
      (fork.tree m.p₀ true).metricV m Vbar () (inner 0) ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 +
        expFactor m.ωr 1 * ((1 + τ * v) ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 +
          expFactor m.ωr 1 * VLbar (outer 2)) := by
    obtain ⟨-, e1, e2, e3⟩ := lowCount_eqs (p₀ := m.p₀) fork_ok.1
      (fun s => (fork.tree m.p₀ true).metricV m Vbar () s ^ (-(m.η / m.ζ))) (stayExp m.ωr)
        (expFactor m.ωr) VLbar
    rw [metricVL_tree fork_ok.1 true hξ hp hV, e1, e2 0 (by decide),
      show fork.go 0 = 2 from rfl, e2 2 (by decide), cm, show fork.go 2 = 4 from rfl,
      e3 4 (by decide)]
    rfl
  -- the comparison
  have hz := Real.rpow_pos_of_pos cz (-(m.η / m.ζ))
  have hx : 0 < (1 + τ * τ * (B + v)) ^ (-(m.η / m.ζ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hw := hL (outer 2)
  have hlt : (fork.tree m.p₀ false).metricVL m Vbar VLbar start <
      (fork.tree m.p₀ true).metricVL m Vbar VLbar start := by
    rw [l0, l1]
    have g1 := mul_lt_mul_of_pos_right hB1 ha
    have g2 := mul_pos hz ha
    nlinarith
  have hpos : 0 < (fork.tree m.p₀ false).metricVL m Vbar VLbar start := by
    rw [l0]
    positivity
  unfold Hierarchy.metricL levelL
  have hlog := Real.logb_lt_logb one_lt_two hpos hlt
  have hη' : 0 < 1 / m.η := one_div_pos.2 hη
  nlinarith

end TwoTab

end SafeAgents
