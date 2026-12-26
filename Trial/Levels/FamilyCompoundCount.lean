import Trial.Levels.FamilyCompound
import Trial.Levels.FamilyCountValue
import SafeAgents.Power.CompoundMetric

/-!
# The metric on a hierarchy of refinements as values of families (plan task 6.1)

The candidate metric on a hierarchy (`SafeAgents/Power/CompoundMetric.lean`) is made of two linear
systems on the situations. Both are read model by model, so both are values of a family with the
links and the rule of `FamilyCompound.lean`:

* **The count** (`Hierarchy.count_eq_value`): `V_h(s)` is the value of the family of the counts
  (`countFamily`, `FamilyCountValue.lean`) at the head of `s`, the finest model with its state. The
  counting at a hand-over is the mean of the counts of the entry states.
* **The later levels** (`Hierarchy.lowCount_eq_value`): so is the discounted powerlessness `V_L`,
  if the powerlessness of a situation depends only on its head. For the metric it does, because it
  is computed from the counts: the payments of the second family are read from the values of the
  first (`Hierarchy.metricV_eq_value`, `Hierarchy.metricVL_eq_value`).

**What follows for the hierarchy**: the count and the later levels depend only on the finest model
and its state, and not on the states of the coarser models on the chain
(`Hierarchy.count_eq_of_head`, `Hierarchy.metricVL_eq_of_head`). So a value per place of the family
is enough, instead of one per chain. For sound data the hand-overs are probabilities
(`Hierarchy.passLink_entryProb`), so the bounds for families apply.
-/

namespace SafeAgents

variable {K D H A Ar ι : Type} {St : ι → Type}

/-- **What the later levels of the metric read from one model**: at a state that is not terminal the
payment is the powerlessness there times the weight of the stay, and a move of duration `d` has the
weight of the move under the behaviour that aims at nothing times the robot's discount of `d`.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `low`: the powerlessness of each state, `2^(−η P)` in the note
* `tw`: the weight of a stay of a given duration, `(1 − e^(−ω_r d))/ω_r` in the note
* `discR`: the robot's discount of a duration, `e^(−ω_r d)` in the note

The result is a reading in the sense of `PartModel`. -/
noncomputable def WayModel.lowPart {X : Type} [Field K] (M : WayModel K D H A Ar X) (low : X → K)
    (tw discR : D → K) : PartModel K K X where
  exit := M.terminal
  pay x := low x * Meas.expect (M.moveLaw x) fun m => tw m.1
  kern x := Meas.bind (M.moveLaw x) fun m => discR m.1 • Meas.pure m.2

namespace Hierarchy

section Field

variable [Field K] {Hy : Hierarchy K D H A Ar ι St}

/-! ## The count -/

/-- the moves of the count lower the rank of the hierarchy.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `Hy`, `hw`: the hierarchy, and that the waypoints of settled chains lower its rank
* `term`, `p₀`, `disc`, `h`: as in `WayModel.countPart`

The result is `MovesLower` for the reading of the count. -/
theorem countPart_movesLower (hw : Hy.WayLaw) (term : K → K → K) (p₀ : K) (disc : D → K) (h : H) :
    Hy.MovesLower fun i => (Hy.model i).countPart term p₀ disc h := by
  intro i x up hs hx y hy
  have hy' : y ∈ (∑ w ∈ (Hy.model i).ways h x,
      (Hy.model i).wayTerm term p₀ disc h x w • Meas.pure w.2 : Meas K (St i)).support := by
    simpa [WayModel.countPart, WayModel.countKern, hx] using hy
  obtain ⟨w, hw', hyw⟩ := Finsupp.mem_support_finsetSum y hy'
  have h1 : y ∈ ({w.2} : Finset (St i)) :=
    Finsupp.support_single_subset (Finsupp.support_smul hyw)
  rw [Finset.mem_singleton] at h1
  subst h1
  exact hw i x up hs hx h w hw'

/-- the count on the situations is read model by model.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `Hy`, `hh`, `hw`: the hierarchy, whose hand-overs and moves lower the rank
* `term`, `p₀`, `disc`, `h`: as in `WayModel.countPart`
* `Vbar`: the continuation counts at the edge

The result is `ReadBy` for the count, with the reading `WayModel.countPart` of each model. -/
theorem count_readBy (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) :
    Hy.ReadBy (fun i => (Hy.model i).countPart term p₀ disc h) (Vbar h)
      (Hy.count term p₀ disc Vbar h) where
  hand _ _ _ _ hμ := Hy.count_hand hh hw term p₀ disc Vbar h hμ
  edge _ hs ht := Hy.count_edge term p₀ disc Vbar h hs ht
  move i _ up _ hs hx := (Hy.count_move hh hw term p₀ disc Vbar h hs hx).trans
    (congrArg (1 + ·) ((Hy.model i).expect_countKern term p₀ disc h hx
      fun y => Hy.count term p₀ disc Vbar h ((⟨i, y⟩ : Σ i, St i) :: up)).symm)

/-- **The count of a hierarchy is the value of a family of models**, at the head of the chain. The
links are the hand-overs of the hierarchy, and the inputs are the continuation counts at the exits
of the root.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `Hy`, `ht`: the hierarchy, with the laws of a tree
* `hh`, `hw`: its hand-overs and moves lower the rank
* `term`, `p₀`, `disc`, `h`: as in `WayModel.countPart`
* `Vbar`: the continuation counts at the edge
* `p`: the finest model and its state
* `up`, `hu`: the chain above it, as in a situation (`above_of_isSit`)

The result is `V_h(p :: up) = value p`. -/
theorem count_eq_value (ht : Hy.IsTree) (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : K → K → K)
    (p₀ : K) (disc : D → K) (Vbar : H → Sit ι St → K) (h : H) (p : Place ι St) {up : Sit ι St}
    (hu : Hy.Above p.1 up) :
    Hy.count term p₀ disc Vbar h (p :: up) =
      (countFamily Hy.model Hy.passLink term (fun _ => p₀) disc h).value Hy.passOn
        (fun p => Vbar h [p]) p :=
  (count_readBy hh hw term p₀ disc Vbar h).eq_value ht hh (fun _ _ => rfl)
    (countPart_movesLower hw term p₀ disc h) p hu

/-- **The count depends only on the finest model and its state**: the states of the coarser models
on the chain do not matter.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`, `ht`, `hh`, `hw`, `term`, `p₀`, `disc`,
  `Vbar`, `h`, `p`: as in `count_eq_value`
* `up`, `up'`, `hs`, `hs'`: two chains that make `p` a situation

The result is the equation of the two counts. -/
theorem count_eq_of_head (ht : Hy.IsTree) (hh : Hy.HandLaw) (hw : Hy.WayLaw) (term : K → K → K)
    (p₀ : K) (disc : D → K) (Vbar : H → Sit ι St → K) (h : H) {p : Place ι St} {up up' : Sit ι St}
    (hs : Hy.IsSit (p :: up)) (hs' : Hy.IsSit (p :: up')) :
    Hy.count term p₀ disc Vbar h (p :: up) = Hy.count term p₀ disc Vbar h (p :: up') := by
  rw [count_eq_value ht hh hw term p₀ disc Vbar h p (above_of_isSit ht up p hs),
    count_eq_value ht hh hw term p₀ disc Vbar h p (above_of_isSit ht up' p hs')]

/-! ## The later levels -/

/-- the moves of the later levels lower the rank of the hierarchy.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `Hy`, `hf`: the hierarchy, and that the moves under the behaviour that aims at nothing lower its
  rank
* `low`, `tw`, `discR`: as in `WayModel.lowPart`, `low` for all places

The result is `MovesLower` for the reading of the later levels. -/
theorem lowPart_movesLower (hf : Hy.FlowLaw) (low : Place ι St → K) (tw discR : D → K) :
    Hy.MovesLower fun i => (Hy.model i).lowPart (fun x => low ⟨i, x⟩) tw discR := by
  intro i x up hs hx y hy
  obtain ⟨m, hm, hym⟩ := Finsupp.mem_support_finsetSum y hy
  have h1 : y ∈ ({m.2} : Finset (St i)) :=
    Finsupp.support_single_subset (Finsupp.support_smul (Finsupp.support_smul hym))
  rw [Finset.mem_singleton] at h1
  subst h1
  exact hf i x up hs hx m hm

/-- the powerlessness count on the situations is read model by model, if the powerlessness of a
situation depends only on its head.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `Hy`, `hh`, `hf`: the hierarchy, whose hand-overs and moves lower the rank
* `low`, `lowAt`, `hl`: the powerlessness of the situations and of the places, which agree
* `tw`, `discR`, `VLbar`: as in `Hierarchy.lowCount`

The result is `ReadBy` for the powerlessness count. -/
theorem lowCount_readBy (hh : Hy.HandLaw) (hf : Hy.FlowLaw) {low : Sit ι St → K}
    {lowAt : Place ι St → K} (hl : ∀ (p : Place ι St) up, Hy.Above p.1 up → low (p :: up) = lowAt p)
    (tw discR : D → K) (VLbar : Sit ι St → K) :
    Hy.ReadBy (fun i => (Hy.model i).lowPart (fun x => lowAt ⟨i, x⟩) tw discR) VLbar
      (Hy.lowCount low tw discR VLbar) where
  hand _ _ _ _ hμ := Hy.lowCount_hand hh hf low tw discR VLbar hμ
  edge _ hs ht := Hy.lowCount_edge low tw discR VLbar hs ht
  move i x up hu hs hx := by
    rw [Hy.lowCount_move hh hf low tw discR VLbar hs hx, hl ⟨i, x⟩ up hu]
    simp only [WayModel.lowPart]
    rw [Meas.expect_bind, Meas.expect_add_fun, expect_mul_left]
    refine congrArg₂ (· + ·) rfl (Meas.expect_congr fun m _ => ?_)
    rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

/-- **The powerlessness count of a hierarchy is the value of a family of models**, at the head of
the chain, if the powerlessness of a situation depends only on its head.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `Hy`, `ht`, `hh`, `hf`: the hierarchy, a tree, whose hand-overs and moves lower the rank
* `low`, `lowAt`, `hl`, `tw`, `discR`, `VLbar`: as in `lowCount_readBy`
* `p`, `up`, `hu`: the finest model with its state, and the chain above it

The result is `V_L(p :: up) = value p`. -/
theorem lowCount_eq_value (ht : Hy.IsTree) (hh : Hy.HandLaw) (hf : Hy.FlowLaw)
    {low : Sit ι St → K} {lowAt : Place ι St → K}
    (hl : ∀ (p : Place ι St) up, Hy.Above p.1 up → low (p :: up) = lowAt p) (tw discR : D → K)
    (VLbar : Sit ι St → K) (p : Place ι St) {up : Sit ι St} (hu : Hy.Above p.1 up) :
    Hy.lowCount low tw discR VLbar (p :: up) =
      (Hy.family fun i => (Hy.model i).lowPart (fun x => lowAt ⟨i, x⟩) tw discR).value Hy.passOn
        (fun p => VLbar [p]) p :=
  (lowCount_readBy hh hf hl tw discR VLbar).eq_value ht hh (fun _ _ => rfl)
    (lowPart_movesLower hf lowAt tw discR) p hu

/-- **For sound data the hand-overs of a hierarchy are probabilities**, as the bounds and the test
of well-posedness for families ask.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `Hierarchy` (implicit)
* `[LinearOrder K]`: the order of the scalars
* `Hy`, `hs`: the hierarchy, with sound data
* `i`, `j`: the two models

The result is `EntryProb` for the link from `i` to `j`. -/
theorem passLink_entryProb [LinearOrder K] (hs : Hy.Sound) (i j : ι) :
    (Hy.passLink i j).EntryProb := by
  classical
  intro x ε hε
  have hε' : Hy.passTo i j x = some ε := hε
  unfold passTo at hε'
  cases hx : (Hy.model i).terminal x with
  | true =>
    by_cases e : Hy.parent i = j
    · subst e
      have h1 : Hy.exit i x = ε := by simpa [hx] using hε'
      exact h1 ▸ hs.exit_prob i x hx
    · simp [hx, e] at hε'
  | false =>
    cases he : Hy.enter i x with
    | none => simp [hx, he] at hε'
    | some cμ =>
      obtain ⟨c, μ⟩ := cμ
      by_cases e : c = j
      · subst e
        have h1 : μ = ε := by simpa [hx, he] using hε'
        exact h1 ▸ hs.enter_prob i x _ he
      · simp [hx, he, e] at hε'

end Field

/-! ## The metric -/

section Metric

variable {Hy : Hierarchy ℝ ℝ H A Ar ι St} (m : MetricPar)

/-- the counts `V_h` of the metric at the places of the family.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `m`: the parameters of the metric
* `Vbar`: the continuation counts at the edge
* `h`: the human

The result is the value of the family of the counts, a function on the places. -/
noncomputable def placeV (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar) (Vbar : H → Sit ι St → ℝ)
    (h : H) : Place ι St → ℝ :=
  (countFamily Hy.model Hy.passLink (termReal m.ζ) (fun _ => m.p₀)
    (expFactor m.ωH) h).value Hy.passOn
    fun p => Vbar h [p]

/-- the powerlessness of a place, `2^(−η P)`, computed from the counts at the place.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`, `m`, `Vbar`: as in `placeV`
* `p`: the place

The result is a real. -/
noncomputable def placeLow [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St) (m : MetricPar)
    (Vbar : H → Sit ι St → ℝ) (p : Place ι St) : ℝ :=
  (2 : ℝ) ^ (-(m.η * levelP m.ξ Hy.humans fun h => levelI m.ζ (Hy.placeV m Vbar h p)))

/-- **The counts of the metric are values of a family.**

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `ht`, `hh`, `hw`: the hierarchy, a tree, whose hand-overs and waypoints lower the rank
* `m`, `Vbar`, `h`: as in `placeV`
* `p`, `up`, `hu`: the finest model with its state, and the chain above it

The result is `V_h(p :: up) = placeV p`. -/
theorem metricV_eq_value (ht : Hy.IsTree) (hh : Hy.HandLaw) (hw : Hy.WayLaw)
    (Vbar : H → Sit ι St → ℝ) (h : H) (p : Place ι St) {up : Sit ι St} (hu : Hy.Above p.1 up) :
    Hy.metricV m Vbar h (p :: up) = Hy.placeV m Vbar h p :=
  count_eq_value ht hh hw _ _ _ Vbar h p hu

/-- **The powerlessness over time of the metric is the value of a second family**, whose payments
are read from the values of the first.

* `H`, `A`, `Ar`, `ι`, `St`, `Hy`, `ht`, `hh`, `hw`, `m`, `Vbar`, `p`, `up`, `hu`: as in
  `metricV_eq_value`
* `[Fintype H]`: finitely many players
* `hf`: the moves under the behaviour that aims at nothing lower the rank
* `VLbar`: the continuation powerlessness at the edge

The result is `V_L(p :: up) = value p`. -/
theorem metricVL_eq_value [Fintype H] (ht : Hy.IsTree) (hh : Hy.HandLaw) (hw : Hy.WayLaw)
    (hf : Hy.FlowLaw) (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) (p : Place ι St)
    {up : Sit ι St} (hu : Hy.Above p.1 up) :
    Hy.metricVL m Vbar VLbar (p :: up) =
      (Hy.family fun i => (Hy.model i).lowPart (fun x => Hy.placeLow m Vbar ⟨i, x⟩) (stayExp m.ωr)
        (expFactor m.ωr)).value Hy.passOn (fun p => VLbar [p]) p :=
  lowCount_eq_value ht hh hf (lowAt := Hy.placeLow m Vbar) (fun p up hu => by
    simp only [metricLow, metricP, metricI, placeLow, metricV_eq_value m ht hh hw Vbar _ p hu])
    _ _ VLbar p hu

/-- **The metric depends only on the finest model and its state.**

* `H`, `A`, `Ar`, `ι`, `St`, `[Fintype H]`, `Hy`, `ht`, `hh`, `hw`, `hf`, `m`, `Vbar`, `VLbar`: as
  in `metricVL_eq_value`
* `p`: the finest model and its state (implicit)
* `up`, `up'`, `hs`, `hs'`: two chains that make `p` a situation

The result is the equation of the two values of `V_L`, and so of the level `L`. -/
theorem metricVL_eq_of_head [Fintype H] (ht : Hy.IsTree) (hh : Hy.HandLaw) (hw : Hy.WayLaw)
    (hf : Hy.FlowLaw) (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) {p : Place ι St}
    {up up' : Sit ι St} (hs : Hy.IsSit (p :: up)) (hs' : Hy.IsSit (p :: up')) :
    Hy.metricVL m Vbar VLbar (p :: up) = Hy.metricVL m Vbar VLbar (p :: up') := by
  rw [metricVL_eq_value m ht hh hw hf Vbar VLbar p (above_of_isSit ht up p hs),
    metricVL_eq_value m ht hh hw hf Vbar VLbar p (above_of_isSit ht up' p hs')]

end Metric

end Hierarchy

end SafeAgents
