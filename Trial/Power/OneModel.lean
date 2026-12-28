import SafeAgents.Power.CompoundGoals
import SafeAgents.Power.CompoundMetric
import SafeAgents.Power.CompoundSingle
import SafeAgents.Power.CompoundSplit
import SafeAgents.Power.WholeCountData
import SafeAgents.Power.WholeLowCut

/-!
# Every hierarchy is one model

For the metric of `SafeAgents/Power/CompoundMetric.lean`; specification:
`notes/hierarchy-metric.md`, Section 4. One model is the simplest hierarchy. Conversely, a hierarchy
can be read as one model (`Hierarchy.asOne`):

* **Its states** are pairs of situations: the one in which the last move landed, before the
  hand-overs, and the settled one after them. The first one is needed because the weight of a
  waypoint reads the state in which the finest model landed.
* **Its actions** are the actions with the model in which they are taken, because each model has its
  own weights of the actions.
* **The hand-overs** go into the weights and into the chances: a waypoint `(a, x′, s′)` has the
  weight `Ψ_h(a) Ψ(x′) R(s′ | x′)`, and each law gets the factor `R(s′ | x′)`.

Results:

* the one model has the rank law and sound data if the hierarchy has them (`asOne_rankLaw`,
  `asOne_sound`);
* it has the same counts at every settled situation, for every term that a split in proportion
  leaves alone (`asOne_count`);
* **it has the same metric** (`asOne_metric`): `V_h`, `P`, `V_L`, `L`, the values of the robot's
  actions and its rule, in both forms;
* **the count of a hierarchy is a sum over its goals** (`metricV_eq_sum_goals`): a goal is a finite
  sequence of waypoints, its volume is the product of their volumes (`asOne_wayW`), its capability
  the product of their discounted chances (`asOne_aimQ`).

So each theorem on the metric of single models holds for hierarchies, too.
-/

namespace SafeAgents

namespace Hierarchy

variable {D H A Ar ι : Type} {St : ι → Type}

open Classical in
/-- **The state of a model at the front of a situation**, if the finest model is this one.

* `ι`, `St`: as in `Hierarchy` (implicit)
* `i`: the model
* `t`: the situation

The result is a state of `i`, or `none`. -/
noncomputable def front (i : ι) (t : Sit ι St) : Option (St i) :=
  if h : ∃ x : St i, t.head? = some ⟨i, x⟩ then some h.choose else none

/-- The state at the front of a situation is its first state.

* `ι`, `St`: as in `Hierarchy` (implicit)
* `i`, `x`, `up`: the situation

The result is an equality. -/
theorem front_cons (i : ι) (x : St i) (up : Sit ι St) :
    front i ((⟨i, x⟩ : Σ i, St i) :: up) = some x := by
  have h : ∃ x' : St i, ((⟨i, x⟩ : Σ i, St i) :: up).head? = some ⟨i, x'⟩ := ⟨x, rfl⟩
  have h1 : some (⟨i, x⟩ : Σ i, St i) = some ⟨i, h.choose⟩ := h.choose_spec
  have h2 := eq_of_heq (Sigma.mk.inj (Option.some.inj h1)).2
  unfold front
  exact (dite_eq_left h).trans (congrArg some h2.symm)

/-- **Where a move ends**: the wait, the situation in which the finest model lands, and the settled
situation after the hand-overs.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `i`, `up`: the finest model and the chain above it
* `μ`: the law of the wait and the landing in the finest model

The result is a law. -/
noncomputable def landing (Hy : Hierarchy ℝ D H A Ar ι St) (i : ι) (up : Sit ι St)
    (μ : Meas ℝ (D × St i)) : Meas ℝ (D × (Sit ι St × Sit ι St)) :=
  Meas.bind μ fun m => Meas.map (fun s' => (m.1, ((⟨i, m.2⟩ : Σ i, St i) :: up, s')))
    (Hy.settle ((⟨i, m.2⟩ : Σ i, St i) :: up))

/-- The mean over where a move ends is the mean over the landings of the mean over the hand-overs.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `i`, `up`, `μ`: as in `landing`
* `f`: a function of the wait and the end

The result is an equality. -/
theorem expect_landing (Hy : Hierarchy ℝ D H A Ar ι St) (i : ι) (up : Sit ι St)
    (μ : Meas ℝ (D × St i)) (f : D × (Sit ι St × Sit ι St) → ℝ) :
    Meas.expect (Hy.landing i up μ) f = Meas.expect μ fun m =>
      Meas.expect (Hy.settle ((⟨i, m.2⟩ : Σ i, St i) :: up)) fun s' =>
        f (m.1, ((⟨i, m.2⟩ : Σ i, St i) :: up, s')) := by
  rw [landing, Meas.expect_bind]
  simp only [Meas.expect_map]

open Classical in
/-- **A hierarchy as one model.** Its states are pairs: the situation in which the last move landed,
and the settled situation after the hand-overs. States with an unsettled second part do not occur;
the model ends there.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy

The result is a model with the actions `ι × A`. -/
noncomputable def asOne (Hy : Hierarchy ℝ D H A Ar ι St) :
    WayModel ℝ D H (ι × A) Ar (Sit ι St × Sit ι St) where
  terminal z := (Hy.hand z.2).isSome || Hy.atEdge z.2
  stateW z := (match z.1 with
      | [] => 1
      | ix :: _ => (Hy.model ix.1).stateW ix.2) *
    if Hy.settle z.1 z.2 = 0 then 1 else Hy.settle z.1 z.2
  actW h a := (Hy.model a.1).actW h a.2
  ways h z := match z.2 with
    | [] => ∅
    | ix :: up => ((Hy.model ix.1).ways h ix.2).biUnion fun y =>
      (Hy.settle ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)).support.image fun s' =>
        (y.1.map (Prod.mk ix.1), ((⟨ix.1, y.2⟩ : Σ i, St i) :: up, s'))
  aimLaw h z y := match z.2 with
    | [] => 0
    | ix :: _ => (front ix.1 y.2.1).elim 0 fun x' =>
      Hy.settle y.2.1 y.2.2 • (Hy.model ix.1).aimLaw h ix.2 (y.1.map Prod.snd, x')
  moveLaw z := match z.2 with
    | [] => 0
    | ix :: up => Hy.landing ix.1 up ((Hy.model ix.1).moveLaw ix.2)
  robotMenu z := match z.2 with
    | [] => ∅
    | ix :: _ => (Hy.model ix.1).robotMenu ix.2
  moveLawOf z a := match z.2 with
    | [] => 0
    | ix :: up => Hy.landing ix.1 up ((Hy.model ix.1).moveLawOf ix.2 a)
  rank z := Hy.rank z.2

/-- Where the one model goes on, the situation is settled and not at the edge.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `z`: the state (implicit)

The result is an equivalence. -/
theorem asOne_terminal {Hy : Hierarchy ℝ D H A Ar ι St} {z : Sit ι St × Sit ι St} :
    Hy.asOne.terminal z = false ↔ Hy.hand z.2 = none ∧ Hy.atEdge z.2 = false := by
  show ((Hy.hand z.2).isSome || Hy.atEdge z.2) = false ↔ _
  rw [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

open Classical in
/-- **The waypoints of the one model**: the person's own action, the landing, and a settled
situation to which the hand-overs can lead.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `h`: the person
* `t`, `ix`, `up`: the state
* `y`: a waypoint (implicit)

The result is an equivalence. -/
theorem mem_asOne_ways (Hy : Hierarchy ℝ D H A Ar ι St) (h : H) (t : Sit ι St) (ix : Σ i, St i)
    (up : Sit ι St) {y : Option (ι × A) × (Sit ι St × Sit ι St)} :
    y ∈ Hy.asOne.ways h (t, ix :: up) ↔ ∃ w ∈ (Hy.model ix.1).ways h ix.2,
      ∃ s' ∈ (Hy.settle ((⟨ix.1, w.2⟩ : Σ i, St i) :: up)).support,
        (w.1.map (Prod.mk ix.1), ((⟨ix.1, w.2⟩ : Σ i, St i) :: up, s')) = y := by
  show y ∈ Finset.biUnion _ _ ↔ _
  simp only [Finset.mem_biUnion, Finset.mem_image]

/-- **A sum over the waypoints of the one model** is a double sum: over the waypoints of the finest
model and over the settled situations after the hand-overs.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `h`: the person
* `t`, `ix`, `up`: the state
* `f`: the function that is summed

The result is an equality. -/
theorem sum_asOne_ways (Hy : Hierarchy ℝ D H A Ar ι St) (h : H) (t : Sit ι St) (ix : Σ i, St i)
    (up : Sit ι St) (f : Option (ι × A) × (Sit ι St × Sit ι St) → ℝ) :
    ∑ y ∈ Hy.asOne.ways h (t, ix :: up), f y = ∑ w ∈ (Hy.model ix.1).ways h ix.2,
      ∑ s' ∈ (Hy.settle ((⟨ix.1, w.2⟩ : Σ i, St i) :: up)).support,
        f (w.1.map (Prod.mk ix.1), ((⟨ix.1, w.2⟩ : Σ i, St i) :: up, s')) := by
  classical
  have hinj : Function.Injective (Option.map (Prod.mk ix.1) : Option A → Option (ι × A)) :=
    Option.map_injective fun a b hab => (Prod.mk.inj hab).2
  show ∑ y ∈ Finset.biUnion _ _, f y = _
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_image fun a _ b _ hab => (Prod.mk.inj (Prod.mk.inj hab).2).2]
  · intro w _ w' _ hne
    refine Finset.disjoint_left.2 fun y hy hy' => hne ?_
    obtain ⟨s₁, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨s₂, -, e⟩ := Finset.mem_image.1 hy'
    have e1 := Prod.mk.inj e
    have e2 := (List.cons.inj (Prod.mk.inj e1.2).1).1
    exact Prod.ext (hinj e1.1).symm (eq_of_heq (Sigma.mk.inj e2).2).symm

variable {Hy : Hierarchy ℝ D H A Ar ι St}

/-- **The weight of a waypoint of the one model** is `Ψ_h(a) Ψ(x′) R(s′ | x′)`.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `h`: the person
* `i`, `up`: the finest model and the chain above it
* `w`: a waypoint of the finest model
* `s'`, `hs'`: a settled situation to which the hand-overs can lead (the first one implicit)

The result is an equality. -/
theorem asOne_wayW (h : H) (i : ι) (up : Sit ι St) (w : Option A × St i) {s' : Sit ι St}
    (hs' : s' ∈ (Hy.settle ((⟨i, w.2⟩ : Σ i, St i) :: up)).support) :
    Hy.asOne.wayW h (w.1.map (Prod.mk i), ((⟨i, w.2⟩ : Σ i, St i) :: up, s')) =
      (Hy.model i).wayW h w * Hy.settle ((⟨i, w.2⟩ : Σ i, St i) :: up) s' := by
  have e1 : (w.1.map (Prod.mk i)).elim 1 (fun a : ι × A => (Hy.model a.1).actW h a.2) =
      w.1.elim 1 ((Hy.model i).actW h) := by
    cases w.1 <;> rfl
  show (w.1.map (Prod.mk i)).elim 1 (fun a : ι × A => (Hy.model a.1).actW h a.2) *
    ((Hy.model i).stateW w.2 * if Hy.settle ((⟨i, w.2⟩ : Σ i, St i) :: up) s' = 0 then 1
      else Hy.settle ((⟨i, w.2⟩ : Σ i, St i) :: up) s') = _
  rw [e1, ite_eq_right (Finsupp.mem_support_iff.1 hs'), ← mul_assoc]
  rfl

/-- **The discounted chance of a waypoint of the one model** is `q_h(y | x) R(s′ | x′)`.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `disc`: the discount of a wait
* `h`: the person
* `t`, `i`, `x`, `up`: the state
* `w`: a waypoint of the finest model
* `s'`: the settled situation after the hand-overs

The result is an equality. -/
theorem asOne_aimQ (disc : D → ℝ) (h : H) (t : Sit ι St) (i : ι) (x : St i) (up : Sit ι St)
    (w : Option A × St i) (s' : Sit ι St) :
    Hy.asOne.aimQ disc h (t, (⟨i, x⟩ : Σ i, St i) :: up)
      (w.1.map (Prod.mk i), ((⟨i, w.2⟩ : Σ i, St i) :: up, s')) =
        (Hy.model i).aimQ disc h x w * Hy.settle ((⟨i, w.2⟩ : Σ i, St i) :: up) s' := by
  have e1 : (w.1.map (Prod.mk i)).map Prod.snd = w.1 := by cases w.1 <;> rfl
  show Meas.expect ((front i ((⟨i, w.2⟩ : Σ i, St i) :: up)).elim 0 fun x' =>
    Hy.settle ((⟨i, w.2⟩ : Σ i, St i) :: up) s' • (Hy.model i).aimLaw h x
      ((w.1.map (Prod.mk i)).map Prod.snd, x')) disc = _
  rw [front_cons, e1]
  show Meas.expect (_ • _) disc = _
  rw [Meas.expect_smul, smul_eq_mul, mul_comm]
  rfl

/-- **The one model has the rank law**: a waypoint has a lower rank.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful

The result is the rank law. -/
theorem asOne_rankLaw (hl : Hy.Lawful) : Hy.asOne.RankLaw := by
  rintro ⟨t, s⟩ hz h y hy
  obtain ⟨hh, he⟩ := asOne_terminal.1 hz
  cases s with
  | nil => simp [atEdge] at he
  | cons ix up =>
    obtain ⟨w, hw, s', hs', rfl⟩ := (Hy.mem_asOne_ways h t ix up).1 hy
    exact (Hy.settle_rank_le hl.hand _ hs').trans_lt (hl.way ix.1 ix.2 up hh he h w hw)

/-- What the end of a move can be: a landing that the move can have, and a settled situation to
which the hand-overs can lead.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `i`, `up`, `μ`: as in `landing` (implicit)
* `m`, `hm`: an end that the law charges (the first one implicit)

The result is the existence of the landing. -/
theorem of_mem_landing {i : ι} {up : Sit ι St} {μ : Meas ℝ (D × St i)}
    {m : D × (Sit ι St × Sit ι St)} (hm : m ∈ (Hy.landing i up μ).support) :
    ∃ n ∈ μ.support, ∃ s' ∈ (Hy.settle ((⟨i, n.2⟩ : Σ i, St i) :: up)).support,
      (n.1, ((⟨i, n.2⟩ : Σ i, St i) :: up, s')) = m := by
  obtain ⟨n, hn, h1⟩ := WholeLow.exists_of_mem_support_bind hm
  obtain ⟨s', hs', h2⟩ := WholeLow.exists_of_mem_support_map h1
  exact ⟨n, hn, s', hs', h2⟩

/-- **The one model has the flow law**: every move lowers the rank.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hf`: it is lawful and has the flow law
* `z`, `hz`: a state where the one model goes on
* `m`, `hm`: an end of the move from there

The result is an inequality. -/
theorem asOne_flow (hl : Hy.Lawful) (hf : Hy.FlowLaw) (z : Sit ι St × Sit ι St)
    (hz : Hy.asOne.terminal z = false) (m : D × (Sit ι St × Sit ι St))
    (hm : m ∈ (Hy.asOne.moveLaw z).support) : Hy.asOne.rank m.2 < Hy.asOne.rank z := by
  obtain ⟨t, s⟩ := z
  obtain ⟨hh, he⟩ := asOne_terminal.1 hz
  cases s with
  | nil => simp [atEdge] at he
  | cons ix up =>
    obtain ⟨n, hn, s', hs', rfl⟩ := of_mem_landing (i := ix.1) hm
    exact (Hy.settle_rank_le hl.hand _ hs').trans_lt (hf ix.1 ix.2 up hh he n hn)

/-- **The one model has sound data.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hs`: it is lawful and sound

The result is that the one model is sound. -/
theorem asOne_sound (hl : Hy.Lawful) (hs : Hy.Sound) : Hy.asOne.Sound := by
  have hset : ∀ s, Meas.IsProb (Hy.settle s) := settle_isProb hl.hand hs
  have h0 : ∀ s s', 0 ≤ Hy.settle s s' := fun s => (Meas.nonNeg_iff _).1 (hset s).1
  have h1 : ∀ s s', Hy.settle s s' ≤ 1 := fun s s' => by
    by_cases hs' : s' ∈ (Hy.settle s).support
    · exact (Finset.single_le_sum (f := fun a => Hy.settle s a) (fun a _ => h0 s a) hs').trans_eq
        (hset s).2
    · rw [Finsupp.notMem_support_iff.1 hs']
      exact zero_le_one
  have hland : ∀ (i : ι) (up : Sit ι St) (μ : Meas ℝ (D × St i)), Meas.IsProb μ →
      Meas.IsProb (Hy.landing i up μ) := fun i up μ hμ => hμ.bind fun m _ => (hset _).map _
  refine ⟨fun z => mul_pos ?_ ?_, fun h a => (hs.model a.1).actW_pos h a.2, fun h z y => ?_,
    fun z hz => ?_, fun z hz => ?_, fun z hz a ha => ?_⟩
  · obtain ⟨t, s⟩ := z
    cases t with
    | nil => exact one_pos
    | cons ix up => exact (hs.model ix.1).stateW_pos ix.2
  · split_ifs with h2
    · exact one_pos
    · exact lt_of_le_of_ne (h0 _ _) (Ne.symm h2)
  · obtain ⟨t, s⟩ := z
    have hz : Meas.IsSubProb (0 : Meas ℝ D) := ⟨le_refl _, by simp [Meas.mass]⟩
    cases s with
    | nil => exact hz
    | cons ix up =>
      show Meas.IsSubProb ((front ix.1 y.2.1).elim 0 fun x' =>
        Hy.settle y.2.1 y.2.2 • (Hy.model ix.1).aimLaw h ix.2 (y.1.map Prod.snd, x'))
      cases front ix.1 y.2.1 with
      | none => exact hz
      | some x' =>
        have h3 := (hs.model ix.1).aim_sub h ix.2 (y.1.map Prod.snd, x')
        refine ⟨(Meas.nonNeg_iff _).2 fun a => mul_nonneg (h0 _ _) ((Meas.nonNeg_iff _).1 h3.1 a),
          ?_⟩
        show Meas.mass (Hy.settle y.2.1 y.2.2 • (Hy.model ix.1).aimLaw h ix.2
          (y.1.map Prod.snd, x')) ≤ 1
        rw [Meas.mass_eq_expect, Meas.expect_smul, ← Meas.mass_eq_expect, smul_eq_mul]
        exact (mul_le_mul_of_nonneg_left h3.2 (h0 _ _)).trans_eq (mul_one _) |>.trans (h1 _ _)
  · obtain ⟨t, s⟩ := z
    obtain ⟨-, he⟩ := asOne_terminal.1 hz
    cases s with
    | nil => simp [atEdge] at he
    | cons ix up => exact hland _ _ _ ((hs.model ix.1).move_prob ix.2 he)
  · obtain ⟨t, s⟩ := z
    obtain ⟨-, he⟩ := asOne_terminal.1 hz
    cases s with
    | nil => simp [atEdge] at he
    | cons ix up => exact (hs.model ix.1).menu_nonempty ix.2 he
  · obtain ⟨t, s⟩ := z
    obtain ⟨-, he⟩ := asOne_terminal.1 hz
    cases s with
    | nil => simp [atEdge] at he
    | cons ix up => exact hland _ _ _ ((hs.model ix.1).moveOf_prob ix.2 he a ha)

/-- **The one model has the same counts**, for every term that a split in proportion leaves alone.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hs`: it is lawful and sound
* `term`, `ht`: the term of a waypoint, which a split in proportion leaves alone (the first one
  implicit)
* `p₀`, `hp`: the yardstick, not negative (the first one implicit)
* `disc`, `hd`: the discount of a wait, not negative (the first one implicit)
* `Vbar`: the counts at the edge
* `h`: the person
* `t`: the last landing
* `s`, `hh`: a settled situation (the first one implicit)

The result is an equality. -/
theorem asOne_count (hl : Hy.Lawful) (hs : Hy.Sound) {term : ℝ → ℝ → ℝ} (ht : TermSplits term)
    {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) (Vbar : H → Sit ι St → ℝ) (h : H)
    (t : Sit ι St) {s : Sit ι St} (hh : Hy.hand s = none) :
    Hy.asOne.count term p₀ disc (fun h z => Vbar h z.2) h (t, s) =
      Hy.count term p₀ disc Vbar h s := by
  have key : (fun z : Sit ι St × Sit ι St => if (Hy.hand z.2).isSome then Vbar h z.2
      else Hy.count term p₀ disc Vbar h z.2) =
        Hy.asOne.count term p₀ disc (fun h z => Vbar h z.2) h := by
    refine WayModel.count_unique (asOne_rankLaw hl) term p₀ disc _ h _ (fun z hz => ?_)
      fun z hz => ?_
    · show (if (Hy.hand z.2).isSome then Vbar h z.2 else Hy.count term p₀ disc Vbar h z.2) = _
      split_ifs with h1
      · rfl
      · refine count_edge Hy term p₀ disc Vbar h (Option.not_isSome_iff_eq_none.1 h1) ?_
        have h2 : ((Hy.hand z.2).isSome || Hy.atEdge z.2) = true := hz
        simpa [h1] using h2
    · obtain ⟨t', s'⟩ := z
      obtain ⟨hh', he⟩ := asOne_terminal.1 hz
      cases s' with
      | nil => simp [atEdge] at he
      | cons ix up =>
        show (if (Hy.hand (ix :: up)).isSome then Vbar h (ix :: up)
          else Hy.count term p₀ disc Vbar h (ix :: up)) = _
        rw [show Hy.hand (ix :: up) = none from hh']
        rw [ite_eq_right (by simp), count_split hl hs ht hp hd Vbar h hh' he, sum_asOne_ways]
        congr 1
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun s'' hs'' => ?_
        have h3 : Hy.hand s'' = none := settle_settled hl.hand _ hs''
        rw [WayModel.wayTerm, asOne_wayW h ix.1 up w hs'', asOne_aimQ, mul_div_right_comm]
        congr 1
        show _ = if (Hy.hand s'').isSome then _ else _
        rw [h3]
        rfl
  rw [← key]
  show (if (Hy.hand s).isSome then _ else _) = _
  rw [hh]
  rfl

/-! ### The metric -/

/-- **The situation of the hierarchy that a state of the one model stands for**, for the hierarchy
that has the one model only.

* `ι`, `St`: as in `Hierarchy` (implicit)
* the argument: the situation of that hierarchy

The result is a situation. -/
def standsFor : Sit Unit (fun _ => Sit ι St × Sit ι St) → Sit ι St
  | [] => []
  | ix :: _ => ix.2.2

/-- **The one model has the same count of lacks**, if the lack at each situation is the same.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hs`, `hf`: it is lawful, sound and has the flow law
* `low`, `low'`, `hlow`: the lack at each situation, in both hierarchies the same (the first two
  implicit)
* `tw`, `discR`: the weight and the discount of a wait
* `VLbar`: the values at the edge
* `t`: the last landing
* `s`, `hh`: a settled situation (the first one implicit)

The result is an equality. -/
theorem asOne_lowCount (hl : Hy.Lawful) (hs : Hy.Sound) (hf : Hy.FlowLaw) {low : Sit ι St → ℝ}
    {low' : Sit Unit (fun _ => Sit ι St × Sit ι St) → ℝ}
    (hlow : ∀ t s, Hy.hand s = none → low' [⟨(), (t, s)⟩] = low s) (tw discR : D → ℝ)
    (VLbar : Sit ι St → ℝ) (t : Sit ι St) {s : Sit ι St} (hh : Hy.hand s = none) :
    (single Hy.asOne Hy.humans).lowCount low' tw discR (fun u => VLbar (standsFor u))
      [⟨(), (t, s)⟩] = Hy.lowCount low tw discR VLbar s := by
  have hset : ∀ s, Meas.mass (Hy.settle s) = 1 := fun s => (settle_isProb hl.hand hs s).2
  have hf1 := single_flowLaw (M := Hy.asOne) (asOne_flow hl hf) Hy.humans
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing t s with
  | _ n ih =>
    cases he : Hy.atEdge s with
    | true =>
      have h1 : (single Hy.asOne Hy.humans).atEdge [⟨(), (t, s)⟩] = true := by
        show ((Hy.hand s).isSome || Hy.atEdge s) = true
        rw [he, Bool.or_true]
      rw [lowCount_edge Hy low tw discR VLbar hh he, lowCount_edge _ low' tw discR _
        (single_hand_one _ _ _) h1]
      rfl
    | false =>
      cases s with
      | nil => simp [atEdge] at he
      | cons ix up =>
        have ht : Hy.asOne.terminal (t, ix :: up) = false := asOne_terminal.2 ⟨hh, he⟩
        rw [lowCount_handover Hy hl.hand hf low tw discR VLbar hh he,
          lowCount_move _ (single_handLaw _ _) hf1 low' tw discR _
            (ix := (⟨(), (t, ix :: up)⟩ : Σ _ : Unit, Sit ι St × Sit ι St)) (up := [])
              (single_hand_one _ _ _) ht, hlow t (ix :: up) hh]
        show Meas.expect (Hy.landing ix.1 up ((Hy.model ix.1).moveLaw ix.2)) _ = _
        refine (Meas.expect_congr (g := fun m => low (ix :: up) * tw m.1 + discR m.1 *
          Hy.lowCount low tw discR VLbar m.2.2) fun m hm => ?_).trans ?_
        · obtain ⟨k, hk, s', hs', rfl⟩ := of_mem_landing (i := ix.1) hm
          have h2 := ih _ (hn ▸ (Hy.settle_rank_le hl.hand _ hs').trans_lt
            (hf ix.1 ix.2 up hh he k hk)) ((⟨ix.1, k.2⟩ : Σ i, St i) :: up)
              (settle_settled hl.hand _ hs') rfl
          exact congrArg (fun v => low (ix :: up) * tw k.1 + discR k.1 * v) h2
        · rw [expect_landing]
          refine Meas.expect_congr fun k _ => ?_
          show Meas.expect _ (fun s' => low (ix :: up) * tw k.1 + discR k.1 *
            Hy.lowCount low tw discR VLbar s') = _
          rw [Meas.expect_add_fun, expect_const, hset, one_mul, expect_mul_left]

/-- **The one model has the same value after an action of the robot**, for a value that is the same
at the settled situations.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `v`, `v'`, `hv`: a value of the situations, in both hierarchies the same (the first two implicit)
* `a`: the action
* `t`: the last landing
* `s`: a situation

The result is an equality. -/
theorem asOne_afterLow (hl : Hy.Lawful) {v : Sit ι St → ℝ}
    {v' : Sit Unit (fun _ => Sit ι St × Sit ι St) → ℝ}
    (hv : ∀ t s, Hy.hand s = none → v' [⟨(), (t, s)⟩] = v s) (a : Ar) (t s : Sit ι St) :
    (single Hy.asOne Hy.humans).afterLow v' a [⟨(), (t, s)⟩] = Hy.afterLow v a s := by
  cases s with
  | nil => rfl
  | cons ix up =>
    show Meas.expect (Hy.landing ix.1 up ((Hy.model ix.1).moveLawOf ix.2 a)) (fun m =>
      Meas.expect ((single Hy.asOne Hy.humans).settle [⟨(), m.2⟩]) v') = _
    rw [expect_landing]
    refine Meas.expect_congr fun k _ => Meas.expect_congr fun s' hs' => ?_
    rw [settle_none _ (single_hand_one _ _ _), Meas.expect_pure]
    exact hv _ _ (settle_settled hl.hand _ hs')

/-- **The one model has the same value of an action with the move itself**, for a value and a lack
that are the same at the settled situations.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`, `hs`: it is lawful and sound
* `low`, `low'`, `hlow`: the lack at each situation, in both hierarchies the same (the first two
  implicit)
* `tw`, `discR`: the weight and the discount of a wait
* `v`, `v'`, `hv`: a value of the situations, in both hierarchies the same (the first two implicit)
* `a`: the action
* `t`: the last landing
* `s`, `hh`: a settled situation (the first one implicit)

The result is an equality. -/
theorem asOne_actLow (hl : Hy.Lawful) (hs : Hy.Sound) {low : Sit ι St → ℝ}
    {low' : Sit Unit (fun _ => Sit ι St × Sit ι St) → ℝ}
    (hlow : ∀ t s, Hy.hand s = none → low' [⟨(), (t, s)⟩] = low s) (tw discR : D → ℝ)
    {v : Sit ι St → ℝ} {v' : Sit Unit (fun _ => Sit ι St × Sit ι St) → ℝ}
    (hv : ∀ t s, Hy.hand s = none → v' [⟨(), (t, s)⟩] = v s) (a : Ar) (t : Sit ι St)
    {s : Sit ι St} (hh : Hy.hand s = none) :
    (single Hy.asOne Hy.humans).actLow low' tw discR v' a [⟨(), (t, s)⟩] =
      Hy.actLow low tw discR v a s := by
  cases s with
  | nil => rfl
  | cons ix up =>
    show Meas.expect (Hy.landing ix.1 up ((Hy.model ix.1).moveLawOf ix.2 a)) (fun m =>
      low' [⟨(), (t, ix :: up)⟩] * tw m.1 + discR m.1 *
        Meas.expect ((single Hy.asOne Hy.humans).settle [⟨(), m.2⟩]) v') = _
    rw [expect_landing, hlow t _ hh]
    refine Meas.expect_congr fun k _ => ?_
    refine (Meas.expect_congr (g := fun s' => low (ix :: up) * tw k.1 + discR k.1 * v s')
      fun s' hs' => ?_).trans ?_
    · rw [settle_none _ (single_hand_one _ _ _), Meas.expect_pure,
        hv _ _ (settle_settled hl.hand _ hs')]
    · rw [Meas.expect_add_fun, expect_const, (settle_isProb hl.hand hs _).2, one_mul,
        expect_mul_left]

section Metric

variable [Fintype H] {Hm : Hierarchy ℝ ℝ H A Ar ι St} {m : MetricPar}

/-- **Every hierarchy is one model**: the hierarchy that has the one model only has the same metric
at every settled situation, whatever the last landing was.

* `H`, `[Fintype H]`, `A`, `Ar`, `ι`, `St`, `Hm`, `m`: the hierarchy, with finitely many players,
  and the parameters of the metric (implicit)
* `hl`, `hs`, `hf`: the hierarchy is lawful, sound and has the flow law
* `hp`: the yardstick is not negative
* `Vbar`, `VLbar`: the counts and the powerlessness at the edge
* `t`: the last landing
* `s`, `hh`: a settled situation (the first one implicit)

The result is the equality of the counts `V_h`, the powers `I_h` and `P`, the powerlessness `V_L`,
the long-term power `L`, the values of the robot's actions and its rule, both without and with the
move itself. -/
theorem asOne_metric (hl : Hm.Lawful) (hs : Hm.Sound) (hf : Hm.FlowLaw) (hp : 0 ≤ m.p₀)
    (Vbar : H → Sit ι St → ℝ) (VLbar : Sit ι St → ℝ) (t : Sit ι St) {s : Sit ι St}
    (hh : Hm.hand s = none) :
    let O := single Hm.asOne Hm.humans
    let V' := singleBar fun h (z : Sit ι St × Sit ι St) => Vbar h z.2
    let L' := fun u : Sit Unit (fun _ => Sit ι St × Sit ι St) => VLbar (standsFor u)
    let s' : Sit Unit (fun _ => Sit ι St × Sit ι St) := [⟨(), (t, s)⟩]
    (∀ h, O.metricV m V' h s' = Hm.metricV m Vbar h s ∧
      O.metricI m V' h s' = Hm.metricI m Vbar h s) ∧
    O.metricP m V' s' = Hm.metricP m Vbar s ∧
    O.metricVL m V' L' s' = Hm.metricVL m Vbar VLbar s ∧
    O.metricL m V' L' s' = Hm.metricL m Vbar VLbar s ∧
    (∀ a, O.metricQ m V' L' s' a = Hm.metricQ m Vbar VLbar s a ∧
      O.metricPi m V' L' s' a = Hm.metricPi m Vbar VLbar s a) ∧
    ∀ a, O.metricQMove m V' L' s' a = Hm.metricQMove m Vbar VLbar s a ∧
      O.metricPiMove m V' L' s' a = Hm.metricPiMove m Vbar VLbar s a := by
  intro O V' L' s'
  have hV : ∀ h t s, Hm.hand s = none →
      O.metricV m V' h [⟨(), (t, s)⟩] = Hm.metricV m Vbar h s := fun h t s hh => by
    refine (single_count (asOne_rankLaw hl) Hm.humans _ _ _ _ h (t, s)).trans ?_
    exact asOne_count hl hs (termReal_splits m.ζ) hp (fun d => (expFactor_pos _ d).le) Vbar h t hh
  have hI : ∀ h t s, Hm.hand s = none →
      O.metricI m V' h [⟨(), (t, s)⟩] = Hm.metricI m Vbar h s := fun h t s hh => by
    rw [metricI, metricI, hV h t s hh]
  have hP : ∀ t s, Hm.hand s = none → O.metricP m V' [⟨(), (t, s)⟩] = Hm.metricP m Vbar s :=
    fun t s hh => by
      rw [metricP, metricP]
      exact congrArg _ (funext fun h => hI h t s hh)
  have hlow : ∀ t s, Hm.hand s = none →
      O.metricLow m V' [⟨(), (t, s)⟩] = Hm.metricLow m Vbar s := fun t s hh => by
    rw [metricLow, metricLow, hP t s hh]
  have hVL : ∀ t s, Hm.hand s = none →
      O.metricVL m V' L' [⟨(), (t, s)⟩] = Hm.metricVL m Vbar VLbar s := fun t s hh =>
    asOne_lowCount hl hs hf hlow _ _ VLbar t hh
  have hm : O.menuAt s' = Hm.menuAt s := by
    cases s <;> rfl
  have hQ : ∀ a, O.metricQ m V' L' s' a = Hm.metricQ m Vbar VLbar s a := fun a => by
    rw [metricQ, metricQ]
    exact congrArg _ (asOne_afterLow hl hVL a t s)
  have hQM : ∀ a, O.metricQMove m V' L' s' a = Hm.metricQMove m Vbar VLbar s a := fun a => by
    rw [metricQMove, metricQMove]
    exact congrArg _ (asOne_actLow hl hs hlow _ _ hVL a t hh)
  refine ⟨fun h => ⟨hV h t s hh, hI h t s hh⟩, hP t s hh, hVL t s hh, ?_, fun a => ⟨hQ a, ?_⟩,
    fun a => ⟨hQM a, ?_⟩⟩
  · rw [metricL, metricL, hVL t s hh]
  · rw [metricPi, metricPi, hm]
    exact congrArg (fun q => softRule (Hm.menuAt s) m.β q a) (funext hQ)
  · rw [metricPiMove, metricPiMove, hm]
    exact congrArg (fun q => softRule (Hm.menuAt s) m.β q a) (funext hQM)

omit [Fintype H] in
/-- **The count of a hierarchy is a sum over its goals**: `V_h(s) = ∑_g μ(g)^(1−ζ) C(g)^ζ`, where a
goal that ends at the edge counts with the count given there.

A goal is a finite sequence of waypoints `(a, x′, s′)`: the own action, the landing of the finest
model, and the settled situation after the hand-overs. Its volume and its capability are the
products of the volumes and of the discounted chances of its waypoints (`asOne_wayW`, `asOne_aimQ`).

* `H`, `A`, `Ar`, `ι`, `St`, `Hm`, `m`: the hierarchy and the parameters of the metric (implicit)
* `hl`, `hs`: the hierarchy is lawful and sound
* `hp`: the yardstick is not negative
* `Vbar`: the counts at the edge
* `h`: the person
* `t`: the last landing
* `s`, `hh`: a settled situation (the first one implicit)

The result is an equality. -/
theorem metricV_eq_sum_goals (hl : Hm.Lawful) (hs : Hm.Sound) (hp : 0 ≤ m.p₀)
    (Vbar : H → Sit ι St → ℝ) (h : H) (t : Sit ι St) {s : Sit ι St} (hh : Hm.hand s = none) :
    Hm.metricV m Vbar h s = ∑ g ∈ Hm.asOne.goals h (t, s),
      Hm.asOne.goalVol m.p₀ h g ^ (1 - m.ζ) *
        Hm.asOne.goalCap (expFactor m.ωH) h (t, s) g ^ m.ζ *
          Hm.asOne.endVal (fun z => Vbar h z.2) 1 (WayModel.goalEnd (t, s) g) := by
  have hd : ∀ d, 0 ≤ expFactor m.ωH d := fun d => (expFactor_pos _ d).le
  exact (asOne_count hl hs (termReal_splits m.ζ) hp hd Vbar h t hh).symm.trans
    (WayModel.count_eq_sum_goals (asOne_rankLaw hl) (asOne_sound hl hs) m.ζ hp hd _ h (t, s))

end Metric

end Hierarchy

end SafeAgents
