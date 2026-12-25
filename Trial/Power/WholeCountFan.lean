import Trial.Power.WholeCountAxioms

/-!
# Trial: every finite list of waypoints is shown by a small hierarchy

The realisation lemma for the axioms of a count on hierarchies: the axioms compare situations that
show given waypoints, so they say something only where such situations exist.

* **The fan** (`fanModel`, `fanHier`): one model with a start for each member `i` of a family. From
  the start `i` the human can aim at the leaves `(i, j)`, one for each waypoint of the list `i`, and
  the play ends at every leaf.
* `exists_fan`: for every family of finite multisets of good data (positive volumes, laws of waits,
  counts after at least 1; the weight of each action given by one function `ψ`), one hierarchy of
  one model, in every rich class, has situations that show them, for every count with the right
  values at the edge.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {H A Ar : Type}

namespace WholeCount

/-- the waypoint that stands for "none": it is not one of the waypoints of the fan.

The result is a waypoint with good data. -/
noncomputable def noDatum : WayDatum := ⟨1, 1, 0, 1⟩

/-- **The fan**: the model with a start `(i, none)` for each member of the family and a leaf
`(i, some j)` for each waypoint of the list `l i`.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `p₀`: the yardstick
* `r`: the action of the robot
* `ψ`: the weights of the humans' actions
* `lab`: the action with which a waypoint is aimed at, or `none`
* `I`: the family (implicit)
* `l`: the waypoints of each member

The result is a model. -/
noncomputable def fanModel (p₀ : ℝ) (r : Ar) (ψ : A → ℝ) (lab : WayDatum → Option A) {I : Type}
    (l : I → List WayDatum) : WayModel ℝ ℝ H A Ar (I × Option ℕ) where
  terminal x := x.2.isSome
  stateW x := x.2.elim 1 fun j => ((l x.1).getD j noDatum).vol * p₀
  actW _ := ψ
  ways _ x := x.2.elim ((Finset.range (l x.1).length).map
    ⟨fun j => (lab ((l x.1).getD j noDatum), (x.1, some j)), fun i j e => by
      simpa using congrArg (fun y => y.2.2) e⟩) fun _ => ∅
  aimLaw _ _ y := y.2.2.elim 0 fun j => ((l y.2.1).getD j noDatum).law
  moveLaw x := Meas.pure (0, (x.1, some 0))
  robotMenu _ := {r}
  moveLawOf x _ := Meas.pure (0, (x.1, some 0))
  rank x := x.2.elim 1 fun _ => 0

/-- **The hierarchy of the fan**: one model; at the end of the model nothing follows.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `X`: the states of the model (implicit)
* `M`: the model
* `w`: the weight of every human

The result is a hierarchy with one node. -/
noncomputable def fanHier {X : Type} (M : WayModel ℝ ℝ H A Ar X) (w : ℝ) :
    Hierarchy ℝ ℝ H A Ar Unit fun _ => X where
  model _ := M
  humans _ := w
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ x := Meas.pure x
  rank s := match s with
    | [] => 0
    | ix :: up => M.rank ix.2 + up.length + 1

/-- a situation of one model is settled.

* `H`, `A`, `Ar`, `X`: as in `fanHier` (implicit)
* `M`, `w`: the model and the weight of the humans
* `x`: the state

The result is `hand [⟨(), x⟩] = none`. -/
theorem fanHier_hand {X : Type} (M : WayModel ℝ ℝ H A Ar X) (w : ℝ) (x : X) :
    (fanHier M w).hand [⟨(), x⟩] = none := by
  rw [Hierarchy.hand_cons]
  split_ifs <;> rfl

/-- **A hierarchy of one model is lawful**, if the waypoints of the model lower the rank.

* `H`, `A`, `Ar`, `X`: as in `fanHier` (implicit)
* `M`: the model (implicit)
* `hM`: its waypoints lower the rank
* `w`: the weight of the humans

The result is `Lawful`. -/
theorem fanHier_lawful {X : Type} {M : WayModel ℝ ℝ H A Ar X} (hM : M.RankLaw) (w : ℝ) :
    (fanHier M w).Lawful := by
  refine ⟨fun s μ hμ s' hs' => ?_, fun i x up _ ht h y hy => ?_, fun _ => hM⟩
  · cases s with
    | nil => exact absurd hμ (by simp [Hierarchy.hand])
    | cons ix up =>
      rw [Hierarchy.hand_cons] at hμ
      split_ifs at hμ with ht
      · cases up with
        | nil => exact absurd hμ (by simp [Hierarchy.exitStep])
        | cons jy up =>
          have e : Meas.map (fun x' => (⟨(), x'⟩ : Σ _ : Unit, X) :: up)
              (Meas.pure ix.2 : Meas ℝ X) = μ := Option.some.inj hμ
          rw [← e, Meas.pure, Meas.map, Finsupp.mapDomain_single] at hs'
          rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hs')]
          show M.rank ix.2 + up.length + 1 < M.rank ix.2 + (up.length + 1) + 1
          omega
      · exact absurd hμ (by simp [Hierarchy.enterStep, fanHier])
  · have := hM x ht h y hy
    show M.rank y.2 + up.length + 1 < M.rank x + up.length + 1
    omega

/-- **The counts at the edge of the fan**: at the leaf `(i, some j)` the count after the waypoint
`j` of the list `l i`; 1 elsewhere.

* `H`: the humans (implicit)
* `I`: the family (implicit)
* `l`: the waypoints of each member

The result is a function of a human and a situation. -/
noncomputable def fanBar {I : Type} (l : I → List WayDatum) (_ : H) :
    Sit Unit (fun _ => I × Option ℕ) → ℝ
  | [] => 1
  | ix :: _ => ix.2.2.elim 1 fun j => ((l ix.2.1).getD j noDatum).later

variable {p₀ : ℝ} {ψ : A → ℝ} {lab : WayDatum → Option A} {I : Type} {l : I → List WayDatum}

/-- the waypoint at a place of a list has every property that the waypoints of the list and
`noDatum` have.

* `P`: the property (implicit)
* `l`: the list (implicit)
* `h`: every member of the list has it
* `h0`: `noDatum` has it
* `j`: the place

The result is `P (l.getD j noDatum)`. -/
theorem getD_noDatum {P : WayDatum → Prop} {l : List WayDatum} (h : ∀ e ∈ l, P e)
    (h0 : P noDatum) (j : ℕ) : P (l.getD j noDatum) := by
  rcases lt_or_ge j l.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)
  · rwa [List.getD_eq_default _ _ hj]

/-- the law 0 is the law of a wait: the waypoint is never reached.

The result is `IsWaitLaw 0`. -/
theorem isWaitLaw_zero : IsWaitLaw (0 : Meas ℝ ℝ) := by
  simpa using isWaitLaw_sure (le_refl (0 : ℝ)) le_rfl zero_le_one

/-- **The fan is sound**, in the class of all sound hierarchies.

* `H`, `A`, `Ar`, `I`: as in `fanModel` (implicit)
* `p₀`, `ψ`, `lab`, `l`: as in `fanModel` (implicit)
* `hp`: `0 < p₀`
* `r`: the action of the robot
* `hψ`: the weights of the actions are positive
* `hl`: the volumes are positive, the waits have laws of waits and the counts after are at least 1
* `w`: the weight of the humans (implicit)
* `hw`: `0 < w`

The result is `CountClass` for the fan with the counts `fanBar l` at the edge. -/
theorem fan_countClass (hp : 0 < p₀) (r : Ar) (hψ : ∀ a, 0 < ψ a)
    (hl : ∀ i, ∀ e ∈ l i, 0 < e.vol ∧ IsWaitLaw e.law ∧ 1 ≤ e.later) {w : ℝ} (hw : 0 < w) :
    CountClass Unit (fun _ => I × Option ℕ) (fanHier (H := H) (fanModel p₀ r ψ lab l) w)
      (fanBar l) := by
  have hd := fun i => getD_noDatum (P := fun e => 0 < e.vol ∧ IsWaitLaw e.law ∧ 1 ≤ e.later)
    (hl i) ⟨one_pos, isWaitLaw_zero, le_rfl⟩
  have hM : (fanModel (H := H) p₀ r ψ lab l).RankLaw := by
    rintro ⟨i, _ | j⟩ ht h y hy
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hy
      exact Nat.zero_lt_one
    · exact absurd ht (by simp [fanModel])
  refine ⟨fanHier_lawful hM w, ⟨fun _ => ⟨?_, fun _ => hψ, ?_, fun _ _ => Meas.isProb_pure _,
    fun _ _ => Finset.singleton_nonempty r, fun _ _ _ _ => Meas.isProb_pure _⟩, fun _ => hw,
    fun _ _ cμ hc => absurd hc (by simp [fanHier]), fun _ _ _ => Meas.isProb_pure _⟩, ?_, ?_⟩
  · rintro ⟨i, _ | j⟩
    · exact one_pos
    · exact mul_pos (hd i j).1 hp
  · rintro h x ⟨a, i, _ | j⟩
    · exact isWaitLaw_zero.sub
    · exact (hd i j).2.1.sub
  · rintro _ h x ⟨a, i, _ | j⟩ d hd'
    · exact isWaitLaw_zero.nonneg d hd'
    · exact (hd i j).2.1.nonneg d hd'
  · rintro h (_ | ⟨⟨⟨⟩, i, _ | j⟩, up⟩)
    · exact le_rfl
    · exact le_rfl
    · exact (hd i j).2.2

/-- **The start `i` of the fan shows the waypoints `l i`.**

* `H`, `A`, `Ar`, `I`: as in `fanModel` (implicit)
* `p₀`, `ψ`, `lab`, `l`: as in `fanModel` (implicit)
* `hp`: `0 < p₀`
* `r`: the action of the robot
* `hl`: `ψ` gives the weight of the action of every waypoint
* `w`: the weight of the humans
* `V`: the count after a waypoint (implicit)
* `hV`: it has the given values at the leaves
* `h`: the human
* `i`: the member of the family

The result is `Shows`. -/
theorem fan_shows (hp : 0 < p₀) (r : Ar) (hl : ∀ i, ∀ e ∈ l i, (lab e).elim 1 ψ = e.act) (w : ℝ)
    {V : Sit Unit (fun _ => I × Option ℕ) → ℝ}
    (hV : ∀ i j, V [⟨(), (i, some j)⟩] = ((l i).getD j noDatum).later) (h : H) (i : I) :
    (fanHier (fanModel p₀ r ψ lab l) w).Shows p₀ V h [⟨(), (i, none)⟩] (l i) := by
  refine ⟨fanHier_hand _ _ _, rfl, ?_⟩
  have hs : ∀ y : Option A × I × Option ℕ,
      (fanHier (H := H) (fanModel p₀ r ψ lab l) w).settle [⟨(), y.2⟩] = Meas.pure [⟨(), y.2⟩] :=
    fun y => Hierarchy.settle_none _ (fanHier_hand _ _ _)
  have hlist : ∀ L : List WayDatum,
      (Multiset.range L.length).map (fun j => L.getD j noDatum) = L := fun L => by
    show ((List.range L.length).map fun j => L.getD j noDatum : Multiset WayDatum) = L
    refine congrArg _ (List.ext_getElem (by simp) fun j h1 h2 => ?_)
    rw [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ h2
  refine Eq.trans ?_ (hlist (l i))
  show Multiset.bind (((Finset.range (l i).length).map _).val) _ = _
  rw [Finset.map_val, Multiset.bind_map]
  refine (Multiset.bind_congr fun j hj => ?_).trans (Multiset.bind_singleton _ _)
  have hj' : j < (l i).length := Finset.mem_range.1 hj
  have hsup : (Meas.pure [⟨(), (i, some j)⟩] :
      Meas ℝ (Sit Unit fun _ => I × Option ℕ)).support.val = {[⟨(), (i, some j)⟩]} := by
    rw [Meas.pure, Finsupp.support_single _ one_ne_zero]
    rfl
  have hone : (fanHier (H := H) (fanModel p₀ r ψ lab l) w).settle [⟨(), (i, some j)⟩]
      [⟨(), (i, some j)⟩] = 1 := by
    rw [hs (lab ((l i).getD j noDatum), (i, some j)), Meas.pure, Finsupp.single_eq_same]
  have hact : (lab ((l i).getD j noDatum)).elim 1 ψ = ((l i).getD j noDatum).act := by
    rw [List.getD_eq_getElem _ _ hj']
    exact hl i _ (List.getElem_mem hj')
  show Multiset.map _ ((fanHier (H := H) (fanModel p₀ r ψ lab l) w).settle
    [⟨(), (i, some j)⟩]).support.val = _
  rw [hs (lab ((l i).getD j noDatum), (i, some j)), hsup, Multiset.map_singleton]
  refine congrArg _ (WayDatum.ext hact ?_ ?_ (hV i j))
  · show ((l i).getD j noDatum).vol * p₀ * (fanHier (H := H) (fanModel p₀ r ψ lab l) w).settle
      [⟨(), (i, some j)⟩] [⟨(), (i, some j)⟩] / p₀ = _
    rw [hone, mul_one, mul_div_cancel_right₀ _ hp.ne']
  · show (fanHier (H := H) (fanModel p₀ r ψ lab l) w).settle
      [⟨(), (i, some j)⟩] [⟨(), (i, some j)⟩] • ((l i).getD j noDatum).law = _
    rw [hone, one_smul]

/-- **The fan is in every rich class.**

* `H`, `A`, `Ar`, `I`: as in `fanModel` (implicit)
* `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `p₀`, `ψ`, `lab`, `l`, `hp`, `r`, `hψ`, `hl`, `w`, `hw`: as in `fan_countClass`

The result is that the fan with the counts `fanBar l` at the edge is in the class. -/
theorem fan_mem {𝒟 : HierClass H A Ar} (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (r : Ar) (hψ : ∀ a, 0 < ψ a)
    (hl : ∀ i, ∀ e ∈ l i, 0 < e.vol ∧ IsWaitLaw e.law ∧ 1 ≤ e.later) {w : ℝ} (hw : 0 < w) :
    𝒟 Unit (fun _ => I × Option ℕ) (fanHier (fanModel p₀ r ψ lab l) w) (fanBar l) := by
  refine h𝒟.small (fan_countClass hp r hψ hl hw)
    ⟨rfl, fun c hc => absurd rfl hc, fun _ _ cμ hc => absurd hc (by simp [fanHier])⟩ ?_
    fun _ x _ m hm' => ?_
  · rintro _ ⟨i, _ | j⟩ up _ ht m hm'
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hm')]
      show 0 + up.length + 1 < 1 + up.length + 1
      omega
    · exact absurd ht (by simp [fanHier, fanModel])
  · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hm')]

end WholeCount

open WholeCount

/-- **The data that a hierarchy can have in which the humans' actions have the weights `ψ`.**

* `A`: the humans' actions (implicit)
* `ψ`: the weights of the actions
* `e`: the waypoint

The result is a proposition, the conjunction of the fields. -/
structure WayDatum.Fits (ψ : A → ℝ) (e : WayDatum) : Prop where
  /-- the human has no action, or one of the weight `e.act` -/
  act : e.act = 1 ∨ ∃ a, ψ a = e.act
  /-- the volume is positive -/
  vol_pos : 0 < e.vol
  /-- the wait has a law of a wait -/
  wait : IsWaitLaw e.law
  /-- the count after the waypoint is at least 1 -/
  one_le : 1 ≤ e.later

/-- **The realisation lemma**: every family of finite multisets of waypoints that fit the weights
`ψ` is shown at the situations of one hierarchy of one model, which is in every rich class.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `r`: an action of the robot
* `ψ`: the weights of the humans' actions (implicit)
* `hψ`: they are positive
* `I`: the family (implicit)
* `l`: the waypoints of each member
* `hl`: they fit the weights
* `w`: the weight of every human (implicit)
* `hw`: `0 < w`

The result is a hierarchy of the class with counts at the edge and a situation for each member of
the family, which shows the waypoints of that member for every human and every function with the
given values at the edge. -/
theorem exists_fan {𝒟 : HierClass H A Ar} (h𝒟 : 𝒟.Rich) {p₀ : ℝ} (hp : 0 < p₀) (r : Ar)
    {ψ : A → ℝ} (hψ : ∀ a, 0 < ψ a) {I : Type} (l : I → Multiset WayDatum)
    (hl : ∀ i, ∀ e ∈ l i, e.Fits ψ) {w : ℝ} (hw : 0 < w) :
    ∃ (X : Type) (Hy : Hierarchy ℝ ℝ H A Ar Unit fun _ => X) (Vbar : H → Sit Unit (fun _ => X) → ℝ)
      (s : I → Sit Unit fun _ => X), 𝒟 Unit (fun _ => X) Hy Vbar ∧ (∀ h, Hy.humans h = w) ∧
        ∀ h (V : Sit Unit (fun _ => X) → ℝ),
          (∀ s, Hy.hand s = none → Hy.atEdge s = true → V s = Vbar h s) →
            ∀ i, Hy.Shows p₀ V h (s i) (l i) := by
  classical
  let lab : WayDatum → Option A := fun e =>
    if e.act = 1 then none else if he : ∃ a, ψ a = e.act then some he.choose else none
  have hlab : ∀ e : WayDatum, e.Fits ψ → (lab e).elim 1 ψ = e.act := fun e he => by
    show (if e.act = 1 then none else _ : Option A).elim 1 ψ = e.act
    split_ifs with h1 h2
    · exact h1.symm
    · exact h2.choose_spec
    · exact absurd (he.act.resolve_left h1) h2
  have hm : ∀ i e, e ∈ (l i).toList → e.Fits ψ := fun i e he => hl i e (Multiset.mem_toList.1 he)
  refine ⟨I × Option ℕ, fanHier (fanModel p₀ r ψ lab fun i => (l i).toList) w,
    fanBar fun i => (l i).toList, fun i => [⟨(), (i, none)⟩], ?_, fun _ => rfl,
    fun h V hV i => ?_⟩
  · exact fan_mem h𝒟 hp r hψ (fun i e he =>
      ⟨(hm i e he).vol_pos, (hm i e he).wait, (hm i e he).one_le⟩) hw
  · have e := fan_shows (l := fun i => (l i).toList) (lab := lab) (ψ := ψ) hp r
      (fun i e he => hlab e (hm i e he)) w (V := V)
      (fun i j => hV _ (fanHier_hand _ _ _) rfl) h i
    rwa [Multiset.coe_toList] at e

end SafeAgents
