import Trial.Power.Parallel

/-!
# Trial: `par_split` without the profiles on the menu is false (plan task 2.19)

`par_split` (`ParallelSplit.lean`; the statement marked S in `notes/parallel-product.md`,
Section 1.1) says that from a start state with equal times, under the goal-wise product of two
profiles, the law of the component moves of the product's histories is the product of the
components' path laws.  As first written (19 December 2026) it assumed nothing of the profiles.
This file shows, by the kernel, that that statement is false: it fails for a profile that charges
an action off the menu.  `par_split` asks the profiles on the menu (`π₁.OnMenu`, `π₂.OnMenu`;
implied by `Profile.Legal`), and with them it is proved (`ParallelSplit.lean`).

* **Why.**  A landing after an action off the menu is no move of the form, so the rank law does
  not bound it.  A component's path law is cut at the component's rank; the product's at the sum
  of the ranks.  The product then lets one component make more moves than its own path law does.
* **The statement as a proposition.**  `ParSplitNoMenu` has the binders of `par_split` as first
  written, in their order (checked against that theorem: `@par_split` had this type).
* **The instance** (`ParSplitCounter`, over ℚ).  One mover, one event type, one information
  state; actions `Bool` with the menu `[true]`.  The form: from the state `false` one event at the
  time 1; `true` lands at `true` (terminal), `false` lands at `false` again; ranks 1 and 0.  The
  product of the form with itself (`κ = id`, the information pair, component 1 first at ties),
  from `false` in both components, under the profile `πoff` that plays `false` in both (a
  probability at every label; only the menu clause of `Profile.Legal` fails).  Every hypothesis
  of `par_split` as first written holds (`form_wf` by `wfB`, the others by listing the one move).
* **The two sides** (`lhs_entries`, `rhs_entries`).  The product's fuel is 2: component 1 moves
  twice and component 2 never, `([mv, mv], [])` with weight 1.  Each component alone has fuel 1:
  `([mv], [mv])` with weight 1.  Hence `split_ne` and `not_parSplitNoMenu`.  Under the
  profile `πon` that plays `true` the two sides agree (`split_on`).
-/

namespace SafeAgents

/-- **`par_split` as first written, as a proposition** (without the profiles on the menu): every
binder of that theorem, in its order -/
def ParSplitNoMenu : Prop :=
  ∀ {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [CommRing K] [LinearOrder K] [IsOrderedRing K]
    [NoWait D] [WaitWF D] [DecidableEq X₁] [DecidableEq X₂] {G₁ : EventGameForm S₁ X₁ K D}
    {G₂ : EventGameForm S₂ X₂ K D} {c₁ : TimeData S₁ X₁ K} {c₂ : TimeData S₂ X₂ K}
    {κ : S₂.M → S₁.M} {I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B} (fixed : K → D)
    (tie : S₁.E → X₁ → S₂.E → X₂ → Bool) (_hI : ParInfoAgrees G₁ G₂ κ I)
    {fixed₁ fixed₂ : K → D} (_h₁ : G₁.WF) (_h₂ : G₂.WF)
    (_ht₁ : G₁.TimeInState fixed₁ c₁.t) (_ht₂ : G₂.TimeInState fixed₂ c₂.t)
    (_hi₁ : G₁.InstantSubmoves) (_hi₂ : G₂.InstantSubmoves)
    (_hw₁ : G₁.WaypointBeforeEnd) (_hw₂ : G₂.WaypointBeforeEnd)
    (_he₁ : G₁.EventTimeAt c₁) (_he₂ : G₂.EventTimeAt c₂)
    (_hn₁ : G₁.EventNotEarly c₁) (_hn₂ : G₂.EventNotEarly c₂) {x₁ : X₁} {x₂ : X₂}
    (_h0 : c₁.t x₁ = c₂.t x₂) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K),
    (((G₁.par G₂ c₁ c₂ κ I fixed tie).pathLawFrom
        ((G₁.par G₂ c₁ c₂ κ I fixed tie).lift (Profile.par π₁ π₂)) ⟨x₁, x₂, .start⟩).map
        (parSplit κ)).toFinsupp
      = ((G₁.pathLawFrom (G₁.lift π₁) x₁).bind fun h₁ =>
          (G₂.pathLawFrom (G₂.lift π₂) x₂).map fun h₂ => (h₁, h₂)).toFinsupp

namespace ParSplitCounter

/-- one mover, one event type, one information state, two actions; only `true` is on the
menu -/
def sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Bool
  kind _ := .player
  owner _ := ()
  menu _ _ := [true]

/-- from the state `false` one event at the time 1: the action on the menu lands at `true`
(terminal); the action off the menu lands at `false` again, which is no move of the form -/
def form : EventGameForm sig Bool ℚ where
  info _ _ := ()
  pre x := match x with
    | false => FinDist.pure ((), false)
    | true => FinDist.zero
  land _ _ a := match a with
    | true => FinDist.pure true
    | false => FinDist.pure false
  hold _ := WaitLaw.fixed 1
  wp _ _ := true
  rank x := match x with
    | false => 1
    | true => 0

/-- the time is 0 at `false` and 1 at `true`; every event is at the time 1 -/
def time : TimeData sig Bool ℚ where
  t x := match x with
    | false => 0
    | true => 1
  et _ _ _ := 1

/-- the profile that plays the action off the menu -/
def πoff : Profile sig ℚ := Profile.pure fun _ _ => false

private theorem zero_not_charges {α : Type} {a : α} :
    ¬ (FinDist.zero : FinDist ℚ α).Charges a := by
  rintro ⟨w, hw, -⟩
  simp [FinDist.zero] at hw

theorem form_wf : form.WF := form.wfB_iff.1 (by decide +kernel)

/-- the one move of the form -/
theorem form_moves {m : Move sig Bool} (hm : form.IsMove m) :
    m = ⟨false, (), false, true, true⟩ := by
  obtain ⟨src, e, y, a, dst⟩ := m
  obtain ⟨hp, ha, hl⟩ := hm
  cases src <;> simp only [form] at hp
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hp)
    obtain rfl : a = true := List.mem_singleton.1 ha
    obtain rfl := FinDist.Charges.of_pure hl
    rfl
  · exact absurd hp zero_not_charges

theorem form_time : form.TimeInState WaitLaw.fixed time.t := by
  intro m hm
  obtain rfl := form_moves hm
  exact ⟨fun _ => by norm_num [form, time], fun h => absurd h (by simp [form])⟩

theorem form_eventTime : form.EventTimeAt time := by
  intro m hm
  obtain rfl := form_moves hm
  exact ⟨fun _ => rfl, fun h => absurd h (by simp [form])⟩

theorem form_notEarly : form.EventNotEarly time := by
  intro x _ _
  cases x <;> norm_num [time]

theorem form_instant : form.InstantSubmoves := fun _ _ h => absurd h (by simp [form])

theorem form_wpEnd : form.WaypointBeforeEnd := fun _ _ _ => rfl

/-- the product of the form with itself, component 1 first at ties -/
abbrev prodC : EventGameForm (sig.par sig id) (ParState sig sig Bool Bool) ℚ :=
  form.par form time time id (parInfo form form id) WaitLaw.fixed fun _ _ _ _ => true

/-- the move that plays the action off the menu -/
def mv : Move sig Bool := ⟨false, (), false, false, false⟩

/-- the product moves component 1 twice (fuel 1 + 1); component 2 never moves -/
theorem lhs_entries :
    ((prodC.pathLawFrom (prodC.lift (Profile.par πoff πoff)) ⟨false, false, .start⟩).map
        (parSplit id)).entries = [(([mv, mv], []), 1)] := by
  decide +kernel

/-- each component alone moves once (fuel 1) -/
theorem rhs_entries :
    ((form.pathLawFrom (form.lift πoff) false).bind fun h₁ =>
        (form.pathLawFrom (form.lift πoff) false).map fun h₂ => (h₁, h₂)).entries
      = [(([mv], [mv]), 1)] := by
  decide +kernel

/-- the two sides of `par_split` on this instance differ -/
theorem split_ne :
    ((prodC.pathLawFrom (prodC.lift (Profile.par πoff πoff)) ⟨false, false, .start⟩).map
        (parSplit id)).toFinsupp
      ≠ ((form.pathLawFrom (form.lift πoff) false).bind fun h₁ =>
          (form.pathLawFrom (form.lift πoff) false).map fun h₂ => (h₁, h₂)).toFinsupp := by
  rw [Ne, ← FinDist.equivB_iff]
  decide +kernel

/-- the profile that plays the action on the menu -/
def πon : Profile sig ℚ := Profile.pure fun _ _ => true

/-- with the profiles on the menu the two sides agree on this instance -/
theorem split_on :
    ((prodC.pathLawFrom (prodC.lift (Profile.par πon πon)) ⟨false, false, .start⟩).map
        (parSplit id)).toFinsupp
      = ((form.pathLawFrom (form.lift πon) false).bind fun h₁ =>
          (form.pathLawFrom (form.lift πon) false).map fun h₂ => (h₁, h₂)).toFinsupp := by
  rw [← FinDist.equivB_iff]
  decide +kernel

/-- **`par_split` is false without the profiles on the menu** -/
theorem not_parSplitNoMenu : ¬ ParSplitNoMenu := fun h =>
  split_ne (h (G₁ := form) (G₂ := form) (c₁ := time) (c₂ := time) (κ := id)
    (I := parInfo form form id) WaitLaw.fixed (fun _ _ _ _ => true)
    (parInfo_agrees fun _ _ _ => ⟨rfl, rfl⟩) form_wf form_wf form_time form_time form_instant
    form_instant form_wpEnd form_wpEnd form_eventTime form_eventTime form_notEarly
    form_notEarly (x₁ := false) (x₂ := false) rfl πoff πoff)

end ParSplitCounter

end SafeAgents
