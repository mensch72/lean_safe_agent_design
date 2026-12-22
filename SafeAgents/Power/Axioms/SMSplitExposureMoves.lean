import SafeAgents.Power.Axioms.SMSplitExposureCore

namespace SafeAgents

open Set

namespace SMSplitExposure

open scoped BigOperators

/-- An unchanged original move.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def oldMove (σ : TimedSit ℝ) (m : Move σ.S σ.X) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) :=
  ⟨.old m.src, m.e, .old m.y, m.a, .old m.dst⟩

/-- An adjusted sub-move of an event that straddles `T`.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def cutSubMove (σ : TimedSit ℝ) (m : Move σ.S σ.X) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) :=
  ⟨.old m.src, m.e, .cutPre m.src m.e m.y, m.a, .old m.dst⟩

/-- The first half of a waypoint move that straddles `T`.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def firstMove (σ : TimedSit ℝ) (m : Move σ.S σ.X) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) :=
  ⟨.old m.src, m.e, .cutPre m.src m.e m.y, m.a, .cutMid m⟩

/-- The deterministic second half of a waypoint move that straddles `T`.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def secondMove (σ : TimedSit ℝ) (m : Move σ.S σ.X) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) :=
  ⟨.cutMid m, m.e, .cutMid m, m.a, .old m.dst⟩

/-- The original move represented by a refined move other than a second half.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
def projectMove (σ : TimedSit ℝ) (m : Move (splitSig σ.S σ.X) (SplitState σ.S σ.X)) :
    Move σ.S σ.X where
  src := match m.src with
    | .old x => x
    | .cutPre x _ _ => x
    | .cutMid q => q.dst
  e := m.e
  y := m.y.base
  a := m.a
  dst := m.dst.baseDst

/-- Drop second halves and project every other refined move to the original one.

* `σ`: the original timed situation
The result is the refinement component described above.
-/
def projectHist (σ : TimedSit ℝ) :
    List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X)) → List (Move σ.S σ.X)
  | [] => []
  | m :: hist => match m.src with
    | .cutMid _ => projectHist σ hist
    | _ => projectMove σ m :: projectHist σ hist

/-- The four possibilities for a refined move.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the type whose constructors represent the indicated refined states or cases.
-/
inductive MoveCase (σ : TimedSit ℝ) (T : ℝ) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) → Prop
/-- The case of an unchanged original move whose event does not straddle `T`.

* `m`: the original move
* `hm`: its validity proof
* `hc`: the proof that its event does not straddle `T`

The result is the unchanged-move case of `MoveCase`. -/
  | old (m : Move σ.S σ.X) (hm : σ.W.IsMove m) (hc : ¬ cutDraw σ T m.src m.e m.y) :
      MoveCase σ T (oldMove σ m)
/-- The case of an adjusted sub-move in an event straddling `T`.

* `m`: the original sub-move
* `hm`: its validity proof
* `hc`: the straddling proof
* `hw`: its non-waypoint proof

The result is the adjusted-sub-move case of `MoveCase`. -/
  | cutSub (m : Move σ.S σ.X) (hm : σ.W.IsMove m)
      (hc : cutDraw σ T m.src m.e m.y) (hw : σ.W.wp m.e m.y = false) :
      MoveCase σ T (cutSubMove σ m)
/-- The first half of a cut waypoint move.

* `m`: the original move
* `hm`: the proof that it is a valid cut waypoint move

The result is the first-half case of `MoveCase`. -/
  | first (m : Move σ.S σ.X) (hm : CutMove σ T m) : MoveCase σ T (firstMove σ m)
/-- The deterministic second half of a cut waypoint move.

* `m`: the original move
* `hm`: the proof that it is a valid cut waypoint move

The result is the second-half case of `MoveCase`. -/
  | second (m : Move σ.S σ.X) (hm : CutMove σ T m) : MoveCase σ T (secondMove σ m)

/-- Every move of the refined world is one of the four cases.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
The result is the stated move validity or move-shape characterization.
-/
theorem isMove_cases (σ : TimedSit ℝ) (T : ℝ)
    {m : Move (splitSig σ.S σ.X) (SplitState σ.S σ.X)} (hm : (splitWorld σ T).IsMove m) :
    MoveCase σ T m := by
  rcases m with ⟨src, e, y, a, dst⟩
  rcases hm with ⟨hpre, hmenu, hland⟩
  cases src with
  | cutPre x e₀ y₀ => exact (SMGadget.not_charges_zero hpre).elim
  | cutMid q =>
    by_cases hq : CutMove σ T q
    · simp only [splitWorld, hq, ↓reduceIte] at hpre
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (FinDist.Charges.of_pure hpre)
      rw [split_menuAt_cutMid, if_pos rfl] at hmenu
      obtain rfl := List.mem_singleton.1 hmenu
      simp only [splitWorld, if_pos rfl] at hland
      obtain rfl := FinDist.Charges.of_pure hland
      exact MoveCase.second q hq
    · simp only [splitWorld, if_neg hq] at hpre
      exact (SMGadget.not_charges_zero hpre).elim
  | old x =>
    obtain ⟨p, hp, hpq⟩ := FinDist.charges_map_iff.1 hpre
    rcases p with ⟨e₀, y₀⟩
    obtain ⟨he, hy⟩ := Prod.mk.inj hpq
    change e₀ = e at he
    by_cases hc : cutDraw σ T x e₀ y₀
    · simp [hc] at hy
      subst e
      subst y
      rw [split_menuAt_cutPre] at hmenu
      simp [splitWorld] at hland
      obtain ⟨dst₀, hd, hdq⟩ := FinDist.charges_map_iff.1 hland
      by_cases hw : σ.W.wp e₀ y₀ = true
      · simp only [hw, ↓reduceIte] at hdq
        change SplitState.cutMid ⟨x, e₀, y₀, a, dst₀⟩ = dst at hdq
        subst dst
        exact MoveCase.first ⟨x, e₀, y₀, a, dst₀⟩
          ⟨⟨hp, hmenu, hd⟩, (by simpa [cutDraw] using hc), hw⟩
      · have hw' : σ.W.wp e₀ y₀ = false := Bool.eq_false_of_not_eq_true hw
        simp only [hw', Bool.false_eq_true, ↓reduceIte] at hdq
        change SplitState.old dst₀ = dst at hdq
        subst dst
        exact MoveCase.cutSub ⟨x, e₀, y₀, a, dst₀⟩ ⟨hp, hmenu, hd⟩ (by simpa [cutDraw] using hc) hw'
    · simp [hc] at hy
      subst e
      subst y
      rw [split_menuAt_old] at hmenu
      obtain ⟨dst₀, hd, hdq⟩ := FinDist.charges_map_iff.1 hland
      change SplitState.old dst₀ = dst at hdq
      subst dst
      exact MoveCase.old ⟨x, e₀, y₀, a, dst₀⟩ ⟨hp, hmenu, hd⟩
        (by simpa [cutDraw] using hc)

open Classical in
/-- Charged draws at an old state are exactly the original draws, with the pre-event state
adjusted precisely when its event straddles `T`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `e`: the event type being read
* `z`: the refined state being tested
The result is the proposition stated by the declaration.
-/
theorem charges_old_pre_iff (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) (e : σ.S.E)
    (z : SplitState σ.S σ.X) :
    ((splitWorld σ T).pre (.old x)).Charges (e, z) ↔
      ∃ y, (σ.W.pre x).Charges (e, y) ∧
        z = if cutDraw σ T x e y then SplitState.cutPre x e y else SplitState.old y := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := FinDist.charges_map_iff.1 h
    rcases p with ⟨e₀, y⟩
    obtain ⟨he, hz⟩ := Prod.mk.inj hpq
    change e₀ = e at he
    subst e
    refine ⟨y, hp, ?_⟩
    exact hz.symm
  · rintro ⟨y, hp, rfl⟩
    exact FinDist.charges_map_iff.2 ⟨(e, y), hp, rfl⟩

/-- A midpoint has exactly its stored draw, and only when the stored move is cut.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `e`: the event type being read
* `z`: the refined state being tested
The result is the proposition stated by the declaration.
-/
theorem charges_mid_pre_iff (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (e : σ.S.E) (z : SplitState σ.S σ.X) :
    ((splitWorld σ T).pre (.cutMid m)).Charges (e, z) ↔
      CutMove σ T m ∧ e = m.e ∧ z = .cutMid m := by
  by_cases hm : CutMove σ T m
  · simp only [splitWorld, if_pos hm]
    constructor
    · intro h
      obtain ⟨he, hz⟩ := Prod.mk.inj (FinDist.Charges.of_pure h)
      exact ⟨hm, he, hz⟩
    · rintro ⟨-, rfl, rfl⟩
      exact FinDist.charges_pure _
  · simp only [splitWorld, if_neg hm]
    constructor
    · intro h; exact (SMGadget.not_charges_zero h).elim
    · rintro ⟨h, -, -⟩
      exact (hm h).elim

/-- Mapping a finite distribution preserves nonnegativity.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `d`: the finite distribution being transformed
* `h`: the side-condition or membership hypothesis used by the declaration
* `f`: the map or kernel used in the finite-distribution identity
The result is the proposition stated by the declaration.
-/
theorem nonNeg_map {α β : Type} {d : FinDist ℝ α} (h : d.NonNeg) (f : α → β) :
    (d.map f).NonNeg := by
  intro p hp
  simp only [FinDist.map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact h q hq

/-- Mapping a finite distribution preserves its mass.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `f`: the map or kernel used in the finite-distribution identity
* `d`: the finite distribution being transformed
The result is the proposition stated by the declaration.
-/
theorem mass_map {α β : Type} (f : α → β) (d : FinDist ℝ α) : (d.map f).mass = d.mass := by
  simp [FinDist.mass, FinDist.map, List.map_map, Function.comp_def]

/-- Old states are terminal in the refinement exactly when they are terminal originally.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_isTerminal_old (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    (splitWorld σ T).isTerminal (.old x) = σ.W.isTerminal x := by
  simp [EventGameForm.isTerminal, splitWorld, FinDist.map]

/-- The refined event game form is well formed.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hG`: the well-formedness proof for the original event game form
* `hT`: the proof that the original event game form is timed
The result is the proposition stated by the declaration.
-/
theorem splitGameWF (σ : TimedSit ℝ) (T : ℝ)
    (hG : σ.W.toEventGameForm.WF)
    (hT : σ.W.toEventGameForm.Timed WaitLaw.fixed σ.t σ.τ) :
    (splitWorld σ T).toEventGameForm.WF where
  pre_nonneg := by
    intro z
    cases z with
    | old x => exact nonNeg_map (hG.pre_nonneg x) _
    | cutPre x e y =>
      intro p hp
      simp [splitWorld, FinDist.zero] at hp
    | cutMid m =>
      by_cases hm : CutMove σ T m
      · simp only [splitWorld, hm, ↓reduceIte]
        intro p hp
        simp [FinDist.pure] at hp
        rw [hp]
        exact zero_le_one
      · intro p hp
        simp [splitWorld, hm, FinDist.zero] at hp
  pre_mass := by
    intro z
    cases z with
    | old x =>
      rw [split_isTerminal_old]
      rcases hG.pre_mass x with ht | hm
      · exact Or.inl ht
      · exact Or.inr (mass_map _ _ |>.trans hm)
    | cutPre x e y => exact Or.inl rfl
    | cutMid m =>
      by_cases hm : CutMove σ T m
      · simp [EventGameForm.isTerminal, splitWorld, hm, FinDist.mass, FinDist.pure]
      · exact Or.inl (by simp [EventGameForm.isTerminal, splitWorld, hm, FinDist.zero])
  menu_ok := by
    intro z q hq
    cases z with
    | old x =>
      rcases q with ⟨e, y⟩
      obtain ⟨y₀, hp, rfl⟩ := (charges_old_pre_iff σ T x e y).1 hq
      by_cases hc : cutDraw σ T x e y₀
      · simp only [hc, ↓reduceIte, split_menuAt_cutPre]
        exact hG.menu_ok x (e, y₀) hp
      · simp only [hc, ↓reduceIte, split_menuAt_old]
        exact hG.menu_ok x (e, y₀) hp
    | cutPre x e y => exact (SMGadget.not_charges_zero hq).elim
    | cutMid m =>
      rcases q with ⟨e, y⟩
      obtain ⟨hm, rfl, rfl⟩ := (charges_mid_pre_iff σ T m e y).1 hq
      simp [split_menuAt_cutMid]
  chance_forced := by
    intro z q hq hc
    cases z with
    | old x =>
      rcases q with ⟨e, y⟩
      obtain ⟨y₀, hp, rfl⟩ := (charges_old_pre_iff σ T x e y).1 hq
      by_cases hs : cutDraw σ T x e y₀
      · simp only [hs, ↓reduceIte, split_menuAt_cutPre]
        exact hG.chance_forced x (e, y₀) hp hc
      · simp only [hs, ↓reduceIte, split_menuAt_old]
        exact hG.chance_forced x (e, y₀) hp hc
    | cutPre x e y => exact (SMGadget.not_charges_zero hq).elim
    | cutMid m =>
      rcases q with ⟨e, y⟩
      obtain ⟨hm, rfl, rfl⟩ := (charges_mid_pre_iff σ T m e y).1 hq
      simp [split_menuAt_cutMid]
  land_prob := by
    intro z q hq a ha
    cases z with
    | old x =>
      rcases q with ⟨e, y⟩
      obtain ⟨y₀, hp, rfl⟩ := (charges_old_pre_iff σ T x e y).1 hq
      by_cases hc : cutDraw σ T x e y₀
      · simp only [hc, ↓reduceIte] at ha ⊢
        rw [split_menuAt_cutPre] at ha
        simpa [splitWorld] using (hG.land_prob x (e, y₀) hp a ha).map _
      · simp only [hc, ↓reduceIte] at ha ⊢
        rw [split_menuAt_old] at ha
        exact (hG.land_prob x (e, y₀) hp a ha).map _
    | cutPre x e y => exact (SMGadget.not_charges_zero hq).elim
    | cutMid m =>
      rcases q with ⟨e, y⟩
      obtain ⟨hm, rfl, rfl⟩ := (charges_mid_pre_iff σ T m e y).1 hq
      rw [split_menuAt_cutMid, if_pos rfl] at ha
      obtain rfl := List.mem_singleton.1 ha
      simp only [splitWorld, if_pos rfl]
      exact FinDist.isProb_pure _
  rank_lt := by
    intro m hm
    cases isMove_cases σ T hm with
    | old q hq hc =>
      have hr := hG.rank_lt q hq
      simp [oldMove, splitWorld]
      omega
    | cutSub q hq hc hw =>
      have hr := hG.rank_lt q hq
      simp [cutSubMove, splitWorld]
      omega
    | first q hq =>
      have hr := hG.rank_lt q hq.1
      simp [firstMove, splitWorld]
      omega
    | second q hq =>
      have hr := hG.rank_lt q hq.1
      simp [secondMove, splitWorld]
      omega
  hold_wf := by
    intro m hm
    cases isMove_cases σ T hm with
    | old q hq hc => exact hG.hold_wf q hq
    | cutSub q hq hc hw => exact WaitLaw.none_wf
    | first q hq =>
      exact WaitLaw.fixed_wf (sub_nonneg.2 (le_of_lt hq.2.1.1))
    | second q hq =>
      have ht := hT.events.land_time q hq.1 hq.2.2
      exact WaitLaw.fixed_wf (sub_nonneg.2 (le_of_lt (ht ▸ hq.2.1.2)))

/-! ### Projection through the one-step laws -/

end SMSplitExposure

end SafeAgents
