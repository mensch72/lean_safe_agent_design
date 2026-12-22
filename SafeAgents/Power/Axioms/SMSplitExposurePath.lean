import SafeAgents.Power.Axioms.SMSplitExposureMoves

namespace SafeAgents

open Set

namespace SMSplitExposure

open scoped BigOperators

open Classical in
/-- The refined representative of an original move at an old source.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
The result is the refinement component described above.
-/
noncomputable def liftFirst (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X) :
    Move (splitSig σ.S σ.X) (SplitState σ.S σ.X) :=
  if cutDraw σ T m.src m.e m.y then
    if σ.W.wp m.e m.y then firstMove σ m else cutSubMove σ m
  else oldMove σ m

/-- Projection undoes `liftFirst`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
The result is the proposition stated by the declaration.
-/
theorem projectMove_liftFirst (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X) :
    projectMove σ (liftFirst σ T m) = m := by
  unfold liftFirst
  split_ifs <;> rfl

/-- Projection on a history beginning with `liftFirst m` conses `m`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hist`: the history being refined or projected
The result is the proposition stated by the declaration.
-/
theorem projectHist_liftFirst_cons (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (hist : List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X))) :
    projectHist σ (liftFirst σ T m :: hist) = m :: projectHist σ hist := by
  unfold liftFirst
  split_ifs <;> rfl

/-- The plain closed policy of the refinement is a policy at its draws.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hM`: the proof that the original situation belongs to the SemiMarkov domain
* `hπ`: the proof that the original robot profile is a policy
The result is the proposition stated by the declaration.
-/
theorem splitPlain_isPolicy (σ : TimedSit ℝ) (T : ℝ)
    (hM : IsSemiMarkov σ.W σ.H σ.r σ.humans σ.start) (hπ : σ.π.IsPolicy) :
    ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)).IsPolicyAtDraws
      (splitWorld σ T).toEventGameForm := by
  unfold HumanModel.plain
  exact EventGameForm.closeWith_isPolicy _ (splitRecord σ).own (splitProfile_isPolicy σ hπ)
    (splitJoint_isPolicyOn σ T (believed (splitSig σ.S σ.X) (splitRecord σ).own)
      (by simpa using hM.dataWF.1.joint_isPolicy))

/-- Mapping a bind is binding the mapped continuations.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `γ`: the point type produced by the second map
* `d`: the finite distribution being transformed
* `f`: the map or kernel used in the finite-distribution identity
* `g`: the second map or kernel used in the finite-distribution identity
The result is the proposition stated by the declaration.
-/
theorem finDist_map_bind {α β γ : Type} (d : FinDist ℝ α) (f : α → FinDist ℝ β)
    (g : β → γ) : (d.bind f).map g = d.bind fun a => (f a).map g := by
  simp [FinDist.bind, FinDist.map, List.map_flatMap, List.map_map, Function.comp_def]

/-- Binding a mapped distribution is binding after the map.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `γ`: the point type produced by the second map
* `d`: the finite distribution being transformed
* `f`: the map or kernel used in the finite-distribution identity
* `g`: the second map or kernel used in the finite-distribution identity
The result is the proposition stated by the declaration.
-/
theorem finDist_bind_map {α β γ : Type} (d : FinDist ℝ α) (f : α → β)
    (g : β → FinDist ℝ γ) : (d.map f).bind g = d.bind fun a => g (f a) := by
  simp [FinDist.bind, FinDist.map, List.flatMap_map]

/-- Mapping twice is mapping the composite.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `γ`: the point type produced by the second map
* `d`: the finite distribution being transformed
* `f`: the map or kernel used in the finite-distribution identity
* `g`: the second map or kernel used in the finite-distribution identity
The result is the proposition stated by the declaration.
-/
theorem finDist_map_map {α β γ : Type} (d : FinDist ℝ α) (f : α → β) (g : β → γ) :
    (d.map f).map g = d.map (g ∘ f) := by
  simp [FinDist.map, List.map_map, Function.comp_def]

/-- A pure distribution binds by substitution.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `a`: the point, or the prefix before the chosen state, as appropriate
* `f`: the map or kernel used in the finite-distribution identity
The result is the proposition stated by the declaration.
-/
theorem finDist_pure_bind {α β : Type} (a : α) (f : α → FinDist ℝ β) :
    (FinDist.pure a).bind f = f a := by
  simp [FinDist.pure, FinDist.bind]

/-- Binds with pointwise equal continuations agree.

* `α`: the point type of the input finite distribution
* `β`: the point type produced by the first map or kernel
* `d`: the finite distribution being transformed
* `f`: the map or kernel used in the finite-distribution identity
* `g`: the second map or kernel used in the finite-distribution identity
* `h`: the side-condition or membership hypothesis used by the declaration
The result is the proposition stated by the declaration.
-/
theorem finDist_bind_congr {α β : Type} (d : FinDist ℝ α) {f g : α → FinDist ℝ β}
    (h : ∀ a, f a = g a) : d.bind f = d.bind g := by
  rw [funext h]

open Classical in
/-- The pre-event law at an old state.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_pre_old (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    (splitWorld σ T).pre (.old x) = (σ.W.pre x).map fun p =>
      (p.1, if cutDraw σ T x p.1 p.2 then .cutPre x p.1 p.2 else .old p.2) := rfl

/-- The pre-event law at a valid midpoint.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
The result is the proposition stated by the declaration.
-/
theorem split_pre_mid (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (hm : CutMove σ T m) :
    (splitWorld σ T).pre (.cutMid m) = FinDist.pure (m.e, .cutMid m) := by
  simp [splitWorld, hm]

/-- The move law at an old state is the original move law mapped through `liftFirst`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_moveLaw_old (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    (splitWorld σ T).moveLaw
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x) =
      (σ.W.moveLaw (σ.H.plain σ.W.toEventGameForm σ.π) x).map (liftFirst σ T) := by
  unfold EventGameForm.moveLaw
  rw [split_pre_old, finDist_bind_map, finDist_map_bind]
  apply finDist_bind_congr
  rintro ⟨e, y⟩
  by_cases hc : cutDraw σ T x e y
  · simp only [hc, ↓reduceIte]
    rw [splitPlain_cutPre]
    simp [splitWorld, finDist_map_bind, finDist_map_map, liftFirst, hc,
      firstMove, cutSubMove]
    apply finDist_bind_congr
    intro a
    congr 1
    funext dst
    by_cases hw : σ.W.wp e y = true <;>
      simp [liftFirst, hc, hw, firstMove, cutSubMove, Function.comp_def]
  · simp only [hc, ↓reduceIte]
    rw [splitPlain_old]
    simp [splitWorld, finDist_map_bind, finDist_map_map, liftFirst, hc, oldMove]
    apply finDist_bind_congr
    intro a
    congr 1
    funext dst
    simp [liftFirst, hc, oldMove, Function.comp_def]

/-- A valid midpoint has exactly one move, its second half.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
The result is the proposition stated by the declaration.
-/
theorem split_moveLaw_mid (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (hm : CutMove σ T m) :
    (splitWorld σ T).moveLaw
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.cutMid m) =
      FinDist.pure (secondMove σ m) := by
  have hp := splitPlain_cutMid σ T m.e m
  simp only [ite_true] at hp
  unfold EventGameForm.moveLaw
  rw [split_pre_mid σ T m hm, finDist_pure_bind, hp, finDist_pure_bind]
  simp [splitWorld, FinDist.pure, FinDist.map, secondMove]

/-- A valid midpoint is not terminal.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
The result is the proposition stated by the declaration.
-/
theorem split_isTerminal_mid (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (hm : CutMove σ T m) : (splitWorld σ T).isTerminal (.cutMid m) = false := by
  simp [EventGameForm.isTerminal, splitWorld, hm, FinDist.pure]

/-- The rank of an old state is doubled.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_rank_old (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    (splitWorld σ T).rank (.old x) = 2 * σ.W.rank x := rfl

/-- Projection drops a second half at the head of a history.

* `σ`: the original timed situation
* `m`: the original move represented in the refinement
* `hist`: the history being refined or projected
The result is the proposition stated by the declaration.
-/
theorem projectHist_second_cons (σ : TimedSit ℝ) (m : Move σ.S σ.X)
    (hist : List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X))) :
    projectHist σ (secondMove σ m :: hist) = projectHist σ hist := rfl

/-- A valid midpoint's path law consists of its second half followed by the old continuation.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
* `k`: the rank or fuel parameter of the old continuation
The result is the proposition stated by the declaration.
-/
theorem split_pathLaw_mid (σ : TimedSit ℝ) (T : ℝ) (m : Move σ.S σ.X)
    (hm : CutMove σ T m) (k : ℕ) :
    (splitWorld σ T).pathLaw
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
        (2 * k + 1) (.cutMid m) =
      ((splitWorld σ T).pathLaw
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
        (2 * k) (.old m.dst)).map (secondMove σ m :: ·) := by
  simp only [EventGameForm.pathLaw, split_isTerminal_mid σ T m hm, Bool.false_eq_true,
    ↓reduceIte, split_moveLaw_mid σ T m hm, finDist_pure_bind, secondMove]

/-- Projection commutes with the full path law, at the denotational level.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hA`: the proof that the original situation is admissible
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_pathLawFrom_project (σ : TimedSit ℝ) (T : ℝ) (hA : σ.Adm) (x : σ.X) :
    (((splitWorld σ T).pathLawFrom
        ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x)).map
      (projectHist σ)).toFinsupp = (σ.W.pathLawFrom (σ.H.plain σ.W.toEventGameForm σ.π) x).toFinsupp := by
  have hG := hA.1.1.gameWF
  have hRG := splitGameWF σ T hG hA.2
  have hOπ := HumanModel.plain_isPolicy hA.1.1.dataWF.1 hA.1.2.1
  have hRπ := splitPlain_isPolicy σ T hA.1.1 hA.1.2.1
  have main : ∀ (r : ℕ) (x : σ.X), σ.W.rank x = r →
      (((splitWorld σ T).pathLawFrom
          ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x)).map
        (projectHist σ)).toFinsupp =
        (σ.W.pathLawFrom (σ.H.plain σ.W.toEventGameForm σ.π) x).toFinsupp := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro x hx
      cases r with
      | zero =>
        simp [EventGameForm.pathLawFrom, EventGameForm.pathLaw, hx, splitWorld,
          projectHist, FinDist.pure, FinDist.map]
      | succ k =>
        by_cases ht : σ.W.isTerminal x = true
        · rw [EventGameForm.pathLawFrom, EventGameForm.pathLawFrom, split_rank_old, hx,
            show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
          simp [EventGameForm.pathLaw, ht, split_isTerminal_old,
            projectHist, FinDist.pure, FinDist.map]
        · have hnt : σ.W.isTerminal x = false := Bool.eq_false_of_not_eq_true ht
          rw [EventGameForm.pathLawFrom, EventGameForm.pathLawFrom, split_rank_old, hx,
            show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
          conv_lhs => rw [EventGameForm.pathLaw]
          conv_rhs => rw [EventGameForm.pathLaw]
          simp only [split_isTerminal_old, hnt, Bool.false_eq_true, ↓reduceIte]
          rw [split_moveLaw_old, finDist_bind_map, finDist_map_bind]
          apply FinDist.toFinsupp_bind_congr
          intro m hm
          obtain ⟨hsrc, hmv, ha⟩ := σ.W.moveLaw_charges hOπ.onMenu hm
          have hlt := hG.rank_lt m hmv
          rw [hsrc, hx] at hlt
          have hi := ih (σ.W.rank m.dst) (by omega) m.dst rfl
          have hOstab : (σ.W.pathLaw (σ.H.plain σ.W.toEventGameForm σ.π) k m.dst).toFinsupp =
              (σ.W.pathLawFrom (σ.H.plain σ.W.toEventGameForm σ.π) m.dst).toFinsupp :=
            parSG_pathLaw_toFinsupp_of_rank_le _ hG hOπ k m.dst (by omega)
          rw [FinDist.toFinsupp_map] at hi
          have hfun : (projectHist σ ∘ fun z => liftFirst σ T m :: z) =
              (m :: ·) ∘ projectHist σ := by
            funext z
            exact projectHist_liftFirst_cons σ T m z
          simp only [FinDist.toFinsupp_map, Meas.map_map]
          rw [hfun, ← Meas.map_map]
          by_cases hc : cutDraw σ T m.src m.e m.y
          · by_cases hw : σ.W.wp m.e m.y = true
            · have hcut : CutMove σ T m := ⟨hmv, hc, hw⟩
              simp only [liftFirst, hc, hw, ↓reduceIte, firstMove]
              rw [split_pathLaw_mid σ T m hcut, FinDist.toFinsupp_map]
              have hfun₂ : (projectHist σ ∘ fun z => secondMove σ m :: z) = projectHist σ := by
                funext z
                exact projectHist_second_cons σ m z
              have hdrop : Meas.map (projectHist σ)
                  (Meas.map (secondMove σ m :: ·)
                    (((splitWorld σ T).pathLaw
                      ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                      (2 * k) (.old m.dst)).toFinsupp)) =
                  Meas.map (projectHist σ)
                    (((splitWorld σ T).pathLaw
                      ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                      (2 * k) (.old m.dst)).toFinsupp) := by
                rw [Meas.map_map, hfun₂]
              rw [hdrop]
              have hRstab : ((splitWorld σ T).pathLaw
                  ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                  (2 * k) (.old m.dst)).toFinsupp =
                  ((splitWorld σ T).pathLawFrom
                    ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                    (.old m.dst)).toFinsupp :=
                parSG_pathLaw_toFinsupp_of_rank_le _ hRG hRπ (2 * k) (.old m.dst)
                  (by rw [split_rank_old]; omega)
              rw [hRstab, hi, hOstab]
            · have hw' : σ.W.wp m.e m.y = false := Bool.eq_false_of_not_eq_true hw
              simp only [liftFirst, hc, hw', Bool.false_eq_true, ↓reduceIte, cutSubMove]
              have hRstab : ((splitWorld σ T).pathLaw
                  ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                  (2 * k + 1) (.old m.dst)).toFinsupp =
                  ((splitWorld σ T).pathLawFrom
                    ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                    (.old m.dst)).toFinsupp :=
                parSG_pathLaw_toFinsupp_of_rank_le _ hRG hRπ (2 * k + 1) (.old m.dst)
                  (by rw [split_rank_old]; omega)
              rw [hRstab, hi, hOstab]
          · simp only [liftFirst, hc, ↓reduceIte, oldMove]
            have hRstab : ((splitWorld σ T).pathLaw
                ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                (2 * k + 1) (.old m.dst)).toFinsupp =
                ((splitWorld σ T).pathLawFrom
                  ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ))
                  (.old m.dst)).toFinsupp :=
              parSG_pathLaw_toFinsupp_of_rank_le _ hRG hRπ (2 * k + 1) (.old m.dst)
                (by rw [split_rank_old]; omega)
            rw [hRstab, hi, hOstab]
  exact main (σ.W.rank x) x rfl

/-- A refined move sourced at a midpoint is the second half of that same original move.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `q`: the original move stored at a midpoint
* `m`: the original move represented in the refinement
* `hm`: the validity proof for the move used by the declaration
* `hsrc`: the equality identifying the source of the refined move
The result is the stated move validity or move-shape characterization.
-/
theorem isMove_mid_src (σ : TimedSit ℝ) (T : ℝ) {q : Move σ.S σ.X}
    {m : Move (splitSig σ.S σ.X) (SplitState σ.S σ.X)}
    (hm : (splitWorld σ T).IsMove m) (hsrc : m.src = .cutMid q) :
    CutMove σ T q ∧ m = secondMove σ q := by
  cases isMove_cases σ T hm with
  | old q' hq' hc => simp [oldMove] at hsrc
  | cutSub q' hq' hc hw => simp [cutSubMove] at hsrc
  | first q' hq' => simp [firstMove] at hsrc
  | second q' hq' =>
    have hq : q' = q := by injection hsrc
    subst q'
    exact ⟨hq', rfl⟩

/-- Start states and times, filtered to old states, commute with projection on every complete
refined history.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
* `hist`: the history being refined or projected
The result is the proposition stated by the declaration.
-/
theorem startTimes_project (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    ∀ (hist : List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X))),
      (splitWorld σ T).IsHistory (.old x) hist →
      (splitWorld σ T).isTerminal (EventGameForm.endState (.old x) hist) = true →
      (((splitWorld σ T).startSeq (.old x) hist).map fun y => (y, splitTime σ T y)).filter
          (fun p => !splitNew σ T p.1) =
        (σ.W.startSeq x (projectHist σ hist)).map fun y => (.old y, σ.t y) := by
  intro hist
  have main : ∀ (n : ℕ) (hist : List (Move (splitSig σ.S σ.X) (SplitState σ.S σ.X))),
      hist.length ≤ n → ∀ x, (splitWorld σ T).IsHistory (.old x) hist →
      (splitWorld σ T).isTerminal (EventGameForm.endState (.old x) hist) = true →
      (((splitWorld σ T).startSeq (.old x) hist).map fun y => (y, splitTime σ T y)).filter
          (fun p => !splitNew σ T p.1) =
        (σ.W.startSeq x (projectHist σ hist)).map fun y => (.old y, σ.t y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hist hlen x hh hend
      cases hist with
      | nil => simp [EventGameForm.startSeq, projectHist, splitNew, splitTime]
      | cons m rest =>
        rcases hh with ⟨hsrc, hmv, hh'⟩
        rw [EventGameForm.endState_cons] at hend
        have hlt : rest.length < n := by
          simp only [List.length_cons] at hlen
          omega
        cases isMove_cases σ T hmv with
        | old q hq hc =>
          have hx : q.src = x := by injection hsrc
          subst x
          change (splitWorld σ T).IsHistory (.old q.dst) rest at hh'
          change (splitWorld σ T).isTerminal (EventGameForm.endState (.old q.dst) rest) = true at hend
          have hi := ih rest.length hlt rest le_rfl q.dst hh' hend
          by_cases hw : σ.W.wp q.e q.y = true <;>
            simp [EventGameForm.startSeq, projectHist, projectMove, oldMove, splitWorld,
              SplitState.base, SplitState.baseDst, splitNew, splitTime, hw] at hi ⊢ <;> exact hi
        | cutSub q hq hc hw =>
          have hx : q.src = x := by injection hsrc
          subst x
          change (splitWorld σ T).IsHistory (.old q.dst) rest at hh'
          change (splitWorld σ T).isTerminal (EventGameForm.endState (.old q.dst) rest) = true at hend
          have hi := ih rest.length hlt rest le_rfl q.dst hh' hend
          simp [EventGameForm.startSeq, projectHist, projectMove, cutSubMove, splitWorld,
            SplitState.base, SplitState.baseDst, splitNew, splitTime, hw] at hi ⊢
          exact hi
        | first q hq =>
          have hx : q.src = x := by injection hsrc
          subst x
          cases rest with
          | nil =>
            change (splitWorld σ T).isTerminal (.cutMid q) = true at hend
            rw [split_isTerminal_mid σ T q hq] at hend
            contradiction
          | cons m' rest =>
            rcases hh' with ⟨hsrcn, hnv, hh''⟩
            obtain ⟨hq', rfl⟩ := isMove_mid_src σ T hnv hsrcn
            rw [EventGameForm.endState_cons] at hend
            change (splitWorld σ T).IsHistory (.old q.dst) rest at hh''
            change (splitWorld σ T).isTerminal (EventGameForm.endState (.old q.dst) rest) = true at hend
            have hlt' : rest.length < n := by
              simp only [List.length_cons] at hlt
              omega
            have hi := ih rest.length hlt' rest le_rfl q.dst hh'' hend
            simp [EventGameForm.startSeq, projectHist, projectMove, firstMove, secondMove,
              splitWorld, SplitState.base, SplitState.baseDst, splitNew, splitTime,
              hq.2.2] at hi ⊢
            exact hi
        | second q hq => simp [secondMove] at hsrc
  exact main hist.length hist le_rfl x

/-- Definitional projection of the refined world.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_W (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).W = splitWorld σ T := rfl

/-- Definitional projection of the refined state type.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_X (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).X = SplitState σ.S σ.X := rfl

/-- Definitional projection of the refined state times.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_t (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).t = splitTime σ T := rfl

/-- Definitional projection of the refined human record.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_H (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).H = splitRecord σ := rfl

/-- Definitional projection of the refined robot profile.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
The result is the proposition stated by the declaration.
-/
theorem splitSit_π (σ : TimedSit ℝ) (T : ℝ) : (splitSit σ T).π = splitProfile σ := rfl

/-- Definitional reduction of the old-state embedding.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem oldEmbed_eq_old (σ : TimedSit ℝ) (T : ℝ) (x : σ.X) :
    oldEmbed σ T x = SplitState.old x := rfl

/-- The filtered start-times law of the refinement is the original start-times law carried
along the old-state embedding.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hA`: the proof that the original situation is admissible
* `x`: the original state at which the declaration is read
The result is the proposition stated by the declaration.
-/
theorem split_startTimesLaw (σ : TimedSit ℝ) (T : ℝ) (hA : σ.Adm) (x : σ.X) :
    (((splitSit σ T).startTimesLaw (oldEmbed σ T x)).map fun l =>
        l.filter fun p => !splitNew σ T p.1).toFinsupp =
      ((σ.startTimesLaw x).map fun l => l.map fun p => (oldEmbed σ T p.1, p.2)).toFinsupp := by
  have hG := hA.1.1.gameWF
  have hRG := splitGameWF σ T hG hA.2
  have hRπ := splitPlain_isPolicy σ T hA.1.1 hA.1.2.1
  let oldStartO : List (Move σ.S σ.X) → List (SplitState σ.S σ.X × ℝ) :=
    fun hist => (σ.W.startSeq x hist).map fun y => (SplitState.old y, σ.t y)
  have hcompose : ∀ hist,
      (fun hist => (σ.W.startSeq x (projectHist σ hist)).map
        (fun y => (SplitState.old y, σ.t y))) hist = (oldStartO ∘ projectHist σ) hist := by
    intro hist
    rfl
  unfold TimedSit.startTimesLaw SemiMarkovSit.plainLaw
  simp only [splitSit_X, splitSit_W, splitSit_H, splitSit_π, splitSit_t, oldEmbed_eq_old]
  calc
    _ = (((splitWorld σ T).pathLawFrom
          ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x)).map
        (oldStartO ∘ projectHist σ)).toFinsupp := by
      rw [finDist_map_map]
      apply levelCEnd_toFinsupp_map_congr
      intro hist hc
      change (((splitWorld σ T).startSeq (.old x) hist).map fun y =>
        (y, splitTime σ T y)).filter (fun p => !splitNew σ T p.1) =
        (oldStartO ∘ projectHist σ) hist
      change _ = oldStartO (projectHist σ hist)
      dsimp only [oldStartO]
      obtain ⟨hh, hend, -⟩ :=
        ((splitWorld σ T).charges_pathLawFrom_iff hRG hRπ (.old x) hist).1 hc
      change (((splitWorld σ T).startSeq (.old x) hist).map fun y =>
        (y, splitTime σ T y)).filter (fun p => !splitNew σ T p.1) =
        (σ.W.startSeq x (projectHist σ hist)).map fun y => (SplitState.old y, σ.t y)
      exact startTimes_project σ T x hist hh hend
    _ = ((((splitWorld σ T).pathLawFrom
          ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x)).map
          (projectHist σ)).map oldStartO).toFinsupp :=
      congrArg FinDist.toFinsupp (finDist_map_map _ _ _).symm
    _ = Meas.map oldStartO
        (((splitWorld σ T).pathLawFrom
          ((splitRecord σ).plain (splitWorld σ T).toEventGameForm (splitProfile σ)) (.old x)).map
          (projectHist σ)).toFinsupp := by
      rw [FinDist.toFinsupp_map]
    _ = Meas.map oldStartO
        (σ.W.pathLawFrom (σ.H.plain σ.W.toEventGameForm σ.π) x).toFinsupp := by
      rw [split_pathLawFrom_project σ T hA x]
    _ = _ := by
      rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, Meas.map_map]
      congr 1
      funext hist
      change (σ.W.startSeq x hist).map (fun y => (SplitState.old y, σ.t y)) =
        ((σ.W.startSeq x hist).map (fun y => (y, σ.t y))).map
          (fun p => (oldEmbed σ T p.1, p.2))
      rw [List.map_map]
      apply List.map_congr_left
      intro y hy
      rfl

/-- The refinement is a split of the original waits, in the sense of `SplitOf`.

* `σ`: the original timed situation
* `T`: the absolute time at which waits are split
* `hA`: the proof that the original situation is admissible
The result is the proposition stated by the declaration.
-/
theorem split_splitOf (σ : TimedSit ℝ) (T : ℝ) (hA : σ.Adm) :
    σ.SplitOf (splitSit σ T) (oldEmbed σ T) (splitNew σ T) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rfl
  · intro x
    rfl
  · intro x hx
    exact hx
  · intro x hx
    exact split_startTimesLaw σ T hA x

end SMSplitExposure

end SafeAgents
