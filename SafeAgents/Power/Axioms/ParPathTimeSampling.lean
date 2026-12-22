import SafeAgents.Power.Axioms.ParPathTimeJointBlocks

namespace SafeAgents

section SamplingWaypoint

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [DecidableEq X₁] [DecidableEq X₂] [NoWait D] [WaitWF D]
  (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
  (μ : S₁.M → S₂.M) (κ : S₂.M → S₁.M) (fixed : K → D)
  (t₁ τ₁ : X₁ → K) (t₂ τ₂ : X₂ → K)

local notation "𝒫" => EventGameForm.parA G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Outside a joint phase, component 1's tracked state is the displayed state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`: the component states
* `x`: the product state
* `hx`: its phase is not joint

The result is `parHistSrc₁ x = x.1`. -/
theorem parHistSrc₁_of_not_joint {S₁ S₂ : GameSig} {X₁ X₂ : Type}
    (x : ParState S₁ S₂ X₁ X₂) (hx : parIsJointPhase x.2.2 = false) :
    parHistSrc₁ x = x.1 := by
  obtain ⟨a, b, φ⟩ := x
  cases φ <;> simp [parHistSrc₁, parIsJointPhase] at hx ⊢

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **At a resting endpoint, component 2's displayed state is its last waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `x`, `h`: the start state and product history
* `hx`: the start is outside a joint phase
* `hh`: the product history
* `hrest`: component 2 is at rest at the endpoint
* `T`: the time bound
* `ht`: the displayed component-2 time is at most `T`

The component-2 last waypoint is the displayed endpoint state. -/
theorem parHist₂_lastWaypoint_of_rest (hmatch : EventGameForm.ParMatched G₂ μ κ)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hx : parIsJointPhase x.2.2 = false) (hh : (𝒫).IsHistory x h)
    (hrest : parIsRest₂ (EventGameForm.endState x h).2.2 = true)
    (T : K) (ht : t₂ (EventGameForm.endState x h).2.1 ≤ T) :
    G₂.lastWaypointBy t₂ T x.2.1 (parHist₂ h) = (EventGameForm.endState x h).2.1 := by
  induction h using List.reverseRecOn generalizing x with
  | nil => simp [EventGameForm.lastWaypointBy, parHist₂, EventGameForm.endState]
  | append_singleton h m ih =>
    obtain ⟨hprehist, hms, hmv⟩ := parSG_isHistory_snoc (𝒫) hh
    rw [parSG_endState_snoc] at hrest ht
    rw [parSG_endState_snoc, parHist₂_snoc]
    obtain ⟨src, e, y, a, dst⟩ := m
    have hpre := hmv.1
    rcases EventGameForm.parA_isMove_cases hmatch hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -,
        rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
    all_goals
      simp only at hpre hms hsrc₁ hsrc₂
      simp only [← hsrc₁, ← hsrc₂] at hpre
    · have hr : parIsRest₂ (EventGameForm.endState x h).2.2 = true := by
        rw [← hms]
        rcases parSG_pre_in₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
          simp [hφ, parIsRest₂]
      cases hwp : G₁.wp e₁ y₁ <;> cases q <;>
        simp only [hwp, ↓reduceIte, ParPhase.after₁] at ht ⊢
      all_goals
        have ht' : t₂ (EventGameForm.endState x h).2.1 ≤ T := by
          rw [← hms]
          simpa [hsrc₂] using ht
        have hi := ih hx hprehist hr ht'
        rw [← hms] at hi
        simpa [parMove₂, hsrc₂] using hi
    · cases hwp : G₂.wp e₂ y₂ with
      | false => simp [hwp, parIsRest₂] at hrest
      | true =>
        simp only [hwp, ↓reduceIte] at hrest ht ⊢
        simp [parMove₂, lastWaypointBy_snoc, hwp, ht]
    · have hrs := parSG_pre_joint₁_rest₂ G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hpre
      have hr : parIsRest₂ (EventGameForm.endState x h).2.2 = true := by
        rw [← hms]
        exact hrs
      cases hwp : G₁.wp e₁ y₁ <;> simp only [hwp, ↓reduceIte] at ht ⊢
      all_goals
        have ht' : t₂ (EventGameForm.endState x h).2.1 ≤ T := by
          rw [← hms]
          simpa [hsrc₂] using ht
        have hi := ih hx hprehist hr ht'
        rw [← hms] at hi
        simpa [parMove₂, hsrc₂] using hi
    · cases hwp : G₂.wp e₂ y₂ with
      | false => simp [hwp, parIsRest₂] at hrest
      | true =>
        simp only [hwp, ↓reduceIte] at hrest ht ⊢
        simp [parMove₂, lastWaypointBy_snoc, hwp, ht]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **At a resting endpoint, component 1's displayed state is its last waypoint.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `x`, `h`: the start state and product history
* `hx`: the start is outside a joint phase
* `hh`: the product history
* `hrest`: component 1 is at rest at the endpoint
* `T`: the time bound
* `ht`: the displayed component-1 time is at most `T`

The component-1 last waypoint is the displayed endpoint state. -/
theorem parHist₁_lastWaypoint_of_rest (hmatch : EventGameForm.ParMatched G₂ μ κ)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hx : parIsJointPhase x.2.2 = false) (hh : (𝒫).IsHistory x h)
    (hrest : parIsRest₁ (EventGameForm.endState x h).2.2 = true)
    (T : K) (ht : t₁ (EventGameForm.endState x h).1 ≤ T) :
    G₁.lastWaypointBy t₁ T x.1 (parHist₁ h) = (EventGameForm.endState x h).1 := by
  induction h using List.reverseRecOn generalizing x with
  | nil => simp [EventGameForm.lastWaypointBy, parHist₁, EventGameForm.endState]
  | append_singleton h m ih =>
    obtain ⟨hprehist, hms, hmv⟩ := parSG_isHistory_snoc (𝒫) hh
    rw [parSG_endState_snoc] at hrest ht
    rw [parSG_endState_snoc, parHist₁_snoc]
    obtain ⟨src, e, y, a, dst⟩ := m
    have hpre := hmv.1
    rcases EventGameForm.parA_isMove_cases hmatch hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -,
        rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
    all_goals
      simp only at hpre hms hsrc₁ hsrc₂
      simp only [← hsrc₁, ← hsrc₂] at hpre
    · cases hwp : G₁.wp e₁ y₁ with
      | false => simp [hwp, parIsRest₁] at hrest
      | true =>
        simp only [hwp, ↓reduceIte] at hrest ht ⊢
        cases q <;> simp [ParPhase.after₁, parMove₁, lastWaypointBy_snoc, hwp, ht]
    · have hr : parIsRest₁ (EventGameForm.endState x h).2.2 = true := by
        rw [← hms]
        rcases parSG_pre_in₂_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
          simp [hφ, parIsRest₁]
      cases hwp : G₂.wp e₂ y₂ <;> cases q <;>
        simp only [hwp, ↓reduceIte, ParPhase.after₂] at ht ⊢
      all_goals
        have ht' : t₁ (EventGameForm.endState x h).1 ≤ T := by
          rw [← hms]
          simpa [hsrc₁] using ht
        have hi := ih hx hprehist hr ht'
        rw [← hms] at hi
        simpa [parMove₁, hsrc₁] using hi
    · cases hwp : G₁.wp e₁ y₁ <;> simp [hwp, parIsRest₁] at hrest
    · cases hwp : G₂.wp e₂ y₂ with
      | false => simp [hwp, parIsRest₁] at hrest
      | true =>
        simp only [hwp, ↓reduceIte] at hrest ht ⊢
        have hphase := parSG_pre_joint₂_phase hpre
        have hafter : parIsJointAfterPhase (EventGameForm.endState x h).2.2 = true := by
          rw [← hms]
          rcases hphase with ⟨p, hφ⟩ | hφ <;> simp [hφ, parIsJointAfterPhase]
        have hjoint : parIsJointPhase (EventGameForm.endState x h).2.2 = true :=
          parIsJointPhase_of_after hafter
        have hb := parLastJointBlock_of_endState x h hjoint
        obtain ⟨m₁, hf, hdst, hmwp⟩ := parHist₁_lastJointBlock_waypoint G₁ G₂ μ κ fixed
          t₁ τ₁ t₂ τ₂ hmatch hx hafter hprehist
        have hdstnew : m₁.dst = new := by
          rw [hdst, ← hms]
          rcases hphase with ⟨p, hφ⟩ | hφ <;> simp [hφ, parHistSrc₁]
        have hfull : parHist₁ (h ++ [
            ⟨src, Sum.inr e₂, (x₁, y₂, .joint₂ new), Sum.inr a₂, (new, x₂', .fresh)⟩]) =
            parHist₁ (parTrimJoint h) ++ parHist₁ (parLastJointBlock h) := by
          calc
            _ = parHist₁ h := by simp [parHist₁_snoc, parMove₁]
            _ = parHist₁ (parTrimJoint h ++ parTrailingJoint h) := by
              rw [parHistory_trailingJoint]
            _ = parHist₁ (parTrimJoint h) ++ parHist₁ (parTrailingJoint h) := by
              rw [parHist₁_append]
            _ = parHist₁ (parTrimJoint h) ++ parHist₁ (parLastJointBlock h) := by rw [hb]
        rw [← parHist₁_snoc, hfull, lastWaypointBy_append_of_filter _ _ _ _ _ _ hf, hdstnew]
        simp [ht]

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **Last waypoints commute with the two component-history projections.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`, `he₂`: both components' times are event times
* `x`, `h`: the start state and product history
* `hx`: the start is outside a joint phase
* `hh`: the product history
* `hI`: the sampling invariant at the start
* `T`: the common time bound

The product's last-waypoint pair is the pair of component last waypoints, trimming an incomplete
joint event from component 1's history. -/
theorem parHistPair_lastWaypoint (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hx : parIsJointPhase x.2.2 = false) (hh : (𝒫).IsHistory x h)
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ x) (T : K) :
    ((𝒫).lastWaypointBy (parTime t₁ t₂) T x h).1 =
      G₁.lastWaypointBy t₁ T x.1 (parHist₁Sample h) ∧
    ((𝒫).lastWaypointBy (parTime t₁ t₂) T x h).2.1 =
      G₂.lastWaypointBy t₂ T x.2.1 (parHist₂ h) := by
  induction h using List.reverseRecOn generalizing x with
  | nil => simp [EventGameForm.lastWaypointBy, parHist₁Sample, parTrimJoint, parHist₁, parHist₂]
  | append_singleton h m ih =>
    obtain ⟨hprehist, hms, hmv⟩ := parSG_isHistory_snoc (𝒫) hh
    have hIpre := parSampleInv_endState_of_isHistory G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
      hmatch hwe₁ hwe₂ hti₁ he₁ he₂ hprehist hI
    rw [← hms] at hIpre
    have hIpost := parSampleInv_move G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
      hmatch hwe₁ hwe₂ hti₁ he₁ he₂ hmv hIpre
    have hi := ih hx hprehist hI
    rw [lastWaypointBy_snoc]
    obtain ⟨src, e, y, a, dst⟩ := m
    have hpre := hmv.1
    rcases EventGameForm.parA_isMove_cases hmatch hmv with
      ⟨x₁, x₂, e₁, y₁, a₁, x₁', q, hmv₁, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, e₂, y₂, a₂, x₂', q, hmv₂, hsrc₁, hsrc₂, -, -, rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, old, p₂, e₁, y₁, a₁, x₁', hmv₁, hsrc₁, hsrc₂, hp₂, hold, -, -,
        rfl, rfl, rfl, rfl⟩ |
      ⟨x₁, x₂, new, e₂, y₂, a₂, x₂', hmv₂, hsrc₁, hsrc₂, hnew, -, -, rfl, rfl, rfl, rfl⟩
    all_goals
      simp only at hpre hms hsrc₁ hsrc₂
      simp only [← hsrc₁, ← hsrc₂] at hpre hIpost
    · have hwpP : (𝒫).wp (Sum.inl e₁) (y₁, src.2.1, .in₁ q) = G₁.wp e₁ y₁ := by
        simp [EventGameForm.parA, EventGameForm.parWp, ParPhase.isJoint₁]
      have hns : parIsJointPhase (EventGameForm.endState x h).2.2 = false := by
        rw [← hms]
        rcases parSG_pre_in₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
          simp [hφ, parIsJointPhase]
      have hs := parHist₁Sample_of_endState x h hns
      cases hwp : G₁.wp e₁ y₁ with
      | false =>
        rw [parHist₁Sample_snoc_nonjoint _ _ (by rfl), parHist₁_snoc, parHist₂_snoc]
        simpa [parIsJointPhase, lastWaypointBy_snoc, parMove₁, parMove₂, hwpP, hwp,
          ← hs, ← hsrc₁, ← hsrc₂] using hi
      | true =>
        have hIp : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂
            (x₁', src.2.1, ParPhase.after₁ q) := by
          simpa [hwp] using hIpost
        have hle := parTimeGuard_after₁_le G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₁
          hmv₁ hsrc₁ hwp hpre hIpre hIp
        have htime : parTime (S₁ := S₁) (S₂ := S₂) t₁ t₂
            (x₁', src.2.1, ParPhase.after₁ q) = t₁ x₁' := by
          cases q <;> exact max_eq_left hle
        have hrest : parIsRest₂ (EventGameForm.endState x h).2.2 = true := by
          rw [← hms]
          rcases parSG_pre_in₁_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
            simp [hφ, parIsRest₂]
        have hb : t₁ x₁' ≤ T → src.2.1 = G₂.lastWaypointBy t₂ T x.2.1 (parHist₂ h) := by
          intro ht
          have hb₀ := parHist₂_lastWaypoint_of_rest G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
            hmatch hx hprehist hrest T (by rw [← hms]; exact hle.trans ht)
          rw [← hms] at hb₀
          exact hb₀.symm
        rw [parHist₁Sample_snoc_nonjoint _ _ (by cases q <;> rfl), parHist₁_snoc, parHist₂_snoc]
        simp only [↓reduceIte, ← hsrc₂]
        cases q <;> rw [htime] <;>
          by_cases ht : t₁ x₁' ≤ T <;>
          simp [ParPhase.after₁, parMove₁, parMove₂, lastWaypointBy_snoc, hwpP, hwp, ← hs, ht, hi] <;> exact hb ht
    · have hwpP : (𝒫).wp (Sum.inr e₂) (src.1, y₂, .in₂ q) = G₂.wp e₂ y₂ := rfl
      have hns : parIsJointPhase (EventGameForm.endState x h).2.2 = false := by
        rw [← hms]
        rcases parSG_pre_in₂_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
          simp [hφ, parIsJointPhase]
      have hs := parHist₁Sample_of_endState x h hns
      cases hwp : G₂.wp e₂ y₂ with
      | false =>
        rw [parHist₁Sample_snoc_nonjoint _ _ (by rfl), parHist₁_snoc, parHist₂_snoc]
        simpa [parIsJointPhase, lastWaypointBy_snoc, parMove₁, parMove₂, hwpP, hwp,
          ← hs, ← hsrc₁, ← hsrc₂] using hi
      | true =>
        have hIp : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂
            (src.1, x₂', ParPhase.after₂ q) := by
          simpa [hwp] using hIpost
        have hle := parTimeGuard_after₂_le G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₂
          hmv₂ hsrc₂ hwp hpre hIpre hIp
        have htime : parTime (S₁ := S₁) (S₂ := S₂) t₁ t₂
            (src.1, x₂', ParPhase.after₂ q) = t₂ x₂' := by
          cases q <;> exact max_eq_right hle
        have hrest : parIsRest₁ (EventGameForm.endState x h).2.2 = true := by
          rw [← hms]
          rcases parSG_pre_in₂_phase G₁ G₂ t₁ τ₁ τ₂ hpre with hφ | hφ | ⟨p, hφ⟩ | ⟨p, hφ⟩ <;>
            simp [hφ, parIsRest₁]
        have hb : t₂ x₂' ≤ T → src.1 = G₁.lastWaypointBy t₁ T x.1 (parHist₁Sample h) := by
          intro ht
          have hb₀ := parHist₁_lastWaypoint_of_rest G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
            hmatch hx hprehist hrest T (by rw [← hms]; exact hle.trans ht)
          rw [← hms] at hb₀
          rw [hs]
          exact hb₀.symm
        rw [parHist₁Sample_snoc_nonjoint _ _ (by cases q <;> rfl), parHist₁_snoc, parHist₂_snoc]
        simp only [↓reduceIte, ← hsrc₁]
        cases q <;> rw [htime] <;>
          by_cases ht : t₂ x₂' ≤ T <;>
          simp [ParPhase.after₂, parMove₁, parMove₂, lastWaypointBy_snoc, hwpP, hwp, ← hs, ht, hi] <;> exact hb ht
    · have hwpP : (𝒫).wp (Sum.inl e₁) (y₁, src.2.1, .joint₁ old p₂) = false := by
        simp [EventGameForm.parA, EventGameForm.parWp, ParPhase.isJoint₁]
      cases hwp : G₁.wp e₁ y₁ <;>
        rw [parHist₁Sample_snoc_joint _ _ (by rfl), parHist₂_snoc] <;>
        simpa [parIsJointPhase, lastWaypointBy_snoc, parMove₂, hwpP, hwp,
          ← hsrc₁, ← hsrc₂] using hi
    · have hwpP : (𝒫).wp (Sum.inr e₂) (src.1, y₂, .joint₂ new) = G₂.wp e₂ y₂ := rfl
      cases hwp : G₂.wp e₂ y₂ with
      | false =>
        rw [parHist₁Sample_snoc_joint _ _ (by rfl), parHist₂_snoc]
        simpa [parIsJointPhase, lastWaypointBy_snoc, parMove₂, hwpP, hwp,
          ← hsrc₁, ← hsrc₂] using hi
      | true =>
        simp only [hwp, ↓reduceIte] at hIpost ⊢
        have hphase := parSG_pre_joint₂_phase hpre
        have hafter : parIsJointAfterPhase (EventGameForm.endState x h).2.2 = true := by
          rw [← hms]
          rcases hphase with ⟨p, hφ⟩ | hφ <;> simp [hφ, parIsJointAfterPhase]
        have hjoint : parIsJointPhase (EventGameForm.endState x h).2.2 = true :=
          parIsJointPhase_of_after hafter
        have hb := parLastJointBlock_of_endState x h hjoint
        obtain ⟨m₁, hf, hdst, hmwp⟩ := parHist₁_lastJointBlock_waypoint G₁ G₂ μ κ fixed
          t₁ τ₁ t₂ τ₂ hmatch hx hafter hprehist
        have hdstnew : m₁.dst = new := by
          rw [hdst, ← hms]
          rcases hphase with ⟨p, hφ⟩ | hφ <;> simp [hφ, parHistSrc₁]
        have htimes := parTimeGuard_joint₂_time G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ he₂
          hmv₂ hsrc₂ hwp hpre hIpre
        have hfull : parHist₁ (h ++ [
            ⟨src, Sum.inr e₂, (x₁, y₂, .joint₂ new), Sum.inr a₂, (new, x₂', .fresh)⟩]) =
            parHist₁Sample h ++ parHist₁ (parLastJointBlock h) := by
          calc
            _ = parHist₁ h := by simp [parHist₁_snoc, parMove₁]
            _ = parHist₁ (parTrimJoint h ++ parTrailingJoint h) := by
              rw [parHistory_trailingJoint]
            _ = parHist₁ (parTrimJoint h) ++ parHist₁ (parTrailingJoint h) := by
              rw [parHist₁_append]
            _ = parHist₁Sample h ++ parHist₁ (parLastJointBlock h) := by
              rw [hb]
              rfl
        rw [parHist₁Sample_snoc_nonjoint _ _ (by rfl), hfull,
          lastWaypointBy_append_of_filter _ _ _ _ _ _ hf, parHist₂_snoc]
        by_cases ht : t₂ x₂' ≤ T <;>
          simp [lastWaypointBy_snoc, parMove₂, hwpP, hwp, hdstnew, htimes, parTime,
            ← hsrc₁, ht, hi]

/-- **The product move law is a probability at every nonterminal state.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hG₁`, `hG₂`: the component forms are well formed
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `σP`: a product state policy
* `hσP`: it is a policy at the draws
* `x`: the product state
* `ht`: the state is not terminal

This uses only the component forms, not well-formedness of the product's waiting laws. -/
theorem parSG_moveLaw_isProb (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hmatch : EventGameForm.ParMatched G₂ μ κ) {σP : StatePolicy (GameSig.par S₁ S₂ κ)
      (ParState S₁ S₂ X₁ X₂) K}
    (hσP : σP.IsPolicyAtDraws 𝒫) {x : ParState S₁ S₂ X₁ X₂}
    (ht : (𝒫).isTerminal x = false) : ((𝒫).moveLaw σP x).IsProb := by
  have hp : ((𝒫).pre x).IsProb := by
    rcases EventGameForm.parSG_parPre_isProb_or_nil (G₁ := G₁) (G₂ := G₂)
      (t₁ := t₁) (τ₁ := τ₁) (τ₂ := τ₂) hG₁ hG₂ x with hp | he
    · exact hp
    · exfalso
      have ht' : (𝒫).isTerminal x = true := by
        simpa [EventGameForm.isTerminal, EventGameForm.parA, List.isEmpty_iff, GameSig.par] using he
      simp [ht] at ht'
  refine FinDist.IsProb.bind hp (fun ⟨⟨e, y⟩, w⟩ hp' hw => ?_)
  have hc : ((𝒫).pre x).Charges (e, y) := ⟨w, hp', hw⟩
  have hmnu : (𝒫).menuAt e y ≠ [] := by
    rcases parSG_pre_charges G₁ G₂ t₁ τ₁ τ₂ hc with ⟨e₁, z₁, he, hc₁⟩ | ⟨e₂, z₂, he, hc₂⟩
    · change e = Sum.inl e₁ at he
      subst e
      show (G₁.menuAt e₁ y.1).map Sum.inl ≠ []
      simpa using (hG₁.menu_ok _ _ hc₁).1
    · change e = Sum.inr e₂ at he
      subst e
      show (S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr ≠ []
      rw [hmatch _ _ hc₂]
      simpa [EventGameForm.menuAt, EventGameForm.infoAt] using (hG₂.menu_ok _ _ hc₂).1
  refine FinDist.IsProb.bind (hσP.prob x (e, y) hc hmnu) (fun q hq hqw => ?_)
  obtain ⟨a, w'⟩ := q
  have ha : a ∈ (𝒫).menuAt e y := hσP.onMenu _ _ a ⟨w', hq, hqw⟩
  simp only at ha ⊢
  rcases parSG_pre_charges G₁ G₂ t₁ τ₁ τ₂ hc with ⟨e₁, z₁, he, hc₁⟩ | ⟨e₂, z₂, he, hc₂⟩
  · change e = Sum.inl e₁ at he
    subst e
    change a ∈ (G₁.menuAt e₁ y.1).map Sum.inl at ha
    obtain ⟨a₁, ha₁, rfl⟩ := List.mem_map.1 ha
    exact ((hG₁.land_prob _ _ hc₁ a₁ ha₁).map _).map _
  · change e = Sum.inr e₂ at he
    subst e
    change a ∈ (S₂.menu e₂ (G₂.info (μ (κ (S₂.owner e₂))) y.2.1)).map Sum.inr at ha
    rw [hmatch _ _ hc₂] at ha
    obtain ⟨a₂, ha₂, rfl⟩ := List.mem_map.1 ha
    exact ((hG₂.land_prob _ _ hc₂ a₂ ha₂).map _).map _

/-- **A nonterminal product state has a charged move, without product waiting-law WF.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hG₁`, `hG₂`: the component forms are well formed
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `σP`: a product state policy
* `hσP`: it is a policy at the draws
* `x`: the product state
* `ht`: the state is not terminal

The result is a product move with source `x`. -/
theorem parSG_exists_move (hG₁ : G₁.WF) (hG₂ : G₂.WF)
    (hmatch : EventGameForm.ParMatched G₂ μ κ) {σP : StatePolicy (GameSig.par S₁ S₂ κ)
      (ParState S₁ S₂ X₁ X₂) K}
    (hσP : σP.IsPolicyAtDraws 𝒫) {x : ParState S₁ S₂ X₁ X₂}
    (ht : (𝒫).isTerminal x = false) : ∃ m, (𝒫).IsMove m ∧ m.src = x := by
  have hprob := parSG_moveLaw_isProb G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hG₁ hG₂ hmatch hσP ht
  have : ∃ q ∈ ((𝒫).moveLaw σP x).entries, q.2 ≠ 0 := by
    by_contra hc
    simp only [not_exists, not_and, ne_eq, not_not] at hc
    have h0 : ((𝒫).moveLaw σP x).mass = 0 := List.sum_eq_zero fun w hw => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hw
      exact hc q hq
    rw [hprob.2] at h0
    exact one_ne_zero h0
  obtain ⟨q, hq, hw⟩ := this
  obtain ⟨hs, hm, -⟩ := (𝒫).moveLaw_charges hσP.onMenu ⟨q.2, hq, hw⟩
  exact ⟨q.1, hm, hs⟩

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- **At a terminal history, the product waypoint pair is the pair of component waypoints.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`: the ordered scalars
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`: `D` has a law of no wait
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`: component 1's time is in its state
* `he₁`, `he₂`: both components' times are event times
* `x`, `h`: the start state and product history
* `hx`: the start is outside a joint phase
* `hh`: the product history
* `hI`: the sampling invariant at the start
* `ht`: the endpoint is terminal
* `T`: the common time bound

The result uses the full component-1 history because terminal histories need no trimming. -/
theorem parHistPair_lastWaypoint_terminal (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {x : ParState S₁ S₂ X₁ X₂}
    {h : List (Move (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂))}
    (hx : parIsJointPhase x.2.2 = false) (hh : (𝒫).IsHistory x h)
    (hI : parSampleInv G₁ G₂ t₁ τ₁ t₂ τ₂ x)
    (ht : (𝒫).isTerminal (EventGameForm.endState x h) = true) (T : K) :
    (((𝒫).lastWaypointBy (parTime t₁ t₂) T x h).1,
      ((𝒫).lastWaypointBy (parTime t₁ t₂) T x h).2.1) =
    (G₁.lastWaypointBy t₁ T x.1 (parHist₁ h), G₂.lastWaypointBy t₂ T x.2.1 (parHist₂ h)) := by
  have hIend := parSampleInv_endState_of_isHistory G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hwe₁ hwe₂ hti₁ he₁ he₂ hh hI
  have hs := parHist₁Sample_of_terminal G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂ hIend ht
  have hwp := parHistPair_lastWaypoint G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hwe₁ hwe₂ hti₁ he₁ he₂ hx hh hI T
  rw [hs] at hwp
  exact Prod.ext hwp.1 hwp.2

/-- **The joint sampling law at one common time is the product of the component laws.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: the component forms are well formed
* `hPrank`: the product rank law
* `hPmove`: a charged product move exists at each nonterminal state
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`, `he₁`, `he₂`: state/event-time assumptions
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσP`, `hσ₁`, `hσ₂`: the policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `x₁`, `x₂`: the component start states
* `hx`: their times agree
* `T`: the common time

The result is equality of the product-state law and the independent component-state laws. -/
theorem parSG_stateAt_prod_of_waypointEnd (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (hPrank : (𝒫).RankLaw)
    (hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσP : σP.IsPolicyAtDraws 𝒫) (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂) (T : K) :
    (((𝒫).stateAt (parTime t₁ t₂) T σP (x₁, x₂, .fresh)).map fun x => (x.1, x.2.1)).toFinsupp =
      ((G₁.stateAt t₁ T σ₁ x₁).prod (G₂.stateAt t₂ T σ₂ x₂)).toFinsupp := by
  apply parSG_toFinsupp_eq_of_expect_eq
  intro f
  have hp := parSG_pathLawFrom_map_projPair_fresh G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hG₁ hG₂ hPrank hPmove hwe₁ hwe₂ hti₁ he₁ hσP hσ₁ hσ₂ hpol₁ hpol₂ x₁ x₂
  let F : List (Move S₁ X₁) × List (Move S₂ X₂) → K := fun q =>
    f (G₁.lastWaypointBy t₁ T x₁ q.1, G₂.lastWaypointBy t₂ T x₂ q.2)
  have hpExp := congrArg (fun d : Meas K (List (Move S₁ X₁) × List (Move S₂ X₂)) => d.expect F) hp
  rw [FinDist.expect_toFinsupp, FinDist.expect_toFinsupp, FinDist.expect_map] at hpExp
  simp only [FinDist.prod, FinDist.expect_bind, FinDist.expect_map, F, parHistPair] at hpExp
  simp only [EventGameForm.stateAt, FinDist.expect_map, FinDist.prod, FinDist.expect_bind]
  rw [← hpExp]
  apply FinDist.expect_congr
  rintro ⟨h, w⟩ hm hw
  have hc : ((𝒫).pathLawFrom σP (x₁, x₂, .fresh)).Charges h := ⟨w, hm, hw⟩
  obtain ⟨hh, ht, hact⟩ := (parSG_charges_pathLawFrom_iff G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hPrank hPmove hσP (x₁, x₂, .fresh) h).1 hc
  have hrel := parHistPair_lastWaypoint_terminal G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hwe₁ hwe₂ hti₁ he₁ he₂ (by rfl) hh (parSampleInv_fresh G₁ G₂ t₁ τ₁ t₂ τ₂ hx) ht T
  exact congrArg f hrel

/-- **The joint sampling law at finitely many common times is the independent joint law.**

* `S₁`, `S₂`: the signatures
* `X₁`, `X₂`, `K`, `D`: the states, scalars and waiting laws
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `[DecidableEq X₁]`, `[DecidableEq X₂]`: decidable state equality
* `[NoWait D]`, `[WaitWF D]`: the no-wait law and well-formed waiting laws
* `G₁`, `G₂`, `μ`, `κ`, `fixed`, `t₁`, `τ₁`, `t₂`, `τ₂`: the data of the race product
* `hmatch`: every owner of a component-2 draw is matched back to itself
* `hG₁`, `hG₂`: the component forms are well formed
* `hPrank`: the product rank law
* `hPmove`: a charged product move exists at each nonterminal state
* `hwe₁`, `hwe₂`: every component play ends with a waypoint move
* `hti₁`, `he₁`, `he₂`: state/event-time assumptions
* `σP`, `σ₁`, `σ₂`: state policies of the product and its components
* `hσP`, `hσ₁`, `hσ₂`: the policies are policies at the draws
* `hpol₁`, `hpol₂`: the product policy plays the component policies
* `x₁`, `x₂`: the component start states
* `hx`: their times agree
* `Ts`: the common times

The result is equality of the joint law of sampled state pairs and the zipped independent laws. -/
theorem parSG_statesAt_prod_of_waypointEnd (hmatch : EventGameForm.ParMatched G₂ μ κ)
    (hG₁ : G₁.WF) (hG₂ : G₂.WF) (hPrank : (𝒫).RankLaw)
    (hPmove : parSGMoveExistence G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂)
    (hwe₁ : G₁.WaypointBeforeEnd) (hwe₂ : G₂.WaypointBeforeEnd)
    (hti₁ : G₁.TimeInState fixed t₁)
    (he₁ : G₁.EventTimes t₁ τ₁) (he₂ : G₂.EventTimes t₂ τ₂)
    {σP : StatePolicy (GameSig.par S₁ S₂ κ) (ParState S₁ S₂ X₁ X₂) K}
    {σ₁ : StatePolicy S₁ X₁ K} {σ₂ : StatePolicy S₂ X₂ K}
    (hσP : σP.IsPolicyAtDraws 𝒫) (hσ₁ : σ₁.IsPolicyAtDraws G₁) (hσ₂ : σ₂.IsPolicyAtDraws G₂)
    (hpol₁ : ∀ e y, σP (Sum.inl e) y = (σ₁ e y.1).map Sum.inl)
    (hpol₂ : ∀ e y, μ (κ (S₂.owner e)) = S₂.owner e →
      σP (Sum.inr e) y = (σ₂ e y.2.1).map Sum.inr)
    {x₁ : X₁} {x₂ : X₂} (hx : t₁ x₁ = t₂ x₂) (Ts : List K) :
    (((𝒫).statesAt (parTime t₁ t₂) Ts σP (x₁, x₂, .fresh)).map fun l =>
      l.map fun x => (x.1, x.2.1)).toFinsupp =
      (((G₁.statesAt t₁ Ts σ₁ x₁).prod (G₂.statesAt t₂ Ts σ₂ x₂)).map
        fun p => p.1.zip p.2).toFinsupp := by
  apply parSG_toFinsupp_eq_of_expect_eq
  intro f
  have hp := parSG_pathLawFrom_map_projPair_fresh G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hG₁ hG₂ hPrank hPmove hwe₁ hwe₂ hti₁ he₁ hσP hσ₁ hσ₂ hpol₁ hpol₂ x₁ x₂
  let F : List (Move S₁ X₁) × List (Move S₂ X₂) → K := fun q =>
    f ((Ts.map fun T => G₁.lastWaypointBy t₁ T x₁ q.1).zip
      (Ts.map fun T => G₂.lastWaypointBy t₂ T x₂ q.2))
  have hpExp := congrArg (fun d : Meas K (List (Move S₁ X₁) × List (Move S₂ X₂)) => d.expect F) hp
  rw [FinDist.expect_toFinsupp, FinDist.expect_toFinsupp, FinDist.expect_map] at hpExp
  simp only [FinDist.prod, FinDist.expect_bind, FinDist.expect_map, F, parHistPair] at hpExp
  simp only [EventGameForm.statesAt, FinDist.expect_map, FinDist.prod, FinDist.expect_bind]
  rw [← hpExp]
  apply FinDist.expect_congr
  rintro ⟨h, w⟩ hm hw
  have hc : ((𝒫).pathLawFrom σP (x₁, x₂, .fresh)).Charges h := ⟨w, hm, hw⟩
  obtain ⟨hh, ht, hact⟩ := (parSG_charges_pathLawFrom_iff G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hPrank hPmove hσP (x₁, x₂, .fresh) h).1 hc
  have hrel (T : K) := parHistPair_lastWaypoint_terminal G₁ G₂ μ κ fixed t₁ τ₁ t₂ τ₂
    hmatch hwe₁ hwe₂ hti₁ he₁ he₂ (by rfl) hh (parSampleInv_fresh G₁ G₂ t₁ τ₁ t₂ τ₂ hx) ht T
  have hz (l : List K) :
      (l.map fun T => (G₁.lastWaypointBy t₁ T x₁ (parHist₁ h),
        G₂.lastWaypointBy t₂ T x₂ (parHist₂ h))) =
      (l.map fun T => G₁.lastWaypointBy t₁ T x₁ (parHist₁ h)).zip
        (l.map fun T => G₂.lastWaypointBy t₂ T x₂ (parHist₂ h)) := by
    induction l with
    | nil => rfl
    | cons T l ih => simp [ih]
  apply congrArg f
  simp only [List.map_map, Function.comp_def]
  calc
    _ = Ts.map (fun T => (G₁.lastWaypointBy t₁ T x₁ (parHist₁ h),
        G₂.lastWaypointBy t₂ T x₂ (parHist₂ h))) := by
      apply List.map_congr_left
      intro T hT
      exact hrel T
    _ = _ := hz Ts

end SamplingWaypoint

end SafeAgents
