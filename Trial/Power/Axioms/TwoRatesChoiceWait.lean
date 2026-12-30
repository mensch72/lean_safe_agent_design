import Trial.Power.Axioms.TwoRatesChoices
import Trial.Power.Axioms.TwoRatesWait

/-!
# Two rates: choices during the wait in the hierarchy of one model

`notes/two-rates.md`, Section 3 ("Choices during the wait"): let a person have `m` choices at
each stay. If goals are courses of events, the factor is `m a` in place of `a`
(`choiceWaitModel`: the `m` choices are `m` waypoints of the same next state). If goals are
states, the waypoint is the landing state alone (`stateWaitModel`: the waypoints record no
choice), and the factor `a` stays.

* **`choiceWaitModel`**, **`choiceWaitHier`**: the model of `m` choices at each stay with `m`
  waypoints `(some i, x + 1)` (`i : Fin m`); its count is
  `choiceWaitHier_count`: `V x = waitCount (m * expFactor ωH d ^ ζ) V0 (K − x)`.
* **`stateWaitModel`**, **`stateWaitHier`**: the same `m` choices but with the landing state as
  the only waypoint; its count is `stateWaitHier_count`:
  `V x = waitCount (expFactor ωH d ^ ζ) V0 (K − x)`.
* **`choiceWait_course_A_iff`**, **`stateWait_state_A_iff`**: with `m` choices the condition
  `m a < g` is `ω_r + ln m / d < ζ ω_H` (goals as courses); with goals as states it is
  `ω_r < ζ ω_H`.
-/

namespace SafeAgents

namespace TwoRates

open Finset Filter

open Classical in
/-- **The model of a wait with `m` choices at each stay, goals as courses of events**: the states
are `0, 1, …`, the states `x ≥ K` are terminal, and at `x < K` the `m` choices are `m` distinct
waypoints `(some i, x + 1)` of the next state, each of duration `d` and weight `1`. -/
noncomputable def choiceWaitModel (K : ℕ) (d : ℝ) (m : ℕ) :
    WayModel ℝ ℝ Unit (Fin m) Unit ℕ where
  terminal x := decide (K ≤ x)
  stateW _ := 1
  actW _ _ := 1
  ways _ x := if x < K then Finset.univ.image (fun i : Fin m => ((some i : Option (Fin m)), x + 1))
    else ∅
  aimLaw _ _ _ := Meas.pure d
  moveLaw x := Meas.pure (d, if x < K then x + 1 else x)
  robotMenu _ := {()}
  moveLawOf x _ := Meas.pure (d, if x < K then x + 1 else x)
  rank x := K - x

/-- the waypoints of the wait with choices at `x < K` are the `m` choices. -/
theorem choiceWaitModel_ways (K : ℕ) (d : ℝ) (m : ℕ) (x : ℕ) (hx : x < K) :
    (choiceWaitModel K d m).ways () x =
      Finset.univ.image (fun i : Fin m => ((some i : Option (Fin m)), x + 1)) := by
  simp [choiceWaitModel, hx]

/-- the waypoints of the wait with choices at `K ≤ x` are none. -/
theorem choiceWaitModel_ways_empty (K : ℕ) (d : ℝ) (m : ℕ) (x : ℕ) (hx : K ≤ x) :
    (choiceWaitModel K d m).ways () x = ∅ := by
  simp [choiceWaitModel, show ¬ x < K by omega]

/-- the terminal states of the wait with choices are those from `K` on. -/
theorem choiceWaitModel_terminal (K : ℕ) (d : ℝ) (m : ℕ) (x : ℕ) (hx : K ≤ x) :
    (choiceWaitModel K d m).terminal x = true := by
  simp [choiceWaitModel, hx]

/-- the states below `K` are not terminal. -/
theorem choiceWaitModel_terminal_ne (K : ℕ) (d : ℝ) (m : ℕ) (x : ℕ) (hx : ¬ K ≤ x) :
    (choiceWaitModel K d m).terminal x = false := by
  have hlt : x < K := not_le.mp hx
  simp [choiceWaitModel, hlt]

/-- the move of the wait with choices at `x < K` is the pure law of `(d, x + 1)`. -/
theorem choiceWaitModel_moveLaw (K : ℕ) (d : ℝ) (m : ℕ) (x : ℕ) (hx : ¬ K ≤ x) :
    (choiceWaitModel K d m).moveLaw x = Meas.pure (d, x + 1) := by
  have hlt : x < K := not_le.mp hx
  simp [choiceWaitModel, hlt]

/-- **The rank law of the wait with choices**: every stay lowers `K − x`. -/
theorem choiceWaitModel_rankLaw (K : ℕ) (d : ℝ) (m : ℕ) :
    (choiceWaitModel K d m).RankLaw := by
  intro x hx h y hy
  have hx' : ¬ K ≤ x := by simpa [choiceWaitModel] using hx
  have hlt : x < K := not_le.mp hx'
  rw [choiceWaitModel_ways K d m x hlt] at hy
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
  obtain ⟨i, rfl⟩ := hy
  simp only [choiceWaitModel]
  omega

/-- the moves of the wait with choices lower the rank. -/
theorem choiceWaitModel_flow (K : ℕ) (d : ℝ) (m : ℕ) :
    ∀ x, (choiceWaitModel K d m).terminal x = false →
      ∀ mm ∈ ((choiceWaitModel K d m).moveLaw x).support,
        (choiceWaitModel K d m).rank mm.2 < (choiceWaitModel K d m).rank x := by
  intro x hx mm hm
  have hx' : ¬ K ≤ x := by simpa [choiceWaitModel] using hx
  rw [choiceWaitModel_moveLaw K d m x hx'] at hm
  have hm' : mm = (d, x + 1) := by
    simpa [Meas.pure] using Finsupp.support_single_subset hm
  subst hm'
  have hlt : x < K := not_le.mp hx'
  simp only [choiceWaitModel]
  omega

/-- **The data of the wait with choices are sound.** -/
theorem choiceWaitModel_sound (K : ℕ) (d : ℝ) (m : ℕ) :
    (choiceWaitModel K d m).Sound where
  stateW_pos _ := zero_lt_one
  actW_pos _ _ := zero_lt_one
  aim_sub _ _ _ := ⟨(Meas.isProb_pure _).1, (Meas.isProb_pure (K := ℝ) _).2.le⟩
  move_prob _ _ := Meas.isProb_pure _
  menu_nonempty _ _ := ⟨(), Finset.mem_singleton_self _⟩
  moveOf_prob _ _ _ _ := Meas.isProb_pure _

/-- **The hierarchy of the wait with `m` choices**: one model, one person of weight 1. -/
noncomputable def choiceWaitHier (K : ℕ) (d : ℝ) (m : ℕ) :
    Hierarchy ℝ ℝ Unit (Fin m) Unit Unit (fun _ => ℕ) :=
  Hierarchy.single (choiceWaitModel K d m) (fun _ => 1)

theorem choiceWaitHier_lawful (K : ℕ) (d : ℝ) (m : ℕ) :
    (choiceWaitHier K d m).Lawful :=
  Hierarchy.single_lawful (choiceWaitModel_rankLaw K d m) (fun _ => 1)

theorem choiceWaitHier_sound (K : ℕ) (d : ℝ) (m : ℕ) :
    (choiceWaitHier K d m).Sound :=
  Hierarchy.single_sound (choiceWaitModel_sound K d m) (fun _ => zero_lt_one)

theorem choiceWaitHier_flowLaw (K : ℕ) (d : ℝ) (m : ℕ) :
    (choiceWaitHier K d m).FlowLaw :=
  Hierarchy.single_flowLaw (choiceWaitModel_flow K d m) (fun _ => 1)

/-- the term of a waypoint of the wait with choices is `a = expFactor ωH d ^ ζ`. -/
theorem choiceWaitModel_wayTerm (K : ℕ) (d : ℝ) (m : ℕ) (ζ ωH : ℝ) (x : ℕ) (i : Fin m) :
    (choiceWaitModel K d m).wayTerm (termReal ζ) 1 (expFactor ωH) () x
        ((some i : Option (Fin m)), x + 1) = expFactor ωH d ^ ζ := by
  have h1 : (choiceWaitModel K d m).wayW () ((some i : Option (Fin m)), x + 1) / 1 = 1 := by
    simp [WayModel.wayW, choiceWaitModel]
  have h2 : (choiceWaitModel K d m).aimQ (expFactor ωH) () x
        ((some i : Option (Fin m)), x + 1) = expFactor ωH d := by
    show Meas.expect (Meas.pure d) (expFactor ωH) = expFactor ωH d
    exact Meas.expect_pure _ _
  rw [WayModel.wayTerm, h1, h2, termReal, Real.one_rpow, one_mul]

/-- the count at the edge of the wait with choices is the continuation count. -/
theorem choiceWaitHier_count_edge (K : ℕ) (d : ℝ) (m : ℕ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) :
    (choiceWaitHier K d m).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), K⟩] =
      Vbar () [⟨(), K⟩] := by
  refine (choiceWaitHier K d m).count_edge (termReal ζ) 1 (expFactor ωH) Vbar () ?_ ?_
  · exact Hierarchy.single_hand_one (choiceWaitModel K d m) (fun _ => 1) ⟨(), K⟩
  · show (choiceWaitModel K d m).terminal K = true
    exact choiceWaitModel_terminal K d m K (le_refl K)

/-- the step of the count of the wait with choices:
`V x = 1 + m a V (x + 1)` below the edge. -/
theorem choiceWaitHier_count_step (K : ℕ) (d : ℝ) (m : ℕ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x < K) :
    (choiceWaitHier K d m).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x⟩] =
      1 + (m : ℝ) * expFactor ωH d ^ ζ *
        (choiceWaitHier K d m).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x + 1⟩] := by
  have hh : (choiceWaitHier K d m).hand [⟨(), x⟩] = none :=
    Hierarchy.single_hand_one (choiceWaitModel K d m) (fun _ => 1) ⟨(), x⟩
  have ht : ((choiceWaitHier K d m).model ()).terminal x = false :=
    choiceWaitModel_terminal_ne K d m x (by omega)
  rw [(choiceWaitHier K d m).count_move (choiceWaitHier_lawful K d m).hand
    (choiceWaitHier_lawful K d m).way (termReal ζ) 1 (expFactor ωH) Vbar () hh ht]
  simp only [choiceWaitHier, Hierarchy.single]
  rw [choiceWaitModel_ways K d m x hx]
  rw [Finset.sum_image (fun i _ j _ h => Option.some.inj (congrArg Prod.fst h))]
  rw [Finset.sum_congr rfl (fun i _ => by rw [choiceWaitModel_wayTerm K d m ζ ωH x i])]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The count of a wait with `m` choices at every stay, goals as courses of events**:
`V x = waitCount (m * expFactor ωH d ^ ζ) V0 (K − x)`. -/
theorem choiceWaitHier_count (K : ℕ) (d : ℝ) (m : ℕ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) :
    ∀ j x : ℕ, x + j = K →
      (choiceWaitHier K d m).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x⟩] =
        waitCount ((m : ℝ) * expFactor ωH d ^ ζ) (Vbar () [⟨(), K⟩]) j := by
  intro j
  induction j with
  | zero =>
    intro x hx
    have hxK : x = K := by omega
    rw [hxK]
    simpa [waitCount] using choiceWaitHier_count_edge K d m ζ ωH Vbar
  | succ j ih =>
    intro x hx
    have hlt : x < K := by omega
    rw [choiceWaitHier_count_step K d m ζ ωH Vbar x hlt]
    rw [ih (x + 1) (by omega), waitCount_succ]

theorem choiceWaitHier_count_at (K : ℕ) (d : ℝ) (m : ℕ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x ≤ K) :
    (choiceWaitHier K d m).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x⟩] =
      waitCount ((m : ℝ) * expFactor ωH d ^ ζ) (Vbar () [⟨(), K⟩]) (K - x) :=
  choiceWaitHier_count K d m ζ ωH Vbar (K - x) x (by omega)


open Classical in
/-- **The model of a wait with `m` choices at each stay, goals as states**: the states are
`0, 1, …`, the states `x ≥ K` are terminal, and at `x < K` the only waypoint is the landing state
`(none, x + 1)`; the `m` choices are not recorded in the waypoint. -/
noncomputable def stateWaitModel (K : ℕ) (d : ℝ) (m : ℕ) :
    WayModel ℝ ℝ Unit (Fin m) Unit ℕ where
  terminal x := decide (K ≤ x)
  stateW _ := 1
  actW _ _ := 1
  ways _ x := if x < K then {((none : Option (Fin m)), x + 1)} else ∅
  aimLaw _ _ _ := Meas.pure d
  moveLaw x := Meas.pure (d, if x < K then x + 1 else x)
  robotMenu _ := {()}
  moveLawOf x _ := Meas.pure (d, if x < K then x + 1 else x)
  rank x := K - x

theorem stateWaitModel_ways (K : ℕ) (d : ℝ) (m : ℕ) (x : ℕ) (hx : x < K) :
    (stateWaitModel K d m).ways () x = {((none : Option (Fin m)), x + 1)} := by
  simp [stateWaitModel, hx]

theorem stateWaitModel_terminal (K : ℕ) (d : ℝ) (m : ℕ) (x : ℕ) (hx : K ≤ x) :
    (stateWaitModel K d m).terminal x = true := by
  simp [stateWaitModel, hx]

theorem stateWaitModel_terminal_ne (K : ℕ) (d : ℝ) (m : ℕ) (x : ℕ) (hx : ¬ K ≤ x) :
    (stateWaitModel K d m).terminal x = false := by
  have hlt : x < K := not_le.mp hx
  simp [stateWaitModel, hlt]

theorem stateWaitModel_moveLaw (K : ℕ) (d : ℝ) (m : ℕ) (x : ℕ) (hx : ¬ K ≤ x) :
    (stateWaitModel K d m).moveLaw x = Meas.pure (d, x + 1) := by
  have hlt : x < K := not_le.mp hx
  simp [stateWaitModel, hlt]

theorem stateWaitModel_rankLaw (K : ℕ) (d : ℝ) (m : ℕ) :
    (stateWaitModel K d m).RankLaw := by
  intro x hx h y hy
  have hx' : ¬ K ≤ x := by simpa [stateWaitModel] using hx
  have hlt : x < K := not_le.mp hx'
  rw [stateWaitModel_ways K d m x hlt, Finset.mem_singleton] at hy
  subst hy
  simp only [stateWaitModel]
  omega

theorem stateWaitModel_flow (K : ℕ) (d : ℝ) (m : ℕ) :
    ∀ x, (stateWaitModel K d m).terminal x = false →
      ∀ mm ∈ ((stateWaitModel K d m).moveLaw x).support,
        (stateWaitModel K d m).rank mm.2 < (stateWaitModel K d m).rank x := by
  intro x hx mm hm
  have hx' : ¬ K ≤ x := by simpa [stateWaitModel] using hx
  rw [stateWaitModel_moveLaw K d m x hx'] at hm
  have hm' : mm = (d, x + 1) := by
    simpa [Meas.pure] using Finsupp.support_single_subset hm
  subst hm'
  have hlt : x < K := not_le.mp hx'
  simp only [stateWaitModel]
  omega

theorem stateWaitModel_sound (K : ℕ) (d : ℝ) (m : ℕ) :
    (stateWaitModel K d m).Sound where
  stateW_pos _ := zero_lt_one
  actW_pos _ _ := zero_lt_one
  aim_sub _ _ _ := ⟨(Meas.isProb_pure _).1, (Meas.isProb_pure (K := ℝ) _).2.le⟩
  move_prob _ _ := Meas.isProb_pure _
  menu_nonempty _ _ := ⟨(), Finset.mem_singleton_self _⟩
  moveOf_prob _ _ _ _ := Meas.isProb_pure _

/-- **The hierarchy of the wait with `m` choices, goals as states**: one model, one person. -/
noncomputable def stateWaitHier (K : ℕ) (d : ℝ) (m : ℕ) :
    Hierarchy ℝ ℝ Unit (Fin m) Unit Unit (fun _ => ℕ) :=
  Hierarchy.single (stateWaitModel K d m) (fun _ => 1)

theorem stateWaitHier_lawful (K : ℕ) (d : ℝ) (m : ℕ) :
    (stateWaitHier K d m).Lawful :=
  Hierarchy.single_lawful (stateWaitModel_rankLaw K d m) (fun _ => 1)

theorem stateWaitHier_sound (K : ℕ) (d : ℝ) (m : ℕ) :
    (stateWaitHier K d m).Sound :=
  Hierarchy.single_sound (stateWaitModel_sound K d m) (fun _ => zero_lt_one)

theorem stateWaitHier_flowLaw (K : ℕ) (d : ℝ) (m : ℕ) :
    (stateWaitHier K d m).FlowLaw :=
  Hierarchy.single_flowLaw (stateWaitModel_flow K d m) (fun _ => 1)

/-- the term of the single waypoint of the state-goal wait is `a = expFactor ωH d ^ ζ`. -/
theorem stateWaitModel_wayTerm (K : ℕ) (d : ℝ) (m : ℕ) (ζ ωH : ℝ) (x : ℕ) :
    (stateWaitModel K d m).wayTerm (termReal ζ) 1 (expFactor ωH) () x
        ((none : Option (Fin m)), x + 1) = expFactor ωH d ^ ζ := by
  have h1 : (stateWaitModel K d m).wayW () ((none : Option (Fin m)), x + 1) / 1 = 1 := by
    simp [WayModel.wayW, stateWaitModel]
  have h2 : (stateWaitModel K d m).aimQ (expFactor ωH) () x
        ((none : Option (Fin m)), x + 1) = expFactor ωH d := by
    show Meas.expect (Meas.pure d) (expFactor ωH) = expFactor ωH d
    exact Meas.expect_pure _ _
  rw [WayModel.wayTerm, h1, h2, termReal, Real.one_rpow, one_mul]

/-- the count at the edge of the state-goal wait is the continuation count. -/
theorem stateWaitHier_count_edge (K : ℕ) (d : ℝ) (m : ℕ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) :
    (stateWaitHier K d m).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), K⟩] =
      Vbar () [⟨(), K⟩] := by
  refine (stateWaitHier K d m).count_edge (termReal ζ) 1 (expFactor ωH) Vbar () ?_ ?_
  · exact Hierarchy.single_hand_one (stateWaitModel K d m) (fun _ => 1) ⟨(), K⟩
  · show (stateWaitModel K d m).terminal K = true
    exact stateWaitModel_terminal K d m K (le_refl K)

/-- the step of the count of the state-goal wait: `V x = 1 + a V (x + 1)` below the edge. -/
theorem stateWaitHier_count_step (K : ℕ) (d : ℝ) (m : ℕ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x < K) :
    (stateWaitHier K d m).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x⟩] =
      1 + expFactor ωH d ^ ζ *
        (stateWaitHier K d m).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x + 1⟩] := by
  have hh : (stateWaitHier K d m).hand [⟨(), x⟩] = none :=
    Hierarchy.single_hand_one (stateWaitModel K d m) (fun _ => 1) ⟨(), x⟩
  have ht : ((stateWaitHier K d m).model ()).terminal x = false :=
    stateWaitModel_terminal_ne K d m x (by omega)
  rw [(stateWaitHier K d m).count_move (stateWaitHier_lawful K d m).hand
    (stateWaitHier_lawful K d m).way (termReal ζ) 1 (expFactor ωH) Vbar () hh ht]
  simp only [stateWaitHier, Hierarchy.single]
  rw [stateWaitModel_ways K d m x hx, Finset.sum_singleton,
    stateWaitModel_wayTerm K d m ζ ωH x]

/-- **The count of a wait with `m` choices at every stay, goals as states**:
`V x = waitCount (expFactor ωH d ^ ζ) V0 (K − x)`; the choices do not multiply it. -/
theorem stateWaitHier_count (K : ℕ) (d : ℝ) (m : ℕ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) :
    ∀ j x : ℕ, x + j = K →
      (stateWaitHier K d m).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x⟩] =
        waitCount (expFactor ωH d ^ ζ) (Vbar () [⟨(), K⟩]) j := by
  intro j
  induction j with
  | zero =>
    intro x hx
    have hxK : x = K := by omega
    rw [hxK]
    simpa [waitCount] using stateWaitHier_count_edge K d m ζ ωH Vbar
  | succ j ih =>
    intro x hx
    have hlt : x < K := by omega
    rw [stateWaitHier_count_step K d m ζ ωH Vbar x hlt]
    rw [ih (x + 1) (by omega), waitCount_succ]

theorem stateWaitHier_count_at (K : ℕ) (d : ℝ) (m : ℕ) (ζ ωH : ℝ)
    (Vbar : Unit → Sit Unit (fun _ => ℕ) → ℝ) (x : ℕ) (hx : x ≤ K) :
    (stateWaitHier K d m).count (termReal ζ) 1 (expFactor ωH) Vbar () [⟨(), x⟩] =
      waitCount (expFactor ωH d ^ ζ) (Vbar () [⟨(), K⟩]) (K - x) :=
  stateWaitHier_count K d m ζ ωH Vbar (K - x) x (by omega)


/-- **Axiom A with `m` choices at every stay, goals as courses of events**: the factor of
`choiceWaitHier` is `m a = m * expFactor ωH d ^ ζ`, and `m a < g` is
`ω_r + ln m / d < ζ ω_H` (`choices_course_A_iff`). -/
theorem choiceWait_course_A_iff {m : ℕ} (hm : 0 < m) {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    (m : ℝ) * expFactor ωH d ^ ζ < expFactor ωr d ↔
      ωr + Real.log (m : ℝ) / d < ζ * ωH := by
  rw [expFactor_rpow]
  exact choices_course_A_iff (by exact_mod_cast hm) hd

/-- **Axiom A with `m` choices at every stay, goals as states**: the factor of `stateWaitHier` is
`a = expFactor ωH d ^ ζ`, and `a < g` is `ω_r < ζ ω_H`. -/
theorem stateWait_state_A_iff {ζ ωH ωr d : ℝ} (hd : 0 < d) :
    expFactor ωH d ^ ζ < expFactor ωr d ↔ ωr < ζ * ωH := by
  rw [expFactor_rpow]
  exact exp_wait_lt hd

end TwoRates

end SafeAgents
