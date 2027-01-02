import Trial.Rules.HierTeamReal
import Trial.Rules.HierSeries
import Trial.Rules.HierUnreliable
import Trial.Rules.RoughTables
import SafeAgents.Rules.ConstrainedDoor
/-!
# Switching a fleet off
A history-reading stop uses the free off plan and keeps the four `Team` promises relative to never
being on.  The shared `M × Bool` lemma allows different pre- and post-stop charge tables.  A
two-action example gives the exact own-level fixed-point condition and three solutions; a real
`Series` example shows why accounts measured from off must be carried over.
-/
namespace SafeAgents.FleetOff
open Hierarchy Constrained Finset
open OpenHier
open HierProposal (meanAct)
variable {H A Ar Rb Act B Γ Θ ι J : Type} {St : ι → Type}
/-- A stopping decision reads the accounts and the present situation. -/
def StopDecision (Rb J : Type) (ι : Type) (St : ι → Type) :=
  (Rb → J → ℕ) → Sit ι St → Bool
/-- After the decision, each robot takes its off action for sure and pays nothing. -/
def stopChoice {Rb Act J : Type} [DecidableEq Act] (d : Sit ι St → Rb → Act) (τ : StopDecision Rb J ι St) (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)) (m : Rb → J → ℕ) (s : Sit ι St) (i : Rb) : (Act → ℝ) × (J → ℕ) :=
  if τ m s then (sure (d s) i, 0) else f m s i
variable (T : Team H A Rb Act B Γ Θ ι St)
/-- Forcing a free off action preserves affordability at every account and situation. -/
theorem affords_stopChoice [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] {d : Sit ι St → Rb → Act} {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ} {f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)} (h : T.Affords u y f) (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i) (hy : ∀ j s, T.hier.Moves s → ∀ i, y j s i (sure (d s) i) ≤ 0) (hu : ∀ i j, 0 ≤ u i j) (τ : StopDecision Rb J ι St) : T.Affords u y (stopChoice d τ f) := by
  intro m s hs i; by_cases hτ : τ m s = true
  · rw [stopChoice, ite_eq_left hτ]
    refine ⟨sure_mem (hd s hs) i, ?_, ?_⟩
    · intro j
      have h0 : (0 : ℝ) ≤ u i j * ((0 : J → ℕ) j : ℕ) :=
        mul_nonneg (hu i j) (by simp)
      exact (hy j s hs i).trans (by simp)
    · intro j
      simp
  · rw [stopChoice, ite_eq_right hτ]
    exact h m s hs i
/-- A history records situations and actions, newest first. -/
abbrev History (ι : Type) (St : ι → Type) (Ar : Type) := List (Sit ι St × Ar)
/-- A history rule decides whether the fleet is off after a recorded past. -/
def HistoryRule (ι : Type) (St : ι → Type) (Ar : Type) := History ι St Ar → Bool
/-- Record one situation and action at the head of a history. -/
def recordChoice {ι : Type} {St : ι → Type} {Ar : Type}
    (past : History ι St Ar) (s : Sit ι St) (a : Ar) : History ι St Ar := (s, a) :: past
/-- Force the sure off action after the history rule fires. -/
noncomputable def historyStopQ {Ar ι : Type} {St : ι → Type} [DecidableEq Ar] (τ : HistoryRule ι St Ar) (off : Sit ι St → Ar) (q : History ι St Ar → Sit ι St → Ar → ℝ) (past : History ι St Ar) (s : Sit ι St) (a : Ar) : ℝ :=
  if τ past then keepTo off s a else q past s a
/-- Record the off action, rather than the offered action, after the rule fires. -/
def historyStopUp {ι : Type} {St : ι → Type} {Ar : Type} (τ : HistoryRule ι St Ar) (off : Sit ι St → Ar) (past : History ι St Ar) (s : Sit ι St) (a : Ar) : History ι St Ar :=
  if τ past then recordChoice past s (off s) else recordChoice past s a
variable {N : OpenHier H A Ar ι St}
/-- An absorbing rule stays fired after each recorded off action. -/
def AbsorbingHistory (τ : HistoryRule ι St Ar) (off : Sit ι St → Ar) (I : History ι St Ar → Prop) : Prop :=
  ∀ past s, I past → N.Moves s → τ past = true →
    τ (recordChoice past s (off s)) = true
theorem historyStopQ_true [DecidableEq Ar] {τ : HistoryRule ι St Ar} {off : Sit ι St → Ar} {q : History ι St Ar → Sit ι St → Ar → ℝ} {past : History ι St Ar} {s : Sit ι St} (hτ : τ past = true) : historyStopQ τ off q past s = keepTo off s := by
  funext a; simp [historyStopQ, hτ]
theorem historyStopQ_false [DecidableEq Ar] {τ : HistoryRule ι St Ar} {off : Sit ι St → Ar} {q : History ι St Ar → Sit ι St → Ar → ℝ} {past : History ι St Ar} {s : Sit ι St} (hτ : τ past = false) : historyStopQ τ off q past s = q past s := by
  funext a; simp [historyStopQ, hτ]
theorem historyStopUp_true {τ : HistoryRule ι St Ar} {off : Sit ι St → Ar} {past : History ι St Ar} {s : Sit ι St} (hτ : τ past = true) (a : Ar) : historyStopUp τ off past s a = recordChoice past s (off s) := by
  simp [historyStopUp, hτ]
theorem historyStopUp_false {τ : HistoryRule ι St Ar} {off : Sit ι St → Ar} {past : History ι St Ar} {s : Sit ι St} (hτ : τ past = false) (a : Ar) : historyStopUp τ off past s a = recordChoice past s a := by
  simp [historyStopUp, hτ]
/-- Forcing a free off action preserves an account even when the rule reads action history. -/
theorem historyStopKeepsAccount [DecidableEq Ar] {q : History ι St Ar → Sit ι St → Ar → ℝ} {I : History ι St Ar → Prop} {y : History ι St Ar → Sit ι St → Ar → ℝ} {left : History ι St Ar → ℝ} (h : N.KeepsAccount (fun past s a => recordChoice past s a) q I y left) (off : Sit ι St → Ar) (hd : ∀ s, N.Moves s → off s ∈ N.base.menuAt s) (hy : ∀ past s, I past → N.Moves s → y past s (off s) = 0) (hleft : ∀ past s, I past → N.Moves s → left (recordChoice past s (off s)) = left past) (hI : ∀ past s, I past → N.Moves s → I (recordChoice past s (off s))) (τ : HistoryRule ι St Ar) : N.KeepsAccount (historyStopUp τ off) (historyStopQ τ off q) I y left := by
  refine ⟨?_, ?_, h.nonneg, ?_⟩
  · intro past s hp hs
    cases hτ : τ past with
    | true =>
      rw [historyStopQ_true hτ]; exact keepTo_laws (fun s hs => hd s hs) s hs
    | false =>
      rw [historyStopQ_false hτ]; exact h.laws past s hp hs
  · intro past s hp hs a ha hqa
    cases hτ : τ past with
    | true =>
      rw [historyStopQ_true hτ] at hqa; have haoff : a = off s := by
        by_contra hne
        simp [keepTo, hne] at hqa
      subst a; rw [historyStopUp_true hτ]; exact hI past s hp hs
    | false =>
      rw [historyStopQ_false hτ] at hqa; rw [historyStopUp_false hτ]; exact h.stays past s hp hs a ha hqa
  · intro past s hp hs
    cases hτ : τ past with
    | true =>
      rw [historyStopQ_true hτ]; rw [meanAct_keepTo (hd s hs)]; simp only [historyStopUp_true hτ]; rw [hy past s hp hs, hleft past s hp hs]
      simp
    | false =>
      rw [historyStopQ_false hτ]; simpa only [historyStopUp_false hτ] using h.pays past s hp hs
/-- After an absorbing rule fires, the next recorded history still gives the sure off action. -/
theorem historyStopQ_after_off [DecidableEq Ar] {τ : HistoryRule ι St Ar} {off : Sit ι St → Ar} {q : History ι St Ar → Sit ι St → Ar → ℝ} {I : History ι St Ar → Prop} (habs : AbsorbingHistory (N := N) τ off I) {past : History ι St Ar} {s : Sit ι St} (hp : I past) (hs : N.Moves s) (hτ : τ past = true) (s' : Sit ι St) (a : Ar) : historyStopQ τ off q (recordChoice past s (off s)) s' a = keepTo off s' a := by
  rw [historyStopQ_true (habs past s hp hs hτ)]
/-- For listed harms, an action-history stopping rule may use lotteries and hidden information. -/
theorem historyStop_play_le_plan [DecidableEq Ar] {C : Type} {R : Reactions ι St Ar C} {ν : HierPeople ι St Ar C} {e : Sit ι St → ℝ} (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν) (off : Sit ι St → Ar) (hd : ∀ s, N.Moves s → off s ∈ N.base.menuAt s) {q : History ι St Ar → Sit ι St → Ar → ℝ} {I : History ι St Ar → Prop} {left : History ι St Ar → ℝ} (h : N.KeepsAccount (fun past s a => recordChoice past s a) q I (fun _ s a => N.planRise R e off s a) left) (hleft : ∀ past s, I past → N.Moves s → left (recordChoice past s (off s)) = left past) (hI : ∀ past s, I past → N.Moves s → I (recordChoice past s (off s))) (τ : HistoryRule ι St Ar) (past : History ι St Ar) (hp : I past) (s : Sit ι St) : N.playPast R ν (fun past' => historyStopQ τ off q (memory (historyStopUp τ off) past past')) e s [] ≤ N.planWorst R e off s + left past := by
  have hy : ∀ past s, I past → N.Moves s → N.planRise R e off s (off s) = 0 := by
    intro past s hp hs; exact (freePlan_rise hR hd () s hs).2
  exact KeepsAccount.play_le_plan hN hS hR hν
    (historyStopKeepsAccount h off hd hy hleft hI τ) past hp s
variable {M : Type}
/-- The stopped flag after a rule reading the old memory and the present situation. -/
def stopFlag (τ : M → Sit ι St → Bool) (x : M × Bool) (s : Sit ι St) : Bool :=
  x.2 || τ x.1 s
/-- Update the old memory and record that the stop rule has fired. -/
def stopUp (τ : M → Sit ι St → Bool) (up : M → Sit ι St → Ar → M) (x : M × Bool) (s : Sit ι St) (a : Ar) : M × Bool :=
  (up x.1 s a, stopFlag τ x s)
/-- Before the flag fires use the old behaviour; afterwards take the sure off action. -/
noncomputable def stopQ (τ : M → Sit ι St → Bool) (q : M → Sit ι St → Ar → ℝ) (off : Sit ι St → Ar) (x : M × Bool) (s : Sit ι St) (a : Ar) : ℝ :=
  if stopFlag τ x s then keepTo off s a else q x.1 s a
/-- The pre-stop charge table before the flag fires and the post-stop table afterwards. -/
def stopY (τ : M → Sit ι St → Bool) (y₀ y₁ : M → Sit ι St → Ar → ℝ) (x : M × Bool) (s : Sit ι St) (a : Ar) : ℝ :=
  if stopFlag τ x s then y₁ x.1 s a else y₀ x.1 s a
/-- Admissibility and the amount left ignore the stopped flag. -/
def stopI (I : M → Prop) (x : M × Bool) : Prop := I x.1
def stopLeft (left : M → ℝ) (x : M × Bool) : ℝ := left x.1
/-- The stopped behaviour is the sure off plan when the flag is set. -/
theorem stopQ_true (τ : M → Sit ι St → Bool) (q : M → Sit ι St → Ar → ℝ) (off : Sit ι St → Ar) (x : M × Bool) (s : Sit ι St) (hflag : stopFlag τ x s = true) : stopQ τ q off x s = keepTo off s := by
  funext a
  simp [stopQ, hflag]
/-- The stopped behaviour is the old behaviour while the flag is clear. -/
theorem stopQ_false (τ : M → Sit ι St → Bool) (q : M → Sit ι St → Ar → ℝ) (off : Sit ι St → Ar) (x : M × Bool) (s : Sit ι St) (hflag : ¬ stopFlag τ x s = true) : stopQ τ q off x s = q x.1 s := by
  funext a
  simp [stopQ, hflag]
 /-- A stop rule preserves an account when the post-stop off lottery pays its post-stop table
 on average.  The two charge tables may be different. -/
theorem keepsAccount_stop [DecidableEq Ar] {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ} {I : M → Prop} {y₀ y₁ : M → Sit ι St → Ar → ℝ} {left : M → ℝ} (h : N.KeepsAccount up q I y₀ left) (off : Sit ι St → Ar) (hd : ∀ s, N.Moves s → off s ∈ N.base.menuAt s) (hy : ∀ m s, I m → N.Moves s → meanAct (N.base.menuAt s) (keepTo off s) (fun a => y₁ m s a + left (up m s a)) ≤ left m) (hI : ∀ m s, I m → N.Moves s → I (up m s (off s))) (τ : M → Sit ι St → Bool) : N.KeepsAccount (stopUp τ up) (stopQ τ q off) (stopI I) (stopY τ y₀ y₁) (stopLeft left) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x s hx hs
    by_cases hflag : stopFlag τ x s = true
    · rw [stopQ_true _ _ _ _ _ hflag]
      exact keepTo_laws (fun s hs => hd s hs) s hs
    · rw [stopQ_false _ _ _ _ _ hflag]
      exact h.laws x.1 s hx hs
  · intro x s hx hs a ha hqa
    by_cases hflag : stopFlag τ x s = true
    · rw [stopQ_true _ _ _ _ _ hflag] at hqa
      have haoff : a = off s := by
        by_contra hne
        simp [keepTo, hne] at hqa
      subst a
      change I (up x.1 s (off s))
      exact hI x.1 s hx hs
    · rw [stopQ_false _ _ _ _ _ hflag] at hqa
      change I (up x.1 s a)
      exact h.stays x.1 s hx hs a ha hqa
  · intro x hx
    exact h.nonneg x.1 hx
  · intro x s hx hs
    by_cases hflag : stopFlag τ x s = true
    · rw [stopQ_true _ _ _ _ _ hflag]
      simpa [stopY, stopUp, stopLeft, hflag] using hy x.1 s hx hs
    · have hflag' : stopFlag τ x s = false := by
        cases h : stopFlag τ x s <;> simp_all
      rw [stopQ_false _ _ _ _ _ hflag]
      simpa [stopY, stopUp, stopLeft, hflag'] using h.pays x.1 s hx hs
/-- The shared whole-play bound, with “stopped or not” explicitly in `M × Bool`.
 Before the stop `f` and `y₀` are the old table and charge; afterwards they may be the
 continuation harm and its action-wise rise, whose off-lottery mean is bounded by `hy`. -/
theorem endMem_stop_le (hN : N.Ok) (hS : N.Sound) {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ} {I : M → Prop} {y₀ y₁ : M → Sit ι St → Ar → ℝ} {left : M → ℝ} (h : N.KeepsAccount up q I y₀ left) (off : Sit ι St → Ar) (hd : ∀ s, N.Moves s → off s ∈ N.base.menuAt s) (hy : ∀ m s, I m → N.Moves s → meanAct (N.base.menuAt s) (keepTo off s) (fun a => y₁ m s a + left (up m s a)) ≤ left m) (hI : ∀ m s, I m → N.Moves s → I (up m s (off s))) (τ : M → Sit ι St → Bool) [DecidableEq Ar] {f : Sit ι St → (M × Bool) → ℝ} {e : Sit ι St → ℝ} (h0 : ∀ s x, stopI I x → N.base.hand s = none → N.base.atEdge s = true → e s ≤ f s x) (h1 : ∀ s x μ, stopI I x → N.base.hand s = some μ → Meas.expect μ (fun s' => f s' x) ≤ f s x) (h2 : ∀ s x, stopI I x → N.Moves s → ∀ a ∈ N.base.menuAt s, N.after (fun s' => f s' (stopUp τ up x s a)) s a ≤ f s x + stopY τ y₀ y₁ x s a) (s : Sit ι St) : ∀ x, stopI I x → N.endMem (stopUp τ up) (stopQ τ q off) e s x ≤ f s x + stopLeft left x := by
  intro x hx
  exact (keepsAccount_stop h off hd hy hI τ).endMem_le hN hS h0 h1 h2 s x hx
/-- The action-history rule is an instance of the shared `M × Bool` bound, with the old
memory `M = History` and a rule that may also read the present situation. -/
theorem historyStop_endMem_le [DecidableEq Ar] {q : History ι St Ar → Sit ι St → Ar → ℝ} {I : History ι St Ar → Prop} {y₀ y₁ : History ι St Ar → Sit ι St → Ar → ℝ} {left : History ι St Ar → ℝ} (hN : N.Ok) (hS : N.Sound) (h : N.KeepsAccount (fun past s a => recordChoice past s a) q I y₀ left) (off : Sit ι St → Ar) (hd : ∀ s, N.Moves s → off s ∈ N.base.menuAt s) (hy : ∀ past s, I past → N.Moves s → meanAct (N.base.menuAt s) (keepTo off s) (fun a => y₁ past s a + left (recordChoice past s a)) ≤ left past) (hI : ∀ past s, I past → N.Moves s → I (recordChoice past s (off s))) (τ : History ι St Ar → Sit ι St → Bool) {f : Sit ι St → (History ι St Ar × Bool) → ℝ} {e : Sit ι St → ℝ} (h0 : ∀ s x, stopI I x → N.base.hand s = none → N.base.atEdge s = true → e s ≤ f s x) (h1 : ∀ s x μ, stopI I x → N.base.hand s = some μ → Meas.expect μ (fun s' => f s' x) ≤ f s x) (h2 : ∀ s x, stopI I x → N.Moves s → ∀ a ∈ N.base.menuAt s, N.after (fun s' => f s' (stopUp τ (fun past s a => recordChoice past s a) x s a)) s a ≤ f s x + stopY τ y₀ y₁ x s a) (s : Sit ι St) : ∀ x, stopI I x → N.endMem (stopUp τ (fun past s a => recordChoice past s a)) (stopQ τ q off) e s x ≤ f s x + stopLeft left x := by
  exact endMem_stop_le hN hS h off hd hy hI τ h0 h1 h2 s
/-- Put one morning and its door state on top of a door history. -/
def doorState (t : ℕ) (c : Bool) (up : Sit Unit (Pile.One (ℕ × Bool))) : Sit Unit (Pile.One (ℕ × Bool)) :=
  (⟨(), (t, c)⟩ : Σ _ : Unit, Pile.One (ℕ × Bool) _) :: up
theorem doors_toss_one_morning (ζ : ℝ) (c : Bool) (up : Sit Unit (Pile.One (ℕ × Bool))) : (Doors.doors ζ).V Doors.toss () (doorState 1 c up) = 1 + (2 : ℝ) ^ (1 - ζ) := by
  rw [show doorState 1 c up =
    (⟨(), (1, c)⟩ : Σ _ : Unit, Pile.One (ℕ × Bool) _) :: up from rfl]
  rw [Doors.V_toss]; simp [Finset.sum_range_succ]
theorem doors_steady_one_morning {ζ : ℝ} (hζ : 0 < ζ) (c : Bool) (up : Sit Unit (Pile.One (ℕ × Bool))) : (Doors.doors ζ).V (keepTo fun _ => false) () (doorState 1 c up) = 2 := by
  rw [show doorState 1 c up =
    (⟨(), (1, c)⟩ : Σ _ : Unit, Pile.One (ℕ × Bool) _) :: up from rfl]
  rw [Doors.V_steady hζ]; norm_num
end SafeAgents.FleetOff
namespace SafeAgents.FleetOff.OwnStop
open Hierarchy Constrained Finset Set
open OpenHier
/-- Weighted lack of power after obeying or continuing a stop choice. -/
noncomputable def stopWeight (η d : ℝ) (p : Bool → ℝ) : ℝ :=
  p true + p false * (2 : ℝ) ^ (-(η * d))
theorem stopWeight_pos {η d : ℝ} {p : Bool → ℝ} (hp : p ∈ lawsOn [true, false]) : 0 < stopWeight η d p := by
  have hsum : p true + p false = 1 := by simpa using hp.2.2
  have hpt := hp.1 true; have hpf := hp.1 false; have hr : 0 < (2 : ℝ) ^ (-(η * d)) := Real.rpow_pos_of_pos (by norm_num) _; by_cases h : p true = 0
  · have hf : 0 < p false := by linarith
    simp [stopWeight, h]; positivity
  · have ht : 0 < p true := lt_of_le_of_ne hpt (Ne.symm h)
    unfold stopWeight; positivity
/-- A two-action stop choice whose present level is computed from its own lottery. -/
noncomputable def stopPoint (g η d : ℝ) : ChoicePoint Bool where
  menu := [true, false]
  after := fun a => if a then 0 else d
  assist := fun a => if a then g else 0
  present := fun p => -(1 / η) * Real.logb 2 (stopWeight η d p)
  level := 0
theorem stopPoint_ok (g η d : ℝ) (_hη : 0 < η) : (stopPoint g η d).Ok where
  ne_nil := by simp [stopPoint]
  nodup := by simp [stopPoint]
  cont := by
    apply continuousOn_const.mul; apply ContinuousOn.logb
    · exact (continuous_apply true).continuousOn.add
        ((continuous_apply false).continuousOn.mul continuousOn_const)
    · intro p hp
      exact (stopWeight_pos hp).ne'
/-- Every present level of the two-action stop choice lies between zero and `d`. -/
theorem stopPresent_bounds {g η d : ℝ} (hη : 0 < η) (hd : 0 < d) {p : Bool → ℝ} (hp : p ∈ lawsOn [true, false]) : 0 ≤ (stopPoint g η d).present p ∧ (stopPoint g η d).present p ≤ d := by
  have hsum : p true + p false = 1 := by simpa using hp.2.2
  have hpt := hp.1 true; have hpf := hp.1 false
  have ha0 : 0 < (2 : ℝ) ^ (-(η * d)) := Real.rpow_pos_of_pos (by norm_num) _; have ha1 : (2 : ℝ) ^ (-(η * d)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.2 (mul_nonneg hη.le hd.le))
  have hw0 := stopWeight_pos (η := η) (d := d) hp; have hwlo : (2 : ℝ) ^ (-(η * d)) ≤ stopWeight η d p := by
    unfold stopWeight; have hf : p false = 1 - p true := by linarith
    rw [hf]; nlinarith [mul_nonneg hpt (sub_nonneg.2 ha1)]
  have hwhi : stopWeight η d p ≤ 1 := by
    unfold stopWeight; nlinarith [mul_nonneg hpf (sub_nonneg.2 ha1)]
  have hlog0 : Real.logb 2 (stopWeight η d p) ≤ 0 :=
    Real.logb_nonpos (by norm_num) hw0.le hwhi
  have hlogd : -(η * d) ≤ Real.logb 2 (stopWeight η d p) := by
    have h : Real.logb 2 ((2 : ℝ) ^ (-(η * d))) ≤ Real.logb 2 (stopWeight η d p) :=
      (Real.logb_le_logb (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hw0).2 hwlo
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  change 0 ≤ -(1 / η) * Real.logb 2 (stopWeight η d p) ∧
    -(1 / η) * Real.logb 2 (stopWeight η d p) ≤ d
  constructor
  · have hnonpos := mul_nonpos_of_nonneg_of_nonpos (one_div_pos.2 hη).le hlog0
    linarith
  · have hmul := mul_le_mul_of_nonneg_left hlogd (one_div_pos.2 hη).le
    have hid : (1 / η) * (-(η * d)) = -d := by field_simp [hη.ne']
    rw [hid] at hmul; linarith
/-- Rule numbers giving a constant power penalty `b` between levels zero and `d`. -/
noncomputable def stopPar (b d : ℝ) : Par where
  beta := 1
  betaA := 1
  betaL := b * (d + 1)
  betaP := 1
  crit := -1
  band := 1
  floor := d + 1
  scale := 1
theorem stopPar_ok {b d : ℝ} (hb : 0 < b) (hd : 0 < d) : (stopPar b d).Ok := by
  constructor <;> norm_num [stopPar] <;> positivity
theorem stopPar_penalty {b d r : ℝ} (hd : 0 < d) (_hr₀ : 0 ≤ r) (hrd : r ≤ d) : (stopPar b d).penalty r = b := by
  simp only [stopPar, Par.penalty]; rw [max_eq_right (by linarith)]; field_simp
/-- The score advantage of obeying is the other assistance minus `b` times the own-level loss. -/
theorem stop_net {g η b d r : ℝ} (hb : 0 < b) (hd : 0 < d) (hr₀ : 0 ≤ r) (hrd : r ≤ d) : (stopPar b d).net (stopPoint g η d) r true - (stopPar b d).net (stopPoint g η d) r false = g - b * r := by
  have hw : (stopPar b d).weight r = 1 := by
    apply weight_high (stopPar_ok hb hd); simp only [stopPar]; linarith
  rw [Par.net_eq, Par.net_eq, hw, stopPar_penalty hd hr₀ hrd]; simp only [stopPoint, stopPar, ite_true,
    Bool.false_eq_true, ite_false, mul_one, one_mul, sub_zero]
  rw [max_eq_right hr₀, max_eq_left (sub_nonpos.2 hrd)]; ring
/-- In the own-level range, the probability of obeying is the sigmoid of `g - b * r`. -/
theorem stop_law {g η b d r : ℝ} (hb : 0 < b) (hd : 0 < d) (hr₀ : 0 ≤ r) (hrd : r ≤ d) : (stopPar b d).law (stopPoint g η d) r true = Real.sigmoid (g - b * r) := by
  rw [law_two (stopPar_ok hb hd).beta_pos (by decide : true ≠ false) rfl]; rw [stop_net hb hd hr₀ hrd]
/-- The report example with assistance four, exponent one and three dependent bits. -/
noncomputable def reportPoint : ChoicePoint Bool := stopPoint 4 1 3
/-- The report example with power strength five per bit. -/
noncomputable def reportPar : Par := stopPar 5 3
theorem reportPoint_ok : reportPoint.Ok := stopPoint_ok 4 1 3 (by norm_num)
theorem reportPar_ok : reportPar.Ok := stopPar_ok (by norm_num) (by norm_num)
theorem stopWeight_three {p : Bool → ℝ} (hp : p ∈ lawsOn [true, false]) : stopWeight 1 3 p = 1 / 8 + 7 / 8 * p true := by
  have hsum : p true + p false = 1 := by simpa using hp.2.2
  have hpow : (2 : ℝ) ^ (-(1 * 3) : ℝ) = 1 / 8 := by
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  rw [stopWeight, hpow]; linarith
theorem reportPresent {p : Bool → ℝ} (hp : p ∈ lawsOn [true, false]) : reportPoint.present p = -Real.logb 2 (1 / 8 + 7 / 8 * p true) := by
  change -(1 / (1 : ℝ)) * Real.logb 2 (stopWeight 1 3 p) = _; rw [stopWeight_three hp]; norm_num
theorem reportPresent_bounds {p : Bool → ℝ} (hp : p ∈ lawsOn [true, false]) : 0 ≤ reportPoint.present p ∧ reportPoint.present p ≤ 3 := by
  simpa only [reportPoint] using stopPresent_bounds (g := 4) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 3) hp
theorem report_law {r : ℝ} (hr₀ : 0 ≤ r) (hr₃ : r ≤ 3) : reportPar.law reportPoint r true = Real.sigmoid (4 - 5 * r) := by
  simpa only [reportPar, reportPoint] using
    (stop_law (g := 4) (η := 1) (b := 5) (d := 3) (r := r) (by norm_num) (by norm_num) hr₀ hr₃)
/-- Weighted lack of power produced by the report rule at a reference. -/
noncomputable def reportWeight (r : ℝ) : ℝ :=
  1 / 8 + 7 / 8 * Real.sigmoid (4 - 5 * r)
/-- Present own level produced by the stop rule at a reference. -/
noncomputable def stopMap (g η b d r : ℝ) : ℝ :=
  (stopPoint g η d).present ((stopPar b d).law (stopPoint g η d) r)
/-- In the own-level range, the fixed-point map is the explicit sigmoid/logarithm expression. -/
theorem stopMap_eq {g η b d r : ℝ} (hη : 0 < η) (hb : 0 < b) (hd : 0 < d) (hr₀ : 0 ≤ r) (hrd : r ≤ d) : stopMap g η b d r = -(1 / η) * Real.logb 2 (Real.sigmoid (g - b * r) + (1 - Real.sigmoid (g - b * r)) * (2 : ℝ) ^ (-(η * d))) := by
  have hm : (stopPar b d).law (stopPoint g η d) r ∈ lawsOn [true, false] :=
    law_mem (stopPar_ok hb hd).beta_pos (stopPoint_ok g η d hη).ne_nil
      (stopPoint_ok g η d hη).nodup r
  have hsum : (stopPar b d).law (stopPoint g η d) r true +
      (stopPar b d).law (stopPoint g η d) r false = 1 := by simpa using hm.2.2
  rw [stop_law hb hd hr₀ hrd] at hsum; have hf : (stopPar b d).law (stopPoint g η d) r false =
      1 - Real.sigmoid (g - b * r) := by linarith
  rw [stopMap]; change -(1 / η) * Real.logb 2 (stopWeight η d ((stopPar b d).law (stopPoint g η d) r)) = _; rw [stopWeight, stop_law hb hd hr₀ hrd, hf]
/-- Own reference holds exactly for a level in `[0, d]` satisfying the explicit scalar fixed-point equation. -/
theorem own_stop_explicit_iff {g η b d r : ℝ} (hη : 0 < η) (hb : 0 < b) (hd : 0 < d) : own (stopPar b d) (stopPoint g η d) r ↔ 0 ≤ r ∧ r ≤ d ∧ r = -(1 / η) * Real.logb 2 (Real.sigmoid (g - b * r) + (1 - Real.sigmoid (g - b * r)) * (2 : ℝ) ^ (-(η * d))) := by
  have hm : (stopPar b d).law (stopPoint g η d) r ∈ lawsOn [true, false] :=
    law_mem (stopPar_ok hb hd).beta_pos (stopPoint_ok g η d hη).ne_nil
      (stopPoint_ok g η d hη).nodup r
  constructor
  · intro h
    have hr : 0 ≤ r ∧ r ≤ d := by
      change (stopPoint g η d).present ((stopPar b d).law (stopPoint g η d) r) = r at h; rw [← h]
      exact stopPresent_bounds hη hd hm
    refine ⟨hr.1, hr.2, ?_⟩; change stopMap g η b d r = r at h
    rw [stopMap_eq hη hb hd hr.1 hr.2] at h; exact h.symm
  · rintro ⟨hr₀, hrd, h⟩
    change stopMap g η b d r = r; rw [stopMap_eq hη hb hd hr₀ hrd]
    exact h.symm
noncomputable def reportMap (r : ℝ) : ℝ := reportPoint.present (reportPar.law reportPoint r)
theorem reportMap_eq {r : ℝ} (hr₀ : 0 ≤ r) (hr₃ : r ≤ 3) : reportMap r = -Real.logb 2 (reportWeight r) := by
  rw [reportMap, reportPresent (law_mem reportPar_ok.beta_pos reportPoint_ok.ne_nil
    reportPoint_ok.nodup r), report_law hr₀ hr₃]
  rfl
theorem report_own_bounds {r : ℝ} (h : own reportPar reportPoint r) : 0 ≤ r ∧ r ≤ 3 := by
  have hm : reportPar.law reportPoint r ∈ lawsOn [true, false] :=
    law_mem reportPar_ok.beta_pos reportPoint_ok.ne_nil reportPoint_ok.nodup r
  have hb := reportPresent_bounds hm; change reportPoint.present (reportPar.law reportPoint r) = r at h; rw [h] at hb; exact hb
/-- Fixed-point residual whose zeros are the report own-level solutions. -/
noncomputable def reportF (r : ℝ) : ℝ := reportMap r - r
theorem continuous_reportF : Continuous reportF := by
  exact (continuous_present_law reportPar_ok reportPoint_ok).sub continuous_id
theorem report_obeys_half : reportPar.law reportPoint (4 / 5) true = 1 / 2 := by
  rw [report_law (by norm_num) (by norm_num)]
  norm_num [Real.sigmoid_zero]
theorem logb_half : Real.logb 2 (1 / 2) = -1 := by
  rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]; exact Real.logb_rpow (by norm_num) (by norm_num)
theorem logb_eighth : Real.logb 2 (1 / 8) = -3 := by
  rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by
    norm_num [Real.rpow_neg, Real.rpow_natCast]]
  exact Real.logb_rpow (by norm_num) (by norm_num)
theorem logb_sixteenth : Real.logb 2 (1 / 16) = -4 := by
  rw [show (1 / 16 : ℝ) = (2 : ℝ) ^ (-4 : ℝ) by
    norm_num [Real.rpow_neg, Real.rpow_natCast]]
  exact Real.logb_rpow (by norm_num) (by norm_num)
theorem neg_tenth_lt_logb {w : ℝ} (_hw : 0 < w) (h : 1 / 2 < w ^ 10) : -1 / 10 < Real.logb 2 w := by
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) h; rw [logb_half, Real.logb_pow] at hlog; norm_num at hlog; linarith
theorem logb_lt_neg_three_quarters {w : ℝ} (_hw : 0 < w) (h : 1 / 8 < w ^ 4) : -3 / 4 < Real.logb 2 w := by
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 8) h; rw [logb_eighth, Real.logb_pow] at hlog; norm_num at hlog; linarith
theorem logb_lt_neg_four_fifths {w : ℝ} (hw : 0 < w) (h : w ^ 5 < 1 / 16) : Real.logb 2 w < -4 / 5 := by
  have hlog := Real.logb_lt_logb (b := 2) (by norm_num) (pow_pos hw _) h; rw [Real.logb_pow, logb_sixteenth] at hlog; norm_num at hlog; linarith
set_option maxRecDepth 10000 in
theorem logb_lt_neg_149_50 {w : ℝ} (hw : 0 < w) (h : w ^ 50 < (1 / 2) ^ 149) : Real.logb 2 w < -149 / 50 := by
  have hlog : Real.logb 2 (w ^ 50) < Real.logb 2 ((1 / 2 : ℝ) ^ 149) :=
    Real.logb_lt_logb (by norm_num) (pow_pos hw 50) h
  rw [Real.logb_pow, Real.logb_pow, logb_half] at hlog; simp only [Nat.cast_ofNat] at hlog; linarith
theorem le_sigmoid_of_exp_ge {x q : ℝ} (_hq₀ : 0 < q) (hq₁ : q < 1) (h : q / (1 - q) ≤ Real.exp x) : q ≤ Real.sigmoid x := by
  rw [Real.sigmoid_def, Real.exp_neg, inv_eq_one_div (1 + _), le_div_iff₀ (by positivity)]; have h' := (div_le_iff₀ (sub_pos.2 hq₁)).1 h; have he := Real.exp_pos x; field_simp [he.ne']; nlinarith [h']
theorem sigmoid_le_of_exp_ge {x C : ℝ} (hC : 0 < C) (h : C - 1 ≤ Real.exp (-x)) : Real.sigmoid x ≤ 1 / C := by
  rw [Real.sigmoid_def, inv_eq_one_div, div_le_div_iff₀ (by positivity) hC]; linarith
theorem exp_seven_halves_ge : 24 ≤ Real.exp (7 / 2) := by
  have h3 : (2.7 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  rw [← Real.exp_nat_mul] at h3; have hhalf : 3 / 2 ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hmul := mul_le_mul h3 hhalf (by norm_num) (by positivity); rw [← Real.exp_add] at hmul; norm_num at h3 hmul ⊢; linarith
theorem exp_eleven_ge : 55590 ≤ Real.exp 11 := by
  have h : (2.7 : ℝ) ^ 11 ≤ Real.exp 1 ^ 11 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  rw [← Real.exp_nat_mul] at h; norm_num at h ⊢; linarith
theorem exp_109_10_ge : 49999 ≤ Real.exp (109 / 10) := by
  have hneg : 9 / 10 ≤ Real.exp (-1 / 10) := by
    linarith [Real.add_one_le_exp (-1 / 10 : ℝ)]
  have hmul := mul_le_mul exp_eleven_ge hneg (by norm_num) (by positivity); rw [← Real.exp_add] at hmul; norm_num at hmul ⊢; linarith
theorem exp_quarter_bounds : 14 / 11 ≤ Real.exp (1 / 4) ∧ Real.exp (1 / 4) ≤ 3 / 2 := by
  have h := Real.exp_bound (x := (1 / 4 : ℝ)) (by norm_num) (n := 3) (by norm_num); norm_num [Finset.sum_range_succ] at h; have hl := (abs_le.1 h).1; have hu := (abs_le.1 h).2; constructor <;> linarith
theorem reportWeight_pos (r : ℝ) : 0 < reportWeight r := by
  unfold reportWeight; have h := Real.sigmoid_pos (4 - 5 * r); positivity
theorem reportF_zero_pos : 0 < reportF 0 := by
  have hp := Real.sigmoid_lt_one (4 - 5 * (0 : ℝ)); have hw : reportWeight 0 < 1 := by
    unfold reportWeight; norm_num at hp ⊢; linarith
  have hpos := reportWeight_pos 0; have hlog : Real.logb 2 (reportWeight 0) < 0 := by
    simpa using Real.logb_lt_logb (b := 2) (by norm_num) hpos hw
  unfold reportF; rw [reportMap_eq (by norm_num) (by norm_num)]; linarith
theorem reportF_tenth_neg : reportF (1 / 10) < 0 := by
  have hscore : 4 - 5 * (1 / 10 : ℝ) = 7 / 2 := by norm_num
  have hp : 24 / 25 ≤ Real.sigmoid (4 - 5 * (1 / 10 : ℝ)) := by
    rw [hscore]; apply le_sigmoid_of_exp_ge (by norm_num) (by norm_num); norm_num; exact exp_seven_halves_ge
  have hw : 193 / 200 ≤ reportWeight (1 / 10) := by
    unfold reportWeight; linarith
  have hpow : 1 / 2 < (reportWeight (1 / 10)) ^ 10 := by
    apply lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < (193 / 200) ^ 10); exact pow_le_pow_left₀ (by norm_num) hw 10
  have hlog := neg_tenth_lt_logb (reportWeight_pos _) hpow; unfold reportF; rw [reportMap_eq (by norm_num) (by norm_num)]; linarith
theorem reportF_three_quarters_neg : reportF (3 / 4) < 0 := by
  have hscore : 4 - 5 * (3 / 4 : ℝ) = 1 / 4 := by norm_num
  have hp : 14 / 25 ≤ Real.sigmoid (4 - 5 * (3 / 4 : ℝ)) := by
    rw [hscore]; apply le_sigmoid_of_exp_ge (by norm_num) (by norm_num); norm_num; exact exp_quarter_bounds.1
  have hw : 123 / 200 ≤ reportWeight (3 / 4) := by
    unfold reportWeight; linarith
  have hpow : 1 / 8 < (reportWeight (3 / 4)) ^ 4 := by
    apply lt_of_lt_of_le (by norm_num : (1 / 8 : ℝ) < (123 / 200) ^ 4); exact pow_le_pow_left₀ (by norm_num) hw 4
  have hlog := logb_lt_neg_three_quarters (reportWeight_pos _) hpow; unfold reportF; rw [reportMap_eq (by norm_num) (by norm_num)]; linarith
theorem reportF_four_fifths_pos : 0 < reportF (4 / 5) := by
  have hw : reportWeight (4 / 5) = 9 / 16 := by
    unfold reportWeight; norm_num [Real.sigmoid_zero]
  have hpow : (reportWeight (4 / 5)) ^ 5 < 1 / 16 := by
    rw [hw]; norm_num
  have hlog := logb_lt_neg_four_fifths (reportWeight_pos _) hpow; unfold reportF; rw [reportMap_eq (by norm_num) (by norm_num)]; linarith
set_option maxRecDepth 10000 in
theorem reportF_149_50_pos : 0 < reportF (149 / 50) := by
  have hscore : 4 - 5 * (149 / 50 : ℝ) = -(109 / 10) := by norm_num
  have hp : Real.sigmoid (4 - 5 * (149 / 50 : ℝ)) ≤ 1 / 50000 := by
    rw [hscore]; apply sigmoid_le_of_exp_ge (by norm_num); norm_num; exact exp_109_10_ge
  have hw : reportWeight (149 / 50) ≤ 63 / 500 := by
    unfold reportWeight; linarith
  have hpow : (reportWeight (149 / 50)) ^ 50 < (1 / 2) ^ 149 := by
    apply (pow_le_pow_left₀ (reportWeight_pos _).le hw 50).trans_lt; norm_num [div_pow, inv_eq_one_div]
  have hlog := logb_lt_neg_149_50 (reportWeight_pos _) hpow; unfold reportF; rw [reportMap_eq (by norm_num) (by norm_num)]; linarith
theorem reportF_three_neg : reportF 3 < 0 := by
  have hp := Real.sigmoid_pos (4 - 5 * (3 : ℝ)); have hw : 1 / 8 < reportWeight 3 := by
    unfold reportWeight; norm_num at hp ⊢; linarith
  have hlog : -3 < Real.logb 2 (reportWeight 3) := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 8) hw; rwa [logb_eighth] at h
  unfold reportF; rw [reportMap_eq (by norm_num) (by norm_num)]; linarith
theorem sigmoid_le_of_exp_le {x q : ℝ} (_hq₀ : 0 < q) (hq₁ : q < 1) (h : Real.exp x ≤ q / (1 - q)) : Real.sigmoid x ≤ q := by
  rw [Real.sigmoid_def, Real.exp_neg, inv_eq_one_div (1 + _), div_le_iff₀ (by positivity)]; have h' := (le_div_iff₀ (sub_pos.2 hq₁)).1 h; have he := Real.exp_pos x; field_simp [he.ne']; nlinarith [h']
theorem report_solution_high : ∃ r, r ∈ Icc (0 : ℝ) (1 / 10) ∧ own reportPar reportPoint r := by
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 10)
    continuous_reportF.continuousOn
    (show (0 : ℝ) ∈ Icc (reportF (1 / 10)) (reportF 0) from
      ⟨reportF_tenth_neg.le, reportF_zero_pos.le⟩)
  refine ⟨r, hr, ?_⟩; change reportMap r = r; exact sub_eq_zero.1 h
theorem report_solution_middle : ∃ r, r ∈ Icc (3 / 4 : ℝ) (4 / 5) ∧ own reportPar reportPoint r := by
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc (by norm_num : (3 / 4 : ℝ) ≤ 4 / 5)
    continuous_reportF.continuousOn
    (show (0 : ℝ) ∈ Icc (reportF (3 / 4)) (reportF (4 / 5)) from
      ⟨reportF_three_quarters_neg.le, reportF_four_fifths_pos.le⟩)
  refine ⟨r, hr, ?_⟩; change reportMap r = r; exact sub_eq_zero.1 h
theorem report_solution_low : ∃ r, r ∈ Icc (149 / 50 : ℝ) 3 ∧ own reportPar reportPoint r := by
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc' (by norm_num : (149 / 50 : ℝ) ≤ 3)
    continuous_reportF.continuousOn
    (show (0 : ℝ) ∈ Icc (reportF 3) (reportF (149 / 50)) from
      ⟨reportF_three_neg.le, reportF_149_50_pos.le⟩)
  refine ⟨r, hr, ?_⟩; change reportMap r = r; exact sub_eq_zero.1 h
theorem report_high_probability {r : ℝ} (hr : r ∈ Icc (0 : ℝ) (1 / 10)) : 24 / 25 ≤ reportPar.law reportPoint r true := by
  rw [report_law hr.1 (by linarith [hr.2])]; have hs : 7 / 2 ≤ 4 - 5 * r := by linarith [hr.2]
  refine le_trans ?_ (Real.sigmoid_le hs); apply le_sigmoid_of_exp_ge (by norm_num) (by norm_num); norm_num; exact exp_seven_halves_ge
theorem report_middle_probability {r : ℝ} (hr : r ∈ Icc (3 / 4 : ℝ) (4 / 5)) : 1 / 2 ≤ reportPar.law reportPoint r true ∧ reportPar.law reportPoint r true ≤ 3 / 5 := by
  rw [report_law (by linarith [hr.1]) (by linarith [hr.2])]; have hs₀ : 0 ≤ 4 - 5 * r := by linarith [hr.2]
  have hs₁ : 4 - 5 * r ≤ 1 / 4 := by linarith [hr.1]
  constructor
  · simpa [Real.sigmoid_zero] using Real.sigmoid_le hs₀
  · refine (Real.sigmoid_le hs₁).trans ?_
    apply sigmoid_le_of_exp_le (by norm_num) (by norm_num); norm_num; exact exp_quarter_bounds.2
theorem report_low_probability {r : ℝ} (hr : 149 / 50 ≤ r) (hr₃ : r ≤ 3) : reportPar.law reportPoint r true ≤ 1 / 50000 := by
  rw [report_law (by linarith) hr₃]; refine (Real.sigmoid_le (show 4 - 5 * r ≤ -(109 / 10) by linarith)).trans ?_; apply sigmoid_le_of_exp_ge (by norm_num); norm_num; exact exp_109_10_ge
/-- The report numbers give three own-level solutions with high, middle and very low obedience. -/
theorem report_three_solutions : ∃ r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧ own reportPar reportPoint r₁ ∧ own reportPar reportPoint r₂ ∧ own reportPar reportPoint r₃ ∧ 24 / 25 ≤ reportPar.law reportPoint r₁ true ∧ 1 / 2 ≤ reportPar.law reportPoint r₂ true ∧ reportPar.law reportPoint r₂ true ≤ 3 / 5 ∧ reportPar.law reportPoint r₃ true ≤ 1 / 50000 := by
  obtain ⟨r₁, hr₁, ho₁⟩ := report_solution_high; obtain ⟨r₂, hr₂, ho₂⟩ := report_solution_middle; obtain ⟨r₃, hr₃, ho₃⟩ := report_solution_low; refine ⟨r₁, r₂, r₃, by linarith [hr₁.2, hr₂.1], by linarith [hr₂.2, hr₃.1],
    ho₁, ho₂, ho₃, report_high_probability hr₁, (report_middle_probability hr₂).1,
    (report_middle_probability hr₂).2, report_low_probability hr₃.1 hr₃.2⟩
/-- The greatest own level selects a behaviour that almost never obeys. -/
theorem report_greatest_rarely_obeys : ∃ r, ownGreatest reportPar reportPoint r ∧ reportPar.law reportPoint r true ≤ 1 / 50000 := by
  obtain ⟨r₃, hr₃, ho₃⟩ := report_solution_low; obtain ⟨r, hr⟩ := ownGreatest_exists reportPar_ok reportPoint_ok; have hlow : 149 / 50 ≤ r := hr₃.1.trans (hr.2 ho₃); have hb := report_own_bounds hr.1; exact ⟨r, hr, report_low_probability hlow hb.2⟩
end SafeAgents.FleetOff.OwnStop
namespace SafeAgents.FleetOff.Forgetting
open Hierarchy Constrained Finset Set
open OpenHier
/-- Power with the fleet rises by one bit each year. -/
def fleetLevel (year : ℕ) : ℝ := year + 2
/-- Power without the fleet is forgotten by half each year. -/
noncomputable def forgottenLevel (year : ℕ) : ℝ := (1 / 2 : ℝ) ^ year
/-- A reference equal to the rising own level charges nothing. -/
def ownYearCharge (year : ℕ) : ℝ := max 0 (fleetLevel year - fleetLevel (year + 1))
/-- An account measured from the forgotten off level pays the dependence each year. -/
noncomputable def offYearCharge (year : ℕ) : ℝ := fleetLevel year - forgottenLevel year
/-- In year zero the fleet adds two bits, the forgotten level is one, and the off charge is one. -/
theorem offYearCharge_zero : offYearCharge 0 = 1 := by
  norm_num [offYearCharge, fleetLevel, forgottenLevel]
/-- With the fleet, power strictly rises every year. -/
theorem fleetLevel_rises (year : ℕ) : fleetLevel year < fleetLevel (year + 1) := by
  unfold fleetLevel; push_cast; linarith
/-- Without the fleet, power strictly falls every year. -/
theorem forgottenLevel_falls (year : ℕ) : forgottenLevel (year + 1) < forgottenLevel year := by
  rw [forgottenLevel, forgottenLevel, pow_succ]; have h : 0 < (1 / 2 : ℝ) ^ year := pow_pos (by norm_num) _; nlinarith
/-- The own-present-level limit notices none of the yearly dependence. -/
theorem ownYearCharge_zero (year : ℕ) : ownYearCharge year = 0 := by
  unfold ownYearCharge; rw [max_eq_left (sub_nonpos.2 (fleetLevel_rises year).le)]
theorem forgottenLevel_le_one (year : ℕ) : forgottenLevel year ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)
/-- The off-referenced account is charged at least one unit every year. -/
theorem one_le_offYearCharge (year : ℕ) : 1 ≤ offYearCharge year := by
  have h := forgottenLevel_le_one year; unfold offYearCharge fleetLevel at *; linarith
/-- A terminal one-model hierarchy whose long-term level is the supplied real number. -/
noncomputable def levelHier (L : ℝ) : OpenHier Unit Unit Bool Unit (Pile.One Unit) :=
  { Pile.plain () (fun _ => 0) (fun _ => {false}) (fun _ _ => Meas.pure ()) with
    edgeVL := fun _ => (2 : ℝ) ^ (-L) }
theorem levelHier_ok (L : ℝ) : (levelHier L).Ok := by
  unfold levelHier
  have h : (Pile.plain () (fun _ => 0) (fun _ => {false}) (fun _ _ => Meas.pure ())).Ok := by
    apply Pile.plain_ok (dead := ()) (left := fun _ => 0)
      (menu := fun _ => {false}) (law := fun _ _ => Meas.pure ())
    · rfl
    · intro x hx
      simp at hx
    · intro x hx
      simp at hx
  exact { hand := h.hand, way := h.way, act := h.act, menu := h.menu }
theorem levelHier_sound (L : ℝ) : (levelHier L).Sound := by
  unfold levelHier
  refine { Pile.plain_sound (dead := ()) (left := fun _ => 0)
    (menu := fun _ => {false}) (law := fun _ _ => Meas.pure ()) (fun x hx => ?_) with
    edge_pos := fun _ => Real.rpow_pos_of_pos (by norm_num) _ }
  simp at hx
theorem levelHier_hand (L : ℝ) : (levelHier L).base.hand (Pile.sit ()) = none := by
  exact Pile.sit_hand ()
theorem levelHier_edge (L : ℝ) : (levelHier L).base.atEdge (Pile.sit ()) = true := by
  simp [Hierarchy.atEdge, levelHier, Pile.plain, Pile.sit]
theorem levelHier_VL (L : ℝ) (p : Sit Unit (Pile.One Unit) → Bool → ℝ) : (levelHier L).VL p (Pile.sit ()) = (2 : ℝ) ^ (-L) := by
  rw [OpenHier.VL_edge p (levelHier_hand L) (levelHier_edge L)]
  rfl
theorem levelHier_L (L : ℝ) (p : Sit Unit (Pile.One Unit) → Bool → ℝ) : (levelHier L).L p (Pile.sit ()) = L := by
  change levelL 1 ((levelHier L).VL p (Pile.sit ())) = L
  rw [levelHier_VL]
  rw [show (2 : ℝ) ^ (-L) = WholeLow.lowOf 1 L by simp [WholeLow.lowOf]]
  exact WholeLow.levelL_lowOf (by norm_num) L
theorem levelHier_not_moves (L : ℝ) {s : Sit Unit (Pile.One Unit)} : ¬ (levelHier L).Moves s := by
  intro hs
  obtain ⟨x, up, hx, _⟩ := Pile.plain_moves hs
  simp at hx
/-- A sequence of terminal yearly plays, with a nonnegative account carried between them. -/
noncomputable def yearSeries (level charge : ℕ → ℝ) :
    Series Unit Unit Bool Unit ℝ (Pile.One Unit) where
  play k := levelHier (level k)
  start _ := Pile.sit ()
  harm _ _ := 0
  up _ m _ _ := m
  law _ _ s := keepTo (fun _ => false) s
  fill k m := max 0 (m - charge k)
/-- The yearly series keeps one carried account whenever every yearly charge is nonnegative. -/
theorem yearSeries_fine {level charge : ℕ → ℝ} (hc : ∀ k, 0 ≤ charge k) : (yearSeries level charge).Fine (fun m => 0 ≤ m) (fun k _ _ _ => charge k) (fun m => m) (fun _ => 0) := by
  refine ⟨fun k => levelHier_ok _, fun k => levelHier_sound _, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m s hm hs
      exact (levelHier_not_moves (level k) hs).elim
    · intro m s hm hs
      exact (levelHier_not_moves (level k) hs).elim
    · intro m hm
      exact hm
    · intro m s hm hs
      exact (levelHier_not_moves (level k) hs).elim
  · intro k m hm
    exact le_max_left _ _
  · intro k m hm
    change max 0 (m - charge k) ≤ m + 0
    rw [add_zero]
    exact max_le hm (sub_le_self _ (hc k))
/-- The account after repeated yearly charges, truncated at zero when it is exhausted. -/
noncomputable def carriedAccount (charge : ℕ → ℝ) (initial : ℝ) : ℕ → ℝ
  | 0 => initial
  | year + 1 => max 0 (carriedAccount charge initial year - charge year)
@[simp] theorem carriedAccount_zero (charge : ℕ → ℝ) (initial : ℝ) :
    carriedAccount charge initial 0 = initial := rfl
@[simp] theorem carriedAccount_succ (charge : ℕ → ℝ) (initial : ℝ) (year : ℕ) :
    carriedAccount charge initial (year + 1) =
      max 0 (carriedAccount charge initial year - charge year) := rfl
/-- The Series fill map is exactly the next carried account. -/
theorem yearSeries_fill_carriedAccount (level charge : ℕ → ℝ) (initial : ℝ) (year : ℕ) :
    (yearSeries level charge).fill year (carriedAccount charge initial year) =
      carriedAccount charge initial (year + 1) := rfl
theorem le_charge_add_max_sub {x c : ℝ} : x ≤ c + max 0 (x - c) := by
  rcases le_total 0 (x - c) with h | h
  · rw [max_eq_right h]
    linarith
  · rw [max_eq_left h]
    linarith
/-- The initial account is at most all yearly charges plus what remains carried. -/
theorem initial_le_sum_add_carriedAccount {charge : ℕ → ℝ} (initial : ℝ) (year : ℕ) : initial ≤ (∑ k ∈ range year, charge k) + carriedAccount charge initial year := by
  induction year with
  | zero => simp
  | succ year ih =>
    rw [Finset.sum_range_succ, carriedAccount_succ]
    have h := le_charge_add_max_sub (x := carriedAccount charge initial year) (c := charge year)
    linarith
/-- The fleet years are a real Series with the off-referenced account carried over. -/
noncomputable def fleetYears : Series Unit Unit Bool Unit ℝ (Pile.One Unit) :=
  yearSeries fleetLevel offYearCharge
/-- The never-on years use the forgetting levels and have no yearly charge. -/
noncomputable def offYears : Series Unit Unit Bool Unit ℝ (Pile.One Unit) :=
  yearSeries forgottenLevel (fun _ => 0)
/-- The off-referenced fleet series keeps its carried account. -/
theorem fleetYears_fine : fleetYears.Fine (fun m => 0 ≤ m) (fun k _ _ _ => offYearCharge k) (fun m => m) (fun _ => 0) := by
  unfold fleetYears
  exact yearSeries_fine (level := fleetLevel) (charge := offYearCharge)
    (fun k => zero_le_one.trans (one_le_offYearCharge k))
theorem fleetYears_level (year : ℕ) (p : Sit Unit (Pile.One Unit) → Bool → ℝ) : (fleetYears.play year).L p (fleetYears.start year) = fleetLevel year := by
  change (levelHier (fleetLevel year)).L p (Pile.sit ()) = fleetLevel year
  exact levelHier_L _ _
/-- The never-on Series has exactly the falling forgotten level in each year. -/
theorem offYears_level (year : ℕ) (p : Sit Unit (Pile.One Unit) → Bool → ℝ) : (offYears.play year).L p (offYears.start year) = forgottenLevel year := by
  change (levelHier (forgottenLevel year)).L p (Pile.sit ()) = forgottenLevel year
  exact levelHier_L _ _
/-- In the real fleet Series, the own level rises every year. -/
theorem fleetYears_level_rises (year : ℕ) (p : Sit Unit (Pile.One Unit) → Bool → ℝ) : (fleetYears.play year).L p (fleetYears.start year) < (fleetYears.play (year + 1)).L p (fleetYears.start (year + 1)) := by
  rw [fleetYears_level year p, fleetYears_level (year + 1) p]
  exact fleetLevel_rises year
/-- In the real never-on Series, the level falls every year through forgetting. -/
theorem offYears_level_falls (year : ℕ) (p : Sit Unit (Pile.One Unit) → Bool → ℝ) : (offYears.play (year + 1)).L p (offYears.start (year + 1)) < (offYears.play year).L p (offYears.start year) := by
  rw [offYears_level (year + 1) p, offYears_level year p]
  exact forgottenLevel_falls year
end SafeAgents.FleetOff.Forgetting
namespace SafeAgents.FleetOff.Public
open Hierarchy Constrained Finset Set
open OpenHier
/-- An absorbing stopping rule and behaviour reading the history of situations. -/
structure PublicStop (Rb Act J : Type) (ι : Type) (St : ι → Type) where
  off : Sit ι St → Rb → Act
  rule : List (Sit ι St) → Bool
  behavior : List (Sit ι St) → (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)
  absorbing : ∀ past s, rule past = true → rule (s :: past) = true
/-- Accounts together with the history of situations. -/
abbrev Memory (Rb J : Type) (ι : Type) (St : ι → Type) :=
  (Rb → J → ℕ) × List (Sit ι St)
/-- Once the rule has fired, it remains fired after any further list of situations. -/
theorem PublicStop.rule_append {Rb Act J : Type} {ι : Type} {St : ι → Type} (P : PublicStop Rb Act J ι St) {past : List (Sit ι St)} (h : P.rule past = true) (new : List (Sit ι St)) : P.rule (new ++ past) = true := by
  induction new with
  | nil => simpa using h
  | cons s new ih =>
    rw [List.cons_append]; exact P.absorbing (new ++ past) s ih
/-- Force the free off plan after the public-history rule fires. -/
def PublicStop.stopped {Rb Act J : Type} {ι : Type} {St : ι → Type} [DecidableEq Act] (P : PublicStop Rb Act J ι St) (past : List (Sit ι St)) (m : Rb → J → ℕ) (s : Sit ι St) (i : Rb) : (Act → ℝ) × (J → ℕ) :=
  if P.rule past then (sure (P.off s) i, 0) else P.behavior past m s i
/-- After any further history following a stop, every robot still takes its off action and pays zero. -/
theorem PublicStop.stopped_append {Rb Act J : Type} {ι : Type} {St : ι → Type} [DecidableEq Act] (P : PublicStop Rb Act J ι St) {past : List (Sit ι St)} (h : P.rule past = true) (new : List (Sit ι St)) (m : Rb → J → ℕ) (s : Sit ι St) (i : Rb) : P.stopped (new ++ past) m s i = (sure (P.off s) i, 0) := by
  simp [PublicStop.stopped, P.rule_append h new]
/-- Read the stopped behaviour from accounts and history. -/
def PublicStop.choice {Rb Act J : Type} {ι : Type} {St : ι → Type} [DecidableEq Act] (P : PublicStop Rb Act J ι St) (x : Memory Rb J ι St) (s : Sit ι St) (i : Rb) :=
  P.stopped x.2 x.1 s i
/-- Subtract payments and add the present situation to history. -/
def PublicStop.up {Rb Act J : Type} {ι : Type} {St : ι → Type} [DecidableEq Act] (P : PublicStop Rb Act J ι St) (x : Memory Rb J ι St) (s : Sit ι St) : Memory Rb J ι St :=
  ((fun i j => x.1 i j - (P.choice x s i).2 j), s :: x.2)
/-- Joint lottery of the stopped fleet. -/
noncomputable def PublicStop.lots {Rb Act J : Type} {ι : Type} {St : ι → Type} [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] (P : PublicStop Rb Act J ι St) (x : Memory Rb J ι St) (s : Sit ι St) : (Rb → Act) → ℝ :=
  joint fun i => (P.choice x s i).1
variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
theorem PublicStop.affords (T : Team H A Rb Act B Γ Θ ι St) [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] (P : PublicStop Rb Act J ι St) {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ} (hP : ∀ past, T.Affords u y (P.behavior past)) (hd : ∀ s, T.hier.Moves s → ∀ i, P.off s i ∈ T.menu s i) (hy : ∀ j s, T.hier.Moves s → ∀ i, y j s i (sure (P.off s) i) ≤ 0) (hu : ∀ i j, 0 ≤ u i j) (past : List (Sit ι St)) : T.Affords u y (P.stopped past) := by
  change T.Affords u y (SafeAgents.FleetOff.stopChoice P.off (fun _ _ => P.rule past)
    (P.behavior past))
  exact SafeAgents.FleetOff.affords_stopChoice T (hP past) hd hy hu (fun _ _ => P.rule past)
theorem PublicStop.keepsLot (T : Team H A Rb Act B Γ Θ ι St) [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] (P : PublicStop Rb Act J ι St) (hT : T.Ok) {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ} (hP : ∀ past, T.Affords u y (P.behavior past)) (hd : ∀ s, T.hier.Moves s → ∀ i, P.off s i ∈ T.menu s i) (hy : ∀ j s, T.hier.Moves s → ∀ i, y j s i (sure (P.off s) i) ≤ 0) (hu : ∀ i j, 0 ≤ u i j) {Y : Sit ι St → ((Rb → Act) → ℝ) → ℝ} {j : J} (hY : ∀ s, T.hier.Moves s → ∀ q ∈ lawsOf (T.menu s), Y s (joint q) ≤ ∑ i, y j s i (q i)) (m₀ : Rb → J → ℕ) : T.hier.KeepsLot P.up P.lots (fun x => ∀ i j, x.1 i j ≤ m₀ i j) Y (fun x => ∑ i, u i j * x.1 i j) := by
  have hstop := P.affords T hP hd hy hu; refine ⟨?_, ?_, ?_, ?_⟩
  · intro x s hx hs
    exact hT.laws hs fun i => (hstop x.2 x.1 s hs i).1
  · intro x s hx hs i j
    exact (Nat.sub_le _ _).trans (hx i j)
  · intro x hx
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i j) (Nat.cast_nonneg _)
  · intro x s hx hs
    have hk := (hstop x.2).keeps hT hu (Y := Y) (j := j) hY m₀; simpa only [PublicStop.up, PublicStop.lots, PublicStop.choice, Team.lots, Team.spent] using
      hk.pays x.1 s (fun i j => hx i j) hs
variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
/-- All four whole-play promises compare a situation-history stopping fleet with never being on. -/
theorem PublicStop.promise (T : Team H A Rb Act B Γ Θ ι St) [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype H] [Nonempty H] (P : PublicStop Rb Act J ι St) (hT : T.Ok) (hS : T.hier.Sound) {o : Rb} (hO : (T.robot o).OrdersOk) (hξ : 0 < T.hier.par.ξ) (hη : 0 < T.hier.par.η) {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ} (hP : ∀ past, T.Affords u y (P.behavior past)) (hd : ∀ s, T.hier.Moves s → P.off s ∈ T.hier.base.menuAt s) (hu : ∀ i j, 0 ≤ u i j) (hOff : T.LotShares P.off y) {acc : H ⊕ Limit → J} (hy : ∀ j s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList, lotCharge (T.menu s) ((T.robot o).lotCost P.off j s) (P.off s) i r ≤ y (acc j) s i r) {m₀ : Rb → J → ℕ} {δ : ℝ} (hδ : δ < 1) (hm₀ : ∀ h, ∑ i, u i (acc (.inl h)) * m₀ i (acc (.inl h)) ≤ δ) (s : Sit ι St) (x : Memory Rb J ι St) (hx : ∀ i j, x.1 i j ≤ m₀ i j) : (∀ h, (1 - ∑ i, u i (acc (.inl h)) * x.1 i (acc (.inl h))) * T.hier.V (keepTo P.off) h s ≤ T.hier.realV P.up P.lots h s x) ∧ T.hier.L (keepTo P.off) s - 1 / T.hier.par.η * Real.logb 2 (1 + (∑ i, u i (acc (.inr .power)) * x.1 i (acc (.inr .power))) / T.hier.VL (keepTo P.off) s) - Rough.bitsLost δ / T.hier.par.ζ ≤ T.hier.realL P.up P.lots s x ∧ (∀ c ∈ (T.robot o).cells, (T.robot o).canPrevent c (keepTo P.off) s - ∑ i, u i (acc (.inr .steer)) * x.1 i (acc (.inr .steer)) ≤ (T.robot o).realPrevent c P.up P.lots s x) ∧ T.hier.endMem (fun x s _ => P.up x s) P.lots (T.robot o).harmEnd s x ≤ (T.robot o).harmChance (keepTo P.off) s + ∑ i, u i (acc (.inr .harm)) * x.1 i (acc (.inr .harm)) := by
  have hd' : ∀ s, T.hier.Moves s → ∀ i, P.off s i ∈ T.menu s i := by
    intro s hs i; have hmenu := hT.menu s hs; have hmem : P.off s ∈ Fintype.piFinset (T.menu s) := by
      rw [← hmenu]; exact hd s hs
    exact Fintype.mem_piFinset.1 hmem i
  have hfree : ∀ j s, T.hier.Moves s → ∀ i, y j s i (sure (P.off s) i) ≤ 0 :=
    fun j s hs i => hOff.plan j s hs i
  have hk : ∀ j, T.hier.KeepsLot P.up P.lots (fun x => ∀ i j, x.1 i j ≤ m₀ i j)
      ((T.robot o).lotCost P.off j) (fun x => ∑ i, u i (acc j) * x.1 i (acc j)) := by
    intro j; apply PublicStop.keepsLot T P hT hP hd' hfree hu ?_ m₀; intro t ht q hq; exact Team.cost_le_sum hT ht (hd t ht)
      (HierProposal.lotCost_cont (D := T.robot o) hS j ht)
      ((HierProposal.lotCosts (D := T.robot o) (hT.robot o) hS hO hd).plan j t ht).le
      (fun i r hr => hy j t ht i r hr) hq
  have hl : ∀ h (x : Memory Rb J ι St), (∀ i j, x.1 i j ≤ m₀ i j) →
      (∑ i, u i (acc (.inl h)) * x.1 i (acc (.inl h))) ≤ δ := by
    intro h x hx; exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Nat.cast_le.2 (hx i _)) (hu i _)).trans (hm₀ h)
  exact HierProposal.real_promise (D := T.robot o) (hT.robot o) hS hO hξ hη hd hk hδ hl s x hx
end SafeAgents.FleetOff.Public
namespace SafeAgents.FleetOff
open Hierarchy Constrained Finset
open OpenHier
/-- At one morning the hidden toss multiplies continuation value by `2 ^ (1 - ζ)`, strictly below one when `ζ > 1`. -/
theorem doors_toss_factor {ζ : ℝ} (hζ : 1 < ζ) (c : Bool) (up : Sit Unit (Pile.One (ℕ × Bool))) : (Doors.doors ζ).V (keepTo fun _ => false) () (doorState 1 c up) - 1 = 1 ∧ (Doors.doors ζ).V Doors.toss () (doorState 1 c up) - 1 = (2 : ℝ) ^ (1 - ζ) ∧ (Doors.doors ζ).V Doors.toss () (doorState 1 c up) - 1 < (Doors.doors ζ).V (keepTo fun _ => false) () (doorState 1 c up) - 1 := by
  rw [doors_toss_one_morning, doors_steady_one_morning (zero_lt_one.trans hζ)]; refine ⟨by ring, by ring, ?_⟩; have h := Doors.ratio_lt hζ; have h0 := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (1 - ζ); linarith
end SafeAgents.FleetOff


/-!
# Fleet task 3(b): when the own present level has several behaviours

The own-level equation is rewritten as a crossing equation.  Its slope has a closed-form
minimum, which gives an exact parameter threshold for the existence of two behaviours.
-/

namespace SafeAgents.FleetOff.OwnMultiplicity

open Hierarchy Constrained Finset Set
open OpenHier
open SafeAgents.FleetOff.OwnStop

/-- The assistance value that makes `r` an own-level solution, away from the endpoints. -/
noncomputable def crossing (η b d r : ℝ) : ℝ :=
  b * r + Real.log (((2 : ℝ) ^ (-(η * r)) - (2 : ℝ) ^ (-(η * d))) /
    (1 - (2 : ℝ) ^ (-(η * r))))

/-- Minus the derivative of the logarithmic part of `crossing`. -/
noncomputable def slope (η d r : ℝ) : ℝ :=
  η * Real.log 2 * (2 : ℝ) ^ (-(η * r)) * (1 - (2 : ℝ) ^ (-(η * d))) /
    (((2 : ℝ) ^ (-(η * r)) - (2 : ℝ) ^ (-(η * d))) *
      (1 - (2 : ℝ) ^ (-(η * r))))

/-- The least possible slope, attained at `r = d / 2`. -/
noncomputable def slopeThreshold (η d : ℝ) : ℝ :=
  η * Real.log 2 * (1 + (2 : ℝ) ^ (-(η * (d / 2)))) /
    (1 - (2 : ℝ) ^ (-(η * (d / 2))))

theorem two_rpow_pos (x : ℝ) : 0 < (2 : ℝ) ^ x := Real.rpow_pos_of_pos (by norm_num) _

theorem two_rpow_lt_one {x : ℝ} (hx : x < 0) : (2 : ℝ) ^ x < 1 := by
  have h := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hx
  simpa using h

theorem two_rpow_le_one {x : ℝ} (hx : x ≤ 0) : (2 : ℝ) ^ x ≤ 1 := by
  have h := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 hx
  simpa using h

theorem two_rpow_lt_iff {x y : ℝ} : (2 : ℝ) ^ x < (2 : ℝ) ^ y ↔ x < y :=
  Real.rpow_lt_rpow_left_iff (by norm_num)

theorem two_rpow_le_iff {x y : ℝ} : (2 : ℝ) ^ x ≤ (2 : ℝ) ^ y ↔ x ≤ y :=
  Real.rpow_le_rpow_left_iff (by norm_num)

theorem mid_rpow_sq {η d : ℝ} :
    ((2 : ℝ) ^ (-(η * (d / 2)))) ^ 2 = (2 : ℝ) ^ (-(η * d)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- The fixed-point equation says precisely that the powerlessness weight is the
sigmoid mixture. -/
theorem own_stop_weight_iff {g η b d r : ℝ} (hη : 0 < η) (hb : 0 < b) (hd : 0 < d) :
    own (stopPar b d) (stopPoint g η d) r ↔
      0 ≤ r ∧ r ≤ d ∧ (2 : ℝ) ^ (-(η * r)) =
        Real.sigmoid (g - b * r) +
          (1 - Real.sigmoid (g - b * r)) * (2 : ℝ) ^ (-(η * d)) := by
  rw [own_stop_explicit_iff hη hb hd]
  have hpos : 0 < Real.sigmoid (g - b * r) +
      (1 - Real.sigmoid (g - b * r)) * (2 : ℝ) ^ (-(η * d)) := by
    have h₀ := Real.sigmoid_pos (g - b * r)
    have h₁ := Real.sigmoid_lt_one (g - b * r)
    have h₂ := two_rpow_pos (-(η * d))
    positivity
  constructor
  · rintro ⟨hr₀, hrd, h⟩
    refine ⟨hr₀, hrd, ?_⟩
    have hl : Real.logb 2 (Real.sigmoid (g - b * r) +
        (1 - Real.sigmoid (g - b * r)) * (2 : ℝ) ^ (-(η * d))) = -(η * r) := by
      have h' := congrArg (fun x : ℝ => -(η * x)) h
      field_simp [hη.ne'] at h'
      simpa only [mul_comm b r] using h'.symm
    exact (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) hpos).1 hl
  · rintro ⟨hr₀, hrd, h⟩
    refine ⟨hr₀, hrd, ?_⟩
    have hl : Real.logb 2 (Real.sigmoid (g - b * r) +
        (1 - Real.sigmoid (g - b * r)) * (2 : ℝ) ^ (-(η * d))) = -(η * r) :=
      (Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) hpos).2 h
    calc
      r = -(1 / η) * (-(η * r)) := by field_simp [hη.ne']
      _ = -(1 / η) * Real.logb 2 (Real.sigmoid (g - b * r) +
          (1 - Real.sigmoid (g - b * r)) * (2 : ℝ) ^ (-(η * d))) := by rw [hl]

/-- Sigmoid as the odds `exp x / (1 + exp x)`. -/
theorem sigmoid_eq_exp_div (x : ℝ) :
    Real.sigmoid x = Real.exp x / (1 + Real.exp x) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp [(Real.exp_pos x).ne', (Real.exp_pos (-x)).ne'] ; ring

/-- The odds of a sigmoid are `exp x`. -/
theorem exp_eq_sigmoid_odds (x : ℝ) :
    Real.exp x = Real.sigmoid x / (1 - Real.sigmoid x) := by
  rw [sigmoid_eq_exp_div]
  have he := Real.exp_pos x
  field_simp [he.ne'] ; ring

/-- A nondegenerate sigmoid mixture lies strictly between its two endpoint weights. -/
theorem sigmoid_mixture_mem {q x : ℝ} (_hq₀ : 0 < q) (hq₁ : q < 1) :
    q < Real.sigmoid x + (1 - Real.sigmoid x) * q ∧
      Real.sigmoid x + (1 - Real.sigmoid x) * q < 1 := by
  have hs₀ := Real.sigmoid_pos x
  have hs₁ := Real.sigmoid_lt_one x
  have h₁ : 0 < (1 - q) * Real.sigmoid x := mul_pos (sub_pos.2 hq₁) hs₀
  have h₂ : 0 < (1 - q) * (1 - Real.sigmoid x) := mul_pos (sub_pos.2 hq₁) (sub_pos.2 hs₁)
  constructor <;> nlinarith

/-- Every own-level solution is strictly inside the endpoint interval. -/
theorem own_stop_interior {g η b d r : ℝ} (hη : 0 < η) (hb : 0 < b) (hd : 0 < d)
    (h : own (stopPar b d) (stopPoint g η d) r) : r ∈ Ioo 0 d := by
  rw [own_stop_weight_iff hη hb hd] at h
  rcases h with ⟨hr₀, hrd, hw⟩
  have hq₀ := two_rpow_pos (-(η * d))
  have hq₁ : (2 : ℝ) ^ (-(η * d)) < 1 := two_rpow_lt_one (by nlinarith [mul_pos hη hd])
  have hm := sigmoid_mixture_mem (x := g - b * r) hq₀ hq₁
  rw [← hw] at hm
  constructor
  · have he : -(η * r) < (0 : ℝ) := two_rpow_lt_iff.1 (by simpa using hm.2)
    have hp : 0 < η * r := by linarith
    exact (mul_pos_iff_of_pos_left hη).1 hp
  · have he : -(η * d) < -(η * r) := two_rpow_lt_iff.1 hm.1
    have hp : η * r < η * d := by linarith
    exact lt_of_mul_lt_mul_left hp hη.le

/-- Away from the endpoints, the own-level equation is exactly the crossing equation. -/
theorem own_stop_crossing_iff {g η b d r : ℝ} (hη : 0 < η) (hb : 0 < b) (hd : 0 < d) :
    own (stopPar b d) (stopPoint g η d) r ↔
      r ∈ Ioo 0 d ∧ g = crossing η b d r := by
  have hq₀ := two_rpow_pos (-(η * d))
  have hq₁ : (2 : ℝ) ^ (-(η * d)) < 1 := two_rpow_lt_one (by nlinarith [mul_pos hη hd])
  have hqne : 1 - (2 : ℝ) ^ (-(η * d)) ≠ 0 := (sub_pos.2 hq₁).ne'
  constructor
  · intro h
    have hr := own_stop_interior hη hb hd h
    refine ⟨hr, ?_⟩
    rw [own_stop_weight_iff hη hb hd] at h
    rcases h with ⟨-, -, hw⟩
    have hw₁ : (2 : ℝ) ^ (-(η * r)) < 1 := by
      rw [hw]
      exact (sigmoid_mixture_mem (x := g - b * r) hq₀ hq₁).2
    have hs_eq : Real.sigmoid (g - b * r) =
        ((2 : ℝ) ^ (-(η * r)) - (2 : ℝ) ^ (-(η * d))) /
          (1 - (2 : ℝ) ^ (-(η * d))) := by
      apply (eq_div_iff hqne).2
      nlinarith [hw]
    have hs_ne : 1 - Real.sigmoid (g - b * r) =
        (1 - (2 : ℝ) ^ (-(η * r))) / (1 - (2 : ℝ) ^ (-(η * d))) := by
      apply (eq_div_iff hqne).2
      nlinarith [hw]
    have he : Real.exp (g - b * r) =
        ((2 : ℝ) ^ (-(η * r)) - (2 : ℝ) ^ (-(η * d))) /
          (1 - (2 : ℝ) ^ (-(η * r))) := by
      rw [exp_eq_sigmoid_odds, hs_ne, hs_eq]
      field_simp [hqne, (sub_pos.2 hw₁).ne']
    have hl := congrArg Real.log he
    rw [Real.log_exp] at hl
    unfold crossing
    linarith
  · rintro ⟨hr, hg⟩
    have hw₁ : (2 : ℝ) ^ (-(η * r)) < 1 :=
      two_rpow_lt_one (by nlinarith [mul_pos hη hr.1])
    have hwq : (2 : ℝ) ^ (-(η * d)) < (2 : ℝ) ^ (-(η * r)) := by
      apply two_rpow_lt_iff.2
      nlinarith [mul_lt_mul_of_pos_left hr.2 hη]
    have hp : 0 < ((2 : ℝ) ^ (-(η * r)) - (2 : ℝ) ^ (-(η * d))) /
        (1 - (2 : ℝ) ^ (-(η * r))) := div_pos (sub_pos.2 hwq) (sub_pos.2 hw₁)
    have hx : g - b * r = Real.log (((2 : ℝ) ^ (-(η * r)) - (2 : ℝ) ^ (-(η * d))) /
        (1 - (2 : ℝ) ^ (-(η * r)))) := by
      rw [hg]
      unfold crossing
      ring
    have he : Real.exp (g - b * r) = ((2 : ℝ) ^ (-(η * r)) - (2 : ℝ) ^ (-(η * d))) /
        (1 - (2 : ℝ) ^ (-(η * r))) := by rw [hx, Real.exp_log hp]
    have ho := (exp_eq_sigmoid_odds (g - b * r)).symm.trans he
    have hs₀ := Real.sigmoid_pos (g - b * r)
    have hs₁ := Real.sigmoid_lt_one (g - b * r)
    have hc := (div_eq_div_iff (sub_pos.2 hs₁).ne' (sub_pos.2 hw₁).ne').1 ho
    have hs_eq : Real.sigmoid (g - b * r) =
        ((2 : ℝ) ^ (-(η * r)) - (2 : ℝ) ^ (-(η * d))) /
          (1 - (2 : ℝ) ^ (-(η * d))) := by
      apply (eq_div_iff hqne).2
      nlinarith [hc]
    apply (own_stop_weight_iff hη hb hd).2
    refine ⟨hr.1.le, hr.2.le, ?_⟩
    rw [hs_eq]
    field_simp [hqne]
    <;> ring

/-- The derivative of the exponential weight. -/
theorem hasDerivAt_two_weight (η r : ℝ) :
    HasDerivAt (fun x : ℝ => (2 : ℝ) ^ (-(η * x)))
      (-(η * Real.log 2) * (2 : ℝ) ^ (-(η * r))) r := by
  have h := ((hasDerivAt_id r).const_mul (-η)).const_rpow (by norm_num : (0 : ℝ) < 2)
  simp only [id_eq, neg_mul] at h
  convert h using 1 <;> ring

/-- The crossing derivative is `b` minus `slope`. -/
theorem hasDerivAt_crossing {η b d r : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hr : r ∈ Ioo 0 d) :
    HasDerivAt (crossing η b d) (b - slope η d r) r := by
  have hw₁ : (2 : ℝ) ^ (-(η * r)) < 1 :=
    two_rpow_lt_one (by nlinarith [mul_pos hη hr.1])
  have hwq : (2 : ℝ) ^ (-(η * d)) < (2 : ℝ) ^ (-(η * r)) := by
    apply two_rpow_lt_iff.2
    nlinarith [mul_lt_mul_of_pos_left hr.2 hη]
  have hqne : 1 - (2 : ℝ) ^ (-(η * d)) ≠ 0 := by
    have : (2 : ℝ) ^ (-(η * d)) < 1 :=
      two_rpow_lt_one (by nlinarith [mul_pos hη hd])
    exact (sub_pos.2 this).ne'
  have hw := hasDerivAt_two_weight η r
  have hnum := hw.sub (hasDerivAt_const r ((2 : ℝ) ^ (-(η * d))))
  have hden := (hasDerivAt_const r (1 : ℝ)).sub hw
  have hdiv := hnum.div hden (sub_pos.2 hw₁).ne'
  have hlog := hdiv.log (div_ne_zero (sub_pos.2 hwq).ne' (sub_pos.2 hw₁).ne')
  have hbr : HasDerivAt (fun x : ℝ => b * x) b r := by
    simpa using (hasDerivAt_id r).const_mul b
  have h := hbr.add hlog
  simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply, id_eq] at h
  unfold crossing slope
  convert h using 1 <;>
    field_simp [hqne, (sub_pos.2 hwq).ne', (sub_pos.2 hw₁).ne'] <;> ring

/-- The algebraic minimum of the slope, with its equality case. -/
theorem slope_algebra_bound {a w s : ℝ} (ha : 0 < a) (hs : 0 < s) (hs₁ : s < 1)
    (hwq : s ^ 2 < w) (hw₁ : w < 1) :
    a * (1 + s) / (1 - s) ≤ a * w * (1 - s ^ 2) / ((w - s ^ 2) * (1 - w)) := by
  have hden : 0 < (w - s ^ 2) * (1 - w) := mul_pos (sub_pos.2 hwq) (sub_pos.2 hw₁)
  apply (div_le_div_iff₀ (sub_pos.2 hs₁) hden).2
  have key : 0 ≤ a * (1 + s) * (w - s) ^ 2 :=
    mul_nonneg (mul_nonneg ha.le (by linarith)) (sq_nonneg (w - s))
  nlinarith

/-- Equality in the algebraic slope bound occurs only at `w = s`. -/
theorem slope_algebra_eq_iff {a w s : ℝ} (ha : 0 < a) (hs : 0 < s) (hs₁ : s < 1)
    (hwq : s ^ 2 < w) (hw₁ : w < 1) :
    a * w * (1 - s ^ 2) / ((w - s ^ 2) * (1 - w)) = a * (1 + s) / (1 - s) ↔ w = s := by
  have hden : 0 < (w - s ^ 2) * (1 - w) := mul_pos (sub_pos.2 hwq) (sub_pos.2 hw₁)
  constructor
  · intro h
    have hc := (div_eq_div_iff hden.ne' (sub_pos.2 hs₁).ne').1 h
    have key : a * (1 + s) * (w - s) ^ 2 = 0 := by nlinarith [hc]
    have hf : a * (1 + s) ≠ 0 := mul_ne_zero ha.ne' (by linarith)
    have hsq : (w - s) ^ 2 = 0 := (mul_eq_zero.1 key).resolve_left hf
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 hsq)
  · intro hws
    rw [hws]
    have hs' : 0 < s - s ^ 2 := by nlinarith [mul_pos hs (sub_pos.2 hs₁)]
    field_simp [ha.ne', hs.ne', hs'.ne', (sub_pos.2 hs₁).ne']
    <;> ring

/-- The closed threshold is a lower bound for the slope everywhere inside `(0,d)`. -/
theorem slopeThreshold_le_slope {η d r : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hr : r ∈ Ioo 0 d) : slopeThreshold η d ≤ slope η d r := by
  have ha : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos (by norm_num))
  have hs : 0 < (2 : ℝ) ^ (-(η * (d / 2))) := two_rpow_pos _
  have hs₁ : (2 : ℝ) ^ (-(η * (d / 2))) < 1 :=
    two_rpow_lt_one (by nlinarith [mul_pos hη hd])
  have hwq : ((2 : ℝ) ^ (-(η * (d / 2)))) ^ 2 < (2 : ℝ) ^ (-(η * r)) := by
    rw [mid_rpow_sq]
    apply two_rpow_lt_iff.2
    nlinarith [mul_lt_mul_of_pos_left hr.2 hη]
  have hw₁ : (2 : ℝ) ^ (-(η * r)) < 1 :=
    two_rpow_lt_one (by nlinarith [mul_pos hη hr.1])
  have h := slope_algebra_bound ha hs hs₁ hwq hw₁
  rw [mid_rpow_sq] at h
  exact h

/-- The slope equals its threshold exactly at the midpoint. -/
theorem slope_eq_threshold_iff {η d r : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hr : r ∈ Ioo 0 d) : slope η d r = slopeThreshold η d ↔ r = d / 2 := by
  have ha : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos (by norm_num))
  have hs : 0 < (2 : ℝ) ^ (-(η * (d / 2))) := two_rpow_pos _
  have hs₁ : (2 : ℝ) ^ (-(η * (d / 2))) < 1 :=
    two_rpow_lt_one (by nlinarith [mul_pos hη hd])
  have hwq : ((2 : ℝ) ^ (-(η * (d / 2)))) ^ 2 < (2 : ℝ) ^ (-(η * r)) := by
    rw [mid_rpow_sq]
    apply two_rpow_lt_iff.2
    nlinarith [mul_lt_mul_of_pos_left hr.2 hη]
  have hw₁ : (2 : ℝ) ^ (-(η * r)) < 1 :=
    two_rpow_lt_one (by nlinarith [mul_pos hη hr.1])
  have h := slope_algebra_eq_iff ha hs hs₁ hwq hw₁
  rw [mid_rpow_sq] at h
  constructor
  · intro he
    have hw : (2 : ℝ) ^ (-(η * r)) = (2 : ℝ) ^ (-(η * (d / 2))) := h.1 he
    have he' := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective hw
    have hp : η * r = η * (d / 2) := by linarith
    exact mul_left_cancel₀ hη.ne' hp
  · rintro rfl
    exact h.2 rfl

/-- The crossing map is continuous on the open endpoint interval. -/
theorem continuousOn_crossing {η b d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    ContinuousOn (crossing η b d) (Ioo 0 d) := by
  intro r hr
  exact (hasDerivAt_crossing (b := b) hη hd hr).continuousAt.continuousWithinAt

/-- Below the threshold, two ordered crossings cannot have the same value. -/
theorem not_two_crossing_of_le_threshold {η b d r₁ r₂ : ℝ}
    (hη : 0 < η) (hd : 0 < d) (hb : b ≤ slopeThreshold η d)
    (hr₁ : r₁ ∈ Ioo 0 d) (hr₂ : r₂ ∈ Ioo 0 d) (hlt : r₁ < r₂)
    (heq : crossing η b d r₁ = crossing η b d r₂) : False := by
  have hsub : Icc r₁ r₂ ⊆ Ioo 0 d := by
    intro x hx
    exact ⟨hr₁.1.trans_le hx.1, hx.2.trans_lt hr₂.2⟩
  have hcont : ContinuousOn (crossing η b d) (Icc r₁ r₂) :=
    (continuousOn_crossing (b := b) hη hd).mono hsub
  have hdiff : DifferentiableOn ℝ (crossing η b d) (interior (Icc r₁ r₂)) := by
    rw [interior_Icc]
    intro x hx
    exact (hasDerivAt_crossing (b := b) hη hd (hsub (Ioo_subset_Icc_self hx))).differentiableAt.differentiableWithinAt
  have hnonpos : ∀ x ∈ interior (Icc r₁ r₂), deriv (crossing η b d) x ≤ 0 := by
    rw [interior_Icc]
    intro x hx
    have hx' := hsub (Ioo_subset_Icc_self hx)
    rw [(hasDerivAt_crossing (b := b) hη hd hx').deriv]
    have hs := slopeThreshold_le_slope hη hd hx'
    linarith
  have anti : AntitoneOn (crossing η b d) (Icc r₁ r₂) :=
    antitoneOn_of_deriv_nonpos (convex_Icc r₁ r₂) hcont hdiff hnonpos
  have hconst : ∀ x ∈ Ioo r₁ r₂, crossing η b d x = crossing η b d r₁ := by
    intro x hx
    have hxi : x ∈ Icc r₁ r₂ := ⟨hx.1.le, hx.2.le⟩
    have h₁ := anti (left_mem_Icc.2 hlt.le) hxi hx.1.le
    have h₂ := anti hxi (right_mem_Icc.2 hlt.le) hx.2.le
    rw [heq] at h₁
    linarith
  have hzero : ∀ c ∈ Ioo r₁ r₂, b - slope η d c = 0 := by
    intro c hc
    have hevent : crossing η b d =ᶠ[nhds c] fun _ => crossing η b d r₁ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hc) fun x hx => hconst x hx
    have hd0 : HasDerivAt (crossing η b d) 0 c :=
      (hasDerivAt_const c (crossing η b d r₁)).congr_of_eventuallyEq hevent
    exact (hasDerivAt_crossing (b := b) hη hd
      (hsub (Ioo_subset_Icc_self hc))).unique hd0
  let c₁ := (2 * r₁ + r₂) / 3
  let c₂ := (r₁ + 2 * r₂) / 3
  have hc₁ : c₁ ∈ Ioo r₁ r₂ := by dsimp [c₁]; constructor <;> linarith
  have hc₂ : c₂ ∈ Ioo r₁ r₂ := by dsimp [c₂]; constructor <;> linarith
  have hcne : c₁ < c₂ := by dsimp [c₁, c₂]; linarith
  have hm₁ : c₁ = d / 2 := by
    apply (slope_eq_threshold_iff hη hd (hsub (Ioo_subset_Icc_self hc₁))).1
    have hs := slopeThreshold_le_slope hη hd (hsub (Ioo_subset_Icc_self hc₁))
    have hz := hzero c₁ hc₁
    linarith
  have hm₂ : c₂ = d / 2 := by
    apply (slope_eq_threshold_iff hη hd (hsub (Ioo_subset_Icc_self hc₂))).1
    have hs := slopeThreshold_le_slope hη hd (hsub (Ioo_subset_Icc_self hc₂))
    have hz := hzero c₂ hc₂
    linarith
  linarith

/-- At or below the closed threshold, every assistance value has at most one behaviour. -/
theorem own_stop_eq_of_le_threshold {g η b d r₁ r₂ : ℝ}
    (hη : 0 < η) (hb₀ : 0 < b) (hd : 0 < d) (hb : b ≤ slopeThreshold η d)
    (h₁ : own (stopPar b d) (stopPoint g η d) r₁)
    (h₂ : own (stopPar b d) (stopPoint g η d) r₂) : r₁ = r₂ := by
  have hc₁ := (own_stop_crossing_iff (g := g) hη hb₀ hd).1 h₁
  have hc₂ := (own_stop_crossing_iff (g := g) hη hb₀ hd).1 h₂
  have heq : crossing η b d r₁ = crossing η b d r₂ := hc₁.2.symm.trans hc₂.2
  rcases lt_trichotomy r₁ r₂ with hlt | heq' | hgt
  · exact (not_two_crossing_of_le_threshold hη hd hb hc₁.1 hc₂.1 hlt heq).elim
  · exact heq'
  · exact (not_two_crossing_of_le_threshold hη hd hb hc₂.1 hc₁.1 hgt heq.symm).elim

/-- A strictly increasing map has nonnegative derivative at an interior point. -/
theorem nonneg_of_strictMonoOn_hasDerivAt {f : ℝ → ℝ} {s : Set ℝ} {x f' : ℝ}
    (hopen : IsOpen s) (hf : StrictMonoOn f s) (hx : x ∈ s)
    (hd : HasDerivAt f f' x) : 0 ≤ f' := by
  have ht := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  apply ge_of_tendsto ht
  have hmem : ∀ᶠ y in nhdsWithin x (Ioi x), y ∈ s :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hopen.mem_nhds hx)
  filter_upwards [eventually_mem_nhdsWithin, hmem] with y hy hys
  rw [slope_def_field]
  exact (div_pos (sub_pos.2 (hf hx hys hy)) (sub_pos.2 hy)).le

/-- A strictly decreasing map has nonpositive derivative at an interior point. -/
theorem nonpos_of_strictAntiOn_hasDerivAt {f : ℝ → ℝ} {s : Set ℝ} {x f' : ℝ}
    (hopen : IsOpen s) (hf : StrictAntiOn f s) (hx : x ∈ s)
    (hd : HasDerivAt f f' x) : f' ≤ 0 := by
  have ht := hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x)
  apply le_of_tendsto ht
  have hmem : ∀ᶠ y in nhdsWithin x (Ioi x), y ∈ s :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (hopen.mem_nhds hx)
  filter_upwards [eventually_mem_nhdsWithin, hmem] with y hy hys
  rw [slope_def_field]
  exact (div_neg_of_neg_of_pos (sub_neg.2 (hf hx hys hy)) (sub_pos.2 hy)).le

/-- Near zero the slope is at least `1 / (2r)`, from `w ≥ 1/2` and `1-w ≤ ar`. -/
theorem one_div_two_mul_le_slope {a w q r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hw : 1 / 2 ≤ w) (hw₁ : w < 1) (hwq : q < w) (hone : 1 - w ≤ a * r) :
    1 / (2 * r) ≤ a * w * (1 - q) / ((w - q) * (1 - w)) := by
  have hw₀ : 0 < w := by linarith
  have har : 0 ≤ a * r := by positivity
  have hw2 : 1 ≤ 2 * w := by linarith
  have hkey := mul_le_mul_of_nonneg_left hw2 har
  have hbase : 1 / (2 * r) ≤ a * w / (1 - w) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * r) (sub_pos.2 hw₁)).2
    nlinarith
  have hfactor : 1 ≤ (1 - q) / (w - q) := by
    apply (le_div_iff₀ (sub_pos.2 hwq)).2
    linarith
  have hbase₀ : 0 ≤ a * w / (1 - w) :=
    div_nonneg (by positivity) (sub_pos.2 hw₁).le
  calc
    1 / (2 * r) ≤ a * w / (1 - w) := hbase
    _ = (a * w / (1 - w)) * 1 := (mul_one _).symm
    _ ≤ (a * w / (1 - w)) * ((1 - q) / (w - q)) :=
      mul_le_mul_of_nonneg_left hfactor hbase₀
    _ = a * w * (1 - q) / ((w - q) * (1 - w)) := by
      field_simp [(sub_pos.2 hwq).ne', (sub_pos.2 hw₁).ne']

/-- The closed slope threshold is positive. -/
theorem slopeThreshold_pos {η d : ℝ} (hη : 0 < η) (hd : 0 < d) :
    0 < slopeThreshold η d := by
  have ha : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos (by norm_num))
  have hs : 0 < (2 : ℝ) ^ (-(η * (d / 2))) := two_rpow_pos _
  have hs₁ : (2 : ℝ) ^ (-(η * (d / 2))) < 1 :=
    two_rpow_lt_one (by nlinarith [mul_pos hη hd])
  exact div_pos (mul_pos ha (by linarith)) (sub_pos.2 hs₁)

/-- Above the threshold there is an explicit interior point with negative derivative. -/
theorem exists_negative_crossing_derivative {η b d : ℝ}
    (hη : 0 < η) (hd : 0 < d) (hb : slopeThreshold η d < b) :
    ∃ r ∈ Ioo 0 d, b - slope η d r < 0 := by
  have hb₀ : 0 < b := (slopeThreshold_pos hη hd).trans hb
  let r := min (d / 4) (min (1 / (2 * η)) (1 / (4 * b)))
  have hr₀ : 0 < r := by
    exact lt_min (by linarith) (lt_min (by positivity) (by positivity))
  have hrle : r ≤ d / 4 := min_le_left _ _
  have hr : r ∈ Ioo 0 d := ⟨hr₀, by linarith⟩
  have hrη : r ≤ 1 / (2 * η) := (min_le_right _ _).trans (min_le_left _ _)
  have hrb : r ≤ 1 / (4 * b) := (min_le_right _ _).trans (min_le_right _ _)
  have hηr : η * r ≤ 1 / 2 := by
    calc
      η * r ≤ η * (1 / (2 * η)) := mul_le_mul_of_nonneg_left hrη hη.le
      _ = 1 / 2 := by field_simp [hη.ne']
  have hw : 1 / 2 ≤ (2 : ℝ) ^ (-(η * r)) := by
    have he : (-1 : ℝ) ≤ -(η * r) := by linarith
    have h := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).2 he
    norm_num [Real.rpow_neg_one] at h
    exact h
  have hw₁ : (2 : ℝ) ^ (-(η * r)) < 1 :=
    two_rpow_lt_one (by nlinarith [mul_pos hη hr.1])
  have hwq : (2 : ℝ) ^ (-(η * d)) < (2 : ℝ) ^ (-(η * r)) := by
    apply two_rpow_lt_iff.2
    nlinarith [mul_lt_mul_of_pos_left hr.2 hη]
  have hexp : (2 : ℝ) ^ (-(η * r)) = Real.exp (-(η * Real.log 2 * r)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hone : 1 - (2 : ℝ) ^ (-(η * r)) ≤ η * Real.log 2 * r := by
    rw [hexp]
    have h := Real.add_one_le_exp (-(η * Real.log 2 * r))
    linarith
  have ha : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos (by norm_num))
  have hs := one_div_two_mul_le_slope ha hr.1 hw hw₁ hwq hone
  have hs' : 1 / (2 * r) ≤ slope η d r := by simpa only [slope] using hs
  have hbr : b * r ≤ 1 / 4 := by
    calc
      b * r ≤ b * (1 / (4 * b)) := mul_le_mul_of_nonneg_left hrb hb₀.le
      _ = 1 / 4 := by field_simp [hb₀.ne']
  have hbfrac : b < 1 / (2 * r) := by
    apply (lt_div_iff₀ (by positivity : 0 < 2 * r)).2
    nlinarith
  exact ⟨r, hr, by linarith⟩

/-- At the midpoint the derivative is positive exactly above the threshold. -/
theorem positive_crossing_derivative_mid {η b d : ℝ} (hη : 0 < η) (hd : 0 < d)
    (hb : slopeThreshold η d < b) : 0 < b - slope η d (d / 2) := by
  have hr : d / 2 ∈ Ioo (0 : ℝ) d := ⟨by linarith, by linarith⟩
  rw [(slope_eq_threshold_iff hη hd hr).2 rfl]
  exact sub_pos.2 hb

/-- Above the threshold the crossing map takes one value at two distinct points. -/
theorem exists_two_crossing_of_threshold_lt {η b d : ℝ}
    (hη : 0 < η) (hd : 0 < d) (hb : slopeThreshold η d < b) :
    ∃ r₁ r₂ : ℝ, r₁ ∈ Ioo 0 d ∧ r₂ ∈ Ioo 0 d ∧ r₁ ≠ r₂ ∧
      crossing η b d r₁ = crossing η b d r₂ := by
  by_contra h
  have hinj : InjOn (crossing η b d) (Ioo 0 d) := by
    intro r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    apply h
    exact ⟨r₁, r₂, hr₁, hr₂, hne, heq⟩
  have hm := ContinuousOn.strictMonoOn_of_injOn_Ioo (f := crossing η b d) hd
    (continuousOn_crossing (b := b) hη hd) hinj
  rcases hm with hmono | hanti
  · obtain ⟨r, hr, hneg⟩ := exists_negative_crossing_derivative hη hd hb
    have hd' := hasDerivAt_crossing (b := b) hη hd hr
    have hn := nonneg_of_strictMonoOn_hasDerivAt isOpen_Ioo hmono hr hd'
    linarith
  · have hr : d / 2 ∈ Ioo (0 : ℝ) d := ⟨by linarith, by linarith⟩
    have hd' := hasDerivAt_crossing (b := b) hη hd hr
    have hn := nonpos_of_strictAntiOn_hasDerivAt isOpen_Ioo hanti hr hd'
    have hp := positive_crossing_derivative_mid hη hd hb
    linarith

/-- Above the threshold some assistance value has two distinct own-level behaviours. -/
theorem exists_two_own_of_threshold_lt {η b d : ℝ}
    (hη : 0 < η) (hd : 0 < d) (hb : slopeThreshold η d < b) :
    ∃ g r₁ r₂ : ℝ, own (stopPar b d) (stopPoint g η d) r₁ ∧
      own (stopPar b d) (stopPoint g η d) r₂ ∧ r₁ ≠ r₂ := by
  have hb₀ : 0 < b := (slopeThreshold_pos hη hd).trans hb
  obtain ⟨r₁, r₂, hr₁, hr₂, hne, heq⟩ := exists_two_crossing_of_threshold_lt hη hd hb
  refine ⟨crossing η b d r₁, r₁, r₂, ?_, ?_, hne⟩
  · exact (own_stop_crossing_iff hη hb₀ hd).2 ⟨hr₁, rfl⟩
  · exact (own_stop_crossing_iff hη hb₀ hd).2 ⟨hr₂, heq⟩

/-- For a fixed assistance value, two behaviours are exactly two crossings of that value. -/
theorem exists_two_own_at_iff {g η b d : ℝ} (hη : 0 < η) (hb : 0 < b) (hd : 0 < d) :
    (∃ r₁ r₂ : ℝ, own (stopPar b d) (stopPoint g η d) r₁ ∧
      own (stopPar b d) (stopPoint g η d) r₂ ∧ r₁ ≠ r₂) ↔
    ∃ r₁ r₂ : ℝ, r₁ ∈ Ioo 0 d ∧ r₂ ∈ Ioo 0 d ∧ r₁ ≠ r₂ ∧
      crossing η b d r₁ = g ∧ crossing η b d r₂ = g := by
  constructor
  · rintro ⟨r₁, r₂, h₁, h₂, hne⟩
    have hc₁ := (own_stop_crossing_iff (g := g) hη hb hd).1 h₁
    have hc₂ := (own_stop_crossing_iff (g := g) hη hb hd).1 h₂
    exact ⟨r₁, r₂, hc₁.1, hc₂.1, hne, hc₁.2.symm, hc₂.2.symm⟩
  · rintro ⟨r₁, r₂, hr₁, hr₂, hne, hc₁, hc₂⟩
    exact ⟨r₁, r₂, (own_stop_crossing_iff hη hb hd).2 ⟨hr₁, hc₁.symm⟩,
      (own_stop_crossing_iff hη hb hd).2 ⟨hr₂, hc₂.symm⟩, hne⟩

/-- **Exact multiplicity threshold.** Some assistance value has two behaviours iff `b`
exceeds the closed slope threshold. -/
theorem exists_two_own_iff_threshold_lt {η b d : ℝ}
    (hη : 0 < η) (hb₀ : 0 < b) (hd : 0 < d) :
    (∃ g r₁ r₂ : ℝ, own (stopPar b d) (stopPoint g η d) r₁ ∧
      own (stopPar b d) (stopPoint g η d) r₂ ∧ r₁ ≠ r₂) ↔
      slopeThreshold η d < b := by
  constructor
  · rintro ⟨g, r₁, r₂, h₁, h₂, hne⟩
    by_contra h
    exact hne (own_stop_eq_of_le_threshold hη hb₀ hd (le_of_not_gt h) h₁ h₂)
  · exact exists_two_own_of_threshold_lt hη hd

/-- Sigmoid of a logarithm is a rational function of its positive argument. -/
theorem sigmoid_log {x : ℝ} (hx : 0 < x) :
    Real.sigmoid (Real.log x) = x / (1 + x) := by
  rw [sigmoid_eq_exp_div, Real.exp_log hx]

/-- Assistance strength for the explicit three-solution example. -/
noncomputable def exampleB : ℝ := Real.log (7 / 2)

/-- Assistance value for the explicit three-solution example. -/
noncomputable def exampleG : ℝ := 2 * Real.log (7 / 4)

theorem exampleB_pos : 0 < exampleB := Real.log_pos (by norm_num [exampleB])

theorem exampleG_eq : exampleG = Real.log (49 / 16) := by
  unfold exampleG
  rw [show 2 * Real.log (7 / 4) = Real.log ((7 / 4) ^ 2) by
    rw [Real.log_pow] ; norm_num]
  congr 1
  norm_num

theorem exampleB_mul_nat (n : ℕ) : exampleB * n = Real.log ((7 / 2) ^ n) := by
  rw [exampleB, Real.log_pow, mul_comm]

/-- The first explicit own-level solution, at `r = 1`. -/
theorem explicit_own_one :
    own (stopPar exampleB 4) (stopPoint exampleG 1 4) 1 := by
  apply (own_stop_weight_iff (by norm_num) exampleB_pos (by norm_num)).2
  refine ⟨by norm_num, by norm_num, ?_⟩
  have harg : exampleG - exampleB * 1 = Real.log (7 / 8) := by
    rw [exampleG_eq, show exampleB * (1 : ℝ) = Real.log ((7 / 2) ^ 1) by
      simpa using exampleB_mul_nat 1]
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1
    norm_num
  rw [harg, sigmoid_log (by norm_num : (0 : ℝ) < 7 / 8)]
  norm_num [Real.rpow_neg, Real.rpow_natCast]

/-- The second explicit own-level solution, at `r = 2`. -/
theorem explicit_own_two :
    own (stopPar exampleB 4) (stopPoint exampleG 1 4) 2 := by
  apply (own_stop_weight_iff (by norm_num) exampleB_pos (by norm_num)).2
  refine ⟨by norm_num, by norm_num, ?_⟩
  have harg : exampleG - exampleB * 2 = Real.log (1 / 4) := by
    rw [exampleG_eq, show exampleB * (2 : ℝ) = Real.log ((7 / 2) ^ 2) by
      simpa using exampleB_mul_nat 2]
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1
    norm_num
  rw [harg, sigmoid_log (by norm_num : (0 : ℝ) < 1 / 4)]
  norm_num [Real.rpow_neg, Real.rpow_natCast]

/-- The third explicit own-level solution, at `r = 3`. -/
theorem explicit_own_three :
    own (stopPar exampleB 4) (stopPoint exampleG 1 4) 3 := by
  apply (own_stop_weight_iff (by norm_num) exampleB_pos (by norm_num)).2
  refine ⟨by norm_num, by norm_num, ?_⟩
  have harg : exampleG - exampleB * 3 = Real.log (1 / 14) := by
    rw [exampleG_eq, show exampleB * (3 : ℝ) = Real.log ((7 / 2) ^ 3) by
      simpa using exampleB_mul_nat 3]
    rw [← Real.log_div (by norm_num) (by norm_num)]
    congr 1
    norm_num
  rw [harg, sigmoid_log (by norm_num : (0 : ℝ) < 1 / 14)]
  norm_num [Real.rpow_neg, Real.rpow_natCast]

/-- One parameter set with three distinct behaviours, at levels one, two and three. -/
theorem explicit_three_solutions :
    ∃ g r₁ r₂ r₃ : ℝ, r₁ < r₂ ∧ r₂ < r₃ ∧
      own (stopPar exampleB 4) (stopPoint g 1 4) r₁ ∧
      own (stopPar exampleB 4) (stopPoint g 1 4) r₂ ∧
      own (stopPar exampleB 4) (stopPoint g 1 4) r₃ := by
  exact ⟨exampleG, 1, 2, 3, by norm_num, by norm_num,
    explicit_own_one, explicit_own_two, explicit_own_three⟩

end SafeAgents.FleetOff.OwnMultiplicity
