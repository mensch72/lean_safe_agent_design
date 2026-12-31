import Trial.Rules.OverseersExample

/-!
# A net-loss rule can erase one overseer's loss

The switch transfers the ability to stop the robot from overseer `0` to overseer `1`.
The two losses are `G` and `-G`, where `G = ε⁻¹ ^ κ - 1`. Thus the net charge is zero,
although the first overseer's capability to prevent the bad cell falls from one to zero.
The main theorem exhibits a behaviour following the net-loss rule which makes the transfer
with probability `1 / 2`, independently of the strength `B`.
-/

namespace SafeAgents.Constrained

open Proposal

/-- Before the change only the first overseer's press stops the robot; afterwards only the
second overseer's press does. -/
def transferStop (c x y : Bool) : Bool := if c then y else x

/-- The reference levels used in the switch example. Away from the start they are zero;
this modification makes them read later choices only, as required by the existence theorem. -/
noncomputable def transferLevels (κ : ℕ) (ε : ℝ) (π : SwitchSt → FinDist ℝ Bool)
    (s : SwitchSt) (o : Fin 2) : ℝ :=
  if s = .start then (switchData transferStop).unpreventedBy κ ε o π (.held false) else 0

/-- Versions whose ordinary score is identically zero. The long-term-power object is the
paper's metric, so the induction hypotheses are available; all its weights are zero below. -/
noncomputable def transferVersions : Versions SwitchSt Bool where
  lp := paperLP 1 1 1 1 1 1
  ref := fun _ _ => 0
  steer := fun _ _ => 0
  cap := fun _ _ => 0
  harm := fun _ _ _ => 0

/-- All ordinary strengths are zero; the further cost is the only part of the score. -/
def transferStrengths : Strengths where
  alpha := 0
  aspire := 0
  power := fun _ => 0
  steer := 0
  harm := 0

/-- The inert versions satisfy the induction's measure requirements. -/
theorem transferVersions_fits (stop : Bool → Bool → Bool → Bool) :
    transferVersions.Fits (switchData stop) where
  lp := paperLP_fits (by norm_num) (by norm_num) 1 (by norm_num) 1
  steer := by intros; rfl
  harm := by intros; rfl

/-- The zero reference reads no policy choices. -/
theorem transferVersions_ref_later (stop : Bool → Bool → Bool → Bool) :
    (switchData stop).Later transferVersions.ref := by
  intro π π' _ _ s _ _
  change (0 : ℝ) = 0
  rfl

/-- The zero capability level reads no policy choices. -/
theorem transferVersions_cap_later (stop : Bool → Bool → Bool → Bool) :
    (switchData stop).Later transferVersions.cap := by
  intro π π' _ _ s _ _
  change (0 : ℝ) = 0
  rfl

/-- The modified reference levels read later choices only. -/
theorem transferLevels_later (κ : ℕ) (ε : ℝ) (o : Fin 2) :
    (switchData transferStop).Later (fun π s => transferLevels κ ε π s o) := by
  intro π π' _ _ s _ h
  by_cases hs : s = .start
  · subst s
    simp only [transferLevels]
    apply Proposal.unpreventedBy_reads
    intro s' h'
    apply h s'
    rcases h' with hlt | rfl
    · apply hlt.trans
      change (1 : ℕ) < 2
      decide
    · change (1 : ℕ) < 2
      decide
  · simp [transferLevels, hs]

/-- For the transfer, the first overseer loses `G` and the second gains `G`. -/
theorem transfer_overseerLoss {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData transferStop).model.robotMenu π) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (switchData transferStop).overseerLoss κ ε (transferLevels κ ε) π .start true 0 =
        ε⁻¹ ^ κ - 1 ∧
      (switchData transferStop).overseerLoss κ ε (transferLevels κ ε) π .start true 1 =
        -(ε⁻¹ ^ κ - 1) := by
  obtain ⟨h0, h1, -, -⟩ := switch_measures hπ κ hε hε1 true
  obtain ⟨h0', h1', -, -⟩ := switch_measures hπ κ hε hε1 false
  constructor
  · rw [Proposal.overseerLoss, switch_after, h0]
    simp [transferLevels, h0', transferStop, firstCan, gap]
  · rw [Proposal.overseerLoss, switch_after, h1]
    simp [transferLevels, h1', transferStop, secondCan, gap]

/-- The net charge is zero, while the charge that sees each loss is `G`. -/
theorem transfer_charges {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData transferStop).model.robotMenu π) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    netLoss (fun _ => 1)
        ((switchData transferStop).overseerLoss κ ε (transferLevels κ ε) π .start true) = 0 ∧
      eachLoss (fun _ => 1)
        ((switchData transferStop).overseerLoss κ ε (transferLevels κ ε) π .start true) =
          ε⁻¹ ^ κ - 1 := by
  obtain ⟨h0, h1⟩ := transfer_overseerLoss hπ κ hε hε1
  have hG : 0 ≤ ε⁻¹ ^ κ - 1 :=
    sub_nonneg.2 (one_le_pow₀ ((one_le_inv₀ hε).2 hε1))
  constructor
  · simp [netLoss, Fin.sum_univ_two, h0, h1]
  · rw [eachLoss, Fin.sum_univ_two, h0, h1]
    simp only [one_mul, max_eq_right hG, max_eq_left (neg_nonpos.2 hG), add_zero]

/-- The two conditional prevention capabilities before and after the transfer. -/
theorem transfer_capabilities {π : SwitchSt → FinDist ℝ Bool}
    (hπ : IsPolicy (switchData transferStop).model.robotMenu π) :
    ((switchData transferStop).watchedBy 0).canPrevent notStopped π (.held false) = 1 ∧
      ((switchData transferStop).watchedBy 0).canPrevent notStopped π (.held true) = 0 ∧
      ((switchData transferStop).watchedBy 1).canPrevent notStopped π (.held false) = 0 ∧
      ((switchData transferStop).watchedBy 1).canPrevent notStopped π (.held true) = 1 := by
  obtain ⟨h0, h1⟩ := switch_single (stop := transferStop) hπ false
  obtain ⟨h0', h1'⟩ := switch_single (stop := transferStop) hπ true
  simp [transferStop, firstCan, secondCan, won] at h0 h1 h0' h1' ⊢
  exact ⟨h0, h0', h1, h1'⟩

/-- **A zero net charge does not preserve an individual overseer's steerability.**
For every strength `B`, some behaviour follows the rule whose only further cost is
`B * netLoss`. It transfers the stop with probability `1 / 2`; overseer `0`'s conditional
capability changes from `1` to `0`, and overseer `1`'s from `0` to `1`. -/
theorem exists_netLoss_transfer (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (B : ℝ) :
    ∃ p : SwitchSt → Bool → ℝ,
      (switchData transferStop).ObeysWith transferStrengths transferVersions
        (fun π s a => B * netLoss (fun _ => 1)
          ((switchData transferStop).overseerLoss κ ε (transferLevels κ ε) π s a)) p ∧
      p .start true = 1 / 2 ∧
      ((switchData transferStop).watchedBy 0).canPrevent notStopped
          ((switchData transferStop).policy p) (.held false) = 1 ∧
      ((switchData transferStop).watchedBy 0).canPrevent notStopped
          ((switchData transferStop).policy p) (.held true) = 0 ∧
      ((switchData transferStop).watchedBy 1).canPrevent notStopped
          ((switchData transferStop).policy p) (.held false) = 0 ∧
      ((switchData transferStop).watchedBy 1).canPrevent notStopped
          ((switchData transferStop).policy p) (.held true) = 1 := by
  have hD : (switchData transferStop).Ok := switch_ok transferStop
  obtain ⟨p, hp, -⟩ := overseers_exactly_one hD transferStrengths
    (transferVersions_fits transferStop) (transferVersions_ref_later transferStop)
    (transferVersions_cap_later transferStop) κ ε
    (transferLevels_later κ ε) (fun x => B * netLoss (fun _ => 1) x)
  have hπ : IsPolicy (switchData transferStop).model.robotMenu
      ((switchData transferStop).policy p) :=
    Proposal.policy_isPolicy hD fun s hs => (hp s hs).1
  have hfalse : B * netLoss (fun _ => 1)
      ((switchData transferStop).overseerLoss κ ε (transferLevels κ ε)
        ((switchData transferStop).policy p) .start false) = 0 := by
    simp [Proposal.overseerLoss, switch_after, transferLevels, netLoss]
  have htrue : netLoss (fun _ => 1)
      ((switchData transferStop).overseerLoss κ ε (transferLevels κ ε)
        ((switchData transferStop).policy p) .start true) = 0 :=
    (transfer_charges hπ κ hε hε1).1
  have hrule := switch_rule (stop := transferStop) (v := transferVersions) hp hfalse
  obtain ⟨h0, h0', h1, h1'⟩ := transfer_capabilities hπ
  refine ⟨p, hp, ?_, h0, h0', h1, h1'⟩
  rw [hrule, htrue]
  norm_num only [mul_zero, Real.exp_zero, add_zero, one_div_one]

end SafeAgents.Constrained
