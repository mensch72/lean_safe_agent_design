import Trial.Rules.RoughTeam

/-!
# One-step common-table bounds for the overseer

The overseer's unprevented deficit is a backward value with a maximum over the
overseer's orders.  It is not definitionally a terminal `riskBy` table.  This file
proves the move-step estimate without hiding the arranged action's drift, and then
specializes it to the shifted unprevented deficit.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)
open HierProposal (meanAct)

namespace HierProposal

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

/-- The unprevented deficit shifted by the number of cells, so that its lower
bound is zero. -/
noncomputable def shiftedUnprevented (D : HierProposal H A Ar B Γ Θ ι St)
    (κ : ℕ) (ε : ℝ) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  D.unprevented κ ε p s + D.cells.length

/-- The shifted deficit lies in `[0, cells.length * ε⁻¹ ^ κ]`. -/
theorem shiftedUnprevented_range (D : HierProposal H A Ar B Γ Θ ι St)
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    0 ≤ D.shiftedUnprevented κ ε p s ∧
      D.shiftedUnprevented κ ε p s ≤ D.cells.length * ε⁻¹ ^ κ := by
  have h := HierProposal.unprevented_range D κ hε p s
  dsimp [shiftedUnprevented]
  constructor <;> linarith [h.1, h.2]

end HierProposal

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
  {M : Rb → OpenHier H A (Rb → Act) ι St} {c : Sit ι St → Rb → Act}
  {f : Rb → J → Sit ι St → ℝ} {b : Rb → J → ℝ}
  {w : Sit ι St → Rb → Act → ℝ} {p : Sit ι St → Rb → Act → ℝ}
  {W : World ι St (Rb → Act)} {κ : ℕ} {ε : ℝ} {d : Rb → ℝ}

/-- **A careful move, with the arranged drift kept explicit.**  The actual joint
move is bounded by the arranged move, all robots' budgets, and twice their table
errors.  No monotonicity of the followed function is assumed. -/
theorem carefulBy_move_with_drift_le (hT : T.Ok)
    (h : T.CarefulBy M c f b w p) (hb : ∀ i j, 0 ≤ b i j) {j : J}
    (hj : ∀ i, 0 < b i j) (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    {F : Sit ι St → ℝ} {η : Rb → ℝ} (hη : ∀ i, 0 ≤ η i)
    (past : List (Sit ι St)) {s : Sit ι St} (hs : T.hier.Moves s)
    (h3 : ∀ i, ∀ a ∈ Fintype.piFinset (T.menu s),
      |Meas.expect (W.move past s a) F - (M i).after (f i j) s a| ≤ η i)
    {U : Rb → ℝ}
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i,
      w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i) :
    ∑ a ∈ Fintype.piFinset (T.menu s), joint (p s) a *
        Meas.expect (W.move past s a) F ≤
      Meas.expect (W.move past s (c s)) F +
        ∑ i, (U i + Real.log (n i)) / b i j + 2 * ∑ i, η i := by
  have hps := (h s hs).1
  have h4 := mean_le_arranged (fun a => Meas.expect (W.move past s a) F) hps
    (Fintype.mem_piFinset.2 (hc s hs))
  have h5 : ∀ i, ∑ x ∈ T.menu s i, p s i x * chargeArranged (T.menu s)
      (fun a => Meas.expect (W.move past s a) F) (c s) i x ≤
        (U i + Real.log (n i)) / b i j + 2 * η i := fun i => by
    have h6 : ∀ x ∈ T.menu s i, p s i x * chargeArranged (T.menu s)
        (fun a => Meas.expect (W.move past s a) F) (c s) i x ≤
          p s i x * T.chargeBy M c (f i j) s i x + p s i x * (2 * η i) := fun x hx => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (chargeArranged_le_add (h3 i) (hη i) (fun i => hT.menu_nonempty hs i)
          (hc s hs i) hx) ((hps i).1 x)
    refine (sum_le_sum h6).trans ?_
    rw [sum_add_distrib, ← Finset.sum_mul, lawsOf_sum hps i, one_mul]
    exact add_le_add_left
      (h.mean_charge_le hT hb (hj i) hs (hc s hs i) (hU s hs i) (hn s hs i)) _
  have h7 := sum_le_sum fun i (_ : i ∈ univ) => h5 i
  rw [sum_add_distrib, ← mul_sum] at h7
  linarith

/-- **The overseer's shifted deficit after one careful move.**  All robots use the
same shifted deficit table, computed under their actual joint behaviour.  Each
robot evaluates deviations by its own near model.  The arranged action's drift in
the world is kept on the right; no hand-over or arranged-move monotonicity is
assumed. -/
theorem overseer_move_with_drift_le [Fintype H] {o : Rb}
    (hT : T.Ok) (hε : 0 < ε) (hf : ∀ i, SameFrame T.hier (M i))
    (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (h : T.CarefulBy M c
      (fun _ _ => (T.robot o).shiftedUnprevented κ ε (together p)) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    {U : Rb → ℝ}
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i,
      w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (past : List (Sit ι St)) {s : Sit ι St} (hs : T.hier.Moves s) :
    ∑ a ∈ Fintype.piFinset (T.menu s), joint (p s) a * Meas.expect (W.move past s a)
        ((T.robot o).shiftedUnprevented κ ε (together p)) ≤
      Meas.expect (W.move past s (c s))
        ((T.robot o).shiftedUnprevented κ ε (together p)) +
        ∑ i, (U i + Real.log (n i)) / b i j +
          2 * ∑ i, d i * ((T.robot o).cells.length * ε⁻¹ ^ κ) := by
  let D := T.robot o
  let F := D.shiftedUnprevented κ ε (together p)
  let R : ℝ := D.cells.length * ε⁻¹ ^ κ
  have hF : ∀ s, 0 ≤ F s ∧ F s ≤ R := fun s =>
    D.shiftedUnprevented_range κ hε (together p) s
  have hR : 0 ≤ R :=
    mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (inv_nonneg.2 hε.le) κ)
  change T.CarefulBy M c (fun _ _ => F) b w p at h
  change ∑ a ∈ Fintype.piFinset (T.menu s), joint (p s) a *
      Meas.expect (W.move past s a) F ≤
    Meas.expect (W.move past s (c s)) F +
      ∑ i, (U i + Real.log (n i)) / b i j + 2 * ∑ i, d i * R
  refine carefulBy_move_with_drift_le hT h hb hj hc
    (η := fun i => d i * R) (fun i => mul_nonneg (hd0 i) hR) past hs ?_ hU hn
  intro i a ha
  have hsM : (M i).Moves s :=
    ⟨(hf i).hand_none s |>.1 hs.1, ((hf i).atEdge s).trans hs.2⟩
  have haM : a ∈ (M i).base.menuAt s := by
    rw [(hf i).menuAt s, hT.menu s hs]
    exact ha
  exact (hd i).range past hsM haM hF

end Team

end SafeAgents
