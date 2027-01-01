import Trial.Rules.RoughPersonLevelRange
import Trial.Rules.RoughPersonLevelSharp

/-!
# Jensen drift interfaces for person-level tables

This file isolates the exact finite-law estimate needed by
`Team.bounded_shortfall_tables`.  A uniform natural-log gap bound transports to
`levelI`, and a uniform `levelI` gap bound gives both hand-over and arranged-move
one-step estimates.  The arranged-move estimate for the *present* level additionally
assumes that the arranged move does not decrease the count.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

/-- A natural-log Jensen gap bound for every finite-support probability law whose
values lie in `[m, M]` on its support. -/
def UniformLogGap (m M G : ℝ) : Prop :=
  ∀ {α : Type} (μ : Meas ℝ α), Meas.IsProb μ → ∀ X : α → ℝ,
    (∀ a ∈ μ.support, m ≤ X a ∧ X a ≤ M) →
      Real.log (Meas.expect μ X) - Meas.expect μ (fun a => Real.log (X a)) ≤ G

/-- A `levelI` Jensen gap bound for every finite-support probability law whose
values lie in `[m, M]` on its support. -/
def UniformLevelIGap (ζ m M ρ : ℝ) : Prop :=
  ∀ {α : Type} (μ : Meas ℝ α), Meas.IsProb μ → ∀ X : α → ℝ,
    (∀ a ∈ μ.support, m ≤ X a ∧ X a ≤ M) →
      levelI ζ (Meas.expect μ X) -
        Meas.expect μ (fun a => levelI ζ (X a)) ≤ ρ

namespace Meas

/-- The additive-level Jensen gap is the natural-log gap multiplied by
`1 / ζ / log 2`. -/
theorem levelI_gap_eq_log_gap (ζ : ℝ) {α : Type} (μ : Meas ℝ α) (X : α → ℝ) :
    levelI ζ (Meas.expect μ X) - Meas.expect μ (fun a => levelI ζ (X a)) =
      (1 / ζ / Real.log 2) *
        (Real.log (Meas.expect μ X) - Meas.expect μ (fun a => Real.log (X a))) := by
  simp only [levelI_eq_log_mul]
  rw [show (fun a => (1 / ζ / Real.log 2) * Real.log (X a)) =
    (fun a => (1 / ζ / Real.log 2) • Real.log (X a)) from
      funext fun a => by simp only [smul_eq_mul]]
  rw [Meas.expect_smul_fun]
  simp only [smul_eq_mul]
  ring

/-- A natural-log gap bound gives the corresponding positive-`ζ` level gap bound. -/
theorem levelI_gap_le_of_log_gap {ζ G : ℝ} (hζ : 0 < ζ) {α : Type}
    (μ : Meas ℝ α) (X : α → ℝ)
    (h : Real.log (Meas.expect μ X) - Meas.expect μ (fun a => Real.log (X a)) ≤ G) :
    levelI ζ (Meas.expect μ X) - Meas.expect μ (fun a => levelI ζ (X a)) ≤
      (1 / ζ) * G / Real.log 2 := by
  rw [levelI_gap_eq_log_gap]
  have hc : 0 ≤ 1 / ζ / Real.log 2 :=
    (div_pos (one_div_pos.2 hζ) (Real.log_pos one_lt_two)).le
  have hmul := mul_le_mul_of_nonneg_left h hc
  convert hmul using 1
  ring

end Meas

/-- Transport a uniform natural-log gap bound to a uniform additive-level bound. -/
theorem UniformLogGap.levelI {ζ m M G : ℝ} (hζ : 0 < ζ)
    (h : UniformLogGap m M G) :
    UniformLevelIGap ζ m M ((1 / ζ) * G / Real.log 2) := by
  intro α μ hμ X hX
  exact Meas.levelI_gap_le_of_log_gap hζ μ X (h μ hμ X hX)

/-- The sharp two-point constant, viewed as a uniform level-drift constant once the
corresponding universal natural-log bound is supplied. -/
theorem UniformLogGap.optimalLevelI {ζ m M : ℝ} (hζ : 0 < ζ)
    (h : UniformLogGap m M (SharpTwoPoint.optimalLogGap m M)) :
    UniformLevelIGap ζ m M
      ((1 / ζ) * SharpTwoPoint.optimalLogGap m M / Real.log 2) :=
  UniformLogGap.levelI hζ h

namespace SharpTwoPoint

/-- The sharp natural-log Jensen constant is nonnegative. -/
theorem optimalLogGap_nonneg {m M : ℝ} (hm : 0 < m) (hM : m < M) :
    0 ≤ optimalLogGap m M := by
  have ht := gapParameter_pos hm hM
  have hlog := Real.log_le_sub_one_of_pos ht
  dsimp only [optimalLogGap]
  linarith

end SharpTwoPoint

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- A uniform level gap bound controls the hand-over drift of a person's level. -/
theorem levelI_hand_drift_of_uniformGap {m M ρ : ℝ}
    (hgap : UniformLevelIGap N.par.ζ m M ρ) (hN : N.Ok) (hNS : N.Sound)
    {p : Sit ι St → Ar → ℝ} {h : H} {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hhand : N.base.hand s = some μ)
    (hbounds : ∀ s, m ≤ N.V p h s ∧ N.V p h s ≤ M) :
    levelI N.par.ζ (N.V p h s) -
      Meas.expect μ (fun s => levelI N.par.ζ (N.V p h s)) ≤ ρ := by
  rw [OpenHier.V_hand hN p h hhand]
  exact hgap μ (hNS.handed s μ hhand) (N.V p h) (fun a _ => hbounds a)

/-- A uniform level gap bound controls the Jensen gap of any arranged-move mean. -/
theorem levelI_after_gap_of_uniformGap {m M ρ : ℝ}
    (hgap : UniformLevelIGap N.par.ζ m M ρ) (hNS : N.Sound)
    {s : Sit ι St} (hs : N.Moves s) {a : Ar} (ha : a ∈ N.base.menuAt s)
    (V : Sit ι St → ℝ) (hbounds : ∀ s, m ≤ V s ∧ V s ≤ M) :
    levelI N.par.ζ (N.after V s a) -
      N.after (fun s => levelI N.par.ζ (V s)) s a ≤ ρ := by
  match s, hs, ha with
  | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
  | ix :: up, hs, ha =>
      exact hgap _ (hNS.move ix.1 ix.2 hs.2 a ha)
        (fun m => V ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))
        (fun m _ => hbounds ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))

/-- If an arranged move does not decrease the count, a uniform level gap bound
controls the rise of the present level by that move's expected successor level. -/
theorem levelI_move_drift_of_uniformGap {m M ρ : ℝ}
    (hgap : UniformLevelIGap N.par.ζ m M ρ) (hNS : N.Sound) (hζ : 0 < N.par.ζ)
    (hm : 0 < m) {s : Sit ι St} (hs : N.Moves s) {a : Ar} (ha : a ∈ N.base.menuAt s)
    (V : Sit ι St → ℝ) (hbounds : ∀ s, m ≤ V s ∧ V s ≤ M)
    (hnondec : V s ≤ N.after V s a) :
    levelI N.par.ζ (V s) ≤ N.after (fun s => levelI N.par.ζ (V s)) s a + ρ := by
  have hmono : levelI N.par.ζ (V s) ≤ levelI N.par.ζ (N.after V s a) :=
    levelI_le_levelI_of_le_of_pos hζ (hm.trans_le (hbounds s).1) hnondec
  have hgap' := levelI_after_gap_of_uniformGap hgap hNS hs ha V hbounds
  linarith

end OpenHier

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
  {M : Rb → OpenHier H A (Rb → Act) ι St} {N : OpenHier H A (Rb → Act) ι St}
  {c : Sit ι St → Rb → Act} {b : Rb → J → ℝ}
  {w : Sit ι St → Rb → Act → ℝ} {p : Sit ι St → Rb → Act → ℝ}
  {W : World ι St (Rb → Act)} {len k : Sit ι St → ℕ} {d : Rb → ℝ} {d' : ℝ}

/-- **Person-level tables from a uniform Jensen gap.**  The level range `R` still
multiplies the different-models error, but the additional per-step drift is the sharp
Jensen constant `ρ`, not `R`.  Nondecrease of the count at arranged moves is needed to
compare the present level with the level of the arranged-move mean. -/
theorem person_level_tables_of_uniformGap {h : H} {lo R m M' ρ : ℝ}
    (hgap : UniformLevelIGap N.par.ζ m M' ρ) (hm : 0 < m)
    (hT : T.Ok) (hN : N.Ok) (hNS : N.Sound)
    (hf : ∀ i, SameFrame T.hier (M i)) (hNf : SameFrame T.hier N)
    (hW : W.Runs T.hier len) (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    (hd0' : 0 ≤ d') (hd' : W.Near N d') (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hcare : T.CarefulBy M c
      (fun _ _ => fun s => lo + R - levelI N.par.ζ (N.V (together p) h s)) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    (hI : ∀ s, lo ≤ levelI N.par.ζ (N.V (together p) h s) ∧
      levelI N.par.ζ (N.V (together p) h s) ≤ lo + R)
    (hV : ∀ s, m ≤ N.V (together p) h s ∧ N.V (together p) h s ≤ M')
    (hpow : ∀ s, T.hier.Moves s →
      N.V (together p) h s ≤ N.after (N.V (together p) h) s (c s))
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St)) :
    levelI N.par.ζ (N.V (together p) h s) ≤
      T.hier.endIn (W.events T.hier fun _ => together p) len
          (fun s => levelI N.par.ζ (N.V (together p) h s)) s past +
        k s * ∑ i, (U i + Real.log (n i)) / b i j +
          (len s : ℝ) * (R * (2 * ∑ i, d i + d') + ρ) := by
  let V : Sit ι St → ℝ := N.V (together p) h
  have hbounds : ∀ s, m ≤ V s ∧ V s ≤ M' := by simpa [V] using hV
  have hIhand : ∀ s μ, N.base.hand s = some μ →
      levelI N.par.ζ (N.V (together p) h s) ≤
        Meas.expect μ (fun s => levelI N.par.ζ (N.V (together p) h s)) + ρ := by
    intro s μ hμ
    have hd : levelI N.par.ζ (V s) -
        Meas.expect μ (fun s => levelI N.par.ζ (V s)) ≤ ρ := by
      simpa [V] using
        (OpenHier.levelI_hand_drift_of_uniformGap hgap hN hNS hμ hbounds)
    dsimp [V] at hd
    linarith
  have hImove : ∀ s, T.hier.Moves s →
      levelI N.par.ζ (N.V (together p) h s) ≤
        N.after (fun s => levelI N.par.ζ (N.V (together p) h s)) s (c s) + ρ := by
    intro s hs
    have hsN : N.Moves s := ⟨(hNf.hand_none s).1 hs.1, (hNf.atEdge s).trans hs.2⟩
    have haN : c s ∈ N.base.menuAt s := by
      rw [hNf.menuAt s, hT.menu s hs]
      exact Fintype.mem_piFinset.2 (hc s hs)
    have hnondec : V s ≤ N.after V s (c s) := by simpa [V] using hpow s hs
    have hd := OpenHier.levelI_move_drift_of_uniformGap
      hgap hNS hNS.zeta hm hsN haN V hbounds hnondec
    simpa [V] using hd
  exact person_level_tables (T := T) (M := M) (N := N)
    (lo := lo) (R := R) (ρ := ρ) hT hN hNS hf hNf hW hd0 hd hd0' hd' hR hρ hc
    hcare hb hj hI hIhand hImove hU0 hU hn hk s past

/-- **Count-range person-level tables with a uniform natural-log Jensen constant.**
This is the count-range specialization of `person_level_tables_of_uniformGap`; `G` will
be `SharpTwoPoint.optimalLogGap m M'` for the sharp bound. -/
theorem person_level_tables_count_range_of_uniformLogGap {h : H} {m M' G : ℝ}
    (hm : 0 < m) (hmM : m < M') (hgap : UniformLogGap m M' G) (hG : 0 ≤ G)
    (hT : T.Ok) (hN : N.Ok) (hNS : N.Sound)
    (hf : ∀ i, SameFrame T.hier (M i)) (hNf : SameFrame T.hier N)
    (hW : W.Runs T.hier len) (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    (hd0' : 0 ≤ d') (hd' : W.Near N d')
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hcare : T.CarefulBy M c
      (fun _ _ => fun s => levelI N.par.ζ M' -
        levelI N.par.ζ (N.V (together p) h s)) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    (hV : ∀ s, m ≤ N.V (together p) h s ∧ N.V (together p) h s ≤ M')
    (hpow : ∀ s, T.hier.Moves s →
      N.V (together p) h s ≤ N.after (N.V (together p) h) s (c s))
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St)) :
    levelI N.par.ζ (N.V (together p) h s) ≤
      T.hier.endIn (W.events T.hier fun _ => together p) len
          (fun s => levelI N.par.ζ (N.V (together p) h s)) s past +
        k s * ∑ i, (U i + Real.log (n i)) / b i j +
          (len s : ℝ) * (((1 / N.par.ζ) * Real.logb 2 (M' / m)) *
            (2 * ∑ i, d i + d') + (1 / N.par.ζ) * G / Real.log 2) := by
  have hM : 0 < M' := hm.trans hmM
  have hρ : 0 ≤ (1 / N.par.ζ) * G / Real.log 2 :=
    div_nonneg (mul_nonneg (one_div_pos.2 hNS.zeta).le hG) (Real.log_pos one_lt_two).le
  have hupper : levelI N.par.ζ m +
      (levelI N.par.ζ M' - levelI N.par.ζ m) = levelI N.par.ζ M' := by ring
  have hR : 0 ≤ levelI N.par.ζ M' - levelI N.par.ζ m :=
    sub_nonneg.2 (levelI_le_levelI_of_le_of_pos hNS.zeta hm hmM.le)
  have hI : ∀ s, levelI N.par.ζ m ≤ levelI N.par.ζ (N.V (together p) h s) ∧
      levelI N.par.ζ (N.V (together p) h s) ≤
        levelI N.par.ζ m + (levelI N.par.ζ M' - levelI N.par.ζ m) := by
    intro s
    have hs := hV s
    constructor
    · exact levelI_le_levelI_of_le_of_pos hNS.zeta hm hs.1
    · rw [hupper]
      exact levelI_le_levelI_of_le_of_pos hNS.zeta (hm.trans_le hs.1) hs.2
  have hmain := person_level_tables_of_uniformGap (T := T) (M := M) (N := N)
    (lo := levelI N.par.ζ m) (R := levelI N.par.ζ M' - levelI N.par.ζ m)
    (m := m) (M' := M') (ρ := (1 / N.par.ζ) * G / Real.log 2)
    (UniformLogGap.levelI hNS.zeta hgap) hm hT hN hNS hf hNf hW hd0 hd hd0' hd' hR hρ hc
    (by simpa only [hupper] using hcare) hb hj hI hV hpow hU0 hU hn hk s past
  have hwidth : levelI N.par.ζ M' - levelI N.par.ζ m =
      (1 / N.par.ζ) * Real.logb 2 (M' / m) :=
    levelI_sub_levelI_eq_logb_div hm hM
  simpa only [hwidth] using hmain

end Team

end SafeAgents
