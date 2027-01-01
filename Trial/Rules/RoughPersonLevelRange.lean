import Trial.Rules.RoughPersonLevelJensen

/-!
# Common level tables from a uniform range

A uniform range bound bounds every finite probability average by the same interval.
Consequently the additive level has drift at most the length of that interval, both at a
hand-over and at an arranged move.  This removes the two abstract drift hypotheses from
`Team.person_level_tables`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

namespace Meas

/-- An upper bound on the support bounds the expectation under a probability law. -/
theorem expect_le_of_isProb_on_support {α : Type} {μ : Meas ℝ α}
    (hμ : Meas.IsProb μ) {X : α → ℝ} {b : ℝ}
    (hX : ∀ a ∈ μ.support, X a ≤ b) : Meas.expect μ X ≤ b := by
  calc
    Meas.expect μ X ≤ Meas.expect μ (fun _ => b) := Meas.expect_mono hμ.1 hX
    _ = b := by rw [compound_expect_const, hμ.2, mul_one]

/-- A lower bound on the support bounds the expectation under a probability law. -/
theorem le_expect_of_isProb_on_support {α : Type} {μ : Meas ℝ α}
    (hμ : Meas.IsProb μ) {X : α → ℝ} {b : ℝ}
    (hX : ∀ a ∈ μ.support, b ≤ X a) : b ≤ Meas.expect μ X := by
  calc
    b = Meas.expect μ (fun _ => b) := by rw [compound_expect_const, hμ.2, mul_one]
    _ ≤ Meas.expect μ X := Meas.expect_mono hμ.1 hX

/-- If all values lie in an interval of length `R`, any one value exceeds the mean by at
most `R`. -/
theorem self_le_expect_add_range {α : Type} {μ : Meas ℝ α} {X : α → ℝ} {lo R : ℝ}
    (hμ : Meas.IsProb μ) (hX : ∀ a, lo ≤ X a ∧ X a ≤ lo + R) (a : α) :
    X a ≤ Meas.expect μ X + R := by
  have hlo : lo ≤ Meas.expect μ X :=
    le_expect_of_isProb_on_support hμ (fun b _ => (hX b).1)
  have ha := (hX a).2
  linarith

end Meas

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- A uniform range bound is inherited by the mean after an arranged move. -/
theorem after_mem_range (hS : N.Sound) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) {X : Sit ι St → ℝ} {lo hi : ℝ}
    (hX : ∀ s, lo ≤ X s ∧ X s ≤ hi) :
    lo ≤ N.after X s a ∧ N.after X s a ≤ hi := by
  constructor
  · have h : N.after (fun _ => lo) s a ≤ N.after X s a :=
      after_mono hS hs ha (fun ix up _ m _ => (hX ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)).1)
    rwa [after_const hS hs ha lo] at h
  · have h : N.after X s a ≤ N.after (fun _ => hi) s a :=
      after_mono hS hs ha (fun ix up _ m _ => (hX ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)).2)
    rwa [after_const hS hs ha hi] at h

/-- If all values lie in an interval of length `R`, the present value exceeds the arranged
move mean by at most `R`. -/
theorem self_le_after_add_range (hS : N.Sound) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) {X : Sit ι St → ℝ} {lo R : ℝ}
    (hX : ∀ s, lo ≤ X s ∧ X s ≤ lo + R) :
    X s ≤ N.after X s a + R := by
  have hlo := (after_mem_range hS hs ha hX).1
  have hs' := (hX s).2
  linarith

end OpenHier

/-- `levelI` is monotone on positive counts when `ζ` is positive. -/
theorem levelI_le_levelI_of_le_of_pos {ζ x y : ℝ} (hζ : 0 < ζ) (hx : 0 < x)
    (hxy : x ≤ y) : levelI ζ x ≤ levelI ζ y := by
  exact mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two hx hxy)
    (one_div_pos.2 hζ).le

/-- The width of the level interval induced by a positive count interval is a log-ratio. -/
theorem levelI_sub_levelI_eq_logb_div {ζ m M : ℝ} (hm : 0 < m) (hM : 0 < M) :
    levelI ζ M - levelI ζ m = (1 / ζ) * Real.logb 2 (M / m) := by
  rw [levelI, levelI, Real.logb_div hM.ne' hm.ne']
  ring

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
  {M : Rb → OpenHier H A (Rb → Act) ι St} {N : OpenHier H A (Rb → Act) ι St}
  {c : Sit ι St → Rb → Act} {b : Rb → J → ℝ}
  {w : Sit ι St → Rb → Act → ℝ} {p : Sit ι St → Rb → Act → ℝ}
  {W : World ι St (Rb → Act)} {len k : Sit ι St → ℕ} {d : Rb → ℝ} {d' : ℝ}

/-- **Unconditional drift from a uniform level range.**  If the person's level lies in
`[lo, lo + R]` at every state, both reference drifts are at most `R`; no separate `hIhand`
or `hImove` hypothesis is needed.  The care hypothesis uses this same interval. -/
theorem person_level_tables_range {h : H} {lo R : ℝ}
    (hT : T.Ok) (hN : N.Ok) (hNS : N.Sound)
    (hf : ∀ i, SameFrame T.hier (M i)) (hNf : SameFrame T.hier N)
    (hW : W.Runs T.hier len) (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    (hd0' : 0 ≤ d') (hd' : W.Near N d') (hR : 0 ≤ R)
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hcare : T.CarefulBy M c
      (fun _ _ => fun s => lo + R - levelI N.par.ζ (N.V (together p) h s)) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    (hI : ∀ s, lo ≤ levelI N.par.ζ (N.V (together p) h s) ∧
      levelI N.par.ζ (N.V (together p) h s) ≤ lo + R)
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St)) :
    levelI N.par.ζ (N.V (together p) h s) ≤
      T.hier.endIn (W.events T.hier fun _ => together p) len
          (fun s => levelI N.par.ζ (N.V (together p) h s)) s past +
        k s * ∑ i, (U i + Real.log (n i)) / b i j +
          (len s : ℝ) * (R * (2 * ∑ i, d i + d') + R) := by
  let X : Sit ι St → ℝ := fun s => levelI N.par.ζ (N.V (together p) h s)
  have hX : ∀ s, lo ≤ X s ∧ X s ≤ lo + R := by simpa [X] using hI
  have hXhand : ∀ s μ, N.base.hand s = some μ → X s ≤ Meas.expect μ X + R := by
    intro s μ hμ
    exact Meas.self_le_expect_add_range (hNS.handed s μ hμ) hX s
  have hXmove : ∀ s, T.hier.Moves s → X s ≤ N.after X s (c s) + R := by
    intro s hs
    have hsN : N.Moves s := ⟨(hNf.hand_none s).1 hs.1, (hNf.atEdge s).trans hs.2⟩
    have haN : c s ∈ N.base.menuAt s := by
      rw [hNf.menuAt s, hT.menu s hs]
      exact Fintype.mem_piFinset.2 (hc s hs)
    exact OpenHier.self_le_after_add_range hNS hsN haN hX
  have hmain := person_level_tables (T := T) (M := M) (N := N)
    (lo := lo) (R := R) (ρ := R) hT hN hNS hf hNf hW hd0 hd hd0' hd' hR hR hc
    (by simpa [X] using hcare) hb hj hX hXhand hXmove hU0 hU hn hk s past
  simpa [X] using hmain

/-- **Common level tables from a positive count range.**  If `0 < m ≤ V_h ≤ M'` at every
state, the level lies between `levelI ζ m` and `levelI ζ M'`.  Both drifts are therefore
bounded by their difference, which equals `(1 / ζ) * log₂ (M' / m)`.  No `hIhand`, `hImove`,
or separate lower bound `1 ≤ V_h` is required. -/
theorem person_level_tables_count_range {h : H} {m M' : ℝ}
    (hm : 0 < m) (hmM : m ≤ M')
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
            (2 * ∑ i, d i + d') + (1 / N.par.ζ) * Real.logb 2 (M' / m)) := by
  have hM : 0 < M' := hm.trans_le hmM
  have hupper : levelI N.par.ζ m +
      (levelI N.par.ζ M' - levelI N.par.ζ m) = levelI N.par.ζ M' := by ring
  have hR : 0 ≤ levelI N.par.ζ M' - levelI N.par.ζ m :=
    sub_nonneg.2 (levelI_le_levelI_of_le_of_pos hNS.zeta hm hmM)
  have hI : ∀ s, levelI N.par.ζ m ≤ levelI N.par.ζ (N.V (together p) h s) ∧
      levelI N.par.ζ (N.V (together p) h s) ≤
        levelI N.par.ζ m + (levelI N.par.ζ M' - levelI N.par.ζ m) := by
    intro s
    have hs := hV s
    constructor
    · exact levelI_le_levelI_of_le_of_pos hNS.zeta hm hs.1
    · rw [hupper]
      exact levelI_le_levelI_of_le_of_pos hNS.zeta (hm.trans_le hs.1) hs.2
  have hmain := person_level_tables_range (T := T) (M := M) (N := N)
    (lo := levelI N.par.ζ m) (R := levelI N.par.ζ M' - levelI N.par.ζ m)
    hT hN hNS hf hNf hW hd0 hd hd0' hd' hR hc
    (by simpa only [hupper] using hcare) hb hj hI hU0 hU hn hk s past
  have hwidth : levelI N.par.ζ M' - levelI N.par.ζ m =
      (1 / N.par.ζ) * Real.logb 2 (M' / m) :=
    levelI_sub_levelI_eq_logb_div hm hM
  simpa only [hwidth] using hmain

end Team

end SafeAgents
