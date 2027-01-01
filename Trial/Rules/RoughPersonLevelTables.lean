import Mathlib
import Trial.Rules.RoughPersonPowerTables

/-!
# Common tables for a person's level and convex power transforms

The count recursion cannot be transferred to `levelI` with zero drift: `levelI` is
concave in the count, so Jensen gives the opposite inequality at a hand-over.  The
first theorem below therefore states the two level-drift hypotheses explicitly.
The second main theorem uses the convex increasing transform `V ^ r`, `1 ≤ r`.
It has zero hand-over and arranged-move drift and hence needs no additional drift
budget.  Since `V ^ r = 2 ^ (r * ζ * levelI ζ V)` for positive `V`, this is a
common-table estimate for a power of the person's level, not for the additive level
itself.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

namespace Meas

/-- Jensen's inequality for a real power with exponent at least one, for the finite
measures used by the hierarchy models. -/
theorem expect_rpow_le {α : Type} {μ : Meas ℝ α} (hμ : Meas.IsProb μ)
    {X : α → ℝ} (hX : ∀ a ∈ μ.support, 0 ≤ X a) {r : ℝ} (hr : 1 ≤ r) :
    (Meas.expect μ X) ^ r ≤ Meas.expect μ fun a => (X a) ^ r := by
  classical
  exact (convexOn_rpow hr).map_sum_le (t := μ.support) (w := fun a => μ a) (p := X)
    (fun a _ => hμ.1 a) hμ.2 (fun a ha => hX a ha)

end Meas

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- A convex real power commutes with the move mean in the Jensen direction. -/
theorem after_rpow_le (hS : N.Sound) {s : Sit ι St} (hs : N.Moves s) {a : Ar}
    (ha : a ∈ N.base.menuAt s) {X : Sit ι St → ℝ} (hX : ∀ s, 0 ≤ X s)
    {r : ℝ} (hr : 1 ≤ r) :
    (N.after X s a) ^ r ≤ N.after (fun s => (X s) ^ r) s a := by
  match s, hs, ha with
  | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
  | ix :: up, hs, ha =>
      exact Meas.expect_rpow_le (hS.move ix.1 ix.2 hs.2 a ha)
        (fun m _ => hX ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) hr

end OpenHier

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
  {M : Rb → OpenHier H A (Rb → Act) ι St} {N : OpenHier H A (Rb → Act) ι St}
  {c : Sit ι St → Rb → Act} {b : Rb → J → ℝ}
  {w : Sit ι St → Rb → Act → ℝ} {p : Sit ι St → Rb → Act → ℝ}
  {W : World ι St (Rb → Act)} {len k : Sit ι St → ℕ} {d : Rb → ℝ} {d' : ℝ}

/-- **Common tables for a person's level, with its drift made explicit.**

This is the direct analogue of `person_count_tables` for
`I_h = levelI N.par.ζ (N.V (together p) h)`.  Unlike the count, the level does not
have zero hand-over drift by Jensen: concavity gives the reverse inequality.  The
two hypotheses `hIhand` and `hImove` are therefore exactly the additional bounds
needed by `bounded_shortfall_tables`.
-/
theorem person_level_tables {h : H} {lo R ρ : ℝ}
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
    (hIhand : ∀ s μ, N.base.hand s = some μ →
      levelI N.par.ζ (N.V (together p) h s) ≤
        Meas.expect μ (fun s => levelI N.par.ζ (N.V (together p) h s)) + ρ)
    (hImove : ∀ s, T.hier.Moves s →
      levelI N.par.ζ (N.V (together p) h s) ≤
        N.after (fun s => levelI N.par.ζ (N.V (together p) h s)) s (c s) + ρ)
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
  let X : Sit ι St → ℝ := fun s => levelI N.par.ζ (N.V (together p) h s)
  have hmain := bounded_shortfall_tables (T := T) (M := M) (N := N) (X := X)
    (lo := lo) (R := R) (ρ := ρ) hT hN hNS hf hNf hW hd0 hd hd0' hd' hR hρ hc
    (by simpa [X] using hcare) hb hj (by simpa [X] using hI)
    (by simpa [X] using hIhand) (by simpa [X] using hImove) hU0 hU hn hk s past
  simpa [X] using hmain

/-- **Common tables for a convex power of a person's count.**

For `1 ≤ r`, `X = V_h ^ r` is convex and increasing on the nonnegative counts.
`OpenHier.V_hand` and Jensen give zero hand-over drift.  If arbitration does not
lower the count, monotonicity and `OpenHier.after_rpow_le` also give zero drift at
an arranged move.  Thus the model-error term is exactly that of
`person_count_tables`, with no additional per-step drift.
-/
theorem person_rpow_tables {h : H} {lo R r : ℝ} (hr : 1 ≤ r)
    (hT : T.Ok) (hN : N.Ok) (hNS : N.Sound)
    (hf : ∀ i, SameFrame T.hier (M i)) (hNf : SameFrame T.hier N)
    (hW : W.Runs T.hier len) (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    (hd0' : 0 ≤ d') (hd' : W.Near N d') (hR : 0 ≤ R)
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hcare : T.CarefulBy M c
      (fun _ _ => fun s => lo + R - (N.V (together p) h s) ^ r) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    (hX : ∀ s, lo ≤ (N.V (together p) h s) ^ r ∧
      (N.V (together p) h s) ^ r ≤ lo + R)
    (hpow : ∀ s, T.hier.Moves s →
      N.V (together p) h s ≤ N.after (N.V (together p) h) s (c s))
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St)) :
    (N.V (together p) h s) ^ r ≤
      T.hier.endIn (W.events T.hier fun _ => together p) len
          (fun s => (N.V (together p) h s) ^ r) s past +
        k s * ∑ i, (U i + Real.log (n i)) / b i j +
          (len s : ℝ) * (R * (2 * ∑ i, d i + d')) := by
  let V : Sit ι St → ℝ := N.V (together p) h
  let X : Sit ι St → ℝ := fun s => (V s) ^ r
  have hNq : N.Laws (together p) := by
    intro s hs
    have hsT : T.hier.Moves s :=
      ⟨(hNf.hand_none s).2 hs.1, (hNf.atEdge s).symm.trans hs.2⟩
    rw [hNf.menuAt s]
    exact hT.laws hsT (hcare s hsT).1
  have hV : ∀ s, 0 ≤ V s := by
    intro s
    dsimp [V]
    exact zero_le_one.trans (OpenHier.one_le_V hN hNS hNq h s)
  have hXhand : ∀ s μ, N.base.hand s = some μ → X s ≤ Meas.expect μ X := by
    intro s μ hμ
    change (V s) ^ r ≤ Meas.expect μ (fun s => (V s) ^ r)
    dsimp [V]
    rw [OpenHier.V_hand hN (together p) h hμ]
    exact Meas.expect_rpow_le (hNS.handed s μ hμ)
      (fun s' _ => zero_le_one.trans (OpenHier.one_le_V hN hNS hNq h s')) hr
  have hXmove : ∀ s, T.hier.Moves s → X s ≤ N.after X s (c s) := by
    intro s hs
    have hsN : N.Moves s := ⟨(hNf.hand_none s).1 hs.1, (hNf.atEdge s).trans hs.2⟩
    have haN : c s ∈ N.base.menuAt s := by
      rw [hNf.menuAt s, hT.menu s hs]
      exact Fintype.mem_piFinset.2 (hc s hs)
    have hmono : (V s) ^ r ≤ (N.after V s (c s)) ^ r := by
      apply Real.rpow_le_rpow (hV s) _ (zero_le_one.trans hr)
      simpa [V] using hpow s hs
    have hJ : (N.after V s (c s)) ^ r ≤ N.after (fun s => (V s) ^ r) s (c s) :=
      OpenHier.after_rpow_le hNS hsN haN hV hr
    exact hmono.trans hJ
  have hmain := bounded_shortfall_tables (T := T) (M := M) (N := N) (X := X)
    (lo := lo) (R := R) (ρ := 0) hT hN hNS hf hNf hW hd0 hd hd0' hd' hR le_rfl hc
    (by simpa [X, V] using hcare) hb hj (by simpa [X, V] using hX)
    (by intro s μ hμ; simpa using hXhand s μ hμ)
    (by intro s hs; simpa using hXmove s hs) hU0 hU hn hk s past
  simpa [X, V] using hmain

end Team

/-- A positive count power is exactly an exponential of the person's level. -/
theorem rpow_eq_two_rpow_levelI {ζ V r : ℝ} (hζ : ζ ≠ 0) (hV : 0 < V) :
    V ^ r = (2 : ℝ) ^ (r * ζ * levelI ζ V) := by
  calc
    V ^ r = ((2 : ℝ) ^ (ζ * levelI ζ V)) ^ r :=
      congrArg (fun x : ℝ => x ^ r) (two_rpow_levelI hζ hV).symm
    _ = (2 : ℝ) ^ ((ζ * levelI ζ V) * r) := (Real.rpow_mul (by norm_num) _ _).symm
    _ = (2 : ℝ) ^ (r * ζ * levelI ζ V) := by congr 1; ring

end SafeAgents
