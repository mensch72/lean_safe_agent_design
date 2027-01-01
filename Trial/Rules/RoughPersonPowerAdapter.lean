import Trial.Rules.RoughOverseerTables
import Trial.Rules.HierReal

/-!
# Person-power tables through the bounded-terminal-value adapter

`Team.common_tables_range` applies to a terminal shortfall.  A person's count is
a backward value, not definitionally such a terminal value.  The theorems here
make the additional table-agreement hypothesis explicit: at the start, the
common terminal shortfall table equals the current shortfall of the protected
value.  They then give the same start-versus-terminal estimate for the count
`V_h` and for its level `I_h`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
  {M : Rb → OpenHier H A (Rb → Act) ι St}
  {c : Sit ι St → Rb → Act} {b : Rb → J → ℝ}
  {w : Sit ι St → Rb → Act → ℝ} {p : Sit ι St → Rb → Act → ℝ}
  {W : World ι St (Rb → Act)} {len k : Sit ι St → ℕ} {d : Rb → ℝ}

/-- **A bounded value whose current shortfall agrees with a common terminal
table at the start.**  The protected value `v` lies in `[lo, lo + R]`.  All
robots respect the terminal tables of the shortfall `lo + R - v`.  If at `s`
the `j`th such table equals the current shortfall, the present value is at most
the expected terminal value in the world plus the usual budgets and model
error.  No separate monotonicity hypothesis is needed: it is encoded in the
terminal-table agreement.
-/
theorem value_tables_of_start_eq {lo R : ℝ} {v : Sit ι St → ℝ}
    (hT : T.Ok) (hf : ∀ i, SameFrame T.hier (M i)) (hW : W.Runs T.hier len)
    (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    {K : J → OpenHier H A (Rb → Act) ι St}
    (hK : ∀ j, (K j).Ok) (hKS : ∀ j, (K j).Sound)
    (hKf : ∀ j, SameFrame T.hier (K j)) {d' : J → ℝ}
    (hd0' : ∀ j, 0 ≤ d' j) (hd' : ∀ j, W.Near (K j) (d' j))
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hR : 0 ≤ R) (hv : ∀ s, lo ≤ v s ∧ v s ≤ lo + R)
    (h : T.CarefulBy M c
      (fun _ j => riskBy (K j) c (fun s => lo + R - v s)) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i,
      w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St))
    (hstart : riskBy (K j) c (fun s => lo + R - v s) s = lo + R - v s) :
    v s ≤ T.hier.endIn (W.events T.hier fun _ => together p) len v s past +
      k s * ∑ i, (U i + Real.log (n i)) / b i j +
        (len s : ℝ) * (R * (2 * ∑ i, d i + d' j)) := by
  let C : ℝ := lo + R
  let F : Sit ι St → ℝ := fun s => C - v s
  have hF : ∀ s, 0 ≤ F s ∧ F s ≤ R := by
    intro s
    have hs := hv s
    dsimp [F, C]
    constructor <;> linarith [hs.1, hs.2]
  change T.CarefulBy M c (fun _ j => riskBy (K j) c F) b w p at h
  change riskBy (K j) c F s = C - v s at hstart
  have hmain := common_tables_range (T := T) (M := M) (K := K) (d' := d')
    (e := F) (D := R) (j := j) hT hf hW hd0 hd hK hKS hKf hd0' hd'
    hc hR hF h hb hj hU0 hU hn hk s past
  have hqT : T.hier.Allowed (fun _ => together p) :=
    fun _ s hs => hT.laws hs (h s hs).1
  have hE : T.hier.Runs (W.events T.hier fun _ => together p) len := hW.events hqT
  have hEnd : T.hier.endIn (W.events T.hier fun _ => together p) len F s past =
      C - T.hier.endIn (W.events T.hier fun _ => together p) len v s past := by
    dsimp [F]
    rw [show (fun s => C - v s) = (fun s => -v s + C) by funext s'; ring]
    rw [OpenHier.endIn_add_const hE, OpenHier.endIn_neg hE]
    ring
  rw [hEnd, hstart] at hmain
  dsimp [C] at hmain
  linarith

end Team

end SafeAgents
