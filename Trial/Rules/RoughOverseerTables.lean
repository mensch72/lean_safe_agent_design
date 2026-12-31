import Trial.Rules.RoughPowerTables
import Trial.Rules.HierDamage

/-!
# Common tables for the overseer's unprevented deficit

The existing `Team.harm_tables` applies to terminal values in `[0, 1]`.  The
overseer deficit instead lies in an interval whose length is fixed by the
number of cells and the capability floor.  This file shifts that interval to
`[0, D]`, proves the corresponding common-table estimate, and shifts back.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)
open HierProposal (meanAct)

namespace OpenHier

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-- The mean at the end of a constant is that constant. -/
theorem endMean_const (hN : N.Ok) (hS : N.Sound) {p : Sit ι St → Ar → ℝ}
    (hp : N.Laws p) (C : ℝ) (s : Sit ι St) :
    N.endMean (fun _ => C) p s = C := by
  refine hier_induction hN (T := fun s => N.endMean (fun _ => C) p s = C)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · rw [endMean, back_hand hN _ _ p hμ]
    change Meas.expect μ (N.endMean (fun _ => C) p) = C
    rw [Meas.expect_congr ih, compound_expect_const, (hS.handed s μ hμ).2, mul_one]
  · rw [endMean, back_edge _ _ p hs he]
  · rw [endMean_move hN _ p hs]
    have hAfter : ∀ a ∈ N.base.menuAt s, N.after (N.endMean (fun _ => C) p) s a = C := by
      intro a ha
      rw [show N.after (N.endMean (fun _ => C) p) s a = N.after (fun _ => C) s a from
        mean_congr (leads_move hN hs ha) (fun _ s' h => ih s' h)]
      exact after_const hS hs ha C
    calc
      meanAct (N.base.menuAt s) (p s) (N.after (N.endMean (fun _ => C) p) s) =
          meanAct (N.base.menuAt s) (p s) (fun _ => C) := by
        unfold HierProposal.meanAct
        exact Finset.sum_congr rfl fun a ha => by rw [hAfter a ha]
      _ = C := meanAct_const (hp s hs) C

end OpenHier

namespace Team

variable {H A Rb Act B Γ Θ ι : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St} [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]
  {N : OpenHier H A (Rb → Act) ι St} {c : Sit ι St → Rb → Act} {e : Sit ι St → ℝ}

/-- Adding a constant to the terminal values adds it to their table of risks. -/
theorem riskBy_add_const (hT : T.Ok) (hN : N.Ok) (hS : N.Sound)
    (hf : SameFrame T.hier N) (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (C : ℝ) (s : Sit ι St) :
    riskBy N c (fun s => e s + C) s = riskBy N c e s + C := by
  have hlaws : N.Laws (arranged c) := by
    intro s hs
    have hsT : T.hier.Moves s :=
      ⟨(hf.hand_none s).2 hs.1, (hf.atEdge s).symm.trans hs.2⟩
    rw [hf.menuAt s]
    exact hT.laws_arranged hc hsT
  unfold riskBy
  have he : (fun s => e s + C) = (fun s => 1 * e s + C * (1 : ℝ)) := by
    funext s'
    ring
  rw [he, OpenHier.endMean_lin hN e (fun _ => (1 : ℝ)) 1 C (arranged c) s,
    OpenHier.endMean_const hN hS hlaws]
  ring

/-- A table of risks inherits any nonnegative upper bound on its terminal values. -/
theorem riskBy_range_upto {D : ℝ} (hT : T.Ok) (hN : N.Ok) (hS : N.Sound)
    (hf : SameFrame T.hier N) (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (he : ∀ s, 0 ≤ e s ∧ e s ≤ D) (s : Sit ι St) :
    0 ≤ riskBy N c e s ∧ riskBy N c e s ≤ D := by
  refine OpenHier.hier_induction hN
    (T := fun s => 0 ≤ riskBy N c e s ∧ riskBy N c e s ≤ D)
    (fun s μ hμ ih => ?_) (fun s h1 h2 => ?_) (fun s hs ih => ?_) s
  · have hp := hS.handed s μ hμ
    have h1 := Meas.expect_mono hp.1 (f := fun _ => 0) (g := riskBy N c e) fun s' hs' =>
      (ih s' hs').1
    have h2 := Meas.expect_mono hp.1 (f := riskBy N c e) (g := fun _ => D) fun s' hs' =>
      (ih s' hs').2
    rw [compound_expect_const, hp.2, mul_one] at h1 h2
    rw [riskBy_hand hN hμ]
    exact ⟨h1, h2⟩
  · rw [riskBy_ended hf (OpenHier.ended_iff.2 ⟨(hf.hand_none s).2 h1,
      (hf.atEdge s).symm.trans h2⟩)]
    exact he s
  · have hs' : T.hier.Moves s :=
      ⟨(hf.hand_none s).2 hs.1, (hf.atEdge s).symm.trans hs.2⟩
    have ha : c s ∈ N.base.menuAt s := by
      rw [hf.menuAt s, hT.menu s hs']
      exact Fintype.mem_piFinset.2 (hc s hs')
    have h3 : ∀ ix up, s = ix :: up → ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 (c s)).support,
        0 ≤ riskBy N c e ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) ∧
          riskBy N c e ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) ≤ D := fun ix up hsu m hm => by
      subst hsu
      exact ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 _ ha m hm)
    have h4 := OpenHier.after_mono hS hs ha (f := fun _ => 0) (g := riskBy N c e)
      fun ix up hsu m hm => (h3 ix up hsu m hm).1
    have h5 := OpenHier.after_mono hS hs ha (f := riskBy N c e) (g := fun _ => D)
      fun ix up hsu m hm => (h3 ix up hsu m hm).2
    rw [OpenHier.after_const hS hs ha] at h4 h5
    rw [riskBy_move hT hN hf hs' (hc s hs')]
    exact ⟨h4, h5⟩

end Team

end SafeAgents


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
  {e : Sit ι St → ℝ}

/-- **Common tables for a bounded terminal value.**  This is `harm_tables` with the
interval `[0, 1]` replaced by `[0, D]`.  Both the one-step model errors and the error of
the table's own model are multiplied by `D`. -/
theorem common_tables_range {D : ℝ} (hT : T.Ok)
    (hf : ∀ i, SameFrame T.hier (M i)) (hW : W.Runs T.hier len)
    (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    {K : J → OpenHier H A (Rb → Act) ι St}
    (hK : ∀ j, (K j).Ok) (hKS : ∀ j, (K j).Sound)
    (hKf : ∀ j, SameFrame T.hier (K j)) {d' : J → ℝ}
    (hd0' : ∀ j, 0 ≤ d' j) (hd' : ∀ j, W.Near (K j) (d' j))
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hD : 0 ≤ D) (he : ∀ s, 0 ≤ e s ∧ e s ≤ D)
    (h : T.CarefulBy M c (fun _ j => riskBy (K j) c e) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i,
      w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St)) :
    T.hier.endIn (W.events T.hier fun _ => together p) len e s past ≤
      riskBy (K j) c e s + k s * ∑ i, (U i + Real.log (n i)) / b i j +
        (len s : ℝ) * (D * (2 * ∑ i, d i + d' j)) := by
  have hr := riskBy_range_upto hT (hK j) (hKS j) (hKf j) hc he
  have h1 : ∀ past s μ, T.hier.base.hand s = some μ →
      Meas.expect (W.hand past s) (riskBy (K j) c e) ≤
        riskBy (K j) c e s + d' j * D := by
    intro past s μ hμ
    obtain ⟨μ', hμ'⟩ : ∃ μ', (K j).base.hand s = some μ' := by
      cases hKhand : (K j).base.hand s with
      | some μ' => exact ⟨μ', rfl⟩
      | none =>
          have hTnone : T.hier.base.hand s = none := (hKf j).hand_none s |>.2 hKhand
          rw [hTnone] at hμ
          exact absurd hμ (by simp)
    have hnear := (hd' j).hand_range past hμ' hr
    rw [riskBy_hand (hK j) hμ']
    linarith [(abs_le.1 hnear).2]
  have h2 : ∀ past s, T.hier.Moves s →
      Meas.expect (W.move past s (c s)) (riskBy (K j) c e) ≤
        riskBy (K j) c e s + d' j * D := by
    intro past s hs
    have hsK : (K j).Moves s :=
      ⟨(hKf j).hand_none s |>.1 hs.1, (hKf j).atEdge s |>.trans hs.2⟩
    have haK : c s ∈ (K j).base.menuAt s := by
      rw [(hKf j).menuAt s, hT.menu s hs]
      exact Fintype.mem_piFinset.2 (hc s hs)
    have hnear := (hd' j).range past hsK haK hr
    rw [riskBy_move hT (hK j) (hKf j) hs (hc s hs)]
    linarith [(abs_le.1 hnear).2]
  have h3 : ∀ past s, T.hier.Moves s → ∀ i, ∀ a ∈ Fintype.piFinset (T.menu s),
      |Meas.expect (W.move past s a) (riskBy (K j) c e) -
        (M i).after (riskBy (K j) c e) s a| ≤ d i * D := by
    intro past s hs i a ha
    have hsM : (M i).Moves s :=
      ⟨(hf i).hand_none s |>.1 hs.1, (hf i).atEdge s |>.trans hs.2⟩
    have haM : a ∈ (M i).base.menuAt s := by
      rw [(hf i).menuAt s, hT.menu s hs]
      exact ha
    exact (hd i).range past hsM haM hr
  have hmain := carefulBy_le (T := T) (M := M) hT hW h hb hj hc
    (F := riskBy (K j) c e) (e := e) (η := fun i _ => d i * D) (ρ := d' j * D)
    (fun _ hs => (riskBy_ended (hKf j) hs).ge)
    (fun i _ => mul_nonneg (hd0 i) hD) (mul_nonneg (hd0' j) hD)
    h1 h2 h3 hU0 hU hn hk s past
  have hsum : ∑ m ∈ range (len s), (2 * ∑ i, d i * D + d' j * D) =
      (len s : ℝ) * (D * (2 * ∑ i, d i + d' j)) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    ring
  rwa [hsum] at hmain

/-- **Common tables for the overseer's unprevented deficit.**  The deficit is shifted
by the number of cells, so that `HierProposal.unprevented_range` puts it in
`[0, cells.length * ε⁻¹ ^ κ]`.  After shifting back, the expected terminal deficit is
bounded by its common arranged table, the budgets, and the interval length times the
usual linear common-table error. -/
theorem steer_tables {κ : ℕ} {ε : ℝ} {o : Rb} (hT : T.Ok) (hε : 0 < ε)
    (hf : ∀ i, SameFrame T.hier (M i)) (hW : W.Runs T.hier len)
    (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    {K : J → OpenHier H A (Rb → Act) ι St}
    (hK : ∀ j, (K j).Ok) (hKS : ∀ j, (K j).Sound)
    (hKf : ∀ j, SameFrame T.hier (K j)) {d' : J → ℝ}
    (hd0' : ∀ j, 0 ≤ d' j) (hd' : ∀ j, W.Near (K j) (d' j))
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (h : T.CarefulBy M c (fun _ j => riskBy (K j) c
      (fun s => (T.robot o).unprevented κ ε (together p) s +
        (T.robot o).cells.length)) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i,
      w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St)) :
    T.hier.endIn (W.events T.hier fun _ => together p) len
        ((T.robot o).unprevented κ ε (together p)) s past ≤
      riskBy (K j) c ((T.robot o).unprevented κ ε (together p)) s +
        k s * ∑ i, (U i + Real.log (n i)) / b i j +
        (len s : ℝ) * (((T.robot o).cells.length : ℝ) * ε⁻¹ ^ κ *
          (2 * ∑ i, d i + d' j)) := by
  let V : Sit ι St → ℝ := (T.robot o).unprevented κ ε (together p)
  let C : ℝ := (T.robot o).cells.length
  let R : ℝ := C * ε⁻¹ ^ κ
  have hV : ∀ s, 0 ≤ V s + C ∧ V s + C ≤ R := by
    intro s
    have hs := HierProposal.unprevented_range (T.robot o) κ hε (together p) s
    dsimp [V, C, R]
    constructor <;> linarith [hs.1, hs.2]
  have hR : 0 ≤ R := (hV s).1.trans (hV s).2
  change T.CarefulBy M c (fun _ j => riskBy (K j) c (fun s => V s + C)) b w p at h
  have hmain := common_tables_range (T := T) (M := M) (K := K) (d' := d')
    (e := fun s => V s + C) (D := R) (j := j) hT hf hW hd0 hd hK hKS hKf hd0' hd'
    hc hR hV h hb hj hU0 hU hn hk s past
  have hqT : T.hier.Allowed (fun _ => together p) :=
    fun _ s hs => hT.laws hs (h s hs).1
  have hE : T.hier.Runs (W.events T.hier fun _ => together p) len := hW.events hqT
  have hEnd : T.hier.endIn (W.events T.hier fun _ => together p) len
      (fun s => V s + C) s past =
      T.hier.endIn (W.events T.hier fun _ => together p) len V s past + C :=
    OpenHier.endIn_add_const hE V C s past
  have hRisk : riskBy (K j) c (fun s => V s + C) s = riskBy (K j) c V s + C :=
    riskBy_add_const hT (hK j) (hKS j) (hKf j) hc C s
  rw [hEnd, hRisk] at hmain
  dsimp [V, C, R] at hmain
  linarith

end Team

end SafeAgents
