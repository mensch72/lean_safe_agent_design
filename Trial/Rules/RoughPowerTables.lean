import Trial.Rules.RoughTeam

/-!
# Common tables for long-term power

The protected quantity is the shortfall `lo + R - L`, rather than the chance of an
outcome.  `Team.carefulBy_le` therefore gives an upper bound on the expected shortfall,
which is the same thing as a lower bound on expected long-term power.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

namespace World

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}
  {W : World ι St Ar} {δ : ℝ}

/-- The hand-over analogue of `World.Near.range`: a function with values between zero and
`D` has its mean changed by at most `δ * D`. -/
theorem Near.hand_range (hW : W.Near N δ) (past : List (Sit ι St)) {s : Sit ι St}
    {μ : Meas ℝ (Sit ι St)} (hμ : N.base.hand s = some μ) {f : Sit ι St → ℝ} {D : ℝ}
    (hf : ∀ s', 0 ≤ f s' ∧ f s' ≤ D) :
    |Meas.expect (W.hand past s) f - Meas.expect μ f| ≤ δ * D := by
  have hD : 0 ≤ D := (hf s).1.trans (hf s).2
  obtain rfl | hD := hD.eq_or_lt
  · have h0 : f = fun _ => 0 := funext fun s' => le_antisymm (hf s').2 (hf s').1
    rw [h0]
    simp [Meas.expect]
  · have h1 := hW.hand past s μ hμ (fun s' => D⁻¹ * f s') fun s' =>
      ⟨mul_nonneg (inv_nonneg.2 hD.le) (hf s').1, by
        rw [inv_mul_le_iff₀ hD, mul_one]
        exact (hf s').2⟩
    have h2 := Meas.expect_smul_fun (W.hand past s) D⁻¹ f
    have h3 := Meas.expect_smul_fun μ D⁻¹ f
    simp only [smul_eq_mul] at h2 h3
    rw [h2, h3, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hD), inv_mul_le_iff₀ hD] at h1
    linarith

end World

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
  {M : Rb → OpenHier H A (Rb → Act) ι St} {N : OpenHier H A (Rb → Act) ι St}
  {c : Sit ι St → Rb → Act} {b : Rb → J → ℝ}
  {w : Sit ι St → Rb → Act → ℝ} {p : Sit ι St → Rb → Act → ℝ}
  {W : World ι St (Rb → Act)} {len k : Sit ι St → ℕ} {d : Rb → ℝ} {d' : ℝ}

/-- **Common tables for long-term power.**  All robots use the same shortfall table
`lo + R - N.L (together p)`, while robot `i` evaluates deviations by `M i`.  If the
arrangement does not lower the power in `N`, and the power stays in `[lo, lo + R]`, then
the expected terminal power is at least the present power less the budgets and the
linear-in-steps model error.  The error is `R` times the corresponding common-table error
for a chance. -/
theorem power_tables [Fintype H] [Nonempty H] {lo R : ℝ}
    (hT : T.Ok) (hN : N.Ok) (hNS : N.Sound) (hη : 0 < N.par.η)
    (hf : ∀ i, SameFrame T.hier (M i)) (hNf : SameFrame T.hier N)
    (hW : W.Runs T.hier len) (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    (hd0' : 0 ≤ d') (hd' : W.Near N d') (hR : 0 ≤ R)
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (h : T.CarefulBy M c (fun _ _ => fun s => lo + R - N.L (together p) s) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    (hL : ∀ s, lo ≤ N.L (together p) s ∧ N.L (together p) s ≤ lo + R)
    (hpow : ∀ s, T.hier.Moves s →
      N.L (together p) s ≤ N.after (N.L (together p)) s (c s))
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St)) :
    N.L (together p) s ≤
      T.hier.endIn (W.events T.hier fun _ => together p) len (N.L (together p)) s past +
        k s * ∑ i, (U i + Real.log (n i)) / b i j +
          (len s : ℝ) * (R * (2 * ∑ i, d i + d')) := by
  let F : Sit ι St → ℝ := fun s => lo + R - N.L (together p) s
  change T.CarefulBy M c (fun _ _ => F) b w p at h
  have hqT : T.hier.Allowed (fun _ => together p) :=
    fun _ s hs => hT.laws hs (h s hs).1
  have hE : T.hier.Runs (W.events T.hier fun _ => together p) len := hW.events hqT
  have hNq : N.Laws (together p) := by
    intro s hs
    have hsT : T.hier.Moves s :=
      ⟨(hNf.hand_none s).2 hs.1, (hNf.atEdge s).symm.trans hs.2⟩
    rw [hNf.menuAt s]
    exact hT.laws hsT (h s hsT).1
  have hF : ∀ s, 0 ≤ F s ∧ F s ≤ R := by
    intro s
    have hs := hL s
    dsimp [F]
    constructor <;> linarith [hs.1, hs.2]
  have hFhand : ∀ s μ, N.base.hand s = some μ → Meas.expect μ F ≤ F s := by
    intro s μ hμ
    have hLhand := OpenHier.L_hand_le hN hNS hη hNq s μ hμ
    have hprob := hNS.handed s μ hμ
    have he : Meas.expect μ F = lo + R - Meas.expect μ (N.L (together p)) := by
      dsimp [F]
      rw [show (fun s => lo + R - N.L (together p) s) =
        fun s => (lo + R) • (1 : ℝ) + (-1) • N.L (together p) s by
          funext x
          simp only [smul_eq_mul]
          ring]
      rw [Meas.expect_add_fun, Meas.expect_smul_fun, Meas.expect_smul_fun,
        compound_expect_const, hprob.2]
      simp only [smul_eq_mul, mul_one]
      ring
    rw [he]
    dsimp [F]
    linarith
  have hFmove : ∀ s, T.hier.Moves s → N.after F s (c s) ≤ F s := by
    intro s hs
    have hsN : N.Moves s := ⟨(hNf.hand_none s).1 hs.1, (hNf.atEdge s).trans hs.2⟩
    have haN : c s ∈ N.base.menuAt s := by
      rw [hNf.menuAt s, hT.menu s hs]
      exact Fintype.mem_piFinset.2 (hc s hs)
    have he : N.after F s (c s) = lo + R - N.after (N.L (together p)) s (c s) := by
      dsimp [F]
      rw [show (fun s => lo + R - N.L (together p) s) =
        fun s => (lo + R) * (1 : ℝ) + (-1) * N.L (together p) s by funext x; ring]
      rw [OpenHier.after_lin, OpenHier.after_const hNS hsN haN]
      ring
    rw [he]
    dsimp [F]
    linarith [hpow s hs]
  have h1 : ∀ past s μ, T.hier.base.hand s = some μ →
      Meas.expect (W.hand past s) F ≤ F s + d' * R := by
    intro past s μ hμ
    obtain ⟨μ', hμ'⟩ : ∃ μ', N.base.hand s = some μ' := by
      cases hNhand : N.base.hand s with
      | some μ' => exact ⟨μ', rfl⟩
      | none =>
          have hTnone : T.hier.base.hand s = none := (hNf.hand_none s).2 hNhand
          rw [hTnone] at hμ
          exact absurd hμ (by simp)
    have hnear := hd'.hand_range past hμ' hF
    have hmodel := hFhand s μ' hμ'
    linarith [(abs_le.1 hnear).2]
  have h2 : ∀ past s, T.hier.Moves s →
      Meas.expect (W.move past s (c s)) F ≤ F s + d' * R := by
    intro past s hs
    have hsN : N.Moves s := ⟨(hNf.hand_none s).1 hs.1, (hNf.atEdge s).trans hs.2⟩
    have haN : c s ∈ N.base.menuAt s := by
      rw [hNf.menuAt s, hT.menu s hs]
      exact Fintype.mem_piFinset.2 (hc s hs)
    have hnear := hd'.range past hsN haN hF
    have hmodel := hFmove s hs
    linarith [(abs_le.1 hnear).2]
  have h3 : ∀ past s, T.hier.Moves s → ∀ i, ∀ a ∈ Fintype.piFinset (T.menu s),
      |Meas.expect (W.move past s a) F - (M i).after F s a| ≤ d i * R := by
    intro past s hs i a ha
    have hsM : (M i).Moves s := ⟨(hf i).hand_none s |>.1 hs.1, ((hf i).atEdge s).trans hs.2⟩
    have haM : a ∈ (M i).base.menuAt s := by
      rw [(hf i).menuAt s, hT.menu s hs]
      exact ha
    exact (hd i).range past hsM haM hF
  have hmain := carefulBy_le (T := T) (M := M) hT hW h hb hj hc
    (F := F) (e := F) (η := fun i _ => d i * R) (ρ := d' * R)
    (fun _ _ => le_rfl) (fun i _ => mul_nonneg (hd0 i) hR) (mul_nonneg hd0' hR)
    h1 h2 h3 hU0 hU hn hk s past
  have hsum : ∑ m ∈ range (len s), (2 * ∑ i, d i * R + d' * R) =
      (len s : ℝ) * (R * (2 * ∑ i, d i + d')) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    push_cast
    ring
  have hEnd : T.hier.endIn (W.events T.hier fun _ => together p) len F s past =
      lo + R - T.hier.endIn (W.events T.hier fun _ => together p) len
        (N.L (together p)) s past := by
    dsimp [F]
    rw [show (fun s => lo + R - N.L (together p) s) =
      fun s => (-N.L (together p) s) + (lo + R) by funext x; ring]
    rw [OpenHier.endIn_add_const hE, OpenHier.endIn_neg hE]
    ring
  rw [hEnd, hsum] at hmain
  dsimp [F] at hmain
  linarith

end Team

end SafeAgents
