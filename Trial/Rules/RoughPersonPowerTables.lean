import Trial.Rules.RoughPowerTables

/-!
# Common tables for a person's count and level

The general estimate below follows a bounded quantity `X` through an arranged play. The
robots respect the shortfall `lo + R - X`; `ρ` is the allowed one-step rise of `X` in the
reference model. The count `V_h` has zero hand-over drift by `OpenHier.V_hand`. For the
level `I_h = levelI ζ V_h`, the hand-over drift must be stated separately: logarithms have
the opposite Jensen direction from the long-term level `L`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset
open Constrained.TeamRule (together)

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype J]
  {M : Rb → OpenHier H A (Rb → Act) ι St} {N : OpenHier H A (Rb → Act) ι St}
  {c : Sit ι St → Rb → Act} {b : Rb → J → ℝ}
  {w : Sit ι St → Rb → Act → ℝ} {p : Sit ι St → Rb → Act → ℝ}
  {W : World ι St (Rb → Act)} {len k : Sit ι St → ℕ} {d : Rb → ℝ} {d' : ℝ}

/-- **A common shortfall table for any bounded quantity with bounded drift.**

If `X` lies in `[lo, lo + R]`, rises by at most `ρ` at a reference hand-over or arranged
move, and every robot respects the same shortfall table `lo + R - X`, then the expected
terminal `X` in the world is at least the present `X`, less the soft-choice budgets and the
linear model error. The per-step error is `R * (2 * ∑ i, d i + d') + ρ`.
-/
theorem bounded_shortfall_tables {X : Sit ι St → ℝ} {lo R ρ : ℝ}
    (hT : T.Ok) (_hN : N.Ok) (hNS : N.Sound)
    (hf : ∀ i, SameFrame T.hier (M i)) (hNf : SameFrame T.hier N)
    (hW : W.Runs T.hier len) (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    (hd0' : 0 ≤ d') (hd' : W.Near N d') (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (h : T.CarefulBy M c (fun _ _ => fun s => lo + R - X s) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    (hX : ∀ s, lo ≤ X s ∧ X s ≤ lo + R)
    (hXhand : ∀ s μ, N.base.hand s = some μ → X s ≤ Meas.expect μ X + ρ)
    (hXmove : ∀ s, T.hier.Moves s → X s ≤ N.after X s (c s) + ρ)
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St)) :
    X s ≤
      T.hier.endIn (W.events T.hier fun _ => together p) len X s past +
        k s * ∑ i, (U i + Real.log (n i)) / b i j +
          (len s : ℝ) * (R * (2 * ∑ i, d i + d') + ρ) := by
  let F : Sit ι St → ℝ := fun s => lo + R - X s
  change T.CarefulBy M c (fun _ _ => F) b w p at h
  have hqT : T.hier.Allowed (fun _ => together p) :=
    fun _ s hs => hT.laws hs (h s hs).1
  have hE : T.hier.Runs (W.events T.hier fun _ => together p) len := hW.events hqT
  have hF : ∀ s, 0 ≤ F s ∧ F s ≤ R := by
    intro s
    have hs := hX s
    dsimp [F]
    constructor <;> linarith [hs.1, hs.2]
  have hFhand : ∀ s μ, N.base.hand s = some μ → Meas.expect μ F ≤ F s + ρ := by
    intro s μ hμ
    have hmodel := hXhand s μ hμ
    have hprob := hNS.handed s μ hμ
    have he : Meas.expect μ F = lo + R - Meas.expect μ X := by
      dsimp [F]
      rw [show (fun s => lo + R - X s) =
        fun s => (lo + R) • (1 : ℝ) + (-1) • X s by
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
  have hFmove : ∀ s, T.hier.Moves s → N.after F s (c s) ≤ F s + ρ := by
    intro s hs
    have hsN : N.Moves s := ⟨(hNf.hand_none s).1 hs.1, (hNf.atEdge s).trans hs.2⟩
    have haN : c s ∈ N.base.menuAt s := by
      rw [hNf.menuAt s, hT.menu s hs]
      exact Fintype.mem_piFinset.2 (hc s hs)
    have he : N.after F s (c s) = lo + R - N.after X s (c s) := by
      dsimp [F]
      rw [show (fun s => lo + R - X s) =
        fun s => (lo + R) * (1 : ℝ) + (-1) * X s by funext x; ring]
      rw [OpenHier.after_lin, OpenHier.after_const hNS hsN haN]
      ring
    rw [he]
    dsimp [F]
    linarith [hXmove s hs]
  have h1 : ∀ past s μ, T.hier.base.hand s = some μ →
      Meas.expect (W.hand past s) F ≤ F s + (ρ + d' * R) := by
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
      Meas.expect (W.move past s (c s)) F ≤ F s + (ρ + d' * R) := by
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
    (F := F) (e := F) (η := fun i _ => d i * R) (ρ := ρ + d' * R)
    (fun _ _ => le_rfl) (fun i _ => mul_nonneg (hd0 i) hR)
    (add_nonneg hρ (mul_nonneg hd0' hR)) h1 h2 h3 hU0 hU hn hk s past
  have hsum : ∑ m ∈ range (len s), (2 * ∑ i, d i * R + (ρ + d' * R)) =
      (len s : ℝ) * (R * (2 * ∑ i, d i + d') + ρ) := by
    rw [sum_const, card_range, nsmul_eq_mul]
    rw [← Finset.sum_mul]
    ring
  have hEnd : T.hier.endIn (W.events T.hier fun _ => together p) len F s past =
      lo + R - T.hier.endIn (W.events T.hier fun _ => together p) len X s past := by
    dsimp [F]
    rw [show (fun s => lo + R - X s) =
      fun s => (-X s) + (lo + R) by funext x; ring]
    rw [OpenHier.endIn_add_const hE, OpenHier.endIn_neg hE]
    ring
  rw [hEnd, hsum] at hmain
  dsimp [F] at hmain
  linarith

/-- **Common tables for the count `V_h` of one person.**

The exact hand-over recursion of `V_h` gives zero drift at hand-overs. At an arranged move
we assume that the count does not decrease. The conclusion is the person-count analogue of
`Team.power_tables`, with the same budget term and with the interval length `R` multiplying
the usual different-models error.
-/
theorem person_count_tables {h : H} {lo R : ℝ}
    (hT : T.Ok) (hN : N.Ok) (hNS : N.Sound)
    (hf : ∀ i, SameFrame T.hier (M i)) (hNf : SameFrame T.hier N)
    (hW : W.Runs T.hier len) (hd0 : ∀ i, 0 ≤ d i) (hd : ∀ i, W.Near (M i) (d i))
    (hd0' : 0 ≤ d') (hd' : W.Near N d') (hR : 0 ≤ R)
    (hc : ∀ s, T.hier.Moves s → ∀ i, c s i ∈ T.menu s i)
    (hcare : T.CarefulBy M c
      (fun _ _ => fun s => lo + R - N.V (together p) h s) b w p)
    (hb : ∀ i j, 0 ≤ b i j) {j : J} (hj : ∀ i, 0 < b i j)
    (hV : ∀ s, lo ≤ N.V (together p) h s ∧ N.V (together p) h s ≤ lo + R)
    (hpow : ∀ s, T.hier.Moves s →
      N.V (together p) h s ≤ N.after (N.V (together p) h) s (c s))
    {U : Rb → ℝ} (hU0 : ∀ i, 0 ≤ U i)
    (hU : ∀ s, T.hier.Moves s → ∀ i, ∀ x ∈ T.menu s i, w s i x - w s i (c s i) ≤ U i)
    {n : Rb → ℕ} (hn : ∀ s, T.hier.Moves s → ∀ i, (T.menu s i).card ≤ n i)
    (hk : T.hier.Counts (W.events T.hier fun _ => together p) k)
    (s : Sit ι St) (past : List (Sit ι St)) :
    N.V (together p) h s ≤
      T.hier.endIn (W.events T.hier fun _ => together p) len (N.V (together p) h) s past +
        k s * ∑ i, (U i + Real.log (n i)) / b i j +
          (len s : ℝ) * (R * (2 * ∑ i, d i + d')) := by
  let X : Sit ι St → ℝ := N.V (together p) h
  have hXhand : ∀ s μ, N.base.hand s = some μ → X s ≤ Meas.expect μ X := by
    intro s μ hμ
    exact (OpenHier.V_hand hN (together p) h hμ).le
  have hmain := bounded_shortfall_tables (T := T) (M := M) (N := N) (X := X)
    (lo := lo) (R := R) (ρ := 0) hT hN hNS hf hNf hW hd0 hd hd0' hd' hR le_rfl hc
    (by simpa [X] using hcare) hb hj (by simpa [X] using hV)
    (by simpa [X] using hXhand) (by simpa [X] using hpow) hU0 hU hn hk s past
  simpa [X] using hmain

end Team

end SafeAgents
