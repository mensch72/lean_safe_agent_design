import SafeAgents.Axiomatics.ClassicalProofsLottery
import SafeAgents.Axiomatics.ClassicalProofsShift

/-!
# The certainty equivalents that a shift moves along (task 3.2, question B2)

A **certainty equivalent** gives each lottery on the real line (here: the law of the long-term
power `L` at the successors of an action) a real number, the sure value that is as good. This file
shows which of them meet four conditions:

* `hsure`: a sure value is its own equivalent;
* `hmono`: raising the value on a part of the lottery raises the equivalent;
* `hsubst`: replacing a part of a mixture by a lottery with the same equivalent changes nothing;
* `hshift`: adding `t` to every value adds `t` to the equivalent.

**Result** `certEquiv_forms`: exactly one family is left (its converse is in
`SafeAgents/Power/CertEquiv.lean`), the mean of `L`, or `−(1/λ) log₂ E 2^(−λL)` for a number `λ ≠
0`. The two classical steps are named arguments (plan rule 8a): Q1 for lotteries
(`QuasiArithRepLottery`), which gives an expectation `E f(L)`, and Q2 (`InvariantGeneratorShift`),
by which `f` is affine or exponential. `certEquiv_forms_uncond` cites their proofs.

**No continuity is assumed.** Q1 asks for continuity along mixtures; `certEquiv_mix_continuousOn`
derives it: `hshift` and `hmono` make the equivalent of a fair coin move by at most the change of
an outcome, and a jump along a mixture would be halved by the coin (`continuousOn_of_midpoint`).

The definitions with a meaning (the conditions as predicates, the family) are in
`SafeAgents/Power/CertEquiv.lean`.
-/

namespace SafeAgents

open Set

/-! ### A monotone function with a mean at the midpoints -/

/-- **Midpoints exclude jumps**: a function `g` that increases on `[0, 1]`, whose value at a
midpoint is a mean `B` of the values at the ends, is continuous, if the mean is strictly inside
and moves by at most the change of its second argument.

* `g`: the function
* `B`: the mean
* `hg`: `g` is increasing on `[0, 1]`
* `hmid`: `g ((t + s) / 2) = B (g t) (g s)`
* `hlt`, `hgt`: `B x y` is on the side of `x` seen from `y ≠ x`
* `hlip`: `B x y' ≤ B x y + (y' − y)` for `y ≤ y'`

The result is the continuity of `g` on `[0, 1]`. -/
theorem continuousOn_of_midpoint {g : ℝ → ℝ} {B : ℝ → ℝ → ℝ} (hg : MonotoneOn g (Icc 0 1))
    (hmid : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, g ((t + s) / 2) = B (g t) (g s))
    (hlt : ∀ x y, x < y → B x y < y) (hgt : ∀ x y, y < x → y < B x y)
    (hlip : ∀ x y y', y ≤ y' → B x y' ≤ B x y + (y' - y)) : ContinuousOn g (Icc 0 1) := by
  -- no jump to the right
  have right : ∀ t ∈ Icc (0 : ℝ) 1, t < 1 → ∀ ε > 0, ∃ s ∈ Ioc t 1, g s < g t + ε := by
    intro t ht ht1 ε hε
    by_contra hcon
    push Not at hcon
    have hne : (g '' Ioc t 1).Nonempty := ⟨g 1, 1, ⟨ht1, le_rfl⟩, rfl⟩
    have hbd : BddBelow (g '' Ioc t 1) := ⟨g t + ε, by
      rintro _ ⟨s, hs, rfl⟩
      exact hcon s hs⟩
    have hY : g t + ε ≤ sInf (g '' Ioc t 1) := le_csInf hne (by
      rintro _ ⟨s, hs, rfl⟩
      exact hcon s hs)
    have hB := hlt (g t) (sInf (g '' Ioc t 1)) (by linarith)
    obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := exists_lt_of_csInf_lt hne
      (show sInf (g '' Ioc t 1) < sInf (g '' Ioc t 1) +
        (sInf (g '' Ioc t 1) - B (g t) (sInf (g '' Ioc t 1))) by linarith)
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨le_trans ht.1 hs.1.le, hs.2⟩
    have h1 : sInf (g '' Ioc t 1) ≤ g ((t + s) / 2) :=
      csInf_le hbd ⟨_, ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩, rfl⟩
    have h2 := hlip (g t) _ _ (csInf_le hbd ⟨s, hs, rfl⟩)
    rw [hmid t ht s hsI] at h1
    linarith
  -- no jump to the left
  have left : ∀ t ∈ Icc (0 : ℝ) 1, 0 < t → ∀ ε > 0, ∃ s ∈ Ico 0 t, g t - ε < g s := by
    intro t ht ht0 ε hε
    by_contra hcon
    push Not at hcon
    have hne : (g '' Ico 0 t).Nonempty := ⟨g 0, 0, ⟨le_rfl, ht0⟩, rfl⟩
    have hbd : BddAbove (g '' Ico 0 t) := ⟨g t - ε, by
      rintro _ ⟨s, hs, rfl⟩
      exact hcon s hs⟩
    have hY : sSup (g '' Ico 0 t) ≤ g t - ε := csSup_le hne (by
      rintro _ ⟨s, hs, rfl⟩
      exact hcon s hs)
    have hB := hgt (g t) (sSup (g '' Ico 0 t)) (by linarith)
    obtain ⟨_, ⟨s, hs, rfl⟩, hs'⟩ := exists_lt_of_lt_csSup hne
      (show sSup (g '' Ico 0 t) - (B (g t) (sSup (g '' Ico 0 t)) - sSup (g '' Ico 0 t)) <
        sSup (g '' Ico 0 t) by linarith)
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2.le ht.2⟩
    have h1 : g ((t + s) / 2) ≤ sSup (g '' Ico 0 t) :=
      le_csSup hbd ⟨_, ⟨by linarith [hs.1, ht.1], by linarith [hs.2]⟩, rfl⟩
    have h2 := hlip (g t) _ _ (le_csSup hbd ⟨s, hs, rfl⟩)
    rw [hmid t ht s hsI] at h1
    linarith
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, t ≤ s → s < t + δ → g s < g t + ε := by
    rcases eq_or_lt_of_le ht.2 with h | h
    · refine ⟨1, one_pos, fun s hs hts _ => ?_⟩
      rw [le_antisymm (h ▸ hs.2) hts]
      linarith
    · obtain ⟨s₁, hs₁, hg₁⟩ := right t ht h ε hε
      exact ⟨s₁ - t, sub_pos.2 hs₁.1, fun s hs _ hs' => lt_of_le_of_lt
        (hg hs ⟨le_trans ht.1 hs₁.1.le, hs₁.2⟩ (by linarith)) hg₁⟩
  obtain ⟨δ₂, hδ₂, h₂⟩ : ∃ δ > 0, ∀ s ∈ Icc (0 : ℝ) 1, s ≤ t → t - δ < s → g t - ε < g s := by
    rcases eq_or_lt_of_le ht.1 with h | h
    · refine ⟨1, one_pos, fun s hs hst _ => ?_⟩
      rw [le_antisymm hst (h ▸ hs.1)]
      linarith
    · obtain ⟨s₁, hs₁, hg₁⟩ := left t ht h ε hε
      exact ⟨t - s₁, sub_pos.2 hs₁.2, fun s hs _ hs' => lt_of_lt_of_le hg₁
        (hg ⟨hs₁.1, le_trans hs₁.2.le ht.2⟩ hs (by linarith))⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hst => ?_⟩
  rw [Real.dist_eq, abs_lt] at hst ⊢
  have m₁ := min_le_left δ₁ δ₂
  have m₂ := min_le_right δ₁ δ₂
  rcases le_total t s with h | h
  · exact ⟨by linarith [hg ht hs h], by linarith [h₁ s hs h (by linarith [hst.2])]⟩
  · exact ⟨by linarith [h₂ s hs h (by linarith [hst.1])], by linarith [hg hs ht h]⟩

/-! ### From the four conditions to an expectation -/

section CertEquiv

variable {m : (ℝ →₀ ℝ) → ℝ}

/-- **Independence**: under the first three conditions the order of two lotteries is that of
their mixtures with a common third one.

* `ℓ₁`: finitely many numbers with weights
* `m`: the certainty equivalent
* `hsure`: a sure value is its own equivalent
* `hmono`: raising the value on a part raises the equivalent
* `hsubst`: a part of a mixture can be replaced by a lottery with the same equivalent

The result is the independence hypothesis of `QuasiArithRepLottery` on the real line. -/
theorem certEquiv_indep (hsure : ∀ x : ℝ, m (Finsupp.single x 1) = x)
    (hmono : ∀ ρ ∈ finLotteries univ, ∀ x y : ℝ, x < y → ∀ α ∈ Ioo (0 : ℝ) 1,
      m (α • Finsupp.single x 1 + (1 - α) • ρ) < m (α • Finsupp.single y 1 + (1 - α) • ρ))
    (hsubst : ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ, ∀ ρ ∈ finLotteries univ,
      ∀ α ∈ Ioo (0 : ℝ) 1, m ℓ₁ = m ℓ₂ → m (α • ℓ₁ + (1 - α) • ρ) = m (α • ℓ₂ + (1 - α) • ρ)) :
    ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ, ∀ ρ ∈ finLotteries univ,
      ∀ α ∈ Ioo (0 : ℝ) 1,
      (m ℓ₁ ≤ m ℓ₂ ↔ m (α • ℓ₁ + (1 - α) • ρ) ≤ m (α • ℓ₂ + (1 - α) • ρ)) := by
  intro ℓ₁ h₁ ℓ₂ h₂ ρ hρ α hα
  have key : ∀ ℓ ∈ finLotteries univ, m (α • ℓ + (1 - α) • ρ) =
      m (α • Finsupp.single (m ℓ) 1 + (1 - α) • ρ) := fun ℓ h =>
    hsubst ℓ h _ (single_mem_finLotteries (mem_univ _)) ρ hρ α hα (hsure _).symm
  have hs : StrictMono fun x : ℝ => m (α • Finsupp.single x 1 + (1 - α) • ρ) :=
    fun x y hxy => hmono ρ hρ x y hxy α hα
  rw [key ℓ₁ h₁, key ℓ₂ h₂]
  exact hs.le_iff_le.symm

/-- **Continuity along mixtures is a consequence** of the four conditions.

* `ℓ₁`: finitely many numbers with weights
* `m`: the certainty equivalent
* `hsure`, `hmono`, `hsubst`, `hshift`: the four conditions

The result: for two lotteries, `α ↦ m (α ℓ₁ + (1 − α) ℓ₂)` is continuous on `[0, 1]`. -/
theorem certEquiv_mix_continuousOn (hsure : ∀ x : ℝ, m (Finsupp.single x 1) = x)
    (hmono : ∀ ρ ∈ finLotteries univ, ∀ x y : ℝ, x < y → ∀ α ∈ Ioo (0 : ℝ) 1,
      m (α • Finsupp.single x 1 + (1 - α) • ρ) < m (α • Finsupp.single y 1 + (1 - α) • ρ))
    (hsubst : ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ, ∀ ρ ∈ finLotteries univ,
      ∀ α ∈ Ioo (0 : ℝ) 1, m ℓ₁ = m ℓ₂ → m (α • ℓ₁ + (1 - α) • ρ) = m (α • ℓ₂ + (1 - α) • ρ))
    (hshift : ∀ ℓ ∈ finLotteries univ, ∀ t : ℝ,
      m (Finsupp.mapDomain (fun x => x + t) ℓ) = m ℓ + t) :
    ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ,
      ContinuousOn (fun α : ℝ => m (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1) := by
  have hδ : ∀ x : ℝ, Finsupp.single x (1 : ℝ) ∈ finLotteries univ := fun x =>
    single_mem_finLotteries (mem_univ x)
  have hh : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hhalf : ∀ ℓ : ℝ →₀ ℝ, (1 / 2 : ℝ) • ℓ + (1 - 1 / 2 : ℝ) • ℓ = ℓ := fun ℓ => by
    rw [← add_smul, add_sub_cancel, one_smul]
  -- the equivalent of a fair coin on two lotteries is that of a fair coin on the equivalents
  obtain ⟨B, hB⟩ : ∃ B : ℝ → ℝ → ℝ, ∀ x y, B x y =
      m ((1 / 2 : ℝ) • Finsupp.single x 1 + (1 - 1 / 2 : ℝ) • Finsupp.single y 1) :=
    ⟨_, fun _ _ => rfl⟩
  have hswap : ∀ ℓ₁ ℓ₂ : ℝ →₀ ℝ, (1 / 2 : ℝ) • ℓ₁ + (1 - 1 / 2 : ℝ) • ℓ₂ =
      (1 / 2 : ℝ) • ℓ₂ + (1 - 1 / 2 : ℝ) • ℓ₁ := fun ℓ₁ ℓ₂ => by
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, add_comm]
  have hcoin : ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ,
      m ((1 / 2 : ℝ) • ℓ₁ + (1 - 1 / 2 : ℝ) • ℓ₂) = B (m ℓ₁) (m ℓ₂) := by
    intro ℓ₁ h₁ ℓ₂ h₂
    rw [hB, hsubst ℓ₁ h₁ _ (hδ (m ℓ₁)) ℓ₂ h₂ _ hh (hsure _).symm, hswap,
      hsubst ℓ₂ h₂ _ (hδ (m ℓ₂)) _ (hδ (m ℓ₁)) _ hh (hsure _).symm, hswap]
  have hBstrict : ∀ x x' y, x < x' → B x y < B x' y := fun x x' y h => by
    rw [hB, hB]
    exact hmono _ (hδ y) x x' h _ hh
  have hBdiag : ∀ y, B y y = y := fun y => by rw [hB, hhalf, hsure]
  have hlip : ∀ x y y', y ≤ y' → B x y' ≤ B x y + (y' - y) := by
    intro x y y' hy
    have e : B x y + (y' - y) = B (x + (y' - y)) y' := by
      rw [hB, ← hshift _ (mix_mem_finLotteries (hδ x) (hδ y) ⟨hh.1.le, hh.2.le⟩), hB,
        Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul,
        Finsupp.mapDomain_single, Finsupp.mapDomain_single, add_sub_cancel]
    rw [e]
    rcases eq_or_lt_of_le hy with h | h
    · rw [h, sub_self, add_zero]
    · exact (hBstrict _ _ _ (by linarith)).le
  have hind := certEquiv_indep hsure hmono hsubst
  -- mixtures of a better and a worse lottery
  have main : ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ, m ℓ₂ < m ℓ₁ →
      ContinuousOn (fun α : ℝ => m (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1) := by
    intro ℓ₁ h₁ ℓ₂ h₂ h
    refine continuousOn_of_midpoint (B := B) (mix_strictMonoOn hind h₁ h₂ h).monotoneOn
      (fun t ht s hs => ?_) (fun x y hxy => ?_) (fun x y hxy => ?_) hlip
    · rw [← hcoin _ (mix_mem_finLotteries h₁ h₂ ht) _ (mix_mem_finLotteries h₁ h₂ hs)]
      congr 1
      module
    · calc B x y < B y y := hBstrict _ _ _ hxy
        _ = y := hBdiag y
    · calc y = B y y := (hBdiag y).symm
        _ < B x y := hBstrict _ _ _ hxy
  intro ℓ₁ h₁ ℓ₂ h₂
  rcases lt_trichotomy (m ℓ₂) (m ℓ₁) with h | h | h
  · exact main ℓ₁ h₁ ℓ₂ h₂ h
  · refine (continuousOn_const (c := m ℓ₂)).congr fun α hα => ?_
    rcases eq_or_lt_of_le hα.1 with h0 | h0
    · simp [← h0]
    · rcases eq_or_lt_of_le hα.2 with h1 | h1
      · simp [h1, h]
      · show m (α • ℓ₁ + (1 - α) • ℓ₂) = m ℓ₂
        rw [hsubst ℓ₁ h₁ ℓ₂ h₂ ℓ₂ h₂ α ⟨h0, h1⟩ h.symm, ← add_smul, add_sub_cancel, one_smul]
  · have hc : ContinuousOn (fun α : ℝ => 1 - α) (Icc 0 1) := by fun_prop
    refine ((main ℓ₂ h₂ ℓ₁ h₁ h).comp hc fun α hα => ⟨by linarith [hα.2], by
      linarith [hα.1]⟩).congr fun α _ => ?_
    show m (α • ℓ₁ + (1 - α) • ℓ₂) = m ((1 - α) • ℓ₂ + (1 - (1 - α)) • ℓ₁)
    rw [sub_sub_cancel, add_comm]

/-- **The generator**: under the four conditions and Q1 for lotteries the certainty equivalent is
the quasi-arithmetic mean of a continuous strictly increasing function `f`.

* `m`: the certainty equivalent
* `hQ`: Q1 for lotteries (`QuasiArithRepLottery`)
* `hsure`, `hmono`, `hsubst`, `hshift`: the four conditions

The result is `f` with `E_ℓ f = f (m ℓ)` for every lottery. -/
theorem certEquiv_generator (hQ : QuasiArithRepLottery)
    (hsure : ∀ x : ℝ, m (Finsupp.single x 1) = x)
    (hmono : ∀ ρ ∈ finLotteries univ, ∀ x y : ℝ, x < y → ∀ α ∈ Ioo (0 : ℝ) 1,
      m (α • Finsupp.single x 1 + (1 - α) • ρ) < m (α • Finsupp.single y 1 + (1 - α) • ρ))
    (hsubst : ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ, ∀ ρ ∈ finLotteries univ,
      ∀ α ∈ Ioo (0 : ℝ) 1, m ℓ₁ = m ℓ₂ → m (α • ℓ₁ + (1 - α) • ρ) = m (α • ℓ₂ + (1 - α) • ρ))
    (hshift : ∀ ℓ ∈ finLotteries univ, ∀ t : ℝ,
      m (Finsupp.mapDomain (fun x => x + t) ℓ) = m ℓ + t) :
    ∃ f : ℝ → ℝ, Continuous f ∧ StrictMono f ∧
      ∀ ℓ ∈ finLotteries univ, (ℓ.sum fun x w => w * f x) = f (m ℓ) := by
  obtain ⟨f, F, hfc, hfm, -, hFm, hrep⟩ := hQ univ ordConnected_univ m
    (fun x _ y _ hxy => by rwa [hsure, hsure]) (by simp only [hsure]; exact continuousOn_id)
    (certEquiv_mix_continuousOn hsure hmono hsubst hshift) (certEquiv_indep hsure hmono hsubst)
  refine ⟨f, continuousOn_univ.1 hfc, strictMonoOn_univ.1 hfm, fun ℓ hℓ => ?_⟩
  have hδ : Finsupp.single (m ℓ) (1 : ℝ) ∈ finLotteries univ :=
    single_mem_finLotteries (mem_univ _)
  have e : ((Finsupp.single (m ℓ) (1 : ℝ)).sum fun x w => w * f x) = f (m ℓ) := by
    rw [lotteryExp_single, one_mul]
  have h := (hrep ℓ hℓ).symm.trans ((hsure (m ℓ)).symm.trans (hrep _ hδ))
  exact (hFm.injOn ⟨ℓ, hℓ, rfl⟩ ⟨_, hδ, rfl⟩ h).trans e

/-- **The forms**: under the four conditions, with Q1 for lotteries and Q2, the certainty
equivalent is the mean, or `−(1/λ) log₂ E 2^(−λ L)` for a number `λ ≠ 0`.

* `m`: the certainty equivalent
* `hQ`: Q1 for lotteries (`QuasiArithRepLottery`)
* `hG`: Q2 (`InvariantGeneratorShift`)
* `hsure`, `hmono`, `hsubst`, `hshift`: the four conditions

The result is the alternative, for all lotteries with finite support on the real line. -/
theorem certEquiv_forms (hQ : QuasiArithRepLottery) (hG : InvariantGeneratorShift)
    (hsure : ∀ x : ℝ, m (Finsupp.single x 1) = x)
    (hmono : ∀ ρ ∈ finLotteries univ, ∀ x y : ℝ, x < y → ∀ α ∈ Ioo (0 : ℝ) 1,
      m (α • Finsupp.single x 1 + (1 - α) • ρ) < m (α • Finsupp.single y 1 + (1 - α) • ρ))
    (hsubst : ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ, ∀ ρ ∈ finLotteries univ,
      ∀ α ∈ Ioo (0 : ℝ) 1, m ℓ₁ = m ℓ₂ → m (α • ℓ₁ + (1 - α) • ρ) = m (α • ℓ₂ + (1 - α) • ρ))
    (hshift : ∀ ℓ ∈ finLotteries univ, ∀ t : ℝ,
      m (Finsupp.mapDomain (fun x => x + t) ℓ) = m ℓ + t) :
    (∀ ℓ ∈ finLotteries univ, m ℓ = ℓ.sum fun x w => w * x) ∨
      ∃ lam : ℝ, lam ≠ 0 ∧ ∀ ℓ ∈ finLotteries univ,
        m ℓ = -(1 / lam) * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(lam * x))) := by
  obtain ⟨f, hfc, hfm, hf⟩ := certEquiv_generator hQ hsure hmono hsubst hshift
  -- the uniform lotteries on `N` values carry the hypothesis of Q2
  have hgen := hG f hfc hfm fun N x y d _ hxy => by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp at hxy
    have hNpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
    obtain ⟨U, hUdef⟩ : ∃ U : (Fin N → ℝ) → ℝ →₀ ℝ, ∀ z, U z =
        ∑ i, Finsupp.single (z i) (1 / (N : ℝ)) := ⟨_, fun _ => rfl⟩
    have hE : ∀ z (g : ℝ → ℝ), (U z).sum (fun t w => w * g t) = 1 / (N : ℝ) * ∑ i, g (z i) :=
      fun z g => by
        rw [hUdef, ← Finsupp.sum_finsetSum_index (by simp) (by intros; ring), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => lotteryExp_single g (z i) _
    have hU : ∀ z, U z ∈ finLotteries univ := fun z => by
      refine ⟨fun a => ?_, ?_, fun _ _ => mem_univ _⟩
      · rw [hUdef, Finsupp.finsetSum_apply]
        refine Finset.sum_nonneg fun i _ => ?_
        rw [Finsupp.single_apply]
        split_ifs
        · exact hNpos.le
        · exact le_rfl
      · have h := hE z fun _ => 1
        simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          at h
        rw [h, one_div_mul_cancel (Nat.cast_ne_zero.2 hN.ne')]
    have hUs : ∀ z, Finsupp.mapDomain (fun t => t + d) (U z) = U fun i => z i + d := fun z => by
      rw [hUdef, hUdef, Finsupp.mapDomain_finsetSum]
      simp only [Finsupp.mapDomain_single]
    have step : ∀ z z' : Fin N → ℝ,
        (∑ i, f (z i) < ∑ i, f (z' i)) ↔ m (U z) < m (U z') := fun z z' => by
      have h : f (m (U z)) < f (m (U z')) ↔ m (U z) < m (U z') := hfm.lt_iff_lt
      rw [← h, ← hf _ (hU z), ← hf _ (hU z'), hE, hE]
      exact (mul_lt_mul_iff_right₀ hNpos).symm
    refine (step (fun i => x i + d) fun i => y i + d).2 ?_
    rw [← hUs x, ← hUs y, hshift _ (hU x), hshift _ (hU y)]
    linarith [(step x y).1 hxy]
  -- an exponential generator gives the second form
  have hexp : ∀ s a b : ℝ, s ≠ 0 → a ≠ 0 → (∀ x, f x = a * Real.exp (s * x) + b) →
      ∃ lam : ℝ, lam ≠ 0 ∧ ∀ ℓ ∈ finLotteries univ,
        m ℓ = -(1 / lam) * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(lam * x))) := by
    intro s a b hs ha h
    have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    refine ⟨-(s / Real.log 2), neg_ne_zero.2 (div_ne_zero hs hl), fun ℓ hℓ => ?_⟩
    have hpow : ∀ x : ℝ, (2 : ℝ) ^ (-(-(s / Real.log 2) * x)) = Real.exp (s * x) := fun x => by
      rw [Real.rpow_def_of_pos two_pos]
      congr 1
      field_simp
    have e := hf ℓ hℓ
    simp only [h] at e
    rw [lotteryExp_affine (fun x => Real.exp (s * x)) a b hℓ.2.1] at e
    have e' : (ℓ.sum fun x w => w * Real.exp (s * x)) = Real.exp (s * m ℓ) :=
      mul_left_cancel₀ ha (by linarith)
    simp only [hpow]
    rw [e', Real.logb, Real.log_exp]
    field_simp
  rcases hgen with ⟨a, b, ha, h⟩ | ⟨a, b, r, ha, hr, h⟩ | ⟨a, b, r, ha, hr, h⟩
  · refine Or.inl fun ℓ hℓ => ?_
    have e := hf ℓ hℓ
    simp only [h] at e
    rw [lotteryExp_affine (fun x => x) a b hℓ.2.1] at e
    exact mul_left_cancel₀ ha.ne' (by linarith)
  · exact Or.inr (hexp r a b hr.ne' ha.ne' h)
  · exact Or.inr (hexp (-r) (-a) b (neg_ne_zero.2 hr.ne') (neg_ne_zero.2 ha.ne') fun x => by
      rw [h x, neg_mul r x])

/-- `certEquiv_forms` without the named hypotheses: both classical theorems are proved
(`quasiArithRepLottery_holds`, `invariantGeneratorShift_holds`).

* `m`: the certainty equivalent
* `hsure`, `hmono`, `hsubst`, `hshift`: the four conditions

The result is the alternative of `certEquiv_forms`. -/
theorem certEquiv_forms_uncond (hsure : ∀ x : ℝ, m (Finsupp.single x 1) = x)
    (hmono : ∀ ρ ∈ finLotteries univ, ∀ x y : ℝ, x < y → ∀ α ∈ Ioo (0 : ℝ) 1,
      m (α • Finsupp.single x 1 + (1 - α) • ρ) < m (α • Finsupp.single y 1 + (1 - α) • ρ))
    (hsubst : ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ, ∀ ρ ∈ finLotteries univ,
      ∀ α ∈ Ioo (0 : ℝ) 1, m ℓ₁ = m ℓ₂ → m (α • ℓ₁ + (1 - α) • ρ) = m (α • ℓ₂ + (1 - α) • ρ))
    (hshift : ∀ ℓ ∈ finLotteries univ, ∀ t : ℝ,
      m (Finsupp.mapDomain (fun x => x + t) ℓ) = m ℓ + t) :
    (∀ ℓ ∈ finLotteries univ, m ℓ = ℓ.sum fun x w => w * x) ∨
      ∃ lam : ℝ, lam ≠ 0 ∧ ∀ ℓ ∈ finLotteries univ,
        m ℓ = -(1 / lam) * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(lam * x))) :=
  certEquiv_forms quasiArithRepLottery_holds invariantGeneratorShift_holds hsure hmono hsubst
    hshift

end CertEquiv

end SafeAgents
