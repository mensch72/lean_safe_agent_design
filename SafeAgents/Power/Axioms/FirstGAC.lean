import SafeAgents.Axiomatics.Lotteries
import SafeAgents.Power.Axioms.FirstTheorems
import SafeAgents.Power.Axioms.Realise

/-!
# The first theorem at the level C on the Round domain (Proposition 1 of the EMPO paper)

Step T1 of `notes/phase-a-gac-ip.md`, Section 9: `FirstTheoremGAC`, moved here from
`Trial/Power/Axioms/FirstTheorems.lean` once proved, unchanged (rule 37), and its proof
`firstTheoremGAC`, following Section 3 of the note, items (A) to (I).

* **The capability of a law** (`gacOfLaw`): the value `Φ ℓ` of a realised law `ℓ` of the next
  capability, one for all models by (C4a) (`gacOfLaw_eq`); every lottery on `V₀ = [0, γ_C] ∪ {1}`
  is realised (`gacOfLaw_gacStep`, from `LemmaV2`).
* **Lotteries** as probability laws (`mem_finLotteries_iff`), **distribution functions**
  (`cdf_add` to `cdf_mem_Icc`) and **the Lévy distance** of sure outcomes and of mixtures
  (`nearLaw_single`, `nearLaw_mix`, through `nearLaw_of_cdf`): the continuous part of (C5a) gives
  the continuity of `Φ` on the sure outcomes in `[0, γ_C]` and along mixtures
  (`gacOfLaw_continuousOn`).
* **Item (G)**: the hypotheses of the lottery theorem for `Φ` on the lotteries on `V₀`: the
  monotone part of (C5a) between sure outcomes, the continuity above, and the independence from
  (C6a) through the replacement of a common part (`lotteryIndep_of_replace`, step F6).
* **Items (H) and (I)**: the representation over the gap (`lotteryRep_gap`, step F5) gives `f`
  and `F` (`gacOfLaw_rep`); with `F (f 0) = Φ δ₀ = 0`, `F (f 1) = Φ δ₁ = γ_C < 1`, (C3), (C2a)
  and the identity of the expectation under `valueLaw` with that under the step law
  (`valueLaw_sum_mul`), this is `GACForm` (`firstTheoremGAC`).

**Status**: proved in Lean, with the standard axioms only; the named hypothesis
`QuasiArithRepLottery` is the argument of the claim (rule 8a). (C1a) is not used.
-/

namespace SafeAgents
open Set

/-! ### Lotteries, distribution functions and the Lévy distance -/

/-- the lotteries on `S` are the probability laws supported by `S`.

* `S`: the set of outcomes (implicit)
* `ℓ`: the finite measure on ℝ (implicit)

The result is `ℓ ∈ finLotteries S ↔ Meas.IsProb ℓ ∧ ∀ v ∈ supp ℓ, v ∈ S`. -/
theorem mem_finLotteries_iff {S : Set ℝ} {ℓ : Meas ℝ ℝ} :
    ℓ ∈ finLotteries S ↔ Meas.IsProb ℓ ∧ ∀ v ∈ ℓ.support, v ∈ S :=
  ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

/-- the distribution function is additive in the measure.
`F_{ℓ₁ + ℓ₂}(t) = F_{ℓ₁}(t) + F_{ℓ₂}(t)`, `F_ℓ(t) = ℓ((−∞, t])`.

* `ℓ₁`, `ℓ₂`: the two finite measures on ℝ
* `t`: the point

The result is the equation of the two values. -/
theorem cdf_add (ℓ₁ ℓ₂ : Meas ℝ ℝ) (t : ℝ) : cdf (ℓ₁ + ℓ₂) t = cdf ℓ₁ t + cdf ℓ₂ t :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by split_ifs <;> simp

/-- the distribution function is homogeneous in the measure.

* `r`: the real factor
* `ℓ`: the finite measure on ℝ
* `t`: the point

The result is `cdf (r • ℓ) t = r * cdf ℓ t`. -/
theorem cdf_smul (r : ℝ) (ℓ : Meas ℝ ℝ) (t : ℝ) : cdf (r • ℓ) t = r * cdf ℓ t := by
  rw [cdf, cdf, Finsupp.sum_smul_index' fun _ => by simp, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun x _ => ?_
  split_ifs <;> simp

/-- the distribution function of one atom.

* `x`: the point of the atom
* `w`: its weight
* `t`: the point at which the distribution function is read

The result is `cdf (w δ_x) t = if x ≤ t then w else 0`. -/
theorem cdf_single (x w t : ℝ) : cdf (Finsupp.single x w) t = if x ≤ t then w else 0 :=
  Finsupp.sum_single_index (by simp)

/-- the distribution function of a non-negative measure is monotone.

* `ℓ`: the finite measure on ℝ (implicit)
* `hℓ`: its weights are non-negative
* `t`, `t'`: the two points (implicit)
* `h`: `t ≤ t'`

The result is `cdf ℓ t ≤ cdf ℓ t'`. -/
theorem cdf_mono {ℓ : Meas ℝ ℝ} (hℓ : ∀ z, 0 ≤ ℓ z) {t t' : ℝ} (h : t ≤ t') :
    cdf ℓ t ≤ cdf ℓ t' :=
  Finset.sum_le_sum fun x _ => by
    dsimp only
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact absurd (h₁.trans h) h₂
    · exact hℓ x
    · exact le_rfl

/-- the distribution function of a lottery takes values in `[0, 1]`.

* `S`: the set of outcomes (implicit)
* `ℓ`: the lottery (implicit)
* `hℓ`: `ℓ` is a lottery on `S`
* `t`: the point

The result is `cdf ℓ t ∈ [0, 1]`. -/
theorem cdf_mem_Icc {S : Set ℝ} {ℓ : Meas ℝ ℝ} (hℓ : ℓ ∈ finLotteries S) (t : ℝ) :
    cdf ℓ t ∈ Icc 0 1 := by
  refine ⟨Finset.sum_nonneg fun x _ => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact hℓ.1 x
    · exact le_rfl
  · calc cdf ℓ t ≤ ℓ.sum fun _ w => w := Finset.sum_le_sum fun x _ => by
          dsimp only
          split_ifs
          · exact le_rfl
          · exact hℓ.1 x
      _ = 1 := hℓ.2.1

/-- two sure outcomes `δ_x`, `δ_y` with `|y − x| < δ` are within `δ` in the Lévy distance.

* `x`, `y`, `δ`: the two outcomes and the distance (implicit)
* `h`: `|y − x| < δ`

The result is `NearLaw δ δ_x δ_y`. -/
theorem nearLaw_single {x y δ : ℝ} (h : |y - x| < δ) :
    NearLaw δ (Finsupp.single x 1) (Finsupp.single y 1) := by
  intro t
  rw [cdf_single, cdf_single, cdf_single]
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  constructor <;> split_ifs <;> linarith

/-- a measure whose distribution function is within `δ` of that of a non-negative `ℓ`, at
every point, is within `δ` of `ℓ` in the Lévy distance.

* `ℓ`, `ℓ'`: the two finite measures on ℝ (implicit)
* `hℓ`: the weights of `ℓ` are non-negative
* `δ`: the distance (implicit)
* `h`: `|F_{ℓ'}(t) − F_ℓ(t)| ≤ δ` at every `t`

The result is `NearLaw δ ℓ ℓ'`. -/
theorem nearLaw_of_cdf {ℓ ℓ' : Meas ℝ ℝ} (hℓ : ∀ z, 0 ≤ ℓ z) {δ : ℝ}
    (h : ∀ t, |cdf ℓ' t - cdf ℓ t| ≤ δ) : NearLaw δ ℓ ℓ' := by
  intro t
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h t)
  obtain ⟨h₁, h₂⟩ := abs_le.1 (h t)
  constructor
  · linarith [cdf_mono hℓ (show t - δ ≤ t by linarith)]
  · linarith [cdf_mono hℓ (show t ≤ t + δ by linarith)]

/-- the mixtures `α ℓ₁ + (1 − α) ℓ₂` and `β ℓ₁ + (1 − β) ℓ₂` of two lotteries, `α ∈ [0, 1]`,
are within `δ` in the Lévy distance if `|β − α| < δ`.

* `S`: the set of outcomes (implicit)
* `ℓ₁`, `ℓ₂`: the two lotteries (implicit)
* `h₁`, `h₂`: they are lotteries on `S`
* `α`, `β`, `δ`: the two weights and the distance (implicit)
* `hα`: `α ∈ [0, 1]`
* `h`: `|β − α| < δ`

The result is `NearLaw δ (α ℓ₁ + (1 − α) ℓ₂) (β ℓ₁ + (1 − β) ℓ₂)`. -/
theorem nearLaw_mix {S : Set ℝ} {ℓ₁ ℓ₂ : Meas ℝ ℝ} (h₁ : ℓ₁ ∈ finLotteries S)
    (h₂ : ℓ₂ ∈ finLotteries S) {α β δ : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (h : |β - α| < δ) :
    NearLaw δ (α • ℓ₁ + (1 - α) • ℓ₂) (β • ℓ₁ + (1 - β) • ℓ₂) := by
  refine nearLaw_of_cdf (mix_mem_finLotteries h₁ h₂ hα).1 fun t => ?_
  rw [cdf_add, cdf_add, cdf_smul, cdf_smul, cdf_smul, cdf_smul,
    show β * cdf ℓ₁ t + (1 - β) * cdf ℓ₂ t - (α * cdf ℓ₁ t + (1 - α) * cdf ℓ₂ t) =
      (β - α) * (cdf ℓ₁ t - cdf ℓ₂ t) by ring, abs_mul]
  have e₁ := cdf_mem_Icc h₁ t
  have e₂ := cdf_mem_Icc h₂ t
  have hd : |cdf ℓ₁ t - cdf ℓ₂ t| ≤ 1 :=
    abs_sub_le_iff.2 ⟨by linarith [e₁.2, e₂.1], by linarith [e₁.1, e₂.2]⟩
  calc |β - α| * |cdf ℓ₁ t - cdf ℓ₂ t| ≤ |β - α| * 1 :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg _)
    _ ≤ δ := by linarith

/-! ### The capability of a realised law -/

section Phi

variable {C : RoundGACObject ℝ}

open Classical in
/-- **the capability of a law `ℓ` of the next capability** (`Φ ℓ` of `notes/phase-a-gac-ip.md`,
Section 2): the capability of some realised step with this law, and 0 if there is none. By (C4a)
it does not depend on the step (`gacOfLaw_eq`).

* `C`: the capability object (level C) on the Round domain over ℝ
* `ℓ`: the law of the next capability, a finite measure on ℝ

The result is the real number `Φ ℓ` (chosen classically). -/
noncomputable def gacOfLaw (C : RoundGACObject ℝ) (ℓ : Meas ℝ ℝ) : ℝ :=
  if h : ∃ c, GACStep C (roundDomain ℝ) ℓ c then h.choose else 0

/-- by (C4a), a realised step with the law `ℓ` has the capability `gacOfLaw C ℓ`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h4`: (C4a) for `C` on the Round domain
* `ℓ`: the law (implicit)
* `c`: the capability (implicit)
* `h`: `GACStep C (roundDomain ℝ) ℓ c`

The result is `gacOfLaw C ℓ = c`. -/
theorem gacOfLaw_eq (h4 : AxiomC4a C (roundDomain ℝ)) {ℓ : Meas ℝ ℝ} {c : ℝ}
    (h : GACStep C (roundDomain ℝ) ℓ c) : gacOfLaw C ℓ = c := by
  have hex : ∃ c, GACStep C (roundDomain ℝ) ℓ c := ⟨c, h⟩
  rw [gacOfLaw, dite_eq_left hex]
  exact h4 _ _ _ hex.choose_spec h

/-- **every lottery on `V₀` is realised** (`LemmaV2`), with the capability `gacOfLaw C ℓ`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `ℓ`: the law (implicit)
* `hℓ`: `ℓ` is a lottery on `V₀` (`gacValues C`)

The result is `GACStep C (roundDomain ℝ) ℓ (gacOfLaw C ℓ)`. -/
theorem gacOfLaw_gacStep (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {ℓ : Meas ℝ ℝ}
    (hℓ : ℓ ∈ finLotteries (gacValues C)) :
    GACStep C (roundDomain ℝ) ℓ (gacOfLaw C ℓ) := by
  obtain ⟨c, hc⟩ := LemmaV2 h2 h3 h4 h5 (mem_finLotteries_iff.1 hℓ).1 (mem_finLotteries_iff.1 hℓ).2
  rwa [gacOfLaw_eq h4 hc]

/-- **continuity of `Φ` along a family of realised laws** (the continuous part of (C5a)): if the
laws `L x`, `x ∈ S`, are realised and `L x`, `L y` are within `δ` in the Lévy distance whenever
`|y − x| < δ`, then `x ↦ Φ (L x)` is continuous on `S`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h4`: (C4a) for `C` on the Round domain
* `h5`: the continuous part of (C5a) (`GACContLaw`) on the Round domain
* `S`: the set of parameters (implicit)
* `L`: the family of laws, one for each parameter (implicit)
* `hreal`: every `L x`, `x ∈ S`, is realised (`GACStep` for some `c`)
* `hnear`: `NearLaw δ (L x) (L y)` whenever `|y − x| < δ`, for `x, y ∈ S`

The result is that `x ↦ gacOfLaw C (L x)` is continuous on `S`. -/
theorem gacOfLaw_continuousOn (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : GACContLaw C (roundDomain ℝ)) {S : Set ℝ} {L : ℝ → Meas ℝ ℝ}
    (hreal : ∀ x ∈ S, ∃ c, GACStep C (roundDomain ℝ) (L x) c)
    (hnear : ∀ x ∈ S, ∀ y ∈ S, ∀ δ : ℝ, |y - x| < δ → NearLaw δ (L x) (L y)) :
    ContinuousOn (fun x => gacOfLaw C (L x)) S := by
  refine Metric.continuousOn_iff.2 fun b hb ε hε => ?_
  obtain ⟨c, hc⟩ := hreal b hb
  obtain ⟨δ, hδ, H⟩ := h5 _ _ hc ε hε
  refine ⟨δ, hδ, fun a ha hab => ?_⟩
  obtain ⟨c', hc'⟩ := hreal a ha
  rw [Real.dist_eq] at hab ⊢
  rw [gacOfLaw_eq h4 hc, gacOfLaw_eq h4 hc']
  exact H _ _ hc' (hnear b hb a ha δ hab)

/-- **Items (G) and (H) of `notes/phase-a-gac-ip.md`, Section 3**: under `QuasiArithRepLottery`
and (C2a) to (C6a) on the Round domain, the capability of a law on `V₀ = [0, γ_C] ∪ {1}` is
`Φ ℓ = F (E_ℓ f)`, with `f` continuous and strictly increasing on `[0, 1]` and `F` on
`[f 0, f 1]`. The hypotheses of `lotteryRep_gap` (F5) for `Φ` on `V₀`: the monotone part of
(C5a) between sure outcomes, its continuous part on the sure outcomes in `[0, γ_C]`
(`nearLaw_single`) and along mixtures (`nearLaw_mix`), and the independence from (C6a) by
`lotteryIndep_of_replace` (F6); every lottery on `V₀` is realised (`LemmaV2`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `hQ`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `h6`: (C6a) for `C` on the Round domain

The result is the existence of `f` and `F` as above with `gacOfLaw C ℓ = F (E_ℓ f)` for every
lottery `ℓ` on `V₀`. -/
theorem gacOfLaw_rep (hQ : QuasiArithRepLottery) (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (h6 : AxiomC6a C (roundDomain ℝ)) :
    ∃ f F : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧
      ContinuousOn F (Icc (f 0) (f 1)) ∧ StrictMonoOn F (Icc (f 0) (f 1)) ∧
      ∀ ℓ ∈ finLotteries (gacValues C), gacOfLaw C ℓ = F (ℓ.sum fun x w => w * f x) := by
  have real := fun {ℓ : Meas ℝ ℝ} (hℓ : ℓ ∈ finLotteries (gacValues C)) =>
    gacOfLaw_gacStep h2 h3 h4 h5 hℓ
  have hmono : ∀ x ∈ gacValues C, ∀ y ∈ gacValues C, x < y →
      gacOfLaw C (Finsupp.single x 1) < gacOfLaw C (Finsupp.single y 1) :=
    fun x hx y hy hxy => h5.1 _ _ _ _ (real (single_mem_finLotteries hx))
      (real (single_mem_finLotteries hy)) ⟨0, 1, x, y, one_pos, hxy, (zero_add _).symm,
        (zero_add _).symm⟩
  have hcont : ContinuousOn (fun x : ℝ => gacOfLaw C (Finsupp.single x 1)) (Icc 0 (gacGap C)) :=
    gacOfLaw_continuousOn h4 h5.2
      (fun x hx => ⟨_, real (single_mem_finLotteries (Or.inl hx))⟩)
      fun _ _ _ _ _ h => nearLaw_single h
  have hmix : ∀ ℓ₁ ∈ finLotteries (gacValues C), ∀ ℓ₂ ∈ finLotteries (gacValues C),
      ContinuousOn (fun α : ℝ => gacOfLaw C (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1) :=
    fun ℓ₁ h₁ ℓ₂ h₂ => gacOfLaw_continuousOn h4 h5.2
      (fun α hα => ⟨_, real (mix_mem_finLotteries h₁ h₂ hα)⟩)
      fun _ hα _ _ _ h => nearLaw_mix h₁ h₂ hα h
  have hrep : ∀ (μ₁ μ₂ : ℝ →₀ ℝ) (p x x' : ℝ), 0 < p → (∀ z, 0 ≤ μ₁ z) → (∀ z, 0 ≤ μ₂ z) →
      μ₁ + Finsupp.single x p ∈ finLotteries (gacValues C) →
      μ₂ + Finsupp.single x p ∈ finLotteries (gacValues C) →
      μ₁ + Finsupp.single x' p ∈ finLotteries (gacValues C) →
      μ₂ + Finsupp.single x' p ∈ finLotteries (gacValues C) →
      (gacOfLaw C (μ₁ + Finsupp.single x p) < gacOfLaw C (μ₂ + Finsupp.single x p) ↔
        gacOfLaw C (μ₁ + Finsupp.single x' p) < gacOfLaw C (μ₂ + Finsupp.single x' p)) :=
    fun μ₁ μ₂ p x x' hp _ _ m₁ m₂ m₃ m₄ =>
      h6 μ₁ μ₂ p x x' _ _ _ _ hp (real m₁) (real m₂) (real m₃) (real m₄)
  exact lotteryRep_gap hQ (gacGap_pos h2 h3 h5).le (gacGap_lt_one h3) hmono hcont hmix
    (lotteryIndep_of_replace hrep hmix)

end Phi

/-! ### The form of the capability (Proposition 1) -/

/-- **Statement of the first theorem at the level C** (Proposition 1 of the EMPO paper), with the
readings (C1a), (C2a), (C3), (C4a), (C5a), (C6a): on the Round domain over the real numbers they
imply the form `GACForm`; the expected-utility representation enters as a named hypothesis.  The
same claim with other readings is another statement.

The claim has no parameters; inside it, the named hypothesis Q1 for lotteries
(`QuasiArithRepLottery`, rule 8a) comes first, then the capability `C` (the level C) and the
readings (C1a), (C2a), (C3), (C4a), (C5a) and (C6a) of the level C on the Round domain over ℝ.
Its conclusion is `GACForm C (roundDomain ℝ)`. -/
def FirstTheoremGAC : Prop :=
  QuasiArithRepLottery → ∀ C : RoundGACObject ℝ,
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    GACForm C (roundDomain ℝ)

/-- the expectation under the law of a value is the expectation of that value.

* `α`: the outcomes (implicit)
* `d`: the finite law on the outcomes
* `v`: the value of each outcome
* `f`: the function whose expectation is taken

The result is `E_{valueLaw d v} f = E_d (f ∘ v)`. -/
theorem valueLaw_sum_mul {α : Type} (d : FinDist ℝ α) (v : α → ℝ) (f : ℝ → ℝ) :
    ((valueLaw d v).sum fun x w => w * f x) = d.expect fun a => f (v a) := by
  have := FinDist.expect_toFinsupp (d.map v) f
  rw [FinDist.expect_map] at this
  exact this

/-- **The first theorem at the level C on the Round domain** (Proposition 1 of the EMPO paper;
step T1 of `notes/phase-a-gac-ip.md`, Section 9; Section 3, items (A) to (I)): given
`QuasiArithRepLottery`, (C2a), (C3), (C4a), (C5a) and (C6a) give `GACForm`; (C1a) is not used.
`gacOfLaw_rep` gives `f` and `F` on the lotteries on `V₀`; `F (f 0) = Φ δ₀ = c 0 = 0` and
`F (f 1) = Φ δ₁ = γ_C < 1` (`LemmaV1`); at a state outside the goal that is not terminal the law of
the next capability is a lottery on `V₀` (`LemmaV3`), realised there, and its expectation of `f`
is that under the step law (`valueLaw_sum_mul`).

The theorem has no parameters; it proves the claim `FirstTheoremGAC`, whose hypotheses are
named there. -/
theorem firstTheoremGAC : FirstTheoremGAC := by
  intro hQ C _ h2 h3 h4 h5 h6
  obtain ⟨f, F, hfc, hfm, hFc, hFm, hrep⟩ := gacOfLaw_rep hQ h2 h3 h4 h5 h6
  have hsucc : ∀ q ∈ Icc (0 : ℝ) 1, gacOfLaw C (successLaw q) = gacCurve C q :=
    fun q hq => gacOfLaw_eq h4 ((LemmaV1 h2 h3 h5).2.2.2.2.2.2 q hq)
  have hF : ∀ x ∈ gacValues C, F (f x) = gacOfLaw C (Finsupp.single x 1) := fun x hx => by
    rw [hrep _ (single_mem_finLotteries hx), lotteryExp_single, one_mul]
  refine ⟨f, F, hfc, hfm, hFc, hFm, ?_, ?_, ?_⟩
  · rw [hF 0 (zero_mem_gacValues h2 h3 h5),
      show (Finsupp.single (0 : ℝ) (1 : ℝ) : Meas ℝ ℝ) = successLaw 0 by simp [successLaw],
      hsucc 0 ⟨le_rfl, zero_le_one⟩, gacCurve_zero h2]
  · rw [hF 1 one_mem_gacValues,
      show (Finsupp.single (1 : ℝ) (1 : ℝ) : Meas ℝ ℝ) = successLaw 1 by simp [successLaw],
      hsucc 1 ⟨zero_le_one, le_rfl⟩]
    exact gacGap_lt_one h3
  · intro n St Ar Ah Γ M πr h g s hM hg
    cases hta : M.target g s
    · cases hte : M.terminal s
      · simp only [Bool.false_eq_true, ite_false]
        have hstep : GACStep C (roundDomain ℝ)
            (valueLaw (M.stepLaw πr (M.cond h g) s) (C.val M πr h g)) (C.val M πr h g s) :=
          ⟨n, St, Ar, Ah, Γ, M, πr, h, g, s, hM, hg, hta, hte, rfl, rfl⟩
        have hmem : valueLaw (M.stepLaw πr (M.cond h g) s) (C.val M πr h g) ∈
            finLotteries (gacValues C) := by
          refine mem_finLotteries_iff.2 ⟨valueLaw_isProb hM hg hte _, fun v hv => ?_⟩
          obtain ⟨y, -, rfl⟩ :=
            FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
          exact LemmaV3 h2 h3 h4 h5 hM hg y
        rw [← gacOfLaw_eq h4 hstep, hrep _ hmem, valueLaw_sum_mul]
      · simp only [Bool.false_eq_true, ite_false, ite_true]
        exact gac_terminal h2 hM hg hte hta
    · simp only [ite_true]
      exact gac_target h3 hM hg hta

end SafeAgents
