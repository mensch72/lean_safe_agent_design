import SafeAgents.Power.Axioms.FirstLNec
import Trial.Power.Axioms.PaperP

/-!
# Trial: The EMPO paper's metrics meet the axioms that leave the form of long-term power open

`firstL_forms_not_selected` (`SafeAgents/Power/Axioms/FirstLNec.lean`, step X10 of
`notes/phase-a-ptl-findings.md`) takes the objects `C`, `I`, `P`, `T` of the levels C to T as
given, with (C2a) to (C5a), `IPLogForm`, (I7-S), `PPLogSumForm` and `TPThirdForm`. This file
shows that such objects exist, so that the theorem is not empty: the EMPO paper's capability,
individual power, present aggregate power and trajectory-specific power (`paperC`, `paperIP`,
`paperPP`, `paperTP` of `Trial/Power/Axioms/Paper.lean`) meet every one of these hypotheses for
`γ_h ∈ (0, 1)`, `ζ, ξ, η > 0` and `γ_r ∈ (0, 1)` (`firstLNecPaper_hyps`), and the conclusion of
`firstL_forms_not_selected` holds for the paper's `T` (`firstLNecPaper_not_selected`;
`firstLNecPaper_nonempty` for the bare existence). The forms are those of `ldSumIP`, `ldSumPP`
and `paperT` with the factor 1: `I = ld ∑_g C^ζ`, `P = −ld ∑_h 2^(−ξ I_h)`,
`T = −ld ∑_u γ_r^u 2^(−η P(s_u))`.

It names the paper's formulas, so it stays in the trial (plan rule 37); it has no `sorry`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

/-- the power `x ↦ x^ζ` with `ζ > 0` is continuous and strictly increasing on `[0, 1]`, and
takes `0` to `0` and `1` to `1`.

* `ζ`: the exponent (implicit)
* `hζ`: `0 < ζ`

The result is the conjunction of the four properties. -/
private theorem firstLNecPaper_rpow {ζ : ℝ} (hζ : 0 < ζ) :
    ContinuousOn (fun x : ℝ => x ^ ζ) (Icc 0 1) ∧ StrictMonoOn (fun x : ℝ => x ^ ζ) (Icc 0 1) ∧
      (0 : ℝ) ^ ζ = 0 ∧ (1 : ℝ) ^ ζ = 1 :=
  ⟨fun x _ => (Real.continuousAt_rpow_const x ζ (Or.inr hζ.le)).continuousWithinAt,
    (Real.strictMonoOn_rpow_Ici_of_exponent_pos hζ).mono Icc_subset_Ici_self,
    Real.zero_rpow hζ.ne', Real.one_rpow ζ⟩

/-- **The EMPO paper's formulas meet the hypotheses of `firstL_forms_not_selected`**: for
`γ_h ∈ (0, 1)`, `ζ > 0`, `ξ > 0`, `γ_r ∈ (0, 1)` and `η > 0`, the capability `paperC γ_h`
meets (C2a), (C3), (C4a) and (C5a) (`PaperCSatisfies`); `paperIP γ_h ζ` has `IPLogForm` (with
`λ = 1` and `φ(x) = x^ζ`) and meets (I7-S) (`ldSumIP_axiomI7S`); `paperPP γ_h ζ ξ` has
`PPLogSumForm` (with `κ = 1`); `paperTP γ_h ζ ξ γ_r η` has `TPThirdForm` (with `λ = 1`), all on
the Round domain.

* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of the paper's formulas (implicit)
* `hγ0`, `hγ1`: `0 < γ_h` and `γ_h < 1`
* `hζ`: `0 < ζ`
* `hξ`: `0 < ξ`
* `hr0`, `hr1`: `0 < γ_r` and `γ_r < 1`
* `hη`: `0 < η`

The result is the conjunction of the eight hypotheses of `firstL_forms_not_selected` for
`C = paperC γh`, `I = paperIP γh ζ`, `P = paperPP γh ζ ξ` and `T = paperTP γh ζ ξ γr η`. -/
theorem firstLNecPaper_hyps {γh ζ ξ γr η : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1) (hζ : 0 < ζ)
    (hξ : 0 < ξ) (hr0 : 0 < γr) (hr1 : γr < 1) (hη : 0 < η) :
    AxiomC2a (paperC γh) (roundDomain ℝ) ∧ AxiomC3 (paperC γh) (roundDomain ℝ) ∧
      AxiomC4a (paperC γh) (roundDomain ℝ) ∧ AxiomC5a (paperC γh) (roundDomain ℝ) ∧
      IPLogForm (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomI7S (paperIP γh ζ) (roundDomain ℝ) ∧
      PPLogSumForm (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      TPThirdForm (paperPP γh ζ ξ) (paperTP γh ζ ξ γr η) (roundDomain ℝ) := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies γh hγ0 hγ1
  obtain ⟨hc, hm, h0, h1⟩ := firstLNecPaper_rpow hζ
  refine ⟨h2, h3, h4, h5, ⟨1, fun x => x ^ ζ, one_pos, hc, hm, h0, h1,
    fun M πr h s _ => (one_mul _).symm⟩, ldSumIP_axiomI7S h2 h3 h4 h5 hm h0 h1,
    ⟨1, ξ, one_pos, hξ, fun m v hv => ?_⟩, ⟨1, γr, η, one_pos, hr0, hr1, hη, fun xs v hv => ?_⟩⟩
  · rw [(ldSumPP_ppAt (f := fun x => (2 : ℝ) ^ (-(ξ * x))) hv).2]
    ring
  · obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, -, -, -, -, rfl, rfl⟩ := hv
    exact congrArg Neg.neg (one_mul _).symm

/-- **The hypotheses of `firstL_forms_not_selected` are met** (it is not empty): there are
objects `C`, `I`, `P`, `T` of the levels C to T on the Round domain with (C2a) to (C5a),
`IPLogForm`, (I7-S), `PPLogSumForm` and `TPThirdForm`; the EMPO paper's formulas with
`γ_h = γ_r = 1/2` and `ζ = ξ = η = 1` are such objects (`firstLNecPaper_hyps`).

The result is that existence statement. -/
theorem firstLNecPaper_nonempty :
    ∃ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ)
      (T : RoundTPObject ℝ),
      AxiomC2a C (roundDomain ℝ) ∧ AxiomC3 C (roundDomain ℝ) ∧ AxiomC4a C (roundDomain ℝ) ∧
      AxiomC5a C (roundDomain ℝ) ∧ IPLogForm C I (roundDomain ℝ) ∧
      AxiomI7S I (roundDomain ℝ) ∧ PPLogSumForm I P (roundDomain ℝ) ∧
      TPThirdForm P T (roundDomain ℝ) :=
  ⟨_, _, _, _, firstLNecPaper_hyps (γh := 1 / 2) (ζ := 1) (ξ := 1) (γr := 1 / 2) (η := 1)
    (by norm_num) (by norm_num) one_pos one_pos (by norm_num) (by norm_num) one_pos⟩

/-- **Where the axioms do not select, for the EMPO paper's `T`**: the conclusion of
`firstL_forms_not_selected` for `T = paperTP γ_h ζ ξ γ_r η` with the parameters of
`firstLNecPaper_hyps`: each of the three forms of Proposition 6, for every `λ > 0` and every `ρ`
of its sign, is the form of an `L` that meets (L1a), (L2a), (L3c), (L4a), (L4-SC) and (L5-S)
and has neither of the other two forms.

* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of the paper's formulas (implicit)
* `hγ0`, `hγ1`: `0 < γ_h` and `γ_h < 1`
* `hζ`: `0 < ζ`
* `hξ`: `0 < ξ`
* `hr0`, `hr1`: `0 < γ_r` and `γ_r < 1`
* `hη`: `0 < η`

The result is the conclusion of `firstL_forms_not_selected` for `T = paperTP γh ζ ξ γr η`. -/
theorem firstLNecPaper_not_selected {γh ζ ξ γr η : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1)
    (hζ : 0 < ζ) (hξ : 0 < ξ) (hr0 : 0 < γr) (hr1 : γr < 1) (hη : 0 < η) :
    (∀ lam : ℝ, 0 < lam → ∃ L : RoundLPObject ℝ,
      (AxiomL1a (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL2a (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL3c (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL4a (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL4SC L (roundDomain ℝ) ∧ AxiomL5S L (roundDomain ℝ)) ∧
      (LPOfLaw (paperTP γh ζ ξ γr η) L (roundDomain ℝ) fun ℓ => lam * ℓ.sum fun x w => w * x) ∧
      ¬ LPSecondForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
      ¬ LPThirdForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ)) ∧
    (∀ lam ρ : ℝ, 0 < lam → ρ < 0 → ∃ L : RoundLPObject ℝ,
      (AxiomL1a (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL2a (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL3c (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL4a (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL4SC L (roundDomain ℝ) ∧ AxiomL5S L (roundDomain ℝ)) ∧
      (LPOfLaw (paperTP γh ζ ξ γr η) L (roundDomain ℝ) fun ℓ =>
        lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) ∧
      ¬ LPFirstForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
      ¬ LPThirdForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ)) ∧
    (∀ lam ρ : ℝ, 0 < lam → 0 < ρ → ∃ L : RoundLPObject ℝ,
      (AxiomL1a (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL2a (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL3c (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL4a (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
        AxiomL4SC L (roundDomain ℝ) ∧ AxiomL5S L (roundDomain ℝ)) ∧
      (LPOfLaw (paperTP γh ζ ξ γr η) L (roundDomain ℝ) fun ℓ =>
        -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))) ∧
      ¬ LPFirstForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∧
      ¬ LPSecondForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ)) := by
  obtain ⟨h2, h3, h4, h5, hIP, h7, hPP, hTP⟩ := firstLNecPaper_hyps hγ0 hγ1 hζ hξ hr0 hr1 hη
  exact firstL_forms_not_selected h2 h3 h4 h5 hIP h7 hPP hTP

end SafeAgents
