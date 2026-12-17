import SafeAgents.Power.Axioms.Conflicts
import SafeAgents.Power.Axioms.Findings
import Trial.Power.Axioms.FirstTheorems
import Trial.Power.Axioms.PaperC
import Trial.Power.Axioms.SumForm

/-!
# Trial: the findings of part (e) as statements

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Basic.lean` and
`SafeAgents/Power/Axioms/Findings.lean`. What stays here: the theorems whose proofs are left as
`sorry` and the claims (`def … : Prop`), which move once proved, and the proved theorems that name
the EMPO paper's objects (`paperC`, `paperIP`, `counterI`; rule 37): `PaperISatisfies`,
`PaperIFails`, `FindingIPPowerCounter`, `PaperIFailsI6n` and `PaperICorrected` (steps U10 and
U11 of `notes/phase-a-ip-findings.md`).

The results that the derivations by hand of part (e) report, as statements on the abstract
objects.  A tag says how each is known: **[read]** (seen by reading the formula), **[by hand]**
(derived by hand), **[a sketch]** (derived by hand with a step not checked in detail).  The
results tagged [read] or [by hand] are theorems, left as `sorry` unless proved; those tagged
[a sketch] are `def … : Prop`, stated and not claimed.  The implications between readings are
proved, except `ReadingRelationsTFirst`.  The models of the Round domain that the derivations
use (products among them) lie in it: `prod_wf` is proved in the library (step U1), the trial
states `addHuman_wf` without proof.

Contents: the forms of Propositions 4, 5 and 6 of the EMPO paper on realised pairs; the
conflicts of (I7) and of (P8) with the levels below on the Round domain; the delay axioms on a
domain with coverage; (T8), (L5), (T4) and (T7) against the forms of Proposition 5; what the
EMPO paper's formulas satisfy and fail, the corrected forms included; implications between
readings.
-/

namespace SafeAgents

/-! ### The conflicts of (I7) and (P8) with the levels below -/

section Conflict

/-- **The conflict of (P8) under coverage** [by hand].  For one human, (P0a), (P1a) and (P2a)
give `P = Ψ(I_h)` with `Ψ` strictly increasing on realised values; with `Ψ ∘ Φ` in place of `Φ`,
the derivation of `ConflictI7Coverage` applies, without (I7).  Since (P8a) implies (P8o),
(P8a) conflicts with the same readings.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result: no capability `C`, individual power `I` and aggregate `P` on the Round domain over
`K` satisfy (C2a), (C3w), (C4a), (I1a), (I2a), (I4a), (P0a), (P1a), (P2a) and (P8o) together. -/
theorem ConflictP8Coverage (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K) (P : RoundPPObject K),
      AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧ AxiomC4a C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomI4a C I (roundDomain K) ∧ AxiomP0a I P (roundDomain K) ∧
      AxiomP1a I P (roundDomain K) ∧ AxiomP2a I P (roundDomain K) ∧
      AxiomP8o P (roundDomain K) := by
  sorry

/-- **The conflict of (P8) under coverage, with (C1a) in place of (C4a), over an Archimedean
field** [by hand; the conditions as in `ConflictI7CoverageArch`].

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[Archimedean K]`: the field is Archimedean

The result: no capability `C`, individual power `I` and aggregate `P` on the Round domain over
`K` satisfy (C1a), (C2a), (C3w), (I1a), (I2a), (I4a), (P0a), (P1a), (P2a) and (P8o) together. -/
theorem ConflictP8CoverageArch (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] :
    ¬ ∃ (C : RoundGACObject K) (I : RoundIPObject K) (P : RoundPPObject K),
      AxiomC1a C (roundDomain K) ∧ AxiomC2a C (roundDomain K) ∧ AxiomC3w C (roundDomain K) ∧
      AxiomI1a C I (roundDomain K) ∧ AxiomI2a C I (roundDomain K) ∧
      AxiomI4a C I (roundDomain K) ∧ AxiomP0a I P (roundDomain K) ∧
      AxiomP1a I P (roundDomain K) ∧ AxiomP2a I P (roundDomain K) ∧
      AxiomP8o P (roundDomain K) := by
  sorry

/-- **The conflict between (C3) and (I7) where goals are absorbing** [a sketch; stated, not
claimed]: the same statement on the part of the Round domain with absorbing goals, where the
conflict of `ConflictI7Coverage` does not arise and the strict part of (C3) is what (I7o)
contradicts.  The named hypothesis Q1 (`QuasiArithRepSeq`, rule 8a) was added on 15 December 2026,
since the only argument found uses it (`notes/phase-a-ip-findings.md`, Section 2.6); whether the
statement holds without it is open.

The claim has no parameters; inside it, the named hypothesis Q1 (`QuasiArithRepSeq`) comes first.
Its conclusion: no capability `C` and individual power `I` on the part of the Round domain over ℝ
with absorbing goals (`absorbingDomain`) satisfy (C1a) to (C6a), (CM), (I1a) to (I6a) and (I7o)
together. -/
def ConflictC3I7Absorbing : Prop :=
  QuasiArithRepSeq → ¬ ∃ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (absorbingDomain ℝ) ∧ AxiomC2a C (absorbingDomain ℝ) ∧
    AxiomC3 C (absorbingDomain ℝ) ∧ AxiomC4a C (absorbingDomain ℝ) ∧
    AxiomC5a C (absorbingDomain ℝ) ∧ AxiomC6a C (absorbingDomain ℝ) ∧
    AxiomCM C (absorbingDomain ℝ) ∧
    AxiomI1a C I (absorbingDomain ℝ) ∧ AxiomI2a C I (absorbingDomain ℝ) ∧
    AxiomI3a C I (absorbingDomain ℝ) ∧ AxiomI4a C I (absorbingDomain ℝ) ∧
    AxiomI5a C I (absorbingDomain ℝ) ∧ AxiomI6a C I (absorbingDomain ℝ) ∧
    AxiomI7o I (absorbingDomain ℝ)

end Conflict

/-! ### The delay axioms on a domain with coverage -/

section Delay

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(P5a) holds for every aggregate on a part of the Round domain** [by hand]: as
`FindingI6aEmpty`, for a counted human.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `𝒟`: the domain, a class of models of the Round domain
* `C`: the object of the goal-attainment capability on the Round domain
* `P`: the object of present aggregate power on the Round domain

The result: for every part `𝒟` of the Round domain over `K` (`SubDomain`), every capability `C`
with (C3w) on `𝒟` and every aggregate `P`, (P5a) (`AxiomP5a C P 𝒟`) holds. -/
theorem FindingP5aEmpty :
    ∀ (𝒟 : RoundDomain K) (C : RoundGACObject K) (P : RoundPPObject K),
      SubDomain 𝒟 (roundDomain K) → AxiomC3w C 𝒟 → AxiomP5a C P 𝒟 := by
  sorry

/-- **(T7c) holds for every trajectory-specific power on a part of the Round domain** [by hand]:
the premise at the first states of the two trajectories is that of (I6a).

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `𝒟`: the domain, a class of models of the Round domain
* `C`: the object of the goal-attainment capability on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain

The result: for every part `𝒟` of the Round domain over `K` (`SubDomain`), every capability `C`
with (C3w) on `𝒟` and every trajectory-specific power `T`, (T7c) (`AxiomT7c C T 𝒟`) holds. -/
theorem FindingT7cEmpty :
    ∀ (𝒟 : RoundDomain K) (C : RoundGACObject K) (T : RoundTPObject K),
      SubDomain 𝒟 (roundDomain K) → AxiomC3w C 𝒟 → AxiomT7c C T 𝒟 := by
  sorry

/-- **(L4b) holds for every long-term power on a part of the Round domain** [by hand]: the
premise at `s₁` and `s₂` is that of (I6a), and on the Round domain the law of the trajectories
from a state charges some trajectory.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `𝒟`: the domain, a class of models of the Round domain
* `C`: the object of the goal-attainment capability on the Round domain
* `L`: the object of long-term aggregate power on the Round domain

The result: for every part `𝒟` of the Round domain over `K` (`SubDomain`), every capability `C`
with (C3w) on `𝒟` and every long-term power `L`, (L4b) (`AxiomL4b C L 𝒟`) holds. -/
theorem FindingL4bEmpty :
    ∀ (𝒟 : RoundDomain K) (C : RoundGACObject K) (L : RoundLPObject K),
      SubDomain 𝒟 (roundDomain K) → AxiomC3w C 𝒟 → AxiomL4b C L 𝒟 := by
  sorry

end Delay

/-! ### The counter-models of Propositions 2 and 4, and (P5e) -/

/-- **R3 realises for the EMPO paper's capability every profile `{1} + m` with `m` on
`[0, γ_h]`** (`LemmaV4`, with `γ_C = γ_h` by `gacGap_paperC`).

* `γh`: the human's discount factor (implicit)
* `hγ0`, `hγ1`: the hypotheses `0 < γh` and `γh < 1`
* `I`: the individual power, a Round individual power object over ℝ
* `m`: the rest of the profile (implicit)
* `hm`: the hypothesis that the entries of `m` lie in `[0, γh]`

The result: there is a power `v` with which `1 ::ₘ m` is realised for `paperC γh` and `I` on
the Round domain (`IPAt`). -/
private theorem paperI_exists_ipAt {γh : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1) (I : RoundIPObject ℝ)
    {m : Multiset ℝ} (hm : ∀ x ∈ m, x ∈ Set.Icc 0 γh) :
    ∃ v, IPAt (paperC γh) I (roundDomain ℝ) (1 ::ₘ m) v := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies γh hγ0 hγ1
  exact (LemmaV4 h2 h3 h4 h5 I).1 m fun x hx => Or.inl (by rw [gacGap_paperC]; exact hm x hx)

/-- **`I'` satisfies (I1a) to (I6a) and is not of the power form** [proved in Lean;
`notes/phase-a-ip-findings.md`, Section 4.3: with `γ_h = 1/2` and four one-shot models whose roots
have the profiles `(1, 9/25, 0)`, `(1, 1/5, 1/5)`, `(1, 9/50, 0)`, `(1, 1/10, 1/10)`].  With
`PaperCSatisfies` this makes the third part of `FirstTheoremIP` false.

It has no parameters; the result: the readings (I1a) to (I6a) hold for `paperC (1/2)` and
`counterI (1/2)` on the Round domain over ℝ, and the power form (`IPPower`) fails. -/
theorem FindingIPPowerCounter :
    AxiomI1a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    AxiomI2a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    AxiomI3a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    AxiomI4a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    AxiomI5a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    AxiomI6a (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) ∧
    ¬ IPPower (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) := by
  have hγ0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ1 : (1 : ℝ) / 2 < 1 := by norm_num
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies (1 / 2) hγ0 hγ1
  -- the inner function `x + x²` is continuous, strictly increasing and strictly convex
  have hc : ContinuousOn (fun x : ℝ => x + x ^ 2) (Set.Icc 0 1) := by fun_prop
  have hm : StrictMonoOn (fun x : ℝ => x + x ^ 2) (Set.Icc 0 1) := fun x hx y _ hxy => by
    nlinarith [hx.1]
  have hv : StrictConvexOn ℝ (Set.Icc 0 1) (fun x : ℝ => x + x ^ 2) :=
    (convexOn_id (convex_Icc 0 1)).add_strictConvexOn
      ((strictConvexOn_pow le_rfl).subset Set.Icc_subset_Ici_self (convex_Icc 0 1))
  obtain ⟨hI1, hI2, hI3, hI4⟩ := ldSumIP_axiomI1aI4a h2 h3 h4 h5 hc hm (by norm_num)
  refine ⟨hI1, hI2, hI3, hI4, ldSumIP_axiomI5a h2 h3 h4 h5 hm (by norm_num) hv,
    FindingI6aEmpty ℝ (roundDomain ℝ) _ _ (fun _ _ _ _ _ _ hM => hM)
      ((ReadingRelationsC ℝ (roundDomain ℝ) _).2.2.2.1 h3), ?_⟩
  -- not of the power form: the four profiles `{1, a, b}` of the docstring
  rintro ⟨α, ζ, F, hα, hζ, -, hFm, hF⟩
  have hsum := @sumForm_ldSumIP (paperC (1 / 2)) (roundDomain ℝ) fun x => x + x ^ 2
  have hreal : ∀ a b : ℝ, a ∈ Set.Icc 0 (1 / 2) → b ∈ Set.Icc 0 (1 / 2) →
      ∃ v, IPAt (paperC (1 / 2)) (counterI (1 / 2)) (roundDomain ℝ) (1 ::ₘ a ::ₘ b ::ₘ 0) v :=
    fun a b ha hb => paperI_exists_ipAt hγ0 hγ1 _ fun x hx => by
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hx
      rcases hx with rfl | rfl
      exacts [ha, hb]
  obtain ⟨v₁, e₁⟩ := hreal (9 / 25) 0 (by norm_num) (by norm_num)
  obtain ⟨v₂, e₂⟩ := hreal (1 / 5) (1 / 5) (by norm_num) (by norm_num)
  obtain ⟨v₃, e₃⟩ := hreal (9 / 50) 0 (by norm_num) (by norm_num)
  obtain ⟨v₄, e₄⟩ := hreal (1 / 10) (1 / 10) (by norm_num) (by norm_num)
  have l₁ := hsum.ipAt e₁
  have l₂ := hsum.ipAt e₂
  have l₃ := hsum.ipAt e₃
  have l₄ := hsum.ipAt e₄
  have f₁ := hF.ipAt e₁
  have f₂ := hF.ipAt e₂
  have f₃ := hF.ipAt e₃
  have f₄ := hF.ipAt e₄
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    Real.one_rpow, Real.zero_rpow (by linarith : ζ ≠ 0)] at l₁ l₂ l₃ l₄ f₁ f₂ f₃ f₄
  -- by `counterI`: `Φ(P₂) < Φ(P₁)` and `Φ(P₃) < Φ(P₄)`
  have r₁ : v₂ < v₁ := by
    rw [l₁, l₂]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  have r₂ : v₃ < v₄ := by
    rw [l₃, l₄]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  -- by the power form: `2 (1/5)^ζ < (9/25)^ζ` and `(9/50)^ζ < 2 (1/10)^ζ`
  have p₁ : (0 : ℝ) < (1 / 5) ^ ζ := Real.rpow_pos_of_pos (by norm_num) _
  have p₂ : (0 : ℝ) < (1 / 10) ^ ζ := Real.rpow_pos_of_pos (by norm_num) _
  have n₁ := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 25) ζ).le
  have n₂ := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 9 / 50) ζ).le
  have hpos : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → α * 1 + (α * a + (α * b + 0)) ∈ Set.Ioi 0 :=
    fun a b ha hb => by
      rw [Set.mem_Ioi]
      positivity
  rw [f₁, f₂, hFm.lt_iff_lt (hpos _ _ p₁.le p₁.le) (hpos _ _ n₁ le_rfl)] at r₁
  rw [f₃, f₄, hFm.lt_iff_lt (hpos _ _ n₂ le_rfl) (hpos _ _ p₂.le p₂.le)] at r₂
  -- both compare `(9/5)^ζ` with 2
  have q₁ : (9 / 25 : ℝ) ^ ζ = (9 / 5) ^ ζ * (1 / 5) ^ ζ := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have q₂ : (9 / 50 : ℝ) ^ ζ = (9 / 5) ^ ζ * (1 / 10) ^ ζ := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [q₁] at r₁
  rw [q₂] at r₂
  have a₁ : 2 * (1 / 5 : ℝ) ^ ζ < (9 / 5) ^ ζ * (1 / 5) ^ ζ := by nlinarith
  have a₂ : (9 / 5 : ℝ) ^ ζ * (1 / 10) ^ ζ < 2 * (1 / 10) ^ ζ := by nlinarith
  linarith [lt_of_mul_lt_mul_right a₁ p₁.le, lt_of_mul_lt_mul_right a₂ p₂.le]

/-- **`P'` satisfies (P0a) to (P4a), (P5a), (P6a), (P7a) and has no exponential inner function**
[by hand: at terminal states in `k_h` goals `I_h = ld k_h`; `P'(3,3) > P'(2,8)` but
`P'(12,12) < P'(8,32)`].  So the second claim of Proposition 4 fails on the Round domain.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`counterP γh ζ` meets (P0a) to (P4a), (P5a), (P6a) and (P7a) with the paper's `paperIP γh ζ` and
`paperC γh` on the Round domain over ℝ, and has no exponential inner function (`¬ PPExpForm`). -/
theorem FindingPPExpCounter :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      AxiomP0a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP1a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP2a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP3a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP4a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP5a (paperC γh) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP6a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      AxiomP7a (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) ∧
      ¬ PPExpForm (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) := by
  sorry

/-- **(P5e) excludes `P'`** [by hand]: the profiles `(ld 12, ld 12)` and `(3, 5)` are realised
and, shifted by `δ = −2`, give `(ld 3, ld 3)` and `(1, 3)`, also realised; `P'` orders the first
pair one way and the shifted pair the other.  So (P5e), unlike (P5a), is not empty on the Round
domain.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`counterP γh ζ` fails (P5e) with `paperIP γh ζ` on the Round domain over ℝ. -/
theorem FindingP5eExcludesCounter :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      ¬ AxiomP5e (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) := by
  sorry

/-! ### (T8), (L5), (T4) and (T7) against the forms of Proposition 5 -/

/-- **(T8a) excludes the second and the third form of Proposition 5** [by hand].  In the model
`A` (`s → t`, one goal `{s, t}`) and in `A × A` every state has the capability profile `(1)` by
(C3w), so by (I1a) and (P1a) the same `P`, which (P8a) makes `0`.  Both plays have the sequence
`(0, 0)`, and (T8a) gives `Φ(0, 0) = 2 Φ(0, 0)`, so `Φ(0, 0) = 0`; the second and third forms
give `± λ ld(1 + γ_r) ≠ 0`.

* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are (C3w), (I1a), (P1a), (P8a) and (T8a), on the Round domain over ℝ

The result is that `T` has neither the second nor the third form of Proposition 5 against `P`
(`TPSecondForm`, `TPThirdForm`). -/
theorem FindingT8aForms :
    ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      AxiomC3w C (roundDomain ℝ) → AxiomI1a C I (roundDomain ℝ) →
      AxiomP1a I P (roundDomain ℝ) → AxiomP8a P (roundDomain ℝ) → AxiomT8a T (roundDomain ℝ) →
      ¬ TPSecondForm P T (roundDomain ℝ) ∧ ¬ TPThirdForm P T (roundDomain ℝ) := by
  sorry

/-- **(L5a), with any form of Proposition 6, excludes the second and the third form of
Proposition 5** [by hand].  In `A` and `A × A` the law of `T` is the point mass at the same
value `τ` (as in `FindingT8aForms`), so `L(A × A) = L(A)`, and (L5a) gives `L(A) = 0`; each form
of Proposition 6 then gives `τ = 0`, which the second and third forms of Proposition 5
exclude.

* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain; the unnamed hypotheses
  after it are (C3w), (I1a), (P1a), (P8a), (L5a) and one of the three forms of Proposition 6
  for `L` against `T` (`LPFirstForm`, `LPSecondForm`, `LPThirdForm`), on the Round domain over ℝ

The result is that `T` has neither the second nor the third form of Proposition 5. -/
theorem FindingL5aForms :
    ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ)
      (L : RoundLPObject ℝ),
      AxiomC3w C (roundDomain ℝ) → AxiomI1a C I (roundDomain ℝ) →
      AxiomP1a I P (roundDomain ℝ) → AxiomP8a P (roundDomain ℝ) → AxiomL5a L (roundDomain ℝ) →
      (LPFirstForm T L (roundDomain ℝ) ∨ LPSecondForm T L (roundDomain ℝ) ∨
        LPThirdForm T L (roundDomain ℝ)) →
      ¬ TPSecondForm P T (roundDomain ℝ) ∧ ¬ TPThirdForm P T (roundDomain ℝ) := by
  sorry

/-- **(T8b) does not separate the forms of Proposition 5** [by hand].  On a trajectory of one
state each form is a multiple of `P`, so where `P` adds at pairs of terminal states (as (P8a)
gives), every form satisfies (T8b).  (T8b) fixes the outer transform only at the values that `P`
takes at terminal states, a discrete set for one human: the transform is left free
elsewhere.

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are (P8a) and one of the three forms of Proposition 5 for `T` against `P`, on the
  Round domain over ℝ

The result is (T8b) for `T`. -/
theorem FindingT8bForms :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ), AxiomP8a P (roundDomain ℝ) →
      (TPFirstForm P T (roundDomain ℝ) ∨ TPSecondForm P T (roundDomain ℝ) ∨
        TPThirdForm P T (roundDomain ℝ)) → AxiomT8b T (roundDomain ℝ) := by
  sorry

/-- **(T4a) excludes the first and the second form of Proposition 5** where some realised
sequence has realised extensions by arbitrarily large final values [by hand]: the first form
changes by `λ γ_r^n y`, the second by at least `λ ld(1 + γ_r^n 2^(−η y) / S)`, both without
bound in `y`.

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are: some realised sequence `xs` (`TPAt`) has realised extensions `xs ++ [y]` with `y`
  above every bound, and (T4a), on the Round domain over ℝ

The result is that `T` has neither the first nor the second form of Proposition 5. -/
theorem FindingT4aForms :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      (∃ (xs : List ℝ) (v : ℝ), TPAt P T (roundDomain ℝ) xs v ∧
        ∀ B : ℝ, ∃ y v' : ℝ, B < y ∧ TPAt P T (roundDomain ℝ) (xs ++ [y]) v') →
      AxiomT4a P T (roundDomain ℝ) →
      ¬ TPFirstForm P T (roundDomain ℝ) ∧ ¬ TPSecondForm P T (roundDomain ℝ) := by
  sorry

/-- **(T4a) and (T8a) together admit no form of Proposition 5** under the hypotheses of
`FindingT8aForms` and `FindingT4aForms` [by hand: the conjunction of the two].

* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain; the unnamed hypotheses
  after it are those of `FindingT8aForms` and of `FindingT4aForms`, on the Round domain over ℝ

The result is that `T` has none of the three forms of Proposition 5. -/
theorem FindingT4aT8aNoForm :
    ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
      AxiomC3w C (roundDomain ℝ) → AxiomI1a C I (roundDomain ℝ) →
      AxiomP1a I P (roundDomain ℝ) → AxiomP8a P (roundDomain ℝ) → AxiomT8a T (roundDomain ℝ) →
      (∃ (xs : List ℝ) (v : ℝ), TPAt P T (roundDomain ℝ) xs v ∧
        ∀ B : ℝ, ∃ y v' : ℝ, B < y ∧ TPAt P T (roundDomain ℝ) (xs ++ [y]) v') →
      AxiomT4a P T (roundDomain ℝ) →
      ¬ TPFirstForm P T (roundDomain ℝ) ∧ ¬ TPSecondForm P T (roundDomain ℝ) ∧
        ¬ TPThirdForm P T (roundDomain ℝ) := by
  sorry

/-- **(T7a), read across lengths, excludes the first form of Proposition 5** [by hand].  With
`c > 0`, the first form puts `(c)` below `(c, c)`; shifted by `δ = −c` both become sequences of
zeros with the value `0`.  The second and third forms satisfy (T7a); every form satisfies
(T7d).

* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `c`: the positive value of `P` in the test sequences; the unnamed hypotheses after it are
  `0 < c`, that the sequences `(c)`, `(c, c)`, `(0)` and `(0, 0)` of values of `P` are realised
  (`TPAt`), and that `T` has the first form of Proposition 5, on the Round domain over ℝ

The result is that `T` fails (T7a). -/
theorem FindingT7aExcludesFirst :
    ∀ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (c : ℝ), 0 < c →
      (∃ v, TPAt P T (roundDomain ℝ) [c] v) → (∃ v, TPAt P T (roundDomain ℝ) [c, c] v) →
      (∃ v, TPAt P T (roundDomain ℝ) [0] v) → (∃ v, TPAt P T (roundDomain ℝ) [0, 0] v) →
      TPFirstForm P T (roundDomain ℝ) → ¬ AxiomT7a P T (roundDomain ℝ) := by
  sorry

/-! ### What the EMPO paper's formulas satisfy and fail -/

/-- the inner function `x ↦ x^ζ` of the EMPO paper's individual power, for `ζ > 1`: continuous
and strictly increasing on `[0, 1]`, with `0^ζ = 0`.

* `ζ`: the exponent (implicit)
* `hζ`: the hypothesis `1 < ζ`

The result is the conjunction of the continuity and the strict monotonicity of `x ↦ x^ζ` on
`[0, 1]` and of `0^ζ = 0`. -/
private theorem paperI_rpow {ζ : ℝ} (hζ : 1 < ζ) :
    ContinuousOn (fun x : ℝ => x ^ ζ) (Set.Icc 0 1) ∧
      StrictMonoOn (fun x : ℝ => x ^ ζ) (Set.Icc 0 1) ∧ (0 : ℝ) ^ ζ = 0 :=
  ⟨(Real.continuous_rpow_const (by linarith)).continuousOn,
    fun _ hx _ _ hxy => Real.rpow_lt_rpow hx.1 hxy (by linarith), Real.zero_rpow (by linarith)⟩

/-- **The EMPO paper's individual power satisfies (I1a) to (I5a)** in the paper's ranges [proved
in Lean; `notes/phase-a-ip-findings.md`, Section 4.2: `0^ζ = 0` gives (I4a), `ζ > 1` gives
(I5a)]; (I6a) holds emptily (`FindingI6aEmpty`).

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`paperIP γh ζ` meets (I1a) to (I5a) with `paperC γh` on the Round domain over ℝ. -/
theorem PaperISatisfies :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      AxiomI1a (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomI2a (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomI3a (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomI4a (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomI5a (paperC γh) (paperIP γh ζ) (roundDomain ℝ) := by
  intro γh ζ hγ0 hγ1 hζ
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies γh hγ0 hγ1
  obtain ⟨hc, hm, h0⟩ := paperI_rpow hζ
  obtain ⟨hI1, hI2, hI3, hI4⟩ := ldSumIP_axiomI1aI4a h2 h3 h4 h5 hc hm h0
  exact ⟨hI1, hI2, hI3, hI4, ldSumIP_axiomI5a h2 h3 h4 h5 hm h0
    ((strictConvexOn_rpow hζ).subset Set.Icc_subset_Ici_self (convex_Icc 0 1))⟩

/-- **R4 realises `k` entries 1 for `ldSumIP C φ`, with the power `log₂ (k φ(1))`**: at the
state of `staticModel ℝ 1 k` every goal has the capability 1 ((C3), `staticModel_capProfile`).

* `C`: the capability, a Round capability object over ℝ (implicit)
* `h3`: the hypothesis that `C` satisfies (C3) on the Round domain
* `φ`: the inner function
* `k`: the number of goals (implicit)
* `hk`: the hypothesis `0 < k`

The result: the profile of `k` entries 1 is realised by `ldSumIP C φ` on the Round domain with
the power `log₂ (k φ(1))` (`IPAt`). -/
private theorem paperI_ipAt_static {C : RoundGACObject ℝ} (h3 : AxiomC3 C (roundDomain ℝ))
    (φ : ℝ → ℝ) {k : ℕ} (hk : 0 < k) :
    IPAt C (ldSumIP C φ) (roundDomain ℝ) (Multiset.replicate k 1)
      (Real.logb 2 (k * φ 1)) := by
  refine ⟨1, Unit, Unit, Unit, Fin k, staticModel ℝ 1 k, unitPolicy, 0, (),
    ⟨staticModel_wf 1 hk, unitPolicy_isPolicy _ fun _ => rfl⟩, staticModel_capProfile h3 hk, ?_⟩
  show Real.logb 2 _ = _
  rw [sum_goals_eq_capProfile, staticModel_capProfile h3 hk, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul]

/-- **The EMPO paper's individual power fails (I1b) and (I7o)** [proved in Lean;
`notes/phase-a-ip-findings.md`, Section 4.4: for (I1b), the profiles `(1)` (power `0`) and
`(1, 1)` (power `1`) have the same relative frequencies; for (I7o), in the model `B` (goals
`{s}` and `{t}`) and in `B × B` the power at the root is `ld(1 + γ_h^ζ)`, not twice that (by
hand; the proof takes (I7o) from `ConflictI7Coverage`)].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`paperIP γh ζ` fails (I1b) and (I7o) on the Round domain over ℝ. -/
theorem PaperIFails :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      ¬ AxiomI1b (paperC γh) (paperIP γh ζ) (roundDomain ℝ) ∧
      ¬ AxiomI7o (paperIP γh ζ) (roundDomain ℝ) := by
  intro γh ζ hγ0 hγ1 hζ
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies γh hγ0 hγ1
  obtain ⟨hc, hm, h0⟩ := paperI_rpow hζ
  obtain ⟨hI1, hI2, -, hI4⟩ := ldSumIP_axiomI1aI4a h2 h3 h4 h5 hc hm h0
  refine ⟨fun hI1b => ?_, fun hI7 => ConflictI7Coverage ℝ ⟨paperC γh, paperIP γh ζ, h2,
    (ReadingRelationsC ℝ (roundDomain ℝ) (paperC γh)).2.2.2.1 h3, h4, hI1, hI2, hI4, hI7⟩⟩
  -- R4 with one and with two goals: `{1}` has the power `ld 1 = 0`, `{1, 1}` the power `ld 2 = 1`
  have e := hI1b _ _ _ _ (Multiset.card_pos.1 (by simp)) (Multiset.card_pos.1 (by simp))
    (by simp [Multiset.nsmul_replicate])
    (paperI_ipAt_static h3 (fun x => x ^ ζ) one_pos)
    (paperI_ipAt_static h3 (fun x => x ^ ζ) two_pos)
  norm_num [Real.one_rpow] at e

/-- **The EMPO paper's individual power fails (I6n)** [proved in Lean;
`notes/phase-a-ip-findings.md`, Section 4.5]: with `S = ∑ x^ζ` over the goals not yet attained,
it is `ld(k + S)`, which scales to `ld(k + γ^ζ S)`; the pairs `(k, S) = (2, 0)` and `(1, 1.2)`
give `2 < 2.2`, and at `γ^ζ = 1/2` they give `2 > 1.6`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`paperIP γh ζ` fails (I6n) with `paperC γh` on the Round domain over ℝ. -/
theorem PaperIFailsI6n :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      ¬ AxiomI6n (paperC γh) (paperIP γh ζ) (roundDomain ℝ) := by
  intro γh ζ hγ0 hγ1 hζ hI6
  obtain ⟨-, -, h3, -, -, -⟩ := PaperCSatisfies γh hγ0 hγ1
  have hsum := @sumForm_ldSumIP (paperC γh) (roundDomain ℝ) fun x => x ^ ζ
  have hζ0 : ζ ≠ 0 := by linarith
  have hp : 0 < γh ^ ζ := Real.rpow_pos_of_pos hγ0 ζ
  -- `N` entries `a ≤ γh` with `N a^ζ = 6/5`, and `γ = 2^(−1/ζ)`
  obtain ⟨N, hN⟩ := exists_nat_gt (6 / (5 * γh ^ ζ))
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have ht0 : (0 : ℝ) < 6 / (5 * N) := by positivity
  have htγ : 6 / (5 * N) < γh ^ ζ := by
    rw [div_lt_iff₀ (by positivity)] at hN ⊢
    linarith
  obtain ⟨a, ha0, haγ, haζ⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ γh ∧ N * a ^ ζ = 6 / 5 := by
    refine ⟨(6 / (5 * N)) ^ ζ⁻¹, Real.rpow_nonneg ht0.le _, ?_, ?_⟩
    · calc (6 / (5 * N)) ^ ζ⁻¹ ≤ (γh ^ ζ) ^ ζ⁻¹ :=
            Real.rpow_le_rpow ht0.le htγ.le (inv_nonneg.2 (by linarith))
        _ = γh := Real.rpow_rpow_inv hγ0.le hζ0
    · rw [Real.rpow_inv_rpow ht0.le hζ0]
      field_simp
  obtain ⟨γ, hγp, hγl, hγζ⟩ : ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ γ ^ ζ = 1 / 2 :=
    ⟨(1 / 2) ^ ζ⁻¹, Real.rpow_pos_of_pos (by norm_num) _,
      Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.2 (by linarith)),
      Real.rpow_inv_rpow (by norm_num) hζ0⟩
  have hγa : N * (γ * a) ^ ζ = 3 / 5 := by
    rw [Real.mul_rpow hγp.le ha0, hγζ, mul_left_comm, haζ]
    norm_num
  -- the four profiles `{1, 1}`, `{1} + N • {a}`, `{1, 1}`, `{1} + N • {γ a}`
  have e₁ := paperI_ipAt_static (C := paperC γh) h3 (fun x => x ^ ζ) two_pos
  obtain ⟨v', e₂⟩ := paperI_exists_ipAt hγ0 hγ1 (paperIP γh ζ) (m := Multiset.replicate N a)
    fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact ⟨ha0, haγ⟩
  obtain ⟨w', e₄⟩ := paperI_exists_ipAt hγ0 hγ1 (paperIP γh ζ)
    (m := Multiset.replicate N (γ * a)) fun x hx => by
      rw [Multiset.eq_of_mem_replicate hx]
      exact ⟨by positivity, by nlinarith⟩
  have l₂ := hsum.ipAt e₂
  have l₄ := hsum.ipAt e₄
  simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons,
    Multiset.sum_replicate, nsmul_eq_mul, Real.one_rpow, haζ, hγa] at l₂ l₄
  have k₁ : ∀ x : Multiset ℝ, Multiset.replicate 1 (1 : ℝ) + x = 1 ::ₘ x := fun x => by
    rw [Multiset.replicate_one, Multiset.singleton_add]
  -- `ld 2 < ld (11/5)`, so (I6n) would give `ld 2 < ld (8/5)`
  have hlt := hI6 2 1 0 (Multiset.replicate N a) γ _ v' _ w' hγp hγl
    (fun x hx => absurd hx (Multiset.notMem_zero x))
    (fun x hx => by rw [Multiset.eq_of_mem_replicate hx]; linarith)
    (by rwa [add_zero]) (by rwa [k₁]) (by rwa [Multiset.map_zero, add_zero])
    (by rwa [k₁, Multiset.map_replicate]) (by
      rw [l₂, Real.one_rpow, Nat.cast_ofNat, mul_one]
      exact Real.logb_lt_logb one_lt_two two_pos (by norm_num))
  rw [l₄, Real.one_rpow, Nat.cast_ofNat, mul_one,
    Real.logb_lt_logb_iff one_lt_two two_pos (by norm_num)] at hlt
  norm_num at hlt

/-- the sum of `x^ζ` over a profile scaled by `c ≥ 0` is `c^ζ` times the sum over the profile,
if the entries of the profile are non-negative.

* `ζ`: the exponent (implicit)
* `c`: the factor (implicit)
* `hc`: the hypothesis `0 ≤ c`
* `m`: the profile (implicit)
* `hm`: the hypothesis that the entries of `m` are non-negative

The result is `∑_{x ∈ c m} x^ζ = c^ζ ∑_{x ∈ m} x^ζ`. -/
private theorem paperI_sum_scale {ζ c : ℝ} (hc : 0 ≤ c) {m : Multiset ℝ}
    (hm : ∀ x ∈ m, 0 ≤ x) :
    ((m.map fun x => c * x).map fun x => x ^ ζ).sum = c ^ ζ * (m.map fun x => x ^ ζ).sum := by
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  exact congrArg _ (Multiset.map_congr rfl fun x hx => Real.mul_rpow hc (hm x hx))

/-- the entries of a profile of the EMPO paper's capability are non-negative (`paperC_nonneg`).

* `γh`: the human's discount factor (implicit)
* `hγ0`: the hypothesis `0 ≤ γh`
* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, and the goals
  (implicit)
* `M`: the Round model (implicit)
* `πr`: the robot policy (implicit)
* `hM`: the hypothesis that `M` with `πr` lies in the Round domain (`Adm`)
* `h`: the human
* `s`: the state

The result: every entry of `capProfile (paperC γh) M πr h s` is non-negative. -/
private theorem paperI_capProfile_nonneg {γh : ℝ} (hγ0 : 0 ≤ γh) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M πr)
    (h : Fin n) (s : St) : ∀ x ∈ capProfile (paperC γh) M πr h s, 0 ≤ x := fun x hx => by
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
  exact paperC_nonneg hM hg hγ0 s

/-- **the EMPO paper's individual power meets the random version of (I6-E)**: at the new state
`inr 0` of a gadget with `0 < p`, `0 ≤ q`, `p + q ≤ 1` before `s₂` the profile is
`c m + {1, γ_h q, γ_h (1 − p − q)}`, `c = γ_h (p + γ_h q) > 0` and `m` the profile at `s₂`
(`capProfile_paperC_gadget`); its sum of `x^ζ` is `c^ζ S` plus a constant, `S` the sum at
`s₂` (`paperI_sum_scale`), and `S ≥ 1` (`le_sum_capProfile`), so `log₂` keeps the order.

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `hγ0`, `hγ1`, `hζ`: the hypotheses `0 < γh`, `γh < 1` and `1 < ζ`

The result is the random version of (I6-E) for `paperIP γh ζ` on the Round domain over ℝ
(`AxiomI6ERandom`). -/
private theorem paperI_axiomI6ERandom {γh ζ : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1) (hζ : 1 < ζ) :
    AxiomI6ERandom (paperIP γh ζ) (roundDomain ℝ) := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies γh hγ0 hγ1
  obtain ⟨-, hm, h0⟩ := paperI_rpow hζ
  have hsum := @sumForm_ldSumIP (paperC γh) (roundDomain ℝ) fun x => x ^ ζ
  have hg := fun {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) πr h s =>
    sum_goals_eq_capProfile (paperC γh) M πr h s fun x => x ^ ζ
  intro n St Ar Ah Γ M πr h s₂ ar ah n' St' Ar' Ah' Γ' M' πr' h' s₂' ar' ah' p q ⟨hp, hq, hpq⟩
    hM hM' _ _ hlt
  simp only [paperIP, paperI] at hlt ⊢
  have hS := le_sum_capProfile h2 h3 h4 h5 hm.monotoneOn h0 hM h s₂
  have hS' := le_sum_capProfile h2 h3 h4 h5 hm.monotoneOn h0 hM' h' s₂'
  simp only [Real.one_rpow] at hS hS'
  have hc : 0 < γh * (p + γh * q) := by positivity
  have hcz : 0 < (γh * (p + γh * q)) ^ ζ := Real.rpow_pos_of_pos hc ζ
  have hr : 0 ≤ γh * (1 - p - q) := mul_nonneg hγ0.le (by linarith)
  have hR : 0 ≤ (γh * q) ^ ζ + (γh * (1 - p - q)) ^ ζ := by positivity
  rw [hsum _ _ _ _ hM, hsum _ _ _ _ hM', hg, hg,
    Real.logb_lt_logb_iff one_lt_two (by linarith) (by linarith)] at hlt
  rw [hsum _ _ _ _ (gadget_adm hM s₂ hp.le hq hpq ar ah),
    hsum _ _ _ _ (gadget_adm hM' s₂' hp.le hq hpq ar' ah'), hg, hg,
    capProfile_paperC_gadget hγ0 hγ1 hM s₂ hp.le hq hpq ar ah h,
    capProfile_paperC_gadget hγ0 hγ1 hM' s₂' hp.le hq hpq ar' ah' h',
    Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
    paperI_sum_scale hc.le (paperI_capProfile_nonneg hγ0.le hM h s₂),
    paperI_sum_scale hc.le (paperI_capProfile_nonneg hγ0.le hM' h' s₂')]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    Real.one_rpow, add_zero]
  have h₁ := mul_lt_mul_of_pos_left hlt hcz
  have h₂ := mul_pos hcz (lt_of_lt_of_le one_pos hS)
  exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)

/-- **The EMPO paper's individual power satisfies the corrected forms (I7-S), (I6-E) and
(I-RK)** [proved in Lean; `notes/phase-a-ip-findings.md`, Section 4.6]: a static component in
which the human lies in `k` goals multiplies the sum `∑ C^ζ` by `k`; a gadget with factor
`c = γ_h (p + q γ_h)` turns the sum `S` at the state after it into
`1 + (γ_h q)^ζ + (γ_h r)^ζ + c^ζ S`, strictly increasing in `S`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`paperIP γh ζ` meets (I7-S), the random version of (I6-E) and (I-RK) on the Round domain over ℝ. -/
theorem PaperICorrected :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      AxiomI7S (paperIP γh ζ) (roundDomain ℝ) ∧ AxiomI6ERandom (paperIP γh ζ) (roundDomain ℝ) ∧
      AxiomIRK (paperIP γh ζ) (roundDomain ℝ) := by
  intro γh ζ hγ0 hγ1 hζ
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies γh hγ0 hγ1
  obtain ⟨-, hm, h0⟩ := paperI_rpow hζ
  have hE : AxiomI6ERandom (paperIP γh ζ) (roundDomain ℝ) := paperI_axiomI6ERandom hγ0 hγ1 hζ
  exact ⟨ldSumIP_axiomI7S h2 h3 h4 h5 hm h0 (Real.one_rpow ζ), hE, hE.irk⟩

/-- **The EMPO paper's aggregate satisfies (P0a), (P1a), (P5e), (P6a) and (P7a)** in the paper's
ranges [read: a shift by `δ` adds `ξ δ` to `P`; `2^(−ξx)` is strictly convex; for (P7a) take
`x₂ − x₁ ≥ 1/ξ`].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power; the unnamed hypotheses after it are `0 < γh`, `γh < 1`,
  `1 < ζ` and `0 < ξ`

The result is, for every `γh ∈ (0, 1)`, `ζ > 1` and `ξ > 0`,
that `paperPP γh ζ ξ` meets (P0a), (P1a), (P5e), (P6a) and (P7a) with `paperIP γh ζ` on the Round
domain over ℝ. -/
theorem PaperPSatisfies :
    ∀ γh ζ ξ : ℝ, 0 < γh → γh < 1 → 1 < ζ → 0 < ξ →
      AxiomP0a (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP1a (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP5e (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP6a (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP7a (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's aggregate fails (P1b) and (P8o)** [by hand: for (P1b), the profiles `(x)`
and `(x, x)` give `ξ x` and `ξ x − 1`; for (P8o), for one human `P = ξ I`, and (I7o) fails].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power; the unnamed hypotheses after it are `0 < γh`, `γh < 1`,
  `1 < ζ` and `0 < ξ`

The result is, for every `γh ∈ (0, 1)`, `ζ > 1` and `ξ > 0`,
that `paperPP γh ζ ξ` fails (P1b) and (P8o) on the Round domain over ℝ. -/
theorem PaperPFails :
    ∀ γh ζ ξ : ℝ, 0 < γh → γh < 1 → 1 < ζ → 0 < ξ →
      ¬ AxiomP1b (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      ¬ AxiomP8o (paperPP γh ζ ξ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's aggregate satisfies the corrected forms (P5-S), (P5-SC) and (P8-S)**
[by hand]: with (I7-S) for its individual power, a static component in which every counted human
lies in `k` goals adds `ld k` to every individual power, hence `ξ ld k` to `P`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power; the unnamed hypotheses after it are `0 < γh`, `γh < 1`,
  `1 < ζ` and `0 < ξ`

The result is, for every `γh ∈ (0, 1)`, `ζ > 1` and `ξ > 0`,
that `paperPP γh ζ ξ` meets (P5-S), (P5-SC) and (P8-S) on the Round domain over ℝ. -/
theorem PaperPCorrected :
    ∀ γh ζ ξ : ℝ, 0 < γh → γh < 1 → 1 < ζ → 0 < ξ →
      AxiomP5S (paperPP γh ζ ξ) (roundDomain ℝ) ∧ AxiomP5SC (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      AxiomP8S (paperPP γh ζ ξ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's trajectory-specific and long-term power fail (T8a) and (L5a)** [by hand:
in `A` and `A × A`, `T = −ld(1 + γ_r)` and `L = ρ T`, where (T8a) and (L5a) ask for twice
that].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `γr`: the robot's discount factor
* `η`: the weight of present power
* `ρ`: the weight of trajectory power; the unnamed hypothesis after it is
  `PaperRange γh ζ ξ γr η ρ`, that the six lie in the paper's ranges

The result is, for all parameters in the paper's ranges (`PaperRange`), that
`paperTP` fails (T8a) and `paperLP` fails (L5a) on the Round domain over ℝ. -/
theorem PaperTLFail :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
      ¬ AxiomT8a (paperTP γh ζ ξ γr η) (roundDomain ℝ) ∧
      ¬ AxiomL5a (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's trajectory-specific and long-term power satisfy (T8b) and (L5b)** [by
hand: on a trajectory of one state `T = η P` and `L = ρ T`, and at a pair of terminal states the
paper's `P` adds, since the pair lies in `k₁ k₂` goals].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `γr`: the robot's discount factor
* `η`: the weight of present power
* `ρ`: the weight of trajectory power; the unnamed hypothesis after it is
  `PaperRange γh ζ ξ γr η ρ`, that the six lie in the paper's ranges

The result is, for all parameters in the paper's ranges (`PaperRange`), that
`paperTP` meets (T8b) and `paperLP` meets (L5b) on the Round domain over ℝ. -/
theorem PaperTLTerminal :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
      AxiomT8b (paperTP γh ζ ξ γr η) (roundDomain ℝ) ∧
      AxiomL5b (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's trajectory-specific and long-term power satisfy the corrected forms
(T8-S), (L4-S), (L4-SC) and (L5-S)** [by hand]: along a play of a product with a static
component, `P` is raised by the same amount `c` at every state, so `T` is raised by `η c`, and
`L` by `ρ η c`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `γr`: the robot's discount factor
* `η`: the weight of present power
* `ρ`: the weight of trajectory power; the unnamed hypothesis after it is
  `PaperRange γh ζ ξ γr η ρ`, that the six lie in the paper's ranges

The result is, for all parameters in the paper's ranges (`PaperRange`), that
`paperTP` meets (T8-S) and `paperLP` meets (L4-S), (L4-SC) and (L5-S) on the
Round domain over ℝ. -/
theorem PaperTLCorrected :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
      AxiomT8S (paperTP γh ζ ξ γr η) (roundDomain ℝ) ∧
      AxiomL4S (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) ∧
      AxiomL4SC (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) ∧
      AxiomL5S (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) := by
  sorry

/-- **The EMPO paper's long-term power fails (L2b)** [a sketch; stated, not claimed]: a branch
of probability `ε` with many humans of power `0` moves `E 2^(−ρT)` by an unbounded amount, and
`RoundModel.addGoal` and `addHuman` realise such laws.

The claim has no parameters; inside it, for all parameters in the paper's ranges (`PaperRange`),
its conclusion is that `paperLP` fails (L2b) with `paperTP` on the Round domain over ℝ. -/
def PaperL2bFails : Prop :=
  ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
    ¬ AxiomL2b (paperTP γh ζ ξ γr η) (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ)

/-- **The EMPO paper's long-term power fails (L3b)** [a sketch; stated, not claimed]: two
trajectories of the same probability `z` and different values of `T`; that the four laws are
realised is not checked.

The claim has no parameters; inside it, for all parameters in the paper's ranges (`PaperRange`),
its conclusion is that `paperLP` fails (L3b) with `paperTP` on the Round domain over ℝ. -/
def PaperL3bFails : Prop :=
  ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
    ¬ AxiomL3b (paperTP γh ζ ξ γr η) (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ)

/-! ### Implications between readings

Proved by unfolding the definitions: the premises of the weaker statement give those of the
stronger, except where a hypothesis of the domain is named. -/

section Relations

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **(T1a) implies (T1b) on the Round domain** [by hand]: a trajectory of positive probability
under a policy of the robot and the believed behaviour without a goal is a possible one.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain

The result: for every `P` and `T` on the Round domain over `K`, (T1a) gives (T1b). -/
theorem ReadingRelationsTFirst :
    ∀ (P : RoundPPObject K) (T : RoundTPObject K),
      AxiomT1a P T (roundDomain K) → AxiomT1b P T (roundDomain K) := by
  sorry

end Relations

end SafeAgents
