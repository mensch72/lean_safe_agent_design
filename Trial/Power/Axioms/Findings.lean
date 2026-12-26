import SafeAgents.Power.Axioms.Conflicts
import SafeAgents.Power.Axioms.Findings
import SafeAgents.Power.Axioms.TForms
import SafeAgents.Power.Axioms.ProdStatic
import SafeAgents.Power.Axioms.L2b
import Trial.Power.Axioms.FirstTheorems
import Trial.Power.Axioms.PaperC
import Trial.Power.Axioms.PaperP
import Trial.Power.Axioms.SumForm

/-!
# Trial: the findings of part (e) as statements

Phase A, step 1 (`notes/phase-a-move.md`) moved the definitions and the proved theorems of this
file, unchanged, to `SafeAgents/Models/Domains/Basic.lean` and
`SafeAgents/Power/Axioms/Findings.lean`. What stays here: the theorems whose proofs are left as
`sorry` and the claims (`def … : Prop`), which move once proved, and the proved theorems that name
the EMPO paper's objects (`paperC`, `paperIP`, `counterI`, `paperPP`, `counterP`; rule 37):
`PaperISatisfies`, `PaperIFails`, `FindingIPPowerCounter`, `PaperIFailsI6n` and `PaperICorrected`
(steps U10 and U11 of `notes/phase-a-ip-findings.md`), `FindingPPExpCounter`,
`FindingP5eExcludesCounter`, `PaperPSatisfies` and `PaperPFails` (steps W11 and W12 of
`notes/phase-a-ptl-findings.md`), `PaperPCorrected` with `paperIP_prodStatic` (step W13),
`PaperTLCorrected` (step W15), `paperL3bFails` (step W16) and `paperL2bFails` with
`PaperTL2bForms`, `PaperTL2bFormsAbove` and `PaperTL2bFormsAll` (step W17).

The results that the derivations by hand of part (e) report, as statements on the abstract
objects.  A tag says how each is known: **[read]** (seen by reading the formula), **[by hand]**
(derived by hand), **[a sketch]** (derived by hand with a step not checked in detail).  The
results tagged [read] or [by hand] are theorems, left as `sorry` unless proved; those tagged
[a sketch] are `def … : Prop`, stated and not claimed.  The implications between readings are
proved and in the library.  The models of the Round domain that the derivations
use (products among them) lie in it: `prod_wf` and `addHuman_wf` are proved in the library (steps
U1 and X3).

Contents: the forms of Propositions 4, 5 and 6 of the EMPO paper on realised pairs; (T8), (L5),
(T4) and (T7) against the forms of Proposition 5; what the EMPO paper's formulas satisfy and
fail, the corrected forms included.
-/

namespace SafeAgents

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
[proved in Lean: at terminal states in `k_h` goals `I_h = ld k_h`; `P'(3,3) > P'(2,8)` but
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
  intro γh ζ hγ0 hγ1 _
  obtain ⟨hpos, hanti, hcont, hconv, hlim⟩ := paperP_counterF
  obtain ⟨-, -, h3, -, -, -⟩ := PaperCSatisfies γh hγ0 hγ1
  exact ⟨ldSumPP_axiomP0a, ldSumPP_axiomP1a, ldSumPP_axiomP2a hpos hanti hcont,
    ldSumPP_axiomP3a hpos, ldSumPP_axiomP4a hpos hlim γh ζ,
    FindingP5aEmpty ℝ (roundDomain ℝ) _ _ (fun _ _ _ _ _ _ hM => hM)
      ((ReadingRelationsC ℝ (roundDomain ℝ) _).2.2.2.1 h3),
    ldSumPP_axiomP6a hpos hconv, ldSumPP_axiomP7a hpos zero_lt_one (by
      rw [neg_zero, Real.rpow_zero, Real.rpow_zero, Real.rpow_neg_one, Real.rpow_neg_one]
      norm_num), paperP_not_ppExpForm γh ζ⟩

/-- **(P5e) excludes `P'`** [proved in Lean]: the profiles `(ld 12, ld 12)` and `(3, 5)` are
realised and, shifted by `δ = −2`, give `(ld 3, ld 3)` and `(1, 3)`, also realised; `P'` orders
the first pair one way and the shifted pair the other.  So (P5e), unlike (P5a), is not empty on
the Round domain.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability; the unnamed hypotheses after it are `0 < γh`, `γh < 1`
  and `1 < ζ`

The result is, for every `γh ∈ (0, 1)` and `ζ > 1`, that
`counterP γh ζ` fails (P5e) with `paperIP γh ζ` on the Round domain over ℝ. -/
theorem FindingP5eExcludesCounter :
    ∀ γh ζ : ℝ, 0 < γh → γh < 1 → 1 < ζ →
      ¬ AxiomP5e (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) :=
  fun γh ζ _ _ _ => paperP_not_axiomP5e γh ζ

/-! ### (T8), (L5), (T4) and (T7) against the forms of Proposition 5

`FindingT8bForms` is in `SafeAgents/Power/Axioms/T8b.lean` as a claim, disproved there
(`not_findingT8bForms`), with the repaired claims beside it (step W18 of
`notes/phase-a-ptl-findings.md`, Section 4.3; ruling 110). -/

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

* `x`: the value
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
ranges [proved in Lean: a shift by `δ` adds `ξ δ` to `P`; `2^(−ξx)` is strictly convex; for
(P7a) take `x₂ − x₁ ≥ 1/ξ`].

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
  intro γh ζ ξ _ _ _ hξ
  unfold paperPP paperP
  obtain ⟨hpos, hshift, hconv, h7⟩ := paperP_paperF hξ
  exact ⟨ldSumPP_axiomP0a, ldSumPP_axiomP1a, ldSumPP_axiomP5e hpos hshift,
    ldSumPP_axiomP6a hpos hconv, ldSumPP_axiomP7a hpos (inv_pos.2 hξ) h7.le⟩

/-- **The EMPO paper's aggregate fails (P1b) and (P8o)** [proved in Lean: for (P1b), the profiles
`(x)` and `(x, x)` give `ξ x` and `ξ x − 1`; for (P8o), for one human `P = ξ I`, and (I7o) fails
on `B` and `B × B`].

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power; the unnamed hypotheses after it are `0 < γh`, `γh < 1`,
  `1 < ζ` and `0 < ξ`

The result is, for every `γh ∈ (0, 1)`, `ζ > 1` and `ξ > 0`,
that `paperPP γh ζ ξ` fails (P1b) and (P8o) on the Round domain over ℝ. -/
theorem PaperPFails :
    ∀ γh ζ ξ : ℝ, 0 < γh → γh < 1 → 1 < ζ → 0 < ξ →
      ¬ AxiomP1b (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) ∧
      ¬ AxiomP8o (paperPP γh ζ ξ) (roundDomain ℝ) :=
  fun γh ζ ξ hγ0 _ hζ hξ =>
    ⟨paperP_not_axiomP1b γh ζ ξ, paperP_not_axiomP8o γh ζ ξ hγ0 (by linarith) hξ⟩

/-- **A static component adds `log₂ k` to `ldSumIP C φ`** (`notes/phase-a-ptl-findings.md`,
Section 3.7; the proof of `ldSumIP_axiomI7S` without the static component's own power): in
`M₁.prodStatic M₂` the profile at `(s, t₂)` is `k` copies of the profile at `s` and entries 0
(`LemmaV5`), `k ≥ 1` the number of the goals of `h` that contain `t₂` (coverage), so the sum of
`φ` is multiplied by `k`.  `M₂` need not be static, and no policy of `M₂` is read.

* `C`: the capability, a Round capability object over ℝ (implicit)
* `φ`: the inner function (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `hφm`: `φ` is monotone on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `0 < φ 1`
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `M₁`: the first component, which moves (implicit)
* `π₁`: the robot's policy on the first component (implicit)
* `M₂`: the second component (implicit)
* `hA₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` satisfies the laws of the Round domain (`WF`)
* `h`: the human
* `s`: the state of the first component
* `t₂`: the state of the second component

The result is `I_h(s, t₂) = I_h(s) + log₂ (M₂.goalCount h t₂)` for `I = ldSumIP C φ`, in the
product under `staticPolicy π₁` and in `M₁` under `π₁`. -/
private theorem prodStatic_ldSumIP {C : RoundGACObject ℝ} {φ : ℝ → ℝ}
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hφm : MonotoneOn φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : 0 < φ 1)
    {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} (hA₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : M₂.WF)
    (h : Fin n) (s : St₁) (t₂ : St₂) :
    (ldSumIP C φ).val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (s, t₂) =
      (ldSumIP C φ).val M₁ π₁ h s + Real.logb 2 (M₂.goalCount h t₂) := by
  have hk : 0 < M₂.goalCount h t₂ := by
    obtain ⟨g, hg, hgt⟩ := hM₂.coverage h t₂
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hg, hgt⟩)
  have hX := le_sum_capProfile h2 h3 h4 h5 hφm hφ0 hA₁ h s
  show Real.logb 2 (((M₁.prodStatic M₂).goals h).map fun g =>
      φ (C.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h g (s, t₂))).sum =
    Real.logb 2 (((M₁.goals h).map fun g => φ (C.val M₁ π₁ h g s)).sum) + _
  rw [sum_goals_eq_capProfile, sum_goals_eq_capProfile, LemmaV5 h2 h3 h4 hA₁ hM₂]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_replicate, Multiset.sum_replicate, hφ0, smul_zero, add_zero, nsmul_eq_mul]
  rw [Real.logb_mul (by exact_mod_cast hk.ne') (by linarith), add_comm]

/-- **A static component adds `ld k` to the EMPO paper's individual power**
(`notes/phase-a-ptl-findings.md`, Section 3.7) [proved]: in `M₁.prodStatic M₂`, with `M₂` in the
Round domain, `I^E_h(s, t₂) = I^E_h(s) + ld k`, with `k` the number of the goals of `h` that
contain `t₂`; `prodStatic_ldSumIP` with `φ = x ↦ x^ζ`.  No policy of `M₂` is read, and `M₂` need
not be static.

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `hγ0`, `hγ1`: `0 < γh` and `γh < 1`
* `hζ`: `1 < ζ`
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `M₁`: the first component, which moves (implicit)
* `π₁`: the robot's policy on the first component (implicit)
* `M₂`: the second component (implicit)
* `hA₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` satisfies the laws of the Round domain (`WF`)
* `h`: the human
* `s`: the state of the first component
* `t₂`: the state of the second component

The result is `I^E_h(s, t₂) = I^E_h(s) + log₂ (M₂.goalCount h t₂)` for `I^E = paperIP γh ζ`, in
the product under `staticPolicy π₁` and in `M₁` under `π₁`. -/
theorem paperIP_prodStatic {γh ζ : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1) (hζ : 1 < ζ)
    {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} (hA₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : M₂.WF)
    (h : Fin n) (s : St₁) (t₂ : St₂) :
    (paperIP γh ζ).val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (s, t₂) =
      (paperIP γh ζ).val M₁ π₁ h s + Real.logb 2 (M₂.goalCount h t₂) := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := PaperCSatisfies γh hγ0 hγ1
  obtain ⟨-, hm, h0⟩ := paperI_rpow hζ
  exact prodStatic_ldSumIP h2 h3 h4 h5 hm.monotoneOn h0 (by rw [Real.one_rpow]; exact one_pos)
    hA₁ hM₂ h s t₂

/-- **A static component in which every counted human lies in `k` goals adds `ξ ld k` to the
EMPO paper's aggregate** (`notes/phase-a-ptl-findings.md`, Section 3.7): each term `2^(−ξ I_h)`
is multiplied by `2^(−ξ ld k) = k^(−ξ)` (`paperIP_prodStatic`), so the sum is, and `P^E` is
raised by `ξ ld k`, whatever the number of counted humans; `k ≥ 1` by coverage.

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `ξ`: the weight of individual power (implicit)
* `hγ0`, `hγ1`: `0 < γh` and `γh < 1`
* `hζ`: `1 < ζ`
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `M₁`: the first component, which moves (implicit)
* `π₁`: the robot's policy on the first component (implicit)
* `M₂`: the second component (implicit)
* `hA₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` satisfies the laws of the Round domain (`WF`)
* `who`: the counted humans (implicit)
* `hne`: `who` is not empty
* `t₂`: the state of the second component (implicit)
* `k`: the number of goals (implicit)
* `hk`: every counted human lies in `k` goals of `M₂` that contain `t₂` (`GoalCountIs`)
* `s`: the state of the first component

The result is `P^E(s, t₂) = P^E(s) + ξ log₂ k` for `P^E = paperPP γh ζ ξ`, in the product under
`staticPolicy π₁` and in `M₁` under `π₁`. -/
private theorem prodStatic_paperPP {γh ζ ξ : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1) (hζ : 1 < ζ)
    {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} (hA₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : M₂.WF)
    {who : List (Fin n)} (hne : who ≠ []) {t₂ : St₂} {k : ℕ} (hk : M₂.GoalCountIs who t₂ k)
    (s : St₁) :
    (paperPP γh ζ ξ).val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂) =
      (paperPP γh ζ ξ).val M₁ π₁ who s + ξ * Real.logb 2 k := by
  have hk0 : 0 < k := by
    obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil who hne
    obtain ⟨g, hg, hgt⟩ := hM₂.coverage h t₂
    rw [← hk h hh]
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hg, hgt⟩)
  show -Real.logb 2 ((who.map fun h => (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val (M₁.prodStatic M₂)
      (RoundModel.staticPolicy π₁) h (s, t₂)))).sum) =
    -Real.logb 2 ((who.map fun h => (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val M₁ π₁ h s))).sum) + _
  have e : (who.map fun h => (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val (M₁.prodStatic M₂)
      (RoundModel.staticPolicy π₁) h (s, t₂)))) =
      who.map fun h => (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val M₁ π₁ h s)) *
        (2 : ℝ) ^ (-(ξ * Real.logb 2 k)) := by
    refine List.map_congr_left fun h hh => ?_
    rw [paperIP_prodStatic hγ0 hγ1 hζ hA₁ hM₂ h s t₂, hk h hh, ← Real.rpow_add two_pos]
    ring_nf
  have hS : 0 < (who.map fun h => (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val M₁ π₁ h s))).sum :=
    List.sum_pos _ (fun x hx => by
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
      exact Real.rpow_pos_of_pos two_pos _) (by simpa using hne)
  rw [e, List.sum_map_mul_right, Real.logb_mul hS.ne' (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **The EMPO paper's aggregate satisfies the corrected forms (P5-S), (P5-SC) and (P8-S)**
[proved in Lean]: with (I7-S) for its individual power, a static component in which every
counted human lies in `k` goals adds `ld k` to every individual power, hence `ξ ld k` to `P`.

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
  intro γh ζ ξ hγ0 hγ1 hζ hξ
  refine ⟨?_, ?_, ?_⟩
  · intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s s' t₂ k hA₁ hM₂ _ _ _ hne hk hlt
    rw [prodStatic_paperPP hγ0 hγ1 hζ hA₁ hM₂ hne hk s,
      prodStatic_paperPP hγ0 hγ1 hζ hA₁ hM₂ hne hk s']
    linarith
  · intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s t₂ n' St₁' Ar₁' Ah₁' Γ₁' St₂' Ar₂' Ah₂'
      Γ₂' M₁' π₁' M₂' who' s' t₂' k hA₁ hM₂ _ _ _ hne hA₁' hM₂' _ _ _ hne' _ hk hk'
    rw [prodStatic_paperPP hγ0 hγ1 hζ hA₁ hM₂ hne hk s,
      prodStatic_paperPP hγ0 hγ1 hζ hA₁' hM₂' hne' hk' s']
    ring
  · intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ t₂ hA₁ hA₂ hst _
    obtain ⟨-, h2, h3, -, -, -⟩ := PaperCSatisfies γh hγ0 hγ1
    obtain ⟨-, -, h0⟩ := paperI_rpow hζ
    rw [prodStatic_paperPP (k := M₂.goalCount 0 t₂) hγ0 hγ1 hζ hA₁ hA₂.1 (List.cons_ne_nil _ _)
      (fun h hh => by rw [List.mem_singleton.1 hh]) s₁]
    have hI := sumForm_sum_static (φ := fun x : ℝ => x ^ ζ) h2 h3 h0 hA₂ hst 0 t₂
    congr 1
    show _ = -Real.logb 2 ([(2 : ℝ) ^ (-(ξ * Real.logb 2 (((M₂.goals 0).map fun g =>
      (paperC γh).val M₂ π₂ 0 g t₂ ^ ζ).sum)))].sum)
    rw [hI, Real.one_rpow, mul_one, List.sum_singleton, Real.logb_rpow two_pos (by norm_num)]
    ring

/-! The values of the EMPO paper's objects at terminal states and on one-state trajectories
(step W14 of `notes/phase-a-ptl-findings.md`, Section 5.1), for `PaperTLFail` and
`PaperTLTerminal`. -/

section TFormsTerminal

/- `n`: the number of humans; `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans'
actions and the goal labels; `M`: a model over ℝ; `π`: the robot's policy. -/
variable {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}

/-- **At a terminal state the EMPO paper's capability is the indicator of the goal**: 1 in the
goal (`paperC_target`), 0 outside it (`paperC_terminal`).

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
  (implicit)
* `M`: the model of the Round domain over ℝ (implicit)
* `π`: the robot's policy (implicit)
* `γ`: the human's discount factor (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `h`: the human (implicit)
* `g`: the goal label (implicit)
* `hg`: `g` is a goal of `h`
* `s`: the state (implicit)
* `hs`: `s` is terminal

The result is `C_h^g(s) = if s ∈ g then 1 else 0`. -/
private theorem tforms_paperC_terminal {γ : ℝ} (hM : Adm (roundDomain ℝ) M π) {h : Fin n}
    {g : Γ} (hg : g ∈ M.goals h) {s : St} (hs : M.terminal s = true) :
    (paperC γ).val M π h g s = if M.target g s = true then 1 else 0 := by
  cases ht : M.target g s
  · rw [paperC_terminal hs ht]
    rfl
  · rw [paperC_target hM hg ht]
    rfl

/-- **At a terminal state the EMPO paper's individual power is `ld k`**, `k` the number of goals
that contain the state (Section 5.1 of the note): the capabilities are 1 and 0, and
`1^ζ = 1`, `0^ζ = 0` for `ζ ≠ 0`.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
  (implicit)
* `M`: the model of the Round domain over ℝ (implicit)
* `π`: the robot's policy (implicit)
* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `hζ`: `ζ ≠ 0`
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `h`: the human
* `s`: the state (implicit)
* `hs`: `s` is terminal

The result is `I^E_h(s) = ld (goalCount h s)`. -/
private theorem tforms_paperIP_terminal {γh ζ : ℝ} (hζ : ζ ≠ 0)
    (hM : Adm (roundDomain ℝ) M π) (h : Fin n) {s : St} (hs : M.terminal s = true) :
    (paperIP γh ζ).val M π h s = Real.logb 2 (M.goalCount h s) := by
  show Real.logb 2 (((M.goals h).map fun g => ((paperC γh).val M π h g s) ^ ζ).sum) = _
  rw [← RoundModel.sum_ite_target M h s]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  rw [tforms_paperC_terminal hM hg hs]
  split_ifs
  · exact Real.one_rpow ζ
  · exact Real.zero_rpow hζ

/-- **For one counted human the EMPO paper's aggregate is `ξ I`**: `−ld 2^(−ξ I) = ξ I`.

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
  (implicit)
* `γh`, `ζ`, `ξ`: the parameters of `paperPP`
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `h`: the counted human
* `s`: the state

The result is `P^E(s) = ξ I^E_h(s)` with `who = [h]`. -/
private theorem tforms_paperPP_single (γh ζ ξ : ℝ) (M : RoundModel n St Ar Ah Γ ℝ)
    (π : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (paperPP γh ζ ξ).val M π [h] s = ξ * (paperIP γh ζ).val M π h s := by
  show -Real.logb 2 (([h].map fun h => (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val M π h s))).sum) = _
  rw [List.map_singleton, List.sum_singleton, Real.logb_rpow (by norm_num) (by norm_num), neg_neg]

/-- **On a one-state trajectory the EMPO paper's trajectory-specific power is `η P`**:
`−ld 2^(−η P) = η P` (Section 5.1 of the note).

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
  (implicit)
* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of `paperTP`
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `who`: the counted humans
* `s`: the state

The result is `T^E(s, []) = η P^E(s)`. -/
private theorem tforms_paperTP_nil (γh ζ ξ γr η : ℝ) (M : RoundModel n St Ar Ah Γ ℝ)
    (π : St → FinDist ℝ Ar) (who : List (Fin n)) (s : St) :
    (paperTP γh ζ ξ γr η).val M π who s [] = η * (paperPP γh ζ ξ).val M π who s := by
  show -Real.logb 2 (discSum γr ([(paperPP γh ζ ξ).val M π who s].map
    fun x => (2 : ℝ) ^ (-(η * x)))) = _
  rw [List.map_singleton, discSum_singleton, Real.logb_rpow (by norm_num) (by norm_num), neg_neg]

/-- **At a terminal state the EMPO paper's long-term power is `ρ T(s, [])`**: the law of the
trajectories is the point mass at `[]`, and `−ld 2^(−ρ T) = ρ T` (Section 5.1 of the note).

* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels
  (implicit)
* `γh`, `ζ`, `ξ`, `γr`, `η`, `ρ`: the parameters of `paperLP`
* `M`: the model of the Round domain over ℝ
* `π`: the robot's policy
* `who`: the counted humans
* `s`: the state (implicit)
* `hs`: `s` is terminal

The result is `L^E(s) = ρ T^E(s, [])`. -/
private theorem tforms_paperLP_terminal (γh ζ ξ γr η ρ : ℝ) (M : RoundModel n St Ar Ah Γ ℝ)
    (π : St → FinDist ℝ Ar) (who : List (Fin n)) {s : St} (hs : M.terminal s = true) :
    (paperLP γh ζ ξ γr η ρ).val M π who s = ρ * (paperTP γh ζ ξ γr η).val M π who s [] := by
  show -Real.logb 2 ((M.restLaw π M.joint s).expect
    fun rest => (2 : ℝ) ^ (-(ρ * (paperTP γh ζ ξ γr η).val M π who s rest))) = _
  rw [RoundModel.expect_restLaw_terminal M π _ hs, Real.logb_rpow (by norm_num) (by norm_num),
    neg_neg]

end TFormsTerminal

/-- **The EMPO paper's trajectory-specific and long-term power fail (T8a) and (L5a)** [proved:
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
  intro γh ζ ξ γr η ρ hR
  obtain ⟨-, -, -, -, hγr, -, -, hρ⟩ := hR
  have hA := twoStateA_adm ℝ
  have hAA := twoStateModel_prod_adm (twoStateA_wf ℝ) (twoStateA_wf ℝ)
  -- `P^E = 0` at the four states: one goal, which contains the state, so `I^E = ld 1^ζ = 0`
  have pA : ∀ x, (paperPP γh ζ ξ).val (twoStateA ℝ) unitPolicy [0] x = 0 := fun x => by
    rw [tforms_paperPP_single]
    show ξ * Real.logb 2 ([(paperC γh).val (twoStateA ℝ) unitPolicy 0 .both x ^ ζ].sum) = 0
    rw [paperC_target hA (List.mem_singleton.2 rfl) rfl]
    simp
  have pAA : ∀ x, (paperPP γh ζ ξ).val ((twoStateA ℝ).prod (twoStateA ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] x = 0 := fun x => by
    rw [tforms_paperPP_single]
    show ξ * Real.logb 2 ([(paperC γh).val ((twoStateA ℝ).prod (twoStateA ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 (.both, .both) x ^ ζ].sum) = 0
    rw [paperC_target hAA (twoStateModel_prod_mem_goals.2 (by decide)) rfl]
    simp
  -- so `T^E = −ld(1 + γ_r)` on both plays
  have tA : (paperTP γh ζ ξ γr η).val (twoStateA ℝ) unitPolicy [0] .s [.t] =
      -Real.logb 2 (1 + γr) := by
    show -Real.logb 2 (discSum γr ([(paperPP γh ζ ξ).val (twoStateA ℝ) unitPolicy [0] .s,
      (paperPP γh ζ ξ).val (twoStateA ℝ) unitPolicy [0] .t].map
        fun x => (2 : ℝ) ^ (-(η * x)))) = _
    rw [pA, pA]
    simp [discSum_cons, discSum_nil]
  have tAA : (paperTP γh ζ ξ γr η).val ((twoStateA ℝ).prod (twoStateA ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) [(.t, .t)] =
      -Real.logb 2 (1 + γr) := by
    show -Real.logb 2 (discSum γr ([(paperPP γh ζ ξ).val ((twoStateA ℝ).prod (twoStateA ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s),
      (paperPP γh ζ ξ).val ((twoStateA ℝ).prod (twoStateA ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.t, .t)].map
        fun x => (2 : ℝ) ^ (-(η * x)))) = _
    rw [pAA, pAA]
    simp [discSum_cons, discSum_nil]
  have hlog : 0 < Real.logb 2 (1 + γr) := Real.logb_pos (by norm_num) (by linarith)
  refine ⟨fun hT8 => ?_, fun hL5 => ?_⟩
  · have h := hT8 _ _ _ _ _ _ _ _ hA hA hAA.1 (twoStateModel_oneShotAt _)
      (twoStateModel_oneShotAt _) (twoStateModel_isPlay _) (twoStateModel_isPlay _)
    have hz : [(TwoStateSt.t, TwoStateSt.t)] = [TwoStateSt.t].zip [TwoStateSt.t] := rfl
    rw [← hz, tAA, tA] at h
    linarith
  · -- under `joint` the laws are point masses, so `L^E = ρ T^E` at both
    have h := hL5 _ _ _ _ _ _ hA hA hAA.1 (twoStateModel_oneShotAt _)
      (twoStateModel_oneShotAt _)
    have lA : (paperLP γh ζ ξ γr η ρ).val (twoStateA ℝ) unitPolicy [0] .s =
        ρ * -Real.logb 2 (1 + γr) := by
      show -Real.logb 2 (((twoStateA ℝ).restLaw unitPolicy (twoStateA ℝ).joint .s).expect
        fun rest => (2 : ℝ) ^ (-(ρ * (paperTP γh ζ ξ γr η).val (twoStateA ℝ) unitPolicy [0]
          .s rest))) = _
      rw [twoStateModel_restLaw_joint, FinDist.expect_pure, tA,
        Real.logb_rpow (by norm_num) (by norm_num), neg_neg]
    have lAA : (paperLP γh ζ ξ γr η ρ).val ((twoStateA ℝ).prod (twoStateA ℝ))
        (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s) =
        ρ * -Real.logb 2 (1 + γr) := by
      show -Real.logb 2 ((((twoStateA ℝ).prod (twoStateA ℝ)).restLaw
        (RoundModel.prodPolicy unitPolicy unitPolicy) ((twoStateA ℝ).prod (twoStateA ℝ)).joint
          (.s, .s)).expect fun rest => (2 : ℝ) ^ (-(ρ * (paperTP γh ζ ξ γr η).val
            ((twoStateA ℝ).prod (twoStateA ℝ)) (RoundModel.prodPolicy unitPolicy unitPolicy) [0]
              (.s, .s) rest))) = _
      rw [twoStateModel_prod_restLaw_joint, FinDist.expect_pure, tAA,
        Real.logb_rpow (by norm_num) (by norm_num), neg_neg]
    rw [lAA, lA] at h
    nlinarith [mul_pos hρ hlog]

/-- **The EMPO paper's trajectory-specific and long-term power satisfy (T8b) and (L5b)** [proved:
on a trajectory of one state `T = η P` and `L = ρ T`, and at a pair of terminal states the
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
  intro γh ζ ξ γr η ρ hR
  have hζ : ζ ≠ 0 := by have := hR.2.2.1; positivity
  -- (T8b): `T^E = η ξ ld k` at a terminal state, and the pair lies in `k₁ k₂` pair goals
  have key : ∀ {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
      (M₁ : RoundModel 1 St₁ Ar₁ Ah₁ Γ₁ ℝ) (π₁ : St₁ → FinDist ℝ Ar₁)
      (M₂ : RoundModel 1 St₂ Ar₂ Ah₂ Γ₂ ℝ) (π₂ : St₂ → FinDist ℝ Ar₂) (s₁ : St₁) (s₂ : St₂),
      Adm (roundDomain ℝ) M₁ π₁ → Adm (roundDomain ℝ) M₂ π₂ → roundDomain ℝ (M₁.prod M₂) →
      M₁.terminal s₁ = true → M₂.terminal s₂ = true →
      (paperTP γh ζ ξ γr η).val (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) [0] (s₁, s₂) []
        = (paperTP γh ζ ξ γr η).val M₁ π₁ [0] s₁ [] +
          (paperTP γh ζ ξ γr η).val M₂ π₂ [0] s₂ [] := by
    intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD hs₁ hs₂
    have hA : Adm (roundDomain ℝ) (M₁.prod M₂) (RoundModel.prodPolicy π₁ π₂) :=
      ⟨hD, RoundModel.prodPolicy_isPolicy hA₁.2 hA₂.2⟩
    have hs := RoundModel.prod_terminal_of_left M₁ M₂ s₂ hs₁
    have hk₁ : (M₁.goalCount 0 s₁ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (RoundModel.goalCount_pos hA₁.1 0 s₁).ne'
    have hk₂ : (M₂.goalCount 0 s₂ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (RoundModel.goalCount_pos hA₂.1 0 s₂).ne'
    rw [tforms_paperTP_nil, tforms_paperTP_nil, tforms_paperTP_nil, tforms_paperPP_single,
      tforms_paperPP_single, tforms_paperPP_single, tforms_paperIP_terminal hζ hA 0 hs,
      tforms_paperIP_terminal hζ hA₁ 0 hs₁, tforms_paperIP_terminal hζ hA₂ 0 hs₂,
      RoundModel.prod_goalCount, Nat.cast_mul, Real.logb_mul hk₁ hk₂]
    ring
  -- (L5b): `L^E = ρ T^E(s, [])` at a terminal state
  refine ⟨key, ?_⟩
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD hs₁ hs₂
  rw [tforms_paperLP_terminal _ _ _ _ _ _ _ _ _ (RoundModel.prod_terminal_of_left M₁ M₂ s₂ hs₁),
    tforms_paperLP_terminal _ _ _ _ _ _ _ _ _ hs₁, tforms_paperLP_terminal _ _ _ _ _ _ _ _ _ hs₂,
    key M₁ π₁ M₂ π₂ s₁ s₂ hA₁ hA₂ hD hs₁ hs₂]
  ring

/-- a constant factor on every entry comes out of the discounted sum:
`∑_u γ^u (x_u a) = (∑_u γ^u x_u) a`.

* `γ`: the discount factor
* `a`: the factor
* `xs`: the sequence

The result is `discSum γ (xs.map (· * a)) = discSum γ xs * a`. -/
private theorem prodStatic_discSum_mul (γ a : ℝ) (xs : List ℝ) :
    discSum γ (xs.map (· * a)) = discSum γ xs * a := by
  unfold discSum
  simp only [List.mapIdx_eq_zipIdx_map, List.zipIdx_map]
  rw [← List.sum_map_mul_right]
  simp [List.map_map, mul_assoc, Function.comp_def]

/-- the discounted sum of a non-empty sequence of positive entries, with a positive discount
factor, is positive.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `xs`: the sequence (implicit)
* `hne`: `xs` is not empty
* `hpos`: every entry of `xs` is positive

The result is `0 < discSum γ xs`. -/
private theorem prodStatic_discSum_pos {γ : ℝ} (hγ : 0 < γ) {xs : List ℝ} (hne : xs ≠ [])
    (hpos : ∀ x ∈ xs, 0 < x) : 0 < discSum γ xs := by
  unfold discSum
  refine List.sum_pos _ (fun y hy => ?_) (by simpa using hne)
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hy
  exact mul_pos (pow_pos hγ i) (hpos _ (List.getElem_mem hi))

/-- the expectation of a positive function under a probability is positive: some entry has a
positive weight, and every term is non-negative.

* `α`: the points (implicit)
* `d`: the probability, a finite law on `α` (implicit)
* `hd`: `d` is a probability (`IsProb`)
* `f`: the integrand (implicit)
* `hf`: `f` is positive everywhere

The result is `0 < d.expect f`. -/
private theorem prodStatic_expect_pos {α : Type} {d : FinDist ℝ α} (hd : d.IsProb) {f : α → ℝ}
    (hf : ∀ a, 0 < f a) : 0 < d.expect f := by
  obtain ⟨hnn, hm⟩ := hd
  have : ∃ p ∈ d.entries, 0 < p.2 := by
    by_contra hc
    push Not at hc
    have : d.mass ≤ 0 := by
      unfold FinDist.mass
      have := List.sum_le_sum (l := d.entries) (f := Prod.snd) (g := fun _ => (0 : ℝ))
        fun p hp => hc p hp
      simpa using this
    linarith
  obtain ⟨p, hp, hp0⟩ := this
  unfold FinDist.expect
  have hle := List.single_le_sum (l := d.entries.map fun q => q.2 • f q.1)
    (fun y hy => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
      exact smul_nonneg (hnn q hq) (hf _).le) _ (List.mem_map_of_mem hp)
  have := mul_pos hp0 (hf p.1)
  simp only [smul_eq_mul] at hle ⊢
  linarith

/-- `2^(−a (x + c)) = 2^(−a x) 2^(−a c)`.

* `a`: the weight in the exponent
* `x`: the value
* `c`: the raise

The result is that equation. -/
private theorem prodStatic_rpow_add (a x c : ℝ) :
    (2 : ℝ) ^ (-(a * (x + c))) = (2 : ℝ) ^ (-(a * x)) * (2 : ℝ) ^ (-(a * c)) := by
  rw [← Real.rpow_add two_pos]
  ring_nf

/-- **A static component in which every counted human lies in `k` goals raises the EMPO
paper's trajectory-specific power by `η ξ ld k`** (`notes/phase-a-ptl-findings.md`, Section 5.4):
along the trajectory `(s, t₂), (s₁, t₂), …` of the product, `P^E` is raised by `c = ξ ld k` at
every state (`prodStatic_paperPP`), so every term `γ_r^u 2^(−η P)` is multiplied by `2^(−η c)`,
and so is the discounted sum (positive, as `γ_r > 0`).  No play is asked of `rest`.

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `ξ`: the weight of individual power (implicit)
* `γr`: the robot's discount factor (implicit)
* `η`: the weight of present power (implicit)
* `hγ0`, `hγ1`: `0 < γh` and `γh < 1`
* `hζ`: `1 < ζ`
* `hγr`: `0 < γr`
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `M₁`: the first component, which moves (implicit)
* `π₁`: the robot's policy on the first component (implicit)
* `M₂`: the second component (implicit)
* `hA₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` satisfies the laws of the Round domain (`WF`)
* `who`: the counted humans (implicit)
* `hne`: `who` is not empty
* `t₂`: the state of the second component (implicit)
* `k`: the number of goals (implicit)
* `hk`: every counted human lies in `k` goals of `M₂` that contain `t₂` (`GoalCountIs`)
* `s`: the start state of the first component
* `rest`: the later states of the trajectory of the first component

The result is `T^E((s, t₂), rest × t₂) = T^E(s, rest) + η ξ log₂ k` for
`T^E = paperTP γh ζ ξ γr η`, in the product under `staticPolicy π₁` and in `M₁` under `π₁`. -/
private theorem prodStatic_paperTP {γh ζ ξ γr η : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1) (hζ : 1 < ζ)
    (hγr : 0 < γr) {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} (hA₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : M₂.WF)
    {who : List (Fin n)} (hne : who ≠ []) {t₂ : St₂} {k : ℕ} (hk : M₂.GoalCountIs who t₂ k)
    (s : St₁) (rest : List St₁) :
    (paperTP γh ζ ξ γr η).val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
        (rest.map fun x => (x, t₂)) =
      (paperTP γh ζ ξ γr η).val M₁ π₁ who s rest + η * (ξ * Real.logb 2 k) := by
  have hP := fun x => prodStatic_paperPP (ξ := ξ) hγ0 hγ1 hζ hA₁ hM₂ hne hk x
  show -Real.logb 2 (discSum γr ((ppSeq (paperPP γh ζ ξ) (M₁.prodStatic M₂)
      (RoundModel.staticPolicy π₁) who (s, t₂) (rest.map fun x => (x, t₂))).map
        fun x => (2 : ℝ) ^ (-(η * x)))) =
    -Real.logb 2 (discSum γr ((ppSeq (paperPP γh ζ ξ) M₁ π₁ who s rest).map
        fun x => (2 : ℝ) ^ (-(η * x)))) + _
  have e : (ppSeq (paperPP γh ζ ξ) (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
      (rest.map fun x => (x, t₂))).map (fun x => (2 : ℝ) ^ (-(η * x))) =
      ((ppSeq (paperPP γh ζ ξ) M₁ π₁ who s rest).map fun x => (2 : ℝ) ^ (-(η * x))).map
        (· * (2 : ℝ) ^ (-(η * (ξ * Real.logb 2 k)))) := by
    simp only [ppSeq, List.map_cons, List.map_map, Function.comp_def, hP, prodStatic_rpow_add]
  have hD : 0 < discSum γr ((ppSeq (paperPP γh ζ ξ) M₁ π₁ who s rest).map
      fun x => (2 : ℝ) ^ (-(η * x))) :=
    prodStatic_discSum_pos hγr (by simp [ppSeq]) (fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact Real.rpow_pos_of_pos two_pos _)
  rw [e, prodStatic_discSum_mul, Real.logb_mul hD.ne' (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **A static component in which every counted human lies in `k` goals raises the EMPO
paper's long-term power by `ρ η ξ ld k`** (`notes/phase-a-ptl-findings.md`, Section 5.4): the law
of the trajectories of the product from `(s, t₂)` is that of `M₁` from `s`, each state paired with
`t₂` (`prodStatic_restLaw_joint`); along each, `T^E` is raised by `η ξ ld k`
(`prodStatic_paperTP`), so `E 2^(−ρ T)` is multiplied by `2^(−ρ η ξ ld k)` (and is positive: the
law is a probability, `trajRestLaw_isProb`).

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `ξ`: the weight of individual power (implicit)
* `γr`: the robot's discount factor (implicit)
* `η`: the weight of present power (implicit)
* `ρ`: the weight of trajectory power (implicit)
* `hγ0`, `hγ1`: `0 < γh` and `γh < 1`
* `hζ`: `1 < ζ`
* `hγr`: `0 < γr`
* `n`: the number of humans, common to both components (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the states, actions and goal labels of
  the two components (implicit)
* `M₁`: the first component, which moves (implicit)
* `π₁`: the robot's policy on the first component (implicit)
* `M₂`: the second component (implicit)
* `hA₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` satisfies the laws of the Round domain (`WF`)
* `who`: the counted humans (implicit)
* `hne`: `who` is not empty
* `t₂`: the state of the second component (implicit)
* `k`: the number of goals (implicit)
* `hk`: every counted human lies in `k` goals of `M₂` that contain `t₂` (`GoalCountIs`)
* `s`: the state of the first component

The result is `L^E(s, t₂) = L^E(s) + ρ η ξ log₂ k` for `L^E = paperLP γh ζ ξ γr η ρ`, in the
product under `staticPolicy π₁` and in `M₁` under `π₁`. -/
private theorem prodStatic_paperLP {γh ζ ξ γr η ρ : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1)
    (hζ : 1 < ζ) (hγr : 0 < γr) {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} (hA₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : M₂.WF)
    {who : List (Fin n)} (hne : who ≠ []) {t₂ : St₂} {k : ℕ} (hk : M₂.GoalCountIs who t₂ k)
    (s : St₁) :
    (paperLP γh ζ ξ γr η ρ).val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂) =
      (paperLP γh ζ ξ γr η ρ).val M₁ π₁ who s + ρ * (η * (ξ * Real.logb 2 k)) := by
  show -Real.logb 2 (((M₁.prodStatic M₂).restLaw (RoundModel.staticPolicy π₁)
      (M₁.prodStatic M₂).joint (s, t₂)).expect fun rest => (2 : ℝ) ^ (-(ρ *
        (paperTP γh ζ ξ γr η).val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
          rest))) =
    -Real.logb 2 ((M₁.restLaw π₁ M₁.joint s).expect fun rest => (2 : ℝ) ^ (-(ρ *
        (paperTP γh ζ ξ γr η).val M₁ π₁ who s rest))) + _
  rw [prodStatic_restLaw_joint, FinDist.expect_map]
  simp only [prodStatic_paperTP hγ0 hγ1 hζ hγr hA₁ hM₂ hne hk, prodStatic_rpow_add,
    FinDist.expect_mul_const]
  have hE : 0 < (M₁.restLaw π₁ M₁.joint s).expect fun rest => (2 : ℝ) ^ (-(ρ *
      (paperTP γh ζ ξ γr η).val M₁ π₁ who s rest)) :=
    prodStatic_expect_pos (RoundModel.trajRestLaw_isProb hA₁.1 hA₁.2 hA₁.1.joint_joint s)
      fun _ => Real.rpow_pos_of_pos two_pos _
  rw [Real.logb_mul hE.ne' (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **the EMPO paper's aggregate at a state of a static model with one counted human**:
`P^E = ξ ld k`, `k` the number of the goals that contain the state (`sumForm_sum_static`: the
goals that contain it have capability 1, the others 0).

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `ξ`: the weight of individual power (implicit)
* `hγ0`, `hγ1`: `0 < γh` and `γh < 1`
* `hζ`: `1 < ζ`
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the human's actions, the goal labels
  (implicit)
* `M`: the model, with one human (implicit)
* `π`: the robot's policy (implicit)
* `hA`: `(M, π)` is an admissible pair of the Round domain
* `hst`: `M` is static (`IsStatic`)
* `t`: the state

The result is `(paperPP γh ζ ξ).val M π [0] t = ξ * log₂ (M.goalCount 0 t)`. -/
private theorem prodStatic_paperPP_static {γh ζ ξ : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1)
    (hζ : 1 < ζ) {St Ar Ah Γ : Type} {M : RoundModel 1 St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hA : Adm (roundDomain ℝ) M π) (hst : M.IsStatic) (t : St) :
    (paperPP γh ζ ξ).val M π [0] t = ξ * Real.logb 2 (M.goalCount 0 t) := by
  obtain ⟨-, h2, h3, -, -, -⟩ := PaperCSatisfies γh hγ0 hγ1
  have h0 : (0 : ℝ) ^ ζ = 0 := Real.zero_rpow (by linarith)
  have hI := sumForm_sum_static (φ := fun x : ℝ => x ^ ζ) h2 h3 h0 hA hst 0 t
  show -Real.logb 2 ([(2 : ℝ) ^ (-(ξ * Real.logb 2 (((M.goals 0).map fun g =>
      (paperC γh).val M π 0 g t ^ ζ).sum)))].sum) = _
  rw [hI, Real.one_rpow, mul_one, List.sum_singleton, Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **the EMPO paper's trajectory-specific power on the one-state trajectory of a static model
with one counted human**: `T^E = η P^E = η ξ ld k` (`prodStatic_paperPP_static`).

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `ξ`: the weight of individual power (implicit)
* `γr`: the robot's discount factor (implicit)
* `η`: the weight of present power (implicit)
* `hγ0`, `hγ1`: `0 < γh` and `γh < 1`
* `hζ`: `1 < ζ`
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the human's actions, the goal labels
  (implicit)
* `M`: the model, with one human (implicit)
* `π`: the robot's policy (implicit)
* `hA`: `(M, π)` is an admissible pair of the Round domain
* `hst`: `M` is static (`IsStatic`)
* `t`: the state

The result is `(paperTP γh ζ ξ γr η).val M π [0] t [] = η * (ξ * log₂ (M.goalCount 0 t))`. -/
private theorem prodStatic_paperTP_static {γh ζ ξ γr η : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1)
    (hζ : 1 < ζ) {St Ar Ah Γ : Type} {M : RoundModel 1 St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hA : Adm (roundDomain ℝ) M π) (hst : M.IsStatic) (t : St) :
    (paperTP γh ζ ξ γr η).val M π [0] t [] = η * (ξ * Real.logb 2 (M.goalCount 0 t)) := by
  show -Real.logb 2 (discSum γr [(2 : ℝ) ^ (-(η * (paperPP γh ζ ξ).val M π [0] t))]) = _
  rw [prodStatic_paperPP_static hγ0 hγ1 hζ hA hst t]
  simp only [discSum, List.mapIdx_cons, List.mapIdx_nil, pow_zero, one_mul, List.sum_singleton]
  rw [Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **the EMPO paper's long-term power at a state of a static model with one counted human**:
the law of the trajectories there is the point mass at `[]` (`trajRestLaw_terminal`), so
`L^E = ρ T^E = ρ η ξ ld k` (`prodStatic_paperTP_static`).

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `ξ`: the weight of individual power (implicit)
* `γr`: the robot's discount factor (implicit)
* `η`: the weight of present power (implicit)
* `ρ`: the weight of trajectory power (implicit)
* `hγ0`, `hγ1`: `0 < γh` and `γh < 1`
* `hζ`: `1 < ζ`
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the human's actions, the goal labels
  (implicit)
* `M`: the model, with one human (implicit)
* `π`: the robot's policy (implicit)
* `hA`: `(M, π)` is an admissible pair of the Round domain
* `hst`: `M` is static (`IsStatic`)
* `t`: the state

The result is `(paperLP γh ζ ξ γr η ρ).val M π [0] t = ρ * (η * (ξ * log₂ (M.goalCount 0 t)))`.
-/
private theorem prodStatic_paperLP_static {γh ζ ξ γr η ρ : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1)
    (hζ : 1 < ζ) {St Ar Ah Γ : Type} {M : RoundModel 1 St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hA : Adm (roundDomain ℝ) M π) (hst : M.IsStatic) (t : St) :
    (paperLP γh ζ ξ γr η ρ).val M π [0] t = ρ * (η * (ξ * Real.logb 2 (M.goalCount 0 t))) := by
  show -Real.logb 2 ((M.restLaw π M.joint t).expect fun rest => (2 : ℝ) ^ (-(ρ *
      (paperTP γh ζ ξ γr η).val M π [0] t rest))) = _
  rw [RoundModel.trajRestLaw_terminal (hst t), FinDist.expect_pure,
    prodStatic_paperTP_static hγ0 hγ1 hζ hA hst t, Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **The EMPO paper's trajectory-specific and long-term power satisfy the corrected forms
(T8-S), (L4-S), (L4-SC) and (L5-S)** [proved in Lean]: along a play of a product with a static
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
  rintro γh ζ ξ γr η ρ ⟨hγ0, hγ1, hζ, -, hγr, -, -, -⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ t₂ rest₁ hA₁ hA₂ hst _ _
    rw [prodStatic_paperTP (k := M₂.goalCount 0 t₂) hγ0 hγ1 hζ hγr hA₁ hA₂.1
      (List.cons_ne_nil _ _) (fun h hh => by rw [List.mem_singleton.1 hh]) s₁ rest₁,
      prodStatic_paperTP_static hγ0 hγ1 hζ hA₂ hst t₂]
  · intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s s' t₂ k hA₁ hM₂ _ _ _ hne hk hlt
    rw [prodStatic_paperLP hγ0 hγ1 hζ hγr hA₁ hM₂ hne hk s,
      prodStatic_paperLP hγ0 hγ1 hζ hγr hA₁ hM₂ hne hk s']
    linarith
  · intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s t₂ n' St₁' Ar₁' Ah₁' Γ₁' St₂' Ar₂' Ah₂'
      Γ₂' M₁' π₁' M₂' who' s' t₂' k hA₁ hM₂ _ _ _ hne hA₁' hM₂' _ _ _ hne' _ hk hk'
    rw [prodStatic_paperLP hγ0 hγ1 hζ hγr hA₁ hM₂ hne hk s,
      prodStatic_paperLP hγ0 hγ1 hζ hγr hA₁' hM₂' hne' hk' s']
    ring
  · intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ t₂ hA₁ hA₂ hst _
    rw [prodStatic_paperLP (k := M₂.goalCount 0 t₂) hγ0 hγ1 hζ hγr hA₁ hA₂.1
      (List.cons_ne_nil _ _) (fun h hh => by rw [List.mem_singleton.1 hh]) s₁,
      prodStatic_paperLP_static hγ0 hγ1 hζ hA₂ hst t₂]

/-- **The EMPO paper's long-term power fails (L2b)** [proved in Lean as `paperL2bFails`;
`notes/phase-a-ptl-findings.md`, Section 5.6]: a branch of probability `ε` with many humans of
power `0` moves `E 2^(−ρT)` by an unbounded amount, and the models `M(n, k, ε)` (`l2bModel`)
realise such laws.

The claim has no parameters; inside it, for all parameters in the paper's ranges (`PaperRange`),
its conclusion is that `paperLP` fails (L2b) with `paperTP` on the Round domain over ℝ. -/
def PaperL2bFails : Prop :=
  ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
    ¬ AxiomL2b (paperTP γh ζ ξ γr η) (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ)

/-! The EMPO paper's objects in the models `M(n, k, ε)` (step W17 of
`notes/phase-a-ptl-findings.md`, Section 5.6), for `paperL2bFails`. -/

/-- **The EMPO paper's individual power in `M(n, k, ε)`**: for `0 ≤ ε ≤ 1` and `ζ ≠ 0`, every
human has the power `ld(k + 1)` at `r` and `a` (all `k + 1` goals contain the state, so every
capability is 1, `paperC_target`) and `ld 1 = 0` at `b` (terminal, in the goal `{r, a, b}` only;
`paperC_terminal`, `0^ζ = 0`).

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `hζ`: `ζ ≠ 0`
* `n`, `k`: the parameters of the model (implicit)
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`
* `h`: the human
* `x`: the state

The result is `I^E_h(x) = ld (if x = b then 1 else k + 1)` in `l2bModel ℝ n k ε` under
`unitPolicy`. -/
private theorem l2bPaperIP {γh ζ : ℝ} (hζ : ζ ≠ 0) {n k : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (h : Fin (n + 1)) (x : L2bState) :
    (paperIP γh ζ).val (l2bModel ℝ n k ε) unitPolicy h x =
      Real.logb 2 (if x = .b then 1 else (k : ℝ) + 1) := by
  have hA := l2bModel_adm (K := ℝ) (n := n) (k := k) hε0 hε1
  show Real.logb 2 (((l2bModel ℝ n k ε).goals h).map fun g =>
    ((paperC γh).val (l2bModel ℝ n k ε) unitPolicy h g x) ^ ζ).sum = _
  have hC : ∀ g ∈ (l2bModel ℝ n k ε).goals h,
      ((paperC γh).val (l2bModel ℝ n k ε) unitPolicy h g x) ^ ζ =
        if l2bTarget g x then 1 else 0 := by
    intro g hg
    cases ht : l2bTarget g x
    · have hb : x = .b := by cases g <;> cases x <;> simp_all [l2bTarget]
      subst hb
      rw [paperC_terminal rfl ht, Real.zero_rpow hζ]
      rfl
    · rw [paperC_target hA hg ht, Real.one_rpow]
      rfl
  rw [List.map_congr_left hC]
  show Real.logb 2 ((none :: (List.finRange k).map some).map fun g =>
    if l2bTarget g x then (1 : ℝ) else 0).sum = _
  have hs : ((fun g => if l2bTarget g x then (1 : ℝ) else 0) ∘ some : Fin k → ℝ) =
      fun _ => if x = .b then 0 else 1 := by
    funext i
    cases x <;> simp [l2bTarget]
  rw [List.map_cons, List.sum_cons, List.map_map, hs, List.map_const', List.sum_replicate,
    List.length_finRange, nsmul_eq_mul]
  cases x <;> simp [l2bTarget, add_comm]

/-- **The EMPO paper's aggregate in `M(n, k, ε)`** with all `n + 1` humans counted: the powers
are the same for every human (`l2bPaperIP`), so `P^E = −ld((n + 1) 2^(−ξ I^E)) =
ξ I^E − ld(n + 1)`: `ξ ld(k + 1) − ld(n + 1)` at `r` and `a`, `−ld(n + 1)` at `b`.

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `ξ`: the weight of individual power (implicit)
* `hζ`: `ζ ≠ 0`
* `n`, `k`: the parameters of the model (implicit)
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`
* `x`: the state

The result is `P^E(x) = ξ ld (if x = b then 1 else k + 1) − ld(n + 1)` in `l2bModel ℝ n k ε`
under `unitPolicy`, with `who = List.finRange (n + 1)`. -/
private theorem l2bPaperPP {γh ζ ξ : ℝ} (hζ : ζ ≠ 0) {n k : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x : L2bState) :
    (paperPP γh ζ ξ).val (l2bModel ℝ n k ε) unitPolicy (List.finRange (n + 1)) x =
      ξ * Real.logb 2 (if x = .b then 1 else (k : ℝ) + 1) - Real.logb 2 ((n : ℝ) + 1) := by
  show -Real.logb 2 (((List.finRange (n + 1)).map fun h =>
    (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val (l2bModel ℝ n k ε) unitPolicy h x))).sum) = _
  simp only [l2bPaperIP hζ hε0 hε1]
  rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul,
    Real.logb_mul (by positivity) (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow two_pos (by norm_num)]
  push_cast
  ring

/-- **The EMPO paper's trajectory-specific power on the plays `r, [x]` of `M(n, k, ε)`**:
`T^E(r, [x]) = −ld(2^(−η P^E(r)) + γ_r 2^(−η P^E(x)))`, with all `n + 1` humans counted.

* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of `paperTP`
* `n`, `k`, `ε`: the parameters of the model
* `x`: the second state of the trajectory

The result is that equation, in `l2bModel ℝ n k ε` under `unitPolicy`. -/
private theorem l2bPaperTP (γh ζ ξ γr η : ℝ) (n k : ℕ) (ε : ℝ) (x : L2bState) :
    (paperTP γh ζ ξ γr η).val (l2bModel ℝ n k ε) unitPolicy (List.finRange (n + 1)) .r [x] =
      -Real.logb 2 ((2 : ℝ) ^ (-(η * (paperPP γh ζ ξ).val (l2bModel ℝ n k ε) unitPolicy
          (List.finRange (n + 1)) .r)) +
        γr * (2 : ℝ) ^ (-(η * (paperPP γh ζ ξ).val (l2bModel ℝ n k ε) unitPolicy
          (List.finRange (n + 1)) x))) := by
  show -Real.logb 2 (discSum γr ([(paperPP γh ζ ξ).val (l2bModel ℝ n k ε) unitPolicy
      (List.finRange (n + 1)) .r, (paperPP γh ζ ξ).val (l2bModel ℝ n k ε) unitPolicy
      (List.finRange (n + 1)) x].map fun x => (2 : ℝ) ^ (-(η * x)))) = _
  simp [discSum]

/-- **The two atoms of the law of `T^E` at `r` in `M(n, k, ε)`** (Section 5.6 of the note): with
`p = ξ ld(k + 1) − ld(n + 1)` the aggregate at `r` and `a` (`l2bPaperPP`), the main atom is
`X = T^E(r, [a]) = −ld((1 + γ_r) 2^(−ηp)) = −ld(1 + γ_r) + ηp`, and the far atom
`Y = T^E(r, [b]) ≤ −ld(γ_r 2^(η ld(n + 1))) = −ld γ_r − η ld(n + 1)`.

* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of `paperTP` (implicit)
* `hζ`: `ζ ≠ 0`
* `hγr`: `0 < γr`
* `n`, `k`: the parameters of the model (implicit)
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`

The result is the conjunction of the equation for `X` and the bound for `Y`, in
`l2bModel ℝ n k ε` under `unitPolicy` with `who = List.finRange (n + 1)`. -/
private theorem l2bPaperXY {γh ζ ξ γr η : ℝ} (hζ : ζ ≠ 0) (hγr : 0 < γr) {n k : ℕ} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (paperTP γh ζ ξ γr η).val (l2bModel ℝ n k ε) unitPolicy (List.finRange (n + 1)) .r [.a] =
        -Real.logb 2 (1 + γr) +
          η * (ξ * Real.logb 2 ((k : ℝ) + 1) - Real.logb 2 ((n : ℝ) + 1)) ∧
      (paperTP γh ζ ξ γr η).val (l2bModel ℝ n k ε) unitPolicy (List.finRange (n + 1)) .r [.b] ≤
        -Real.logb 2 γr - η * Real.logb 2 ((n : ℝ) + 1) := by
  have hP := l2bPaperPP (γh := γh) (ξ := ξ) (n := n) (k := k) hζ hε0 hε1
  rw [l2bPaperTP, l2bPaperTP, hP, hP, hP]
  simp only [reduceCtorEq, ↓reduceIte, Real.logb_one, mul_zero, zero_sub]
  set p := ξ * Real.logb 2 ((k : ℝ) + 1) - Real.logb 2 ((n : ℝ) + 1)
  have he : ∀ z : ℝ, 0 < (2 : ℝ) ^ z := fun z => Real.rpow_pos_of_pos two_pos z
  constructor
  · rw [show (2 : ℝ) ^ (-(η * p)) + γr * (2 : ℝ) ^ (-(η * p)) = (1 + γr) * (2 : ℝ) ^ (-(η * p))
      by ring, Real.logb_mul (by linarith) (he _).ne', Real.logb_rpow two_pos (by norm_num)]
    ring
  · have hle : γr * (2 : ℝ) ^ (-(η * -Real.logb 2 ((n : ℝ) + 1))) ≤
        (2 : ℝ) ^ (-(η * p)) + γr * (2 : ℝ) ^ (-(η * -Real.logb 2 ((n : ℝ) + 1))) := by
      linarith [he (-(η * p))]
    have := Real.logb_le_logb_of_le one_lt_two (mul_pos hγr (he _)) hle
    rw [Real.logb_mul hγr.ne' (he _).ne', Real.logb_rpow two_pos (by norm_num)] at this
    linarith

/-- **The EMPO paper's `T` realises far atoms below `δ_τ₀`**, `τ₀ = −ld(1 + γ_r)` (Section 5.6
of the note), for every `L`: `δ_τ₀` is the law at `r` in `M(0, 0, 0)` (`X = τ₀`), and for
`δ > 0` the mass `ε = min(δ, 1/2)` and, for every bound `B`, the counts of `l2b_counts` (with
`δ/η`) give `|X − τ₀| = η|p| < δ` and `Y ≤ −ld γ_r − η ld(n + 1) ≤ B` (`l2bPaperXY`).

* `γh`, `ζ`, `ξ`, `γr`, `η`, `ρ`: the paper's parameters (implicit)
* `hR`: `PaperRange γh ζ ξ γr η ρ`
* `L`: the object of long-term aggregate power on the Round domain over ℝ

The result is the conjunction: `LPAt (paperTP γh ζ ξ γr η) L (roundDomain ℝ) δ_τ₀ v₀` with `v₀`
the value of `L` at `r` in `M(0, 0, 0)`, and `FarAtomsBelow (paperTP γh ζ ξ γr η) L
(roundDomain ℝ) τ₀`. -/
private theorem l2bPaperFar {γh ζ ξ γr η ρ : ℝ} (hR : PaperRange γh ζ ξ γr η ρ)
    (L : RoundLPObject ℝ) :
    LPAt (paperTP γh ζ ξ γr η) L (roundDomain ℝ) (Finsupp.single (-Real.logb 2 (1 + γr)) 1)
        (L.val (l2bModel ℝ 0 0 0) unitPolicy (List.finRange 1) .r) ∧
      FarAtomsBelow (paperTP γh ζ ξ γr η) L (roundDomain ℝ) (-Real.logb 2 (1 + γr)) := by
  obtain ⟨-, -, hζ1, hξ, hγr, -, hη, -⟩ := hR
  have hζ : ζ ≠ 0 := by positivity
  constructor
  · have h := l2bModel_lpAt (paperTP γh ζ ξ γr η) L 0 0 (le_refl (0 : ℝ)) zero_le_one
    rw [(l2bPaperXY (n := 0) (k := 0) hζ hγr (le_refl 0) zero_le_one).1] at h
    simpa using h
  · intro δ hδ
    refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_left _ _,
      (min_le_right _ _).trans (by norm_num), fun B => ?_⟩
    obtain ⟨n, k, hnk, hB⟩ := l2b_counts hξ (div_pos hδ hη) ((-Real.logb 2 γr - B) / η)
    have hε0 : (0 : ℝ) ≤ min δ (1 / 2) := (lt_min hδ (by norm_num)).le
    have hε1 : min δ (1 / 2) ≤ (1 : ℝ) := (min_le_right _ _).trans (by norm_num)
    obtain ⟨hX, hY⟩ := l2bPaperXY (γh := γh) (ξ := ξ) (η := η) (n := n) (k := k) hζ hγr hε0 hε1
    have hlp := l2bModel_lpAt (paperTP γh ζ ξ γr η) L n k hε0 hε1
    rw [add_comm] at hlp
    refine ⟨_, _, _, ?_, ?_, hlp⟩
    · rw [hX, add_sub_cancel_left, abs_mul, abs_of_pos hη]
      rw [abs_sub_comm] at hnk
      calc η * |ξ * Real.logb 2 ((k : ℝ) + 1) - Real.logb 2 ((n : ℝ) + 1)| < η * (δ / η) :=
            mul_lt_mul_of_pos_left hnk hη
        _ = δ := by field_simp
    · rw [div_le_iff₀ hη] at hB
      linarith

/-- **The EMPO paper's long-term power has the third form of Proposition 6** with `λ = 1`, on
realised pairs: `L^E = −ld E 2^(−ρ T^E)`, and the expectation over the trajectories is that
over the law of `T^E` (`FinDist.expect_toFinsupp`, `FinDist.expect_map`).

* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of `paperTP`
* `ρ`: the weight of trajectory power (implicit)
* `hρ`: `0 < ρ`

The result is `LPThirdForm (paperTP γh ζ ξ γr η) (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ)`. -/
private theorem l2bPaperThird (γh ζ ξ γr η : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    LPThirdForm (paperTP γh ζ ξ γr η) (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ) := by
  refine ⟨1, ρ, one_ne_zero, hρ, ?_⟩
  rintro ℓ v ⟨n, St, Ar, Ah, Γ, M, π, who, s, -, -, -, hℓ, rfl⟩
  rw [← hℓ]
  beta_reduce
  rw [one_mul]
  show -Real.logb 2 ((M.restLaw π M.joint s).expect fun rest =>
    (2 : ℝ) ^ (-(ρ * (paperTP γh ζ ξ γr η).val M π who s rest))) = _
  rw [valueLaw, show ∀ μ : Meas ℝ ℝ, (μ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))) =
    Meas.expect μ fun x => (2 : ℝ) ^ (-(ρ * x)) from fun _ => rfl, FinDist.expect_toFinsupp,
    FinDist.expect_map]

/-- **With the EMPO paper's `T`, (L2b) excludes the first and the third form of Proposition 6**
(ruling 112; `notes/phase-a-ptl-findings.md`, Section 5.6; proved): on the Round domain over ℝ
the models `M(n, k, ε)` (`l2bModel`) realise far atoms below `δ_τ₀`, `τ₀ = −ld(1 + γ_r)`
(`l2bPaperFar`), and `FindingL2bForms` applies, for every `L`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `γr`: the robot's discount factor
* `η`: the weight of present power
* `ρ`: the weight of trajectory power; the unnamed hypothesis after it is
  `PaperRange γh ζ ξ γr η ρ`
* `L`: the object of long-term aggregate power on the Round domain over ℝ; the unnamed
  hypothesis after it is that `L` has the first or the third form against `paperTP`

The result is that `L` and `paperTP γh ζ ξ γr η` fail (L2b) on the Round domain over ℝ. -/
theorem PaperTL2bForms :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ → ∀ L : RoundLPObject ℝ,
      LPFirstForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∨
        LPThirdForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ) →
      ¬ AxiomL2b (paperTP γh ζ ξ γr η) L (roundDomain ℝ) := by
  intro γh ζ ξ γr η ρ hR L
  obtain ⟨h₀, hfar⟩ := l2bPaperFar hR L
  exact (FindingL2bForms _ _ _ _ _ h₀).1 hfar

/-! The EMPO paper's objects in the models `M(n, k, j, ε)` (`l2bAboveModel`; step W17 of
`notes/phase-a-ptl-findings.md`, Section 5.6, far atoms above), for `PaperTL2bFormsAbove`. -/

/-- **The EMPO paper's individual power in `M(n, k, j, ε)`**: for `0 ≤ ε ≤ 1` and `ζ ≠ 0`, every
human has the power `ld(1 + k + j)` at `r`, `ld(1 + k)` at `a` and `ld(1 + j)` at `b`: the
capability is 1 for the goals that contain the state (`paperC_target`) and 0 for the others at
the terminal states (`paperC_terminal`); the goals are counted by `l2bAbove_count`.

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `hζ`: `ζ ≠ 0`
* `n`, `k`, `j`: the parameters of the model (implicit)
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`
* `h`: the human
* `x`: the state

The result is `I^E_h(x) = ld (1 + ((k if x ≠ b) + (j if x ≠ a)))` in `l2bAboveModel ℝ n k j ε`
under `unitPolicy`. -/
private theorem l2bAbovePaperIP {γh ζ : ℝ} (hζ : ζ ≠ 0) {n k j : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (h : Fin (n + 1)) (x : L2bState) :
    (paperIP γh ζ).val (l2bAboveModel ℝ n k j ε) unitPolicy h x =
      Real.logb 2 (1 + ((if x = .b then 0 else (k : ℝ)) + (if x = .a then 0 else (j : ℝ)))) := by
  have hA := l2bAboveModel_adm (K := ℝ) (n := n) (k := k) (j := j) hε0 hε1
  show Real.logb 2 (((l2bAboveModel ℝ n k j ε).goals h).map fun g =>
    ((paperC γh).val (l2bAboveModel ℝ n k j ε) unitPolicy h g x) ^ ζ).sum = _
  have hC : ∀ g ∈ (l2bAboveModel ℝ n k j ε).goals h,
      ((paperC γh).val (l2bAboveModel ℝ n k j ε) unitPolicy h g x) ^ ζ =
        if l2bAboveTarget k g x then 1 else 0 := by
    intro g hg
    cases ht : l2bAboveTarget k g x
    · have hx : (l2bAboveModel ℝ n k j ε).terminal x = true := by
        cases g with
        | none => simp [l2bAboveTarget] at ht
        | some i => cases x <;> simp_all [l2bAboveTarget] <;> rfl
      rw [paperC_terminal hx ht, Real.zero_rpow hζ]
      rfl
    · rw [paperC_target hA hg ht, Real.one_rpow]
      rfl
  rw [List.map_congr_left hC]
  show Real.logb 2 ((none :: (List.finRange (k + j)).map some).map fun g =>
    if l2bAboveTarget k g x then (1 : ℝ) else 0).sum = _
  rw [List.map_cons, List.sum_cons, List.map_map]
  simp only [Function.comp_def]
  rw [l2bAbove_count]
  simp [l2bAboveTarget]

/-- **The EMPO paper's aggregate in `M(n, k, j, ε)`** with all `n + 1` humans counted: the powers
are the same for every human (`l2bAbovePaperIP`), so `P^E = ξ I^E − ld(n + 1)`.

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `ξ`: the weight of individual power (implicit)
* `hζ`: `ζ ≠ 0`
* `n`, `k`, `j`: the parameters of the model (implicit)
* `ε`: the probability of the far branch (implicit)
* `hε0`: `0 ≤ ε`
* `hε1`: `ε ≤ 1`
* `x`: the state

The result is `P^E(x) = ξ ld (1 + ((k if x ≠ b) + (j if x ≠ a))) − ld(n + 1)` in
`l2bAboveModel ℝ n k j ε` under `unitPolicy`, with `who = List.finRange (n + 1)`. -/
private theorem l2bAbovePaperPP {γh ζ ξ : ℝ} (hζ : ζ ≠ 0) {n k j : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (x : L2bState) :
    (paperPP γh ζ ξ).val (l2bAboveModel ℝ n k j ε) unitPolicy (List.finRange (n + 1)) x =
      ξ * Real.logb 2 (1 + ((if x = .b then 0 else (k : ℝ)) + (if x = .a then 0 else (j : ℝ))))
        - Real.logb 2 ((n : ℝ) + 1) := by
  show -Real.logb 2 (((List.finRange (n + 1)).map fun h =>
    (2 : ℝ) ^ (-(ξ * (paperIP γh ζ).val (l2bAboveModel ℝ n k j ε) unitPolicy h x))).sum) = _
  simp only [l2bAbovePaperIP hζ hε0 hε1]
  rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul,
    Real.logb_mul (by positivity) (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_rpow two_pos (by norm_num)]
  push_cast
  ring

/-- **The EMPO paper's trajectory-specific power on the plays `r, [x]` of `M(n, k, j, ε)`**:
`T^E(r, [x]) = −ld(2^(−η P^E(r)) + γ_r 2^(−η P^E(x)))`, with all `n + 1` humans counted.

* `γh`, `ζ`, `ξ`, `γr`, `η`: the parameters of `paperTP`
* `n`, `k`, `j`, `ε`: the parameters of the model
* `x`: the second state of the trajectory

The result is that equation, in `l2bAboveModel ℝ n k j ε` under `unitPolicy`. -/
private theorem l2bAbovePaperTP (γh ζ ξ γr η : ℝ) (n k j : ℕ) (ε : ℝ) (x : L2bState) :
    (paperTP γh ζ ξ γr η).val (l2bAboveModel ℝ n k j ε) unitPolicy (List.finRange (n + 1)) .r
        [x] =
      -Real.logb 2 ((2 : ℝ) ^ (-(η * (paperPP γh ζ ξ).val (l2bAboveModel ℝ n k j ε) unitPolicy
          (List.finRange (n + 1)) .r)) +
        γr * (2 : ℝ) ^ (-(η * (paperPP γh ζ ξ).val (l2bAboveModel ℝ n k j ε) unitPolicy
          (List.finRange (n + 1)) x))) := by
  show -Real.logb 2 (discSum γr ([(paperPP γh ζ ξ).val (l2bAboveModel ℝ n k j ε) unitPolicy
      (List.finRange (n + 1)) .r, (paperPP γh ζ ξ).val (l2bAboveModel ℝ n k j ε) unitPolicy
      (List.finRange (n + 1)) x].map fun x => (2 : ℝ) ^ (-(η * x)))) = _
  simp [discSum]

/-- **The EMPO paper's `T` realises far atoms above `δ_τ₀`**, `τ₀ = −ld(1 + γ_r)`, for every `L`.
With `p_x = P^E(x)` in `M(n, k, j, ε)`, the main atom is `X = −ld(2^(−η p_r) + w)`,
`w = γ_r 2^(−η p_a)`, and the far atom `Y = −ld(2^(−η p_r) + γ_r 2^(−η p_b)) ≥ τ₀ + η p_b`, as
`p_r ≥ p_b`. For `δ > 0` take `ε = min(δ, 1/2)`; the counts with an offset (`l2bAbove_counts`)
give `n`, `k` with `|ld w − ld(1 + γ_r)| = |η p_a + ld(1 + 1/γ_r)| < δ/2`; then for every bound
`B` the number `j` of goals `{r, b}` is taken so large that `η p_b ≥ B − τ₀` and
`2^(−η p_b) ≤ w (2^(δ/2) − 1)`, so `ld w ≤ −X ≤ ld w + δ/2` and `|X − τ₀| < δ`, `B ≤ Y`.

* `γh`, `ζ`, `ξ`, `γr`, `η`, `ρ`: the paper's parameters (implicit)
* `hR`: `PaperRange γh ζ ξ γr η ρ`
* `L`: the object of long-term aggregate power on the Round domain over ℝ

The result is `FarAtomsAbove (paperTP γh ζ ξ γr η) L (roundDomain ℝ) τ₀`. -/
private theorem l2bAbovePaperFar {γh ζ ξ γr η ρ : ℝ} (hR : PaperRange γh ζ ξ γr η ρ)
    (L : RoundLPObject ℝ) :
    FarAtomsAbove (paperTP γh ζ ξ γr η) L (roundDomain ℝ) (-Real.logb 2 (1 + γr)) := by
  obtain ⟨-, -, hζ1, hξ, hγr, -, hη, -⟩ := hR
  have hζ : ζ ≠ 0 := by positivity
  have he : ∀ z : ℝ, 0 < (2 : ℝ) ^ z := fun z => Real.rpow_pos_of_pos two_pos z
  intro δ hδ
  have hε0 : (0 : ℝ) ≤ min δ (1 / 2) := (lt_min hδ (by norm_num)).le
  have hε1 : min δ (1 / 2) ≤ (1 : ℝ) := (min_le_right _ _).trans (by norm_num)
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_left _ _, hε1, fun B => ?_⟩
  -- the main atom: `η P(a)` within `δ / 2` of `−ld(1 + 1/γ_r)`
  obtain ⟨n, k, hnk⟩ := l2bAbove_counts hξ (div_pos hδ (mul_pos two_pos hη))
    (Real.logb 2 (1 + 1 / γr) / η)
  set pa := ξ * Real.logb 2 (1 + (k : ℝ)) - Real.logb 2 ((n : ℝ) + 1) with hpa
  set w := γr * (2 : ℝ) ^ (-(η * pa)) with hw
  have hw0 : 0 < w := mul_pos hγr (he _)
  have hlw : |Real.logb 2 w - Real.logb 2 (1 + γr)| < δ / 2 := by
    have e1 : Real.logb 2 w = Real.logb 2 γr - η * pa := by
      rw [hw, Real.logb_mul hγr.ne' (he _).ne', Real.logb_rpow two_pos (by norm_num)]
      ring
    have e2 : Real.logb 2 (1 + γr) = Real.logb 2 γr + Real.logb 2 (1 + 1 / γr) := by
      rw [← Real.logb_mul hγr.ne' (by positivity)]
      congr 1
      field_simp
      ring
    rw [e1, e2]
    have h' : |Real.logb 2 ((n : ℝ) + 1) - ξ * Real.logb 2 ((k : ℝ) + 1) -
        Real.logb 2 (1 + 1 / γr) / η| * η < δ / (2 * η) * η :=
      mul_lt_mul_of_pos_right hnk hη
    rw [← abs_of_pos hη, ← abs_mul, abs_of_pos hη] at h'
    have h'' : δ / (2 * η) * η = δ / 2 := by field_simp
    rw [h''] at h'
    have e3 : (Real.logb 2 ((n : ℝ) + 1) - ξ * Real.logb 2 ((k : ℝ) + 1) -
        Real.logb 2 (1 + 1 / γr) / η) * η =
        Real.logb 2 γr - η * pa - (Real.logb 2 γr + Real.logb 2 (1 + 1 / γr)) := by
      rw [hpa, add_comm (1 : ℝ) (k : ℝ)]
      field_simp
      ring
    rwa [e3] at h'
  -- the far branch: `η P(b)` at least `Q`
  have hd2 : 0 < (2 : ℝ) ^ (δ / 2) - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two (by linarith))
  set Q := max (B + Real.logb 2 (1 + γr)) (-Real.logb 2 (w * ((2 : ℝ) ^ (δ / 2) - 1)))
  set j := ⌈(2 : ℝ) ^ ((Q / η + Real.logb 2 ((n : ℝ) + 1)) / ξ)⌉₊
  have hj : (2 : ℝ) ^ ((Q / η + Real.logb 2 ((n : ℝ) + 1)) / ξ) ≤ 1 + (j : ℝ) :=
    (Nat.le_ceil _).trans (by linarith)
  set pb := ξ * Real.logb 2 (1 + (j : ℝ)) - Real.logb 2 ((n : ℝ) + 1) with hpb
  set pr := ξ * Real.logb 2 (1 + ((k : ℝ) + (j : ℝ))) - Real.logb 2 ((n : ℝ) + 1) with hpr
  have hQ : Q ≤ η * pb := by
    have h1 := Real.logb_le_logb_of_le one_lt_two (he _) hj
    rw [Real.logb_rpow two_pos (by norm_num), div_le_iff₀ hξ] at h1
    have h2 : Q / η ≤ pb := by rw [hpb]; linarith
    rwa [div_le_iff₀ hη, mul_comm] at h2
  have hbr : pb ≤ pr := by
    have : Real.logb 2 (1 + (j : ℝ)) ≤ Real.logb 2 (1 + ((k : ℝ) + (j : ℝ))) :=
      Real.logb_le_logb_of_le one_lt_two (by positivity)
        (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
    rw [hpb, hpr]
    nlinarith
  have hu : (2 : ℝ) ^ (-(η * pr)) ≤ (2 : ℝ) ^ (-(η * pb)) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
  -- the law, and the two atoms
  have hlp := l2bAboveModel_lpAt (paperTP γh ζ ξ γr η) L n k j hε0 hε1
  rw [add_comm] at hlp
  have hP := l2bAbovePaperPP (γh := γh) (ξ := ξ) (n := n) (k := k) (j := j) hζ hε0 hε1
  rw [l2bAbovePaperTP, l2bAbovePaperTP, hP, hP, hP] at hlp
  simp only [reduceCtorEq, ↓reduceIte, add_zero, zero_add] at hlp
  refine ⟨_, _, _, ?_, ?_, hlp⟩
  · -- `|X − τ₀| < δ`
    have hX1 : Real.logb 2 w ≤ Real.logb 2 ((2 : ℝ) ^ (-(η * pr)) + w) :=
      Real.logb_le_logb_of_le one_lt_two hw0 (by linarith [he (-(η * pr))])
    have hX2 : Real.logb 2 ((2 : ℝ) ^ (-(η * pr)) + w) ≤ Real.logb 2 w + δ / 2 := by
      have hb2 : -Real.logb 2 (w * ((2 : ℝ) ^ (δ / 2) - 1)) ≤ η * pb :=
        (le_max_right _ _).trans hQ
      have hb3 : (2 : ℝ) ^ (-(η * pb)) ≤ w * ((2 : ℝ) ^ (δ / 2) - 1) := by
        rw [← Real.rpow_logb two_pos (by norm_num) (mul_pos hw0 hd2)]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      have hle : (2 : ℝ) ^ (-(η * pr)) + w ≤ w * (2 : ℝ) ^ (δ / 2) := by nlinarith
      calc Real.logb 2 ((2 : ℝ) ^ (-(η * pr)) + w) ≤ Real.logb 2 (w * (2 : ℝ) ^ (δ / 2)) :=
            Real.logb_le_logb_of_le one_lt_two (by linarith [he (-(η * pr))]) hle
        _ = Real.logb 2 w + δ / 2 := by
          rw [Real.logb_mul hw0.ne' (he _).ne', Real.logb_rpow two_pos (by norm_num)]
    have := abs_lt.1 hlw
    rw [abs_lt]
    constructor <;> linarith
  · -- `B ≤ Y`
    have hb1 : B + Real.logb 2 (1 + γr) ≤ η * pb := (le_max_left _ _).trans hQ
    have hle : (2 : ℝ) ^ (-(η * pr)) + γr * (2 : ℝ) ^ (-(η * pb)) ≤
        (1 + γr) * (2 : ℝ) ^ (-(η * pb)) := by nlinarith
    have := Real.logb_le_logb_of_le one_lt_two (by positivity) hle
    rw [Real.logb_mul (by linarith) (he _).ne', Real.logb_rpow two_pos (by norm_num)] at this
    linarith

/-- **With the EMPO paper's `T`, (L2b) excludes the first and the second form of Proposition 6**
(ruling 112; `notes/phase-a-ptl-findings.md`, Section 5.6; proved): on the Round domain over ℝ
`δ_τ₀`, `τ₀ = −ld(1 + γ_r)`, is realised in `M(0, 0, 0)` (`l2bPaperFar`), the models
`M(n, k, j, ε)` (`l2bAboveModel`) realise far atoms above `δ_τ₀` (`l2bAbovePaperFar`), and
`FindingL2bForms` applies, for every `L`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `γr`: the robot's discount factor
* `η`: the weight of present power
* `ρ`: the weight of trajectory power; the unnamed hypothesis after it is
  `PaperRange γh ζ ξ γr η ρ`
* `L`: the object of long-term aggregate power on the Round domain over ℝ; the unnamed
  hypothesis after it is that `L` has the first or the second form against `paperTP`

The result is that `L` and `paperTP γh ζ ξ γr η` fail (L2b) on the Round domain over ℝ. -/
theorem PaperTL2bFormsAbove :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ → ∀ L : RoundLPObject ℝ,
      LPFirstForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∨
        LPSecondForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ) →
      ¬ AxiomL2b (paperTP γh ζ ξ γr η) L (roundDomain ℝ) := by
  intro γh ζ ξ γr η ρ hR L
  obtain ⟨h₀, -⟩ := l2bPaperFar hR L
  exact (FindingL2bForms _ _ _ _ _ h₀).2 (l2bAbovePaperFar hR L)

/-- **With the EMPO paper's `T`, (L2b) excludes every form of Proposition 6** (ruling 112;
`notes/phase-a-ptl-findings.md`, Section 5.6; proved): the first and the third form by far atoms
below (`PaperTL2bForms`), the second by far atoms above (`PaperTL2bFormsAbove`), for every `L`
and every `λ ≠ 0`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `γr`: the robot's discount factor
* `η`: the weight of present power
* `ρ`: the weight of trajectory power; the unnamed hypothesis after it is
  `PaperRange γh ζ ξ γr η ρ`
* `L`: the object of long-term aggregate power on the Round domain over ℝ; the unnamed
  hypothesis after it is that `L` has one of the three forms against `paperTP`

The result is that `L` and `paperTP γh ζ ξ γr η` fail (L2b) on the Round domain over ℝ. -/
theorem PaperTL2bFormsAll :
    ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ → ∀ L : RoundLPObject ℝ,
      LPFirstForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∨
        LPSecondForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ) ∨
        LPThirdForm (paperTP γh ζ ξ γr η) L (roundDomain ℝ) →
      ¬ AxiomL2b (paperTP γh ζ ξ γr η) L (roundDomain ℝ) := by
  intro γh ζ ξ γr η ρ hR L h
  rcases h with h | h | h
  · exact PaperTL2bForms γh ζ ξ γr η ρ hR L (Or.inl h)
  · exact PaperTL2bFormsAbove γh ζ ξ γr η ρ hR L (Or.inr h)
  · exact PaperTL2bForms γh ζ ξ γr η ρ hR L (Or.inr h)

/-- **`PaperL2bFails` holds** [proved in Lean; `notes/phase-a-ptl-findings.md`, Section 5.6]: in
the models `M(n, k, ε)` (`l2bModel`) the laws `(1 − ε) δ_X + ε δ_Y` of `T^E` at `r` are within
`δ` of `δ_τ₀` (`l2b_nearLaw`), `τ₀ = −ld(1 + γ_r)`, for `|X − τ₀| < δ` and `ε ≤ δ`, while
`L^E ≤ −ld ε + ρ Y` and `Y ≤ −ld γ_r − η ld(n + 1)` go to `−∞` with the number of humans; so
the continuity part of (L2b) fails at `δ_τ₀`. `paperLP` has the third form of Proposition 6
(`l2bPaperThird`), and `PaperTL2bForms` applies.

It has no parameters; the result is `PaperL2bFails`. -/
theorem paperL2bFails : PaperL2bFails := fun γh ζ ξ γr η ρ hR =>
  PaperTL2bForms γh ζ ξ γr η ρ hR _ (Or.inr (l2bPaperThird γh ζ ξ γr η hR.2.2.2.2.2.2.2))

/-! The EMPO paper's objects in the models `M(q)` (step W16 of `notes/phase-a-ptl-findings.md`,
Section 5.5), for `paperL3bFails`. -/

/-- **The EMPO paper's individual power in `M(q)`**: for `0 ≤ q ≤ 1`, the human `0` has the
power 1 at `r` and `c` (the profile `{1, 1}`, `ld (1 + 1)`) and 0 at `d` (the profile `{1, 0}`,
`ld (1 + 0^ζ)`), by `l3bModel_capProfile` with (C2a) and (C3) of `paperC`.

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `hγ0`: `0 < γh`
* `hγ1`: `γh < 1`
* `hζ`: `1 < ζ`
* `q`: the probability of the move from `r` to `c` (implicit)
* `hq0`: `0 ≤ q`
* `hq1`: `q ≤ 1`
* `x`: the state

The result is `I^E_0(x) = if x = d then 0 else 1` in `l3bModel ℝ q` under `unitPolicy`. -/
private theorem l3bPaperIP {γh ζ : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1) (hζ : 1 < ζ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : L3bState) :
    (paperIP γh ζ).val (l3bModel ℝ q) unitPolicy 0 x = if x = .d then 0 else 1 := by
  obtain ⟨-, h2, h3, -, -, -⟩ := PaperCSatisfies γh hγ0 hγ1
  obtain ⟨cap, capd⟩ := l3bModel_capProfile h2
    ((ReadingRelationsC ℝ (roundDomain ℝ) (paperC γh)).2.2.2.1 h3) hq0 hq1
  show Real.logb 2 (((l3bModel ℝ q).goals 0).map
    fun g => ((paperC γh).val (l3bModel ℝ q) unitPolicy 0 g x) ^ ζ).sum = _
  rw [sum_goals_eq_capProfile (paperC γh) (l3bModel ℝ q) unitPolicy 0 x fun c => c ^ ζ]
  split_ifs with hx
  · rw [hx, capd]
    simp [Real.zero_rpow (by linarith : ζ ≠ 0)]
  · rw [cap x hx]
    norm_num

/-- **The EMPO paper's aggregate in `M(q)`**: for `0 ≤ q ≤ 1` and the one counted human `0`,
`P^E = ξ I^E` (`tforms_paperPP_single`): `ξ` at `r` and `c`, 0 at `d`.

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `ξ`: the weight of individual power (implicit)
* `hγ0`: `0 < γh`
* `hγ1`: `γh < 1`
* `hζ`: `1 < ζ`
* `q`: the probability of the move from `r` to `c` (implicit)
* `hq0`: `0 ≤ q`
* `hq1`: `q ≤ 1`
* `x`: the state

The result is `P^E(x) = if x = d then 0 else ξ` in `l3bModel ℝ q` under `unitPolicy`, with
`who = [0]`. -/
private theorem l3bPaperPP {γh ζ ξ : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1) (hζ : 1 < ζ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (x : L3bState) :
    (paperPP γh ζ ξ).val (l3bModel ℝ q) unitPolicy [0] x = if x = .d then 0 else ξ := by
  rw [tforms_paperPP_single, l3bPaperIP hγ0 hγ1 hζ hq0 hq1]
  split_ifs <;> ring

/-- **The EMPO paper's trajectory-specific power on the two plays of `M(q)`** (Section 5.5 of the
note): for `0 ≤ q ≤ 1`, with `a = 2^(−ηξ)`, `X = T^E(r, [c]) = −ld (a + γ_r a)` and
`Y = T^E(r, [d]) = −ld (a + γ_r)`, the same for every `q`.

* `γh`: the human's discount factor (implicit)
* `ζ`: the exponent of the capability (implicit)
* `ξ`: the weight of individual power (implicit)
* `γr`: the robot's discount factor (implicit)
* `η`: the weight of present power (implicit)
* `hγ0`: `0 < γh`
* `hγ1`: `γh < 1`
* `hζ`: `1 < ζ`
* `q`: the probability of the move from `r` to `c` (implicit)
* `hq0`: `0 ≤ q`
* `hq1`: `q ≤ 1`

The result is the conjunction of the two equations, in `l3bModel ℝ q` under `unitPolicy` with
`who = [0]`. -/
private theorem l3bPaperTP {γh ζ ξ γr η : ℝ} (hγ0 : 0 < γh) (hγ1 : γh < 1) (hζ : 1 < ζ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (paperTP γh ζ ξ γr η).val (l3bModel ℝ q) unitPolicy [0] .r [.c] =
        -Real.logb 2 ((2 : ℝ) ^ (-(η * ξ)) + γr * (2 : ℝ) ^ (-(η * ξ))) ∧
      (paperTP γh ζ ξ γr η).val (l3bModel ℝ q) unitPolicy [0] .r [.d] =
        -Real.logb 2 ((2 : ℝ) ^ (-(η * ξ)) + γr) := by
  have hP := l3bPaperPP (ξ := ξ) hγ0 hγ1 hζ hq0 hq1
  constructor
  · show -Real.logb 2 (discSum γr ([(paperPP γh ζ ξ).val (l3bModel ℝ q) unitPolicy [0] .r,
      (paperPP γh ζ ξ).val (l3bModel ℝ q) unitPolicy [0] .c].map
        fun x => (2 : ℝ) ^ (-(η * x)))) = _
    simp [hP, discSum]
  · show -Real.logb 2 (discSum γr ([(paperPP γh ζ ξ).val (l3bModel ℝ q) unitPolicy [0] .r,
      (paperPP γh ζ ξ).val (l3bModel ℝ q) unitPolicy [0] .d].map
        fun x => (2 : ℝ) ^ (-(η * x)))) = _
    simp [hP, discSum]

/-- **The EMPO paper's long-term power at `r` in `M(q)`** (Section 5.5 of the note): the law of
the rest of the trajectory is `[c]` with weight `q` and `[d]` with `1 − q` (`l3bModel_restLaw`),
so `L^E(r) = −ld (q 2^(−ρX) + (1 − q) 2^(−ρY))` with `X = T^E(r, [c])` and `Y = T^E(r, [d])`.

* `γh`, `ζ`, `ξ`, `γr`, `η`, `ρ`: the parameters of `paperLP`
* `q`: the probability of the move from `r` to `c`

The result is that equation, in `l3bModel ℝ q` under `unitPolicy` with `who = [0]`. -/
private theorem l3bPaperLP (γh ζ ξ γr η ρ q : ℝ) :
    (paperLP γh ζ ξ γr η ρ).val (l3bModel ℝ q) unitPolicy [0] .r =
      -Real.logb 2 (q * (2 : ℝ) ^ (-(ρ * (paperTP γh ζ ξ γr η).val (l3bModel ℝ q) unitPolicy
          [0] .r [.c])) +
        (1 - q) * (2 : ℝ) ^ (-(ρ * (paperTP γh ζ ξ γr η).val (l3bModel ℝ q) unitPolicy
          [0] .r [.d]))) := by
  show -Real.logb 2 (((l3bModel ℝ q).restLaw unitPolicy (l3bModel ℝ q).joint .r).expect
    fun rest => (2 : ℝ) ^ (-(ρ * (paperTP γh ζ ξ γr η).val (l3bModel ℝ q) unitPolicy [0] .r
      rest))) = _
  rw [l3bModel_restLaw]
  simp [FinDist.expect]

/-- **The EMPO paper's long-term power fails (L3b)** [proved in Lean as `paperL3bFails`;
`notes/phase-a-ptl-findings.md`, Section 5.5]: two trajectories of the same probability `z` and
different values of `T`; the four laws are realised in the models `M(1/4)` and `M(3/4)`
(`l3bModel`).

The claim has no parameters; inside it, for all parameters in the paper's ranges (`PaperRange`),
its conclusion is that `paperLP` fails (L3b) with `paperTP` on the Round domain over ℝ. -/
def PaperL3bFails : Prop :=
  ∀ γh ζ ξ γr η ρ : ℝ, PaperRange γh ζ ξ γr η ρ →
    ¬ AxiomL3b (paperTP γh ζ ξ γr η) (paperLP γh ζ ξ γr η ρ) (roundDomain ℝ)

/-- **`PaperL3bFails` holds** [proved in Lean; `notes/phase-a-ptl-findings.md`, Section 5.5]: in
the models `M(1/4)` and `M(3/4)` (`l3bModel`) the values `X = T^E(r, [c]) = −ld (a + γ_r a)` and
`Y = T^E(r, [d]) = −ld (a + γ_r)`, `a = 2^(−ηξ) < 1`, do not depend on `q`, and `Y < X`; so
`L^E(q) = −ld (q 2^(−ρX) + (1 − q) 2^(−ρY))` is smaller at `q = 1/4` than at `q = 3/4`, which
(L3b) forbids (`l3bCore`).

It has no parameters; the result is `PaperL3bFails`. -/
theorem paperL3bFails : PaperL3bFails := by
  rintro γh ζ ξ γr η ρ ⟨hγ0, hγ1, hζ, hξ, hr0, -, hη, hρ⟩ hL3
  obtain ⟨hX₁, hY₁⟩ := l3bPaperTP (ξ := ξ) (γr := γr) (η := η) hγ0 hγ1 hζ
    (q := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨hX₃, hY₃⟩ := l3bPaperTP (ξ := ξ) (γr := γr) (η := η) hγ0 hγ1 hζ
    (q := 3 / 4) (by norm_num) (by norm_num)
  refine l3bCore (hX₃.trans hX₁.symm) (hY₃.trans hY₁.symm) ?_ hL3
  rw [l3bPaperLP, l3bPaperLP, hX₁, hY₁, hX₃, hY₃]
  -- `a = 2^(−ηξ) < 1` gives `Y < X`, so `A = 2^(−ρX) < B = 2^(−ρY)`
  have ha0 : 0 < (2 : ℝ) ^ (-(η * ξ)) := Real.rpow_pos_of_pos two_pos _
  have ha1 : (2 : ℝ) ^ (-(η * ξ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (mul_pos hη hξ))
  have hYX : -Real.logb 2 ((2 : ℝ) ^ (-(η * ξ)) + γr) <
      -Real.logb 2 ((2 : ℝ) ^ (-(η * ξ)) + γr * (2 : ℝ) ^ (-(η * ξ))) :=
    neg_lt_neg (Real.logb_lt_logb one_lt_two (by positivity) (by nlinarith))
  have hAB := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg (mul_lt_mul_of_pos_left
    hYX hρ))
  have hA : 0 < (2 : ℝ) ^ (-(ρ * -Real.logb 2 ((2 : ℝ) ^ (-(η * ξ)) +
      γr * (2 : ℝ) ^ (-(η * ξ))))) := Real.rpow_pos_of_pos two_pos _
  refine neg_lt_neg (Real.logb_lt_logb one_lt_two (by positivity) ?_)
  linarith

end SafeAgents
