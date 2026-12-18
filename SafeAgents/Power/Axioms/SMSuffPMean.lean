import SafeAgents.Power.Axioms.SMSuffP4
import SafeAgents.Power.Axioms.SMFirstPMean

/-!
# An aggregate of the log-mean form that meets the hypotheses of `SMFirstTheoremPMean`

The aggregate `smLogMeanPP I κ ξ`: `P = −κ ld ((1 / n) Σ_h w_h 2^(−ξ I_h))`, the weighted log-sum
aggregate `smWLogSumPP I κ ξ` of `SafeAgents/Power/Axioms/SMSuffP.lean` plus `κ ld n`, `n` the
number of counted humans (`notes/phase-a-g-semimarkov.md`, Section 3.4). For `κ, ξ > 0`:

* for every `I` it meets (P1a), (P2a), (P3a), (P1b) and (P7a) with the witnesses `0 ≤ 1 / ξ`
  (`smLogMeanPP_axiomsP`), and has the log-mean form on the realised profiles
  (`smLogMeanPP_ppAt`);
* where `I` meets (I7-S), it meets (P8-S) (`smLogMeanPP_axiomP8S`);
* for `I = smLdSumIP (levelCEndGAC ω) λ`, it meets (P5-S) (`smLogMeanPP_axiomP5S`).

With `levelCEndGAC ω` (`ω > 0`) and `smLdSumIP (levelCEndGAC ω) λ` (`λ > 0`) every hypothesis of
`SMFirstTheoremPMean` and `SMFirstTheoremPMeanNonneg` is met (`exists_axiomsPMean`), and with
`smWLogSumPP` every hypothesis of the sum form with (P4a) read on well-formed models
(`exists_axiomsPSumWF`); with (P4a) as read, `AxiomP4aSM`, too (`exists_axiomsPSum`,
`SafeAgents/Power/Axioms/SMSuffP4Plain.lean`).
-/

namespace SafeAgents

open Set

/-- **the log-mean aggregate**: `P(x) = −κ ld Σ_h w_h 2^(−ξ I_h(x)) + κ ld n`, `n` the number of
the humans whose power counts at `x`; with unit weights `−κ ld ((1 / n) Σ_h 2^(−ξ I_h(x)))`. The
rule is that of `I`.

* `I`: the individual power object (level I) over ℝ
* `κ`, `ξ`: the factors of the form

The result is an aggregate object over ℝ. -/
noncomputable def smLogMeanPP (I : IPObject ℝ) (κ ξ : ℝ) : PPObject ℝ where
  rule := I.rule
  val := fun W H π who x =>
    (smWLogSumPP I κ ξ).val W H π who x + κ * Real.logb 2 (who x).length

/-- The value of the log-mean aggregate is that of the log-sum aggregate plus `κ ld n`.

* `σ`: the situation of the SemiMarkov domain over ℝ
* `I`: the individual power object over ℝ
* `κ`, `ξ`: the factors of the form
* `x`: the state

The result is `σ.ppv (smLogMeanPP I κ ξ) x = σ.ppv (smWLogSumPP I κ ξ) x + κ ld n`, `n` the
number of the relevant humans at `x`. -/
theorem SemiMarkovSit.ppv_smLogMeanPP (σ : SemiMarkovSit ℝ) (I : IPObject ℝ) (κ ξ : ℝ)
    (x : σ.X) :
    σ.ppv (smLogMeanPP I κ ξ) x
      = σ.ppv (smWLogSumPP I κ ξ) x + κ * Real.logb 2 (σ.H.relevant x).length :=
  rfl

variable {I : IPObject ℝ} {κ ξ : ℝ}

/-- A realisation of the log-mean aggregate is one of the log-sum aggregate, less `κ ld n`.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `m` is realised with the log-mean aggregate `v`

The result is the realisation of `m` with the log-sum aggregate `v − κ ld (card m)`. -/
theorem smLogMeanPP_toSum {m : Multiset ℝ} {v : ℝ} (h : SMPPAt I (smLogMeanPP I κ ξ) m v) :
    SMPPAt I (smWLogSumPP I κ ξ) m (v - κ * Real.logb 2 (Multiset.card m)) := by
  obtain ⟨σ, x, hA, hU, hne, hx, hm, hv⟩ := h
  refine ⟨σ, x, hA, hU, hne, hx, hm, ?_⟩
  rw [← hv, ← hm, Multiset.coe_card, List.length_map, σ.ppv_smLogMeanPP, hA.1.relevant_eq x]
  ring

/-- **The realised values of the log-mean aggregate**: the profile is not empty and the value
is `−κ ld ((1 / card m) Σ_{x ∈ m} 2^(−ξ x))`.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `m` is realised with the aggregate `v`

The result is `m ≠ 0` and that value of `v`. -/
theorem smLogMeanPP_ppAt {m : Multiset ℝ} {v : ℝ} (h : SMPPAt I (smLogMeanPP I κ ξ) m v) :
    m ≠ 0 ∧ v = -κ * Real.logb 2
      ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m) := by
  obtain ⟨hne, hv⟩ := smWLogSumPP_ppAt (smLogMeanPP_toSum h)
  refine ⟨hne, ?_⟩
  have hS := smU_sum_pos (ξ := ξ) hne
  have hn : (0 : ℝ) < Multiset.card m := by exact_mod_cast Multiset.card_pos.2 hne
  rw [Real.logb_div hS.ne' hn.ne']
  linarith

/-- Near profiles have the same size.

* `δ`: the bound (implicit)
* `m`, `m'`: the profiles (implicit)
* `h`: `NearProfile δ m m'`

The result is `card m = card m'`. -/
theorem NearProfile.card_eq {δ : ℝ} {m m' : Multiset ℝ} (h : NearProfile δ m m') :
    Multiset.card m = Multiset.card m' := by
  obtain ⟨xs, ys, rfl, rfl, hn⟩ := h
  exact hn.length_eq

/-- **The log-mean aggregate meets (P1a), (P2a), (P3a), (P1b) and (P7a) with a witness
`x₁ ≥ 0`**, for every `I` and `κ, ξ > 0`: the profiles compared by (P2a) and (P3a) have one size,
so the log-sum aggregate (`smWLogSumPP_axiomsP`) carries; (P1b) keeps the mean of `2^(−ξ x)`;
the witnesses of (P7a) are `0` and `1 / ξ`, where `2 · 2^(−1) = 1 ≤ 2^0 + 2^(−ξ x₃)`.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`

The result is the conjunction of (P1a), (P2a), (P3a), (P1b) and `AxiomP7aNonnegSM` for `I` and
`smLogMeanPP I κ ξ`. -/
theorem smLogMeanPP_axiomsP (hκ : 0 < κ) (hξ : 0 < ξ) :
    AxiomP1aSM I (smLogMeanPP I κ ξ) ∧ AxiomP2aSM I (smLogMeanPP I κ ξ) ∧
      AxiomP3aSM I (smLogMeanPP I κ ξ) ∧ AxiomP1bSM I (smLogMeanPP I κ ξ) ∧
      AxiomP7aNonnegSM I (smLogMeanPP I κ ξ) := by
  obtain ⟨-, ⟨s2m, s2c⟩, s3, -⟩ := smWLogSumPP_axiomsP (I := I) hκ hξ
  have hanti := firstP_negLogb_strictAntiOn hκ
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  -- (P1a)
  · intro m v v' h₁ h₂
    rw [(smLogMeanPP_ppAt h₁).2, (smLogMeanPP_ppAt h₂).2]
  -- (P2a), monotone part
  · intro r x y v w hv hw hxy
    have := s2m r x y _ _ (smLogMeanPP_toSum hv) (smLogMeanPP_toSum hw) hxy
    simp only [Multiset.card_cons] at this
    linarith
  -- (P2a), continuous part
  · intro m v hmv ε hε
    obtain ⟨δ, hδ, H⟩ := s2c m _ (smLogMeanPP_toSum hmv) ε hε
    refine ⟨δ, hδ, fun m' v' hm'v' hn => ?_⟩
    have := H m' _ (smLogMeanPP_toSum hm'v') hn
    rwa [← hn.card_eq, sub_sub_sub_cancel_right] at this
  -- (P3a)
  · intro r₁ r₂ z z' v₁ v₂ v₁' v₂' hc h₁ h₂ h₁' h₂'
    have := s3 r₁ r₂ z z' _ _ _ _ hc (smLogMeanPP_toSum h₁) (smLogMeanPP_toSum h₂)
      (smLogMeanPP_toSum h₁') (smLogMeanPP_toSum h₂')
    simp only [Multiset.card_cons, hc, sub_lt_sub_iff_right] at this
    exact this
  -- (P1b)
  · intro m m' v v' hm hm' hcard h h'
    rw [(smLogMeanPP_ppAt h).2, (smLogMeanPP_ppAt h').2]
    have hn : (0 : ℝ) < Multiset.card m := by exact_mod_cast Multiset.card_pos.2 hm
    have hn' : (0 : ℝ) < Multiset.card m' := by exact_mod_cast Multiset.card_pos.2 hm'
    have e := congrArg (fun q : Multiset ℝ => (q.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum) hcard
    simp only [Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul] at e
    congr 2
    field_simp
    linarith
  -- (P7a) with the witnesses `0` and `1 / ξ`
  · refine ⟨0, 1 / ξ, le_rfl, by positivity, fun x₃ r v v' _ hv hv' => ?_⟩
    obtain ⟨-, rfl⟩ := smLogMeanPP_ppAt hv
    obtain ⟨-, rfl⟩ := smLogMeanPP_ppAt hv'
    have hR : 0 ≤ (r.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := Multiset.sum_nonneg fun y hy => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
      exact (Real.rpow_pos_of_pos two_pos _).le
    have h3 : 0 < (2 : ℝ) ^ (-(ξ * x₃)) := Real.rpow_pos_of_pos two_pos _
    have hhalf : (2 : ℝ) ^ (-(ξ * (1 / ξ))) = 1 / 2 := by
      rw [mul_one_div_cancel hξ.ne', Real.rpow_neg two_pos.le, Real.rpow_one, one_div]
    have hn : (0 : ℝ) < Multiset.card (1 / ξ ::ₘ 1 / ξ ::ₘ r) := by
      simp only [Multiset.card_cons]
      positivity
    have hcard : Multiset.card ((0 : ℝ) ::ₘ x₃ ::ₘ r) = Multiset.card (1 / ξ ::ₘ 1 / ξ ::ₘ r) := by
      simp
    have e₁ : ((1 / ξ ::ₘ 1 / ξ ::ₘ r).map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
        = 1 + (r.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
      simp only [Multiset.map_cons, Multiset.sum_cons, hhalf]
      ring
    have e₂ : (((0 : ℝ) ::ₘ x₃ ::ₘ r).map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
        = 1 + (2 : ℝ) ^ (-(ξ * x₃)) + (r.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
      simp only [Multiset.map_cons, Multiset.sum_cons, mul_zero, neg_zero, Real.rpow_zero]
      ring
    rw [e₁, e₂, hcard]
    exact not_lt.2 (hanti.antitoneOn (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity))
      ((div_le_div_iff_of_pos_right hn).2 (by linarith)))

/-- **The log-mean aggregate meets (P8-S)** where `I` meets (I7-S): with one counted human the
added `κ ld 1` is 0 in either component and in the race product, so the log-sum aggregate
(`smWLogSumPP_axiomP8S`) carries.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `i7`: (I7-S) for `I`

The result is `AxiomP8SSM (smLogMeanPP I κ ξ)`. -/
theorem smLogMeanPP_axiomP8S (i7 : AxiomI7SSM I) : AxiomP8SSM (smLogMeanPP I κ ξ) := by
  intro σ₁ σ₂ μ κm h x₁ x₂ hP hU₁ hU₂ hh
  have e := smWLogSumPP_axiomP8S (κ := κ) (ξ := ξ) i7 σ₁ σ₂ μ κm h x₁ x₂ hP hU₁ hU₂ hh
  have hr' : (σ₁.par σ₂ μ κm).H.relevant (x₁, x₂, .fresh) = σ₁.humans :=
    hP.2.2.1.1.1.relevant_eq _
  have hr₁ : σ₁.H.relevant x₁ = σ₁.humans := hP.1.1.1.relevant_eq x₁
  have hr₂ : σ₂.H.relevant x₂ = σ₂.humans := hP.2.1.1.1.relevant_eq x₂
  have q : (σ₁.par σ₂ μ κm).ppv (smLogMeanPP I κ ξ) (x₁, x₂, .fresh)
      = (σ₁.par σ₂ μ κm).ppv (smWLogSumPP I κ ξ) (x₁, x₂, .fresh)
        + κ * Real.logb 2 ((σ₁.par σ₂ μ κm).H.relevant (x₁, x₂, .fresh)).length := rfl
  rw [q, σ₁.ppv_smLogMeanPP, σ₂.ppv_smLogMeanPP, hr', hr₁, hr₂, hP.2.2.2.2.2.2.2, hh, e]
  simp only [List.map_cons, List.map_nil, List.length_singleton, Nat.cast_one, Real.logb_one,
    mul_zero, add_zero]
  change _ + _ + κ * Real.logb 2 ((1 : ℕ) : ℝ) = _
  rw [Nat.cast_one, Real.logb_one, mul_zero, add_zero]

/-- **The log-mean aggregate meets (P5-S)** for `I = smLdSumIP (levelCEndGAC ω) λ`: a static
component in which every counted human lies in `k` of its goals adds the same amount to the
log-sum aggregate at both states (`smWLogSumPP_axiomP5SC`), and the race product counts the
humans of the first component, so the added `κ ld n` agree.

* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `hω`: `0 ≤ ω`

The result is `AxiomP5SSM (smLogMeanPP (smLdSumIP (levelCEndGAC ω) λ) κ ξ)`. -/
theorem smLogMeanPP_axiomP5S {ω lam : ℝ} (hω : 0 ≤ ω) :
    AxiomP5SSM (smLogMeanPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ) := by
  intro σ₁ σ₂ μ κm x₁ x₁' x₂ x₂' k hP hP' hU₁ hU₂ hne hk hk' hlt
  have e := smWLogSumPP_axiomP5SC (lam := lam) (κ := κ) (ξ := ξ) hω σ₁ σ₂ μ κm x₁ x₂ σ₁ σ₂ μ κm
    x₁' x₂' k hP hU₁ hU₂ hne hP' hU₁ hU₂ hne rfl hk hk'
  rw [σ₁.ppv_smLogMeanPP, σ₁.ppv_smLogMeanPP, hP.1.1.1.relevant_eq x₁,
    hP.1.1.1.relevant_eq x₁'] at hlt
  have q : (σ₁.par σ₂ μ κm).ppv (smLogMeanPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ)
      (x₁, x₂, .fresh)
      = (σ₁.par σ₂ μ κm).ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ) (x₁, x₂, .fresh)
        + κ * Real.logb 2 ((σ₁.par σ₂ μ κm).H.relevant (x₁, x₂, .fresh)).length := rfl
  have q' : (σ₁.par σ₂ μ κm).ppv (smLogMeanPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ)
      (x₁', x₂', .fresh)
      = (σ₁.par σ₂ μ κm).ppv (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ)
          (x₁', x₂', .fresh)
        + κ * Real.logb 2 ((σ₁.par σ₂ μ κm).H.relevant (x₁', x₂', .fresh)).length := rfl
  have hr : (σ₁.par σ₂ μ κm).H.relevant (x₁, x₂, .fresh) = σ₁.humans :=
    hP.2.2.1.1.1.relevant_eq _
  have hr' : (σ₁.par σ₂ μ κm).H.relevant (x₁', x₂', .fresh) = σ₁.humans :=
    hP'.2.2.1.1.1.relevant_eq _
  rw [q, q', hr, hr']
  linarith

/-- **The hypotheses of `SMFirstTheoremPMean` are met together**: by `levelCEndGAC 1`,
`smLdSumIP (levelCEndGAC 1) 1` and `smLogMeanPP (smLdSumIP (levelCEndGAC 1) 1) 1 1`, with
(P7a) with a witness `x₁ ≥ 0`, which gives (P7a) (`axiomP7aSM_of_nonneg`), so the hypotheses of
`SMFirstTheoremPMeanNonneg` too.

It has no parameters; the result is the existence of `C`, `I` and `P` that meet the level C,
(I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P1b), (P3a), (P5-S) and (P7a) with `x₁ ≥ 0`. -/
theorem exists_axiomsPMean : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP1bSM I P ∧ AxiomP3aSM I P ∧
    AxiomP5SSM P ∧ AxiomP7aNonnegSM I P := by
  obtain ⟨i1, i2, i3, i4, -⟩ := smLdSumIP_axiomsI (ω := 1) (lam := 1) zero_le_one one_pos
  obtain ⟨p1, p2, p3, p1b, p7⟩ :=
    smLogMeanPP_axiomsP (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  exact ⟨levelCEndGAC 1, smLdSumIP (levelCEndGAC 1) 1,
    smLogMeanPP (smLdSumIP (levelCEndGAC 1) 1) 1 1, levelCEndGAC_axiomC1cSM 1,
    levelCEndGAC_axiomC2aSM zero_le_one, levelCEndGAC_axiomC3tSM one_pos,
    levelCEndGAC_axiomC4tSMEnd zero_le_one, levelCEndGAC_axiomC5aSMEnd zero_le_one, i1, i2, i3,
    i4, smLdSumIP_axiomI7S zero_le_one, p1, p2,
    smLogMeanPP_axiomP8S (smLdSumIP_axiomI7S zero_le_one), p1b, p3,
    smLogMeanPP_axiomP5S zero_le_one, p7⟩

/-- **The hypotheses of the sum form with (P4a) on well-formed models are met together**: by
`levelCEndGAC 1`, `smLdSumIP (levelCEndGAC 1) 1` and
`smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1` (`smWLogSumPP_axiomsP`,
`smWLogSumPP_axiomP8S`, `smWLogSumPP_axiomP4aSMWF`, `smWLogSumPP_axiomP5SC`).

It has no parameters; the result is the existence of `C`, `I` and `P` that meet the level C,
(I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P3a), `AxiomP4aSMWF` and (P5-SC). -/
theorem exists_axiomsPSumWF : ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ),
    AxiomC1cSM C ∧ AxiomC2aSM C ∧ AxiomC3tSM C ∧ AxiomC4tSMEnd C ∧ AxiomC5aSMEnd C ∧
    AxiomI1aSM C I ∧ AxiomI2aSM C I ∧ AxiomI3aSM C I ∧ AxiomI4bSM C I ∧ AxiomI7SSM I ∧
    AxiomP1aSM I P ∧ AxiomP2aSM I P ∧ AxiomP8SSM P ∧ AxiomP3aSM I P ∧ AxiomP4aSMWF I P ∧
    AxiomP5SCSM P := by
  obtain ⟨i1, i2, i3, i4, -⟩ := smLdSumIP_axiomsI (ω := 1) (lam := 1) zero_le_one one_pos
  obtain ⟨p1, p2, p3, -⟩ :=
    smWLogSumPP_axiomsP (I := smLdSumIP (levelCEndGAC 1) 1) (κ := 1) (ξ := 1) one_pos one_pos
  exact ⟨levelCEndGAC 1, smLdSumIP (levelCEndGAC 1) 1,
    smWLogSumPP (smLdSumIP (levelCEndGAC 1) 1) 1 1, levelCEndGAC_axiomC1cSM 1,
    levelCEndGAC_axiomC2aSM zero_le_one, levelCEndGAC_axiomC3tSM one_pos,
    levelCEndGAC_axiomC4tSMEnd zero_le_one, levelCEndGAC_axiomC5aSMEnd zero_le_one, i1, i2, i3,
    i4, smLdSumIP_axiomI7S zero_le_one, p1, p2,
    smWLogSumPP_axiomP8S (smLdSumIP_axiomI7S zero_le_one), p3, smWLogSumPP_axiomP4aSMWF one_pos,
    smWLogSumPP_axiomP5SC zero_le_one⟩

end SafeAgents
