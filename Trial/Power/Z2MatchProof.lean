import SafeAgents.Power.Axioms.P5aExpSM
import SafeAgents.Power.Axioms.SMSuffI
import SafeAgents.Power.Axioms.TickP8ZRepair
import Trial.Power.Z2MatchModel

/-!
# Trial: Individual and present power composed only where capabilities multiply: the proofs

The claims of `Trial/Power/Z2Match.lean` (wave 12, task S3TI); that their hypotheses hold together
is proved in `Trial/Power/Z2MatchModel.lean`.

* `tickZ2MatchNonneg`, `smZ2MatchNonneg`: with (I7-Zm), (I5a) and `f ≥ 0` on `[0, 1]` the individual
  power is formula (2) on every realised list of capabilities (SemiMarkov: of the timed part).
* `tickP8ZMatch`, `smP8ZMatch`: with formula (2) and (P8-Zm) an aggregate that is a continuous
  function of the individual power of one human is `μ I`.
* `not_tickZ2Match`, `not_smZ2Match`: without the sign condition the claims on formula (2) are
  false.  The power `λ ld ∑ C^ζ` with `λ < 0 < ζ < 1` meets all hypotheses, with `f x = -x^ζ`: the
  sums are negative, and there the sum form asks nothing of `F`.
-/

namespace SafeAgents

open Set Z2Gadget

namespace Z2Gadget

variable {n m : ℕ}

/-! ### The products of the gadgets meet the conditions -/

/-- **An admissible product of two gadgets is an admissible race product**: weak coverage at every
start state gives it at the pairs of start states with no pending draw.

* `n`: the number of humans (implicit)
* `m`: a natural number (implicit)
* `w`: whether the event of the second component ends by a waypoint move (implicit)
* `T₁`, `p₁`, `T₂`, `p₂`: the data of `par` (implicit)
* `hA`: the product is admissible

The result is `ParAdm` of the two gadgets along the identity matching. -/
theorem par_parAdm {w : Bool} {T₁ : Fin n → St → Bool} {p₁ : Fin n → ℝ} {T₂ : Fin m → St → Bool}
    {p₂ : Fin m → ℝ} (hA : (par w T₁ p₁ T₂ p₂).Adm) :
    (sit 1 true T₁ p₁).ParAdm (sit 0 w T₂ p₂) id id := by
  refine ⟨hA.1, hA.2.1, fun h hh x hx => hA.2.2 h hh x ?_⟩
  obtain ⟨x₁, x₂, φ⟩ := x
  cases φ <;> first | rfl | simp [parFreshStart, ParPhase.isFresh] at hx

/-- **The product of two gadgets whose events end by a waypoint move meets the conditions of
(PE2)** at the pair of the start states, if a goal of the second component that holds at `start`
holds at every state.

* `n`: the number of humans (implicit)
* `m`: a natural number (implicit)
* `T₁`, `p₁`, `T₂`, `p₂`: the targets and the probabilities of the two components
* `hk`: the condition on the goals of the second component

The result is `ParMatchAt` for the two gadgets along the identity matching. -/
theorem par_matchAt (T₁ : Fin n → St → Bool) (p₁ : Fin n → ℝ) (T₂ : Fin m → St → Bool)
    (p₂ : Fin m → ℝ) (hk : ∀ g, T₂ g St.start = true → ∀ x, T₂ g x = true) :
    ParMatchAt (sit 1 true T₁ p₁).W (sit 0 true T₂ p₂).W (sit 0 true T₂ p₂).H
      (sit 1 true T₁ p₁).humans (sit 0 true T₂ p₂).humans id id Mv.human St.start where
  matching := ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  owners := fun _ _ _ => rfl
  humans := rfl
  ends₁ := world_waypointBeforeEnd 1
  ends₂ := world_waypointBeforeEnd 0
  kept := fun g _ h μ _ _ => hk g h μ.dst

/-- **(I7-Zm) gives the additivity at the products of the gadgets.**

* `I`: the individual power (implicit)
* `h7`: (I7-Zm) on the Tick domain

The result is `AddsAtPairs I`. -/
theorem addsAtPairs_of_match {I : IPObject ℝ} (h7 : AxiomI7ZMatch I) : AddsAtPairs I :=
  fun T₁ p₁ T₂ p₂ hA₁ hA₂ hA hk =>
    h7 (sit 1 true T₁ p₁) (sit 0 true T₂ p₂) id id Mv.human St.start St.start hA₁ hA₂
      (par_parAdm hA) (List.mem_singleton.2 rfl) (par_decidedPair T₁ p₁ T₂ p₂)
      (par_matchAt T₁ p₁ T₂ p₂ hk)

/-- **(P8-Zm) gives the additivity of the aggregate at the products of the gadgets.**

* `P`: the aggregate (implicit)
* `h8`: (P8-Zm) on the Tick domain

The result is `PAddsAtPairs P`. -/
theorem pAddsAtPairs_of_match {P : PPObject ℝ} (h8 : AxiomP8ZMatch P) : PAddsAtPairs P :=
  fun T₁ p₁ T₂ p₂ hA₁ hA₂ hA hk =>
    h8 (sit 1 true T₁ p₁) (sit 0 true T₂ p₂) id id Mv.human St.start St.start hA₁ hA₂
      (par_parAdm hA) rfl (par_decidedPair T₁ p₁ T₂ p₂) (par_matchAt T₁ p₁ T₂ p₂ hk)

end Z2Gadget

/-! ### The claims on the Tick domain -/

/-- **`TickZ2MatchNonneg`** [proved], and not only emptily (`z2MatchNonneg_hypotheses`): by
`Z2Gadget.logPowTick_of_addsAtPairs`.  The sum form at the pairs (`TickIPSumFormPar`) is not used.

It has no parameters; the result is the claim `TickZ2MatchNonneg`. -/
theorem tickZ2MatchNonneg : TickZ2MatchNonneg := fun hAO _ _ _ _ hC hI hnn _ h7 h5 =>
  logPowTick_of_addsAtPairs hAO hC hI hnn h5 (addsAtPairs_of_match h7)

/-- **The aggregate is linear in the individual power on the Tick domain**, from (P8-Zm) alone:
the theorem behind `TickP8ZMatch`, without (I7-Zm) and without the relation `P = Ψ(I)` at the
pairs.

* `C`, `I`, `P`, `Ψ`: the capability, the power, the aggregate and the function (implicit)
* `hC`: the capability has the power form
* `hI`: formula (2) on every realised list of capabilities
* `hP`: `P = Ψ(I)` at the start states of the admissible situations with one counted human
* `hΨ`: `Ψ` is continuous
* `h8`: (P8-Zm)

The result is `Ψ y = μ y` for some `μ`. -/
theorem linear_of_axiomP8ZMatch {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ} {Ψ : ℝ → ℝ}
    (hC : TickGACPowForm C) (hI : TickIPPaperForm C I)
    (hP : ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) (hΨ : ContinuousOn Ψ univ) (h8 : AxiomP8ZMatch P) :
    ∃ μ : ℝ, ∀ y, Ψ y = μ * y := by
  obtain ⟨lam, ζ, hlam, hζ, hI⟩ := hI
  exact linear_of_pAddsAtPairs hC hlam (one_pos.trans hζ) hI hP (continuousOn_univ.1 hΨ)
    (pAddsAtPairs_of_match h8)

/-- **`TickP8ZMatch`** [proved], and not only emptily (`p8ZMatch_hypotheses`, with an aggregate
that is not zero): by `linear_of_axiomP8ZMatch`.

It has no parameters; the result is the claim `TickP8ZMatch`. -/
theorem tickP8ZMatch : TickP8ZMatch := fun _ _ _ _ hC hI hP _ _ h8 hΨ => by
  obtain ⟨μ, hμ⟩ := linear_of_axiomP8ZMatch hC hI hP hΨ h8
  exact ⟨μ, fun σ h x hA hh hx => (hP σ h x hA hh hx).trans (hμ _)⟩

/-! ### The claims on the SemiMarkov domain -/

/-- **The capabilities of a list realised on the timed part lie in `[0, 1]` and one of them is
positive**, for the power form, by weak coverage.

* `C`, `I`, `m`, `v`: the capability, the power, the list and the value of the power (implicit)
* `hC`: the capability has the power form on the timed part
* `hm`: the list is realised on the timed part

The result is the conjunction of the two facts. -/
theorem entries_of_smPowForm {C : GACObject ℝ} {I : IPObject ℝ} (hC : SMGACPowForm C)
    {m : Multiset ℝ} {v : ℝ} (hm : SMLeak.SMIPAtTimed C I m v) :
    (∀ c ∈ m, c ∈ Icc (0 : ℝ) 1) ∧ ∃ c ∈ m, 0 < c := by
  have hmem := (P5aExp.smForm_of_pow hC).2
  obtain ⟨s, a, hs, ha, ha1, hform⟩ := hC
  obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, -, hx, rfl, -⟩ := hm
  have hcar : ∀ g, (σ.H.goals h).carrier g ↔ g ∈ goals := fun g => by rw [hL]; exact Iff.rfl
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hc)
    exact hmem σ h g x hA ⟨hh, (hcar g).2 hg⟩ hx
  · obtain ⟨g, hg, hpos⟩ := levelCEnd_capv_pos_of_cover (ω := -Real.log a)
      (neg_nonneg.2 (Real.log_nonpos ha.le ha1.le)) hA.1 hh hx
    refine ⟨σ.capv C h g x, Multiset.mem_coe.2 (List.mem_map_of_mem ((hcar g).1 hg)), ?_⟩
    rw [hform σ h g x hA ⟨hh, hg⟩ hx]
    refine Real.rpow_pos_of_pos (lt_of_lt_of_eq hpos ?_) s
    refine (σ.levelCEnd_capv_hitTime _ hA ⟨hh, hg⟩ hx).trans
      (FinDist.expect_congr _ _ _ fun o _ _ => ?_)
    rcases o with _ | k
    · rfl
    · show Real.exp (-(-Real.log a * k)) = a ^ (k : ℝ)
      rw [Real.rpow_def_of_pos ha, neg_mul, neg_neg]

/-- **`SMZ2MatchNonneg`** [proved], and not only emptily (`z2MatchNonneg_hypotheses`): the
functions `f` and `F` are found on the Tick domain, whose situations are timed situations
(`Z2Gadget.powForm_of_addsAtPairs`), and the capabilities of the timed part lie in `[0, 1]`.  The
sum form at the pairs (`SMIPSumFormPar`) is not used.

It has no parameters; the result is the claim `SMZ2MatchNonneg`. -/
theorem smZ2MatchNonneg : SMZ2MatchNonneg := fun hAO _ _ _ _ hC hI hnn _ h7 h5 => by
  obtain ⟨hf1, lam, ζ, hlam, hζ, hf, hF⟩ := powForm_of_addsAtPairs hAO (tickGACPowForm_of_SM hC)
    (tickIPSumForm_of_SM hI) hnn (axiomI5aTick_of_SM h5)
    (addsAtPairs_of_match (axiomI7ZMatch_of_SM h7))
  refine ⟨lam, ζ, hlam, hζ, fun m v hm => ?_⟩
  obtain ⟨h1, h2⟩ := entries_of_smPowForm hC hm
  exact (hI.2.2.2.2 m v hm.smIPAt).trans (value_of_power hf1 hf hF h1 h2)

/-- **`SMP8ZMatch`** [proved], and not only emptily (`p8ZMatch_hypotheses`, with an aggregate that
is not zero): `Ψ` is linear already by the situations of the Tick domain
(`linear_of_axiomP8ZMatch`), so the conclusion holds on the whole SemiMarkov domain.

It has no parameters; the result is the claim `SMP8ZMatch`. -/
theorem smP8ZMatch : SMP8ZMatch := by
  rintro C I P Ψ hC ⟨lam, ζ, hlam, hζ, hI⟩ hP - - h8 hΨ
  obtain ⟨μ, hμ⟩ := linear_of_axiomP8ZMatch (tickGACPowForm_of_SM hC)
    ⟨lam, ζ, hlam, hζ, fun m v hm => hI m v (smIPAt_of_tick hm)⟩
    (fun σ h x hA hh hx => hP (levelCTimedOf σ).toSemiMarkovSit h x (levelCTimedOf_adm hA).1
      hA.1.unitWeights hh hx) hΨ (axiomP8ZMatch_of_SM h8)
  exact ⟨μ, fun σ h x hA hu hh hx => (hP σ h x hA hu hh hx).trans (hμ _)⟩

/-! ### Without the sign condition the claims on formula (2) are false -/

/-- **The hypotheses of `SMZ2Match` hold for a power that falls when a capability rises**
[proved]: for `λ < 0 < ζ < 1` by the capability `levelCEndGAC 1`, the power `λ ld ∑ C^ζ`,
`f x = -x^ζ` and `F = Z2Gadget.signedLog λ`.

* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`, `hζ1`: `lam < 0`, `0 < ζ` and `ζ < 1`

The result is the conjunction of the hypotheses of the claim, in their order. -/
theorem smZ2Match_hypotheses {lam ζ : ℝ} (hlam : lam < 0) (hζ : 0 < ζ) (hζ1 : ζ < 1) :
    let C := levelCEndGAC 1
    let I := powIP C lam ζ
    let f : ℝ → ℝ := fun x => -(x ^ ζ)
    AdditiveOuter ∧ SMGACPowForm C ∧ SMIPSumForm C I f (signedLog lam) ∧
      SMIPSumFormPar C I f (signedLog lam) ∧ AxiomI7ZSMMatch I ∧ AxiomI5aSM C I := by
  refine ⟨additiveOuter_holds, smGACPowForm_levelCEndGAC, smIPSumForm_negPow zero_le_one lam hζ,
    fun σ₁ σ₂ μ κ h x₁ r d gl hA₁ hA₂ hP hh hD hnd hgl => ?_,
    axiomI7ZSMMatch_powIP zero_le_one lam ζ, axiomI5aSM_powIP_neg zero_le_one hlam hζ hζ1⟩
  refine (smIPSumFormPar_powIP _ lam ζ σ₁ σ₂ μ κ h x₁ r d gl hA₁ hA₂ hP hh hD hnd hgl).trans ?_
  let φ : (σ₁.par σ₂ μ κ).Γ → ℝ := fun g =>
    ((σ₁.par σ₂ μ κ).capv (levelCEndGAC 1) h g (x₁, r, .fresh)) ^ ζ
  have h0 : 0 ≤ (gl.map φ).sum := List.sum_nonneg fun y hy => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hy
    exact Real.rpow_nonneg (levelCEnd_capv_nonneg zero_le_one hP.1 (g := g)
      ⟨hh, (hgl g).2 hg⟩ rfl) ζ
  have e : (gl.map fun g => -(φ g)).sum = -(gl.map φ).sum := by
    rw [List.sum_neg, List.map_map]
    rfl
  exact ((congrArg (signedLog lam) e).trans (signedLog_neg lam h0)).symm

/-- **`TickZ2Match` is false** [proved]: the power `-ld ∑ C^(1/2)` meets its hypotheses
(`smZ2Match_hypotheses`, read on the Tick domain), and it is no `λ ld ∑ C^ζ` with `λ > 0`
(`Z2Gadget.not_logPow_of_neg`).  So the sign condition of `TickZ2MatchNonneg` cannot be dropped.

It has no parameters; the result is `¬ TickZ2Match`. -/
theorem not_tickZ2Match : ¬ TickZ2Match := fun hc => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := smZ2Match_hypotheses (lam := -1) (ζ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  exact not_logPow_of_neg (tickGACPowForm_of_SM h2) (lam := -1) (ζ := 1 / 2) (by norm_num)
    (by norm_num) (fun m v hm => (value_powIP zero_le_one _ _ (smIPAt_of_tick hm)).2.2)
    (hc h1 _ _ _ _ (tickGACPowForm_of_SM h2) (tickIPSumForm_of_SM h3) (tickIPSumFormPar_of_SM h4)
      (axiomI7ZMatch_of_SM h5) (axiomI5aTick_of_SM h6))

/-- **`SMZ2Match` is false** [proved], by the same power as `TickZ2Match`: the sign condition of
`SMZ2MatchNonneg` cannot be dropped.

It has no parameters; the result is `¬ SMZ2Match`. -/
theorem not_smZ2Match : ¬ SMZ2Match := fun hc => by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := smZ2Match_hypotheses (lam := -1) (ζ := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨lam, ζ, hlam, hζ, h⟩ := hc h1 _ _ _ _ h2 h3 h4 h5 h6
  exact not_logPow_of_neg (tickGACPowForm_of_SM h2) (lam := -1) (ζ := 1 / 2) (by norm_num)
    (by norm_num) (fun m v hm => (value_powIP zero_le_one _ _ (smIPAt_of_tick hm)).2.2)
    ⟨lam, ζ, hlam, hζ, fun m v ⟨σ, j, x, gl, tg, vol, hA, hr⟩ =>
      h m v ⟨levelCTimedOf σ, j, x, gl, tg, vol, levelCTimedOf_adm hA, hr⟩⟩

end SafeAgents
