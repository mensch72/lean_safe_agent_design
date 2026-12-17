import SafeAgents.Power.Axioms.FirstTSCCore
import SafeAgents.Power.Axioms.FirstPRoundSum
import SafeAgents.Power.Axioms.ProdStatic

/-!
# The repaired first theorem of the level T on the Round domain: X8

Step X8 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.3; ruling 112): the
repaired claim `FirstTheoremTRoundSC`, moved here from the trial
(`Trial/Power/Axioms/FirstTRound.lean`) with its statement unchanged, and proved
(`firstTheoremTRoundSC`). The analytic part of the proof is in
`SafeAgents/Power/Axioms/FirstTSCCore.lean` (`firstTSC_core`).

* **Trajectory-specific power as a function of the sequence**: `firstTSCΦ P T`, with
  `firstTSCΦ_tpAt` and `firstTSCΦ_eq` ((T1a)).
* **Realised sequences** under `IPLogForm` and `PPLogSumForm`: the states where every human has
  the same individual power (`firstTSC_pp_const`), the chain models of step X7
  (`firstTSC_chain_seq`: every sequence `ys ++ [e(N, k)]` with entries `≥ −κ ld N`), and the
  products with the static components `staticModel ℝ n j` (`firstTSC_pp_prod`,
  `firstTSC_prod_tpAt`: a shift by `κ ξ λ ld j`).
* **The hypotheses of the core** (`firstTSC_hyp`) and **the forms** (`firstTSC_forms`): with
  `IPLogForm` and `PPLogSumForm` in place of the hypotheses on `I` and `P`, (T1a), (T2a), (T3a),
  (T5b), (T6), (T8-S) and (T8-SC) give the second or the third form, and the third under (T4a).
* **The claim** `FirstTheoremTRoundSC` and its proof `firstTheoremTRoundSC`, from
  `firstTheoremIPRound` and `firstTheoremPRoundSum`.
* **Independence of (T8-SC)**: `firstTSC_indep_T8SC`, with the log-sum aggregate and the
  counter-model `firstTCounterTP I` of `SafeAgents/Power/Axioms/FirstT.lean`; with the
  capability and individual power of `not_firstTheoremTRound` (trial), every other hypothesis
  of the claim holds, (T4a) included, and `T` has neither form.

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`), under the named hypotheses Q1 and Q3, taken as arguments.

**Departures from the note's proof**: none in the statement. (T7d) is not used; (C1a), (C6a),
(I1a)–(I4a) and (P1a)–(P5-SC) enter only through `firstTheoremIPRound` and
`firstTheoremPRoundSum`. The steps of the proof, and how they depart from the note's sketch, are
listed in the module documentation of `SafeAgents/Power/Axioms/FirstTSCCore.lean`.
-/

namespace SafeAgents
open Set

section Model

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}
  {T : RoundTPObject ℝ}

open Classical in
/-- **Trajectory-specific power as a function of the sequence**: a value `v` with
`TPAt P T (roundDomain ℝ) xs v` where there is one, else `0`; under (T1a) it is the value
(`firstTSCΦ_eq`).

* `P`: present aggregate power
* `T`: trajectory-specific power
* `xs`: the sequence of values of present aggregate power

The result is the real number so chosen. -/
noncomputable def firstTSCΦ (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (xs : List ℝ) : ℝ :=
  if h : ∃ v, TPAt P T (roundDomain ℝ) xs v then h.choose else 0

/-- **A realised sequence has the chosen value.**

* `P`, `T`: present aggregate and trajectory-specific power (implicit)
* `xs`: the sequence (implicit)
* `h`: some value is realised for `xs`

The result is `TPAt P T (roundDomain ℝ) xs (firstTSCΦ P T xs)`. -/
theorem firstTSCΦ_tpAt {xs : List ℝ} (h : ∃ v, TPAt P T (roundDomain ℝ) xs v) :
    TPAt P T (roundDomain ℝ) xs (firstTSCΦ P T xs) := by
  unfold firstTSCΦ
  split_ifs
  exact Exists.choose_spec ‹_›

/-- **The chosen value is the value**, by (T1a).

* `P`, `T`: present aggregate and trajectory-specific power (implicit)
* `t1`: (T1a) for `P` and `T` on the Round domain
* `xs`: the sequence (implicit)
* `v`: the value (implicit)
* `h`: `TPAt P T (roundDomain ℝ) xs v`

The result is `firstTSCΦ P T xs = v`. -/
theorem firstTSCΦ_eq (t1 : AxiomT1a P T (roundDomain ℝ)) {xs : List ℝ} {v : ℝ}
    (h : TPAt P T (roundDomain ℝ) xs v) : firstTSCΦ P T xs = v :=
  t1 _ _ _ (firstTSCΦ_tpAt ⟨v, h⟩) h

/-- **Present aggregate power where every human has the same individual power `w`**: under the
log-sum form, `−κ ld (n + 1) + κ ξ w`.

* `I`, `P`: individual and present aggregate power (implicit)
* `κ`, `ξ`: the coefficients of `PPLogSumForm` (implicit)
* `hP`: the log-sum form of `P` with `κ` and `ξ`
* `n`: the number of humans minus one (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the types of the model (implicit)
* `M`: the model (implicit)
* `π`: the policy (implicit)
* `hA`: `M` and `π` are admissible on the Round domain
* `s`: the state
* `w`: the common individual power (implicit)
* `hw`: every human has individual power `w` at `s`

The result is `P.val M π (List.finRange (n + 1)) s = −κ ld (n + 1) + κ ξ w`. -/
theorem firstTSC_pp_const {κ ξ : ℝ}
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel (n + 1) St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hA : Adm (roundDomain ℝ) M π) (s : St) {w : ℝ} (hw : ∀ h, I.val M π h s = w) :
    P.val M π (List.finRange (n + 1)) s = -κ * Real.logb 2 ((n + 1 : ℕ) : ℝ) + κ * ξ * w := by
  rw [hP _ _ ⟨_, _, _, _, _, _, _, _, s, hA, List.nodup_finRange _,
    List.ne_nil_of_mem (List.mem_finRange 0), rfl, rfl⟩, ipProfile, Multiset.map_coe,
    Multiset.sum_coe, List.map_map, Function.comp_def]
  simp only [hw]
  rw [List.map_const', List.sum_replicate, List.length_finRange, nsmul_eq_mul,
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **The chain sequences** (the chain models of step X7, `chain_realised`): for `N = n + 1`
humans, `k ≥ 1` and entries `≥ −κ ld N`, the sequence `ys ++ [e(N, k)]` (`c = κ ξ λ`) is the
sequence of values of present aggregate power along the play of a chain model.

* `C`, `I`, `P`: capability, individual and present aggregate power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `lam`, `φ`: the coefficient `λ` and the function `φ` of `IPLogForm` (implicit)
* `hlam`: `0 < λ`
* `hφc`, `hφm`: `φ` is continuous and strictly increasing on `[0, 1]`
* `hφ0`, `hφ1`: `φ 0 = 0` and `φ 1 = 1`
* `hform`: the sum form of `I` with `φ` and `λ ld`
* `κ`, `ξ`: the coefficients of `PPLogSumForm` (implicit)
* `hκ`, `hξ`: `0 < κ` and `0 < ξ`
* `hP`: the log-sum form of `P` with `κ` and `ξ`
* `n`: the number of humans minus one
* `k`: the number of goals at the end
* `hk`: `1 ≤ k`
* `ys`: the first entries
* `hys`: the entries of `ys` are `≥ −κ ld (n + 1)`

The result is the existence of the values `vss` of the chain model whose sequence along the
play from `.node 0` is `ys ++ [firstTSCe κ (κ ξ λ) (n + 1) k]`. -/
theorem firstTSC_chain_seq (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ} {φ : ℝ → ℝ}
    (hlam : 0 < lam) (hφc : ContinuousOn φ (Icc 0 1)) (hφm : StrictMonoOn φ (Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y) {κ ξ : ℝ}
    (hκ : 0 < κ) (hξ : 0 < ξ)
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    (n k : ℕ) (hk : 1 ≤ k) (ys : List ℝ)
    (hys : ∀ y ∈ ys, -κ * Real.logb 2 ((n + 1 : ℕ) : ℝ) ≤ y) :
    ∃ vss : ℕ → Fin (n + 1) → List ℝ,
      ppSeq P (chainModel n ys.length vss (fun _ => k - 1) (gacInv C)) unitPolicy
        (List.finRange (n + 1)) (.node 0) ((List.range ys.length).map fun u => .node (u + 1)) =
        ys ++ [firstTSCe κ (κ * ξ * lam) (n + 1) k] := by
  set D := Real.logb 2 ((n + 1 : ℕ) : ℝ) with hD
  have hκξ : 0 < κ * ξ := mul_pos hκ hξ
  obtain ⟨vss, -, hadm, -, -, hx, hL⟩ := chain_realised h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hform n
    ys.length (fun u _ => (ys.getD u 0 + κ * D) / (κ * ξ)) (fun u hu _ => by
      have := hys _ (List.getElem_mem hu)
      rw [List.getD_eq_getElem ys 0 hu]
      exact div_nonneg (by linarith) hκξ.le) fun _ => k - 1
  refine ⟨vss, ?_⟩
  have hpu : ∀ u < ys.length, P.val (chainModel n ys.length vss (fun _ => k - 1) (gacInv C))
      unitPolicy (List.finRange (n + 1)) (.node u) = ys.getD u 0 := by
    intro u hu
    rw [firstTSC_pp_const hP hadm _ (hx u hu), ← hD]
    field_simp
    ring
  have hpL : P.val (chainModel n ys.length vss (fun _ => k - 1) (gacInv C))
      unitPolicy (List.finRange (n + 1)) (.node ys.length) =
        firstTSCe κ (κ * ξ * lam) (n + 1) k := by
    rw [firstTSC_pp_const hP hadm _ hL, Nat.cast_sub hk, Nat.cast_one,
      show (1 : ℝ) + ((k : ℝ) - 1) = k by ring, firstTSCe]
    ring
  have e : (ChainSt.node 0 :: (List.range ys.length).map fun u => ChainSt.node (n := n) (u + 1)) =
      (List.range (ys.length + 1)).map ChainSt.node := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  unfold ppSeq
  rw [e, List.map_map, List.range_succ, List.map_append, List.map_singleton]
  congr 1
  · conv_rhs => rw [← profileN_map_getD_range ys]
    exact List.map_congr_left fun u hu => hpu u (List.mem_range.1 hu)
  · rw [Function.comp_apply, hpL]

/-- **Present aggregate power on a product with a static component**
(`firstP_prodStatic_expSum`): `k` goals of each human in the static component add `κ ξ λ ld k`.

* `C`, `I`, `P`: capability, individual and present aggregate power (implicit)
* `h2`, `h3`: (C2a) and (C3) for `C` on the Round domain
* `lam`, `φ`: the coefficient `λ` and the function `φ` of `IPLogForm` (implicit)
* `hφ0`, `hφ1`: `φ 0 = 0` and `φ 1 = 1`
* `hform`: the sum form of `I` with `φ` and `λ ld`
* `h7`: (I7-S) for `I`
* `κ`, `ξ`: the coefficients of `PPLogSumForm` (implicit)
* `hP`: the log-sum form of `P` with `κ` and `ξ`
* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the types of the two models (implicit)
* `M₁`, `π₁`: the first model and its policy (implicit)
* `M₂`: the static component (implicit)
* `hA₁`: `M₁` and `π₁` are admissible
* `hM₂`: `M₂` is in the Round domain
* `hst`: `M₂` is static
* `hprod`: the product is in the Round domain
* `who`: the counted humans (implicit)
* `hnd`, `hne`: `who` has no repetitions and is not empty
* `k`: the number of goals (implicit)
* `x`, `t₂`: the states of the two models
* `hk`: every counted human has `k` goals at `t₂`

The result is `P.val (M₁.prodStatic M₂) (staticPolicy π₁) who (x, t₂) =
P.val M₁ π₁ who x + κ ξ (λ ld k)`. -/
theorem firstTSC_pp_prod (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) {κ ξ : ℝ}
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type} {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {π₁ : St₁ → FinDist ℝ Ar₁} {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ}
    (hA₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : (roundDomain ℝ) M₂) (hst : M₂.IsStatic)
    (hprod : (roundDomain ℝ) (M₁.prodStatic M₂)) {who : List (Fin n)} (hnd : who.Nodup)
    (hne : who ≠ []) {k : ℕ} (x : St₁) (t₂ : St₂) (hk : M₂.GoalCountIs who t₂ k) :
    P.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (x, t₂) =
      P.val M₁ π₁ who x + κ * ξ * (lam * Real.logb 2 k) := by
  have hAp : Adm (roundDomain ℝ) (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) :=
    ⟨hprod, staticPolicy_isPolicy M₂ hA₁.2⟩
  rw [hP _ _ ⟨_, _, _, _, _, _, _, _, _, hAp, hnd, hne, rfl, rfl⟩,
    hP _ _ ⟨_, _, _, _, _, _, _, _, x, hA₁, hnd, hne, rfl, rfl⟩, ipProfile, ipProfile,
    Multiset.map_coe, Multiset.map_coe, Multiset.sum_coe, Multiset.sum_coe, List.map_map,
    List.map_map, Function.comp_def, Function.comp_def,
    firstP_prodStatic_expSum h2 h3 hφ0 hφ1 hform h7 hA₁ hM₂ hst hprod x t₂ hk,
    Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' (firstP_exp_sum_pos ξ _ hne).ne',
    Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **The shifted sequence is realised**: the product of a model with the static component
`staticModel ℝ n j` realises the sequence of the model shifted by `κ ξ λ ld j`, with the value of
`T` on the product.

* `C`, `I`, `P`, `T`: capability, individual, present aggregate and trajectory-specific power
  (implicit)
* `h2`, `h3`: (C2a) and (C3) for `C` on the Round domain
* `lam`, `φ`: the coefficient `λ` and the function `φ` of `IPLogForm` (implicit)
* `hφ0`, `hφ1`: `φ 0 = 0` and `φ 1 = 1`
* `hform`: the sum form of `I` with `φ` and `λ ld`
* `h7`: (I7-S) for `I`
* `κ`, `ξ`: the coefficients of `PPLogSumForm` (implicit)
* `hP`: the log-sum form of `P` with `κ` and `ξ`
* `n`: the number of humans (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the types of the model (implicit)
* `M₁`, `π₁`: the model and its policy (implicit)
* `hA₁`: `M₁` and `π₁` are admissible
* `j`: the number of goals of the static component (implicit)
* `hj`: `0 < j`
* `who`: the counted humans (implicit)
* `hnd`, `hne`: `who` has no repetitions and is not empty
* `s`: the first state (implicit)
* `rest`: the later states (implicit)
* `hpos`: the play `s :: rest` has positive probability

The result is `TPAt P T (roundDomain ℝ)` of the shifted sequence and the value of `T` on the
product. -/
theorem firstTSC_prod_tpAt (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) {κ ξ : ℝ}
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    {n : ℕ} {St Ar Ah Γ : Type} {M₁ : RoundModel n St Ar Ah Γ ℝ} {π₁ : St → FinDist ℝ Ar}
    (hA₁ : Adm (roundDomain ℝ) M₁ π₁) {j : ℕ} (hj : 0 < j) {who : List (Fin n)}
    (hnd : who.Nodup) (hne : who ≠ []) {s : St} {rest : List St}
    (hpos : 0 < (M₁.restLaw π₁ M₁.joint s).toFinsupp rest) :
    TPAt P T (roundDomain ℝ)
      ((ppSeq P M₁ π₁ who s rest).map (· + κ * ξ * (lam * Real.logb 2 j)))
      (T.val (M₁.prodStatic (staticModel ℝ n j)) (RoundModel.staticPolicy π₁) who (s, ())
        (rest.map fun x => (x, ()))) := by
  have hM₂ := staticModel_wf (K := ℝ) n hj
  have hst := staticModel_isStatic ℝ n j
  have hprod := RoundModel.prodStatic_wf _ _ hA₁.1 hM₂
  have hAp : Adm (roundDomain ℝ) (M₁.prodStatic (staticModel ℝ n j))
      (RoundModel.staticPolicy π₁) := ⟨hprod, staticPolicy_isPolicy _ hA₁.2⟩
  have hk : (staticModel ℝ n j).GoalCountIs who () j := fun h _ => staticModel_goalCount ℝ _ j h
  have hinj : Function.Injective (List.map fun x : St => (x, ())) :=
    List.map_injective_iff.2 fun a b h => (Prod.mk.inj h).1
  have hplay : (M₁.prodStatic (staticModel ℝ n j)).IsPlay (s, ()) (rest.map fun x => (x, ())) := by
    refine RoundModel.isPlay_of_restLaw_pos hprod hAp.2 hprod.joint_joint ?_
    rw [prodStatic_restLaw_joint, FinDist.toFinsupp_map, Meas.map,
      Finsupp.mapDomain_apply_of_injective hinj]
    exact hpos
  refine ⟨_, _, _, _, _, _, _, _, _, _, hAp, hnd, hne, hplay, ?_, rfl⟩
  simp only [ppSeq, List.map_cons, List.map_map]
  congr 1
  · exact firstTSC_pp_prod h2 h3 hφ0 hφ1 hform h7 hP hA₁ hM₂ hst hprod hnd hne s () hk
  · exact List.map_congr_left fun x _ =>
      firstTSC_pp_prod h2 h3 hφ0 hφ1 hform h7 hP hA₁ hM₂ hst hprod hnd hne x () hk

/-- **The hypotheses of the core hold** for `firstTSCΦ P T` on the realised sequences, with `κ`
of `PPLogSumForm` and `c = κ ξ λ`: the chain models give `chain`, (T8-SC) with the static
components `staticModel ℝ (n + 1) j` gives `shift`, (T2a), (T3a), (T5b) and (T6) the order
fields, and (T8-S) at the product of `staticModel ℝ 1 1` with itself gives `zero`.

* `C`, `I`, `P`, `T`: capability, individual, present aggregate and trajectory-specific power
  (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `hIP`: `IPLogForm` for `C` and `I`
* `h7`: (I7-S) for `I`
* `hPP`: `PPLogSumForm` for `I` and `P`
* `t1`, `t2`, `t3`, `t5`, `t6`: (T1a), (T2a), (T3a), (T5b) and (T6) for `P` and `T`
* `t8`, `t8c`: (T8-S) and (T8-SC) for `T`

The result is the existence of `κ` and `c` with `FirstTSCHyp` for `firstTSCΦ P T` and the
realised sequences. -/
theorem firstTSC_hyp (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (t1 : AxiomT1a P T (roundDomain ℝ))
    (t2 : AxiomT2a P T (roundDomain ℝ)) (t3 : AxiomT3a P T (roundDomain ℝ))
    (t5 : AxiomT5b P T (roundDomain ℝ)) (t6 : AxiomT6 P T (roundDomain ℝ))
    (t8 : AxiomT8S T (roundDomain ℝ)) (t8c : AxiomT8SC T (roundDomain ℝ)) :
    ∃ κ c : ℝ, FirstTSCHyp (firstTSCΦ P T) (fun xs => ∃ v, TPAt P T (roundDomain ℝ) xs v) κ c := by
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hform⟩ := hIP
  obtain ⟨κ, ξ, hκ, hξ, hP⟩ := hPP
  have hfin : ∀ n : ℕ, List.finRange (n + 1) ≠ [] := fun n =>
    List.ne_nil_of_mem (List.mem_finRange 0)
  refine ⟨κ, κ * ξ * lam, ⟨hκ, by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- realised sequences of the chain model
    intro N k ys hN hk hys
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain ⟨vss, hseq⟩ := firstTSC_chain_seq h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hform hκ hξ hP n k
      hk ys hys
    have := (chainModel_tpAt P T n ys.length vss (fun _ => k - 1) (gacInv C)
      (List.nodup_finRange _) (hfin n)).1
    rw [hseq] at this
    exact ⟨_, this⟩
  · -- the shift by a static component, by (T8-SC)
    intro N k k' j ys ys' hN hk hk' hj hys hys'
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain ⟨vss, hseq⟩ := firstTSC_chain_seq h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hform hκ hξ hP n k
      hk ys hys
    obtain ⟨vss', hseq'⟩ := firstTSC_chain_seq h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hform hκ hξ hP n
      k' hk' ys' hys'
    have hj0 : 0 < j := hj
    have hM₂ := staticModel_wf (K := ℝ) (n + 1) hj0
    have hst := staticModel_isStatic ℝ (n + 1) j
    have hk2 : (staticModel ℝ (n + 1) j).GoalCountIs (List.finRange (n + 1)) () j :=
      fun h _ => staticModel_goalCount ℝ _ j h
    have hA₁ := chainModel_adm n ys.length vss (fun _ => k - 1) (gacInv C)
    have hA₁' := chainModel_adm n ys'.length vss' (fun _ => k' - 1) (gacInv C)
    have key := t8c _ unitPolicy (staticModel ℝ (n + 1) j) (List.finRange (n + 1)) (.node 0) _ ()
      _ unitPolicy (staticModel ℝ (n + 1) j) (List.finRange (n + 1)) (.node 0) _ () j hA₁ hM₂
      hst (RoundModel.prodStatic_wf _ _ hA₁.1 hM₂) (List.nodup_finRange _) (hfin n)
      (chainModel_isPlay _ _ _ _ _) hA₁' hM₂ hst (RoundModel.prodStatic_wf _ _ hA₁'.1 hM₂)
      (List.nodup_finRange _) (hfin n) (chainModel_isPlay _ _ _ _ _) rfl hk2 hk2
    have e1 := firstTSCΦ_eq t1 (chainModel_tpAt P T n ys.length vss (fun _ => k - 1) (gacInv C)
      (List.nodup_finRange _) (hfin n)).1
    have e1' := firstTSCΦ_eq t1 (chainModel_tpAt P T n ys'.length vss' (fun _ => k' - 1)
      (gacInv C) (List.nodup_finRange _) (hfin n)).1
    have e2 := firstTSCΦ_eq t1 (firstTSC_prod_tpAt (T := T) h2 h3 hφ0 hφ1 hform h7 hP hA₁ hj0
      (List.nodup_finRange _) (hfin n) (by rw [chainModel_restLaw_joint]; exact one_pos))
    have e2' := firstTSCΦ_eq t1 (firstTSC_prod_tpAt (T := T) h2 h3 hφ0 hφ1 hform h7 hP hA₁' hj0
      (List.nodup_finRange _) (hfin n) (by rw [chainModel_restLaw_joint]; exact one_pos))
    rw [hseq] at e1 e2
    rw [hseq'] at e1' e2'
    have hfun : (fun x : ℝ => x + κ * ξ * (lam * Real.logb 2 j)) =
        (· + κ * ξ * lam * Real.logb 2 j) := funext fun x => by ring
    rw [hfun] at e2 e2'
    rw [e1, e1', e2, e2']
    exact key
  · -- realised sequences are not empty
    rintro xs ⟨v, n, St, Ar, Ah, Γ, M, πr, who, s, rest, -, -, -, -, rfl, -⟩
    simp [ppSeq]
  · -- the tail of a realised sequence is realised
    rintro z xs ⟨v, n, St, Ar, Ah, Γ, M, πr, who, s, rest, hA, hnd, hne, hplay, hseq, -⟩ hxs
    cases rest with
    | nil =>
      simp only [ppSeq, List.map_cons, List.map_nil, List.cons.injEq] at hseq
      exact absurd hseq.2.symm hxs
    | cons s' rest' =>
      simp only [ppSeq, List.map_cons, List.cons.injEq] at hseq
      refine ⟨_, n, St, Ar, Ah, Γ, M, πr, who, s', rest', hA, hnd, hne, hplay.2.2, ?_, rfl⟩
      simp only [ppSeq, List.map_cons]
      exact hseq.2
  · -- (T2a), increasing
    rintro a b x y ⟨v, hv⟩ ⟨w, hw⟩ hxy
    rw [firstTSCΦ_eq t1 hv, firstTSCΦ_eq t1 hw]
    exact t2.1 a b x y v w hv hw hxy
  · -- (T2a), continuous
    rintro xs ⟨v, hv⟩ ε hε
    obtain ⟨δ, hδ, h⟩ := t2.2 xs v hv ε hε
    refine ⟨δ, hδ, fun ys ⟨w, hw⟩ hnear => ?_⟩
    rw [firstTSCΦ_eq t1 hv, firstTSCΦ_eq t1 hw]
    exact h ys w hw hnear
  · -- (T3a)
    rintro a b a' b' z z' hlen ⟨v, hv⟩ ⟨w, hw⟩ ⟨v', hv'⟩ ⟨w', hw'⟩
    rw [firstTSCΦ_eq t1 hv, firstTSCΦ_eq t1 hw, firstTSCΦ_eq t1 hv', firstTSCΦ_eq t1 hw']
    exact t3 a b a' b' z z' v w v' w' hlen hv hw hv' hw'
  · -- (T5b)
    rintro xs ys z ⟨a, ha⟩ ⟨b, hb⟩ ⟨a', ha'⟩ ⟨b', hb'⟩
    rw [firstTSCΦ_eq t1 ha, firstTSCΦ_eq t1 hb, firstTSCΦ_eq t1 ha', firstTSCΦ_eq t1 hb']
    exact t5 xs ys z a b a' b' ha hb ha' hb'
  · -- (T6)
    rintro zs x y hxy ⟨a, ha⟩ ⟨b, hb⟩
    rw [firstTSCΦ_eq t1 ha, firstTSCΦ_eq t1 hb]
    exact t6 zs x y a b hxy ha hb
  · -- `Φ [0] = 0`, by (T8-S)
    have hA : Adm (roundDomain ℝ) (staticModel ℝ 1 1) unitPolicy :=
      ⟨staticModel_wf 1 one_pos, unitPolicy_isPolicy _ fun _ => rfl⟩
    have hst := staticModel_isStatic ℝ 1 1
    have hD := RoundModel.prodStatic_wf _ _ hA.1 hA.1
    have hAD : Adm (roundDomain ℝ) ((staticModel ℝ 1 1).prodStatic (staticModel ℝ 1 1))
        (RoundModel.staticPolicy unitPolicy) := ⟨hD, staticPolicy_isPolicy _ hA.2⟩
    have hk1 : (staticModel ℝ 1 1).GoalCountIs [0] () 1 :=
      fun h _ => staticModel_goalCount ℝ _ 1 h
    have hfr : List.finRange 1 = [0] := by decide
    have p1 : P.val (staticModel ℝ 1 1) unitPolicy [0] () = 0 := by
      have := firstTSC_pp_const (n := 0) hP hA () (w := 0) fun h => by
        rw [firstP_static_ip_n h2 h3 hφ0 hφ1 hform 1 one_pos h]; simp
      rw [hfr] at this
      rw [this]; simp
    have p2 : P.val ((staticModel ℝ 1 1).prodStatic (staticModel ℝ 1 1))
        (RoundModel.staticPolicy unitPolicy) [0] ((), ()) = 0 := by
      rw [firstTSC_pp_prod h2 h3 hφ0 hφ1 hform h7 hP hA hA.1 hst hD (List.nodup_singleton _)
        (List.cons_ne_nil _ _) () () hk1, p1]
      simp
    have r1 : TPAt P T (roundDomain ℝ) [0] (T.val (staticModel ℝ 1 1) unitPolicy [0] () []) :=
      ⟨1, Unit, Unit, Unit, Fin 1, staticModel ℝ 1 1, unitPolicy, [0], (), [], hA,
        List.nodup_singleton _, List.cons_ne_nil _ _, rfl, by simp [ppSeq, p1], rfl⟩
    have r2 : TPAt P T (roundDomain ℝ) [0]
        (T.val ((staticModel ℝ 1 1).prodStatic (staticModel ℝ 1 1))
          (RoundModel.staticPolicy unitPolicy) [0] ((), ()) []) :=
      ⟨1, _, _, _, _, (staticModel ℝ 1 1).prodStatic (staticModel ℝ 1 1),
        RoundModel.staticPolicy unitPolicy, [0], ((), ()), [], hAD, List.nodup_singleton _,
        List.cons_ne_nil _ _, rfl, by simp [ppSeq, p2], rfl⟩
    have key := t8 (staticModel ℝ 1 1) unitPolicy (staticModel ℝ 1 1) unitPolicy () () [] hA hA
      hst hD rfl
    rw [List.map_nil] at key
    have a1 := firstTSCΦ_eq t1 r1
    have a2 := firstTSCΦ_eq t1 r2
    linarith

/-- **The forms of `T` from `IPLogForm` and `PPLogSumForm`** (`notes/phase-a-ptl-findings.md`,
Section 6.3): `firstTSC_core` gives `T = s · firstTCE γ η` on the realised sequences; `η < 0`
is the second form (`λ = s / (−η)`), `η > 0` the third (`λ = s / η`), and (T4a) excludes `η < 0`
(`FindingT4aForms`, at the sequences `[0]` and `[0, e(1, k)]`).

* `C`, `I`, `P`, `T`: capability, individual, present aggregate and trajectory-specific power
  (implicit)
* `hQ1`: the named hypothesis Q1 (`QuasiArithRepSeq`)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `hIP`: `IPLogForm` for `C` and `I`
* `h7`: (I7-S) for `I`
* `hPP`: `PPLogSumForm` for `I` and `P`
* `t1`, `t2`, `t3`, `t5`, `t6`: (T1a), (T2a), (T3a), (T5b) and (T6) for `P` and `T`
* `t8`, `t8c`: (T8-S) and (T8-SC) for `T`

The result is `TPSecondForm ∨ TPThirdForm`, and `TPThirdForm` under (T4a). -/
theorem firstTSC_forms (hQ1 : QuasiArithRepSeq) (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hIP : IPLogForm C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hPP : PPLogSumForm I P (roundDomain ℝ))
    (t1 : AxiomT1a P T (roundDomain ℝ)) (t2 : AxiomT2a P T (roundDomain ℝ))
    (t3 : AxiomT3a P T (roundDomain ℝ)) (t5 : AxiomT5b P T (roundDomain ℝ))
    (t6 : AxiomT6 P T (roundDomain ℝ)) (t8 : AxiomT8S T (roundDomain ℝ))
    (t8c : AxiomT8SC T (roundDomain ℝ)) :
    (TPSecondForm P T (roundDomain ℝ) ∨ TPThirdForm P T (roundDomain ℝ)) ∧
      (AxiomT4a P T (roundDomain ℝ) → TPThirdForm P T (roundDomain ℝ)) := by
  obtain ⟨κ, c, H⟩ := firstTSC_hyp h2 h3 h4 h5 hIP h7 hPP t1 t2 t3 t5 t6 t8 t8c
  obtain ⟨s, γ, η, hs, hγ, hγ1, hη, hΦ⟩ := firstTSC_core H hQ1
  have hv : ∀ xs v, TPAt P T (roundDomain ℝ) xs v → v = s * firstTCE γ η xs :=
    fun xs v h => (firstTSCΦ_eq t1 h).symm.trans (hΦ xs ⟨v, h⟩)
  have hforms : TPSecondForm P T (roundDomain ℝ) ∨ TPThirdForm P T (roundDomain ℝ) := by
    rcases lt_or_gt_of_ne hη with hη0 | hη0
    · refine Or.inl ⟨s / -η, γ, η, div_pos hs (neg_pos.2 hη0), hγ, hγ1, hη0, fun xs v h => ?_⟩
      rw [hv xs v h, firstTCE, firstTW]
      field_simp
    · refine Or.inr ⟨s / η, γ, η, div_pos hs hη0, hγ, hγ1, hη0, fun xs v h => ?_⟩
      rw [hv xs v h, firstTCE, firstTW]
      field_simp
  refine ⟨hforms, fun hT4 => hforms.resolve_left fun h2nd => ?_⟩
  have he : firstTSCe κ c 1 1 = 0 := by simp [firstTSCe]
  obtain ⟨v, hv0⟩ : ∃ v, TPAt P T (roundDomain ℝ) [0] v := by
    have := H.chain 1 1 [] le_rfl le_rfl (by simp)
    rwa [List.nil_append, he] at this
  refine (FindingT4aForms P T ⟨[0], v, hv0, fun B => ?_⟩ hT4).2 h2nd
  obtain ⟨k, hk, hkB⟩ := firstTSC_lift (κ := κ) H.hc (B + 1)
  obtain ⟨v', hv'⟩ := H.chain 1 k [0] le_rfl hk (by simp)
  exact ⟨_, v', by linarith, hv'⟩

end Model

/-! ### The repaired first theorem of the level T -/

section Claims

/-- **Repaired candidate first theorem of the level T** (ruling 112;
`notes/phase-a-ptl-findings.md`, Section 6.3): `FirstTheoremTRound` with the candidate axiom
(T8-SC) (`AxiomT8SC`, composition with a static component for several humans, cardinal, as
(P5-SC)) added to the hypotheses on `T`.  Status [proved in Lean, standard axioms only]:
`firstTheoremTRoundSC` below.

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`) and Q3
(`AdditiveOuter`) are arguments (rule 8a); for every capability object `C`, individual power
object `I`, aggregate `P` and trajectory-specific power `T` on the Round domain `roundDomain ℝ`,
the hypotheses are those of `FirstTheoremTRound` and (T8-SC) for `T`.

The result is that proposition: under them, `T` has `TPSecondForm` or `TPThirdForm` on the Round
domain, and `TPThirdForm` if (T4a) holds as well. -/
def FirstTheoremTRoundSC : Prop :=
  QuasiArithRepSeq → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (T : RoundTPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    AxiomP1a I P (roundDomain ℝ) → AxiomP2a I P (roundDomain ℝ) →
    AxiomP8S P (roundDomain ℝ) → AxiomP3a I P (roundDomain ℝ) →
    AxiomP4a I P (roundDomain ℝ) → AxiomP5SC P (roundDomain ℝ) →
    AxiomT1a P T (roundDomain ℝ) → AxiomT2a P T (roundDomain ℝ) →
    AxiomT3a P T (roundDomain ℝ) → AxiomT5b P T (roundDomain ℝ) →
    AxiomT6 P T (roundDomain ℝ) → AxiomT7d P T (roundDomain ℝ) → AxiomT8S T (roundDomain ℝ) →
    AxiomT8SC T (roundDomain ℝ) →
    (TPSecondForm P T (roundDomain ℝ) ∨ TPThirdForm P T (roundDomain ℝ)) ∧
      (AxiomT4a P T (roundDomain ℝ) → TPThirdForm P T (roundDomain ℝ))

end Claims

/-- **`FirstTheoremTRoundSC` holds** (proved in Lean): `firstTheoremIPRound` gives `IPLogForm`,
`firstTheoremPRoundSum` gives `PPLogSumForm`, and `firstTSC_forms` gives the forms.  (T7d) is
not used.

The theorem has no parameters. The result is the claim `FirstTheoremTRoundSC`, whose
hypotheses are named there. -/
theorem firstTheoremTRoundSC : FirstTheoremTRoundSC := by
  intro hQ1 hAO C I P T h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5 t1 t2 t3 t5 t6 _ t8
    t8c
  exact firstTSC_forms hQ1 h2 h3 h4 h5
    (firstTheoremIPRound hQ1 hAO C I h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7).1 i7
    (firstTheoremPRoundSum hQ1 hAO C I P h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 p1 p2 p8 p3 p4 p5)
    t1 t2 t3 t5 t6 t8 t8c

/-! ### Independence of (T8-SC) -/

section Indep

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **(T8-SC) is independent of the other hypotheses of `FirstTheoremTRoundSC`**
(`notes/phase-a-ptl-findings.md`, Section 6.3) [proved]: for `C` and `I` with the hypotheses
below, the log-sum aggregate `logSumPP I 1 1` (`firstPRoundSum_necessity`) and the
counter-model `firstTCounterTP I` (`firstTRound_counter`) satisfy every hypothesis of the claim
on `P` and `T` but (T8-SC), and (T4a), and `T` has neither the second nor the third form; (T8-SC)
fails (`firstTCounter_not_T8SC`). The capability and individual power of
`not_firstTheoremTRound` (trial) satisfy all the hypotheses on `C` and `I`.

* `C`: the capability object (implicit)
* `I`: individual power (implicit)
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1a), (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `hlog`: `IPLogForm` for `C` and `I`
* `i1`: (I1a) for `C` and `I`
* `h7`: (I7-S) for `I`

The result is the conjunction of (P1a), (P2a), (P8-S), (P3a), (P4a), (P5-SC), (T1a), (T2a),
(T3a), (T5b), (T6), (T7d), (T8-S) and (T4a), `¬ AxiomT8SC` and the negation of
`TPSecondForm ∨ TPThirdForm`. -/
theorem firstTSC_indep_T8SC (h1 : AxiomC1a C (roundDomain ℝ)) (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hlog : IPLogForm C I (roundDomain ℝ))
    (i1 : AxiomI1a C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ)) :
    AxiomP1a I (logSumPP I 1 1) (roundDomain ℝ) ∧ AxiomP2a I (logSumPP I 1 1) (roundDomain ℝ) ∧
      AxiomP8S (logSumPP I 1 1) (roundDomain ℝ) ∧ AxiomP3a I (logSumPP I 1 1) (roundDomain ℝ) ∧
      AxiomP4a I (logSumPP I 1 1) (roundDomain ℝ) ∧ AxiomP5SC (logSumPP I 1 1) (roundDomain ℝ) ∧
      AxiomT1a (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT2a (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT3a (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT5b (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT6 (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT7d (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT8S (firstTCounterTP I) (roundDomain ℝ) ∧
      AxiomT4a (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∧
      ¬ AxiomT8SC (firstTCounterTP I) (roundDomain ℝ) ∧
      ¬ (TPSecondForm (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ) ∨
        TPThirdForm (logSumPP I 1 1) (firstTCounterTP I) (roundDomain ℝ)) := by
  obtain ⟨p1, p2, p8, p3, p4, p5, -⟩ :=
    firstPRoundSum_necessity (κ := 1) (ξ := 1) h1 h2 h3 hlog i1 h7 one_pos one_pos
  obtain ⟨t1, t2, t3, t5, t6, t7, t8, t4, hno⟩ := firstTRound_counter h2 h3 h4 h5 hlog h7
  exact ⟨p1, p2, p8, p3, p4, p5, t1, t2, t3, t5, t6, t7, t8, t4,
    firstTCounter_not_T8SC h2 h3 hlog h7, hno⟩

end Indep

end SafeAgents
