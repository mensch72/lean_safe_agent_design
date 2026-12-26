import SafeAgents.Power.Axioms.Lottery
import SafeAgents.Power.Axioms.FirstGAC
import SafeAgents.Power.Axioms.FirstPRound
import SafeAgents.Power.Axioms.ProdStatic
import SafeAgents.Power.Axioms.LSelect
import SafeAgents.Power.Axioms.TForms
import SafeAgents.Axiomatics.Steps

/-!
# The first theorem of the level L from the forms of Propositions 2, 4 and 5: X10

Step X10 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.4), as library
theorems: the forms of `I`, `P` and `T` that the first theorems of the levels I, P and T conclude
(`IPLogForm`, `PPLogSumForm`, `TPThirdForm`) take the place of the hypotheses on `C`, `I`, `P`,
`T` beyond (C2a) to (C5a) and (I7-S); the claims, their composition and their proofs are in
`SafeAgents/Power/Axioms/FirstLRound.lean`.

* **Realised laws** (`firstL_realise`, `firstL_realise_law`, `firstL_real`): with the lottery
  model of X9 (`SafeAgents/Power/Axioms/Lottery.lean`), one step per branch and all humans
  alike, every finite lottery on ℝ is the law of `T` at a root; the individual powers in each
  branch (X7) place its value, and the number of humans is taken large enough for the lower end
  of the lottery (`firstL_exists_n`).
* **Steps (1) to (3) of 6.4** (`firstLOfLaw`, `firstL_rep`, `firstL_generator`): (L1a) makes `L`
  a function `Ψ` of the law; (L2a), (L3c) and Q1 give `Ψ = F (E f)`; (L4a) and Q2 give `f` affine
  or `±` exponential.
* **Step (4)** (`firstL_prod_law`, `firstL_K0`, `firstL_K_shift`): at `(s, t₂)` of a product
  with a static model the law of `T` is that at `s` shifted by `c ld k`, `k` the goal count at
  `t₂`; (L5-S) gives `Ψ δ_0 = 0`, (L4-SC) the shift equation of `K x = Ψ δ_x`, and the shift lemma
  `shift_linear` makes `K` linear.
* **The theorems** `firstL_forms_pos` (one of the three forms of Proposition 6 with `λ > 0`),
  `firstL_forms` (the conclusion of `FirstTheoremLRound`), `firstL_forms_RA` (with (L-RA): the
  third form with `λ > 0`) and `firstL_forms_T4` (with (L-T4): the third form).
* **Necessity in part** (`firstL_forms_necessity`): each of the three forms with `λ > 0` meets
  (L1a), the raising part of (L2a), (L3c) and (L4a). The continuity part of (L2a), (L4-SC) and
  (L5-S) are not covered here; they are in `SafeAgents/Power/Axioms/FirstLNec.lean`
  (`firstL_forms_necessity_full`), with "where the axioms do not select"
  (`firstL_forms_not_selected`).

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).

**Choices made here.** The form of `T` taken is the third form of Proposition 5, which
`FirstTheoremTRound` concludes under (T4a), a hypothesis of `FirstTheoremLRound`; under the third
form the values of `T` cover ℝ (the note's Section 6.4). The form of `P` is the log-sum form
(`PPLogSumForm`), the conclusion of `FirstTheoremPRoundSum`. (T8-S) is not used.
-/

namespace SafeAgents

open Set

/-! ### Arithmetic of the forms -/

/-- the discounted sum of three values.

* `γ`: the discount factor
* `a`, `b`, `c`: the three values

The result is `discSum γ [a, b, c] = a + γ b + γ² c`. -/
private theorem firstL_discSum_three (γ a b c : ℝ) :
    discSum γ [a, b, c] = a + γ * b + γ ^ 2 * c := by
  simp [discSum, List.mapIdx_cons, List.mapIdx_nil]
  ring

/-- the log-sum aggregate of a profile of `n + 1` equal individual powers `y`.

* `κ`: the factor of the aggregate
* `ξ`: the rate of the aggregate
* `n`: one less than the number of humans
* `y`: the common individual power

The result is `−κ ld ∑_h 2^(−ξ y) = −κ ld (n + 1) + κ ξ y`. -/
private theorem firstL_logSum_const (κ ξ : ℝ) (n : ℕ) (y : ℝ) :
    -κ * Real.logb 2 (((((List.finRange (n + 1)).map fun _ => y : List ℝ) : Multiset ℝ).map
      fun x => (2 : ℝ) ^ (-(ξ * x))).sum) = -κ * Real.logb 2 (n + 1) + κ * ξ * y := by
  rw [Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def, List.map_const',
    List.sum_replicate, List.length_finRange, nsmul_eq_mul,
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow two_pos (by norm_num)]
  push_cast
  ring

/-! ### Every finite lottery on the real line is a realised law of `T` -/

section Realise

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}

/-- **the lottery model realises a given finite lottery on the real line** where individual,
present aggregate and trajectory-specific power have the forms of Propositions 2, 4 and 5 (the
third): chains of length 1, `n + 1` humans with equal individual powers, `K` root and final goals
for each, and at the node 0 of the branch `i` the power `a_i ≥ 0`. With `D = ld (n + 1)`,
`e = η κ ξ` and `W = (1 + γ²) 2^(−e λ_I ld (1 + K))`, the value of `T` on the branch `i` is
`−λ_T (η κ D + ld (W + γ 2^(−e a_i)))`; for `η κ D ≥ −t₀/λ_T − ld γ` and `K` so large that `W`
lies below `2^(−t₁/λ_T − η κ D)`, every value in `[t₀, t₁]` is reached with `a_i ≥ 0`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lamI`: the factor `λ_I` of the form of individual power (implicit)
* `φ`: the generator of that form (implicit)
* `hlamI`: `0 < λ_I`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ_I ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `κ`: the factor of the form of present aggregate power (implicit)
* `ξ`: its rate (implicit)
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`
* `hP`: `P` is `−κ ld ∑_h 2^(−ξ I_h)` on realised pairs (the form of `PPLogSumForm`)
* `lamT`: the factor `λ_T` of the third form of Proposition 5 (implicit)
* `γ`: its discount factor (implicit)
* `η`: its rate (implicit)
* `hlamT`: `0 < λ_T`
* `hγ`: `0 < γ`
* `hη`: `0 < η`
* `hT`: `T` is `−λ_T ld ∑_u γ^u 2^(−η P(s_u))` on realised pairs (the form of `TPThirdForm`)
* `m`: the number of values of the lottery (implicit)
* `ts`: the values of the lottery
* `ps`: their probabilities
* `hps`: every `ps i` is non-negative
* `hsum`: `∑_i ps i = 1`
* `t₀`: a lower bound of the values (implicit)
* `t₁`: an upper bound of the values (implicit)
* `ht₀`: `t₀ ≤ ts i` for every `i`
* `ht₁`: `ts i ≤ t₁` for every `i`
* `n`: one less than the number of humans
* `hn`: `−t₀/λ_T − ld γ ≤ η κ ld (n + 1)`

The result is the existence of `K` and lists `vss` of capabilities for which the lottery model
`lotteryModel n m 1 vss (fun _ => K) (fun _ => K) ps (gacInv C)` with `unitPolicy` is admissible
and has, all humans counted, the law `∑_i ps i δ_{ts i}` of `T` at the root. -/
theorem firstL_realise (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lamI : ℝ} {φ : ℝ → ℝ}
    (hlamI : 0 < lamI) (hφc : ContinuousOn φ (Icc 0 1)) (hφm : StrictMonoOn φ (Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lamI * Real.logb 2 y) {κ ξ : ℝ}
    (hκ : 0 < κ) (hξ : 0 < ξ)
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    {lamT γ η : ℝ} (hlamT : 0 < lamT) (hγ : 0 < γ) (hη : 0 < η)
    (hT : TPOfSeq P T (roundDomain ℝ) fun xs =>
      -(lamT * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))))
    {m : ℕ} (ts ps : Fin m → ℝ) (hps : ∀ i, 0 ≤ ps i) (hsum : ∑ i, ps i = 1) {t₀ t₁ : ℝ}
    (ht₀ : ∀ i, t₀ ≤ ts i) (ht₁ : ∀ i, ts i ≤ t₁) (n : ℕ)
    (hn : -t₀ / lamT - Real.logb 2 γ ≤ η * κ * Real.logb 2 (n + 1)) :
    ∃ (K : ℕ) (vss : Fin m → ℕ → Fin (n + 1) → List ℝ),
      Adm (roundDomain ℝ) (lotteryModel n m 1 vss (fun _ => K) (fun _ => K) ps (gacInv C))
        unitPolicy ∧
      valueLaw ((lotteryModel n m 1 vss (fun _ => K) (fun _ => K) ps (gacInv C)).restLaw
          unitPolicy (lotteryModel n m 1 vss (fun _ => K) (fun _ => K) ps (gacInv C)).joint .root)
        (T.val (lotteryModel n m 1 vss (fun _ => K) (fun _ => K) ps (gacInv C)) unitPolicy
          (List.finRange (n + 1)) .root) =
        ∑ i, Finsupp.single (ts i) (ps i) := by
  set D := Real.logb 2 (n + 1) with hD
  set e := η * κ * ξ with he
  have he0 : 0 < e := by positivity
  -- the number `K` of root and final goals
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (1 + γ ^ 2) * (2 : ℝ) ^ (-(e * (lamI * Real.logb 2 (1 + K)))) <
      (2 : ℝ) ^ (-t₁ / lamT - η * κ * D) := by
    set M := (Real.logb 2 (1 + γ ^ 2) - (-t₁ / lamT - η * κ * D)) / (e * lamI)
    obtain ⟨K, hK⟩ := exists_nat_gt ((2 : ℝ) ^ M)
    refine ⟨K, ?_⟩
    have h1K : (2 : ℝ) ^ M < 1 + K := by linarith
    have hM : M < Real.logb 2 (1 + K) := by
      rw [← Real.logb_rpow (b := 2) (x := M) two_pos (by norm_num)]
      exact Real.logb_lt_logb one_lt_two (by positivity) h1K
    have hg : 0 < 1 + γ ^ 2 := by positivity
    rw [← Real.rpow_logb two_pos (by norm_num) hg, ← Real.rpow_add two_pos]
    refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
    have : (Real.logb 2 (1 + γ ^ 2) - (-t₁ / lamT - η * κ * D)) < e * lamI * Real.logb 2 (1 + K) :=
      by rw [div_lt_iff₀ (by positivity)] at hM; linarith
    nlinarith
  set W := (1 + γ ^ 2) * (2 : ℝ) ^ (-(e * (lamI * Real.logb 2 (1 + K)))) with hW
  have hW0 : 0 < W := by positivity
  set q : Fin m → ℝ := fun i => -ts i / lamT - η * κ * D with hq
  set u : Fin m → ℝ := fun i => ((2 : ℝ) ^ q i - W) / γ with hu
  have hqW : ∀ i, W < (2 : ℝ) ^ q i := fun i => hK.trans_le
    (Real.rpow_le_rpow_of_exponent_le one_le_two (by
      have := div_le_div_of_nonneg_right (ht₁ i) hlamT.le
      simp only [hq, neg_div]; linarith))
  have hqγ : ∀ i, (2 : ℝ) ^ q i ≤ γ := fun i => by
    rw [← Real.rpow_logb two_pos (by norm_num) hγ]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have := div_le_div_of_nonneg_right (ht₀ i) hlamT.le
    have hn' := hn
    rw [neg_div] at hn'
    simp only [hq, neg_div]; linarith
  have hu0 : ∀ i, 0 < u i := fun i => div_pos (by linarith [hqW i]) hγ
  have hu1 : ∀ i, u i ≤ 1 := fun i => (div_le_one hγ).2 (by linarith [hqγ i])
  set a : Fin m → ℝ := fun i => -Real.logb 2 (u i) / e with ha
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    div_nonneg (neg_nonneg.2 (Real.logb_nonpos one_lt_two (hu0 i).le (hu1 i))) he0.le
  have hau : ∀ i, (2 : ℝ) ^ (-(e * a i)) = u i := fun i => by
    rw [show -(e * a i) = Real.logb 2 (u i) by simp only [ha]; field_simp]
    exact Real.rpow_logb two_pos (by norm_num) (hu0 i)
  obtain ⟨vss, hadm, -, -, -, hlaw⟩ := lottery_realised h2 h3 h4 h5 hlamI hφc hφm hφ0 hφ1 hform
    hP hT n m 1 (fun i _ _ => a i) (fun i _ _ _ => ha0 i) (fun _ => K) (fun _ => K) ps hps hsum
  refine ⟨K, vss, hadm, hlaw.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  congr 1
  have hexp : ∀ y, (2 : ℝ) ^ (-(η * (-κ * D + κ * ξ * y))) =
      (2 : ℝ) ^ (η * κ * D) * (2 : ℝ) ^ (-(e * y)) := fun y => by
    rw [← Real.rpow_add two_pos]; congr 1; simp only [he]; ring
  simp only [lotterySeq, lotteryIP, List.range_succ, List.range_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, Nat.lt_irrefl, ite_false, zero_lt_one,
    ite_true]
  rw [firstL_logSum_const, firstL_logSum_const, ← hD, firstL_discSum_three, hexp, hexp, hau]
  have hsum3 : (2 : ℝ) ^ (η * κ * D) * (2 : ℝ) ^ (-(e * (lamI * Real.logb 2 (1 + K)))) +
      γ * ((2 : ℝ) ^ (η * κ * D) * u i) +
      γ ^ 2 * ((2 : ℝ) ^ (η * κ * D) * (2 : ℝ) ^ (-(e * (lamI * Real.logb 2 (1 + K))))) =
      (2 : ℝ) ^ (-ts i / lamT) := by
    have e1 : γ * u i = (2 : ℝ) ^ q i - W := by simp only [hu]; field_simp
    have e2 : (2 : ℝ) ^ (η * κ * D) * (2 : ℝ) ^ q i = (2 : ℝ) ^ (-ts i / lamT) := by
      rw [← Real.rpow_add two_pos]; congr 1; simp only [hq]; ring
    rw [← e2]
    linear_combination (2 : ℝ) ^ (η * κ * D) * e1
  rw [hsum3, Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- **every finite lottery on the real line is a realised law of `T`**, with `n + 1` humans for
every `n` that is large enough for a lower bound of its values (`firstL_realise`, the lottery
indexed by its support).

* `lamI`, `κ`, `lamT`, `γ`: a number (implicit)
* `φ`: a function of a number (implicit)
* `ξ`: how strongly the least powerful count (implicit)
* `η`: how strongly the times with the least power count (implicit)
* `hlamI`, `hφc`, `hφm`, `hφ0`: `0 < lamI`; `ContinuousOn φ (Set.Icc 0 1)`; `StrictMonoOn φ (Set.Icc
  0 1)`; `φ 0 = 0`
* `hφ1`, `hform`, `hκ`, `hξ`: `φ 1 = 1`; `IPSumForm C I (roundDomain ℝ) φ fun y ↦ lamI * Real.logb 2
  y`; `0 < κ`; `0 < ξ`
* `hlamT`, `hγ`, `hη`: `0 < lamT`; `0 < γ`; `0 < η`
* `hP`: `∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v → v = -κ * Real.logb 2
  (Multiset.map (fun x ↦ 2 ^ (-(ξ * x))) ms).sum`
* `hT`: `TPOfSeq P T (roundDomain ℝ) fun xs ↦ -(lamT * Real.logb 2 (discSum γ (List.map (fun x ↦ 2 ^
  (-(η * x))) xs)))`
* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific aggregate power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `lamI`, `φ` (implicit), `hlamI`, `hφc`, `hφm`, `hφ0`, `hφ1`, `hform`: the form of individual
  power, as in `firstL_realise`
* `κ`, `ξ` (implicit), `hκ`, `hξ`, `hP`: the form of present aggregate power, as there
* `lamT`, `γ`, `η` (implicit), `hlamT`, `hγ`, `hη`, `hT`: the third form of Proposition 5, as
  there
* `ℓ`: the lottery (implicit)
* `hℓ`: `ℓ` is a lottery on the real line (`finLotteries univ`)
* `t₀`: a lower bound of its values (implicit)
* `ht₀`: `t₀ ≤ x` for every value `x` of `ℓ`
* `n`: one less than the number of humans
* `hn`: `−t₀/λ_T − ld γ ≤ η κ ld (n + 1)`

The result is the existence of a model with `n + 1` humans, a policy and a state, admissible,
where the law of `T` (all humans counted) is `ℓ`. -/
theorem firstL_realise_law (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lamI : ℝ} {φ : ℝ → ℝ}
    (hlamI : 0 < lamI) (hφc : ContinuousOn φ (Icc 0 1)) (hφm : StrictMonoOn φ (Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lamI * Real.logb 2 y) {κ ξ : ℝ}
    (hκ : 0 < κ) (hξ : 0 < ξ)
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    {lamT γ η : ℝ} (hlamT : 0 < lamT) (hγ : 0 < γ) (hη : 0 < η)
    (hT : TPOfSeq P T (roundDomain ℝ) fun xs =>
      -(lamT * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))))
    {ℓ : Meas ℝ ℝ} (hℓ : ℓ ∈ finLotteries univ) {t₀ : ℝ} (ht₀ : ∀ x ∈ ℓ.support, t₀ ≤ x)
    (n : ℕ) (hn : -t₀ / lamT - Real.logb 2 γ ≤ η * κ * Real.logb 2 (n + 1)) :
    ∃ (St Ar Ah Γ : Type) (M : RoundModel (n + 1) St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar) (s : St),
      Adm (roundDomain ℝ) M π ∧
        valueLaw (M.restLaw π M.joint s) (T.val M π (List.finRange (n + 1)) s) = ℓ := by
  set e := ℓ.support.equivFin
  have hsupp : ∀ i, (e.symm i : ℝ) ∈ ℓ.support := fun i => (e.symm i).2
  obtain ⟨K, vss, hadm, hlaw⟩ := firstL_realise h2 h3 h4 h5 hlamI hφc hφm hφ0 hφ1 hform hκ hξ hP
    hlamT hγ hη hT (fun i => (e.symm i : ℝ)) (fun i => ℓ (e.symm i)) (fun i => hℓ.1 _)
    (by
      rw [Equiv.sum_comp e.symm (fun x => ℓ x), Finset.sum_coe_sort ℓ.support (fun x => ℓ x)]
      exact hℓ.2.1)
    (fun i => ht₀ _ (hsupp i))
    (fun i => (le_abs_self _).trans (Finset.single_le_sum (f := fun x => |x|)
      (fun x _ => abs_nonneg x) (hsupp i)))
    n hn
  refine ⟨_, _, _, _, _, _, _, hadm, hlaw.trans ?_⟩
  rw [Equiv.sum_comp e.symm (fun x => Finsupp.single (x : ℝ) (ℓ x)),
    Finset.sum_coe_sort ℓ.support (fun x => Finsupp.single x (ℓ x))]
  exact Finsupp.sum_single ℓ

/-- there are numbers of humans for which `firstL_realise_law` applies.

* `κ`, `lamT`, `γ`, `η`: the constants of the forms (implicit)
* `hκ`: `0 < κ`
* `hη`: `0 < η`
* `t₀`: the lower bound

The result is the existence of `n` with `−t₀/λ_T − ld γ ≤ η κ ld (n + 1)`. -/
theorem firstL_exists_n {κ lamT γ η : ℝ} (hκ : 0 < κ) (hη : 0 < η) (t₀ : ℝ) :
    ∃ n : ℕ, -t₀ / lamT - Real.logb 2 γ ≤ η * κ * Real.logb 2 (n + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 : ℝ) ^ ((-t₀ / lamT - Real.logb 2 γ) / (η * κ)))
  refine ⟨n, ?_⟩
  have h1 : (2 : ℝ) ^ ((-t₀ / lamT - Real.logb 2 γ) / (η * κ)) < n + 1 := by linarith
  have h2 : (-t₀ / lamT - Real.logb 2 γ) / (η * κ) < Real.logb 2 (n + 1) := by
    rw [← Real.logb_rpow (b := 2) (x := (-t₀ / lamT - Real.logb 2 γ) / (η * κ)) two_pos
      (by norm_num)]
    exact Real.logb_lt_logb one_lt_two (by positivity) h1
  rw [div_lt_iff₀ (by positivity)] at h2
  linarith

end Realise

/-! ### Long-term power as a function of the law -/

section OfLaw

variable {T : RoundTPObject ℝ} {L : RoundLPObject ℝ}

open Classical in
/-- **the long-term power of a law `ℓ` of `T`** (`Ψ ℓ` of `notes/phase-a-ptl-findings.md`,
Section 6.4, step (1)): the value of `L` at some realisation of `ℓ`, and 0 if there is none. By
(L1a) it does not depend on the realisation (`firstLOfLaw_eq`).

* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain
* `ℓ`: the law of `T`

The result is the real number `Ψ ℓ` (chosen classically). -/
noncomputable def firstLOfLaw (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (ℓ : Meas ℝ ℝ) : ℝ :=
  if h : ∃ v, LPAt T L (roundDomain ℝ) ℓ v then h.choose else 0

/-- by (L1a), a realisation of the law `ℓ` has the long-term power `firstLOfLaw T L ℓ`.

* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `h1`: (L1a) for `T`, `L` on the Round domain
* `ℓ`: the law (implicit)
* `v`: the value (implicit)
* `h`: `ℓ` is realised with the value `v` (`LPAt`)

The result is `firstLOfLaw T L ℓ = v`. -/
theorem firstLOfLaw_eq (h1 : AxiomL1a T L (roundDomain ℝ)) {ℓ : Meas ℝ ℝ} {v : ℝ}
    (h : LPAt T L (roundDomain ℝ) ℓ v) : firstLOfLaw T L ℓ = v := by
  have hex : ∃ v, LPAt T L (roundDomain ℝ) ℓ v := ⟨v, h⟩
  rw [firstLOfLaw, dite_eq_left hex]
  exact h1 _ _ _ hex.choose_spec h

/-- **a realised law is a lottery on the real line**: the image of the law of the trajectories,
a probability.

* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `ℓ`: the law (implicit)
* `v`: the value (implicit)
* `h`: `ℓ` is realised with the value `v` (`LPAt`)

The result is `ℓ ∈ finLotteries univ`. -/
theorem firstL_mem_of_lpAt {ℓ : Meas ℝ ℝ} {v : ℝ} (h : LPAt T L (roundDomain ℝ) ℓ v) :
    ℓ ∈ finLotteries univ := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, who, s, hA, -, -, rfl, -⟩ := h
  exact mem_finLotteries_iff.2
    ⟨((RoundModel.trajRestLaw_isProb hA.1 hA.2 hA.1.joint_joint s).map _).toFinsupp,
      fun _ _ => mem_univ _⟩

/-- **continuity of `Ψ` along a family of realised laws** (the continuous part of (L2a)): if the
laws `Λ x`, `x ∈ S`, are realised, bounded near each point by a common bound, and `Λ x`, `Λ y`
are within `δ` in the Lévy distance whenever `|y − x| < δ`, then `x ↦ Ψ (Λ x)` is continuous
on `S`.

* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `h1`: (L1a) for `T`, `L` on the Round domain
* `hc`: the continuous part of (L2a) (`LPContBounded`)
* `S`: the parameter set (implicit)
* `Λ`: the family of laws (implicit)
* `hreal`: every `Λ x`, `x ∈ S`, is realised
* `hbd`: near every `x ∈ S` the laws `Λ y` have a common bound
* `hnear`: `|y − x| < δ` gives `NearLaw δ (Λ x) (Λ y)`

The result is that `x ↦ firstLOfLaw T L (Λ x)` is continuous on `S`. -/
theorem firstL_continuousOn (h1 : AxiomL1a T L (roundDomain ℝ))
    (hc : LPContBounded T L (roundDomain ℝ)) {S : Set ℝ} {Λ : ℝ → Meas ℝ ℝ}
    (hreal : ∀ x ∈ S, ∃ v, LPAt T L (roundDomain ℝ) (Λ x) v)
    (hbd : ∀ x ∈ S, ∃ R : ℝ, ∀ y ∈ S, |y - x| < 1 → BoundedLaw R (Λ y))
    (hnear : ∀ x ∈ S, ∀ y ∈ S, ∀ δ : ℝ, |y - x| < δ → NearLaw δ (Λ x) (Λ y)) :
    ContinuousOn (fun x => firstLOfLaw T L (Λ x)) S := by
  refine Metric.continuousOn_iff.2 fun b hb ε hε => ?_
  obtain ⟨v, hv⟩ := hreal b hb
  obtain ⟨R, hR⟩ := hbd b hb
  obtain ⟨δ, hδ, H⟩ := hc _ _ hv R ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun a ha hab => ?_⟩
  obtain ⟨v', hv'⟩ := hreal a ha
  rw [Real.dist_eq] at hab ⊢
  rw [firstLOfLaw_eq h1 hv, firstLOfLaw_eq h1 hv']
  exact H _ _ hv' (hR a ha (hab.trans_le (min_le_right _ _)))
    (hnear b hb a ha δ (hab.trans_le (min_le_left _ _)))

/-- **`Ψ` on the sure outcomes is continuous** (the continuous part of (L2a), `nearLaw_single`),
where every sure outcome is realised.

* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `h1`: (L1a) for `T`, `L` on the Round domain
* `hc`: the continuous part of (L2a) (`LPContBounded`)
* `hreal`: every lottery on the real line is realised

The result is that `x ↦ firstLOfLaw T L δ_x` is continuous on the real line. -/
theorem firstL_cont_single (h1 : AxiomL1a T L (roundDomain ℝ))
    (hc : LPContBounded T L (roundDomain ℝ))
    (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, LPAt T L (roundDomain ℝ) ℓ v) :
    ContinuousOn (fun x : ℝ => firstLOfLaw T L (Finsupp.single x 1)) univ :=
  firstL_continuousOn h1 hc (fun x _ => hreal _ (single_mem_finLotteries (mem_univ x)))
    (fun x _ => ⟨|x| + 1, fun y _ hy z hz => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
      linarith [abs_sub_abs_le_abs_sub y x]⟩)
    fun _ _ _ _ _ h => nearLaw_single h

/-- **Step (2) of the note's Section 6.4: Q1 for lotteries on the real line.** Where every
lottery on the real line is a realised law of `T`, (L1a), (L2a) and (L3c) give the hypotheses of
`QuasiArithRepLottery` for `Ψ = firstLOfLaw T L` on `S = ℝ`: the monotone part of (L2a) between
sure outcomes, its continuous part on the sure outcomes (`nearLaw_single`) and along mixtures
(`nearLaw_mix`, laws bounded by the values of the two lotteries), and the independence from
(L3c) by `lotteryIndep_of_replace`.

* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `hQ`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `h1`: (L1a) for `T`, `L` on the Round domain
* `h2`: (L2a) for `T`, `L` on the Round domain
* `h3`: (L3c) for `T`, `L` on the Round domain
* `hreal`: every lottery on the real line is realised

The result is the existence of `f`, continuous and strictly increasing on ℝ, and `F`,
continuous and strictly increasing on the set of the expectations `E_ℓ f`, with
`firstLOfLaw T L ℓ = F (E_ℓ f)` for every lottery `ℓ` on ℝ. -/
theorem firstL_rep (hQ : QuasiArithRepLottery) (h1 : AxiomL1a T L (roundDomain ℝ))
    (h2 : AxiomL2a T L (roundDomain ℝ)) (h3 : AxiomL3c T L (roundDomain ℝ))
    (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, LPAt T L (roundDomain ℝ) ℓ v) :
    ∃ f F : ℝ → ℝ, ContinuousOn f univ ∧ StrictMonoOn f univ ∧
      ContinuousOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries univ) ∧
      StrictMonoOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries univ) ∧
      ∀ ℓ ∈ finLotteries univ, firstLOfLaw T L ℓ = F (ℓ.sum fun x w => w * f x) := by
  have real : ∀ {ℓ : Meas ℝ ℝ}, ℓ ∈ finLotteries univ →
      LPAt T L (roundDomain ℝ) ℓ (firstLOfLaw T L ℓ) := fun hℓ => by
    obtain ⟨v, hv⟩ := hreal _ hℓ
    rwa [firstLOfLaw_eq h1 hv]
  have hmono : ∀ x ∈ (univ : Set ℝ), ∀ y ∈ (univ : Set ℝ), x < y →
      firstLOfLaw T L (Finsupp.single x 1) < firstLOfLaw T L (Finsupp.single y 1) :=
    fun x _ y _ hxy => h2.1 _ _ _ _ (real (single_mem_finLotteries (mem_univ x)))
      (real (single_mem_finLotteries (mem_univ y))) ⟨0, 1, x, y, one_pos, hxy,
        (zero_add _).symm, (zero_add _).symm⟩
  have hmix : ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ,
      ContinuousOn (fun α : ℝ => firstLOfLaw T L (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1) := by
    intro ℓ₁ h₁ ℓ₂ h₂
    set R := (∑ z ∈ ℓ₁.support, |z|) + ∑ z ∈ ℓ₂.support, |z|
    have hR₁ : 0 ≤ ∑ z ∈ ℓ₁.support, |z| := Finset.sum_nonneg fun z _ => abs_nonneg z
    have hR₂ : 0 ≤ ∑ z ∈ ℓ₂.support, |z| := Finset.sum_nonneg fun z _ => abs_nonneg z
    refine firstL_continuousOn h1 h2.2 (Λ := fun α => α • ℓ₁ + (1 - α) • ℓ₂)
      (fun α hα => hreal _ (mix_mem_finLotteries h₁ h₂ hα)) (fun _ _ => ⟨R, fun α _ _ z hz => ?_⟩)
      fun _ hα _ _ _ h => nearLaw_mix h₁ h₂ hα h
    rcases Finset.mem_union.1 (Finsupp.support_add hz) with h | h
    · have := Finset.single_le_sum (f := fun x => |x|) (fun x _ => abs_nonneg x)
        (Finsupp.support_smul h)
      linarith
    · have := Finset.single_le_sum (f := fun x => |x|) (fun x _ => abs_nonneg x)
        (Finsupp.support_smul h)
      linarith
  have hnn : ∀ (x p : ℝ), 0 < p → ∀ z, 0 ≤ (Finsupp.single x p) z := fun x p hp z => by
    rw [Finsupp.single_apply]
    split_ifs <;> linarith
  have hrep : ∀ (μ₁ μ₂ : ℝ →₀ ℝ) (p x x' : ℝ), 0 < p → (∀ z, 0 ≤ μ₁ z) → (∀ z, 0 ≤ μ₂ z) →
      μ₁ + Finsupp.single x p ∈ finLotteries univ →
      μ₂ + Finsupp.single x p ∈ finLotteries univ →
      μ₁ + Finsupp.single x' p ∈ finLotteries univ →
      μ₂ + Finsupp.single x' p ∈ finLotteries univ →
      (firstLOfLaw T L (μ₁ + Finsupp.single x p) < firstLOfLaw T L (μ₂ + Finsupp.single x p) ↔
        firstLOfLaw T L (μ₁ + Finsupp.single x' p) <
          firstLOfLaw T L (μ₂ + Finsupp.single x' p)) :=
    fun μ₁ μ₂ p x x' hp _ _ m₁ m₂ m₃ m₄ =>
      h3 μ₁ μ₂ _ _ _ _ _ _ (hnn x p hp) (hnn x' p hp) (by simp [Meas.mass])
        (real m₁) (real m₂) (real m₃) (real m₄)
  exact hQ univ ordConnected_univ _ hmono (firstL_cont_single h1 h2.2 hreal) hmix
    (lotteryIndep_of_replace hrep hmix)

/-- the uniform lottery on the entries of a point of `ℝᴺ`, `N > 0`, is a lottery on ℝ.

* `N`: the number of entries (implicit)
* `hN`: `0 < N`
* `x`: the point

The result is `∑_i (1/N) δ_{x i} ∈ finLotteries univ`. -/
private theorem firstL_uniform_mem {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
    (∑ i, Finsupp.single (x i) (1 / (N : ℝ))) ∈ finLotteries univ := by
  refine ⟨fun a => ?_, ?_, fun _ _ => mem_univ _⟩
  · rw [Finsupp.finsetSum_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> positivity
  · rw [← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
    simp only [Finsupp.sum_single_index, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp

/-- the expectation of `f` under the uniform lottery on the entries of `x`.

* `N`: the number of entries (implicit)
* `x`: the point
* `f`: the function

The result is `E f = ∑_i (1/N) f (x i)`. -/
private theorem firstL_uniform_sum {N : ℕ} (x : Fin N → ℝ) (f : ℝ → ℝ) :
    (∑ i, Finsupp.single (x i) (1 / (N : ℝ))).sum (fun z w => w * f z) =
      ∑ i, 1 / (N : ℝ) * f (x i) := by
  rw [← Finsupp.sum_finsetSum_index] <;> simp [add_mul]

/-- **Step (3) of the note's Section 6.4: (L4a) on uniform lotteries is the hypothesis of
`InvariantGeneratorShift`**: where `Ψ = F (E f)` on the lotteries on ℝ, every lottery is
realised and (L4a) holds, a shift of all entries of two points of `ℝᴺ` by `d < 0` keeps the
ordering of the sums `∑ f (xᵢ)`; so `f` is affine or an exponential, up to an affine change.

* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `hG`: the named hypothesis Q2 (`InvariantGeneratorShift`)
* `h1`: (L1a) for `T`, `L` on the Round domain
* `h4`: (L4a) for `T`, `L` on the Round domain
* `hreal`: every lottery on the real line is realised
* `f`: the generator of the representation (implicit)
* `F`: the outer function of the representation (implicit)
* `hfc`: `f` is continuous on ℝ
* `hfm`: `f` is strictly increasing on ℝ
* `hFm`: `F` is strictly increasing on the set of the expectations `E_ℓ f`
* `hrep`: `firstLOfLaw T L ℓ = F (E_ℓ f)` for every lottery `ℓ` on ℝ

The result is the conclusion of `InvariantGeneratorShift` for `f`. -/
theorem firstL_generator (hG : InvariantGeneratorShift) (h1 : AxiomL1a T L (roundDomain ℝ))
    (h4 : AxiomL4a T L (roundDomain ℝ))
    (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, LPAt T L (roundDomain ℝ) ℓ v) {f F : ℝ → ℝ}
    (hfc : ContinuousOn f univ) (hfm : StrictMonoOn f univ)
    (hFm : StrictMonoOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries univ))
    (hrep : ∀ ℓ ∈ finLotteries univ, firstLOfLaw T L ℓ = F (ℓ.sum fun x w => w * f x)) :
    (∃ a b : ℝ, 0 < a ∧ ∀ x, f x = a * x + b) ∨
      (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, f x = a * Real.exp (r * x) + b) ∨
      (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, f x = -a * Real.exp (-(r * x)) + b) := by
  have real : ∀ {ℓ : Meas ℝ ℝ}, ℓ ∈ finLotteries univ →
      LPAt T L (roundDomain ℝ) ℓ (firstLOfLaw T L ℓ) := fun hℓ => by
    obtain ⟨v, hv⟩ := hreal _ hℓ
    rwa [firstLOfLaw_eq h1 hv]
  refine hG f (continuousOn_univ.1 hfc) (strictMonoOn_univ.1 hfm) fun N x y d hd hxy => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at hxy
  set U : (Fin N → ℝ) → Meas ℝ ℝ := fun z => ∑ i, Finsupp.single (z i) (1 / (N : ℝ))
  have hU : ∀ z, U z ∈ finLotteries univ := firstL_uniform_mem hN
  have hshift : ∀ z, Finsupp.mapDomain (fun t => t + d) (U z) = U fun i => z i + d := fun z => by
    simp only [U]
    rw [Finsupp.mapDomain_finsetSum]
    simp [Finsupp.mapDomain_single]
  have hE : ∀ z, (U z).sum (fun t w => w * f t) = 1 / (N : ℝ) * ∑ i, f (z i) := fun z => by
    rw [firstL_uniform_sum, Finset.mul_sum]
  have hmem : ∀ z, (U z).sum (fun t w => w * f t) ∈
      (fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries univ :=
    fun z => ⟨U z, hU z, rfl⟩
  have hNpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hlt : firstLOfLaw T L (U x) < firstLOfLaw T L (U y) := by
    rw [hrep _ (hU x), hrep _ (hU y)]
    exact hFm (hmem x) (hmem y) (by rw [hE, hE]; exact mul_lt_mul_of_pos_left hxy hNpos)
  have hlt' := h4 _ _ d _ _ _ _ hd (real (hU x)) (real (hU y))
    (by rw [hshift]; exact real (hU _)) (by rw [hshift]; exact real (hU _)) hlt
  rw [hrep _ (hU _), hrep _ (hU _)] at hlt'
  have := (hFm.lt_iff_lt (hmem _) (hmem _)).1 hlt'
  rw [hE, hE] at this
  exact lt_of_mul_lt_mul_left this hNpos.le

end OfLaw

/-! ### The law of `T` in a product with a static component -/

/-- the discounted sum is homogeneous.

* `γ`: the discount factor
* `c`: the factor
* `ys`: the values

The result is `discSum γ (ys.map (c * ·)) = c * discSum γ ys`. -/
private theorem firstL_discSum_mul (γ c : ℝ) (ys : List ℝ) :
    discSum γ (ys.map (c * ·)) = c * discSum γ ys := by
  induction ys with
  | nil => simp [discSum]
  | cons y ys ih =>
    rw [List.map_cons, discSum_cons, discSum_cons, ih]
    ring

/-- the discounted sum of positive values, not none, with `γ > 0`, is positive.

* `γ`: the discount factor (implicit)
* `hγ`: `0 < γ`
* `ys`: the values (implicit)
* `hne`: `ys ≠ []`
* `hpos`: every value is positive

The result is `0 < discSum γ ys`. -/
private theorem firstL_discSum_pos {γ : ℝ} (hγ : 0 < γ) {ys : List ℝ} (hne : ys ≠ [])
    (hpos : ∀ y ∈ ys, 0 < y) : 0 < discSum γ ys := by
  obtain ⟨y, ys, rfl⟩ := List.exists_cons_of_ne_nil hne
  rw [discSum_cons]
  exact add_pos_of_pos_of_nonneg (hpos y List.mem_cons_self) (mul_nonneg hγ.le
    (discSum_nonneg hγ.le fun z hz => (hpos z (List.mem_cons_of_mem _ hz)).le))

/-- **the third form of Proposition 5 under a shift of present aggregate power**: adding `d` to
every value of `P` adds `λ_T η d` to `−λ_T ld ∑_u γ^u 2^(−η P(s_u))`.

* `lamT`, `γ`, `η`: the constants of the form (implicit)
* `hγ`: `0 < γ`
* `xs`: the sequence of present aggregate power (implicit)
* `hne`: `xs ≠ []`
* `d`: the shift

The result is the equation of the value at `xs.map (· + d)` with the value at `xs` plus
`λ_T η d`. -/
private theorem firstL_third_shift {lamT γ η : ℝ} (hγ : 0 < γ) {xs : List ℝ} (hne : xs ≠ [])
    (d : ℝ) :
    -(lamT * Real.logb 2 (discSum γ ((xs.map (· + d)).map fun x => (2 : ℝ) ^ (-(η * x))))) =
      -(lamT * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))) +
        lamT * η * d := by
  have e : ((xs.map (· + d)).map fun x => (2 : ℝ) ^ (-(η * x))) =
      (xs.map fun x => (2 : ℝ) ^ (-(η * x))).map ((2 : ℝ) ^ (-(η * d)) * ·) := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp]
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  have hpos : 0 < discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))) :=
    firstL_discSum_pos hγ (by simpa using hne) fun y hy => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
      exact Real.rpow_pos_of_pos two_pos _
  rw [e, firstL_discSum_mul, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' hpos.ne',
    Real.logb_rpow two_pos (by norm_num)]
  ring

section Prod

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}

/-- **the law of `T` in a product with a static component is shifted** by `λ_T η κ ξ λ_I ld k`,
where the four forms hold: `I` by `λ_I ld k` (I7-S, `firstP_prodStatic_expSum`), `P` by
`κ ξ λ_I ld k`, `T` by `λ_T η` times that on every possible trajectory (`firstL_third_shift`),
and every trajectory of positive probability is possible (`isPlay_of_restLaw_pos`).

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific power (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lamI`: the factor of the form of individual power (implicit)
* `φ`: its generator (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hform`: `I` has the sum form `λ_I ld ∑_g φ(C^g)` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `κ`, `ξ`: the constants of the form of `P` (implicit)
* `hP`: `P` is `−κ ld ∑_h 2^(−ξ I_h)` on realised pairs
* `lamT`, `γ`, `η`: the constants of the third form of Proposition 5 (implicit)
* `hγ`: `0 < γ`
* `hT`: `T` has that form on realised pairs
* `n`: the number of humans (implicit)
* `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the types of the two models (implicit)
* `M₁`: the first model (implicit)
* `π₁`: its robot's policy (implicit)
* `M₂`: the static model (implicit)
* `hA₁`: `(M₁, π₁)` is admissible
* `hM₂`: `M₂` lies in the Round domain
* `hst`: `M₂` is static
* `hprod`: the product lies in the Round domain
* `who`: the counted humans (implicit)
* `hnd`: `who` has no repetitions
* `hne`: `who` is not empty
* `k`: the number of goals (implicit)
* `s`: the state of `M₁`
* `t₂`: the state of `M₂`
* `hk`: every counted human lies in `k` goals that contain `t₂`

The result is the equation of the law of `T` at `(s, t₂)` in the product with the image of the
law of `T` at `s` in `M₁` under `x ↦ x + λ_T η (κ ξ (λ_I ld k))`. -/
theorem firstL_prod_law (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lamI : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hform : IPSumForm C I (roundDomain ℝ) φ fun y => lamI * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) {κ ξ : ℝ}
    (hP : ∀ (ms : Multiset ℝ) (v : ℝ), PPAt I P (roundDomain ℝ) ms v →
      v = -κ * Real.logb 2 (ms.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    {lamT γ η : ℝ} (hγ : 0 < γ)
    (hT : TPOfSeq P T (roundDomain ℝ) fun xs =>
      -(lamT * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))))
    {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type} {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ}
    {π₁ : St₁ → FinDist ℝ Ar₁} {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ}
    (hA₁ : Adm (roundDomain ℝ) M₁ π₁) (hM₂ : (roundDomain ℝ) M₂) (hst : M₂.IsStatic)
    (hprod : (roundDomain ℝ) (M₁.prodStatic M₂)) {who : List (Fin n)} (hnd : who.Nodup)
    (hne : who ≠ []) {k : ℕ} (s : St₁) (t₂ : St₂) (hk : M₂.GoalCountIs who t₂ k) :
    valueLaw ((M₁.prodStatic M₂).restLaw (RoundModel.staticPolicy π₁)
        (M₁.prodStatic M₂).joint (s, t₂))
      (T.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)) =
      Finsupp.mapDomain (fun x => x + lamT * η * (κ * ξ * (lamI * Real.logb 2 k)))
        (valueLaw (M₁.restLaw π₁ M₁.joint s) (T.val M₁ π₁ who s)) := by
  have hAp : Adm (roundDomain ℝ) (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) :=
    ⟨hprod, staticPolicy_isPolicy M₂ hA₁.2⟩
  -- present aggregate power in the product
  have hpp : ∀ x, P.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (x, t₂) =
      P.val M₁ π₁ who x + κ * ξ * (lamI * Real.logb 2 k) := fun x => by
    rw [hP _ _ ⟨_, _, _, _, _, _, _, _, _, hAp, hnd, hne, rfl, rfl⟩,
      hP _ _ ⟨_, _, _, _, _, _, _, _, x, hA₁, hnd, hne, rfl, rfl⟩, ipProfile, ipProfile,
      Multiset.map_coe, Multiset.map_coe, Multiset.sum_coe, Multiset.sum_coe, List.map_map,
      List.map_map, Function.comp_def, Function.comp_def,
      firstP_prodStatic_expSum h2 h3 hφ0 hφ1 hform h7 hA₁ hM₂ hst hprod x t₂ hk,
      Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne' (firstP_exp_sum_pos ξ _ hne).ne',
      Real.logb_rpow two_pos (by norm_num)]
    ring
  set μ := (M₁.restLaw π₁ M₁.joint s).toFinsupp with hμ
  have hμ0 : ∀ r, 0 ≤ μ r :=
    ((RoundModel.trajRestLaw_isProb hA₁.1 hA₁.2 hA₁.1.joint_joint s).toFinsupp).1
  have hinj : Function.Injective (List.map fun x : St₁ => (x, t₂)) :=
    List.map_injective_iff.2 fun a b h => (Prod.mk.inj h).1
  rw [valueLaw, valueLaw, FinDist.toFinsupp_map, FinDist.toFinsupp_map, prodStatic_restLaw_joint,
    FinDist.toFinsupp_map, Meas.map, Meas.map, Meas.map, ← hμ, ← Finsupp.mapDomain_comp,
    ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr fun rest hrest => ?_
  have hpos : 0 < μ rest := lt_of_le_of_ne (hμ0 rest) (Ne.symm (Finsupp.mem_support_iff.1 hrest))
  have hplay : M₁.IsPlay s rest :=
    RoundModel.isPlay_of_restLaw_pos hA₁.1 hA₁.2 hA₁.1.joint_joint hpos
  have hplay' : (M₁.prodStatic M₂).IsPlay (s, t₂) (rest.map fun x => (x, t₂)) := by
    refine RoundModel.isPlay_of_restLaw_pos hprod hAp.2 hprod.joint_joint ?_
    rw [prodStatic_restLaw_joint, FinDist.toFinsupp_map, Meas.map, ← hμ,
      Finsupp.mapDomain_apply_of_injective hinj]
    exact hpos
  simp only [Function.comp]
  rw [hT _ _ ⟨_, _, _, _, _, _, _, _, _, _, hAp, hnd, hne, hplay', rfl, rfl⟩,
    hT _ _ ⟨_, _, _, _, _, _, _, _, _, _, hA₁, hnd, hne, hplay, rfl, rfl⟩]
  have hseq : ppSeq P (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) who (s, t₂)
      (rest.map fun x => (x, t₂)) =
      (ppSeq P M₁ π₁ who s rest).map (· + κ * ξ * (lamI * Real.logb 2 k)) := by
    simp only [ppSeq, List.map_cons, List.map_map, hpp]
    exact congrArg _ (List.map_congr_left fun x _ => hpp x)
  rw [hseq]
  beta_reduce
  rw [firstL_third_shift hγ (by simp [ppSeq])]

end Prod

/-! ### The steps on the forms of Propositions 2, 4 and 5 -/

section Steps

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
  {L : RoundLPObject ℝ}

/-- **every lottery on the real line is a realised law of `T`** where `I`, `P` and `T` have the
forms `IPLogForm`, `PPLogSumForm` and `TPThirdForm` (`firstL_realise_law`).

* `ℓ`: finitely many numbers with weights
* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: `IPLogForm C I` on the Round domain
* `hPP`: `PPLogSumForm I P` on the Round domain
* `hTP`: `TPThirdForm P T` on the Round domain
* `L`: the object of long-term power

The result is that every `ℓ ∈ finLotteries univ` is realised (`LPAt T L`) with some value. -/
theorem firstL_real (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (hPP : PPLogSumForm I P (roundDomain ℝ))
    (hTP : TPThirdForm P T (roundDomain ℝ)) (L : RoundLPObject ℝ) :
    ∀ ℓ ∈ finLotteries univ, ∃ v, LPAt T L (roundDomain ℝ) ℓ v := by
  obtain ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩ := hIP
  obtain ⟨κ, ξ, hκ, hξ, hP⟩ := hPP
  obtain ⟨lamT, γ, η, hlamT, hγ, -, hη, hT⟩ := hTP
  intro ℓ hℓ
  obtain ⟨n, hn⟩ := firstL_exists_n (lamT := lamT) (γ := γ) hκ hη (-∑ x ∈ ℓ.support, |x|)
  obtain ⟨St, Ar, Ah, Γ, M, π, s, hA, hlaw⟩ := firstL_realise_law h2 h3 h4 h5 hlamI hφc hφm hφ0
    hφ1 hform hκ hξ hP hlamT hγ hη hT hℓ (fun x hx => by
      have := Finset.single_le_sum (f := fun x => |x|) (fun x _ => abs_nonneg x) hx
      linarith [neg_abs_le x]) n hn
  exact ⟨_, n + 1, St, Ar, Ah, Γ, M, π, List.finRange (n + 1), s, hA, List.nodup_finRange _,
    List.ne_nil_of_mem (List.mem_finRange 0), hlaw, rfl⟩

/-- **`Ψ δ_0 = 0`, by (L5-S)**: in the one-human static model R4 with one goal the individual
power is `λ_I ld 1 = 0`, so `P = 0` and `T = 0`, and its product with itself has the same law
`δ_0` of `T` (`firstL_prod_law` with `k = 1`); (L5-S) then gives `Ψ δ_0 = 2 Ψ δ_0`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`: (C2a), (C3) for `C` on the Round domain
* `hIP`: `IPLogForm C I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `hPP`: `PPLogSumForm I P` on the Round domain
* `hTP`: `TPThirdForm P T` on the Round domain
* `h1`: (L1a) for `T`, `L` on the Round domain
* `h5`: (L5-S) for `L` on the Round domain

The result is `firstLOfLaw T L δ_0 = 0`. -/
theorem firstL_K0 (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (h1 : AxiomL1a T L (roundDomain ℝ)) (h5 : AxiomL5S L (roundDomain ℝ)) :
    firstLOfLaw T L (Finsupp.single 0 1) = 0 := by
  obtain ⟨lamI, φ, -, -, -, hφ0, hφ1, hform⟩ := hIP
  obtain ⟨κ, ξ, -, -, hP⟩ := hPP
  obtain ⟨lamT, γ, η, -, hγ, -, -, hT⟩ := hTP
  have hM := staticModel_wf (K := ℝ) 1 one_pos
  have hst := staticModel_isStatic ℝ 1 1
  have hA : Adm (roundDomain ℝ) (staticModel ℝ 1 1) unitPolicy :=
    ⟨hM, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hI : ∀ h, I.val (staticModel ℝ 1 1) unitPolicy h () = 0 := fun h => by
    rw [hform _ _ h _ hA, firstP_static_sum h2 h3 hφ0 hA hst h (), staticModel_goalCount, hφ1]
    simp
  have hPv : P.val (staticModel ℝ 1 1) unitPolicy [0] () = 0 := by
    rw [hP _ _ ⟨_, _, _, _, _, _, _, _, (), hA, List.nodup_singleton _, List.cons_ne_nil _ _, rfl,
      rfl⟩]
    simp [ipProfile, hI]
  have hTv : T.val (staticModel ℝ 1 1) unitPolicy [0] () [] = 0 := by
    rw [hT _ _ ⟨_, _, _, _, _, _, _, _, (), [], hA, List.nodup_singleton _, List.cons_ne_nil _ _,
      rfl, rfl, rfl⟩]
    simp [ppSeq, hPv, discSum]
  have hlaw : valueLaw ((staticModel ℝ 1 1).restLaw unitPolicy (staticModel ℝ 1 1).joint ())
      (T.val (staticModel ℝ 1 1) unitPolicy [0] ()) = Finsupp.single 0 1 := by
    rw [RoundModel.trajRestLaw_terminal rfl, valueLaw, FinDist.toFinsupp_map,
      FinDist.toFinsupp_pure, Meas.map, Meas.pure, Finsupp.mapDomain_single, hTv]
  have hprod := RoundModel.prodStatic_wf (staticModel ℝ 1 1) (staticModel ℝ 1 1) hM hM
  have hAp : Adm (roundDomain ℝ) ((staticModel ℝ 1 1).prodStatic (staticModel ℝ 1 1))
      (RoundModel.staticPolicy unitPolicy) := ⟨hprod, staticPolicy_isPolicy _ hA.2⟩
  have hlawp := firstL_prod_law (lamT := lamT) (η := η) h2 h3 hφ0 hφ1 hform h7 hP hγ hT hA hM hst
    hprod (List.nodup_singleton 0) (List.cons_ne_nil _ _) () ()
    (fun h _ => staticModel_goalCount ℝ 1 1 h)
  rw [hlaw] at hlawp
  simp only [Nat.cast_one, Real.logb_one, mul_zero, add_zero, Finsupp.mapDomain_single] at hlawp
  have e₁ := firstLOfLaw_eq h1 ⟨_, _, _, _, _, _, _, [0], (), hA, List.nodup_singleton _,
    List.cons_ne_nil _ _, hlaw, rfl⟩
  have e₂ := firstLOfLaw_eq h1 ⟨_, _, _, _, _, _, _, [0], ((), ()), hAp, List.nodup_singleton _,
    List.cons_ne_nil _ _, hlawp, rfl⟩
  have := h5 _ _ _ _ () () hA hA hst hprod
  linarith

/-- **the shift of `K x = Ψ δ_x` by (L4-SC)**: for `c = λ_T η κ ξ λ_I > 0`, every `x` and every
`k ≥ 1`, `K(x + c ld k) − K(x) = K(c ld k) − K(0)`. The sure outcomes `δ_x` and `δ_0` are
realised with one number of humans (`firstL_realise_law`), and their products with R4 with `k`
goals have the laws `δ_{x + c ld k}` and `δ_{c ld k}` (`firstL_prod_law`).

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: `IPLogForm C I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `hPP`: `PPLogSumForm I P` on the Round domain
* `hTP`: `TPThirdForm P T` on the Round domain
* `h1`: (L1a) for `T`, `L` on the Round domain
* `h4sc`: (L4-SC) for `L` on the Round domain

The result is the existence of `c > 0` with that equation for every `x` and `k ≥ 1`. -/
theorem firstL_K_shift (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (h1 : AxiomL1a T L (roundDomain ℝ)) (h4sc : AxiomL4SC L (roundDomain ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : ℝ) (k : ℕ), 1 ≤ k →
      firstLOfLaw T L (Finsupp.single (x + c * Real.logb 2 k) 1) -
          firstLOfLaw T L (Finsupp.single x 1) =
        firstLOfLaw T L (Finsupp.single (c * Real.logb 2 k) 1) -
          firstLOfLaw T L (Finsupp.single 0 1) := by
  obtain ⟨lamI, φ, hlamI, hφc, hφm, hφ0, hφ1, hform⟩ := hIP
  obtain ⟨κ, ξ, hκ, hξ, hP⟩ := hPP
  obtain ⟨lamT, γ, η, hlamT, hγ, -, hη, hT⟩ := hTP
  refine ⟨lamT * η * κ * ξ * lamI, by positivity, fun x k hk => ?_⟩
  obtain ⟨n, hn⟩ := firstL_exists_n (lamT := lamT) (γ := γ) hκ hη (-|x|)
  have hM₂ := staticModel_wf (K := ℝ) (n + 1) (show 0 < k by omega)
  have hst := staticModel_isStatic ℝ (n + 1) k
  have hgc : (staticModel ℝ (n + 1) k).GoalCountIs (List.finRange (n + 1)) () k :=
    fun h _ => staticModel_goalCount ℝ (n + 1) k h
  have hnd := List.nodup_finRange (n + 1)
  have hne : List.finRange (n + 1) ≠ [] := List.ne_nil_of_mem (List.mem_finRange 0)
  have key : ∀ (y : ℝ) {St Ar Ah Γ : Type} (M : RoundModel (n + 1) St Ar Ah Γ ℝ)
      (π : St → FinDist ℝ Ar) (s : St), Adm (roundDomain ℝ) M π →
      valueLaw (M.restLaw π M.joint s) (T.val M π (List.finRange (n + 1)) s) =
        Finsupp.single y 1 →
      (roundDomain ℝ) (M.prodStatic (staticModel ℝ (n + 1) k)) ∧
      firstLOfLaw T L (Finsupp.single y 1) = L.val M π (List.finRange (n + 1)) s ∧
      firstLOfLaw T L (Finsupp.single (y + lamT * η * κ * ξ * lamI * Real.logb 2 k) 1) =
        L.val (M.prodStatic (staticModel ℝ (n + 1) k)) (RoundModel.staticPolicy π)
          (List.finRange (n + 1)) (s, ()) := by
    intro y St Ar Ah Γ M π s hA hlaw
    have hprod := RoundModel.prodStatic_wf M (staticModel ℝ (n + 1) k) hA.1 hM₂
    have hAp : Adm (roundDomain ℝ) (M.prodStatic (staticModel ℝ (n + 1) k))
        (RoundModel.staticPolicy π) := ⟨hprod, staticPolicy_isPolicy _ hA.2⟩
    have hlawp := firstL_prod_law (lamT := lamT) (η := η) h2 h3 hφ0 hφ1 hform h7 hP hγ hT hA hM₂
      hst hprod hnd hne s () hgc
    rw [hlaw, Finsupp.mapDomain_single,
      show y + lamT * η * (κ * ξ * (lamI * Real.logb 2 k)) =
        y + lamT * η * κ * ξ * lamI * Real.logb 2 k by ring] at hlawp
    exact ⟨hprod, firstLOfLaw_eq h1 ⟨_, _, _, _, _, _, _, _, _, hA, hnd, hne, hlaw, rfl⟩,
      firstLOfLaw_eq h1 ⟨_, _, _, _, _, _, _, _, _, hAp, hnd, hne, hlawp, rfl⟩⟩
  obtain ⟨St, Ar, Ah, Γ, M, π, s, hA, hlaw⟩ := firstL_realise_law h2 h3 h4 h5 hlamI hφc hφm hφ0
    hφ1 hform hκ hξ hP hlamT hγ hη hT (single_mem_finLotteries (mem_univ x)) (fun z hz => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
      exact neg_abs_le x) n hn
  obtain ⟨St', Ar', Ah', Γ', M', π', s', hA', hlaw'⟩ := firstL_realise_law h2 h3 h4 h5 hlamI hφc
    hφm hφ0 hφ1 hform hκ hξ hP hlamT hγ hη hT (single_mem_finLotteries (mem_univ 0))
    (fun z hz => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
      exact neg_nonpos.2 (abs_nonneg x)) n hn
  obtain ⟨hprod, e₁, e₂⟩ := key x M π s hA hlaw
  obtain ⟨hprod', e₁', e₂'⟩ := key 0 M' π' s' hA' hlaw'
  have := h4sc M π (staticModel ℝ (n + 1) k) (List.finRange (n + 1)) s () M' π'
    (staticModel ℝ (n + 1) k) (List.finRange (n + 1)) s' () k hA hM₂ hst hprod hnd hne hA' hM₂ hst
    hprod' hnd hne rfl hgc hgc
  rw [zero_add] at e₂'
  rw [e₁, e₂, e₁', e₂']
  exact this

end Steps

/-! ### The first theorem of the level L from the forms of Propositions 2, 4 and 5 -/

/-- the expectation of an affine function of `g` under a lottery.

* `ℓ`: the lottery (implicit)
* `hℓ`: `ℓ` is a lottery on the real line
* `a`, `b`: the coefficients
* `g`: the function

The result is `E_ℓ (a g + b) = a E_ℓ g + b`. -/
private theorem firstL_sum_affine {ℓ : Meas ℝ ℝ} (hℓ : ℓ ∈ finLotteries univ) (a b : ℝ)
    (g : ℝ → ℝ) :
    (ℓ.sum fun x w => w * (a * g x + b)) = a * (ℓ.sum fun x w => w * g x) + b := by
  have hm : ∑ x ∈ ℓ.support, ℓ x = 1 := hℓ.2.1
  calc (ℓ.sum fun x w => w * (a * g x + b))
      = ∑ x ∈ ℓ.support, (a * (ℓ x * g x) + ℓ x * b) :=
        Finset.sum_congr rfl fun x _ => by ring
    _ = a * (ℓ.sum fun x w => w * g x) + (∑ x ∈ ℓ.support, ℓ x) * b := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
    _ = a * (ℓ.sum fun x w => w * g x) + b := by rw [hm, one_mul]

section Theorem

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
  {L : RoundLPObject ℝ}

/-- **The first theorem of the level L from the forms of Propositions 2, 4 and 5, with `λ > 0`**
(steps (1) to (4) of `notes/phase-a-ptl-findings.md`, Section 6.4, in the form proved here): where
`I`, `P` and `T` have the forms `IPLogForm`, `PPLogSumForm` and `TPThirdForm`, (L1a), (L2a),
(L3c), (L4a), (L4-SC) and (L5-S) give one of the three forms of Proposition 6 with `λ > 0`.
(1) `Ψ = firstLOfLaw` (L1a); every lottery on ℝ is realised (`firstL_real`); (2) Q1 gives
`Ψ = F (E f)` (`firstL_rep`); (3) (L4a) and Q2 give `f` affine or `±` exponential
(`firstL_generator`); (4) `K x = Ψ δ_x` has `K 0 = 0` (L5-S, `firstL_K0`) and
`K(x + c ld k) − K x = K(c ld k)` (L4-SC, `firstL_K_shift`), so `K x = κ x` with `κ > 0`
(`shift_linear`); with the certainty equivalent `z`, `f z = E_ℓ f`, `Ψ ℓ = F (f z) = κ z`, which
is `κ E T`, `(κ ln 2 / r) ld E e^{rT}` or `−(κ ln 2 / r) ld E e^{−rT}`.

* `hQ`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `hG`: the named hypothesis Q2 (`InvariantGeneratorShift`)
* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the object of present aggregate power (implicit)
* `T`: the object of trajectory-specific power (implicit)
* `L`: the object of long-term power (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`: `IPLogForm C I` on the Round domain (the conclusion of `FirstTheoremIPRound`)
* `h7`: (I7-S) for `I` on the Round domain
* `hPP`: `PPLogSumForm I P` on the Round domain (the conclusion of `FirstTheoremPRoundSum`)
* `hTP`: `TPThirdForm P T` on the Round domain (Proposition 5, third form)
* `l1`, `l2`, `l3`, `l4`: (L1a), (L2a), (L3c), (L4a) for `T`, `L` on the Round domain
* `l4sc`: (L4-SC) for `L` on the Round domain
* `l5`: (L5-S) for `L` on the Round domain

The result is that `L` is `λ E T`, or `λ ld E 2^(−ρT)` with `ρ < 0`, or `−λ ld E 2^(−ρT)` with
`ρ > 0`, with `λ > 0`, on the realised laws of `T` (`LPOfLaw`). -/
theorem firstL_forms_pos (hQ : QuasiArithRepLottery) (hG : InvariantGeneratorShift)
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (l1 : AxiomL1a T L (roundDomain ℝ)) (l2 : AxiomL2a T L (roundDomain ℝ))
    (l3 : AxiomL3c T L (roundDomain ℝ)) (l4 : AxiomL4a T L (roundDomain ℝ))
    (l4sc : AxiomL4SC L (roundDomain ℝ)) (l5 : AxiomL5S L (roundDomain ℝ)) :
    (∃ lam : ℝ, 0 < lam ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ => lam * ℓ.sum fun x w => w * x) ∨
    (∃ lam ρ : ℝ, 0 < lam ∧ ρ < 0 ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
      lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) ∨
    (∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))) := by
  have hreal := firstL_real h2 h3 h4 h5 hIP hPP hTP L
  have real : ∀ {ℓ : Meas ℝ ℝ}, ℓ ∈ finLotteries univ →
      LPAt T L (roundDomain ℝ) ℓ (firstLOfLaw T L ℓ) := fun hℓ => by
    obtain ⟨v, hv⟩ := hreal _ hℓ
    rwa [firstLOfLaw_eq l1 hv]
  obtain ⟨f, F, hfc, hfm, -, hFm, hrep⟩ := firstL_rep hQ l1 l2 l3 hreal
  have hgen := firstL_generator hG l1 l4 hreal hfc hfm hFm hrep
  have hK0 := firstL_K0 h2 h3 hIP h7 hPP hTP l1 l5
  obtain ⟨c, hc, hsh⟩ := firstL_K_shift h2 h3 h4 h5 hIP h7 hPP hTP l1 l4sc
  have hKc := firstL_cont_single l1 l2.2 hreal
  obtain ⟨κ, hκ⟩ := shift_linear (F := fun x : ℝ => firstLOfLaw T L (Finsupp.single x 1))
    (hKc.mono (subset_univ _)) hc fun x _ k hk => by
      have := hsh x k hk
      rw [hK0] at this
      linarith
  have hK : ∀ x, firstLOfLaw T L (Finsupp.single x 1) = κ * x := by
    intro x
    rcases le_or_gt 0 x with hx | hx
    · exact hκ x hx
    · obtain ⟨k, hk⟩ := exists_nat_gt ((2 : ℝ) ^ (-x / c))
      have h1 : (1 : ℝ) < (2 : ℝ) ^ (-x / c) :=
        Real.one_lt_rpow one_lt_two (div_pos (neg_pos.2 hx) hc)
      have hk1 : 1 ≤ k := Nat.one_le_cast.1 (h1.trans hk).le
      have hld : -x / c < Real.logb 2 k := by
        rw [← Real.logb_rpow (b := 2) (x := -x / c) two_pos (by norm_num)]
        exact Real.logb_lt_logb one_lt_two (by positivity) hk
      have hld' : -x < c * Real.logb 2 k := by rwa [div_lt_iff₀ hc, mul_comm] at hld
      have hld0 : 0 ≤ Real.logb 2 k := Real.logb_nonneg one_lt_two (by exact_mod_cast hk1)
      have := hsh x k hk1
      rw [hK0, sub_zero, hκ _ (by linarith), hκ _ (mul_nonneg hc.le hld0)] at this
      linarith
  have hκpos : 0 < κ := by
    have := l2.1 _ _ _ _ (real (single_mem_finLotteries (mem_univ 0)))
      (real (single_mem_finLotteries (mem_univ 1)))
      ⟨0, 1, 0, 1, one_pos, one_pos, (zero_add _).symm, (zero_add _).symm⟩
    rw [hK, hK] at this
    linarith
  have hFf : ∀ z, F (f z) = κ * z := fun z => by
    rw [← hK z, hrep _ (single_mem_finLotteries (mem_univ z)), lsel_sum_single, one_mul]
  have hval : ∀ ℓ v, LPAt T L (roundDomain ℝ) ℓ v →
      ℓ ∈ finLotteries univ ∧ v = F (ℓ.sum fun x w => w * f x) := fun ℓ v hv =>
    ⟨firstL_mem_of_lpAt hv, by rw [← firstLOfLaw_eq l1 hv, hrep _ (firstL_mem_of_lpAt hv)]⟩
  have hne : ∀ {ℓ : Meas ℝ ℝ}, ℓ ∈ finLotteries univ → ℓ ≠ 0 := fun hℓ h0 => by
    have := hℓ.2.1
    rw [h0] at this
    simp at this
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rcases hgen with ⟨a, b, -, hf⟩ | ⟨a, b, r, -, hr, hf⟩ | ⟨a, b, r, -, hr, hf⟩
  · refine Or.inl ⟨κ, hκpos, fun ℓ v hv => ?_⟩
    obtain ⟨hℓ, rfl⟩ := hval ℓ v hv
    have hE : (ℓ.sum fun x w => w * f x) = f (ℓ.sum fun x w => w * x) := by
      simp only [hf]
      exact firstL_sum_affine hℓ a b id
    rw [hE, hFf]
  · refine Or.inr (Or.inl ⟨κ * Real.log 2 / r, -r / Real.log 2, by positivity,
      div_neg_of_neg_of_pos (neg_neg_of_pos hr) hl2, fun ℓ v hv => ?_⟩)
    obtain ⟨hℓ, rfl⟩ := hval ℓ v hv
    have h2e : ∀ x, (2 : ℝ) ^ (-(-r / Real.log 2 * x)) = Real.exp (r * x) := fun x => by
      rw [Real.rpow_def_of_pos two_pos]
      congr 1
      field_simp
    have hS : 0 < ℓ.sum fun x w => w * Real.exp (r * x) :=
      lsel_sum_pos hℓ.1 (hne hℓ) fun x => Real.exp_pos _
    have hE : (ℓ.sum fun x w => w * f x) =
        f (Real.log (ℓ.sum fun x w => w * Real.exp (r * x)) / r) := by
      simp only [hf]
      rw [firstL_sum_affine hℓ a b fun x => Real.exp (r * x), mul_div_cancel₀ _ hr.ne',
        Real.exp_log hS]
    beta_reduce
    rw [hE, hFf]
    simp only [h2e, Real.logb]
    field_simp
  · refine Or.inr (Or.inr ⟨κ * Real.log 2 / r, r / Real.log 2, by positivity, by positivity,
      fun ℓ v hv => ?_⟩)
    obtain ⟨hℓ, rfl⟩ := hval ℓ v hv
    have h2e : ∀ x, (2 : ℝ) ^ (-(r / Real.log 2 * x)) = Real.exp (-(r * x)) := fun x => by
      rw [Real.rpow_def_of_pos two_pos]
      congr 1
      field_simp
    have hS : 0 < ℓ.sum fun x w => w * Real.exp (-(r * x)) :=
      lsel_sum_pos hℓ.1 (hne hℓ) fun x => Real.exp_pos _
    have hE : (ℓ.sum fun x w => w * f x) =
        f (-Real.log (ℓ.sum fun x w => w * Real.exp (-(r * x))) / r) := by
      simp only [hf]
      rw [firstL_sum_affine hℓ (-a) b fun x => Real.exp (-(r * x)),
        show -(r * (-Real.log (ℓ.sum fun x w => w * Real.exp (-(r * x))) / r)) =
          Real.log (ℓ.sum fun x w => w * Real.exp (-(r * x))) by field_simp,
        Real.exp_log hS]
    beta_reduce
    rw [hE, hFf]
    simp only [h2e, Real.logb]
    field_simp

/-- **The first theorem of the level L from the forms of Propositions 2, 4 and 5** (the
conclusion of `FirstTheoremLRound`, `notes/phase-a-ptl-findings.md`, Section 6.4): where `I`, `P`
and `T` have the forms `IPLogForm`, `PPLogSumForm` and `TPThirdForm`, (L1a), (L2a), (L3c),
(L4a), (L4-SC) and (L5-S) give one of the three forms of Proposition 6 (`firstL_forms_pos`, which
gives `λ > 0`).

* `hQ`, `hG`: the named hypotheses Q1 for lotteries and Q2
* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`, `h7`, `hPP`, `hTP`: `IPLogForm C I`, (I7-S), `PPLogSumForm I P`, `TPThirdForm P T` on
  the Round domain
* `l1`, `l2`, `l3`, `l4`, `l4sc`, `l5`: (L1a), (L2a), (L3c), (L4a), (L4-SC), (L5-S) on the Round
  domain

The result is `LPFirstForm T L ∨ LPSecondForm T L ∨ LPThirdForm T L` on the Round domain. -/
theorem firstL_forms (hQ : QuasiArithRepLottery) (hG : InvariantGeneratorShift)
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (l1 : AxiomL1a T L (roundDomain ℝ)) (l2 : AxiomL2a T L (roundDomain ℝ))
    (l3 : AxiomL3c T L (roundDomain ℝ)) (l4 : AxiomL4a T L (roundDomain ℝ))
    (l4sc : AxiomL4SC L (roundDomain ℝ)) (l5 : AxiomL5S L (roundDomain ℝ)) :
    LPFirstForm T L (roundDomain ℝ) ∨ LPSecondForm T L (roundDomain ℝ) ∨
      LPThirdForm T L (roundDomain ℝ) := by
  rcases firstL_forms_pos hQ hG h2 h3 h4 h5 hIP h7 hPP hTP l1 l2 l3 l4 l4sc l5 with
    ⟨lam, hl, h⟩ | ⟨lam, ρ, hl, hρ, h⟩ | ⟨lam, ρ, hl, hρ, h⟩
  · exact Or.inl ⟨lam, hl.ne', h⟩
  · exact Or.inr (Or.inl ⟨lam, ρ, hl.ne', hρ, h⟩)
  · exact Or.inr (Or.inr ⟨lam, ρ, hl.ne', hρ, h⟩)

/-- the lottery with mass `1/2` at `x` and at `y` is a lottery on the real line.

* `x`, `y`: the two values

The result is `δ_x / 2 + δ_y / 2 ∈ finLotteries univ`. -/
private theorem firstL_half_mem (x y : ℝ) :
    (Finsupp.single x (1 / 2) + Finsupp.single y (1 / 2) : Meas ℝ ℝ) ∈ finLotteries univ := by
  have := mix_mem_finLotteries (single_mem_finLotteries (mem_univ x))
    (single_mem_finLotteries (mem_univ y)) (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [Finsupp.smul_single_one, Finsupp.smul_single_one] at this
  convert this using 3
  norm_num

/-- **The first theorem of the level L with (L-RA), from the forms of Propositions 2, 4 and 5**
(the conclusion of `FirstTheoremLRoundRA`, `notes/phase-a-ptl-findings.md`, Section 6.4): with
(L-RA) added, `L` has the third form of Proposition 6 with `λ > 0`.  Every lottery is realised
(`firstL_real`), so the spread `δ_1 ↦ δ_0 / 2 + δ_2 / 2` is realised; (L-RA) excludes the first
form (`FindingLRAFirst`) and the second with `λ > 0` (`FindingLRASecond`).

* `hQ`, `hG`: the named hypotheses Q1 for lotteries and Q2
* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`, `h7`, `hPP`, `hTP`: `IPLogForm C I`, (I7-S), `PPLogSumForm I P`, `TPThirdForm P T` on
  the Round domain
* `l1`, `l2`, `l3`, `l4`, `l4sc`, `l5`: (L1a), (L2a), (L3c), (L4a), (L4-SC), (L5-S) on the Round
  domain
* `lRA`: (L-RA) for `T`, `L` on the Round domain

The result is that `L` is `−λ ld E 2^(−ρT)` with `λ > 0`, `ρ > 0` on the realised laws of `T`. -/
theorem firstL_forms_RA (hQ : QuasiArithRepLottery) (hG : InvariantGeneratorShift)
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (l1 : AxiomL1a T L (roundDomain ℝ)) (l2 : AxiomL2a T L (roundDomain ℝ))
    (l3 : AxiomL3c T L (roundDomain ℝ)) (l4 : AxiomL4a T L (roundDomain ℝ))
    (l4sc : AxiomL4SC L (roundDomain ℝ)) (l5 : AxiomL5S L (roundDomain ℝ))
    (lRA : AxiomLRA T L (roundDomain ℝ)) :
    ∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) := by
  have hreal := firstL_real h2 h3 h4 h5 hIP hPP hTP L
  have hspread : ∃ (ℓ ℓ' : Meas ℝ ℝ) (v v' : ℝ), LPAt T L (roundDomain ℝ) ℓ v ∧
      LPAt T L (roundDomain ℝ) ℓ' v' ∧ SpreadsLaw ℓ ℓ' := by
    obtain ⟨v, hv⟩ := hreal (0 + Finsupp.single 1 (1 / 2 + 1 / 2)) (by
      rw [zero_add]; norm_num; exact single_mem_finLotteries (mem_univ 1))
    obtain ⟨v', hv'⟩ := hreal (0 + Finsupp.single 0 (1 / 2) + Finsupp.single 2 (1 / 2)) (by
      rw [zero_add]; exact firstL_half_mem 0 2)
    exact ⟨_, _, v, v', hv, hv', 0, 1, 0, 2, 1 / 2, 1 / 2, fun _ => le_rfl, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num, rfl, rfl⟩
  rcases firstL_forms_pos hQ hG h2 h3 h4 h5 hIP h7 hPP hTP l1 l2 l3 l4 l4sc l5 with
    ⟨lam, hl, h⟩ | ⟨lam, ρ, hl, hρ, h⟩ | h
  · exact absurd lRA ((FindingLRAFirst T L ⟨lam, hl.ne', h⟩).2 hspread)
  · exact absurd ((FindingLRASecond T L lam ρ hl.ne' hρ h).2 hspread
      (axiomLRAw_of_axiomLRA lRA)) (not_lt.2 hl.le)
  · exact h

/-- **The first theorem of the level L with (L-T4), from the forms of Propositions 2, 4 and 5**
(the conclusion of `FirstTheoremLRoundT4`, `notes/phase-a-ptl-findings.md`, Section 6.4): with
(L-T4) added, `L` has the third form of Proposition 6.  Every lottery is realised
(`firstL_real`), so `δ_0 / 2 + δ_y / 2` is realised for every `y`; (L-T4) excludes the first and
second forms (`FindingLT4Forms`).

* `hQ`, `hG`: the named hypotheses Q1 for lotteries and Q2
* `C`, `I`, `P`, `T`, `L`: the objects of the levels C, I, P, T and L (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a), (C5a) for `C` on the Round domain
* `hIP`, `h7`, `hPP`, `hTP`: `IPLogForm C I`, (I7-S), `PPLogSumForm I P`, `TPThirdForm P T` on
  the Round domain
* `l1`, `l2`, `l3`, `l4`, `l4sc`, `l5`: (L1a), (L2a), (L3c), (L4a), (L4-SC), (L5-S) on the Round
  domain
* `lT4`: (L-T4) for `T`, `L` on the Round domain

The result is `LPThirdForm T L` on the Round domain. -/
theorem firstL_forms_T4 (hQ : QuasiArithRepLottery) (hG : InvariantGeneratorShift)
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hIP : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ))
    (hPP : PPLogSumForm I P (roundDomain ℝ)) (hTP : TPThirdForm P T (roundDomain ℝ))
    (l1 : AxiomL1a T L (roundDomain ℝ)) (l2 : AxiomL2a T L (roundDomain ℝ))
    (l3 : AxiomL3c T L (roundDomain ℝ)) (l4 : AxiomL4a T L (roundDomain ℝ))
    (l4sc : AxiomL4SC L (roundDomain ℝ)) (l5 : AxiomL5S L (roundDomain ℝ))
    (lT4 : AxiomLT4 T L (roundDomain ℝ)) : LPThirdForm T L (roundDomain ℝ) := by
  have hreal := firstL_real h2 h3 h4 h5 hIP hPP hTP L
  have hbr : ∃ (μ : Meas ℝ ℝ) (p y₀ v₀ : ℝ), (∀ u, 0 ≤ μ u) ∧ 0 < p ∧ p < 1 ∧
      LPAt T L (roundDomain ℝ) (μ + Finsupp.single y₀ p) v₀ ∧
      ∀ B : ℝ, ∃ y v : ℝ, B < y ∧ LPAt T L (roundDomain ℝ) (μ + Finsupp.single y p) v := by
    obtain ⟨v₀, hv₀⟩ := hreal _ (firstL_half_mem 0 0)
    refine ⟨Finsupp.single 0 (1 / 2), 1 / 2, 0, v₀, fun u => ?_, by norm_num, by norm_num, hv₀,
      fun B => ?_⟩
    · rw [Finsupp.single_apply]; split_ifs <;> norm_num
    · obtain ⟨v, hv⟩ := hreal _ (firstL_half_mem 0 (B + 1))
      exact ⟨B + 1, v, by linarith, hv⟩
  obtain ⟨hn1, hn2⟩ := FindingLT4Forms T L hbr lT4
  rcases firstL_forms hQ hG h2 h3 h4 h5 hIP h7 hPP hTP l1 l2 l3 l4 l4sc l5 with h | h | h
  · exact absurd h hn1
  · exact absurd h hn2
  · exact h

end Theorem

/-! ### Necessity: the three forms meet (L1a), the raising part of (L2a), (L3c) and (L4a) -/

section Necessity

variable {T : RoundTPObject ℝ} {L : RoundLPObject ℝ}

/-- an expected-utility form `L = H (E g)`, with `g` strictly increasing, `H` strictly increasing
on a set `S` that holds `E g` of every lottery, and every shift of `g` affine in `g`, meets
(L1a), the raising part of (L2a), (L3c) and (L4a).

* `T`, `L`: the objects of the levels T and L (implicit)
* `H`: the outer function (implicit)
* `g`: the utility (implicit)
* `S`: the set on which `H` is strictly increasing (implicit)
* `hΨ`: `L = H (E g)` on the realised laws of `T` (`LPOfLaw`)
* `hg`: `g` is strictly increasing
* `hH`: `H` is strictly increasing on `S`
* `hS`: `E_ℓ g ∈ S` for every lottery `ℓ` on ℝ
* `hsh`: for every `δ`, `g(x + δ) = a g x + b` for some `a > 0`, `b`

The result is (L1a), `LPRaises` (the raising part of (L2a)), (L3c) and (L4a) for `T`, `L` on
the Round domain. -/
private theorem firstL_nec_eu {H g : ℝ → ℝ} {S : Set ℝ}
    (hΨ : LPOfLaw T L (roundDomain ℝ) fun ℓ => H (ℓ.sum fun x w => w * g x))
    (hg : StrictMono g) (hH : StrictMonoOn H S)
    (hS : ∀ ℓ ∈ finLotteries univ, (ℓ.sum fun x w => w * g x) ∈ S)
    (hsh : ∀ δ : ℝ, ∃ a b : ℝ, 0 < a ∧ ∀ x, g (x + δ) = a * g x + b) :
    AxiomL1a T L (roundDomain ℝ) ∧ LPRaises T L (roundDomain ℝ) ∧
      AxiomL3c T L (roundDomain ℝ) ∧ AxiomL4a T L (roundDomain ℝ) := by
  have mem : ∀ {ℓ v}, LPAt T L (roundDomain ℝ) ℓ v → (ℓ.sum fun x w => w * g x) ∈ S :=
    fun hv => hS _ (firstL_mem_of_lpAt hv)
  refine ⟨fun ℓ v v' hv hv' => by rw [hΨ _ _ hv, hΨ _ _ hv'], ?_, ?_, ?_⟩
  · rintro ℓ ℓ' v v' hv hv' ⟨μ, p, x, y, hp, hxy, rfl, rfl⟩
    have h1 := mem hv
    have h2 := mem hv'
    rw [hΨ _ _ hv, hΨ _ _ hv']
    beta_reduce
    rw [lsel_sum_add, lsel_sum_single] at h1 h2
    rw [lsel_sum_add, lsel_sum_single, lsel_sum_add, lsel_sum_single]
    exact hH h1 h2 (by linarith [mul_lt_mul_of_pos_left (hg hxy) hp])
  · intro μ₁ μ₂ ρ ρ' v₁ v₂ v₁' v₂' _ _ _ hv₁ hv₂ hv₁' hv₂'
    have m₁ := mem hv₁
    have m₂ := mem hv₂
    have m₁' := mem hv₁'
    have m₂' := mem hv₂'
    rw [hΨ _ _ hv₁, hΨ _ _ hv₂, hΨ _ _ hv₁', hΨ _ _ hv₂']
    beta_reduce
    rw [lsel_sum_add] at m₁ m₂ m₁' m₂'
    rw [lsel_sum_add, lsel_sum_add, lsel_sum_add, lsel_sum_add, hH.lt_iff_lt m₁ m₂,
      hH.lt_iff_lt m₁' m₂']
    constructor <;> intro h <;> linarith
  · intro ℓ ℓ' δ a b a' b' _ ha hb ha' hb' hab
    obtain ⟨c, d, hc, hcd⟩ := hsh δ
    have hE : ∀ {ℓ₀ : Meas ℝ ℝ}, ℓ₀ ∈ finLotteries univ →
        ((Finsupp.mapDomain (fun x => x + δ) ℓ₀).sum fun x w => w * g x) =
          c * (ℓ₀.sum fun x w => w * g x) + d := fun hℓ₀ => by
      rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
      simp only [hcd]
      exact firstL_sum_affine hℓ₀ c d g
    have m₁ := mem ha
    have m₂ := mem hb
    have m₁' := mem ha'
    have m₂' := mem hb'
    rw [hΨ _ _ ha, hΨ _ _ hb] at hab
    rw [hΨ _ _ ha', hΨ _ _ hb']
    beta_reduce at hab ⊢
    rw [hE (firstL_mem_of_lpAt ha)] at m₁' ⊢
    rw [hE (firstL_mem_of_lpAt hb)] at m₂' ⊢
    exact hH m₁' m₂' (by
      have := (hH.lt_iff_lt m₁ m₂).1 hab
      nlinarith)

/-- **Necessity in part** (`notes/phase-a-ptl-findings.md`, Section 6.4, "where the axioms do
not select"): each of the three forms of Proposition 6 with `λ > 0` (the conclusion of
`firstL_forms_pos`) meets (L1a), the raising part of (L2a) (`LPRaises`), (L3c) and (L4a), on the
Round domain, for every `T`.  The continuity part of (L2a), (L4-SC) and (L5-S) are not covered
here (see `firstL_forms_necessity_full`).

* `T`, `L`: the objects of the levels T and L (implicit)
* `h`: `L` is `λ E T`, or `λ ld E 2^(−ρT)` with `ρ < 0`, or `−λ ld E 2^(−ρT)` with `ρ > 0`, with
  `λ > 0`, on the realised laws of `T`

The result is (L1a), `LPRaises`, (L3c) and (L4a) for `T`, `L` on the Round domain. -/
theorem firstL_forms_necessity
    (h : (∃ lam : ℝ, 0 < lam ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ => lam * ℓ.sum fun x w => w * x) ∨
      (∃ lam ρ : ℝ, 0 < lam ∧ ρ < 0 ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
        lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) ∨
      (∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ LPOfLaw T L (roundDomain ℝ) fun ℓ =>
        -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))))) :
    AxiomL1a T L (roundDomain ℝ) ∧ LPRaises T L (roundDomain ℝ) ∧
      AxiomL3c T L (roundDomain ℝ) ∧ AxiomL4a T L (roundDomain ℝ) := by
  have hne : ∀ {ℓ : Meas ℝ ℝ}, ℓ ∈ finLotteries univ → ℓ ≠ 0 := fun hℓ h0 => by
    have := hℓ.2.1
    rw [h0] at this
    simp at this
  have hpow : ∀ ρ x δ : ℝ, (2 : ℝ) ^ (-(ρ * (x + δ))) =
      (2 : ℝ) ^ (-(ρ * δ)) * (2 : ℝ) ^ (-(ρ * x)) := fun ρ x δ => by
    rw [← Real.rpow_add two_pos]
    ring_nf
  rcases h with ⟨lam, hl, hΨ⟩ | ⟨lam, ρ, hl, hρ, hΨ⟩ | ⟨lam, ρ, hl, hρ, hΨ⟩
  · exact firstL_nec_eu (H := fun y => lam * y) (g := id) (S := univ) hΨ strictMono_id
      (fun x _ y _ hxy => mul_lt_mul_of_pos_left hxy hl) (fun _ _ => mem_univ _)
      fun δ => ⟨1, δ, one_pos, fun x => by simp [add_comm]⟩
  · refine firstL_nec_eu (H := fun y => lam * Real.logb 2 y) (S := Ioi 0) hΨ
      (fun x y hxy => Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith))
      (fun x hx y hy hxy => mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two hx hxy) hl)
      (fun ℓ hℓ => lsel_sum_pos hℓ.1 (hne hℓ) (lsel_exp_pos ρ))
      fun δ => ⟨_, 0, lsel_exp_pos ρ δ, fun x => by rw [hpow, add_zero]⟩
  · have hΨ' : LPOfLaw T L (roundDomain ℝ) fun ℓ => (fun y => -(lam * Real.logb 2 (-y)))
        (ℓ.sum fun x w => w * -(2 : ℝ) ^ (-(ρ * x))) := fun ℓ v hv => by
      rw [hΨ _ _ hv]
      simp only [mul_neg, Finsupp.sum, Finset.sum_neg_distrib, neg_neg]
    refine firstL_nec_eu (S := Iio 0) hΨ'
      (fun x y hxy => neg_lt_neg (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)))
      (fun x hx y hy hxy => neg_lt_neg (mul_lt_mul_of_pos_left
        (Real.logb_lt_logb one_lt_two (neg_pos.2 hy) (neg_lt_neg hxy)) hl))
      (fun ℓ hℓ => by
        have := lsel_sum_pos hℓ.1 (hne hℓ) (lsel_exp_pos ρ)
        simp only [mul_neg, Finsupp.sum, Finset.sum_neg_distrib, mem_Iio, Left.neg_neg_iff]
        exact this)
      fun δ => ⟨_, 0, lsel_exp_pos ρ δ, fun x => by rw [hpow, add_zero, mul_neg]⟩

end Necessity

end SafeAgents
