import SafeAgents.Power.Axioms.FirstIP7S
import SafeAgents.Power.Axioms.P

/-!
# First theorems of the level P on the Round domain: `FirstTheoremPOne`

Steps X5 and X6 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.2): the
first theorems of present aggregate power on the Round domain `roundDomain ℝ`, under the
hypotheses of `FirstTheoremIPRound` for the capability and individual power, with the named
hypotheses Q1 (`QuasiArithRepSeq`) and Q3 (`AdditiveOuter`) as arguments (rule 8a).

* **The dependence on one-human profiles** `firstPF` (`F`): the aggregate of a realised profile
  `{x}`, and 0 elsewhere; `firstPF_ppAt`, `firstPF_eq` (by (P1a)).
* **Realised profiles**: `firstP_ppAt_single` (an admissible pair realises `{I_h(s)}`),
  `firstP_ip_nonneg` and `firstP_ppAt_nonneg` (under `IPLogForm` every realised individual power
  is at least 0: the profile of capabilities contains a 1, `le_sum_capProfile`),
  `firstP_realise_one` (every `x ≥ 0` is the power of the one human of R3, `profileModel`, by
  `exists_list_sum_eq`), `firstP_static_ip` (`λ ld k` at the state of R4, `staticModel`).
* **The shift** `firstP_shift`: (P8-S) at the product of R3 with R4 in `k` goals, with (I7-S),
  gives `F (x + λ ld k) = F x + F (λ ld k)` for `x ≥ 0`.
* **`firstP_one_linear`**: (P1a), (P2a) and (P8-S) give `F x = κ x` on realised one-human
  profiles, `κ > 0`, by the shift lemma (`shift_linear`, X1).
* **The claim** `FirstTheoremPOne` (the note's Section 6.2, one human) and its proof
  `firstTheoremPOne`.
* **Its necessity and independence** (the note's Section 6.2), with the aggregate `sumPP I g`
  (`∑_h g(I_h)`): `firstPOne_necessity` (`κ I` meets (P1a), (P2a) and, with (I7-S), (P8-S));
  `firstPOne_indep_sq` (`I + I²`) and `firstPOne_indep_affine` (`κ I + 1`) fail (P8-S) only;
  `firstPOne_indep_zero` (the constant 0) fails (P2a) only. The helpers `firstP_delta_finset`,
  `firstP_sum_near`, `firstP_sum_cont` (sums over nearby profiles) and `firstP_ppAt_mem`.

The many-human claims of step X6 (`FirstTheoremPRoundSum`, `FirstTheoremPRoundMean`, open) are in
`Trial/Power/Axioms/FirstPRound.lean`; their necessity and independence parts in
`SafeAgents/Power/Axioms/FirstPRound.lean`.

**Status**: proved in Lean, with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`), under the named hypotheses Q1 and Q3, taken as arguments.

**Departures from the note.** The static component is R4 (`staticModel ℝ 1 k`), which is
`staticCountsModel` with one human in `k` goals; R4 has the lemma on its profile already
(`staticModel_capProfile`).
-/

namespace SafeAgents

open Set

section POne

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}

open Classical in
/-- **The dependence `F` of the aggregate on one-human profiles** (`notes/phase-a-ptl-findings.md`,
Section 6.2): the aggregate of the profile `{x}` realised on the Round domain (`PPAt`), chosen if
`{x}` is realised, and 0 otherwise. With (P1a) the aggregate of a realised profile is unique
(`firstPF_eq`).

* `I`: the individual power object (level I) on the Round domain over ℝ
* `P`: the present aggregate power object (level P) on the Round domain over ℝ
* `x`: the one entry of the profile

The result is a real number, `F(x)`. -/
noncomputable def firstPF (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (x : ℝ) : ℝ :=
  if h : ∃ v, PPAt I P (roundDomain ℝ) {x} v then h.choose else 0

/-- a realised one-human profile has the aggregate `F`: if `{x}` is realised with some aggregate,
it is realised with `firstPF I P x`.

* `I`: the individual power object on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object on the Round domain over ℝ (implicit)
* `x`: the entry (implicit)
* `hx`: `{x}` is realised: `PPAt I P (roundDomain ℝ) {x} v` for some `v`

The result is `PPAt I P (roundDomain ℝ) {x} (firstPF I P x)`. -/
theorem firstPF_ppAt {x : ℝ} (hx : ∃ v, PPAt I P (roundDomain ℝ) {x} v) :
    PPAt I P (roundDomain ℝ) {x} (firstPF I P x) := by
  unfold firstPF
  split_ifs
  exact Exists.choose_spec ‹_›

/-- **`F` is the aggregate of every realised one-human profile** ((P1a)): if `{x}` is realised
with the aggregate `v`, then `F(x) = v`.

* `I`: the individual power object on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object on the Round domain over ℝ (implicit)
* `hP1`: (P1a) for `I` and `P` on the Round domain
* `x`, `v`: the entry and the aggregate (implicit)
* `h`: `PPAt I P (roundDomain ℝ) {x} v`

The result is `firstPF I P x = v`. -/
theorem firstPF_eq (hP1 : AxiomP1a I P (roundDomain ℝ)) {x v : ℝ}
    (h : PPAt I P (roundDomain ℝ) {x} v) : firstPF I P x = v :=
  hP1 _ _ _ (firstPF_ppAt ⟨v, h⟩) h

/-- an admissible pair realises the profile of one counted human: `{I_h(s)}` with the aggregate
`P(s)` for `who = [h]`.

* `I`: the individual power object on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object on the Round domain over ℝ (implicit)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hM`: `(M, πr)` is an admissible pair of the Round domain
* `h`: the counted human
* `s`: the state

The result is `PPAt I P (roundDomain ℝ) {I.val M πr h s} (P.val M πr [h] s)`. -/
theorem firstP_ppAt_single {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {πr : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M πr) (h : Fin n) (s : St) :
    PPAt I P (roundDomain ℝ) {I.val M πr h s} (P.val M πr [h] s) :=
  ⟨n, St, Ar, Ah, Γ, M, πr, [h], s, hM, List.nodup_singleton h, List.cons_ne_nil _ _, rfl, rfl⟩

/-- **individual power is at least 0** under the logarithmic form: `I = λ ld ∑_g φ(C^g)`, and the
sum is at least `φ 1 = 1` (`le_sum_capProfile`: the profile of capabilities contains a 1).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the logarithm (implicit)
* `φ`: the inner function (implicit)
* `hlam`: `0 < λ`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`, `hφ1`: `φ 0 = 0` and `φ 1 = 1`
* `hsum`: `IPSumForm C I (roundDomain ℝ) φ (λ ld ·)`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hM`: `(M, πr)` is an admissible pair of the Round domain
* `h`: the human
* `s`: the state

The result is `0 ≤ I.val M πr h s`. -/
theorem firstP_ip_nonneg (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0)
    (hφ1 : φ 1 = 1) (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M πr) (h : Fin n) (s : St) : 0 ≤ I.val M πr h s := by
  rw [hsum M πr h s hM, sum_goals_eq_capProfile]
  have := le_sum_capProfile h2 h3 h4 h5 hφm.monotoneOn hφ0 hM h s
  rw [hφ1] at this
  exact mul_nonneg hlam.le (Real.logb_nonneg one_lt_two this)

/-- **the entries of every realised profile of individual powers are at least 0**, under the
logarithmic form (`firstP_ip_nonneg`).

* `x`: a number
* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object (level P) on the Round domain over ℝ (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the logarithm (implicit)
* `φ`: the inner function (implicit)
* `hlam`: `0 < λ`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`, `hφ1`: `φ 0 = 0` and `φ 1 = 1`
* `hsum`: `IPSumForm C I (roundDomain ℝ) φ (λ ld ·)`
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `hmv`: `PPAt I P (roundDomain ℝ) m v`

The result is `0 ≤ x` for every entry `x` of `m`. -/
theorem firstP_ppAt_nonneg (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0)
    (hφ1 : φ 1 = 1) (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    {m : Multiset ℝ} {v : ℝ} (hmv : PPAt I P (roundDomain ℝ) m v) : ∀ x ∈ m, 0 ≤ x := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hM, -, -, rfl, -⟩ := hmv
  intro x hx
  simp only [ipProfile, Multiset.mem_coe, List.mem_map] at hx
  obtain ⟨h, -, rfl⟩ := hx
  exact firstP_ip_nonneg h2 h3 h4 h5 hlam hφm hφ0 hφ1 hsum hM h s

/-- **every `x ≥ 0` is the power of one human** (`notes/phase-a-ptl-findings.md`, Section 6.1):
the human of R3 (`profileModel`) for a list `vs` on `[0, γ_C]` with `1 + ∑ φ(vs) = 2^(x / λ)`
(`exists_list_sum_eq`) has the profile `{1} + vs` (`profileModel_capProfile`) and the power `x`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the logarithm (implicit)
* `φ`: the inner function (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`, `hφ1`: `φ 0 = 0` and `φ 1 = 1`
* `hsum`: `IPSumForm C I (roundDomain ℝ) φ (λ ld ·)`
* `x`: the power to be realised (implicit)
* `hx`: `0 ≤ x`

The result is a list `vs` on `V₀` (`gacValues C`) with
`I.val (profileModel vs (gacInv C)) unitPolicy 0 .root = x`. -/
theorem firstP_realise_one (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0)
    (hφ1 : φ 1 = 1) (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ vs : List ℝ, (∀ v ∈ vs, v ∈ gacValues C) ∧
      I.val (profileModel vs (gacInv C)) unitPolicy 0 .root = x := by
  have hX : φ 1 ≤ (2 : ℝ) ^ (x / lam) := by
    rw [hφ1]; exact Real.one_le_rpow one_le_two (div_nonneg hx hlam.le)
  obtain ⟨vs, hvs, hsumvs⟩ := exists_list_sum_eq h2 h3 h5 hφc hφm hφ0 hX
  have hvs' : ∀ v ∈ vs, v ∈ gacValues C := fun v hv => Or.inl (hvs v hv)
  refine ⟨vs, hvs', ?_⟩
  rw [hsum _ _ _ _ (profileModel_adm vs (gacInv C)), sum_goals_eq_capProfile,
    profileModel_capProfile h2 h3 h4 h5 vs hvs', Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_coe, Multiset.sum_coe, hsumvs]
  simp only
  rw [Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- the power at the state of R4 with `k` goals is `λ ld k`: the profile is `k` entries 1
(`staticModel_capProfile`), and `φ 1 = 1`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the logarithm (implicit)
* `φ`: the inner function (implicit)
* `hφ1`: `φ 1 = 1`
* `hsum`: `IPSumForm C I (roundDomain ℝ) φ (λ ld ·)`
* `k`: the number of goals (implicit)
* `hk`: `0 < k`

The result is `I.val (staticModel ℝ 1 k) unitPolicy 0 () = λ ld k`. -/
theorem firstP_static_ip (h3 : AxiomC3 C (roundDomain ℝ)) {lam : ℝ} {φ : ℝ → ℝ}
    (hφ1 : φ 1 = 1) (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    {k : ℕ} (hk : 0 < k) :
    I.val (staticModel ℝ 1 k) unitPolicy 0 () = lam * Real.logb 2 k := by
  rw [hsum _ _ _ _ ⟨staticModel_wf 1 hk, unitPolicy_isPolicy _ fun _ => rfl⟩,
    sum_goals_eq_capProfile, staticModel_capProfile h3 hk]
  simp [Multiset.map_replicate, Multiset.sum_replicate, hφ1]


/-- **the shift relation of `F`** (`notes/phase-a-ptl-findings.md`, Section 6.2): (P8-S) at the
product of R3, realising `x` (`firstP_realise_one`), with R4 in `k` goals, where (I7-S) gives the
power `x + λ ld k`, yields `F (x + λ ld k) = F x + F (λ ld k)`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object (level P) on the Round domain over ℝ (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the logarithm (implicit)
* `φ`: the inner function (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`, `hφ1`: `φ 0 = 0` and `φ 1 = 1`
* `hsum`: `IPSumForm C I (roundDomain ℝ) φ (λ ld ·)`
* `h7`: (I7-S) for `I` on the Round domain
* `hP1`: (P1a) for `I` and `P` on the Round domain
* `hP8`: (P8-S) for `P` on the Round domain
* `x`: the entry (implicit)
* `hx`: `0 ≤ x`
* `k`: the number of goals of the static component (implicit)
* `hk`: `1 ≤ k`

The result is `F (x + λ ld k) = F x + F (λ ld k)` for `F = firstPF I P`. -/
theorem firstP_shift (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0)
    (hφ1 : φ 1 = 1) (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hP8 : AxiomP8S P (roundDomain ℝ)) {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
    firstPF I P (x + lam * Real.logb 2 k)
      = firstPF I P x + firstPF I P (lam * Real.logb 2 k) := by
  obtain ⟨vs, -, hI⟩ := firstP_realise_one h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum hx
  have hA₁ := profileModel_adm vs (gacInv C)
  have hA₂ : Adm (roundDomain ℝ) (staticModel ℝ 1 k) unitPolicy :=
    ⟨staticModel_wf 1 hk, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hAP : Adm (roundDomain ℝ) ((profileModel vs (gacInv C)).prodStatic (staticModel ℝ 1 k))
      (RoundModel.staticPolicy unitPolicy) :=
    ⟨RoundModel.prodStatic_wf _ _ hA₁.1 hA₂.1, staticPolicy_isPolicy _ hA₁.2⟩
  have eP := hP8 (profileModel vs (gacInv C)) unitPolicy (staticModel ℝ 1 k) unitPolicy .root ()
    hA₁ hA₂ (staticModel_isStatic ℝ 1 k) hAP.1
  have eI := h7 (profileModel vs (gacInv C)) unitPolicy (staticModel ℝ 1 k) unitPolicy 0 .root ()
    hA₁ hA₂ (staticModel_isStatic ℝ 1 k) hAP.1
  rw [hI, firstP_static_ip h3 hφ1 hsum hk] at eI
  have q₁ := firstP_ppAt_single (I := I) (P := P) hA₁ 0 .root
  have q₂ := firstP_ppAt_single (I := I) (P := P) hA₂ 0 ()
  have q := firstP_ppAt_single (I := I) (P := P) hAP 0 (.root, ())
  rw [hI] at q₁
  rw [firstP_static_ip h3 hφ1 hsum hk] at q₂
  rw [eI] at q
  rw [firstPF_eq hP1 q, firstPF_eq hP1 q₁, firstPF_eq hP1 q₂, eP]

/-- **`P = κ I` on one-human profiles** (`notes/phase-a-ptl-findings.md`, Section 6.2): under the
logarithmic form of individual power and (I7-S), (P1a), (P2a) and (P8-S) give `κ > 0` with
`v = κ x` for every realised one-human profile `{x}` with the aggregate `v`. Every `x ≥ 0` is
realised (`firstP_realise_one`); (P2a) makes `F` continuous and strictly increasing on `[0, ∞)`;
`firstP_shift` and the shift lemma (`shift_linear`, with `c = λ`) make it linear; every realised
entry is at least 0 (`firstP_ppAt_nonneg`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object (level P) on the Round domain over ℝ (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the logarithm (implicit)
* `φ`: the inner function (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`, `hφ1`: `φ 0 = 0` and `φ 1 = 1`
* `hsum`: `IPSumForm C I (roundDomain ℝ) φ (λ ld ·)`
* `h7`: (I7-S) for `I` on the Round domain
* `hP1`: (P1a) for `I` and `P` on the Round domain
* `hP2`: (P2a) for `I` and `P` on the Round domain
* `hP8`: (P8-S) for `P` on the Round domain

The result is `∃ κ > 0` with `v = κ x` whenever `PPAt I P (roundDomain ℝ) {x} v`. -/
theorem firstP_one_linear (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0)
    (hφ1 : φ 1 = 1) (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hP2 : AxiomP2a I P (roundDomain ℝ)) (hP8 : AxiomP8S P (roundDomain ℝ)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x v : ℝ, PPAt I P (roundDomain ℝ) {x} v → v = κ * x := by
  -- every `x ≥ 0` is realised for one human
  have hreal : ∀ x, 0 ≤ x → PPAt I P (roundDomain ℝ) {x} (firstPF I P x) := by
    intro x hx
    obtain ⟨vs, -, hI⟩ := firstP_realise_one h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum hx
    have q := firstP_ppAt_single (I := I) (P := P) (profileModel_adm vs (gacInv C)) 0 .root
    rw [hI] at q
    exact firstPF_ppAt ⟨_, q⟩
  -- continuity on `[0, ∞)` ((P2a))
  have hcont : ContinuousOn (firstPF I P) (Ici 0) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    obtain ⟨δ, hδ, hδv⟩ := hP2.2 _ _ (hreal x hx) ε hε
    refine ⟨δ, hδ, fun y hy hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    refine hδv _ _ (hreal y hy) ⟨[x], [y], rfl, rfl, ?_⟩
    exact List.Forall₂.cons (by rw [abs_sub_comm]; exact hxy) List.Forall₂.nil
  -- strictly increasing on `[0, ∞)` ((P2a))
  have hmono : ∀ x y, 0 ≤ x → x < y → firstPF I P x < firstPF I P y := by
    intro x y hx hxy
    have qx := hreal x hx
    have qy := hreal y (hx.trans hxy.le)
    rw [← Multiset.cons_zero] at qx qy
    exact hP2.1 0 x y _ _ qx qy hxy
  -- the shift lemma
  obtain ⟨κ, hκ⟩ := shift_linear hcont hlam fun x hx k hk =>
    firstP_shift h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum h7 hP1 hP8 hx hk
  have hκ0 : 0 < κ := by
    have := hmono 0 1 le_rfl zero_lt_one
    rw [hκ 0 le_rfl, hκ 1 zero_le_one] at this
    linarith
  refine ⟨κ, hκ0, fun x v hxv => ?_⟩
  have hx : 0 ≤ x := firstP_ppAt_nonneg h2 h3 h4 h5 hlam hφm hφ0 hφ1 hsum hxv x
    (Multiset.mem_singleton_self x)
  rw [← firstPF_eq hP1 hxv, hκ x hx]

end POne

/-! ### The first theorem for one human -/

/-- **The first theorem of the level P for one human, on the Round domain**
(`notes/phase-a-ptl-findings.md`, Section 6.2, the special case of one human): with Q1 and Q3,
the hypotheses of `FirstTheoremIPRound` for the capability and individual power, and (P1a),
(P2a) and (P8-S), present aggregate power is `κ I` on realised one-human profiles, `κ > 0`.
Status [proved in Lean, standard axioms only]: `firstTheoremPOne` below. Of the hypotheses,
(C1a) and (C6a) are not used (as in `FirstTheoremIPRound`).

The claim has no parameters; inside it, the named hypotheses Q1 (`QuasiArithRepSeq`) and Q3
(`AdditiveOuter`, rule 8a) come first, then for every capability `C` (level C), individual power
`I` (level I) and present aggregate power `P` (level P) on the Round domain over ℝ: the
readings (C1a) to (C6a) of the level C and the axioms (I1a) to (I4a) and (I7-S), as in
`FirstTheoremIPRound`, and (P1a), (P2a) and (P8-S). The result is that there is `κ > 0` with
`v = κ x` for every realised one-human profile `{x}` with the aggregate `v` (`PPAt`). -/
def FirstTheoremPOne : Prop :=
  QuasiArithRepSeq → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    AxiomP1a I P (roundDomain ℝ) → AxiomP2a I P (roundDomain ℝ) →
    AxiomP8S P (roundDomain ℝ) →
    ∃ κ : ℝ, 0 < κ ∧ ∀ x v : ℝ, PPAt I P (roundDomain ℝ) {x} v → v = κ * x

/-- **`FirstTheoremPOne` holds** (proved in Lean): `firstTheoremIPRound` gives `IPLogForm`, and
`firstP_one_linear` the linear form. (C1a) and (C6a) are not used.

The theorem has no parameters; it proves the claim `FirstTheoremPOne`, whose hypotheses are named
there. -/
theorem firstTheoremPOne : FirstTheoremPOne := by
  intro hQ1 hAO C I P h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 hP1 hP2 hP8
  obtain ⟨⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hsum⟩, -⟩ :=
    firstTheoremIPRound hQ1 hAO C I h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7
  exact firstP_one_linear h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum i7 hP1 hP2 hP8

/-! ### Necessity and independence in `FirstTheoremPOne` -/

/-- **The aggregate as a sum of a function of the individual powers**:
`P(s) = ∑_{h ∈ who} g(I_h(s))` over the counted humans. For the necessity and independence
parts of `FirstTheoremPOne`: `g = κ ·` gives `κ I` on one human, `g x = x + x²` and
`g x = κ x + 1` fail (P8-S) only, `g = 0` fails (P2a) only.

* `I`: the individual power object whose values are aggregated
* `g`: the function applied to each individual power

The result is an object of present aggregate power on the Round domain over ℝ. -/
noncomputable def sumPP (I : RoundIPObject ℝ) (g : ℝ → ℝ) : RoundPPObject ℝ :=
  ⟨fun M πr who s => (who.map fun h => g (I.val M πr h s)).sum⟩

/-- one `δ` for finitely many points of continuity: for `g` continuous on `S` and a finite set
`T ⊆ S`, there is `δ > 0` with `|g y − g x| < η` for `x ∈ T`, `y ∈ S`, `|y − x| < δ`.

* `g`: the function (implicit)
* `S`: the set on which `g` is continuous (implicit)
* `hg`: `g` is continuous on `S`
* `T`: the finite set of points
* `hT`: `T ⊆ S`
* `η`: the tolerance of the values (implicit)
* `hη`: `0 < η`

The result is such a `δ > 0`. -/
theorem firstP_delta_finset {g : ℝ → ℝ} {S : Set ℝ} (hg : ContinuousOn g S) (T : Finset ℝ)
    (hT : ∀ x ∈ T, x ∈ S) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x ∈ T, ∀ y ∈ S, |y - x| < δ → |g y - g x| < η := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a T _ ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih fun x hx => hT x (Finset.mem_insert_of_mem hx)
    obtain ⟨δ₂, hδ₂, h₂⟩ :=
      Metric.continuousOn_iff.1 hg a (hT a (Finset.mem_insert_self a T)) η hη
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx y hy hxy => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · have := h₂ y hy (by rw [Real.dist_eq]; exact lt_of_lt_of_le hxy (min_le_right _ _))
      rwa [Real.dist_eq] at this
    · exact h₁ x hx y hy (lt_of_lt_of_le hxy (min_le_left _ _))

/-- sums of `g` over two lists within `δ` entry by entry (`NearList`) differ by at most the length
times `η`, when `g` moves by less than `η` within `δ` from the points of `T` to those of `S`.

* `g`: the function summed (implicit)
* `S`, `T`: the sets of the entries of the second and of the first list (implicit)
* `δ`, `η`: the tolerances of the entries and of the values (implicit)
* `hg`: for `x ∈ T`, `y ∈ S` with `|y − x| < δ`, `|g y − g x| < η`
* `xs`, `ys`: the two lists (implicit)
* `hn`: `NearList δ xs ys`
* `hxs`: the entries of `xs` lie in `T`
* `hys`: the entries of `ys` lie in `S`

The result is `|∑ g(ys) − ∑ g(xs)| ≤ length xs · η`. -/
theorem firstP_sum_near {g : ℝ → ℝ} {S T : Set ℝ} {δ η : ℝ}
    (hg : ∀ x ∈ T, ∀ y ∈ S, |y - x| < δ → |g y - g x| < η) {xs ys : List ℝ}
    (hn : NearList δ xs ys) (hxs : ∀ x ∈ xs, x ∈ T) (hys : ∀ y ∈ ys, y ∈ S) :
    |(ys.map g).sum - (xs.map g).sum| ≤ xs.length * η := by
  induction hn with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    have h1 := hg x (hxs x (List.mem_cons_self ..)) y (hys y (List.mem_cons_self ..))
      (by rw [abs_sub_comm]; exact hxy)
    have h2 := ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
      (fun z hz => hys z (List.mem_cons_of_mem _ hz))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    calc |g y + (ys.map g).sum - (g x + (xs.map g).sum)|
        = |(g y - g x) + ((ys.map g).sum - (xs.map g).sum)| := by ring_nf
      _ ≤ |g y - g x| + |(ys.map g).sum - (xs.map g).sum| := abs_add_le _ _
      _ ≤ (xs.length + 1) * η := by linarith

/-- **the sum of `g` over a profile is continuous in the profile** (`NearProfile`): for `g`
continuous on `S` and a multiset `m` on `S`, every `ε > 0` has a `δ > 0` such that every `m'` on
`S` with `NearProfile δ m m'` has `|∑ g(m') − ∑ g(m)| < ε`.

* `g`: the function summed (implicit)
* `S`: the set on which `g` is continuous (implicit)
* `hg`: `g` is continuous on `S`
* `m`: the profile (implicit)
* `hm`: the entries of `m` lie in `S`
* `ε`: the tolerance (implicit)
* `hε`: `0 < ε`

The result is such a `δ > 0`. -/
theorem firstP_sum_cont {g : ℝ → ℝ} {S : Set ℝ} (hg : ContinuousOn g S) {m : Multiset ℝ}
    (hm : ∀ x ∈ m, x ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ m' : Multiset ℝ, NearProfile δ m m' → (∀ y ∈ m', y ∈ S) →
      |(m'.map g).sum - (m.map g).sum| < ε := by
  classical
  have hc : (0 : ℝ) < Multiset.card m + 1 := by positivity
  obtain ⟨δ, hδ, hδg⟩ := firstP_delta_finset hg m.toFinset
    (fun x hx => hm x (Multiset.mem_toFinset.1 hx)) (div_pos hε hc)
  refine ⟨δ, hδ, fun m' ⟨xs, ys, hxs, hys, hn⟩ hm' => ?_⟩
  subst hxs hys
  have hb := firstP_sum_near hδg hn
    (fun x hx => Multiset.mem_toFinset.2 (Multiset.mem_coe.2 hx))
    (fun y hy => hm' y (Multiset.mem_coe.2 hy))
  rw [Multiset.map_coe, Multiset.map_coe, Multiset.sum_coe, Multiset.sum_coe]
  have hlen : (xs.length : ℝ) * (ε / (Multiset.card (xs : Multiset ℝ) + 1)) < ε := by
    rw [Multiset.coe_card, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

section SumPP

variable {I : RoundIPObject ℝ} {g : ℝ → ℝ} {𝒟 : RoundDomain ℝ}

/-- the aggregate of a realised profile of `sumPP I g` is the sum of `g` over it.

* `I`: the individual power object (implicit)
* `g`: the function of `sumPP` (implicit)
* `𝒟`: the domain (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `PPAt I (sumPP I g) 𝒟 m v`

The result is `v = ∑_{x ∈ m} g x`. -/
theorem sumPP_ppAt {m : Multiset ℝ} {v : ℝ} (h : PPAt I (sumPP I g) 𝒟 m v) :
    v = (m.map g).sum := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, -, -, -, rfl, rfl⟩ := h
  simp [sumPP, ipProfile, List.map_map, Function.comp_def]

/-- `sumPP I g` meets (P1a) on every domain: the aggregate is a function of the profile.

* `I`: the individual power object (implicit)
* `g`: the function of `sumPP` (implicit)
* `𝒟`: the domain (implicit)

The result is `AxiomP1a I (sumPP I g) 𝒟`. -/
theorem sumPP_axiomP1a : AxiomP1a I (sumPP I g) 𝒟 := fun _ _ _ h h' =>
  (sumPP_ppAt h).trans (sumPP_ppAt h').symm

/-- the entries of a realised profile are values of `I` at admissible pairs, so they lie in every
set `S` that holds those values.

* `x`: a number
* `I`: the individual power object (implicit)
* `𝒟`: the domain (implicit)
* `P`: the present aggregate power object (implicit)
* `S`: the set (implicit)
* `hI`: every value `I.val M πr h s` at an admissible pair of `𝒟` lies in `S`
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `hmv`: `PPAt I P 𝒟 m v`

The result is that every entry of `m` lies in `S`. -/
theorem firstP_ppAt_mem {P : RoundPPObject ℝ} {S : Set ℝ}
    (hI : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm 𝒟 M πr → I.val M πr h s ∈ S)
    {m : Multiset ℝ} {v : ℝ} (hmv : PPAt I P 𝒟 m v) : ∀ x ∈ m, x ∈ S := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hM, -, -, rfl, -⟩ := hmv
  intro x hx
  simp only [ipProfile, Multiset.mem_coe, List.mem_map] at hx
  obtain ⟨h, -, rfl⟩ := hx
  exact hI M πr h s hM

/-- `sumPP I g` meets (P2a) when `g` is continuous and strictly increasing on a set `S` that holds
the values of `I` at admissible pairs (`firstP_sum_cont` for the continuity).

* `I`: the individual power object (implicit)
* `g`: the function of `sumPP` (implicit)
* `𝒟`: the domain (implicit)
* `S`: the set (implicit)
* `hI`: every value `I.val M πr h s` at an admissible pair of `𝒟` lies in `S`
* `hgc`: `g` is continuous on `S`
* `hgm`: `g` is strictly increasing on `S`

The result is `AxiomP2a I (sumPP I g) 𝒟`. -/
theorem sumPP_axiomP2a {S : Set ℝ}
    (hI : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm 𝒟 M πr → I.val M πr h s ∈ S)
    (hgc : ContinuousOn g S) (hgm : StrictMonoOn g S) : AxiomP2a I (sumPP I g) 𝒟 := by
  refine ⟨fun r x y v w hv hw hxy => ?_, fun m v hmv ε hε => ?_⟩
  · rw [sumPP_ppAt hv, sumPP_ppAt hw, Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.sum_cons]
    have hx := firstP_ppAt_mem hI hv x (Multiset.mem_cons_self _ _)
    have hy := firstP_ppAt_mem hI hw y (Multiset.mem_cons_self _ _)
    linarith [hgm hx hy hxy]
  · obtain ⟨δ, hδ, hδm⟩ := firstP_sum_cont hgc (firstP_ppAt_mem hI hmv) hε
    refine ⟨δ, hδ, fun m' v' hm' hn => ?_⟩
    rw [sumPP_ppAt hmv, sumPP_ppAt hm']
    exact hδm m' hn (firstP_ppAt_mem hI hm')

/-- `sumPP I g` meets (P8-S) when `I` meets (I7-S) and `g` is additive: one human is counted, so
the aggregate is `g(I₁ + I₂) = g I₁ + g I₂`.

* `I`: the individual power object (implicit)
* `g`: the function of `sumPP` (implicit)
* `𝒟`: the domain (implicit)
* `h7`: (I7-S) for `I` on `𝒟`
* `hg`: `g (x + y) = g x + g y` for all `x`, `y`

The result is `AxiomP8S (sumPP I g) 𝒟`. -/
theorem sumPP_axiomP8S (h7 : AxiomI7S I 𝒟) (hg : ∀ x y, g (x + y) = g x + g y) :
    AxiomP8S (sumPP I g) 𝒟 := by
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ t₂ hA₁ hA₂ hst hP
  simp only [sumPP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [h7 M₁ π₁ M₂ π₂ 0 s₁ t₂ hA₁ hA₂ hst hP, hg]

/-- `sumPP I g` fails (P8-S) on the Round domain when `g` is not additive at the powers of R4 in
`k₁` and in `k₂` goals: (P8-S) at the product of the two, with (I7-S), would give the equation.

* `I`: the individual power object (implicit)
* `g`: the function of `sumPP` (implicit)
* `h7`: (I7-S) for `I` on the Round domain
* `k₁`, `k₂`: the numbers of goals of the two components (implicit)
* `hk₁`, `hk₂`: `0 < k₁` and `0 < k₂`
* `hg`: `g (a₁ + a₂) ≠ g a₁ + g a₂` for the powers `aᵢ` of the human of `staticModel ℝ 1 kᵢ`

The result is `¬ AxiomP8S (sumPP I g) (roundDomain ℝ)`. -/
theorem sumPP_not_axiomP8S (h7 : AxiomI7S I (roundDomain ℝ)) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂)
    (hg : g (I.val (staticModel ℝ 1 k₁) unitPolicy 0 ()
        + I.val (staticModel ℝ 1 k₂) unitPolicy 0 ())
      ≠ g (I.val (staticModel ℝ 1 k₁) unitPolicy 0 ())
        + g (I.val (staticModel ℝ 1 k₂) unitPolicy 0 ())) :
    ¬ AxiomP8S (sumPP I g) (roundDomain ℝ) := by
  intro hP8
  have hA₁ : Adm (roundDomain ℝ) (staticModel ℝ 1 k₁) unitPolicy :=
    ⟨staticModel_wf 1 hk₁, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hA₂ : Adm (roundDomain ℝ) (staticModel ℝ 1 k₂) unitPolicy :=
    ⟨staticModel_wf 1 hk₂, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hP : (roundDomain ℝ) ((staticModel ℝ 1 k₁).prodStatic (staticModel ℝ 1 k₂)) :=
    RoundModel.prodStatic_wf _ _ hA₁.1 hA₂.1
  have e := hP8 _ unitPolicy _ unitPolicy () () hA₁ hA₂ (staticModel_isStatic ℝ 1 k₂) hP
  simp only [sumPP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at e
  rw [h7 _ unitPolicy _ unitPolicy 0 () () hA₁ hA₂ (staticModel_isStatic ℝ 1 k₂) hP] at e
  exact hg e

end SumPP

section POneParts

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **Necessity in `FirstTheoremPOne`** (`notes/phase-a-ptl-findings.md`, Section 6.2) [proved]:
for every `I` with (I7-S) and every `κ > 0`, the aggregate `κ ∑_h I_h` (`sumPP I (κ ·)`) meets
(P1a), (P2a) and (P8-S) on the Round domain and is `κ I` on one-human profiles; so the conclusion
of `FirstTheoremPOne` is met by an aggregate with its hypotheses, for every `C`, `I` that meet
the hypotheses of `FirstTheoremIPRound`.

* `I`: the individual power object (implicit)
* `h7`: (I7-S) for `I` on the Round domain
* `κ`: the factor (implicit)
* `hκ`: `0 < κ`

The result is (P1a), (P2a) and (P8-S) for `sumPP I (κ ·)` and `v = κ x` on its realised
one-human profiles. -/
theorem firstPOne_necessity (h7 : AxiomI7S I (roundDomain ℝ)) {κ : ℝ} (hκ : 0 < κ) :
    AxiomP1a I (sumPP I fun x => κ * x) (roundDomain ℝ) ∧
      AxiomP2a I (sumPP I fun x => κ * x) (roundDomain ℝ) ∧
      AxiomP8S (sumPP I fun x => κ * x) (roundDomain ℝ) ∧
      ∀ x v : ℝ, PPAt I (sumPP I fun x => κ * x) (roundDomain ℝ) {x} v → v = κ * x := by
  refine ⟨sumPP_axiomP1a, sumPP_axiomP2a (S := univ) (fun _ _ _ _ _ => mem_univ _)
    (continuous_const.mul continuous_id).continuousOn (fun x _ y _ hxy => by nlinarith),
    sumPP_axiomP8S h7 fun x y => by ring, fun x v h => ?_⟩
  rw [sumPP_ppAt h]
  simp

/-- **Independence of (P8-S) in `FirstTheoremPOne`, by `I + I²`** (Section 6.2) [proved]: for
every `C`, `I` with (C2a), (C3), (C4a), (C5a), `IPLogForm` and (I7-S) (so for every `C`, `I` with
the hypotheses of `FirstTheoremIPRound`, given Q1 and Q3), `∑_h (I_h + I_h²)` meets (P1a) and
(P2a) (individual powers are at least 0, `firstP_ip_nonneg`) and fails (P8-S) (R4 in 2 goals, of
power `λ > 0`, with itself).

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `h2`, `h3`, `h4`, `h5`: (C2a), (C3), (C4a) and (C5a) for `C` on the Round domain
* `hlog`: `IPLogForm C I (roundDomain ℝ)`
* `h7`: (I7-S) for `I` on the Round domain

The result is (P1a), (P2a) and not (P8-S) for `sumPP I (fun x => x + x ^ 2)`. -/
theorem firstPOne_indep_sq (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ)) :
    AxiomP1a I (sumPP I fun x => x + x ^ 2) (roundDomain ℝ) ∧
      AxiomP2a I (sumPP I fun x => x + x ^ 2) (roundDomain ℝ) ∧
      ¬ AxiomP8S (sumPP I fun x => x + x ^ 2) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, -, hφm, hφ0, hφ1, hsum⟩ := hlog
  refine ⟨sumPP_axiomP1a, sumPP_axiomP2a (S := Ici 0)
    (fun M πr h s hM => firstP_ip_nonneg h2 h3 h4 h5 hlam hφm hφ0 hφ1 hsum hM h s)
    (by fun_prop) ?_, sumPP_not_axiomP8S h7 (k₁ := 2) (k₂ := 2) two_pos two_pos ?_⟩
  · intro x hx y hy hxy
    simp only [mem_Ici] at hx hy
    nlinarith
  · rw [firstP_static_ip h3 hφ1 hsum two_pos]
    push_cast
    rw [Real.logb_self_eq_one one_lt_two]
    intro h
    nlinarith

/-- **Independence of (P8-S) in `FirstTheoremPOne`, by `κ I + 1`** (Section 6.2) [proved]: for
every `I` with (I7-S) and every `κ > 0`, `∑_h (κ I_h + 1)` meets (P1a) and (P2a) and fails (P8-S)
(R4 in 1 goal with itself: the constant is counted once on the left and twice on the right).

* `I`: the individual power object (implicit)
* `h7`: (I7-S) for `I` on the Round domain
* `κ`: the factor (implicit)
* `hκ`: `0 < κ`

The result is (P1a), (P2a) and not (P8-S) for `sumPP I (fun x => κ * x + 1)`. -/
theorem firstPOne_indep_affine (h7 : AxiomI7S I (roundDomain ℝ)) {κ : ℝ} (hκ : 0 < κ) :
    AxiomP1a I (sumPP I fun x => κ * x + 1) (roundDomain ℝ) ∧
      AxiomP2a I (sumPP I fun x => κ * x + 1) (roundDomain ℝ) ∧
      ¬ AxiomP8S (sumPP I fun x => κ * x + 1) (roundDomain ℝ) :=
  ⟨sumPP_axiomP1a, sumPP_axiomP2a (S := univ) (fun _ _ _ _ _ => mem_univ _) (by fun_prop)
    (fun x _ y _ hxy => by nlinarith),
    sumPP_not_axiomP8S h7 one_pos one_pos fun h => by linarith⟩

/-- **Independence of (P2a) in `FirstTheoremPOne`, by the constant 0** (Section 6.2) [proved]: for
every `C`, `I` with (C3) and `IPLogForm`, the aggregate 0 meets (P1a) and (P8-S) and fails (P2a)
(R4 in 1 and in 2 goals realise `{0}` and `{λ}`, `λ > 0`, with the same aggregate).

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `h3`: (C3) for `C` on the Round domain
* `hlog`: `IPLogForm C I (roundDomain ℝ)`

The result is (P1a), not (P2a), and (P8-S) for `sumPP I (fun _ => 0)`. -/
theorem firstPOne_indep_zero (h3 : AxiomC3 C (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) :
    AxiomP1a I (sumPP I fun _ => 0) (roundDomain ℝ) ∧
      ¬ AxiomP2a I (sumPP I fun _ => 0) (roundDomain ℝ) ∧
      AxiomP8S (sumPP I fun _ => 0) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, -, -, -, hφ1, hsum⟩ := hlog
  refine ⟨sumPP_axiomP1a, fun hP2 => ?_, fun _ _ _ _ _ _ _ _ => by simp [sumPP]⟩
  have hA₁ : Adm (roundDomain ℝ) (staticModel ℝ 1 1) unitPolicy :=
    ⟨staticModel_wf 1 one_pos, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hA₂ : Adm (roundDomain ℝ) (staticModel ℝ 1 2) unitPolicy :=
    ⟨staticModel_wf 1 two_pos, unitPolicy_isPolicy _ fun _ => rfl⟩
  have q₁ := firstP_ppAt_single (I := I) (P := sumPP I fun _ => 0) hA₁ 0 ()
  have q₂ := firstP_ppAt_single (I := I) (P := sumPP I fun _ => 0) hA₂ 0 ()
  rw [firstP_static_ip h3 hφ1 hsum one_pos, ← Multiset.cons_zero] at q₁
  rw [firstP_static_ip h3 hφ1 hsum two_pos, ← Multiset.cons_zero] at q₂
  have := hP2.1 0 _ _ _ _ q₁ q₂ (by
    push_cast
    rw [Real.logb_one, Real.logb_self_eq_one one_lt_two]
    linarith)
  simp [sumPP] at this

end POneParts

end SafeAgents
