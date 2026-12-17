import SafeAgents.Power.Axioms.FirstP
import SafeAgents.Power.Axioms.RestLaw
import SafeAgents.Power.Axioms.ProfileN

/-!
# First theorems of the level P on the Round domain, many humans: X6

Step X6 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.2, many humans), the
sum form first (ruling 111): the forms `PPLogSumForm` (the paper's) and `PPLogMeanForm`, the
necessity of the candidate claims `FirstTheoremPRoundSum` (proved in
`SafeAgents/Power/Axioms/FirstPRoundSum.lean`) and `FirstTheoremPRoundMean` (false, in the
trial; its repair is in `SafeAgents/Power/Axioms/FirstPRoundMean.lean`), and the independence of
the axioms of the sum form.

* **Aggregates of the form `H_n (∑_h e(I_h))`** `outerSumPP`, with lemmas for the axioms:
  `outerSumPP_axiomP1a`, `outerSumPP_axiomP2a`, `outerSumPP_axiomP3a`, `outerSumPP_axiomP8S` and
  `outerSumPP_not_axiomP8S`; with `e x = 2^(−ξ x)`: `outerSumPP_axiomP5S`, `outerSumPP_axiomP5SC`,
  `outerSumPP_axiomP7a` and `outerSumPP_axiomP4a` (the old powers are kept by (C1a) and (I1a),
  `firstP_addHuman_ip`).
* **Static components** (the note's Section 6.1): `firstP_static_sum`, `firstP_static_shift`
  (with (I7-S) a static component adds `λ ld k` to every individual power),
  `firstP_prodStatic_expSum`, `firstP_static_ip_n`.
* **Necessity**: the aggregates `logSumPP` and `logMeanPP`; `firstPRoundSum_necessity`,
  `firstPRoundMean_necessity` (with `logMeanPP_axiomP1b`), and `logMeanPP_not_axiomP4a` (the mean
  form fails (P4a), by the bystander of X4, `addBystander`).
* **Independence for the sum form**: `firstPRoundSum_indep_mean` (without (P4a): the mean form),
  `firstPRoundSum_indep_kink` (without (P5-SC): `Ψ ∘` the sum form, `logSumKinkPP`, with
  `logSumKinkPP_not_axiomP5SC`), `firstPRoundSum_indep_shift` (without (P8-S): the sum form plus
  a constant, `logSumShiftPP`).
* **The claims**: `FirstTheoremPRoundSum` is proved in
  `SafeAgents/Power/Axioms/FirstPRoundSum.lean` (`firstTheoremPRoundSum`);
  `FirstTheoremPRoundMean` is false (its (P7a) holds emptily) and is disproved in the trial
  (`Trial/Power/Axioms/FirstPRound.lean`, `not_firstTheoremPRoundMean_of`, and
  `Trial/Power/Axioms/FirstPRoundPaper.lean`, `not_firstTheoremPRoundMean`); the repaired claim
  `FirstTheoremPRoundMeanNonneg` is proved in `SafeAgents/Power/Axioms/FirstPRoundMean.lean`.

**Status**: every theorem here is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`). The independence of (P3a) for the sum form (the `θ`-model of
the note) is proved in `SafeAgents/Power/Axioms/FirstPRoundTheta.lean`
(`firstPRoundSum_indep_P3a`).

**Departures from the note.** Necessity and independence are proved for every `C`, `I` with the
hypotheses named, and for aggregates defined here (`logSumPP`, `logMeanPP` and the
counter-models). For the mean form, (P7a) is shown for the disjunction, not (P6a).
-/

namespace SafeAgents

open Set

/-- **The log-sum form of present aggregate power** (`notes/phase-a-ptl-findings.md`, Section 6.2,
the paper's form): for some `κ > 0` and `ξ > 0`, every realised profile `m` of individual powers
(`PPAt`) has the aggregate `−κ ld ∑_{x ∈ m} 2^(−ξ x)` (`ld = log₂`).

* `I`: the individual power object (level I) on the Round domain over ℝ
* `P`: the present aggregate power object (level P) on the Round domain over ℝ
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def PPLogSumForm (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ (m : Multiset ℝ) (v : ℝ), PPAt I P 𝒟 m v →
    v = -κ * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum

/-- **The log-mean form of present aggregate power** (`notes/phase-a-ptl-findings.md`,
Section 6.2): as `PPLogSumForm`, with the sum divided by the size `card m` of the profile:
`−κ ld ((1 / card m) ∑_{x ∈ m} 2^(−ξ x))`.

* `I`: the individual power object (level I) on the Round domain over ℝ
* `P`: the present aggregate power object (level P) on the Round domain over ℝ
* `𝒟`: the domain, a class of models of the Round domain

The result is that proposition. -/
def PPLogMeanForm (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ (m : Multiset ℝ) (v : ℝ), PPAt I P 𝒟 m v →
    v = -κ * Real.logb 2 ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m)

/-- **An aggregate of the form `H_n (∑_h e(I_h))`** (for the necessity and independence of the
note's Section 6.2): the counted humans `who`, of number `n`, have the aggregate
`H n (∑_{h ∈ who} e (I_h(s)))`.

* `I`: the individual power object (level I) on the Round domain over ℝ
* `e`: the generator applied to each individual power
* `H`: the outer function for each number of counted humans

The result is a present aggregate power object on the Round domain over ℝ. -/
noncomputable def outerSumPP (I : RoundIPObject ℝ) (e : ℝ → ℝ) (H : ℕ → ℝ → ℝ) :
    RoundPPObject ℝ :=
  ⟨fun M πr who s => H who.length ((who.map fun h => e (I.val M πr h s)).sum)⟩

/-- **The aggregate of the log-sum form**: `outerSumPP` with `e x = 2^(−ξ x)` and
`H n S = −κ ld S`, which has `PPLogSumForm` (`firstPRoundSum_necessity`).

* `I`: the individual power object (level I) on the Round domain over ℝ
* `κ`: the factor `κ`
* `ξ`: the rate `ξ`

The result is a present aggregate power object on the Round domain over ℝ. -/
noncomputable def logSumPP (I : RoundIPObject ℝ) (κ ξ : ℝ) : RoundPPObject ℝ :=
  outerSumPP I (fun x => (2 : ℝ) ^ (-(ξ * x))) fun _ S => -κ * Real.logb 2 S

/-- **The aggregate of the log-mean form**: `outerSumPP` with `e x = 2^(−ξ x)` and
`H n S = −κ ld (S / n)`, which has `PPLogMeanForm` (`firstPRoundMean_necessity`).

* `I`: the individual power object (level I) on the Round domain over ℝ
* `κ`: the factor `κ`
* `ξ`: the rate `ξ`

The result is a present aggregate power object on the Round domain over ℝ. -/
noncomputable def logMeanPP (I : RoundIPObject ℝ) (κ ξ : ℝ) : RoundPPObject ℝ :=
  outerSumPP I (fun x => (2 : ℝ) ^ (-(ξ * x))) fun n S => -κ * Real.logb 2 (S / n)

/-! ### Aggregates of the form `H_n (∑_h e(I_h))` -/

section Outer

variable {I : RoundIPObject ℝ} {e : ℝ → ℝ} {H : ℕ → ℝ → ℝ} {𝒟 : RoundDomain ℝ}

/-- the aggregate of a realised profile under `outerSumPP`.

* `I`: the individual power object (level I) (implicit)
* `e`: the generator `e` of the aggregate (implicit)
* `H`: the outer functions `H n` of the aggregate (implicit)
* `𝒟`: the domain (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `PPAt I (outerSumPP I e H) 𝒟 m v`

The result is `v = H (card m) (∑_{x ∈ m} e x)` and `m ≠ 0`. -/
theorem outerSumPP_ppAt {m : Multiset ℝ} {v : ℝ} (h : PPAt I (outerSumPP I e H) 𝒟 m v) :
    v = H (Multiset.card m) (m.map e).sum ∧ m ≠ 0 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, -, -, hne, rfl, rfl⟩ := h
  refine ⟨by simp [outerSumPP, ipProfile, List.map_map, Function.comp_def], ?_⟩
  simp [ipProfile, hne]

/-- **`outerSumPP` satisfies (P1a)**: its aggregate depends on the realised profile only.

* `I`: the individual power object (level I) (implicit)
* `e`: the generator `e` of the aggregate (implicit)
* `H`: the outer functions `H n` of the aggregate (implicit)
* `𝒟`: the domain (implicit)

The result is `AxiomP1a I (outerSumPP I e H) 𝒟`. -/
theorem outerSumPP_axiomP1a : AxiomP1a I (outerSumPP I e H) 𝒟 := fun _ _ _ h h' =>
  (outerSumPP_ppAt h).1.trans (outerSumPP_ppAt h').1.symm

/-- the sum of a positive generator over a non-empty multiset of `A` is positive.

* `e`: the generator (implicit)
* `A`: the set (implicit)
* `he`: `e` is positive on `A`
* `m`: the multiset (implicit)
* `hm`: `m ≠ 0`
* `hA`: every entry of `m` lies in `A`

The result is `0 < ∑_{x ∈ m} e x`. -/
theorem firstP_sum_pos {A : Set ℝ} (he : ∀ x ∈ A, 0 < e x) {m : Multiset ℝ} (hm : m ≠ 0)
    (hA : ∀ x ∈ m, x ∈ A) : 0 < (m.map e).sum := by
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hm
  obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hx
  rw [Multiset.map_cons, Multiset.sum_cons]
  have h1 := he x (hA x (Multiset.mem_cons_self _ _))
  have h2 : 0 ≤ (r.map e).sum := Multiset.sum_nonneg fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    exact (he z (hA z (Multiset.mem_cons_of_mem hz))).le
  linarith

/-- the sum of a positive generator over a multiset of `A` is at least 0.

* `e`: the generator (implicit)
* `A`: the set (implicit)
* `he`: `e` is positive on `A`
* `m`: the multiset (implicit)
* `hA`: every entry of `m` lies in `A`

The result is `0 ≤ ∑_{x ∈ m} e x`. -/
theorem firstP_sum_nonneg {A : Set ℝ} (he : ∀ x ∈ A, 0 < e x) {m : Multiset ℝ}
    (hA : ∀ x ∈ m, x ∈ A) : 0 ≤ (m.map e).sum :=
  Multiset.sum_nonneg fun y hy => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
    exact (he z (hA z hz)).le

/-- **`outerSumPP` satisfies (P2a)** if `e` is continuous, strictly decreasing and positive on a set
`A` of all realised individual powers, and every `H n`, `n > 0`, is continuous and strictly
decreasing on `(0, ∞)`.

* `I`: the individual power object (level I) (implicit)
* `e`: the generator `e` of the aggregate (implicit)
* `H`: the outer functions `H n` of the aggregate (implicit)
* `𝒟`: the domain (implicit)
* `A`: a set that contains every realised individual power (implicit)
* `hI`: every individual power of an admissible pair of `𝒟` lies in `A`
* `hec`: `e` is continuous on `A`
* `hem`: `e` is strictly decreasing on `A`
* `he`: `e` is positive on `A`
* `hHc`: every `H n`, `n > 0`, is continuous on `(0, ∞)`
* `hHm`: every `H n`, `n > 0`, is strictly decreasing on `(0, ∞)`

The result is `AxiomP2a I (outerSumPP I e H) 𝒟`. -/
theorem outerSumPP_axiomP2a {A : Set ℝ}
    (hI : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm 𝒟 M πr → I.val M πr h s ∈ A)
    (hec : ContinuousOn e A) (hem : StrictAntiOn e A) (he : ∀ x ∈ A, 0 < e x)
    (hHc : ∀ n, 0 < n → ContinuousOn (H n) (Ioi 0))
    (hHm : ∀ n, 0 < n → StrictAntiOn (H n) (Ioi 0)) :
    AxiomP2a I (outerSumPP I e H) 𝒟 := by
  refine ⟨fun r x y v w hv hw hxy => ?_, fun m v hmv ε hε => ?_⟩
  · have hx := firstP_ppAt_mem hI hv x (Multiset.mem_cons_self _ _)
    have hy := firstP_ppAt_mem hI hw y (Multiset.mem_cons_self _ _)
    have hr : 0 ≤ (r.map e).sum := firstP_sum_nonneg he fun z hz =>
      firstP_ppAt_mem hI hv z (Multiset.mem_cons_of_mem hz)
    obtain ⟨hv, -⟩ := outerSumPP_ppAt hv
    obtain ⟨hw, -⟩ := outerSumPP_ppAt hw
    rw [hv, hw, Multiset.card_cons, Multiset.card_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.sum_cons, Multiset.sum_cons]
    have hexy := hem hx hy hxy
    have hey := he y hy
    have h1 : e y + (r.map e).sum ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
    have h2 : e x + (r.map e).sum ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
    exact hHm _ (Nat.succ_pos _) h1 h2 (by linarith)
  · have hmA := firstP_ppAt_mem hI hmv
    obtain ⟨hv, hm0⟩ := outerSumPP_ppAt hmv
    have hS := firstP_sum_pos he hm0 hmA
    obtain ⟨η, hη, hηH⟩ := Metric.continuousOn_iff.1
      (hHc (Multiset.card m) (Multiset.card_pos.2 hm0)) _ hS ε hε
    obtain ⟨δ, hδ, hδS⟩ := firstP_sum_cont hec hmA (lt_min hη hS)
    refine ⟨δ, hδ, fun m' v' hm' hn => ?_⟩
    obtain ⟨hv', -⟩ := outerSumPP_ppAt hm'
    have hcard : Multiset.card m' = Multiset.card m := by
      obtain ⟨xs, ys, rfl, rfl, hl⟩ := hn
      simp [hl.length_eq]
    have hb := hδS m' hn (firstP_ppAt_mem hI hm')
    rw [hv, hv', hcard]
    have h1 : 0 < (m'.map e).sum := by
      have := (abs_lt.1 (lt_of_lt_of_le hb (min_le_right _ _))).1; linarith
    have := hηH _ h1 (by rw [Real.dist_eq]; exact lt_of_lt_of_le hb (min_le_left _ _))
    rwa [Real.dist_eq] at this

/-- **`outerSumPP` satisfies (P3a)** (the independence of a coordinate) if `e` is positive on a set
`A` of all realised individual powers and every `H n`, `n > 0`, is strictly decreasing on
`(0, ∞)`.

* `I`: the individual power object (level I) (implicit)
* `e`: the generator `e` of the aggregate (implicit)
* `H`: the outer functions `H n` of the aggregate (implicit)
* `𝒟`: the domain (implicit)
* `A`: a set that contains every realised individual power (implicit)
* `hI`: every individual power of an admissible pair of `𝒟` lies in `A`
* `he`: `e` is positive on `A`
* `hHm`: every `H n`, `n > 0`, is strictly decreasing on `(0, ∞)`

The result is `AxiomP3a I (outerSumPP I e H) 𝒟`. -/
theorem outerSumPP_axiomP3a {A : Set ℝ}
    (hI : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm 𝒟 M πr → I.val M πr h s ∈ A)
    (he : ∀ x ∈ A, 0 < e x) (hHm : ∀ n, 0 < n → StrictAntiOn (H n) (Ioi 0)) :
    AxiomP3a I (outerSumPP I e H) 𝒟 := by
  intro r₁ r₂ z z' v₁ v₂ v₁' v₂' hc h₁ h₂ h₁' h₂'
  have hz := firstP_ppAt_mem hI h₁ z (Multiset.mem_cons_self _ _)
  have hz' := firstP_ppAt_mem hI h₁' z' (Multiset.mem_cons_self _ _)
  have hr₁ := firstP_sum_nonneg he fun x hx => firstP_ppAt_mem hI h₁ x (Multiset.mem_cons_of_mem hx)
  have hr₂ := firstP_sum_nonneg he fun x hx => firstP_ppAt_mem hI h₂ x (Multiset.mem_cons_of_mem hx)
  have ez := he z hz
  have ez' := he z' hz'
  rw [(outerSumPP_ppAt h₁).1, (outerSumPP_ppAt h₂).1, (outerSumPP_ppAt h₁').1,
    (outerSumPP_ppAt h₂').1]
  simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, hc]
  have a₁ : e z + (r₁.map e).sum ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
  have a₂ : e z + (r₂.map e).sum ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
  have a₃ : e z' + (r₁.map e).sum ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
  have a₄ : e z' + (r₂.map e).sum ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by linarith)
  rw [StrictAntiOn.lt_iff_gt (hHm _ (Nat.succ_pos _)) a₁ a₂,
    StrictAntiOn.lt_iff_gt (hHm _ (Nat.succ_pos _)) a₃ a₄]
  constructor <;> intro h <;> linarith

/-- **`outerSumPP` satisfies (P8-S)**, with (I7-S), if `H 1 ∘ e` is additive on a set `A` of all
realised individual powers.

* `I`: the individual power object (level I) (implicit)
* `e`: the generator `e` of the aggregate (implicit)
* `H`: the outer functions `H n` of the aggregate (implicit)
* `𝒟`: the domain (implicit)
* `A`: a set that contains every realised individual power (implicit)
* `hI`: every individual power of an admissible pair of `𝒟` lies in `A`
* `h7`: (I7-S) for `I` on `𝒟`
* `hH`: `H 1 (e (x + y)) = H 1 (e x) + H 1 (e y)` for `x, y ∈ A`

The result is `AxiomP8S (outerSumPP I e H) 𝒟`. -/
theorem outerSumPP_axiomP8S {A : Set ℝ}
    (hI : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
      (h : Fin n) (s : St), Adm 𝒟 M πr → I.val M πr h s ∈ A)
    (h7 : AxiomI7S I 𝒟) (hH : ∀ x ∈ A, ∀ y ∈ A, H 1 (e (x + y)) = H 1 (e x) + H 1 (e y)) :
    AxiomP8S (outerSumPP I e H) 𝒟 := by
  intro St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ t₂ hA₁ hA₂ hst hP
  simp only [outerSumPP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_singleton]
  rw [h7 M₁ π₁ M₂ π₂ 0 s₁ t₂ hA₁ hA₂ hst hP]
  exact hH _ (hI M₁ π₁ 0 s₁ hA₁) _ (hI M₂ π₂ 0 t₂ hA₂)

/-- **`outerSumPP` fails (P8-S)**, with (I7-S), if `H 1 ∘ e` is not additive at the powers of the
human of R4 (`staticModel ℝ 1 k₁` and `staticModel ℝ 1 k₂`).

* `I`: the individual power object (level I) (implicit)
* `e`: the generator `e` of the aggregate (implicit)
* `H`: the outer functions `H n` of the aggregate (implicit)
* `h7`: (I7-S) for `I` on the Round domain
* `k₁`, `k₂`: the numbers of goals of the two static models (implicit)
* `hk₁`: `0 < k₁`
* `hk₂`: `0 < k₂`
* `hg`: `H 1 ∘ e` is not additive at the two powers

The result is `¬ AxiomP8S (outerSumPP I e H) (roundDomain ℝ)`. -/
theorem outerSumPP_not_axiomP8S (h7 : AxiomI7S I (roundDomain ℝ)) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁)
    (hk₂ : 0 < k₂)
    (hg : H 1 (e (I.val (staticModel ℝ 1 k₁) unitPolicy 0 ()
        + I.val (staticModel ℝ 1 k₂) unitPolicy 0 ()))
      ≠ H 1 (e (I.val (staticModel ℝ 1 k₁) unitPolicy 0 ()))
        + H 1 (e (I.val (staticModel ℝ 1 k₂) unitPolicy 0 ()))) :
    ¬ AxiomP8S (outerSumPP I e H) (roundDomain ℝ) := by
  intro hP8
  have hA₁ : Adm (roundDomain ℝ) (staticModel ℝ 1 k₁) unitPolicy :=
    ⟨staticModel_wf 1 hk₁, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hA₂ : Adm (roundDomain ℝ) (staticModel ℝ 1 k₂) unitPolicy :=
    ⟨staticModel_wf 1 hk₂, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hP : (roundDomain ℝ) ((staticModel ℝ 1 k₁).prodStatic (staticModel ℝ 1 k₂)) :=
    RoundModel.prodStatic_wf _ _ hA₁.1 hA₂.1
  have e' := hP8 _ unitPolicy _ unitPolicy () () hA₁ hA₂ (staticModel_isStatic ℝ 1 k₂) hP
  simp only [outerSumPP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.length_singleton] at e'
  rw [h7 _ unitPolicy _ unitPolicy 0 () () hA₁ hA₂ (staticModel_isStatic ℝ 1 k₂) hP] at e'
  exact hg e'

end Outer


/-! ### Policies -/

/-- a policy that plays the first action of the menu, and nothing where the menu is empty.

* `St`: the states (implicit)
* `A`: the actions (implicit)
* `menu`: the menu at each state

The result is a law of actions at each state. -/
noncomputable def firstP_headPolicy {St A : Type} (menu : St → List A) : St → FinDist ℝ A :=
  fun s => match menu s with
    | [] => FinDist.zero
    | a :: _ => FinDist.pure a

/-- every menu has a policy (`firstP_headPolicy`).

* `St`: the states (implicit)
* `A`: the actions (implicit)
* `menu`: the menu at each state

The result is the existence of `π` with `IsPolicy menu π`. -/
theorem firstP_exists_policy {St A : Type} (menu : St → List A) :
    ∃ π : St → FinDist ℝ A, IsPolicy menu π := by
  refine ⟨firstP_headPolicy menu, fun s => ?_⟩
  unfold firstP_headPolicy
  split
  · rename_i h
    refine ⟨fun a ha => ?_, fun hne => absurd h hne⟩
    obtain ⟨w, hw, -⟩ := ha
    simp [FinDist.zero] at hw
  · rename_i a l h
    refine ⟨fun b hb => ?_, fun _ => FinDist.isProb_pure _⟩
    rw [FinDist.Charges.of_pure hb, h]
    exact List.mem_cons_self ..

/-! ### Static components -/

section Static

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- at a state of a static model, the sum `∑_g φ(C^g)` of a human is its number of goals that
contain the state, times `φ 1` (by (C3) and (C2a)).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `φ`: the generator (implicit)
* `hφ0`: `φ 0 = 0`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of the Round domain
* `hst`: `M` is static (all states terminal)
* `h`: the human
* `t`: the state

The result is `∑_{g ∈ goals h} φ(C^g_h(t)) = goalCount h t * φ 1`. -/
theorem firstP_static_sum (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π) (hst : M.IsStatic) (h : Fin n)
    (t : St) :
    ((M.goals h).map fun g => φ (C.val M π h g t)).sum = M.goalCount h t * φ 1 := by
  have e : ((M.goals h).map fun g => φ (C.val M π h g t)) =
      (M.goals h).map fun g => if M.target g t then φ 1 else 0 := by
    refine List.map_congr_left fun g hg => ?_
    cases ht : M.target g t
    · rw [gac_terminal h2 hM hg (hst t) ht, hφ0]
      rfl
    · rw [gac_target h3 hM hg ht]
      rfl
  rw [e, ← Multiset.sum_coe, coe_map_ite]
  simp [RoundModel.goalCount, Multiset.sum_replicate, Multiset.sum_nsmul]

/-- **a static component adds `λ ld k` to every individual power** (the note's Section 6.1): with
(I7-S), under `IPSumForm` with `λ ld`, the power of `h` in the product at `(s, t₂)` is its power
at `s` plus `λ ld` of its number of goals that contain `t₂`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `h7`: (I7-S) for `I` on the Round domain
* `n`, `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit)
* `M₁`: the first model (implicit)
* `π₁`: the robot's policy in `M₁` (implicit)
* `M₂`: the static model (implicit)
* `hA₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` lies in the Round domain
* `hst`: `M₂` is static
* `hP`: the product `M₁.prodStatic M₂` lies in the Round domain
* `h`: the human
* `s`: the state of `M₁`
* `t₂`: the state of `M₂`

The result is `I_h(s, t₂) = I_h(s) + λ ld (M₂.goalCount h t₂)` in the product. -/
theorem firstP_static_shift (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} (hA₁ : Adm (roundDomain ℝ) M₁ π₁)
    (hM₂ : (roundDomain ℝ) M₂) (hst : M₂.IsStatic) (hP : (roundDomain ℝ) (M₁.prodStatic M₂))
    (h : Fin n) (s : St₁) (t₂ : St₂) :
    I.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (s, t₂)
      = I.val M₁ π₁ h s + lam * Real.logb 2 (M₂.goalCount h t₂) := by
  obtain ⟨π₂, hπ₂⟩ := firstP_exists_policy M₂.robotMenu
  have hA₂ : Adm (roundDomain ℝ) M₂ π₂ := ⟨hM₂, hπ₂⟩
  rw [h7 M₁ π₁ M₂ π₂ h s t₂ hA₁ hA₂ hst hP, hsum M₂ π₂ h t₂ hA₂,
    firstP_static_sum h2 h3 hφ0 hA₂ hst h t₂, hφ1, mul_one]

end Static


/-! ### The generator `2^(−ξ x)`: (P5-S), (P5-SC), (P7a) and (P4a) -/

section Exp

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {H : ℕ → ℝ → ℝ} {ξ : ℝ}

/-- a shift of every entry by `c` multiplies the sum of `2^(−ξ x)` by `2^(−ξ c)`.

* `ξ`: the rate
* `c`: the shift
* `xs`: the list of entries

The result is `∑_{x ∈ xs} 2^(−ξ (x + c)) = 2^(−ξ c) ∑_{x ∈ xs} 2^(−ξ x)`. -/
theorem firstP_sum_exp_shift (ξ c : ℝ) (xs : List ℝ) :
    (xs.map fun x => (2 : ℝ) ^ (-(ξ * (x + c)))).sum
      = (2 : ℝ) ^ (-(ξ * c)) * (xs.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, mul_add ((2 : ℝ) ^ (-(ξ * c)))]
    congr 1
    rw [← Real.rpow_add two_pos]
    congr 1
    ring

/-- the sum of `2^(−ξ f h)` over a non-empty list is positive.

* `ξ`: the rate
* `α`: the type of the entries (implicit)
* `f`: the values
* `l`: the list (implicit)
* `hl`: `l ≠ []`

The result is `0 < ∑_{h ∈ l} 2^(−ξ f h)`. -/
theorem firstP_exp_sum_pos (ξ : ℝ) {α : Type} (f : α → ℝ) {l : List α} (hl : l ≠ []) :
    0 < (l.map fun h => (2 : ℝ) ^ (-(ξ * f h))).sum :=
  List.sum_pos _ (fun x hx => by
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
    exact Real.rpow_pos_of_pos two_pos _) (by simpa using hl)

/-- **a static component multiplies the sum of `2^(−ξ I_h)` by `2^(−ξ λ ld k)`**, where every
counted human lies in `k` goals that contain `t₂` (by `firstP_static_shift`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `ξ`: the rate (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `h7`: (I7-S) for `I` on the Round domain
* `n`, `St₁`, `Ar₁`, `Ah₁`, `Γ₁`, `St₂`, `Ar₂`, `Ah₂`, `Γ₂`: the parameters of the two models
  (implicit)
* `M₁`: the first model (implicit)
* `π₁`: the robot's policy in `M₁` (implicit)
* `M₂`: the static model (implicit)
* `hA₁`: `(M₁, π₁)` is an admissible pair of the Round domain
* `hM₂`: `M₂` lies in the Round domain
* `hst`: `M₂` is static
* `hP`: the product lies in the Round domain
* `who`: the counted humans (implicit)
* `k`: the number of goals (implicit)
* `s`: the state of `M₁`
* `t₂`: the state of `M₂`
* `hk`: every counted human lies in `k` goals that contain `t₂` (`GoalCountIs`)

The result is the equation of the two sums. -/
theorem firstP_prodStatic_expSum (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) {n : ℕ} {St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ : Type}
    {M₁ : RoundModel n St₁ Ar₁ Ah₁ Γ₁ ℝ} {π₁ : St₁ → FinDist ℝ Ar₁}
    {M₂ : RoundModel n St₂ Ar₂ Ah₂ Γ₂ ℝ} (hA₁ : Adm (roundDomain ℝ) M₁ π₁)
    (hM₂ : (roundDomain ℝ) M₂) (hst : M₂.IsStatic) (hP : (roundDomain ℝ) (M₁.prodStatic M₂))
    {who : List (Fin n)} {k : ℕ} (s : St₁) (t₂ : St₂) (hk : M₂.GoalCountIs who t₂ k) :
    (who.map fun h =>
        (2 : ℝ) ^ (-(ξ * I.val (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) h (s, t₂)))).sum
      = (2 : ℝ) ^ (-(ξ * (lam * Real.logb 2 k)))
        * (who.map fun h => (2 : ℝ) ^ (-(ξ * I.val M₁ π₁ h s))).sum := by
  rw [List.map_congr_left fun h hh => by
    rw [firstP_static_shift h2 h3 hφ0 hφ1 hsum h7 hA₁ hM₂ hst hP h s t₂, hk h hh]]
  have := firstP_sum_exp_shift ξ (lam * Real.logb 2 k) (who.map fun h => I.val M₁ π₁ h s)
  simpa [List.map_map, Function.comp_def] using this

/-- **`outerSumPP` with `e x = 2^(−ξ x)` satisfies (P5-SC)**, with (I7-S), if every `H n`, `n > 0`,
changes by an amount that depends on the factor only when its argument is multiplied by it.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `H`: the outer functions `H n` of the aggregate (implicit)
* `ξ`: the rate `ξ` of the generator `2^(−ξ x)` (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `h7`: (I7-S) for `I` on the Round domain
* `hH`: `H n (a S) − H n S = H n (a S') − H n S'` for `n > 0` and `a, S, S' > 0`

The result is `AxiomP5SC (outerSumPP I (fun x => 2^(−ξ x)) H) (roundDomain ℝ)`. -/
theorem outerSumPP_axiomP5SC (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ))
    (hH : ∀ (n : ℕ) (a S S' : ℝ), 0 < n → 0 < a → 0 < S → 0 < S' →
      H n (a * S) - H n S = H n (a * S') - H n S') :
    AxiomP5SC (outerSumPP I (fun x => (2 : ℝ) ^ (-(ξ * x))) H) (roundDomain ℝ) := by
  intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s t₂ n' St₁' Ar₁' Ah₁' Γ₁' St₂' Ar₂' Ah₂'
    Γ₂' M₁' π₁' M₂' who' s' t₂' k hA₁ hM₂ hst hP _ hne hA₁' hM₂' hst' hP' _ hne' hlen hk hk'
  show H who.length _ - H who.length _ = H who'.length _ - H who'.length _
  rw [firstP_prodStatic_expSum h2 h3 hφ0 hφ1 hsum h7 hA₁ hM₂ hst hP s t₂ hk,
    firstP_prodStatic_expSum h2 h3 hφ0 hφ1 hsum h7 hA₁' hM₂' hst' hP' s' t₂' hk', hlen]
  exact hH _ _ _ _ (List.length_pos_of_ne_nil hne') (Real.rpow_pos_of_pos two_pos _)
    (firstP_exp_sum_pos ξ _ hne) (firstP_exp_sum_pos ξ _ hne')

/-- **`outerSumPP` with `e x = 2^(−ξ x)` satisfies (P5-S)**, with (I7-S), if every `H n`,
`n > 0`, is strictly decreasing on `(0, ∞)`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `H`: the outer functions `H n` of the aggregate (implicit)
* `ξ`: the rate `ξ` of the generator `2^(−ξ x)` (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `h7`: (I7-S) for `I` on the Round domain
* `hHm`: every `H n`, `n > 0`, is strictly decreasing on `(0, ∞)`

The result is `AxiomP5S (outerSumPP I (fun x => 2^(−ξ x)) H) (roundDomain ℝ)`. -/
theorem outerSumPP_axiomP5S (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) (hHm : ∀ n, 0 < n → StrictAntiOn (H n) (Ioi 0)) :
    AxiomP5S (outerSumPP I (fun x => (2 : ℝ) ^ (-(ξ * x))) H) (roundDomain ℝ) := by
  intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ who s s' t₂ k hA₁ hM₂ hst hP _ hne hk hlt
  change H who.length _ < H who.length _ at hlt
  show H who.length _ < H who.length _
  rw [firstP_prodStatic_expSum h2 h3 hφ0 hφ1 hsum h7 hA₁ hM₂ hst hP s t₂ hk,
    firstP_prodStatic_expSum h2 h3 hφ0 hφ1 hsum h7 hA₁ hM₂ hst hP s' t₂ hk]
  have ha := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(ξ * (lam * Real.logb 2 k)))
  have hS := firstP_exp_sum_pos ξ (fun h => I.val M₁ π₁ h s) hne
  have hS' := firstP_exp_sum_pos ξ (fun h => I.val M₁ π₁ h s') hne
  have hl := hHm _ (List.length_pos_of_ne_nil hne)
  rw [StrictAntiOn.lt_iff_gt hl (mem_Ioi.2 hS) (mem_Ioi.2 hS')] at hlt
  rw [StrictAntiOn.lt_iff_gt hl (mem_Ioi.2 (mul_pos ha hS)) (mem_Ioi.2 (mul_pos ha hS'))]
  exact mul_lt_mul_of_pos_left hlt ha

/-- **`outerSumPP` with `e x = 2^(−ξ x)`, `ξ > 0`, satisfies (P7a)** if every `H n`, `n > 0`, is
strictly decreasing on `(0, ∞)`: the witnesses are the powers 0 and `1 / ξ`.

* `I`: the individual power object (level I) (implicit)
* `H`: the outer functions `H n` of the aggregate (implicit)
* `ξ`: the rate (implicit)
* `hξ`: `0 < ξ`
* `hHm`: every `H n`, `n > 0`, is strictly decreasing on `(0, ∞)`
* `𝒟`: the domain (implicit)

The result is `AxiomP7a I (outerSumPP I (fun x => 2^(−ξ x)) H) 𝒟`. -/
theorem outerSumPP_axiomP7a (hξ : 0 < ξ) (hHm : ∀ n, 0 < n → StrictAntiOn (H n) (Ioi 0))
    {𝒟 : RoundDomain ℝ} :
    AxiomP7a I (outerSumPP I (fun x => (2 : ℝ) ^ (-(ξ * x))) H) 𝒟 := by
  refine ⟨0, 1 / ξ, by positivity, fun x₃ r v v' _ hv hv' hlt => ?_⟩
  rw [(outerSumPP_ppAt hv).1, (outerSumPP_ppAt hv').1] at hlt
  simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at hlt
  have e₂ : (2 : ℝ) ^ (-(ξ * (1 / ξ))) = 1 / 2 := by
    rw [mul_one_div_cancel hξ.ne', Real.rpow_neg_one]; norm_num
  have e₀ : (2 : ℝ) ^ (-(ξ * 0)) = 1 := by simp
  rw [e₂, e₀] at hlt
  have hR : 0 ≤ (r.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum :=
    Multiset.sum_nonneg fun y hy => by
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hy
      exact (Real.rpow_pos_of_pos two_pos _).le
  have h₃ := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(ξ * x₃))
  have := hHm (Multiset.card r + 1 + 1) (Nat.succ_pos _)
    (mem_Ioi.2 (show (0 : ℝ) < 1 / 2 + (1 / 2 + _) by linarith))
    (mem_Ioi.2 (show (0 : ℝ) < 1 + ((2 : ℝ) ^ (-(ξ * x₃)) + _) by linarith))
    (show (1 : ℝ) / 2 + (1 / 2 + (r.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
      < 1 + ((2 : ℝ) ^ (-(ξ * x₃)) + (r.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum) by linarith)
  linarith

/-- **an added human that keeps the old behaviour keeps the old powers** (by (C1a) and (I1a)): the
old human `h` has the same individual power at `s` in `M.addHuman …` as in `M`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h1`: (C1a) for `C` on the Round domain
* `i1`: (I1a) for `C`, `I` on the Round domain
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hM`: `(M, πr)` is an admissible pair of the Round domain
* `Γ'`, `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of the added human (implicit)
* `hnew`: the new model lies in the Round domain
* `hK`: the new data keep the believed behaviour of the old humans (`KeepsOldBehaviour`)
* `h`: the old human
* `s`: the state

The result is `I.val (M.addHuman …) πr h.castSucc s = I.val M πr h s`. -/
theorem firstP_addHuman_ip (h1 : AxiomC1a C (roundDomain ℝ))
    (i1 : AxiomI1a C I (roundDomain ℝ)) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M πr)
    {Γ' : Type} {menu : St → List Ah} {goals' : List Γ'} {target' : Γ' → St → Bool}
    {cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah)}
    {joint' : St → FinDist ℝ (List Ah)}
    (hnew : (roundDomain ℝ) (M.addHuman menu goals' target' cond' joint'))
    (hK : M.KeepsOldBehaviour goals' cond' joint') (h : Fin n) (s : St) :
    I.val (M.addHuman menu goals' target' cond' joint') πr h.castSucc s = I.val M πr h s := by
  have hA' : Adm (roundDomain ℝ) (M.addHuman menu goals' target' cond' joint') πr :=
    ⟨hnew, hM.2⟩
  have hg : (M.addHuman menu goals' target' cond' joint').goals h.castSucc
      = (M.goals h).map Sum.inl := by
    simp [RoundModel.addHuman]
  have hcap : capProfile C (M.addHuman menu goals' target' cond' joint') πr h.castSucc s
      = capProfile C M πr h s := by
    unfold capProfile
    rw [hg, List.map_map]
    congr 1
    refine List.map_congr_left fun g hgm => ?_
    exact h1 _ πr h.castSucc (Sum.inl g) M πr h g s hA' hM
      (by rw [hg]; exact List.mem_map_of_mem hgm) hgm rfl
      (RoundModel.addHuman_restLaw_cond M menu goals' target' cond' joint' hK πr h hgm s)
  exact i1 _ _ _ ⟨_, _, _, _, _, _, πr, h.castSucc, s, hA', rfl, rfl⟩
    (hcap ▸ ⟨_, _, _, _, _, M, πr, h, s, hM, rfl, rfl⟩)

/-- **`outerSumPP` with `e x = 2^(−ξ x)`, `ξ > 0`, and one outer function `H₀` continuous on
`(0, ∞)` satisfies (P4a)**, by (C1a) and (I1a): the old powers are kept, and the bystander adds
`2^(−ξ y)`, which tends to 0.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `ξ`: the rate (implicit)
* `h1`: (C1a) for `C` on the Round domain
* `i1`: (I1a) for `C`, `I` on the Round domain
* `hξ`: `0 < ξ`
* `H₀`: the outer function, the same for every number of counted humans (implicit)
* `hHc`: `H₀` is continuous on `(0, ∞)`

The result is `AxiomP4a I (outerSumPP I (fun x => 2^(−ξ x)) fun _ => H₀) (roundDomain ℝ)`. -/
theorem outerSumPP_axiomP4a (h1 : AxiomC1a C (roundDomain ℝ))
    (i1 : AxiomI1a C I (roundDomain ℝ)) (hξ : 0 < ξ) {H₀ : ℝ → ℝ}
    (hHc : ContinuousOn H₀ (Ioi 0)) :
    AxiomP4a I (outerSumPP I (fun x => (2 : ℝ) ^ (-(ξ * x))) fun _ => H₀) (roundDomain ℝ) := by
  intro n St Ar Ah Γ M πr who s hM _ hne ε hε
  have hS := firstP_exp_sum_pos ξ (fun h => I.val M πr h s) hne
  obtain ⟨δ, hδ, hδH⟩ := Metric.continuousOn_iff.1 hHc _ (mem_Ioi.2 hS) ε hε
  refine ⟨-Real.logb 2 δ / ξ, fun {Γ'} menu goals' target' cond' joint' hnew hK hB => ?_⟩
  show |H₀ _ - H₀ _| < ε
  rw [List.map_append, List.sum_append, List.map_map]
  have hold : (who.map ((fun h => (2 : ℝ) ^ (-(ξ * I.val (M.addHuman menu goals' target' cond'
      joint') πr h s))) ∘ Fin.castSucc)).sum
      = (who.map fun h => (2 : ℝ) ^ (-(ξ * I.val M πr h s))).sum := by
    congr 1
    refine List.map_congr_left fun h _ => ?_
    simp only [Function.comp_apply]
    rw [firstP_addHuman_ip h1 i1 hM hnew hK h s]
  rw [hold]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hy : (2 : ℝ) ^ (-(ξ * I.val (M.addHuman menu goals' target' cond' joint') πr
      (Fin.last n) s)) < δ := by
    rw [← Real.lt_logb_iff_rpow_lt one_lt_two hδ]
    rw [div_lt_iff₀ hξ] at hB
    linarith
  set y := I.val (M.addHuman menu goals' target' cond' joint') πr (Fin.last n) s
  set S := (who.map fun h => (2 : ℝ) ^ (-(ξ * I.val M πr h s))).sum
  have hpos := Real.rpow_pos_of_pos (two_pos (α := ℝ)) (-(ξ * y))
  have := hδH (S + (2 : ℝ) ^ (-(ξ * y))) (mem_Ioi.2 (by linarith))
    (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]; exact hy)
  rwa [Real.dist_eq] at this

end Exp


/-! ### Necessity -/

section Forms

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {κ ξ : ℝ}

/-- `S ↦ −κ ld S` is continuous on `(0, ∞)`.

* `κ`: the factor

The result is that continuity. -/
theorem firstP_negLogb_continuousOn (κ : ℝ) :
    ContinuousOn (fun S : ℝ => -κ * Real.logb 2 S) (Ioi 0) :=
  continuousOn_const.mul (Real.continuousOn_logb.mono fun _ hx => ne_of_gt hx)

/-- `S ↦ −κ ld S` is strictly decreasing on `(0, ∞)` for `κ > 0`.

* `κ`: the factor (implicit)
* `hκ`: `0 < κ`

The result is that monotonicity. -/
theorem firstP_negLogb_strictAntiOn (hκ : 0 < κ) :
    StrictAntiOn (fun S : ℝ => -κ * Real.logb 2 S) (Ioi 0) := fun a ha b hb hab => by
  have := Real.strictMonoOn_logb one_lt_two ha hb hab
  simp only
  nlinarith

/-- `−κ ld 2^(−ξ x) = κ ξ x`.

* `κ`: the factor
* `ξ`: the rate
* `x`: the power

The result is that equation. -/
theorem firstP_negLogb_exp (κ ξ x : ℝ) :
    -κ * Real.logb 2 ((2 : ℝ) ^ (-(ξ * x))) = κ * ξ * x := by
  rw [Real.logb_rpow two_pos (by norm_num)]
  ring

/-- the change of `−κ ld` under a factor `a` does not depend on the point.

* `κ`: the factor
* `a`: the multiplier (implicit)
* `S`, `S'`: the two points (implicit)
* `ha`: `0 < a`
* `hS`: `0 < S`
* `hS'`: `0 < S'`

The result is `−κ ld (a S) + κ ld S = −κ ld (a S') + κ ld S'`. -/
theorem firstP_negLogb_mul (κ : ℝ) {a S S' : ℝ} (ha : 0 < a) (hS : 0 < S) (hS' : 0 < S') :
    -κ * Real.logb 2 (a * S) - -κ * Real.logb 2 S
      = -κ * Real.logb 2 (a * S') - -κ * Real.logb 2 S' := by
  rw [Real.logb_mul ha.ne' hS.ne', Real.logb_mul ha.ne' hS'.ne']
  ring

/-- `x ↦ 2^(−ξ x)` is continuous.

* `ξ`: the rate

The result is that continuity. -/
theorem firstP_exp_continuous (ξ : ℝ) : Continuous fun x : ℝ => (2 : ℝ) ^ (-(ξ * x)) :=
  (Real.continuous_const_rpow two_ne_zero).comp (continuous_const.mul continuous_id).neg

/-- `x ↦ 2^(−ξ x)` is strictly decreasing for `ξ > 0`.

* `ξ`: the rate (implicit)
* `hξ`: `0 < ξ`

The result is that monotonicity. -/
theorem firstP_exp_strictAnti (hξ : 0 < ξ) : StrictAnti fun x : ℝ => (2 : ℝ) ^ (-(ξ * x)) :=
  fun _ _ hxy => Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)

/-- the aggregate of a realised profile under `logSumPP`.

* `I`: the individual power object (level I) (implicit)
* `κ`: the factor `κ` (implicit)
* `ξ`: the rate `ξ` (implicit)
* `𝒟`: the domain (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `PPAt I (logSumPP I κ ξ) 𝒟 m v`

The result is `v = −κ ld ∑_{x ∈ m} 2^(−ξ x)`. -/
theorem logSumPP_ppAt {𝒟 : RoundDomain ℝ} {m : Multiset ℝ} {v : ℝ}
    (h : PPAt I (logSumPP I κ ξ) 𝒟 m v) :
    v = -κ * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum :=
  (outerSumPP_ppAt h).1

/-- the aggregate of a realised profile under `logMeanPP`.

* `I`: the individual power object (level I) (implicit)
* `κ`: the factor `κ` (implicit)
* `ξ`: the rate `ξ` (implicit)
* `𝒟`: the domain (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `PPAt I (logMeanPP I κ ξ) 𝒟 m v`

The result is `v = −κ ld ((1 / card m) ∑_{x ∈ m} 2^(−ξ x))`. -/
theorem logMeanPP_ppAt {𝒟 : RoundDomain ℝ} {m : Multiset ℝ} {v : ℝ}
    (h : PPAt I (logMeanPP I κ ξ) 𝒟 m v) :
    v = -κ * Real.logb 2 ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m) :=
  (outerSumPP_ppAt h).1

/-- **Necessity in `FirstTheoremPRoundSum`** (`notes/phase-a-ptl-findings.md`, Section 6.2,
necessity): under `IPLogForm`, (C1a), (C2a), (C3), (I1a) and (I7-S), the aggregate of the log-sum
form, `logSumPP I κ ξ`, satisfies the axioms of `FirstTheoremPRoundSum` on the level P and has
`PPLogSumForm`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`: the factor `κ` (implicit)
* `ξ`: the rate `ξ` (implicit)
* `h1`: (C1a) for `C` on the Round domain
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `i1`: (I1a) for `C`, `I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`

The result is that `logSumPP I κ ξ` satisfies (P1a), (P2a), (P8-S), (P3a), (P4a) and (P5-SC)
and has `PPLogSumForm`. -/
theorem firstPRoundSum_necessity (h1 : AxiomC1a C (roundDomain ℝ))
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) (i1 : AxiomI1a C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hκ : 0 < κ) (hξ : 0 < ξ) :
    AxiomP1a I (logSumPP I κ ξ) (roundDomain ℝ) ∧ AxiomP2a I (logSumPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP8S (logSumPP I κ ξ) (roundDomain ℝ) ∧ AxiomP3a I (logSumPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP4a I (logSumPP I κ ξ) (roundDomain ℝ) ∧ AxiomP5SC (logSumPP I κ ξ) (roundDomain ℝ) ∧
      PPLogSumForm I (logSumPP I κ ξ) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, -, -, hφ0, hφ1, hsum⟩ := hlog
  have hA : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm (roundDomain ℝ) M πr →
      I.val M πr h s ∈ (univ : Set ℝ) := fun _ _ _ _ _ => mem_univ _
  refine ⟨outerSumPP_axiomP1a,
    outerSumPP_axiomP2a hA (firstP_exp_continuous ξ).continuousOn
      ((firstP_exp_strictAnti hξ).strictAntiOn _) (fun _ _ => Real.rpow_pos_of_pos two_pos _)
      (fun _ _ => firstP_negLogb_continuousOn κ) (fun _ _ => firstP_negLogb_strictAntiOn hκ),
    outerSumPP_axiomP8S hA h7 fun x _ y _ => ?_,
    outerSumPP_axiomP3a hA (fun _ _ => Real.rpow_pos_of_pos two_pos _)
      (fun _ _ => firstP_negLogb_strictAntiOn hκ),
    outerSumPP_axiomP4a h1 i1 hξ (firstP_negLogb_continuousOn κ),
    outerSumPP_axiomP5SC h2 h3 hφ0 hφ1 hsum h7 fun _ a S S' _ ha hS hS' =>
      firstP_negLogb_mul κ ha hS hS',
    ⟨κ, ξ, hκ, hξ, fun m v h => logSumPP_ppAt h⟩⟩
  simp only [firstP_negLogb_exp]
  ring

/-- `S ↦ −κ ld (S / n)` is continuous on `(0, ∞)` for `n > 0`.

* `κ`: the factor
* `n`: the number of counted humans (implicit)
* `hn`: `0 < n`

The result is that continuity. -/
theorem firstP_negLogb_div_continuousOn (κ : ℝ) {n : ℕ} (hn : 0 < n) :
    ContinuousOn (fun S : ℝ => -κ * Real.logb 2 (S / n)) (Ioi 0) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact continuousOn_const.mul ((Real.continuousOn_logb.comp (continuousOn_id.div_const _))
    fun x hx => by simp only [mem_compl_iff, mem_singleton_iff]; exact (div_pos hx hn').ne')

/-- `S ↦ −κ ld (S / n)` is strictly decreasing on `(0, ∞)` for `κ > 0`, `n > 0`.

* `κ`: the factor (implicit)
* `hκ`: `0 < κ`
* `n`: the number of counted humans (implicit)
* `hn`: `0 < n`

The result is that monotonicity. -/
theorem firstP_negLogb_div_strictAntiOn (hκ : 0 < κ) {n : ℕ} (hn : 0 < n) :
    StrictAntiOn (fun S : ℝ => -κ * Real.logb 2 (S / n)) (Ioi 0) := fun a ha b hb hab => by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have := Real.strictMonoOn_logb one_lt_two (mem_Ioi.2 (div_pos ha hn'))
    (mem_Ioi.2 (div_pos hb hn')) (div_lt_div_of_pos_right hab hn')
  simp only
  nlinarith

/-- the change of `S ↦ −κ ld (S / n)` under a factor `a` does not depend on the point.

* `κ`: the factor
* `n`: the number of counted humans (implicit)
* `hn`: `0 < n`
* `a`: the multiplier (implicit)
* `S`, `S'`: the two points (implicit)
* `ha`: `0 < a`
* `hS`: `0 < S`
* `hS'`: `0 < S'`

The result is the equation of the two changes. -/
theorem firstP_negLogb_div_mul (κ : ℝ) {n : ℕ} (hn : 0 < n) {a S S' : ℝ} (ha : 0 < a)
    (hS : 0 < S) (hS' : 0 < S') :
    -κ * Real.logb 2 (a * S / n) - -κ * Real.logb 2 (S / n)
      = -κ * Real.logb 2 (a * S' / n) - -κ * Real.logb 2 (S' / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_div_assoc, mul_div_assoc, Real.logb_mul ha.ne' (div_pos hS hn').ne',
    Real.logb_mul ha.ne' (div_pos hS' hn').ne']
  ring

/-- **`logMeanPP` satisfies (P1b)**: the mean of `2^(−ξ x)` over a profile depends on the
relative frequencies of its values only.

* `I`: the individual power object (level I) (implicit)
* `κ`: the factor (implicit)
* `ξ`: the rate (implicit)
* `𝒟`: the domain (implicit)

The result is `AxiomP1b I (logMeanPP I κ ξ) 𝒟`. -/
theorem logMeanPP_axiomP1b {𝒟 : RoundDomain ℝ} : AxiomP1b I (logMeanPP I κ ξ) 𝒟 := by
  intro m m' v v' hm hm' hc hv hv'
  rw [logMeanPP_ppAt hv, logMeanPP_ppAt hv']
  have h := congrArg (fun t => (t.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum) hc
  simp only [Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul] at h
  have h0 : (0 : ℝ) < Multiset.card m := by exact_mod_cast Multiset.card_pos.2 hm
  have h0' : (0 : ℝ) < Multiset.card m' := by exact_mod_cast Multiset.card_pos.2 hm'
  congr 2
  rw [div_eq_div_iff h0.ne' h0'.ne']
  linarith

/-- **Necessity in `FirstTheoremPRoundMean`** (`notes/phase-a-ptl-findings.md`, Section 6.2,
necessity): under `IPLogForm`, (C2a), (C3) and (I7-S), the aggregate of the log-mean form,
`logMeanPP I κ ξ`, satisfies the axioms of `FirstTheoremPRoundMean` on the level P, with (P7a)
for the disjunction, and (P5-SC), and has `PPLogMeanForm`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`: the factor `κ` (implicit)
* `ξ`: the rate `ξ` (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`

The result is that `logMeanPP I κ ξ` satisfies (P1a), (P2a), (P8-S), (P1b), (P3a), (P5-S),
(P5-SC) and (P7a) and has `PPLogMeanForm`. -/
theorem firstPRoundMean_necessity (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (hlog : IPLogForm C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hκ : 0 < κ) (hξ : 0 < ξ) :
    AxiomP1a I (logMeanPP I κ ξ) (roundDomain ℝ) ∧ AxiomP2a I (logMeanPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP8S (logMeanPP I κ ξ) (roundDomain ℝ) ∧ AxiomP1b I (logMeanPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP3a I (logMeanPP I κ ξ) (roundDomain ℝ) ∧ AxiomP5S (logMeanPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP5SC (logMeanPP I κ ξ) (roundDomain ℝ) ∧ AxiomP7a I (logMeanPP I κ ξ) (roundDomain ℝ) ∧
      PPLogMeanForm I (logMeanPP I κ ξ) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, -, -, hφ0, hφ1, hsum⟩ := hlog
  have hA : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm (roundDomain ℝ) M πr →
      I.val M πr h s ∈ (univ : Set ℝ) := fun _ _ _ _ _ => mem_univ _
  have hHm : ∀ n : ℕ, 0 < n → StrictAntiOn (fun S : ℝ => -κ * Real.logb 2 (S / n)) (Ioi 0) :=
    fun _ hn => firstP_negLogb_div_strictAntiOn hκ hn
  refine ⟨outerSumPP_axiomP1a,
    outerSumPP_axiomP2a hA (firstP_exp_continuous ξ).continuousOn
      ((firstP_exp_strictAnti hξ).strictAntiOn _) (fun _ _ => Real.rpow_pos_of_pos two_pos _)
      (fun _ hn => firstP_negLogb_div_continuousOn κ hn) hHm,
    outerSumPP_axiomP8S hA h7 fun x _ y _ => ?_,
    logMeanPP_axiomP1b,
    outerSumPP_axiomP3a hA (fun _ _ => Real.rpow_pos_of_pos two_pos _) hHm,
    outerSumPP_axiomP5S h2 h3 hφ0 hφ1 hsum h7 hHm,
    outerSumPP_axiomP5SC h2 h3 hφ0 hφ1 hsum h7 fun _ a S S' hn ha hS hS' =>
      firstP_negLogb_div_mul κ hn ha hS hS',
    outerSumPP_axiomP7a hξ hHm,
    ⟨κ, ξ, hκ, hξ, fun m v h => logMeanPP_ppAt h⟩⟩
  simp only [Nat.cast_one, div_one, firstP_negLogb_exp]
  ring

end Forms


/-! ### Independence for the sum form -/

section Indep

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {κ ξ : ℝ}

/-- **the log-sum form plus a constant** (the note's Section 6.2, independence of (P8-S)):
`outerSumPP` with `e x = 2^(−ξ x)` and `H n S = −κ ld S + β`.

* `I`: the individual power object (level I) on the Round domain over ℝ
* `κ`: the factor
* `ξ`: the rate
* `β`: the constant

The result is a present aggregate power object on the Round domain over ℝ. -/
noncomputable def logSumShiftPP (I : RoundIPObject ℝ) (κ ξ β : ℝ) : RoundPPObject ℝ :=
  outerSumPP I (fun x => (2 : ℝ) ^ (-(ξ * x))) fun _ S => -κ * Real.logb 2 S + β

/-- the kink `Ψ` of the note's Section 6.2 (independence of (P5-SC)): `Ψ t = t` for `t ≥ 0`
and `2 t` below.

* `t`: the argument

The result is `t + min t 0`. -/
noncomputable def firstPKink (t : ℝ) : ℝ := t + min t 0

/-- **`Ψ ∘` the log-sum form** (the note's Section 6.2, independence of (P5-SC)): `outerSumPP`
with `e x = 2^(−ξ x)` and `H n S = Ψ (−κ ld S)`, `Ψ = firstPKink`.

* `I`: the individual power object (level I) on the Round domain over ℝ
* `κ`: the factor
* `ξ`: the rate

The result is a present aggregate power object on the Round domain over ℝ. -/
noncomputable def logSumKinkPP (I : RoundIPObject ℝ) (κ ξ : ℝ) : RoundPPObject ℝ :=
  outerSumPP I (fun x => (2 : ℝ) ^ (-(ξ * x))) fun _ S => firstPKink (-κ * Real.logb 2 S)

/-- `Ψ` is strictly increasing.

The result is `StrictMono firstPKink`. -/
theorem firstPKink_strictMono : StrictMono firstPKink := fun a b hab => by
  unfold firstPKink
  have := min_le_min_right 0 hab.le
  linarith

/-- `Ψ` is continuous.

The result is `Continuous firstPKink`. -/
theorem firstPKink_continuous : Continuous firstPKink :=
  continuous_id.add (continuous_id.min continuous_const)

/-- `Ψ t = t` for `t ≥ 0`.

* `t`: the argument (implicit)
* `ht`: `0 ≤ t`

The result is `firstPKink t = t`. -/
theorem firstPKink_of_nonneg {t : ℝ} (ht : 0 ≤ t) : firstPKink t = t := by
  simp [firstPKink, min_eq_right ht]

/-- `Ψ t = 2 t` for `t < 0`.

* `t`: the argument (implicit)
* `ht`: `t < 0`

The result is `firstPKink t = 2 * t`. -/
theorem firstPKink_of_neg {t : ℝ} (ht : t < 0) : firstPKink t = 2 * t := by
  simp [firstPKink, min_eq_left ht.le]; ring

/-- **the individual power at the state of R4 with `n` humans is `λ ld k`** (the note's
Section 6.1), under `IPSumForm` with `λ ld`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `n`: the number of humans
* `k`: the number of goals (implicit)
* `hk`: `0 < k`
* `h`: the human

The result is `I.val (staticModel ℝ n k) unitPolicy h () = λ ld k`. -/
theorem firstP_static_ip_n (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y) (n : ℕ) {k : ℕ}
    (hk : 0 < k) (h : Fin n) :
    I.val (staticModel ℝ n k) unitPolicy h () = lam * Real.logb 2 k := by
  have hA : Adm (roundDomain ℝ) (staticModel ℝ n k) unitPolicy :=
    ⟨staticModel_wf n hk, unitPolicy_isPolicy _ fun _ => rfl⟩
  rw [hsum _ _ _ _ hA, firstP_static_sum h2 h3 hφ0 hA (staticModel_isStatic ℝ n k) h (),
    staticModel_goalCount, hφ1, mul_one]

/-- **Independence of (P8-S) in `FirstTheoremPRoundSum`** (`notes/phase-a-ptl-findings.md`,
Section 6.2, independence): the log-sum form plus a constant `β ≠ 0` (`logSumShiftPP`)
satisfies the other axioms of `FirstTheoremPRoundSum` on the level P and fails (P8-S).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`: the factor `κ` (implicit)
* `ξ`: the rate `ξ` (implicit)
* `h1`: (C1a) for `C` on the Round domain
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `i1`: (I1a) for `C`, `I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`
* `β`: the constant (implicit)
* `hβ`: `β ≠ 0`

The result is that `logSumShiftPP I κ ξ β` satisfies (P1a), (P2a), (P3a), (P4a) and (P5-SC)
and fails (P8-S). -/
theorem firstPRoundSum_indep_shift (h1 : AxiomC1a C (roundDomain ℝ))
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) (i1 : AxiomI1a C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hκ : 0 < κ) (hξ : 0 < ξ) {β : ℝ} (hβ : β ≠ 0) :
    AxiomP1a I (logSumShiftPP I κ ξ β) (roundDomain ℝ) ∧
      AxiomP2a I (logSumShiftPP I κ ξ β) (roundDomain ℝ) ∧
      AxiomP3a I (logSumShiftPP I κ ξ β) (roundDomain ℝ) ∧
      AxiomP4a I (logSumShiftPP I κ ξ β) (roundDomain ℝ) ∧
      AxiomP5SC (logSumShiftPP I κ ξ β) (roundDomain ℝ) ∧
      ¬ AxiomP8S (logSumShiftPP I κ ξ β) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, -, -, hφ0, hφ1, hsum⟩ := hlog
  have hA : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm (roundDomain ℝ) M πr →
      I.val M πr h s ∈ (univ : Set ℝ) := fun _ _ _ _ _ => mem_univ _
  have hc : ContinuousOn (fun S : ℝ => -κ * Real.logb 2 S + β) (Ioi 0) :=
    (firstP_negLogb_continuousOn κ).add continuousOn_const
  have hm : StrictAntiOn (fun S : ℝ => -κ * Real.logb 2 S + β) (Ioi 0) :=
    fun a ha b hb hab => by
      have := firstP_negLogb_strictAntiOn hκ ha hb hab
      simp only at this ⊢
      linarith
  refine ⟨outerSumPP_axiomP1a,
    outerSumPP_axiomP2a hA (firstP_exp_continuous ξ).continuousOn
      ((firstP_exp_strictAnti hξ).strictAntiOn _) (fun _ _ => Real.rpow_pos_of_pos two_pos _)
      (fun _ _ => hc) (fun _ _ => hm),
    outerSumPP_axiomP3a hA (fun _ _ => Real.rpow_pos_of_pos two_pos _) (fun _ _ => hm),
    outerSumPP_axiomP4a h1 i1 hξ hc,
    outerSumPP_axiomP5SC h2 h3 hφ0 hφ1 hsum h7 fun _ a S S' _ ha hS hS' => by
      have := firstP_negLogb_mul κ ha hS hS'
      linarith,
    outerSumPP_not_axiomP8S h7 one_pos one_pos ?_⟩
  simp only [firstP_negLogb_exp]
  intro h
  exact hβ (by linarith)

/-- `−κ ld (2^(−ξ x) + 2^(−ξ x)) = κ ξ x − κ`.

* `κ`: the factor
* `ξ`: the rate
* `x`: the power

The result is that equation. -/
theorem firstP_negLogb_two_exp (κ ξ x : ℝ) :
    -κ * Real.logb 2 ((2 : ℝ) ^ (-(ξ * x)) + (2 : ℝ) ^ (-(ξ * x))) = κ * ξ * x - κ := by
  rw [← two_mul, Real.logb_mul two_ne_zero (Real.rpow_pos_of_pos two_pos _).ne',
    Real.logb_self_eq_one one_lt_two, Real.logb_rpow two_pos (by norm_num)]
  ring

/-- `ld 2^N = N`.

* `N`: the exponent

The result is `Real.logb 2 ((2 ^ N : ℕ) : ℝ) = N`. -/
theorem firstP_logb_two_pow (N : ℕ) : Real.logb 2 ((2 ^ N : ℕ) : ℝ) = N := by
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- **the log-mean form fails (P4a)** (`notes/phase-a-ptl-findings.md`, Section 6.2,
necessity): at R4 with one human in one goal (power 0, aggregate 0), a bystander with `2^N`
goals (`addBystander`, X4) and power `λ N > 1 / ξ` gives the aggregate
`−κ ld ((1 + 2^(−ξ λ N)) / 2) > −κ ld (3/4)`, however large `N`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`: the factor `κ` (implicit)
* `ξ`: the rate `ξ` (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`

The result is `¬ AxiomP4a I (logMeanPP I κ ξ) (roundDomain ℝ)`. -/
theorem logMeanPP_not_axiomP4a (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) (hκ : 0 < κ) (hξ : 0 < ξ) :
    ¬ AxiomP4a I (logMeanPP I κ ξ) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, -, -, hφ0, hφ1, hsum⟩ := hlog
  intro hP4
  have hA : Adm (roundDomain ℝ) (staticModel ℝ 1 1) unitPolicy :=
    ⟨staticModel_wf 1 one_pos, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hI0 : I.val (staticModel ℝ 1 1) unitPolicy 0 () = 0 := by
    rw [firstP_static_ip h3 hφ1 hsum one_pos]
    simp
  have hl34 : Real.logb 2 (3 / 4 : ℝ) < 0 := Real.logb_neg one_lt_two (by norm_num) (by norm_num)
  obtain ⟨B, hB⟩ := hP4 (staticModel ℝ 1 1) unitPolicy [0] () hA (List.nodup_singleton _)
    (List.cons_ne_nil _ _) (-κ * Real.logb 2 (3 / 4)) (by nlinarith)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, max B (1 / ξ) < lam * N := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max B (1 / ξ) / lam)
    exact ⟨N, by rwa [div_lt_iff₀ hlam, mul_comm] at hN⟩
  have hk : 0 < 2 ^ N := pow_pos (by norm_num : (0 : ℕ) < 2) N
  have hM' := RoundModel.addBystander_wf hA.1 () hk
  have hlast := addBystander_ip_last h3 hφ1 hsum hA () hk ()
  have hold := addBystander_ip (f := φ) (F := fun y => lam * Real.logb 2 y) h2 h3 h4 hsum hA
    () hk 0 ()
  rw [firstP_logb_two_pow] at hlast
  have hBl : B < I.val ((staticModel ℝ 1 1).addBystander () (2 ^ N)) unitPolicy (Fin.last 1)
      () := by
    rw [hlast]
    exact (le_max_left _ _).trans_lt hN
  have e := hB (fun _ => [()]) (List.range (2 ^ N)) (fun _ _ => true) _ _ hM'
    (RoundModel.addBystander_keepsOld _ () _ fun _ => ⟨fun as has => by
      obtain rfl := FinDist.Charges.of_pure has
      simp, fun _ _ _ as has => by
      obtain rfl := FinDist.Charges.of_pure has
      simp⟩) hBl
  have e₁ : (logMeanPP I κ ξ).val ((staticModel ℝ 1 1).addBystander () (2 ^ N)) unitPolicy
      ([0].map Fin.castSucc ++ [Fin.last 1]) () =
      -κ * Real.logb 2 (((2 : ℝ) ^ (-(ξ * 0)) + (2 : ℝ) ^ (-(ξ * (lam * N)))) / 2) := by
    show -κ * Real.logb 2 ((([0].map Fin.castSucc ++ [Fin.last 1]).map fun h =>
      (2 : ℝ) ^ (-(ξ * I.val ((staticModel ℝ 1 1).addBystander () (2 ^ N)) unitPolicy h ()))).sum
      / ([0].map Fin.castSucc ++ [Fin.last 1]).length) = _
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.sum_cons,
      List.sum_nil, add_zero, List.length_cons, List.length_nil]
    rw [hold, hI0, hlast]
    norm_num
  have e₀ : (logMeanPP I κ ξ).val (staticModel ℝ 1 1) unitPolicy [0] () = 0 := by
    show -κ * Real.logb 2 (([0].map fun h =>
      (2 : ℝ) ^ (-(ξ * I.val (staticModel ℝ 1 1) unitPolicy h ()))).sum / [0].length) = 0
    simp [hI0]
  change |(logMeanPP I κ ξ).val ((staticModel ℝ 1 1).addBystander () (2 ^ N)) unitPolicy
      ([0].map Fin.castSucc ++ [Fin.last 1]) () - (logMeanPP I κ ξ).val (staticModel ℝ 1 1)
      unitPolicy [0] ()| < -κ * Real.logb 2 (3 / 4) at e
  rw [e₁, e₀, sub_zero] at e
  have ht : (2 : ℝ) ^ (-(ξ * (lam * N))) < 1 / 2 := by
    have h1 : 1 < ξ * (lam * N) := by
      have := (le_max_right B (1 / ξ)).trans_lt hN
      rw [div_lt_iff₀ hξ] at this
      linarith
    calc (2 : ℝ) ^ (-(ξ * (lam * N))) < (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hpos : 0 < ((2 : ℝ) ^ (-(ξ * 0)) + (2 : ℝ) ^ (-(ξ * (lam * N)))) / 2 :=
    div_pos (add_pos (Real.rpow_pos_of_pos two_pos _) (Real.rpow_pos_of_pos two_pos _)) two_pos
  have hlt : Real.logb 2 (((2 : ℝ) ^ (-(ξ * 0)) + (2 : ℝ) ^ (-(ξ * (lam * N)))) / 2)
      < Real.logb 2 (3 / 4) := by
    refine Real.logb_lt_logb one_lt_two hpos ?_
    simp only [mul_zero, neg_zero, Real.rpow_zero]
    linarith
  have := (le_abs_self _).trans_lt e
  nlinarith

/-- **`Ψ ∘` the log-sum form fails (P5-SC)**: with two humans, the static component R4 in
`K = 2^N` goals (`ξ λ N ≥ 1`) changes the aggregate by `κ + c` at R4 in one goal (where the
argument of `Ψ` is `−κ < 0`) and by `c` at R4 in `K` goals, `c = κ ξ λ N`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`: the factor `κ` (implicit)
* `ξ`: the rate `ξ` (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`

The result is `¬ AxiomP5SC (logSumKinkPP I κ ξ) (roundDomain ℝ)`. -/
theorem logSumKinkPP_not_axiomP5SC (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (hlog : IPLogForm C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hκ : 0 < κ) (hξ : 0 < ξ) :
    ¬ AxiomP5SC (logSumKinkPP I κ ξ) (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, -, -, hφ0, hφ1, hsum⟩ := hlog
  intro hP5
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / (ξ * lam))
  have hc : κ ≤ κ * ξ * (lam * N) := by
    rw [div_le_iff₀ (mul_pos hξ hlam)] at hN
    nlinarith
  have hk : 0 < 2 ^ N := pow_pos (by norm_num : (0 : ℕ) < 2) N
  have hA₁ : Adm (roundDomain ℝ) (staticModel ℝ 2 1) unitPolicy :=
    ⟨staticModel_wf 2 one_pos, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hA₁' : Adm (roundDomain ℝ) (staticModel ℝ 2 (2 ^ N)) unitPolicy :=
    ⟨staticModel_wf 2 hk, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hP := RoundModel.prodStatic_wf _ _ hA₁.1 hA₁'.1
  have hP' := RoundModel.prodStatic_wf _ _ hA₁'.1 hA₁'.1
  have hgc : (staticModel ℝ 2 (2 ^ N)).GoalCountIs [0, 1] () (2 ^ N) :=
    fun h _ => staticModel_goalCount ℝ 2 _ h
  have e := hP5 (staticModel ℝ 2 1) unitPolicy (staticModel ℝ 2 (2 ^ N)) [0, 1] () ()
    (staticModel ℝ 2 (2 ^ N)) unitPolicy (staticModel ℝ 2 (2 ^ N)) [0, 1] () () (2 ^ N)
    hA₁ hA₁'.1 (staticModel_isStatic ℝ 2 _) hP (by decide) (List.cons_ne_nil _ _)
    hA₁' hA₁'.1 (staticModel_isStatic ℝ 2 _) hP' (by decide) (List.cons_ne_nil _ _) rfl hgc hgc
  have i₁ : ∀ h, I.val (staticModel ℝ 2 1) unitPolicy h () = 0 := fun h => by
    rw [firstP_static_ip_n h2 h3 hφ0 hφ1 hsum 2 one_pos h]
    simp
  have i₁' : ∀ h, I.val (staticModel ℝ 2 (2 ^ N)) unitPolicy h () = lam * N := fun h => by
    rw [firstP_static_ip_n h2 h3 hφ0 hφ1 hsum 2 hk h, firstP_logb_two_pow]
  have i₂ : ∀ h, I.val ((staticModel ℝ 2 1).prodStatic (staticModel ℝ 2 (2 ^ N)))
      (RoundModel.staticPolicy unitPolicy) h ((), ()) = lam * N := fun h => by
    rw [firstP_static_shift h2 h3 hφ0 hφ1 hsum h7 hA₁ hA₁'.1 (staticModel_isStatic ℝ 2 _) hP,
      i₁, staticModel_goalCount, firstP_logb_two_pow, zero_add]
  have i₂' : ∀ h, I.val ((staticModel ℝ 2 (2 ^ N)).prodStatic (staticModel ℝ 2 (2 ^ N)))
      (RoundModel.staticPolicy unitPolicy) h ((), ()) = 2 * (lam * N) := fun h => by
    rw [firstP_static_shift h2 h3 hφ0 hφ1 hsum h7 hA₁' hA₁'.1 (staticModel_isStatic ℝ 2 _) hP',
      i₁', staticModel_goalCount, firstP_logb_two_pow]
    ring
  simp only [logSumKinkPP, outerSumPP, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, i₁, i₁', i₂, i₂', firstP_negLogb_two_exp] at e
  rw [show κ * ξ * 0 - κ = -κ by ring, firstPKink_of_neg (t := -κ) (by linarith),
    firstPKink_of_nonneg (t := κ * ξ * (lam * N) - κ) (by linarith),
    firstPKink_of_nonneg (t := κ * ξ * (2 * (lam * N)) - κ) (by nlinarith)] at e
  nlinarith

/-- **Independence of (P4a) in `FirstTheoremPRoundSum`** (`notes/phase-a-ptl-findings.md`,
Section 6.2, independence): the log-mean form (`logMeanPP`) satisfies the other axioms of
`FirstTheoremPRoundSum` on the level P and fails (P4a).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`: the factor `κ` (implicit)
* `ξ`: the rate `ξ` (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`

The result is that `logMeanPP I κ ξ` satisfies (P1a), (P2a), (P8-S), (P3a) and (P5-SC) and fails
(P4a). -/
theorem firstPRoundSum_indep_mean (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ)) (hκ : 0 < κ)
    (hξ : 0 < ξ) :
    AxiomP1a I (logMeanPP I κ ξ) (roundDomain ℝ) ∧ AxiomP2a I (logMeanPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP8S (logMeanPP I κ ξ) (roundDomain ℝ) ∧ AxiomP3a I (logMeanPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP5SC (logMeanPP I κ ξ) (roundDomain ℝ) ∧
      ¬ AxiomP4a I (logMeanPP I κ ξ) (roundDomain ℝ) := by
  obtain ⟨p1, p2, p8, -, p3, -, p5, -, -⟩ := firstPRoundMean_necessity h2 h3 hlog h7 hκ hξ
  exact ⟨p1, p2, p8, p3, p5, logMeanPP_not_axiomP4a h2 h3 h4 hlog hκ hξ⟩

/-- **Independence of (P5-SC) in `FirstTheoremPRoundSum`** (`notes/phase-a-ptl-findings.md`,
Section 6.2, independence): `Ψ ∘` the log-sum form (`logSumKinkPP`, `Ψ = id` on `[0, ∞)` and
`2 id` below) satisfies the other axioms of `FirstTheoremPRoundSum` on the level P and fails
(P5-SC).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `κ`: the factor `κ` (implicit)
* `ξ`: the rate `ξ` (implicit)
* `h1`: (C1a) for `C` on the Round domain
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hlog`: `I` has the form `IPLogForm` on the Round domain
* `i1`: (I1a) for `C`, `I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`

The result is that `logSumKinkPP I κ ξ` satisfies (P1a), (P2a), (P8-S), (P3a) and (P4a) and
fails (P5-SC). -/
theorem firstPRoundSum_indep_kink (h1 : AxiomC1a C (roundDomain ℝ))
    (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) (i1 : AxiomI1a C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) (hκ : 0 < κ) (hξ : 0 < ξ) :
    AxiomP1a I (logSumKinkPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP2a I (logSumKinkPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP8S (logSumKinkPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP3a I (logSumKinkPP I κ ξ) (roundDomain ℝ) ∧
      AxiomP4a I (logSumKinkPP I κ ξ) (roundDomain ℝ) ∧
      ¬ AxiomP5SC (logSumKinkPP I κ ξ) (roundDomain ℝ) := by
  have hnot := logSumKinkPP_not_axiomP5SC h2 h3 hlog h7 hκ hξ
  obtain ⟨lam, φ, hlam, -, hφm, hφ0, hφ1, hsum⟩ := hlog
  have hA : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm (roundDomain ℝ) M πr →
      I.val M πr h s ∈ (univ : Set ℝ) := fun _ _ _ _ _ => mem_univ _
  have hA₀ : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm (roundDomain ℝ) M πr →
      I.val M πr h s ∈ Ici (0 : ℝ) := fun _ _ h s hM =>
    firstP_ip_nonneg h2 h3 h4 h5 hlam hφm hφ0 hφ1 hsum hM h s
  have hc : ContinuousOn (fun S : ℝ => firstPKink (-κ * Real.logb 2 S)) (Ioi 0) :=
    firstPKink_continuous.comp_continuousOn (firstP_negLogb_continuousOn κ)
  have hm : StrictAntiOn (fun S : ℝ => firstPKink (-κ * Real.logb 2 S)) (Ioi 0) :=
    fun _ ha _ hb hab => firstPKink_strictMono (firstP_negLogb_strictAntiOn hκ ha hb hab)
  refine ⟨outerSumPP_axiomP1a,
    outerSumPP_axiomP2a hA (firstP_exp_continuous ξ).continuousOn
      ((firstP_exp_strictAnti hξ).strictAntiOn _) (fun _ _ => Real.rpow_pos_of_pos two_pos _)
      (fun _ _ => hc) (fun _ _ => hm),
    outerSumPP_axiomP8S hA₀ h7 fun x hx y hy => ?_,
    outerSumPP_axiomP3a hA (fun _ _ => Real.rpow_pos_of_pos two_pos _) (fun _ _ => hm),
    outerSumPP_axiomP4a h1 i1 hξ hc, hnot⟩
  have hx' : (0 : ℝ) ≤ x := hx
  have hy' : (0 : ℝ) ≤ y := hy
  have hκξ : 0 ≤ κ * ξ := (mul_pos hκ hξ).le
  simp only [firstP_negLogb_exp]
  rw [firstPKink_of_nonneg (mul_nonneg hκξ (add_nonneg hx' hy')),
    firstPKink_of_nonneg (mul_nonneg hκξ hx'), firstPKink_of_nonneg (mul_nonneg hκξ hy')]
  ring

end Indep

end SafeAgents
