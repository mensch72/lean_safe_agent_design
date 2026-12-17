import SafeAgents.Power.Axioms.C
import SafeAgents.Power.Axioms.I
import SafeAgents.Power.Axioms.L
import SafeAgents.Power.Axioms.Realise
import SafeAgents.Power.Axioms.RestLaw
import SafeAgents.Power.Axioms.T

/-!
# Forms of the findings, and the proved implications between readings

The forms that the findings speak about (`PPExpForm`; `TPOfSeq` and the three forms of T; `LPOfLaw`
and the three forms of L), and the implications between readings that are proved
(`ReadingRelationsC`, `ReadingRelationsI`, `ReadingRelationsIFirst`, `ReadingRelationsP`,
`ReadingRelationsT`, `ReadingRelationsTFirst`, `ReadingRelationsL`; the claim `FindingC1aFromC4a`,
(C1a) from (C2a), (C3w) and (C4a), with its proof `findingC1aFromC4a`), and seven findings on the
Round domain proved in Phase A, `FindingProfileHasOne`, `FindingI6aEmpty`, `FindingI6eEmpty`,
`FindingDelayOpEmpty`, `FindingP5aEmpty`, `FindingT7cEmpty` and `FindingL4bEmpty`. The findings
not yet proved are trial statements.

Moved from `Trial/Power/Axioms/Findings.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with
names, statements, proofs and documentation comments unchanged. Specification: plan task 2.1 (e).
-/

namespace SafeAgents

/-! ### The forms of Propositions 4 to 6, on realised pairs -/

/-- **the aggregate has the exponential inner function of Proposition 4**: on realised pairs,
`P = F(∑_h 2^(−ξ I_h))` for some `ξ > 0` and some `F` strictly decreasing on the positive reals;
`F` is left free.  The EMPO paper's `P` has it with `F(y) = −ld y`.  "On realised pairs": for
every multiset `m` of individual powers and aggregate `v` that some admissible situation of `𝒟`
realises (`PPAt I P 𝒟 m v`), `v = F (∑_{x ∈ m} 2^(−ξ x))`.

* `I`: individual power (level I), whose values are aggregated
* `P`: present aggregate power (level P), whose form is claimed
* `𝒟`: the domain (a class of models of the Round domain) on which the form is claimed

The result is the proposition that `P` has this form on `𝒟` for some `ξ` and `F`. -/
def PPExpForm (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ (ξ : ℝ) (F : ℝ → ℝ), 0 < ξ ∧ StrictAntiOn F (Set.Ioi 0) ∧
    ∀ (m : Multiset ℝ) (v : ℝ), PPAt I P 𝒟 m v → v = F (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum

/-- on realised pairs, trajectory-specific power is the function `Φ` of the sequence of present
aggregate power: for every sequence `xs` of values of `P` along a possible trajectory and value
`v` of `T` that some admissible situation of `𝒟` realises (`TPAt P T 𝒟 xs v`), `v = Φ xs`.

* `P`: present aggregate power (level P), whose sequence is read
* `T`: trajectory-specific power (level T), whose form is claimed
* `𝒟`: the domain on which the form is claimed
* `Φ`: the function of sequences of reals that `T` is claimed to be

The result is the proposition that `T` is `Φ` of the sequence of `P` on `𝒟`. -/
def TPOfSeq (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (𝒟 : RoundDomain ℝ)
    (Φ : List ℝ → ℝ) : Prop :=
  ∀ (xs : List ℝ) (v : ℝ), TPAt P T 𝒟 xs v → v = Φ xs

/-- **the first form of Proposition 5**: `T = λ ∑_u γ_r^u P(s_u)`, `λ > 0`, `γ_r ∈ (0, 1)`, on
realised pairs (`TPOfSeq` with the discounted sum `discSum`).

* `P`: present aggregate power (level P)
* `T`: trajectory-specific power (level T), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `T` has this form on `𝒟` for some `λ` and `γ_r`. -/
def TPFirstForm (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam γ : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ TPOfSeq P T 𝒟 fun xs => lam * discSum γ xs

/-- **the second form of Proposition 5**: `T = λ ld ∑_u γ_r^u 2^(−η P(s_u))` with `η < 0`, and
`λ > 0`, `γ_r ∈ (0, 1)`, on realised pairs (`TPOfSeq`).

* `P`: present aggregate power (level P)
* `T`: trajectory-specific power (level T), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `T` has this form on `𝒟` for some `λ`, `γ_r` and `η`. -/
def TPSecondForm (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ η < 0 ∧
    TPOfSeq P T 𝒟 fun xs => lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))

/-- **the third form of Proposition 5**: `T = −λ ld ∑_u γ_r^u 2^(−η P(s_u))` with `η > 0`; the
EMPO paper's `T` (its equation (4)) is this form with `λ = 1`; also `λ > 0`, `γ_r ∈ (0, 1)`, on
realised pairs (`TPOfSeq`).

* `P`: present aggregate power (level P)
* `T`: trajectory-specific power (level T), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `T` has this form on `𝒟` for some `λ`, `γ_r` and `η`. -/
def TPThirdForm (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧
    TPOfSeq P T 𝒟 fun xs =>
      -(lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))))

/-- on realised pairs, long-term power is the function `Ψ` of the law of trajectory-specific
power: for every law `ℓ` of the value of `T` over the trajectories and value `v` of `L` that some
admissible situation of `𝒟` realises (`LPAt T L 𝒟 ℓ v`), `v = Ψ ℓ`.

* `T`: trajectory-specific power (level T), whose law is read
* `L`: long-term power (level L), whose form is claimed
* `𝒟`: the domain on which the form is claimed
* `Ψ`: the function of finite measures on ℝ (laws of values) that `L` is claimed to be

The result is the proposition that `L` is `Ψ` of the law of `T` on `𝒟`. -/
def LPOfLaw (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ)
    (Ψ : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ (ℓ : Meas ℝ ℝ) (v : ℝ), LPAt T L 𝒟 ℓ v → v = Ψ ℓ

/-- **the first form of Proposition 6**: `L = λ E T`.  The EMPO paper names no sign of `λ`;
`λ ≠ 0` is asked here, since `λ = 0` gives the constant `0`.  `E T` is the expectation
`∑_x ℓ(x) x` of the law `ℓ` of `T` (`LPOfLaw`).

* `T`: trajectory-specific power (level T)
* `L`: long-term power (level L), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `L` has this form on `𝒟` for some `λ`. -/
def LPFirstForm (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam : ℝ, lam ≠ 0 ∧ LPOfLaw T L 𝒟 fun ℓ => lam * ℓ.sum fun x w => w * x

/-- **the second form of Proposition 6**: `L = λ ld E 2^(−ρT)` with `ρ < 0`, `λ ≠ 0`, on
realised pairs (`LPOfLaw`).

* `T`: trajectory-specific power (level T)
* `L`: long-term power (level L), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `L` has this form on `𝒟` for some `λ` and `ρ`. -/
def LPSecondForm (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam ρ : ℝ, lam ≠ 0 ∧ ρ < 0 ∧
    LPOfLaw T L 𝒟 fun ℓ => lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))

/-- **the third form of Proposition 6**: `L = −λ ld E 2^(−ρT)` with `ρ > 0`, `λ ≠ 0`; the
EMPO paper's `L` is this form with `λ = 1`; on realised pairs (`LPOfLaw`).

* `T`: trajectory-specific power (level T)
* `L`: long-term power (level L), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `L` has this form on `𝒟` for some `λ` and `ρ`. -/
def LPThirdForm (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam ρ : ℝ, lam ≠ 0 ∧ 0 < ρ ∧
    LPOfLaw T L 𝒟 fun ℓ => -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-! ### Implications between readings

Proved by unfolding the definitions: the premises of the weaker statement give those of the
stronger, except where a hypothesis of the domain is named. The last, `FindingC1aFromC4a`
(moved from `Trial/Power/Axioms/Findings.lean`, 17 December 2026), is proved by induction on the
rank (`findingC1aFromC4a`). -/

section Relations

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level C, on every domain**: for every domain `𝒟`
and capability `C`, (C1c) and (C1d) each imply (C1a), (C1a) implies (C1b), (C3) implies (C3w),
(C4a) implies (C4c), (C4c) implies (C4b), (C6c) implies (C6a), and (C6a) implies (C6b).

* `K`: the scalars of the models and of the values
* `[Field K]`, `[LinearOrder K]`: the operations and the order of the scalars
* `𝒟`: the domain, a class of models of the Round domain
* `C`: the object of the goal-attainment capability on the Round domain

The result is the conjunction of the eight implications. -/
theorem ReadingRelationsC :
    ∀ (𝒟 : RoundDomain K) (C : RoundGACObject K),
      (AxiomC1c C 𝒟 → AxiomC1a C 𝒟) ∧ (AxiomC1d C 𝒟 → AxiomC1a C 𝒟) ∧
      (AxiomC1a C 𝒟 → AxiomC1b C 𝒟) ∧ (AxiomC3 C 𝒟 → AxiomC3w C 𝒟) ∧
      (AxiomC4a C 𝒟 → AxiomC4c C 𝒟) ∧ (AxiomC4c C 𝒟 → AxiomC4b C 𝒟) ∧
      (AxiomC6c C 𝒟 → AxiomC6a C 𝒟) ∧ (AxiomC6a C 𝒟 → AxiomC6b C 𝒟) := by
  intro 𝒟 C
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h n₁ n₂ St Ar₁ Ah₁ Γ₁ Ar₂ Ah₂ Γ₂ M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ ht hr
    apply h M₁ π₁ h₁ g₁ s M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂
    unfold RoundForm.hitLaw
    rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, hr, ht]
  · intro h n₁ n₂ St Ar₁ Ah₁ Γ₁ Ar₂ Ah₂ Γ₂ M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ ht hr
    exact h M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ hr fun _ _ x _ => congrFun ht x
  · intro h n St Ar Ah Γ₁ Γ₂ M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ _ hg₁ hg₂ ht hr
    exact h M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ ht hr
  · intro h n St Ar Ah Γ M πr hh g s hM hg
    obtain ⟨h1, h2⟩ := h M πr hh g s hM hg
    exact ⟨h1, fun hs => (h2 hs).le⟩
  · intro h n St Ar Ah Γ M πr h₁ h₂ g₁ g₂ s₁ s₂ hM hg₁ hg₂ ht₁ hT₁ ht₂ hT₂ hℓ
    exact h _ _ _ ⟨n, St, Ar, Ah, Γ, M, πr, h₁, g₁, s₁, hM, hg₁, ht₁, hT₁, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, πr, h₂, g₂, s₂, hM, hg₂, ht₂, hT₂, hℓ.symm, rfl⟩
  · intro h n St Ar Ah Γ M πr hh g s₁ s₂ hM hg ht₁ hT₁ ht₂ hT₂ hℓ
    exact h M πr hh hh g g s₁ s₂ hM hg hg ht₁ hT₁ ht₂ hT₂ hℓ
  · intro h μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' hp h1 h2 h3 h4
    have hnn : ∀ z : K, ∀ y, 0 ≤ (Finsupp.single z p : Meas K K) y := fun z y => by
      by_cases hzy : z = y <;> simp [hzy, hp.le]
    exact h μ₁ μ₂ (Finsupp.single x p) (Finsupp.single x' p) c₁ c₂ c₁' c₂' (hnn x) (hnn x')
      (by simp [Meas.mass, Finsupp.sum_single_index]) h1 h2 h3 h4
  · intro h μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' hp _ _ h1 h2 h3 h4
    exact h μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' hp h1 h2 h3 h4

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level I, on every domain**: for every domain `𝒟`,
capability `C` and individual power `I`, (I1a) implies (I1c), and (I7) implies (I7o).

* `K`: the scalars of the models and of the values
* `[Field K]`, `[LinearOrder K]`: the operations and the order of the scalars
* `𝒟`: the domain, a class of models of the Round domain
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain

The result is the conjunction of the two implications. -/
theorem ReadingRelationsI :
    ∀ (𝒟 : RoundDomain K) (C : RoundGACObject K) (I : RoundIPObject K),
      (AxiomI1a C I 𝒟 → AxiomI1c C I 𝒟) ∧ (AxiomI7 I 𝒟 → AxiomI7o I 𝒟) := by
  intro 𝒟 C I
  refine ⟨?_, ?_⟩
  · intro h n St Ar Ah Γ M π₁ π₂ hh s₁ s₂ hM₁ hM₂ he
    exact h _ _ _ ⟨n, St, Ar, Ah, Γ, M, π₁, hh, s₁, hM₁, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, π₂, hh, s₂, hM₂, he.symm, rfl⟩
  · intro h n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ hh s₁ s₂ hM₁ hM₂ hD hO₁ hO₂
    obtain ⟨T₁, hT₁, e₁⟩ := hO₁
    obtain ⟨T₂, hT₂, e₂⟩ := hO₂
    exact h M₁ π₁ M₂ π₂ hh s₁ s₂ hM₁ hM₂ hD ⟨T₁, T₂, hT₁, hT₂, e₁.trans e₂.symm⟩

omit [IsStrictOrderedRing K] in
/-- **(I1b) implies (I1a) on the Round domain.**  (I1b) says nothing about the empty profile,
so on a domain that realises it (a human without goals) the implication can fail; on the Round
domain coverage makes every realised profile non-empty.

* `K`: the scalars of the models and of the values
* `[Field K]`, `[LinearOrder K]`: the operations and the order of the scalars
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain

The result is, for every capability `C` and individual power `I`, that (I1b) for `C` and `I` on
the Round domain (`roundDomain K`) implies (I1a) there. -/
theorem ReadingRelationsIFirst :
    ∀ (C : RoundGACObject K) (I : RoundIPObject K),
      AxiomI1b C I (roundDomain K) → AxiomI1a C I (roundDomain K) := by
  intro C I h m v v' h1 h2
  have hm : m ≠ 0 := by
    obtain ⟨n, St, Ar, Ah, Γ, M, πr, hh, s, ⟨hWF, -⟩, hcap, -⟩ := h1
    have hW : M.WF := hWF
    obtain ⟨g, hg, -⟩ := hW.coverage hh s
    rw [← hcap, capProfile, Ne, Multiset.coe_eq_zero, List.map_eq_nil_iff]
    exact List.ne_nil_of_mem hg
  exact h m m v v' hm hm rfl h1 h2

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level P, on every domain**: for every domain `𝒟`,
individual power `I` and aggregate `P`, (P1b) implies (P1a), (P1a) implies (P1c) and (P0a), (P7a)
implies (P7b), (P8b) implies (P8a), and (P8a) implies (P8o).

* `K`: the scalars of the models and of the values
* `[Field K]`, `[LinearOrder K]`: the operations and the order of the scalars
* `𝒟`: the domain, a class of models of the Round domain
* `I`: the object of individual power on the Round domain
* `P`: the object of present aggregate power on the Round domain

The result is the conjunction of the six implications. -/
theorem ReadingRelationsP :
    ∀ (𝒟 : RoundDomain K) (I : RoundIPObject K) (P : RoundPPObject K),
      (AxiomP1b I P 𝒟 → AxiomP1a I P 𝒟) ∧ (AxiomP1a I P 𝒟 → AxiomP1c I P 𝒟) ∧
      (AxiomP1a I P 𝒟 → AxiomP0a I P 𝒟) ∧ (AxiomP7a I P 𝒟 → AxiomP7b I P 𝒟) ∧
      (AxiomP8b P 𝒟 → AxiomP8a P 𝒟) ∧ (AxiomP8a P 𝒟 → AxiomP8o P 𝒟) := by
  intro 𝒟 I P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h m v v' h1 h2
    have hm : m ≠ 0 := by
      obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, -, -, hne, hprof, -⟩ := h1
      rw [← hprof, ipProfile, Ne, Multiset.coe_eq_zero, List.map_eq_nil_iff]
      exact hne
    exact h m m v v' hm hm rfl h1 h2
  · intro h n St Ar Ah Γ M π₁ π₂ who₁ who₂ s₁ s₂ hM₁ hM₂ hn₁ he₁ hn₂ he₂ hp
    exact h _ _ _ ⟨n, St, Ar, Ah, Γ, M, π₁, who₁, s₁, hM₁, hn₁, he₁, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, π₂, who₂, s₂, hM₂, hn₂, he₂, hp.symm, rfl⟩
  · intro h n St Ar Ah Γ M πr s St' Ar' Ah' Γ' M' πr' s' who hM hM' hnd hne heq
    refine h (ipProfile I M πr who s) _ _ ⟨n, St, Ar, Ah, Γ, M, πr, who, s, hM, hnd, hne, rfl, rfl⟩
      ⟨n, St', Ar', Ah', Γ', M', πr', who, s', hM', hnd, hne, ?_, rfl⟩
    unfold ipProfile
    congr 1
    exact List.map_congr_left fun h' hh' => (heq h' hh').symm
  · intro h r
    obtain ⟨x₁, x₂, hlt, hall⟩ := h
    exact ⟨x₁, x₂, hlt, fun x₃ v v' h3 h1 h2 => hall x₃ r v v' h3 h1 h2⟩
  · intro h St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hM₁ hM₂ hD hS
    exact h M₁ π₁ M₂ π₂ 0 s₁ s₂ hM₁ hM₂ hD hS
  · intro h St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hM₁ hM₂ hD hO₁ hO₂
    obtain ⟨T₁, hT₁, e₁⟩ := hO₁
    obtain ⟨T₂, hT₂, e₂⟩ := hO₂
    exact h M₁ π₁ M₂ π₂ s₁ s₂ hM₁ hM₂ hD ⟨T₁, T₂, hT₁, hT₂, e₁.trans e₂.symm⟩

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level T, on every domain**: for every domain `𝒟`,
aggregate `P` and trajectory-specific power `T`, (T1c) implies (T1a), (T1a) implies (T1d), (T5b)
implies (T5a), (T7a) implies (T7d), and (T8a) implies (T8c).

* `K`: the scalars of the models and of the values
* `[Field K]`, `[LinearOrder K]`: the operations and the order of the scalars
* `𝒟`: the domain, a class of models of the Round domain
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain

The result is the conjunction of the five implications. -/
theorem ReadingRelationsT :
    ∀ (𝒟 : RoundDomain K) (P : RoundPPObject K) (T : RoundTPObject K),
      (AxiomT1c P T 𝒟 → AxiomT1a P T 𝒟) ∧ (AxiomT1a P T 𝒟 → AxiomT1d P T 𝒟) ∧
      (AxiomT5b P T 𝒟 → AxiomT5a P T 𝒟) ∧ (AxiomT7a P T 𝒟 → AxiomT7d P T 𝒟) ∧
      (AxiomT8a T 𝒟 → AxiomT8c T 𝒟) := by
  intro 𝒟 P T
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h xs v v' h1 h2
    obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, hM, hnd, hne, -, hseq, hval⟩ := h1
    obtain ⟨n', St', Ar', Ah', Γ', M', πr', who', s', rest', hM', hnd', hne', -, hseq', hval'⟩ :=
      h2
    exact h xs v v' ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, hM, hnd, hne, hseq, hval⟩
      ⟨n', St', Ar', Ah', Γ', M', πr', who', s', rest', hM', hnd', hne', hseq', hval'⟩
  · intro h n St Ar Ah Γ M π₁ π₂ who₁ who₂ s₁ s₂ rest₁ rest₂ hM₁ hM₂ hn₁ he₁ hn₂ he₂ hp₁ hp₂
      hseq
    exact h _ _ _ ⟨n, St, Ar, Ah, Γ, M, π₁, who₁, s₁, rest₁, hM₁, hn₁, he₁, hp₁, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, π₂, who₂, s₂, rest₂, hM₂, hn₂, he₂, hp₂, hseq.symm, rfl⟩
  · intro h xs ys z a b a' b' h1 h2 h3 h4 hab
    exact (h xs ys z a b a' b' h1 h2 h3 h4).1 hab
  · intro h xs ys δ a b a' b' hδ _ h1 h2 h3 h4 hab
    exact h xs ys δ a b a' b' hδ h1 h2 h3 h4 hab
  · intro h St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ rest₁ rest₂ hM₁ hM₂ hD _ _ hO₁ hO₂
      hp₁ hp₂
    exact h M₁ π₁ M₂ π₂ s₁ s₂ rest₁ rest₂ hM₁ hM₂ hD hO₁ hO₂ hp₁ hp₂

/-- **(T1a) implies (T1b) on the Round domain** [proved, by `RoundModel.isPlay_of_restLaw_pos`]: a
trajectory of positive probability under a policy of the robot and the believed behaviour without
a goal is a possible one.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `P`: the object of present aggregate power on the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain

The result: for every `P` and `T` on the Round domain over `K`, (T1a) gives (T1b). -/
theorem ReadingRelationsTFirst :
    ∀ (P : RoundPPObject K) (T : RoundTPObject K),
      AxiomT1a P T (roundDomain K) → AxiomT1b P T (roundDomain K) := by
  intro P T h xs v v' h1 h2
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, hM, hnd, hne, hpos, hseq, hval⟩ := h1
  obtain ⟨n', St', Ar', Ah', Γ', M', πr', who', s', rest', hM', hnd', hne', hpos', hseq', hval'⟩ :=
    h2
  exact h xs v v'
    ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, hM, hnd, hne,
      RoundModel.isPlay_of_restLaw_pos hM.1 hM.2 hM.1.joint_joint hpos, hseq, hval⟩
    ⟨n', St', Ar', Ah', Γ', M', πr', who', s', rest', hM', hnd', hne',
      RoundModel.isPlay_of_restLaw_pos hM'.1 hM'.2 hM'.1.joint_joint hpos', hseq', hval'⟩

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level L, on every domain**: for every domain `𝒟`,
trajectory-specific power `T` and long-term power `L`, (L1a) implies (L1b), and (L5a) implies
(L5c).

* `K`: the scalars of the models and of the values
* `[Field K]`, `[LinearOrder K]`: the operations and the order of the scalars
* `𝒟`: the domain, a class of models of the Round domain
* `T`: the object of trajectory-specific aggregate power on the Round domain
* `L`: the object of long-term aggregate power on the Round domain

The result is the conjunction of the two implications. -/
theorem ReadingRelationsL :
    ∀ (𝒟 : RoundDomain K) (T : RoundTPObject K) (L : RoundLPObject K),
      (AxiomL1a T L 𝒟 → AxiomL1b T L 𝒟) ∧ (AxiomL5a L 𝒟 → AxiomL5c L 𝒟) := by
  intro 𝒟 T L
  refine ⟨?_, ?_⟩
  · intro h n St Ar Ah Γ M π₁ π₂ who₁ who₂ s₁ s₂ hM₁ hM₂ hn₁ he₁ hn₂ he₂ hℓ
    exact h _ _ _ ⟨n, St, Ar, Ah, Γ, M, π₁, who₁, s₁, hM₁, hn₁, he₁, rfl, rfl⟩
      ⟨n, St, Ar, Ah, Γ, M, π₂, who₂, s₂, hM₂, hn₂, he₂, hℓ.symm, rfl⟩
  · intro h St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ s₁ s₂ hM₁ hM₂ hD _ _ hO₁ hO₂
    exact h M₁ π₁ M₂ π₂ s₁ s₂ hM₁ hM₂ hD hO₁ hO₂

/-- **(C1a) follows from (C2a), (C3w) and (C4a) on the Round domain** [proved in Lean,
`findingC1aFromC4a`]: by induction on the rank, the capability at a state is fixed by the law of
the trajectories from it and the set of states of the goal.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`: `K` is a field with a linear order

The result is the proposition: every capability `C` with (C2a), (C3w) and (C4a) on the Round
domain over `K` meets (C1a). -/
def FindingC1aFromC4a : Prop :=
  ∀ C : RoundGACObject K, AxiomC2a C (roundDomain K) → AxiomC3w C (roundDomain K) →
    AxiomC4a C (roundDomain K) → AxiomC1a C (roundDomain K)

/-- **`FindingC1aFromC4a` holds** (proved in Lean; `notes/phase-a-ip-findings.md`, Section 5):
by strong induction on the rank of the state in the first model, for all states with equal laws
of the trajectories.  In the goal both capabilities are 1 ((C3w), first part).  At a terminal
state outside the goal the state is terminal in the second model too
(`RoundModel.trajTerminal_of_eq`), the goal is reached with probability 0 in both
(`RoundForm.reachProb_terminal`), and both capabilities are 0 ((C2a)).  Otherwise the laws of the
next state agree, and so do the laws of the trajectories from every next state of positive weight
(`RoundModel.trajCond`); these have a lower rank (`RoundModel.stepLaw_rank_lt`), so the induction
gives equal capabilities there, hence equal laws of the capability at the next state
(`valueLaw`), and (C4a) gives equal capabilities at the state.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result is `FindingC1aFromC4a K`: on the Round domain over `K`, (C2a), (C3w) and (C4a) give
(C1a). -/
theorem findingC1aFromC4a : FindingC1aFromC4a K := by
  intro C h2 h3 h4 n₁ n₂ St Ar₁ Ah₁ Γ₁ Ar₂ Ah₂ Γ₂ M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hA₁ hA₂ hg₁ hg₂ ht
  have hM₁ : M₁.WF := hA₁.1
  have hM₂ : M₂.WF := hA₂.1
  have hν₁ := hM₁.cond_joint h₁ g₁ hg₁
  have hν₂ := hM₂.cond_joint h₂ g₂ hg₂
  suffices H : ∀ k, ∀ s, M₁.rank s = k →
      (M₁.restLaw π₁ (M₁.cond h₁ g₁) s).toFinsupp = (M₂.restLaw π₂ (M₂.cond h₂ g₂) s).toFinsupp →
      C.val M₁ π₁ h₁ g₁ s = C.val M₂ π₂ h₂ g₂ s from H _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk hR
  cases hts : M₁.target g₁ s
  case true =>
    rw [(h3 M₁ π₁ h₁ g₁ s hA₁ hg₁).1 hts, (h3 M₂ π₂ h₂ g₂ s hA₂ hg₂).1 (ht ▸ hts)]
  case false =>
  have hts₂ : M₂.target g₂ s = false := ht ▸ hts
  cases hs₁ : M₁.terminal s
  case true =>
    have hs₂ : M₂.terminal s = true := RoundModel.trajTerminal_of_eq hM₂ hA₂.2 hν₂ hR hs₁
    have e₁ : C.val M₁ π₁ h₁ g₁ s = 0 := by
      refine (h2 M₁ π₁ h₁ g₁ s hA₁ hg₁).2 ?_
      rw [RoundForm.reachProb_terminal _ _ _ _ hs₁, hts]
      simp
    have e₂ : C.val M₂ π₂ h₂ g₂ s = 0 := by
      refine (h2 M₂ π₂ h₂ g₂ s hA₂ hg₂).2 ?_
      rw [RoundForm.reachProb_terminal _ _ _ _ hs₂, hts₂]
      simp
    rw [e₁, e₂]
  case false =>
  have hs₂ : M₂.terminal s = false := by
    cases hs₂ : M₂.terminal s
    · rfl
    · have := RoundModel.trajTerminal_of_eq hM₁ hA₁.2 hν₁ hR.symm hs₂
      rw [hs₁] at this
      exact absurd this (by simp)
  obtain ⟨hT, hRy⟩ := RoundModel.trajCond hM₁ hA₁.2 hν₁ hM₂ hA₂.2 hν₂ hs₁ hs₂ hR
  have hC : ∀ y ∈ (M₁.stepLaw π₁ (M₁.cond h₁ g₁) s).toFinsupp.support,
      C.val M₁ π₁ h₁ g₁ y = C.val M₂ π₂ h₂ g₂ y := by
    intro y hy
    have hlt := RoundModel.stepLaw_rank_lt hM₁ hA₁.2 hν₁ hs₁ (FinDist.charges_of_mem_support hy)
    exact ih _ (hk ▸ hlt) y rfl (hRy y (Finsupp.mem_support_iff.1 hy))
  have hℓ : valueLaw (M₁.stepLaw π₁ (M₁.cond h₁ g₁) s) (C.val M₁ π₁ h₁ g₁) =
      valueLaw (M₂.stepLaw π₂ (M₂.cond h₂ g₂) s) (C.val M₂ π₂ h₂ g₂) := by
    unfold valueLaw
    rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, ← hT]
    exact Finsupp.mapDomain_congr hC
  exact h4 _ _ _ ⟨n₁, St, Ar₁, Ah₁, Γ₁, M₁, π₁, h₁, g₁, s, hA₁, hg₁, hts, hs₁, rfl, rfl⟩
    ⟨n₂, St, Ar₂, Ah₂, Γ₂, M₂, π₂, h₂, g₂, s, hA₂, hg₂, hts₂, hs₂, hℓ.symm, rfl⟩

end Relations

/-! ### Seven findings on the Round domain, proved (moved from `Trial/Power/Axioms/Findings.lean`,
15 and 17 December 2026) -/

section Profile

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Every realised profile has an entry 1, and no entry above 1** [proved].  By coverage
(G1) some goal of the human contains the state, and by (C3w) its capability is 1.  So no
realised profile lies in a set of profiles without an entry 1, such as the set on which the
EMPO paper defines the dependence in its proof of Proposition 2.

* `K`: the scalars of the models and of the values
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain
* `m`: the multiset of the capabilities of a human at a state
* `v`: the individual power at that state; the unnamed hypotheses after it are (C3w) on the
  Round domain and `IPAt C I (roundDomain K) m v`

The result is, for every capability `C`, individual power `I` and realised pair `(m, v)` of the
Round domain (`IPAt`, `m` the multiset of capabilities of a human at a state, `v` the individual
power), that (C3w) on the Round domain gives `1 ∈ m` and `x ≤ 1` for every `x ∈ m`. -/
theorem FindingProfileHasOne :
    ∀ (C : RoundGACObject K) (I : RoundIPObject K) (m : Multiset K) (v : K),
      AxiomC3w C (roundDomain K) → IPAt C I (roundDomain K) m v → 1 ∈ m ∧ ∀ x ∈ m, x ≤ 1 := by
  intro C I m v h3 ⟨n, St, Ar, Ah, Γ, M, π, h, s, hM, hm, _⟩
  subst hm
  obtain ⟨g, hg, hgs⟩ := hM.1.coverage h s
  refine ⟨Multiset.mem_coe.2 (List.mem_map.2 ⟨g, hg, (h3 M π h g s hM hg).1 hgs⟩), fun x hx => ?_⟩
  obtain ⟨g', hg', rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
  cases ht : M.target g' s
  · linarith [(h3 M π h g' s hM hg').2 ht]
  · linarith [(h3 M π h g' s hM hg').1 ht]

/-- **(I6a) holds for every individual power on a part of the Round domain** [proved].  The
premise asks `1 = γ C^g(s₂)` for a goal `g` that contains `s₁`, so `C^g(s₂) = 1/γ > 1`, which
(C3w) excludes.

* `K`: the scalars of the models and of the values
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `𝒟`: the domain, a class of models of the Round domain
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain

The result is, for every domain `𝒟`, capability `C` and individual power `I`, that if `𝒟` is a
part of the Round domain (`SubDomain`) and (C3w) holds on `𝒟`, then (I6a) holds on `𝒟`. -/
theorem FindingI6aEmpty :
    ∀ (𝒟 : RoundDomain K) (C : RoundGACObject K) (I : RoundIPObject K),
      SubDomain 𝒟 (roundDomain K) → AxiomC3w C 𝒟 → AxiomI6a C I 𝒟 := by
  intro 𝒟 C I hsub h3 n St Ar Ah Γ M πr h s₁ s₂ _ _ _ _ _ M' πr' h' s₁' s₂' γ hM _ hγ hγ1 hs _ _
  obtain ⟨g, hg, hgs⟩ := (hsub M hM.1).coverage h s₁
  have h1 := hs g hg
  rw [(h3 M πr h g s₁ hM hg).1 hgs] at h1
  have hle : C.val M πr h g s₂ ≤ 1 := by
    cases ht : M.target g s₂
    · exact (h3 M πr h g s₂ hM hg).2 ht
    · exact ((h3 M πr h g s₂ hM hg).1 ht).le
  nlinarith

/-- **(I6e) holds for every individual power on the Round domain** [proved]: every realised
profile has an entry 1 (`FindingProfileHasOne`), and the scaled profile `γ m` has none, so it
is never realised.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `C`: the object of the goal-attainment capability on the Round domain
* `I`: the object of individual power on the Round domain

The result: for every capability `C` with (C3w) and every individual power `I` on the Round
domain over `K`, (I6e) holds (`AxiomI6e C I`). -/
theorem FindingI6eEmpty :
    ∀ (C : RoundGACObject K) (I : RoundIPObject K),
      AxiomC3w C (roundDomain K) → AxiomI6e C I (roundDomain K) := by
  intro C I h3 m m' γ v v' w w' hγ hγ1 hm _ hgm _ _
  obtain ⟨x, hx, hx1⟩ := Multiset.mem_map.1 (FindingProfileHasOne K C I _ _ h3 hgm).1
  have hle := (FindingProfileHasOne K C I _ _ h3 hm).2 x hx
  nlinarith

set_option linter.unusedSectionVars false in
/-- **(I6d) and (P5d) hold for every object on the Round domain** [proved, from
`RoundModel.delay_not_wf`]: a model with a delay never lies in the Round domain.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field

The result: (I6d) holds for every individual power and (P5d) for every aggregate on the Round
domain over `K`. -/
theorem FindingDelayOpEmpty :
    (∀ I : RoundIPObject K, AxiomI6d I (roundDomain K)) ∧
    (∀ P : RoundPPObject K, AxiomP5d P (roundDomain K)) := by
  refine ⟨fun I => ?_, fun P => ?_⟩
  · intro n St Ar Ah Γ M πr h s s' ar ah _ hD _ _
    exact absurd hD (RoundModel.delay_not_wf M s ar ah h.pos)
  · intro n St Ar Ah Γ M πr who s s' ar ah _ _ hne hD _ _
    obtain ⟨h, -⟩ := List.exists_mem_of_ne_nil who hne
    exact absurd hD (RoundModel.delay_not_wf M s ar ah h.pos)

/-- **(P5a) holds for every aggregate on a part of the Round domain** [proved]: as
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
  intro 𝒟 C P hsub h3 n St Ar Ah Γ M πr who s₁ s₂ _ _ _ _ _ M' πr' who' s₁' s₂' γ hM _ _ hne _ _
    hγ hγ1 hs _ _
  obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil who hne
  obtain ⟨g, hg, hgs⟩ := (hsub M hM.1).coverage h s₁
  have h1 := hs h hh g hg
  rw [(h3 M πr h g s₁ hM hg).1 hgs] at h1
  have hle : C.val M πr h g s₂ ≤ 1 := by
    cases ht : M.target g s₂
    · exact (h3 M πr h g s₂ hM hg).2 ht
    · exact ((h3 M πr h g s₂ hM hg).1 ht).le
  nlinarith

/-- **(T7c) holds for every trajectory-specific power on a part of the Round domain** [proved]:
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
  intro 𝒟 C T hsub h3 n St Ar Ah Γ M πr who s₁ s₂ rest₁ rest₂ _ _ _ _ _ M' πr' who' s₁' s₂'
    rest₁' rest₂' γ hM _ _ hne _ _ _ _ _ _ hγ hγ1 hs _ _
  obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil who hne
  obtain ⟨g, hg, hgs⟩ := (hsub M hM.1).coverage h s₁
  have h1 := (List.forall₂_cons.1 hs).1 h hh g hg
  rw [(h3 M πr h g s₁ hM hg).1 hgs] at h1
  have hle : C.val M πr h g s₂ ≤ 1 := by
    cases ht : M.target g s₂
    · exact (h3 M πr h g s₂ hM hg).2 ht
    · exact ((h3 M πr h g s₂ hM hg).1 ht).le
  nlinarith

/-- **(L4b) holds for every long-term power on a part of the Round domain** [proved]: the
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
  intro 𝒟 C L hsub h3 n St Ar Ah Γ M πr who s₁ s₂ φ _ _ _ _ _ M' πr' who' s₁' s₂' φ' γ hM _ _
    hne _ _ hγ hγ1 _ hs _ _ _
  have hW : M.WF := hsub M hM.1
  obtain ⟨rest, hrest⟩ := FinDist.trajExists_charges_of_isProb
    (RoundModel.trajRestLaw_isProb hW hM.2 hW.joint_joint s₂)
  obtain ⟨h, hh⟩ := List.exists_mem_of_ne_nil who hne
  obtain ⟨g, hg, hgs⟩ := hW.coverage h s₁
  have h1 := (List.forall₂_cons.1 (hs rest hrest)).1 h hh g hg
  rw [(h3 M πr h g s₁ hM hg).1 hgs] at h1
  have hle : C.val M πr h g s₂ ≤ 1 := by
    cases ht : M.target g s₂
    · exact (h3 M πr h g s₂ hM hg).2 ht
    · exact ((h3 M πr h g s₂ hM hg).1 ht).le
  nlinarith

end Profile

end SafeAgents
