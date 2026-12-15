import SafeAgents.Power.Axioms.C
import SafeAgents.Power.Axioms.I
import SafeAgents.Power.Axioms.L
import SafeAgents.Power.Axioms.T

/-!
# Forms of the findings, and the proved implications between readings

The forms that the findings speak about (`PPExpForm`; `TPOfSeq` and the three forms of T; `LPOfLaw`
and the three forms of L), and the implications between readings that are proved
(`ReadingRelationsC`, `ReadingRelationsI`, `ReadingRelationsIFirst`, `ReadingRelationsP`,
`ReadingRelationsT`, `ReadingRelationsL`), and two findings on the Round domain proved in Phase A,
`FindingProfileHasOne` and `FindingI6aEmpty`. The findings not yet proved are trial statements.

Moved from `Trial/Power/Axioms/Findings.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with
names, statements, proofs and documentation comments unchanged. Specification: plan task 2.1 (e).
-/

namespace SafeAgents

/-! ### The forms of Propositions 4 to 6, on realised pairs -/

/-- **the aggregate has the exponential inner function of Proposition 4**: on realised pairs,
`P = F(∑_h 2^(−ξ I_h))` for some `ξ > 0` and some `F` strictly decreasing on the positive reals;
`F` is left free.  The EMPO paper's `P` has it with `F(y) = −ld y`. -/
def PPExpForm (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ (ξ : ℝ) (F : ℝ → ℝ), 0 < ξ ∧ StrictAntiOn F (Set.Ioi 0) ∧
    ∀ (m : Multiset ℝ) (v : ℝ), PPAt I P 𝒟 m v → v = F (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum

/-- on realised pairs, trajectory-specific power is the function `Φ` of the sequence of present
aggregate power -/
def TPOfSeq (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (𝒟 : RoundDomain ℝ)
    (Φ : List ℝ → ℝ) : Prop :=
  ∀ (xs : List ℝ) (v : ℝ), TPAt P T 𝒟 xs v → v = Φ xs

/-- **the first form of Proposition 5**: `T = λ ∑_u γ_r^u P(s_u)`, `λ > 0`, `γ_r ∈ (0, 1)` -/
def TPFirstForm (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam γ : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ TPOfSeq P T 𝒟 fun xs => lam * discSum γ xs

/-- **the second form of Proposition 5**: `T = λ ld ∑_u γ_r^u 2^(−η P(s_u))` with `η < 0` -/
def TPSecondForm (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ η < 0 ∧
    TPOfSeq P T 𝒟 fun xs => lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))

/-- **the third form of Proposition 5**: `T = −λ ld ∑_u γ_r^u 2^(−η P(s_u))` with `η > 0`; the
EMPO paper's `T` (its equation (4)) is this form with `λ = 1` -/
def TPThirdForm (P : RoundPPObject ℝ) (T : RoundTPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam γ η : ℝ, 0 < lam ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧
    TPOfSeq P T 𝒟 fun xs =>
      -(lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))))

/-- on realised pairs, long-term power is the function `Ψ` of the law of trajectory-specific
power -/
def LPOfLaw (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ)
    (Ψ : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ (ℓ : Meas ℝ ℝ) (v : ℝ), LPAt T L 𝒟 ℓ v → v = Ψ ℓ

/-- **the first form of Proposition 6**: `L = λ E T`.  The EMPO paper names no sign of `λ`;
`λ ≠ 0` is asked here, since `λ = 0` gives the constant `0`. -/
def LPFirstForm (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam : ℝ, lam ≠ 0 ∧ LPOfLaw T L 𝒟 fun ℓ => lam * ℓ.sum fun x w => w * x

/-- **the second form of Proposition 6**: `L = λ ld E 2^(−ρT)` with `ρ < 0`, `λ ≠ 0` -/
def LPSecondForm (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam ρ : ℝ, lam ≠ 0 ∧ ρ < 0 ∧
    LPOfLaw T L 𝒟 fun ℓ => lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))

/-- **the third form of Proposition 6**: `L = −λ ld E 2^(−ρT)` with `ρ > 0`, `λ ≠ 0`; the
EMPO paper's `L` is this form with `λ = 1` -/
def LPThirdForm (T : RoundTPObject ℝ) (L : RoundLPObject ℝ) (𝒟 : RoundDomain ℝ) : Prop :=
  ∃ lam ρ : ℝ, lam ≠ 0 ∧ 0 < ρ ∧
    LPOfLaw T L 𝒟 fun ℓ => -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))

/-! ### Implications between readings

Proved by unfolding the definitions: the premises of the weaker statement give those of the
stronger, except where a hypothesis of the domain is named. -/

section Relations

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level C, on every domain** -/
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
/-- **implications between the readings at the level I, on every domain** -/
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
domain coverage makes every realised profile non-empty. -/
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
/-- **implications between the readings at the level P, on every domain** -/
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
/-- **implications between the readings at the level T, on every domain** -/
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

omit [IsStrictOrderedRing K] in
/-- **implications between the readings at the level L, on every domain** -/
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

end Relations

/-! ### Two findings on the Round domain, proved (moved from `Trial/Power/Axioms/Findings.lean`,
15 December 2026) -/

section Profile

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Every realised profile has an entry 1, and no entry above 1** [proved].  By coverage
(G1) some goal of the human contains the state, and by (C3w) its capability is 1.  So no
realised profile lies in a set of profiles without an entry 1, such as the set on which the
EMPO paper defines the dependence in its proof of Proposition 2. -/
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
(C3w) excludes. -/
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

end Profile

end SafeAgents
