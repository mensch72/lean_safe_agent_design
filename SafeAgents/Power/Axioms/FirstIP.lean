import SafeAgents.Axiomatics.Steps
import SafeAgents.Power.Axioms.FirstTheorems
import SafeAgents.Power.Axioms.Realise

/-!
# The corrected fourth part of Proposition 2 on the Round domain: `FirstTheoremIP4SRound`

Step T3 of `notes/phase-a-gac-ip.md`, Section 9, and the corrected second part of its Section 5.3
(ruling 98), on the Round domain `roundDomain ℝ` under the readings (C2a), (C3), (C4a) and (C5a)
of the level C; the named hypothesis `AdditiveOuter` (Q3) is an argument (rule 8a).

* **T3** `logOuter` (Section 5.1): for the inner function `f` and the outer function `F` of a
  separable form, (I7-S) gives `F X = λ log₂ (X / f 1)` on `[f 1, ∞)`, which holds the sums of
  `f` over the realised profiles, and so the sum form with `φ = f / f 1` and the outer function
  `λ log₂`. `ipLogForm_of_separable` is the form `IPLogForm`. Through F4
  (`logOuter_of_multipliers`): `exists_list_sum_eq` (the sums fill `[f 1, ∞)`, by `LemmaV1` and
  the intermediate value theorem) and `sepSum_mul_static` (step 1: (I7-S) at the product of R3
  with R4 in `k` goals, `LemmaV5`). Stated for every `C` with the four readings, the EMPO paper's
  capability included, for step T6.
* **The corrected second part** `strictConvexOn_of_logForm` (Section 5.3): with (I5a), the inner
  function of every `IPLogForm` is strictly convex on `[0, γ_C]`, by F7
  (`strictConvexOn_Icc_of_transfer`) on the profiles `{1, x, y}` (`LemmaV4`);
  `ipLogFormConvexRealised_of_logForm` gives `IPLogFormConvexRealised`, since every capability
  below 1 that occurs lies in `[0, γ_C]` (`LemmaV3`).
* **The claim** `FirstTheoremIP4SRound`, with `RealisedCap` and `IPLogFormConvexRealised`, moved
  from `Trial/Power/Axioms/FirstTheorems.lean` with its statement and documentation comment
  unchanged (`notes/phase-a-move.md`: a claim moves when it is proved), and its proof
  `firstTheoremIP4SRound`. Of the hypotheses, (C1a), (C6a) and (I1a) to (I4a) are not used.

**Status**: proved in Lean, with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`), under the named hypothesis `AdditiveOuter`, taken as an argument.

**Departures from the note.** Section 5.1 is followed; the order of its step 3 is that of F4.
Section 5.3 is replaced by F7, as `SafeAgents/Axiomatics/Steps.lean` records: one transfer and one
limit at the midpoint give strict midpoint convexity, with no separate step for affine pieces.
The convexity is shown for the inner function of any `IPLogForm`, not only for `f / f 1`.
-/

namespace SafeAgents

open Set

/-! ### Corrected statements of Proposition 2 -/

/-- **a capability that occurs on the domain**: the value of `C` for a goal of a human at a state
of an admissible pair.

* `C`: the capability object (level C)
* `𝒟`: the domain
* `c`: the value

The result is the proposition that `c = C_h^g(s)` for some admissible pair `(M, πr)` of `𝒟`, goal
`g` of a human `h` and state `s`. -/
def RealisedCap (C : RoundGACObject ℝ) (𝒟 : RoundDomain ℝ) (c : ℝ) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ : Type) (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr ∧ g ∈ M.goals h ∧ C.val M πr h g s = c

/-- **the family of `IPLogForm` with `φ` strictly convex where it matters** (ruling 98): `φ` is
strictly convex on `[0, c]` for every capability `c < 1` that occurs on the domain.  On the Round
domain the capabilities below 1 that occur fill `[0, γ_C]` with `γ_C < 1`
(`notes/phase-a-gac-ip.md`, Section 2; `LemmaV1`, `LemmaV3`), so there this is strict convexity on
`[0, γ_C]`.
That is: `λ > 0`, `φ` continuous and strictly increasing on `[0, 1]` with `φ 0 = 0`, `φ 1 = 1`,
strictly convex on `[0, c]` for every `c < 1` with `RealisedCap C 𝒟 c`, and
`IPSumForm C I 𝒟 φ (λ ld ·)`.

* `C`: the capability object (level C)
* `I`: the individual power object (level I), whose form is claimed
* `𝒟`: the domain on which the form is claimed

The result is the proposition that `I` has this form on `𝒟` for some `λ` and `φ`. -/
def IPLogFormConvexRealised (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) :
    Prop :=
  ∃ (lam : ℝ) (φ : ℝ → ℝ), 0 < lam ∧ ContinuousOn φ (Set.Icc 0 1) ∧
    StrictMonoOn φ (Set.Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
    (∀ c : ℝ, RealisedCap C 𝒟 c → c < 1 → StrictConvexOn ℝ (Set.Icc 0 c) φ) ∧
    IPSumForm C I 𝒟 φ fun y => lam * Real.logb 2 y

/-! ### Sums over profiles -/

section Sums

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- the sum of `f` over the capabilities of the goals of `h` at `s` is the sum of `f` over the
profile `capProfile`.

* `C`: the capability object (level C)
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state
* `f`: the function summed

The result is the equation of the two sums. -/
theorem sum_goals_eq_capProfile (C : RoundGACObject ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St)
    (f : ℝ → ℝ) :
    ((M.goals h).map fun g => f (C.val M πr h g s)).sum =
      ((capProfile C M πr h s).map f).sum := by
  rw [capProfile, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  rfl

/-- **a sum form gives the power of every realised profile**: `v = F (∑_{x ∈ m} f x)`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the domain (implicit)
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `hsum`: `IPSumForm C I 𝒟 f F`
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: `(m, v)` is realised on `𝒟` (`IPAt`)

The result is `v = F (∑_{x ∈ m} f x)`. -/
theorem IPSumForm.ipAt {𝒟 : RoundDomain ℝ} {f F : ℝ → ℝ} (hsum : IPSumForm C I 𝒟 f F)
    {m : Multiset ℝ} {v : ℝ} (hmv : IPAt C I 𝒟 m v) : v = F ((m.map f).sum) := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, s, hM, rfl, rfl⟩ := hmv
  rw [hsum M π h s hM, sum_goals_eq_capProfile]

/-- the profile at the state of R4 is `k` entries 1 ((C3)).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h3`: (C3) for `C` on the Round domain
* `k`: the number of goals of R4 (implicit)
* `hk`: `0 < k`

The result is `capProfile C (staticModel ℝ 1 k) unitPolicy 0 () = k · {1}`. -/
theorem staticModel_capProfile (h3 : AxiomC3 C (roundDomain ℝ)) {k : ℕ} (hk : 0 < k) :
    capProfile C (staticModel ℝ 1 k) unitPolicy 0 () = Multiset.replicate k 1 := by
  have hA : Adm (roundDomain ℝ) (staticModel ℝ 1 k) unitPolicy :=
    ⟨staticModel_wf 1 hk, unitPolicy_isPolicy _ fun _ => rfl⟩
  have e : ((staticModel ℝ 1 k).goals 0).map
      (fun g => C.val (staticModel ℝ 1 k) unitPolicy 0 g ()) = List.replicate k 1 := by
    refine List.eq_replicate_iff.2 ⟨by simp [staticModel], fun b hb => ?_⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hb
    exact gac_target h3 hA hg rfl
  rw [capProfile, e, Multiset.coe_replicate]

end Sums

/-! ### T3: the logarithmic outer function -/

section T3

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- `0 < f 1` for `f` strictly increasing on `[0, 1]` with `f 0 = 0`.

* `f`: the real function (implicit)
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`

The result is `0 < f 1`. -/
private theorem pos_one_of_strictMonoOn {f : ℝ → ℝ} (hfm : StrictMonoOn f (Icc 0 1))
    (hf0 : f 0 = 0) : 0 < f 1 := by
  rw [← hf0]
  exact hfm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one

/-- **the sums of `f` over the realised profiles fill `[f 1, ∞)`**: every `X ≥ f 1` is `f 1` plus
the sum of `f` over a list of values in `[0, γ_C]` (`N` equal entries, `f γ_C > 0` by
`LemmaV1`, and the intermediate value theorem); with `LemmaV4` the profile `{1} + vs` is
realised.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `f`: the inner function (implicit)
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `X`: the target sum (implicit)
* `hX`: `f 1 ≤ X`

The result is a list `vs` with entries in `[0, γ_C]` and `f 1 + ∑_{v ∈ vs} f v = X`. -/
theorem exists_list_sum_eq (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc 0 1))
    (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) {X : ℝ} (hX : f 1 ≤ X) :
    ∃ vs : List ℝ, (∀ v ∈ vs, v ∈ Icc 0 (gacGap C)) ∧ f 1 + (vs.map f).sum = X := by
  have hγ0 := gacGap_pos h2 h3 h5
  have hsub : Icc 0 (gacGap C) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (gacGap_lt_one h3).le
  have hb : 0 < f (gacGap C) := by
    rw [← hf0]
    exact hfm (left_mem_Icc.2 zero_le_one) (hsub (right_mem_Icc.2 hγ0.le)) hγ0
  obtain ⟨d, rfl⟩ : ∃ d, X = f 1 + d := ⟨X - f 1, by ring⟩
  have hd0 : 0 ≤ d := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈d / f (gacGap C)⌉₊ + 1 := ⟨_, rfl⟩
  have hN0 : (0 : ℝ) < N := by rw [hN]; positivity
  have hle : d / N ≤ f (gacGap C) := by
    have h₁ : d / f (gacGap C) ≤ N := by
      rw [hN]
      push_cast
      linarith [Nat.le_ceil (d / f (gacGap C))]
    rw [div_le_iff₀ hb] at h₁
    rw [div_le_iff₀ hN0]
    linarith
  obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hγ0.le (hfc.mono hsub)
    ⟨by rw [hf0]; positivity, hle⟩
  refine ⟨List.replicate N y, fun v hv => (List.eq_of_mem_replicate hv) ▸ hy, ?_⟩
  rw [List.map_replicate, List.sum_replicate, hfy, nsmul_eq_mul]
  field_simp

/-- **(I7-S) with a static component in `k` goals** (`notes/phase-a-gac-ip.md`, Section 5.1,
step 1): at the root of R3 for values `vs` on `V₀`, composed with R4 with `k` goals
(`LemmaV5`: the profile is `k` copies of `{1} + vs`), (I7-S) and the sum form give
`F (k X) = F X + F (k f 1)` for the sum `X` of `f` over `{1} + vs`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `f`, `F`: the inner and the outer function (implicit)
* `hf0`: `f 0 = 0`
* `hsum`: `IPSumForm C I (roundDomain ℝ) f F`
* `h7`: (I7-S) for `I` on the Round domain
* `vs`: the values of R3 (implicit)
* `hvs`: every entry of `vs` lies in `V₀`
* `k`: the number of goals of R4 (implicit)
* `hk`: `1 ≤ k`

The result is `F (k X) = F X + F (k f 1)` with `X = f 1 + ∑_{v ∈ vs} f v`. -/
theorem sepSum_mul_static (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {f F : ℝ → ℝ}
    (hf0 : f 0 = 0) (hsum : IPSumForm C I (roundDomain ℝ) f F)
    (h7 : AxiomI7S I (roundDomain ℝ)) {vs : List ℝ} (hvs : ∀ v ∈ vs, v ∈ gacValues C)
    {k : ℕ} (hk : 1 ≤ k) :
    F (k * (f 1 + (vs.map f).sum)) = F (f 1 + (vs.map f).sum) + F (k * f 1) := by
  have hA₁ := profileModel_adm vs (gacInv C)
  have hM₂ : (staticModel ℝ 1 k).WF := staticModel_wf 1 hk
  have hA₂ : Adm (roundDomain ℝ) (staticModel ℝ 1 k) unitPolicy :=
    ⟨hM₂, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hAP : Adm (roundDomain ℝ) ((profileModel vs (gacInv C)).prodStatic (staticModel ℝ 1 k))
      (RoundModel.staticPolicy unitPolicy) :=
    ⟨RoundModel.prodStatic_wf _ _ hA₁.1 hM₂, staticPolicy_isPolicy _ hA₁.2⟩
  have e := h7 (profileModel vs (gacInv C)) unitPolicy (staticModel ℝ 1 k) unitPolicy 0 .root ()
    hA₁ hA₂ (staticModel_isStatic ℝ 1 k) hAP.1
  rw [hsum _ _ _ _ hAP, hsum _ _ _ _ hA₁, hsum _ _ _ _ hA₂, sum_goals_eq_capProfile,
    sum_goals_eq_capProfile, sum_goals_eq_capProfile, LemmaV5 h2 h3 h4 hA₁ hM₂,
    profileModel_capProfile h2 h3 h4 h5 vs hvs, staticModel_capProfile h3 hk,
    staticModel_goalCount] at e
  simpa [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_replicate, Multiset.sum_replicate, hf0, nsmul_eq_mul, mul_add] using e

/-- the sum of `f` over the profile at a state of an admissible pair is at least `f 1`: the
profile is `{1} + m'` with `m'` on `V₀` (`LemmaV4`), where `f ≥ f 0 = 0`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `f`: the function summed (implicit)
* `hfm`: `f` is monotone on `[0, 1]`
* `hf0`: `f 0 = 0`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the parameters of the model (implicit)
* `M`: the model (implicit)
* `πr`: the robot's policy (implicit)
* `hM`: `(M, πr)` is an admissible pair of the Round domain
* `h`: the human
* `s`: the state

The result is `f 1 ≤ ∑_{x ∈ capProfile C M πr h s} f x`. -/
theorem le_sum_capProfile (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {f : ℝ → ℝ}
    (hfm : MonotoneOn f (Icc 0 1)) (hf0 : f 0 = 0) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {πr : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M πr)
    (h : Fin n) (s : St) : f 1 ≤ ((capProfile C M πr h s).map f).sum := by
  obtain ⟨m', hm', hV⟩ := (LemmaV4 h2 h3 h4 h5 ⟨fun _ _ _ _ => 0⟩).2 _ _
    ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hM, rfl, rfl⟩
  rw [hm', Multiset.map_cons, Multiset.sum_cons]
  have : 0 ≤ (m'.map f).sum := Multiset.sum_nonneg fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    have hb := gacValues_bounds h3 (hV x hx)
    rw [← hf0]
    exact hfm (left_mem_Icc.2 zero_le_one) hb hb.1
  linarith

/-- **T3: the logarithmic outer function** (`notes/phase-a-gac-ip.md`, Section 5.1): for `C` with
(C2a), (C3), (C4a), (C5a) on the Round domain, a sum form with `f` continuous and strictly
increasing on `[0, 1]`, `f 0 = 0`, and `F` continuous and strictly increasing on `(0, ∞)`, and
(I7-S), the outer function is `F X = λ log₂ (X / f 1)` on `[f 1, ∞)`, `λ > 0`, and individual
power is `λ log₂ ∑_g f(C^g) / f 1`; given the named hypothesis `AdditiveOuter` (Q3, an argument,
rule 8a).

Step T3 of the note's Section 9. F4 (`logOuter_of_multipliers`) with `α = f 1`; its hypothesis
`F (k X) = F X + F (k f 1)` for `X ≥ f 1` is (I7-S) at the product of R3 with R4
(`sepSum_mul_static`), every `X ≥ f 1` being a realised sum (`exists_list_sum_eq`); the sums
over realised profiles are at least `f 1` (`le_sum_capProfile`). (C1a), (C6a) and (I1a) to (I4a)
are not used. For any `C` with the four readings, the EMPO paper's capability included (step T6,
Section 6, step 6).

* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `hfc`, `hfm`: `f` is continuous and strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hFc`, `hFm`: `F` is continuous and strictly increasing on `(0, ∞)`
* `hsum`: `IPSumForm C I (roundDomain ℝ) f F`
* `h7`: (I7-S) for `I` on the Round domain

The result is `λ > 0` with `F X = λ log₂ (X / f 1)` for `X ≥ f 1` and the sum form with `f / f 1`
and `λ log₂`. -/
theorem logOuter (hAO : AdditiveOuter) (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) {f F : ℝ → ℝ} (hfc : ContinuousOn f (Icc 0 1))
    (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) (hFc : ContinuousOn F (Ioi 0))
    (hFm : StrictMonoOn F (Ioi 0)) (hsum : IPSumForm C I (roundDomain ℝ) f F)
    (h7 : AxiomI7S I (roundDomain ℝ)) :
    ∃ lam : ℝ, 0 < lam ∧ (∀ X : ℝ, f 1 ≤ X → F X = lam * Real.logb 2 (X / f 1)) ∧
      IPSumForm C I (roundDomain ℝ) (fun x => f x / f 1) fun y => lam * Real.logb 2 y := by
  have hα := pos_one_of_strictMonoOn hfm hf0
  have hsub : Ici (f 1) ⊆ Ioi 0 := Ici_subset_Ioi.2 hα
  obtain ⟨lam, hlam, hF⟩ := logOuter_of_multipliers hAO hα (hFc.mono hsub) (hFm.mono hsub)
    fun k hk X hX => by
      obtain ⟨vs, hvs, rfl⟩ := exists_list_sum_eq h2 h3 h5 hfc hfm hf0 hX
      exact sepSum_mul_static h2 h3 h4 h5 hf0 hsum h7 (fun v hv => Or.inl (hvs v hv)) hk
  refine ⟨lam, hlam, hF, fun M πr h s hM => ?_⟩
  have hge := le_sum_capProfile h2 h3 h4 h5 hfm.monotoneOn hf0 hM h s (C := C)
  rw [← sum_goals_eq_capProfile] at hge
  rw [hsum M πr h s hM, hF _ hge]
  simp only [div_eq_mul_inv]
  rw [List.sum_map_mul_right]

/-- **T3 in the form `IPLogForm`**: (C2a), (C3), (C4a), (C5a), the separable form and (I7-S) give
`IPLogForm` on the Round domain, with `φ = f / f 1` (`logOuter`); given `AdditiveOuter`.

* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hsep`: the separable form `IPSeparable C I (roundDomain ℝ)`
* `h7`: (I7-S) for `I` on the Round domain

The result is `IPLogForm C I (roundDomain ℝ)`. -/
theorem ipLogForm_of_separable (hAO : AdditiveOuter) (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hsep : IPSeparable C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) : IPLogForm C I (roundDomain ℝ) := by
  obtain ⟨f, F, hfc, hfm, hf0, hFc, hFm, hsum⟩ := hsep
  obtain ⟨lam, hlam, -, hsum'⟩ := logOuter hAO h2 h3 h4 h5 hfc hfm hf0 hFc hFm hsum h7
  have hα := pos_one_of_strictMonoOn hfm hf0
  exact ⟨lam, fun x => f x / f 1, hlam, hfc.div_const _,
    fun x hx y hy hxy => div_lt_div_of_pos_right (hfm hx hy hxy) hα, by simp [hf0],
    div_self hα.ne', hsum'⟩

end T3

/-! ### The corrected second part: strict convexity on `[0, γ_C]` -/

section Convex

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-- **The corrected second part** (`notes/phase-a-gac-ip.md`, Section 5.3, ruling 98): for `C`
with (C2a), (C3), (C4a), (C5a) on the Round domain and (I5a), the inner function `φ` of every
logarithmic form (`IPLogForm`) is strictly convex on `[0, γ_C]`.  (I5a) on the realised profiles
`{1, x, y}` and `{1, x − δ, y + δ}` (`LemmaV4`) gives the hypothesis of F7
(`strictConvexOn_Icc_of_transfer`), since `λ > 0` and `log₂` is strictly increasing.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI5`: (I5a) for `C` and `I` on the Round domain
* `lam`, `φ`: the factor and the inner function of the logarithmic form (implicit)
* `hlam`: `0 < λ`
* `hφc`, `hφm`: `φ` is continuous and strictly increasing on `[0, 1]`
* `hφ0`, `hφ1`: `φ 0 = 0` and `φ 1 = 1`
* `hsum`: `IPSumForm C I (roundDomain ℝ) φ (λ ld ·)`

The result is that `φ` is strictly convex on `[0, γ_C]`. -/
theorem strictConvexOn_of_logForm (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI5 : AxiomI5a C I (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y) :
    StrictConvexOn ℝ (Icc 0 (gacGap C)) φ := by
  have hsub : Icc 0 (gacGap C) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (gacGap_lt_one h3).le
  have hnn : ∀ x ∈ Icc (0 : ℝ) (gacGap C), 0 ≤ φ x := fun x hx => by
    rw [← hφ0]
    exact hφm.monotoneOn (left_mem_Icc.2 zero_le_one) (hsub hx) hx.1
  -- the power of the realised profile `{1, a, b}` for `a, b ∈ [0, γ_C]`
  have hpow : ∀ a b, a ∈ Icc 0 (gacGap C) → b ∈ Icc 0 (gacGap C) → ∃ v,
      IPAt C I (roundDomain ℝ) (a ::ₘ b ::ₘ {1}) v ∧ v = lam * Real.logb 2 (1 + φ a + φ b) := by
    intro a b ha hb
    obtain ⟨v, hv⟩ := (LemmaV4 h2 h3 h4 h5 I).1 (a ::ₘ b ::ₘ 0) fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact Or.inl ha
      · rw [Multiset.mem_singleton.1 hx]
        exact Or.inl hb
    rw [Multiset.cons_swap, Multiset.cons_swap 1 b] at hv
    refine ⟨v, hv, ?_⟩
    rw [hsum.ipAt hv]
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_zero, Multiset.sum_zero, hφ1]
    ring_nf
  refine strictConvexOn_Icc_of_transfer (hφc.mono hsub) fun x y δ hxy hδ hx hy => ?_
  have hxm : x ∈ Icc 0 (gacGap C) := ⟨by linarith, by linarith⟩
  have hym : y ∈ Icc 0 (gacGap C) := ⟨by linarith, by linarith⟩
  have hxd : x - δ ∈ Icc 0 (gacGap C) := ⟨hx, by linarith⟩
  have hyd : y + δ ∈ Icc 0 (gacGap C) := ⟨by linarith, hy⟩
  obtain ⟨v₁, h₁, e₁⟩ := hpow x y hxm hym
  obtain ⟨v₂, h₂, e₂⟩ := hpow (x - δ) (y + δ) hxd hyd
  have hlt := hI5 {1} x y δ v₁ v₂ hxy hδ h₁ h₂
  rw [e₁, e₂] at hlt
  have hA : 0 < 1 + φ x + φ y := by linarith [hnn x hxm, hnn y hym]
  have hB : 0 < 1 + φ (x - δ) + φ (y + δ) := by linarith [hnn _ hxd, hnn _ hyd]
  have := (Real.logb_lt_logb_iff one_lt_two hA hB).1 (lt_of_mul_lt_mul_left hlt hlam.le)
  linarith

/-- **the corrected second part in the form `IPLogFormConvexRealised`**: with (I5a), every
`IPLogForm` is one with `φ` strictly convex on `[0, c]` for every capability `c < 1` that
occurs, since such `c` lies in `[0, γ_C]` (`LemmaV3`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI5`: (I5a) for `C` and `I` on the Round domain
* `hlog`: `IPLogForm C I (roundDomain ℝ)`

The result is `IPLogFormConvexRealised C I (roundDomain ℝ)`. -/
theorem ipLogFormConvexRealised_of_logForm (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI5 : AxiomI5a C I (roundDomain ℝ))
    (hlog : IPLogForm C I (roundDomain ℝ)) : IPLogFormConvexRealised C I (roundDomain ℝ) := by
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hsum⟩ := hlog
  refine ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, fun c hc hc1 => ?_, hsum⟩
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, h, g, s, hM, hg, rfl⟩ := hc
  have hV := (LemmaV3 h2 h3 h4 h5 hM hg s).resolve_right (ne_of_lt hc1)
  exact (strictConvexOn_of_logForm h2 h3 h4 h5 hI5 hlam hφc hφm hφ0 hφ1 hsum).subset
    (Icc_subset_Icc le_rfl hV.2) (convex_Icc 0 _)

end Convex

/-! ### The first theorem -/

/-- **Part 4 of Proposition 2, corrected with (I7-S), with the conclusion of ruling 98 in its
second part**: `FirstTheoremIP4S` on the Round domain with `φ` strictly convex on `[0, c]` for
every capability `c < 1` that occurs (`IPLogFormConvexRealised`), that is on `[0, γ_C]`, in place
of all of `[0, 1]`.  The printed second part is kept in `FirstTheoremIP4S`, for the SemiMarkov
domain.  Reviewed (ruling 98); proved below, `firstTheoremIP4SRound`.

The proof by hand (`notes/phase-a-gac-ip.md`, Sections 5.1 and 5.3; in Lean F7 replaces the
step on affine pieces): the first part as in `FirstTheoremIP4S`; for the second, (I5a) on the
realised profiles `{1, x, y}` and continuity give `φ(m − δ) + φ(m + δ) ≥ 2 φ(m)` on `[0, γ_C]`,
so `φ` is convex there, and an affine piece would let a transfer inside it keep `∑ φ`, against
(I5a).

The claim has no parameters; inside it, the named hypothesis Q3 (`AdditiveOuter`, rule 8a) comes
first, then the capability `C` (the level C) and the individual power `I` (the level I), the
readings (C1a) to (C6a) of the level C on the Round domain over ℝ, the axioms (I1a) to (I4a), the
separable form `IPSeparable` and (I7-S).  Its conclusion is `IPLogForm`, and with (I5a)
`IPLogFormConvexRealised`. -/
def FirstTheoremIP4SRound : Prop :=
  AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    IPSeparable C I (roundDomain ℝ) → AxiomI7S I (roundDomain ℝ) →
    IPLogForm C I (roundDomain ℝ) ∧
      (AxiomI5a C I (roundDomain ℝ) → IPLogFormConvexRealised C I (roundDomain ℝ))

/-- **`FirstTheoremIP4SRound` holds** (proved in Lean; the claim of ruling 98): the first part is
T3 (`ipLogForm_of_separable`), the second `ipLogFormConvexRealised_of_logForm`.  (C1a), (C6a)
and (I1a) to (I4a) are not used.

The theorem has no parameters; it proves the claim `FirstTheoremIP4SRound`, whose hypotheses
are named there. -/
theorem firstTheoremIP4SRound : FirstTheoremIP4SRound := by
  intro hAO C I _ h2 h3 h4 h5 _ _ _ _ _ hsep h7
  have hlog := ipLogForm_of_separable hAO h2 h3 h4 h5 hsep h7
  exact ⟨hlog, fun hI5 => ipLogFormConvexRealised_of_logForm h2 h3 h4 h5 hI5 hlog⟩

end SafeAgents
