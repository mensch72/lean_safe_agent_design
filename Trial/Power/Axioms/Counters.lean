import SafeAgents.Power.Axioms.Realise
import Trial.Power.Axioms.Findings
import Trial.Power.Axioms.Parallel

/-!
# Trial: three findings against the first theorems of individual power

Steps T2, T4 and T7 of `notes/phase-a-gac-ip.md`, Section 9: the findings of Sections 4, 5.2 and
7 of that note, stated for review (plan rule 37) before any proof; reviewed by the main session
on 15 December 2026 (the note's Section 9), and proved as stated (agents S3X, S3Y, S3Z, 15
December 2026; standard axioms; (C1a) and (C6a) are not used). T7 has the theorem
`firstTheoremIPZ` below it.

* `lexIP` (with `lexOnes`, `lexSquares`, `lexPower`): the lexicographic power
  `k(m) + S(m) / (1 + S(m))` of the profile `m` at the state (Section 4).
* `FindingIPLexCounter` (T2): for every capability with (C1a) to (C6a) on the Round domain,
  `lexIP` satisfies (I1a) to (I6a) and is not separable, so the first part of `FirstTheoremIP`
  fails.
* `convexCounterIP` (with `convexCounterExp`, `convexCounterInner`): `log₂ ∑ φ(C)`, with `φ` a
  power up to `γ_C` and affine above it (Section 5.2).
* `FindingIP4SConvexCounter` (T4): it meets the hypotheses of `FirstTheoremIP4S` and fails the
  conclusion `IPLogFormConvex` of its second part.
* `FindingIPZEmpty` (T7): on the general layer the separable form excludes (I7-Z), and also
  (I7-S), on `coverageDomain`, for every individual power; so `FirstTheoremIPZ` holds emptily.
-/

namespace SafeAgents

/-! ### Step T2: the lexicographic power (Section 4) -/

/-- **`k(m)`, the number of entries 1 of a profile** (`notes/phase-a-gac-ip.md`, Section 4).

* `m`: the profile, a multiset of capabilities

The result is the number of entries of `m` equal to 1. -/
noncomputable def lexOnes (m : Multiset ℝ) : ℕ := m.count 1

/-- **`S(m)`, the sum of the squares of the entries of a profile other than 1**.

* `m`: the profile, a multiset of capabilities

The result is the sum of `x²` over the entries `x ≠ 1` of `m`. -/
noncomputable def lexSquares (m : Multiset ℝ) : ℝ :=
  ((m.filter fun x => x ≠ 1).map fun x => x ^ 2).sum

/-- **the lexicographic power of a profile**, `k(m) + S(m) / (1 + S(m))`.  Since
`S / (1 + S) ∈ [0, 1)` for `S ≥ 0`, it orders the profiles as the pairs `(k(m), S(m))`
lexicographically.

* `m`: the profile, a multiset of capabilities

The result is the real number `lexOnes m + lexSquares m / (1 + lexSquares m)`. -/
noncomputable def lexPower (m : Multiset ℝ) : ℝ :=
  lexOnes m + lexSquares m / (1 + lexSquares m)

/-- **the lexicographic individual power** (`notes/phase-a-gac-ip.md`, Section 4): `lexPower` of
the profile of capabilities of the human at the state (`capProfile`).

* `C`: the capability, a Round capability object over ℝ

The result is the Round individual power that sends a model `M`, a robot policy `πr`, a human `h`
and a state `s` to `lexPower (capProfile C M πr h s)`. -/
noncomputable def lexIP (C : RoundGACObject ℝ) : RoundIPObject ℝ :=
  ⟨fun M πr h s => lexPower (capProfile C M πr h s)⟩

/-! #### The proof of `FindingIPLexCounter`

The parts of the docstring of `FindingIPLexCounter`, one helper each (`lexI1a` to `lexI6a`,
`lexNotSeparable`), on facts about `lexPower` that hold for every profile. -/

/-- one entry more: `k` rises by 1 if it is 1.

* `a`: the new entry
* `m`: the profile

The result: `lexOnes (a ::ₘ m)` is `lexOnes m`, plus 1 if `a = 1`. -/
private theorem lexOnes_cons (a : ℝ) (m : Multiset ℝ) :
    lexOnes (a ::ₘ m) = lexOnes m + if a = 1 then 1 else 0 := by
  unfold lexOnes
  rw [Multiset.count_cons]
  by_cases h : a = 1 <;> simp [h, eq_comm]

/-- one entry more: `S` rises by its square if it is not 1.

* `a`: the new entry
* `m`: the profile

The result: `lexSquares (a ::ₘ m)` is `lexSquares m`, plus `a²` if `a ≠ 1`. -/
private theorem lexSquares_cons (a : ℝ) (m : Multiset ℝ) :
    lexSquares (a ::ₘ m) = lexSquares m + if a = 1 then 0 else a ^ 2 := by
  unfold lexSquares
  rw [Multiset.filter_cons]
  by_cases h : a = 1
  · simp [h]
  · simp [h, add_comm]

/-- `S(m) ≥ 0`.

* `m`: the profile

The result: `0 ≤ lexSquares m`. -/
private theorem lexSquares_nonneg (m : Multiset ℝ) : 0 ≤ lexSquares m :=
  Multiset.sum_nonneg fun x hx => by
    obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
    exact sq_nonneg y

/-- `S / (1 + S) < 1` for `S ≥ 0`.

* `S`: the real number
* `hS`: the hypothesis `0 ≤ S`

The result: `S / (1 + S) < 1`. -/
private theorem lexFrac_lt_one {S : ℝ} (hS : 0 ≤ S) : S / (1 + S) < 1 := by
  rw [div_lt_one (by linarith)]
  linarith

/-- `S / (1 + S) ≥ 0` for `S ≥ 0`.

* `S`: the real number
* `hS`: the hypothesis `0 ≤ S`

The result: `0 ≤ S / (1 + S)`. -/
private theorem lexFrac_nonneg {S : ℝ} (hS : 0 ≤ S) : 0 ≤ S / (1 + S) :=
  div_nonneg hS (by linarith)

/-- `S ↦ S / (1 + S)` is strictly increasing on `[0, ∞)`.

* `S`, `S'`: the two real numbers
* `hS`, `hS'`: the hypotheses `0 ≤ S` and `0 ≤ S'`

The result: `S / (1 + S) < S' / (1 + S')` if and only if `S < S'`. -/
private theorem lexFrac_lt_iff {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S') :
    S / (1 + S) < S' / (1 + S') ↔ S < S' := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- `S ↦ S / (1 + S)` is 1-Lipschitz on `[0, ∞)`.

* `S`, `S'`: the two real numbers
* `hS`, `hS'`: the hypotheses `0 ≤ S` and `0 ≤ S'`

The result: `|S' / (1 + S') − S / (1 + S)| ≤ |S' − S|`. -/
private theorem lexFrac_abs_sub_le {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S') :
    |S' / (1 + S') - S / (1 + S)| ≤ |S' - S| := by
  have e : S' / (1 + S') - S / (1 + S) = (S' - S) / ((1 + S') * (1 + S)) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 + S') * (1 + S))]
  exact div_le_self (abs_nonneg _) (by nlinarith)

/-- `k + S / (1 + S)` orders the pairs `(k, S)` lexicographically.

* `k`, `k'`: the two natural numbers (numbers of entries 1)
* `S`, `S'`: the two real numbers (sums of squares)
* `hS`, `hS'`: the hypotheses `0 ≤ S` and `0 ≤ S'`

The result: `k + S / (1 + S) < k' + S' / (1 + S')` if and only if `k < k'`, or `k = k'` and
`S < S'`. -/
private theorem lexOrder_lt_iff (k k' : ℕ) {S S' : ℝ} (hS : 0 ≤ S) (hS' : 0 ≤ S') :
    (k : ℝ) + S / (1 + S) < k' + S' / (1 + S') ↔ k < k' ∨ (k = k' ∧ S < S') := by
  have h1 := lexFrac_lt_one hS
  have h1' := lexFrac_lt_one hS'
  have h0 := lexFrac_nonneg hS
  have h0' := lexFrac_nonneg hS'
  rcases lt_trichotomy k k' with hk | rfl | hk
  · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hk
    exact ⟨fun _ => Or.inl hk, fun _ => by linarith⟩
  · simp only [lt_irrefl, true_and, false_or, add_lt_add_iff_left]
    exact lexFrac_lt_iff hS hS'
  · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast hk
    refine ⟨fun h => by linarith, fun h => ?_⟩
    rcases h with h | ⟨rfl, -⟩
    · exact absurd hk (lt_asymm h)
    · exact absurd hk (lt_irrefl _)

/-- the lexicographic power orders the profiles as the pairs `(k, S)` (`lexOrder_lt_iff`).

* `m`, `m'`: the two profiles

The result: `lexPower m < lexPower m'` if and only if `lexOnes m < lexOnes m'`, or the two are
equal and `lexSquares m < lexSquares m'`. -/
private theorem lexPower_lt_iff (m m' : Multiset ℝ) :
    lexPower m < lexPower m' ↔
      lexOnes m < lexOnes m' ∨ (lexOnes m = lexOnes m' ∧ lexSquares m < lexSquares m') :=
  lexOrder_lt_iff _ _ (lexSquares_nonneg m) (lexSquares_nonneg m')

/-- a common entry does not change the order of two powers.

* `z`: the common entry
* `r`, `r'`: the two profiles without it

The result: `lexPower (z ::ₘ r) < lexPower (z ::ₘ r')` if and only if `lexPower r < lexPower r'`. -/
private theorem lexPower_cons_lt_iff (z : ℝ) (r r' : Multiset ℝ) :
    lexPower (z ::ₘ r) < lexPower (z ::ₘ r') ↔ lexPower r < lexPower r' := by
  rw [lexPower_lt_iff, lexPower_lt_iff, lexOnes_cons, lexOnes_cons, lexSquares_cons,
    lexSquares_cons]
  simp only [add_lt_add_iff_right, add_left_inj]

/-- an entry 0 changes neither `k` nor `S`.

* `m`: the profile

The result: `lexPower (0 ::ₘ m) = lexPower m`. -/
private theorem lexPower_zero_cons (m : Multiset ℝ) : lexPower (0 ::ₘ m) = lexPower m := by
  unfold lexPower
  rw [lexOnes_cons, lexSquares_cons]
  simp

/-- two lists on `[0, γ] ∪ {1}` within `δ ≤ 1 − γ` entry by entry have entries 1 at the same
places, and their sums `S` differ by at most `2 δ` per entry.

* `γ`: the upper end of the interval of entries other than 1
* `δ`: the bound on the distance of paired entries
* `hδ`: the hypothesis `δ ≤ 1 − γ`
* `xs`, `ys`: the two lists
* `h`: the hypothesis that `xs` and `ys` have the same length and paired entries differ by less than
  `δ`
* `hx`, `hy`: the hypotheses that the entries of `xs` and of `ys` lie in `[0, γ] ∪ {1}`

The result: the two lists, as multisets, have the same `lexOnes`, and their `lexSquares` differ
by at most `2 δ` times the length of `xs`. -/
private theorem lexNear {γ δ : ℝ} (hδ : δ ≤ 1 - γ) {xs ys : List ℝ}
    (h : List.Forall₂ (fun x y => |x - y| < δ) xs ys)
    (hx : ∀ x ∈ xs, x ∈ Set.Icc 0 γ ∪ {1}) (hy : ∀ y ∈ ys, y ∈ Set.Icc 0 γ ∪ {1}) :
    lexOnes (xs : Multiset ℝ) = lexOnes ys ∧
      |lexSquares (ys : Multiset ℝ) - lexSquares xs| ≤ 2 * δ * xs.length := by
  induction h with
  | nil => simp [lexSquares]
  | @cons x y xs ys hxy _ ih =>
    obtain ⟨ih1, ih2⟩ := ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))
      (fun a ha => hy a (List.mem_cons_of_mem _ ha))
    have hxV := hx x (List.mem_cons_self ..)
    have hyV := hy y (List.mem_cons_self ..)
    rw [← Multiset.cons_coe, ← Multiset.cons_coe, lexOnes_cons, lexOnes_cons, lexSquares_cons,
      lexSquares_cons, ih1, List.length_cons]
    rw [abs_lt] at hxy
    rw [abs_le] at ih2 ⊢
    push_cast
    rcases hxV with ⟨hx0, hxγ⟩ | hx1 <;> rcases hyV with ⟨hy0, hyγ⟩ | hy1
    · have hx1 : x ≠ 1 := fun h => by linarith
      have hy1 : y ≠ 1 := fun h => by linarith
      have hδ0 : 0 < δ := by linarith
      have e1 : y ^ 2 - x ^ 2 ≤ 2 * δ := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ δ - (y - x)) (by linarith : 0 ≤ y + x),
          mul_nonneg hδ0.le (by linarith : 0 ≤ 2 - (y + x))]
      have e2 : x ^ 2 - y ^ 2 ≤ 2 * δ := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ δ - (x - y)) (by linarith : 0 ≤ y + x),
          mul_nonneg hδ0.le (by linarith : 0 ≤ 2 - (y + x))]
      simp only [hx1, hy1, ite_false]
      refine ⟨by trivial, ?_, ?_⟩ <;> linarith
    · rw [Set.mem_singleton_iff] at hy1
      subst hy1
      exact absurd hxy.1 (by linarith)
    · rw [Set.mem_singleton_iff] at hx1
      subst hx1
      exact absurd hxy.2 (by linarith)
    · rw [Set.mem_singleton_iff] at hx1 hy1
      subst hx1 hy1
      have hδ0 : 0 < δ := by linarith [hxy.1]
      simp only [ite_true, add_zero]
      refine ⟨by trivial, ?_, ?_⟩ <;> linarith

section LexProof

variable {C : RoundGACObject ℝ}

/-- the realised power of `lexIP C` is `lexPower` of the profile.

* `C`: the capability, a Round capability object over ℝ
* `𝒟`: the Round domain
* `m`: the profile
* `v`: the power
* `h`: the hypothesis that the profile `m` with the power `v` is realised by `lexIP C` on `𝒟`
  (`IPAt`)

The result: `v = lexPower m`. -/
private theorem lexIPAt_eq {𝒟 : RoundDomain ℝ} {m : Multiset ℝ} {v : ℝ}
    (h : IPAt C (lexIP C) 𝒟 m v) : v = lexPower m := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, hh, s, -, hcap, hv⟩ := h
  rw [← hv, ← hcap]
  rfl

/-- the entries of a realised profile lie in `V₀` (`LemmaV3`).

* `C`: the capability, a Round capability object over ℝ
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain
* `I`: the individual power
* `m`: the profile
* `v`: the power
* `h`: the hypothesis that the profile `m` with the power `v` is realised by `I` on the Round domain
  (`IPAt`)
* `x`: an entry of `m`; the unnamed hypothesis after it says `x ∈ m`

The result: every entry of `m` lies in `gacValues C`, that is in `[0, γ_C] ∪ {1}`. -/
private theorem lexIPAt_mem (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    {I : RoundIPObject ℝ} {m : Multiset ℝ} {v : ℝ} (h : IPAt C I (roundDomain ℝ) m v) :
    ∀ x ∈ m, x ∈ gacValues C := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, hh, s, hM, rfl, -⟩ := h
  intro x hx
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
  exact LemmaV3 h2 h3 h4 h5 hM hg s

/-- under a sum form, a realised power is `F` of the sum of `f` over the profile.

* `C`: the capability, a Round capability object over ℝ
* `I`: the individual power
* `𝒟`: the Round domain
* `f`: the inner function of the sum form
* `F`: the outer function of the sum form
* `hsum`: the hypothesis that `I` has the sum form with `f` and `F` for `C` on `𝒟` (`IPSumForm`)
* `m`: the profile
* `v`: the power
* `h`: the hypothesis that the profile `m` with the power `v` is realised by `I` on `𝒟` (`IPAt`)

The result: `v = F (∑ f(x) over the entries x of m)`. -/
private theorem lexIPAt_sumForm {I : RoundIPObject ℝ} {𝒟 : RoundDomain ℝ} {f F : ℝ → ℝ}
    (hsum : IPSumForm C I 𝒟 f F) {m : Multiset ℝ} {v : ℝ} (h : IPAt C I 𝒟 m v) :
    v = F (m.map f).sum := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, hh, s, hM, rfl, rfl⟩ := h
  rw [hsum M πr hh s hM, capProfile, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  rfl

/-- **(I1a)**: the power is a function of the profile.

* `C`: the capability, a Round capability object over ℝ

The result: `lexIP C` satisfies (I1a) for `C` on the Round domain. -/
private theorem lexI1a : AxiomI1a C (lexIP C) (roundDomain ℝ) :=
  fun _ _ _ h h' => (lexIPAt_eq h).trans (lexIPAt_eq h').symm

/-- the monotone part of (I2a): raising an entry within `[0, γ_C]` raises `S`, raising it to 1
raises `k`.

* `C`: the capability, a Round capability object over ℝ
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain

The result: `lexIP C` is increasing for `C` on the Round domain (`IPIncreasing`). -/
private theorem lexIncreasing (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) : IPIncreasing C (lexIP C) (roundDomain ℝ) := by
  intro r x y v w hx hy hxy
  rw [lexIPAt_eq hx, lexIPAt_eq hy]
  have hx0 := (gacValues_bounds h3 (lexIPAt_mem h2 h3 h4 h5 hx x (Multiset.mem_cons_self x r))).1
  have hy1 := (gacValues_bounds h3 (lexIPAt_mem h2 h3 h4 h5 hy y (Multiset.mem_cons_self y r))).2
  have hx1 : x ≠ 1 := fun h => by linarith
  rw [lexPower_lt_iff, lexOnes_cons, lexOnes_cons, lexSquares_cons, lexSquares_cons]
  simp only [hx1, ite_false]
  by_cases hy : y = 1
  · left
    simp [hy]
  · right
    simp only [hy, ite_false, add_zero, true_and]
    nlinarith

/-- the continuous part of (I2a): for `δ ≤ 1 − γ_C` and `δ (2 n + 2) ≤ ε`, `n` the size of the
profile, `k` stays and `S` moves by at most `2 n δ < ε` (`lexNear`).

* `C`: the capability, a Round capability object over ℝ
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain
* `m`: the profile
* `v`: its power
* `hm`: the hypothesis that `m` with the power `v` is realised by `lexIP C` on the Round domain
* `ε`: the bound on the change of the power
* `hε`: the hypothesis `0 < ε`

The result: some `δ > 0` is such that every profile `m'` with a power `v'`, realised by `lexIP C`
and within `δ` of `m` (`NearProfile`), has `|v' − v| < ε`. -/
private theorem lexContinuous (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (m : Multiset ℝ) (v : ℝ)
    (hm : IPAt C (lexIP C) (roundDomain ℝ) m v) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m' : Multiset ℝ) (v' : ℝ), IPAt C (lexIP C) (roundDomain ℝ) m' v' →
      NearProfile δ m m' → |v' - v| < ε := by
  have hγ1 := gacGap_lt_one h3 (C := C)
  have hN : (0 : ℝ) ≤ Multiset.card m := Nat.cast_nonneg _
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 - gacGap C ∧
      δ * (2 * Multiset.card m + 2) ≤ ε :=
    ⟨min (1 - gacGap C) (ε / (2 * Multiset.card m + 2)), lt_min (by linarith) (by positivity),
      min_le_left _ _, (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  refine ⟨δ, hδ0, ?_⟩
  rintro m' v' hm' ⟨xs, ys, rfl, rfl, hnear⟩
  rw [Multiset.coe_card] at hδ2
  obtain ⟨hk, hS⟩ := lexNear hδ1 hnear
    (fun x hx => lexIPAt_mem h2 h3 h4 h5 hm x (Multiset.mem_coe.2 hx))
    (fun y hy => lexIPAt_mem h2 h3 h4 h5 hm' y (Multiset.mem_coe.2 hy))
  rw [lexIPAt_eq hm, lexIPAt_eq hm']
  unfold lexPower
  rw [hk, add_sub_add_left_eq_sub]
  refine (lexFrac_abs_sub_le (lexSquares_nonneg _) (lexSquares_nonneg _)).trans_lt
    (hS.trans_lt ?_)
  linarith

/-- **(I2a)**.

* `C`: the capability, a Round capability object over ℝ
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain

The result: `lexIP C` satisfies (I2a) for `C` on the Round domain. -/
private theorem lexI2a (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) : AxiomI2a C (lexIP C) (roundDomain ℝ) :=
  ⟨lexIncreasing h2 h3 h4 h5, lexContinuous h2 h3 h4 h5⟩

/-- **(I3a)**, for profiles of any sizes (`lexPower_cons_lt_iff`).

* `C`: the capability, a Round capability object over ℝ

The result: `lexIP C` satisfies (I3a) for `C` on the Round domain. -/
private theorem lexI3a : AxiomI3a C (lexIP C) (roundDomain ℝ) := by
  intro r₁ r₂ z z' v₁ v₂ v₁' v₂' _ h1 h2 h1' h2'
  rw [lexIPAt_eq h1, lexIPAt_eq h2, lexIPAt_eq h1', lexIPAt_eq h2', lexPower_cons_lt_iff,
    lexPower_cons_lt_iff]

/-- **(I4a)**: the old goals keep their capabilities (`GACSim.addGoal`), and the new one adds an
entry 0.

* `C`: the capability, a Round capability object over ℝ
* `h2`, `h3`, `h4`: the hypotheses that `C` satisfies (C2a), (C3) and (C4a) on the Round domain

The result: `lexIP C` satisfies (I4a) for `C` on the Round domain. -/
private theorem lexI4a (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) : AxiomI4a C (lexIP C) (roundDomain ℝ) := by
  intro n St Ar Ah Γ M πr h t σ s hM hD h0
  have hW : (M.addGoal h t σ).WF := hD
  have hσ : M.toRoundForm.IsJoint σ := hW.cond_joint h none (by simp [RoundModel.addGoal])
  show lexPower (capProfile C (M.addGoal h t σ) πr h s) = lexPower (capProfile C M πr h s)
  have hcap : capProfile C (M.addGoal h t σ) πr h s = 0 ::ₘ capProfile C M πr h s := by
    have hg : (M.addGoal h t σ).goals h = (M.goals h).map some ++ [none] := by
      simp [RoundModel.addGoal]
    rw [capProfile, capProfile, hg, List.map_append, List.map_map, List.map_singleton, h0,
      Multiset.cons_coe]
    refine Multiset.coe_eq_coe.2 ((List.perm_append_singleton _ _).trans (List.Perm.cons _ ?_))
    exact (List.map_congr_left fun g hg' => GACSim.addGoal h2 h3 h4 hM h t hσ hg' s).symm ▸
      List.Perm.refl _
  rw [hcap, lexPower_zero_cons]

/-- **(I5a)**: entries are at most 1; a transfer that ends at 1 raises `k`, any other keeps `k`
and raises `S`.

* `C`: the capability, a Round capability object over ℝ
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain

The result: `lexIP C` satisfies (I5a) for `C` on the Round domain. -/
private theorem lexI5a (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) :
    AxiomI5a C (lexIP C) (roundDomain ℝ) := by
  intro r x y δ v₁ v₂ hxy hδ h1 h1'
  rw [lexIPAt_eq h1, lexIPAt_eq h1']
  have hyd1 := (gacValues_bounds h3 (lexIPAt_mem h2 h3 h4 h5 h1' (y + δ)
    (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))).2
  have hx : x ≠ 1 := fun h => by linarith
  have hy : y ≠ 1 := fun h => by linarith
  have hxd : x - δ ≠ 1 := fun h => by linarith
  rw [lexPower_lt_iff, lexOnes_cons, lexOnes_cons, lexOnes_cons, lexOnes_cons, lexSquares_cons,
    lexSquares_cons, lexSquares_cons, lexSquares_cons]
  simp only [hx, hy, hxd, ite_false, add_zero]
  by_cases hyd : y + δ = 1
  · left
    simp [hyd]
  · right
    simp only [hyd, ite_false, add_zero, true_and]
    nlinarith

/-- **(I6a)**, as for every individual power (`FindingI6aEmpty`).

* `C`: the capability, a Round capability object over ℝ
* `h3`: the hypothesis that `C` satisfies (C3) on the Round domain

The result: `lexIP C` satisfies (I6a) for `C` on the Round domain. -/
private theorem lexI6a (h3 : AxiomC3 C (roundDomain ℝ)) : AxiomI6a C (lexIP C) (roundDomain ℝ) :=
  FindingI6aEmpty ℝ (roundDomain ℝ) C (lexIP C) (fun _ _ _ _ _ _ hM => hM)
    ((ReadingRelationsC ℝ (roundDomain ℝ) C).2.2.2.1 h3)

/-- **not separable**: `{1, 1}` has the power 2, `{1, γ_C, …, γ_C}` with `n` entries `γ_C` a
power below 2 (`LemmaV4` realises both), so a sum form would give `n f(γ_C) < f(1)` for every
`n`.

* `C`: the capability, a Round capability object over ℝ
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain

The result: `lexIP C` does not have the separable form for `C` on the Round domain. -/
private theorem lexNotSeparable (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) : ¬ IPSeparable C (lexIP C) (roundDomain ℝ) := by
  rintro ⟨f, F, -, hf, hf0, -, hF, hsum⟩
  have hγ0 := gacGap_pos h2 h3 h5 (C := C)
  have hγ1 := gacGap_lt_one h3 (C := C)
  have hfγ : 0 < f (gacGap C) :=
    hf0 ▸ hf ⟨le_rfl, zero_le_one⟩ ⟨hγ0.le, hγ1.le⟩ hγ0
  have hf1 : 0 < f 1 := hf0 ▸ hf ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt (f 1 / f (gacGap C))
  rw [div_lt_iff₀ hfγ] at hn
  have hV := (LemmaV4 h2 h3 h4 h5 (lexIP C)).1
  obtain ⟨v, hv⟩ := hV {1} fun x hx => by
    rw [Multiset.mem_singleton.1 hx]
    exact one_mem_gacValues
  obtain ⟨w, hw⟩ := hV (Multiset.replicate n (gacGap C)) fun x hx => by
    rw [Multiset.eq_of_mem_replicate hx]
    exact Or.inl ⟨hγ0.le, le_rfl⟩
  have p1 : lexPower (1 ::ₘ {1}) = 2 := by
    unfold lexPower
    rw [← Multiset.cons_zero, lexOnes_cons, lexOnes_cons, lexSquares_cons, lexSquares_cons]
    simp [lexOnes, lexSquares]
  have p2 : lexPower (1 ::ₘ Multiset.replicate n (gacGap C)) < 2 := by
    have hk : lexOnes (1 ::ₘ Multiset.replicate n (gacGap C)) = 1 := by
      rw [lexOnes_cons]
      simp [lexOnes, Multiset.count_replicate, ne_of_lt hγ1]
    have := lexFrac_lt_one (lexSquares_nonneg (1 ::ₘ Multiset.replicate n (gacGap C)))
    unfold lexPower
    rw [hk]
    push_cast
    linarith
  have s1 : ((1 ::ₘ ({1} : Multiset ℝ)).map f).sum = 2 * f 1 := by
    simp
    ring
  have s2 : ((1 ::ₘ Multiset.replicate n (gacGap C)).map f).sum = f 1 + n * f (gacGap C) := by
    simp [Multiset.map_replicate]
  have hlt : F (f 1 + n * f (gacGap C)) < F (2 * f 1) := by
    rw [← s1, ← s2, ← lexIPAt_sumForm hsum hv, ← lexIPAt_sumForm hsum hw, lexIPAt_eq hv,
      lexIPAt_eq hw, p1]
    exact p2
  have := (hF.lt_iff_lt (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity))).1 hlt
  linarith

end LexProof

/-- **The lexicographic power refutes the first part of Proposition 2 on the Round domain**
(step T2; `notes/phase-a-gac-ip.md`, Section 4) [proved]: for every capability `C` with (C1a)
to (C6a) on the Round domain, `lexIP C` satisfies (I1a) to (I6a) and is not separable.

The capabilities that occur are `V₀ = [0, γ_C] ∪ {1}` with `0 < γ_C < 1` (`LemmaV1`, `LemmaV3`),
and the realised profiles are the multisets `{1} + m` with `m` on `V₀` (`LemmaV4`).  (I1a): the
power is a function of the profile.  (I2a): raising an entry within `[0, γ_C]` raises `S`;
raising it to 1 raises `k` by 1 and changes `S / (1 + S) ∈ [0, 1)` by less than 1; two realised
profiles within `δ < 1 − γ_C` (`NearProfile`) pair entries 1 with entries 1, so `k` stays and `S`
moves little.  (I3a): the powers are ordered as the pairs `(k, S)`, and replacing a common entry
adds the same to both `k` or to both `S`.  (I4a): the old goals keep their capabilities under
`addGoal` (`GACSim.addGoal`), and an entry 0 changes neither `k` nor `S`.  (I5a): a transfer
within `[0, γ_C]` raises `S` (`x²` is strictly convex), one that ends at 1 raises `k`, and no
other stays in `V₀`.  (I6a): holds for every individual power (`FindingI6aEmpty`).  Not
separable: the profile `{1, 1}` has the power 2 and `{1, γ_C, …, γ_C}`, with `n` entries `γ_C`, a
power below 2, so a separable form would give `n f(γ_C) < f(1)` for every `n`, against
`f(γ_C) > f(0) = 0`.  (I3b) holds too; it is not stated here.  (C1a) and (C6a) are not used.

The hypotheses hold for the EMPO paper's capability (`PaperCSatisfies`); with it and the three
statements that `FirstTheoremIP` assumes (true by the checks of 14 December 2026, not proved in
Lean), `FirstTheoremIP` is false.  `lexIP` fails (I7-S), so it does not refute
`FirstTheoremIP7S`.

* `C`: a Round capability object over ℝ, bound by the statement; the unnamed hypotheses after it
  are (C1a), (C2a), (C3), (C4a), (C5a) and (C6a) for `C` on the Round domain, in this order

The result is the conjunction of (I1a) to (I6a) for `lexIP C` and of `¬ IPSeparable`. -/
theorem FindingIPLexCounter :
    ∀ C : RoundGACObject ℝ,
      AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
      AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
      AxiomI1a C (lexIP C) (roundDomain ℝ) ∧ AxiomI2a C (lexIP C) (roundDomain ℝ) ∧
      AxiomI3a C (lexIP C) (roundDomain ℝ) ∧ AxiomI4a C (lexIP C) (roundDomain ℝ) ∧
      AxiomI5a C (lexIP C) (roundDomain ℝ) ∧ AxiomI6a C (lexIP C) (roundDomain ℝ) ∧
      ¬ IPSeparable C (lexIP C) (roundDomain ℝ) := by
  intro C _ h2 h3 h4 h5 _
  exact ⟨lexI1a, lexI2a h2 h3 h4 h5, lexI3a, lexI4a h2 h3 h4, lexI5a h2 h3 h4 h5, lexI6a h3,
    lexNotSeparable h2 h3 h4 h5⟩

/-! ### Step T4: a counterexample to the second part of `FirstTheoremIP4S` (Section 5.2) -/

/-- **the exponent `k` of the counterexample**: an integer `k > max(1, γ / (1 − γ))`, here
`⌊γ / (1 − γ)⌋₊ + 2`.

* `γ`: the capability gap `γ_C`, a real number in `(0, 1)` where it is used

The result is the natural number `⌊γ / (1 − γ)⌋₊ + 2`. -/
noncomputable def convexCounterExp (γ : ℝ) : ℕ := ⌊γ / (1 - γ)⌋₊ + 2

/-- **the inner function of the counterexample**: `φ x = (x / γ)ᵏ / 2` up to `γ`, with
`k = convexCounterExp γ`, and affine from `1/2` at `γ` to `1` at `1` above it.  For `0 < γ < 1`
it is continuous and strictly increasing on `[0, 1]`, with `φ 0 = 0` and `φ 1 = 1`, and strictly
convex on `[0, γ]`; its slope at `γ` from the left, `k / (2 γ)`, exceeds the slope
`1 / (2 (1 − γ))` of its affine part, so it is not convex on `[0, 1]` [by hand].

* `γ`: the capability gap `γ_C`, the point where the two pieces meet
* `x`: the argument, a capability

The result is `(x / γ)ᵏ / 2` if `x ≤ γ`, with `k = convexCounterExp γ`, and
`(1 + (x − γ) / (1 − γ)) / 2` otherwise. -/
noncomputable def convexCounterInner (γ x : ℝ) : ℝ :=
  if x ≤ γ then (x / γ) ^ convexCounterExp γ / 2 else (1 + (x - γ) / (1 - γ)) / 2

/-- **the counterexample** of `notes/phase-a-gac-ip.md`, Section 5.2: `log₂ ∑_g φ(C^g)` with
`φ = convexCounterInner γ_C` (`gacGap`).

* `C`: the capability, a Round capability object over ℝ

The result is the Round individual power `ldSumIP C φ`, `log₂` of the sum of
`φ = convexCounterInner (gacGap C)` over the profile. -/
noncomputable def convexCounterIP (C : RoundGACObject ℝ) : RoundIPObject ℝ :=
  ldSumIP C (convexCounterInner (gacGap C))

/-! #### The proof of `FindingIP4SConvexCounter`

Properties of `φ = convexCounterInner γ` (continuity, strict monotonicity, its values at `0`, `γ`
and `1`, a transfer within `[0, γ]`, and a chord at `γ` steeper than its affine part), and of the
realised profiles of `convexCounterIP C` (`convexCounter_ipAt`). -/

section ConvexCounterProof

open Set

variable {γ : ℝ}

/-- the exponent `k` is at least 2.

* `γ`: the real number

The result: `2 ≤ convexCounterExp γ`. -/
private theorem convexCounterExp_two_le (γ : ℝ) : 2 ≤ convexCounterExp γ := by
  unfold convexCounterExp
  omega

/-- `k (1 − γ) > γ`, that is `k > γ / (1 − γ)`.

* `γ`: the real number
* `hγ1`: the hypothesis `γ < 1`

The result: `γ < convexCounterExp γ · (1 − γ)`. -/
private theorem convexCounterExp_gt (hγ1 : γ < 1) : γ < (convexCounterExp γ : ℝ) * (1 - γ) := by
  have h1 : 0 < 1 - γ := by linarith
  have h2 : γ / (1 - γ) < (convexCounterExp γ : ℝ) := by
    have := Nat.lt_floor_add_one (γ / (1 - γ))
    unfold convexCounterExp
    push_cast
    linarith
  rwa [div_lt_iff₀ h1] at h2

/-- `φ x = (x / γ)ᵏ / 2` for `x ≤ γ`.

* `γ`: the point where the two pieces meet
* `x`: the argument
* `hx`: the hypothesis `x ≤ γ`

The result: `convexCounterInner γ x = (x / γ) ^ convexCounterExp γ / 2`. -/
private theorem convexCounterInner_of_le {x : ℝ} (hx : x ≤ γ) :
    convexCounterInner γ x = (x / γ) ^ convexCounterExp γ / 2 :=
  ite_eq_left hx

/-- `φ x = (1 + (x − γ) / (1 − γ)) / 2` for `x > γ`.

* `γ`: the point where the two pieces meet
* `x`: the argument
* `hx`: the hypothesis `γ < x`

The result: `convexCounterInner γ x = (1 + (x − γ) / (1 − γ)) / 2`. -/
private theorem convexCounterInner_of_gt {x : ℝ} (hx : γ < x) :
    convexCounterInner γ x = (1 + (x - γ) / (1 - γ)) / 2 :=
  ite_eq_right (not_le.2 hx)

/-- `φ 0 = 0`.

* `γ`: the point where the two pieces meet
* `hγ0`: the hypothesis `0 < γ`

The result: `convexCounterInner γ 0 = 0`. -/
private theorem convexCounterInner_zero (hγ0 : 0 < γ) : convexCounterInner γ 0 = 0 := by
  have hk : convexCounterExp γ ≠ 0 := by have := convexCounterExp_two_le γ; omega
  rw [convexCounterInner_of_le hγ0.le, zero_div, zero_pow hk, zero_div]

/-- `φ γ = 1/2`.

* `γ`: the point where the two pieces meet
* `hγ0`: the hypothesis `0 < γ`

The result: `convexCounterInner γ γ = 1 / 2`. -/
private theorem convexCounterInner_gap (hγ0 : 0 < γ) : convexCounterInner γ γ = 1 / 2 := by
  rw [convexCounterInner_of_le le_rfl, div_self hγ0.ne', one_pow]

/-- `φ 1 = 1`.

* `γ`: the point where the two pieces meet
* `hγ1`: the hypothesis `γ < 1`

The result: `convexCounterInner γ 1 = 1`. -/
private theorem convexCounterInner_one (hγ1 : γ < 1) : convexCounterInner γ 1 = 1 := by
  rw [convexCounterInner_of_gt hγ1, div_self (sub_ne_zero.2 hγ1.ne')]
  norm_num

/-- `φ` is continuous: the two pieces agree at `γ`.

* `γ`: the point where the two pieces meet
* `hγ0`: the hypothesis `0 < γ`

The result: `convexCounterInner γ` is continuous. -/
private theorem convexCounterInner_continuous (hγ0 : 0 < γ) :
    Continuous (convexCounterInner γ) := by
  show Continuous fun x => if x ≤ γ then (x / γ) ^ convexCounterExp γ / 2
    else (1 + (x - γ) / (1 - γ)) / 2
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
  intro x hx
  rw [hx, div_self hγ0.ne', one_pow, sub_self, zero_div, add_zero]

/-- `φ` is strictly increasing on `[0, 1]`.

* `γ`: the point where the two pieces meet
* `hγ0`, `hγ1`: the hypotheses `0 < γ` and `γ < 1`

The result: `convexCounterInner γ` is strictly increasing on `[0, 1]`. -/
private theorem convexCounterInner_strictMonoOn (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    StrictMonoOn (convexCounterInner γ) (Icc 0 1) := by
  intro x hx y hy hxy
  have h1 : 0 < 1 - γ := by linarith
  have hk : convexCounterExp γ ≠ 0 := by have := convexCounterExp_two_le γ; omega
  rcases le_or_gt y γ with hyγ | hyγ
  · rw [convexCounterInner_of_le (hxy.le.trans hyγ), convexCounterInner_of_le hyγ]
    have : (x / γ) ^ convexCounterExp γ < (y / γ) ^ convexCounterExp γ :=
      pow_lt_pow_left₀ (div_lt_div_of_pos_right hxy hγ0) (div_nonneg hx.1 hγ0.le) hk
    linarith
  · rw [convexCounterInner_of_gt hyγ]
    rcases le_or_gt x γ with hxγ | hxγ
    · rw [convexCounterInner_of_le hxγ]
      have : (x / γ) ^ convexCounterExp γ ≤ 1 :=
        pow_le_one₀ (div_nonneg hx.1 hγ0.le) ((div_le_one hγ0).2 hxγ)
      have : 0 < (y - γ) / (1 - γ) := div_pos (by linarith) h1
      linarith
    · rw [convexCounterInner_of_gt hxγ]
      have : (x - γ) / (1 - γ) < (y - γ) / (1 - γ) := div_lt_div_of_pos_right (by linarith) h1
      linarith

/-- `φ ≥ 0` on `[0, 1]`.

* `γ`: the point where the two pieces meet
* `hγ0`, `hγ1`: the hypotheses `0 < γ` and `γ < 1`
* `x`: the argument
* `hx`: the hypothesis `x ∈ [0, 1]`

The result: `0 ≤ convexCounterInner γ x`. -/
private theorem convexCounterInner_nonneg (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : ℝ}
    (hx : x ∈ Icc 0 1) : 0 ≤ convexCounterInner γ x := by
  have := (convexCounterInner_strictMonoOn hγ0 hγ1).monotoneOn (left_mem_Icc.2 zero_le_one) hx
    hx.1
  rwa [convexCounterInner_zero hγ0] at this

/-- `φ ≤ 1/2` on `[0, γ]`.

* `γ`: the point where the two pieces meet
* `hγ0`, `hγ1`: the hypotheses `0 < γ` and `γ < 1`
* `x`: the argument
* `hx`: the hypothesis `x ∈ [0, γ]`

The result: `convexCounterInner γ x ≤ 1 / 2`. -/
private theorem convexCounterInner_le_half (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : ℝ}
    (hx : x ∈ Icc 0 γ) : convexCounterInner γ x ≤ 1 / 2 := by
  rw [← convexCounterInner_gap hγ0]
  exact (convexCounterInner_strictMonoOn hγ0 hγ1).monotoneOn ⟨hx.1, hx.2.trans hγ1.le⟩
    ⟨hγ0.le, hγ1.le⟩ hx.2

/-- **a transfer within `[0, ∞)` raises `∑ xᵏ`** for `k ≥ 2` (strict convexity).

* `k`: the exponent
* `hk`: the hypothesis `2 ≤ k`
* `a`, `b`: the two numbers, `a` the smaller
* `d`: the amount transferred from `a` to `b`
* `had`: the hypothesis `0 ≤ a − d`
* `hab`: the hypothesis `a < b`
* `hd`: the hypothesis `0 < d`

The result: `aᵏ + bᵏ < (a − d)ᵏ + (b + d)ᵏ`. -/
private theorem convexCounter_pow_transfer {k : ℕ} (hk : 2 ≤ k) {a b d : ℝ} (had : 0 ≤ a - d)
    (hab : a < b) (hd : 0 < d) : a ^ k + b ^ k < (a - d) ^ k + (b + d) ^ k := by
  have hc := strictConvexOn_pow hk
  have h1 := hc.slope_strict_mono_adjacent (x := a - d) (y := a) (z := b) (mem_Ici.2 had)
    (mem_Ici.2 (by linarith)) (by linarith) hab
  have h2 := hc.slope_strict_mono_adjacent (x := a) (y := b) (z := b + d)
    (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hab (by linarith)
  rw [sub_sub_cancel] at h1
  rw [add_sub_cancel_left] at h2
  have h3 := (div_lt_div_iff_of_pos_right hd).1 (h1.trans h2)
  linarith

/-- **a transfer within `[0, γ]` raises `φ x + φ y`**.

* `γ`: the point where the two pieces meet
* `hγ0`: the hypothesis `0 < γ`
* `x`, `y`: the two capabilities, `x` the smaller
* `δ`: the amount transferred from `x` to `y`
* `hxd`: the hypothesis `0 ≤ x − δ`
* `hxy`: the hypothesis `x < y`
* `hδ`: the hypothesis `0 < δ`
* `hyd`: the hypothesis `y + δ ≤ γ`

The result: `φ x + φ y < φ (x − δ) + φ (y + δ)` for `φ = convexCounterInner γ`. -/
private theorem convexCounterInner_transfer (hγ0 : 0 < γ) {x y δ : ℝ} (hxd : 0 ≤ x - δ)
    (hxy : x < y) (hδ : 0 < δ) (hyd : y + δ ≤ γ) :
    convexCounterInner γ x + convexCounterInner γ y <
      convexCounterInner γ (x - δ) + convexCounterInner γ (y + δ) := by
  rw [convexCounterInner_of_le (by linarith), convexCounterInner_of_le (by linarith),
    convexCounterInner_of_le (by linarith), convexCounterInner_of_le hyd, sub_div, add_div]
  have := convexCounter_pow_transfer (convexCounterExp_two_le γ) (a := x / γ) (b := y / γ)
    (d := δ / γ) (by rw [← sub_div]; exact div_nonneg hxd hγ0.le)
    (div_lt_div_of_pos_right hxy hγ0) (div_pos hδ hγ0)
  linarith

/-- **the left slope of `φ` at `γ` exceeds the slope of its affine part**: some `t ∈ [0, γ)` has
`(φ γ − φ t) (1 − γ) > (φ 1 − φ γ) (γ − t)`; here `t = γ / (1 + a)`, `a = (k (1 − γ) − γ) / k`,
by Bernoulli's inequality `(1 + a)ᵏ ≥ 1 + k a`.

* `γ`: the point where the two pieces meet
* `hγ0`, `hγ1`: the hypotheses `0 < γ` and `γ < 1`

The result: some `t` with `0 ≤ t < γ` has `(γ − t) / 2 < (1/2 − (t / γ)ᵏ / 2) (1 − γ)`, with
`k = convexCounterExp γ`. -/
private theorem convexCounter_slope (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t < γ ∧
      1 / 2 * (γ - t) < (1 / 2 - (t / γ) ^ convexCounterExp γ / 2) * (1 - γ) := by
  obtain ⟨k, hk⟩ : ∃ k, k = convexCounterExp γ := ⟨_, rfl⟩
  rw [← hk]
  have hk2 : (2 : ℝ) ≤ k := by rw [hk]; exact_mod_cast convexCounterExp_two_le γ
  have hkγ : γ < (k : ℝ) * (1 - γ) := hk ▸ convexCounterExp_gt hγ1
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = k * (1 - γ) - γ := ⟨_, rfl⟩
  have hD : 0 < D := by rw [hDdef]; linarith
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = D / k := ⟨_, rfl⟩
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have ha : 0 < a := by rw [hadef]; exact div_pos hD (by linarith)
  have hka : (k : ℝ) * a = D := by rw [hadef]; field_simp
  have hP : 1 + D ≤ (1 + a) ^ k := by
    have := one_add_mul_le_pow (a := a) (by linarith) k
    rwa [hka] at this
  obtain ⟨P, hPdef⟩ : ∃ P, P = (1 + a) ^ k := ⟨_, rfl⟩
  rw [← hPdef] at hP
  have hP0 : 0 < P := by linarith
  have ha1 : 1 + a ≠ 0 := by positivity
  refine ⟨γ / (1 + a), by positivity, ?_, ?_⟩
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · have e1 : γ / (1 + a) / γ = 1 / (1 + a) := by field_simp
    have e2 : γ - γ / (1 + a) = γ * a / (1 + a) := by field_simp; ring
    rw [e1, e2, one_div_pow, ← hPdef]
    have h3 : 1 / P ≤ 1 / (1 + D) := one_div_le_one_div_of_le (by linarith) hP
    have key : (1 - γ) * D * (1 + a) - γ * a * (1 + D) = 2 * (1 - γ) * D * a := by
      linear_combination (-(1 - γ)) * hka - a * hDdef
    have h4 : γ * a / (1 + a) < (1 - γ) * D / (1 + D) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_pos (mul_pos hD ha) (sub_pos.2 hγ1)]
    have h5 : (1 - γ) * D / (1 + D) = (1 - γ) * (1 - 1 / (1 + D)) := by
      have : 1 + D ≠ 0 := by positivity
      field_simp
      ring
    have h6 : (1 - γ) * (1 - 1 / (1 + D)) ≤ (1 - γ) * (1 - 1 / P) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

variable {C : RoundGACObject ℝ}

/-- the sum form of the counterexample, with `f = φ` and `F = log₂`.

* `C`: the capability, a Round capability object over ℝ
* `𝒟`: the Round domain

The result: `convexCounterIP C` has the sum form for `C` on `𝒟` (`IPSumForm`), with the inner
function `convexCounterInner (gacGap C)` and the outer function `log₂`. -/
private theorem convexCounterIP_sumForm (C : RoundGACObject ℝ) (𝒟 : RoundDomain ℝ) :
    IPSumForm C (convexCounterIP C) 𝒟 (convexCounterInner (gacGap C)) (Real.logb 2) :=
  fun _ _ _ _ _ => rfl

/-- **the realised profiles of the counterexample**: their entries lie in `V₀`, the sum of `φ`
over them is at least `φ 1 = 1` (`LemmaV4`), and the power is `log₂` of this sum.

* `C`: the capability, a Round capability object over ℝ
* `h2`, `h3`, `h4`, `h5`: the hypotheses that `C` satisfies (C2a), (C3), (C4a) and (C5a) on the
  Round domain
* `m`: the profile
* `v`: the power
* `hmv`: the hypothesis that `m` with the power `v` is realised by `convexCounterIP C` on the Round
  domain (`IPAt`)

The result: the entries of `m` lie in `gacValues C`, the sum `X` of `φ` over `m` is at least 1,
and `v = log₂ X`, with `φ = convexCounterInner (gacGap C)`. -/
private theorem convexCounter_ipAt (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) {m : Multiset ℝ} {v : ℝ}
    (hmv : IPAt C (convexCounterIP C) (roundDomain ℝ) m v) :
    (∀ x ∈ m, x ∈ gacValues C) ∧ 1 ≤ (m.map (convexCounterInner (gacGap C))).sum ∧
      v = Real.logb 2 (m.map (convexCounterInner (gacGap C))).sum := by
  have hγ0 := gacGap_pos h2 h3 h5
  have hγ1 := gacGap_lt_one h3
  refine ⟨?_, ?_, IPSumForm.ipAt (@convexCounterIP_sumForm C _) hmv⟩ <;>
    obtain ⟨m', rfl, hV⟩ := (LemmaV4 h2 h3 h4 h5 _).2 m v hmv
  · intro x hx
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact one_mem_gacValues
    · exact hV x hx
  · rw [Multiset.map_cons, Multiset.sum_cons, convexCounterInner_one hγ1]
    have : 0 ≤ (m'.map (convexCounterInner (gacGap C))).sum := Multiset.sum_nonneg fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact convexCounterInner_nonneg hγ0 hγ1 (gacValues_bounds h3 (hV x hx))
    linarith

/-- a value of `V₀` below 1 lies in `[0, γ_C]`.

* `C`: the capability, a Round capability object over ℝ
* `x`: the value
* `hx`: the hypothesis `x ∈ gacValues C`
* `h1`: the hypothesis `x < 1`

The result: `x ∈ [0, gacGap C]`. -/
private theorem convexCounter_mem_Icc {x : ℝ} (hx : x ∈ gacValues C) (h1 : x < 1) :
    x ∈ Icc 0 (gacGap C) :=
  hx.resolve_right (ne_of_lt h1)

/-- sums of `f` over two lists that are within `δ` entry by entry, on a set where `f` moves by
less than `η` within `δ`, differ by at most `η` times the length.

* `f`: the function summed
* `s`: the set on which the entries lie
* `δ`: the bound on the distance of paired entries
* `η`: the bound on the change of `f`
* `hf`: the hypothesis that `f` moves by less than `η` between points of `s` within `δ`
* `xs`, `ys`: the two lists
* `hn`: the hypothesis that `xs` and `ys` have the same length and paired entries within `δ`
  (`NearList`)

The result: if the entries of `xs` and of `ys` lie in `s`, then
`|∑ f(ys) − ∑ f(xs)| ≤ length xs · η`. -/
private theorem convexCounter_sum_near {f : ℝ → ℝ} {s : Set ℝ} {δ η : ℝ}
    (hf : ∀ x ∈ s, ∀ y ∈ s, dist x y < δ → dist (f x) (f y) < η) {xs ys : List ℝ}
    (hn : NearList δ xs ys) :
    (∀ x ∈ xs, x ∈ s) → (∀ y ∈ ys, y ∈ s) →
      |(ys.map f).sum - (xs.map f).sum| ≤ xs.length * η := by
  induction hn with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    intro hxs hys
    have h1 := hf x (hxs x (List.mem_cons_self ..)) y (hys y (List.mem_cons_self ..))
      (by rw [Real.dist_eq]; exact hxy)
    have h2 := ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
      (fun z hz => hys z (List.mem_cons_of_mem _ hz))
    rw [Real.dist_eq, abs_sub_comm] at h1
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    calc |f y + (ys.map f).sum - (f x + (xs.map f).sum)|
        = |(f y - f x) + ((ys.map f).sum - (xs.map f).sum)| := by ring_nf
      _ ≤ |f y - f x| + |(ys.map f).sum - (xs.map f).sum| := abs_add_le _ _
      _ ≤ (xs.length + 1) * η := by linarith

/-- the profile at a state of a static model in `k` goals: the sum of `φ` is `k`.

* `C`: the capability, a Round capability object over ℝ
* `h2`, `h3`, `h5`: the hypotheses that `C` satisfies (C2a), (C3) and (C5a) on the Round domain
* `n`: the number of humans
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, and the goals
* `M`: the Round model
* `π`: the robot policy, a distribution over the robot's actions at each state
* `hM`: the hypothesis that `M` with `π` lies in the Round domain (`Adm`)
* `hst`: the hypothesis that `M` is static (`IsStatic`)
* `h`: the human
* `t`: the state

The result: the sum of `φ(C^g)` over the goals `g` of `h` at `t`, with
`φ = convexCounterInner (gacGap C)`, is the number of goals of `h` containing `t` (`goalCount`). -/
private theorem convexCounter_sum_static (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {n : ℕ}
    {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) (hst : M.IsStatic) (h : Fin n) (t : St) :
    ((M.goals h).map fun g => convexCounterInner (gacGap C) (C.val M π h g t)).sum =
      M.goalCount h t := by
  have hγ0 := gacGap_pos h2 h3 h5
  have hγ1 := gacGap_lt_one h3
  have e : ((M.goals h).map fun g => convexCounterInner (gacGap C) (C.val M π h g t)) =
      (M.goals h).map fun g => if M.target g t then 1 else 0 := by
    refine List.map_congr_left fun g hg => ?_
    cases ht : M.target g t
    · rw [gac_terminal h2 hM hg (hst t) ht, convexCounterInner_zero hγ0]
      rfl
    · rw [gac_target h3 hM hg ht, convexCounterInner_one hγ1]
      rfl
  rw [e, ← Multiset.sum_coe, coe_map_ite]
  simp [RoundModel.goalCount, Multiset.sum_replicate, Multiset.sum_nsmul]

end ConvexCounterProof

/-- **A counterexample to the second part of `FirstTheoremIP4S` on the Round domain** (step T4;
`notes/phase-a-gac-ip.md`, Section 5.2) [proved]: for every capability `C` with (C1a) to (C6a)
on the Round domain, `convexCounterIP C` has the separable form and satisfies (I1a) to (I5a) and
(I7-S), and `IPLogFormConvex` fails for it.

Write `γ = γ_C`, `k = convexCounterExp γ` and `φ = convexCounterInner γ`.  The separable form
holds with `f = φ` and `F = log₂`.  (I1a) to (I4a): `φ` is continuous and strictly increasing on
`[0, 1]` with `φ 0 = 0`, and every realised sum is at least `φ 1 = 1`.  (I7-S): a static component
in which the human lies in `k′` goals multiplies `∑ φ` by `k′` (`LemmaV5`), and
`log₂ (k′ X) = log₂ X + log₂ k′`.  (I5a): a transfer within `[0, γ]` raises `∑ φ` (`xᵏ` is
strictly convex), one that ends at 1 also (`φ x + φ y < 1`), and no other stays in `V₀`.  But
the realised profiles `{1, 1}` and `{1, x}`, `x ∈ [0, γ]`, force `λ = 1` and `φ′ = φ` on `[0, γ]`
for the `λ` and `φ′` of `IPLogFormConvex`, and a convex `φ′` with these values has
`φ′ 1 ≥ 1/2 + k (1 − γ) / (2 γ) > 1`, against `φ′ 1 = 1`.  For `paperC (1/4)`, `γ_C = 1/4`, `k = 2`
and `φ x = 8 x²` on `[0, 1/4]`.  (C1a) and (C6a) are not used.

In the proof the realised profiles are read off by `LemmaV4` (`convexCounter_ipAt`); the
continuity in (I2a) is the uniform continuity of `φ` on `[0, 1]`, (I4a) is `GACSim.addGoal`, and
in (I7-S) the profile of the static component is `k′` entries 1 and entries 0.  For the last
part, in place of the slope `k / (2 γ)` of `φ` at `γ` from the left, a limit, one chord serves:
at `t = γ / (1 + a)` with `a = (k (1 − γ) − γ) / k`, the slope of `φ` over `[t, γ]` exceeds
`1 / (2 (1 − γ))`, the slope of `φ′` over `[γ, 1]`, by Bernoulli's inequality
(`convexCounter_slope`), against the convexity of `φ′`.

So the hypotheses of `FirstTheoremIP4S` hold and the conclusion of its second part fails; with
`PaperCSatisfies` and `AdditiveOuter` (true, not proved in Lean), `FirstTheoremIP4S` is false.
`convexCounterIP C` satisfies `IPLogFormConvexRealised` (`φ` is strictly convex on `[0, γ]`), so
it does not refute `FirstTheoremIP4SRound`, the statement of ruling 98.

* `C`: a Round capability object over ℝ, bound by the statement; the unnamed hypotheses after it
  are (C1a), (C2a), (C3), (C4a), (C5a) and (C6a) for `C` on the Round domain, in this order

The result is the conjunction of `IPSeparable`, (I1a) to (I5a) and (I7-S) for
`convexCounterIP C`, and of `¬ IPLogFormConvex`. -/
theorem FindingIP4SConvexCounter :
    ∀ C : RoundGACObject ℝ,
      AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
      AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
      IPSeparable C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI1a C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI2a C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI3a C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI4a C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI5a C (convexCounterIP C) (roundDomain ℝ) ∧
      AxiomI7S (convexCounterIP C) (roundDomain ℝ) ∧
      ¬ IPLogFormConvex C (convexCounterIP C) (roundDomain ℝ) := by
  intro C _ h2 h3 h4 h5 _
  have hγ0 := gacGap_pos h2 h3 h5
  have hγ1 := gacGap_lt_one h3
  have hsum := @convexCounterIP_sumForm C (roundDomain ℝ)
  have hφc := convexCounterInner_continuous hγ0
  have hφm := convexCounterInner_strictMonoOn hγ0 hγ1
  have hreal := fun {m : Multiset ℝ} {v : ℝ} => convexCounter_ipAt h2 h3 h4 h5 (m := m) (v := v)
  refine ⟨⟨_, _, hφc.continuousOn, hφm, convexCounterInner_zero hγ0,
    Real.continuousOn_logb.mono fun x (hx : 0 < x) => hx.ne', Real.strictMonoOn_logb one_lt_two,
    hsum⟩, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- (I1a)
  · intro m v v' h₁ h₂
    rw [(hreal h₁).2.2, (hreal h₂).2.2]
  -- (I2a), monotone part
  · intro r x y v w hv hw hxy
    obtain ⟨hV₁, hS₁, rfl⟩ := hreal hv
    obtain ⟨hV₂, -, rfl⟩ := hreal hw
    have hx := gacValues_bounds h3 (hV₁ x (Multiset.mem_cons_self _ _))
    have hy := gacValues_bounds h3 (hV₂ y (Multiset.mem_cons_self _ _))
    have := hφm hx hy hxy
    rw [Multiset.map_cons, Multiset.sum_cons] at hS₁ ⊢
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)
  -- (I2a), continuous part
  · intro m v hmv ε hε
    obtain ⟨hV, hS, rfl⟩ := hreal hmv
    obtain ⟨η, hη, hlog⟩ := Metric.continuousAt_iff.1
      (Real.continuousAt_logb (b := 2) (by linarith : (m.map (convexCounterInner
        (gacGap C))).sum ≠ 0)) ε hε
    obtain ⟨δ, hδ, hφ⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hφc.continuousOn)
      (η / (Multiset.card m + 1)) (div_pos hη (by positivity))
    refine ⟨δ, hδ, fun m' v' hm'v' hnear => ?_⟩
    obtain ⟨hV', -, rfl⟩ := hreal hm'v'
    obtain ⟨xs, ys, rfl, rfl, hxy⟩ := hnear
    have hb := convexCounter_sum_near hφ hxy
      (fun x hx => gacValues_bounds h3 (hV x (Multiset.mem_coe.2 hx)))
      (fun y hy => gacValues_bounds h3 (hV' y (Multiset.mem_coe.2 hy)))
    simp only [Multiset.map_coe, Multiset.sum_coe, Multiset.coe_card] at hb hlog ⊢
    have hlt : |(ys.map (convexCounterInner (gacGap C))).sum -
        (xs.map (convexCounterInner (gacGap C))).sum| < η := by
      refine hb.trans_lt ?_
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      linarith
    have := hlog (by rw [Real.dist_eq]; exact hlt)
    rwa [Real.dist_eq] at this
  -- (I3a)
  · intro r₁ r₂ z z' v₁ v₂ v₁' v₂' _ h₁ h₂ h₁' h₂'
    obtain ⟨-, hS₁, rfl⟩ := hreal h₁
    obtain ⟨-, hS₂, rfl⟩ := hreal h₂
    obtain ⟨-, hS₁', rfl⟩ := hreal h₁'
    obtain ⟨-, hS₂', rfl⟩ := hreal h₂'
    simp only [Multiset.map_cons, Multiset.sum_cons] at hS₁ hS₂ hS₁' hS₂' ⊢
    rw [Real.logb_lt_logb_iff one_lt_two (by linarith) (by linarith),
      Real.logb_lt_logb_iff one_lt_two (by linarith) (by linarith)]
    constructor <;> intro h <;> linarith
  -- (I4a)
  · intro n St Ar Ah Γ M πr h t σ s hM hD h0
    have hmem : none ∈ (M.addGoal h t σ).goals h := by simp [RoundModel.addGoal]
    have hσ : M.toRoundForm.IsJoint σ := hD.cond_joint h none hmem
    have hg : (M.addGoal h t σ).goals h = (M.goals h).map some ++ [none] := by
      simp [RoundModel.addGoal]
    rw [hsum _ _ _ _ ⟨hD, hM.2⟩, hsum _ _ _ _ hM, hg, List.map_append, List.map_map,
      List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0,
      convexCounterInner_zero hγ0, add_zero]
    congr 2
    refine List.map_congr_left fun g hg => ?_
    simp only [Function.comp_apply]
    rw [GACSim.addGoal h2 h3 h4 hM h t hσ hg s]
  -- (I5a)
  · intro r x y δ v₁ v₂ hxy hδ h₁ h₂
    obtain ⟨hV₁, hS₁, rfl⟩ := hreal h₁
    obtain ⟨hV₂, -, rfl⟩ := hreal h₂
    have hx := hV₁ x (Multiset.mem_cons_self _ _)
    have hy := hV₁ y (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hxd := hV₂ (x - δ) (Multiset.mem_cons_self _ _)
    have hyd := hV₂ (y + δ) (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
    have hyb := gacValues_bounds h3 hy
    have hydb := gacValues_bounds h3 hyd
    have hx' := convexCounter_mem_Icc hx (by linarith)
    have hxd' := convexCounter_mem_Icc hxd (by linarith)
    have hy' := convexCounter_mem_Icc hy (by linarith)
    simp only [Multiset.map_cons, Multiset.sum_cons] at hS₁ ⊢
    suffices H : convexCounterInner (gacGap C) x + convexCounterInner (gacGap C) y <
        convexCounterInner (gacGap C) (x - δ) + convexCounterInner (gacGap C) (y + δ) by
      exact Real.logb_lt_logb one_lt_two (by linarith) (by linarith)
    rcases hyd with hyd | hyd
    · exact convexCounterInner_transfer hγ0 hxd'.1 hxy hδ hyd.2
    · rw [Set.mem_singleton_iff.1 hyd, convexCounterInner_one hγ1]
      have := hφm ⟨hx'.1, hx'.2.trans hγ1.le⟩ ⟨hy'.1, hy'.2.trans hγ1.le⟩ hxy
      have := convexCounterInner_le_half hγ0 hγ1 hy'
      have := convexCounterInner_nonneg hγ0 hγ1 ⟨hxd'.1, hxd'.2.trans hγ1.le⟩
      linarith
  -- (I7-S)
  · intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ h s₁ t₂ hA₁ hA₂ hst hD
    have hP : Adm (roundDomain ℝ) (M₁.prodStatic M₂) (RoundModel.staticPolicy π₁) :=
      ⟨hD, staticPolicy_isPolicy _ hA₁.2⟩
    have hk : 0 < M₂.goalCount h t₂ := by
      obtain ⟨g, hg, hgt⟩ := hA₂.1.coverage h t₂
      exact List.length_pos_of_mem (List.mem_filter.2 ⟨hg, hgt⟩)
    have hX := le_sum_capProfile h2 h3 h4 h5 hφm.monotoneOn (convexCounterInner_zero hγ0) hA₁ h
      s₁
    rw [convexCounterInner_one hγ1] at hX
    rw [hsum _ _ _ _ hP, hsum _ _ _ _ hA₁, hsum _ _ _ _ hA₂,
      convexCounter_sum_static h2 h3 h5 hA₂ hst h t₂, sum_goals_eq_capProfile,
      sum_goals_eq_capProfile, LemmaV5 h2 h3 h4 hA₁ hA₂.1]
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
      Multiset.map_replicate, Multiset.sum_replicate, convexCounterInner_zero hγ0, smul_zero,
      add_zero, nsmul_eq_mul]
    rw [Real.logb_mul (by exact_mod_cast hk.ne') (by linarith), add_comm]
  -- not `IPLogFormConvex`
  · rintro ⟨lam, ψ, hlam, -, hψm, hψ0, hψ1, hψconv, hψsum⟩
    have hval : ∀ x ∈ gacValues C, Real.logb 2 (1 + convexCounterInner (gacGap C) x) =
        lam * Real.logb 2 (1 + ψ x) := by
      intro x hx
      obtain ⟨v, hv⟩ := (LemmaV4 h2 h3 h4 h5 (convexCounterIP C)).1 {x}
        fun y hy => (Multiset.mem_singleton.1 hy) ▸ hx
      have e1 := hsum.ipAt hv
      have e2 := hψsum.ipAt hv
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton, convexCounterInner_one hγ1, hψ1] at e1 e2
      rw [← e1, ← e2]
    have hlam1 : lam = 1 := by
      have := hval 1 one_mem_gacValues
      rw [convexCounterInner_one hγ1, hψ1, show (1 : ℝ) + 1 = 2 by norm_num,
        Real.logb_self_eq_one one_lt_two] at this
      linarith
    have hagree : ∀ x ∈ Set.Icc 0 (gacGap C), ψ x = convexCounterInner (gacGap C) x := by
      intro x hx
      have hx1 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hγ1.le⟩
      have e := hval x (Or.inl hx)
      rw [hlam1, one_mul] at e
      have hψx : 0 ≤ ψ x := by
        have := hψm.monotoneOn (Set.left_mem_Icc.2 zero_le_one) hx1 hx.1
        rwa [hψ0] at this
      have hφx := convexCounterInner_nonneg hγ0 hγ1 hx1
      have := Real.logb_injOn_pos one_lt_two (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < 1 + _))
        (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < 1 + ψ x)) e
      linarith
    obtain ⟨t, ht0, htγ, hslope⟩ := convexCounter_slope hγ0 hγ1
    have hc := hψconv.convexOn.slope_mono_adjacent (x := t) (y := gacGap C) (z := 1)
      ⟨ht0, htγ.le.trans hγ1.le⟩ ⟨zero_le_one, le_rfl⟩ htγ hγ1
    rw [hagree t ⟨ht0, htγ.le⟩, hagree _ ⟨hγ0.le, le_rfl⟩, hψ1, convexCounterInner_gap hγ0,
      convexCounterInner_of_le htγ.le, div_le_div_iff₀ (by linarith) (by linarith)] at hc
    linarith

/-! ### Step T7: the hypotheses of `FirstTheoremIPZ` contradict each other (Section 7) -/

/-- the signature of the instance of `FindingIPZEmpty`: one mover (the human), no event types,
so that no model over it has a draw.

It has no parameters.  The result is the signature with one mover, no event types, one information
state and one action, every menu empty. -/
private abbrev ipzEmptySig : GameSig where
  M := Unit
  E := Empty
  B := Unit
  A := Unit
  kind := fun _ => Kind.player
  owner := fun e => e.elim
  menu := fun _ _ => []

/-- the world model of both components: one state, no draws.

It has no parameters.  The result is the world model over `ipzEmptySig` with the one state `()`,
no pre-event laws, landings or waiting laws, every move a waypoint, rank 0 and the importance the
zero distribution. -/
private def ipzEmptyWorld : WorldModel ipzEmptySig Unit ℝ where
  info := fun _ _ => ()
  pre := fun _ => FinDist.zero
  land := fun _ _ _ => FinDist.zero
  hold := fun m => m.e.elim
  wp := fun _ _ => true
  rank := fun _ => 0
  importance := FinDist.zero

/-- the record of a component: the human has the goals `0, …, n − 1`, each the reach goal of
every state, and is relevant where `rel` says.

* `n`: the number of goals of the human
* `rel`: the list of humans relevant at each state (`[()]` for relevant, `[]` for not)

The result is the record of the humans over `ipzEmptySig`: no human is owned, every human has the
listed goals `0, …, n − 1`, each the reach goal of every state with volume 1, and the weight
of the human is 1. -/
private def ipzEmptyRecord (n : ℕ) (rel : List Unit) :
    HumanModel ipzEmptySig (GoalSet ℕ ℕ Unit ℝ) ℕ Unit ℝ where
  own := fun _ => false
  relevant := fun _ => rel
  goals := fun _ => GoalSet.listed (List.range n) (fun _ _ => true) fun _ => 1
  cond := fun _ _ e _ => e.elim
  joint := fun e _ => e.elim
  weight := fun _ => 1

/-- the profile of a component (there are no event types).

It has no parameters; the result is the profile over `ipzEmptySig` with no events to act at. -/
private def ipzEmptyProfile : Profile ipzEmptySig ℝ := fun e _ => e.elim

section IPZEmpty

variable {S : GameSig} {X : Type}

/-- without event types every state is terminal.

* `S`, `X`: the signature and the states
* `hE`: the hypothesis that `S` has no event types
* `G`: the event game form
* `x`: the state

The result: `G.isTerminal x = true`. -/
private theorem ipzEmpty_terminal (hE : S.E → False) (G : EventGameForm S X ℝ) (x : X) :
    G.isTerminal x = true := by
  unfold EventGameForm.isTerminal
  rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  exact fun p _ => hE p.1.1

/-- without event types a world model with weights that are not negative is well formed.

* `S`, `X`: the signature and the states
* `hE`: the hypothesis that `S` has no event types
* `W`: the world model
* `hi`: the hypothesis that the importance of `W` is not negative

The result: `W` is well formed (`WorldModel.WF`). -/
private theorem ipzEmpty_wf (hE : S.E → False) (W : WorldModel S X ℝ)
    (hi : W.importance.NonNeg) : W.WF :=
  ⟨⟨fun _ p _ => (hE p.1.1).elim, fun x => Or.inl (ipzEmpty_terminal hE _ x),
    fun _ p _ => (hE p.1).elim, fun _ p _ => (hE p.1).elim, fun _ p _ => (hE p.1).elim,
    fun m _ => (hE m.e).elim, fun m _ => (hE m.e).elim⟩, hi⟩

/-- without event types every profile is a policy.

* `S`: the signature
* `hE`: the hypothesis that `S` has no event types
* `π`: the profile

The result: `π` is a policy (`Profile.IsPolicy`). -/
private theorem ipzEmpty_isPolicy (hE : S.E → False) (π : Profile S ℝ) : π.IsPolicy :=
  ⟨fun e => (hE e).elim, fun e => (hE e).elim⟩

end IPZEmpty

/-- the signature of the instance has no event types.

It has no parameters; the result: `ipzEmptySig.E` is empty. -/
private theorem ipzEmpty_sigE : ipzEmptySig.E → False := fun e => e.elim

/-- nor has the signature of the product.

It has no parameters; the result: the event types of the product signature
`GameSig.par ipzEmptySig ipzEmptySig id` are empty. -/
private theorem ipzEmpty_parE : (GameSig.par ipzEmptySig ipzEmptySig id).E → False :=
  fun e => Sum.elim ipzEmpty_sigE ipzEmpty_sigE e

/-- a component lies in the coverage domain if the human has a goal wherever it is relevant.

* `n`: the number of goals of the human
* `rel`: the list of relevant humans
* `h`: the hypothesis that `rel = []` or `0 < n`

The result: `ipzEmptyWorld` with `ipzEmptyRecord n rel` and `ipzEmptyProfile` lies in
`coverageDomain`. -/
private theorem ipzEmpty_mem (n : ℕ) (rel : List Unit) (h : rel = [] ∨ 0 < n) :
    coverageDomain ipzEmptyWorld (ipzEmptyRecord n rel) ipzEmptyProfile := by
  refine ⟨ipzEmpty_wf ipzEmpty_sigE _ fun p hp => ?_, ipzEmpty_isPolicy ipzEmpty_sigE _,
    fun _ => ⟨List.range n, List.nodup_range, fun _ => Iff.rfl⟩,
    fun _ g _ => ⟨⟨_, rfl⟩, rfl⟩, fun x i hi => ?_⟩
  · simp [ipzEmptyWorld, FinDist.zero] at hp
  · rcases h with h | h
    · simp [ipzEmptyRecord, h] at hi
    · exact ⟨0, _, List.mem_range.2 h, rfl, rfl⟩

/-- the product of the instance, with all times 0.

It has no parameters.  The result is the product world model `ipzEmptyWorld.par ipzEmptyWorld`
matched by the identity, with the times and event times of both components 0. -/
private noncomputable abbrev ipzEmptyPar :=
  ipzEmptyWorld.par ipzEmptyWorld id id (fun _ => (0 : ℝ)) (fun _ => 0) (fun _ => 0) fun _ => 0

/-- the product lies in the coverage domain: no draws, no goals, no relevant humans.

* `n`: the number of goals of the human in the first component

The result: the product `ipzEmptyPar`, with the product of `ipzEmptyRecord n [()]` (the human
relevant) and `ipzEmptyRecord 0 []` (no goals, not relevant) and the product of the two profiles,
lies in `coverageDomain`. -/
private theorem ipzEmpty_par_mem (n : ℕ) :
    coverageDomain ipzEmptyPar (HumanModel.par id id (ipzEmptyRecord n [()])
      (ipzEmptyRecord 0 [])) (Profile.par ipzEmptySig ipzEmptySig id ipzEmptyProfile
        ipzEmptyProfile) := by
  refine ⟨ipzEmpty_wf ipzEmpty_parE _ fun p hp => ?_, ipzEmpty_isPolicy ipzEmpty_parE _,
    fun _ => ⟨[], List.nodup_nil, fun g => ?_⟩, fun _ g hg => ?_, fun x i hi => ?_⟩
  · simp [ipzEmptyPar, WorldModel.par, ipzEmptyWorld, FinDist.prod, FinDist.bind, FinDist.map,
      FinDist.zero] at hp
  · simp [HumanModel.par, GoalSet.par, ipzEmptyRecord, GoalSet.listed]
  · simp [HumanModel.par, GoalSet.par, ipzEmptyRecord, GoalSet.listed] at hg
  · obtain ⟨-, h⟩ := List.mem_filter.1 hi
    simp [ipzEmptyRecord] at h

/-- a side condition on the components: the time is in the state.

* `t`: the time at the state

The result: the form of `ipzEmptyWorld` has the time in the state for `WaitLaw.fixed` and `t`
(`TimeInState`). -/
private theorem ipzEmpty_timeInState (t : Unit → ℝ) :
    ipzEmptyWorld.toEventGameForm.TimeInState WaitLaw.fixed t :=
  fun m _ => (ipzEmpty_sigE m.e).elim

/-- a side condition on the components: the event times.

* `t`: the time at the state
* `τ`: the event time at the state

The result: the form of `ipzEmptyWorld` satisfies `EventTimes` for `t` and `τ`. -/
private theorem ipzEmpty_eventTimes (t τ : Unit → ℝ) :
    ipzEmptyWorld.toEventGameForm.EventTimes t τ :=
  ⟨fun m _ => (ipzEmpty_sigE m.e).elim, fun m _ => (ipzEmpty_sigE m.e).elim,
    fun _ p _ => (ipzEmpty_sigE p.1).elim⟩

/-- the second component is decided at once for a human without goals.

* `j`: the human whose goals are read
* `t`: the time at the state
* `τ`: the event time at the state
* `r`: the state at which the goals are decided

The result: `DecidedAtOnceFor ipzEmptyWorld (ipzEmptyRecord 0 []) j t τ r`. -/
private theorem ipzEmpty_decided (j : Unit) (t τ : Unit → ℝ) (r : Unit) :
    DecidedAtOnceFor ipzEmptyWorld (ipzEmptyRecord 0 []) j t τ r :=
  ⟨fun g hg => by simp [ipzEmptyRecord, GoalSet.listed] at hg,
    fun p _ => (ipzEmpty_sigE p.1).elim⟩

/-- the capability of every goal of the instance is 1 at its state (`gac` is 1 in the goal).

* `ρ`: the family of rules of the capability `paperGAC ρ`
* `n`: the number of goals of the human
* `rel`: the list of relevant humans
* `g`: the goal

The result: the capability `paperGAC ρ` of goal `g` of the human at the state `()`, in
`ipzEmptyWorld` with `ipzEmptyRecord n rel` and `ipzEmptyProfile`, is 1. -/
private theorem ipzEmpty_cap (ρ : RuleFamily ℝ) (n : ℕ) (rel : List Unit) (g : ℕ) :
    (paperGAC ρ).val ipzEmptyWorld (ipzEmptyRecord n rel) ipzEmptyProfile () g () = 1 := by
  simp [paperGAC, HumanModel.cap, HumanModel.capability, ipzEmptyRecord, GoalSet.listed,
    EventGameForm.gac]

/-- **The separable form excludes (I7-Z) and (I7-S) on the coverage domain** (step T7;
`notes/phase-a-gac-ip.md`, Section 7) [proved]: on the general layer, for every family of rules
`ρ` and every individual power `I`, if `I` has the separable form for `paperGAC ρ` on
`coverageDomain`, then (I7-Z) fails there, and so does (I7-S).  So both parts of
`FirstTheoremIPZ`, whose capability is the case `ρ = RuleFamily.paper dr (Discount.ofRate ω)`,
hold emptily (`firstTheoremIPZ`).

`IPSumFormGen` covers every mover, one without goals included (the value `F 0`), while
`coverageDomain` asks coverage only of relevant humans, and `HumanModel.par` makes a human
relevant at a pair only where it is relevant in both components.  The instance: a first component
with one terminal state `x₁` at which `h` is relevant and lies in `k ≥ 1` goals, each of
capability 1 there (`gac` is 1 in the goal); a second with one terminal state `r` at which `h`
(matched by the identity) has no goals and is not relevant.  Neither has a draw, so the product
has none, all its states are terminal, and it lies in `coverageDomain` without relevant humans;
the side conditions of both axioms hold (the goal part of `DecidedAtOnceFor` is empty, and the
others speak only of moves and draws; the times are 0).  The pair has no goals for
`h`, so either axiom gives `F 0 = F (k f 1) + F 0`, that is `F (k f 1) = 0` for `k = 1` and
`k = 2`, against `StrictMonoOn F (Set.Ioi 0)`, since `f 1 > f 0 = 0`.  Since `Real.logb 2 0 = 0`,
the EMPO paper's power itself fails (I7-S) of the general layer at such a pair for `k ≥ 2`
[by hand].

In the proof the signature has no event types (`ipzEmptySig`), so that no model over it has a
draw, and the well-formedness of the product is checked directly, without `parA_wf`; the human
has the goals `0, …, k − 1` in the first component and none in the second (`ipzEmptyRecord`).

The corrected statement `FirstTheoremIPZRel` asks (I7-Zr) and (I7-Sr) only where `μ h` is
relevant in the second component, which excludes this instance; this finding says nothing of
it.

* `ρ`: a family of rules, bound by the statement
* `I`: a general-layer individual power over ℝ, bound by the statement; the unnamed hypothesis
  after it is that `I` has the separable form for `paperGAC ρ` on `coverageDomain`
  (`IPSeparableGen`)

The result is that (I7-Z) and (I7-S) of the general layer both fail for `I` on
`coverageDomain`. -/
theorem FindingIPZEmpty :
    ∀ (ρ : RuleFamily ℝ) (I : IPObject ℝ),
      IPSeparableGen (paperGAC ρ) I coverageDomain →
        ¬ AxiomI7ZGen I coverageDomain ∧ ¬ AxiomI7SGen I coverageDomain := by
  intro ρ I ⟨f, F, _, hf, hf0, _, hF, hsum⟩
  have hf1 : 0 < f 1 := by
    have := hf ⟨le_refl (0 : ℝ), zero_le_one⟩ ⟨zero_le_one, le_refl (1 : ℝ)⟩ zero_lt_one
    rwa [hf0] at this
  -- the power in a component: `F` of `n` times `f 1`
  have hcomp : ∀ n rel, (rel = [] ∨ 0 < n) →
      I.val ipzEmptyWorld (ipzEmptyRecord n rel) ipzEmptyProfile () () = F (n * f 1) := by
    intro n rel h
    rw [hsum ipzEmptyWorld (ipzEmptyRecord n rel) ipzEmptyProfile () () (List.range n)
      (ipzEmpty_mem n rel h) List.nodup_range fun _ => Iff.rfl]
    simp [ipzEmpty_cap]
  -- the power in the product: `F 0`, the human has no goals there
  have hpar : ∀ n, I.val ipzEmptyPar
      (HumanModel.par id id (ipzEmptyRecord n [()]) (ipzEmptyRecord 0 []))
      (Profile.par ipzEmptySig ipzEmptySig id ipzEmptyProfile ipzEmptyProfile) ()
      ((), (), .fresh) = F 0 := by
    intro n
    rw [hsum _ _ _ () _ [] (ipzEmpty_par_mem n) List.nodup_nil fun g => by
      simp [HumanModel.par, GoalSet.par, ipzEmptyRecord, GoalSet.listed]]
    simp
  -- `F (k f 1) = 0` for `k = 1` and `k = 2` contradicts the strict monotonicity of `F`
  have key : (∀ k : ℕ, 0 < k → F (k * f 1) = 0) → False := by
    intro h
    have h1 := h 1 one_pos
    have h2 := h 2 two_pos
    have : F ((1 : ℕ) * f 1) < F ((2 : ℕ) * f 1) :=
      hF (by simp [Set.mem_Ioi]; positivity) (by simp [Set.mem_Ioi]; positivity)
        (by push_cast; linarith)
    linarith
  constructor
  · intro hZ
    refine key fun k hk => ?_
    have := hZ ipzEmptyWorld (ipzEmptyRecord k [()]) ipzEmptyProfile ipzEmptyWorld
      (ipzEmptyRecord 0 []) ipzEmptyProfile id id (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) () () () (ipzEmpty_mem k [()] (Or.inr hk)) (ipzEmpty_mem 0 [] (Or.inl rfl))
      (GameSig.IsMatching.id _) (fun _ p _ => (ipzEmpty_sigE p.1).elim)
      (ipzEmpty_timeInState _) (ipzEmpty_timeInState _) (ipzEmpty_eventTimes _ _)
      (ipzEmpty_eventTimes _ _) (ipzEmpty_decided _ _ _ _) rfl
      (fun p _ => (ipzEmpty_sigE p.1).elim) (ipzEmpty_par_mem k)
    rw [hpar, hcomp k _ (Or.inr hk), hcomp 0 _ (Or.inl rfl)] at this
    simpa using this
  · intro hS
    refine key fun k hk => ?_
    have := hS ipzEmptyWorld (ipzEmptyRecord k [()]) ipzEmptyProfile ipzEmptyWorld
      (ipzEmptyRecord 0 []) ipzEmptyProfile id id (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun _ => 0) () () () (ipzEmpty_mem k [()] (Or.inr hk)) (ipzEmpty_mem 0 [] (Or.inl rfl))
      (GameSig.IsMatching.id _) (fun _ p _ => (ipzEmpty_sigE p.1).elim)
      (ipzEmpty_timeInState _) (ipzEmpty_timeInState _) (ipzEmpty_eventTimes _ _)
      (ipzEmpty_eventTimes _ _) (ipzEmpty_terminal ipzEmpty_sigE _) rfl (ipzEmpty_par_mem k)
    rw [hpar, hcomp k _ (Or.inr hk), hcomp 0 _ (Or.inl rfl)] at this
    simpa using this

/-- **`FirstTheoremIPZ` holds emptily** (step T7; `notes/phase-a-gac-ip.md`, Section 7)
[proved]: its capability is `paperGAC` of the paper's family of rules, so by `FindingIPZEmpty`
the separable form excludes (I7-Z) and (I7-S) on `coverageDomain`, and both parts hold for want
of their hypotheses; `AdditiveOuter`, `0 < ω` and (I6-D) are not used.

It has no parameters; the result is the claim `FirstTheoremIPZ`. -/
theorem firstTheoremIPZ : FirstTheoremIPZ := by
  intro _ I ω dr _
  exact ⟨fun hs hz => ((FindingIPZEmpty _ I hs).1 hz).elim,
    fun hs hs' _ => ((FindingIPZEmpty _ I hs).2 hs').elim⟩

end SafeAgents
