import SafeAgents.Power.Axioms.Findings
import SafeAgents.Power.Axioms.RestLaw
import SafeAgents.Power.Axioms.TwoState
import Trial.Power.Axioms.SumForm

/-!
# Trial: Which axioms present power of the form −log₂ ∑ f(individual power) meets

Step W10 of `notes/phase-a-ptl-findings.md`, Section 7, with Section 3.3 of the note: the
readings of the level P that `ldSumPP I f`, `P(s) = −ld ∑_{h ∈ who} f(I_h(s))`, meets for an
inner function `f > 0` with the named properties, on every domain:

* (P0a) and (P1a) always (`ldSumPP_axiomP0a`, `ldSumPP_axiomP1a`), as `P` reads only the multiset
  of the values `I_h(s)` (`ldSumPP_ppAt`);
* the monotone part of (P2a) if `f` is strictly decreasing (`ldSumPP_ppIncreasing`), and (P2a)
  if `f` is also continuous (`ldSumPP_axiomP2a`); (P3a) and (P3b) always (`ldSumPP_axiomP3a`,
  `ldSumPP_axiomP3b`);
* (P6a) if `f` is strictly convex (`ldSumPP_axiomP6a`); (P7a) if `2 f(x₂) ≤ f(x₁)` for some
  `x₁ < x₂` (`ldSumPP_axiomP7a`); (P5e) if a shift multiplies `f` by a positive factor
  (`ldSumPP_axiomP5e`);
* (P4a) for the EMPO paper's individual power if `f(y) → 0` as `y → ∞` (`ldSumPP_axiomP4a`), as
  adding a bystander keeps the individual power of every old human (`paperC_addHuman`,
  `paperIP_addHuman`, from `RoundModel.addHuman_restLaw_cond`).

Beside them, for steps W11 and W12: the realised pairs of the static models with given goal counts
(`paperP_staticCounts_ppAt`), the inner functions of `counterP` and `paperPP`, and the value of
`paperPP` on the model `B` and on `B × B` (`paperP_twoStateB`, `paperP_twoStateB_prod`). They
name the paper's objects and stay in the trial.
-/

namespace SafeAgents

open Filter Topology

/-! ### The realised pairs of `ldSumPP` (Section 3.3 of the note) -/

section LdSumPP

variable {I : RoundIPObject ℝ} {f : ℝ → ℝ} {𝒟 : RoundDomain ℝ}

/-- **the realised pairs of `ldSumPP I f`**: a realised profile is not empty, and its aggregate
is `−ld` of the sum of `f` over it.

* `I`: the object of individual power on the Round domain (implicit)
* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)
* `m`: the profile, a multiset of individual powers (implicit)
* `v`: the aggregate (implicit)
* `h`: `(m, v)` is realised by `ldSumPP I f` on `𝒟` (`PPAt`)

The result is `m ≠ 0 ∧ v = −ld ∑_{x ∈ m} f(x)`. -/
theorem ldSumPP_ppAt {m : Multiset ℝ} {v : ℝ} (h : PPAt I (ldSumPP I f) 𝒟 m v) :
    m ≠ 0 ∧ v = -Real.logb 2 (m.map f).sum := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, -, -, hne, rfl, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · simpa [ipProfile] using hne
  · simp only [ipProfile, ldSumPP, Multiset.map_coe, Multiset.sum_coe, List.map_map]
    rfl

/-- **(P0a) holds for `ldSumPP I f`** on every domain: the aggregate reads only the individual
powers of the counted humans.

* `I`: the object of individual power on the Round domain (implicit)
* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)

The result is `AxiomP0a I (ldSumPP I f) 𝒟`. -/
theorem ldSumPP_axiomP0a : AxiomP0a I (ldSumPP I f) 𝒟 := by
  intro n St Ar Ah Γ M πr s St' Ar' Ah' Γ' M' πr' s' who _ _ _ _ hI
  show -Real.logb 2 _ = -Real.logb 2 _
  rw [List.map_congr_left fun h hh => congrArg f (hI h hh)]

/-- **(P1a) holds for `ldSumPP I f`** on every domain: the aggregate of a realised profile is
`−ld` of the sum of `f` over it (`ldSumPP_ppAt`).

* `I`: the object of individual power on the Round domain (implicit)
* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)

The result is `AxiomP1a I (ldSumPP I f) 𝒟`. -/
theorem ldSumPP_axiomP1a : AxiomP1a I (ldSumPP I f) 𝒟 := fun _ _ _ h₁ h₂ => by
  rw [(ldSumPP_ppAt h₁).2, (ldSumPP_ppAt h₂).2]

/-- the sum of a positive function over a multiset is not negative.

* `f`: the function (implicit)
* `hf`: `f` is positive
* `m`: the multiset

The result is `0 ≤ ∑_{x ∈ m} f(x)`. -/
private theorem paperP_sum_nonneg (hf : ∀ x, 0 < f x) (m : Multiset ℝ) : 0 ≤ (m.map f).sum :=
  Multiset.sum_nonneg fun y hy => by
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 hy
    exact (hf x).le

/-- **the monotone part of (P2a) holds for `ldSumPP I f`** on every domain if `f` is positive and
strictly decreasing: raising one entry lowers the sum of `f`, and `−ld` is strictly decreasing.

* `I`: the object of individual power on the Round domain (implicit)
* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)
* `hf`: `f` is positive
* `hanti`: `f` is strictly decreasing

The result is `PPIncreasing I (ldSumPP I f) 𝒟`. -/
theorem ldSumPP_ppIncreasing (hf : ∀ x, 0 < f x) (hanti : StrictAnti f) :
    PPIncreasing I (ldSumPP I f) 𝒟 := by
  intro r x y v w hv hw hxy
  rw [(ldSumPP_ppAt hv).2, (ldSumPP_ppAt hw).2, Multiset.map_cons, Multiset.map_cons,
    Multiset.sum_cons, Multiset.sum_cons, neg_lt_neg_iff]
  have := paperP_sum_nonneg hf r
  exact Real.logb_lt_logb one_lt_two (by linarith [hf y]) (by linarith [hanti hxy])

/-- for a continuous function, every tolerance `η > 0` has one `δ > 0` that works at all the
entries of a list.

* `f`: the function (implicit)
* `hc`: `f` is continuous
* `η`: the tolerance
* `hη`: `0 < η`
* `xs`: the list

The result is that some `δ > 0` has `|f x − f y| < η` whenever `x ∈ xs` and `|x − y| < δ`. -/
private theorem paperP_exists_delta (hc : Continuous f) {η : ℝ} (hη : 0 < η) :
    ∀ xs : List ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ xs, ∀ y, |x - y| < δ → |f x - f y| < η
  | [] => ⟨1, one_pos, fun _ hx => absurd hx (List.not_mem_nil)⟩
  | x :: xs => by
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuous_iff.1 hc x η hη
    obtain ⟨δ₂, hδ₂, h₂⟩ := paperP_exists_delta hc hη xs
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z hz y hy => ?_⟩
    rcases List.mem_cons.1 hz with rfl | hz
    · have := h₁ y (by rw [Real.dist_eq, abs_sub_comm]; exact hy.trans_le (min_le_left _ _))
      rwa [Real.dist_eq, abs_sub_comm] at this
    · exact h₂ z hz y (hy.trans_le (min_le_right _ _))

/-- sums of `f` over two lists that are within `δ` entry by entry differ by at most `η` times
the length, if `f` moves by less than `η` within `δ` of every entry of the first list.

* `f`: the function (implicit)
* `δ`: the bound on the distance of paired entries (implicit)
* `η`: the bound on the change of `f` (implicit)
* `xs`, `ys`: the two lists (implicit)
* `hn`: `xs` and `ys` have the same length and paired entries within `δ` (`NearList`)

The result is that `|∑ f(ys) − ∑ f(xs)| ≤ length xs · η` if `f` moves by less than `η` within
`δ` of every entry of `xs`. -/
private theorem paperP_sum_near {δ η : ℝ} {xs ys : List ℝ} (hn : NearList δ xs ys) :
    (∀ x ∈ xs, ∀ y, |x - y| < δ → |f x - f y| < η) →
      |(ys.map f).sum - (xs.map f).sum| ≤ xs.length * η := by
  induction hn with
  | nil => simp
  | @cons x y xs ys hxy _ ih =>
    intro hf
    have h1 := hf x (List.mem_cons_self ..) y hxy
    have h2 := ih fun z hz => hf z (List.mem_cons_of_mem _ hz)
    rw [abs_sub_comm] at h1
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    calc |f y + (ys.map f).sum - (f x + (xs.map f).sum)|
        = |(f y - f x) + ((ys.map f).sum - (xs.map f).sum)| := by ring_nf
      _ ≤ |f y - f x| + |(ys.map f).sum - (xs.map f).sum| := abs_add_le _ _
      _ ≤ (xs.length + 1) * η := by linarith

/-- **(P2a) holds for `ldSumPP I f`** on every domain if `f` is positive, strictly decreasing and
continuous: the monotone part by `ldSumPP_ppIncreasing`; a listing within `δ` moves the sum of
`f` by little (`f` is continuous at the finitely many entries), and `ld` is continuous at the
positive sum.

* `I`: the object of individual power on the Round domain (implicit)
* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)
* `hf`: `f` is positive
* `hanti`: `f` is strictly decreasing
* `hc`: `f` is continuous

The result is `AxiomP2a I (ldSumPP I f) 𝒟`. -/
theorem ldSumPP_axiomP2a (hf : ∀ x, 0 < f x) (hanti : StrictAnti f) (hc : Continuous f) :
    AxiomP2a I (ldSumPP I f) 𝒟 := by
  refine ⟨ldSumPP_ppIncreasing hf hanti, fun m v hmv ε hε => ?_⟩
  obtain ⟨hm0, rfl⟩ := ldSumPP_ppAt hmv
  obtain ⟨x₀, hx₀⟩ := Multiset.exists_mem_of_ne_zero hm0
  have hS : 0 < (m.map f).sum := by
    rw [← Multiset.cons_erase hx₀, Multiset.map_cons, Multiset.sum_cons]
    linarith [hf x₀, paperP_sum_nonneg hf (m.erase x₀)]
  obtain ⟨η, hη, hlog⟩ := Metric.continuousAt_iff.1
    (Real.continuousAt_logb (b := 2) hS.ne') ε hε
  obtain ⟨δ, hδ, hδf⟩ := paperP_exists_delta hc (div_pos hη (by positivity :
    (0 : ℝ) < Multiset.card m + 1)) m.toList
  refine ⟨δ, hδ, fun m' v' hm'v' hnear => ?_⟩
  rw [(ldSumPP_ppAt hm'v').2]
  obtain ⟨xs, ys, hxs, rfl, hxy⟩ := hnear
  subst hxs
  have hb := paperP_sum_near hxy fun x hx y hy =>
    hδf x (Multiset.mem_toList.2 (Multiset.mem_coe.2 hx)) y hy
  simp only [Multiset.map_coe, Multiset.sum_coe, Multiset.coe_card] at hb hlog hS ⊢
  have hlt : |(ys.map f).sum - (xs.map f).sum| < η := by
    refine hb.trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    linarith
  have := hlog (by rw [Real.dist_eq]; exact hlt)
  rw [Real.dist_eq] at this
  rw [show -Real.logb 2 (ys.map f).sum - -Real.logb 2 (xs.map f).sum =
    -(Real.logb 2 (ys.map f).sum - Real.logb 2 (xs.map f).sum) by ring, abs_neg]
  exact this

/-- **(P3b) holds for `ldSumPP I f`** on every domain if `f` is positive: both comparisons are
that of the sums of `f` over the other entries.

* `I`: the object of individual power on the Round domain (implicit)
* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)
* `hf`: `f` is positive

The result is `AxiomP3b I (ldSumPP I f) 𝒟`. -/
theorem ldSumPP_axiomP3b (hf : ∀ x, 0 < f x) : AxiomP3b I (ldSumPP I f) 𝒟 := by
  intro r₁ r₂ z z' v₁ v₂ v₁' v₂' h₁ h₂ h₁' h₂'
  rw [(ldSumPP_ppAt h₁).2, (ldSumPP_ppAt h₂).2, (ldSumPP_ppAt h₁').2, (ldSumPP_ppAt h₂').2]
  simp only [Multiset.map_cons, Multiset.sum_cons, neg_lt_neg_iff]
  have := paperP_sum_nonneg hf r₁
  have := paperP_sum_nonneg hf r₂
  rw [Real.logb_lt_logb_iff one_lt_two (by linarith [hf z]) (by linarith [hf z]),
    Real.logb_lt_logb_iff one_lt_two (by linarith [hf z']) (by linarith [hf z'])]
  constructor <;> intro h <;> linarith

/-- **(P3a) holds for `ldSumPP I f`** on every domain if `f` is positive (`ldSumPP_axiomP3b`,
without the condition on the sizes).

* `I`: the object of individual power on the Round domain (implicit)
* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)
* `hf`: `f` is positive

The result is `AxiomP3a I (ldSumPP I f) 𝒟`. -/
theorem ldSumPP_axiomP3a (hf : ∀ x, 0 < f x) : AxiomP3a I (ldSumPP I f) 𝒟 :=
  fun r₁ r₂ z z' v₁ v₂ v₁' v₂' _ => ldSumPP_axiomP3b hf r₁ r₂ z z' v₁ v₂ v₁' v₂'

/-- a transfer between two points lowers the sum of a strictly convex function: for
`y < y + δ ≤ x − δ < x`, `f(x − δ) + f(y + δ) < f(x) + f(y)`.  Both new points are convex
combinations of `y` and `x` with the weights `t = δ / (x − y)` and `1 − t`, in the two orders.

* `f`: the function (implicit)
* `hv`: `f` is strictly convex on the reals
* `x`, `y`, `δ`: the two points and the transfer (implicit)
* `hxy`: `y < x`
* `hδ`: `0 < δ`
* `hle`: `y + δ ≤ x − δ`

The result is `f(x − δ) + f(y + δ) < f(x) + f(y)`. -/
private theorem paperP_convex_transfer (hv : StrictConvexOn ℝ Set.univ f) {x y δ : ℝ}
    (hxy : y < x) (hδ : 0 < δ) (hle : y + δ ≤ x - δ) : f (x - δ) + f (y + δ) < f x + f y := by
  have hd : 0 < x - y := by linarith
  set t := δ / (x - y) with ht
  have ht0 : 0 < t := div_pos hδ hd
  have ht1 : 0 < 1 - t := by
    rw [ht, sub_pos, div_lt_one hd]
    linarith
  have hne : y ≠ x := hxy.ne
  have e₁ : (1 - t) • y + t • x = y + δ := by
    simp only [smul_eq_mul, ht]
    field_simp
    ring
  have e₂ : t • y + (1 - t) • x = x - δ := by
    simp only [smul_eq_mul, ht]
    field_simp
    ring
  have h₁ := hv.2 (Set.mem_univ y) (Set.mem_univ x) hne ht1 ht0 (by ring)
  have h₂ := hv.2 (Set.mem_univ y) (Set.mem_univ x) hne ht0 ht1 (by ring)
  rw [e₁] at h₁
  rw [e₂] at h₂
  simp only [smul_eq_mul] at h₁ h₂
  linarith

/-- **(P6a) holds for `ldSumPP I f`** on every domain if `f` is positive and strictly convex: the
transfer lowers the sum of `f` (`f(x − δ) + f(y + δ) < f(x) + f(y)`), so it raises `−ld` of it.

* `I`: the object of individual power on the Round domain (implicit)
* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)
* `hf`: `f` is positive
* `hv`: `f` is strictly convex on the reals

The result is `AxiomP6a I (ldSumPP I f) 𝒟`. -/
theorem ldSumPP_axiomP6a (hf : ∀ x, 0 < f x) (hv : StrictConvexOn ℝ Set.univ f) :
    AxiomP6a I (ldSumPP I f) 𝒟 := by
  intro r x y δ v₁ v₂ hxy hδ hle h₁ h₂
  rw [(ldSumPP_ppAt h₁).2, (ldSumPP_ppAt h₂).2]
  simp only [Multiset.map_cons, Multiset.sum_cons, neg_lt_neg_iff]
  have := paperP_sum_nonneg hf r
  have := paperP_convex_transfer hv hxy hδ hle
  exact Real.logb_lt_logb one_lt_two (by linarith [hf (x - δ), hf (y + δ)]) (by linarith)

/-- **(P7a) holds for `ldSumPP I f`** on every domain if `f` is positive and `2 f(x₂) ≤ f(x₁)`
for some `x₁ < x₂`: then `2 f(x₂) < f(x₁) + f(x₃)` for every `x₃`, so the aggregate does not
rise.

* `I`: the object of individual power on the Round domain (implicit)
* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)
* `hf`: `f` is positive
* `x₁`, `x₂`: the two powers of (P7a) (implicit)
* `hx`: `x₁ < x₂`
* `h2`: `2 f(x₂) ≤ f(x₁)`

The result is `AxiomP7a I (ldSumPP I f) 𝒟`. -/
theorem ldSumPP_axiomP7a (hf : ∀ x, 0 < f x) {x₁ x₂ : ℝ} (hx : x₁ < x₂)
    (h2 : 2 * f x₂ ≤ f x₁) : AxiomP7a I (ldSumPP I f) 𝒟 := by
  refine ⟨x₁, x₂, hx, fun x₃ r v v' _ h₁ h₂ hlt => ?_⟩
  rw [(ldSumPP_ppAt h₁).2, (ldSumPP_ppAt h₂).2] at hlt
  simp only [Multiset.map_cons, Multiset.sum_cons, neg_lt_neg_iff] at hlt
  have := paperP_sum_nonneg hf r
  have h3 := hf x₃
  have h4 := hf x₂
  have := Real.logb_lt_logb one_lt_two (by linarith) (by linarith :
    f x₂ + (f x₂ + (r.map f).sum) < f x₁ + (f x₃ + (r.map f).sum))
  linarith

/-- **(P5e) holds for `ldSumPP I f`** on every domain if `f` is positive and every shift `δ`
multiplies it by a positive factor `c(δ)`: the shift adds `−ld c(δ)` to every aggregate.

* `I`: the object of individual power on the Round domain (implicit)
* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)
* `hf`: `f` is positive
* `hshift`: for every `δ` there is `c > 0` with `f(x + δ) = c f(x)` for every `x`

The result is `AxiomP5e I (ldSumPP I f) 𝒟`. -/
theorem ldSumPP_axiomP5e (hf : ∀ x, 0 < f x)
    (hshift : ∀ δ : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ x, f (x + δ) = c * f x) :
    AxiomP5e I (ldSumPP I f) 𝒟 := by
  intro m m' δ v v' w w' _ h₁ h₂ h₃ h₄ hlt
  obtain ⟨c, hc, hfc⟩ := hshift δ
  have hsc : ∀ m : Multiset ℝ, ((m.map fun x => x + δ).map f).sum = c * (m.map f).sum :=
    fun m => by
      rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
      exact congrArg _ (Multiset.map_congr rfl fun x _ => hfc x)
  obtain ⟨hm0, rfl⟩ := ldSumPP_ppAt h₁
  obtain ⟨hm0', rfl⟩ := ldSumPP_ppAt h₂
  rw [(ldSumPP_ppAt h₃).2, (ldSumPP_ppAt h₄).2, hsc, hsc]
  have hpos : ∀ m : Multiset ℝ, m ≠ 0 → 0 < (m.map f).sum := fun m hm => by
    obtain ⟨x₀, hx₀⟩ := Multiset.exists_mem_of_ne_zero hm
    rw [← Multiset.cons_erase hx₀, Multiset.map_cons, Multiset.sum_cons]
    linarith [hf x₀, paperP_sum_nonneg hf (m.erase x₀)]
  rw [Real.logb_mul hc.ne' (hpos m hm0).ne', Real.logb_mul hc.ne' (hpos m' hm0').ne']
  linarith

end LdSumPP

/-! ### The bystander keeps the paper's individual power (Section 2 of the note) -/

section Bystander

variable {n : ℕ} {St Ar Ah Γ Γ' : Type}

/-- **adding a bystander keeps the EMPO paper's capability of every old human for every old
goal**: under `KeepsOldBehaviour` the law of the trajectories under the conditioned joint law is
the old one (`RoundModel.addHuman_restLaw_cond`), and the goal `Sum.inl g` has the old set.

* `n`: the number of humans of `M` (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels of `M`
  (implicit)
* `Γ'`: the goal labels of the new human (implicit)
* `γh`: the human's discount factor of `paperC`
* `M`: the model
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of `RoundModel.addHuman`
* `hK`: the added human keeps the believed behaviour of the old humans (`KeepsOldBehaviour`)
* `πr`: the robot's policy
* `h`: the old human
* `g`: the old goal label (implicit)
* `hg`: `g` is a goal of `h` in `M`
* `s`: the state

The result is that `paperC γh` of `h.castSucc` and `Sum.inl g` at `s` in the model with the added
human is that of `h` and `g` at `s` in `M`. -/
theorem paperC_addHuman (γh : ℝ) (M : RoundModel n St Ar Ah Γ ℝ) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
    (joint' : St → FinDist ℝ (List Ah)) (hK : M.KeepsOldBehaviour goals' cond' joint')
    (πr : St → FinDist ℝ Ar) (h : Fin n) {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    (paperC γh).val (M.addHuman menu goals' target' cond' joint') πr h.castSucc (Sum.inl g) s
      = (paperC γh).val M πr h g s := by
  rw [paperC_val, paperC_val, ← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
  exact congrArg (fun μ => Meas.expect μ fun rest => limitIHit γh (M.target g) (s :: rest))
    (RoundModel.addHuman_restLaw_cond M menu goals' target' cond' joint' hK πr h hg s)

/-- **adding a bystander keeps the EMPO paper's individual power of every old human**
(`paperIP_addHuman`, step W10 of `notes/phase-a-ptl-findings.md`): the goals of `h.castSucc` are
the old goals of `h`, labelled `Sum.inl`, with the old capabilities (`paperC_addHuman`).

* `n`: the number of humans of `M` (implicit)
* `St`, `Ar`, `Ah`, `Γ`: the states, the robot's and the humans' actions, the goal labels of `M`
  (implicit)
* `Γ'`: the goal labels of the new human (implicit)
* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `M`: the model
* `menu`, `goals'`, `target'`, `cond'`, `joint'`: the data of `RoundModel.addHuman`
* `hK`: the added human keeps the believed behaviour of the old humans (`KeepsOldBehaviour`)
* `πr`: the robot's policy
* `h`: the old human
* `s`: the state

The result is that `paperIP γh ζ` of `h.castSucc` at `s` in the model with the added human is
that of `h` at `s` in `M`. -/
theorem paperIP_addHuman (γh ζ : ℝ) (M : RoundModel n St Ar Ah Γ ℝ) (menu : St → List Ah)
    (goals' : List Γ') (target' : Γ' → St → Bool)
    (cond' : Fin (n + 1) → Γ ⊕ Γ' → St → FinDist ℝ (List Ah))
    (joint' : St → FinDist ℝ (List Ah)) (hK : M.KeepsOldBehaviour goals' cond' joint')
    (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St) :
    (paperIP γh ζ).val (M.addHuman menu goals' target' cond' joint') πr h.castSucc s
      = (paperIP γh ζ).val M πr h s := by
  show Real.logb 2 _ = Real.logb 2 _
  have hg : (M.addHuman menu goals' target' cond' joint').goals h.castSucc
      = (M.goals h).map Sum.inl := by
    simp [RoundModel.addHuman]
  rw [hg, List.map_map]
  congr 2
  refine List.map_congr_left fun g hg => ?_
  simp only [Function.comp_apply]
  rw [paperC_addHuman γh M menu goals' target' cond' joint' hK πr h hg s]

end Bystander

section Limit

variable {f : ℝ → ℝ} {𝒟 : RoundDomain ℝ}

/-- **(P4a) holds for `ldSumPP (paperIP γh ζ) f`** on every domain if `f` is positive and
`f(y) → 0` as `y → ∞`: the old humans keep their powers (`paperIP_addHuman`), so the new
aggregate is `−ld(S + f(y))` with `S = ∑_{old} f > 0`, and `ld(S + f(y)) − ld S < ε` once
`f(y) < S (2^ε − 1)`.

* `f`: the inner function (implicit)
* `𝒟`: the domain, a class of models of the Round domain (implicit)
* `hf`: `f` is positive
* `hlim`: `f(y) → 0` as `y → ∞`
* `γh`: the human's discount factor of the paper's individual power
* `ζ`: the exponent of the capability

The result is `AxiomP4a (paperIP γh ζ) (ldSumPP (paperIP γh ζ) f) 𝒟`. -/
theorem ldSumPP_axiomP4a (hf : ∀ x, 0 < f x) (hlim : Tendsto f atTop (𝓝 0)) (γh ζ : ℝ) :
    AxiomP4a (paperIP γh ζ) (ldSumPP (paperIP γh ζ) f) 𝒟 := by
  intro n St Ar Ah Γ M πr who s _ _ hne ε hε
  set S := (who.map fun h => f ((paperIP γh ζ).val M πr h s)).sum with hSdef
  have hS : 0 < S := by
    obtain ⟨h₀, hh₀⟩ := List.exists_mem_of_ne_nil who hne
    have h₁ := List.single_le_sum (l := who.map fun h => f ((paperIP γh ζ).val M πr h s))
      (fun x hx => by
        obtain ⟨h, -, rfl⟩ := List.mem_map.1 hx
        exact (hf _).le) _ (List.mem_map_of_mem hh₀)
    linarith [hf ((paperIP γh ζ).val M πr h₀ s)]
  have hc : 0 < S * ((2 : ℝ) ^ ε - 1) :=
    mul_pos hS (by linarith [Real.one_lt_rpow one_lt_two hε])
  obtain ⟨B, hB⟩ := (eventually_atTop.1 ((hlim.eventually (gt_mem_nhds hc))))
  refine ⟨B, fun {Γ'} menu goals' target' cond' joint' _ hK hlt => ?_⟩
  have hy := hB _ hlt.le
  have hy0 := hf ((paperIP γh ζ).val (M.addHuman menu goals' target' cond' joint') πr
    (Fin.last n) s)
  show |-Real.logb 2 _ - -Real.logb 2 _| < ε
  have e : (who.map ((fun h => f ((paperIP γh ζ).val (M.addHuman menu goals' target' cond'
      joint') πr h s)) ∘ Fin.castSucc)).sum = S := by
    rw [hSdef]
    congr 1
    refine List.map_congr_left fun h _ => ?_
    simp only [Function.comp_apply]
    rw [paperIP_addHuman γh ζ M menu goals' target' cond' joint' hK πr]
  rw [List.map_append, List.map_map, List.sum_append, e]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  set y := f ((paperIP γh ζ).val (M.addHuman menu goals' target' cond' joint') πr
    (Fin.last n) s)
  have h₁ : Real.logb 2 S < Real.logb 2 (S + y) :=
    Real.logb_lt_logb one_lt_two hS (by linarith)
  have h₂ : Real.logb 2 (S + y) < Real.logb 2 S + ε := by
    have : S + y < S * (2 : ℝ) ^ ε := by linarith
    calc Real.logb 2 (S + y) < Real.logb 2 (S * (2 : ℝ) ^ ε) :=
          Real.logb_lt_logb one_lt_two (by linarith) this
      _ = Real.logb 2 S + ε := by
          rw [Real.logb_mul hS.ne' (Real.rpow_pos_of_pos two_pos ε).ne',
            Real.logb_rpow two_pos (by norm_num)]
  rw [abs_lt]
  constructor <;> linarith

end Limit

/-! ### The paper's objects at the static models with given goal counts and at `B` -/

section Paper

/-- **the EMPO paper's individual power at the state of `staticCountsModel`**: the state lies
in all `ks h` goals of `h`, each of capability 1 (`paperC_target`), so `I_h = ld (ks h)`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `n`: the number of humans (implicit)
* `ks`: the number of goals of each human (implicit)
* `hk`: every human has at least one goal
* `h`: the human

The result is `(paperIP γh ζ).val (staticCountsModel ℝ ks) unitPolicy h () = ld (ks h)`. -/
theorem paperP_paperIP_staticCounts (γh ζ : ℝ) {n : ℕ} {ks : Fin n → ℕ} (hk : ∀ h, 0 < ks h)
    (h : Fin n) :
    (paperIP γh ζ).val (staticCountsModel ℝ ks) unitPolicy h () = Real.logb 2 (ks h) := by
  have hM : Adm (roundDomain ℝ) (staticCountsModel ℝ ks) unitPolicy :=
    ⟨staticCountsModel_wf hk, unitPolicy_isPolicy _ fun _ => rfl⟩
  show Real.logb 2 _ = _
  congr 1
  have e : ((staticCountsModel ℝ ks).goals h).map (fun g =>
      (paperC γh).val (staticCountsModel ℝ ks) unitPolicy h g () ^ ζ) =
      ((staticCountsModel ℝ ks).goals h).map fun _ => (1 : ℝ) :=
    List.map_congr_left fun g hg => by rw [paperC_target hM hg rfl, Real.one_rpow]
  rw [e, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one]
  simp [staticCountsModel]

/-- **the realised pairs of `ldSumPP (paperIP γh ζ) f` at the static models with given goal
counts**: at the state of `staticCountsModel ℝ ks`, with the counted humans `who`, the profile
is `{ld (ks h) : h ∈ who}` (`paperP_paperIP_staticCounts`), and the aggregate is `−ld` of the
sum of `f` over it.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `f`: the inner function of the aggregate
* `n`: the number of humans (implicit)
* `ks`: the number of goals of each human (implicit)
* `hk`: every human has at least one goal
* `who`: the counted humans (implicit)
* `hnd`: `who` has no repetitions
* `hne`: `who` is not empty

The result is that pair, realised on the Round domain over ℝ (`PPAt`). -/
theorem paperP_staticCounts_ppAt (γh ζ : ℝ) (f : ℝ → ℝ) {n : ℕ} {ks : Fin n → ℕ}
    (hk : ∀ h, 0 < ks h) {who : List (Fin n)} (hnd : who.Nodup) (hne : who ≠ []) :
    PPAt (paperIP γh ζ) (ldSumPP (paperIP γh ζ) f) (roundDomain ℝ)
      ((who.map fun h => Real.logb 2 (ks h) : List ℝ) : Multiset ℝ)
      (-Real.logb 2 ((who.map fun h => f (Real.logb 2 (ks h))).sum)) := by
  refine ⟨n, Unit, Unit, Unit, ℕ, staticCountsModel ℝ ks, unitPolicy, who, (),
    ⟨staticCountsModel_wf hk, unitPolicy_isPolicy _ fun _ => rfl⟩, hnd, hne, ?_, ?_⟩
  · simp only [ipProfile, paperP_paperIP_staticCounts γh ζ hk]
  · show -Real.logb 2 _ = _
    simp only [paperP_paperIP_staticCounts γh ζ hk]

/-- a power of `b > 0`, `b ≠ 1`, with an exponent linear in `x` and a slope `c ≠ 0`, is strictly
convex: `b^(c x) = exp(k x)` with `k = c ld_e b ≠ 0`, and `exp` is strictly convex.

* `b`: the base (implicit)
* `c`: the slope of the exponent (implicit)
* `hb`: `0 < b`
* `hb1`: `b ≠ 1`
* `hc`: `c ≠ 0`

The result is `StrictConvexOn ℝ univ (x ↦ b^(c x))`. -/
theorem paperP_rpow_strictConvexOn {b c : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (hc : c ≠ 0) :
    StrictConvexOn ℝ Set.univ fun x : ℝ => b ^ (c * x) := by
  have hk : Real.log b * c ≠ 0 :=
    mul_ne_zero (Real.log_ne_zero_of_pos_of_ne_one hb hb1) hc
  refine ⟨convex_univ, fun x _ y _ hxy a a' ha ha' haa => ?_⟩
  have h := strictConvexOn_exp.2 (Set.mem_univ (Real.log b * c * x))
    (Set.mem_univ (Real.log b * c * y)) (fun e => hxy (mul_left_cancel₀ hk e)) ha ha' haa
  simp only [smul_eq_mul, Real.rpow_def_of_pos hb] at h ⊢
  convert h using 2 <;> ring_nf

/-- the inner function of `counterP`, `f′(x) = 2^(−x) + 4^(−x)`, is positive, strictly
decreasing, continuous and strictly convex, and tends to 0 at `∞`.

No parameters; the result is the conjunction of these five properties of
`x ↦ 2^(−x) + 4^(−x)`. -/
theorem paperP_counterF :
    (∀ x : ℝ, 0 < (2 : ℝ) ^ (-x) + (4 : ℝ) ^ (-x)) ∧
      StrictAnti (fun x : ℝ => (2 : ℝ) ^ (-x) + (4 : ℝ) ^ (-x)) ∧
      Continuous (fun x : ℝ => (2 : ℝ) ^ (-x) + (4 : ℝ) ^ (-x)) ∧
      StrictConvexOn ℝ Set.univ (fun x : ℝ => (2 : ℝ) ^ (-x) + (4 : ℝ) ^ (-x)) ∧
      Tendsto (fun x : ℝ => (2 : ℝ) ^ (-x) + (4 : ℝ) ^ (-x)) atTop (𝓝 0) := by
  refine ⟨fun x => by positivity, fun x y hxy => ?_, ?_, ?_, ?_⟩
  · have h₂ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (neg_lt_neg hxy)
    have h₄ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 4) (neg_lt_neg hxy)
    exact add_lt_add h₂ h₄
  · exact (continuous_const.rpow continuous_neg fun _ => Or.inl (by norm_num)).add
      (continuous_const.rpow continuous_neg fun _ => Or.inl (by norm_num))
  · have e : ∀ b : ℝ, (fun x : ℝ => b ^ (-x)) = fun x => b ^ ((-1) * x) :=
      fun b => funext fun x => by rw [neg_one_mul]
    have h₂ := paperP_rpow_strictConvexOn (by norm_num : (0 : ℝ) < 2) (by norm_num)
      (by norm_num : (-1 : ℝ) ≠ 0)
    have h₄ := paperP_rpow_strictConvexOn (by norm_num : (0 : ℝ) < 4) (by norm_num)
      (by norm_num : (-1 : ℝ) ≠ 0)
    rw [← e] at h₂ h₄
    exact h₂.add h₄
  · have e : ∀ b : ℝ, 0 < b → (fun x : ℝ => b ^ (-x)) = fun x => b⁻¹ ^ x :=
      fun b hb => funext fun x => by rw [Real.rpow_neg hb.le, Real.inv_rpow hb.le]
    have h₂ := tendsto_rpow_atTop_of_base_lt_one (2 : ℝ)⁻¹ (by norm_num) (by norm_num)
    have h₄ := tendsto_rpow_atTop_of_base_lt_one (4 : ℝ)⁻¹ (by norm_num) (by norm_num)
    rw [← e 2 two_pos] at h₂
    rw [← e 4 (by norm_num)] at h₄
    simpa using h₂.add h₄

/-- the inner function of `counterP` at `ld k`: `f′(ld k) = 1/k + 1/k²`.

* `k`: the argument (implicit)
* `hk`: `0 < k`

The result is `2^(−ld k) + 4^(−ld k) = k⁻¹ + k⁻¹ * k⁻¹`. -/
theorem paperP_counterF_logb {k : ℝ} (hk : 0 < k) :
    (2 : ℝ) ^ (-Real.logb 2 k) + (4 : ℝ) ^ (-Real.logb 2 k) = k⁻¹ + k⁻¹ * k⁻¹ := by
  have h₂ : (2 : ℝ) ^ (-Real.logb 2 k) = k⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb two_pos (by norm_num) hk]
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), h₂]

/-- `2^(−ξ ld k) = k^(−ξ)` for `k > 0`.

* `ξ`: the factor of the exponent
* `k`: the argument (implicit)
* `hk`: `0 < k`

The result is `2^(−(ξ ld k)) = k^(−ξ)`. -/
theorem paperP_two_rpow_logb (ξ : ℝ) {k : ℝ} (hk : 0 < k) :
    (2 : ℝ) ^ (-(ξ * Real.logb 2 k)) = k ^ (-ξ) := by
  rw [show -(ξ * Real.logb 2 k) = Real.logb 2 k * -ξ by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb two_pos (by norm_num) hk]

/-- the inner function of the EMPO paper's aggregate, `f(x) = 2^(−ξx)` with `ξ > 0`, is
positive, a shift by `δ` multiplies it by `2^(−ξδ) > 0`, it is strictly convex, and
`2 f(1/ξ) = f(0)`.

* `ξ`: the weight of individual power (implicit)
* `hξ`: `0 < ξ`

The result is the conjunction of these four properties of `x ↦ 2^(−(ξ x))`. -/
theorem paperP_paperF {ξ : ℝ} (hξ : 0 < ξ) :
    (∀ x : ℝ, 0 < (2 : ℝ) ^ (-(ξ * x))) ∧
      (∀ δ : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ x, (2 : ℝ) ^ (-(ξ * (x + δ))) = c * (2 : ℝ) ^ (-(ξ * x))) ∧
      StrictConvexOn ℝ Set.univ (fun x : ℝ => (2 : ℝ) ^ (-(ξ * x))) ∧
      2 * (2 : ℝ) ^ (-(ξ * ξ⁻¹)) = (2 : ℝ) ^ (-(ξ * 0)) := by
  refine ⟨fun x => by positivity, fun δ => ⟨(2 : ℝ) ^ (-(ξ * δ)), by positivity, fun x => ?_⟩,
    ?_, ?_⟩
  · rw [← Real.rpow_add two_pos]
    ring_nf
  · have h := paperP_rpow_strictConvexOn (by norm_num : (0 : ℝ) < 2) (by norm_num)
      (neg_ne_zero.2 hξ.ne')
    simp only [neg_mul] at h
    exact h
  · rw [mul_inv_cancel₀ hξ.ne', mul_zero, neg_zero, Real.rpow_zero, Real.rpow_neg_one]
    norm_num

/-- the EMPO paper's capability on the model `B` at `s` (goals `{s}` and `{t}`): `1` for the goal
`{s}`, `γ_h` for `{t}`.

* `γh`: the human's discount factor
* `h`: the human

The result is the pair of the two values. -/
theorem paperP_paperC_twoStateB (γh : ℝ) (h : Fin 1) :
    (paperC γh).val (twoStateB ℝ) unitPolicy h .sOnly .s = 1 ∧
      (paperC γh).val (twoStateB ℝ) unitPolicy h .tOnly .s = γh := by
  simp only [paperC_val, twoStateModel_restLaw, FinDist.expect_pure]
  refine ⟨limitIHit_cons_true _ rfl _, ?_⟩
  rw [limitIHit_cons_false _ rfl, limitIHit_cons_true _ rfl, mul_one]

/-- **the EMPO paper's aggregate on the model `B` at `s`**, one human counted: `ξ ld(1 + γ_h^ζ)`
(`P = ξ I` for one human, and `I = ld(1^ζ + γ_h^ζ)`).

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power

The result is `(paperPP γh ζ ξ).val (twoStateB ℝ) unitPolicy [0] s = ξ ld(1 + γ_h^ζ)`. -/
theorem paperP_twoStateB (γh ζ ξ : ℝ) :
    (paperPP γh ζ ξ).val (twoStateB ℝ) unitPolicy [0] .s = ξ * Real.logb 2 (1 + γh ^ ζ) := by
  obtain ⟨h₁, h₂⟩ := paperP_paperC_twoStateB γh 0
  show -Real.logb 2 _ = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [Real.logb_rpow two_pos (by norm_num), neg_neg]
  show ξ * Real.logb 2 ((((twoStateB ℝ).goals 0).map fun g =>
    (paperC γh).val (twoStateB ℝ) unitPolicy 0 g .s ^ ζ).sum) = _
  rw [show (twoStateB ℝ).goals 0 = [.sOnly, .tOnly] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h₁, h₂, Real.one_rpow,
    add_zero]

/-- the EMPO paper's capability on `B × B` at `(s, s)` (`twoStateModel_prod_restLaw`): `1` for
the pair goal `({s}, {s})`, `0` for `({s}, {t})` and `({t}, {s})`, `γ_h` for `({t}, {t})`.

* `γh`: the human's discount factor
* `h`: the human

The result is the conjunction of the four values. -/
theorem paperP_paperC_twoStateB_prod (γh : ℝ) (h : Fin 1) :
    (paperC γh).val ((twoStateB ℝ).prod (twoStateB ℝ))
        (RoundModel.prodPolicy unitPolicy unitPolicy) h (.sOnly, .sOnly) (.s, .s) = 1 ∧
      (paperC γh).val ((twoStateB ℝ).prod (twoStateB ℝ))
        (RoundModel.prodPolicy unitPolicy unitPolicy) h (.sOnly, .tOnly) (.s, .s) = 0 ∧
      (paperC γh).val ((twoStateB ℝ).prod (twoStateB ℝ))
        (RoundModel.prodPolicy unitPolicy unitPolicy) h (.tOnly, .sOnly) (.s, .s) = 0 ∧
      (paperC γh).val ((twoStateB ℝ).prod (twoStateB ℝ))
        (RoundModel.prodPolicy unitPolicy unitPolicy) h (.tOnly, .tOnly) (.s, .s) = γh := by
  simp only [paperC_val, twoStateModel_prod_restLaw, FinDist.expect_pure]
  refine ⟨limitIHit_cons_true _ rfl _, ?_, ?_, ?_⟩
  · rw [limitIHit_cons_false _ rfl, limitIHit_cons_false _ rfl, limitIHit_nil, mul_zero,
      mul_zero]
  · rw [limitIHit_cons_false _ rfl, limitIHit_cons_false _ rfl, limitIHit_nil, mul_zero,
      mul_zero]
  · rw [limitIHit_cons_false _ rfl, limitIHit_cons_true _ rfl, mul_one]

/-- **the EMPO paper's aggregate on `B × B` at `(s, s)`**, one human counted: again
`ξ ld(1 + γ_h^ζ)`, as the two mixed pair goals have the capability 0 and `0^ζ = 0`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `hζ`: `ζ ≠ 0`

The result is `(paperPP γh ζ ξ).val (B × B) (prodPolicy unitPolicy unitPolicy) [0] (s, s)
= ξ ld(1 + γ_h^ζ)`. -/
theorem paperP_twoStateB_prod (γh ζ ξ : ℝ) (hζ : ζ ≠ 0) :
    (paperPP γh ζ ξ).val ((twoStateB ℝ).prod (twoStateB ℝ))
        (RoundModel.prodPolicy unitPolicy unitPolicy) [0] (.s, .s)
      = ξ * Real.logb 2 (1 + γh ^ ζ) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := paperP_paperC_twoStateB_prod γh 0
  show -Real.logb 2 _ = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [Real.logb_rpow two_pos (by norm_num), neg_neg]
  show ξ * Real.logb 2 (((((twoStateB ℝ).prod (twoStateB ℝ)).goals 0).map fun g =>
    (paperC γh).val ((twoStateB ℝ).prod (twoStateB ℝ))
      (RoundModel.prodPolicy unitPolicy unitPolicy) 0 g (.s, .s) ^ ζ).sum) = _
  rw [show ((twoStateB ℝ).prod (twoStateB ℝ)).goals 0 =
    [(.sOnly, .sOnly), (.sOnly, .tOnly), (.tOnly, .sOnly), (.tOnly, .tOnly)] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h₁, h₂, h₃, h₄,
    Real.one_rpow, Real.zero_rpow hζ, add_zero, zero_add]

end Paper

/-! ### What `counterP` and `paperPP` fail (steps W11 and W12) -/

section Fails

/-- `ld 2^k = k`.

* `k`: the exponent

The result is `ld (2^k) = k`. -/
theorem paperP_logb_two_pow (k : ℕ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]

/-- **the realised pair of `counterP` at the goal counts `(k₀, k₁)`** (two humans, both counted,
at the state of `staticCountsModel`): the profile `{ld k₀, ld k₁}` and the aggregate
`−ld(g(k₀) + g(k₁))`, `g(k) = 1/k + 1/k²` (`paperP_counterF_logb`).

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `k₀`, `k₁`: the goal counts of the two humans (implicit)
* `h₀`, `h₁`: `0 < k₀` and `0 < k₁`

The result is that pair, realised by `counterP γh ζ` on the Round domain over ℝ (`PPAt`). -/
theorem paperP_counter_ppAt (γh ζ : ℝ) {k₀ k₁ : ℕ} (h₀ : 0 < k₀) (h₁ : 0 < k₁) :
    PPAt (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) {Real.logb 2 k₀, Real.logb 2 k₁}
      (-Real.logb 2 (((k₀ : ℝ)⁻¹ + (k₀ : ℝ)⁻¹ * (k₀ : ℝ)⁻¹) +
        ((k₁ : ℝ)⁻¹ + (k₁ : ℝ)⁻¹ * (k₁ : ℝ)⁻¹))) := by
  have h := paperP_staticCounts_ppAt γh ζ (fun x : ℝ => (2 : ℝ) ^ (-x) + (4 : ℝ) ^ (-x))
    (ks := ![k₀, k₁]) (fun h => by fin_cases h <;> simpa) (who := [0, 1]) (by decide)
    (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [paperP_counterF_logb (by exact_mod_cast h₀), paperP_counterF_logb (by exact_mod_cast h₁)]
    at h
  exact h

/-- **`counterP` has no exponential inner function** (the second part of
`FindingPPExpCounter`, Section 3.4 of `notes/phase-a-ptl-findings.md`): with `g(k) = 1/k + 1/k²`,
`g(3) + g(3) = 8/9 < 57/64 = g(2) + g(8)` and `g(12) + g(12) = 26/144 > 177/1024 = g(8) + g(32)`;
under `PPExpForm`, with `2^(−ξ ld k) = k^(−ξ)` and `F` strictly decreasing, the first gives
`2·3^(−ξ) < 2^(−ξ) + 8^(−ξ)`, the second, divided by `4^(−ξ)`, the reverse.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability

The result is `¬ PPExpForm (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ)`. -/
theorem paperP_not_ppExpForm (γh ζ : ℝ) :
    ¬ PPExpForm (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) := by
  rintro ⟨ξ, F, -, hF, hform⟩
  have e := fun (k₀ k₁ : ℕ) (h₀ : 0 < k₀) (h₁ : 0 < k₁) =>
    hform _ _ (paperP_counter_ppAt γh ζ h₀ h₁)
  have e₁ := e 3 3 (by norm_num) (by norm_num)
  have e₂ := e 2 8 (by norm_num) (by norm_num)
  have e₃ := e 12 12 (by norm_num) (by norm_num)
  have e₄ := e 8 32 (by norm_num) (by norm_num)
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_ofNat] at e₁ e₂ e₃ e₄
  rw [paperP_two_rpow_logb ξ (by norm_num : (0 : ℝ) < 3)] at e₁
  rw [paperP_two_rpow_logb ξ (by norm_num : (0 : ℝ) < 2),
    paperP_two_rpow_logb ξ (by norm_num : (0 : ℝ) < 8)] at e₂
  rw [paperP_two_rpow_logb ξ (by norm_num : (0 : ℝ) < 12)] at e₃
  rw [paperP_two_rpow_logb ξ (by norm_num : (0 : ℝ) < 8),
    paperP_two_rpow_logb ξ (by norm_num : (0 : ℝ) < 32)] at e₄
  have p : ∀ k : ℝ, 0 < k → (0 : ℝ) < k ^ (-ξ) := fun k hk => Real.rpow_pos_of_pos hk _
  have m : ∀ a b : ℝ, 0 < a → 0 < b → a + b ∈ Set.Ioi (0 : ℝ) := fun a b ha hb =>
    Set.mem_Ioi.2 (add_pos ha hb)
  -- `P′(2, 8) < P′(3, 3)`, so `2·3^(−ξ) < 2^(−ξ) + 8^(−ξ)`
  have r₁ : F ((2 : ℝ) ^ (-ξ) + (8 : ℝ) ^ (-ξ)) < F ((3 : ℝ) ^ (-ξ) + (3 : ℝ) ^ (-ξ)) := by
    rw [← e₁, ← e₂, neg_lt_neg_iff]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  rw [hF.lt_iff_gt (m _ _ (p 2 two_pos) (p 8 (by norm_num)))
    (m _ _ (p 3 (by norm_num)) (p 3 (by norm_num)))] at r₁
  -- `P′(12, 12) < P′(8, 32)`, so `8^(−ξ) + 32^(−ξ) < 2·12^(−ξ)`
  have r₂ : F ((12 : ℝ) ^ (-ξ) + (12 : ℝ) ^ (-ξ)) < F ((8 : ℝ) ^ (-ξ) + (32 : ℝ) ^ (-ξ)) := by
    rw [← e₃, ← e₄, neg_lt_neg_iff]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  rw [hF.lt_iff_gt (m _ _ (p 12 (by norm_num)) (p 12 (by norm_num)))
    (m _ _ (p 8 (by norm_num)) (p 32 (by norm_num)))] at r₂
  -- divided by `4^(−ξ)`: `2^(−ξ) + 8^(−ξ) < 2·3^(−ξ)`
  have f : ∀ a : ℝ, 0 ≤ a → ((4 : ℝ) * a) ^ (-ξ) = (4 : ℝ) ^ (-ξ) * a ^ (-ξ) := fun a ha =>
    Real.mul_rpow (by norm_num) ha
  rw [show (8 : ℝ) = 4 * 2 by norm_num, show (32 : ℝ) = 4 * 8 by norm_num,
    show (12 : ℝ) = 4 * 3 by norm_num, f 2 (by norm_num), f 8 (by norm_num),
    f 3 (by norm_num)] at r₂
  have h4 := p 4 (by norm_num)
  have : (2 : ℝ) ^ (-ξ) + (8 : ℝ) ^ (-ξ) < (3 : ℝ) ^ (-ξ) + (3 : ℝ) ^ (-ξ) :=
    lt_of_mul_lt_mul_left (by rw [mul_add, mul_add]; exact r₂) h4.le
  linarith

/-- **`counterP` fails (P5e)** (`FindingP5eExcludesCounter`, Section 3.5 of
`notes/phase-a-ptl-findings.md`): the profiles `m = {ld 12, ld 12}` (counts `(12, 12)`) and
`m′ = {3, 5}` (counts `(8, 32)`) and, shifted by `δ = −2`, `{ld 3, ld 3}` (counts `(3, 3)`) and
`{1, 3}` (counts `(2, 8)`) are realised; `P′(m) < P′(m′)` but `P′(m − 2) > P′(m′ − 2)`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability

The result is `¬ AxiomP5e (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ)`. -/
theorem paperP_not_axiomP5e (γh ζ : ℝ) :
    ¬ AxiomP5e (paperIP γh ζ) (counterP γh ζ) (roundDomain ℝ) := by
  intro h
  have r₁ := paperP_counter_ppAt γh ζ (k₀ := 12) (k₁ := 12) (by norm_num) (by norm_num)
  have r₂ := paperP_counter_ppAt γh ζ (k₀ := 8) (k₁ := 32) (by norm_num) (by norm_num)
  have r₃ := paperP_counter_ppAt γh ζ (k₀ := 3) (k₁ := 3) (by norm_num) (by norm_num)
  have r₄ := paperP_counter_ppAt γh ζ (k₀ := 2) (k₁ := 8) (by norm_num) (by norm_num)
  simp only [Nat.cast_ofNat] at r₁ r₂ r₃ r₄
  have l₂ : Real.logb 2 2 = 1 := Real.logb_self_eq_one one_lt_two
  have l₈ : Real.logb 2 8 = 3 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, paperP_logb_two_pow]
    norm_num
  have l₃₂ : Real.logb 2 32 = 5 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, paperP_logb_two_pow]
    norm_num
  have l₁₂ : Real.logb 2 12 = Real.logb 2 3 + 2 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.logb_mul (by norm_num) (by norm_num),
      paperP_logb_two_pow]
    norm_num
    ring
  have hs₁ : (({Real.logb 2 12, Real.logb 2 12} : Multiset ℝ).map fun x => x + -2) =
      {Real.logb 2 3, Real.logb 2 3} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, l₁₂]
    ring_nf
  have hs₂ : (({Real.logb 2 8, Real.logb 2 32} : Multiset ℝ).map fun x => x + -2) =
      {Real.logb 2 2, Real.logb 2 8} := by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, l₂, l₈, l₃₂]
    norm_num
  rw [← hs₁] at r₃
  rw [← hs₂] at r₄
  have hlt := h _ _ (-2) _ _ _ _ (by norm_num) r₁ r₂ r₃ r₄ (by
    rw [neg_lt_neg_iff]
    exact Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num))
  rw [neg_lt_neg_iff, Real.logb_lt_logb_iff one_lt_two (by norm_num) (by norm_num)] at hlt
  norm_num at hlt

/-- **the EMPO paper's aggregate fails (P1b)** (`PaperPFails`, Section 3.6 of
`notes/phase-a-ptl-findings.md`): the static models with one goal for one and for two humans
realise `{0}` and `{0, 0}` (power `ld 1 = 0`), which have the same relative frequencies, with the
aggregates `0` and `−ld 2 = −1`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power

The result is `¬ AxiomP1b (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ)`. -/
theorem paperP_not_axiomP1b (γh ζ ξ : ℝ) :
    ¬ AxiomP1b (paperIP γh ζ) (paperPP γh ζ ξ) (roundDomain ℝ) := by
  intro h
  have r₁ := paperP_staticCounts_ppAt γh ζ (fun x : ℝ => (2 : ℝ) ^ (-(ξ * x)))
    (ks := fun _ : Fin 1 => 1) (fun _ => one_pos) (who := [0]) (by simp) (by simp)
  have r₂ := paperP_staticCounts_ppAt γh ζ (fun x : ℝ => (2 : ℝ) ^ (-(ξ * x)))
    (ks := fun _ : Fin 2 => 1) (fun _ => one_pos) (who := [0, 1]) (by decide) (by simp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.cast_one,
    Real.logb_one, mul_zero, neg_zero, Real.rpow_zero, add_zero] at r₁ r₂
  have e := h _ _ _ _ (by simp) (by simp) (by simp [two_nsmul]; rfl) r₁ r₂
  rw [one_add_one_eq_two, Real.logb_self_eq_one one_lt_two] at e
  norm_num at e

/-- **the EMPO paper's aggregate fails (P8o)** (`PaperPFails`, Section 3.6 of
`notes/phase-a-ptl-findings.md`): for one human `P = ξ I`; on the model `B` and on `B × B` (both
one-shot at their start) the power is `ld(1 + γ_h^ζ) > 0` (`paperP_twoStateB`,
`paperP_twoStateB_prod`), so (P8o) would ask `ξ ld(1 + γ_h^ζ) = 2 ξ ld(1 + γ_h^ζ)`.

* `γh`: the human's discount factor
* `ζ`: the exponent of the capability
* `ξ`: the weight of individual power
* `hγ0`: `0 < γh`
* `hζ`: `ζ ≠ 0`
* `hξ`: `0 < ξ`

The result is `¬ AxiomP8o (paperPP γh ζ ξ) (roundDomain ℝ)`. -/
theorem paperP_not_axiomP8o (γh ζ ξ : ℝ) (hγ0 : 0 < γh) (hζ : ζ ≠ 0) (hξ : 0 < ξ) :
    ¬ AxiomP8o (paperPP γh ζ ξ) (roundDomain ℝ) := by
  intro h
  have e := h (twoStateB ℝ) unitPolicy (twoStateB ℝ) unitPolicy .s .s (twoStateB_adm ℝ)
    (twoStateB_adm ℝ) (twoStateModel_prod_adm (twoStateB_wf ℝ) (twoStateB_wf ℝ)).1
    (twoStateModel_oneShotAt _) (twoStateModel_oneShotAt _)
  rw [paperP_twoStateB_prod γh ζ ξ hζ, paperP_twoStateB] at e
  have hL : 0 < Real.logb 2 (1 + γh ^ ζ) :=
    Real.logb_pos one_lt_two (by linarith [Real.rpow_pos_of_pos hγ0 ζ])
  nlinarith [mul_pos hξ hL]

end Fails

end SafeAgents
