import SafeAgents.Power.Axioms.FirstL

/-!
# The first theorem of the level L for a relation of realised laws

The steps (1) to (4) of the first theorem of the level L (`firstL_forms_pos`,
`SafeAgents/Power/Axioms/FirstL.lean`) read the models only through the relation `LPAt` between
the realised laws of `T` and the values of `L`. Here they are stated for any relation
`R : Meas ℝ ℝ → ℝ → Prop`, so that other domains can use them, the SemiMarkov domain with
`SMLPAtEv` among them.

* The axioms on `R`, in the shapes of (L1a), (L2a), (L3c), (L4a), (L-RA) and (L-T4):
  `LCore.L1`, `LCore.Raises`, `LCore.ContBounded`, `LCore.L3c`, `LCore.L4a`, `LCore.RA`,
  `LCore.T4`; and `LCore.OfLaw`, the value of `L` as a function of the law.
* Step (1): `LCore.psi`, the value of a law, and `LCore.psi_eq`.
* Steps (2) and (3): `LCore.rep` (Q1 for lotteries) and `LCore.generator` (Q2).
* Step (4) and the forms: `LCore.forms_pos`. Where every lottery on ℝ is realised, the laws
  realised are lotteries, `Ψ δ_0 = 0` and `Ψ` meets the shift equation of the static
  components, `R` has one of the three forms of Proposition 6 with `λ > 0`.
* With (L-RA) the third form with `λ > 0` (`LCore.forms_RA`); with (L-T4) the third form
  (`LCore.forms_T4`).
-/

namespace SafeAgents

namespace LCore

open Set

variable (R : Meas ℝ ℝ → ℝ → Prop)

/-! ### The axioms on a relation -/

/-- **(L1a) for a relation**: equal laws give equal values.

* `R`: the relation between laws and values

The result is that proposition. -/
def L1 : Prop := ∀ (ℓ : Meas ℝ ℝ) (v v' : ℝ), R ℓ v → R ℓ v' → v = v'

/-- **the raising part of (L2a) for a relation**: raising the law raises the value.

* `R`: the relation between laws and values

The result is that proposition. -/
def Raises : Prop :=
  ∀ (ℓ ℓ' : Meas ℝ ℝ) (v v' : ℝ), R ℓ v → R ℓ' v' → RaisesLaw ℓ ℓ' → v < v'

/-- **the continuous part of (L2a) for a relation**: continuity on the laws bounded by any `B`.

* `R`: the relation between laws and values

The result is that proposition. -/
def ContBounded : Prop :=
  ∀ (ℓ : Meas ℝ ℝ) (v : ℝ), R ℓ v → ∀ B ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (ℓ' : Meas ℝ ℝ) (v' : ℝ), R ℓ' v' → BoundedLaw B ℓ' → NearLaw δ ℓ ℓ' → |v' - v| < ε

/-- **(L3c) for a relation**: a common part of two laws, replaced by a part of the same mass in
both, keeps the ordering.

* `R`: the relation between laws and values

The result is that proposition. -/
def L3c : Prop :=
  ∀ (μ₁ μ₂ ρ ρ' : Meas ℝ ℝ) (v₁ v₂ v₁' v₂' : ℝ), (∀ x, 0 ≤ ρ x) → (∀ x, 0 ≤ ρ' x) →
    Meas.mass ρ = Meas.mass ρ' → R (μ₁ + ρ) v₁ → R (μ₂ + ρ) v₂ → R (μ₁ + ρ') v₁' →
    R (μ₂ + ρ') v₂' → (v₁ < v₂ ↔ v₁' < v₂')

/-- **(L4a) for a relation**: shifting two laws by the same `δ < 0` keeps the ordering.

* `R`: the relation between laws and values

The result is that proposition. -/
def L4a : Prop :=
  ∀ (ℓ ℓ' : Meas ℝ ℝ) (δ a b a' b' : ℝ), δ < 0 → R ℓ a → R ℓ' b →
    R (Finsupp.mapDomain (fun x => x + δ) ℓ) a' →
    R (Finsupp.mapDomain (fun x => x + δ) ℓ') b' → a < b → a' < b'

/-- **(L-RA) for a relation**: a spread that keeps the mean lowers the value.

* `R`: the relation between laws and values

The result is that proposition. -/
def RA : Prop :=
  ∀ (ℓ ℓ' : Meas ℝ ℝ) (v v' : ℝ), R ℓ v → R ℓ' v' → SpreadsLaw ℓ ℓ' → v' < v

/-- **(L-T4) for a relation**: an atom of a fixed weight `p ∈ (0, 1)` moved upwards changes the
value by a bounded amount.

* `R`: the relation between laws and values

The result is that proposition. -/
def T4 : Prop :=
  ∀ (μ : Meas ℝ ℝ) (p y₀ v₀ : ℝ), (∀ u, 0 ≤ μ u) → 0 < p → p < 1 →
    R (μ + Finsupp.single y₀ p) v₀ → ∃ B : ℝ,
      ∀ (y v : ℝ), y₀ ≤ y → R (μ + Finsupp.single y p) v → |v - v₀| ≤ B

/-- **the value is a function of the law**: `v = Ψ ℓ` whenever `R ℓ v`.

* `R`: the relation between laws and values
* `Ψ`: the function of the law

The result is that proposition. -/
def OfLaw (Ψ : Meas ℝ ℝ → ℝ) : Prop := ∀ (ℓ : Meas ℝ ℝ) (v : ℝ), R ℓ v → v = Ψ ℓ

/-! ### Step (1): the value of a law -/

open Classical in
/-- **the value of a law** (`Ψ ℓ`): the value of some realisation of `ℓ`, and 0 if there is
none.

* `R`: the relation between laws and values
* `ℓ`: the law

The result is the real number `Ψ ℓ` (chosen classically). -/
noncomputable def psi (ℓ : Meas ℝ ℝ) : ℝ := if h : ∃ v, R ℓ v then h.choose else 0

variable {R}

/-- **by (L1a) a realisation of `ℓ` has the value `Ψ ℓ`**.

* `R`: the relation between laws and values (implicit)
* `h1`: (L1a) for `R`
* `ℓ`: the law (implicit)
* `v`: the value (implicit)
* `h`: `R ℓ v`

The result is `psi R ℓ = v`. -/
theorem psi_eq (h1 : L1 R) {ℓ : Meas ℝ ℝ} {v : ℝ} (h : R ℓ v) : psi R ℓ = v := by
  have hex : ∃ v, R ℓ v := ⟨v, h⟩
  rw [psi, dite_eq_left hex]
  exact h1 _ _ _ hex.choose_spec h

/-- **continuity of `Ψ` along a family of realised laws** (the continuous part of (L2a)).

* `R`: the relation between laws and values (implicit)
* `h1`: (L1a) for `R`
* `hc`: the continuous part of (L2a) for `R`
* `S`: the parameter set (implicit)
* `Λ`: the family of laws (implicit)
* `hreal`: every `Λ x`, `x ∈ S`, is realised
* `hbd`: near every `x ∈ S` the laws `Λ y` have a common bound
* `hnear`: `|y − x| < δ` gives `NearLaw δ (Λ x) (Λ y)`

The result is that `x ↦ psi R (Λ x)` is continuous on `S`. -/
theorem continuousOn (h1 : L1 R) (hc : ContBounded R) {S : Set ℝ} {Λ : ℝ → Meas ℝ ℝ}
    (hreal : ∀ x ∈ S, ∃ v, R (Λ x) v)
    (hbd : ∀ x ∈ S, ∃ B : ℝ, ∀ y ∈ S, |y - x| < 1 → BoundedLaw B (Λ y))
    (hnear : ∀ x ∈ S, ∀ y ∈ S, ∀ δ : ℝ, |y - x| < δ → NearLaw δ (Λ x) (Λ y)) :
    ContinuousOn (fun x => psi R (Λ x)) S := by
  refine Metric.continuousOn_iff.2 fun b hb ε hε => ?_
  obtain ⟨v, hv⟩ := hreal b hb
  obtain ⟨B, hB⟩ := hbd b hb
  obtain ⟨δ, hδ, H⟩ := hc _ _ hv B ε hε
  refine ⟨min δ 1, lt_min hδ one_pos, fun a ha hab => ?_⟩
  obtain ⟨v', hv'⟩ := hreal a ha
  rw [Real.dist_eq] at hab ⊢
  rw [psi_eq h1 hv, psi_eq h1 hv']
  exact H _ _ hv' (hB a ha (hab.trans_le (min_le_right _ _)))
    (hnear b hb a ha δ (hab.trans_le (min_le_left _ _)))

/-- **`Ψ` on the sure outcomes is continuous**, where every lottery on ℝ is realised.

* `R`: the relation between laws and values (implicit)
* `h1`: (L1a) for `R`
* `hc`: the continuous part of (L2a) for `R`
* `hreal`: every lottery on the real line is realised

The result is that `x ↦ psi R δ_x` is continuous on the real line. -/
theorem cont_single (h1 : L1 R) (hc : ContBounded R)
    (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, R ℓ v) :
    ContinuousOn (fun x : ℝ => psi R (Finsupp.single x 1)) univ :=
  continuousOn h1 hc (fun x _ => hreal _ (single_mem_finLotteries (mem_univ x)))
    (fun x _ => ⟨|x| + 1, fun y _ hy z hz => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
      linarith [abs_sub_abs_le_abs_sub y x]⟩)
    fun _ _ _ _ _ h => nearLaw_single h

/-! ### Steps (2) and (3) -/

/-- **Step (2): Q1 for lotteries on the real line.** Where every lottery on ℝ is realised,
(L1a), (L2a) and (L3c) for `R` give `Ψ = F (E f)`.

* `R`: the relation between laws and values (implicit)
* `hQ`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `h1`: (L1a) for `R`
* `hr`: the raising part of (L2a) for `R`
* `hc`: the continuous part of (L2a) for `R`
* `h3`: (L3c) for `R`
* `hreal`: every lottery on the real line is realised

The result is the existence of `f`, continuous and strictly increasing on ℝ, and `F`,
continuous and strictly increasing on the set of the expectations `E_ℓ f`, with
`psi R ℓ = F (E_ℓ f)` for every lottery `ℓ` on ℝ. -/
theorem rep (hQ : QuasiArithRepLottery) (h1 : L1 R) (hr : Raises R) (hc : ContBounded R)
    (h3 : L3c R) (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, R ℓ v) :
    ∃ f F : ℝ → ℝ, ContinuousOn f univ ∧ StrictMonoOn f univ ∧
      ContinuousOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries univ) ∧
      StrictMonoOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries univ) ∧
      ∀ ℓ ∈ finLotteries univ, psi R ℓ = F (ℓ.sum fun x w => w * f x) := by
  have real : ∀ {ℓ : Meas ℝ ℝ}, ℓ ∈ finLotteries univ → R ℓ (psi R ℓ) := fun hℓ => by
    obtain ⟨v, hv⟩ := hreal _ hℓ
    rwa [psi_eq h1 hv]
  have hmono : ∀ x ∈ (univ : Set ℝ), ∀ y ∈ (univ : Set ℝ), x < y →
      psi R (Finsupp.single x 1) < psi R (Finsupp.single y 1) :=
    fun x _ y _ hxy => hr _ _ _ _ (real (single_mem_finLotteries (mem_univ x)))
      (real (single_mem_finLotteries (mem_univ y))) ⟨0, 1, x, y, one_pos, hxy,
        (zero_add _).symm, (zero_add _).symm⟩
  have hmix : ∀ ℓ₁ ∈ finLotteries univ, ∀ ℓ₂ ∈ finLotteries univ,
      ContinuousOn (fun α : ℝ => psi R (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1) := by
    intro ℓ₁ h₁ ℓ₂ h₂
    set B := (∑ z ∈ ℓ₁.support, |z|) + ∑ z ∈ ℓ₂.support, |z|
    have hB₁ : 0 ≤ ∑ z ∈ ℓ₁.support, |z| := Finset.sum_nonneg fun z _ => abs_nonneg z
    have hB₂ : 0 ≤ ∑ z ∈ ℓ₂.support, |z| := Finset.sum_nonneg fun z _ => abs_nonneg z
    refine continuousOn h1 hc (Λ := fun α => α • ℓ₁ + (1 - α) • ℓ₂)
      (fun α hα => hreal _ (mix_mem_finLotteries h₁ h₂ hα)) (fun _ _ => ⟨B, fun α _ _ z hz => ?_⟩)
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
      (psi R (μ₁ + Finsupp.single x p) < psi R (μ₂ + Finsupp.single x p) ↔
        psi R (μ₁ + Finsupp.single x' p) < psi R (μ₂ + Finsupp.single x' p)) :=
    fun μ₁ μ₂ p x x' hp _ _ m₁ m₂ m₃ m₄ =>
      h3 μ₁ μ₂ _ _ _ _ _ _ (hnn x p hp) (hnn x' p hp) (by simp [Meas.mass])
        (real m₁) (real m₂) (real m₃) (real m₄)
  exact hQ univ ordConnected_univ _ hmono (cont_single h1 hc hreal) hmix
    (lotteryIndep_of_replace hrep hmix)

/-- the uniform lottery on the entries of a point of `ℝᴺ`, `N > 0`, is a lottery on ℝ.

* `N`: the number of entries (implicit)
* `hN`: `0 < N`
* `x`: the point

The result is `∑_i (1/N) δ_{x i} ∈ finLotteries univ`. -/
theorem uniform_mem {N : ℕ} (hN : 0 < N) (x : Fin N → ℝ) :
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
theorem uniform_sum {N : ℕ} (x : Fin N → ℝ) (f : ℝ → ℝ) :
    (∑ i, Finsupp.single (x i) (1 / (N : ℝ))).sum (fun z w => w * f z) =
      ∑ i, 1 / (N : ℝ) * f (x i) := by
  rw [← Finsupp.sum_finsetSum_index] <;> simp [add_mul]

/-- **Step (3): (L4a) on uniform lotteries is the hypothesis of `InvariantGeneratorShift`**:
where `Ψ = F (E f)` on the lotteries on ℝ and every lottery is realised, `f` is affine or an
exponential, up to an affine change.

* `R`: the relation between laws and values (implicit)
* `hG`: the named hypothesis Q2 (`InvariantGeneratorShift`)
* `h1`: (L1a) for `R`
* `h4`: (L4a) for `R`
* `hreal`: every lottery on the real line is realised
* `f`: the generator of the representation (implicit)
* `F`: the outer function of the representation (implicit)
* `hfc`: `f` is continuous on ℝ
* `hfm`: `f` is strictly increasing on ℝ
* `hFm`: `F` is strictly increasing on the set of the expectations `E_ℓ f`
* `hrep`: `psi R ℓ = F (E_ℓ f)` for every lottery `ℓ` on ℝ

The result is the conclusion of `InvariantGeneratorShift` for `f`. -/
theorem generator (hG : InvariantGeneratorShift) (h1 : L1 R) (h4 : L4a R)
    (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, R ℓ v) {f F : ℝ → ℝ}
    (hfc : ContinuousOn f univ) (hfm : StrictMonoOn f univ)
    (hFm : StrictMonoOn F ((fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries univ))
    (hrep : ∀ ℓ ∈ finLotteries univ, psi R ℓ = F (ℓ.sum fun x w => w * f x)) :
    (∃ a b : ℝ, 0 < a ∧ ∀ x, f x = a * x + b) ∨
      (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, f x = a * Real.exp (r * x) + b) ∨
      (∃ a b r : ℝ, 0 < a ∧ 0 < r ∧ ∀ x, f x = -a * Real.exp (-(r * x)) + b) := by
  have real : ∀ {ℓ : Meas ℝ ℝ}, ℓ ∈ finLotteries univ → R ℓ (psi R ℓ) := fun hℓ => by
    obtain ⟨v, hv⟩ := hreal _ hℓ
    rwa [psi_eq h1 hv]
  refine hG f (continuousOn_univ.1 hfc) (strictMonoOn_univ.1 hfm) fun N x y d hd hxy => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at hxy
  set U : (Fin N → ℝ) → Meas ℝ ℝ := fun z => ∑ i, Finsupp.single (z i) (1 / (N : ℝ))
  have hU : ∀ z, U z ∈ finLotteries univ := uniform_mem hN
  have hshift : ∀ z, Finsupp.mapDomain (fun t => t + d) (U z) = U fun i => z i + d := fun z => by
    simp only [U]
    rw [Finsupp.mapDomain_finsetSum]
    simp [Finsupp.mapDomain_single]
  have hE : ∀ z, (U z).sum (fun t w => w * f t) = 1 / (N : ℝ) * ∑ i, f (z i) := fun z => by
    rw [uniform_sum, Finset.mul_sum]
  have hmem : ∀ z, (U z).sum (fun t w => w * f t) ∈
      (fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries univ :=
    fun z => ⟨U z, hU z, rfl⟩
  have hNpos : (0 : ℝ) < 1 / (N : ℝ) := by positivity
  have hlt : psi R (U x) < psi R (U y) := by
    rw [hrep _ (hU x), hrep _ (hU y)]
    exact hFm (hmem x) (hmem y) (by rw [hE, hE]; exact mul_lt_mul_of_pos_left hxy hNpos)
  have hlt' := h4 _ _ d _ _ _ _ hd (real (hU x)) (real (hU y))
    (by rw [hshift]; exact real (hU _)) (by rw [hshift]; exact real (hU _)) hlt
  rw [hrep _ (hU _), hrep _ (hU _)] at hlt'
  have := (hFm.lt_iff_lt (hmem _) (hmem _)).1 hlt'
  rw [hE, hE] at this
  exact lt_of_mul_lt_mul_left this hNpos.le

/-! ### Step (4) and the forms -/

/-- the expectation of an affine function of `g` under a lottery.

* `ℓ`: the lottery (implicit)
* `hℓ`: `ℓ` is a lottery on the real line
* `a`, `b`: the coefficients
* `g`: the function

The result is `E_ℓ (a g + b) = a E_ℓ g + b`. -/
theorem sum_affine {ℓ : Meas ℝ ℝ} (hℓ : ℓ ∈ finLotteries univ) (a b : ℝ) (g : ℝ → ℝ) :
    (ℓ.sum fun x w => w * (a * g x + b)) = a * (ℓ.sum fun x w => w * g x) + b := by
  have hm : ∑ x ∈ ℓ.support, ℓ x = 1 := hℓ.2.1
  calc (ℓ.sum fun x w => w * (a * g x + b))
      = ∑ x ∈ ℓ.support, (a * (ℓ x * g x) + ℓ x * b) :=
        Finset.sum_congr rfl fun x _ => by ring
    _ = a * (ℓ.sum fun x w => w * g x) + (∑ x ∈ ℓ.support, ℓ x) * b := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
    _ = a * (ℓ.sum fun x w => w * g x) + b := by rw [hm, one_mul]

/-- **The first theorem of the level L for a relation, with `λ > 0`**: steps (1) to (4) of
`firstL_forms_pos`. (1) `Ψ = psi R` (L1a); (2) Q1 gives `Ψ = F (E f)` (`rep`); (3) (L4a) and Q2
give `f` affine or `±` exponential (`generator`); (4) `K x = Ψ δ_x` has `K 0 = 0` and the shift
equation, so `K x = κ x` with `κ > 0` (`shift_linear`); with the certainty equivalent `z`,
`f z = E_ℓ f`, `Ψ ℓ = F (f z) = κ z`.

* `R`: the relation between laws and values (implicit)
* `hQ`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `hG`: the named hypothesis Q2 (`InvariantGeneratorShift`)
* `hmem`: every realised law is a lottery on the real line
* `hreal`: every lottery on the real line is realised
* `l1`, `lr`, `lc`, `l3`, `l4`: (L1a), the two parts of (L2a), (L3c) and (L4a) for `R`
* `hK0`: `Ψ δ_0 = 0`
* `hsh`: for some `c > 0`, `Ψ δ_{x + c ld k} − Ψ δ_x = Ψ δ_{c ld k} − Ψ δ_0` for every `x` and
  every `k ≥ 1`

The result is that `R` is `λ E T`, or `λ ld E 2^(−ρT)` with `ρ < 0`, or `−λ ld E 2^(−ρT)` with
`ρ > 0`, with `λ > 0` (`OfLaw`). -/
theorem forms_pos (hQ : QuasiArithRepLottery) (hG : InvariantGeneratorShift)
    (hmem : ∀ ℓ v, R ℓ v → ℓ ∈ finLotteries univ) (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, R ℓ v)
    (l1 : L1 R) (lr : Raises R) (lc : ContBounded R) (l3 : L3c R) (l4 : L4a R)
    (hK0 : psi R (Finsupp.single 0 1) = 0)
    (hsh : ∃ c : ℝ, 0 < c ∧ ∀ (x : ℝ) (k : ℕ), 1 ≤ k →
      psi R (Finsupp.single (x + c * Real.logb 2 k) 1) - psi R (Finsupp.single x 1) =
        psi R (Finsupp.single (c * Real.logb 2 k) 1) - psi R (Finsupp.single 0 1)) :
    (∃ lam : ℝ, 0 < lam ∧ OfLaw R fun ℓ => lam * ℓ.sum fun x w => w * x) ∨
    (∃ lam ρ : ℝ, 0 < lam ∧ ρ < 0 ∧ OfLaw R fun ℓ =>
      lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) ∨
    (∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ OfLaw R fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))) := by
  have real : ∀ {ℓ : Meas ℝ ℝ}, ℓ ∈ finLotteries univ → R ℓ (psi R ℓ) := fun hℓ => by
    obtain ⟨v, hv⟩ := hreal _ hℓ
    rwa [psi_eq l1 hv]
  obtain ⟨f, F, hfc, hfm, -, hFm, hrep⟩ := rep hQ l1 lr lc l3 hreal
  have hgen := generator hG l1 l4 hreal hfc hfm hFm hrep
  obtain ⟨c, hc, hsh⟩ := hsh
  have hKc := cont_single l1 lc hreal
  obtain ⟨κ, hκ⟩ := shift_linear (F := fun x : ℝ => psi R (Finsupp.single x 1))
    (hKc.mono (subset_univ _)) hc fun x _ k hk => by
      have := hsh x k hk
      rw [hK0] at this
      linarith
  have hK : ∀ x, psi R (Finsupp.single x 1) = κ * x := by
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
    have := lr _ _ _ _ (real (single_mem_finLotteries (mem_univ 0)))
      (real (single_mem_finLotteries (mem_univ 1)))
      ⟨0, 1, 0, 1, one_pos, one_pos, (zero_add _).symm, (zero_add _).symm⟩
    rw [hK, hK] at this
    linarith
  have hFf : ∀ z, F (f z) = κ * z := fun z => by
    rw [← hK z, hrep _ (single_mem_finLotteries (mem_univ z)), lsel_sum_single, one_mul]
  have hval : ∀ ℓ v, R ℓ v → ℓ ∈ finLotteries univ ∧ v = F (ℓ.sum fun x w => w * f x) :=
    fun ℓ v hv => ⟨hmem ℓ v hv, by rw [← psi_eq l1 hv, hrep _ (hmem ℓ v hv)]⟩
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
      exact sum_affine hℓ a b id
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
      rw [sum_affine hℓ a b fun x => Real.exp (r * x), mul_div_cancel₀ _ hr.ne',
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
      rw [sum_affine hℓ (-a) b fun x => Real.exp (-(r * x)),
        show -(r * (-Real.log (ℓ.sum fun x w => w * Real.exp (-(r * x))) / r)) =
          Real.log (ℓ.sum fun x w => w * Real.exp (-(r * x))) by field_simp,
        Real.exp_log hS]
    beta_reduce
    rw [hE, hFf]
    simp only [h2e, Real.logb]
    field_simp

/-- the lottery with mass `1/2` at `x` and at `y` is a lottery on the real line.

* `x`, `y`: the two values

The result is `δ_x / 2 + δ_y / 2 ∈ finLotteries univ`. -/
theorem half_mem (x y : ℝ) :
    (Finsupp.single x (1 / 2) + Finsupp.single y (1 / 2) : Meas ℝ ℝ) ∈ finLotteries univ := by
  have := mix_mem_finLotteries (single_mem_finLotteries (mem_univ x))
    (single_mem_finLotteries (mem_univ y)) (α := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [Finsupp.smul_single_one, Finsupp.smul_single_one] at this
  convert this using 3
  norm_num

/-- **With (L-RA), the third form with `λ > 0`**: every lottery is realised, so the spread
`δ_1 ↦ δ_0 / 2 + δ_2 / 2` is realised; (L-RA) excludes the first form, which a spread keeps, and
the second with `λ > 0`, which a spread raises (`lsel_spread_values`).

* `R`: the relation between laws and values (implicit)
* `hQ`, `hG`, `hmem`, `hreal`, `l1`, `lr`, `lc`, `l3`, `l4`, `hK0`, `hsh`: as in `forms_pos`
* `lRA`: (L-RA) for `R`

The result is that `R` is `−λ ld E 2^(−ρT)` with `λ > 0`, `ρ > 0`. -/
theorem forms_RA (hQ : QuasiArithRepLottery) (hG : InvariantGeneratorShift)
    (hmem : ∀ ℓ v, R ℓ v → ℓ ∈ finLotteries univ) (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, R ℓ v)
    (l1 : L1 R) (lr : Raises R) (lc : ContBounded R) (l3 : L3c R) (l4 : L4a R)
    (hK0 : psi R (Finsupp.single 0 1) = 0)
    (hsh : ∃ c : ℝ, 0 < c ∧ ∀ (x : ℝ) (k : ℕ), 1 ≤ k →
      psi R (Finsupp.single (x + c * Real.logb 2 k) 1) - psi R (Finsupp.single x 1) =
        psi R (Finsupp.single (c * Real.logb 2 k) 1) - psi R (Finsupp.single 0 1))
    (lRA : RA R) :
    ∃ lam ρ : ℝ, 0 < lam ∧ 0 < ρ ∧ OfLaw R fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) := by
  obtain ⟨v, hv⟩ := hreal (0 + Finsupp.single 1 (1 / 2 + 1 / 2)) (by
    rw [zero_add]; norm_num; exact single_mem_finLotteries (mem_univ 1))
  obtain ⟨v', hv'⟩ := hreal (0 + Finsupp.single 0 (1 / 2) + Finsupp.single 2 (1 / 2)) (by
    rw [zero_add]; exact half_mem 0 2)
  have hs : SpreadsLaw (0 + Finsupp.single (1 : ℝ) (1 / 2 + 1 / 2))
      (0 + Finsupp.single (0 : ℝ) (1 / 2) + Finsupp.single 2 (1 / 2)) :=
    ⟨0, 1, 0, 2, 1 / 2, 1 / 2, fun _ => le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, rfl, rfl⟩
  have hlt := lRA _ _ _ _ hv hv' hs
  rcases forms_pos hQ hG hmem hreal l1 lr lc l3 l4 hK0 hsh with
    ⟨lam, -, h⟩ | ⟨lam, ρ, hl, hρ, h⟩ | h
  · have e1 := h _ _ hv
    have e2 := h _ _ hv'
    simp only at e1 e2
    rw [(lsel_spread_values hs).1] at e2
    rw [e1, e2] at hlt
    exact absurd hlt (lt_irrefl _)
  · obtain ⟨h0, h1⟩ := (lsel_spread_values hs).2 ρ hρ.ne
    have e1 := h _ _ hv
    have e2 := h _ _ hv'
    simp only at e1 e2
    have := Real.logb_lt_logb one_lt_two h0 h1
    rw [e1, e2] at hlt
    nlinarith
  · exact h

/-- **(L-T4) excludes the first and second forms where the values of a branch are realised
without bound**: with `μ = δ_0 / 2`, `p = 1/2` and every branch `δ_y / 2` realised, the first
form rises by `λ p (y − y₀)` and the second by at least `|λ|` times `ld p − ρy`.

* `R`: the relation between laws and values (implicit)
* `hreal`: every lottery on the real line is realised
* `lT4`: (L-T4) for `R`

The result is that `R` has neither the first nor the second form, with any `λ ≠ 0`. -/
theorem not_first_second_of_T4 (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, R ℓ v) (lT4 : T4 R) :
    (¬ ∃ lam : ℝ, lam ≠ 0 ∧ OfLaw R fun ℓ => lam * ℓ.sum fun x w => w * x) ∧
    (¬ ∃ lam ρ : ℝ, lam ≠ 0 ∧ ρ < 0 ∧ OfLaw R fun ℓ =>
      lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) := by
  obtain ⟨μ, hμdef⟩ : ∃ μ : Meas ℝ ℝ, μ = Finsupp.single 0 (1 / 2) := ⟨_, rfl⟩
  have hμ : ∀ u, 0 ≤ μ u := fun u => by
    rw [hμdef, Finsupp.single_apply]; split_ifs <;> norm_num
  obtain ⟨v₀, hv₀'⟩ := hreal _ (half_mem 0 0)
  have hv₀ : R (μ + Finsupp.single 0 (1 / 2)) v₀ := by rw [hμdef]; exact hv₀'
  have hbig : ∀ B : ℝ, ∃ y v : ℝ, B < y ∧ R (μ + Finsupp.single y (1 / 2)) v := fun B => by
    obtain ⟨v, hv⟩ := hreal _ (half_mem 0 (B + 1))
    exact ⟨B + 1, v, by linarith, by rw [hμdef]; exact hv⟩
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨B, hB⟩ := lT4 μ (1 / 2) 0 v₀ hμ hp (by norm_num) hv₀
  set C := |B| + |v₀|
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, hl, h⟩
    have hl' : 0 < |lam| := abs_pos.2 hl
    set E := μ.sum fun x w => w * x
    obtain ⟨y, v, hy, hv⟩ := hbig (max 0 ((C / |lam| - E) / (1 / 2)))
    have hy₀ : (0 : ℝ) ≤ y := (le_max_left _ _).trans hy.le
    have hyb : (C / |lam| - E) / (1 / 2) < y := (le_max_right _ _).trans_lt hy
    have hvv : v = lam * (E + 1 / 2 * y) := by
      rw [h _ _ hv]; beta_reduce; rw [lsel_sum_add, lsel_sum_single]
    refine lsel_not_bounded hvv ?_ (hB y v hy₀ hv)
    rw [div_lt_iff₀ hp] at hyb
    have : C / |lam| < E + 1 / 2 * y := by linarith
    rwa [div_lt_iff₀ hl', mul_comm] at this
  · rintro ⟨lam, ρ, hl, hρ, h⟩
    have hl' : 0 < |lam| := abs_pos.2 hl
    set A := μ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))
    have hA : 0 ≤ A := lsel_sum_nonneg hμ (lsel_exp_pos ρ)
    obtain ⟨y, v, hy, hv⟩ := hbig (max 0 ((C / |lam| - Real.logb 2 (1 / 2)) / (-ρ)))
    have hy₀ : (0 : ℝ) ≤ y := (le_max_left _ _).trans hy.le
    have hyb : (C / |lam| - Real.logb 2 (1 / 2)) / (-ρ) < y := (le_max_right _ _).trans_lt hy
    have hvv : v = lam * Real.logb 2 (A + 1 / 2 * (2 : ℝ) ^ (-(ρ * y))) := by
      rw [h _ _ hv]; beta_reduce; rw [lsel_sum_add, lsel_sum_single]
    refine lsel_not_bounded hvv ?_ (hB y v hy₀ hv)
    have hfy := lsel_exp_pos ρ y
    have hlow : Real.logb 2 (1 / 2) + -(ρ * y) ≤
        Real.logb 2 (A + 1 / 2 * (2 : ℝ) ^ (-(ρ * y))) := by
      have e : Real.logb 2 (1 / 2 * (2 : ℝ) ^ (-(ρ * y))) = Real.logb 2 (1 / 2) + -(ρ * y) := by
        rw [Real.logb_mul hp.ne' hfy.ne', Real.logb_rpow (by norm_num) (by norm_num)]
      rw [← e]
      exact Real.logb_le_logb_of_le one_lt_two (mul_pos hp hfy) (by linarith)
    rw [div_lt_iff₀ (neg_pos.2 hρ)] at hyb
    have : C / |lam| < Real.logb 2 (A + 1 / 2 * (2 : ℝ) ^ (-(ρ * y))) := by nlinarith
    rwa [div_lt_iff₀ hl', mul_comm] at this

/-- **With (L-T4), the third form**: (L-T4) excludes the first and the second forms
(`not_first_second_of_T4`).

* `R`: the relation between laws and values (implicit)
* `hQ`, `hG`, `hmem`, `hreal`, `l1`, `lr`, `lc`, `l3`, `l4`, `hK0`, `hsh`: as in `forms_pos`
* `lT4`: (L-T4) for `R`

The result is that `R` is `−λ ld E 2^(−ρT)` with `λ ≠ 0`, `ρ > 0`. -/
theorem forms_T4 (hQ : QuasiArithRepLottery) (hG : InvariantGeneratorShift)
    (hmem : ∀ ℓ v, R ℓ v → ℓ ∈ finLotteries univ) (hreal : ∀ ℓ ∈ finLotteries univ, ∃ v, R ℓ v)
    (l1 : L1 R) (lr : Raises R) (lc : ContBounded R) (l3 : L3c R) (l4 : L4a R)
    (hK0 : psi R (Finsupp.single 0 1) = 0)
    (hsh : ∃ c : ℝ, 0 < c ∧ ∀ (x : ℝ) (k : ℕ), 1 ≤ k →
      psi R (Finsupp.single (x + c * Real.logb 2 k) 1) - psi R (Finsupp.single x 1) =
        psi R (Finsupp.single (c * Real.logb 2 k) 1) - psi R (Finsupp.single 0 1))
    (lT4 : T4 R) :
    ∃ lam ρ : ℝ, lam ≠ 0 ∧ 0 < ρ ∧ OfLaw R fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) := by
  obtain ⟨hn1, hn2⟩ := not_first_second_of_T4 hreal lT4
  rcases forms_pos hQ hG hmem hreal l1 lr lc l3 l4 hK0 hsh with
    ⟨lam, hl, h⟩ | ⟨lam, ρ, hl, hρ, h⟩ | ⟨lam, ρ, hl, hρ, h⟩
  · exact absurd ⟨lam, hl.ne', h⟩ hn1
  · exact absurd ⟨lam, ρ, hl.ne', hρ, h⟩ hn2
  · exact ⟨lam, ρ, hl.ne', hρ, h⟩

end LCore

end SafeAgents
