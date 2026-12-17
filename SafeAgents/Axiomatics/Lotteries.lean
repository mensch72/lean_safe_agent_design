import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Order.Monotone.Union
import Mathlib.Topology.Instances.Real.Lemmas
import SafeAgents.Axiomatics.Classical
import SafeAgents.Axiomatics.Steps

/-!
# Lotteries: the extension over a gap (F5) and the replacement of a common part (F6)

Steps F5 and F6 of the necessity proof of `FirstTheoremGAC` (`notes/phase-a-gac-ip.md`,
Section 3, items (G) to (I), and Section 9; plan task 3.8 (d)): statements on a real function `Φ`
of lotteries, with no model, over ℝ (decision 15). The lotteries are those of the named
hypothesis `QuasiArithRepLottery` (`Axiomatics/Classical`): finitely supported weights
`ℓ : ℝ →₀ ℝ`, non-negative and of total 1 (`finLotteries S`), with the mass `ℓ.sum fun _ w => w`
and the expectation `ℓ.sum fun x w => w * f x` written out as there.

* **F5** (Section 3, items (H) and (I)). `gapRetract b c` is the map `T` of item (H): linear, with
  `T δ_x = δ_x` outside `(b, c)` and `T δ_x = t δ_c + (1 − t) δ_b`, `t = (x − b) / (c − b)`, for
  `x ∈ (b, c)` (`gapLottery`); it fixes the lotteries on `V = [a, b] ∪ {c}`
  (`gapRetract_eq_self`) and maps those on `[a, c]` to those on `V` (`gapRetract_mem`).
  `lotteryExp_image_Icc` (item (I)): the expectations of a monotone `f` over the lotteries on
  `[a, c]` fill `[f a, f c]`. `lotteryRep_gap`: given `QuasiArithRepLottery`, a `Φ` that meets
  its four hypotheses on `V`, a set that is not `OrdConnected` (continuity on the sure outcomes
  asked on `[a, b]` only), has the form `Φ ℓ = F (E_ℓ f)` on the lotteries on `V`, with `f`
  continuous and strictly increasing on `[a, c]` and `F` on `[f a, f c]`. For step T1 with
  `a = 0`, `b = γ_C`, `c = 1`, where these are the sets of `GACForm`.
* **F6** (Section 3, item (G)). `replace_common_part`: the replacement of one atom (the form of
  (C6a)) gives the replacement of a common part `ρ` by any `ρ'` of the same mass. With F1
  (`lagSign_le_iff`) and continuity along mixtures, `lotteryIndep_of_replace` gives the
  independence that `QuasiArithRepLottery` and `lotteryRep_gap` ask (the second part of item
  (G)). For step T1, with `S = V`.
* By-products: the mass and the expectation are additive and homogeneous (`lotteryMass_add` to
  `lotteryExp_single`); sure outcomes and mixtures are lotteries (`single_mem_finLotteries`,
  `mix_mem_finLotteries`, `finLotteries_mono`); under independence, more weight on the better of
  two lotteries is better (`mix_strictMonoOn`).

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`); `lotteryRep_gap` under its named hypothesis, taken as an
argument (rule 8a).

**Mathlib and what is new.** Mathlib has finitely supported functions (`Finsupp`) and their
linear combinations (`Finsupp.linearCombination`, of which `gapRetract` is one), but no
lotteries, mixture sets or expected-utility results. All statements here are new; the proofs use
Mathlib's lemmas on sums and supports of `Finsupp`, `StrictMonoOn.union` and
`ContinuousOn.union_of_isClosed` (to join `[a, b]` and `[b, c]`), and the tactic `module` for
identities between mixtures.

**Proofs.** F5 follows the note: `Φ ∘ T` meets the hypotheses of `QuasiArithRepLottery` on
`[a, c]`. On `[a, b]` its sure outcomes are those of `Φ`; on `[b, c]` they are the mixtures of
`δ_b` and `δ_c`, strictly increasing (`mix_strictMonoOn`, by independence, where the note raises
the mass on 1) and continuous in the weight; mixtures and independence pass through the linear
`T`. F6 builds the coupling of `ρ` and `ρ'` one atom at a time: the weight `min (ρ x) (ρ' y)`
moves from `x` to `y`, by induction on the sizes of the two supports; every intermediate law is a
lottery on `S`, as all parts are non-negative. The second part of item (G) follows the note, with
`u t = Φ (t ℓ₂ + (1 − t) ℓ₁)` and F1.
-/

namespace SafeAgents
open Set

/-! ### Mass, expectation, mixtures -/

/-- the mass `∑ₓ ℓ x` is additive: `|ℓ₁ + ℓ₂| = |ℓ₁| + |ℓ₂|`, the mass of a finitely supported
weight `ℓ` being its total weight `ℓ.sum fun _ w => w`.

* `ℓ₁`, `ℓ₂`: the two finitely supported weights on the real line that are added

The result is the equation of the mass of the sum with the sum of the masses. -/
theorem lotteryMass_add (ℓ₁ ℓ₂ : ℝ →₀ ℝ) :
    ((ℓ₁ + ℓ₂).sum fun _ w => w) = (ℓ₁.sum fun _ w => w) + ℓ₂.sum fun _ w => w :=
  Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl

/-- the mass of a difference: `|ℓ₁ - ℓ₂| = |ℓ₁| - |ℓ₂|`.

* `ℓ₁`, `ℓ₂`: the finitely supported weights; `ℓ₂` is subtracted from `ℓ₁`

The result is the equation of the mass of the difference with the difference of the masses. -/
theorem lotteryMass_sub (ℓ₁ ℓ₂ : ℝ →₀ ℝ) :
    ((ℓ₁ - ℓ₂).sum fun _ w => w) = (ℓ₁.sum fun _ w => w) - ℓ₂.sum fun _ w => w :=
  Finsupp.sum_sub_index fun _ _ _ => rfl

/-- the mass is homogeneous: `|r ℓ| = r |ℓ|`.

* `r`: the real factor
* `ℓ`: the finitely supported weight that is scaled

The result is the equation of the mass of `r • ℓ` with `r` times the mass of `ℓ`. -/
theorem lotteryMass_smul (r : ℝ) (ℓ : ℝ →₀ ℝ) :
    ((r • ℓ).sum fun _ w => w) = r * ℓ.sum fun _ w => w := by
  rw [Finsupp.sum_smul_index' fun _ => rfl, Finsupp.mul_sum]
  rfl

/-- the mass of one atom: the weight `w δ_x` (`Finsupp.single x w`) has mass `w`.

* `x`: the point of the atom
* `w`: its weight

The result is the equation of the mass with `w`. -/
theorem lotteryMass_single (x w : ℝ) : ((Finsupp.single x w).sum fun _ v => v) = w :=
  Finsupp.sum_single_index rfl

/-- the expectation `∑ₓ ℓ x · f x` is additive in the lottery:
`E_{ℓ₁ + ℓ₂} f = E_{ℓ₁} f + E_{ℓ₂} f`.

* `f`: the real function whose expectation is taken
* `ℓ₁`, `ℓ₂`: the finitely supported weights that are added

The result is the equation of the expectation under the sum with the sum of the expectations. -/
theorem lotteryExp_add (f : ℝ → ℝ) (ℓ₁ ℓ₂ : ℝ →₀ ℝ) :
    ((ℓ₁ + ℓ₂).sum fun x w => w * f x) =
      (ℓ₁.sum fun x w => w * f x) + ℓ₂.sum fun x w => w * f x :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

/-- the expectation is homogeneous in the lottery: `E_{r ℓ} f = r E_ℓ f`.

* `f`: the real function whose expectation is taken
* `r`: the real factor
* `ℓ`: the finitely supported weight that is scaled

The result is the equation of the expectation under `r • ℓ` with `r` times that under `ℓ`. -/
theorem lotteryExp_smul (f : ℝ → ℝ) (r : ℝ) (ℓ : ℝ →₀ ℝ) :
    ((r • ℓ).sum fun x w => w * f x) = r * ℓ.sum fun x w => w * f x := by
  rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
  simp only [smul_eq_mul, mul_assoc]

/-- the expectation under one atom: `E_{w δ_x} f = w f(x)`.

* `f`: the real function whose expectation is taken
* `x`: the point of the atom
* `w`: its weight

The result is the equation of the expectation with `w * f x`. -/
theorem lotteryExp_single (f : ℝ → ℝ) (x w : ℝ) :
    ((Finsupp.single x w).sum fun y v => v * f y) = w * f x :=
  Finsupp.sum_single_index (zero_mul _)

/-- a sure outcome in `S` is a lottery on `S`: `δ_x ∈ finLotteries S`.

* `S`: the set of outcomes
* `x`: the outcome
* `hx`: `x` is in `S`

The result is that the point mass at `x` (`Finsupp.single x 1`) is a lottery on `S`. -/
theorem single_mem_finLotteries {S : Set ℝ} {x : ℝ} (hx : x ∈ S) :
    Finsupp.single x 1 ∈ finLotteries S := by
  refine ⟨fun z => ?_, lotteryMass_single x 1, fun z hz => ?_⟩
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num
  · have := Finsupp.support_single_subset hz
    rw [Finset.mem_singleton] at this
    exact this ▸ hx

/-- a mixture `α ℓ₁ + (1 − α) ℓ₂`, `α ∈ [0, 1]`, of two lotteries on `S` is one.

* `S`: the set of outcomes
* `ℓ₁`, `ℓ₂`: the two lotteries that are mixed
* `h₁`, `h₂`: `ℓ₁` and `ℓ₂` are lotteries on `S`
* `α`: the weight of `ℓ₁` in the mixture
* `hα`: `α ∈ [0, 1]`

The result is that the mixture is a lottery on `S`. -/
theorem mix_mem_finLotteries {S : Set ℝ} {ℓ₁ ℓ₂ : ℝ →₀ ℝ} (h₁ : ℓ₁ ∈ finLotteries S)
    (h₂ : ℓ₂ ∈ finLotteries S) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    α • ℓ₁ + (1 - α) • ℓ₂ ∈ finLotteries S := by
  obtain ⟨n₁, m₁, s₁⟩ := h₁
  obtain ⟨n₂, m₂, s₂⟩ := h₂
  refine ⟨fun z => ?_, ?_, fun z hz => ?_⟩
  · simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα.1 (n₁ z)) (mul_nonneg (by linarith [hα.2]) (n₂ z))
  · rw [lotteryMass_add, lotteryMass_smul, lotteryMass_smul, m₁, m₂]
    ring
  · rcases Finset.mem_union.1 (Finsupp.support_add hz) with h | h
    · exact s₁ z (Finsupp.support_smul h)
    · exact s₂ z (Finsupp.support_smul h)

/-- a lottery on `S` is a lottery on every larger set.

* `S`, `T`: the smaller and the larger set of outcomes
* `h`: `S ⊆ T`

The result is the inclusion `finLotteries S ⊆ finLotteries T`. -/
theorem finLotteries_mono {S T : Set ℝ} (h : S ⊆ T) : finLotteries S ⊆ finLotteries T :=
  fun _ hℓ => ⟨hℓ.1, hℓ.2.1, fun x hx => h (hℓ.2.2 x hx)⟩

/-- **More weight on the better lottery is better**: under the independence of
`QuasiArithRepLottery` on the lotteries on `S`, if `Φ ℓ₂ < Φ ℓ₁`, then
`t ↦ Φ (t ℓ₁ + (1 − t) ℓ₂)` is strictly increasing on `[0, 1]`.

A standard step towards the expected-utility theorem; not in Mathlib. Used by F5 on `[b, c]`. New
here: the statement and the proof (`M_t` beats `M_0 = ℓ₂` by independence with the common part
`ℓ₂`, and `M_s`, `s < t`, is the mixture of `ℓ₂` and `M_t` with weight `s / t` on `M_t`).

* `S`: the set of outcomes
* `Φ`: the real function of lotteries (the preference's value)
* `hind`: the independence of `QuasiArithRepLottery` on `S`: for lotteries `ℓ₁`, `ℓ₂`, `ρ` on `S`
  and `α ∈ (0, 1)`, `Φ ℓ₁ ≤ Φ ℓ₂` if and only if `Φ (α ℓ₁ + (1 - α) ρ) ≤ Φ (α ℓ₂ + (1 - α) ρ)`
* `ℓ₁`, `ℓ₂`: the better and the worse lottery
* `h₁`, `h₂`: `ℓ₁` and `ℓ₂` are lotteries on `S`
* `h`: `Φ ℓ₂ < Φ ℓ₁`

The result is that `t ↦ Φ (t ℓ₁ + (1 − t) ℓ₂)` is strictly increasing on `[0, 1]`. -/
theorem mix_strictMonoOn {S : Set ℝ} {Φ : (ℝ →₀ ℝ) → ℝ}
    (hind : ∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S, ∀ ρ ∈ finLotteries S,
      ∀ α ∈ Ioo (0 : ℝ) 1,
      (Φ ℓ₁ ≤ Φ ℓ₂ ↔ Φ (α • ℓ₁ + (1 - α) • ρ) ≤ Φ (α • ℓ₂ + (1 - α) • ρ)))
    {ℓ₁ ℓ₂ : ℝ →₀ ℝ} (h₁ : ℓ₁ ∈ finLotteries S) (h₂ : ℓ₂ ∈ finLotteries S)
    (h : Φ ℓ₂ < Φ ℓ₁) :
    StrictMonoOn (fun t : ℝ => Φ (t • ℓ₁ + (1 - t) • ℓ₂)) (Icc 0 1) := by
  have hab : ∀ t ∈ Ioc (0 : ℝ) 1, Φ ℓ₂ < Φ (t • ℓ₁ + (1 - t) • ℓ₂) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa using h
    · have := (hind ℓ₁ h₁ ℓ₂ h₂ ℓ₂ h₂ t ⟨ht.1, ht1⟩).not
      rw [← add_smul, add_sub_cancel, one_smul] at this
      rw [not_le, not_le] at this
      exact this.1 h
  intro s hs t ht hst
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · simpa using hab t ⟨hs.1.trans_lt hst, ht.2⟩
  · have ht0 : 0 < t := hs0.trans hst
    have hM : t • ℓ₁ + (1 - t) • ℓ₂ ∈ finLotteries S := mix_mem_finLotteries h₁ h₂ ⟨ht0.le, ht.2⟩
    have hα : 1 - s / t ∈ Ioo (0 : ℝ) 1 :=
      ⟨by rw [sub_pos, div_lt_one ht0]; exact hst, by have := div_pos hs0 ht0; linarith⟩
    have := (hind _ hM ℓ₂ h₂ _ hM (1 - s / t) hα).not
    rw [← add_smul, add_sub_cancel, one_smul,
      show (1 - s / t) • ℓ₂ + (1 - (1 - s / t)) • (t • ℓ₁ + (1 - t) • ℓ₂) =
        s • ℓ₁ + (1 - s) • ℓ₂ by
        ext z
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
        field_simp
        ring] at this
    rw [not_le, not_le] at this
    exact this.1 (hab t ⟨ht0, ht.2⟩)

/-! ### F5: the map `T` -/

/-- **the image `T δ_x` of a sure outcome**: `δ_x` outside `(b, c)`; for `x ∈ (b, c)`, the mixture
`t δ_c + (1 − t) δ_b` with `t = (x − b) / (c − b)`, whose mean is `x` (the note's Section 3,
item (H), with `b = γ_C`, `c = 1`).

* `b`, `c`: the ends of the gap `(b, c)`
* `x`: the outcome whose image is taken

The result is a finitely supported weight on ℝ, a lottery on `{x}` or on `{b, c}`. -/
noncomputable def gapLottery (b c x : ℝ) : ℝ →₀ ℝ :=
  if b < x ∧ x < c then
    ((x - b) / (c - b)) • Finsupp.single c 1 + (1 - (x - b) / (c - b)) • Finsupp.single b 1
  else Finsupp.single x 1

/-- **the map `T` of the note's Section 3, item (H)**: the linear map on finitely supported
weights with `T δ_x = gapLottery b c x`, an instance of Mathlib's `Finsupp.linearCombination`.
For `a ≤ b < c` it maps the lotteries on `[a, c]` to lotteries on `[a, b] ∪ {c}`
(`gapRetract_mem`) and fixes these (`gapRetract_eq_self`).  Mathematically
`T ℓ = ∑ₓ ℓ(x) T δ_x`.

* `b`, `c`: the ends of the gap `(b, c)` whose points are spread to `b` and `c`

The result is a real-linear map from the finitely supported weights on ℝ to themselves. -/
noncomputable def gapRetract (b c : ℝ) : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ →₀ ℝ :=
  Finsupp.linearCombination ℝ (gapLottery b c)

/-- `T δ_x`: the image of a sure outcome under `gapRetract b c` is `gapLottery b c x`.

* `b`, `c`: the ends of the gap
* `x`: the outcome

The result is the equation `T δ_x = gapLottery b c x`. -/
theorem gapRetract_single (b c x : ℝ) :
    gapRetract b c (Finsupp.single x 1) = gapLottery b c x := by
  rw [gapRetract, Finsupp.linearCombination_single, one_smul]

/-- outside `(b, c)`, `T δ_x = δ_x`.

* `b`, `c`: the ends of the gap
* `x`: the outcome
* `h`: `x` is not in `(b, c)`

The result is the equation `gapLottery b c x = δ_x`. -/
theorem gapLottery_of_not {b c x : ℝ} (h : ¬(b < x ∧ x < c)) :
    gapLottery b c x = Finsupp.single x 1 := ite_eq_right h

/-- on `[b, c]`, `T δ_x` is the mixture of `δ_c` and `δ_b` with weight `(x − b) / (c − b)`
(also at the ends `x = b` and `x = c`, where the mixture is `δ_b` or `δ_c`).

* `b`, `c`: the ends of the gap
* `x`: the outcome
* `hbc`: `b < c`
* `hx`: `x ∈ [b, c]`

The result is the equation of `gapLottery b c x` with that mixture. -/
theorem gapLottery_Icc {b c x : ℝ} (hbc : b < c) (hx : x ∈ Icc b c) :
    gapLottery b c x =
      ((x - b) / (c - b)) • Finsupp.single c 1 + (1 - (x - b) / (c - b)) • Finsupp.single b 1 := by
  by_cases h : b < x ∧ x < c
  · exact ite_eq_left h
  · rw [gapLottery_of_not h]
    rcases eq_or_lt_of_le hx.1 with rfl | h1
    · simp
    · have : x = c := le_antisymm hx.2 (not_lt.1 fun h2 => h ⟨h1, h2⟩)
      subst this
      have : x - b ≠ 0 := sub_ne_zero.2 hbc.ne'
      simp [div_self this]

/-- `T` fixes the weights with no point in `(b, c)`, so the lotteries on `[a, b] ∪ {c}`.

* `b`, `c`: the ends of the gap
* `ℓ`: the finitely supported weight
* `h`: no point of the support of `ℓ` lies in `(b, c)`

The result is the equation `gapRetract b c ℓ = ℓ`. -/
theorem gapRetract_eq_self {b c : ℝ} {ℓ : ℝ →₀ ℝ} (h : ∀ x ∈ ℓ.support, ¬(b < x ∧ x < c)) :
    gapRetract b c ℓ = ℓ := by
  rw [gapRetract, Finsupp.linearCombination_apply]
  conv_rhs => rw [← Finsupp.sum_single ℓ]
  refine Finsupp.sum_congr fun x hx => ?_
  rw [gapLottery_of_not (h x hx), Finsupp.smul_single_one]

/-- `T` commutes with mixtures (it is linear).

* `b`, `c`: the ends of the gap
* `α`: the weight of `ℓ₁` in the mixture (any real)
* `ℓ₁`, `ℓ₂`: the finitely supported weights that are mixed

The result is `T (α ℓ₁ + (1 − α) ℓ₂) = α T ℓ₁ + (1 − α) T ℓ₂`. -/
theorem gapRetract_mix (b c α : ℝ) (ℓ₁ ℓ₂ : ℝ →₀ ℝ) :
    gapRetract b c (α • ℓ₁ + (1 - α) • ℓ₂) =
      α • gapRetract b c ℓ₁ + (1 - α) • gapRetract b c ℓ₂ := by
  rw [map_add, map_smul, map_smul]

/-- the weights of `T δ_x` are non-negative when `b < c`.

* `b`, `c`: the ends of the gap
* `hbc`: `b < c`
* `x`: the outcome whose image is taken
* `z`: the point at which the weight is read

The result is `0 ≤ (gapLottery b c x) z`. -/
private theorem gapLottery_nonneg {b c : ℝ} (hbc : b < c) (x z : ℝ) :
    0 ≤ gapLottery b c x z := by
  unfold gapLottery
  split_ifs with h
  · have hcb : 0 < c - b := sub_pos.2 hbc
    have h0 : 0 ≤ (x - b) / (c - b) := div_nonneg (by linarith [h.1]) hcb.le
    have h1 : (x - b) / (c - b) ≤ 1 := by rw [div_le_one hcb]; linarith [h.2]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs <;> nlinarith
  · rw [Finsupp.single_apply]
    split_ifs <;> norm_num

/-- `T δ_x` has mass 1.

* `b`, `c`: the ends of the gap
* `x`: the outcome whose image is taken

The result is that the weights of `gapLottery b c x` sum to 1. -/
private theorem gapLottery_mass (b c x : ℝ) : ((gapLottery b c x).sum fun _ w => w) = 1 := by
  unfold gapLottery
  split_ifs
  · rw [lotteryMass_add, lotteryMass_smul, lotteryMass_smul, lotteryMass_single,
      lotteryMass_single]
    ring
  · exact lotteryMass_single x 1

/-- for `a ≤ b` and `x ∈ [a, c]`, `T δ_x` is supported in `[a, b] ∪ {c}`.

* `a`, `b`, `c`: the lower end of the outcomes, and the ends of the gap
* `hab`: `a ≤ b`
* `x`: the outcome whose image is taken
* `hx`: `x ∈ [a, c]`
* `z`: the point; the unnamed hypothesis after it says that `z` is in the support of
  `gapLottery b c x`

The result is `z ∈ [a, b] ∪ {c}`. -/
private theorem gapLottery_support {a b c : ℝ} (hab : a ≤ b) {x : ℝ} (hx : x ∈ Icc a c) :
    ∀ z ∈ (gapLottery b c x).support, z ∈ Icc a b ∪ {c} := by
  intro z hz
  unfold gapLottery at hz
  split_ifs at hz with h
  · rcases Finset.mem_union.1 (Finsupp.support_add hz) with h' | h'
    · have := Finsupp.support_single_subset (Finsupp.support_smul h')
      rw [Finset.mem_singleton] at this
      exact Or.inr this
    · have := Finsupp.support_single_subset (Finsupp.support_smul h')
      rw [Finset.mem_singleton] at this
      exact Or.inl ⟨this ▸ hab, this ▸ le_rfl⟩
  · have := Finsupp.support_single_subset hz
    rw [Finset.mem_singleton] at this
    subst this
    rcases le_or_gt z b with hzb | hzb
    · exact Or.inl ⟨hx.1, hzb⟩
    · exact Or.inr (le_antisymm hx.2 (not_lt.1 fun h2 => h ⟨hzb, h2⟩))

/-- `T` maps the lotteries on `[a, c]` to lotteries on `[a, b] ∪ {c}`, for `a ≤ b < c`.

* `a`, `b`, `c`: the lower end of the outcomes, and the ends of the gap
* `hab`: `a ≤ b`
* `hbc`: `b < c`
* `ℓ`: the lottery that is mapped
* `hℓ`: `ℓ` is a lottery on `[a, c]`

The result is that `gapRetract b c ℓ` is a lottery on `[a, b] ∪ {c}`. -/
theorem gapRetract_mem {a b c : ℝ} (hab : a ≤ b) (hbc : b < c) {ℓ : ℝ →₀ ℝ}
    (hℓ : ℓ ∈ finLotteries (Icc a c)) : gapRetract b c ℓ ∈ finLotteries (Icc a b ∪ {c}) := by
  obtain ⟨hn, hm, hs⟩ := hℓ
  rw [gapRetract, Finsupp.linearCombination_apply]
  refine ⟨fun z => ?_, ?_, fun z hz => ?_⟩
  · rw [Finsupp.sum_apply]
    exact Finset.sum_nonneg fun x _ => by
      simp only [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (hn x) (gapLottery_nonneg hbc x z)
  · rw [Finsupp.sum_sum_index (fun _ => rfl) fun _ _ _ => rfl, ← hm]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [lotteryMass_smul, gapLottery_mass, mul_one]
  · obtain ⟨x, hx, hz⟩ := Finset.mem_biUnion.1 (Finsupp.support_sum hz)
    exact gapLottery_support hab (hs x hx) z (Finsupp.support_smul hz)

/-! ### F5: the image of the expectations -/

/-- **The expectations of a monotone function fill the interval of its values**: for `a ≤ c` and
`f` monotone on `[a, c]`, the set of the expectations `∑ₓ ℓ x · f x` over the lotteries on
`[a, c]` is `[f a, f c]`.

The note's Section 3, item (I), with `[a, c] = [0, 1]`: it turns the sets on which
`QuasiArithRepLottery` gives `F` continuous and strictly increasing into the interval of
`GACForm`. Not in Mathlib. New here: the statement and the proof (bounds from `f a ≤ f x ≤ f c`;
every value is the expectation under a mixture of `δ_a` and `δ_c`).

* `f`: the real function whose expectations are taken
* `a`, `c`: the ends of the interval of outcomes
* `hac`: `a ≤ c`
* `hf`: `f` is monotone on `[a, c]`

The result is the equation of the image set with `[f a, f c]`. -/
theorem lotteryExp_image_Icc {f : ℝ → ℝ} {a c : ℝ} (hac : a ≤ c) (hf : MonotoneOn f (Icc a c)) :
    (fun ℓ : ℝ →₀ ℝ => ℓ.sum fun x w => w * f x) '' finLotteries (Icc a c) =
      Icc (f a) (f c) := by
  have ha : a ∈ Icc a c := ⟨le_rfl, hac⟩
  have hc : c ∈ Icc a c := ⟨hac, le_rfl⟩
  ext y
  constructor
  · rintro ⟨ℓ, ⟨hn, hm, hs⟩, rfl⟩
    constructor
    · calc f a = ℓ.sum fun _ w => w * f a := by rw [← Finsupp.sum_mul, hm, one_mul]
        _ ≤ ℓ.sum fun x w => w * f x := Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (hf ha (hs x hx) (hs x hx).1) (hn x)
    · calc (ℓ.sum fun x w => w * f x) ≤ ℓ.sum fun _ w => w * f c := Finset.sum_le_sum fun x hx =>
          mul_le_mul_of_nonneg_left (hf (hs x hx) hc (hs x hx).2) (hn x)
        _ = f c := by rw [← Finsupp.sum_mul, hm, one_mul]
  · rintro ⟨h1, h2⟩
    rcases eq_or_lt_of_le (h1.trans h2) with he | hlt
    · refine ⟨Finsupp.single a 1, single_mem_finLotteries ha, ?_⟩
      simp only
      rw [lotteryExp_single, one_mul]
      linarith
    · have hd : 0 < f c - f a := sub_pos.2 hlt
      have ht : (y - f a) / (f c - f a) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
      refine ⟨((y - f a) / (f c - f a)) • Finsupp.single c 1 +
        (1 - (y - f a) / (f c - f a)) • Finsupp.single a 1,
        mix_mem_finLotteries (single_mem_finLotteries hc) (single_mem_finLotteries ha) ht, ?_⟩
      simp only
      rw [lotteryExp_add, lotteryExp_smul, lotteryExp_smul, lotteryExp_single, lotteryExp_single]
      field_simp
      ring

/-! ### F5: the hypotheses of the lottery theorem for `Φ ∘ T` -/

section Transfer

variable {a b c : ℝ} {Φ : (ℝ →₀ ℝ) → ℝ}

/-- at or below the lower end of the gap, `T δ_x = δ_x`.

* `b`, `c`: the ends of the gap (section variables)
* `x`: the outcome
* `hx`: `x ≤ b`

The result is the equation `gapLottery b c x = δ_x`. -/
private theorem gapLottery_of_le {x : ℝ} (hx : x ≤ b) :
    gapLottery b c x = Finsupp.single x 1 :=
  gapLottery_of_not fun h => not_lt.2 hx h.1

/-- F5, monotonicity: if `Φ` is strictly increasing on the sure outcomes of `V = [a, b] ∪ {c}`
and independent on `V`, then `x ↦ Φ (T δ_x)` is strictly increasing on `[a, c]`.

* `a`, `b`, `c`: the outcomes are `V = [a, b] ∪ {c}`, with the gap `(b, c)` (section variables)
* `Φ`: the real function of lotteries (a section variable)
* `hab`: `a ≤ b`
* `hbc`: `b < c`
* `hmono`: `Φ` is strictly increasing on the sure outcomes `δ_x`, `x ∈ V`
* `hind`: independence on `V`: for lotteries `ℓ₁`, `ℓ₂`, `ρ` on `V` and `α ∈ (0, 1)`,
  `Φ ℓ₁ ≤ Φ ℓ₂` if and only if `Φ (α ℓ₁ + (1 − α) ρ) ≤ Φ (α ℓ₂ + (1 − α) ρ)`
* `x`: the smaller outcome; the statement goes on with `x ∈ [a, c]`, a second outcome
  `y ∈ [a, c]` and `x < y`

The result is `Φ (T δ_x) < Φ (T δ_y)`. -/
private theorem gapRetract_strictMono (hab : a ≤ b) (hbc : b < c)
    (hmono : ∀ x ∈ Icc a b ∪ {c}, ∀ y ∈ Icc a b ∪ {c}, x < y →
      Φ (Finsupp.single x 1) < Φ (Finsupp.single y 1))
    (hind : ∀ ℓ₁ ∈ finLotteries (Icc a b ∪ {c}), ∀ ℓ₂ ∈ finLotteries (Icc a b ∪ {c}),
      ∀ ρ ∈ finLotteries (Icc a b ∪ {c}), ∀ α ∈ Ioo (0 : ℝ) 1,
      (Φ ℓ₁ ≤ Φ ℓ₂ ↔ Φ (α • ℓ₁ + (1 - α) • ρ) ≤ Φ (α • ℓ₂ + (1 - α) • ρ))) :
    ∀ x ∈ Icc a c, ∀ y ∈ Icc a c, x < y →
      Φ (gapRetract b c (Finsupp.single x 1)) < Φ (gapRetract b c (Finsupp.single y 1)) := by
  have hb : b ∈ Icc a b ∪ {c} := Or.inl ⟨hab, le_rfl⟩
  have hc : c ∈ Icc a b ∪ {c} := Or.inr rfl
  have h1 : StrictMonoOn (fun x => Φ (gapLottery b c x)) (Icc a b) := fun x hx y hy hxy => by
    simp only
    rw [gapLottery_of_le hx.2, gapLottery_of_le hy.2]
    exact hmono x (Or.inl hx) y (Or.inl hy) hxy
  have hm := mix_strictMonoOn hind (single_mem_finLotteries hc) (single_mem_finLotteries hb)
    (hmono b hb c hc hbc)
  have hcb : 0 < c - b := sub_pos.2 hbc
  have hI : ∀ x ∈ Icc b c, (x - b) / (c - b) ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨div_nonneg (sub_nonneg.2 hx.1) hcb.le, (div_le_one hcb).2 (by linarith [hx.2])⟩
  have h2 : StrictMonoOn (fun x => Φ (gapLottery b c x)) (Icc b c) := fun x hx y hy hxy => by
    simp only
    rw [gapLottery_Icc hbc hx, gapLottery_Icc hbc hy]
    exact hm (hI x hx) (hI y hy) ((div_lt_div_iff_of_pos_right hcb).2 (by linarith))
  have h := h1.union h2 (isGreatest_Icc hab) (isLeast_Icc hbc.le)
  rw [Icc_union_Icc_eq_Icc hab hbc.le] at h
  intro x hx y hy hxy
  rw [gapRetract_single, gapRetract_single]
  exact h hx hy hxy

/-- F5, continuity: if `x ↦ Φ δ_x` is continuous on `[a, b]` and `Φ` is continuous along the
mixtures of lotteries on `[a, b] ∪ {c}`, then `x ↦ Φ (T δ_x)` is continuous on `[a, c]`.

* `a`, `b`, `c`: the outcomes are `[a, b] ∪ {c}`, with the gap `(b, c)` (section variables)
* `Φ`: the real function of lotteries (a section variable)
* `hab`: `a ≤ b`
* `hbc`: `b < c`
* `hcont`: `x ↦ Φ δ_x` is continuous on `[a, b]`
* `hmix`: `α ↦ Φ (α ℓ₁ + (1 − α) ℓ₂)` is continuous on `[0, 1]` for lotteries `ℓ₁`, `ℓ₂` on
  `[a, b] ∪ {c}`

The result is that `x ↦ Φ (gapRetract b c δ_x)` is continuous on `[a, c]`. -/
private theorem gapRetract_continuousOn (hab : a ≤ b) (hbc : b < c)
    (hcont : ContinuousOn (fun x : ℝ => Φ (Finsupp.single x 1)) (Icc a b))
    (hmix : ∀ ℓ₁ ∈ finLotteries (Icc a b ∪ {c}), ∀ ℓ₂ ∈ finLotteries (Icc a b ∪ {c}),
      ContinuousOn (fun α : ℝ => Φ (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1)) :
    ContinuousOn (fun x : ℝ => Φ (gapRetract b c (Finsupp.single x 1))) (Icc a c) := by
  have hb : b ∈ Icc a b ∪ {c} := Or.inl ⟨hab, le_rfl⟩
  have hc : c ∈ Icc a b ∪ {c} := Or.inr rfl
  simp only [gapRetract_single]
  have h1 : ContinuousOn (fun x => Φ (gapLottery b c x)) (Icc a b) :=
    hcont.congr fun x hx => by
      simp only
      rw [gapLottery_of_le hx.2]
  have hcb : 0 < c - b := sub_pos.2 hbc
  have h2 : ContinuousOn (fun x => Φ (gapLottery b c x)) (Icc b c) := by
    have hmaps : MapsTo (fun x : ℝ => (x - b) / (c - b)) (Icc b c) (Icc 0 1) := fun x hx =>
      ⟨div_nonneg (sub_nonneg.2 hx.1) hcb.le, (div_le_one hcb).2 (by linarith [hx.2])⟩
    refine ((hmix _ (single_mem_finLotteries hc) _ (single_mem_finLotteries hb)).comp
      (by fun_prop) hmaps).congr fun x hx => ?_
    simp only [Function.comp]
    rw [gapLottery_Icc hbc hx]
  have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc hab hbc.le] at this

end Transfer

/-! ### F5: the representation over a gap -/

/-- **F5: the expected-utility form over a gap**: given `QuasiArithRepLottery` (Q1 for
lotteries, taken as an argument, rule 8a), let `a ≤ b < c` and `V = [a, b] ∪ {c}`. A function `Φ`
of lotteries that meets the four hypotheses of `QuasiArithRepLottery` on `V` (strictly increasing
and continuous on the sure outcomes, continuous along mixtures, independent) has the form
`Φ ℓ = F (∑ₓ ℓ x · f x)` on the lotteries on `V`, with `f` continuous and strictly increasing on
`[a, c]` and `F` continuous and strictly increasing on `[f a, f c]`. Continuity on the sure
outcomes is asked on `[a, b]` only; on `V` it is the same, `c` being isolated there.

Step F5 of `notes/phase-a-gac-ip.md`, Section 9; Section 3, items (H) and (I). `V` is not
`OrdConnected`, which `QuasiArithRepLottery` asks; it is applied to `Φ ∘ T` with `T` the map
`gapRetract b c` and `S = [a, c]`, and `lotteryExp_image_Icc` gives the interval of `F`. For step
T1 with `a = 0`, `b = γ_C`, `c = 1` and `Φ` the capability of a realised law (`GACForm`); the
independence comes from `lotteryIndep_of_replace` (F6). Not in Mathlib. New here: the statement
and the proof.

* `hQ`: the named hypothesis Q1 for lotteries (`QuasiArithRepLottery`)
* `a`, `b`, `c`: the outcomes are `V = [a, b] ∪ {c}`, with the gap `(b, c)`
* `hab`: `a ≤ b`
* `hbc`: `b < c`
* `Φ`: the real function of lotteries whose form is found
* `hmono`: `Φ` is strictly increasing on the sure outcomes `δ_x`, `x ∈ V`
* `hcont`: `x ↦ Φ δ_x` is continuous on `[a, b]`
* `hmix`: `α ↦ Φ (α ℓ₁ + (1 − α) ℓ₂)` is continuous on `[0, 1]` for lotteries `ℓ₁`, `ℓ₂` on `V`
* `hind`: independence on `V`: for lotteries `ℓ₁`, `ℓ₂`, `ρ` on `V` and `α ∈ (0, 1)`,
  `Φ ℓ₁ ≤ Φ ℓ₂` if and only if `Φ (α ℓ₁ + (1 − α) ρ) ≤ Φ (α ℓ₂ + (1 − α) ρ)`

The result is the existence of `f` and `F` as above with `Φ ℓ = F (E_ℓ f)` for every lottery
`ℓ` on `V`. -/
theorem lotteryRep_gap (hQ : QuasiArithRepLottery) {a b c : ℝ} (hab : a ≤ b) (hbc : b < c)
    {Φ : (ℝ →₀ ℝ) → ℝ}
    (hmono : ∀ x ∈ Icc a b ∪ {c}, ∀ y ∈ Icc a b ∪ {c}, x < y →
      Φ (Finsupp.single x 1) < Φ (Finsupp.single y 1))
    (hcont : ContinuousOn (fun x : ℝ => Φ (Finsupp.single x 1)) (Icc a b))
    (hmix : ∀ ℓ₁ ∈ finLotteries (Icc a b ∪ {c}), ∀ ℓ₂ ∈ finLotteries (Icc a b ∪ {c}),
      ContinuousOn (fun α : ℝ => Φ (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1))
    (hind : ∀ ℓ₁ ∈ finLotteries (Icc a b ∪ {c}), ∀ ℓ₂ ∈ finLotteries (Icc a b ∪ {c}),
      ∀ ρ ∈ finLotteries (Icc a b ∪ {c}), ∀ α ∈ Ioo (0 : ℝ) 1,
      (Φ ℓ₁ ≤ Φ ℓ₂ ↔ Φ (α • ℓ₁ + (1 - α) • ρ) ≤ Φ (α • ℓ₂ + (1 - α) • ρ))) :
    ∃ f F : ℝ → ℝ, ContinuousOn f (Icc a c) ∧ StrictMonoOn f (Icc a c) ∧
      ContinuousOn F (Icc (f a) (f c)) ∧ StrictMonoOn F (Icc (f a) (f c)) ∧
      ∀ ℓ ∈ finLotteries (Icc a b ∪ {c}), Φ ℓ = F (ℓ.sum fun x w => w * f x) := by
  have hac : a ≤ c := hab.trans hbc.le
  obtain ⟨f, F, hfc, hfm, hFc, hFm, hrep⟩ := hQ (Icc a c) ordConnected_Icc
    (fun ℓ => Φ (gapRetract b c ℓ)) (gapRetract_strictMono hab hbc hmono hind)
    (gapRetract_continuousOn hab hbc hcont hmix)
    (fun ℓ₁ h₁ ℓ₂ h₂ => by
      simp only [gapRetract_mix]
      exact hmix _ (gapRetract_mem hab hbc h₁) _ (gapRetract_mem hab hbc h₂))
    (fun ℓ₁ h₁ ℓ₂ h₂ ρ hρ α hα => by
      simp only [gapRetract_mix]
      exact hind _ (gapRetract_mem hab hbc h₁) _ (gapRetract_mem hab hbc h₂) _
        (gapRetract_mem hab hbc hρ) α hα)
  rw [lotteryExp_image_Icc hac hfm.monotoneOn] at hFc hFm
  refine ⟨f, F, hfc, hfm, hFc, hFm, fun ℓ hℓ => ?_⟩
  have hsub : Icc a b ∪ {c} ⊆ Icc a c :=
    union_subset (Icc_subset_Icc_right hbc.le) (singleton_subset_iff.2 ⟨hac, le_rfl⟩)
  have hfix : gapRetract b c ℓ = ℓ := gapRetract_eq_self fun x hx h => by
    rcases hℓ.2.2 x hx with hx' | hx'
    · exact not_lt.2 hx'.2 h.1
    · exact (mem_singleton_iff.1 hx' ▸ h.2).false
  have := hrep ℓ (finLotteries_mono hsub hℓ)
  rwa [hfix] at this

/-! ### F6: the replacement of a common part -/

section Replace

/-- a non-zero finitely supported weight with non-negative weights has positive mass.

* `ρ`: the finitely supported weight
* `hρ`: its weights are non-negative
* `h`: `ρ ≠ 0`

The result is `0 < ∑ₓ ρ(x)`. -/
private theorem mass_pos_of_ne_zero {ρ : ℝ →₀ ℝ} (hρ : ∀ z, 0 ≤ ρ z) (h : ρ ≠ 0) :
    0 < ρ.sum fun _ w => w := by
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 h
  exact Finset.sum_pos' (fun z _ => hρ z)
    ⟨x, hx, lt_of_le_of_ne (hρ x) (Ne.symm (Finsupp.mem_support_iff.1 hx))⟩

/-- a finitely supported weight with non-negative weights and mass 0 is zero.

* `ρ`: the finitely supported weight
* `hρ`: its weights are non-negative
* `h`: its mass `∑ₓ ρ(x)` is 0

The result is `ρ = 0`. -/
private theorem eq_zero_of_mass_eq_zero {ρ : ℝ →₀ ℝ} (hρ : ∀ z, 0 ≤ ρ z)
    (h : (ρ.sum fun _ w => w) = 0) : ρ = 0 := by
  by_contra hne
  exact (mass_pos_of_ne_zero hρ hne).ne' h

/-- the support of a sum of two non-negative measures is the union of the supports.

* `μ`, `ν`: the two finitely supported weights
* `hμ`, `hν`: their weights are non-negative
* `z`: the point

The result is that `z` is in the support of `μ + ν` exactly when it is in one of the two. -/
private theorem mem_support_add_iff {μ ν : ℝ →₀ ℝ} (hμ : ∀ z, 0 ≤ μ z) (hν : ∀ z, 0 ≤ ν z)
    (z : ℝ) : z ∈ (μ + ν).support ↔ z ∈ μ.support ∨ z ∈ ν.support := by
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, ne_eq,
    add_eq_zero_iff_of_nonneg (hμ z) (hν z), not_and_or]

/-- the sum of two non-negative weights on `S` with total mass 1 is a lottery on `S`.

* `S`: the set of outcomes
* `μ`, `ν`: the two finitely supported weights
* `hμ`, `hν`: their weights are non-negative
* `hm`: their masses add up to 1
* `hsμ`, `hsν`: their supports lie in `S`

The result is `μ + ν ∈ finLotteries S`. -/
private theorem add_mem_finLotteries {S : Set ℝ} {μ ν : ℝ →₀ ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (hν : ∀ z, 0 ≤ ν z) (hm : (μ.sum fun _ w => w) + (ν.sum fun _ w => w) = 1)
    (hsμ : ∀ z ∈ μ.support, z ∈ S) (hsν : ∀ z ∈ ν.support, z ∈ S) :
    μ + ν ∈ finLotteries S :=
  ⟨fun z => add_nonneg (hμ z) (hν z), by rw [lotteryMass_add, hm], fun z hz =>
    ((mem_support_add_iff hμ hν z).1 hz).elim (hsμ z) (hsν z)⟩

/-- if `μ + ν` is a lottery on `S` with `μ`, `ν` non-negative, the support of `μ` lies in `S`.

* `S`: the set of outcomes
* `μ`, `ν`: the two finitely supported weights
* `hμ`, `hν`: their weights are non-negative
* `h`: `μ + ν` is a lottery on `S`
* `z`: the point; the unnamed hypothesis after it says that `z` is in the support of `μ`

The result is `z ∈ S`. -/
private theorem support_left_of_add_mem {S : Set ℝ} {μ ν : ℝ →₀ ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (hν : ∀ z, 0 ≤ ν z) (h : μ + ν ∈ finLotteries S) : ∀ z ∈ μ.support, z ∈ S :=
  fun z hz => h.2.2 z ((mem_support_add_iff hμ hν z).2 (Or.inl hz))

/-- if `μ + ν` is a lottery on `S` with `μ`, `ν` non-negative, the support of `ν` lies in `S`.

* `S`: the set of outcomes
* `μ`, `ν`: the two finitely supported weights
* `hμ`, `hν`: their weights are non-negative
* `h`: `μ + ν` is a lottery on `S`
* `z`: the point; the unnamed hypothesis after it says that `z` is in the support of `ν`

The result is `z ∈ S`. -/
private theorem support_right_of_add_mem {S : Set ℝ} {μ ν : ℝ →₀ ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (hν : ∀ z, 0 ≤ ν z) (h : μ + ν ∈ finLotteries S) : ∀ z ∈ ν.support, z ∈ S :=
  fun z hz => h.2.2 z ((mem_support_add_iff hμ hν z).2 (Or.inr hz))

/-- one atom of weight `w ≤ ρ x` taken out of `ρ` at `x` leaves non-negative weights.

* `ρ`: the finitely supported weight
* `hρ`: its weights are non-negative
* `x`: the point of the atom
* `w`: the weight taken out
* `hw`: `w ≤ ρ x`
* `z`: the point at which the weight is read

The result is that every weight of `ρ − w δ_x` is non-negative: `0 ≤ (ρ − w δ_x) z`. -/
private theorem sub_single_nonneg {ρ : ℝ →₀ ℝ} (hρ : ∀ z, 0 ≤ ρ z) {x w : ℝ} (hw : w ≤ ρ x) :
    ∀ z, 0 ≤ (ρ - Finsupp.single x w) z := by
  intro z
  rw [Finsupp.sub_apply, Finsupp.single_apply]
  split_ifs with h
  · subst h
    linarith
  · rw [sub_zero]
    exact hρ z

/-- taking an atom out of `ρ` at a point `x` of its support does not enlarge the support.

* `ρ`: the finitely supported weight
* `x`: the point of the atom
* `w`: the weight taken out
* `hx`: `x` is in the support of `ρ`

The result is that the support of `ρ − w δ_x` is contained in that of `ρ`. -/
private theorem support_sub_single {ρ : ℝ →₀ ℝ} {x w : ℝ} (hx : x ∈ ρ.support) :
    (ρ - Finsupp.single x w).support ⊆ ρ.support := by
  intro z hz
  rw [Finsupp.mem_support_iff] at hz ⊢
  intro hz'
  apply hz
  rw [Finsupp.sub_apply, hz', Finsupp.single_apply, ite_eq_right]
  · rw [sub_zero]
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hx hz'

/-- taking the whole atom `ρ(x) δ_x` out of `ρ` at a point `x` of its support makes the support
strictly smaller.

* `ρ`: the finitely supported weight
* `x`: the point of the atom
* `hx`: `x` is in the support of `ρ`

The result is that the support of `ρ − ρ(x) δ_x` is a proper subset of that of `ρ`. -/
private theorem support_sub_single_ssubset {ρ : ℝ →₀ ℝ} {x : ℝ} (hx : x ∈ ρ.support) :
    (ρ - Finsupp.single x (ρ x)).support ⊂ ρ.support := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨support_sub_single hx, fun he => ?_⟩
  have : x ∈ (ρ - Finsupp.single x (ρ x)).support := he ▸ hx
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_eq_same, sub_self] at this
  exact this rfl

/-- F6 by induction on the sizes of the two supports: `replace_common_part` for the common parts
`ρ`, `ρ'` whose supports have at most `N` points together.

* `S`: the set of outcomes
* `Φ`: the real function of lotteries
* `hrep`: the replacement of one atom, as in `replace_common_part`
* `N`: the bound on the sizes of the two supports, the variable of the induction
* `μ₁`, `μ₂`: the two parts that are compared
* `ρ`, `ρ'`: the two common parts, of equal mass; the unnamed hypotheses after them are
  `|supp ρ| + |supp ρ'| ≤ N` and those of `replace_common_part`

The result is, for every bound `N` and all `μ₁`, `μ₂`, `ρ`, `ρ'` with the hypotheses of
`replace_common_part` and `|supp ρ| + |supp ρ'| ≤ N`, the conclusion of that theorem. -/
private theorem replace_aux {S : Set ℝ} {Φ : (ℝ →₀ ℝ) → ℝ}
    (hrep : ∀ (μ₁ μ₂ : ℝ →₀ ℝ) (p x x' : ℝ), 0 < p → (∀ z, 0 ≤ μ₁ z) → (∀ z, 0 ≤ μ₂ z) →
      μ₁ + Finsupp.single x p ∈ finLotteries S → μ₂ + Finsupp.single x p ∈ finLotteries S →
      μ₁ + Finsupp.single x' p ∈ finLotteries S → μ₂ + Finsupp.single x' p ∈ finLotteries S →
      (Φ (μ₁ + Finsupp.single x p) < Φ (μ₂ + Finsupp.single x p) ↔
        Φ (μ₁ + Finsupp.single x' p) < Φ (μ₂ + Finsupp.single x' p))) :
    ∀ (N : ℕ) (μ₁ μ₂ ρ ρ' : ℝ →₀ ℝ), ρ.support.card + ρ'.support.card ≤ N →
      (∀ z, 0 ≤ μ₁ z) → (∀ z, 0 ≤ μ₂ z) → (∀ z, 0 ≤ ρ z) → (∀ z, 0 ≤ ρ' z) →
      (ρ.sum fun _ w => w) = (ρ'.sum fun _ w => w) →
      μ₁ + ρ ∈ finLotteries S → μ₂ + ρ ∈ finLotteries S →
      μ₁ + ρ' ∈ finLotteries S → μ₂ + ρ' ∈ finLotteries S →
      (Φ (μ₁ + ρ) < Φ (μ₂ + ρ) ↔ Φ (μ₁ + ρ') < Φ (μ₂ + ρ')) := by
  intro N
  induction N with
  | zero =>
    intro μ₁ μ₂ ρ ρ' hN _ _ _ _ _ _ _ _ _
    have h0 : ρ = 0 := Finsupp.support_eq_empty.1 (Finset.card_eq_zero.1 (by omega))
    have h0' : ρ' = 0 := Finsupp.support_eq_empty.1 (Finset.card_eq_zero.1 (by omega))
    rw [h0, h0']
  | succ N ih =>
    intro μ₁ μ₂ ρ ρ' hN hμ₁ hμ₂ hρ hρ' hm h₁ h₂ h₁' h₂'
    by_cases h0 : ρ = 0
    · have h0' : ρ' = 0 := eq_zero_of_mass_eq_zero hρ' (by rw [← hm, h0, Finsupp.sum_zero_index])
      rw [h0, h0']
    have h0' : ρ' ≠ 0 := fun h =>
      h0 (eq_zero_of_mass_eq_zero hρ (by rw [hm, h, Finsupp.sum_zero_index]))
    obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 h0
    obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.2 h0'
    have hx0 : 0 < ρ x := lt_of_le_of_ne (hρ x) (Ne.symm (Finsupp.mem_support_iff.1 hx))
    have hy0 : 0 < ρ' y := lt_of_le_of_ne (hρ' y) (Ne.symm (Finsupp.mem_support_iff.1 hy))
    obtain ⟨w, hw⟩ : ∃ w, w = min (ρ x) (ρ' y) := ⟨_, rfl⟩
    have hw0 : 0 < w := hw ▸ lt_min hx0 hy0
    have hwx : w ≤ ρ x := hw ▸ min_le_left _ _
    have hwy : w ≤ ρ' y := hw ▸ min_le_right _ _
    -- the two parts with one atom of weight `w` taken out
    obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀, ρ₀ = ρ - Finsupp.single x w := ⟨_, rfl⟩
    obtain ⟨ρ₀', hρ₀'⟩ : ∃ ρ₀', ρ₀' = ρ' - Finsupp.single y w := ⟨_, rfl⟩
    have hn₀ : ∀ z, 0 ≤ ρ₀ z := hρ₀ ▸ sub_single_nonneg hρ hwx
    have hn₀' : ∀ z, 0 ≤ ρ₀' z := hρ₀' ▸ sub_single_nonneg hρ' hwy
    have he : ρ = ρ₀ + Finsupp.single x w := by rw [hρ₀, sub_add_cancel]
    have he' : ρ' = ρ₀' + Finsupp.single y w := by rw [hρ₀', sub_add_cancel]
    have hm₀ : (ρ₀.sum fun _ w => w) = ρ₀'.sum fun _ w => w := by
      rw [hρ₀, hρ₀', lotteryMass_sub, lotteryMass_sub, lotteryMass_single, lotteryMass_single, hm]
    -- one of the two supports gets smaller
    have hcard : ρ₀.support.card + ρ₀'.support.card ≤ N := by
      have hs := hρ₀ ▸ support_sub_single (w := w) hx
      have hs' := hρ₀' ▸ support_sub_single (w := w) hy
      rcases min_choice (ρ x) (ρ' y) with hc | hc
      · have := Finset.card_lt_card (hρ₀ ▸ hw ▸ hc ▸ support_sub_single_ssubset hx)
        have := Finset.card_le_card hs'
        omega
      · have := Finset.card_lt_card (hρ₀' ▸ hw ▸ hc ▸ support_sub_single_ssubset hy)
        have := Finset.card_le_card hs
        omega
    -- the supports lie in `S`
    have hsy : ∀ z ∈ (Finsupp.single y w).support, z ∈ S := fun z hz => by
      rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hz)]
      exact support_right_of_add_mem hμ₁ hρ' h₁' y hy
    have hsw : ∀ z, 0 ≤ Finsupp.single y w z := fun z => by
      rw [Finsupp.single_apply]
      split_ifs
      · exact hw0.le
      · exact le_rfl
    have hs₀ : ∀ z ∈ ρ₀.support, z ∈ S := fun z hz =>
      support_right_of_add_mem hμ₁ hρ h₁ z (support_sub_single hx (hρ₀ ▸ hz))
    -- the laws between the two replacements
    have hmid : ∀ μ : ℝ →₀ ℝ, (∀ z, 0 ≤ μ z) → μ + ρ ∈ finLotteries S →
        μ + Finsupp.single y w + ρ₀ ∈ finLotteries S := by
      intro μ hμ hμρ
      refine add_mem_finLotteries (fun z => add_nonneg (hμ z) (hsw z)) hn₀ ?_ ?_ hs₀
      · rw [lotteryMass_add, lotteryMass_single, hρ₀, lotteryMass_sub, lotteryMass_single,
          ← hμρ.2.1, lotteryMass_add]
        ring
      · intro z hz
        rcases (mem_support_add_iff hμ hsw z).1 hz with hz | hz
        · exact support_left_of_add_mem hμ hρ hμρ z hz
        · exact hsy z hz
    have hmid₁ := hmid μ₁ hμ₁ h₁
    have hmid₂ := hmid μ₂ hμ₂ h₂
    calc Φ (μ₁ + ρ) < Φ (μ₂ + ρ) ↔
          Φ (μ₁ + ρ₀ + Finsupp.single x w) < Φ (μ₂ + ρ₀ + Finsupp.single x w) := by
          rw [add_assoc, add_assoc, ← he]
      _ ↔ Φ (μ₁ + ρ₀ + Finsupp.single y w) < Φ (μ₂ + ρ₀ + Finsupp.single y w) :=
          hrep _ _ w x y hw0 (fun z => add_nonneg (hμ₁ z) (hn₀ z))
            (fun z => add_nonneg (hμ₂ z) (hn₀ z)) (by rwa [add_assoc, ← he])
            (by rwa [add_assoc, ← he]) (by rwa [add_right_comm]) (by rwa [add_right_comm])
      _ ↔ Φ (μ₁ + Finsupp.single y w + ρ₀) < Φ (μ₂ + Finsupp.single y w + ρ₀) := by
          rw [add_right_comm μ₁, add_right_comm μ₂]
      _ ↔ Φ (μ₁ + Finsupp.single y w + ρ₀') < Φ (μ₂ + Finsupp.single y w + ρ₀') :=
          ih _ _ ρ₀ ρ₀' hcard (fun z => add_nonneg (hμ₁ z) (hsw z))
            (fun z => add_nonneg (hμ₂ z) (hsw z)) hn₀ hn₀' hm₀ hmid₁ hmid₂
            (by rwa [add_assoc, add_comm (Finsupp.single y w), ← he'])
            (by rwa [add_assoc, add_comm (Finsupp.single y w), ← he'])
      _ ↔ Φ (μ₁ + ρ') < Φ (μ₂ + ρ') := by
          rw [add_assoc, add_assoc, add_comm (Finsupp.single y w), ← he']

/-- **F6: the replacement of a common part**: suppose that, for non-negative `μ₁`, `μ₂`, `p > 0`
and points `x`, `x'`, when the four laws `μᵢ + p δ_x` and `μᵢ + p δ_{x'}` are lotteries on `S`,
the order of `Φ (μ₁ + p δ_x)` and `Φ (μ₂ + p δ_x)` is that of `Φ (μ₁ + p δ_{x'})` and
`Φ (μ₂ + p δ_{x'})` (the form of (C6a)). Then the same holds with a common part `ρ ≥ 0` in place
of `p δ_x`, replaced by any `ρ' ≥ 0` of the same mass.

Step F6 of `notes/phase-a-gac-ip.md`, Section 9; Section 3, item (G), first part. For step T1
with `S = [0, γ_C] ∪ {1}`, where every lottery on `S` is realised (V2), so that (C6a) gives the
hypothesis. Not in Mathlib. New here: the statement and the proof, by a coupling built one atom
at a time: the weight `min (ρ x) (ρ' y)` moves from a point `x` of `ρ` to a point `y` of `ρ'`,
and one of the two supports shrinks; the intermediate laws are lotteries on `S` since all parts
are non-negative.

* `S`: the set of outcomes
* `Φ`: the real function of lotteries
* `hrep`: the replacement of one atom: for non-negative `μ₁`, `μ₂`, `p > 0` and points `x`, `x'`
  with the four laws `μᵢ + p δ_x`, `μᵢ + p δ_{x'}` lotteries on `S`,
  `Φ (μ₁ + p δ_x) < Φ (μ₂ + p δ_x)` if and only if `Φ (μ₁ + p δ_{x'}) < Φ (μ₂ + p δ_{x'})`
* `μ₁`, `μ₂`: the two parts that differ
* `ρ`, `ρ'`: the common part and its replacement
* `hμ₁`, `hμ₂`, `hρ`, `hρ'`: the weights of `μ₁`, `μ₂`, `ρ`, `ρ'` are non-negative
* `hm`: `ρ` and `ρ'` have the same mass
* `h₁`, `h₂`: `μ₁ + ρ` and `μ₂ + ρ` are lotteries on `S`
* `h₁'`, `h₂'`: `μ₁ + ρ'` and `μ₂ + ρ'` are lotteries on `S`

The result is `Φ (μ₁ + ρ) < Φ (μ₂ + ρ) ↔ Φ (μ₁ + ρ') < Φ (μ₂ + ρ')`. -/
theorem replace_common_part {S : Set ℝ} {Φ : (ℝ →₀ ℝ) → ℝ}
    (hrep : ∀ (μ₁ μ₂ : ℝ →₀ ℝ) (p x x' : ℝ), 0 < p → (∀ z, 0 ≤ μ₁ z) → (∀ z, 0 ≤ μ₂ z) →
      μ₁ + Finsupp.single x p ∈ finLotteries S → μ₂ + Finsupp.single x p ∈ finLotteries S →
      μ₁ + Finsupp.single x' p ∈ finLotteries S → μ₂ + Finsupp.single x' p ∈ finLotteries S →
      (Φ (μ₁ + Finsupp.single x p) < Φ (μ₂ + Finsupp.single x p) ↔
        Φ (μ₁ + Finsupp.single x' p) < Φ (μ₂ + Finsupp.single x' p)))
    {μ₁ μ₂ ρ ρ' : ℝ →₀ ℝ} (hμ₁ : ∀ z, 0 ≤ μ₁ z) (hμ₂ : ∀ z, 0 ≤ μ₂ z)
    (hρ : ∀ z, 0 ≤ ρ z) (hρ' : ∀ z, 0 ≤ ρ' z)
    (hm : (ρ.sum fun _ w => w) = ρ'.sum fun _ w => w)
    (h₁ : μ₁ + ρ ∈ finLotteries S) (h₂ : μ₂ + ρ ∈ finLotteries S)
    (h₁' : μ₁ + ρ' ∈ finLotteries S) (h₂' : μ₂ + ρ' ∈ finLotteries S) :
    Φ (μ₁ + ρ) < Φ (μ₂ + ρ) ↔ Φ (μ₁ + ρ') < Φ (μ₂ + ρ') :=
  replace_aux hrep _ μ₁ μ₂ ρ ρ' le_rfl hμ₁ hμ₂ hρ hρ' hm h₁ h₂ h₁' h₂'

end Replace

/-! ### F6: the independence of the lottery theorem from the replacement -/

/-- **The independence of the lottery theorem from the replacement of one atom**: under the
hypothesis of `replace_common_part` and continuity along mixtures on the lotteries on `S`, `Φ`
meets the independence hypothesis of `QuasiArithRepLottery` on `S`: for lotteries `ℓ₁`, `ℓ₂`, `ρ`
and `α ∈ (0, 1)`, `Φ ℓ₁ ≤ Φ ℓ₂` if and only if `Φ (α ℓ₁ + (1 − α) ρ) ≤ Φ (α ℓ₂ + (1 − α) ρ)`.

`notes/phase-a-gac-ip.md`, Section 3, item (G), second part: with `M_t = t ℓ₂ + (1 − t) ℓ₁` and
`u t = Φ M_t`, replacing the common part `s ℓ₂ + (1 − t) ℓ₁` of `M_s` and `M_t` by
`(1 − t + s) ℓ₁` (F6) gives the lag condition of F1, so the sign of `u d − u 0` is that of
`u 1 − u 0` (`lagSign_le_iff`); replacing the common part `(1 − α) ρ` by `(1 − α) ℓ₁` gives
`M_0` and `M_α`. For step T1, with F5. Not in Mathlib. New here: the statement and the proof,
which follows the note.

* `S`: the set of outcomes
* `Φ`: the real function of lotteries
* `hrep`: the replacement of one atom, as in `replace_common_part`
* `hmix`: `α ↦ Φ (α ℓ₁ + (1 − α) ℓ₂)` is continuous on `[0, 1]` for lotteries `ℓ₁`, `ℓ₂` on `S`
* `ℓ₁`: the first lottery compared; the statement goes on with `ℓ₁ ∈ finLotteries S`, the
  second lottery `ℓ₂`, the common lottery `ρ` and the weight `α ∈ (0, 1)`

The result is the independence hypothesis of `QuasiArithRepLottery` on `S`, as stated above. -/
theorem lotteryIndep_of_replace {S : Set ℝ} {Φ : (ℝ →₀ ℝ) → ℝ}
    (hrep : ∀ (μ₁ μ₂ : ℝ →₀ ℝ) (p x x' : ℝ), 0 < p → (∀ z, 0 ≤ μ₁ z) → (∀ z, 0 ≤ μ₂ z) →
      μ₁ + Finsupp.single x p ∈ finLotteries S → μ₂ + Finsupp.single x p ∈ finLotteries S →
      μ₁ + Finsupp.single x' p ∈ finLotteries S → μ₂ + Finsupp.single x' p ∈ finLotteries S →
      (Φ (μ₁ + Finsupp.single x p) < Φ (μ₂ + Finsupp.single x p) ↔
        Φ (μ₁ + Finsupp.single x' p) < Φ (μ₂ + Finsupp.single x' p)))
    (hmix : ∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S,
      ContinuousOn (fun α : ℝ => Φ (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1)) :
    ∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S, ∀ ρ ∈ finLotteries S, ∀ α ∈ Ioo (0 : ℝ) 1,
      (Φ ℓ₁ ≤ Φ ℓ₂ ↔ Φ (α • ℓ₁ + (1 - α) • ρ) ≤ Φ (α • ℓ₂ + (1 - α) • ρ)) := by
  intro ℓ₁ h₁ ℓ₂ h₂ ρ hρ α hα
  have hn : ∀ {ℓ : ℝ →₀ ℝ}, ℓ ∈ finLotteries S → ∀ {r : ℝ}, 0 ≤ r → ∀ z, 0 ≤ (r • ℓ) z :=
    fun hℓ _ hr z => by
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg hr (hℓ.1 z)
  have hadd : ∀ {μ ν : ℝ →₀ ℝ}, (∀ z, 0 ≤ μ z) → (∀ z, 0 ≤ ν z) → ∀ z, 0 ≤ (μ + ν) z :=
    fun hμ hν z => add_nonneg (hμ z) (hν z)
  have hM : ∀ t ∈ Icc (0 : ℝ) 1, t • ℓ₂ + (1 - t) • ℓ₁ ∈ finLotteries S :=
    fun t ht => mix_mem_finLotteries h₂ h₁ ht
  have hmass : ∀ {ℓ : ℝ →₀ ℝ}, ℓ ∈ finLotteries S → ∀ r : ℝ, ((r • ℓ).sum fun _ w => w) = r :=
    fun hℓ r => by rw [lotteryMass_smul, hℓ.2.1, mul_one]
  -- `u t` is the value of `M_t = t ℓ₂ + (1 − t) ℓ₁`
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = fun t => Φ (t • ℓ₂ + (1 - t) • ℓ₁) := ⟨_, rfl⟩
  have hu0 : u 0 = Φ ℓ₁ := by rw [hu]; simp
  have hu1 : u 1 = Φ ℓ₂ := by rw [hu]; simp
  have hcont : ContinuousOn u (Icc 0 1) := hu ▸ hmix ℓ₂ h₂ ℓ₁ h₁
  -- the lag condition: replace the common part `s ℓ₂ + (1 − t) ℓ₁` by `(1 − t + s) ℓ₁`
  have hlag : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
      SignType.sign (u t - u s) = SignType.sign (u (t - s) - u 0) := by
    intro s t hs hst ht
    have hd : 0 ≤ t - s := by linarith
    have hc : ∀ z, 0 ≤ (s • ℓ₂ + (1 - t) • ℓ₁) z := hadd (hn h₂ hs) (hn h₁ (by linarith))
    have hc' : ∀ z, 0 ≤ ((1 - t + s) • ℓ₁) z := hn h₁ (by linarith)
    have hmc : ((s • ℓ₂ + (1 - t) • ℓ₁).sum fun _ w => w) = ((1 - t + s) • ℓ₁).sum fun _ w => w :=
      by rw [lotteryMass_add, hmass h₂, hmass h₁, hmass h₁]; ring
    have e₁ : (t - s) • ℓ₁ + (s • ℓ₂ + (1 - t) • ℓ₁) = s • ℓ₂ + (1 - s) • ℓ₁ := by module
    have e₂ : (t - s) • ℓ₂ + (s • ℓ₂ + (1 - t) • ℓ₁) = t • ℓ₂ + (1 - t) • ℓ₁ := by module
    have e₃ : (t - s) • ℓ₁ + (1 - t + s) • ℓ₁ = (0 : ℝ) • ℓ₂ + (1 - (0 : ℝ)) • ℓ₁ := by
      module
    have e₄ : (t - s) • ℓ₂ + (1 - t + s) • ℓ₁ = (t - s) • ℓ₂ + (1 - (t - s)) • ℓ₁ := by module
    have m₁ := hM s ⟨hs, by linarith⟩
    have m₂ := hM t ⟨by linarith, ht⟩
    have m₃ := hM 0 ⟨le_rfl, zero_le_one⟩
    have m₄ := hM (t - s) ⟨hd, by linarith⟩
    have r₁ := replace_common_part hrep (hn h₁ hd) (hn h₂ hd) hc hc' hmc
      (e₁ ▸ m₁) (e₂ ▸ m₂) (e₃ ▸ m₃) (e₄ ▸ m₄)
    have r₂ := replace_common_part hrep (hn h₂ hd) (hn h₁ hd) hc hc' hmc
      (e₂ ▸ m₂) (e₁ ▸ m₁) (e₄ ▸ m₄) (e₃ ▸ m₃)
    rw [e₁, e₂, e₃, e₄] at r₁ r₂
    simp only [hu]
    exact sign_sub_eq_of_lt_iff r₁ r₂
  -- the independence: replace the common part `(1 − α) ρ` by `(1 − α) ℓ₁`
  have hα0 : 0 ≤ α := hα.1.le
  have hα1 : 0 ≤ 1 - α := by linarith [hα.2]
  have e₅ : α • ℓ₁ + (1 - α) • ℓ₁ = ℓ₁ := by module
  have m₅ := mix_mem_finLotteries h₁ hρ ⟨hα0, by linarith [hα.2]⟩
  have m₆ := mix_mem_finLotteries h₂ hρ ⟨hα0, by linarith [hα.2]⟩
  have m₇ := hM α ⟨hα0, by linarith [hα.2]⟩
  have hmc : (((1 - α) • ρ).sum fun _ w => w) = ((1 - α) • ℓ₁).sum fun _ w => w := by
    rw [hmass hρ, hmass h₁]
  have r := replace_common_part hrep (hn h₂ hα0) (hn h₁ hα0) (hn hρ hα1) (hn h₁ hα1) hmc
    m₆ m₅ m₇ (e₅.symm ▸ h₁)
  rw [e₅] at r
  rw [← not_lt, ← not_lt, r, not_lt, not_lt, ← hu0, ← hu1,
    show Φ (α • ℓ₂ + (1 - α) • ℓ₁) = u α by rw [hu]]
  exact lagSign_le_iff hcont hlag ⟨zero_lt_one, le_rfl⟩ ⟨hα.1, hα.2.le⟩

end SafeAgents
