import Mathlib.Analysis.Convex.Combination
import SafeAgents.Axiomatics.ClassicalProofsOuter
import SafeAgents.Axiomatics.Lotteries

/-!
# Q1 for lotteries is a theorem (`quasiArithRepLottery_holds`)

The named hypothesis `QuasiArithRepLottery` (`Classical.lean`, unchanged) is the expected-utility
theorem for lotteries with finite support on an interval. The proof here is self-contained:

1. `lottery_calibrate`: on `[a, b]` every lottery is as good as one mixture of `δ_a` and `δ_b`,
   whose weight is the expectation of the weights of its sure outcomes (independence, and the
   convexity of the set of the lotteries for which this holds);
2. `lottery_scale`: these weights, normalised to 0 at `s₀` and 1 at `s₁`, order the lotteries
   on `[a, b]`; `lottery_scale_unique`: the normalised scales of two intervals agree;
3. `lottery_order`: so one function `f` orders all lotteries on `S` by the expectation;
4. the outer function by `exists_outer_of_le_iff`.

**Status**: proved in Lean, with the standard axioms only.  `S.OrdConnected` is used for the
continuity of `f` only.
-/

namespace SafeAgents
open Set

/-- the expectation of `f` under the finitely supported weights `ℓ`, as written in `Classical`. -/
local notation "𝐄(" f ", " ℓ ")" => Finsupp.sum ℓ (fun x w => w * f x)

/-- the sure outcome `x`. -/
local notation "δ(" x ")" => (Finsupp.single x (1 : ℝ) : ℝ →₀ ℝ)

variable {S : Set ℝ} {Φ : (ℝ →₀ ℝ) → ℝ}

set_option quotPrecheck false in
/-- independence, the hypothesis of `QuasiArithRepLottery` in its form there. -/
local notation "Indep(" S ", " Φ ")" => ∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S,
  ∀ ρ ∈ finLotteries S, ∀ α ∈ Ioo (0 : ℝ) 1,
    (Φ ℓ₁ ≤ Φ ℓ₂ ↔ Φ (α • ℓ₁ + (1 - α) • ρ) ≤ Φ (α • ℓ₂ + (1 - α) • ρ))

/-- Substitution: equally good lotteries may replace each other in a mixture.

* `α`: the weight
* `ℓ₁`, `ℓ₂`, `ρ`: lotteries
* `S`, `Φ`: the outcomes and the function (implicit)
* `hind`: independence
* `h₁`, `h₂`, `hρ`: `ℓ₁`, `ℓ₂` and `ρ` are lotteries on `S`
* `h`: `ℓ₁` and `ℓ₂` are equally good
* `hα`: the weight `α` is in `[0, 1]`

The result: the two mixtures with `ρ` are equally good. -/
theorem lottery_subst (hind : Indep(S, Φ)) {ℓ₁ ℓ₂ ρ : ℝ →₀ ℝ} (h₁ : ℓ₁ ∈ finLotteries S)
    (h₂ : ℓ₂ ∈ finLotteries S) (hρ : ρ ∈ finLotteries S) (h : Φ ℓ₁ = Φ ℓ₂) {α : ℝ}
    (hα : α ∈ Icc (0 : ℝ) 1) :
    Φ (α • ℓ₁ + (1 - α) • ρ) = Φ (α • ℓ₂ + (1 - α) • ρ) := by
  rcases eq_or_lt_of_le hα.1 with rfl | h0
  · simp
  rcases eq_or_lt_of_le hα.2 with rfl | h1
  · simpa using h
  · exact le_antisymm ((hind ℓ₁ h₁ ℓ₂ h₂ ρ hρ α ⟨h0, h1⟩).1 h.le)
      ((hind ℓ₂ h₂ ℓ₁ h₁ ρ hρ α ⟨h0, h1⟩).1 h.ge)

/-- The expectation of an affine function of `f` under weights of total 1.

* `f`, `A`, `B`: the function and the coefficients
* `ℓ`: the weights
* `h`: their total is 1

The result: `E (A f + B) = A E f + B`. -/
theorem lotteryExp_affine (f : ℝ → ℝ) (A B : ℝ) {ℓ : ℝ →₀ ℝ} (h : (ℓ.sum fun _ w => w) = 1) :
    𝐄((fun x => A * f x + B), ℓ) = A * 𝐄(f, ℓ) + B := by
  have : B = B * ℓ.sum fun _ w => w := by rw [h, mul_one]
  conv_rhs => rw [this]
  simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **Calibration on `[a, b]`**: every lottery on `S ∩ [a, b]` is as good as the mixture of `δ_b`
and `δ_a` whose weight on `b` is the expectation of the weights `p` of its sure outcomes.

* `a`, `b`: points of `S`
* `S`, `Φ`: the outcomes and the function (implicit)
* `hmono`: `Φ` is strictly increasing on the sure outcomes
* `hmix`: `Φ` is continuous along mixtures
* `hind`: independence
* `ha`, `hb`: the points `a` and `b` are in `S`

The result is the function `p` with this property. -/
theorem lottery_calibrate (hmono : ∀ x ∈ S, ∀ y ∈ S, x < y → Φ δ(x) < Φ δ(y))
    (hmix : ∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S,
      ContinuousOn (fun α : ℝ => Φ (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1))
    (hind : Indep(S, Φ)) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    ∃ p : ℝ → ℝ, ∀ ℓ ∈ finLotteries (S ∩ Icc a b), 𝐄(p, ℓ) ∈ Icc (0 : ℝ) 1 ∧
      Φ ℓ = Φ (𝐄(p, ℓ) • δ(b) + (1 - 𝐄(p, ℓ)) • δ(a)) := by
  have hle : ∀ x ∈ S, ∀ y ∈ S, x ≤ y → Φ δ(x) ≤ Φ δ(y) := fun x hx y hy h =>
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun e => (hmono x hx y hy e).le
  have La := single_mem_finLotteries ha
  have Lb := single_mem_finLotteries hb
  have hM : ∀ e ∈ Icc (0 : ℝ) 1, e • δ(b) + (1 - e) • δ(a) ∈ finLotteries S := fun e he =>
    mix_mem_finLotteries Lb La he
  have hp : ∀ x, x ∈ S ∩ Icc a b → ∃ t ∈ Icc (0 : ℝ) 1, Φ δ(x) = Φ (t • δ(b) + (1 - t) • δ(a)) := by
    intro x hx
    have := intermediate_value_Icc zero_le_one (hmix _ Lb _ La)
    simp only [zero_smul, sub_zero, one_smul, zero_add, sub_self, add_zero] at this
    obtain ⟨t, ht, h⟩ := this ⟨hle a ha x hx.1 hx.2.1, hle x hx.1 b hb hx.2.2⟩
    exact ⟨t, ht, h.symm⟩
  choose! p hp01 hpΦ using hp
  refine ⟨p, ?_⟩
  let K : Set (ℝ →₀ ℝ) := {ℓ | ℓ ∈ finLotteries S ∧ 𝐄(p, ℓ) ∈ Icc (0 : ℝ) 1 ∧
    Φ ℓ = Φ (𝐄(p, ℓ) • δ(b) + (1 - 𝐄(p, ℓ)) • δ(a))}
  have hK : Convex ℝ K := by
    rintro ℓ₁ ⟨h₁, e₁, E₁⟩ ℓ₂ ⟨h₂, e₂, E₂⟩ α β hα hβ hαβ
    obtain rfl : β = 1 - α := by linarith
    have hα1 : α ∈ Icc (0 : ℝ) 1 := ⟨hα, by linarith⟩
    have hβ1 : 1 - α ∈ Icc (0 : ℝ) 1 := ⟨hβ, by linarith⟩
    have hE : 𝐄(p, α • ℓ₁ + (1 - α) • ℓ₂) = α * 𝐄(p, ℓ₁) + (1 - α) * 𝐄(p, ℓ₂) := by
      rw [lotteryExp_add, lotteryExp_smul, lotteryExp_smul]
    refine ⟨mix_mem_finLotteries h₁ h₂ hα1, ?_, ?_⟩
    · rw [hE]
      constructor <;> nlinarith [e₁.1, e₁.2, e₂.1, e₂.2]
    · rw [hE, lottery_subst hind h₁ (hM _ e₁) h₂ E₁ hα1, add_comm]
      have h := lottery_subst hind h₂ (hM _ e₂) (hM _ e₁) E₂ hβ1
      rw [sub_sub_cancel] at h
      rw [h]
      congr 1
      module
  intro ℓ hℓ
  have : ℓ = ∑ x ∈ ℓ.support, ℓ x • δ(x) := by
    conv_lhs => rw [← Finsupp.sum_single ℓ]
    exact Finset.sum_congr rfl fun x _ => (Finsupp.smul_single_one x (ℓ x)).symm
  have hm : ℓ ∈ K := by
    rw [this]
    refine hK.sum_mem (fun x _ => hℓ.1 x) hℓ.2.1 fun x hx => ?_
    have hxS := hℓ.2.2 x hx
    refine ⟨single_mem_finLotteries hxS.1, ?_, ?_⟩
    · rw [lotteryExp_single, one_mul]
      exact hp01 x hxS
    · rw [lotteryExp_single, one_mul]
      exact hpΦ x hxS
  exact hm.2

/-- **A normalised scale on `[a, b]`**: a function `q` with `q s₀ = 0` and `q s₁ = 1` whose
expectation orders the lotteries on `S ∩ [a, b]` as `Φ` does.

* `a`, `b`, `s₀`, `s₁`: points of `S`
* `S`, `Φ`: the outcomes and the function (implicit)
* `hmono`, `hmix`, `hind`: `Φ` is strictly increasing on the sure outcomes, continuous along
  mixtures, and independent
* `ha`, `hb`, `h₀`, `h₁`: the points `a`, `b`, `s₀` and `s₁` are in `S`
* `ha₀`, `h₀₁`, `h₁b`: `a ≤ s₀ < s₁ ≤ b`

The result is the function `q`. -/
theorem lottery_scale (hmono : ∀ x ∈ S, ∀ y ∈ S, x < y → Φ δ(x) < Φ δ(y))
    (hmix : ∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S,
      ContinuousOn (fun α : ℝ => Φ (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1))
    (hind : Indep(S, Φ)) {a b s₀ s₁ : ℝ} (ha : a ∈ S) (hb : b ∈ S) (h₀ : s₀ ∈ S) (h₁ : s₁ ∈ S)
    (ha₀ : a ≤ s₀) (h₀₁ : s₀ < s₁) (h₁b : s₁ ≤ b) :
    ∃ q : ℝ → ℝ, q s₀ = 0 ∧ q s₁ = 1 ∧ ∀ ℓ ∈ finLotteries (S ∩ Icc a b),
      ∀ ℓ' ∈ finLotteries (S ∩ Icc a b), (Φ ℓ ≤ Φ ℓ' ↔ 𝐄(q, ℓ) ≤ 𝐄(q, ℓ')) := by
  have hab : a < b := ha₀.trans_lt (h₀₁.trans_le h₁b)
  obtain ⟨p, hp⟩ := lottery_calibrate hmono hmix hind ha hb
  have hord : ∀ ℓ ∈ finLotteries (S ∩ Icc a b), ∀ ℓ' ∈ finLotteries (S ∩ Icc a b),
      (Φ ℓ ≤ Φ ℓ' ↔ 𝐄(p, ℓ) ≤ 𝐄(p, ℓ')) := by
    intro ℓ hℓ ℓ' hℓ'
    rw [(hp ℓ hℓ).2, (hp ℓ' hℓ').2]
    exact (mix_strictMonoOn hind (single_mem_finLotteries hb) (single_mem_finLotteries ha)
      (hmono a ha b hb hab)).le_iff_le (hp ℓ hℓ).1 (hp ℓ' hℓ').1
  have m₀ : s₀ ∈ S ∩ Icc a b := ⟨h₀, ha₀, h₀₁.le.trans h₁b⟩
  have m₁ : s₁ ∈ S ∩ Icc a b := ⟨h₁, ha₀.trans h₀₁.le, h₁b⟩
  have hlt : p s₀ < p s₁ := by
    have := (hord _ (single_mem_finLotteries m₁) _ (single_mem_finLotteries m₀)).not.1
      (hmono s₀ h₀ s₁ h₁ h₀₁).not_ge
    simpa only [lotteryExp_single, one_mul, not_le] using this
  have hd : 0 < (p s₁ - p s₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hlt)
  refine ⟨fun x => (p s₁ - p s₀)⁻¹ * p x + -((p s₁ - p s₀)⁻¹ * p s₀), by ring, ?_, ?_⟩
  · have : p s₁ - p s₀ ≠ 0 := (sub_pos.mpr hlt).ne'
    field_simp
    ring
  · intro ℓ hℓ ℓ' hℓ'
    rw [hord ℓ hℓ ℓ' hℓ', lotteryExp_affine _ _ _ hℓ.2.1, lotteryExp_affine _ _ _ hℓ'.2.1,
      add_le_add_iff_right, mul_le_mul_iff_right₀ hd]

/-- **The normalised scales of two intervals agree** at every common point.

* `s₀`, `s₁`: points of `S`
* `S`, `Φ`: the outcomes and the function (implicit)
* `hmono`, `hmix`, `hind`: `Φ` is strictly increasing on the sure outcomes, continuous along
  mixtures, and independent
* `h₀`, `h₁`, `h₀₁`: `s₀ < s₁` are in `S`
* `x`, `hx`: a point of `S`
* `T`, `T'`: two sets of outcomes (implicit)
* `hT`, `hT'`: they contain the points of `S` between `min x s₀` and `max x s₁`
* `q`, `q'`: two scales (implicit)
* `q0`, `q1`, `q0'`, `q1'`: both scales are 0 at `s₀` and 1 at `s₁`
* `hq`, `hq'`: their expectations order the lotteries on `T` and on `T'` as `Φ` does

The result: `q x = q' x`. -/
theorem lottery_scale_unique (hmono : ∀ x ∈ S, ∀ y ∈ S, x < y → Φ δ(x) < Φ δ(y))
    (hmix : ∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S,
      ContinuousOn (fun α : ℝ => Φ (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1))
    (hind : Indep(S, Φ)) {s₀ s₁ : ℝ} (h₀ : s₀ ∈ S) (h₁ : s₁ ∈ S) (h₀₁ : s₀ < s₁) {x : ℝ}
    (hx : x ∈ S) {T T' : Set ℝ} (hT : S ∩ Icc (min x s₀) (max x s₁) ⊆ T)
    (hT' : S ∩ Icc (min x s₀) (max x s₁) ⊆ T') {q q' : ℝ → ℝ} (q0 : q s₀ = 0) (q1 : q s₁ = 1)
    (hq : ∀ ℓ ∈ finLotteries T, ∀ ℓ' ∈ finLotteries T, (Φ ℓ ≤ Φ ℓ' ↔ 𝐄(q, ℓ) ≤ 𝐄(q, ℓ')))
    (q0' : q' s₀ = 0) (q1' : q' s₁ = 1)
    (hq' : ∀ ℓ ∈ finLotteries T', ∀ ℓ' ∈ finLotteries T', (Φ ℓ ≤ Φ ℓ' ↔ 𝐄(q', ℓ) ≤ 𝐄(q', ℓ'))) :
    q x = q' x := by
  set c := min x s₀ with hc
  set d := max x s₁ with hd
  have hcS : c ∈ S := by rcases min_choice x s₀ with h | h <;> rw [hc, h] <;> assumption
  have hdS : d ∈ S := by rcases max_choice x s₁ with h | h <;> rw [hd, h] <;> assumption
  have hcd : c < d := (min_le_right _ _).trans_lt (h₀₁.trans_le (le_max_right _ _))
  obtain ⟨p, hp⟩ := lottery_calibrate hmono hmix hind hcS hdS
  have mc : c ∈ S ∩ Icc c d := ⟨hcS, le_rfl, hcd.le⟩
  have md : d ∈ S ∩ Icc c d := ⟨hdS, hcd.le, le_rfl⟩
  -- on `[c, d]` every ordering scale is the same affine function of `p`
  have key : ∀ {U : Set ℝ} {r : ℝ → ℝ}, S ∩ Icc c d ⊆ U →
      (∀ ℓ ∈ finLotteries U, ∀ ℓ' ∈ finLotteries U, (Φ ℓ ≤ Φ ℓ' ↔ 𝐄(r, ℓ) ≤ 𝐄(r, ℓ'))) →
      ∀ y ∈ S ∩ Icc c d, r y = p y * r d + (1 - p y) * r c := by
    intro U r hU hr y hy
    have hyL := single_mem_finLotteries hy
    obtain ⟨h01, hΦ⟩ := hp _ hyL
    rw [lotteryExp_single, one_mul] at h01 hΦ
    have hM : p y • δ(d) + (1 - p y) • δ(c) ∈ finLotteries U :=
      mix_mem_finLotteries (single_mem_finLotteries (hU md)) (single_mem_finLotteries (hU mc)) h01
    have hyU := finLotteries_mono hU hyL
    have h := le_antisymm ((hr _ hyU _ hM).1 hΦ.le) ((hr _ hM _ hyU).1 hΦ.ge)
    simpa only [lotteryExp_add, lotteryExp_smul, lotteryExp_single, one_mul] using h
  have mx : x ∈ S ∩ Icc c d := ⟨hx, min_le_left _ _, le_max_left _ _⟩
  have m₀ : s₀ ∈ S ∩ Icc c d := ⟨h₀, min_le_right _ _, h₀₁.le.trans (le_max_right _ _)⟩
  have m₁ : s₁ ∈ S ∩ Icc c d := ⟨h₁, (min_le_right _ _).trans h₀₁.le, le_max_right _ _⟩
  have a0 := key hT hq s₀ m₀
  have a1 := key hT hq s₁ m₁
  have ax := key hT hq x mx
  have b0 := key hT' hq' s₀ m₀
  have b1 := key hT' hq' s₁ m₁
  have bx := key hT' hq' x mx
  rw [q0] at a0
  rw [q1] at a1
  rw [q0'] at b0
  rw [q1'] at b1
  have h1 : (p s₁ - p s₀) * (q d - q c) = 1 := by linear_combination a0 - a1
  have h2 : (p s₁ - p s₀) * (q' d - q' c) = 1 := by linear_combination b0 - b1
  have hne : p s₁ - p s₀ ≠ 0 := fun h => by simp [h] at h1
  have hD : q d - q c = q' d - q' c := mul_left_cancel₀ hne (h1.trans h2.symm)
  rw [ax, bx]
  linear_combination (p x - p s₀) * hD + b0 - a0

/-- **One function orders all lotteries** by its expectation.

* `S`, `Φ`: the outcomes and the function (implicit)
* `hmono`, `hmix`, `hind`: `Φ` is strictly increasing on the sure outcomes, continuous along
  mixtures, and independent

The result is a function `f` with `Φ ℓ ≤ Φ ℓ'` exactly when `E_ℓ f ≤ E_ℓ' f`. -/
theorem lottery_order (hmono : ∀ x ∈ S, ∀ y ∈ S, x < y → Φ δ(x) < Φ δ(y))
    (hmix : ∀ ℓ₁ ∈ finLotteries S, ∀ ℓ₂ ∈ finLotteries S,
      ContinuousOn (fun α : ℝ => Φ (α • ℓ₁ + (1 - α) • ℓ₂)) (Icc 0 1))
    (hind : Indep(S, Φ)) :
    ∃ f : ℝ → ℝ, ∀ ℓ ∈ finLotteries S, ∀ ℓ' ∈ finLotteries S,
      (Φ ℓ ≤ Φ ℓ' ↔ 𝐄(f, ℓ) ≤ 𝐄(f, ℓ')) := by
  by_cases hS : S.Subsingleton
  · -- at most one lottery
    refine ⟨fun _ => 0, fun ℓ hℓ ℓ' hℓ' => ?_⟩
    have hone : ∀ ρ ∈ finLotteries S, ∀ s ∈ S, ρ = δ(s) := by
      intro ρ hρ s hs
      have h : ρ = Finsupp.single s (ρ s) := Finsupp.support_subset_singleton.1 fun x hx =>
        Finset.mem_singleton.2 (hS (hρ.2.2 x hx) hs)
      have hm := hρ.2.1
      rw [h, lotteryMass_single] at hm
      rw [h, hm]
    obtain ⟨s, hs⟩ : S.Nonempty := by
      by_contra hne
      have : ℓ.support = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
        hne ⟨x, hℓ.2.2 x hx⟩
      have hm := hℓ.2.1
      rw [Finsupp.sum, this, Finset.sum_empty] at hm
      exact zero_ne_one hm
    rw [hone ℓ hℓ s hs, hone ℓ' hℓ' s hs]
    simp
  · obtain ⟨s₀, h₀, s₁, h₁, h₀₁⟩ : ∃ s₀ ∈ S, ∃ s₁ ∈ S, s₀ < s₁ := by
      obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.1 hS
      rcases lt_or_gt_of_ne hxy with h | h
      exacts [⟨x, hx, y, hy, h⟩, ⟨y, hy, x, hx, h⟩]
    have hmem : ∀ x ∈ S, min x s₀ ∈ S ∧ max x s₁ ∈ S := fun x hx =>
      ⟨by rcases min_choice x s₀ with h | h <;> rw [h] <;> assumption,
        by rcases max_choice x s₁ with h | h <;> rw [h] <;> assumption⟩
    have hex : ∀ x, x ∈ S → ∃ q : ℝ → ℝ, q s₀ = 0 ∧ q s₁ = 1 ∧
        ∀ ℓ ∈ finLotteries (S ∩ Icc (min x s₀) (max x s₁)),
          ∀ ℓ' ∈ finLotteries (S ∩ Icc (min x s₀) (max x s₁)),
            (Φ ℓ ≤ Φ ℓ' ↔ 𝐄(q, ℓ) ≤ 𝐄(q, ℓ')) := fun x hx =>
      lottery_scale hmono hmix hind (hmem x hx).1 (hmem x hx).2 h₀ h₁ (min_le_right _ _) h₀₁
        (le_max_right _ _)
    choose! Q Q0 Q1 hQ using hex
    refine ⟨fun x => Q x x, fun ℓ hℓ ℓ' hℓ' => ?_⟩
    classical
    let T : Finset ℝ := insert s₀ (insert s₁ (ℓ.support ∪ ℓ'.support))
    have hTne : T.Nonempty := ⟨s₀, Finset.mem_insert_self _ _⟩
    have hTS : ∀ x ∈ T, x ∈ S := by
      intro x hx
      simp only [T, Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | rfl | hx | hx
      exacts [h₀, h₁, hℓ.2.2 x hx, hℓ'.2.2 x hx]
    have hT0 : s₀ ∈ T := Finset.mem_insert_self _ _
    have hT1 : s₁ ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    set a := T.min' hTne
    set b := T.max' hTne
    have hin : ∀ x ∈ T, x ∈ Icc a b := fun x hx => ⟨T.min'_le x hx, T.le_max' x hx⟩
    obtain ⟨q, q0, q1, hq⟩ := lottery_scale hmono hmix hind (hTS _ (T.min'_mem hTne))
      (hTS _ (T.max'_mem hTne)) h₀ h₁ (hin _ hT0).1 h₀₁ (hin _ hT1).2
    have hQq : ∀ x ∈ T, Q x x = q x := by
      intro x hx
      refine lottery_scale_unique hmono hmix hind h₀ h₁ h₀₁ (hTS x hx) subset_rfl ?_
        (Q0 x (hTS x hx)) (Q1 x (hTS x hx)) (hQ x (hTS x hx)) q0 q1 hq
      exact inter_subset_inter_right _ (Icc_subset_Icc (le_min (hin x hx).1 (hin _ hT0).1)
        (max_le (hin x hx).2 (hin _ hT1).2))
    have hsupp : ℓ.support ⊆ T := fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
    have hsupp' : ℓ'.support ⊆ T := fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
    have hE : ∀ ρ : ℝ →₀ ℝ, ρ.support ⊆ T → 𝐄((fun x => Q x x), ρ) = 𝐄(q, ρ) := fun ρ hρ =>
      Finsupp.sum_congr fun x hx => congrArg (ρ x * ·) (hQq x (hρ hx))
    rw [hE ℓ hsupp, hE ℓ' hsupp']
    exact hq ℓ ⟨hℓ.1, hℓ.2.1, fun x hx => ⟨hℓ.2.2 x hx, hin x (hsupp hx)⟩⟩ ℓ'
      ⟨hℓ'.1, hℓ'.2.1, fun x hx => ⟨hℓ'.2.2 x hx, hin x (hsupp' hx)⟩⟩

/-- **Q1 for lotteries holds**: the named hypothesis `QuasiArithRepLottery` is a theorem.

No parameters.  The result: a function on the finite lotteries on an interval that is strictly
increasing and continuous on the sure outcomes, continuous along mixtures, and independent is
`F (E f)` with `f` and `F` continuous and strictly increasing. -/
theorem quasiArithRepLottery_holds : QuasiArithRepLottery := by
  intro S hS Φ hmono hcont hmix hind
  obtain ⟨f, hf⟩ := lottery_order hmono hmix hind
  have hsure : ∀ x ∈ S, ∀ y ∈ S, (Φ δ(x) ≤ Φ δ(y) ↔ f x ≤ f y) := fun x hx y hy => by
    simpa only [lotteryExp_single, one_mul] using
      hf _ (single_mem_finLotteries hx) _ (single_mem_finLotteries hy)
  have hfm : StrictMonoOn f S := fun x hx y hy hxy =>
    lt_of_not_ge fun h => (hmono x hx y hy hxy).not_ge ((hsure y hy x hx).2 h)
  -- a mixture of two lotteries, as a path
  have hpathE : ∀ ℓ ∈ finLotteries S, ∀ ℓ' ∈ finLotteries S, ∀ t : ℝ,
      𝐄(f, t • ℓ' + (1 - t) • ℓ) = t * 𝐄(f, ℓ') + (1 - t) * 𝐄(f, ℓ) := fun ℓ _ ℓ' _ t => by
    rw [lotteryExp_add, lotteryExp_smul, lotteryExp_smul]
  have hu : ((fun ℓ : ℝ →₀ ℝ => 𝐄(f, ℓ)) '' finLotteries S).OrdConnected := by
    refine ordConnected_image_of_path fun ℓ hℓ ℓ' hℓ' =>
      ⟨fun t => t * 𝐄(f, ℓ') + (1 - t) * 𝐄(f, ℓ), by fun_prop, by ring, by ring, fun t ht =>
        ⟨_, mix_mem_finLotteries hℓ' hℓ ht, hpathE ℓ hℓ ℓ' hℓ' t⟩⟩
  have hΦ : (Φ '' finLotteries S).OrdConnected := by
    refine ordConnected_image_of_path fun ℓ hℓ ℓ' hℓ' =>
      ⟨fun t => Φ (t • ℓ' + (1 - t) • ℓ), hmix ℓ' hℓ' ℓ hℓ, by simp, by simp, fun t ht =>
        ⟨_, mix_mem_finLotteries hℓ' hℓ ht, rfl⟩⟩
  -- the image of `f` is an interval: a mixture is as good as a sure outcome
  have hfi : (f '' S).OrdConnected := by
    rw [Set.ordConnected_iff]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy e he
    have hxy' : x ≤ y := (hfm.le_iff_le hx hy).1 hxy
    have hcp : ContinuousOn (fun t : ℝ => t * f y + (1 - t) * f x) (Icc 0 1) := by fun_prop
    have hiv := intermediate_value_Icc zero_le_one hcp
    simp only [zero_mul, sub_zero, one_mul, zero_add, sub_self, add_zero] at hiv
    obtain ⟨t, ht, hte⟩ := hiv he
    have Lx := single_mem_finLotteries hx
    have Ly := single_mem_finLotteries hy
    have hM := mix_mem_finLotteries Ly Lx ht
    have hEM : 𝐄(f, t • δ(y) + (1 - t) • δ(x)) = e := by
      rw [hpathE _ Lx _ Ly, lotteryExp_single, lotteryExp_single, one_mul, one_mul]
      exact hte
    have h1 : Φ δ(x) ≤ Φ (t • δ(y) + (1 - t) • δ(x)) := by
      rw [hf _ Lx _ hM, hEM, lotteryExp_single, one_mul]
      exact he.1
    have h2 : Φ (t • δ(y) + (1 - t) • δ(x)) ≤ Φ δ(y) := by
      rw [hf _ hM _ Ly, hEM, lotteryExp_single, one_mul]
      exact he.2
    obtain ⟨z, hz, hzΦ⟩ := intermediate_value_Icc hxy' (hcont.mono (hS.out hx hy)) ⟨h1, h2⟩
    have hzS : z ∈ S := hS.out hx hy hz
    have Lz := single_mem_finLotteries hzS
    have h := le_antisymm ((hf _ Lz _ hM).1 hzΦ.le) ((hf _ hM _ Lz).1 hzΦ.ge)
    rw [hEM, lotteryExp_single, one_mul] at h
    exact ⟨z, hzS, h⟩
  obtain ⟨F, hFc, hFm, hF⟩ := exists_outer_of_le_iff hf hu hΦ
  exact ⟨f, F, strictMonoOn_continuousOn_of_image hS hfm hfi, hfm, hFc, hFm, hF⟩

end SafeAgents
