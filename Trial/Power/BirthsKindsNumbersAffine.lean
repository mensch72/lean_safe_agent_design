import Trial.Power.BirthsKindsNumbersCore
import Trial.Power.BirthsNumbersTable

/-!
# Groups with players of several kinds, and a divisor: what a list of players adds

The axioms are those of `LowRule` in `Trial/Power/BirthsKindsNumbersCore.lean`: groups are given by
the powerlessness `y > 0` of their players, and `W` is the powerlessness of the group. Take a list
`b` of players and one more player of the reference kind, for one being, with the powerlessness `s`.

* `affine`: `W(s, b) = σ (s + C)` with `σ > 0` and `C ≥ 0`. No continuity is assumed: the step
  `LowRule.shift` gives one function `φ` with `W(s + d W(s)) = φ(d) W(s)` for all `s`, so
  `φ(d + e φ(d)) = φ(d) φ(e)`, which is symmetric in `d` and `e`, and since `φ` takes no value
  twice it is `1 + σ d`;
* `slope_eq`: the slope `σ` depends on the numbers of `b` only;
* `Affine.times`, `extra_add`: what the others add, `C`, is multiplied by `w` if all their
  powerlessnesses are, and it is additive in `b`.

The formula follows in `Trial/Power/BirthsKindsNumbersWeights.lean`.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Births

variable {K : Type*}

namespace LowRule

variable {k₀ : K} {W : Multiset (K × ℝ × ℝ) → ℝ}

/-! ### A further player of the reference kind -/

/-- `W` is affine in the powerlessness of one further player of the reference kind: `σ (s + C)`.

* `K`: the kinds (implicit)
* `k₀`, `W`: the reference kind and the powerlessness of a group
* `b`: the other players
* `σ`: the slope, which is positive
* `C`: what the others add, which is not negative

The result is a proposition. -/
def Affine (k₀ : K) (W : Multiset (K × ℝ × ℝ) → ℝ) (b : Multiset (K × ℝ × ℝ)) (σ C : ℝ) : Prop :=
  0 < σ ∧ 0 ≤ C ∧ ∀ s, 0 < s → W ((k₀, 1, s) ::ₘ b) = σ * (s + C)

/-- **The powerlessness of a further player of the reference kind counts linearly.** No continuity
is assumed.

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms
* `b`, `hb`: the other players (`b` implicit)

The result is that `W` is `σ (s + C)` for some `σ > 0` and `C ≥ 0`. -/
theorem affine (h : LowRule k₀ W) {b : Multiset (K × ℝ × ℝ)} (hb : AllLow b) :
    ∃ σ C, Affine k₀ W b σ C := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ, ∀ s, W ((k₀, 1, s) ::ₘ b) = G s := ⟨_, fun _ => rfl⟩
  have pos : ∀ s, 0 < s → 0 < G s := fun s hs => hG s ▸ h.pos _ (lowGroup_ref k₀ hs hb)
  have mono : ∀ s t, 0 < s → 0 < t → (G s ≤ G t ↔ s ≤ t) := fun s t hs ht => by
    rw [← hG, ← hG]
    exact h.ref_le_iff hb hs ht
  have p1 := pos 1 one_pos
  -- one function `φ` for all `s`
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, ∀ s d, 0 < s → 0 ≤ d → G (s + d * G s) = φ d * G s := by
    refine ⟨fun d => G (1 + d * G 1) / G 1, fun s d hs hd => ?_⟩
    have ps := pos s hs
    have e := h.shift hb hb rfl hs one_pos (div_pos ps p1)
      (by rw [hG, hG, div_mul_cancel₀ _ p1.ne']) (mul_nonneg hd ps.le)
    rw [hG, hG, show d * G s / (G s / G 1) = d * G 1 by field_simp] at e
    rw [e]
    ring
  have val : ∀ d, 0 ≤ d → φ d = G (1 + d * G 1) / G 1 := fun d hd => by
    rw [hφ 1 d one_pos hd, mul_div_assoc, div_self p1.ne', mul_one]
  have arg : ∀ d, 0 ≤ d → 0 < 1 + d * G 1 := fun d hd => by positivity
  have φpos : ∀ d, 0 ≤ d → 0 < φ d := fun d hd => by
    rw [val d hd]
    exact div_pos (pos _ (arg d hd)) p1
  have mul : ∀ d e, 0 ≤ d → 0 ≤ e → φ (d + e * φ d) = φ d * φ e := fun d e hd he => by
    have h0 : 0 ≤ d + e * φ d := add_nonneg hd (mul_nonneg he (φpos d hd).le)
    have e1 := hφ (1 + d * G 1) e (arg d hd) he
    rw [hφ 1 d one_pos hd] at e1
    have e2 := hφ 1 (d + e * φ d) one_pos h0
    rw [show 1 + (d + e * φ d) * G 1 = 1 + d * G 1 + e * (φ d * G 1) by ring, e1] at e2
    exact mul_right_cancel₀ p1.ne' (by rw [← e2]; ring)
  have φle : ∀ d e, 0 ≤ d → 0 ≤ e → (φ d ≤ φ e ↔ d ≤ e) := fun d e hd he => by
    rw [val d hd, val e he, div_le_div_iff_of_pos_right p1, mono _ _ (arg d hd) (arg e he),
      add_le_add_iff_left, mul_le_mul_iff_left₀ p1]
  -- so it is affine
  have key : ∀ d, 0 ≤ d → φ d = 1 + d * (φ 1 - 1) := fun d hd => by
    have e : φ (d + 1 * φ d) = φ (1 + d * φ 1) := by
      rw [mul d 1 hd zero_le_one, mul 1 d zero_le_one hd, mul_comm]
    have a0 : 0 ≤ d + 1 * φ d := add_nonneg hd (mul_nonneg zero_le_one (φpos d hd).le)
    have b0 : 0 ≤ 1 + d * φ 1 := add_nonneg zero_le_one (mul_nonneg hd (φpos 1 zero_le_one).le)
    have e' := le_antisymm ((φle _ _ a0 b0).1 e.le) ((φle _ _ b0 a0).1 e.ge)
    linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = φ 1 - 1 := ⟨_, rfl⟩
  have σpos : 0 < σ := by
    have h0 := key 0 le_rfl
    have h1 := (φle 1 0 zero_le_one le_rfl).not.2 (by norm_num)
    rw [h0, zero_mul, add_zero, not_le] at h1
    linarith
  have line : ∀ s d, 0 < s → 0 ≤ d → G (s + d) = G s + σ * d := fun s d hs hd => by
    have ps := pos s hs
    have e := hφ s (d / G s) hs (div_nonneg hd ps.le)
    rw [div_mul_cancel₀ _ ps.ne', key _ (div_nonneg hd ps.le), ← hσ] at e
    rw [e]
    field_simp
  have all : ∀ s, 0 < s → G s = σ * (s + (G 1 / σ - 1)) := fun s hs => by
    have e : G s = G 1 + σ * (s - 1) := by
      rcases le_total 1 s with h1 | h1
      · have := line 1 (s - 1) one_pos (sub_nonneg.2 h1)
        rwa [add_sub_cancel] at this
      · have := line s (1 - s) hs (sub_nonneg.2 h1)
        rw [add_sub_cancel] at this
        linarith
    rw [e]
    field_simp
    ring
  refine ⟨σ, G 1 / σ - 1, σpos, ?_, fun s hs => (hG s).trans (all s hs)⟩
  by_contra hneg
  rw [not_le] at hneg
  have hs : 0 < -(G 1 / σ - 1) / 2 := by linarith
  have e := all _ hs
  have hp := pos _ hs
  rw [e] at hp
  have := pos_of_mul_pos_right hp σpos.le
  linarith

/-- the two numbers of an affine function are determined.

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `b`, `b'`: two lists of players (implicit)
* `e`: with the further player they have the same powerlessness
* `σ`, `C`, `σ'`, `C'`: the numbers (implicit)
* `A`, `A'`: `W` is affine for the two lists, with these numbers

The result is that the numbers are the same. -/
theorem affine_unique {b b' : Multiset (K × ℝ × ℝ)}
    (e : ∀ s, 0 < s → W ((k₀, 1, s) ::ₘ b) = W ((k₀, 1, s) ::ₘ b')) {σ C σ' C' : ℝ}
    (A : Affine k₀ W b σ C) (A' : Affine k₀ W b' σ' C') : σ = σ' ∧ C = C' := by
  obtain ⟨hσ, -, hA⟩ := A
  obtain ⟨-, -, hA'⟩ := A'
  have e1 := e 1 one_pos
  have e2 := e 2 two_pos
  rw [hA _ one_pos, hA' _ one_pos] at e1
  rw [hA _ two_pos, hA' _ two_pos] at e2
  obtain rfl : σ = σ' := by linear_combination e2 - e1
  exact ⟨rfl, add_left_cancel (mul_left_cancel₀ hσ.ne' e1)⟩

/-- **The slope depends on the numbers only.**

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms
* `b`, `b'`, `hb`, `hb'`: two lists of players (`b`, `b'` implicit)
* `e`: they have the same numbers
* `σ`, `C`, `σ'`, `C'`: the numbers of the affine functions (implicit)
* `A`, `A'`: `W` is affine for the two lists, with these numbers

The result is that the slopes are the same. -/
theorem slope_eq (h : LowRule k₀ W) {b b' : Multiset (K × ℝ × ℝ)} (hb : AllLow b)
    (hb' : AllLow b') (e : kindNumbers b = kindNumbers b') {σ C σ' C' : ℝ}
    (A : Affine k₀ W b σ C) (A' : Affine k₀ W b' σ' C') : σ = σ' := by
  obtain ⟨hσ, hC, hA⟩ := A
  obtain ⟨hσ', hC', hA'⟩ := A'
  have p : 0 < σ * (1 + C) := mul_pos hσ (by linarith)
  have p' : 0 < σ' * (1 + C') := mul_pos hσ' (by linarith)
  obtain ⟨z, hz⟩ : ∃ z, z = σ * (1 + C) / (σ' * (1 + C')) := ⟨_, rfl⟩
  have hz0 : 0 < z := hz ▸ div_pos p p'
  have hz1 : z * (σ' * (1 + C')) = σ * (1 + C) := by rw [hz, div_mul_cancel₀ _ p'.ne']
  have e1 := h.shift hb hb' e one_pos one_pos hz0 (by rw [hA 1 one_pos, hA' 1 one_pos, hz1])
    zero_le_one
  have q : 0 < 1 + 1 / z := by positivity
  rw [hA _ (by norm_num), hA' _ q] at e1
  have e2 : z * (σ' * (1 + 1 / z + C')) = z * (σ' * (1 + C')) + σ' := by
    field_simp
    ring
  rw [e2, hz1] at e1
  linear_combination e1

/-- what the others add is multiplied by `w` if all their powerlessnesses are.

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms
* `b`, `hb`: the other players (`b` implicit)
* `w`, `hw`: the factor, which is positive (`w` implicit)
* `σ`, `C`: the numbers of the affine function (implicit)
* `A`: `W` is affine for the list, with these numbers

The result is that `W` is affine for the multiplied list, with `σ` and `w C`. -/
theorem Affine.times (h : LowRule k₀ W) {b : Multiset (K × ℝ × ℝ)} (hb : AllLow b) {w : ℝ}
    (hw : 0 < w) {σ C : ℝ} (A : Affine k₀ W b σ C) : Affine k₀ W (timesLow w b) σ (w * C) := by
  obtain ⟨hσ, hC, hA⟩ := A
  refine ⟨hσ, mul_nonneg hw.le hC, fun s hs => ?_⟩
  have hs' := div_pos hs hw
  have e : (k₀, (1 : ℝ), s) ::ₘ timesLow w b = timesLow w ((k₀, 1, s / w) ::ₘ b) := by
    rw [timesLow, timesLow, Multiset.map_cons, mul_div_cancel₀ _ hw.ne']
  rw [e, h.times w _ hw (lowGroup_ref k₀ hs' hb), hA _ hs']
  field_simp

/-- **What further players add depends on the numbers of the others only.**

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms
* `b₁`, `b₂`, `hb₁`, `hb₂`: two lists of players (`b₁`, `b₂` implicit)
* `e`: they have the same numbers
* `b'`, `hb'`: further players (`b'` implicit)
* `σ₁`, `C₁`, `σ₂`, `C₂`, `τ₁`, `D₁`, `τ₂`, `D₂`: the numbers of the affine functions (implicit)
* `A₁`, `A₂`: `W` is affine for the two lists, with the first four numbers
* `A₃`, `A₄`: `W` is affine for the two lists with the further players, with the other four

The result is that the further players add the same in both cases. -/
theorem extra_diff (h : LowRule k₀ W) {b₁ b₂ : Multiset (K × ℝ × ℝ)} (hb₁ : AllLow b₁)
    (hb₂ : AllLow b₂) (e : kindNumbers b₁ = kindNumbers b₂) {b' : Multiset (K × ℝ × ℝ)}
    (hb' : AllLow b') {σ₁ C₁ σ₂ C₂ τ₁ D₁ τ₂ D₂ : ℝ} (A₁ : Affine k₀ W b₁ σ₁ C₁)
    (A₂ : Affine k₀ W b₂ σ₂ C₂) (A₃ : Affine k₀ W (b' + b₁) τ₁ D₁)
    (A₄ : Affine k₀ W (b' + b₂) τ₂ D₂) : D₁ - C₁ = D₂ - C₂ := by
  have hσ := h.slope_eq hb₁ hb₂ e A₁ A₂
  have hτ := h.slope_eq (hb'.add hb₁) (hb'.add hb₂) (by rw [kindNumbers_add, kindNumbers_add, e])
    A₃ A₄
  obtain ⟨-, hC₁, h1⟩ := A₁
  obtain ⟨-, hC₂, h2⟩ := A₂
  obtain ⟨hτ₁, -, h3⟩ := A₃
  obtain ⟨-, -, h4⟩ := A₄
  have p1 : 0 < 1 + C₂ := by linarith
  have p2 : 0 < 1 + C₁ := by linarith
  have en : kindNumbers ((k₀, (1 : ℝ), 1 + C₂) ::ₘ b₁) =
      kindNumbers ((k₀, (1 : ℝ), 1 + C₁) ::ₘ b₂) := by
    rw [kindNumbers_cons, kindNumbers_cons, e]
  have ev := (h.eq_add hb' (lowGroup_ref k₀ p1 hb₁) (lowGroup_ref k₀ p2 hb₂) en).2 (by
    rw [h1 _ p1, h2 _ p2, hσ]
    ring)
  rw [Multiset.add_cons, Multiset.add_cons, h3 _ p1, h4 _ p2, ← hτ] at ev
  linear_combination mul_left_cancel₀ hτ₁.ne' ev

/-- **What two lists of players add together is the sum.**

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms
* `b`, `b'`, `hb`, `hb'`: the two lists (`b`, `b'` implicit)
* `σ`, `C`, `σ'`, `C'`, `τ`, `D`: the numbers of the affine functions (implicit)
* `A`, `A'`, `B`: `W` is affine for the one list, for the other one and for both together

The result is `D = C + C'`. -/
theorem extra_add (h : LowRule k₀ W) {b b' : Multiset (K × ℝ × ℝ)} (hb : AllLow b)
    (hb' : AllLow b') {σ C σ' C' τ D : ℝ} (A : Affine k₀ W b σ C) (A' : Affine k₀ W b' σ' C')
    (B : Affine k₀ W (b + b') τ D) : D = C + C' := by
  have t2 : (0 : ℝ) < 2 := two_pos
  have hd := hb.times t2
  have hd' := hb'.times t2
  obtain ⟨τ₁, E, M⟩ := h.affine (hb'.add hd)
  have B2 := Affine.times h (hb.add hb') t2 B
  rw [show timesLow 2 (b + b') = timesLow 2 b + timesLow 2 b' by
    rw [timesLow, Multiset.map_add, timesLow, timesLow]] at B2
  rw [add_comm] at B
  have e1 := h.extra_diff hb hd (kindNumbers_times 2 b).symm hb' A (Affine.times h hb t2 A) B M
  rw [add_comm] at M
  have e2 := h.extra_diff hb' hd' (kindNumbers_times 2 b').symm hd A' (Affine.times h hb' t2 A') M
    B2
  linarith

end LowRule

end Births

end SafeAgents
