import SafeAgents.Steer.StrategicPower

/-!
# The requirement for a robot as a power of its power

The steerability of a fleet may ask more of a robot that has more power `I`: `F` is computed from
`S_r − f(I_r)`, where `f(I)` is the requirement (`SafeAgents/Steer/StrategicPower.lean`). There `f`
is proportional to the power, because `F` of a single robot adds up in its power. This file has
another law in the place of this one: a multiple of the power gives a fixed multiple of the
requirement, `f(c I) = m(c) f(I)`.

* **`scale_iff`: for positive powers, a requirement that is not negative and does not fall with the
  power obeys this law exactly if `f(I) = κ I^p`**, with `κ ≥ 0` and `p ≥ 0`. For `p = 2` it grows
  with the square of the power, for `p = 0` it is the same for all robots.
* **`requirementForm_iff`: the same for the steerability of a fleet.** The axioms for robots of
  several kinds, with the power as the kind, and the law for the requirement hold exactly for
  `−(κ/ξ) log₂ ∑_r 2^(−ξ (S_r − κ' I_r^p))`.
* **What happens at the power 0** (`scale_iff_zero`): for `p > 0` a robot without power has the
  requirement 0. For `p = 0` its requirement can be any number from 0 to that of the others. So the
  claim that `f(I) = κ I^p` for the power 0, too, is false (`not_ScaleAtZero`): all robots with some
  power may have the same requirement, and a robot without power none.

Definitions: `ScaleLaw`, `ScaleAtZero`, `RequirementScales`.
-/

namespace SafeAgents

namespace Steerability

open Set

/-- **A multiple of the power gives a fixed multiple of the requirement.**

* `D`: the possible powers
* `f`: the requirement for each power

The result is a proposition: for each factor `c > 0` there is one factor for the requirement. -/
def ScaleLaw (D : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ m : ℝ → ℝ, ∀ c I : ℝ, 0 < c → I ∈ D → f (c * I) = m c * f I

/-- **The law forces a power of the power**, for positive powers.

* `f`: the requirement (implicit)
* `h`: the law
* `hm`: more power never lowers the requirement
* `h0`: the requirement is not negative

The result is the factor `κ ≥ 0`, the exponent `p ≥ 0` and the equation. -/
theorem scaleLaw_form {f : ℝ → ℝ} (h : ScaleLaw (Ioi 0) f) (hm : MonotoneOn f (Ioi 0))
    (h0 : ∀ I, 0 < I → 0 ≤ f I) :
    ∃ κ p : ℝ, 0 ≤ κ ∧ 0 ≤ p ∧ ∀ I, 0 < I → f I = κ * I ^ p := by
  obtain ⟨m, h⟩ := h
  have hf : ∀ c, 0 < c → f c = m c * f 1 := fun c hc => by
    rw [← h c 1 hc (mem_Ioi.2 one_pos), mul_one]
  rcases (h0 1 one_pos).eq_or_lt with h1 | h1
  · exact ⟨0, 0, le_rfl, le_rfl, fun I hI => by rw [hf I hI, ← h1, mul_zero, zero_mul]⟩
  have hmul : ∀ a b, 0 < a → 0 < b → m (a * b) = m a * m b := fun a b ha hb => by
    refine mul_right_cancel₀ h1.ne' ?_
    rw [← hf _ (mul_pos ha hb), h a b ha hb, hf b hb, mul_assoc]
  have hm1 : m 1 = 1 := mul_right_cancel₀ h1.ne' (by rw [← hf 1 one_pos, one_mul])
  have hpos : ∀ c, 0 < c → 0 < m c := fun c hc => by
    have h2 : m c * m c⁻¹ = 1 := by
      rw [← hmul c c⁻¹ hc (inv_pos.2 hc), mul_inv_cancel₀ hc.ne', hm1]
    refine lt_of_le_of_ne ?_ fun e => by rw [← e, zero_mul] at h2; exact zero_ne_one h2
    by_contra hlt
    have := h0 c hc
    rw [hf c hc] at this
    exact absurd this (not_le.2 (mul_neg_of_neg_of_pos (not_le.1 hlt) h1))
  obtain ⟨p, hp, hω⟩ := monotone_additive_linear ⊤
    (ω := fun x : (⊤ : AddSubsemigroup ℝ) => Real.log (m (Real.exp x))) (fun x y hxy => by
      refine Real.log_le_log (hpos _ (Real.exp_pos _)) (le_of_mul_le_mul_right ?_ h1)
      rw [← hf _ (Real.exp_pos _), ← hf _ (Real.exp_pos _)]
      exact hm (mem_Ioi.2 (Real.exp_pos _)) (mem_Ioi.2 (Real.exp_pos _)) (Real.exp_le_exp.2 hxy))
    (fun x y => by
      rw [AddMemClass.coe_add, Real.exp_add, hmul _ _ (Real.exp_pos _) (Real.exp_pos _),
        Real.log_mul (hpos _ (Real.exp_pos _)).ne' (hpos _ (Real.exp_pos _)).ne'])
  refine ⟨f 1, p, h1.le, hp, fun I hI => ?_⟩
  have h3 := hω ⟨Real.log I, trivial⟩
  simp only [Real.exp_log hI] at h3
  rw [hf I hI, mul_comm, Real.rpow_def_of_pos hI, ← Real.exp_log (hpos I hI), h3, mul_comm p]

/-- **For positive powers the law, "more power never lowers the requirement" and "the requirement is
not negative" hold exactly for `f(I) = κ I^p`** with `κ ≥ 0` and `p ≥ 0`.

* `f`: the requirement for each power

The result is the equivalence. -/
theorem scale_iff (f : ℝ → ℝ) :
    (ScaleLaw (Ioi 0) f ∧ MonotoneOn f (Ioi 0) ∧ ∀ I, 0 < I → 0 ≤ f I) ↔
      ∃ κ p : ℝ, 0 ≤ κ ∧ 0 ≤ p ∧ ∀ I, 0 < I → f I = κ * I ^ p := by
  refine ⟨fun h => scaleLaw_form h.1 h.2.1 h.2.2, fun ⟨κ, p, hκ, hp, h⟩ => ⟨⟨fun c => c ^ p,
    fun c I hc hI => ?_⟩, fun a ha b hb hab => ?_, fun I hI => ?_⟩⟩
  · rw [h _ (mul_pos hc hI), h I hI, Real.mul_rpow hc.le (le_of_lt hI)]
    ring
  · rw [h a ha, h b hb]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_of_lt ha) hab hp) hκ
  · rw [h I hI]
    exact mul_nonneg hκ (Real.rpow_nonneg hI.le p)

/-! ### A robot without power -/

/-- **The law with the power 0 among the powers**, for a requirement that is not 0 everywhere:
either it is `κ I^p` with `p > 0`, and then a robot without power has the requirement 0; or all
robots with some power have the same requirement `κ`, and a robot without power has any requirement
from 0 to `κ`.

* `f`: the requirement for each power

The result is the equivalence. -/
theorem scale_iff_zero (f : ℝ → ℝ) :
    (ScaleLaw (Ici 0) f ∧ MonotoneOn f (Ici 0) ∧ (∀ I, 0 ≤ I → 0 ≤ f I) ∧
      ∃ I, 0 ≤ I ∧ f I ≠ 0) ↔
    (∃ κ p : ℝ, 0 < κ ∧ 0 < p ∧ ∀ I, 0 ≤ I → f I = κ * I ^ p) ∨
      ∃ κ : ℝ, 0 < κ ∧ 0 ≤ f 0 ∧ f 0 ≤ κ ∧ ∀ I, 0 < I → f I = κ := by
  constructor
  · rintro ⟨⟨m, h⟩, hm, h0, I₀, hI₀, hne⟩
    obtain ⟨κ, p, hκ, hp, hf⟩ := scaleLaw_form (f := f)
      ⟨m, fun c I hc hI => h c I hc (Ioi_subset_Ici_self hI)⟩
      (hm.mono Ioi_subset_Ici_self) fun I hI => h0 I hI.le
    have hz : ∀ I, 0 < I → f 0 ≤ f I := fun I hI => hm (mem_Ici.2 le_rfl) (mem_Ici.2 hI.le) hI.le
    have hκ' : 0 < κ := by
      refine lt_of_le_of_ne hκ fun e => hne ?_
      have h1 : ∀ I, 0 < I → f I = 0 := fun I hI => by rw [hf I hI, ← e, zero_mul]
      rcases hI₀.eq_or_lt with rfl | hI
      · exact le_antisymm ((hz 1 one_pos).trans (h1 1 one_pos).le) (h0 0 le_rfl)
      · exact h1 I₀ hI
    rcases hp.eq_or_lt with rfl | hp'
    · refine Or.inr ⟨κ, hκ', h0 0 le_rfl, ?_, fun I hI => by rw [hf I hI, Real.rpow_zero, mul_one]⟩
      have := hz 1 one_pos
      rwa [hf 1 one_pos, Real.rpow_zero, mul_one] at this
    · refine Or.inl ⟨κ, p, hκ', hp', fun I hI => ?_⟩
      rcases hI.eq_or_lt with rfl | hI
      · -- `f 0 = m 2 · f 0` with `m 2 = 2^p > 1`
        have h2 : m 2 = 2 ^ p := by
          have e := h 2 1 two_pos (mem_Ici.2 zero_le_one)
          rw [hf _ (by norm_num), hf 1 one_pos, Real.one_rpow, mul_one, mul_one, mul_comm] at e
          exact (mul_right_cancel₀ hκ'.ne' e).symm
        have h3 := h 2 0 two_pos (mem_Ici.2 le_rfl)
        rw [mul_zero, h2] at h3
        have h4 : (1 : ℝ) < 2 ^ p := Real.one_lt_rpow one_lt_two hp'
        have h5 : f 0 * ((2 : ℝ) ^ p - 1) = 0 := by linarith
        rw [Real.zero_rpow hp'.ne', mul_zero]
        exact (mul_eq_zero.1 h5).resolve_right (by linarith)
      · exact hf I hI
  · rintro (⟨κ, p, hκ, hp, h⟩ | ⟨κ, hκ, h0, h1, h⟩)
    · refine ⟨⟨fun c => c ^ p, fun c I hc hI => ?_⟩, fun a ha b hb hab => ?_, fun I hI => ?_,
        1, zero_le_one, ?_⟩
      · rw [h _ (mul_nonneg hc.le hI), h I hI, Real.mul_rpow hc.le hI]
        ring
      · rw [h a ha, h b hb]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha hab hp.le) hκ.le
      · rw [h I hI]
        exact mul_nonneg hκ.le (Real.rpow_nonneg hI p)
      · rw [h 1 zero_le_one, Real.one_rpow, mul_one]
        exact hκ.ne'
    · refine ⟨⟨fun _ => 1, fun c I hc hI => ?_⟩, fun a ha b hb hab => ?_, fun I hI => ?_,
        1, zero_le_one, ?_⟩
      · rcases (mem_Ici.1 hI).eq_or_lt with rfl | hI
        · rw [mul_zero, one_mul]
        · rw [h _ (mul_pos hc hI), h I hI, one_mul]
      · rcases (mem_Ici.1 ha).eq_or_lt with rfl | ha
        · rcases (mem_Ici.1 hb).eq_or_lt with rfl | hb
          · exact le_rfl
          · rw [h b hb]; exact h1
        · rw [h a ha, h b (lt_of_lt_of_le ha hab)]
      · rcases hI.eq_or_lt with rfl | hI
        · exact h0
        · rw [h I hI]; exact hκ.le
      · rw [h 1 one_pos]
        exact hκ.ne'

/-- **A claim that is false**: with the power 0 among the powers, the law still forces `κ I^p` for
all powers, with `p ≥ 0` and `0^0 = 1`.

The result is a proposition; it is refuted by `not_ScaleAtZero`, and `scale_iff_zero` says what is
true in its place. -/
def ScaleAtZero : Prop := ∀ f : ℝ → ℝ, ScaleLaw (Ici 0) f → MonotoneOn f (Ici 0) →
  (∀ I, 0 ≤ I → 0 ≤ f I) → (∃ I, 0 ≤ I ∧ f I ≠ 0) →
    ∃ κ p : ℝ, 0 ≤ p ∧ ∀ I, 0 ≤ I → f I = κ * I ^ p

/-- **All robots with some power may have the requirement 1, and a robot without power 0.**

The result is the negation. -/
theorem not_ScaleAtZero : ¬ ScaleAtZero := fun h => by
  have hpos : ∀ I : ℝ, 0 < I → (if I = 0 then (0 : ℝ) else 1) = 1 := fun I hI =>
    ite_eq_right hI.ne'
  obtain ⟨h1, h2, h3, h4⟩ := (scale_iff_zero fun I => if I = 0 then 0 else 1).2
    (Or.inr ⟨1, one_pos, by simp, by simp, hpos⟩)
  obtain ⟨κ, p, -, hf⟩ := h _ h1 h2 h3 h4
  have e0 := hf 0 le_rfl
  have e1 := hf 1 zero_le_one
  have e2 := hf 2 zero_le_two
  simp only [one_ne_zero, ite_true, ite_false, two_ne_zero, Real.one_rpow, mul_one] at e0 e1 e2
  rw [← e1, one_mul] at e0 e2
  rcases eq_or_ne p 0 with rfl | hp
  · rw [Real.rpow_zero] at e0
    exact zero_ne_one e0
  · rcases lt_or_gt_of_ne hp with hp | hp
    · exact absurd e2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hp).ne'
    · exact absurd e2 (Real.one_lt_rpow one_lt_two hp).ne

/-! ### The steerability of a fleet -/

/-- **The law for the requirement, said about `F`**: a robot meets its requirement exactly if it has
`F = 0` on its own. If a robot of the power `I` with the steerability `v` just meets its
requirement, so does a robot of the power `c I` with the steerability `m(c) v`.

* `Φ`: the steerability of a fleet, from the powers and the steerabilities of its robots

The result is a proposition. -/
def RequirementScales (Φ : List (Ioi (0 : ℝ) × ℝ) → ℝ) : Prop :=
  ∃ m : ℝ → ℝ, ∀ (c : ℝ) (hc : 0 < c) (I : Ioi (0 : ℝ)) (v : ℝ), Φ [(I, v)] = 0 →
    Φ [(⟨c * I, mul_pos hc I.2⟩, m c * v)] = 0

/-- **The steerability of a fleet whose requirements are a power of the power**: exactly
`−(κ/ξ) log₂ ∑_r 2^(−ξ (S_r − κ' I_r^p))` meets the axioms for robots of several kinds with the
power as the kind, "more power never raises `F`", "a robot of steerability 0 has at most `F = 0`"
and the law for the requirement.

* `Φ`: the steerability of a fleet (implicit), from the powers and the steerabilities of its robots

The result is the equivalence. -/
theorem requirementForm_iff {Φ : List (Ioi (0 : ℝ) × ℝ) → ℝ} :
    (∃ κ ξ κ' p : ℝ, 0 < κ ∧ 0 < ξ ∧ 0 ≤ κ' ∧ 0 ≤ p ∧ ∀ l : List (Ioi (0 : ℝ) × ℝ), l ≠ [] →
      Φ l = κ * fleet ξ (l.map fun r => r.2 - κ' * (r.1 : ℝ) ^ p)) ↔
    KindAxioms Φ ∧ KindAddOff Φ ∧
      (∀ (I I' : Ioi (0 : ℝ)) (v : ℝ), I ≤ I' → Φ [(I', v)] ≤ Φ [(I, v)]) ∧
      (∀ I, Φ [(I, 0)] ≤ 0) ∧ RequirementScales Φ := by
  have single : ∀ {κ ξ : ℝ} {ω : Ioi (0 : ℝ) → ℝ}, 0 < ξ →
      (∀ l : List (Ioi (0 : ℝ) × ℝ), l ≠ [] → Φ l = κ * fleet ξ (l.map fun r => r.2 - ω r.1)) →
      ∀ I v, Φ [(I, v)] = κ * (v - ω I) := fun hξ h I v => by
    rw [h _ (by simp), List.map_singleton, fleet_singleton hξ.ne']
  constructor
  · rintro ⟨κ, ξ, κ', p, hκ, hξ, hκ', hp, h⟩
    have h1 := single (ω := fun I : Ioi (0 : ℝ) => κ' * (I : ℝ) ^ p) hξ h
    obtain ⟨hA, hB⟩ := kindAxioms_of_kindForm (Φ := Φ)
      ⟨κ, ξ, fun I => κ' * (I : ℝ) ^ p, hκ, hξ, h⟩
    refine ⟨hA, hB, fun I I' v hI => ?_, fun I => ?_, fun c => c ^ p, fun c hc I v hv => ?_⟩
    · rw [h1, h1]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (le_of_lt I.2) hI hp) hκ') v) hκ.le
    · rw [h1]
      exact mul_nonpos_of_nonneg_of_nonpos hκ.le
        (by linarith [mul_nonneg hκ' (Real.rpow_nonneg (le_of_lt I.2) p)])
    · rw [h1] at hv ⊢
      have hv' := (mul_eq_zero.1 hv).resolve_left hκ.ne'
      rw [Real.mul_rpow hc.le (le_of_lt I.2)]
      rw [show v = κ' * (I : ℝ) ^ p by linarith]
      ring
  · rintro ⟨hA, hB, hmono, hnn, m, hscale⟩
    obtain ⟨κ, ξ, ω, hκ, hξ, h⟩ := kindForm_iff.2 ⟨hA, hB⟩
    have h1 := single hξ h
    -- the requirement as a function of all numbers
    set f : ℝ → ℝ := fun x => if hx : 0 < x then ω ⟨x, hx⟩ else 0 with hf
    have hfI : ∀ I : Ioi (0 : ℝ), f I = ω I := fun I => dite_eq_left I.2
    obtain ⟨κ', p, hκ', hp, hform⟩ := scaleLaw_form (f := f)
      ⟨m, fun c I hc hI => by
        have e := hscale c hc ⟨I, hI⟩ (ω ⟨I, hI⟩) (by rw [h1, sub_self, mul_zero])
        rw [h1] at e
        have e' := (mul_eq_zero.1 e).resolve_left hκ.ne'
        rw [hfI ⟨I, hI⟩, hfI ⟨c * I, mul_pos hc hI⟩]
        linarith⟩
      (fun a ha b hb hab => by
        have e := hmono ⟨a, ha⟩ ⟨b, hb⟩ 0 hab
        rw [h1, h1] at e
        rw [hfI ⟨a, ha⟩, hfI ⟨b, hb⟩]
        linarith [le_of_mul_le_mul_left e hκ])
      (fun I hI => by
        have e := hnn ⟨I, hI⟩
        rw [h1] at e
        rw [hfI ⟨I, hI⟩]
        by_contra hlt
        exact absurd e (not_le.2 (mul_pos hκ (by linarith [not_le.1 hlt]))))
    refine ⟨κ, ξ, κ', p, hκ, hξ, hκ', hp, fun l hl => ?_⟩
    rw [h l hl]
    congr 2
    exact List.map_congr_left fun r _ => by rw [← hfI r.1, hform r.1 r.1.2]

end Steerability

end SafeAgents
