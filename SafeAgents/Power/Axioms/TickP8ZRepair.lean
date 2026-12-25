import SafeAgents.Power.Axioms.TickZ2Repair

/-!
# (P8-Z) on the Tick domain at the pairs where the capabilities multiply

The core of the repaired claim (wave 12, task S3TC).  The individual power is formula (2),
`I = λ ld ∑ C^ζ`, and the aggregate of a situation with one counted human is `P = Ψ(I)`.  (P8-Z) is
used only at products of the gadgets of `TickZ2Gadget.lean` whose events end by a waypoint move
(`PAddsAtPairs`).  There the powers of the first component fill `[0, ∞)`, those of the second the
whole line, and they add; so `Ψ (y + z) = Ψ y + Ψ z` for `y ≥ 0`, hence for all `y`, and a
continuous `Ψ` is linear (`linear_of_pAddsAtPairs`).
-/

namespace SafeAgents

namespace Z2Gadget

open Set

/-- **The aggregates add at the products of the gadgets** (a device of the proofs): (P8-Z) for two
gadgets whose events end by a waypoint move, the first of duration 1 and the second of duration 0,
at the pair of the start states, where the two gadgets and their product are admissible and a goal
of the second that holds at `start` holds at every state.

* `P`: the aggregate

The result is the proposition that `P` adds at these products. -/
def PAddsAtPairs (P : PPObject ℝ) : Prop :=
  ∀ {n m : ℕ} (T₁ : Fin n → St → Bool) (p₁ : Fin n → ℝ) (T₂ : Fin m → St → Bool)
    (p₂ : Fin m → ℝ), (sit 1 true T₁ p₁).Adm → (sit 0 true T₂ p₂).Adm →
    (par true T₁ p₁ T₂ p₂).Adm → (∀ g, T₂ g St.start = true → ∀ x, T₂ g x = true) →
    (par true T₁ p₁ T₂ p₂).ppv P (St.start, St.start, .fresh) =
      (sit 1 true T₁ p₁).ppv P St.start + (sit 0 true T₂ p₂).ppv P St.start

/-- **A continuous function that is additive for a first argument `≥ 0` is linear.**

* `Ψ`: the function (implicit)
* `hΨ`: it is continuous
* `h`: `Ψ (y + z) = Ψ y + Ψ z` for `y ≥ 0` and every `z`

The result is `Ψ y = μ * y` for some `μ`. -/
theorem linear_of_halfAdditive {Ψ : ℝ → ℝ} (hΨ : Continuous Ψ)
    (h : ∀ y z : ℝ, 0 ≤ y → Ψ (y + z) = Ψ y + Ψ z) : ∃ μ : ℝ, ∀ y, Ψ y = μ * y := by
  have h0 : Ψ 0 = 0 := by
    have := h 0 0 le_rfl
    rw [add_zero] at this
    linarith
  have hadd : ∀ y z, Ψ (y + z) = Ψ y + Ψ z := by
    intro y z
    rcases le_total 0 y with hy | hy
    · exact h y z hy
    · have h1 := h (-y) (y + z) (neg_nonneg.2 hy)
      have h2 := h (-y) y (neg_nonneg.2 hy)
      rw [neg_add_cancel_left] at h1
      rw [neg_add_cancel, h0] at h2
      linarith
  refine ⟨Ψ 1, fun y => ?_⟩
  have h1 := map_real_smul (AddMonoidHom.mk' Ψ hadd) hΨ y 1
  simpa [mul_comm] using h1

/-- **The aggregate is linear in the individual power** ((P8-Z) on the Tick domain, repaired): for
the power form of the capability, formula (2) for the individual power, and `P = Ψ(I)` at the start
states of the situations with one counted human, with `Ψ` continuous, (P8-Z) at the products of the
gadgets makes `Ψ` linear.

* `C`, `I`: the capability and the individual power (implicit)
* `P`: the aggregate (implicit)
* `Ψ`: the function of the individual power (implicit)
* `lam`, `ζ`: the parameters of formula (2) (implicit)
* `hC`: the capability has the power form
* `hlam`: `0 < lam`
* `hζ`: `0 < ζ`
* `hI`: formula (2) on every realised list of capabilities
* `hP`: `P = Ψ(I)` at the start states of the admissible situations with one counted human
* `hΨ`: `Ψ` is continuous
* `h8`: the aggregates add at the products of the gadgets

The result is `Ψ y = μ * y` for some `μ`. -/
theorem linear_of_pAddsAtPairs {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ} {Ψ : ℝ → ℝ}
    {lam ζ : ℝ} (hC : TickGACPowForm C) (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = Ψ (σ.ipv I h x)) (hΨ : Continuous Ψ) (h8 : PAddsAtPairs P) :
    ∃ μ : ℝ, ∀ y, Ψ y = μ * y := by
  obtain ⟨s, a, hs, ha, ha1, hform⟩ := hC
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the inner function, read at the mean discount
  set g : ℝ → ℝ := fun q => (q ^ s) ^ ζ with hg
  have hgc : Continuous g := (Real.continuous_rpow_const hζ.le).comp
    (Real.continuous_rpow_const hs.le)
  have hg0 : g 0 = 0 := by simp only [hg, Real.zero_rpow hs.ne', Real.zero_rpow hζ.ne']
  have hg1 : g 1 = 1 := by simp only [hg, Real.one_rpow]
  have hgm : ∀ {p q : ℝ}, 0 ≤ p → 0 ≤ q → g (p * q) = g p * g q := fun hp hq => by
    simp only [hg]
    rw [Real.mul_rpow hp hq, Real.mul_rpow (Real.rpow_nonneg hp s) (Real.rpow_nonneg hq s)]
  have hgpos : ∀ {q : ℝ}, 0 < q → 0 < g q := fun hq =>
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hq s) ζ
  -- the outer function
  have hF : ∀ y : ℝ, lam * Real.logb 2 (2 ^ (y / lam)) = y := fun y => by
    rw [Real.logb_rpow two_pos (by norm_num)]
    field_simp
  refine linear_of_halfAdditive hΨ fun y z hy => ?_
  obtain ⟨n₁, u, hu, hX⟩ : ∃ (n₁ : ℕ) (u : ℝ), u ∈ Icc (0 : ℝ) 1 ∧
      1 + n₁ * g (a * u) = 2 ^ (y / lam) := by
    have h1 : (1 : ℝ) ≤ 2 ^ (y / lam) :=
      Real.one_le_rpow one_le_two (div_nonneg hy hlam.le)
    rcases h1.eq_or_lt with h | h
    · exact ⟨0, 1, h1m, by rw [Nat.cast_zero, zero_mul, add_zero, h]⟩
    · obtain ⟨n, u, -, hu, hn⟩ := exists_nat_mul_eq (g := fun q => g (a * q))
        (hgc.comp (continuous_const_mul a)).continuousOn (by simp only [mul_zero, hg0])
        (by simp only [mul_one]; exact hgpos ha) (sub_pos.2 h)
      exact ⟨n, u, ⟨hu.1.le, hu.2⟩, by rw [hn]; ring⟩
  obtain ⟨n₂, v, hn₂, hv, hY⟩ := exists_nat_mul_eq (g := g) hgc.continuousOn hg0
    (by rw [hg1]; exact one_pos) (Real.rpow_pos_of_pos two_pos (z / lam))
  obtain ⟨⟨hA₁, hA₂, hA⟩, e1, e2, e3⟩ := pair_values (f := fun c => c ^ ζ)
    (F := fun S => lam * Real.logb 2 S) (G := fun q => q ^ s) ha hform hI
    (Real.zero_rpow hs.ne') (Real.zero_rpow hζ.ne') 1 n₁ n₂ false u v le_rfl hu
    ⟨hv.1.le, hv.2⟩ (Or.inr ⟨hn₂, hv.1⟩)
  have e1' : (sit 1 true (famT true 1 n₁) (famP 1 n₁ u)).ipv I Mv.human St.start = y := by
    refine e1.trans (Eq.trans ?_ (hF y))
    show lam * Real.logb 2 (((1 : ℕ) : ℝ) * g 1 + n₁ * g (a * u)) = _
    rw [Nat.cast_one, hg1, one_mul, hX]
  have e2' : (sit 0 true (famT false 1 n₂) (famP 1 n₂ v)).ipv I Mv.human St.start = z := by
    refine e2.trans (Eq.trans ?_ (hF z))
    show lam * Real.logb 2 (0 + n₂ * g v) = _
    rw [zero_add, hY]
  have e3' : (par true (famT true 1 n₁) (famP 1 n₁ u) (famT false 1 n₂) (famP 1 n₂ v)).ipv I
      Mv.human (St.start, St.start, .fresh) = y + z := by
    refine e3.trans (Eq.trans ?_ (hF (y + z)))
    show lam * Real.logb 2 (((1 : ℕ) : ℝ) * (0 + n₂ * g v) + n₁ * (0 + n₂ * g (a * u * v))) = _
    rw [hgm (mul_nonneg ha.le hu.1) hv.1.le, add_div, Real.rpow_add two_pos, ← hX, ← hY,
      Nat.cast_one]
    congr 2
    ring
  have h := h8 _ _ _ _ hA₁ hA₂ hA (famT_kept false 1 n₂)
  rw [hP _ Mv.human St.start hA₁ rfl rfl, hP _ Mv.human St.start hA₂ rfl rfl, e1', e2'] at h
  rw [← h, ← e3']
  exact (hP (par true (famT true 1 n₁) (famP 1 n₁ u) (famT false 1 n₂) (famP 1 n₂ v)) Mv.human
    (St.start, St.start, .fresh) hA rfl rfl).symm

end Z2Gadget

end SafeAgents
