import Trial.Power.CountRand

/-!
# Trial: A move of random time: both rules let a wait be split into two waits

The axiom (a) of G3 (`AxiomG3Split`) read on random waits: a state whose wait is the sum of two
independent random waits `D₁` and `D₂` (`waitAdd`) has the count of a state with the wait `D₁`
whose only successor, reached surely, is a copy with the wait `D₂` (`AxiomG5Split`). Both rules
of `Trial/Power/CountRand.lean` meet it (`eventRule_split`, `capRule_split`): the split of a wait
does not separate the event kernel from the capability kernel; (Chance) and (Cap) do.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Set

/-- **The sum of two independent random waits**: the pairs `(p₁ p₂, d₁ + d₂)`.

* `D₁`, `D₂`: the random waits

The result is a family of pairs `(p, d)`. -/
noncomputable def waitAdd (D₁ D₂ : Multiset (ℝ × ℝ)) : Multiset (ℝ × ℝ) :=
  (D₁ ×ˢ D₂).map fun x => (x.1.1 * x.2.1, x.1.2 + x.2.2)

/-- **The split of a random wait** (axiom (a) of G3 on random waits): the wait `D₁ + D₂`,
independent, gives the count of the wait `D₁` followed surely by a copy with the wait `D₂`.

* `R`: the rule, a count from the random wait and the pairs of the successors

The result is that proposition. -/
def AxiomG5Split (R : Multiset (ℝ × ℝ) → Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ D₁ D₂ : Multiset (ℝ × ℝ), IsWait D₁ → IsWait D₂ →
    ∀ m : Multiset (ℝ × ℝ), PairsIn (Ici 0) m →
      R (waitAdd D₁ D₂) m = R D₁ ((1, R D₂ m) ::ₘ 0)

/-- the mean over a sum of independent waits is the iterated mean.

* `f`: the function of the duration
* `D₁`, `D₂`: the families of pairs `(p, d)`

The result is the equation. -/
theorem waitMean_waitAdd (f : ℝ → ℝ) (D₁ D₂ : Multiset (ℝ × ℝ)) :
    waitMean f (waitAdd D₁ D₂)
      = waitMean (fun d₁ => waitMean (fun d₂ => f (d₁ + d₂)) D₂) D₁ := by
  induction D₁ using Multiset.induction with
  | empty => simp [waitMean, waitAdd]
  | cons p D ih =>
    simp only [waitMean, waitAdd, Multiset.cons_product, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Multiset.map_cons, Multiset.sum_cons, Function.comp_def] at ih ⊢
    rw [ih, ← Multiset.sum_map_mul_left]
    congr 2
    refine Multiset.map_congr rfl fun q _ => ?_
    ring

/-- the mean of a multiplicative function over a sum of independent waits is the product of the
means.

* `f`: the function of the duration (implicit)
* `hf`: `f (d₁ + d₂) = f d₁ * f d₂`
* `D₁`, `D₂`: the families of pairs `(p, d)`

The result is the equation. -/
theorem waitMean_waitAdd_mul {f : ℝ → ℝ} (hf : ∀ d₁ d₂, f (d₁ + d₂) = f d₁ * f d₂)
    (D₁ D₂ : Multiset (ℝ × ℝ)) :
    waitMean f (waitAdd D₁ D₂) = waitMean f D₁ * waitMean f D₂ := by
  rw [waitMean_waitAdd]
  simp only [hf]
  have h : ∀ d₁, waitMean (fun d₂ => f d₁ * f d₂) D₂ = waitMean f D₂ * f d₁ := fun d₁ => by
    have := waitMean_affine f 0 (f d₁) D₂
    simp only [zero_add, zero_mul] at this
    rw [this, mul_comm]
  simp only [h]
  have := waitMean_affine f 0 (waitMean f D₂) D₁
  simp only [zero_add, zero_mul] at this
  rw [this, mul_comm]

/-- the sum of two independent random waits is a random wait.

* `D₁`, `D₂`: the random waits (implicit)
* `h₁`, `h₂`: they are random waits

The result is `IsWait (waitAdd D₁ D₂)`. -/
theorem isWait_waitAdd {D₁ D₂ : Multiset (ℝ × ℝ)} (h₁ : IsWait D₁) (h₂ : IsWait D₂) :
    IsWait (waitAdd D₁ D₂) := by
  have hs : ∀ D : Multiset (ℝ × ℝ), (D.map Prod.fst).sum = waitMean (fun _ => 1) D := fun D => by
    simp [waitMean]
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨hx1, hx2⟩ := Multiset.mem_product.1 hx
    exact ⟨mul_nonneg (h₁.1 _ hx1).1 (h₂.1 _ hx2).1, add_nonneg (h₁.1 _ hx1).2 (h₂.1 _ hx2).2⟩
  · rw [hs, waitMean_waitAdd_mul (fun _ _ => (mul_one 1).symm), ← hs, ← hs, h₁.2, h₂.2, mul_one]

/-- **The event rule meets the split of a random wait**, for `a > 0`.

* `a`, `ζ`: the discount and the exponent (implicit for `a`)
* `ha`: `0 < a`

The result is `AxiomG5Split (eventRule a ζ)`. -/
theorem eventRule_split {a : ℝ} (ha : 0 < a) (ζ : ℝ) : AxiomG5Split (eventRule a ζ) := by
  intro D₁ D₂ h₁ h₂ m _
  have hf : ∀ d₁ d₂ : ℝ, a ^ (ζ * (d₁ + d₂)) = a ^ (ζ * d₁) * a ^ (ζ * d₂) := fun d₁ d₂ => by
    rw [mul_add, Real.rpow_add ha]
  rw [eventRule_eq a ζ m (isWait_waitAdd h₁ h₂), eventRule_eq a ζ _ h₁, eventRule_eq a ζ m h₂,
    waitMean_waitAdd_mul hf]
  simp only [Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    Real.one_rpow, one_mul, add_zero]
  ring

/-- **The capability rule meets the split of a random wait**, for `0 < a < 1`.

* `a`, `ζ`: the discount and the exponent (implicit for `a`)
* `ha`: `0 < a`
* `ha1`: `a < 1`

The result is `AxiomG5Split (capRule a ζ)`. -/
theorem capRule_split {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (ζ : ℝ) :
    AxiomG5Split (capRule a ζ) := by
  intro D₁ D₂ h₁ h₂ m _
  have hb : ∀ D : Multiset (ℝ × ℝ), IsWait D → 0 ≤ waitMean (fun d => a ^ d) D := fun D hD =>
    (waitMean_pos_le_one (f := fun d => a ^ d) hD (fun d _ => Real.rpow_pos_of_pos ha d)
      (fun d hd => Real.rpow_le_one ha.le ha1.le hd)).1.le
  simp only [capRule,
    waitMean_waitAdd_mul (f := fun d => a ^ d) (fun d₁ d₂ => Real.rpow_add ha d₁ d₂),
    Real.mul_rpow (hb D₁ h₁) (hb D₂ h₂), Multiset.map_cons, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_zero, Real.one_rpow, one_mul, add_zero]
  ring

end SafeAgents
