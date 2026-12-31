import Trial.Power.UncertainCountableTime

/-!
# Countably many models with model-dependent discounts

The two normalized beliefs are obtained from the same countable Bayes identity.
In particular, the zero-survival-mass and zero-wait-chance cases need no separate
normalization argument: the corresponding products vanish by
`seen_mul_lowOf_levelPCount`.
-/

namespace SafeAgents.Uncertain.Countable

open scoped BigOperators
open Finset WholeLow WholeAgg

variable {M S : Type}

/-- The total prior mass that survives the present wait without a transition. -/
noncomputable def survivalMassTsum (p : M → ℝ) (a : M → S → ℝ) (s : S) : ℝ :=
  ∑' m, p m * (1 - a m s)

/-- The belief conditional on survival.  Division by zero gives the zero function. -/
noncomputable def survivalBeliefTsum (p : M → ℝ) (a : M → S → ℝ) (s : S) : M → ℝ :=
  fun m => p m * (1 - a m s) / survivalMassTsum p a s

/-- The probability of a next situation, including the model-dependent discount. -/
noncomputable def waitChanceTsum (p : M → ℝ) (a : M → S → ℝ)
    (T : M → S → S → ℝ) (s s' : S) : ℝ :=
  seenChanceTsum p (fun m t => a m s * T m s t) s'

/-- The posterior after a next situation, with the discount in the likelihood. -/
noncomputable def waitBeliefTsum (p : M → ℝ) (a : M → S → ℝ)
    (T : M → S → S → ℝ) (s s' : S) : M → ℝ :=
  beliefAfterTsum p (fun m t => a m s * T m s t) s'

variable [Fintype S] {H : Type} [Fintype H]

/-- **The countable belief time rule with model-dependent discounts.**

The only series hypotheses beyond `IsLawTsum p` are summability of the
prior-weighted current and present-power series.  Summability after multiplication
by a discount or transition probability follows by comparison, since all these
factors lie between zero and one.  The two Bayes identities used for the normalized
beliefs also cover zero survival mass and zero wait chance.
-/
theorem beliefs_timeRule_modelDiscount_tsum {η : ℝ} (hη : η ≠ 0) (κ ξ : ℝ)
    (a : M → S → ℝ) (ha₀ : ∀ m s, 0 ≤ a m s) (ha₁ : ∀ m s, a m s ≤ 1)
    {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s))
    (w : H → ℝ) (I : M → S → H → ℝ) (L : M → S → ℝ)
    (h : ∀ m, TimeRule η κ (a m) (T m) (fun s => levelP ξ w (I m s)) (L m))
    {p : M → ℝ} (hp : IsLawTsum p)
    (hL : ∀ s, Summable fun m => p m * lowOf η (L m s))
    (hI : ∀ s, Summable fun m => p m * lowOf η (levelP ξ w (I m s))) (s : S) :
    lowOf η (levelPCount η p (fun m => L m s)) =
      κ * survivalMassTsum p a s *
          lowOf η (levelPCount η (survivalBeliefTsum p a s)
            (fun m => levelP ξ w (I m s))) +
        ∑ s', waitChanceTsum p a T s s' *
          lowOf η (levelPCount η (waitBeliefTsum p a T s s') (fun m => L m s')) := by
  classical
  have hT0 : ∀ m s s', 0 ≤ T m s s' := fun m s s' => (hT m s).1 s'
  have hT1 : ∀ m s s', T m s s' ≤ 1 := fun m s s' => isLaw_apply_le_one (hT m s) s'
  have haT0 : ∀ m s', 0 ≤ a m s * T m s s' :=
    fun m s' => mul_nonneg (ha₀ m s) (hT0 m s s')
  have haT1 : ∀ m s', a m s * T m s s' ≤ 1 := by
    intro m s'
    simpa using mul_le_mul (ha₁ m s) (hT1 m s s') (hT0 m s s') zero_le_one
  have hsurvLike : Summable fun m => p m * (1 - a m s) := by
    apply Summable.of_nonneg_of_le (f := fun m => p m)
      (g := fun m => p m * (1 - a m s))
    · intro m
      exact mul_nonneg (hp.1 m) (sub_nonneg.2 (ha₁ m s))
    · intro m
      simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (ha₀ m s)) (hp.1 m)
    · exact hp.2.1
  have hsurvProd : Summable fun m =>
      p m * (1 - a m s) * lowOf η (levelP ξ w (I m s)) := by
    apply Summable.of_nonneg_of_le
      (f := fun m => p m * lowOf η (levelP ξ w (I m s)))
      (g := fun m => p m * (1 - a m s) * lowOf η (levelP ξ w (I m s)))
    · intro m
      exact mul_nonneg (mul_nonneg (hp.1 m) (sub_nonneg.2 (ha₁ m s)))
        (lowOf_pos η _).le
    · intro m
      calc
        p m * (1 - a m s) * lowOf η (levelP ξ w (I m s)) =
            (p m * lowOf η (levelP ξ w (I m s))) * (1 - a m s) := by ring
        _ ≤ p m * lowOf η (levelP ξ w (I m s)) :=
          mul_le_of_le_one_right
            (mul_nonneg (hp.1 m) (lowOf_pos η _).le) (sub_le_self 1 (ha₀ m s))
    · exact hI s
  have hwaitLike : ∀ s', Summable fun m => p m * (a m s * T m s s') := by
    intro s'
    apply Summable.of_nonneg_of_le (f := fun m => p m)
      (g := fun m => p m * (a m s * T m s s'))
    · intro m
      exact mul_nonneg (hp.1 m) (haT0 m s')
    · intro m
      simpa using mul_le_mul_of_nonneg_left (haT1 m s') (hp.1 m)
    · exact hp.2.1
  have hwaitProd : ∀ s', Summable fun m =>
      p m * (a m s * T m s s') * lowOf η (L m s') := by
    intro s'
    apply Summable.of_nonneg_of_le (f := fun m => p m * lowOf η (L m s'))
      (g := fun m => p m * (a m s * T m s s') * lowOf η (L m s'))
    · intro m
      exact mul_nonneg (mul_nonneg (hp.1 m) (haT0 m s')) (lowOf_pos η _).le
    · intro m
      calc
        p m * (a m s * T m s s') * lowOf η (L m s') =
            (p m * lowOf η (L m s')) * (a m s * T m s s') := by ring
        _ ≤ p m * lowOf η (L m s') :=
          mul_le_of_le_one_right (mul_nonneg (hp.1 m) (lowOf_pos η _).le) (haT1 m s')
    · exact hL s'
  have hsurvBayes :
      survivalMassTsum p a s *
          lowOf η (levelPCount η (survivalBeliefTsum p a s)
            (fun m => levelP ξ w (I m s))) =
        ∑' m, p m * (1 - a m s) * lowOf η (levelP ξ w (I m s)) := by
    change seenChanceTsum p (fun m _ => 1 - a m s) s *
      lowOf η (levelPCount η (beliefAfterTsum p (fun m _ => 1 - a m s) s)
        (fun m => levelP ξ w (I m s))) = _
    exact seen_mul_lowOf_levelPCount hη hp
      (fun m _ => sub_nonneg.2 (ha₁ m s)) s (fun m => levelP ξ w (I m s))
      hsurvLike hsurvProd
  have hwaitBayes : ∀ s', waitChanceTsum p a T s s' *
      lowOf η (levelPCount η (waitBeliefTsum p a T s s') (fun m => L m s')) =
      ∑' m, p m * (a m s * T m s s') * lowOf η (L m s') := by
    intro s'
    change seenChanceTsum p (fun m t => a m s * T m s t) s' *
      lowOf η (levelPCount η (beliefAfterTsum p (fun m t => a m s * T m s t) s')
        (fun m => L m s')) = _
    exact seen_mul_lowOf_levelPCount hη hp
      (fun m t => mul_nonneg (ha₀ m s) (hT0 m s t)) s' (fun m => L m s')
      (hwaitLike s') (hwaitProd s')
  have hpresent : Summable (fun m =>
      κ * (p m * (1 - a m s) * lowOf η (levelP ξ w (I m s)))) :=
    hsurvProd.mul_left _
  have hfinite : ∀ u : Finset S, Summable (fun m =>
      ∑ s' ∈ u, p m * (a m s * T m s s') * lowOf η (L m s')) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert s' u hs' ih =>
      simp only [Finset.sum_insert hs']
      exact (hwaitProd s').add ih
  have hwait : Summable (fun m =>
      ∑ s', p m * (a m s * T m s s') * lowOf η (L m s')) := by
    simpa using hfinite Finset.univ
  have hrule (m : M) : p m * lowOf η (L m s) =
      κ * (p m * (1 - a m s) * lowOf η (levelP ξ w (I m s))) +
        ∑ s', p m * (a m s * T m s s') * lowOf η (L m s') := by
    have hsum : p m * (a m s * ∑ s', T m s s' * lowOf η (L m s')) =
        ∑ s', p m * (a m s * T m s s') * lowOf η (L m s') := by
      calc
        p m * (a m s * ∑ s', T m s s' * lowOf η (L m s')) =
            (p m * a m s) * ∑ s', T m s s' * lowOf η (L m s') := by ring
        _ = ∑ s', (p m * a m s) * (T m s s' * lowOf η (L m s')) := by
          rw [Finset.mul_sum]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro s' _
          ring
    calc
      p m * lowOf η (L m s) = p m * (κ * (1 - a m s) *
          lowOf η (levelP ξ w (I m s)) +
          a m s * ∑ s', T m s s' * lowOf η (L m s')) := by rw [h m s]
      _ = κ * (p m * (1 - a m s) * lowOf η (levelP ξ w (I m s))) +
          p m * (a m s * ∑ s', T m s s' * lowOf η (L m s')) := by ring
      _ = _ := by rw [hsum]
  have hswap : (∑' m, ∑ s', p m * (a m s * T m s s') * lowOf η (L m s')) =
      ∑ s', ∑' m, p m * (a m s * T m s s') * lowOf η (L m s') := by
    simpa using (Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun s' m => p m * (a m s * T m s s') * lowOf η (L m s'))
      (fun s' _ => hwaitProd s'))
  rw [lowOf_levelPCount hη hp (fun m => L m s) (hL s)]
  calc
    (∑' m, p m * lowOf η (L m s)) = ∑' m,
        (κ * (p m * (1 - a m s) * lowOf η (levelP ξ w (I m s))) +
          ∑ s', p m * (a m s * T m s s') * lowOf η (L m s')) := tsum_congr hrule
    _ = (∑' m, κ * (p m * (1 - a m s) * lowOf η (levelP ξ w (I m s)))) +
        ∑' m, ∑ s', p m * (a m s * T m s s') * lowOf η (L m s') :=
      hpresent.tsum_add hwait
    _ = κ * (∑' m, p m * (1 - a m s) * lowOf η (levelP ξ w (I m s))) +
        ∑ s', ∑' m, p m * (a m s * T m s s') * lowOf η (L m s') := by
      rw [hsurvProd.tsum_mul_left κ, hswap]
    _ = κ * (survivalMassTsum p a s *
          lowOf η (levelPCount η (survivalBeliefTsum p a s)
            (fun m => levelP ξ w (I m s)))) +
        ∑ s', ∑' m, p m * (a m s * T m s s') * lowOf η (L m s') := by
      rw [hsurvBayes]
    _ = _ := by
      rw [Finset.sum_congr rfl fun s' _ => (hwaitBayes s').symm]
      ring

end SafeAgents.Uncertain.Countable
