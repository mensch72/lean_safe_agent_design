import Trial.Power.UncertainCountable

/-!
# The belief time rule for countably many models

All infinite sums below are real `tsum`s.  The summability hypotheses are
explicit; no finite-model instance is used.
-/

namespace SafeAgents

open scoped BigOperators
open Finset WholeLow WholeAgg

namespace Uncertain.Countable

variable {M O : Type}

/-- The order-`η` mean over an arbitrary type of models. -/
noncomputable def levelPCount (η : ℝ) (p : M → ℝ) (f : M → ℝ) : ℝ :=
  levelL η (∑' m, p m * lowOf η (f m))

/-- A countable probability law has a point of positive mass. -/
theorem exists_pos_of_isLawTsum {p : M → ℝ} (hp : IsLawTsum p) : ∃ m, 0 < p m := by
  by_contra! h
  have hz : p = fun _ => 0 := funext fun m => le_antisymm (h m) (hp.1 m)
  have h0 : (∑' m, p m) = 0 := by rw [hz]; exact tsum_zero
  rw [hp.2.2] at h0
  norm_num at h0

/-- The lack of power of a countable order-`η` mean is its weighted series. -/
theorem lowOf_levelPCount {η : ℝ} (hη : η ≠ 0) {p : M → ℝ} (hp : IsLawTsum p)
    (f : M → ℝ) (hf : Summable fun m => p m * lowOf η (f m)) :
    lowOf η (levelPCount η p f) = ∑' m, p m * lowOf η (f m) := by
  unfold levelPCount
  apply lowOf_levelL hη
  obtain ⟨m, hm⟩ := exists_pos_of_isLawTsum hp
  exact hf.tsum_pos (fun k => mul_nonneg (hp.1 k) (lowOf_pos η (f k)).le) m
    (mul_pos hm (lowOf_pos η (f m)))

/-- Every value of a finite probability law is at most one. -/
theorem isLaw_apply_le_one {ι : Type} [Fintype ι] {q : ι → ℝ} (hq : IsLaw q) (i : ι) :
    q i ≤ 1 := by
  calc
    q i ≤ ∑ j, q j := Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
    _ = 1 := hq.2

/-- The countable Bayes identity after taking `lowOf` of the order-`η` mean.
The likelihood series is assumed summable so that the zero-chance case also
holds; in the positive case this follows from positivity of the seen chance. -/
theorem seen_mul_lowOf_levelPCount {η : ℝ} (hη : η ≠ 0) {p : M → ℝ}
    (hp : IsLawTsum p) {l : M → O → ℝ} (hl : ∀ m o, 0 ≤ l m o) (o : O) (f : M → ℝ)
    (hlsum : Summable fun m => p m * l m o)
    (hf : Summable fun m => p m * l m o * lowOf η (f m)) :
    seenChanceTsum p l o * lowOf η (levelPCount η (beliefAfterTsum p l o) f) =
      ∑' m, p m * l m o * lowOf η (f m) := by
  have hnonneg : 0 ≤ seenChanceTsum p l o :=
    tsum_nonneg fun m => mul_nonneg (hp.1 m) (hl m o)
  by_cases ho : 0 < seenChanceTsum p l o
  · have hq := beliefAfterTsum_law hp hl ho
    have hqsum : Summable fun m => beliefAfterTsum p l o m * lowOf η (f m) := by
      apply (hf.div_const (seenChanceTsum p l o)).congr
      intro m
      unfold beliefAfterTsum
      ring
    rw [lowOf_levelPCount hη hq f hqsum]
    exact seen_mul_afterTsum_of_pos (fun m => lowOf η (f m)) o hf ho
  · have hz : seenChanceTsum p l o = 0 := le_antisymm (le_of_not_gt ho) hnonneg
    rw [hz, zero_mul]
    have hzero : (∑' m, p m * l m o) = 0 := by simpa [seenChanceTsum] using hz
    have hterm : ∀ m, p m * l m o = 0 := by
      intro m
      by_contra hm
      have hpos : 0 < p m * l m o :=
        lt_of_le_of_ne (mul_nonneg (hp.1 m) (hl m o)) (Ne.symm hm)
      have hpossum := hlsum.tsum_pos
        (fun k => mul_nonneg (hp.1 k) (hl k o)) m hpos
      rw [hzero] at hpossum
      exact (lt_irrefl 0 hpossum)
    have hfun : (fun m => p m * l m o * lowOf η (f m)) = fun _ => (0 : ℝ) := by
      funext m
      rw [hterm m, zero_mul]
    rw [hfun, tsum_zero]

variable {H S : Type} [Fintype H] [Fintype S]

/-- **The countable belief time rule with a common discount.**  In every model,
`L m` obeys `TimeRule`.  The two summability families say that the present and
long-term powerlessness series are summable under the prior `p`.  Summability
of all transition-weighted series used in the proof follows by comparison,
because every transition row is a finite probability law. -/
theorem beliefs_timeRule_tsum {η : ℝ} (hη : η ≠ 0) (κ ξ : ℝ) (a : S → ℝ)
    {T : M → S → S → ℝ} (hT : ∀ m s, IsLaw (T m s)) (w : H → ℝ)
    (I : M → S → H → ℝ) (L : M → S → ℝ)
    (h : ∀ m, TimeRule η κ a (T m) (fun s => levelP ξ w (I m s)) (L m))
    {p : M → ℝ} (hp : IsLawTsum p)
    (hL : ∀ s, Summable fun m => p m * lowOf η (L m s))
    (hI : ∀ s, Summable fun m => p m * lowOf η (levelP ξ w (I m s))) (s : S) :
    lowOf η (levelPCount η p (fun m => L m s)) =
      κ * (1 - a s) * lowOf η (levelPCount η p (fun m => levelP ξ w (I m s))) +
        a s * ∑ s', seenChanceTsum p (fun m => T m s) s' *
          lowOf η (levelPCount η (beliefAfterTsum p (fun m => T m s) s')
            (fun m => L m s')) := by
  classical
  have hT0 : ∀ m s s', 0 ≤ T m s s' := fun m s s' => (hT m s).1 s'
  have hT1 : ∀ m s s', T m s s' ≤ 1 := fun m s s' => isLaw_apply_le_one (hT m s) s'
  have hlike : ∀ s', Summable fun m => p m * T m s s' := by
    intro s'
    apply Summable.of_nonneg_of_le (f := fun m => p m) (g := fun m => p m * T m s s')
    · intro m
      exact mul_nonneg (hp.1 m) (hT0 m s s')
    · intro m
      simpa using mul_le_mul_of_nonneg_left (hT1 m s s') (hp.1 m)
    · exact hp.2.1
  have hprod : ∀ s', Summable fun m => p m * T m s s' * lowOf η (L m s') := by
    intro s'
    apply Summable.of_nonneg_of_le (f := fun m => p m * lowOf η (L m s'))
      (g := fun m => p m * T m s s' * lowOf η (L m s'))
    · intro m
      exact mul_nonneg (mul_nonneg (hp.1 m) (hT0 m s s')) (lowOf_pos η (L m s')).le
    · intro m
      calc
        p m * T m s s' * lowOf η (L m s') =
            (p m * lowOf η (L m s')) * T m s s' := by ring
        _ ≤ p m * lowOf η (L m s') :=
          mul_le_of_le_one_right (mul_nonneg (hp.1 m) (lowOf_pos η (L m s')).le)
            (hT1 m s s')
    · exact hL s'
  have hpresent : Summable fun m =>
      κ * (1 - a s) * (p m * lowOf η (levelP ξ w (I m s))) := (hI s).mul_left _
  have hfinite : ∀ u : Finset S, Summable (fun m =>
      ∑ s' ∈ u, p m * T m s s' * lowOf η (L m s')) := by
    intro u
    induction u using Finset.induction_on with
    | empty => simp
    | @insert s' u hs' ih =>
      simp only [Finset.sum_insert hs']
      exact (hprod s').add ih
  have hwait0 : Summable (fun m => ∑ s', p m * T m s s' * lowOf η (L m s')) := by
    simpa using hfinite Finset.univ
  have hwait : Summable (fun m => a s * ∑ s', p m * T m s s' * lowOf η (L m s')) :=
    hwait0.mul_left _
  have hrule (m : M) : p m * lowOf η (L m s) =
      κ * (1 - a s) * (p m * lowOf η (levelP ξ w (I m s))) +
        a s * ∑ s', p m * T m s s' * lowOf η (L m s') := by
    have hsum : p m * (∑ s', T m s s' * lowOf η (L m s')) =
        ∑ s', p m * T m s s' * lowOf η (L m s') := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s' _
      ring
    calc
      p m * lowOf η (L m s) = p m * (κ * (1 - a s) * lowOf η (levelP ξ w (I m s)) +
          a s * ∑ s', T m s s' * lowOf η (L m s')) := by rw [h m s]
      _ = κ * (1 - a s) * (p m * lowOf η (levelP ξ w (I m s))) +
          a s * (p m * ∑ s', T m s s' * lowOf η (L m s')) := by ring
      _ = _ := by rw [hsum]
  have hswap : (∑' m, ∑ s', p m * T m s s' * lowOf η (L m s')) =
      ∑ s', ∑' m, p m * T m s s' * lowOf η (L m s') := by
    simpa using (Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun s' m => p m * T m s s' * lowOf η (L m s')) (fun s' _ => hprod s'))
  rw [lowOf_levelPCount hη hp (fun m => L m s) (hL s),
    lowOf_levelPCount hη hp (fun m => levelP ξ w (I m s)) (hI s)]
  calc
    (∑' m, p m * lowOf η (L m s)) = ∑' m,
        (κ * (1 - a s) * (p m * lowOf η (levelP ξ w (I m s))) +
          a s * ∑ s', p m * T m s s' * lowOf η (L m s')) := tsum_congr hrule
    _ = (∑' m, κ * (1 - a s) * (p m * lowOf η (levelP ξ w (I m s)))) +
        ∑' m, a s * ∑ s', p m * T m s s' * lowOf η (L m s') := hpresent.tsum_add hwait
    _ = κ * (1 - a s) * (∑' m, p m * lowOf η (levelP ξ w (I m s))) +
        a s * (∑' m, ∑ s', p m * T m s s' * lowOf η (L m s')) := by
      rw [(hI s).tsum_mul_left (κ * (1 - a s)), hwait0.tsum_mul_left (a s)]
    _ = κ * (1 - a s) * (∑' m, p m * lowOf η (levelP ξ w (I m s))) +
        a s * ∑ s', ∑' m, p m * T m s s' * lowOf η (L m s') := by rw [hswap]
    _ = _ := by
      rw [Finset.sum_congr rfl fun s' _ =>
        (seen_mul_lowOf_levelPCount hη hp (fun m k => (hT m s).1 k) s'
          (fun m => L m s') (hlike s') (hprod s')).symm]

end Uncertain.Countable

end SafeAgents
