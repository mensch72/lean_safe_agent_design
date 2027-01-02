import Trial.Rules.HierTeamReal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# One person and a crowd

A sum of decreasing potentials can pay for one person's loss with small gains to enough other
people. This file proves the exact crowd threshold, its exponential form, and a sharp bound on the
loss. It then compares a sum account, separate per-person accounts, and both together, using the
existing `OpenHier.personLoss` and `Team.Affords.promise` accounts for the veto and fleet promise.
-/

namespace SafeAgents.CrowdOne

open Hierarchy Constrained Finset Filter
open SafeAgents
open scoped Topology

/-- The sum of `φ` over a finite profile; for decreasing `φ`, a smaller sum is better. -/
noncomputable def totalφ {H : Type} [Fintype H] (φ : ℝ → ℝ) (X : H → ℝ) : ℝ :=
  ∑ h, φ (X h)

/-- Everybody starts with power `P`. -/
def initialProfile {N : ℕ} (P : ℝ) : Fin N → ℝ := fun _ => P

/-- Person `i₀` gets `Q`, and everybody else gains `g` from the common power `P`. -/
def transferProfile {N : ℕ} (i₀ : Fin N) (P Q g : ℝ) : Fin N → ℝ :=
  fun i => if i = i₀ then Q else P + g

/-- The exponential badness `2 ^ (-ξ * P)` of power `P`. -/
noncomputable def expPotential (ξ P : ℝ) : ℝ := (2 : ℝ) ^ (-(ξ * P))

/-- The least real crowd size that can pay for one total loss under the potential `φ`. -/
noncomputable def crowdThreshold (φ : ℝ → ℝ) (P g : ℝ) : ℝ :=
  1 + (φ 0 - φ P) / (φ P - φ (P + g))

/-- The crowd threshold specialized to exponential badness. -/
noncomputable def expThreshold (ξ P g : ℝ) : ℝ :=
  1 + ((2 : ℝ) ^ (ξ * P) - 1) / (1 - (2 : ℝ) ^ (-(ξ * g)))

/-- The radicand `N - (N - 1) * 2 ^ (-ξ * g)` in the one-person loss bound. -/
noncomputable def lossRadicand (ξ : ℝ) (N : ℕ) (g : ℝ) : ℝ :=
  (N : ℝ) - ((N : ℝ) - 1) * expPotential ξ g

/-- The largest loss compatible with a non-rise of the exponential sum. -/
noncomputable def lossBound (ξ : ℝ) (N : ℕ) (g : ℝ) : ℝ :=
  (1 / ξ) * Real.logb 2 (lossRadicand ξ N g)

/-- A single sum account with allowance `A`. -/
def SumLimit {H : Type} [Fintype H] (φ : ℝ → ℝ) (A : ℝ) (X Y : H → ℝ) : Prop :=
  totalφ φ Y ≤ totalφ φ X + A

/-- A separate protected-value account with allowance `A h` for each person. -/
def EachLimit {H : Type} (A : H → ℝ) (X Y : H → ℝ) : Prop :=
  ∀ h, (1 - A h) * X h ≤ Y h

/-- The sum account and all per-person accounts imposed together. -/
def BothLimit {H : Type} [Fintype H] (φ : ℝ → ℝ) (A : ℝ) (B : H → ℝ)
    (X Y : H → ℝ) : Prop :=
  SumLimit φ A X Y ∧ EachLimit B X Y

/-- Nobody's protected value falls. -/
def NoWorse {H : Type} (X Y : H → ℝ) : Prop := ∀ h, X h ≤ Y h

/-! ### Finite profiles and exponential potentials -/

theorem total_initial {N : ℕ} (φ : ℝ → ℝ) (P : ℝ) :
    totalφ φ (initialProfile (N := N) P) = (N : ℝ) * φ P := by
  simp [totalφ, initialProfile, nsmul_eq_mul]

theorem total_transfer {N : ℕ} (φ : ℝ → ℝ) (i₀ : Fin N) (P Q g : ℝ) :
    totalφ φ (transferProfile i₀ P Q g) = φ Q + ((N : ℝ) - 1) * φ (P + g) := by
  classical
  have hN : 1 ≤ N := by
    have hi := i₀.isLt
    omega
  unfold totalφ transferProfile
  calc
    (∑ i, φ (if i = i₀ then Q else P + g)) =
        φ (if i₀ = i₀ then Q else P + g) +
          ∑ i ∈ Finset.univ.erase i₀, φ (if i = i₀ then Q else P + g) :=
      (Finset.add_sum_erase Finset.univ
        (fun i => φ (if i = i₀ then Q else P + g)) (Finset.mem_univ i₀)).symm
    _ = φ Q + ∑ _i ∈ Finset.univ.erase i₀, φ (P + g) := by
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro i hi
        rw [ite_eq_right (Finset.ne_of_mem_erase hi)]
    _ = φ Q + ((N : ℝ) - 1) * φ (P + g) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN]
      push_cast
      ring

theorem expPotential_pos (ξ P : ℝ) : 0 < expPotential ξ P := by
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem expPotential_zero (ξ : ℝ) : expPotential ξ 0 = 1 := by
  simp [expPotential]

theorem expPotential_antitone {ξ : ℝ} (hξ : 0 ≤ ξ) : Antitone (expPotential ξ) := by
  intro x y hxy
  unfold expPotential
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact neg_le_neg (mul_le_mul_of_nonneg_left hxy hξ)

theorem expPotential_strictAnti {ξ : ℝ} (hξ : 0 < ξ) : StrictAnti (expPotential ξ) := by
  intro x y hxy
  unfold expPotential
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  exact neg_lt_neg (mul_lt_mul_of_pos_left hxy hξ)

theorem expPotential_eq_mul_loss (ξ P Q : ℝ) :
    expPotential ξ Q = expPotential ξ P * (2 : ℝ) ^ (ξ * (P - Q)) := by
  unfold expPotential
  rw [show -(ξ * Q) = -(ξ * P) + ξ * (P - Q) by ring, Real.rpow_add (by norm_num)]

theorem expPotential_add (ξ P g : ℝ) :
    expPotential ξ (P + g) = expPotential ξ P * expPotential ξ g := by
  unfold expPotential
  rw [show -(ξ * (P + g)) = -(ξ * P) + -(ξ * g) by ring, Real.rpow_add (by norm_num)]

/-! ### The exact crowd threshold -/

/-- One person can lose all power while all others gain `g`, without raising the sum, exactly
when the crowd has at least `crowdThreshold φ P g` people. -/
theorem crowd_nonrise_iff {N : ℕ} (φ : ℝ → ℝ) (hφ : Antitone φ) (i₀ : Fin N)
    {P g : ℝ} (hP : 0 ≤ P) (hstrict : φ (P + g) < φ P) :
    totalφ φ (transferProfile i₀ P 0 g) ≤ totalφ φ (initialProfile (N := N) P) ↔
      crowdThreshold φ P g ≤ (N : ℝ) := by
  have hnum : 0 ≤ φ 0 - φ P := sub_nonneg.2 (hφ hP)
  have hden : 0 < φ P - φ (P + g) := sub_pos.2 hstrict
  have hN : 1 ≤ N := by
    have hi := i₀.isLt
    omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [total_transfer, total_initial]
  unfold crowdThreshold
  have hth : 1 + (φ 0 - φ P) / (φ P - φ (P + g)) ≤ (N : ℝ) ↔
      φ 0 - φ P ≤ ((N : ℝ) - 1) * (φ P - φ (P + g)) := by
    constructor
    · intro h
      have h' : (φ 0 - φ P) / (φ P - φ (P + g)) ≤ (N : ℝ) - 1 := by linarith
      exact (div_le_iff₀ hden).1 h'
    · intro h
      have h' : (φ 0 - φ P) / (φ P - φ (P + g)) ≤ (N : ℝ) - 1 :=
        (div_le_iff₀ hden).2 h
      linarith
  rw [hth]
  constructor <;> intro h <;> nlinarith

theorem expThreshold_eq_crowdThreshold {ξ P g : ℝ} (hξ : 0 < ξ) (hg : 0 < g) :
    expThreshold ξ P g = crowdThreshold (expPotential ξ) P g := by
  have ha : expPotential ξ P ≠ 0 := (expPotential_pos ξ P).ne'
  have haA : expPotential ξ P * (2 : ℝ) ^ (ξ * P) = 1 := by
    unfold expPotential
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hb_lt : (2 : ℝ) ^ (-(ξ * g)) < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ))
      (y := -(ξ * g)) (z := 0) (by norm_num) (by linarith [mul_pos hξ hg])
    simpa using h
  have hb : 1 - (2 : ℝ) ^ (-(ξ * g)) ≠ 0 :=
    sub_ne_zero.2 (ne_of_lt hb_lt).symm
  unfold expThreshold crowdThreshold
  rw [expPotential_add, expPotential_zero]
  change 1 + ((2 : ℝ) ^ (ξ * P) - 1) / (1 - (2 : ℝ) ^ (-(ξ * g))) =
    1 + (1 - expPotential ξ P) /
      (expPotential ξ P - expPotential ξ P * (2 : ℝ) ^ (-(ξ * g)))
  rw [show expPotential ξ P - expPotential ξ P * (2 : ℝ) ^ (-(ξ * g)) =
    expPotential ξ P * (1 - (2 : ℝ) ^ (-(ξ * g))) by ring]
  field_simp [ha, hb]
  linear_combination haA

/-- For `φ P = 2 ^ (-ξ * P)`, the exact threshold is
`1 + (2 ^ (ξ * P) - 1) / (1 - 2 ^ (-ξ * g))`. -/
theorem exp_crowd_nonrise_iff {N : ℕ} (ξ : ℝ) (hξ : 0 < ξ) (i₀ : Fin N)
    {P g : ℝ} (hP : 0 ≤ P) (hg : 0 < g) :
    totalφ (expPotential ξ) (transferProfile i₀ P 0 g) ≤
        totalφ (expPotential ξ) (initialProfile (N := N) P) ↔
      expThreshold ξ P g ≤ (N : ℝ) := by
  rw [expThreshold_eq_crowdThreshold hξ hg]
  exact crowd_nonrise_iff (expPotential ξ) (expPotential_antitone hξ.le) i₀ hP
    (expPotential_strictAnti hξ (show P < P + g by linarith))

/-! ### The sharp one-person loss bound -/

/-- The exact change in the exponential sum when one person goes from `P` to `Q`. -/
theorem exp_transfer_sub {N : ℕ} (ξ : ℝ) (i₀ : Fin N) (P Q g : ℝ) :
    totalφ (expPotential ξ) (transferProfile i₀ P Q g) -
        totalφ (expPotential ξ) (initialProfile (N := N) P) =
      expPotential ξ P * ((2 : ℝ) ^ (ξ * (P - Q)) - lossRadicand ξ N g) := by
  rw [total_transfer, total_initial, expPotential_eq_mul_loss ξ P Q, expPotential_add ξ P g]
  unfold lossRadicand
  ring

/-- A transfer does not raise the exponential sum exactly when its loss factor is small enough. -/
theorem exp_transfer_nonrise_iff {N : ℕ} (ξ : ℝ) (i₀ : Fin N) (P Q g : ℝ) :
    totalφ (expPotential ξ) (transferProfile i₀ P Q g) ≤
        totalφ (expPotential ξ) (initialProfile (N := N) P) ↔
      (2 : ℝ) ^ (ξ * (P - Q)) ≤ lossRadicand ξ N g := by
  rw [← sub_nonpos, exp_transfer_sub]
  have ha := expPotential_pos ξ P
  constructor
  · intro h
    have h' : expPotential ξ P * ((2 : ℝ) ^ (ξ * (P - Q)) - lossRadicand ξ N g) ≤
        expPotential ξ P * 0 := by simpa using h
    have h'' := (mul_le_mul_iff_right₀ ha).1 h'
    linarith
  · intro h
    apply mul_nonpos_of_nonneg_of_nonpos ha.le
    linarith

/-- Equality in the transfer comparison is exact, giving the attaining loss example. -/
theorem exp_transfer_eq_iff {N : ℕ} (ξ : ℝ) (i₀ : Fin N) (P Q g : ℝ) :
    totalφ (expPotential ξ) (transferProfile i₀ P Q g) =
        totalφ (expPotential ξ) (initialProfile (N := N) P) ↔
      (2 : ℝ) ^ (ξ * (P - Q)) = lossRadicand ξ N g := by
  rw [← sub_eq_zero, exp_transfer_sub]
  have ha := (expPotential_pos ξ P).ne'
  constructor
  · intro h
    have hz := (mul_eq_zero.1 h).resolve_left ha
    linarith
  · intro h
    rw [show (2 : ℝ) ^ (ξ * (P - Q)) - lossRadicand ξ N g = 0 by linarith, mul_zero]

theorem lossRadicand_one_le {N : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (i₀ : Fin N)
    {g : ℝ} (hg : 0 ≤ g) : 1 ≤ lossRadicand ξ N g := by
  have hN : 1 ≤ N := by
    have hi := i₀.isLt
    omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : expPotential ξ g ≤ 1 := by
    have h := expPotential_antitone (ξ := ξ) hξ.le hg
    rwa [expPotential_zero] at h
  have hN0 : 0 ≤ (N : ℝ) - 1 := by linarith
  have hp : 0 ≤ ((N : ℝ) - 1) * (1 - expPotential ξ g) :=
    mul_nonneg hN0 (sub_nonneg.2 hb)
  unfold lossRadicand
  nlinarith

theorem lossRadicand_pos {N : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (i₀ : Fin N)
    {g : ℝ} (hg : 0 ≤ g) : 0 < lossRadicand ξ N g :=
  zero_lt_one.trans_le (lossRadicand_one_le hξ i₀ hg)

/-- If the exponential sum does not rise, `P - Q` is at most
`(1 / ξ) * log₂ (N - (N - 1) * 2 ^ (-ξ * g))`. -/
theorem exp_loss_le {N : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (i₀ : Fin N)
    {P Q g : ℝ} (hg : 0 ≤ g)
    (h : totalφ (expPotential ξ) (transferProfile i₀ P Q g) ≤
      totalφ (expPotential ξ) (initialProfile (N := N) P)) :
    P - Q ≤ lossBound ξ N g := by
  have hp := (exp_transfer_nonrise_iff ξ i₀ P Q g).1 h
  have hR := lossRadicand_pos hξ i₀ hg
  have hlog := (Real.logb_le_logb (b := (2 : ℝ)) one_lt_two
    (Real.rpow_pos_of_pos two_pos _) hR).2 hp
  rw [Real.logb_rpow two_pos (by norm_num)] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (one_div_pos.2 hξ).le
  calc
    P - Q = (1 / ξ) * (ξ * (P - Q)) := by field_simp [hξ.ne']
    _ ≤ (1 / ξ) * Real.logb 2 (lossRadicand ξ N g) := hmul
    _ = lossBound ξ N g := rfl

/-- Taking `Q = P - lossBound ξ N g` attains the loss bound and leaves the sum unchanged. -/
theorem exp_loss_attained {N : ℕ} {ξ : ℝ} (hξ : 0 < ξ) (i₀ : Fin N)
    {P g : ℝ} (hg : 0 ≤ g) :
    totalφ (expPotential ξ) (transferProfile i₀ P (P - lossBound ξ N g) g) =
      totalφ (expPotential ξ) (initialProfile (N := N) P) := by
  apply (exp_transfer_eq_iff ξ i₀ P (P - lossBound ξ N g) g).2
  have hR := lossRadicand_pos hξ i₀ hg
  have he : ξ * (P - (P - lossBound ξ N g)) = Real.logb 2 (lossRadicand ξ N g) := by
    unfold lossBound
    field_simp [hξ.ne']
    ring
  rw [he, Real.rpow_logb two_pos (by norm_num) hR]

/-! ### Checked small cases -/

/-- At `ξ = P = g = 1`, the exact crowd threshold is three. -/
theorem expThreshold_small : expThreshold 1 1 1 = 3 := by
  norm_num [expThreshold, Real.rpow_neg_one, Real.rpow_one]

/-- Three people attain the threshold: one loses one bit and two gain one bit. -/
theorem three_person_transfer_eq :
    totalφ (expPotential 1) (transferProfile (0 : Fin 3) 1 0 1) =
      totalφ (expPotential 1) (initialProfile (N := 3) 1) := by
  apply (exp_transfer_eq_iff 1 (0 : Fin 3) 1 0 1).2
  norm_num [lossRadicand, expPotential, Real.rpow_neg_one, Real.rpow_one]

/-- Two people are below the same threshold, so this transfer is forbidden. -/
theorem two_person_transfer_not_nonrise :
    ¬ totalφ (expPotential 1) (transferProfile (0 : Fin 2) 1 0 1) ≤
      totalφ (expPotential 1) (initialProfile (N := 2) 1) := by
  rw [exp_crowd_nonrise_iff (N := 2) (P := 1) (g := 1) 1 (by norm_num) (0 : Fin 2)
    (by norm_num) (by norm_num), expThreshold_small]
  norm_num

/-! ### The allowance table -/

/-- With zero allowance, separate per-person limits say exactly that nobody gets worse. -/
theorem eachLimit_zero_iff {H : Type} (X Y : H → ℝ) :
    EachLimit (fun _ => 0) X Y ↔ NoWorse X Y := by
  simp [EachLimit, NoWorse]

/-- If nobody gets worse, the sum of a decreasing potential does not rise. -/
theorem sumLimit_zero_of_noWorse {H : Type} [Fintype H] {φ : ℝ → ℝ}
    (hφ : Antitone φ) {X Y : H → ℝ} (h : NoWorse X Y) : SumLimit φ 0 X Y := by
  have hs : totalφ φ Y ≤ totalφ φ X := by
    apply Finset.sum_le_sum
    intro i _
    exact hφ (h i)
  unfold SumLimit
  linarith

/-- At zero allowance, adding the sum limit to all per-person limits changes nothing. -/
theorem bothLimit_zero_iff {H : Type} [Fintype H] {φ : ℝ → ℝ}
    (hφ : Antitone φ) (X Y : H → ℝ) :
    BothLimit φ 0 (fun _ => 0) X Y ↔ NoWorse X Y := by
  constructor
  · intro h
    exact (eachLimit_zero_iff X Y).1 h.2
  · intro h
    exact ⟨sumLimit_zero_of_noWorse hφ h, (eachLimit_zero_iff X Y).2 h⟩

/-- Larger per-person allowances weaken the per-person restriction for nonnegative values. -/
theorem eachLimit_mono {H : Type} {A B : H → ℝ} (hAB : ∀ h, A h ≤ B h)
    {X Y : H → ℝ} (hX : ∀ h, 0 ≤ X h) (h : EachLimit A X Y) : EachLimit B X Y := by
  intro i
  have hi := h i
  have hcoef : 1 - B i ≤ 1 - A i := by linarith [hAB i]
  have hmul := mul_le_mul_of_nonneg_right hcoef (hX i)
  exact hmul.trans hi

/-- A per-person allowance permits total loss of a positive protected value exactly from `A = 1`. -/
theorem eachLimit_total_loss_iff {A X : ℝ} (hX : 0 < X) :
    (1 - A) * X ≤ 0 ↔ 1 ≤ A := by
  rw [show (0 : ℝ) = 0 * X by ring, mul_le_mul_iff_left₀ hX]
  constructor <;> intro h <;> linarith

/-- The sum account alone allows the three-person transfer, although one person loses everything. -/
theorem sumLimit_allows_crowd_transfer :
    SumLimit (expPotential 1) 0 (initialProfile (N := 3) 1)
        (transferProfile (0 : Fin 3) 1 0 1) ∧
      ¬ NoWorse (initialProfile (N := 3) 1) (transferProfile (0 : Fin 3) 1 0 1) := by
  constructor
  · unfold SumLimit
    rw [three_person_transfer_eq]
    norm_num
  · intro h
    have h0 := h 0
    norm_num [initialProfile, transferProfile] at h0

/-- The same transfer is blocked when every person has a zero account, with or without the sum. -/
theorem bothLimit_zero_blocks_crowd_transfer :
    ¬ BothLimit (expPotential 1) 0 (fun _ => 0) (initialProfile (N := 3) 1)
      (transferProfile (0 : Fin 3) 1 0 1) := by
  intro h
  have hn := (bothLimit_zero_iff (expPotential_antitone (by norm_num : (0 : ℝ) ≤ 1)) _ _).1 h
  exact sumLimit_allows_crowd_transfer.2 hn

/-! ### Per-person veto in the existing accounts -/

/-- A zero account for one person allows exactly the lotteries that do not lower that person's
one-step value below the plan. -/
theorem personLoss_not_positive_iff {H A Ar ι : Type} {St : ι → Type}
    (N : OpenHier H A Ar ι St) (d : Sit ι St → Ar) (h : H) (s : Sit ι St) (p : Ar → ℝ)
    (hV : 0 < N.V (OpenHier.keepTo d) h s) :
    N.personLoss d h s p ≤ 0 ↔
      N.V (OpenHier.keepTo d) h s ≤ N.personStep h p s (N.V (OpenHier.keepTo d) h) := by
  have hnonneg : 0 ≤ N.personLoss d h s p := by
    unfold OpenHier.personLoss
    exact le_max_left _ _
  have hzero : N.personLoss d h s p = 0 ↔
      N.V (OpenHier.keepTo d) h s ≤ N.personStep h p s (N.V (OpenHier.keepTo d) h) := by
    unfold OpenHier.personLoss
    have hmax : max 0 (1 - N.personStep h p s (N.V (OpenHier.keepTo d) h) /
        N.V (OpenHier.keepTo d) h s) = 0 ↔
        1 - N.personStep h p s (N.V (OpenHier.keepTo d) h) /
          N.V (OpenHier.keepTo d) h s ≤ 0 := by
      constructor
      · intro hm
        by_contra hn
        have hp : 0 < 1 - N.personStep h p s (N.V (OpenHier.keepTo d) h) /
            N.V (OpenHier.keepTo d) h s := lt_of_not_ge hn
        rw [max_eq_right hp.le] at hm
        linarith
      · intro hm
        exact max_eq_left hm
    rw [hmax, sub_nonpos, le_div_iff₀ hV, one_mul]
  constructor
  · intro h
    exact hzero.1 (le_antisymm h hnonneg)
  · intro h
    rw [hzero.2 h]

/-- With zero accounts for everybody, every person has a veto over a one-step lottery. -/
theorem all_personLoss_not_positive_iff {H A Ar ι : Type} {St : ι → Type}
    (N : OpenHier H A Ar ι St) (d : Sit ι St → Ar) (s : Sit ι St) (p : Ar → ℝ)
    (hV : ∀ h, 0 < N.V (OpenHier.keepTo d) h s) :
    (∀ h, N.personLoss d h s p ≤ 0) ↔
      ∀ h, N.V (OpenHier.keepTo d) h s ≤ N.personStep h p s (N.V (OpenHier.keepTo d) h) := by
  constructor
  · intro h i
    exact (personLoss_not_positive_iff N d i s p (hV i)).1 (h i)
  · intro h i
    exact (personLoss_not_positive_iff N d i s p (hV i)).2 (h i)

/-- An empty `OpenHier` person account protects the full planned value over the whole play. -/
theorem keepsLot_zero_person_ge {H A Ar ι M : Type} {St : ι → Type}
    (N : OpenHier H A Ar ι St) (hN : N.Ok) (hS : N.Sound)
    {d : Sit ι St → Ar} (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s)
    {up : M → Sit ι St → M} {q : M → Sit ι St → Ar → ℝ} {I : M → Prop} {h : H}
    (hk : N.KeepsLot up q I (N.personLoss d h) (fun _ => 0))
    (s : Sit ι St) {m : M} (hm : I m) :
    N.V (OpenHier.keepTo d) h s ≤ N.realV up q h s m := by
  have h' := hk.person_ge hN hS hd (fun _ _ => by norm_num) s m hm
  simpa using h'

/-- With every team account empty, `Team.Affords.promise` protects each person's full planned `V`. -/
theorem team_zero_allowance_person_ge {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
    [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype H] [Nonempty H]
    (T : Team H A Rb Act B Γ Θ ι St) (o : Rb) (d : Sit ι St → Rb → Act)
    (u : Rb → J → ℝ) (y : J → Sit ι St → Rb → (Act → ℝ) → ℝ)
    (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ))
    (acc : H ⊕ Limit → J) (ha : T.Affords u y f) (hT : T.Ok) (hS : T.hier.Sound)
    (hO : (T.robot o).OrdersOk) (hξ : 0 < T.hier.par.ξ) (hη : 0 < T.hier.par.η)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hu : ∀ i j, 0 ≤ u i j)
    (hy : ∀ j s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) ((T.robot o).lotCost d j s) (d s) i r ≤ y (acc j) s i r)
    (s : Sit ι St) (h : H) :
    T.hier.V (OpenHier.keepTo d) h s ≤
      T.hier.realV (Team.spent f) (Team.lots f) h s (fun _ _ => 0) := by
  have hp := Team.Affords.promise ha hT hS hO hξ hη hd hu (acc := acc) hy
    (m₀ := fun _ _ => 0) (δ := 0) (by norm_num) (fun _ => by simp) s
    (m := fun _ _ => 0) (fun _ _ => by simp)
  simpa using hp.1 h

/-- For a fixed nonempty crowd and positive gain, the one-person loss bound tends to zero as
`ξ` tends to infinity. -/
theorem tendsto_lossBound_atTop {N : ℕ} (i₀ : Fin N) {g : ℝ} (hg : 0 < g) :
    Tendsto (fun ξ => lossBound ξ N g) atTop (𝓝 0) := by
  have hb : Tendsto (fun ξ : ℝ => expPotential ξ g) atTop (𝓝 0) := by
    have hpos : 0 < (2 : ℝ) ^ (-g) := Real.rpow_pos_of_pos two_pos _
    have hlt : (2 : ℝ) ^ (-g) < 1 := by
      have h := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ))
        (y := -g) (z := 0) one_lt_two (by linarith)
      simpa using h
    have h := tendsto_rpow_atTop_of_base_lt_one ((2 : ℝ) ^ (-g)) (by linarith) hlt
    apply h.congr'
    filter_upwards with ξ
    unfold expPotential
    rw [show -(ξ * g) = (-g) * ξ by ring, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hconstN : Tendsto (fun _ : ℝ => (N : ℝ)) atTop (𝓝 (N : ℝ)) := tendsto_const_nhds
  have hconstNm : Tendsto (fun _ : ℝ => (N : ℝ) - 1) atTop (𝓝 ((N : ℝ) - 1)) :=
    tendsto_const_nhds
  have hR : Tendsto (fun ξ => lossRadicand ξ N g) atTop (𝓝 (N : ℝ)) := by
    simpa [lossRadicand] using hconstN.sub (hconstNm.mul hb)
  have hN : (N : ℝ) ≠ 0 := by
    have hi := i₀.isLt
    have hNpos : 0 < N := by omega
    exact_mod_cast (Nat.ne_of_gt hNpos)
  have hlog := hR.logb (b := (2 : ℝ)) hN
  have hinv : Tendsto (fun ξ : ℝ => 1 / ξ) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  simpa [lossBound] using hinv.mul hlog

/-- Every fixed positive loss bound is eventually below any prescribed positive number. -/
theorem eventually_lossBound_lt {N : ℕ} (i₀ : Fin N) {g ℓ : ℝ} (hg : 0 < g) (hℓ : 0 < ℓ) :
    ∀ᶠ ξ in atTop, lossBound ξ N g < ℓ := by
  filter_upwards [(tendsto_lossBound_atTop i₀ hg).eventually (Iio_mem_nhds hℓ)] with ξ hξ
  exact hξ

/-- For any fixed positive loss and gain, every sufficiently large `ξ` makes the transfer raise
the exponential sum. -/
theorem eventually_not_nonrise_of_loss_pos {N : ℕ} (i₀ : Fin N) {P Q g : ℝ}
    (hg : 0 < g) (hPQ : 0 < P - Q) :
    ∀ᶠ ξ in atTop, ¬ totalφ (expPotential ξ) (transferProfile i₀ P Q g) ≤
      totalφ (expPotential ξ) (initialProfile (N := N) P) := by
  filter_upwards [eventually_lossBound_lt i₀ hg hPQ, eventually_gt_atTop (0 : ℝ)] with ξ hξ hξpos
  intro h
  have hle := exp_loss_le hξpos i₀ hg.le h
  linarith

end SafeAgents.CrowdOne
