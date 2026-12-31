import Trial.Rules.LedgerLimits
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

namespace SafeAgents.Ledger

open Finset

/-- The fair lot on the two actions/persons. -/
noncomputable def fairLot : Bool → ℝ := fun _ => 1 / 2

/-- An offer in which each action helps exactly one of two persons, with a fair lot. -/
noncomputable def fairOwn (g : Bool → ℝ) : Offer Bool Bool := own fairLot g

/-- The shortfall update after action `a` in a fair one-person-help offer. -/
noncomputable def fairMove (D : ℝ × ℝ) (g : Bool → ℝ) (a : Bool) : ℝ × ℝ :=
  (D.1 + shift fairLot g a false, D.2 + shift fairLot g a true)

/-- The pair of shortfalls in a play, in the order `false`, `true`. -/
noncomputable def shortfall (w : List (Offer Bool Bool) → Bool) (l : List (Offer Bool Bool)) :
    ℝ × ℝ :=
  (due l false - got w l false, due l true - got w l true)

/-- The list-play shortfall evolves by exactly `fairMove`. -/
theorem shortfall_fairOwn_cons (w : List (Offer Bool Bool) → Bool) (g : Bool → ℝ)
    (l : List (Offer Bool Bool)) :
    shortfall w (fairOwn g :: l) = fairMove (shortfall w l) g (w (fairOwn g :: l)) := by
  apply Prod.ext <;>
    simp [shortfall, fairMove, fairOwn, got_own, due_own, shift] <;> ring_nf <;> rfl

/-- The finite-horizon bound certified by the fair-offer exponential potential. -/
noncomputable def fairBound (G lam : ℝ) (n : ℕ) : ℝ :=
  (Real.log 2 + (n : ℝ) * Real.log (Real.cosh (lam * G / 2))) / lam

/-- The strength optimizing the generic Hoeffding bound at horizon `n`. -/
noncomputable def genericLam (G : ℝ) (n : ℕ) : ℝ :=
  4 * Real.sqrt ((n : ℝ) * Real.log 2 / 2) / ((n : ℝ) * G)

/-- The finite-horizon minimax value for fair one-person-help offers with gains in `[0,1]`.
The adversary chooses the gains, then the robot chooses an action after seeing them. -/
noncomputable def fairValue : ℕ → (ℝ × ℝ) → ℝ
  | 0, D => max D.1 D.2
  | n + 1, D => sSup {x | ∃ g : Bool → ℝ, (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧
      x = min (fairValue n (fairMove D g false)) (fairValue n (fairMove D g true))}

theorem fairLot_isLaw : SafeAgents.IsLaw fairLot := by
  constructor
  · intro a
    norm_num [fairLot]
  · rw [Fintype.sum_bool]
    norm_num [fairLot]

/-- A fair one-person-help offer satisfies the same bounded-gain predicate as the repository. -/
theorem fairOwn_within {G : ℝ} {g : Bool → ℝ} (hg : ∀ j, 0 ≤ g j ∧ g j ≤ G) :
    (fairOwn g).Within G := own_within fairLot_isLaw hg

theorem fairOwn_mean (g : Bool → ℝ) (j : Bool) : (fairOwn g).mean j = g j / 2 := by
  rw [fairOwn, own_mean]
  simp only [fairLot]
  ring

theorem shift_fairLot (g : Bool → ℝ) (a j : Bool) :
    shift fairLot g a j = if a = j then -(g j / 2) else g j / 2 := by
  simp only [shift, fairLot]
  split_ifs <;> ring

theorem fairOwn_mgf (g : Bool → ℝ) (lam : ℝ) (j : Bool) :
    ∑ a, (fairOwn g).lot a * Real.exp (lam * ((fairOwn g).mean j - (fairOwn g).gain a j)) =
      Real.cosh (lam * g j / 2) := by
  rw [Fintype.sum_bool, fairOwn_mean]
  cases j <;> simp [fairOwn, own, fairLot, Real.cosh_eq] <;> ring_nf

/-- The exponential series majorises the hyperbolic-cosine series strictly from its third term. -/
theorem cosh_lt_exp_half_sq {x : ℝ} (hx : x ≠ 0) :
    Real.cosh x < Real.exp (x ^ 2 / 2) := by
  rw [Real.cosh_eq_tsum, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine Summable.tsum_lt_tsum_of_nonneg (i := 2) (fun b => ?_) (fun b => ?_) ?_ ?_
  · exact div_nonneg ((even_two_mul b).pow_nonneg x) (Nat.cast_nonneg _)
  · simp only [div_pow, pow_mul, smul_eq_mul, inv_mul_eq_div, div_div]
    gcongr
    norm_cast
    exact Nat.two_pow_mul_factorial_le_factorial_two_mul _
  · simp only [div_pow, pow_mul, smul_eq_mul, inv_mul_eq_div, div_div]
    norm_num
    have h : 0 < (x ^ 2) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 2 hx)
    exact div_lt_div_of_pos_left h (by norm_num) (by norm_num)
  · exact NormedSpace.expSeries_summable' _

theorem fairOwn_mgf_le {g : Bool → ℝ} {G lam : ℝ} (hG : 0 ≤ G) (hlam : 0 ≤ lam)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ G) (j : Bool) :
    ∑ a, (fairOwn g).lot a * Real.exp (lam * ((fairOwn g).mean j - (fairOwn g).gain a j)) ≤
      Real.cosh (lam * G / 2) := by
  rw [fairOwn_mgf]
  apply Real.cosh_le_cosh.2
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hlam (hg j).1) (by norm_num)),
    abs_of_nonneg (div_nonneg (mul_nonneg hlam hG) (by norm_num))]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hg j).2 hlam) (by norm_num)

theorem fair_ledger_lack {G lam : ℝ} (hG : 0 < G) (hlam : 0 < lam)
    {l : List (Offer Bool Bool)} (hl : OwnPlay fairLot G l) (j : Bool) :
    due l j - (Real.log 2 + (l.length : ℝ) * Real.log (Real.cosh (lam * G / 2))) / lam ≤
      got (ledger lam 1) l j := by
  have h := ledger_lack (A := Bool) (P := Bool) (lam := lam) (θ := 1)
    (c := Real.cosh (lam * G / 2)) hlam (Real.cosh_pos _) (l := l) (by
      intro o ho
      rcases hl o ho with ⟨g, hg, rfl⟩
      refine ⟨fairLot_isLaw, fun j => ?_⟩
      simpa only [one_mul, fairOwn] using fairOwn_mgf_le hG.le hlam.le hg j) j
  simpa using h

/-- For fair one-person-help offers, the record rule has the explicit `cosh` bound. -/
theorem fair_ledger_loss_cosh {G lam : ℝ} (hG : 0 < G) (hlam : 0 < lam) (n : ℕ) :
    ∃ w : List (Offer Bool Bool) → Bool, ∀ l, OwnPlay fairLot G l → l.length ≤ n → ∀ j,
      due l j - fairBound G lam n ≤ got w l j := by
  refine ⟨ledger lam 1, fun l hl hln j => ?_⟩
  have h := fair_ledger_lack hG hlam hl j
  have hlog : 0 ≤ Real.log (Real.cosh (lam * G / 2)) :=
    Real.log_nonneg (Real.one_le_cosh _)
  have hlen : (l.length : ℝ) ≤ (n : ℝ) := by exact_mod_cast hln
  have hnum : Real.log 2 + (l.length : ℝ) * Real.log (Real.cosh (lam * G / 2)) ≤
      Real.log 2 + (n : ℝ) * Real.log (Real.cosh (lam * G / 2)) := by
    have hmul := mul_le_mul_of_nonneg_right hlen hlog
    linarith
  have hdiv := div_le_div_of_nonneg_right hnum hlam.le
  rw [fairBound]
  linarith

/-- At the strength used by `ledger_loss`, the fair-offer `cosh` bound is strictly smaller
than the generic two-person bound `G * √(n * log 2 / 2)`. -/
theorem fairBound_genericLam_lt {G : ℝ} (hG : 0 < G) {n : ℕ} (hn : 0 < n) :
    fairBound G (genericLam G n) n < G * Real.sqrt ((n : ℝ) * Real.log 2 / 2) := by
  set L := Real.log 2 with hL
  have L0 : 0 < L := by rw [hL]; exact Real.log_pos (by norm_num)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  set r := Real.sqrt ((n : ℝ) * L / 2) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : r * r = (n : ℝ) * L / 2 := Real.mul_self_sqrt (by positivity)
  set lam := 4 * r / ((n : ℝ) * G) with hlam
  have lam0 : 0 < lam := by rw [hlam]; positivity
  change (L + (n : ℝ) * Real.log (Real.cosh (lam * G / 2))) / lam < G * r
  rw [div_lt_iff₀ lam0]
  have hx : lam * G / 2 ≠ 0 := ne_of_gt (by positivity)
  have hcosh := cosh_lt_exp_half_sq hx
  have hlog : Real.log (Real.cosh (lam * G / 2)) < lam ^ 2 * G ^ 2 / 8 := by
    have h := Real.log_lt_log (Real.cosh_pos _) hcosh
    rw [Real.log_exp] at h
    convert h using 1
    ring
  calc
    L + (n : ℝ) * Real.log (Real.cosh (lam * G / 2)) <
        L + (n : ℝ) * (lam ^ 2 * G ^ 2 / 8) :=
      by
        have hmul := mul_lt_mul_of_pos_left hlog n0
        linarith
    _ = G * r * lam := by
      have e : L = 2 * (r * r) / (n : ℝ) := by rw [r2]; field_simp
      rw [e, hlam]
      field_simp
      ring

theorem genericLam_pos {G : ℝ} (hG : 0 < G) {n : ℕ} (hn : 0 < n) :
    0 < genericLam G n := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [genericLam]
  positivity

/-- The explicit strategy and improved bound at `genericLam G n`. -/
theorem fair_ledger_loss_genericLam {G : ℝ} (hG : 0 < G) {n : ℕ} (hn : 0 < n) :
    ∃ w : List (Offer Bool Bool) → Bool, ∀ l, OwnPlay fairLot G l → l.length ≤ n → ∀ j,
      due l j - fairBound G (genericLam G n) n ≤ got w l j :=
  fair_ledger_loss_cosh hG (genericLam_pos hG hn) n

/-- Packaged form of the strict improvement over the generic two-person bound. -/
theorem fair_ledger_loss_lt_generic {G : ℝ} (hG : 0 < G) {n : ℕ} (hn : 0 < n) :
    ∃ B : ℝ, B < G * Real.sqrt ((n : ℝ) * Real.log 2 / 2) ∧
      ∃ w : List (Offer Bool Bool) → Bool, ∀ l, OwnPlay fairLot G l → l.length ≤ n → ∀ j,
        due l j - B ≤ got w l j :=
  ⟨fairBound G (genericLam G n) n, fairBound_genericLam_lt hG hn,
    fair_ledger_loss_genericLam hG hn⟩

theorem fairValue_zero_move_false (g : Bool → ℝ) (hg : ∀ j, 0 ≤ g j) :
    fairValue 0 (fairMove (0, 0) g false) = g true / 2 := by
  simp [fairValue, fairMove, shift_fairLot]
  have h0 := hg false
  have h1 := hg true
  linarith

theorem fairValue_zero_move_true (g : Bool → ℝ) (hg : ∀ j, 0 ≤ g j) :
    fairValue 0 (fairMove (0, 0) g true) = g false / 2 := by
  simp [fairValue, fairMove, shift_fairLot]
  have h0 := hg false
  have h1 := hg true
  linarith

/-- After one choice, the exact fair-offer value at the origin is `1/2` when `G = 1`. -/
theorem fairValue_one : fairValue 1 (0, 0) = 1 / 2 := by
  let S : Set ℝ := {x | ∃ g : Bool → ℝ, (∀ j, 0 ≤ g j ∧ g j ≤ 1) ∧
    x = min (fairValue 0 (fairMove (0, 0) g false)) (fairValue 0 (fairMove (0, 0) g true))}
  have hS : fairValue 1 (0, 0) = sSup S := rfl
  have hbound : ∀ x ∈ S, x ≤ 1 / 2 := by
    rintro x ⟨g, hg, rfl⟩
    calc
      min (fairValue 0 (fairMove (0, 0) g false)) (fairValue 0 (fairMove (0, 0) g true)) ≤
          fairValue 0 (fairMove (0, 0) g false) := min_le_left _ _
      _ = g true / 2 := fairValue_zero_move_false g (fun j => (hg j).1)
      _ ≤ 1 / 2 := by have h := (hg true).2; linarith
  have hmem : (1 / 2 : ℝ) ∈ S := by
    refine ⟨fun _ => 1, ?_, ?_⟩
    · intro j
      norm_num
    · have hg : ∀ j, 0 ≤ (fun _ : Bool => (1 : ℝ)) j := by intro j; norm_num
      rw [fairValue_zero_move_false _ hg, fairValue_zero_move_true _ hg]
      norm_num
  have hne : S.Nonempty := ⟨1 / 2, hmem⟩
  rw [hS]
  exact le_antisymm (csSup_le hne hbound) (le_csSup ⟨1 / 2, hbound⟩ hmem)

end SafeAgents.Ledger
