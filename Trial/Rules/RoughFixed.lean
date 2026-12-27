import Trial.Rules.RoughSharp

/-!
# The same behaviour in two models that are close: a sharper bound for the long-term level

Two hierarchies are close to each other: chances and times of each move differ by at most `ε` bits,
and the power and the long-term level at their edges by at most `ε₀` bits. The robot behaves in the
same way in both. With `n` moves left the powers then differ by at most `ε₀ + n ε` bits
(`near_fixed` in `RoughRule.lean`). For the long-term level that file has the bound `(1 + 1/η) (ε₀ +
n ε)`. Here is a lower one:

* `near_lasting`: with `n ≥ 1` moves left the long-term levels differ by at most `ε₀ + max(n + 1/η,
  1 + n/η) ε` bits (`lasting`).

`RoughFixedGrows.lean` shows that this bound and the one for the power are the least ones.

## Why

The long-term count before a move is the mean of `2^(−ηP) stay(D) + e^(−ω_r D) V_L(s')`: the present
power `P` counts for the time `D` of the move, and the later count is discounted. A sum is off by no
larger factor than its terms. The first term is off by `η` times the error of the power, plus `ε`
for the time. The second term is off by the error of the later count, plus `ε` for chance and time.
Divided by `η`, the error of the long-term level is at most the larger one of two errors, the one of
the present power and the one of the level after the move, plus `ε/η`. For `η ≥ 1` the first one is
the larger one, for `η ≤ 1` the second one.
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained Finset

/-- **The bound for the error of the long-term level if the robot does the same in both hierarchies,
in bits**: `ε₀` at the edge, and `ε₀ + max(n + 1/η, 1 + n/η) ε` with `n ≥ 1` moves left.

* `m`: the numbers of the metric
* `ε`: how much chances and times of a move differ, in bits
* `ε₀`: how much the values at the edge differ, in bits

The result is a list with one number for each number `n` of moves left. -/
noncomputable def lasting (m : MetricPar) (ε ε₀ : ℝ) : ℕ → ℝ
  | 0 => ε₀
  | n + 1 => ε₀ + max ((n + 1 : ℕ) + 1 / m.η) (1 + (n + 1 : ℕ) / m.η) * ε

variable {m : MetricPar} {ε ε₀ : ℝ}

/-- The bound is large enough for the present power: `ε₀ + (n + 1) ε`, and `ε/η` for the time of the
move.

* `m`: the numbers of the metric (implicit)
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`: how much the values at the edge differ, in bits (implicit)
* `hη`: the exponent of the long-term level is positive
* `n`: the number of moves left after the move

The result is the inequality, multiplied by `η`. -/
theorem lasting_now (hη : 0 < m.η) (hε : 0 ≤ ε) (n : ℕ) :
    m.η * (ε₀ + (n + 1 : ℕ) * ε) + ε ≤ m.η * lasting m ε ε₀ (n + 1) := by
  have h1 := mul_le_mul_of_nonneg_right
    (le_max_left (((n + 1 : ℕ) : ℝ) + 1 / m.η) (1 + (n + 1 : ℕ) / m.η)) hε
  have h2 := mul_le_mul_of_nonneg_left h1 hη.le
  have h3 : m.η * ((((n + 1 : ℕ) : ℝ) + 1 / m.η) * ε) = m.η * ((n + 1 : ℕ) * ε) + ε := by
    field_simp
  rw [lasting, mul_add, mul_add]
  linarith

/-- The bound is large enough for the level after the move: each move adds at least `ε/η`.

* `m`: the numbers of the metric (implicit)
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`: how much the values at the edge differ, in bits (implicit)
* `hη`: the exponent of the long-term level is positive
* `n`: the number of moves left after the move

The result is the inequality, multiplied by `η`. -/
theorem lasting_later (hη : 0 < m.η) (hε : 0 ≤ ε) (n : ℕ) :
    m.η * lasting m ε ε₀ n + ε ≤ m.η * lasting m ε ε₀ (n + 1) := by
  have key : ∀ x y : ℝ, x + 1 / m.η ≤ y → m.η * (ε₀ + x * ε) + ε ≤ m.η * (ε₀ + y * ε) :=
    fun x y h => by
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hε) hη.le
      have h2 : m.η * ((x + 1 / m.η) * ε) = m.η * (x * ε) + ε := by field_simp
      rw [mul_add, mul_add]
      linarith
  cases n with
  | zero =>
    have h := key 0 (max ((0 + 1 : ℕ) + 1 / m.η) (1 + (0 + 1 : ℕ) / m.η))
      (le_trans (by simp) (le_max_left _ _))
    simpa [lasting] using h
  | succ n =>
    refine key _ _ ?_
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨t, ht⟩ : ∃ t, t = 1 / m.η := ⟨_, rfl⟩
    have e : ∀ x : ℝ, x / m.η = x * t := fun x => by rw [ht, mul_one_div]
    simp only [e, one_mul]
    push_cast
    rcases le_total (1 + ((n : ℝ) + 1) * t) (n + 1 + t) with h | h
    · rw [max_eq_left h]
      rcases le_total t 1 with h1 | h1
      · exact le_trans (by linarith) (le_max_left _ _)
      · exact le_trans (by nlinarith) (le_max_right _ _)
    · rw [max_eq_right h]
      exact le_trans (by linarith) (le_max_right _ _)

/-- The bound grows with the number of moves.

* `m`: the numbers of the metric (implicit)
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`: how much the values at the edge differ, in bits (implicit)
* `hη`: the exponent of the long-term level is positive

The result is `Monotone`. -/
theorem lasting_mono (hη : 0 < m.η) (hε : 0 ≤ ε) : Monotone (lasting m ε ε₀) :=
  monotone_nat_of_le_succ fun n =>
    le_of_mul_le_mul_left ((le_add_of_nonneg_right hε).trans (lasting_later hη hε n)) hη

variable {H A Ar ι : Type} {St : ι → Type} {N N' : OpenHier H A Ar ι St}

/-- The bound in terms of counts: the long-term counts differ by at most `η` times `lasting` bits.
The proof goes by induction over the rank of the situation.

* `H`, `A`, `Ar`, `ι`, `St`: the humans, their actions, the actions of the robot, the models, and
  the states of each model
* `[Fintype H]`, `[Nonempty H]`: there are finitely many humans and at least one
* `N`, `N'`, `h`: two hierarchies that are close to each other
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the powers at the edge differ, in bits; not negative
* `hL`: the long-term levels at the edge differ by at most `ε₀` bits, too
* `hN`, `hN'`: both hierarchies end, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hξ`, `hη`: the numbers `ξ` and `η` of the metric are positive
* `p`, `hp`: the behaviour of the robot, the same in both; it is a law on the actions
* `s`: the situation

The result is the statement about the counts. -/
theorem lasting_core [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (s : Sit ι St) :
    Upto (N.par.η * lasting N.par ε ε₀ (N.base.rank s)) (N.VL p s) (N'.VL p s) := by
  have hm := lasting_mono (m := N.par) (ε₀ := ε₀) hη hε
  have l1 : ∀ s, 0 < N.VL p s := fun s => OpenHier.VL_pos hN hS hp s
  have l1' : ∀ s, 0 < N'.VL p s := fun s => OpenHier.VL_pos hN' hS' (h.laws.2 hp) s
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      have hμ0 : N'.base.hand s ≠ none := fun e => by
        rw [(h.hand_none s).2 e] at hμ
        cases hμ
      obtain ⟨μ', hμ'⟩ := Option.ne_none_iff_exists'.1 hμ0
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
        ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_hand hN hS hμ)).symm⟩
      have hl : ∀ s' ∈ μ.support, N.base.rank s' < m + 1 := fun s' hs' =>
        hk ▸ hN.hand s μ hμ s' hs'
      rw [OpenHier.VL_hand hN p hμ, OpenHier.VL_hand hN' p hμ']
      have a1 : Upto (N.par.η * lasting N.par ε ε₀ m) (Meas.expect μ (N.VL p))
          (Meas.expect μ (N'.VL p)) :=
        expect_upto (hS.handed s μ hμ).1 fun s' hs' =>
          (ih _ (hl s' hs') s' rfl).mono (l1 _).le (l1' _).le
            (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 (hl s' hs'))) hη.le)
      have a2 := (h.hand_law s μ μ' hμ hμ').expect fun s => (l1' s).le
      refine (a1.trans a2).mono (expect_nonneg (hS.handed s μ hμ).1 fun s' _ => (l1 _).le)
        (expect_nonneg (hS'.handed s μ' hμ').1 fun s' _ => (l1' _).le) ?_
      have b1 : min N.par.ζ 1 * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right (min_le_right _ _) hε
      have b2 := lasting_later (m := N.par) (ε₀ := ε₀) hη hε m
      linarith
    | none =>
      have hμ' := (h.hand_none s).1 hμ
      cases he : N.base.atEdge s with
      | true =>
        rw [OpenHier.VL_edge p hμ he, OpenHier.VL_edge p hμ' ((h.atEdge s).trans he)]
        exact (hL s).mono (hS.edge_pos s).le (hS'.edge_pos s).le
          (mul_le_mul_of_nonneg_left (hm (Nat.zero_le k)) hη.le)
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have hM : N.Moves (ix :: up) := ⟨hμ, he⟩
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
            ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_moves hN hS hM)).symm⟩
          have hP := (near_fixed h hN hN' hS hS' hξ hη hε h0 hp (ix :: up)).2.1
          rw [hk] at hP
          refine (VL_step h hN hN' hS hS' hη hp hp hM (τ := 0) (x := 0)
            (d := ε₀ + (m + 1 : ℕ) * ε) (b := lasting N.par ε ε₀ m)
              (e := N.par.η * lasting N.par ε ε₀ (m + 1)) (by simp) (fun a ha => ?_) ?_
                (fun a ha x hx => ?_) ?_ ?_).symm
          · rw [Real.rpow_zero, one_mul]
            exact upto_self le_rfl ((hp _ hM).1 a)
          · rw [zero_add, abs_sub_comm]
            exact hP
          · have hl : N.base.rank ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.act ix.1 ix.2 up hμ ht a ha x hx
            exact (ih _ hl _ rfl).mono (l1 _).le (l1' _).le
              (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 hl)) hη.le)
          · rw [zero_add, mul_zero, add_zero]
            exact lasting_now hη hε m
          · rw [zero_add, add_zero]
            exact lasting_later hη hε m

/-- **If the robot does the same in both hierarchies, the long-term levels differ by at most `ε₀ +
max(n + 1/η, 1 + n/η) ε` bits** in a situation of rank `n ≥ 1`, that is, with at most `n` moves
left, and by at most `ε₀` bits at the edge.

* `H`, `A`, `Ar`, `ι`, `St`: the humans, their actions, the actions of the robot, the models, and
  the states of each model
* `[Fintype H]`, `[Nonempty H]`: there are finitely many humans and at least one
* `N`, `N'`, `h`: two hierarchies that are close to each other
* `ε`, `hε`: how much chances and times of a move differ, in bits; not negative
* `ε₀`, `h0`: how much the powers at the edge differ, in bits; not negative
* `hL`: the long-term levels at the edge differ by at most `ε₀` bits, too
* `hN`, `hN'`: both hierarchies end, and the robot always has an action
* `hS`, `hS'`: the numbers of both hierarchies make sense
* `hξ`, `hη`: the numbers `ξ` and `η` of the metric are positive
* `p`, `hp`: the behaviour of the robot, the same in both; it is a law on the actions
* `s`: the situation

The result is the inequality. -/
theorem near_lasting [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (s : Sit ι St) :
    |N.L p s - N'.L p s| ≤ lasting N.par ε ε₀ (N.base.rank s) := by
  rw [L_eq, L_eq, h.par]
  exact (levelL_upto hη (OpenHier.VL_pos hN hS hp s)
    (OpenHier.VL_pos hN' hS' (h.laws.2 hp) s)).2
      (lasting_core h hL hN hN' hS hS' hξ hη hε h0 hp s)

end Rough
end SafeAgents
