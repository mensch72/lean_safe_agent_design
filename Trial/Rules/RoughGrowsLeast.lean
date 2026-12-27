import Trial.Rules.RoughGrowsLevel

/-!
# The least bounds for the errors of power and long-term level

Two hierarchies of models have the same chances and times, and the values at their edges differ by
at most `ε₀` bits. In both the robot follows the soft rule. How much can power and long-term level
differ in a situation with `n` moves left? Let `g = 1 + 2β max(1, 1/η)` (`pace`).

* `bounds_iff`: **the least bounds that depend only on the numbers of the metric, on `ε₀` and on `n`
  are `g^n ε₀` for the long-term level and `(1 + min(1, η) (g^n − 1)) ε₀` for the power**, for all
  positive numbers of the metric. A pair of lists of numbers bounds the two errors if and only if it
  is nowhere below these numbers.
* `near_power`: the bound for the power from above, also if chances and times differ (by at most `ε`
  bits). It improves on `near_rule_sharp` for `η < 1`.
* `pace_grows`: the same from below, by `error_grows` for `η ≥ 1` and by `errors_grow` for `η ≤ 1`.

The bound for the power (`powerSharp`) adds up what a move can add: `ε` for the way to the waypoint,
and `2β` times the error of the robot's ratings, since the soft rule turns an error of `b` bits in
the ratings into an error of at most `2βb` bits in a chance.

If all moves of a situation take equally long, the least bounds for `η < 1` are smaller:
`RoughEven.lean` and `RoughEvenGrows.lean`.
-/

namespace SafeAgents
namespace Rough

open Hierarchy Constrained Finset

variable {H A Ar ι : Type} {St : ι → Type} {N N' : OpenHier H A Ar ι St} {ε ε₀ : ℝ}

/-- **The bound for the error of the power, in bits.** At the edge it is `ε₀`. Each move adds `ε`
and twice `β` times the error of the robot's ratings, which is at most the bound `sharp` for the
long-term level after the move plus `ε/η`.

* `m`: the numbers of the metric
* `ε`: how much chances and times differ, in bits
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left

The result is a number. -/
noncomputable def powerSharp (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) : ℝ :=
  ε₀ + ∑ k ∈ range n, (ε + 2 * (m.β * (sharp m ε ε₀ k + ε / m.η)))

/-- At the edge the bound is `ε₀`.

* `m`: the numbers of the metric
* `ε`, `ε₀`: the differences in chances and times and at the edge

The result is the equation. -/
theorem powerSharp_zero (m : MetricPar) (ε ε₀ : ℝ) : powerSharp m ε ε₀ 0 = ε₀ := by
  simp [powerSharp]

/-- What one more move adds to the bound.

* `m`: the numbers of the metric
* `ε`, `ε₀`: the differences in chances and times and at the edge
* `n`: the number of moves left after the move

The result is the equation. -/
theorem powerSharp_succ (m : MetricPar) (ε ε₀ : ℝ) (n : ℕ) : powerSharp m ε ε₀ (n + 1) =
    powerSharp m ε ε₀ n + (ε + 2 * (m.β * (sharp m ε ε₀ n + ε / m.η))) := by
  rw [powerSharp, powerSharp, sum_range_succ, add_assoc]

/-- One more move adds at least `ε`.

* `m`: the numbers of the metric (implicit)
* `ε`, `hε`: how much chances and times differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `hβ`, `hη`: the softness is not negative, and the exponent of the long-term level is positive
* `n`: the number of moves left after the move

The result is the inequality. -/
theorem powerSharp_step {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) (n : ℕ) : powerSharp m ε ε₀ n + ε ≤ powerSharp m ε ε₀ (n + 1) := by
  rw [powerSharp_succ]
  have h1 := mul_nonneg hβ (add_nonneg (sharp_nonneg hβ hη hε h0 n) (div_nonneg hε hη.le))
  linarith

/-- The bound grows with the number of moves.

* `m`: the numbers of the metric (implicit)
* `ε`, `hε`: how much chances and times differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `hβ`, `hη`: the softness is not negative, and the exponent of the long-term level is positive

The result is `Monotone`. -/
theorem powerSharp_mono {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) : Monotone (powerSharp m ε ε₀) :=
  monotone_nat_of_le_succ fun n =>
    (le_add_of_nonneg_right hε).trans (powerSharp_step hβ hη hε h0 n)

/-- The bound is not negative.

* `m`: the numbers of the metric (implicit)
* `ε`, `hε`: how much chances and times differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `hβ`, `hη`: the softness is not negative, and the exponent of the long-term level is positive
* `n`: the number of moves left

The result is the inequality. -/
theorem powerSharp_nonneg {m : MetricPar} (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hε : 0 ≤ ε)
    (h0 : 0 ≤ ε₀) (n : ℕ) : 0 ≤ powerSharp m ε ε₀ n :=
  h0.trans ((powerSharp_zero m ε ε₀).ge.trans (powerSharp_mono hβ hη hε h0 (Nat.zero_le n)))

/-- The counts of what a person can reach differ by at most `ζ` times this bound, in bits. The proof
goes by induction over the rank: `V_step` for a move and `soft_shift` for the robot's chances, with
`sharp_core` for its ratings.

* `H`, `A`, `Ar`, `ι`, `St`: the humans, their actions, the actions of the robot, the models, and
  the states of each model
* `[Fintype H]`, `[Nonempty H]`: there are finitely many humans and at least one
* `N`, `N'`, `h`: two hierarchies that are close to each other
* `ε`, `hε`: how much chances and times differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `hL`: the long-term levels at the edge differ by at most `ε₀` bits
* `hN`, `hN'`, `hS`, `hS'`: both hierarchies end, and their numbers make sense
* `hξ`, `hη`, `hβ`: the exponents are positive, and the softness of the rule is not negative
* `p`, `p'`, `hc`, `hc'`: the behaviours of the robot in the two hierarchies; they are consistent
* `j`: a person
* `s`: a situation

The result is `Upto`. -/
theorem powerSharp_core [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (j : H) (s : Sit ι St) :
    Upto (N.par.ζ * powerSharp N.par ε ε₀ (N.base.rank s)) (N.V p j s) (N'.V p' j s) := by
  have hp := consistent_laws hN hc
  have hp' := h.laws.1 (consistent_laws hN' hc')
  have hζ := hS.zeta
  have hm := powerSharp_mono (m := N.par) hβ hη hε h0
  have hm' := sharp_mono (m := N.par) hβ hη hε h0
  have v1 : ∀ s, 0 < N.V p j s := fun s => zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s)
  have v1' : ∀ s, 0 < N'.V p' j s := fun s =>
    zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' (h.laws.2 hp') j s)
  have l1 : ∀ s, 0 < N.VL p s := fun s => OpenHier.VL_pos hN hS hp s
  have l1' : ∀ s, 0 < N'.VL p' s := fun s => OpenHier.VL_pos hN' hS' (h.laws.2 hp') s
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
      rw [OpenHier.V_hand hN p j hμ, OpenHier.V_hand hN' p' j hμ']
      have a1 : Upto (N.par.ζ * powerSharp N.par ε ε₀ m) (Meas.expect μ (N.V p j))
          (Meas.expect μ (N'.V p' j)) :=
        expect_upto (hS.handed s μ hμ).1 fun s' hs' =>
          (ih _ (hl s' hs') s' rfl).mono (v1 _).le (v1' _).le
            (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 (hl s' hs'))) hζ.le)
      have a2 := (h.hand_law s μ μ' hμ hμ').expect fun s => (v1' s).le
      refine (a1.trans a2).mono (expect_nonneg (hS.handed s μ hμ).1 fun s' _ => (v1 _).le)
        (expect_nonneg (hS'.handed s μ' hμ').1 fun s' _ => (v1' _).le) ?_
      have b1 : min N.par.ζ 1 * ε ≤ N.par.ζ * ε := mul_le_mul_of_nonneg_right (min_le_left _ _) hε
      have b2 := mul_le_mul_of_nonneg_left (powerSharp_step (m := N.par) hβ hη hε h0 m) hζ.le
      linarith
    | none =>
      have hμ' := (h.hand_none s).1 hμ
      cases he : N.base.atEdge s with
      | true =>
        have hb : ε₀ ≤ powerSharp N.par ε ε₀ k :=
          (powerSharp_zero N.par ε ε₀).ge.trans (hm (Nat.zero_le k))
        rw [OpenHier.V_edge p j hμ he, OpenHier.V_edge p' j hμ' ((h.atEdge s).trans he)]
        exact (h.edgeV j s).mono (zero_le_one.trans (hS.one_le_edge j s))
          (zero_le_one.trans (hS'.one_le_edge j s)) (mul_le_mul_of_nonneg_left hb hζ.le)
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have ht' : (N'.base.model ix.1).terminal ix.2 = false := (h.terminal _ _).trans ht
          have hM : N.Moves (ix :: up) := ⟨hμ, he⟩
          have hM' := (h.moves _).2 hM
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 :=
            ⟨k - 1, (Nat.succ_pred_eq_of_pos (hk ▸ rank_moves hN hS hM)).symm⟩
          have way : ∀ y ∈ (N.base.model ix.1).ways j ix.2,
              Upto (N.par.ζ * powerSharp N.par ε ε₀ m) (N.V p j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up))
                (N'.V p' j ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) := fun y hy => by
            have hl : N.base.rank ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.way ix.1 ix.2 up hμ ht j y hy
            exact (ih _ hl _ rfl).mono (v1 _).le (v1' _).le
              (mul_le_mul_of_nonneg_left (hm (Nat.lt_succ_iff.1 hl)) hζ.le)
          have hQ : ∀ a ∈ N.base.menuAt (ix :: up), |N.Q p (ix :: up) a - N'.Q p' (ix :: up) a| ≤
              sharp N.par ε ε₀ m + ε / N.par.η := fun a ha => by
            have ha' : a ∈ (N'.base.model ix.1).robotMenu ix.2 := (h.menu _ _).symm ▸ ha
            rw [OpenHier.Q_eq hN, OpenHier.Q_eq hN', h.par, levelL_upto hη
              (expect_pos (hS.move _ _ ht a ha) fun _ => l1 _)
              (expect_pos (hS'.move _ _ ht' a ha') fun _ => l1' _), mul_add,
              mul_div_cancel₀ _ hη.ne']
            refine Upto.trans (expect_upto (hS.move _ _ ht a ha).1 fun x hx => ?_)
              (h.land ix.1 ix.2 ht a ha (fun x' => N'.VL p' ((⟨ix.1, x'⟩ : Σ i, St i) :: up))
                fun x' => (l1' _).le)
            have hl : N.base.rank ((⟨ix.1, x.2⟩ : Σ i, St i) :: up) < m + 1 :=
              hk ▸ hN.act ix.1 ix.2 up hμ ht a ha x hx
            exact ((sharp_core h hL hN hN' hS hS' hξ hη hβ hε h0 hc hc' _).2.1).mono (l1 _).le
              (l1' _).le (mul_le_mul_of_nonneg_left (hm' (Nat.lt_succ_iff.1 hl)) hη.le)
          obtain ⟨τ, hτ, hr⟩ := soft_shift (hN.menu _ hμ he) hβ hQ
          set x := N.par.β * (sharp N.par ε ε₀ m + ε / N.par.η) with ex
          have x0 : 0 ≤ x := (abs_nonneg _).trans hτ
          have hr' : ∀ a ∈ N.base.menuAt (ix :: up),
              Upto x (p' (ix :: up) a) ((2 : ℝ) ^ τ * p (ix :: up) a) := fun a ha => by
            rw [consistent_soft hc hM, consistent_soft hc' hM', h.menuAt, h.par]
            exact hr a ha
          have hV := V_step h hN hN' hS hS' hp hp' hM hτ
            (powerSharp_nonneg (m := N.par) hβ hη hε h0 m) hε hr' j way
          have one : Upto (N.par.ζ * x) ((2 : ℝ) ^ (N.par.ζ * τ) * N.V p j (ix :: up))
              (N.V p j (ix :: up)) := by
            have q := (upto_two_rpow (a := N.par.ζ * τ) (b := 0) (e := N.par.ζ * x) (by
              rw [sub_zero, abs_mul, abs_of_nonneg hζ.le]
              exact mul_le_mul_of_nonneg_left hτ hζ.le)).mul (upto_self le_rfl (v1 (ix :: up)).le)
                (Real.rpow_pos_of_pos two_pos _).le (Real.rpow_pos_of_pos two_pos _).le
                  (v1 _).le (v1 _).le
            rwa [Real.rpow_zero, one_mul, add_zero] at q
          refine (hV.trans one).symm.mono (v1 _).le (v1' _).le (le_of_eq ?_)
          rw [powerSharp_succ, ← ex]
          ring

/-- **The powers of the persons and of everybody differ by at most `powerSharp` bits.** For `η < 1`
this is less than the bound of `near_rule_sharp`.

* `H`, `A`, `Ar`, `ι`, `St`: the humans, their actions, the actions of the robot, the models, and
  the states of each model
* `[Fintype H]`, `[Nonempty H]`: there are finitely many humans and at least one
* `N`, `N'`, `h`: two hierarchies that are close to each other
* `ε`, `hε`: how much chances and times differ, in bits; not negative
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `hL`: the long-term levels at the edge differ by at most `ε₀` bits
* `hN`, `hN'`, `hS`, `hS'`: both hierarchies end, and their numbers make sense
* `hξ`, `hη`, `hβ`: the exponents are positive, and the softness of the rule is not negative
* `p`, `p'`, `hc`, `hc'`: the behaviours of the robot in the two hierarchies; they are consistent
* `s`: a situation

The result has the inequality for each person and the one for everybody. -/
theorem near_power [Fintype H] [Nonempty H] (h : Near N N' ε ε₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) (hN : N.Ok) (hN' : N'.Ok)
    (hS : N.Sound) (hS' : N'.Sound) (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc' : N'.Consistent p') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
        powerSharp N.par ε ε₀ (N.base.rank s)) ∧
      |N.P p s - N'.P p' s| ≤ powerSharp N.par ε ε₀ (N.base.rank s) := by
  have hp := consistent_laws hN hc
  have hp' := consistent_laws hN' hc'
  have hI : ∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N'.V p' j s)| ≤
      powerSharp N.par ε ε₀ (N.base.rank s) := fun j =>
    (levelI_upto hS.zeta (zero_lt_one.trans_le (OpenHier.one_le_V hN hS hp j s))
      (zero_lt_one.trans_le (OpenHier.one_le_V hN' hS' hp' j s))).2
        (powerSharp_core h hL hN hN' hS hS' hξ hη hβ hε h0 hc hc' j s)
  refine ⟨hI, ?_⟩
  rw [OpenHier.P_eq, OpenHier.P_eq, h.par, h.humans]
  exact (levelP_upto hξ hS.humans hS.humans (d := 0) hI fun j =>
    upto_self (mul_zero _).ge (hS.humans j).le).trans_eq (zero_add _)

/-- If all chances and times are the same, the bound for the long-term level is a power of `pace`
times `ε₀`.

* `m`: the numbers of the metric
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left

The result is the equation. -/
theorem sharp_exact (m : MetricPar) (ε₀ : ℝ) (n : ℕ) : sharp m 0 ε₀ n = pace m ^ n * ε₀ := by
  rw [sharp, mul_zero, mul_zero, add_zero]

/-- The smaller one of 1 and `η`, times the larger one of 1 and `1/η`, is 1.

* `η`, `hη`: a positive number

The result is the equation. -/
theorem min_mul_max {η : ℝ} (hη : 0 < η) : min 1 η * max 1 (1 / η) = 1 := by
  rcases le_total η 1 with h | h
  · rw [min_eq_right h, max_eq_right ((one_le_div hη).2 h), mul_one_div_cancel hη.ne']
  · rw [min_eq_left h, max_eq_left ((div_le_one hη).2 h), one_mul]

/-- If all chances and times are the same, the bound for the power is `(1 + min(1, η) (g^n − 1)) ε₀`
with `g = pace m`.

* `m`: the numbers of the metric (implicit)
* `hη`: the exponent of the long-term level is positive
* `ε₀`: how much the values at the edge differ, in bits
* `n`: the number of moves left

The result is the equation. -/
theorem powerSharp_exact {m : MetricPar} (hη : 0 < m.η) (ε₀ : ℝ) :
    ∀ n, powerSharp m 0 ε₀ n = (1 + min 1 m.η * (pace m ^ n - 1)) * ε₀
  | 0 => by rw [powerSharp_zero, pow_zero, sub_self, mul_zero, add_zero, one_mul]
  | n + 1 => by
    have h1 : min 1 m.η * (pace m - 1) = 2 * m.β := by
      rw [pace, add_sub_cancel_left, mul_left_comm, min_mul_max hη, mul_one]
    rw [powerSharp_succ, powerSharp_exact hη ε₀ n, sharp_exact, zero_div, add_zero, zero_add,
      pow_succ]
    linear_combination -(pace m ^ n * ε₀) * h1

/-- **Both bounds can be approached at once**, for all positive numbers of the metric.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hβ`, `hp₀`, `hω`: these numbers of the metric are positive
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `n`: the number of moves left
* `B`, `hB`: a number below the bound for the long-term level
* `B'`, `hB'`: a number below the bound for the power

The result: two hierarchies with the same chances and times, consistent behaviours in them, and a
situation with `n` moves left in which the errors are above `B` and `B'`. -/
theorem pace_grows {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) (n : ℕ) {B B' : ℝ}
    (hB : B < pace m ^ n * ε₀) (hB' : B' < (1 + min 1 m.η * (pace m ^ n - 1)) * ε₀) :
    ∃ N N' : OpenHier Unit Unit Bool Unit PlaceSt, N.par = m ∧ Near N N' 0 ε₀ ∧ N.Ok ∧ N'.Ok ∧
      N.Sound ∧ N'.Sound ∧ (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) ∧
        ∃ p p', N.Consistent p ∧ N'.Consistent p' ∧ ∃ s, N.base.rank s = n ∧
          B < |N.L p s - N'.L p' s| ∧ B' < |N.P p s - N'.P p' s| := by
  rcases le_total m.η 1 with h | h
  · have h1 : pace m = 1 + 2 * (m.β / m.η) := by
      rw [pace, max_eq_right ((one_le_div hη).2 h)]
      ring
    rw [h1] at hB hB'
    rw [min_eq_right h] at hB'
    obtain ⟨N, N', k1, k2, k3, k4, k5, k6, k7, p, p', k8, k9, s, k10, k11, k12⟩ :=
      errors_grow hζ hξ hη hβ hp₀ hω h0 n hB hB'
    have q1 : B < |N.L p s - N'.L p' s| := by
      rw [abs_sub_comm]
      exact k11.trans_le (le_abs_self _)
    exact ⟨N, N', k1, k2, k3, k4, k5, k6, k7, p, p', k8, k9, s, k10, q1,
      k12.trans_le (le_abs_self _)⟩
  · have h1 : pace m = 1 + 2 * m.β := by
      rw [pace, max_eq_left ((div_le_one hη).2 h), mul_one]
    rw [min_eq_left h, one_mul, add_sub_cancel] at hB'
    rw [h1] at hB hB'
    obtain ⟨N, N', k1, k2, k3, k4, k5, k6, k7, -, p, p', k8, k9, s, k10, k11, k12⟩ :=
      error_grows hζ hξ hη hβ hp₀ hω h0 n (max_lt hB hB')
    have q1 : B < |N.L p s - N'.L p' s| := by
      rw [abs_sub_comm]
      exact ((le_max_left _ _).trans_lt k12).trans_le (le_abs_self _)
    have q2 : B' < |N.P p s - N'.P p' s| := by
      rw [abs_sub_comm]
      exact ((le_max_right _ _).trans_lt k11).trans_le (le_abs_self _)
    exact ⟨N, N', k1, k2, k3, k4, k5, k6, k7, p, p', k8, k9, s, k10, q1, q2⟩

/-- Two lists of numbers bound the errors of the long-term level and of the power for each pair of
hierarchies that have the same chances and times and whose values at the edge differ by at most `ε₀`
bits. The hierarchies are those with one person, one model, two actions and the places of
`RoughGrowsWorld.lean`. So it is asked only for a small class of them.

* `m`: the numbers of the metric
* `ε₀`: how much the values at the edge differ, in bits
* `E`: the bound for the long-term level, for each number of moves left
* `F`: the bound for the power, for each number of moves left

The result is that proposition. -/
def Bounds (m : MetricPar) (ε₀ : ℝ) (E F : ℕ → ℝ) : Prop :=
  ∀ N N' : OpenHier Unit Unit Bool Unit PlaceSt, N.par = m → Near N N' 0 ε₀ → N.Ok →
    N'.Ok → N.Sound → N'.Sound → (∀ s, Upto (m.η * ε₀) (N.edgeVL s) (N'.edgeVL s)) →
      ∀ p p', N.Consistent p → N'.Consistent p' → ∀ s,
        |N.L p s - N'.L p' s| ≤ E (N.base.rank s) ∧ |N.P p s - N'.P p' s| ≤ F (N.base.rank s)

/-- **The least bounds.** Two lists of numbers bound the errors if and only if they are nowhere
below `g^n ε₀` for the long-term level and `(1 + min(1, η) (g^n − 1)) ε₀` for the power, with `g = 1
+ 2β max(1, 1/η)`. By `near_rule_sharp` and `near_power` these numbers are bounds for all
hierarchies, not only for the class in `Bounds`.

* `m`: the numbers of the metric (implicit)
* `hζ`, `hξ`, `hη`, `hβ`, `hp₀`, `hω`: these numbers of the metric are positive
* `ε₀`, `h0`: how much the values at the edge differ, in bits; not negative
* `E`, `F`: the two lists of numbers

The result is the equivalence. -/
theorem bounds_iff {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {ε₀ : ℝ} (h0 : 0 ≤ ε₀) {E F : ℕ → ℝ} :
    Bounds m ε₀ E F ↔
      ∀ n, pace m ^ n * ε₀ ≤ E n ∧ (1 + min 1 m.η * (pace m ^ n - 1)) * ε₀ ≤ F n := by
  refine ⟨fun hE n => ?_, fun hE N N' h1 h2 h3 h4 h5 h6 h7 p p' h8 h9 s => ?_⟩
  · have key : ∀ B B', B < pace m ^ n * ε₀ → B' < (1 + min 1 m.η * (pace m ^ n - 1)) * ε₀ →
        B < E n ∧ B' < F n := fun B B' hB hB' => by
      obtain ⟨N, N', k1, k2, k3, k4, k5, k6, k7, p, p', k8, k9, s, k10, k11, k12⟩ :=
        pace_grows hζ hξ hη hβ hp₀ hω h0 n hB hB'
      have h1 := hE N N' k1 k2 k3 k4 k5 k6 k7 p p' k8 k9 s
      rw [k10] at h1
      exact ⟨k11.trans_le h1.1, k12.trans_le h1.2⟩
    exact ⟨le_of_forall_lt fun B hB => (key B _ hB (sub_one_lt _)).1,
      le_of_forall_lt fun B hB => (key _ B (sub_one_lt _) hB).2⟩
  · subst h1
    have h10 := (near_rule_sharp h2 h7 h3 h4 h5 h6 hξ hη hβ.le le_rfl h0 h8 h9 s).2.2.1
    have h11 := (near_power h2 h7 h3 h4 h5 h6 hξ hη hβ.le le_rfl h0 h8 h9 s).2
    rw [sharp_exact] at h10
    rw [powerSharp_exact hη] at h11
    exact ⟨h10.trans (hE _).1, h11.trans (hE _).2⟩

end Rough
end SafeAgents
