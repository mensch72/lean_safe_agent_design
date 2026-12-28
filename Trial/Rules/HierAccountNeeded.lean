import Trial.Rules.HierAccount
import Trial.Rules.RoughTables

/-!
# The vase: why a robot has to keep an account

A robot has `n` errands. At each one there is a long way, and a short way that passes a vase and
breaks it with the chance `ρ i`. The long way is always free, so the vase need not break at all.
What speaks for the short way is the same number `u` at each errand.

* **`breaks_eq`**: if the robot takes the short way at the errand `i` with the chance `q i`, then
  the vase breaks with the chance `1 − ∏ (1 − ρ i · q i)`.
* **`price`**: if this is at most `h` then the risks that the robot takes, `∑ ρ i · q i`, are at
  most `−ln (1 − h)`, whatever the number of errands. So a robot with a promise for any number of
  errands has to become more careful than any constant strength makes it.
* **`no_promise`**: let the strength of the limit at the errand `i` be `b i ≥ 1`, whatever happened
  before. If the sum of `1/b i` is infinite, for example for a constant strength, then for every
  `h < 1` there are errands after which the vase is broken with a chance above `h`. If the sum is
  finite there is a promise (`OpenHier.counted_promise` in `Trial/Rules/HierAccount.lean`).
* **`kept`**: a robot that keeps an account breaks the vase with a chance of at most its allowance,
  whatever the number of errands and their risks.

A limit that looks at the present situation only cannot do this. As long as the vase is whole
nothing recalls the risks that the robot has already taken.
-/

namespace SafeAgents.Vase

open Hierarchy Constrained Finset

open OpenHier (ended_iff)

open HierProposal (meanAct)

open Pile (One plain sit after_sit sit_ended sit_hand sit_moves plain_ok plain_sound onlyHarm
  onlyHarm_ok plain_moves)

/-! ### The model -/

/-- How many errands are still to be done. In the state `some j` the vase is whole and `j` errands
are done; in the state `none` it is broken, and the play has ended.

* `n`: the number of errands

The result is a number of errands, none if the vase is broken. -/
def left (n : ℕ) : Option ℕ → ℕ
  | none => 0
  | some j => n - j

/-- One errand: the short way (`true`) breaks the vase with the chance `ρ j`, the long way never.

* `ρ`: the chance with which the short way breaks the vase, for each errand

The result is the law of the next state. -/
noncomputable def law (ρ : ℕ → ℝ) : Option ℕ → Bool → Meas ℝ (Option ℕ)
  | none, _ => Meas.pure none
  | some j, false => Meas.pure (some (j + 1))
  | some j, true => ρ j • Meas.pure none + (1 - ρ j) • Meas.pure (some (j + 1))

/-- The errands as a hierarchy with one model.

* `n`: the number of errands
* `ρ`: the chance with which the short way breaks the vase, for each errand

The result is a hierarchy with one model and one player, who does nothing. -/
noncomputable def errands (n : ℕ) (ρ : ℕ → ℝ) : OpenHier Unit Unit Bool Unit (One (Option ℕ)) :=
  plain none (left n) (fun _ => univ) (law ρ)

/-- The data of the rule for the errands: the harm is that the vase is broken at the end.

* `n`: the number of errands
* `ρ`: the chance with which the short way breaks the vase, for each errand

The result is the data of a rule whose only concern is this harm. -/
noncomputable def house (n : ℕ) (ρ : ℕ → ℝ) :
    HierProposal Unit Unit Bool Unit Unit Unit Unit (One (Option ℕ)) :=
  onlyHarm (errands n ρ) none Option.isNone

variable {n : ℕ} {ρ b : ℕ → ℝ} {u : ℝ}

/-- The mean of a number after the short way.

* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `j`: the errand
* `f`: the number whose mean is taken

The result is an equation. -/
theorem expect_short (j : ℕ) (f : Option ℕ → ℝ) :
    Meas.expect (law ρ (some j) true) f = ρ j * f none + (1 - ρ j) * f (some (j + 1)) := by
  show Meas.expect (ρ j • Meas.pure none + (1 - ρ j) • Meas.pure (some (j + 1))) f = _
  rw [Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, Meas.expect_pure,
    smul_eq_mul, smul_eq_mul]

/-- The mean of a number after the long way.

* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `j`: the errand
* `f`: the number whose mean is taken

The result is an equation. -/
theorem expect_long (j : ℕ) (f : Option ℕ → ℝ) :
    Meas.expect (law ρ (some j) false) f = f (some (j + 1)) := Meas.expect_pure _ _

/-- The hierarchy of the errands obeys the laws: every errand leads to a later state.

* `n`: the number of errands
* `ρ`: the chance with which the short way breaks the vase, for each errand

The result is that the hierarchy is well formed. -/
theorem errands_ok (n : ℕ) (ρ : ℕ → ℝ) : (errands n ρ).Ok := by
  refine plain_ok rfl (fun _ _ => univ_nonempty) fun x hx a _ y hy => ?_
  match x, a with
  | none, _ => exact absurd rfl hx
  | some j, false =>
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
    have h1 : n - j ≠ 0 := hx
    show n - (j + 1) < n - j
    omega
  | some j, true =>
    have h1 : n - j ≠ 0 := hx
    have h2 : y = none ∨ y = some (j + 1) := by
      by_contra h
      push Not at h
      refine Finsupp.mem_support_iff.1 hy ?_
      show (ρ j • Meas.pure none + (1 - ρ j) • Meas.pure (some (j + 1)) : Meas ℝ (Option ℕ)) y = 0
      rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Meas.pure, Meas.pure,
        Finsupp.single_apply, Finsupp.single_apply, ite_eq_right (Ne.symm h.1),
        ite_eq_right (Ne.symm h.2), smul_zero, smul_zero, add_zero]
    obtain rfl | rfl := h2
    · exact Nat.pos_of_ne_zero hx
    · show n - (j + 1) < n - j
      omega

/-- The chances of the errands are probabilities.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `hρ`: these chances lie between 0 and 1

The result is that the chances are probabilities, and the signs of the metric. -/
theorem errands_sound (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) : (errands n ρ).Sound := by
  refine plain_sound fun x hx a _ => ?_
  match x, a with
  | none, _ => exact absurd rfl hx
  | some j, false => exact Meas.isProb_pure _
  | some j, true =>
    refine ⟨fun y => ?_, ?_⟩
    · show 0 ≤ (ρ j • Meas.pure none + (1 - ρ j) • Meas.pure (some (j + 1)) : Meas ℝ (Option ℕ)) y
      rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply]
      exact add_nonneg (mul_nonneg (hρ j).1 ((Meas.isProb_pure (K := ℝ) _).1 y))
        (mul_nonneg (sub_nonneg.2 (hρ j).2) ((Meas.isProb_pure (K := ℝ) _).1 y))
    · rw [Meas.mass_eq_expect, expect_short]
      ring

/-- The data of the rule for the errands obey the laws.

* `n`: the number of errands
* `ρ`: the chance with which the short way breaks the vase, for each errand

The result is that the hierarchy is well formed. -/
theorem house_ok (n : ℕ) (ρ : ℕ → ℝ) : (house n ρ).Ok := onlyHarm_ok (errands_ok n ρ) _

/-- At the end with a broken vase the harm has happened.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)

The result is an equation. -/
theorem harmEnd_none : (house n ρ).harmEnd (sit none) = 1 := rfl

/-- At an end with a whole vase the harm has not happened.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `j`: the errand

The result is an equation. -/
theorem harmEnd_some (j : ℕ) : (house n ρ).harmEnd (sit (some j)) = 0 := rfl

/-- The robot chooses as long as there is an errand to do.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `j`: the errand (implicit)
* `hj`: it is one of the errands

The result is that the robot chooses there. -/
theorem moves_some {j : ℕ} (hj : j < n) : (errands n ρ).Moves (sit (some j)) :=
  sit_moves (show n - j ≠ 0 by omega)

/-- Where the robot chooses, the vase is whole.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `s`: the situation (implicit)
* `hs`: the robot chooses there

The result is the errand, and the chain of the models above. -/
theorem whole_of_moves {s : Sit Unit (One (Option ℕ))} (hs : (errands n ρ).Moves s) :
    ∃ (j : ℕ) (up : Sit Unit (One (Option ℕ))),
      s = (⟨(), some j⟩ : Σ i, One (Option ℕ) i) :: up := by
  obtain ⟨x, up, hx, rfl⟩ := plain_moves hs
  match x with
  | none => exact absurd rfl hx
  | some j => exact ⟨j, up, rfl⟩

/-- The mean of a number after the long way, in any situation.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `f`: the number whose mean is taken
* `j`: the errand
* `up`: the chain of the models above; it is empty in this example

The result is an equation. -/
theorem after_long (f : Sit Unit (One (Option ℕ)) → ℝ) (j : ℕ) (up : Sit Unit (One (Option ℕ))) :
    (errands n ρ).after f ((⟨(), some j⟩ : Σ i, One (Option ℕ) i) :: up) false =
      f ((⟨(), some (j + 1)⟩ : Σ i, One (Option ℕ) i) :: up) :=
  (Meas.expect_map (fun y => ((1 : ℝ), y)) (law ρ (some j) false) fun m : ℝ × Option ℕ =>
    f ((⟨(), m.2⟩ : Σ i, One (Option ℕ) i) :: up)).trans (expect_long j _)

/-- **The least chance that the vase breaks** is 0 as long as it is whole.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `hρ`: these chances lie between 0 and 1
* `s`: the situation
* `j`: the errand; the situation has a whole vase there
* `up`: the chain of the models above; it is empty in this example

The result is an equation. -/
theorem least_whole (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (s : Sit Unit (One (Option ℕ))) :
    ∀ j up, s = (⟨(), some j⟩ : Σ i, One (Option ℕ) i) :: up → (house n ρ).leastHarm s = 0 := by
  have hD := house_ok n ρ
  refine OpenHier.hier_induction hD.hier (T := fun s => ∀ j up,
    s = (⟨(), some j⟩ : Σ i, One (Option ℕ) i) :: up → (house n ρ).leastHarm s = 0)
    (fun s μ hμ ih j up e => ?_) (fun s hs he j up e => ?_) (fun s hs ih j up e => ?_) s
  · obtain ⟨x, j', up', -, e', rfl⟩ := Pile.plain_hand hμ
    have h1 := e'.symm.trans e
    rw [HierProposal.leastHarm_hand hD hμ, Meas.expect_pure]
    refine ih _ (Finsupp.mem_support_iff.2 (by
      rw [Meas.pure, Finsupp.single_eq_same]
      exact one_ne_zero)) j up' ?_
    rw [(List.cons.inj h1).1]
  · rw [HierProposal.leastHarm_ended (ended_iff.2 ⟨hs, he⟩), e]
    rfl
  · subst e
    have hr : (house n ρ).hier.base.rank ((⟨(), some (j + 1)⟩ : Σ i, One (Option ℕ) i) :: up) <
        (house n ρ).hier.base.rank ((⟨(), some j⟩ : Σ i, One (Option ℕ) i) :: up) := by
      obtain ⟨x, up', hx, e⟩ := plain_moves hs
      have h3 : n - j ≠ 0 := by
        rw [← eq_of_heq (Sigma.mk.inj (List.cons.inj e).1).2] at hx
        exact hx
      show (errands n ρ).base.rank _ < (errands n ρ).base.rank _
      simp only [errands, plain, left]
      omega
    have h1 : 0 ≤ (house n ρ).hier.after (house n ρ).leastHarm
        ((⟨(), some j⟩ : Σ i, One (Option ℕ) i) :: up) false - (house n ρ).leastHarm
          ((⟨(), some j⟩ : Σ i, One (Option ℕ) i) :: up) :=
      HierProposal.harmLeast_nonneg hD (fun _ _ => 0) hs (Finset.mem_univ false)
    have h2 : (house n ρ).hier.after (house n ρ).leastHarm
        ((⟨(), some j⟩ : Σ i, One (Option ℕ) i) :: up) false = 0 :=
      (after_long _ j up).trans (ih _ hr (j + 1) up rfl)
    rw [h2] at h1
    exact le_antisymm (by linarith) (HierProposal.leastHarm_range hD (errands_sound hρ) _).1

/-- The least chance that the vase breaks is 0 at the errand `j`.

* `n`, `ρ`, `hρ`, `j`: as in `least_whole`

The result is an equation. -/
theorem least_some (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (j : ℕ) :
    (house n ρ).leastHarm (sit (some j)) = 0 := least_whole hρ _ j [] rfl

/-- The least chance is 1 once the vase is broken.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)

The result is an equation. -/
theorem least_none : (house n ρ).leastHarm (sit none) = 1 :=
  HierProposal.leastHarm_ended (D := house n ρ) (sit_ended rfl)

/-- **What the two ways add to the chance of harm.**

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `hρ`: these chances lie between 0 and 1
* `p`: a behaviour of the robot; the contributions do not depend on it
* `j`: the errand

The result has two parts, one for each way. -/
theorem tolls (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (p : Sit Unit (One (Option ℕ)) → Bool → ℝ)
    (j : ℕ) : (house n ρ).harmLeast p (sit (some j)) true = ρ j ∧
      (house n ρ).harmLeast p (sit (some j)) false = 0 := by
  have h0 := least_some (n := n) hρ j
  have h1 := least_some (n := n) hρ (j + 1)
  have h2 : (house n ρ).hier.after (house n ρ).leastHarm (sit (some j)) true = ρ j :=
    (after_sit _ _ _).trans ((expect_short j _).trans (by rw [h1, least_none]; ring))
  have h3 : (house n ρ).hier.after (house n ρ).leastHarm (sit (some j)) false = 0 :=
    (after_sit _ _ _).trans ((expect_long j _).trans h1)
  constructor
  · show (house n ρ).hier.after (house n ρ).leastHarm (sit (some j)) true -
      (house n ρ).leastHarm (sit (some j)) = _
    rw [h2, h0, sub_zero]
  · show (house n ρ).hier.after (house n ρ).leastHarm (sit (some j)) false -
      (house n ρ).leastHarm (sit (some j)) = _
    rw [h3, h0, sub_zero]

/-! ### The chance that the vase breaks -/

variable {q : ℕ → Sit Unit (One (Option ℕ)) → Bool → ℝ}

/-- The chance that the vase breaks, for a robot that counts its errands.

* `n`: the number of errands
* `ρ`: the chance with which the short way breaks the vase, for each errand
* `q`: the behaviour: for the number of choices made so far, and the situation, the chance of each
  way

The result is a probability. -/
noncomputable def breaks (n : ℕ) (ρ : ℕ → ℝ) (q : ℕ → Sit Unit (One (Option ℕ)) → Bool → ℝ) : ℝ :=
  (errands n ρ).endMem (fun i _ _ => i + 1) q (house n ρ).harmEnd (sit (some 0)) 0

/-- The chance that the vase stays whole from the errand `j` on is a product over the errands.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `q`: the behaviour: for the number of choices made so far, and the situation, the chance of each
  way (implicit)
* `hq`: it gives probabilities where the robot chooses
* `k`: the number of errands from the errand `j` on
* `j`: the errand from which on the vase is to stay whole

The result is an equation. -/
theorem whole_from
    (hq : ∀ i s, (errands n ρ).Moves s → q i s ∈ lawsOn (univ : Finset Bool).toList) :
    ∀ k j, j + k = n → 1 - (errands n ρ).endMem (fun i _ _ => i + 1) q (house n ρ).harmEnd
      (sit (some j)) j = ∏ i ∈ range k, (1 - ρ (j + i) * q (j + i) (sit (some (j + i))) true)
  | 0, j, hj => by
    have h1 := ended_iff.1 (sit_ended (dead := (none : Option ℕ)) (left := left n)
      (menu := fun _ => (univ : Finset Bool)) (law := law ρ) (x := some j)
        (show n - j = 0 by omega))
    have h2 := OpenHier.endMem_edge (N := errands n ρ) (up := fun i _ _ => i + 1) (q := q)
      (house n ρ).harmEnd h1.1 h1.2 j
    rw [h2, harmEnd_some, Finset.prod_range_zero, sub_zero]
  | k + 1, j, hj => by
    have hs := moves_some (ρ := ρ) (show j < n by omega)
    have h1 := ended_iff.1 (sit_ended (dead := (none : Option ℕ)) (left := left n)
      (menu := fun _ => (univ : Finset Bool)) (law := law ρ) (x := none) rfl)
    have h2 := OpenHier.endMem_edge (N := errands n ρ) (up := fun i _ _ => i + 1) (q := q)
      (house n ρ).harmEnd h1.1 h1.2 (j + 1)
    have h3 := OpenHier.endMem_move (up := fun i _ _ => i + 1) (q := q) (errands_ok n ρ)
      (house n ρ).harmEnd hs j
    have h4 : q j (sit (some j)) true + q j (sit (some j)) false = 1 := by
      have h5 := (hq j _ hs).2.2
      rwa [Finset.sum_map_toList, Fintype.sum_bool] at h5
    have h5 := whole_from hq k (j + 1) (by omega)
    have h6 : meanAct ((errands n ρ).base.menuAt (sit (some j))) (q j (sit (some j))) (fun a =>
        (errands n ρ).after (fun s' => (errands n ρ).endMem (fun i _ _ => i + 1) q
          (house n ρ).harmEnd s' (j + 1)) (sit (some j)) a) =
        q j (sit (some j)) true * (ρ j * 1 + (1 - ρ j) * (errands n ρ).endMem (fun i _ _ => i + 1)
          q (house n ρ).harmEnd (sit (some (j + 1))) (j + 1)) + q j (sit (some j)) false *
            (errands n ρ).endMem (fun i _ _ => i + 1) q (house n ρ).harmEnd
              (sit (some (j + 1))) (j + 1) := by
      refine (Fintype.sum_bool _).trans (congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ ?_))
      · refine (after_sit _ _ _).trans ((expect_short j _).trans ?_)
        rw [h2, harmEnd_none]
      · exact (after_sit _ _ _).trans (expect_long j _)
    rw [h3, h6, Finset.prod_range_succ', add_zero]
    have h7 : ∏ i ∈ range k, (1 - ρ (j + (i + 1)) * q (j + (i + 1)) (sit (some (j + (i + 1)))) true)
        = ∏ i ∈ range k, (1 - ρ (j + 1 + i) * q (j + 1 + i) (sit (some (j + 1 + i))) true) :=
      Finset.prod_congr rfl fun i _ => by rw [show j + (i + 1) = j + 1 + i by ring]
    rw [h7, ← h5]
    linear_combination (-(errands n ρ).endMem (fun i _ _ => i + 1) q (house n ρ).harmEnd
      (sit (some (j + 1))) (j + 1)) * h4

/-- **The chance that the vase breaks**, if the robot takes the short way at the errand `i` with the
chance `q i`.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `q`: the behaviour: for the number of choices made so far, and the situation, the chance of each
  way (implicit)
* `hq`: it gives probabilities where the robot chooses

The result is an equation. -/
theorem breaks_eq (hq : ∀ i s, (errands n ρ).Moves s → q i s ∈ lawsOn (univ : Finset Bool).toList) :
    breaks n ρ q = 1 - ∏ i ∈ range n, (1 - ρ i * q i (sit (some i)) true) := by
  have h1 := whole_from hq n 0 (zero_add n)
  simp only [zero_add] at h1
  rw [← h1, breaks]
  ring

/-- **The price of a promise**: if the vase breaks with a chance of at most `h`, whatever the number
of errands, then the risks that the robot takes add up on average to at most `−ln (1 − h)`.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `q`: the behaviour: for the number of choices made so far, and the situation, the chance of each
  way (implicit)
* `hρ`: these chances lie between 0 and 1
* `hq`: it gives probabilities where the robot chooses
* `h`, `hh`: the chance that is allowed, less than 1
* `hb`: the vase breaks with a chance of at most `h`

The result is a bound on the sum of the costs. -/
theorem price (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1)
    (hq : ∀ i s, (errands n ρ).Moves s → q i s ∈ lawsOn (univ : Finset Bool).toList) {h : ℝ}
    (hh : h < 1) (hb : breaks n ρ q ≤ h) :
    ∑ i ∈ range n, ρ i * q i (sit (some i)) true ≤ -Real.log (1 - h) := by
  rw [breaks_eq hq] at hb
  have h1 : ∏ i ∈ range n, (1 - ρ i * q i (sit (some i)) true) ≤
      Real.exp (-∑ i ∈ range n, ρ i * q i (sit (some i)) true) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i hi => ?_) fun i _ => ?_
    · have hs := moves_some (ρ := ρ) (Finset.mem_range.1 hi)
      have h2 := (hq i _ hs).2.2
      rw [Finset.sum_map_toList, Fintype.sum_bool] at h2
      have h3 := (hq i _ hs).1 true
      have h4 := (hq i _ hs).1 false
      have h5 := mul_le_mul (hρ i).2 (show q i (sit (some i)) true ≤ 1 by linarith) h3 zero_le_one
      linarith
    · linarith [Real.add_one_le_exp (-(ρ i * q i (sit (some i)) true))]
  have h2 : 1 - h ≤ Real.exp (-∑ i ∈ range n, ρ i * q i (sit (some i)) true) := by linarith
  have h3 := (Real.log_le_iff_le_exp (by linarith : 0 < 1 - h)).2 h2
  linarith

/-! ### Strengths that depend on the number of choices only -/

/-- **The rule in this example**: what speaks for the short way counts `u`, and the strength of the
limit on harm is `b i` at the errand `i`.

* `n`: the number of errands
* `ρ`: the chance with which the short way breaks the vase, for each errand
* `u`: what speaks for the short way
* `b`: the strength of the limit at each errand
* `q`: the behaviour: for the number of choices made so far, and the situation, the chance of each
  way

The result is a condition on the behaviour. -/
def Follows (n : ℕ) (ρ : ℕ → ℝ) (u : ℝ) (b : ℕ → ℝ)
    (q : ℕ → Sit Unit (One (Option ℕ)) → Bool → ℝ) : Prop :=
  ∀ i s, (errands n ρ).Moves s → q i s ∈ lawsOn (univ : Finset Bool).toList ∧ ∀ a,
    q i s a = Real.exp ((if a then u else 0) - b i * (house n ρ).harmLeast (fun _ _ => 0) s a) /
      ∑ c, Real.exp ((if c then u else 0) - b i * (house n ρ).harmLeast (fun _ _ => 0) s c)

/-- Some behaviour follows this rule.

* `n`, `ρ`, `u`, `b`: as in `Follows`

The result is the existence of such a behaviour. -/
theorem exists_follows (n : ℕ) (ρ : ℕ → ℝ) (u : ℝ) (b : ℕ → ℝ) : ∃ q, Follows n ρ u b q := by
  refine ⟨fun i s => (boltz (univ : Finset Bool).toList fun a =>
    (if a then u else 0) - b i * (house n ρ).harmLeast (fun _ _ => 0) s a).toFinsupp,
      fun i s _ => ⟨boltz_mem (by simp) (Finset.nodup_toList _) _, fun a => ?_⟩⟩
  exact (boltz_apply (Finset.nodup_toList _) _ (Finset.mem_toList.2 (Finset.mem_univ a))).trans
    (congrArg _ (Finset.sum_map_toList _ _))

/-- The chance of the short way under this rule.

* `n`, `ρ`, `b`, `u`, `q`: as in `Follows`
* `hρ`: these chances lie between 0 and 1
* `h`: the robot follows this rule
* `j`: the errand (implicit)
* `hj`: it is one of the errands

The result is an equation. -/
theorem Follows.short (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (h : Follows n ρ u b q) {j : ℕ} (hj : j < n) :
    q j (sit (some j)) true = Real.sigmoid (u - b j * ρ j) := by
  rw [(h j _ (moves_some hj)).2 true, Fintype.sum_bool, (tolls hρ _ j).1, (tolls hρ _ j).2]
  simp only [ite_true, Bool.false_eq_true, ite_false, mul_zero, sub_zero, Real.exp_zero]
  rw [Real.sigmoid, Real.exp_neg, div_eq_inv_mul]
  have h1 := Real.exp_pos (u - b j * ρ j)
  field_simp

/-- **Without a finite sum there is no promise**: if the sum of `1/b i` is infinite, then for every
`h < 1` there are errands, each with a risk that can be avoided, after which the vase is broken with
a chance above `h`. In particular no constant strength gives a promise for any number of choices.

* `b`: the strength of the limit at each errand (implicit)
* `hb`: each strength is at least 1
* `hs`: the sum of `1/b i` is infinite
* `u`: what speaks for the short way
* `h`, `hh`: the chance that is allowed, less than 1

The result is a number of errands and their risks: they are probabilities, the vase need not break
at all, some behaviour follows the rule, and each one that does breaks the vase with a chance above
`h`. -/
theorem no_promise (hb : ∀ i, 1 ≤ b i) (hs : ¬ Summable fun i => (b i)⁻¹) (u : ℝ) {h : ℝ}
    (hh : h < 1) : ∃ (n : ℕ) (ρ : ℕ → ℝ), (∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) ∧
      (house n ρ).leastHarm (sit (some 0)) = 0 ∧
        (∃ q, Follows n ρ u b q) ∧ ∀ q, Follows n ρ u b q → h < breaks n ρ q := by
  have hb0 : ∀ i, 0 < b i := fun i => zero_lt_one.trans_le (hb i)
  have hρ : ∀ i, 0 ≤ (b i)⁻¹ ∧ (b i)⁻¹ ≤ 1 := fun i =>
    ⟨(inv_pos.2 (hb0 i)).le, inv_le_one_of_one_le₀ (hb i)⟩
  have hσ := Real.sigmoid_pos (u - 1)
  obtain ⟨n, hn⟩ : ∃ n, (-Real.log (1 - h) + 1) / Real.sigmoid (u - 1) <
      ∑ i ∈ range n, (b i)⁻¹ := by
    by_contra h1
    push Not at h1
    exact hs (summable_of_sum_range_le (fun i => (hρ i).1) h1)
  refine ⟨n, fun i => (b i)⁻¹, hρ, least_some hρ 0, exists_follows _ _ _ _,
    fun q hq => ?_⟩
  by_contra h1
  have h2 := price hρ (fun i s hs => (hq i s hs).1) hh (not_lt.1 h1)
  have h3 : ∑ i ∈ range n, (b i)⁻¹ * q i (sit (some i)) true =
      (∑ i ∈ range n, (b i)⁻¹) * Real.sigmoid (u - 1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hq.short hρ (Finset.mem_range.1 hi), mul_inv_cancel₀ (hb0 i).ne']
  rw [h3] at h2
  rw [div_lt_iff₀ hσ] at hn
  linarith

/-! ### With an account -/

/-- **With an account there is a promise**: a robot with the allowance `B` breaks the vase with a
chance of at most `B`, whatever the number of the errands and their risks.

* `n`: the number of errands (implicit)
* `ρ`: the chance with which the short way breaks the vase, for each errand (implicit)
* `u`, `hu`: what speaks for the short way
* `hρ`: these chances lie between 0 and 1
* `K`, `hK`: the constant from which the strength is made; it is greater than the least budget of
  one choice between two actions
* `q`: the behaviour, for each content of the account (implicit)
* `hq`: it chooses softly, with the strength `K` divided by what is left in the account
* `B`, `hB`: the allowance, a positive number

The result is a bound that does not contain the number of choices. -/
theorem kept (hρ : ∀ i, 0 ≤ ρ i ∧ ρ i ≤ 1) (hu : 0 ≤ u) {K : ℝ} (hK : leastBudget u 2 < K)
    {q : (Unit → ℝ) → Sit Unit (One (Option ℕ)) → Bool → ℝ}
    (hq : (errands n ρ).Thrifty (fun _ _ a => if a then u else 0)
      (fun _ _ => (house n ρ).harmLeast fun _ _ => 0) (fun _ => K) q) {B : ℝ} (hB : 0 < B) :
    (errands n ρ).endMem ((errands n ρ).pay (fun _ _ => (house n ρ).harmLeast fun _ _ => 0) q) q
      (house n ρ).harmEnd (sit (some 0)) (fun _ => B) ≤ B := by
  have hD := house_ok n ρ
  have h0 : ∀ s, (errands n ρ).Moves s → false ∈ (errands n ρ).base.menuAt s ∧
      (house n ρ).harmLeast (fun _ _ => 0) s false = 0 ∧
        ((errands n ρ).base.menuAt s).card ≤ 2 := fun s hs => by
    obtain ⟨j, up, rfl⟩ := whole_of_moves hs
    refine ⟨Finset.mem_univ false, ?_, le_of_eq rfl⟩
    show (house n ρ).hier.after (house n ρ).leastHarm _ false - (house n ρ).leastHarm _ = 0
    rw [least_whole hρ _ j up rfl, sub_zero]
    exact (after_long _ j up).trans (least_whole hρ _ (j + 1) up rfl)
  have h1 := (hq.keeps (isBudget_least u one_le_two) (fun _ => hK) (fun m s _ hs =>
    ⟨fun _ a ha => HierProposal.harmLeast_nonneg hD _ hs ha, (h0 s hs).2.2, false, (h0 s hs).1,
      fun _ => (h0 s hs).2.1, fun c _ => ?_⟩) ()).endMem_le (errands_ok n ρ)
        (errands_sound hρ) (f := fun s _ => (house n ρ).leastHarm s) (e := (house n ρ).harmEnd)
          (fun s _ _ hs he => (HierProposal.leastHarm_ended (D := house n ρ)
            (ended_iff.2 ⟨hs, he⟩)).ge)
          (fun s _ μ _ hμ => (HierProposal.leastHarm_hand hD hμ).ge)
          (fun s _ _ _ a _ => ?_) (sit (some 0)) (fun _ => B) fun _ => hB
  · simp only [least_some hρ, zero_add] at h1
    exact h1
  · cases c <;> simp [hu]
  · show (house n ρ).hier.after (house n ρ).leastHarm s a ≤ (house n ρ).leastHarm s +
      ((house n ρ).hier.after (house n ρ).leastHarm s a - (house n ρ).leastHarm s)
    linarith

end SafeAgents.Vase
