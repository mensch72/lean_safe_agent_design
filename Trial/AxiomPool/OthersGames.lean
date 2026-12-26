import Trial.AxiomPool.Others

/-!
# The pool of axioms: examples with a second player, and the power of groups (trial, for review)

Small rounds of two players that decide which versions fail the axioms of `Others.lean`, and the two
axioms that compare the power of a group with the powers of its members.

* `not_believed_rightsOnly`: the note's chance of a goal depends on what the other is believed to do
  (the round in which the human must match the other's act).
* `not_believed_othersLose`: it falls if the other loses the act that helps.
* `not_half_sameScope`: a version that counts a goal only from the chance 1/2 on has a scope that
  depends on the belief.
* `not_least_uncertain`, `not_worst_annex`: the chance under the worst own act rises when the
  other's behaviour is uncertain, and falls when a decision is taken over.
* `AxiomGroupAtMost`, `AxiomGroupAtLeast`: **the power of a group is at most, or at least, the sum
  of the powers of its members**, each times the number of humans that the member stands for. The
  first fails for the note's metric with all numbers of humans (`not_groupAtMost`): in a round where
  only both acts together fix the outcome, the group has far more power than its members. The second
  holds exactly if the numbers add up to at most 1 (`groupAtLeast_iff`), so not for two members who
  stand for one human each: in a round where each can fix the outcome alone, the group has no more
  power than each member.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Duel.fixed`, the two axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type}

/-! ### Rounds in which the acts fix the outcome -/

open Classical in
/-- **the round in which the two acts fix the outcome.**

* `[Fintype A]`, `[Nonempty A]`, `[Fintype B]`, `[Nonempty B]`: `A` is finite; `A` is not empty; `B`
  is finite; `B` is not empty
* `Ω`: the outcomes (implicit)
* `A`, `B`: the acts of the human and of the other, both finite and not empty
* `f`: the outcome of each pair of acts

The result is the round. -/
noncomputable def Duel.fixed (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : A → B → Ω) : Duel Ω where
  Own := A
  Other := B
  law := fun i j ω => if ω = f i j then 1 else 0

variable [Fintype Ω] {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

omit [Fintype Ω] in
/-- the menu against a belief in such a round.

* `Ω`, `A`, `B`: the outcomes; the acts of the person, finitely many; the acts of the other person,
  finitely many (implicit)
* `[Fintype A]`, `[Nonempty A]`, `[Fintype B]`, `[Nonempty B]`, `[DecidableEq Ω]`: `A` is finite;
  `A` is not empty; `B` is finite; `B` is not empty; equality in `Ω` can be decided
* `f`: the outcome of each pair of acts
* `b`: the belief about the other's act
* `i`: the human's act
* `ω`: the outcome

The result is the equation for the probability of `ω`. -/
theorem Duel.against_fixed [DecidableEq Ω] (f : A → B → Ω) (b : B → ℝ) (i : A) (ω : Ω) :
    ((Duel.fixed A B f).against b).law i ω = ∑ j, b j * if ω = f i j then 1 else 0 := by
  refine Finset.sum_congr rfl fun j _ => congrArg (b j * ·) ?_
  show (@ite _ _ (Classical.propDecidable _) _ _ : ℝ) = _
  congr

omit [Fintype Ω] in
/-- the joint menu in such a round.

* `Ω`, `A`, `B`: the outcomes; the acts of the person, finitely many; the acts of the other person,
  finitely many (implicit)
* `[Fintype A]`, `[Nonempty A]`, `[Fintype B]`, `[Nonempty B]`, `[DecidableEq Ω]`: `A` is finite;
  `A` is not empty; `B` is finite; `B` is not empty; equality in `Ω` can be decided
* `f`: the outcome of each pair of acts
* `i`: the pair of acts
* `ω`: the outcome

The result is the equation for the probability of `ω`. -/
theorem Duel.together_fixed [DecidableEq Ω] (f : A → B → Ω) (i : A × B) (ω : Ω) :
    (Duel.fixed A B f).together.law i ω = if ω = f i.1 i.2 then 1 else 0 := by
  show (@ite _ _ (Classical.propDecidable _) _ _ : ℝ) = _
  congr

/-- the chance of a goal is its degree at the fixed outcome.

* `Ω`, `A`, `B`: the outcomes; the acts of the person, finitely many; the acts of the other person,
  finitely many (implicit)
* `[Fintype Ω]`, `[Fintype A]`, `[Nonempty A]`, `[Fintype B]`, `[Nonempty B]`: `Ω` is finite; `A` is
  finite; `A` is not empty; `B` is finite; `B` is not empty
* `f`: the outcome of each pair of acts
* `u`: the goal
* `i`, `j`: the acts

The result is the equation. -/
theorem Duel.chance_fixed (f : A → B → Ω) (u : Ω → ℝ) (i : A) (j : B) :
    (Duel.fixed A B f).chance u i j = u (f i j) := by
  classical
  show ∑ ω, (if ω = f i j then (1 : ℝ) else 0) * u ω = u (f i j)
  simp

/-- the laws of such a round are probability laws.

* `Ω`, `A`, `B`: the outcomes; the acts of the person, finitely many; the acts of the other person,
  finitely many (implicit)
* `[Fintype Ω]`, `[Fintype A]`, `[Nonempty A]`, `[Fintype B]`, `[Nonempty B]`: `Ω` is finite; `A` is
  finite; `A` is not empty; `B` is finite; `B` is not empty
* `f`: the outcome of each pair of acts

The result is the property. -/
theorem Duel.fixed_ok (f : A → B → Ω) : (Duel.fixed A B f).Ok := by
  classical
  intro i j
  refine ⟨fun ω => ?_, ?_⟩
  · show 0 ≤ if ω = f i j then (1 : ℝ) else 0
    split_ifs <;> norm_num
  · show ∑ ω, (if ω = f i j then (1 : ℝ) else 0) = 1
    simp

/-- the belief that the other tosses a coin with the probability `x` for `true`.

* `x`: the probability
* `j`: the act

The result is a real. -/
noncomputable def toss (x : ℝ) (j : Bool) : ℝ := if j then x else 1 - x

/-- a coin is a belief.

* `h0`, `h1`: `0 ≤ x`; `x ≤ 1`
* `x`: the probability, with `h0`, `h1`: between 0 and 1

The result is the conjunction of the two conditions. -/
theorem toss_law {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : (∀ j, 0 ≤ toss x j) ∧ ∑ j, toss x j = 1 :=
  ⟨fun j => by cases j <;> simp [toss, h0, h1], by simp [toss]⟩

/-- the goal `true` of the examples.

* `ω`: the outcome

The result is 1 for `true` and 0 for `false`. -/
noncomputable def isTrue (ω : Bool) : ℝ := if ω then 1 else 0

/-- the goal of the examples has degrees between 0 and 1.

* `ω`: the outcome

The result is the conjunction. -/
theorem isTrue_mem (ω : Bool) : 0 ≤ isTrue ω ∧ isTrue ω ≤ 1 := by cases ω <;> simp [isTrue]

/-- the round in which the outcome is `true` if the acts agree. -/
noncomputable def matching : Duel Bool := Duel.fixed Bool Bool fun i j => i == j

/-- the round in which the other alone fixes the outcome. -/
noncomputable def helper : Duel Bool := Duel.fixed Bool Bool fun _ j => j

/-- the chances in the two rounds, against a coin.

* `x`: the probability of `true`
* `i`: the human's act

The result is the pair of equations. -/
theorem sum_toss (x : ℝ) (i : Bool) :
    (∑ j : matching.Other, toss x j * matching.chance isTrue i j = if i then x else 1 - x) ∧
      ∑ j : helper.Other, toss x j * helper.chance isTrue i j = x := by
  constructor
  · show ∑ j : Bool, toss x j * (Duel.fixed Bool Bool fun i j => i == j).chance isTrue i j = _
    simp only [Duel.chance_fixed, Fintype.sum_bool]
    cases i <;> simp [toss, isTrue]
  · show ∑ j : Bool, toss x j * (Duel.fixed Bool Bool fun _ j => j).chance isTrue i j = _
    simp only [Duel.chance_fixed, Fintype.sum_bool]
    simp [toss, isTrue]

/-- the note's chances in the two rounds: `max(x, 1 − x)` and `x`.

* `x`: the probability of `true`

The result is the pair of equations. -/
theorem believed_toss (x : ℝ) : believed matching (toss x) isTrue = max x (1 - x) ∧
    believed helper (toss x) isTrue = x := by
  constructor
  · obtain ⟨h1, i, hi⟩ := believed_spec matching (toss x) isTrue
    refine le_antisymm (hi.trans_le ((sum_toss x i).1.trans_le ?_)) (max_le ?_ ?_)
    · cases i
      exacts [le_max_right _ _, le_max_left _ _]
    · exact (sum_toss x true).1.symm.le.trans (h1 true)
    · exact (sum_toss x false).1.symm.le.trans (h1 false)
  · obtain ⟨-, i, hi⟩ := believed_spec helper (toss x) isTrue
    exact hi.trans (sum_toss x i).2

/-! ### Versions that fail -/

/-- **the note's chance of a goal depends on what the other is believed to do.**

The result is the negation of the strict reading. -/
theorem not_believed_rightsOnly : ¬ AxiomRightsOnly (believed (Ω := Bool)) := fun H => by
  have h := H matching (toss 1) (toss (1 / 2)) isTrue (Duel.fixed_ok _)
    (toss_law zero_le_one le_rfl) (toss_law (by norm_num) (by norm_num)) isTrue_mem
  rw [(believed_toss 1).1, (believed_toss (1 / 2)).1] at h
  norm_num at h

/-- **the note's chance of a goal falls if the other loses the act that helps.**

The result is the negation of the axiom. -/
theorem not_believed_othersLose : ¬ AxiomOthersLose (believed (Ω := Bool)) := fun H => by
  have hT : ({false} : Finset helper.Other).Nonempty := ⟨false, Finset.mem_singleton_self _⟩
  have hs : ∑ j ∈ ({false} : Finset helper.Other), toss (1 / 2) j = 1 / 2 :=
    (Finset.sum_singleton _ _).trans (by norm_num [toss])
  have h := H helper {false} hT (toss (1 / 2)) isTrue
    (Duel.fixed_ok _) (toss_law (by norm_num) (by norm_num)) (by rw [hs]; norm_num) isTrue_mem
  obtain ⟨i, hi⟩ := (believed_spec (helper.keep {false} hT)
    (fun j => toss (1 / 2) j.1 / ∑ k ∈ ({false} : Finset helper.Other), toss (1 / 2) k) isTrue).2
  have h0 : ∀ j : (helper.keep {false} hT).Other,
      (helper.keep {false} hT).chance isTrue i j = 0 := fun j => by
    have hj : j.1 = false := Finset.mem_singleton.1 j.2
    exact (Duel.chance_fixed (A := Bool) (B := Bool) (fun _ j => j) isTrue i j.1).trans
      (by rw [hj]; simp [isTrue])
  have h2 : (1 : ℝ) / 2 ≤ 0 := (believed_toss (1 / 2)).2.symm.le.trans
    (h.trans (hi.trans_le (le_of_eq (Finset.sum_eq_zero fun j _ => by rw [h0 j, mul_zero]))))
  norm_num at h2

/-- **which goals are "within reach from the chance 1/2 on" depends on the belief**, also among
beliefs that exclude no act.

The result is the negation of the axiom. -/
theorem not_half_sameScope : ¬ AxiomSameScope (half (Ω := Bool)) := fun H => by
  have h := H helper (toss (3 / 4)) (toss (1 / 4)) isTrue (Duel.fixed_ok _)
    (toss_law (by norm_num) (by norm_num)) (toss_law (by norm_num) (by norm_num))
    (fun j => by cases j <;> norm_num [toss]) (fun j => by cases j <;> norm_num [toss]) isTrue_mem
  have e : ∀ x, half helper (toss x) isTrue = if 1 / 2 ≤ x then x else 0 := fun x => by
    have e1 : (helper.against (toss x)).best isTrue = x := (believed_toss x).2
    simp only [half, e1]
  rw [e, e] at h
  norm_num at h

/-- **the chance under the worst own act rises when the other's behaviour is uncertain.**

The result is the negation of the axiom. -/
theorem not_least_uncertain : ¬ AxiomUncertain (least (Ω := Bool)) := fun H => by
  have h := H matching (toss 1) (toss 0) (1 / 2) isTrue (Duel.fixed_ok _)
    (toss_law zero_le_one le_rfl) (toss_law le_rfl zero_le_one) (by norm_num) (by norm_num)
    isTrue_mem
  have e1 : least matching (toss 1) isTrue ≤ 0 := (Finset.inf'_le _ (Finset.mem_univ false)).trans
    ((sum_toss 1 false).1.trans_le (by norm_num))
  have e2 : least matching (toss 0) isTrue ≤ 0 := (Finset.inf'_le _ (Finset.mem_univ true)).trans
    ((sum_toss 0 true).1.trans_le (by norm_num))
  have e3 : ∀ j, 1 / 2 * toss 1 j + (1 - 1 / 2) * toss 0 j = toss (1 / 2) j := fun j => by
    cases j <;> norm_num [toss]
  have e4 : 1 / 2 ≤ least matching (fun j => 1 / 2 * toss 1 j + (1 - 1 / 2) * toss 0 j) isTrue :=
    Finset.le_inf' _ _ fun i _ => by
      refine le_trans (le_of_eq ?_) (Finset.sum_congr rfl fun j _ =>
        congrArg (· * matching.chance isTrue i j) (e3 j)).symm.le
      refine Eq.trans ?_ (sum_toss (1 / 2) i).1.symm
      cases i <;> norm_num
  linarith

/-- the chance of a goal under the worst option of a menu.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu
* `u`: the goal

The result is `min_i` of the chance, a real. -/
noncomputable def Menu.worst (M : Menu Ω) (u : Ω → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => ∑ ω, M.law i ω * u ω

/-- **the chance under the worst option falls when a decision is taken over**: against a helpful
other the goal is sure, and one who decides for both can also act against it.

The result is the negation of the two axioms for this version. -/
theorem not_worst_annex : ¬ AxiomAnnex (fun M : Menu Bool => M.worst isTrue) ∧
    ¬ AxiomCoalition (fun M : Menu Bool => M.worst isTrue) := by
  have h1 : 1 ≤ (helper.against (toss 1)).worst isTrue := Finset.le_inf' _ _ fun i _ => by
    exact (sum_toss 1 i).2.symm.le.trans (Duel.sum_against _ _ _ i).symm.le
  have h2 : helper.together.worst isTrue ≤ 0 := by
    refine (Finset.inf'_le _ (Finset.mem_univ ((true, false) : Bool × Bool))).trans ?_
    show (Duel.fixed Bool Bool fun _ j => j).chance isTrue true false ≤ 0
    rw [Duel.chance_fixed]
    simp [isTrue]
  constructor
  · intro H
    have h := H helper (toss 1) (Duel.fixed_ok _) (toss_law zero_le_one le_rfl)
    linarith
  · intro H
    have h := (H helper (toss 1) (toss 1) (Duel.fixed_ok _) (toss_law zero_le_one le_rfl)
      (toss_law zero_le_one le_rfl)).1
    linarith

/-! ### The power of a group and the powers of its members -/

/-- **the power of a group is at most the sum of the powers of its members**, each times the number
of humans that it stands for.

* `n₁`, `n₂`: the numbers of humans of the two members
* `X`: the metric

The axiom quantifies over the outcomes, their volumes `w` and discount factors `t`, the round `D`,
and the beliefs `b` and `c` about the acts of the second and the first member. The result is a
proposition. -/
def AxiomGroupAtMost (n₁ n₂ : ℝ) (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ)
  (D : Duel Ω) (b : D.Other → ℝ) (c : D.Own → ℝ), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) →
    D.Ok → D.Belief b → D.swap.Belief c →
      X Ω w t D.together ≤ n₁ * X Ω w t (D.against b) + n₂ * X Ω w t (D.swap.against c)

/-- **the power of a group is at least the sum of the powers of its members**, each times the number
of humans that it stands for.

* `n₁`, `n₂`: the numbers of humans of the two members
* `X`: the metric

The axiom quantifies over the same data as `AxiomGroupAtMost`. The result is a proposition. -/
def AxiomGroupAtLeast (n₁ n₂ : ℝ) (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω]
  (w t : Ω → ℝ) (D : Duel Ω) (b : D.Other → ℝ) (c : D.Own → ℝ), (∀ y, 0 < w y) →
    (∀ y, 0 < t y ∧ t y ≤ 1) → D.Ok → D.Belief b → D.swap.Belief c →
      n₁ * X Ω w t (D.against b) + n₂ * X Ω w t (D.swap.against c) ≤ X Ω w t D.together

/-- the note's count of a menu whose outcomes all have the volume 1, no waiting and the same reach.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h`: `M.Ok`; `∀ (y : Ω), M.reach y = x`
* `ζ`: the exponent
* `M`: the menu, with `hM`: its laws are probability laws
* `x`: the reach, with `h`: that of every outcome

The result is `1 + |Ω| x^ζ`. -/
theorem count_even (ζ : ℝ) {M : Menu Ω} (hM : M.Ok) {x : ℝ} (h : ∀ y, M.reach y = x) :
    goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) M = 1 + Fintype.card Ω * x ^ ζ := by
  rw [goalCount_step ζ _ (fun _ => zero_le_one) hM]
  simp [h]

/-- the reach of one who can bring about every outcome.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h`: `M.Ok`; `∃ i, M.law i y = 1`
* `M`: the menu, with `hM`: its laws are probability laws
* `y`: the outcome, with `h`: some option brings it about for sure

The result is that the reach is 1. -/
theorem reach_eq_one {M : Menu Ω} (hM : M.Ok) {y : Ω} (h : ∃ i, M.law i y = 1) : M.reach y = 1 :=
  h.elim fun i hi => le_antisymm (Menu.reach_le_one hM y) (hi.symm.le.trans (M.le_reach y i))

/-- **the round in which only both acts together fix the outcome**: the outcome is the sum of the
two acts modulo `N + 1`.

* `N`: one less than the number of outcomes

The result is the round. -/
noncomputable def secret (N : ℕ) : Duel (Fin (N + 1)) :=
  Duel.fixed (Fin (N + 1)) (Fin (N + 1)) fun i j => i + j

/-- the uniform belief on the acts of that round.

* `N`: one less than the number of acts

The result is the conjunction of the two conditions. -/
theorem even_law (N : ℕ) : (∀ _ : Fin (N + 1), (0 : ℝ) ≤ 1 / (N + 1)) ∧
    ∑ _ : Fin (N + 1), (1 : ℝ) / (N + 1) = 1 := by
  refine ⟨fun _ => by positivity, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- **the reach of each member and of both**: against a uniform belief each member brings about
every outcome with the probability `1/(N + 1)`, whatever it does; both together bring about any
outcome.

* `N`: one less than the number of outcomes
* `y`: the outcome

The result is the conjunction of the three equations. -/
theorem secret_reach (N : ℕ) (y : Fin (N + 1)) :
    ((secret N).against fun _ => 1 / (N + 1)).reach y = 1 / (N + 1) ∧
      ((secret N).swap.against fun _ => 1 / (N + 1)).reach y = 1 / (N + 1) ∧
      (secret N).together.reach y = 1 := by
  have h : ∀ i, ((secret N).against fun _ => 1 / (N + 1)).law i y = 1 / (N + 1) :=
    fun (i : Fin (N + 1)) => by
      refine (Duel.against_fixed (fun i j => i + j) (fun _ => 1 / ((N : ℝ) + 1)) i y).trans ?_
      rw [Finset.sum_eq_single (y - i)]
      · simp
      · intro j _ hj
        rw [ite_eq_right fun h => hj (by rw [h]; simp), mul_zero]
      · simp
  have h' : ∀ i, ((secret N).swap.against fun _ => 1 / (N + 1)).law i y = 1 / (N + 1) :=
    fun (i : Fin (N + 1)) => by
      refine (Duel.against_fixed (fun (j i : Fin (N + 1)) => i + j)
        (fun _ => 1 / ((N : ℝ) + 1)) i y).trans ?_
      rw [Finset.sum_eq_single (y - i)]
      · simp
      · intro j _ hj
        rw [ite_eq_right fun h => hj (by rw [h]; simp), mul_zero]
      · simp
  refine ⟨le_antisymm (Menu.reach_le fun i => (h i).le) ((h (0 : Fin (N + 1))).symm.le.trans
      (Menu.le_reach _ y _)), le_antisymm (Menu.reach_le fun i => (h' i).le)
      ((h' (0 : Fin (N + 1))).symm.le.trans (Menu.le_reach _ y _)),
    reach_eq_one (Duel.Ok.together (Duel.fixed_ok _)) ⟨((y, 0) : Fin (N + 1) × Fin (N + 1)), ?_⟩⟩
  exact (Duel.together_fixed (fun i j => i + j) (y, 0) y).trans (by simp)

/-- the note's metric is at most `1/ζ` if all outcomes have the same small reach.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hM`, `h`, `hx`: `0 < ζ`; `M.Ok`; `∀ (y : Ω), M.reach y = x`; `↑(Fintype.card Ω) * x ^ ζ ≤
  1`
* `ζ`: the exponent, with `hζ`: positive
* `M`: the menu, with `hM`: its laws are probability laws
* `x`: the reach, with `h`: that of every outcome, and `hx`: `|Ω| x^ζ` is at most 1

The result is the inequality. -/
theorem power_le_inv {ζ : ℝ} (hζ : 0 < ζ) {M : Menu Ω} (hM : M.Ok) {x : ℝ}
    (h : ∀ y, M.reach y = x) (hx : Fintype.card Ω * x ^ ζ ≤ 1) :
    noteMenu ζ (fun _ => 1) (fun _ => 1) M ≤ 1 / ζ := by
  have h6 := count_even ζ hM h
  have h7 : Real.logb 2 (goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) M) ≤ 1 := by
    have h8 := Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le
      (one_le_goalCount_step ζ (w := fun _ => 1) (t := fun _ => 1) (fun _ => one_pos)
        (fun _ => zero_le_one) hM)) (h6.trans_le (by linarith : _ ≤ (2 : ℝ)))
    rwa [Real.logb_self_eq_one one_lt_two] at h8
  exact (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq (mul_one _)

/-- the small reach of the members of the round `secret`.

* `hζ`: `1 ≤ ζ`
* `ζ`: the exponent, with `hζ`: at least 1
* `N`: one less than the number of outcomes

The result is the inequality that `power_le_inv` asks for. -/
theorem secret_small {ζ : ℝ} (hζ : 1 ≤ ζ) (N : ℕ) :
    Fintype.card (Fin (N + 1)) * (1 / ((N : ℝ) + 1)) ^ ζ ≤ 1 := by
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have h3 : (1 / ((N : ℝ) + 1)) ^ ζ ≤ 1 / (N + 1) := by
    have h4 := Real.rpow_le_rpow_of_exponent_ge (x := 1 / ((N : ℝ) + 1)) (by positivity)
      ((div_le_one hN0).2 (by linarith [N.cast_nonneg (α := ℝ)])) hζ
    rwa [Real.rpow_one] at h4
  have h5 := mul_le_mul_of_nonneg_left h3 hN0.le
  rw [mul_one_div_cancel hN0.ne'] at h5
  rw [Fintype.card_fin]
  push_cast
  exact h5

/-- **a group can have far more power than its members**: the note's metric fails `AxiomGroupAtMost`
for all numbers of humans.

* `hζ`, `h1`, `h2`: `1 ≤ ζ`; `0 ≤ n₁`; `0 ≤ n₂`
* `ζ`: the exponent, with `hζ`: at least 1
* `n₁`, `n₂`: the numbers of humans, with `h1`, `h2`: not negative

The result is the negation of the axiom. -/
theorem not_groupAtMost {ζ : ℝ} (hζ : 1 ≤ ζ) {n₁ n₂ : ℝ} (h1 : 0 ≤ n₁) (h2 : 0 ≤ n₂) :
    ¬ AxiomGroupAtMost n₁ n₂ (noteMetric ζ) := fun H => by
  have hz : 0 < ζ := zero_lt_one.trans_le hζ
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ (n₁ + n₂))
  have hok : (secret N).Ok := Duel.fixed_ok _
  have hok' : (secret N).swap.Ok := fun j i => hok i j
  have h := H (Fin (N + 1)) (fun _ => 1) (fun _ => 1) (secret N) (fun _ => 1 / (N + 1))
    (fun _ => 1 / (N + 1)) (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) hok (even_law N)
    (even_law N)
  have h8 := mul_le_mul_of_nonneg_left (power_le_inv hz (hok.against (even_law N))
    (fun y => (secret_reach N y).1) (secret_small hζ N)) h1
  have h9 := mul_le_mul_of_nonneg_left (power_le_inv hz (hok'.against (even_law N))
    (fun y => (secret_reach N y).2.1) (secret_small hζ N)) h2
  have h10 : noteMenu ζ (fun _ => 1) (fun _ => 1) (secret N).together
      = 1 / ζ * Real.logb 2 (1 + (N + 1)) := by
    rw [noteMenu, goalPower, count_even ζ hok.together fun y => (secret_reach N y).2.2,
      Fintype.card_fin, Real.one_rpow, mul_one]
    push_cast
    rfl
  have h11 : n₁ + n₂ < Real.logb 2 (1 + (N + 1)) := by
    rw [Real.lt_logb_iff_rpow_lt one_lt_two (by positivity)]
    linarith
  have h12 := mul_lt_mul_of_pos_left h11 (by positivity : 0 < 1 / ζ)
  have h13 : 1 / ζ * Real.logb 2 (1 + (N + 1)) ≤ n₁ * (1 / ζ) + n₂ * (1 / ζ) :=
    h10.symm.le.trans (h.trans (add_le_add h8 h9))
  have h14 : n₁ * (1 / ζ) + n₂ * (1 / ζ) = 1 / ζ * (n₁ + n₂) := by ring
  linarith

/-- **the round in which each member alone can fix the outcome** if the other passes: an act is an
outcome or to pass, and the act of the first counts if both act. -/
noncomputable def either : Duel Bool :=
  Duel.fixed (Option Bool) (Option Bool) fun i j => i.elim (j.elim true id) id

/-- the belief that the other passes.

* `j`: the act of the other

The result is 1 for passing and 0 for every other act. -/
noncomputable def passes (j : Option Bool) : ℝ := j.elim 1 fun _ => 0

/-- it is a belief.

The result is the conjunction of the two conditions. -/
theorem passes_law : (∀ j, 0 ≤ passes j) ∧ ∑ j, passes j = 1 :=
  ⟨fun j => by cases j <;> simp [passes], by simp [passes]⟩

/-- in that round each member who expects the other to pass can bring about every outcome, and so
can both together.

* `y`: the outcome

The result is the conjunction of the three equations. -/
theorem either_reach (y : Bool) : (either.against passes).reach y = 1 ∧
    (either.swap.against passes).reach y = 1 ∧ either.together.reach y = 1 := by
  have hok : either.Ok := Duel.fixed_ok _
  have hok' : either.swap.Ok := fun j i => hok i j
  refine ⟨reach_eq_one (hok.against passes_law) ⟨(some y : Option Bool), ?_⟩,
    reach_eq_one (hok'.against passes_law) ⟨(some y : Option Bool), ?_⟩,
    reach_eq_one hok.together ⟨((some y, none) : Option Bool × Option Bool), ?_⟩⟩
  · exact (Duel.against_fixed (fun i j : Option Bool => i.elim (j.elim true id) id) passes
      (some y) y).trans (by simp [passes])
  · exact (Duel.against_fixed (fun j i : Option Bool => i.elim (j.elim true id) id) passes
      (some y) y).trans (by simp [passes])
  · exact (Duel.together_fixed (fun i j : Option Bool => i.elim (j.elim true id) id) (some y, none)
      y).trans (by simp)

/-- the note's metric of one round is not negative.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hM`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative
* `M`: the menu, with `hM`: its laws are probability laws

The result is the inequality. -/
theorem noteMenu_nonneg {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y)
    {M : Menu Ω} (hM : M.Ok) : 0 ≤ noteMenu ζ w t M :=
  mul_nonneg (by positivity) (Real.logb_nonneg one_lt_two (one_le_goalCount_step ζ hw ht hM))

/-- **when a group has at least the sum of its members' powers**: for the note's metric exactly if
the numbers of humans add up to at most 1.

* `hζ`, `h1`, `h2`: `0 < ζ`; `0 ≤ n₁`; `0 ≤ n₂`
* `ζ`: the exponent, with `hζ`: positive
* `n₁`, `n₂`: the numbers of humans, with `h1`, `h2`: not negative

The result is the equivalence. -/
theorem groupAtLeast_iff {ζ : ℝ} (hζ : 0 < ζ) {n₁ n₂ : ℝ} (h1 : 0 ≤ n₁) (h2 : 0 ≤ n₂) :
    AxiomGroupAtLeast n₁ n₂ (noteMetric ζ) ↔ n₁ + n₂ ≤ 1 := by
  classical
  constructor
  · intro H
    have hok : either.Ok := Duel.fixed_ok _
    have hok' : either.swap.Ok := fun j i => hok i j
    have hp : ∀ M : Menu Bool, M.Ok → (∀ y, M.reach y = 1) →
        noteMenu ζ (fun _ => 1) (fun _ => 1) M = 1 / ζ * Real.logb 2 3 := fun M hM h => by
      rw [noteMenu, goalPower, count_even ζ hM h]
      norm_num
    have h := H Bool (fun _ => 1) (fun _ => 1) either passes passes (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) hok passes_law passes_law
    simp only [noteMetric] at h
    rw [hp _ (hok.against passes_law) fun y => (either_reach y).1,
      hp _ (hok'.against passes_law) fun y => (either_reach y).2.1,
      hp _ hok.together fun y => (either_reach y).2.2, ← add_mul] at h
    exact le_of_mul_le_mul_right (h.trans_eq (one_mul _).symm)
      (mul_pos (by positivity) (Real.logb_pos one_lt_two (by norm_num)))
  · intro h Ω _ w t D b c hw ht hD hb hc
    have hok' : D.swap.Ok := fun j i => hD i j
    have ht' : ∀ y, 0 ≤ t y := fun y => (ht y).1.le
    have h3 := ((note_annex_coalition hζ hw ht').2 D b c hD hb hc)
    have h4 := noteMenu_nonneg hζ hw ht' hD.together
    calc _ ≤ n₁ * noteMenu ζ w t D.together + n₂ * noteMenu ζ w t D.together :=
          add_le_add (mul_le_mul_of_nonneg_left h3.1 h1) (mul_le_mul_of_nonneg_left h3.2 h2)
      _ = (n₁ + n₂) * noteMenu ζ w t D.together := by ring
      _ ≤ 1 * noteMenu ζ w t D.together := mul_le_mul_of_nonneg_right h h4
      _ = _ := one_mul _

end Pool

end SafeAgents
