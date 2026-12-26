import Trial.GoalFree.VersionsOverlap

/-!
# Goals that may overlap: the bound is reached

`Trial/GoalFree/VersionsOverlap.lean` proves: if each course lies in at most `k` of `N` equally
likely goals, and these are attained with the mean chance `c ≥ k/N`, then the course tells at least
`d(c ‖ k/N)` bits about the goal. This file shows that no better bound follows from `N`, `k` and
`c`.

The example (`shiftGoal`, `shiftPlan`): There are `N` courses, arranged in a circle, and one goal
for each place. A goal is attained if the course lies in a fixed pattern of `k` places, shifted by
the goal. The person draws the course at random: with the chance `c` one of the `k` places of the
goal, else one of the others. Then the course tells exactly `d(c ‖ k/N)` bits (`goalInfo_shift`).

* `exists_goalInfo_eq`: So the bound is reached for all `N`, all `k` from 1 to `N − 1` and all `c`.
* `goalInfo_two_of_three`: With `k = 2` of `N = 3` goals that are always attained, the course tells
  `log₂(3/2)` bits.
* `coinBits_self`: At `c = k/N` the bound is 0, and in the example the course tells nothing.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {G : Type} [Fintype G] [Nonempty G]

/-- **who can bring about each outcome for sure, and draws it at random, gets the law they drew.**

* `G`: the outcomes, finitely many and at least one (implicit)
* `[Fintype G]`, `[Nonempty G]`: `G` is finite; `G` is not empty
* `p`: the chance with which each outcome is chosen
* `y`: an outcome

The result is the equation for the chance of `y`. -/
theorem play_free (p : G → ℝ) (y : G) : play (pickOne G) p y = p y := by
  classical
  show ∑ i : G, p i * (pickOne G).law i y = p y
  rw [Finset.sum_eq_single y]
  · unfold pickOne acts
    dsimp only
    rw [ite_eq_left rfl, mul_one]
  · intro i _ h
    unfold pickOne acts
    dsimp only
    rw [ite_eq_right (Ne.symm h), mul_zero]
  · exact fun h => absurd (Finset.mem_univ y) h

/-! ### The example -/

variable [AddCommGroup G] [DecidableEq G]

/-- **a goal of the example**: the courses that lie in the pattern, shifted by the goal.

* `G`: the places, a finite commutative group, for example the numbers from 0 to `N − 1` on a circle
  (implicit)
* `[Fintype G]`, `[AddCommGroup G]`, `[DecidableEq G]`: `G` is finite; places can be added;
  equality of places can be decided
* `W`: the pattern, a set of places
* `g`: the goal, a place

The result is the set of courses that attain the goal. -/
def shiftGoal (W : Finset G) (g : G) : Finset G := Finset.univ.filter fun y => y - g ∈ W

/-- the law of the course before it is shifted: with the chance `c` a place of the pattern, else
another place, all with equal chances.

* `G`: the places (implicit)
* `[Fintype G]`, `[DecidableEq G]`: `G` is finite; equality of places can be decided
* `W`: the pattern
* `c`: the chance to hit it
* `z`: a place

The result is the chance of `z`. -/
noncomputable def hitLaw (W : Finset G) (c : ℝ) (z : G) : ℝ :=
  if z ∈ W then c / W.card else (1 - c) / (Fintype.card G - W.card)

/-- **how the goals of the example are pursued**: the course is drawn from the same law, shifted by
the goal.

* `G`: the places (implicit)
* `[Fintype G]`, `[Nonempty G]`, `[AddCommGroup G]`, `[DecidableEq G]`: `G` is finite; it is not
  empty; places can be added; equality of places can be decided
* `W`: the pattern
* `c`: the chance to hit it
* `g`: the goal

The result is the chance of each plan; a plan is a course that is brought about for sure. -/
noncomputable def shiftPlan (W : Finset G) (c : ℝ) (g : G) : (pickOne G).Opt → ℝ :=
  fun y : G => hitLaw W c (y - g)

/-- the course is drawn from the shifted law.

* `G`: the places (implicit)
* `[Fintype G]`, `[Nonempty G]`, `[AddCommGroup G]`, `[DecidableEq G]`: `G` is finite; it is not
  empty; places can be added; equality of places can be decided
* `W`: the pattern
* `c`: the chance to hit it
* `g`: the goal
* `y`: the course

The result is the equation for the chance of `y`. -/
theorem play_shiftPlan (W : Finset G) (c : ℝ) (g y : G) :
    play (pickOne G) (shiftPlan W c g) y = hitLaw W c (y - g) :=
  play_free (fun y : G => hitLaw W c (y - g)) y

section

variable {W : Finset G} (hW : W.Nonempty) (hW' : W.card < Fintype.card G)

include hW hW'

omit [Nonempty G] [AddCommGroup G] in
/-- the mean of a number that depends only on whether the place lies in the pattern.

* `G`, `W`: the places; the pattern (implicit)
* `[Fintype G]`, `[DecidableEq G]`: `G` is finite; equality of places can be decided
* `hW`, `hW'`: the pattern has at least one place, and at least one place is missing
* `c`: the chance to hit the pattern
* `a`, `b`: the number on the pattern and the number off it

The result is the equation for the mean. -/
theorem sum_hitLaw (c a b : ℝ) :
    ∑ z, hitLaw W c z * (if z ∈ W then a else b) = c * a + (1 - c) * b := by
  have hk : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hk' : (0 : ℝ) < Fintype.card G - W.card := sub_pos.2 (by exact_mod_cast hW')
  have h1 : ∑ z ∈ W, hitLaw W c z * (if z ∈ W then a else b) = c * a := by
    rw [Finset.sum_congr rfl fun z hz => show hitLaw W c z * (if z ∈ W then a else b)
      = c / W.card * a by unfold hitLaw; rw [ite_eq_left hz, ite_eq_left hz], Finset.sum_const,
      nsmul_eq_mul, ← mul_assoc, mul_div_cancel₀ c hk.ne']
  have h2 : ∑ z ∈ Wᶜ, hitLaw W c z * (if z ∈ W then a else b) = (1 - c) * b := by
    rw [Finset.sum_congr rfl fun z hz => show hitLaw W c z * (if z ∈ W then a else b)
      = (1 - c) / (Fintype.card G - W.card) * b by
        unfold hitLaw
        rw [ite_eq_right (Finset.mem_compl.1 hz), ite_eq_right (Finset.mem_compl.1 hz)],
      Finset.sum_const, nsmul_eq_mul, ← mul_assoc, Finset.card_compl, Nat.cast_sub hW'.le,
      mul_div_cancel₀ (1 - c) hk'.ne']
  rw [← Finset.sum_add_sum_compl W, h1, h2]

omit [Nonempty G] [AddCommGroup G] in
/-- the law of the course is a probability law.

* `G`, `W`: the places; the pattern (implicit)
* `[Fintype G]`, `[DecidableEq G]`: `G` is finite; equality of places can be decided
* `hW`, `hW'`: the pattern has at least one place, and at least one place is missing
* `c`: the chance to hit the pattern (implicit)
* `h0`, `h1`: it lies between 0 and 1

The result is the property. -/
theorem hitLaw_law {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : IsLaw (hitLaw W c) := by
  refine ⟨fun _ => ?_, ?_⟩
  · have hk' : (0 : ℝ) < Fintype.card G - W.card := sub_pos.2 (by exact_mod_cast hW')
    unfold hitLaw
    split_ifs
    · positivity
    · exact div_nonneg (sub_nonneg.2 h1) hk'.le
  · have h := sum_hitLaw hW hW' c 1 1
    simp only [ite_self, mul_one] at h
    rw [h]
    ring

/-- the plan of each goal is drawn from a probability law.

* `G`, `W`: the places; the pattern (implicit)
* `[Fintype G]`, `[Nonempty G]`, `[AddCommGroup G]`, `[DecidableEq G]`: `G` is finite; it is not
  empty; places can be added; equality of places can be decided
* `hW`, `hW'`: the pattern has at least one place, and at least one place is missing
* `c`: the chance to hit the pattern (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `g`: the goal

The result is the property. -/
theorem shiftPlan_law {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) (g : G) : IsLaw (shiftPlan W c g) :=
  ⟨fun _ => (hitLaw_law hW hW' h0 h1).1 _,
    ((Equiv.subRight g).sum_comp (hitLaw W c)).trans (hitLaw_law hW hW' h0 h1).2⟩

/-- **each goal is attained with the chance `c`.**

* `G`, `W`: the places; the pattern (implicit)
* `[Fintype G]`, `[Nonempty G]`, `[AddCommGroup G]`, `[DecidableEq G]`: `G` is finite; it is not
  empty; places can be added; equality of places can be decided
* `hW`, `hW'`: the pattern has at least one place, and at least one place is missing
* `c`: the chance to hit the pattern
* `g`: the goal

The result is the equation. -/
theorem capability_shift (c : ℝ) (g : G) :
    ∑ y ∈ shiftGoal W g, play (pickOne G) (shiftPlan W c g) y = c := by
  have h := sum_hitLaw hW hW' c 1 0
  rw [mul_one, mul_zero, add_zero] at h
  refine Eq.trans ?_ (((Equiv.subRight g).sum_comp fun z =>
    hitLaw W c z * if z ∈ W then 1 else 0).trans h)
  rw [shiftGoal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [play_shiftPlan]
  show (if y - g ∈ W then hitLaw W c (y - g) else 0)
    = hitLaw W c (y - g) * (if y - g ∈ W then 1 else 0)
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]

/-- **the course tells exactly `d(c ‖ k/N)` bits about the goal.**

* `G`, `W`: the `N` places; the pattern of `k` places (implicit)
* `[Fintype G]`, `[Nonempty G]`, `[AddCommGroup G]`, `[DecidableEq G]`: `G` is finite; it is not
  empty; places can be added; equality of places can be decided
* `hW`, `hW'`: the pattern has at least one place, and at least one place is missing
* `c`: the chance with which each goal is attained

The result is the equation. -/
theorem goalInfo_shift (c : ℝ) :
    goalInfo (pickOne G) (shiftPlan W c) (fun _ => 1 / (Fintype.card G : ℝ))
      = coinBits c (W.card / Fintype.card G) := by
  have hN : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hk : (0 : ℝ) < W.card := by exact_mod_cast hW.card_pos
  have hk' : (0 : ℝ) < Fintype.card G - W.card := sub_pos.2 (by exact_mod_cast hW')
  have hs : ∑ z, hitLaw W c z = 1 := by
    have h := sum_hitLaw hW hW' c 1 1
    simp only [ite_self, mul_one] at h
    rw [h]
    ring
  -- before the goal is known all courses are equally likely
  have e1 : ∀ y, play (pursuit (pickOne G) (shiftPlan W c)) (fun _ => 1 / (Fintype.card G : ℝ)) y
      = 1 / Fintype.card G := fun y => by
    show ∑ g : G, 1 / (Fintype.card G : ℝ) * play (pickOne G) (shiftPlan W c g) y = _
    have e2 : ∑ g : G, hitLaw W c (y - g) = 1 :=
      ((Equiv.subLeft y).sum_comp (hitLaw W c)).trans hs
    rw [← Finset.mul_sum, Finset.sum_congr rfl fun g _ => play_shiftPlan W c g y, e2, mul_one]
  have e3 : ∀ g : G, relEnt (play (pickOne G) (shiftPlan W c g))
      (play (pursuit (pickOne G) (shiftPlan W c)) fun _ => 1 / (Fintype.card G : ℝ))
        = coinBits c (W.card / Fintype.card G) := fun g => by
    have e4 : ∀ z : G, hitLaw W c z * Real.logb 2 (hitLaw W c z / (1 / Fintype.card G))
        = hitLaw W c z * (if z ∈ W then Real.logb 2 (c / (W.card / Fintype.card G))
          else Real.logb 2 ((1 - c) / (1 - W.card / Fintype.card G))) := fun z => by
      unfold hitLaw
      split_ifs
      · congr 2
        field_simp
      · congr 2
        field_simp
    refine Eq.trans ?_ (((Equiv.subRight g).sum_comp fun z => hitLaw W c z *
      if z ∈ W then Real.logb 2 (c / (W.card / Fintype.card G))
        else Real.logb 2 ((1 - c) / (1 - W.card / Fintype.card G))).trans
          (sum_hitLaw hW hW' c _ _))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [e1, play_shiftPlan]
    exact e4 (y - g)
  show ∑ g : G, 1 / (Fintype.card G : ℝ) * relEnt (play (pickOne G) (shiftPlan W c g))
    (play (pursuit (pickOne G) (shiftPlan W c)) fun _ => 1 / (Fintype.card G : ℝ)) = _
  rw [Finset.sum_congr rfl fun g _ => congrArg (1 / (Fintype.card G : ℝ) * ·) (e3 g),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hN.ne',
    one_mul]

end

omit [Nonempty G] in
/-- **each course lies in exactly `k` goals.**

* `G`: the places (implicit)
* `[Fintype G]`, `[AddCommGroup G]`, `[DecidableEq G]`: `G` is finite; places can be added;
  equality of places can be decided
* `W`: the pattern of `k` places
* `y`: the course

The result is the equation. -/
theorem card_shiftGoal (W : Finset G) (y : G) :
    (Finset.univ.filter fun g => y ∈ shiftGoal W g).card = W.card := by
  refine Finset.card_bij (fun g _ => y - g) (fun g hg => ?_)
    (fun g _ g' _ h => sub_right_injective h) fun z hz => ⟨y - z, ?_, sub_sub_cancel y z⟩
  · simpa [shiftGoal] using hg
  · simpa [shiftGoal] using hz

/-- **the bound is reached for all `N`, all `k < N` and all `c ≥ k/N`.** (Goals with a smaller `c`
exist, too; there the bound says nothing.)

* `N`, `k`: the number of goals, and the number of goals in which each course lies (implicit)
* `hk`, `hN`: `k` is at least 1 and less than `N`
* `c`: the chance with which each goal is attained (implicit)
* `h0`, `h1`: it lies between 0 and 1

The result says: there is a set of `N` goals, a menu, a way to pursue each goal and a set of courses
for each goal, such that each course lies in `k` goals, each goal is attained with the chance `c`,
and the course tells exactly `d(c ‖ k/N)` bits about the goal. -/
theorem exists_goalInfo_eq {N k : ℕ} (hk : 0 < k) (hN : k < N) {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    ∃ (G : Type) (_ : Fintype G) (_ : Nonempty G) (_ : DecidableEq G) (M : Menu G)
      (σ : G → M.Opt → ℝ) (B : G → Finset G), Fintype.card G = N ∧ M.Ok ∧ (∀ g, IsLaw (σ g)) ∧
        (∀ y, (Finset.univ.filter fun g => y ∈ B g).card = k) ∧
        (∀ g, ∑ y ∈ B g, play M (σ g) y = c) ∧
        goalInfo M σ (fun _ => 1 / (Fintype.card G : ℝ)) = coinBits c (k / N) := by
  have : NeZero N := ⟨by omega⟩
  have hc : Fintype.card (ZMod N) = N := ZMod.card N
  obtain ⟨W, -, hW⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (ZMod N))) (n := k)
    (by rw [Finset.card_univ, hc]; exact hN.le)
  have hW1 : W.Nonempty := Finset.card_pos.1 (by omega)
  have hW2 : W.card < Fintype.card (ZMod N) := by rw [hW, hc]; exact hN
  refine ⟨ZMod N, inferInstance, inferInstance, inferInstance, pickOne (ZMod N), shiftPlan W c,
    shiftGoal W, hc, (pickOne_ok _).1, shiftPlan_law hW1 hW2 h0 h1,
    fun y => (card_shiftGoal W y).trans hW, capability_shift hW1 hW2 c, ?_⟩
  rw [goalInfo_shift hW1 hW2, hW, hc]

/-- **an example with `k = 2` of `N = 3` goals**: each goal is to avoid one of three places, and it
is always attained. The course tells `log₂(3/2)` bits about the goal.

The result is the equation. -/
theorem goalInfo_two_of_three :
    goalInfo (pickOne (ZMod 3)) (shiftPlan ({1, 2} : Finset (ZMod 3)) 1) (fun _ => 1 / 3)
      = Real.logb 2 (3 / 2) := by
  have h := goalInfo_shift (G := ZMod 3) (W := {1, 2}) ⟨1, by decide⟩ (by decide) 1
  have h1 : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have h2 : ({1, 2} : Finset (ZMod 3)).card = 2 := by decide
  rw [h1, h2] at h
  push_cast at h
  rw [h, coinBits]
  norm_num

/-- the goals of this example: to avoid the place `g`.

* `g`, `y`: two of the three places

The result is the equivalence: the course `y` attains the goal `g` if and only if it is another
place. -/
theorem mem_shiftGoal_three (g y : ZMod 3) :
    y ∈ shiftGoal ({1, 2} : Finset (ZMod 3)) g ↔ y ≠ g := by
  revert g y
  decide

/-- **at `c = k/N` the bound is 0.**

* `t`: the chance of heads of both coins

The result is the equation. -/
theorem coinBits_self (t : ℝ) : coinBits t t = 0 := by
  have h : ∀ x : ℝ, x * Real.logb 2 (x / x) = 0 := fun x => by
    by_cases hx : x = 0
    · rw [hx, zero_mul]
    · rw [div_self hx, Real.logb_one, mul_zero]
  rw [coinBits, h, h, add_zero]

end GoalFree

end SafeAgents
