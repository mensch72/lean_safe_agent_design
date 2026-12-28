import Trial.Power.RampLimits
import Trial.Rules.HierPlanRule

/-!
# Turns at the ramp: the metric when people look ahead over several mornings

If only one of the two robots at the ramp may wait there in the morning
(`Trial/Power/RampModel.lean`), does it matter which one? For one morning alone it does not: the
lack of long-term power of the two persons is the same (`Street.turns_same`). It matters as soon as
there is a tomorrow, because what a person can do tomorrow multiplies what he or she can do today.

* `Street.playOn`: one morning after which each person can still do things that are worth `next h`.
  `Street.V_placed_on` gives the count of each person after the choice of the robots:
  `4 + (13 + 2) * next` with the parcel and `4 + 13 * next` without it, in the numbers of `corner`.
* **`Street.poorer_first`**: the lack of both together is smaller if the parcel goes to the person
  who will have *less* from tomorrow on.
* `Street.ahead`: what each person has, looking ahead over `n` mornings, if the robots keep to an
  arrangement for each morning. `Street.ahead_fixed` and `Street.ahead_turns` compute it for a fixed
  arrangement and for turns.
* **`Street.turns_better`**: for two or more mornings, taking turns leaves less lack than any fixed
  arrangement.
* **`Street.turns_fit`**, **`Street.fixed_unfit`**: turns fit the metric. Given that the robots will
  take turns from tomorrow on, the one whose turn it is should go today. A fixed arrangement does
  not fit: given that it is kept from tomorrow on, the *other* robot should go today.

These results are about the lack of power at the moment after the choice.
`Trial/Power/RampTurnsLevel.lean` has them for the lack added up over all mornings, which is what
the metric of the published note adds up, and as an "if and only if".

All this holds for `ξ ≥ ζ` and on mornings on which one robot alone does not make Ada late. `ξ ≥ ζ`
says how much inequality between persons counts; the metric itself does not need a rule about
fairness for this result. The persons do not discount here, as in the other files on the ramp.
-/

namespace SafeAgents

open Hierarchy Constrained Finset OpenHier

namespace Ramp

/-! ### Numbers -/

/-- Two numbers with a smaller sum, both above the least one of a first pair, have a smaller sum of
powers.

* `θ`, `hθ`: the exponent, at least 1
* `a`, `b`, `ha`: the first pair; its numbers are not negative
* `c`, `d`, `hc`, `hd`: the second pair; both numbers are at least `a`
* `h`: the second pair has the smaller sum

The result is a strict inequality. -/
theorem spread_lt {θ a b c d : ℝ} (hθ : 1 ≤ θ) (ha : 0 ≤ a) (hc : a ≤ c) (hd : a ≤ d)
    (h : c + d < a + b) : c ^ θ + d ^ θ < a ^ θ + b ^ θ := by
  have hb : 0 ≤ c + d - a := by linarith
  have h1 : (c + d - a) ^ θ < b ^ θ := Real.rpow_lt_rpow hb (by linarith) (by linarith)
  refine lt_of_le_of_lt ?_ (add_lt_add_of_le_of_lt le_rfl h1)
  by_cases h2 : a = c + d - a
  · have h3 : c = a := by linarith
    have h4 : d = a := by linarith
    rw [h3, h4]
    simp
  · have h3 : 0 < c + d - a - a := by
      have : a ≤ c + d - a := by linarith
      exact sub_pos.2 (lt_of_le_of_ne this h2)
    have key : ∀ y, a ≤ y → y ≤ c + d - a → y ^ θ ≤
        (c + d - a - y) / (c + d - a - a) * a ^ θ + (y - a) / (c + d - a - a) * (c + d - a) ^ θ :=
      fun y h4 h5 => by
      have h6 := (convexOn_rpow hθ).2 (Set.mem_Ici.2 ha) (Set.mem_Ici.2 hb)
        (div_nonneg (sub_nonneg.2 h5) h3.le) (div_nonneg (sub_nonneg.2 h4) h3.le)
        (by rw [← add_div, div_eq_one_iff_eq h3.ne']; ring)
      simp only [smul_eq_mul] at h6
      refine le_trans (le_of_eq ?_) h6
      congr 1
      field_simp
      ring
    have h4 := key c hc (by linarith)
    have h5 := key d hd (by linarith)
    refine (add_le_add h4 h5).trans (le_of_eq ?_)
    field_simp
    ring

/-- One more morning: the step for the comparison of turns with a fixed arrangement, in plain
numbers.

* `S`, `hS`: the number of errands of a day without a parcel, at least 2
* `A`, `B`: the counts from tomorrow on with a fixed arrangement: with and without the parcels
  (implicit)
* `C`, `D`: the counts from tomorrow on with turns: of the person whose turn is tomorrow, and of the
  other one (implicit)
* `hB`: the least count is not too small
* `h1`, `h2`, `h4`: the counts with turns lie between the ones with a fixed arrangement
* `h5`: the sum of the inverse counts is not greater with turns

The result is a strict inequality. -/
theorem turn_step {S A B C D : ℝ} (hS : 2 ≤ S) (hB : 5 + S ≤ B) (h1 : B ≤ D) (h2 : B < C)
    (h4 : D ≤ A) (h5 : C⁻¹ + D⁻¹ ≤ A⁻¹ + B⁻¹) :
    (5 + (S + 2) * D)⁻¹ + (5 + S * C)⁻¹ < (5 + (S + 2) * A)⁻¹ + (5 + S * B)⁻¹ := by
  have hB0 : 0 < B := by linarith
  have hD0 : 0 < D := by linarith
  have hC0 : 0 < C := by linarith
  have hA0 : 0 < A := by linarith
  have hT : 0 < S + 2 := by linarith
  have e1 : (5 + (S + 2) * D)⁻¹ - (5 + (S + 2) * A)⁻¹ ≤ (D⁻¹ - A⁻¹) / (S + 2) := by
    rw [inv_sub_inv (by positivity) (by positivity), inv_sub_inv hD0.ne' hA0.ne', div_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 h4) (add_pos hD0 hA0).le, mul_pos hD0 hA0,
      mul_nonneg (sub_nonneg.2 h4) (mul_nonneg hT.le (add_pos hD0 hA0).le),
      mul_nonneg (sub_nonneg.2 h4) hT.le, sub_nonneg.2 h4]
  have e2 : (B⁻¹ - C⁻¹) / (S + 2) < (5 + S * B)⁻¹ - (5 + S * C)⁻¹ := by
    rw [inv_sub_inv hB0.ne' hC0.ne', inv_sub_inv (by positivity) (by positivity), div_div,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have h6 : (5 + S * B) * (5 + S * C) < S * (S + 2) * (B * C) := by
      nlinarith [mul_pos hB0 hC0, mul_nonneg (sub_nonneg.2 hB) hC0.le,
        mul_nonneg (sub_nonneg.2 hS) (mul_pos hB0 hC0).le]
    have h7 : 0 < C - B := by linarith
    nlinarith [mul_lt_mul_of_pos_left h6 h7]
  have h6 : (D⁻¹ - A⁻¹) / (S + 2) ≤ (B⁻¹ - C⁻¹) / (S + 2) :=
    div_le_div_of_nonneg_right (by linarith) hT.le
  linarith

/-- The counts of two persons over `n` mornings with a fixed arrangement: of the one who always gets
a parcel, and of the other one.

* `S`: the number of errands of a day without a parcel
* the other argument: the number of mornings

The result is a pair of numbers. -/
noncomputable def fixedTwo (S : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 => (5 + (S + 2) * (fixedTwo S n).1, 5 + S * (fixedTwo S n).2)

/-- The counts of two persons over `n` mornings if they take turns: of the one whose turn comes
first, and of the other one.

* `S`: the number of errands of a day without a parcel
* the other argument: the number of mornings

The result is a pair of numbers. -/
noncomputable def turnsTwo (S : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | n + 1 => (5 + (S + 2) * (turnsTwo S n).2, 5 + S * (turnsTwo S n).1)

/-- With turns, both counts lie between the two counts for a fixed arrangement.

* `S`, `hS`: the number of errands of a day without a parcel, at least 2
* `n`: the number of mornings, less one

The result is six inequalities. -/
theorem turns_between {S : ℝ} (hS : 2 ≤ S) (n : ℕ) :
    5 + S ≤ (fixedTwo S (n + 1)).2 ∧ (fixedTwo S (n + 1)).2 ≤ (turnsTwo S (n + 1)).2 ∧
      (fixedTwo S (n + 1)).2 < (turnsTwo S (n + 1)).1 ∧
      (turnsTwo S (n + 1)).1 ≤ (fixedTwo S (n + 1)).1 ∧
      (turnsTwo S (n + 1)).2 ≤ (fixedTwo S (n + 1)).1 ∧
      ((turnsTwo S (n + 1)).1)⁻¹ + ((turnsTwo S (n + 1)).2)⁻¹ ≤
        ((fixedTwo S (n + 1)).1)⁻¹ + ((fixedTwo S (n + 1)).2)⁻¹ := by
  induction n with
  | zero =>
    simp only [fixedTwo, turnsTwo, mul_one]
    refine ⟨le_rfl, le_rfl, by linarith, le_rfl, by linarith, le_rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    have hs := turn_step hS h1 h2 h3 h5 h6
    rw [fixedTwo, turnsTwo]
    refine ⟨?_, ?_, ?_, ?_, ?_, hs.le⟩ <;> dsimp only <;> nlinarith

/-- The person whose turn comes first has the greater count.

* `S`, `hS`: the number of errands of a day without a parcel, at least 2
* `n`: the number of mornings, less one

The result is a strict inequality. -/
theorem turns_order {S : ℝ} (hS : 2 ≤ S) (n : ℕ) :
    (turnsTwo S (n + 1)).2 < (turnsTwo S (n + 1)).1 := by
  have key : ∀ n, 1 ≤ (turnsTwo S n).2 ∧ (turnsTwo S n).2 ≤ (turnsTwo S n).1 ∧
      S * (turnsTwo S n).1 < (S + 2) * (turnsTwo S n).2 := fun n => by
    induction n with
    | zero => simp [turnsTwo]
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [turnsTwo]
      dsimp only
      refine ⟨by nlinarith, by linarith, ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith : (0:ℝ) ≤ S)
        (by linarith : (0:ℝ) ≤ S + 2))]
  have h4 := (key n).2.2
  rw [turnsTwo]
  dsimp only
  linarith

/-- With turns the sum of the inverse counts is smaller, for two or more mornings.

* `S`, `hS`: the number of errands of a day without a parcel, at least 2
* `n`: the number of mornings, less two

The result is a strict inequality. -/
theorem turns_inv {S : ℝ} (hS : 2 ≤ S) (n : ℕ) :
    ((turnsTwo S (n + 2)).1)⁻¹ + ((turnsTwo S (n + 2)).2)⁻¹ <
      ((fixedTwo S (n + 2)).1)⁻¹ + ((fixedTwo S (n + 2)).2)⁻¹ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := turns_between hS n
  exact turn_step hS h1 h2 h3 h5 h6

/-- The lack of two persons is smaller if the sum of the inverse counts is smaller and no count is
above the greatest one, for `ξ ≥ ζ`.

* `a`, `b`, `c`, `d`: as in `spread_lt`
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `ha`, `hb`: the counts of the two persons in the first case, positive
* `hc`, `hd`: the counts of the two persons in the second case, positive
* `hca`, `hda`: neither is above `a`
* `h`: the second case has the smaller sum of inverse counts

The result is a strict inequality. -/
theorem low2_spread {P : MetricPar} (hP : Fits P) (hξ : P.ζ ≤ P.ξ) {a b c d : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hca : c ≤ a) (hda : d ≤ a)
    (h : c⁻¹ + d⁻¹ < a⁻¹ + b⁻¹) : low2 P c d < low2 P a b := by
  have h1 : ∀ x : ℝ, 0 < x → x ^ (-(P.ξ / P.ζ)) = x⁻¹ ^ (P.ξ / P.ζ) := fun x hx => by
    rw [Real.rpow_neg hx.le, Real.inv_rpow hx.le]
  unfold low2
  rw [h1 a ha, h1 b hb, h1 c hc, h1 d hd]
  have h2 := spread_lt ((one_le_div hP.ζ_pos).2 hξ) (inv_pos.2 ha).le (inv_anti₀ hc hca)
    (inv_anti₀ hd hda) h
  exact Real.rpow_lt_rpow (add_nonneg (Real.rpow_nonneg (inv_pos.2 hc).le _)
    (Real.rpow_nonneg (inv_pos.2 hd).le _)) h2 (div_pos hP.η_pos hP.ξ_pos)

namespace Street

variable {g : Street} {P : MetricPar} {next : Who → ℝ}

/-! ### One morning, with more mornings to come -/

variable (g) in
/-- What a person can still do at the end of a morning: each thing that he or she can do today leads
to a tomorrow in which `next h` can be done.

* `g`: the street
* `next`: what each person can do from tomorrow on
* `h`: the person
* the other argument: the last situation of the morning

The result is a number. -/
noncomputable def edgeOn (next : Who → ℝ) (h : Who) : Sit Lev LevSt → ℝ
  | ⟨.day, .noon m p⟩ :: _ => 1 + g.things h m (h.of p) * next h
  | _ => 1

variable (g) in
/-- **One morning with more mornings to come**: the play of `Street.play`, with the worth `next` of
tomorrow at its end.

* `g`: the street
* `P`: the parameters of the metric
* `next`: what each person can do from tomorrow on

The result is the hierarchy of models of one morning. -/
noncomputable def playOn (P : MetricPar) (next : Who → ℝ) :
    OpenHier Who ℕ (Bool → Bool) Lev LevSt :=
  { g.play true true P 0 with edgeV := g.edgeOn next }

/-- A morning with more mornings to come is a lawful hierarchy.

* `g`: the street (implicit)
* `P`: the parameters of the metric
* `next`: what each person can do from tomorrow on

The result says that the hierarchy is lawful. -/
theorem playOn_ok (P : MetricPar) (next : Who → ℝ) : (g.playOn P next).Ok where
  hand := (g.play_ok true true P 0).hand
  way := (g.play_ok true true P 0).way
  act := (g.play_ok true true P 0).act
  menu := (g.play_ok true true P 0).menu

/-- Where nobody chooses, the count of a person is 1 plus the sum of the counts after each of his or
her ways to go on.

* `g`: the street (implicit)
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `hP`: the parameters of the metric fit the story
* `i`, `x`, `up`: a model, its state, and the situations of the coarser models (implicit)
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `o`: the person
* `hs`: the robots move there

The result is an equation. -/
theorem V_step_on (hP : Fits P) {i : Lev} {x : LevSt i} {up : Sit Lev LevSt}
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true true P 0).Laws p) (o : Who)
    (hs : (g.play true true P 0).Moves (⟨i, x⟩ :: up)) :
    (g.playOn P next).V p o (⟨i, x⟩ :: up) =
      1 + ∑ y ∈ ((g.tree true true).model i).ways o x, (g.playOn P next).V p o (⟨i, y.2⟩ :: up) :=
          by
  refine (OpenHier.V_move (N := g.playOn P next) (playOn_ok P next) p o hs.1 hs.2).trans
    (congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_))
  have h1 : ∑ a ∈ (g.play true true P 0).base.menuAt (⟨i, x⟩ :: up), p (⟨i, x⟩ :: up) a *
      Meas.expect (((g.tree true true).model i).aimLaw o x y) (expFactor P.ωH) =
        Meas.expect (((g.tree true true).model i).aimLaw o x y) (expFactor P.ωH) :=
    OpenHier.meanAct_const (hp _ hs) _
  have h2 := wayTerm_eq (g := g) true true P.ζ i o x y
  rw [WayModel.wayTerm] at h2
  have h3 : termReal P.ζ (((g.tree true true).model i).wayW o y / P.p₀)
      (∑ a ∈ (g.play true true P 0).base.menuAt (⟨i, x⟩ :: up), p (⟨i, x⟩ :: up) a *
        Meas.expect (((g.tree true true).model i).aimLaw o x y) (expFactor P.ωH)) = 1 := by
    rw [h1, hP.unit, hP.patient]
    exact h2
  exact (congrArg (· * _) h3).trans (one_mul _)

/-- **The count of a person after the choice of the robots**, if Ada is in time for certain: one for
each of the four waypoints of the morning, and for each errand of the day all that can be done from
tomorrow on.

* `g`: the street (implicit)
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `hP`: the parameters of the metric fit the story
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `o`: the person
* `x`: how far Ada is from the ramp (implicit)
* `m`, `hm`: which robots wait on the ramp; Ada is in time for certain

The result is an equation. -/
theorem V_placed_on (hP : Fits P) {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play true true P 0).Laws p) (o : Who) {x : ℝ} {m : Bool × Bool}
    (hm : g.chance true x m = 1) :
    (g.playOn P next).V p o (placed true x m) =
      4 + ((g.town + g.quarter : ℕ) + 2 * ((o.of m).toNat : ℝ)) * next o := by
  have hN := playOn_ok (g := g) P next
  have h1 : ∀ q, (g.playOn P next).V p o [⟨.day, .noon m q⟩] =
      1 + g.things o m (o.of q) * next o := fun q =>
    OpenHier.V_edge (N := g.playOn P next) p o (s := [⟨.day, .noon m q⟩]) rfl rfl
  have h2 : ∀ q jy, (g.playOn P next).V p o [⟨.way, .done m q⟩, jy] =
      1 + g.things o m (o.of q) * next o := fun q jy =>
    (OpenHier.V_hand hN p o (hand_done true true m q jy)).trans
      ((Meas.expect_map _ _ _).trans ((Meas.expect_pure _ _).trans (h1 q)))
  have h3 : ∀ jy t b, (g.playOn P next).V p o [⟨.way, .stop m t b⟩, jy] =
      1 + ∑ z ∈ reach o b, (1 + g.things o m z * next o) := fun jy t b => by
    refine (V_step_on hP hp o ((quiet_stop true true m t b).moves [jy])).trans
      (congrArg (1 + ·) ((Finset.sum_map _ _ _).trans ?_))
    exact Finset.sum_congr rfl fun z _ => (h2 _ jy).trans (by rw [of_aim])
  refine (V_step_on hP hp o
    ((quiet_ramp true true m x).moves [⟨.way, .start⟩, ⟨.day, .dawn⟩])).trans
    ?_
  refine (congrArg (1 + ·) ((Finset.sum_singleton _ _).trans
    ((OpenHier.V_hand hN p o (hand_across true true m _ _ _)).trans
      ((Meas.expect_map _ _ _).trans ((Meas.expect_map _ _ _).trans
        (expect_busLaw _ _)))))).trans ?_
  have h4 : g.inTime (g.arrive m x) = 1 := hm
  rw [h3, h3, h4]
  have h5 : reach o true = univ := by cases o <;> rfl
  rw [h5, Fintype.sum_bool]
  simp only [things]
  push_cast
  simp
  ring

/-- Before the choice there is one waypoint more, and the persons expect what the robots usually do
(`g.habit`).

* `g`, `P`, `next`, `hP`, `p`, `hp`, `o`, `x`: as in `V_placed_on`

The result is an equation. -/
theorem V_before_on (hP : Fits P) {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play true true P 0).Laws p) (o : Who) (x : ℝ) :
    (g.playOn P next).V p o (before true x) =
      1 + (g.playOn P next).V p o (placed true x g.habit) :=
  (V_step_on hP hp o (before_moves true P 0 x)).trans
    (congrArg (1 + ·) (Finset.sum_singleton _ _))

/-! ### Who should have the ramp this morning -/

/-- Which robots wait on the ramp if only the robot `who` does.

* `who`: the robot that waits on the ramp

The result says for each robot whether it waits on the ramp. -/
def turn (who : Bool) : Bool × Bool := pair fun i => decide (i = who)

/-- Whose parcel comes in time if only the robot `who` waits on the ramp.

* `who`: the robot that waits on the ramp
* `i`: the robot of the person who is asked about

The result is an equation. -/
theorem of_turn (who i : Bool) : (owner i).of (turn who) = decide (i = who) := of_pair _ _

/-- The lack of both persons does not depend on the order in which they are named.

* `P`: the parameters of the metric
* `f`: the count of each person
* `i`: the robot whose owner is named first

The result is an equation. -/
theorem low2_owner (P : MetricPar) (f : Who → ℝ) (i : Bool) :
    low2 P (f .ada) (f .ben) = low2 P (f (owner i)) (f (owner !i)) := by
  cases i
  · rfl
  · exact congrArg (· ^ (P.η / P.ξ)) (add_comm _ _)

/-- **The parcel should go to the person who will have less from tomorrow on.** Then the lack of
both persons together is smaller.

* `g`: the street (implicit)
* `P`: the parameters of the metric (implicit)
* `next`: what each person can do from tomorrow on (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hS`: a day has enough errands
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `x`: how far Ada is from the ramp (implicit)
* `hfree`: with one robot on the ramp Ada is in time for certain
* `i`, `h`: the robot of the person who will have less from tomorrow on
* `h1`: this person can still do something tomorrow

The result is a strict inequality. -/
theorem poorer_first (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 4 ≤ g.town + g.quarter)
    {p : Sit Lev LevSt → (Bool → Bool) → ℝ} (hp : (g.play true true P 0).Laws p) {x : ℝ}
    (hfree : ∀ w, g.chance true x (turn w) = 1) {i : Bool} (h1 : 1 ≤ next (owner i))
    (h : next (owner i) < next (owner !i)) :
    low2 P ((g.playOn P next).V p .ada (placed true x (turn i)))
        ((g.playOn P next).V p .ben (placed true x (turn i))) <
      low2 P ((g.playOn P next).V p .ada (placed true x (turn !i)))
        ((g.playOn P next).V p .ben (placed true x (turn !i))) := by
  have hS' : (4 : ℝ) ≤ (g.town + g.quarter : ℕ) := by exact_mod_cast hS
  rw [low2_owner P (fun o => (g.playOn P next).V p o (placed true x (turn i))) i,
    low2_owner P (fun o => (g.playOn P next).V p o (placed true x (turn !i))) (!i)]
  simp only [V_placed_on hP hp _ (hfree _), of_turn, Bool.not_not]
  generalize ((g.town + g.quarter : ℕ) : ℝ) = S at hS'
  generalize next (owner i) = B at h1 h
  generalize next (owner !i) = A at h
  have e1 : ((decide True).toNat : ℝ) = 1 := by simp
  have e2 : ((decide ((!i) = i)).toNat : ℝ) = 0 := by cases i <;> simp
  have e4 : ((decide (i = !i)).toNat : ℝ) = 0 := by cases i <;> simp
  rw [e1, e2, e4, mul_one, mul_zero, add_zero]
  have hB : 0 < B := by linarith
  have hA : 0 < A := by linarith
  have hS0 : 0 < S := by linarith
  refine low2_spread hP hξ (by positivity) (by positivity) (by positivity) (by positivity)
    (by nlinarith) (by nlinarith) ?_
  have h2 : (4 + (S + 2) * B)⁻¹ - (4 + (S + 2) * A)⁻¹ < (4 + S * B)⁻¹ - (4 + S * A)⁻¹ := by
    rw [inv_sub_inv (by positivity) (by positivity), inv_sub_inv (by positivity) (by positivity),
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have h3 : 1 < A * B := by nlinarith
    have h4 : 0 < A - B := by linarith
    have h6 : 24 ≤ S * (S + 2) := by nlinarith
    have h5 : 16 < S * (S + 2) * (A * B) := by
      linarith [mul_lt_mul_of_pos_left h3 (by linarith : 0 < S * (S + 2))]
    nlinarith [mul_pos h4 (sub_pos.2 h5)]
  linarith

/-! ### Several mornings ahead -/

variable (g) in
/-- What a person can do over the next `n` mornings, from the morning number `k` on, if on the
morning `k` only the robot `who k` waits on the ramp and everybody knows this.

* `g`: the street
* `P`: the parameters of the metric
* `x`: how far Ada is from the ramp on each morning
* `who`: which robot may wait on the ramp on each morning
* the other arguments: the number of mornings, the number of the first one, and the person

The result is a number. -/
noncomputable def ahead (P : MetricPar) (x : ℕ → ℝ) (who : ℕ → Bool) : ℕ → ℕ → Who → ℝ
  | 0, _, _ => 1
  | n + 1, k, h => (playOn { g with habit := turn (who k) } P (ahead P x who n (k + 1))).V
      (keepTo (only (who k))) h (before true (x k))

/-- One morning more: five waypoints, and for each errand of the day what can be done from tomorrow
on. The parcel gives two errands more.

* `g`: the street (implicit)
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `x`: how far Ada is from the ramp on each morning (implicit)
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `who`: which robot may wait on the ramp on each morning
* `n`, `k`, `i`: the number of the later mornings, the number of this morning, and the robot of the
  person

The result is an equation. -/
theorem ahead_step (hP : Fits P) {x : ℕ → ℝ} (hfree : ∀ k w, g.chance true (x k) (turn w) = 1)
    (who : ℕ → Bool) (n k : ℕ) (i : Bool) : g.ahead P x who (n + 1) k (owner i) =
      5 + ((g.town + g.quarter : ℕ) + if i = who k then 2 else 0) *
        g.ahead P x who n (k + 1) (owner i) := by
  have hl : (play { g with habit := turn (who k) } true true P 0).Laws (keepTo (only (who k))) :=
    keepTo_laws fun s hs => by
      cases s with
      | nil => exact absurd hs.2 (by simp [atEdge])
      | cons ix up =>
        exact Fintype.mem_piFinset.2 fun i =>
          only_menu (g := { g with habit := turn (who k) }) true P 0 0 0
            (fun _ => ⟨0, 0, fun _ => 0, 0, 0⟩) (who k) (ix :: up) hs i
  rw [ahead, V_before_on hP hl, V_placed_on hP hl (owner i) (hfree k (who k)), of_turn]
  by_cases h : i = who k <;> simp [h] <;> ring

/-- The counts for a fixed arrangement.

* `g`, `P`, `hP`, `x`, `hfree`, `who`, `n`, `k`: as in `ahead_step`
* `w`, `hw`: with `who` it is always the robot `w`

The result is two equations. -/
theorem ahead_fixed (hP : Fits P) {x : ℕ → ℝ} (hfree : ∀ k w, g.chance true (x k) (turn w) = 1)
    {who : ℕ → Bool} {w : Bool} (hw : ∀ k, who k = w) (n : ℕ) : ∀ k,
      g.ahead P x who n k (owner w) = (fixedTwo (g.town + g.quarter : ℕ) n).1 ∧
      g.ahead P x who n k (owner !w) = (fixedTwo (g.town + g.quarter : ℕ) n).2 := by
  induction n with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ n ih =>
    intro k
    rw [ahead_step hP hfree, ahead_step hP hfree, (ih _).1, (ih _).2, hw k]
    constructor
    · simp [fixedTwo]
    · cases w <;> simp [fixedTwo]

/-- The counts for turns.

* `g`, `P`, `hP`, `x`, `hfree`, `who`, `n`, `k`: as in `ahead_step`
* `hw`: with `who` the robots take turns

The result is two equations. -/
theorem ahead_turns (hP : Fits P) {x : ℕ → ℝ} (hfree : ∀ k w, g.chance true (x k) (turn w) = 1)
    {who : ℕ → Bool} (hw : ∀ k, who (k + 1) = !who k) (n : ℕ) : ∀ k,
      g.ahead P x who n k (owner (who k)) = (turnsTwo (g.town + g.quarter : ℕ) n).1 ∧
      g.ahead P x who n k (owner !who k) = (turnsTwo (g.town + g.quarter : ℕ) n).2 := by
  induction n with
  | zero => exact fun _ => ⟨rfl, rfl⟩
  | succ n ih =>
    intro k
    have h1 := ih (k + 1)
    rw [hw k, Bool.not_not] at h1
    rw [ahead_step hP hfree, ahead_step hP hfree, h1.1, h1.2]
    constructor
    · simp [turnsTwo]
    · cases who k <;> simp [turnsTwo]

/-- **Taking turns is better than any fixed arrangement**: for two or more mornings it leaves less
lack of long-term power.

* `g`: the street (implicit)
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hS`: a day has enough errands
* `x`: how far Ada is from the ramp on each morning (implicit)
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `who`: which robot may wait on the ramp on each morning (implicit)
* `who'`, `w`, `hw'`: the other arrangement, which is fixed: always the robot `w`
* `hw`: with `who` the robots take turns
* `n`, `hn`: the number of mornings, at least two
* `k`: the number of the first morning

The result is a strict inequality. -/
theorem turns_better (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 2 ≤ g.town + g.quarter) {x : ℕ → ℝ}
    (hfree : ∀ k w, g.chance true (x k) (turn w) = 1) {who who' : ℕ → Bool}
    (hw : ∀ k, who (k + 1) = !who k) {w : Bool} (hw' : ∀ k, who' k = w) {n : ℕ} (hn : 2 ≤ n)
    (k : ℕ) :
    low2 P (g.ahead P x who n k .ada) (g.ahead P x who n k .ben) <
      low2 P (g.ahead P x who' n k .ada) (g.ahead P x who' n k .ben) := by
  have hS' : (2 : ℝ) ≤ (g.town + g.quarter : ℕ) := by exact_mod_cast hS
  rw [low2_owner P _ (who k), low2_owner P (g.ahead P x who' n k) w,
    (ahead_turns hP hfree hw n k).1, (ahead_turns hP hfree hw n k).2,
    (ahead_fixed hP hfree hw' n k).1, (ahead_fixed hP hfree hw' n k).2]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := turns_between hS' (n + 1)
  exact low2_spread hP hξ (by linarith) (by linarith) (by linarith) (by linarith) h4 h5
    (turns_inv hS' n)

/-- For one morning alone it does not matter which robot waits on the ramp.

* `g`, `P`, `hP`, `x`, `hfree`, `who`, `who'`, `k`: as in `turns_better`

The result is an equation. -/
theorem turns_same (hP : Fits P) {x : ℕ → ℝ} (hfree : ∀ k w, g.chance true (x k) (turn w) = 1)
    (who who' : ℕ → Bool) (k : ℕ) :
    low2 P (g.ahead P x who 1 k .ada) (g.ahead P x who 1 k .ben) =
      low2 P (g.ahead P x who' 1 k .ada) (g.ahead P x who' 1 k .ben) := by
  rw [low2_owner P _ (who k), low2_owner P (g.ahead P x who' 1 k) (who' k), ahead_step hP hfree,
    ahead_step hP hfree, ahead_step hP hfree, ahead_step hP hfree]
  cases who k <;> cases who' k <;> simp [ahead]

/-- **A fixed arrangement does not fit the metric.** Suppose it is kept from tomorrow on. Then it
would be better today if the other robot waited on the ramp.

* `g`: the street (implicit)
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hS`: a day has enough errands
* `x`: how far Ada is from the ramp on each morning (implicit)
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `who`: which robot may wait on the ramp on each morning (implicit)
* `w`, `hw`: with `who` it is always the robot `w`
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `n`, `hn`: the number of the later mornings, at least one
* `k`: the number of this morning

The result is a strict inequality. -/
theorem fixed_unfit (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 4 ≤ g.town + g.quarter) {x : ℕ → ℝ}
    (hfree : ∀ k w, g.chance true (x k) (turn w) = 1) {who : ℕ → Bool} {w : Bool}
    (hw : ∀ k, who k = w) {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play true true P 0).Laws p) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    low2 P ((g.playOn P (g.ahead P x who n (k + 1))).V p .ada (placed true (x k) (turn !w)))
        ((g.playOn P (g.ahead P x who n (k + 1))).V p .ben (placed true (x k) (turn !w))) <
      low2 P ((g.playOn P (g.ahead P x who n (k + 1))).V p .ada (placed true (x k) (turn w)))
        ((g.playOn P (g.ahead P x who n (k + 1))).V p .ben (placed true (x k) (turn w))) := by
  have hS' : (2 : ℝ) ≤ (g.town + g.quarter : ℕ) := by exact_mod_cast (by omega : 2 ≤ _)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := turns_between hS' n
  obtain ⟨e1, e2⟩ := ahead_fixed hP hfree hw (n + 1) (k + 1)
  have h6 := poorer_first (next := g.ahead P x who (n + 1) (k + 1)) hP hξ hS hp (hfree k)
    (i := !w) (by rw [e2]; linarith) (by rw [Bool.not_not, e1, e2]; linarith)
  rwa [Bool.not_not] at h6

/-- **Turns fit the metric.** Suppose the robots take turns from tomorrow on. Then it is better
today if the robot whose turn it is waits on the ramp.

* `g`: the street (implicit)
* `P`: the parameters of the metric (implicit)
* `hP`: the parameters of the metric fit the story
* `hξ`: the exponent for inequality between persons is at least the one for chances
* `hS`: a day has enough errands
* `x`: how far Ada is from the ramp on each morning (implicit)
* `hfree`: on every morning Ada is in time for certain with one robot on the ramp
* `who`: which robot may wait on the ramp on each morning (implicit)
* `hw`: with `who` the robots take turns
* `p`, `hp`: what the robots do; it does not matter, as long as they choose by lotteries over their
  menus
* `n`, `hn`: the number of the later mornings, at least one
* `k`: the number of this morning

The result is a strict inequality. -/
theorem turns_fit (hP : Fits P) (hξ : P.ζ ≤ P.ξ) (hS : 4 ≤ g.town + g.quarter) {x : ℕ → ℝ}
    (hfree : ∀ k w, g.chance true (x k) (turn w) = 1) {who : ℕ → Bool}
    (hw : ∀ k, who (k + 1) = !who k) {p : Sit Lev LevSt → (Bool → Bool) → ℝ}
    (hp : (g.play true true P 0).Laws p) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    low2 P ((g.playOn P (g.ahead P x who n (k + 1))).V p .ada (placed true (x k) (turn (who k))))
        ((g.playOn P (g.ahead P x who n (k + 1))).V p .ben (placed true (x k) (turn (who k)))) <
      low2 P ((g.playOn P (g.ahead P x who n (k + 1))).V p .ada
          (placed true (x k) (turn !who k)))
        ((g.playOn P (g.ahead P x who n (k + 1))).V p .ben (placed true (x k) (turn !who k))) := by
  have hS' : (2 : ℝ) ≤ (g.town + g.quarter : ℕ) := by exact_mod_cast (by omega : 2 ≤ _)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨h1, h2, -⟩ := turns_between hS' n
  obtain ⟨e1, e2⟩ := ahead_turns hP hfree hw (n + 1) (k + 1)
  rw [hw k] at e1 e2
  rw [Bool.not_not] at e2
  refine poorer_first (next := g.ahead P x who (n + 1) (k + 1)) hP hξ hS hp (hfree k)
    (i := who k) (by rw [e2]; linarith) ?_
  rw [e1, e2]
  exact turns_order hS' n

end Street

end Ramp

end SafeAgents
