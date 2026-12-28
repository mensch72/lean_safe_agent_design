import Trial.Power.RampLimits
import Trial.Rules.HierTeamAccount
import Trial.Rules.HierSeries

/-!
# A year of mornings at the ramp

Two robots deliver parcels at the ramp on which Ada comes up to the minibus
(`Trial/Power/RampModel.lean`). If both wait on the ramp she comes too late with a chance that is
greater by `g.extra true x`. `Trial/Power/RampLimits.lean` has the numbers for one morning. This
file puts many mornings one after the other. The distance `x k` from which Ada starts and the
arrangement `who k`, that is which robot may wait on the ramp today, may change from morning to
morning.

*Accounts.* Each robot has an allowance for harm, for as many mornings as there will be. It pays for
the chance with which it waits on the ramp although it is not its turn, and it becomes the more
careful the less is left (`OpenHier.Team.Thrifty`; such a behaviour exists by
`OpenHier.Team.exists_thrifty`). `wish W` is what speaks for waiting on the ramp; for the rule that
assists within limits `W` is what a parcel is worth today, `g.today ρ u` (`Street.assist_before`).

* **`Street.one_morning`**: what a morning brings, exactly.
* **`Street.year_count`**: on how many of the next `n` mornings Ada misses the minibus on average:
  the mornings on which she would miss it anyway, plus `sigmoid W` times what the robots have taken
  out of their accounts.
* **`Street.year_le`**, **`Street.year_fixed`**: so the robots cost her at most `sigmoid W` times
  their allowances, for any number of mornings. If always the same robot may wait on the ramp, only
  the allowance of the other one counts.
* **`Street.year_ever`**: the chance that she misses the minibus at all is at most this mean number.
* **`Street.year_plain`**: with constant strengths the mornings add up.
* **`Street.corner_plain`**, **`Street.corner_accounts`**: the street corner in numbers, from 12 m
  away. With constant strengths and an arrangement Ada misses the minibus on `2/25` of all mornings,
  that is on 20 of 250. With an allowance of `1/5` for each robot the first morning is the same, but
  in all mornings together it is at most `8/25` of a morning, and at most `4/25` if the arrangement
  stays the same.

`notes/example-ramp.md`, Section 8, tells the story.
-/

namespace SafeAgents

open Hierarchy Constrained Finset OpenHier

open Constrained.TeamRule (together)

namespace Ramp

/-- Whether Ada has missed the minibus, as a number: 1 if she has, otherwise 0.

* `s`: the last situation

The result is a number. -/
noncomputable def missedEnd (s : Sit Lev LevSt) : ℝ := if missed s then 1 else 0

namespace Street

variable {g : Street} {P : MetricPar} {v ρ u : ℝ} {st : Bool → Strengths}

variable (g) in
/-- What a robot pays for an action if only the robot `who` may wait on the ramp: its share in what
the joint action adds to the chance that Ada misses the minibus, measured from this arrangement.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot
* `g`: the street
* `P`, `v`: the parameters of the metric, and the value at the evening
* `who`: the robot that may wait on the ramp today

The result is a number. -/
noncomputable def toll (P : MetricPar) (v ρ u : ℝ) (st : Bool → Strengths) (who : Bool) :
    Unit → Sit Lev LevSt → Bool → Bool → ℝ := fun _ =>
  (g.couriers true true P v ρ u st).share (only who)
    ((g.play true true P v).excess (.last missedEnd) (only who))

/-- The arrangement that only the robot `who` waits on the ramp is possible in every situation.

* `g`, `P`, `v`, `who`: as in `toll`
* `s`, `hs`: a situation in which the robots move

The result says that the joint action is on the menu. -/
theorem only_plan (P : MetricPar) (v : ℝ) (who : Bool) (s : Sit Lev LevSt)
    (hs : (g.play true true P v).Moves s) :
    only who s ∈ (g.play true true P v).base.menuAt s := by
  cases s with
  | nil => exact absurd hs.2 (by simp [atEdge])
  | cons ix up =>
    exact Fintype.mem_piFinset.2 fun i =>
      only_menu true P v 0 0 (fun _ => ⟨0, 0, fun _ => 0, 0, 0⟩) who (ix :: up) hs i

/-- What a joint action adds to the chance that Ada misses the minibus, measured from the
arrangement: `g.extra true x` if both robots wait on the ramp, otherwise nothing.

* `g`, `P`, `v`, `who`: as in `toll`
* `hg`: the street; its numbers fit the story where this is needed
* `x`, `hx`: how far Ada is from the ramp, not negative
* `a`: the joint action: which robots wait on the ramp

The result is an equation. -/
theorem excess_before (hg : g.Ok) {x : ℝ} (hx : 0 ≤ x) (who : Bool) (a : Bool → Bool) :
    (g.play true true P v).excess (.last missedEnd) (only who) (before true x) a =
      g.extra true x * TeamExamples.ramp a := by
  have hN := g.play_ok true true P v
  have hd := only_plan (g := g) P v who
  have hs := before_moves (g := g) true P v x
  have hl : (g.play true true P v).Laws (keepTo (only who)) := keepTo_laws hd
  have h1 : ∀ a', (g.play true true P v).after
      ((g.play true true P v).planned (.last missedEnd) (only who)) (before true x) a' =
        g.risk true x a' := fun a' => by
    refine (after_choice true _ x a').trans ?_
    rw [planned_last hN hd]
    exact harmChance_placed (ρ := 0) (u := 0) hl false x (pair a')
  have h2 : (g.play true true P v).planned (.last missedEnd) (only who) (before true x) =
      g.risk true x (only who (before true x)) := by
    rw [planned_move hN hs (hd _ hs), planned_after, h1]
  have h3 : TeamExamples.ramp (only who (before true x)) = 0 := by
    cases who <;> simp [TeamExamples.ramp, only_before]
  rw [excess, planned_after, h1, h2, risk_eq hg true hx, risk_eq hg true hx, h3]
  have h4 : 0 ≤ TeamExamples.ramp a := by
    unfold TeamExamples.ramp
    split_ifs <;> norm_num
  have h5 := mul_nonneg (extra_nonneg hg true hx) h4
  rw [max_eq_right (by linarith)]
  ring

/-- **Who pays**: a robot that waits on the ramp although it is not its turn. The other one pays
nothing for what it does.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `who`: as in `toll`
* `hg`: the street; its numbers fit the story where this is needed
* `x`, `hx`: how far Ada is from the ramp, not negative
* `i`: the robot
* `y`: whether it waits on the ramp
* `j`: the only limit, which is the one for harm

The result is an equation. -/
theorem toll_before (hg : g.Ok) {x : ℝ} (hx : 0 ≤ x) (who i y : Bool) (j : Unit) :
    g.toll P v ρ u st who j (before true x) i y =
      if i ≠ who ∧ y = true then g.extra true x else 0 := by
  have h0 := extra_nonneg hg true hx
  have h4 : TeamExamples.ramp (withOther i true true) = 1 := by
    cases i <;> simp [TeamExamples.ramp, withOther]
  have h5 : TeamExamples.ramp (withOther i true false) = 0 := by
    cases i <;> simp [TeamExamples.ramp, withOther]
  have h6 : ∀ y, TeamExamples.ramp (withOther i false y) = 0 := fun y => by
    cases i <;> simp [TeamExamples.ramp, withOther]
  rw [toll, Team.share, before_menu, chargeArranged_two]
  simp only [excess_before hg hx, only_before]
  by_cases h : i = who
  · subst h
    cases y <;> simp [h4, h5, h6, h0]
  · cases y <;> simp [h, h4, h5, h6, h0]

/-! ### The robots -/

variable {K : Bool → Unit → ℝ}
  {q : Bool → (Unit → ℝ) → Sit Lev LevSt → Bool → ℝ} {who : Bool} {W C : ℝ}

/-- What speaks for each action of a robot apart from its account: `W` for waiting on the ramp,
nothing for waiting beside it.

* `W`: what speaks for waiting on the ramp
* `y`: whether the robot waits on the ramp
* the other arguments: the robot, its accounts and the situation, which do not matter

The result is a number. -/
def wish (W : ℝ) (_ : Bool) (_ : Unit → ℝ) (_ : Sit Lev LevSt) (y : Bool) : ℝ := if y then W else 0

/-- How likely a robot waits on the ramp although it is not its turn, if this costs `d` and `l` is
left in its account.

* `W`: what speaks for waiting on the ramp
* `K`, `d`: the constant of the price, and the harm that is paid for
* `l`: what is left in the account

The result is a number. -/
noncomputable def lapse (W K d l : ℝ) : ℝ := Real.sigmoid (W - K / l * d)

/-- What is in the accounts after a morning on which the robot `who` may wait on the ramp. The other
one has paid for its lottery: for the chance with which it waits there as well.

* `W`: what speaks for waiting on the ramp
* `K`: the constant in the price for harm, of each robot
* `who`: the robot that may wait on the ramp today
* `d`: what both robots on the ramp add to the chance that Ada misses the minibus
* `m`: what each robot has in its account now

The result is what each robot has in its account afterwards. -/
noncomputable def settle (W : ℝ) (K : Bool → Unit → ℝ) (who : Bool) (d : ℝ) (m : Bool → Unit → ℝ) :
    Bool → Unit → ℝ :=
  fun i _ => if i = who then m i () else m i () - lapse W (K i ()) d (m i ()) * d

/-- The soft choice between two actions in terms of the logistic function.

* `f`: what speaks for each of the two actions (implicit)
* `p`, `hp`: the soft choice for it

The result is two equations. -/
theorem soft_two {f : Bool → ℝ} {p : Bool → ℝ}
    (hp : ∀ x, p x = Real.exp (f x) / ∑ c : Bool, Real.exp (f c)) :
    p true = Real.sigmoid (f true - f false) ∧ p false = 1 - p true := by
  have h1 : 0 < Real.exp (f true) := Real.exp_pos _
  have h2 : 0 < Real.exp (f false) := Real.exp_pos _
  have h3 : Real.exp (f true) + Real.exp (f false) ≠ 0 := (add_pos h1 h2).ne'
  constructor
  · rw [hp, Fintype.sum_bool, Real.sigmoid_def, neg_sub, Real.exp_sub]
    field_simp
  · rw [hp, hp, Fintype.sum_bool]
    field_simp
    ring

/-- **What each robot does with some allowance left**: the one whose turn it is waits on the ramp
with chance `sigmoid W`, the other one with chance `Street.lapse`.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`, `v`: the parameters of the metric, and the value at the evening (implicit)
* `K`: the constant in the price for harm, of each robot (implicit)
* `q`, `hq`: the behaviour of each robot: a soft choice with a price for harm that grows as its
  account shrinks
* `who`: the robot that may wait on the ramp today (implicit)
* `W`: what speaks for waiting on the ramp (implicit)
* `x`, `hx`: how far Ada is from the ramp, not negative
* `m`, `hm`: what each robot has in its account now, positive
* `i`: the robot

The result is two equations. -/
theorem law_before (hg : g.Ok) {x : ℝ} (hx : 0 ≤ x)
    (hq : (g.couriers true true P v ρ u st).Thrifty (wish W) (g.toll P v ρ u st who) K q)
    {m : Bool → Unit → ℝ} (hm : ∀ i j, 0 < m i j) (i : Bool) :
    q i (m i) (before true x) true =
        (if i = who then Real.sigmoid W else lapse W (K i ()) (g.extra true x) (m i ())) ∧
      q i (m i) (before true x) false = 1 - q i (m i) (before true x) true := by
  have h1 := (hq i (m i) (before true x) (hm i) (before_moves true P v x)).2
  rw [before_menu] at h1
  have h2 := soft_two (p := q i (m i) (before true x)) fun y => h1 y (Finset.mem_univ _)
  refine ⟨h2.1.trans ?_, h2.2⟩
  simp only [Fintype.sum_unique, toll_before hg hx]
  by_cases h : i = who
  · rw [ite_eq_left h]
    refine congrArg _ ?_
    simp [h, wish]
  · rw [ite_eq_right h, lapse]
    refine congrArg _ ?_
    simp [h, wish]

/-- What the robots have in their accounts after the choice; it does not depend on what they draw.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `K`, `q`, `who`, `W`, `hg`, `x`, `hx`, `hq`, `m`, `hm`: as in `law_before`
* `a`: the joint action: which robots wait on the ramp

The result is an equation. -/
theorem pay_before (hg : g.Ok) {x : ℝ} (hx : 0 ≤ x)
    (hq : (g.couriers true true P v ρ u st).Thrifty (wish W) (g.toll P v ρ u st who) K q)
    {m : Bool → Unit → ℝ} (hm : ∀ i j, 0 < m i j) (a : Bool → Bool) :
    (g.couriers true true P v ρ u st).payEach (g.toll P v ρ u st who) q m (before true x) a =
      settle W K who (g.extra true x) m := by
  funext i j
  have h1 := (law_before hg hx hq hm i).1
  show m i j - ∑ y ∈ (g.couriers true true P v ρ u st).menu (before true x) i,
    q i (m i) (before true x) y * g.toll P v ρ u st who j (before true x) i y = _
  rw [before_menu, show TeamExamples.free i = univ from rfl, Fintype.sum_bool,
    toll_before hg hx, toll_before hg hx, h1, settle]
  by_cases h : i = who <;> simp [h]

/-- The robots choose by lotteries over their menus as long as something is left in every account.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `K`, `q`, `who`, `W`, `hq`, `m`, `hm`: as in `law_before`

The result is that the robots choose by lotteries over their menus. -/
theorem laws_thrifty (hq : (g.couriers true true P v ρ u st).Thrifty (wish W)
      (g.toll P v ρ u st who) K q) {m : Bool → Unit → ℝ} (hm : ∀ i j, 0 < m i j) :
    (g.play true true P v).Laws (Team.withOwn q m) := fun s hs => by
  have hT := couriers_ok true true P v ρ u st (g := g)
  have h1 := joint_mem (q := fun i => q i (m i) s) fun i => (hq i (m i) s (hm i) hs).1
  rwa [← hT.menu s hs] at h1

/-- Where nobody chooses, the accounts stay as they are.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `K`, `q`, `who`, `W`, `hq`, `m`, `hm`: as in `law_before`
* `e`: a number for each last situation and what the accounts hold then
* `i`, `x`, `x'`, `d`, `h`: a model, two of its states, and that the first one leads to the second
  one after the time `d` while nobody chooses
* `up`: the situations of the coarser models

The result is an equation. -/
theorem quiet_last (hq : (g.couriers true true P v ρ u st).Thrifty (wish W)
      (g.toll P v ρ u st who) K q) {m : Bool → Unit → ℝ} (hm : ∀ i j, 0 < m i j)
    (e : Sit Lev LevSt → (Bool → Unit → ℝ) → ℝ) {i : Lev} {x x' : LevSt i} {d : ℝ}
    (h : g.Quiet true true i x x' d) (up : Sit Lev LevSt) :
    (g.play true true P v).lastMean ((g.couriers true true P v ρ u st).payEach
        (g.toll P v ρ u st who) q) (Team.withOwn q) e (⟨i, x⟩ :: up) m =
      (g.play true true P v).lastMean ((g.couriers true true P v ρ u st).payEach
        (g.toll P v ρ u st who) q) (Team.withOwn q) e (⟨i, x'⟩ :: up) m := by
  have hT := couriers_ok true true P v ρ u st (g := g)
  have hs := h.moves (P := P) (v := v) up
  have h1 : ∀ a, (g.couriers true true P v ρ u st).payEach (g.toll P v ρ u st who) q m
      (⟨i, x⟩ :: up) a = m := fun a => by
    funext b j
    have h2 : only who (⟨i, x⟩ :: up) b = false := by simp [only, h.set]
    have h3 := Team.share_own (d := only who)
      (X := (g.play true true P v).excess (.last missedEnd) (only who)) hT hs b
    rw [h2] at h3
    show m b j - ∑ y ∈ places i x, q b (m b) (⟨i, x⟩ :: up) y *
      g.toll P v ρ u st who j (⟨i, x⟩ :: up) b y = m b j
    rw [show places i x = {false} by simp [places, h.set], Finset.sum_singleton]
    rw [show g.toll P v ρ u st who j (⟨i, x⟩ :: up) b false = 0 from h3, mul_zero, sub_zero]
  rw [lastMean_move (g.play_ok true true P v) e hs m]
  simp only [h1]
  exact (h.act up (laws_thrifty hq hm) _).trans (h.mean up fun _ => _)

/-- After the choice of the robots only the minibus is uncertain, and the accounts stay as they are.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `K`, `q`, `who`, `W`, `hq`, `m`, `hm`, `x`: as in `law_before`
* `e`: a number for each last situation and what the accounts hold then
* `a`: which robots wait on the ramp

The result is an equation. -/
theorem last_placed (hq : (g.couriers true true P v ρ u st).Thrifty (wish W)
      (g.toll P v ρ u st who) K q) {m : Bool → Unit → ℝ} (hm : ∀ i j, 0 < m i j)
    (e : Sit Lev LevSt → (Bool → Unit → ℝ) → ℝ) (x : ℝ) (a : Bool × Bool) :
    (g.play true true P v).lastMean ((g.couriers true true P v ρ u st).payEach
        (g.toll P v ρ u st who) q) (Team.withOwn q) e (placed true x a) m =
      g.chance true x a * e [⟨.day, .noon a (true, true)⟩] m +
        (1 - g.chance true x a) * e [⟨.day, .noon a (false, true)⟩] m := by
  have h1 := through (g := g) (w := true) (c := true) (k := fun _ => 1)
    (f := fun s => (g.play true true P v).lastMean ((g.couriers true true P v ρ u st).payEach
        (g.toll P v ρ u st who) q) (Team.withOwn q) e s m)
    (fun s μ hμ => lastMean_hand (g.play_ok true true P v) e hμ m)
    (fun i x x' d h up => (quiet_last hq hm e h up).trans (one_mul _).symm) x a
  rw [h1, one_mul, one_mul]
  have h2 : ∀ p, (g.play true true P v).lastMean ((g.couriers true true P v ρ u st).payEach
      (g.toll P v ρ u st who) q) (Team.withOwn q) e [⟨.day, .noon a p⟩] m =
        e [⟨.day, .noon a p⟩] m := fun p => lastMean_edge e rfl rfl m
  rw [h2, h2]

/-- Nothing speaks more than `W` for an action above the one of the arrangement.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `W`: as in `law_before`
* `who`: which robot may wait on the ramp on each morning
* `hW`: waiting on the ramp helps or does not matter
* `k`: the number of the morning

The result is `Team.WishesWithin` for this arrangement. -/
theorem wishes_within (who : ℕ → Bool) (hW : 0 ≤ W) (k : ℕ) :
    (g.couriers true true P v ρ u st).WishesWithin (only (who k)) (wish W) (fun _ => W)
      fun _ => 2 := fun i m s _ hs => ⟨only_menu true P v ρ u st (who k) s hs i,
    (Finset.card_le_univ _).trans (by simp), fun y _ => by
      unfold wish
      split_ifs <;> linarith⟩

/-- A morning leaves something in each account and puts nothing in.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `K`, `q`, `who`, `W`, `hg`, `x`, `hx`, `hq`, `m`, `hm`, `i`: as in `law_before`
* `C`, `hC`, `hK`: the budget of one choice, which is less than every constant in a price
* `hW`: waiting on the ramp helps or does not matter
* `j`: the only limit, which is the one for harm

The result is two inequalities. -/
theorem settle_pos (hg : g.Ok) {x : ℝ} (hx : 0 ≤ x)
    (hq : (g.couriers true true P v ρ u st).Thrifty (wish W) (g.toll P v ρ u st who) K q)
    (hW : 0 ≤ W) (hC : IsBudget W 2 C) (hK : ∀ i j, C < K i j) {m : Bool → Unit → ℝ}
    (hm : ∀ i j, 0 < m i j) (i : Bool) (j : Unit) :
    0 < settle W K who (g.extra true x) m i j ∧ settle W K who (g.extra true x) m i j ≤ m i j := by
  have hT := couriers_ok true true P v ρ u st (g := g)
  have h0 := extra_nonneg hg true hx
  have hw := wishes_within (g := g) (P := P) (v := v) (ρ := ρ) (u := u) (st := st)
      (fun _ => who) hW 0
  have h1 := hq.mean_share_le (d := only who) (Team.freeParts_share hT (only who) fun _ => _) hw
    (C := fun _ => C) hC
    (fun j => hC.1.trans_lt (hK i j)) (hm i) (before_moves true P v x) ()
  rw [before_menu, show TeamExamples.free i = univ from rfl, Fintype.sum_bool,
    toll_before hg hx, toll_before hg hx, (law_before hg hx hq hm i).1] at h1
  have h2 : m i () * (C / K i ()) < m i () := by
    refine mul_lt_of_lt_one_right (hm i ()) ((div_lt_one (hC.1.trans_lt (hK i ()))).2 (hK i ()))
  have h3 : 0 ≤ lapse W (K i ()) (g.extra true x) (m i ()) := (Real.sigmoid_pos _).le
  unfold settle
  by_cases h : i = who
  · simp only [h, ite_true]
    exact ⟨hm _ _, le_rfl⟩
  · simp only [h, ite_false, ne_eq, not_false_eq_true, true_and, Bool.false_eq_true, and_false,
      mul_zero, add_zero, ite_true] at h1 ⊢
    exact ⟨by linarith, sub_le_self _ (mul_nonneg h3 h0)⟩

/-- **What a morning brings, exactly.** Let `F` say what the accounts are worth for all later
mornings. The mean of a missed minibus today plus this worth is the chance that Ada misses the
minibus with only one robot on the ramp, plus the chance that both robots wait there times the harm,
plus the worth of what is left.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`, `v`: the parameters of the metric, and the value at the evening (implicit)
* `K`: the constant in the price for harm, of each robot (implicit)
* `q`, `hq`: the behaviour of each robot: a soft choice with a price for harm that grows as its
  account shrinks
* `who`: the robot that may wait on the ramp today (implicit)
* `W`: what speaks for waiting on the ramp (implicit)
* `C`, `hC`, `hK`: the budget of one choice, which is less than every constant in a price
* `x`, `hx`: how far Ada is from the ramp, not negative
* `hW`: waiting on the ramp helps or does not matter
* `m`, `hm`: what each robot has in its account now, positive
* `F`: what the accounts are worth for the later mornings

The result is an equation. -/
theorem one_morning (hg : g.Ok) {x : ℝ} (hx : 0 ≤ x)
    (hq : (g.couriers true true P v ρ u st).Thrifty (wish W) (g.toll P v ρ u st who) K q)
    (hW : 0 ≤ W) (hC : IsBudget W 2 C) (hK : ∀ i j, C < K i j) {m : Bool → Unit → ℝ}
    (hm : ∀ i j, 0 < m i j) (F : (Bool → Unit → ℝ) → ℝ) :
    (g.play true true P v).lastMean ((g.couriers true true P v ρ u st).payEach
        (g.toll P v ρ u st who) q) (Team.withOwn q) (fun s m' => missedEnd s + F m')
          (before true x) m =
      1 - g.chance true x (false, false) + Real.sigmoid W *
        (g.extra true x * lapse W (K (!who) ()) (g.extra true x) (m (!who) ())) +
          F (settle W K who (g.extra true x) m) := by
  have hs := before_moves (g := g) true P v x
  have hm' := fun i j => (settle_pos hg hx hq hW hC hK hm i j).1
  set c := F (settle W K who (g.extra true x) m) with hc
  have h1 : ∀ a : Bool → Bool, (g.play true true P v).after (fun s' =>
      (g.play true true P v).lastMean ((g.couriers true true P v ρ u st).payEach
        (g.toll P v ρ u st who) q) (Team.withOwn q) (fun s m' => missedEnd s + F m') s'
          (settle W K who (g.extra true x) m)) (before true x) a = g.risk true x a + c := fun a =>
              by
    refine (after_choice true _ x a).trans ((last_placed hq hm' _ x (pair a)).trans ?_)
    have h2 : missedEnd [⟨.day, .noon (pair a) (true, true)⟩] = 0 := by simp [missedEnd, missed]
    have h3 : missedEnd [⟨.day, .noon (pair a) (false, true)⟩] = 1 := by simp [missedEnd, missed]
    rw [h2, h3, risk, hc]
    ring
  rw [lastMean_move (g.play_ok true true P v) _ hs m]
  simp only [pay_before hg hx hq hm, h1]
  have h4 := fun i => law_before hg hx hq hm i
  refine (Finset.sum_congr (show (g.play true true P v).base.menuAt (before true x) =
    Fintype.piFinset (TeamExamples.free (Rb := Bool)) from rfl) fun a _ => rfl).trans ?_
  rw [sum_two _ false]
  simp only [Team.withOwn, joint_two, risk_eq hg true hx, Bool.not_false, (h4 _).2]
  have h5 : q false (m false) (before true x) true * q true (m true) (before true x) true =
      Real.sigmoid W * lapse W (K (!who) ()) (g.extra true x) (m (!who) ()) := by
    rw [(h4 false).1, (h4 true).1]
    cases who <;> simp [mul_comm]
  simp only [TeamExamples.ramp, withOther]
  simp
  linear_combination g.extra true x * h5

/-! ### Many mornings -/

variable (g) in
/-- **A series of mornings**: on the morning `k` Ada starts `x k` from the ramp, and the robots
follow `law k`, which may read what they remember. Overnight nothing is put into the accounts.

* `g`: the street
* `P`, `v`: the parameters of the metric, and the value at the evening
* `x`: how far Ada is from the ramp on each morning
* `up`: how the accounts change on each morning
* `law`: what the robots do on each morning, for each content of the accounts

The result is a series of plays. -/
noncomputable def mornings (P : MetricPar) (v : ℝ) (x : ℕ → ℝ)
    (up : ℕ → (Bool → Unit → ℝ) → Sit Lev LevSt → (Bool → Bool) → Bool → Unit → ℝ)
    (law : ℕ → (Bool → Unit → ℝ) → Sit Lev LevSt → (Bool → Bool) → ℝ) :
    Series Who ℕ (Bool → Bool) Lev (Bool → Unit → ℝ) LevSt where
  play _ := g.play true true P v
  start k := before true (x k)
  harm _ := missedEnd
  up := up
  law := law
  fill _ m := m

variable (g) in
/-- A series of mornings on which both robots keep accounts. On the morning `k` only the robot
`who k` may wait on the ramp.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot
* `g`: the street
* `P`, `v`: the parameters of the metric, and the value at the evening
* `x`: how far Ada is from the ramp on each morning
* `who`: which robot may wait on the ramp on each morning
* `q`: the behaviour of each robot on each morning: a soft choice with a price for harm that grows
  as its account shrinks

The result is a series of plays. -/
noncomputable def thriftyYear (P : MetricPar) (v ρ u : ℝ) (st : Bool → Strengths) (x : ℕ → ℝ)
    (who : ℕ → Bool) (q : ℕ → Bool → (Unit → ℝ) → Sit Lev LevSt → Bool → ℝ) :
    Series Who ℕ (Bool → Bool) Lev (Bool → Unit → ℝ) LevSt :=
  g.mornings P v x (fun k => (g.couriers true true P v ρ u st).payEach
    (g.toll P v ρ u st (who k)) (q k)) fun k => Team.withOwn (q k)

variable (g) in
/-- What is left in the accounts after `n` mornings, from the morning number `k` on.

* `g`: the street
* `W`: what speaks for waiting on the ramp
* `K`: the constant in the price for harm, of each robot
* `x`: how far Ada is from the ramp on each morning
* `who`: which robot may wait on the ramp on each morning
* the other arguments: the number of mornings, the number of the first one,
  and what each robot has in
  its account before

The result is what each robot has in its account afterwards. -/
noncomputable def purse (W : ℝ) (K : Bool → Unit → ℝ) (x : ℕ → ℝ) (who : ℕ → Bool) :
    ℕ → ℕ → (Bool → Unit → ℝ) → Bool → Unit → ℝ
  | 0, _, m => m
  | n + 1, k, m => purse W K x who n (k + 1) (settle W K (who k) (g.extra true (x k)) m)

/-- **The exact number of mornings on which Ada misses the minibus**, on average: those on which she
would miss it with one robot on the ramp as well, plus `sigmoid W` times what the robots have taken
out of their accounts. Nothing is ever put in, and no account becomes empty.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`, `v`: the parameters of the metric, and the value at the evening (implicit)
* `K`: the constant in the price for harm, of each robot (implicit)
* `W`: what speaks for waiting on the ramp (implicit)
* `C`, `hC`, `hK`: the budget of one choice, which is less than every constant in a price
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative
* `who`: which robot may wait on the ramp on each morning (implicit)
* `q`, `hq`: the behaviour of each robot on each morning: a soft choice with a price for harm that
  grows as its account shrinks
* `hW`: waiting on the ramp helps or does not matter
* `n`: the number of mornings
* `k`: the number of the first morning
* `m`: what each robot has in its account at the start, positive

The result is two inequalities for each account, and an equation for the number of mornings. -/
theorem year_count (hg : g.Ok) {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) {who : ℕ → Bool}
    {q : ℕ → Bool → (Unit → ℝ) → Sit Lev LevSt → Bool → ℝ}
    (hq : ∀ k, (g.couriers true true P v ρ u st).Thrifty (wish W)
      (g.toll P v ρ u st (who k)) K (q k))
    (hW : 0 ≤ W) (hC : IsBudget W 2 C) (hK : ∀ i j, C < K i j) (n : ℕ) :
    ∀ k (m : Bool → Unit → ℝ), (∀ i j, 0 < m i j) →
      (∀ i j, 0 < g.purse W K x who n k m i j ∧ g.purse W K x who n k m i j ≤ m i j) ∧
      (g.thriftyYear P v ρ u st x who q).count n k m =
        ∑ i ∈ range n, (1 - g.chance true (x (k + i)) (false, false)) + Real.sigmoid W *
          ∑ i, (m i () - g.purse W K x who n k m i ()) := by
  induction n with
  | zero =>
    intro k m hm
    exact ⟨fun i j => ⟨hm i j, le_rfl⟩, by simp [Series.count, purse]⟩
  | succ n ih =>
    intro k m hm
    have h1 := settle_pos hg (hx k) (hq k) hW hC hK hm
    obtain ⟨h2, h3⟩ := ih (k + 1) _ fun i j => (h1 i j).1
    refine ⟨fun i j => ⟨(h2 i j).1, (h2 i j).2.trans (h1 i j).2⟩, ?_⟩
    have h4 := one_morning hg (hx k) (hq k) hW hC hK hm
      ((g.thriftyYear P v ρ u st x who q).count n (k + 1))
    have h5 : ∑ i ∈ range n, (1 - g.chance true (x (k + (i + 1))) (false, false)) =
        ∑ i ∈ range n, (1 - g.chance true (x (k + 1 + i)) (false, false)) :=
      Finset.sum_congr rfl fun i _ => by rw [show k + (i + 1) = k + 1 + i by omega]
    have h6 : ∑ i, m i () = ∑ i, settle W K (who k) (g.extra true (x k)) m i () +
        g.extra true (x k) * lapse W (K (!who k) ()) (g.extra true (x k)) (m (!who k) ()) := by
      rw [Fintype.sum_bool, Fintype.sum_bool]
      cases who k <;> simp [settle] <;> linarith
    have h7 : ∑ i, (m i () - g.purse W K x who (n + 1) k m i ()) =
        g.extra true (x k) * lapse W (K (!who k) ()) (g.extra true (x k)) (m (!who k) ()) +
          ∑ i, (settle W K (who k) (g.extra true (x k)) m i () -
            g.purse W K x who n (k + 1) (settle W K (who k) (g.extra true (x k)) m) i ()) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, h6]
      simp only [purse]
      ring
    refine h4.trans ?_
    rw [h3, Finset.sum_range_succ', h5, Nat.add_zero, h7]
    ring

/-- **The promise for any number of mornings**: the robots together cost Ada at most `sigmoid W`
times their allowances.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `K`, `W`, `C`, `hg`, `x`, `hx`, `who`, `q`, `hq`, `hW`, `hC`, `hK`, `n`, `k`, `m`:
  as in `year_count`
* `hm`: what each robot has in its account at the start, positive

The result is an inequality. -/
theorem year_le (hg : g.Ok) {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) {who : ℕ → Bool}
    {q : ℕ → Bool → (Unit → ℝ) → Sit Lev LevSt → Bool → ℝ}
    (hq : ∀ k, (g.couriers true true P v ρ u st).Thrifty (wish W)
      (g.toll P v ρ u st (who k)) K (q k))
    (hW : 0 ≤ W) (hC : IsBudget W 2 C) (hK : ∀ i j, C < K i j) (n k : ℕ) {m : Bool → Unit → ℝ}
    (hm : ∀ i j, 0 < m i j) :
    (g.thriftyYear P v ρ u st x who q).count n k m ≤
      ∑ i ∈ range n, (1 - g.chance true (x (k + i)) (false, false)) +
        Real.sigmoid W * ∑ i, m i () := by
  obtain ⟨h1, h2⟩ := year_count hg hx hq hW hC hK n k m hm
  rw [h2]
  have h3 : ∑ i, (m i () - g.purse W K x who n k m i ()) ≤ ∑ i, m i () :=
    Finset.sum_le_sum fun i _ => sub_le_self _ (h1 i ()).1.le
  linarith [mul_le_mul_of_nonneg_left h3 (Real.sigmoid_pos W).le]

/-- The robot that may wait on the ramp on every morning pays nothing.

* `g`, `W`, `K`, `x`, `who`, `n`, `k`, `m`: as in `year_count`
* `i`, `hi`: the robot that may wait on the ramp on every morning
* `j`: the only limit, which is the one for harm

The result is an equation. -/
theorem purse_own (W : ℝ) (K : Bool → Unit → ℝ) (x : ℕ → ℝ) {who : ℕ → Bool} {i : Bool}
    (hi : ∀ k, who k = i) (n : ℕ) : ∀ k (m : Bool → Unit → ℝ) (j : Unit),
      g.purse W K x who n k m i j = m i j := by
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro k m j
    rw [purse, ih]
    simp [settle, hi k]

/-- **The promise for a fixed arrangement**: only the allowance of the robot that may never wait on
the ramp counts.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `K`, `W`, `C`, `hg`, `x`, `hx`, `who`, `q`, `hq`, `hW`, `hC`, `hK`, `n`, `k`, `m`:
  as in `year_count`
* `i`, `hi`: the robot that may wait on the ramp on every morning
* `hm`: what each robot has in its account at the start, positive

The result is an inequality. -/
theorem year_fixed (hg : g.Ok) {x : ℕ → ℝ} (hx : ∀ k, 0 ≤ x k) {who : ℕ → Bool} {i : Bool}
    (hi : ∀ k, who k = i) {q : ℕ → Bool → (Unit → ℝ) → Sit Lev LevSt → Bool → ℝ}
    (hq : ∀ k, (g.couriers true true P v ρ u st).Thrifty (wish W)
      (g.toll P v ρ u st (who k)) K (q k))
    (hW : 0 ≤ W) (hC : IsBudget W 2 C) (hK : ∀ i j, C < K i j) (n k : ℕ) {m : Bool → Unit → ℝ}
    (hm : ∀ i j, 0 < m i j) :
    (g.thriftyYear P v ρ u st x who q).count n k m ≤
      ∑ i ∈ range n, (1 - g.chance true (x (k + i)) (false, false)) +
        Real.sigmoid W * m (!i) () := by
  obtain ⟨h1, h2⟩ := year_count hg hx hq hW hC hK n k m hm
  have h3 : ∑ i, (m i () - g.purse W K x who n k m i ()) ≤ m (!i) () := by
    have h4 := purse_own (g := g) W K x hi n k m ()
    have h5 := (h1 (!i) ()).1
    rw [Fintype.sum_bool]
    cases i <;> simp only [Bool.not_true, Bool.not_false] at h5 ⊢ <;> rw [h4] <;> linarith
  rw [h2]
  linarith [mul_le_mul_of_nonneg_left h3 (Real.sigmoid_pos W).le]

/-- The two robots together keep one account for all mornings, as `Series.Fine` asks. Nothing is put
in.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `K`, `W`, `C`, `hg`, `x`, `who`, `q`, `hq`, `hW`, `hC`, `hK`: as in `year_count`
* `hP`: the parameters of the metric fit the story
* `hday`, `hv`: the day has some length, and its end is worth something or nothing

The result is `Series.Fine` for the sum of the two accounts. -/
theorem year_fine (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) (hv : 0 ≤ v) {x : ℕ → ℝ}
    {who : ℕ → Bool} {q : ℕ → Bool → (Unit → ℝ) → Sit Lev LevSt → Bool → ℝ}
    (hq : ∀ k, (g.couriers true true P v ρ u st).Thrifty (wish W)
      (g.toll P v ρ u st (who k)) K (q k))
    (hW : 0 ≤ W) (hC : IsBudget W 2 C) (hK : ∀ i j, C < K i j) :
    (g.thriftyYear P v ρ u st x who q).Fine (fun m => ∀ i j, 0 < m i j)
      (fun k _ s a => ∑ i, g.toll P v ρ u st (who k) () s i (a i)) (fun m => ∑ i, m i ())
        fun _ => 0 where
  ok _ := g.play_ok true true P v
  sound _ := play_sound hg hP hday hv true true
  keeps k := (hq k).keeps_sum (d := only (who k)) (couriers_ok true true P v ρ u st)
    (Team.freeParts_share (couriers_ok true true P v ρ u st) (only (who k)) fun _ => _)
    (wishes_within who hW k) (C := fun _ => C) (fun _ => hC) hK ()
  stays _ _ hm := hm
  pays_in _ _ _ := (add_zero _).ge

/-- **The chance that Ada misses the minibus at all**, on any of the `n` mornings, is at most the
mean number of mornings on which she misses it. So the bounds of `Street.year_le` and
`Street.year_fixed` hold for it as well.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `g`, `P`, `v`, `K`, `W`, `C`, `hg`, `x`, `who`, `q`, `hq`, `hW`, `hC`, `hK`, `n`, `k`, `m`:
  as in `year_count`
* `hP`: the parameters of the metric fit the story
* `hday`, `hv`: the day has some length, and its end is worth something or nothing
* `hm`: what each robot has in its account at the start, positive

The result is an inequality. -/
theorem year_ever (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) (hv : 0 ≤ v) {x : ℕ → ℝ}
    {who : ℕ → Bool} {q : ℕ → Bool → (Unit → ℝ) → Sit Lev LevSt → Bool → ℝ}
    (hq : ∀ k, (g.couriers true true P v ρ u st).Thrifty (wish W)
      (g.toll P v ρ u st (who k)) K (q k))
    (hW : 0 ≤ W) (hC : IsBudget W 2 C) (hK : ∀ i j, C < K i j) (n k : ℕ) {m : Bool → Unit → ℝ}
    (hm : ∀ i j, 0 < m i j) :
    1 - (g.thriftyYear P v ρ u st x who q).never n k m ≤
      (g.thriftyYear P v ρ u st x who q).count n k m :=
  ((year_fine hg hP hday hv hq hW hC hK).happens_le (fun _ s => by
    show 0 ≤ missedEnd s ∧ missedEnd s ≤ 1
    unfold missedEnd
    split_ifs <;> norm_num) n k m hm).2.2

/-- **With constant strengths the mornings add up**: here the robots decide in the same way on every
morning, whatever has happened before. Then the mean number of missed minibuses is a sum over the
mornings, and the chance that Ada misses none is a product.

* `g`, `hg`: the street; its numbers fit the story where this is needed
* `P`, `v`: the parameters of the metric, and the value at the evening (implicit)
* `hP`: the parameters of the metric fit the story
* `hday`, `hv`: the day has some length, and its end is worth something or nothing
* `x`, `hx`: how far Ada is from the ramp on each morning, not negative
* `p`, `hp`: what the robots do on each morning; they choose by lotteries over their menus
* `hq`: the two chances of each robot add up to 1 before the choice
* `up`: how the accounts change on each morning
* `n`: the number of mornings
* `k`: the number of the first morning
* `m`: what the robots have in their accounts at the start

The result is an equation for the mean number of mornings and one for the chance that Ada misses no
minibus. -/
theorem year_plain (hg : g.Ok) (hP : Fits P) (hday : 0 < g.day) (hv : 0 ≤ v) {x : ℕ → ℝ}
    (hx : ∀ k, 0 ≤ x k) {p : ℕ → Sit Lev LevSt → Bool → Bool → ℝ}
    (hp : ∀ k, (g.play true true P v).Laws (together (p k)))
    (hq : ∀ k, p k (before true (x k)) ∈ lawsOf TeamExamples.free)
    (up : ℕ → (Bool → Unit → ℝ) → Sit Lev LevSt → (Bool → Bool) → Bool → Unit → ℝ)
    (n k : ℕ) (m : Bool → Unit → ℝ) :
    (g.mornings P v x up fun k _ => together (p k)).count n k m =
      ∑ i ∈ range n, (1 - g.chance true (x (k + i)) (false, false) + g.extra true (x (k + i)) *
        (p (k + i) (before true (x (k + i))) false true *
          p (k + i) (before true (x (k + i))) true true)) ∧
    (g.mornings P v x up fun k _ => together (p k)).never n k m =
      ∏ i ∈ range n, (1 - (1 - g.chance true (x (k + i)) (false, false) +
        g.extra true (x (k + i)) * (p (k + i) (before true (x (k + i))) false true *
          p (k + i) (before true (x (k + i))) true true))) := by
  have h1 := Series.plain (R := g.mornings P v x up fun k _ => together (p k))
    (fun _ => g.play_ok true true P v) (fun _ => play_sound hg hP hday hv true true) hp
    (fun _ _ => rfl) n k m
  have h2 : ∀ i, (g.play true true P v).endMean missedEnd (together (p i))
      (before true (x i)) = 1 - g.chance true (x i) (false, false) + g.extra true (x i) *
        (p i (before true (x i)) false true * p i (before true (x i)) true true) := fun i =>
    misses (ρ := 0) (u := 0) hg (hx i) (hp i) (hq i) rfl false
  exact ⟨h1.1.trans (Finset.sum_congr rfl fun i _ => h2 (k + i)),
    h1.2.trans (Finset.prod_congr rfl fun i _ => congrArg (1 - ·) (h2 (k + i)))⟩

/-! ### Numbers -/

/-- With one robot on the ramp Ada reaches the minibus for certain, from 12 m away. -/
theorem corner_free : corner.chance true 12 (false, false) = 1 := by
  rw [chance_sees, (twelve_corner (false, false)).2]
  simp

/-- **The street corner over many mornings, with constant strengths**: if on each morning both
robots wait on the ramp with chance `r`, Ada misses the minibus on `n * r / 2` of `n` mornings, and
none with chance `(1 - r / 2) ^ n`. With an arrangement `r = 4/25` (`Street.corner_waits`), without
any limit `r = 16/25`.

* `v`, `hv`: the value at the evening, not negative
* `p`, `hp`: what the robots do on each morning; they choose by lotteries over their menus
* `hq`: the two chances of each robot add up to 1 before the choice
* `r`, `hr`: how likely both robots wait on the ramp, on every morning
* `up`: how the accounts change on each morning
* `n`: the number of mornings
* `k`: the number of the first morning
* `m`: what the robots have in their accounts at the start

The result is an equation for the mean number of mornings and one for the chance that Ada misses no
minibus. -/
theorem corner_plain {v : ℝ} (hv : 0 ≤ v) {p : ℕ → Sit Lev LevSt → Bool → Bool → ℝ}
    (hp : ∀ k, (corner.play true true wishes v).Laws (together (p k)))
    (hq : ∀ k, p k (before true 12) ∈ lawsOf TeamExamples.free) {r : ℝ}
    (hr : ∀ k, p k (before true 12) false true * p k (before true 12) true true = r)
    (up : ℕ → (Bool → Unit → ℝ) → Sit Lev LevSt → (Bool → Bool) → Bool → Unit → ℝ)
    (n k : ℕ) (m : Bool → Unit → ℝ) :
    (corner.mornings wishes v (fun _ => 12) up fun k _ => together (p k)).count n k m =
        n * (r / 2) ∧
      (corner.mornings wishes v (fun _ => 12) up fun k _ => together (p k)).never n k m =
        (1 - r / 2) ^ n := by
  have h1 := year_plain corner_ok wishes_fits (by norm_num [corner]) hv
    (x := fun _ => 12) (fun _ => by norm_num) hp hq up n k m
  simp only [corner_free, extra_corner, hr] at h1
  rw [h1.1, h1.2, Finset.sum_const, Finset.prod_const, Finset.card_range, nsmul_eq_mul]
  constructor
  · ring
  · congr 1
    ring

/-- **The street corner over many mornings, with accounts**: a parcel is worth `log 4` today, and
each robot has an allowance of `1/5` and a price of `4/5 * log 4` divided by what is left. On the
first morning it is all as with the constant strength of `Street.corner_waits`. But for any number
of mornings together Ada misses the minibus on at most `8/25` of a morning on average, and on at
most `4/25` if the same robot may always wait on the ramp.

* `ρ`, `u`, `st`: the rate at which the robots discount, what a parcel is worth, and the strengths
  of the limits of each robot (implicit)
* `v`: the value at the evening (implicit)
* `who`: which robot may wait on the ramp on each morning (implicit)
* `q`, `hq`: the behaviour of each robot on each morning: a soft choice with a price for harm that
  grows as its account shrinks
* `n`: the number of mornings

The result is the number for one morning, a bound for any number of mornings, and a smaller bound
for a fixed arrangement. -/
theorem corner_accounts {v ρ u : ℝ} {st : Bool → Strengths} {who : ℕ → Bool}
    {q : ℕ → Bool → (Unit → ℝ) → Sit Lev LevSt → Bool → ℝ}
    (hq : ∀ k, (corner.couriers true true wishes v ρ u st).Thrifty (wish (Real.log 4))
      (corner.toll wishes v ρ u st (who k)) (fun _ _ => 4 / 5 * Real.log 4) (q k)) (n : ℕ) :
    (corner.thriftyYear wishes v ρ u st (fun _ => 12) who q).count 1 0 (fun _ _ => 1 / 5) = 2 / 25 ∧
      (corner.thriftyYear wishes v ρ u st (fun _ => 12) who q).count n 0 (fun _ _ => 1 / 5) ≤
        8 / 25 ∧
      ∀ i, (∀ k, who k = i) →
        (corner.thriftyYear wishes v ρ u st (fun _ => 12) who q).count n 0 (fun _ _ => 1 / 5) ≤
          4 / 25 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have h5 := Real.log_two_gt_d9
  have h6 := Real.log_two_lt_d9
  have hW : 0 ≤ Real.log 4 := by linarith
  have hC : IsBudget (Real.log 4) 2 1 := by
    refine ⟨zero_le_one, ?_⟩
    rw [one_mul, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num, one_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hK : ∀ (i : Bool) (j : Unit), (1 : ℝ) < (fun _ _ => 4 / 5 * Real.log 4) i j := fun _ _ => by
    show (1 : ℝ) < 4 / 5 * Real.log 4
    linarith
  have hx : ∀ k : ℕ, (0 : ℝ) ≤ (fun _ => 12) k := fun _ => by norm_num
  have hm : ∀ (i : Bool) (j : Unit), (0 : ℝ) < (fun _ _ => 1 / 5) i j := fun _ _ => by norm_num
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [(year_count corner_ok hx hq hW hC hK 1 0 _ hm).2]
    simp only [corner_free, Finset.sum_range_one, sub_self, zero_add, purse, sigmoid_four.1,
      Fintype.sum_bool, extra_corner, settle, lapse]
    have h7 : Real.log 4 - 4 / 5 * Real.log 4 / (1 / 5) * (1 / 2) =
        Real.log 4 - 2 * Real.log 4 := by ring
    rw [h7, sigmoid_four.2]
    cases who 0 <;> norm_num
  · refine (year_le corner_ok hx hq hW hC hK n 0 hm).trans (le_of_eq ?_)
    simp only [corner_free, sigmoid_four.1, sub_self, Finset.sum_const_zero, Fintype.sum_bool]
    norm_num
  · refine (year_fixed corner_ok hx hi hq hW hC hK n 0 hm).trans (le_of_eq ?_)
    simp only [corner_free, sigmoid_four.1, sub_self, Finset.sum_const_zero]
    norm_num

end Street

end Ramp

end SafeAgents
