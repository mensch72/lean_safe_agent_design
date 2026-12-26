import Trial.Power.RandNeededCount
import Trial.Power.VersionsLikeness

/-!
# Which axioms on the count remain if goals that are alike add less

`Trial/Power/VersionsLikeness.lean` defines a count in which, for each feature, only the goal counts
that is best at it. This file goes through the axioms on the present count (`TimeCountAxioms`).

* **For any shares**, if each goal keeps its shares: with no goal the count is 1
  (`likeCount_zero`), of weight and volume only the product counts (`likeCount_joint`), to be
  reached sooner does not lower the count (`likeCount_sooner`), some wait leaves something
  (`likeCount_someWait`), and one goal as good as staying doubles the count (`likeCount_unit`). A
  larger chance does not lower the count (`likeCount_likelier`), but it need not raise it.
* **If all goals are alike** (`bestCount_iff`), only the best goal counts, and exactly these axioms
  on the count hold. The following fail: goals are counted one by one, a goal is a path, laws that
  count alike may be exchanged, and a state that is split in two counts the same.
* **A formula that does not work** (`ratioCount_falls`): `1 + ∑_y c_y² / ∑_z z(y, z) c_z`, with a
  likeness `z(y, z)` between 0 and 1, falls from 2 to 11/6 if a second, weaker goal is added that is
  just like the first.
-/

namespace SafeAgents

open MeasureTheory WholeCount
open scoped ENNReal

variable {F : Type} [Fintype F] {ζ ω : ℝ}

/-! ### What holds for any shares -/

/-- **with no goal the count is 1.**

* `F`, `[Fintype F]`: the features, finitely many
* `ζ`, `ω`: the exponent and the discount rate

The result is the equation. -/
theorem likeCount_zero (F : Type) [Fintype F] (ζ ω : ℝ) :
    likeCount ζ ω (0 : Multiset (LikeWay F)) = 1 := by
  simp only [likeCount, topShare_zero, Finset.sum_const_zero, add_zero]

/-- of the weight of the action and the volume only the product counts for one goal.

* `ζ`, `ω`: the exponent and the discount rate
* `e`: the waypoint

The result is the equation for what it adds. -/
theorem wayAdds_joint (ζ ω : ℝ) (e : TimeDatum) : wayAdds ζ ω e.joint = wayAdds ζ ω e := by
  simp [wayAdds, TimeDatum.joint]

/-- **of the weight of the action and the volume only the product counts**, with any shares.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `m`: the goals with their shares

The result is the equation. -/
theorem likeCount_joint (ζ ω : ℝ) (m : Multiset (LikeWay F)) :
    likeCount ζ ω (m.map fun e => (e.1, e.2.joint)) = likeCount ζ ω m := by
  have key : ∀ f, topShare ζ ω f (m.map fun e => (e.1, e.2.joint)) = topShare ζ ω f m := fun f => by
    simp only [topShare, Multiset.map_map, Function.comp_def, wayAdds_joint]
  simp only [likeCount, key]

/-- a statement on the present count of one goal is one on what this goal adds.

* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `e`, `e'`: two waypoints (implicit)
* `h`: alone, the first counts no more than the second

The result is the inequality for what they add. -/
theorem wayAdds_le_of_count {e e' : TimeDatum}
    (h : timeCount ζ ω (e ::ₘ 0) ≤ timeCount ζ ω (e' ::ₘ 0)) : wayAdds ζ ω e ≤ wayAdds ζ ω e' := by
  rw [timeCount_cons, timeCount_cons] at h
  exact le_of_add_le_add_right h

/-- **to be reached sooner does not lower the count**, with any shares.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hζ`, `hω`: the first is positive, the second is not negative
* `a`: the shares of the goal (implicit)
* `ha`: they are shares
* `k`: its data (implicit)
* `hk`: they are good
* `μ`: another law of the time of arrival (implicit)
* `hμ`: it is the law of a time
* `h`: by every time the arrival is at least as likely
* `n`: the other goals

The result is the inequality. -/
theorem likeCount_sooner (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : F → ℝ} (ha : IsShares a) {k : TimeDatum}
    (hk : k.Good) {μ : Measure ℝ} (hμ : IsTimeLaw μ) (h : ∀ t, k.law (Set.Iic t) ≤ μ (Set.Iic t))
    (n : Multiset (LikeWay F)) :
    likeCount ζ ω ((a, k) ::ₘ n) ≤ likeCount ζ ω ((a, { k with law := μ }) ::ₘ n) :=
  likeCount_mono ha (wayAdds_le_of_count ((timeCountAxioms_timeCount hζ hω).sooner k μ 0 hk hμ
    (fun e he => absurd he (Multiset.notMem_zero e)) h)) n

/-- **some wait leaves something**, with any shares.

* `F`, `[Fintype F]`: the features, finitely many
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hζ`, `hω`: the first is positive, the second is not negative

The result is a wait and a chance such that, for every goal, to be reached surely after this wait
counts no less than to be reached at once with this chance. -/
theorem likeCount_someWait (F : Type) [Fintype F] (hζ : 0 < ζ) (hω : 0 ≤ ω) : ∃ d p : ℝ,
    0 < d ∧ 0 < p ∧ p ≤ 1 ∧ ∀ (a : F → ℝ) (k : TimeDatum) (n : Multiset (LikeWay F)),
      IsShares a → k.Good →
        likeCount ζ ω ((a, { k with law := ENNReal.ofReal p • Measure.dirac 0 }) ::ₘ n) ≤
          likeCount ζ ω ((a, { k with law := Measure.dirac d }) ::ₘ n) := by
  obtain ⟨d, p, hd, hp, hp1, h⟩ := (timeCountAxioms_timeCount hζ hω).someWait
  exact ⟨d, p, hd, hp, hp1, fun a k n ha hk => likeCount_mono ha (wayAdds_le_of_count
    (h k 0 hk fun e he => absurd he (Multiset.notMem_zero e))) n⟩

/-- **a larger chance does not lower the count**, with any shares.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hζ`, `hω`: the first is positive, the second is not negative
* `a`: the shares of the goal (implicit)
* `ha`: they are shares
* `k`: its data (implicit)
* `hk`: they are good
* `p`, `p'`: two chances to be there at once (implicit)
* `hp`, `hpp`, `hp'`: `0 ≤ p < p' ≤ 1`
* `n`: the other goals

The result is the inequality. -/
theorem likeCount_likelier (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : F → ℝ} (ha : IsShares a) {k : TimeDatum}
    (hk : k.Good) {p p' : ℝ} (hp : 0 ≤ p) (hpp : p < p') (hp' : p' ≤ 1) (n : Multiset (LikeWay F)) :
    likeCount ζ ω ((a, { k with law := ENNReal.ofReal p • Measure.dirac 0 }) ::ₘ n) ≤
      likeCount ζ ω ((a, { k with law := ENNReal.ofReal p' • Measure.dirac 0 }) ::ₘ n) :=
  likeCount_mono ha (wayAdds_le_of_count ((timeCountAxioms_timeCount hζ hω).likelier k p p' 0 hp hpp
    hp' hk fun e he => absurd he (Multiset.notMem_zero e)).le) n

/-- what a goal adds that one reaches at once with a chance `p`, if its weight and volume are 1.

* `ζ`, `ω`: the exponent and the discount rate
* `p`: the chance (implicit)
* `hp`: it is not negative
* `x`: the count after the goal

The result is `p^ζ x`. -/
theorem wayAdds_now (ζ ω : ℝ) {p : ℝ} (hp : 0 ≤ p) (x : ℝ) :
    wayAdds ζ ω ⟨1, 1, ENNReal.ofReal p • Measure.dirac 0, x⟩ = p ^ ζ * x := by
  show termReal ζ (1 * 1) (laplace ω (ENNReal.ofReal p • Measure.dirac 0)) * x = _
  rw [laplace_ofReal_dirac ω hp, expFactor_zero, termReal, one_mul, Real.one_rpow, one_mul, mul_one]

/-- **one goal as good as staying doubles the count**, with any shares.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `a`: the shares of the goal (implicit)
* `ha`: they are shares

The result is the equation. -/
theorem likeCount_unit (ζ ω : ℝ) {a : F → ℝ} (ha : IsShares a) :
    likeCount ζ ω ((a, ⟨1, 1, Measure.dirac 0, 1⟩) ::ₘ 0) = 2 := by
  have h := wayAdds_now ζ ω zero_le_one 1
  rw [ENNReal.ofReal_one, one_smul, Real.one_rpow, one_mul] at h
  rw [likeCount_cons]
  simp only [topShare_zero, h, mul_one, max_eq_left (ha.nonneg _), ha.sum_one]
  norm_num

/-! ### If all goals are alike -/

/-- **the count if all goals have the same shares**: 1 plus what the best goal adds.

* `ζ`, `ω`: the exponent and the discount rate
* `m`: the goals

The result is a real. -/
noncomputable def bestCount (ζ ω : ℝ) (m : Multiset TimeDatum) : ℝ :=
  1 + (m.map (wayAdds ζ ω)).fold max 0

/-- the count of the best goal, goal by goal.

* `ζ`, `ω`: the exponent and the discount rate
* `e`, `m`: a goal, and the others

The result is the equation. -/
theorem bestCount_cons (ζ ω : ℝ) (e : TimeDatum) (m : Multiset TimeDatum) :
    bestCount ζ ω (e ::ₘ m) = 1 + max (wayAdds ζ ω e) (bestCount ζ ω m - 1) := by
  rw [bestCount, bestCount, Multiset.map_cons, Multiset.fold_cons_left, add_sub_cancel_left]

/-- without a goal the count is 1.

* `ζ`, `ω`: the exponent and the discount rate

The result is the equation. -/
theorem bestCount_zero (ζ ω : ℝ) : bestCount ζ ω 0 = 1 := add_zero 1

/-- the goal that is as good as staying: weight and volume 1, there at once and for sure, with the
count 1 after it.

The result is the data of a waypoint. -/
noncomputable def stayGoal : TimeDatum := ⟨1, 1, Measure.dirac 0, 1⟩

/-- the goal that is as good as staying has good data and adds 1.

* `ζ`, `ω`: the exponent and the discount rate

The result is the pair of the two facts. -/
theorem stayGoal_facts (ζ ω : ℝ) : stayGoal.Good ∧ wayAdds ζ ω stayGoal = 1 := by
  have h := wayAdds_now ζ ω zero_le_one 1
  rw [ENNReal.ofReal_one, one_smul, Real.one_rpow, one_mul] at h
  exact ⟨⟨one_pos, one_pos, isTimeLaw_dirac le_rfl, le_rfl⟩, h⟩

/-- a property of all elements holds for the list with one element, if it holds for this one.

* `e`: the element (implicit)
* `h`: it is good
* `x`: an element of the list

The result is that all elements of the list are good. -/
theorem good_single {e : TimeDatum} (h : e.Good) : ∀ x ∈ (e ::ₘ 0 : Multiset TimeDatum), x.Good :=
  fun x hx => by
    rcases Multiset.mem_cons.1 hx with rfl | h0
    · exact h
    · exact absurd h0 (Multiset.notMem_zero x)

/-- no element of the empty list breaks a property.

* `x`: an element of the list

The result is that all elements of the empty list are good. -/
theorem good_none : ∀ x ∈ (0 : Multiset TimeDatum), x.Good := fun x hx =>
  absurd hx (Multiset.notMem_zero x)

/-- **goals are not counted one by one**: a second goal just like the first adds nothing.

* `ζ`, `ω`: the exponent and the discount rate

The result is that the axiom fails. -/
theorem bestCount_not_separate (ζ ω : ℝ) :
    ¬ TimeCountClause.Holds (bestCount ζ ω) .separate := by
  obtain ⟨hg, hu⟩ := stayGoal_facts ζ ω
  intro h
  have h1 := h stayGoal (stayGoal ::ₘ 0) 0 hg (good_single hg) good_none
  rw [bestCount_cons, bestCount_cons, bestCount_zero, hu] at h1
  norm_num at h1

/-- **a goal is not a path**: what comes after a waypoint is no longer counted if it is listed
beside it.

* `ζ`, `ω`: the exponent and the discount rate

The result is that the axiom fails. -/
theorem bestCount_not_flat (ζ ω : ℝ) : ¬ TimeCountClause.Holds (bestCount ζ ω) .flat := by
  obtain ⟨hg, hu⟩ := stayGoal_facts ζ ω
  intro h
  have e : bestCount ζ ω (stayGoal ::ₘ 0) = 2 := by
    rw [bestCount_cons, bestCount_zero, hu]
    norm_num
  have h1 := h stayGoal (stayGoal ::ₘ 0) 0 hg (good_single hg) good_none (by rw [e]; norm_num)
  have h2 : ∀ x : ℝ, wayAdds ζ ω { stayGoal with later := x } = x := fun x => by
    have := wayAdds_now ζ ω zero_le_one x
    rwa [ENNReal.ofReal_one, one_smul, Real.one_rpow, one_mul] at this
  have h3 : wayAdds ζ ω (stayGoal.after stayGoal) = 1 := by
    show termReal ζ (1 * 1 * (1 * 1)) (laplace ω (Measure.dirac 0 ∗ Measure.dirac 0)) * 1 = 1
    rw [laplace_conv, laplace_dirac, expFactor_zero, termReal]
    norm_num
  rw [e, bestCount_zero, add_zero, Multiset.map_cons, Multiset.map_zero, bestCount_cons,
    bestCount_cons, bestCount_cons, bestCount_zero, h2, h2, h3] at h1
  norm_num at h1

/-- **a state that is split in two does not count the same**: its two halves are alike, and each is
reached with half the chance.

* `ζ`, `ω`: the exponent and the discount rate

The result is that the axiom fails. -/
theorem bestCount_not_split (ζ ω : ℝ) : ¬ TimeCountClause.Holds (bestCount ζ ω) .split := by
  obtain ⟨hg, -⟩ := stayGoal_facts ζ ω
  intro h
  have h1 := h stayGoal 1 1 0 one_pos one_pos hg good_none
  have h2 := wayAdds_now ζ ω (p := 1 / (1 + 1)) (by norm_num) 1
  have h3 : wayAdds ζ ω { stayGoal with vol := 1 + 1 } = 2 * (1 / (1 + 1)) ^ ζ := by
    show termReal ζ (1 * (1 + 1)) (laplace ω (Measure.dirac 0)) * 1 = _
    rw [laplace_dirac, expFactor_zero, termReal, Real.one_rpow, mul_one, mul_one, one_mul,
      Real.rpow_sub (by norm_num), Real.rpow_one, Real.div_rpow zero_le_one (by norm_num),
      Real.one_rpow]
    norm_num [div_eq_mul_inv]
  have h4 : 0 < (1 / (1 + 1) : ℝ) ^ ζ := Real.rpow_pos_of_pos (by norm_num) ζ
  rw [bestCount_cons, bestCount_cons, bestCount_cons, bestCount_zero, h3] at h1
  change 1 + max (2 * (1 / (1 + 1) : ℝ) ^ ζ) (1 - 1) = 1 + max
    (wayAdds ζ ω ⟨1, 1, ENNReal.ofReal (1 / (1 + 1)) • Measure.dirac 0, 1⟩) (1 + max
    (wayAdds ζ ω ⟨1, 1, ENNReal.ofReal (1 / (1 + 1)) • Measure.dirac 0, 1⟩) (1 - 1) - 1) at h1
  rw [h2, sub_self, mul_one, max_eq_left h4.le, add_sub_cancel_left, max_self,
    max_eq_left (by linarith)] at h1
  linarith

/-- **laws that count alike may not be exchanged**: two laws may count alike only because another
goal is better than both, and then a common further chance makes a difference.

* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hζ`: it is positive

The result is that the axiom fails. -/
theorem bestCount_not_exchange (hζ : 0 < ζ) (ω : ℝ) :
    ¬ TimeCountClause.Holds (bestCount ζ ω) .exchange := by
  obtain ⟨hg, hu⟩ := stayGoal_facts ζ ω
  intro h
  have h2 : 1 < (2 : ℝ) ^ ζ := Real.one_lt_rpow one_lt_two hζ
  have hz : IsTimeLaw (0 : Measure ℝ) := ⟨by simp, by simp⟩
  have hs : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hh : IsTimeLaw (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : ℝ)) :=
    (isTimeLaw_dirac le_rfl).smul (ENNReal.ofReal_le_one.2 (by norm_num))
  have e1 : wayAdds ζ ω ⟨1, 1, 0, 2 ^ ζ⟩ = 0 := by
    show termReal ζ (1 * 1) (laplace ω 0) * 2 ^ ζ = 0
    rw [laplace, integral_zero_measure, termReal, Real.zero_rpow hζ.ne', mul_zero, zero_mul]
  have e2 : wayAdds ζ ω ⟨1, 1, ENNReal.ofReal (1 / 2) • Measure.dirac 0, 2 ^ ζ⟩ = 1 := by
    rw [wayAdds_now ζ ω (by norm_num), ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have e3 : wayAdds ζ ω ⟨1, 1, Measure.dirac 0, 2 ^ ζ⟩ = 2 ^ ζ := by
    have := wayAdds_now ζ ω zero_le_one (2 ^ ζ)
    rwa [ENNReal.ofReal_one, one_smul, Real.one_rpow, one_mul] at this
  have h1 := h ⟨1, 1, 0, 2 ^ ζ⟩ (ENNReal.ofReal (1 / 2) • Measure.dirac 0)
    (ENNReal.ofReal (1 / 2) • Measure.dirac 0) (stayGoal ::ₘ 0) ⟨one_pos, one_pos, hz, h2.le⟩ hh
    (by rwa [zero_add]) (by rw [← add_smul, hs, one_smul]; exact isTimeLaw_dirac le_rfl)
    (good_single hg)
  simp only [zero_add, ← add_smul, hs, one_smul, bestCount_cons, bestCount_zero, hu, e1, e2, e3,
    sub_self, zero_le_one, max_eq_left, add_sub_cancel_left, max_eq_right, max_self, forall_const,
    max_eq_left h2.le] at h1
  linarith

/-- **a larger chance need not raise the count**: it does not if another goal is better anyway.

* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hζ`: it is positive

The result is the equation of two counts: beside a goal as good as staying, a second such goal
counts the same with the chance 0 and with the chance 1. -/
theorem bestCount_not_likelier (hζ : 0 < ζ) (ω : ℝ) :
    bestCount ζ ω (⟨1, 1, ENNReal.ofReal 0 • Measure.dirac 0, 1⟩ ::ₘ stayGoal ::ₘ 0) =
      bestCount ζ ω (⟨1, 1, ENNReal.ofReal 1 • Measure.dirac 0, 1⟩ ::ₘ stayGoal ::ₘ 0) := by
  simp only [bestCount_cons, bestCount_zero, (stayGoal_facts ζ ω).2, wayAdds_now ζ ω le_rfl,
    wayAdds_now ζ ω zero_le_one, Real.zero_rpow hζ.ne', Real.one_rpow]
  norm_num

/-- if all goals have the same shares, the count with likeness is that of the best goal.

* `F`, `[Fintype F]`: the features, finitely many (implicit)
* `a`: the shares (implicit)
* `ha`: they are shares
* `ζ`, `ω`: the exponent and the discount rate
* `m`: the goals

The result is the equation. -/
theorem likeCount_eq_bestCount {a : F → ℝ} (ha : IsShares a) (ζ ω : ℝ) (m : Multiset TimeDatum) :
    likeCount ζ ω (m.map fun e => (a, e)) = bestCount ζ ω m := likeCount_same ha m

/-- **which axioms on the count hold if all goals are alike.**

* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hζ`, `hω`: the first is positive, the second is not negative
* `c`: the name of an axiom

The result says that exactly these five hold: with no goal the count is 1; of weight and volume only
the product counts; to be reached sooner does not lower the count; some wait leaves something; one
goal as good as staying doubles the count. -/
theorem bestCount_iff (hζ : 0 < ζ) (hω : 0 ≤ ω) (c : TimeCountClause) :
    c.Holds (bestCount ζ ω) ↔
      c = .theEnd ∨ c = .sameData ∨ c = .sooner ∨ c = .someWait ∨ c = .unit := by
  have ha : IsShares fun _ : Unit => (1 : ℝ) := ⟨fun _ => zero_le_one, by simp⟩
  have e : ∀ k n, bestCount ζ ω (k ::ₘ n)
      = likeCount ζ ω ((fun _ : Unit => 1, k) ::ₘ n.map fun e => (fun _ : Unit => (1 : ℝ), e)) :=
    fun k n => by rw [← likeCount_eq_bestCount ha, Multiset.map_cons]
  cases c with
  | theEnd => exact iff_of_true (bestCount_zero ζ ω) (Or.inl rfl)
  | sameData =>
    refine iff_of_true (fun m _ => ?_) (Or.inr (Or.inl rfl))
    simp only [bestCount, Multiset.map_map, Function.comp_def, wayAdds_joint]
  | separate => exact iff_of_false (bestCount_not_separate ζ ω) (by simp)
  | flat => exact iff_of_false (bestCount_not_flat ζ ω) (by simp)
  | sooner =>
    refine iff_of_true (fun k μ n hk hμ _ h => ?_) (by simp)
    rw [e, e]
    exact likeCount_sooner hζ hω ha hk hμ h _
  | someWait =>
    refine iff_of_true ?_ (by simp)
    obtain ⟨d, p, hd, hp, hp1, h⟩ := likeCount_someWait Unit hζ hω
    refine ⟨d, p, hd, hp, hp1, fun k n hk _ => ?_⟩
    rw [e, e]
    exact h _ k _ ha hk
  | exchange => exact iff_of_false (bestCount_not_exchange hζ ω) (by simp)
  | unit =>
    refine iff_of_true ?_ (by simp)
    show bestCount ζ ω (⟨1, 1, Measure.dirac 0, bestCount ζ ω 0⟩ ::ₘ 0) = 2 * bestCount ζ ω 0
    rw [bestCount_zero, e, mul_one]
    exact likeCount_unit ζ ω ha
  | split => exact iff_of_false (bestCount_not_split ζ ω) (by simp)

/-! ### A formula that does not work -/

/-- **another way to count with a likeness**: each goal is weighted by its part in what all goals
like it add.

* `G`, `[Fintype G]`: the goals, finitely many (implicit)
* `z`: how alike two goals are, from 0 to 1
* `c`: what each goal adds at present

The result is `1 + ∑_y c_y² / ∑_x z(y, x) c_x`. -/
noncomputable def ratioCount {G : Type} [Fintype G] (z : G → G → ℝ) (c : G → ℝ) : ℝ :=
  1 + ∑ y, c y ^ 2 / ∑ x, z y x * c x

/-- if no two goals are alike, this formula, too, gives the present count.

* `G`, `[Fintype G]`, `[DecidableEq G]`: the goals, finitely many (implicit)
* `c`: what each goal adds at present

The result is the equation. -/
theorem ratioCount_none {G : Type} [Fintype G] [DecidableEq G] (c : G → ℝ) :
    ratioCount (fun y x => if y = x then 1 else 0) c = 1 + ∑ y, c y := by
  simp [ratioCount, pow_two, mul_self_div_self]

/-- **but it falls if a weaker goal is added that is just like the first.**

The result is the pair of values: with one goal that adds 1 the count is 2; if a second one that
adds 1/2 comes to it, and the two are just alike, it is 11/6. -/
theorem ratioCount_falls :
    ratioCount (fun _ _ : Bool => 1) (fun b => if b then 1 else 0) = 2 ∧
      ratioCount (fun _ _ : Bool => 1) (fun b => if b then 1 else 1 / 2) = 11 / 6 := by
  constructor
  · norm_num [ratioCount]
  · norm_num [ratioCount]

end SafeAgents
