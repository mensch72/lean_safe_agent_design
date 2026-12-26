import Trial.GoalFree.UniqueAbove
import Trial.GoalFree.UniqueTold

/-!
# Power without goals: no metric on the list counts less than the note (trial, for review)

Fifth part of the proof that the axioms of `Situations.lean` force the metric of the published note.
`below`: the count `2^(ζ X)` of a metric on the list is at least `∑_y v_y^(1−ζ) (e^(−r d_y) m_y)^ζ`,
where `m_y` is the best chance of the outcome `y`.

The idea: fix a level `m`, and for each outcome that some plan makes at least as likely as `m` take
its best plan. To be told whether the outcome is the part of chance `m` of the outcome that was
aimed at adds at most a fixed amount (`told_of` in `UniqueTold.lean`). Merge everything else into
one outcome: what is left is a lot that gives, with the chance `m`, a free choice among these
outcomes. So the terms of the sum with `m_y ≥ m`, with `m` in the place of `m_y`, are at most a
fixed multiple of the count (`below_sum`). Halving `m` step by step gives the whole sum up to a
factor that grows with the number of the steps (`levels`). For the same situation `n` times, one
after the other, this number grows in proportion to `n` only; so the factor goes away with the
`n`-th root (`below`).

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `Likely`, `bestPlan`,
`part`, `flagged`, `mergeRest`, `copies`, devices of the proof.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {ζ r : ℝ}

/-! ### A part of equal chance for each outcome -/

/-- **the outcomes that some plan makes at least as likely as `m`.**

* `S`: the situation
* `m`: the level

The result is a type. -/
abbrev Likely (S : Situation) (m : ℝ) : Type := {y : S.Out // m ≤ S.menu.reach y}

/-- these outcomes are finitely many

* `S`: a situation
* `m`: a number -/
noncomputable instance (S : Situation) (m : ℝ) : Fintype (Likely S m) := Fintype.ofFinite _

/-- **a plan that makes the outcome as likely as any plan does.**

* `S`: the situation
* `y`: the outcome

The result is a plan. -/
noncomputable def bestPlan (S : Situation) (y : S.Out) : S.menu.Opt :=
  (S.menu.exists_reach y).choose

/-- the best plan reaches the best chance.

* `S`: the situation
* `y`: the outcome

The result is the equation. -/
theorem bestPlan_law (S : Situation) (y : S.Out) :
    S.menu.law (bestPlan S y) y = S.menu.reach y := (S.menu.exists_reach y).choose_spec.symm

open Classical in
/-- **the chance `m` on one outcome.**

* `Ω`: the outcomes (implicit)
* `m`: the chance
* `t`: the outcome that has it
* `z`: the outcome looked at

The result is a real: `m` if `z = t`, and 0 else. -/
noncomputable def part {Ω : Type} (m : ℝ) (t z : Ω) : ℝ := if z = t then m else 0

/-- the chance of the outcome that has it.

* `Ω`: the outcomes (implicit)
* `m`: the chance
* `t`: the outcome

The result is the equation. -/
theorem part_self {Ω : Type} (m : ℝ) (t : Ω) : part m t t = m := ite_eq_left rfl

/-- the chance of another outcome.

* `h`: `z ≠ t`
* `Ω`: the outcomes (implicit)
* `m`: the chance
* `t`, `z`: the outcome that has it and the other one (implicit), with `h`: they differ

The result is the equation. -/
theorem part_ne {Ω : Type} (m : ℝ) {t z : Ω} (h : z ≠ t) : part m t z = 0 := ite_eq_right h

/-- **aim at a likely outcome, and be told whether the outcome is the part of chance `m` of it.**

* `[Nonempty (GoalFree.Likely S m)]`: `GoalFree.Likely S m` is not empty
* `S`: the situation
* `m`: the level; some outcome is as likely

The result is a menu on the outcomes together with the case: its options are the likely outcomes,
each standing for its best plan. -/
noncomputable def flagged (S : Situation) (m : ℝ) [Nonempty (Likely S m)] :
    Menu (S.Out × Bool) where
  Opt := Likely S m
  law t z := cond z.2 (part m t.1 z.1) (S.menu.law (bestPlan S t.1) z.1 - part m t.1 z.1)

/-- without the case the option has the law of the best plan.

* `[Nonempty (GoalFree.Likely S m)]`: `GoalFree.Likely S m` is not empty
* `S`: the situation
* `m`: the level; some outcome is as likely
* `t`: the outcome aimed at
* `z`: the outcome looked at

The result is the equation. -/
theorem forget_flagged (S : Situation) (m : ℝ) [Nonempty (Likely S m)] (t : Likely S m)
    (z : S.Out) : (forget (flagged S m)).law t z = S.menu.law (bestPlan S t.1) z := by
  show ∑ b : Bool, cond b (part m t.1 z) (S.menu.law (bestPlan S t.1) z - part m t.1 z) = _
  rw [Fintype.sum_bool]
  exact add_sub_cancel _ _

/-- the options are probability laws.

* `[Nonempty (GoalFree.Likely S m)]`: `GoalFree.Likely S m` is not empty
* `hS`, `m0`: `S.Ok`; `0 < m`
* `S`: the situation (implicit), with `hS`: its laws
* `m`: the level (implicit), with `m0`: positive; some outcome is as likely

The result is the property. -/
theorem ok_flagged {S : Situation} (hS : S.Ok) {m : ℝ} (m0 : 0 < m) [Nonempty (Likely S m)] :
    (flagged S m).Ok := fun (t : Likely S m) => by
  refine ⟨?_, ?_⟩
  · rintro ⟨z, _ | _⟩
    · show 0 ≤ S.menu.law (bestPlan S t.1) z - part m t.1 z
      by_cases h : z = t.1
      · rw [h, part_self, bestPlan_law]
        exact sub_nonneg.2 t.2
      · rw [part_ne m h, sub_zero]
        exact (hS.menu _).1 z
    · show 0 ≤ part m t.1 z
      by_cases h : z = t.1
      · rw [h, part_self]
        exact m0.le
      · rw [part_ne m h]
  · rw [Fintype.sum_prod_type]
    exact (Finset.sum_congr rfl fun z _ => forget_flagged S m t z).trans (hS.menu _).2

/-! ### Merging the rest -/

open Classical in
/-- **the told part stays, everything else becomes one outcome.**

* `[Nonempty (GoalFree.Likely S m)]`: `GoalFree.Likely S m` is not empty
* `S`: the situation
* `m`: the level; some outcome is as likely
* `a`, `δ`: the volumes and the delays of the parts that stay
* `B`, `D`: the volume and the delay of the one outcome for the rest

The result maps the outcomes with the case to those of a lot over a free choice and one sure
outcome. -/
noncomputable def mergeRest (S : Situation) (m : ℝ) [Nonempty (Likely S m)]
    (a δ : Likely S m → ℝ) (B D : ℝ) :
    S.Out × Bool → Σ b : Bool, (cond b (pick (Likely S m) a δ) (sure B D)).Out := fun w =>
  if h : m ≤ S.menu.reach w.1 ∧ w.2 = true then ⟨true, (⟨w.1, h.1⟩ : Likely S m)⟩
  else ⟨false, ()⟩

section Rest

variable {S : Situation} {m : ℝ} [Nonempty (Likely S m)] {a δ : Likely S m → ℝ} {B D : ℝ}

/-- the told part of a likely outcome stays.

* `[Nonempty (GoalFree.Likely S m)]`: `GoalFree.Likely S m` is not empty
* `S`: a situation (implicit)
* `m`, `B`, `D`: a number (implicit)
* `a`, `δ`: a number for each likely sequence (implicit)
* `t`: the outcome

The result is the equation. -/
theorem mergeRest_true (t : Likely S m) : mergeRest S m a δ B D (t.1, true) = ⟨true, t⟩ :=
  dite_eq_left ⟨t.2, rfl⟩

/-- what is not the told part goes to the rest.

* `[Nonempty (GoalFree.Likely S m)]`: `GoalFree.Likely S m` is not empty
* `S`: a situation (implicit)
* `m`, `B`, `D`: a number (implicit)
* `a`, `δ`: a number for each likely sequence (implicit)
* `z`: the outcome

The result is the equation. -/
theorem mergeRest_false (z : S.Out) : mergeRest S m a δ B D (z, false) = ⟨false, ()⟩ :=
  dite_eq_right fun h => Bool.noConfusion h.2

/-- only the told part of an outcome becomes this outcome.

* `[Nonempty (GoalFree.Likely S m)]`: `GoalFree.Likely S m` is not empty
* `S`: a situation (implicit)
* `m`, `B`, `D`: a number (implicit)
* `a`, `δ`: a number for each likely sequence (implicit)
* `h`: `GoalFree.mergeRest S m a δ B D w = ⟨true, t⟩`
* `w`: an outcome with the case (implicit)
* `t`: a likely outcome (implicit), with `h`: `w` becomes it

The result says which outcome and case `w` is. -/
theorem of_mergeRest_true {w : S.Out × Bool} {t : Likely S m}
    (h : mergeRest S m a δ B D w = ⟨true, t⟩) : w = (t.1, true) := by
  unfold mergeRest at h
  split_ifs at h with hc
  · have e : (⟨w.1, hc.1⟩ : Likely S m) = t := eq_of_heq (Sigma.mk.inj_iff.1 h).2
    exact Prod.ext (congrArg Subtype.val e) hc.2
  · exact absurd (congrArg Sigma.fst h) Bool.false_ne_true

/-- a sum over what becomes the likely outcome `t`.

* `[Nonempty (GoalFree.Likely S m)]`: `GoalFree.Likely S m` is not empty
* `S`: a situation (implicit)
* `m`, `B`, `D`: a number (implicit)
* `a`, `δ`: a number for each likely sequence (implicit)
* `G`: the terms
* `t`: the outcome

The result is the equation: one term is left. -/
theorem sum_rest_true (G : S.Out × Bool → ℝ) (t : Likely S m) :
    ∑ w, G w * mergeBy (mergeRest S m a δ B D) w ⟨true, t⟩ = G (t.1, true) := by
  rw [Finset.sum_eq_single (t.1, true)]
  · simp [mergeBy, mergeRest_true]
  · intro w _ hw
    have : mergeRest S m a δ B D w ≠ ⟨true, t⟩ := fun h => hw (of_mergeRest_true h)
    simp [mergeBy, this]
  · simp

/-- a sum over what becomes the rest.

* `[Nonempty (GoalFree.Likely S m)]`: `GoalFree.Likely S m` is not empty
* `S`: a situation (implicit)
* `m`, `B`, `D`: a number (implicit)
* `a`, `δ`: a number for each likely sequence (implicit)
* `G`: the terms
* `u`: the one outcome for the rest

The result is the equation: all terms without those of the told parts. -/
theorem sum_rest_false (G : S.Out × Bool → ℝ) (u : Unit) :
    ∑ w, G w * mergeBy (mergeRest S m a δ B D) w ⟨false, u⟩
      = ∑ w, G w - ∑ t : Likely S m, G (t.1, true) := by
  have tot : ∑ z : (Σ b : Bool, (cond b (pick (Likely S m) a δ) (sure B D)).Out),
      ∑ w, G w * mergeBy (mergeRest S m a δ B D) w z = ∑ w, G w := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum, (mergeBy_channel (mergeRest S m a δ B D)).2 w, mul_one]
  rw [Fintype.sum_sigma, Fintype.sum_bool] at tot
  have e1 : ∑ t : Likely S m, ∑ w, G w * mergeBy (mergeRest S m a δ B D) w ⟨true, t⟩
      = ∑ t : Likely S m, G (t.1, true) := Finset.sum_congr rfl fun t _ => sum_rest_true G t
  have e2 : ∑ v : Unit, ∑ w, G w * mergeBy (mergeRest S m a δ B D) w ⟨false, v⟩
      = ∑ w, G w * mergeBy (mergeRest S m a δ B D) w ⟨false, u⟩ :=
    Fintype.sum_unique _
  rw [← e1, ← e2, ← tot]
  exact (add_sub_cancel_left _ _).symm

end Rest

/-- **what is left after merging the rest**: with the chance `m` a free choice among the likely
outcomes, with their volumes divided by `2m`, and else one sure outcome.

* `[Nonempty (GoalFree.Likely S m)]`: `GoalFree.Likely S m` is not empty
* `hX`, `hb`, `hS`, `m0`: `GoalFree.AxiomsShared X`; `GoalFree.AxiomToldAtMost b X`; `S.Ok`; `0 < m`
* `m1`: `m < 1`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `b`: the bound for being told one of two cases (implicit), with `hb`: it is one
* `S`: the situation (implicit), with `hS`: its laws
* `m`: the level (implicit), with `m0`, `m1`: between 0 and 1; some outcome is as likely

The result: there are the volume `B` and the delay `D` of the sure outcome such that this lot has at
most the power of `S` plus `b`. -/
theorem below_lot (hX : AxiomsShared X) {b : ℝ} (hb : AxiomToldAtMost b X) {S : Situation}
    (hS : S.Ok) {m : ℝ} (m0 : 0 < m) (m1 : m < 1) [Nonempty (Likely S m)] :
    ∃ B D : ℝ, 0 < B ∧ 0 ≤ D ∧
      X (lot (fun b : Bool => cond b m (1 - m)) fun b =>
        cond b (pick (Likely S m) (fun t => S.vol t.1 / (2 * m)) fun t => S.delay t.1)
          (sure B D)) ≤ X S + b := by
  let G : S.Out × Bool → ℝ := fun w => S.vol w.1 / 2
  have Gpos : ∀ w, 0 < G w := fun w => half_pos (hS.vol w.1)
  have rest : 0 < ∑ w, G w - ∑ t : Likely S m, G (t.1, true) := by
    rw [← sum_rest_false (a := fun _ => 0) (δ := fun _ => 0) (B := 0) (D := 0) G ()]
    obtain ⟨t⟩ := ‹Nonempty (Likely S m)›
    refine Finset.sum_pos' (fun w _ => mul_nonneg (Gpos w).le ((mergeBy_channel _).1 _ _))
      ⟨(t.1, false), Finset.mem_univ _, ?_⟩
    have e : mergeRest S m (fun _ => 0) (fun _ => 0) 0 0 (t.1, false) = ⟨false, ()⟩ :=
      mergeRest_false t.1
    simp [mergeBy, e, Gpos]
  have m1' : 0 < 1 - m := by linarith
  have hD : 0 ≤ ∑ y, S.delay y := Finset.sum_nonneg fun y _ => hS.delay y
  obtain ⟨B, hB⟩ : ∃ B, (∑ w, G w - ∑ t : Likely S m, G (t.1, true)) / (1 - m) = B := ⟨_, rfl⟩
  have B0 : 0 < B := hB ▸ div_pos rest m1'
  refine ⟨B, ∑ y, S.delay y, B0, hD, ?_⟩
  have okF := ok_flagged hS m0
  have okP : (pick (Likely S m) (fun t => S.vol t.1 / (2 * m)) fun t => S.delay t.1).Ok :=
    ok_pick (fun t => div_pos (hS.vol _) (by positivity)) fun t => hS.delay _
  have okU : (sure B (∑ y, S.delay y)).Ok := ok_sure B0 hD
  have g0 : ∀ b : Bool, 0 < cond b m (1 - m) := by
    rintro (_ | _)
    exacts [m1', m0]
  have g1 : ∑ b : Bool, cond b m (1 - m) = 1 := by
    rw [Fintype.sum_bool]
    show m + (1 - m) = 1
    ring
  have a1 := hb S.Out S.vol S.delay (flagged S m) hS.vol hS.delay okF
  have a2 : X ⟨S.Out, forget (flagged S m), S.vol, S.delay⟩ ≤ X S :=
    hX.morePlans S.Out S.vol S.delay (forget (flagged S m)) S.menu hS.vol hS.delay
      (ok_forget okF) hS.menu (Menu.Sub.within fun (t : Likely S m) =>
        ⟨bestPlan S t.1, funext fun z => (forget_flagged S m t z).symm⟩)
  have okT : (⟨S.Out × Bool, flagged S m, G, fun z => S.delay z.1⟩ : Situation).Ok :=
    ⟨okF, Gpos, fun z => hS.delay _⟩
  refine (le_of_merge hX okT (ok_lot g0 g1 (ok_cond okP okU)) (mergeRest S m _ _ _ _)
    ?_ ?_ ?_).trans (a1.trans (add_le_add a2 le_rfl))
  · rintro ⟨_ | _, z⟩
    · refine Eq.trans ?_ (sum_rest_false G z).symm
      show (1 - m) * B = _
      rw [← hB, mul_div_cancel₀ _ m1'.ne']
    · refine Eq.trans ?_ (sum_rest_true G z).symm
      show m * (S.vol z.1 / (2 * m)) = S.vol z.1 / 2
      field_simp
  · rintro ⟨y, _ | _⟩
    · rw [mergeRest_false]
      exact Finset.single_le_sum (fun y _ => hS.delay y) (Finset.mem_univ y)
    · by_cases hy : m ≤ S.menu.reach y
      · rw [mergeRest_true (⟨y, hy⟩ : Likely S m)]
        exact le_refl (S.delay y)
      · have e : mergeRest S m (fun t => S.vol t.1 / (2 * m)) (fun t => S.delay t.1) B
            (∑ y, S.delay y) (y, true) = ⟨false, ()⟩ := dite_eq_right fun hc => hy hc.1
        rw [e]
        exact Finset.single_le_sum (fun y _ => hS.delay y) (Finset.mem_univ y)
  · intro i
    let t : Likely S m := i true
    refine ⟨t, ?_⟩
    rintro ⟨_ | _, z⟩
    · refine Eq.trans ?_ (sum_rest_false (fun w => (flagged S m).law t w) z).symm
      rw [(okF t).2]
      show (1 - m) * 1 = 1 - ∑ s : Likely S m, part m t.1 s.1
      rw [Finset.sum_eq_single t (fun s _ hs => part_ne m fun h => hs (Subtype.ext h))
        fun hc => absurd (Finset.mem_univ _) hc, part_self, mul_one]
    · refine Eq.trans ?_ (sum_rest_true (fun w => (flagged S m).law t w) z).symm
      show m * (pickOne (Likely S m)).law t z = part m t.1 (Subtype.val z)
      by_cases hz : z = t
      · rw [hz, pickOne_law_self (B := Likely S m), part_self, mul_one]
      · rw [pickOne_law_ne (B := Likely S m) hz, part_ne m fun h => hz (Subtype.ext h), mul_zero]

/-- one term of the sum over the likely outcomes, rewritten.

* `hm`, `hv`, `hE`: `0 < m`; `0 < v`; `0 < E`
* `m`: the level (implicit), with `hm`: positive
* `v`: the volume (implicit), with `hv`: positive
* `E`: the factor of the delay (implicit), with `hE`: positive
* `ζ`: the exponent

The result is the equation. -/
theorem term_half {m v E : ℝ} (hm : 0 < m) (hv : 0 < v) (hE : 0 < E) (ζ : ℝ) :
    m * ((v / (2 * m)) ^ (1 - ζ) * E ^ ζ) = 2 ^ ζ / 2 * (v ^ (1 - ζ) * (E * m) ^ ζ) := by
  have e : m ^ ζ * m ^ (1 - ζ) = m := by
    rw [← Real.rpow_add hm]
    simp
  have e2 : (2 : ℝ) ^ ζ * 2 ^ (1 - ζ) = 2 := by
    rw [← Real.rpow_add two_pos]
    simp
  have p := Real.rpow_pos_of_pos hm (1 - ζ)
  have p2 := Real.rpow_pos_of_pos two_pos (1 - ζ)
  rw [Real.div_rpow hv.le (by positivity), Real.mul_rpow two_pos.le hm.le,
    Real.mul_rpow hE.le hm.le]
  field_simp
  linear_combination (m ^ ζ * m ^ (1 - ζ)) * (-e2) - 2 * e

/-- the likely outcomes, each with the chance `m`, count at most a fixed multiple of the count.

* `h`, `hX`, `hb`, `hS`: `GoalFree.HasCount X ζ r`; `GoalFree.AxiomsShared X`;
  `GoalFree.AxiomToldAtMost b X`; `S.Ok`
* `m0`, `m1`: `0 < m`; `m < 1`
* `X`, `ζ`, `r`: the metric, the exponent, the rate (implicit), with `h`: `2^(ζ X)` is the count,
  `hX`: the shared axioms
* `b`: the bound for being told one of two cases (implicit), with `hb`: it is one
* `S`: the situation (implicit), with `hS`: its laws
* `m`: the level (implicit), with `m0`, `m1`: between 0 and 1

The result is the inequality; the sum runs over the likely outcomes. -/
theorem below_part (h : HasCount X ζ r) (hX : AxiomsShared X) {b : ℝ} (hb : AxiomToldAtMost b X)
    {S : Situation} (hS : S.Ok) {m : ℝ} (m0 : 0 < m) (m1 : m < 1) :
    ∑ t : Likely S m, S.vol t.1 ^ (1 - ζ) * (Real.exp (-(r * S.delay t.1)) * m) ^ ζ
      ≤ 2 ^ (ζ * b) * 2 / 2 ^ ζ * 2 ^ (ζ * X S) := by
  have q0 : (0 : ℝ) < 2 ^ ζ := Real.rpow_pos_of_pos two_pos _
  have p0 : (0 : ℝ) < 2 ^ (ζ * X S) := Real.rpow_pos_of_pos two_pos _
  rcases isEmpty_or_nonempty (Likely S m) with hE | hE
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  obtain ⟨B, D, hB, hD, le⟩ := below_lot hX hb hS m0 m1
  have okP : (pick (Likely S m) (fun t => S.vol t.1 / (2 * m)) fun t => S.delay t.1).Ok :=
    ok_pick (fun t => div_pos (hS.vol _) (by positivity)) fun t => hS.delay _
  have g0 : ∀ b : Bool, 0 < cond b m (1 - m) := by
    rintro (_ | _)
    exacts [sub_pos.2 m1, m0]
  have g1 : ∑ b : Bool, cond b m (1 - m) = 1 := by
    rw [Fintype.sum_bool]
    show m + (1 - m) = 1
    ring
  have le2 := Real.rpow_le_rpow_of_exponent_le one_le_two
    (mul_le_mul_of_nonneg_left le (zero_le_one.trans h.exponent))
  rw [h.lot _ _ _ g0 g1 (ok_cond okP (ok_sure hB hD)), Fintype.sum_bool, mul_add,
    Real.rpow_add two_pos] at le2
  have le3 : m * (2 : ℝ) ^ (ζ * X (pick (Likely S m) (fun t => S.vol t.1 / (2 * m))
      fun t => S.delay t.1)) + (1 - m) * 2 ^ (ζ * X (sure B D))
        ≤ 2 ^ (ζ * X S) * 2 ^ (ζ * b) := le2
  rw [count_pick h hX (Likely S m) (fun t => S.vol t.1 / (2 * m)) (fun t => S.delay t.1) okP.vol
    okP.delay, Finset.mul_sum] at le3
  have e : ∑ t : Likely S m, m * ((S.vol t.1 / (2 * m)) ^ (1 - ζ)
      * Real.exp (-(r * S.delay t.1)) ^ ζ) = 2 ^ ζ / 2 * ∑ t : Likely S m,
        S.vol t.1 ^ (1 - ζ) * (Real.exp (-(r * S.delay t.1)) * m) ^ ζ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => term_half m0 (hS.vol t.1) (Real.exp_pos _) ζ
  have rest : 0 ≤ (1 - m) * (2 : ℝ) ^ (ζ * X (sure B D)) :=
    mul_nonneg (sub_pos.2 m1).le (Real.rpow_pos_of_pos two_pos _).le
  have le4 : 2 ^ ζ / 2 * ∑ t : Likely S m,
      S.vol t.1 ^ (1 - ζ) * (Real.exp (-(r * S.delay t.1)) * m) ^ ζ
        ≤ 2 ^ (ζ * X S) * 2 ^ (ζ * b) := by
    rw [← e]
    linarith
  refine le_of_mul_le_mul_left (le4.trans_eq ?_) (half_pos q0)
  field_simp

/-! ### Levels of chance -/

/-- the same inequality, with a sum over all outcomes in which the others count 0.

* `h`, `hX`, `hb`, `hS`: `GoalFree.HasCount X ζ r`; `GoalFree.AxiomsShared X`;
  `GoalFree.AxiomToldAtMost b X`; `S.Ok`
* `m0`, `m1`: `0 < m`; `m < 1`
* `X`, `ζ`, `r`: the metric, the exponent, the rate (implicit), with `h`: `2^(ζ X)` is the count,
  `hX`: the shared axioms
* `b`: the bound for being told one of two cases (implicit), with `hb`: it is one
* `S`: the situation (implicit), with `hS`: its laws
* `m`: the level (implicit), with `m0`, `m1`: between 0 and 1

The result is the inequality. -/
theorem below_sum (h : HasCount X ζ r) (hX : AxiomsShared X) {b : ℝ} (hb : AxiomToldAtMost b X)
    {S : Situation} (hS : S.Ok) {m : ℝ} (m0 : 0 < m) (m1 : m < 1) :
    ∑ y, (if m ≤ S.menu.reach y then
      S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * m) ^ ζ else 0)
        ≤ 2 ^ (ζ * b) * 2 / 2 ^ ζ * 2 ^ (ζ * X S) := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun y => m ≤ S.menu.reach y) _
    (fun y => by simp)]
  exact below_part h hX hb hS m0 m1

/-- **the count of the note, up to a factor that grows with the number of levels.**

* `h`, `hX`, `hb`, `hS`: `GoalFree.HasCount X ζ r`; `GoalFree.AxiomsShared X`;
  `GoalFree.AxiomToldAtMost b X`; `S.Ok`
* `hJ`: `∀ (y : S.Out), S.menu.reach y ≠ 0 → (1 / 2) ^ J ≤ S.menu.reach y`
* `X`, `ζ`, `r`: the metric, the exponent, the rate (implicit), with `h`: `2^(ζ X)` is the count,
  `hX`: the shared axioms
* `b`: the bound for being told one of two cases (implicit), with `hb`: it is one
* `S`: the situation (implicit), with `hS`: its laws
* `J`: the number of levels (implicit), with `hJ`: a best chance that is not 0 is at least `2^(−J)`

The result is the inequality. -/
theorem levels (h : HasCount X ζ r) (hX : AxiomsShared X) {b : ℝ} (hb : AxiomToldAtMost b X)
    {S : Situation} (hS : S.Ok) {J : ℕ}
    (hJ : ∀ y, S.menu.reach y ≠ 0 → (1 / 2 : ℝ) ^ J ≤ S.menu.reach y) :
    value ζ r S ≤ 2 ^ ζ * ((J + 1) * (2 ^ (ζ * b) * 2 / 2 ^ ζ * 2 ^ (ζ * X S))) := by
  have z0 : 0 < ζ := zero_lt_one.trans_le h.exponent
  have q0 : (0 : ℝ) < 2 ^ ζ := Real.rpow_pos_of_pos two_pos _
  let term : ℕ → S.Out → ℝ := fun j y => if (1 / 2 : ℝ) ^ (j + 1) ≤ S.menu.reach y then
    S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * (1 / 2) ^ (j + 1)) ^ ζ else 0
  have t0 : ∀ j y, 0 ≤ term j y := fun j y => by
    show 0 ≤ ite _ _ _
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg (hS.vol y).le _) (Real.rpow_nonneg (by positivity) _)
    · exact le_rfl
  have key : ∀ y, S.vol y ^ (1 - ζ) * (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ
      ≤ ∑ j ∈ Finset.range (J + 1), 2 ^ ζ * term j y := by
    intro y
    by_cases hy : S.menu.reach y = 0
    · rw [hy, mul_zero, Real.zero_rpow z0.ne', mul_zero]
      exact Finset.sum_nonneg fun j _ => mul_nonneg q0.le (t0 j y)
    obtain ⟨j, h1, h2⟩ := exists_nat_pow_near_of_lt_one
      (lt_of_le_of_ne (Menu.reach_nonneg hS.menu y) (Ne.symm hy)) (Menu.reach_le_one hS.menu y)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    have hj : j < J + 1 := by
      by_contra hc
      have a : (1 / 2 : ℝ) ^ j < (1 / 2) ^ J :=
        pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
      exact absurd (h2.trans_lt a) (not_lt.2 (hJ y hy))
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => 2 ^ ζ * term j y)
      (fun j _ => mul_nonneg q0.le (t0 j y)) (Finset.mem_range.2 hj))
    have e : term j y = S.vol y ^ (1 - ζ)
        * (Real.exp (-(r * S.delay y)) * (1 / 2) ^ (j + 1)) ^ ζ := ite_eq_left h1.le
    show _ ≤ 2 ^ ζ * term j y
    rw [e]
    have a : (Real.exp (-(r * S.delay y)) * S.menu.reach y) ^ ζ
        ≤ (2 * (Real.exp (-(r * S.delay y)) * (1 / 2) ^ (j + 1))) ^ ζ := by
      refine Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le (Menu.reach_nonneg hS.menu y))
        ?_ z0.le
      calc _ ≤ Real.exp (-(r * S.delay y)) * (1 / 2) ^ j :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = _ := by rw [pow_succ]; ring
    rw [Real.mul_rpow two_pos.le (by positivity)] at a
    calc _ ≤ S.vol y ^ (1 - ζ)
          * (2 ^ ζ * (Real.exp (-(r * S.delay y)) * (1 / 2) ^ (j + 1)) ^ ζ) :=
          mul_le_mul_of_nonneg_left a (Real.rpow_nonneg (hS.vol y).le _)
      _ = _ := by ring
  calc value ζ r S ≤ ∑ y, ∑ j ∈ Finset.range (J + 1), 2 ^ ζ * term j y :=
        Finset.sum_le_sum fun y _ => key y
    _ = ∑ j ∈ Finset.range (J + 1), 2 ^ ζ * ∑ y, term j y := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ _j ∈ Finset.range (J + 1), 2 ^ ζ * (2 ^ (ζ * b) * 2 / 2 ^ ζ * 2 ^ (ζ * X S)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (below_sum h hX hb hS (by positivity)
            (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)))
          q0.le
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-! ### The same situation many times -/

/-- **the same situation `n` times, one after the other.**

* `S`: the situation
* the second argument: the number `n`

The result is a situation. -/
noncomputable def copies (S : Situation) : ℕ → Situation
  | 0 => sure 1 0
  | n + 1 => (copies S n).andThen S

/-- it is a situation with its laws.

* `n`: the number of times
* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws
* the last argument: the number of times

The result is the property. -/
theorem ok_copies {S : Situation} (hS : S.Ok) : ∀ n, (copies S n).Ok
  | 0 => ok_sure one_pos le_rfl
  | n + 1 => (ok_copies hS n).andThen hS

/-- `n` times the situation gives `n` times the power.

* `hX`, `hS`: `GoalFree.AxiomsShared X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `S`: the situation (implicit), with `hS`: its laws
* `n`: the number of times

The result is the equation. -/
theorem copies_power (hX : AxiomsShared X) {S : Situation} (hS : S.Ok) (n : ℕ) :
    X (copies S n) = n * X S := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact sureWorld_of hX
  | succ n ih =>
    show X ((copies S n).andThen S) = _
    rw [hX.oneAfterOther _ _ (ok_copies hS n) hS, ih]
    push_cast
    ring

/-- `n` times the situation: the note's count to the power `n`.

* `hS`: `S.Ok`
* `ζ`, `r`: the exponent and the rate
* `S`: the situation (implicit), with `hS`: its laws
* `n`: the number of times

The result is the equation. -/
theorem value_copies (ζ r : ℝ) {S : Situation} (hS : S.Ok) (n : ℕ) :
    value ζ r (copies S n) = value ζ r S ^ n := by
  induction n with
  | zero =>
    show value ζ r (sure 1 0) = _
    rw [value_sure, pow_zero, mul_zero, neg_zero, Real.exp_zero, Real.one_rpow, Real.one_rpow,
      mul_one]
  | succ n ih =>
    show value ζ r ((copies S n).andThen S) = _
    rw [value_andThen ζ r (ok_copies hS n) hS, ih, pow_succ]

/-- `n` times the situation needs `n` times the levels.

* `z`: an element of `(GoalFree.copies S n).Out`
* `hS`: `S.Ok`
* `hL`: `∀ (y : S.Out), S.menu.reach y ≠ 0 → (1 / 2) ^ L ≤ S.menu.reach y`
* `S`: the situation (implicit), with `hS`: its laws
* `L`: the number of levels of the situation (implicit), with `hL`: a best chance that is not 0 is
  at least `2^(−L)`
* `n`: the number of times

The result says the same of `n` times the situation with `n L`. -/
theorem reach_copies {S : Situation} (hS : S.Ok) {L : ℕ}
    (hL : ∀ y, S.menu.reach y ≠ 0 → (1 / 2 : ℝ) ^ L ≤ S.menu.reach y) (n : ℕ) :
    ∀ z, (copies S n).menu.reach z ≠ 0 → (1 / 2 : ℝ) ^ (n * L) ≤ (copies S n).menu.reach z := by
  induction n with
  | zero =>
    intro z _
    rw [zero_mul, pow_zero]
    exact (sure 1 0).menu.le_reach z ()
  | succ n ih =>
    rintro ⟨z, y⟩ hz
    have e : (copies S (n + 1)).menu.reach (z, y)
        = (copies S n).menu.reach z * S.menu.reach y := reach_andThen (ok_copies hS n) hS z y
    rw [e] at hz ⊢
    rw [Nat.succ_mul, pow_add]
    exact mul_le_mul (ih z (left_ne_zero_of_mul hz)) (hL y (right_ne_zero_of_mul hz))
      (by positivity) (Menu.reach_nonneg (ok_copies hS n).menu z)

/-- finitely many levels suffice for a situation.

* `hS`: `S.Ok`
* `S`: the situation (implicit), with `hS`: its laws

The result is the existence of their number. -/
theorem exists_level {S : Situation} (hS : S.Ok) :
    ∃ L : ℕ, ∀ y, S.menu.reach y ≠ 0 → (1 / 2 : ℝ) ^ L ≤ S.menu.reach y := by
  have one : ∀ y, ∃ L : ℕ, S.menu.reach y ≠ 0 → (1 / 2 : ℝ) ^ L ≤ S.menu.reach y := fun y => by
    by_cases hy : S.menu.reach y = 0
    · exact ⟨0, fun h => absurd hy h⟩
    · obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one
        (lt_of_le_of_ne (Menu.reach_nonneg hS.menu y) (Ne.symm hy))
        (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨L, fun _ => hL.le⟩
  choose L hL using one
  exact ⟨Finset.univ.sup L, fun y hy => (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Finset.le_sup (Finset.mem_univ y))).trans (hL y hy)⟩

open Filter Topology in
/-- a factor that grows in proportion to `n` does not matter for the `n`-th powers.

* `a0`, `b0`: `0 < a`; `0 < b`
* `a`, `b`: two numbers (implicit), with `a0`, `b0`: positive
* `c`, `L`: the numbers of the factor `c (n L + 1)` (implicit)
* `h`: for all `n` the power `a^n` is at most this factor times `b^n`

The result is `a ≤ b`. -/
theorem le_of_pow_le {a b c : ℝ} {L : ℕ} (a0 : 0 < a) (b0 : 0 < b)
    (h : ∀ n : ℕ, a ^ n ≤ c * (((n * L : ℕ) + 1) * b ^ n)) : a ≤ b := by
  by_contra hn
  push Not at hn
  have q1 : b / a < 1 := (div_lt_one a0).2 hn
  have q0 : 0 ≤ b / a := (div_pos b0 a0).le
  have t1 := (tendsto_self_mul_const_pow_of_lt_one q0 q1).const_mul (c * L)
  have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one q0 q1).const_mul c
  have t := t1.add t2
  rw [mul_zero, mul_zero, add_zero] at t
  have : (1 : ℝ) ≤ 0 := by
    refine ge_of_tendsto t (Eventually.of_forall fun n => ?_)
    have e : c * L * (n * (b / a) ^ n) + c * (b / a) ^ n
        = c * (((n * L : ℕ) + 1) * b ^ n) / a ^ n := by
      rw [div_pow]
      push_cast
      ring
    rw [e, le_div_iff₀ (pow_pos a0 n), one_mul]
    exact h n
  linarith

/-- **the count of a metric on the list is at least the count of the note's metric.**

* `h`, `hX`, `hS`: `GoalFree.HasCount X ζ r`; `GoalFree.AxiomsShared X`; `S.Ok`
* `X`, `ζ`, `r`: the metric, the exponent, the rate (implicit), with `h`: `2^(ζ X)` is the count,
  `hX`: the shared axioms
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem below (h : HasCount X ζ r) (hX : AxiomsShared X) {S : Situation} (hS : S.Ok) :
    value ζ r S ≤ 2 ^ (ζ * X S) := by
  obtain ⟨L, hL⟩ := exists_level hS
  have hb := told_of hX
  refine le_of_pow_le (c := 2 ^ ζ * (2 ^ (ζ * X twoHalves) * 2 / 2 ^ ζ)) (L := L) (value_pos ζ r hS)
    (Real.rpow_pos_of_pos two_pos _) fun n => ?_
  have a := levels h hX hb (ok_copies hS n) (reach_copies hS hL n)
  have e : (2 : ℝ) ^ (ζ * (n * X S)) = (2 ^ (ζ * X S)) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    congr 1
    ring
  rw [value_copies ζ r hS, copies_power hX hS, e] at a
  refine a.trans_eq ?_
  ring

end GoalFree

end SafeAgents
