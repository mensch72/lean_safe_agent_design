import Trial.Rules.HierProposal

/-!
# The robot's rules on a hierarchy of models: an example with two models

A coarse model has one move, and a finer model describes it. In the finer model the robot takes a
long way or a short one. The short way takes no time. The long way takes the time `log 2`, so with
the rates 1 half of a value is left when it ends. The human's only waypoint is the end of the long
way, and many goals can be reached from there. So the human is more powerful now if the robot is
more likely to take the long way.

**The variant that counts how long an action lasts can have several solutions**
(`OpenHier.moveRule`). While the robot is on the long way, the present power of the human counts. If
the robot is likely to take the long way, the human has much power now, and this time counts as
good; so the robot is likely to take it. If the robot is unlikely to take it, the human has little
power now, and this time counts as bad. In this example the rule has exactly three solutions in
each situation where the robot chooses: the long way has the probability 1/10, 1/5 or 3/5
(`solves_iff`, `follows_iff`). The one with the greatest power now has 3/5 (`picked_long`).

The data meet the laws that the theorems of `HierRule.lean`, `HierOwn.lean` and `HierProposal.lean`
ask for (`ok`, `sound`, `assistOk`), and the two models form a tree (`tree`). So these theorems are
not empty.

**Status**: an example for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained

namespace HierExample

/-! ### The data -/

/-- **The states of the two models**: 0 is the start, 1 the end of the long way, 2 the end of the
short way.

* the argument: the name of the model; `false` is the coarse one, `true` the finer one -/
abbrev Place : Bool → Type := fun _ => Fin 3

/-- **The two ways.** From the start the robot takes the long way (`true`) or the short one
(`false`). The human's only waypoint is the end of the long way. The laws under a policy are not
read, since the rule computes them; they are 0. -/
noncomputable def ways : WayModel ℝ ℝ Unit Unit Bool (Fin 3) where
  terminal x := decide (x ≠ 0)
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := {(none, 1)}
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf _ a := Meas.pure (if a then (Real.log 2, 1) else (0, 2))
  rank x := if x = 0 then 1 else 0

/-- **A rank on the situations** that every move and every hand-over lowers.

* the argument: the situation -/
def rank : Sit Bool Place → ℕ
  | [] => 0
  | ix :: up => 2 * (if (ix.2 : Fin 3) = 0 then (if ix.1 then 2 else 3) else
      (if ix.1 then 1 else 0)) + up.length

/-- **The hierarchy of the two models.** The start of the coarse model is described by the finer
one, and each end of the finer model hands over to the same end of the coarse one. -/
noncomputable def twoLevels : Hierarchy ℝ ℝ Unit Unit Bool Bool Place where
  model _ := ways
  humans _ := 1
  root := false
  parent _ := false
  depth i := if i then 1 else 0
  enter i _ := if i then none else some ⟨true, Meas.pure (0 : Fin 3)⟩
  exit _ e := Meas.pure e
  rank := rank

/-- **The data of the metric and the rule.** The exponents are `ζ = 2`, `ξ = 1`, `η = 2`, and
`β = 2`; the unit of volume and both rates are 1. At the end of the long way the human has 300
weighted goals and `V_L = 1/140`; at the end of the short way 1 goal and `V_L = 9/280`. -/
noncomputable def data : OpenHier Unit Unit Bool Bool Place where
  base := twoLevels
  aimOf _ _ _ _ a := if a then Meas.pure (Real.log 2) else 0
  par := ⟨2, 1, 2, 2, 1, 1, 1⟩
  edgeV _ s := s.head?.elim 1 fun ix => if (ix.2 : Fin 3) = 1 then 300 else 1
  edgeVL s := s.head?.elim 1 fun ix => if (ix.2 : Fin 3) = 1 then 1 / 140 else 9 / 280

/-! ### The laws of the data -/

/-- At the start of the finer model no hand-over is due.

* `up`: the chain above

The result is an equation. -/
theorem hand_start (up : Sit Bool Place) :
    twoLevels.hand ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) = none := by
  simp [hand, enterStep, twoLevels, ways]

/-- The start of the coarse model is handed over to the start of the finer one.

* `up`: the chain above

The result is an equation. -/
theorem hand_refine (up : Sit Bool Place) :
    twoLevels.hand ((⟨false, (0 : Fin 3)⟩ : Σ i, Place i) :: up) = some (Meas.pure
      ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: ⟨false, (0 : Fin 3)⟩ :: up)) := by
  simp [hand, enterStep, twoLevels, ways, Meas.map, Meas.pure]

/-- At an end the state of the model above follows, with the same name.

* `i`, `e`, `he`: the model and an end
* `j`, `up`: the chain above

The result is an equation. -/
theorem hand_end (i : Bool) {e : Fin 3} (he : e ≠ 0) (j : Σ i, Place i) (up : Sit Bool Place) :
    twoLevels.hand ((⟨i, e⟩ : Σ i, Place i) :: j :: up) =
      some (Meas.pure ((⟨false, e⟩ : Σ i, Place i) :: up)) := by
  simp [hand, exitStep, twoLevels, ways, he, Meas.map, Meas.pure]

/-- At the end of the coarsest model no hand-over is due.

* `i`, `e`, `he`: the model and an end

The result is an equation. -/
theorem hand_last (i : Bool) {e : Fin 3} (he : e ≠ 0) :
    twoLevels.hand [(⟨i, e⟩ : Σ i, Place i)] = none := by
  simp [hand, exitStep, twoLevels, ways, he]

/-- An end is terminal.

* `i`, `e`, `he`: the model and an end
* `up`: the chain above

The result is an equation. -/
theorem edge_end (i : Bool) {e : Fin 3} (he : e ≠ 0) (up : Sit Bool Place) :
    twoLevels.atEdge ((⟨i, e⟩ : Σ i, Place i) :: up) = true := by
  simp [atEdge, twoLevels, ways, he]

/-- **The robot chooses at the start of the finer model, and only there.**

* `s`: the situation

The result is an equivalence. -/
theorem moves_iff (s : Sit Bool Place) :
    data.Moves s ↔ ∃ up, s = (⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up := by
  constructor
  · rintro ⟨h, he⟩
    match s with
    | [] => exact absurd he (by simp [atEdge])
    | ⟨i, x⟩ :: up =>
      have hx : (x : Fin 3) = 0 := by
        by_contra hx
        exact absurd (edge_end i hx up) (by rw [show twoLevels.atEdge _ = false from he]; simp)
      subst hx
      cases i with
      | true => exact ⟨up, rfl⟩
      | false => exact absurd h (by simp [data, hand, enterStep, twoLevels, ways])
  · rintro ⟨up, rfl⟩
    exact ⟨hand_start up, by simp [data, atEdge, twoLevels, ways]⟩

/-- The rank of the data is the one above.

* `s`: the situation

The result is an equation. -/
theorem rank_eq (s : Sit Bool Place) : data.base.rank s = rank s := rfl

/-- **Moves and hand-overs lower the rank, and the robot has some action where it chooses.** -/
theorem ok : data.Ok where
  hand s μ hμ s' hs' := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | ⟨i, x⟩ :: up =>
      by_cases hx : (x : Fin 3) = 0
      · subst hx
        cases i with
        | true => exact absurd ((hand_start up).symm.trans hμ) (by simp)
        | false =>
          obtain rfl := Option.some.inj ((hand_refine up).symm.trans hμ)
          have h : s' = _ := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
          subst h
          rw [rank_eq, rank_eq]
          simp [rank]
          omega
      · match up with
        | [] => exact absurd ((hand_last i hx).symm.trans hμ) (by simp)
        | j :: up =>
          obtain rfl := Option.some.inj ((hand_end i hx j up).symm.trans hμ)
          have h : s' = _ := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
          subst h
          rw [rank_eq, rank_eq]
          simp [rank, hx]
          omega
  way i x up h ht _ y hy := by
    obtain ⟨up', e⟩ := (moves_iff (⟨i, x⟩ :: up)).1 ⟨h, ht⟩
    cases e
    obtain rfl := Finset.mem_singleton.1 hy
    rw [rank_eq, rank_eq]
    simp [rank]
  act i x up h ht a _ m hm := by
    obtain ⟨up', e⟩ := (moves_iff (⟨i, x⟩ :: up)).1 ⟨h, ht⟩
    cases e
    have h : m = _ := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    subst h
    rw [rank_eq, rank_eq]
    cases a <;> simp [rank]
  menu s hs he := by
    obtain ⟨up, rfl⟩ := (moves_iff s).1 ⟨hs, he⟩
    exact Finset.univ_nonempty

/-- **The two models form a tree** with the coarse one as the root. -/
theorem tree : twoLevels.IsTree where
  parent_root := rfl
  depth_lt c hc := by
    cases c with
    | true => simp [twoLevels]
    | false => exact absurd rfl hc
  enter_child i x cμ h := by
    cases i with
    | true => exact absurd h (by simp [twoLevels])
    | false =>
      obtain rfl := Option.some.inj (show some _ = some cμ from h)
      exact ⟨rfl, by simp [twoLevels]⟩

/-- **The signs of the data**: the volumes are 1, the laws are probabilities, no duration is
negative, and the values at the edge are in their ranges. -/
theorem sound : data.Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := zero_le_one
  zeta := two_pos
  humans _ := zero_lt_one
  aim i h x y a := by
    cases a with
    | true => exact (Meas.isProb_pure _).1
    | false => exact (Meas.nonNeg_iff _).2 fun _ => le_rfl
  move _ _ _ _ _ := Meas.isProb_pure _
  dur i x _ a _ m hm := by
    have h : m = _ := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    subst h
    cases a with
    | true => exact Real.log_nonneg one_le_two
    | false => exact le_rfl
  handed s μ hμ := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | ⟨i, x⟩ :: up =>
      by_cases hx : (x : Fin 3) = 0
      · subst hx
        cases i with
        | true => exact absurd ((hand_start up).symm.trans hμ) (by simp)
        | false =>
          obtain rfl := Option.some.inj ((hand_refine up).symm.trans hμ)
          exact Meas.isProb_pure _
      · match up with
        | [] => exact absurd ((hand_last i hx).symm.trans hμ) (by simp)
        | j :: up =>
          obtain rfl := Option.some.inj ((hand_end i hx j up).symm.trans hμ)
          exact Meas.isProb_pure _
  rate := zero_lt_one
  one_le_edge h s := by
    match s with
    | [] => exact le_rfl
    | ⟨i, x⟩ :: up =>
      show (1 : ℝ) ≤ if (x : Fin 3) = 1 then 300 else 1
      split_ifs <;> norm_num
  edge_pos s := by
    match s with
    | [] => exact zero_lt_one
    | ⟨i, x⟩ :: up =>
      show (0 : ℝ) < if (x : Fin 3) = 1 then 1 / 140 else 9 / 280
      split_ifs <;> norm_num

/-! ### The metric -/

/-- **The number of goals at an end** is the given one of this end, whatever stands above it.

* `p`: the policy
* `e`, `he`: the end
* `up`, `i`: the chain above, and the model

The result is an equation. -/
theorem V_end (p : Sit Bool Place → Bool → ℝ) {e : Fin 3} (he : e ≠ 0) (up : Sit Bool Place) :
    ∀ i, data.V p () ((⟨i, e⟩ : Σ i, Place i) :: up) = if e = 1 then 300 else 1 := by
  induction up with
  | nil => exact fun i => OpenHier.V_edge (N := data) p () (hand_last i he) (edge_end i he [])
  | cons j up ih =>
    intro i
    rw [OpenHier.V_hand ok p () (hand_end i he j up), Meas.expect_pure]
    exact ih false

/-- **`V_L` at an end** is the given value of this end, whatever stands above it.

* `p`: the policy
* `e`, `he`: the end
* `up`, `i`: the chain above, and the model

The result is an equation. -/
theorem VL_end (p : Sit Bool Place → Bool → ℝ) {e : Fin 3} (he : e ≠ 0) (up : Sit Bool Place) :
    ∀ i, data.VL p ((⟨i, e⟩ : Σ i, Place i) :: up) = if e = 1 then 1 / 140 else 9 / 280 := by
  induction up with
  | nil => exact fun i => OpenHier.VL_edge (N := data) p (hand_last i he) (edge_end i he [])
  | cons j up ih =>
    intro i
    rw [OpenHier.VL_hand ok p (hand_end i he j up), Meas.expect_pure]
    exact ih false

/-- What the end of the long way counts now: half of it, since the way takes the time `log 2`. -/
theorem disc_log : expFactor 1 (Real.log 2) = 1 / 2 := by
  rw [expFactor, one_mul, Real.exp_neg, Real.exp_log two_pos, one_div]

/-- **The number of goals at the start**: `1 + 75 t²` if the robot takes the long way with
probability `t`.

* `p`: the policy
* `up`: the chain above

The result is an equation. -/
theorem V_start (p : Sit Bool Place → Bool → ℝ) (up : Sit Bool Place) :
    data.V p () ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) =
      1 + 75 * p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true ^ 2 := by
  have h := OpenHier.V_move ok p () (ix := ⟨true, (0 : Fin 3)⟩) (up := up) (hand_start up) rfl
  refine h.trans ?_
  have e : (data.base.model true).ways () (0 : Fin 3) = {(none, (1 : Fin 3))} := rfl
  have m : (data.base.model true).robotMenu (0 : Fin 3) = Finset.univ := rfl
  rw [e, m, Finset.sum_singleton, Fintype.sum_bool]
  have w : (data.base.model true).wayW () ((none : Option Unit), (1 : Fin 3)) / data.par.p₀ =
      1 := by
    show (1 : ℝ) * 1 / 1 = 1
    norm_num
  have a1 : Meas.expect (data.aimOf true () (0 : Fin 3) (none, (1 : Fin 3)) true)
      (expFactor data.par.ωH) = 1 / 2 := by
    show Meas.expect (Meas.pure (Real.log 2)) (expFactor 1) = 1 / 2
    rw [Meas.expect_pure, disc_log]
  have a2 : Meas.expect (data.aimOf true () (0 : Fin 3) (none, (1 : Fin 3)) false)
      (expFactor data.par.ωH) = 0 := Meas.expect_zero _
  have v : data.V p () ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up) = 300 :=
    V_end p (by decide) up true
  rw [w, a1, a2, v]
  show 1 + termReal 2 1 _ * 300 = _
  rw [termReal, Real.one_rpow, one_mul, Real.rpow_two]
  ring

/-- **The power now** is half the logarithm of the number of goals, for the only human.

* `p`: the policy
* `s`: the situation

The result is an equation. -/
theorem P_eq (p : Sit Bool Place → Bool → ℝ) (s : Sit Bool Place) :
    data.P p s = 1 / 2 * Real.logb 2 (data.V p () s) := by
  have h : data.P p s = levelP 1 (fun _ : Unit => (1 : ℝ)) fun _ => levelI 2 (data.V p () s) :=
    OpenHier.P_eq (N := data) p s
  rw [h, levelP_const one_ne_zero, Fintype.card_unit, Nat.cast_one, Real.logb_one, mul_zero,
    sub_zero, levelI]

/-- The weight of the power now in the rule: 1 over the number of goals.

* `p`: the policy
* `s`: the situation
* `hV`: the number of goals is positive

The result is an equation. -/
theorem weight_now (p : Sit Bool Place → Bool → ℝ) (s : Sit Bool Place)
    (hV : 0 < data.V p () s) : (2 : ℝ) ^ (-(2 * data.P p s)) = (data.V p () s)⁻¹ := by
  have e : -(2 * (1 / 2 * Real.logb 2 (data.V p () s))) = -Real.logb 2 (data.V p () s) := by ring
  rw [P_eq, e, Real.rpow_neg two_pos.le, Real.rpow_logb two_pos (by norm_num) hV]

/-- The weight of an action in the rule is 1 over the mean that stands in its value.

* `hx`: `0 < x`
* `x`: the mean, a positive number

The result is an equation. -/
theorem exp_level {x : ℝ} (hx : 0 < x) :
    Real.exp (Real.log 2 * (2 * levelL 2 x)) = x⁻¹ := by
  have h : Real.log 2 * (2 * levelL 2 x) = -Real.log x := by
    rw [levelL, Real.logb]
    field_simp
  rw [h, Real.exp_neg, Real.exp_log hx]

/-- **The weights of the two ways** at the start of the finer model, if the robot takes the long way
with probability `t`: `1/(1/(2V) + 1/280)` for the long way, with `V = 1 + 75 t²`, and `280/9` for
the short one.

* `p`: the policy
* `up`: the chain above

The result is a pair of equations. -/
theorem weights (p : Sit Bool Place → Bool → ℝ) (up : Sit Bool Place) :
    let s : Sit Bool Place := (⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up
    Real.exp (data.moveRule.score p s true) =
        ((1 + 75 * p s true ^ 2)⁻¹ * (1 / 2) + 1 / 2 * (1 / 140))⁻¹ ∧
      Real.exp (data.moveRule.score p s false) = 280 / 9 := by
  intro s
  have hV : 0 < 1 + 75 * p s true ^ 2 := by positivity
  have hw := weight_now p s (by rw [V_start]; exact hV)
  rw [V_start] at hw
  have q1 : data.QMove p s true = levelL 2 ((2 : ℝ) ^ (-(2 * data.P p s)) * stayExp 1 (Real.log 2) +
      expFactor 1 (Real.log 2) * data.VL p ((⟨true, (1 : Fin 3)⟩ : Σ i, Place i) :: up)) :=
    (OpenHier.QMove_eq ok p ⟨true, (0 : Fin 3)⟩ up true).trans
      (congrArg (levelL 2) (Meas.expect_pure (Real.log 2, (1 : Fin 3)) _))
  have q2 : data.QMove p s false = levelL 2 ((2 : ℝ) ^ (-(2 * data.P p s)) * stayExp 1 0 +
      expFactor 1 0 * data.VL p ((⟨true, (2 : Fin 3)⟩ : Σ i, Place i) :: up)) :=
    (OpenHier.QMove_eq ok p ⟨true, (0 : Fin 3)⟩ up false).trans
      (congrArg (levelL 2) (Meas.expect_pure ((0 : ℝ), (2 : Fin 3)) _))
  have d0 : expFactor 1 0 = 1 := by rw [expFactor, mul_zero, neg_zero, Real.exp_zero]
  constructor
  · show Real.exp (Real.log 2 * (2 * data.QMove p s true)) = _
    rw [q1, hw, stayExp, disc_log, VL_end p (by decide) up true, ite_eq_left rfl,
      show (1 - 1 / 2) / 1 = (1 / 2 : ℝ) by norm_num, exp_level (by positivity)]
  · show Real.exp (Real.log 2 * (2 * data.QMove p s false)) = _
    rw [q2, stayExp, d0, VL_end p (by decide) up true, ite_eq_right (by decide), sub_self, zero_div,
      mul_zero, zero_add, one_mul, exp_level (by norm_num)]
    norm_num

/-- **The equation for the probability `t` of the long way.** A law on the two ways solves the rule
at the start of the finer model exactly if `t` is 1/10, 1/5 or 3/5.

* `p`: the policy
* `up`: the chain above

The result is an equivalence. -/
theorem solves_iff (p : Sit Bool Place → Bool → ℝ) (up : Sit Bool Place) :
    let s : Sit Bool Place := (⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up
    data.moveRule.SolvesAt p s ↔
      p s false = 1 - p s true ∧ (p s true = 1 / 10 ∨ p s true = 1 / 5 ∨ p s true = 3 / 5) := by
  intro s
  have hm : data.moveRule.menu s = (Finset.univ : Finset Bool).toList := rfl
  have hsum : ∀ f : Bool → ℝ, ((data.moveRule.menu s).map f).sum = f true + f false := fun f => by
    rw [hm, Finset.sum_map_toList, Fintype.sum_bool]
  have hmem : ∀ a, a ∈ data.moveRule.menu s := fun a => by
    rw [hm, Finset.mem_toList]
    exact Finset.mem_univ a
  obtain ⟨w1, w2⟩ := weights p up
  set t := p s true with ht
  have hV : 0 < 1 + 75 * t ^ 2 := by positivity
  -- the rule for the long way, as an equation for its probability
  have key : t = ((1 + 75 * t ^ 2)⁻¹ * (1 / 2) + 1 / 2 * (1 / 140))⁻¹ /
      (((1 + 75 * t ^ 2)⁻¹ * (1 / 2) + 1 / 2 * (1 / 140))⁻¹ + 280 / 9) ↔
        (t - 1 / 10) * (t - 1 / 5) * (t - 3 / 5) = 0 := by
    have e : ((1 + 75 * t ^ 2)⁻¹ * (1 / 2) + 1 / 2 * (1 / 140))⁻¹ =
        280 * (1 + 75 * t ^ 2) / (141 + 75 * t ^ 2) := by
      field_simp
      ring
    have h1 : 0 < 141 + 75 * t ^ 2 := by positivity
    rw [e, eq_div_iff (by positivity)]
    constructor
    · intro h
      field_simp at h
      linarith
    · intro h
      field_simp
      linarith
  have roots : (t - 1 / 10) * (t - 1 / 5) * (t - 3 / 5) = 0 ↔
      t = 1 / 10 ∨ t = 1 / 5 ∨ t = 3 / 5 := by
    rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero, or_assoc]
  constructor
  · rintro ⟨⟨_, _, h1⟩, h2⟩
    rw [hsum] at h1
    refine ⟨by linarith, roots.1 (key.1 ?_)⟩
    have h := h2 true (hmem true)
    rw [hsum, w1, w2] at h
    exact h
  · rintro ⟨h1, h2⟩
    have h3 := key.2 (roots.2 h2)
    have ht0 : 0 ≤ t := by rcases h2 with h | h | h <;> rw [h] <;> norm_num
    have ht1 : t ≤ 1 := by rcases h2 with h | h | h <;> rw [h] <;> norm_num
    have hw : 0 < ((1 + 75 * t ^ 2)⁻¹ * (1 / 2) + 1 / 2 * (1 / 140) : ℝ)⁻¹ := by positivity
    refine ⟨⟨fun a => ?_, fun a ha => absurd (hmem a) ha, ?_⟩, fun a _ => ?_⟩
    · cases a with
      | true => exact ht0
      | false => exact h1 ▸ sub_nonneg.2 ht1
    · rw [hsum, h1]
      exact add_sub_cancel _ _
    · rw [hsum, w1, w2]
      cases a with
      | true => rw [w1]; exact h3
      | false =>
        rw [w2, h1, eq_div_iff (by positivity), sub_mul, one_mul, sub_eq_iff_eq_add]
        have h4 := (eq_div_iff (by positivity)).1 h3
        linarith

/-- **The policies that follow the variant that counts how long an action lasts** are those with
one of the three probabilities 1/10, 1/5 and 3/5 of the long way in each situation where the robot
chooses.

* `p`: the policy

The result is an equivalence. -/
theorem follows_iff (p : Sit Bool Place → Bool → ℝ) :
    data.moveRule.Follows p ↔ ∀ up : Sit Bool Place,
      let s : Sit Bool Place := (⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up
      p s false = 1 - p s true ∧ (p s true = 1 / 10 ∨ p s true = 1 / 5 ∨ p s true = 3 / 5) := by
  constructor
  · exact fun h up => (solves_iff p up).1 (h _ ((moves_iff _).2 ⟨up, rfl⟩))
  · intro h s hs
    obtain ⟨up, rfl⟩ := (moves_iff s).1 hs
    exact (solves_iff p up).2 (h up)

/-- **Three solutions**: for each of the three probabilities the policy that takes the long way with
it, in every situation, follows the rule.

* `t`, `ht`: the probability

The result is a proposition. -/
theorem three_solutions {t : ℝ} (ht : t = 1 / 10 ∨ t = 1 / 5 ∨ t = 3 / 5) :
    data.moveRule.Follows fun _ a => if a then t else 1 - t :=
  (follows_iff _).2 fun _ => ⟨rfl, ht⟩

/-- **The solution with the greatest power now** takes the long way with probability 3/5. By
`OpenHier.moveRule_picked` there is exactly one policy that is picked in this way.

* `p`, `hp`: the policy that is picked by the greatest power now
* `up`: the chain above

The result is an equation. -/
theorem picked_long {p : Sit Bool Place → Bool → ℝ} (hp : data.moveRule.Picked [data.P] p)
    (up : Sit Bool Place) : p ((⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up) true = 3 / 5 := by
  set s : Sit Bool Place := (⟨true, (0 : Fin 3)⟩ : Σ i, Place i) :: up with hs
  have hm : data.Moves s := (moves_iff s).2 ⟨up, rfl⟩
  obtain ⟨-, h⟩ := (solves_iff p up).1 (hp.1 s hm)
  let q : Bool → ℝ := fun a => if a then 3 / 5 else 1 - 3 / 5
  have hq : data.moveRule.SolvesAt (Function.update p s q) s := by
    refine (solves_iff _ up).2 ?_
    show Function.update p s q s false = 1 - Function.update p s q s true ∧ _
    rw [Function.update_self]
    exact ⟨rfl, Or.inr (Or.inr rfl)⟩
  have hb : data.P (Function.update p s q) s ≤ data.P p s := by
    have h := hp.2 s hm q hq
    rcases h with h | ⟨h, -⟩
    · have h' : data.P (Function.update p s q) s < data.P (Function.update p s (p s)) s := h
      rw [Function.update_eq_self] at h'
      exact h'.le
    · have h' : data.P (Function.update p s q) s = data.P (Function.update p s (p s)) s := h
      rw [Function.update_eq_self] at h'
      exact h'.le
  rw [P_eq, P_eq, V_start, V_start, ← hs, Function.update_self] at hb
  have hb' := (Real.logb_le_logb one_lt_two (by positivity) (by positivity)).1
    (le_of_mul_le_mul_left hb one_half_pos)
  have hq' : q true = 3 / 5 := rfl
  rw [hq'] at hb'
  rcases h with h | h | h
  · exact absurd hb' (by rw [← hs] at h; rw [h]; norm_num)
  · exact absurd hb' (by rw [← hs] at h; rw [h]; norm_num)
  · exact h

/-! ### The proposed rule on the same models -/

/-- **Data for the proposed rule.** There is one type of the principal, who gains 1 at the end of
the long way, and whose present goal is this end; the overseer has nothing to choose and may want to
prevent the end of the short way, which is also the harm. -/
noncomputable def assistData : HierProposal Unit Unit Bool Unit Unit Unit Bool Place where
  hier := data
  types := Finset.univ
  belief _ _ := 1
  given _ _ _ a := Meas.pure (if a then (Real.log 2, (1 : Fin 3)) else (0, (2 : Fin 3)))
  gain _ _ := 0
  rate := 1
  edgeGain _ s := s.head?.elim 0 fun ix => if (ix.2 : Fin 3) = 1 then 1 else 0
  principal := ()
  goal _ := ()
  aim _ _ _ _ := (none, (1 : Fin 3))
  met _ s := s.head?.elim false fun ix => decide ((ix.2 : Fin 3) = 1)
  enough _ := 1 / 2
  orders _ _ := [()]
  ordered _ _ a _ := Meas.pure (if a then (Real.log 2, (1 : Fin 3)) else (0, (2 : Fin 3)))
  cells := [fun s => s.head?.elim false fun ix => decide ((ix.2 : Fin 3) = 2)]
  harmful s := s.head?.elim false fun ix => decide ((ix.2 : Fin 3) = 2)

/-- **The data for the proposed rule meet the laws** that `HierProposal.obeys_exactly_one` and
`HierProposal.own_picked` ask for; the latter also asks for `sound`. -/
theorem assistOk : assistData.Ok where
  hier := ok
  given θ _ s hs a ha := by
    obtain ⟨up, rfl⟩ := (moves_iff s).1 hs
    exact ok.act true (0 : Fin 3) up (hand_start up) rfl a ha
  aim _ i x up hs := by
    obtain ⟨up', e⟩ := (moves_iff _).1 hs
    cases e
    exact Finset.mem_singleton_self _

end HierExample

end SafeAgents
