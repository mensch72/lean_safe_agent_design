import Trial.Rules.EndlessRuleExists

/-!
# Where situations recur, three policies may be consistent with the note's rule (trial)

A robot is in a room. Each move takes the same time. The robot may stay, and then the same situation
comes back; or it may leave for good, to a place where long-term power is low (`V_L = 15`; staying
for ever would give `V_L = 1`). The human's power in the room is 0, whatever the robot does. The
robot's policy gives the chance of staying, the same each time.

The note's rule with `β = 2η` makes the robot leave the more often the worse staying is. How good
staying is depends on how often the robot will leave later. So a robot that expects to leave soon
has less reason to stay now.

**`steady_iff`**: with a discount of `13/16` per move exactly three policies are consistent: the
robot stays with chance `4/5`, `25/26` or `64/65`. In the room `V_L` is then `15/2`, `3` or `15/8`,
so long-term power differs, too.

Where every play ends there is exactly one consistent policy (`OpenHier.consistent_exactly_one`).
So where situations recur something has to be added that tells which of the three is meant.
`Trial/Rules/EndlessRuleExampleCut.lean` looks at one candidate, the limit of plays that are cut off
later and later.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.OpenHier.EndlessExample

open Hierarchy Constrained

/-- The states of the only model: `true` is the room, `false` the place outside.

* the argument: the name of the model; there is only one -/
abbrev Room (_ : Unit) : Type := Bool

/-- **The room.** The robot may stay (`true`) or leave (`false`); each move takes the time `d` with
`e^(−d) = 13/16`. The human has no waypoints. The laws under a policy are not read; they are 0. -/
noncomputable def room : WayModel ℝ ℝ Unit Unit Bool Bool where
  terminal x := !x
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf _ a := Meas.pure (Real.log (16 / 13), a)
  rank x := if x then 1 else 0

/-- **The hierarchy with this one model.** -/
noncomputable def oneModel : Hierarchy ℝ ℝ Unit Unit Bool Unit Room where
  model _ := room
  humans _ := 1
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank := List.length

/-- **The data of the metric and the rule.** The exponents are `ζ = 2`, `ξ = 1`, `η = 1`, and
`β = 2`; the unit of volume and both rates are 1. Outside `V_L = 15`. -/
noncomputable def data : OpenHier Unit Unit Bool Unit Room where
  base := oneModel
  aimOf _ _ _ _ _ := 0
  par := ⟨2, 1, 1, 2, 1, 1, 1⟩
  edgeV _ _ := 1
  edgeVL _ := 15

/-- The situation in the room. -/
def home : Sit Unit Room := [⟨(), true⟩]

/-- The situation outside. -/
def away : Sit Unit Room := [⟨(), false⟩]

/-- The two situations of a play. -/
def places : Finset (Sit Unit Room) := {home, away}

/-! ### The laws of the data -/

/-- No hand-over is due in the two situations.

* `x`: the state

The result is an equation. -/
theorem hand_none (x : Bool) : oneModel.hand [(⟨(), x⟩ : Σ i, Room i)] = none := by
  cases x <;> simp [hand, enterStep, exitStep, oneModel, room]

/-- Hand-overs lower the rank: they shorten the chain. -/
theorem handLaw : oneModel.HandLaw := by
  intro s μ hμ s' hs'
  match s with
  | [] => exact absurd hμ (by simp [hand])
  | ⟨_, x⟩ :: [] => exact absurd ((hand_none x).symm.trans hμ) (by simp)
  | ⟨_, x⟩ :: j :: up =>
    cases x with
    | true => exact absurd hμ (by simp [hand, enterStep, oneModel, room])
    | false =>
      have e : oneModel.hand ((⟨(), false⟩ : Σ i, Room i) :: j :: up) =
          some (Meas.pure ((⟨(), false⟩ : Σ i, Room i) :: up)) := by
        simp [hand, exitStep, oneModel, room, Meas.map, Meas.pure]
      obtain rfl := Option.some.inj (e.symm.trans hμ)
      have h : s' = _ := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
      subst h
      exact Nat.lt_succ_self _

/-- The robot chooses in the room. -/
theorem moves_home : data.Moves home :=
  ⟨hand_none true, by simp [data, home, atEdge, oneModel, room]⟩

/-- Outside is the edge. -/
theorem edge_away : data.base.atEdge away = true := by simp [data, away, atEdge, oneModel, room]

/-- The robot does not choose outside. -/
theorem not_moves_away : ¬ data.Moves away := fun h => by
  have := h.2
  rw [edge_away] at this
  exact absurd this (by simp)

/-- **The signs of the data**: the laws are probabilities, the moves take time, and the values at
the edge are in their ranges. -/
theorem sound : data.Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := zero_le_one
  zeta := two_pos
  humans _ := zero_lt_one
  aim _ _ _ _ _ := (Meas.nonNeg_iff _).2 fun _ => le_rfl
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ a _ m hm := by
    have h : m = _ := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    subst h
    exact Real.log_nonneg (by norm_num)
  handed s μ hμ := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | ⟨_, x⟩ :: [] => exact absurd ((hand_none x).symm.trans hμ) (by simp)
    | ⟨_, x⟩ :: j :: up =>
      cases x with
      | true => exact absurd hμ (by simp [data, hand, enterStep, oneModel, room])
      | false =>
        have e : oneModel.hand ((⟨(), false⟩ : Σ i, Room i) :: j :: up) =
            some (Meas.pure ((⟨(), false⟩ : Σ i, Room i) :: up)) := by
          simp [hand, exitStep, oneModel, room, Meas.map, Meas.pure]
        obtain rfl := Option.some.inj (e.symm.trans hμ)
        exact Meas.isProb_pure _
  rate := zero_lt_one
  one_le_edge _ _ := le_rfl
  edge_pos _ := by norm_num [data]

/-- A situation of the set where the robot chooses is the one in the room.

* `s`, `hs`, `hm`: the situation

The result is an equation. -/
theorem eq_home {s : Sit Unit Room} (hs : s ∈ places) (hm : data.Moves s) : s = home := by
  rcases Finset.mem_insert.1 hs with h | h
  · exact h
  · exact absurd ((Finset.mem_singleton.1 h) ▸ hm) not_moves_away

/-- The play does not leave the two situations. -/
theorem staysIn : data.StaysIn places where
  hand s hs μ hμ := by
    rcases Finset.mem_insert.1 hs with h | h
    · exact absurd ((hand_none true).symm.trans (h ▸ hμ)) (by simp)
    · exact absurd ((hand_none false).symm.trans ((Finset.mem_singleton.1 h) ▸ hμ)) (by simp)
  move ix up hs hm a _ m hm' := by
    have e := eq_home hs hm
    cases e
    have h : m = _ := Finset.mem_singleton.1 (Finsupp.support_single_subset hm')
    subst h
    cases a
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact Finset.mem_insert_self _ _
  way ix up _ _ _ y hy := absurd hy (Finset.notMem_empty y)

/-- Every move takes time. -/
theorem timeRuns : data.TimeRuns places := fun ix up hs hm a _ => by
  have e := eq_home hs hm
  cases e
  exact Or.inl ⟨(Real.log (16 / 13), a), by simp [data, oneModel, room, Meas.pure],
    Real.log_pos (by norm_num)⟩

/-! ### The equations in the room -/

/-- The discount of a move is `13/16`. -/
theorem disc_move : discExp 1 (Real.log (16 / 13)) = 13 / 16 := by
  rw [discExp, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The weight of the time of a move is `3/16`. -/
theorem stay_move : stayExp 1 (Real.log (16 / 13)) = 3 / 16 := by
  rw [stayExp, disc_move]
  norm_num

/-- After a move the value is that of the landing.

* `W`: the values of `V_L`
* `a`: the action

The result is an equation. -/
theorem after_home (W : Sit Unit Room → ℝ) (a : Bool) : data.after W home a = W [⟨(), a⟩] :=
  Meas.expect_pure _ _

/-- With no goals but the trivial one the power of the human is 0.

* `V`, `h`: numbers that are 1 in the room

The result is an equation. -/
theorem power_home {V : Unit → Sit Unit Room → ℝ} (h : ∀ k, V k home = 1) :
    data.powerOf V home = 0 := by
  have e : ∀ k, levelI data.par.ζ (V k home) = 0 := fun k => by
    rw [h k, levelI, Real.logb_one, mul_zero]
  unfold powerOf levelP
  simp only [e, mul_zero, neg_zero, Real.rpow_zero, mul_one]
  simp [data, oneModel]

/-- What a move adds in the room, with the discounted value of the landing.

* `V`, `h`: numbers of goals that are 1 in the room
* `W`: the values of `V_L`
* `a`: the action

The result is an equation. -/
theorem lowAfter_home {V : Unit → Sit Unit Room → ℝ} (h : ∀ k, V k home = 1)
    (W : Sit Unit Room → ℝ) (a : Bool) :
    data.lowAfter V W (⟨(), true⟩ : Σ i, Room i) [] a = 3 / 16 + 13 / 16 * W [⟨(), a⟩] := by
  refine (Meas.expect_pure _ _).trans ?_
  show (2 : ℝ) ^ (-(1 * data.powerOf V home)) * stayExp 1 (Real.log (16 / 13)) +
    discExp 1 (Real.log (16 / 13)) * W [⟨(), a⟩] = _
  rw [power_home h, disc_move, stay_move]
  norm_num

/-- **The rule in the room**: the robot stays with chance `15² / (15² + w²)`, where `w` is the value
of `V_L` in the room and 15 the one outside.

* `W`, `h1`, `h2`: the values of `V_L`

The result is the chance of staying and the chance of leaving. -/
theorem rule_home {W : Sit Unit Room → ℝ} (h1 : 0 < W home) (h2 : W away = 15) :
    data.ruleOf W home true = 225 / (225 + W home ^ 2) ∧
      data.ruleOf W home false = W home ^ 2 / (225 + W home ^ 2) := by
  have hpos : ∀ a ∈ (Finset.univ : Finset Bool), 0 < data.after W home a := fun a _ => by
    rw [after_home]
    cases a
    · exact (show (0 : ℝ) < 15 by norm_num).trans_eq h2.symm
    · exact h1
  have key : ∀ a : Bool, data.ruleOf W home a = data.after W home a ^ (-((2 : ℝ) / 1)) /
      ∑ c ∈ (Finset.univ : Finset Bool), data.after W home c ^ (-((2 : ℝ) / 1)) := fun a =>
    softRule_levelL 2 1 hpos (Finset.mem_univ a)
  have e1 : data.after W home true = W home := after_home W true
  have e2 : data.after W home false = 15 := (after_home W false).trans h2
  have p1 : ∀ x : ℝ, 0 < x → x ^ (-((2 : ℝ) / 1)) = (x ^ 2)⁻¹ := fun x hx => by
    rw [div_one, Real.rpow_neg hx.le, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : 0 < W home ^ 2 := by positivity
  constructor
  · rw [key, Fintype.sum_bool, e1, e2, p1 _ h1, p1 _ (by norm_num)]
    field_simp
    ring
  · rw [key, Fintype.sum_bool, e1, e2, p1 _ h1, p1 _ (by norm_num)]
    field_simp
    ring

/-- The numbers of goals are 1 in both situations.

* `p`: the policy
* `V`, `h`: numbers that solve the recursion
* `k`: the human

The result is an equation. -/
theorem counts_one {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    (h : data.CountsOn places p V) (k : Unit) : V k home = 1 := by
  rw [show V k home = _ from h.move k (⟨(), true⟩ : Σ i, Room i) [] (Finset.mem_insert_self _ _)
    moves_home]
  exact add_eq_left.2 Finset.sum_empty

/-- **The equation for `V_L` in the room.**

* `p`: the policy
* `V`, `W`, `hV`, `h`: the numbers of the metric for the policy

The result is an equation. -/
theorem low_home {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (hV : data.CountsOn places p V) (h : data.LowsOn places p V W) :
    W home = p home true * (3 / 16 + 13 / 16 * W home) +
      p home false * (3 / 16 + 13 / 16 * 15) := by
  have h2 : W away = 15 := h.edge away (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    (hand_none false) edge_away
  have e := h.move (⟨(), true⟩ : Σ i, Room i) [] (Finset.mem_insert_self _ _) moves_home
  rw [show (⟨(), true⟩ : Σ i, Room i) :: [] = home from rfl] at e
  refine e.trans ((Fintype.sum_bool _).trans ?_)
  rw [lowAfter_home (counts_one hV), lowAfter_home (counts_one hV), ← h2]
  rfl

/-! ### Exactly three consistent policies -/

/-- **The value of `V_L` in the room is one of three numbers**, if the policy is consistent.

* `p`, `V`, `W`, `h`: a consistent policy with its numbers

The result is that `V_L` is `15/8`, `3` or `15/2`, and that the chance of staying follows from it.
-/
theorem steady_home {p : Sit Unit Room → Bool → ℝ} {V : Unit → Sit Unit Room → ℝ}
    {W : Sit Unit Room → ℝ} (h : data.Steady places p V W) :
    (W home = 15 / 8 ∨ W home = 3 ∨ W home = 15 / 2) ∧
      p home true = 225 / (225 + W home ^ 2) ∧ p home false = W home ^ 2 / (225 + W home ^ 2) := by
  have hF : home ∈ places := Finset.mem_insert_self _ _
  have h1 : 0 < W home := h.lows.pos home hF
  have h2 : W away = 15 := h.lows.edge away
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (hand_none false) edge_away
  obtain ⟨r1, r2⟩ := rule_home h1 h2
  have e1 := (h.rule home hF moves_home true).trans r1
  have e2 := (h.rule home hF moves_home false).trans r2
  refine ⟨?_, e1, e2⟩
  have e := low_home h.counts h.lows
  rw [e1, e2] at e
  have h3 : 0 < 225 + W home ^ 2 := by positivity
  have hroot : (8 * W home - 15) * ((W home - 3) * (2 * W home - 15)) = 0 := by
    field_simp at e
    linarith
  rcases mul_eq_zero.1 hroot with h4 | h4
  · exact Or.inl (by linarith)
  · rcases mul_eq_zero.1 h4 with h5 | h5
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

/-- The values of `V_L` with a given value in the room, and 15 elsewhere.

* `w`: the value in the room
* the second argument: the situation -/
def vals (w : ℝ) : Sit Unit Room → ℝ
  | [⟨_, true⟩] => w
  | _ => 15

/-- **Each of the three values belongs to a consistent policy.**

* `p`: a policy
* `w`, `hw`: one of the three values
* `h1`, `h2`: the chances of staying and leaving that belong to it

The result is that the policy is consistent, with the number of goals 1 and with this value of `V_L`
in the room. -/
theorem steady_of_value {p : Sit Unit Room → Bool → ℝ} {w : ℝ}
    (hw : w = 15 / 8 ∨ w = 3 ∨ w = 15 / 2) (h1 : p home true = 225 / (225 + w ^ 2))
    (h2 : p home false = w ^ 2 / (225 + w ^ 2)) :
    data.Steady places p (fun _ _ => 1) (vals w) := by
  have hpos : 0 < w := by rcases hw with h | h | h <;> rw [h] <;> norm_num
  have hcount : data.CountsOn places p fun _ _ => 1 :=
    ⟨fun _ _ _ => le_rfl, fun _ s hs μ hμ => by
      have := staysIn.hand s hs μ hμ
      rcases Finset.mem_insert.1 hs with h | h
      · exact absurd ((hand_none true).symm.trans (h ▸ hμ)) (by simp)
      · exact absurd ((hand_none false).symm.trans ((Finset.mem_singleton.1 h) ▸ hμ)) (by simp),
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => (add_eq_left.2 Finset.sum_empty).symm⟩
  refine ⟨hcount, ⟨fun s hs => ?_, fun s hs μ hμ => ?_, fun s hs _ he => ?_, fun ix up hs hm => ?_⟩,
    fun s hs hm a => ?_⟩
  · rcases Finset.mem_insert.1 hs with h | h
    · exact h ▸ hpos
    · exact (Finset.mem_singleton.1 h) ▸ (show (0 : ℝ) < 15 by norm_num)
  · rcases Finset.mem_insert.1 hs with h | h
    · exact absurd ((hand_none true).symm.trans (h ▸ hμ)) (by simp)
    · exact absurd ((hand_none false).symm.trans ((Finset.mem_singleton.1 h) ▸ hμ)) (by simp)
  · rcases Finset.mem_insert.1 hs with h | h
    · rw [h] at he
      exact absurd (moves_home.2.symm.trans he) (by simp)
    · exact (Finset.mem_singleton.1 h) ▸ rfl
  · have e := eq_home hs hm
    cases e
    refine Eq.trans ?_ (Fintype.sum_bool _).symm
    rw [lowAfter_home fun _ => rfl, lowAfter_home fun _ => rfl]
    show w = p home true * (3 / 16 + 13 / 16 * w) + p home false * (3 / 16 + 13 / 16 * 15)
    rw [h1, h2]
    rcases hw with h | h | h <;> rw [h] <;> norm_num
  · rw [eq_home hs hm]
    obtain ⟨r1, r2⟩ := rule_home (W := vals w) hpos rfl
    cases a
    · exact h2.trans r2.symm
    · exact h1.trans r1.symm

/-- **Exactly three policies are consistent with the note's rule**: the robot stays with chance
`4/5`, `25/26` or `64/65`, and otherwise leaves.

* `p`: a policy

The result is an equivalence; only the law in the room matters. -/
theorem steady_iff (p : Sit Unit Room → Bool → ℝ) :
    (∃ V W, data.Steady places p V W) ↔
      (p home true = 4 / 5 ∨ p home true = 25 / 26 ∨ p home true = 64 / 65) ∧
        p home false = 1 - p home true := by
  constructor
  · rintro ⟨V, W, h⟩
    obtain ⟨hw, h1, h2⟩ := steady_home h
    rcases hw with h3 | h3 | h3
    · rw [h3] at h1 h2
      exact ⟨Or.inr (Or.inr (h1.trans (by norm_num))), by rw [h1, h2]; norm_num⟩
    · rw [h3] at h1 h2
      exact ⟨Or.inr (Or.inl (h1.trans (by norm_num))), by rw [h1, h2]; norm_num⟩
    · rw [h3] at h1 h2
      exact ⟨Or.inl (h1.trans (by norm_num)), by rw [h1, h2]; norm_num⟩
  · rintro ⟨h | h | h, h'⟩
    · exact ⟨_, _, steady_of_value (w := 15 / 2) (Or.inr (Or.inr rfl)) (h.trans (by norm_num))
        (by rw [h', h]; norm_num)⟩
    · exact ⟨_, _, steady_of_value (w := 3) (Or.inr (Or.inl rfl)) (h.trans (by norm_num))
        (by rw [h', h]; norm_num)⟩
    · exact ⟨_, _, steady_of_value (w := 15 / 8) (Or.inl rfl) (h.trans (by norm_num))
        (by rw [h', h]; norm_num)⟩

end SafeAgents.OpenHier.EndlessExample
