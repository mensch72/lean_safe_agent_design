import Trial.Power.RefineTimeRandom
import SafeAgents.Power.CompoundSingle

/-!
# An example in which the assumed rate of unrecorded events decides what is better

A museum closes in an hour and a half. A visitor can wait an hour and then choose between three
rooms (`late`), or choose between two rooms at once (`early`). Either way the visitor stays in the
chosen room until the end. Later things count as much as earlier ones (`ω_H = 0`).

* **The coarse count prefers to wait**, for every exponent and every yardstick of volume
  (`coarse_order`): with the yardstick 1 it is 7 against 5.
* **Unrecorded events at the rate `λ` per hour** (`rate_late`, `rate_early`): the mean of the count
  is `7 + 5 λ/2` against `5 + 3 λ`. So the two rooms at once are better if and only if more than
  four events an hour are missing in the model (`rate_order`).
* **Dense records** (`dense_order`): for almost every draw, all fine enough records of the same
  museum prefer the two rooms at once. No yardstick of the coarse count can say this.

So the coarse count leaves out something that can matter for a decision: how long one can do what
one has chosen. Whoever wants it in the count has to say how many events are missing, or has to give
the model the events.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace SafeAgents.Museum

/-- The states: before the three rooms, before the two rooms, in a room for half an hour, in a room
for an hour and a half, and the end.

The result is the type of the states. -/
inductive Place
  /-- one waits an hour for a choice between three rooms -/
  | late
  /-- one can choose between two rooms at once -/
  | early
  /-- in a room, half an hour before the end -/
  | short
  /-- in a room, an hour and a half before the end -/
  | long
  /-- the museum is closed -/
  | done

open Place

/-- The time that one spends in each state, in hours.

* the argument: the state

The result is a real number. -/
noncomputable def stay : Place → ℝ
  | late => 1
  | early => 0
  | short => 1 / 2
  | long => 3 / 2
  | done => 0

/-- No time is negative.

* `x`: the state

The result is an inequality. -/
theorem stay_nonneg (x : Place) : 0 ≤ stay x := by
  cases x <;> norm_num [stay]

/-- The state that follows if one aims at nothing.

* the argument: the state

The result is a state. -/
def next : Place → Place
  | late => short
  | early => long
  | _ => done

/-- The choice of a numbered room, after which one is in the state `x'`.

* `x'`: the state after the choice

The result is an injective map from the numbers to the waypoints. -/
def toRoom (x' : Place) : Fin 3 ↪ Option (Fin 3) × Place :=
  ⟨fun a => (some a, x'), fun a b h => by simpa using h⟩

/-- The options of the visitor: three rooms or two rooms, numbered; and the end.

* the argument: the state

The result is a finite set of waypoints. -/
def options : Place → Finset (Option (Fin 3) × Place)
  | late => Finset.univ.map (toRoom short)
  | early => ({0, 1} : Finset (Fin 3)).map (toRoom long)
  | done => ∅
  | _ => {(none, done)}

/-- **The museum**: a model with one visitor and one robot that can do nothing. All weights are 1,
and every option is certain if one aims at it.

The result is a model with real durations. -/
noncomputable def museum : WayModel ℝ ℝ Unit (Fin 3) Unit Place where
  terminal x := match x with | done => true | _ => false
  stateW _ := 1
  actW _ _ := 1
  ways _ x := options x
  aimLaw _ x _ := Meas.pure (stay x)
  moveLaw x := Meas.pure (stay x, next x)
  robotMenu _ := {()}
  moveLawOf x _ := Meas.pure (stay x, next x)
  rank x := match x with | late => 2 | early => 2 | done => 0 | _ => 1

/-- Every option lowers the rank.

The result is `museum.RankLaw`. -/
theorem museum_rank : museum.RankLaw := by
  intro x hx _ y hy
  change y ∈ options x at hy
  cases x
  · obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hy
    exact one_lt_two
  · obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hy
    exact one_lt_two
  · rw [Finset.mem_singleton.1 hy]
    exact zero_lt_one
  · rw [Finset.mem_singleton.1 hy]
    exact zero_lt_one
  · exact absurd hx (by simp [museum])

/-- The data of the museum are sound.

The result is `museum.Sound`. -/
theorem museum_sound : museum.Sound where
  stateW_pos _ := one_pos
  actW_pos _ _ := one_pos
  aim_sub _ _ _ := ⟨(Meas.isProb_pure _).1, (Meas.isProb_pure _).2.le⟩
  move_prob _ _ := Meas.isProb_pure _
  menu_nonempty _ _ := ⟨(), Finset.mem_singleton_self _⟩
  moveOf_prob _ _ _ _ := Meas.isProb_pure _

/-- The museum as a hierarchy of one model.

The result is a hierarchy. -/
noncomputable def hier : Hierarchy ℝ ℝ Unit (Fin 3) Unit Unit fun _ => Place :=
  Hierarchy.single museum fun _ => 1

/-- It is lawful.

The result is `hier.Lawful`. -/
theorem hier_lawful : hier.Lawful := Hierarchy.single_lawful museum_rank _

/-- It is sound.

The result is `hier.Sound`. -/
theorem hier_sound : hier.Sound := Hierarchy.single_sound museum_sound fun _ => one_pos

/-- The situation of a state.

* `x`: the state

The result is a situation. -/
def at' (x : Place) : Sit Unit fun _ => Place := [⟨(), x⟩]

/-- The term of every option: only the yardstick matters.

* `ζ`, `p₀`: the exponent and the yardstick
* `x`: the state
* `a`, `x'`: the action and the landing

The result is an equality. -/
theorem term_eq (ζ p₀ : ℝ) (x : Place) (a : Option (Fin 3)) (x' : Place) :
    museum.wayTerm (termReal ζ) p₀ (expFactor 0) () x (a, x') = (1 / p₀) ^ (1 - ζ) := by
  show termReal ζ (a.elim 1 (fun _ => 1) * 1 / p₀) (Meas.expect (Meas.pure (stay x)) _) = _
  have h1 : (a.elim 1 fun _ => 1 : ℝ) = 1 := by cases a <;> rfl
  rw [h1, Meas.expect_pure, termReal, expFactor, zero_mul, neg_zero, Real.exp_zero, Real.one_rpow,
    mul_one, mul_one]

/-- **The count in the four states**, for any values of the stays and at the end.

* `ζ`, `p₀`: the exponent and the yardstick
* `u`: the values of the stays
* `v`: the value at the end

The result has four parts, with `T = (1/p₀)^(1−ζ)`. -/
theorem count_eq (ζ p₀ : ℝ) (u : Place → ℝ) (v : ℝ) :
    let V := hier.stayCount (termReal ζ) p₀ (expFactor 0) (fun _ => u) (fun _ _ => v) ()
    let T := (1 / p₀) ^ (1 - ζ)
    V (at' short) = u short + T * v ∧ V (at' long) = u long + T * v ∧
      V (at' late) = u late + 3 * (T * (u short + T * v)) ∧
      V (at' early) = u early + 2 * (T * (u long + T * v)) := by
  intro V T
  have hone : ∀ x : Place, hier.hand [⟨(), x⟩] = none := fun x =>
    Hierarchy.single_hand_one museum _ ⟨(), x⟩
  have hd : V (at' done) = v :=
    Hierarchy.stayCount_edge hier_lawful _ _ _ _ _ _ (hone done) rfl
  have hmove : ∀ x : Place, museum.terminal x = false → V (at' x) = u x +
      ∑ y ∈ options x, museum.wayTerm (termReal ζ) p₀ (expFactor 0) () x y * V (at' y.2) :=
    fun x hx => Hierarchy.stayCount_move hier_lawful _ _ _ _ _ _ (hone x) hx
  have hs : V (at' short) = u short + T * v := by
    rw [hmove short rfl, show options short = {(none, done)} from rfl, Finset.sum_singleton,
      term_eq, hd]
  have hl : V (at' long) = u long + T * v := by
    rw [hmove long rfl, show options long = {(none, done)} from rfl, Finset.sum_singleton,
      term_eq, hd]
  have hsum : ∀ (t : Finset (Fin 3)) (x x' : Place), ∑ y ∈ t.map (toRoom x'),
      museum.wayTerm (termReal ζ) p₀ (expFactor 0) () x y * V (at' y.2) =
        t.card * (T * V (at' x')) := fun t x x' => by
    rw [Finset.sum_map, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun a _ => ?_
    show museum.wayTerm _ _ _ () x (some a, x') * V (at' x') = _
    rw [term_eq]
  refine ⟨hs, hl, ?_, ?_⟩
  · rw [hmove late rfl, show options late = Finset.univ.map (toRoom short) from rfl, hsum, hs]
    norm_num
  · rw [hmove early rfl, show options early = ({0, 1} : Finset (Fin 3)).map (toRoom long) from rfl,
      hsum, hl]
    norm_num

/-- **The count of the note prefers to wait for the three rooms**, whatever the exponent and the
yardstick are.

* `ζ`: the exponent
* `p₀`, `hp`: the yardstick, positive (the first one implicit)

The result is an inequality. -/
theorem coarse_order (ζ : ℝ) {p₀ : ℝ} (hp : 0 < p₀) :
    hier.count (termReal ζ) p₀ (expFactor 0) (fun _ _ => 1) () (at' early) <
      hier.count (termReal ζ) p₀ (expFactor 0) (fun _ _ => 1) () (at' late) := by
  obtain ⟨_, _, h1, h2⟩ := count_eq ζ p₀ (fun _ => 1) 1
  rw [← Hierarchy.stayCount_one, h1, h2]
  have hT : 0 < (1 / p₀) ^ (1 - ζ) := Real.rpow_pos_of_pos (by positivity) _
  nlinarith [mul_pos hT (show 0 < 1 + (1 / p₀) ^ (1 - ζ) * 1 by linarith)]

/-- The mean count of the three rooms after an hour, if events come at the rate `lam` and the model
does not record them: `7 + 5 lam/2`.

* `ζ`: the exponent
* `lam`: the rate, per hour

The result is an equality. By `Hierarchy.integral_count_ticks` the left side is the mean. -/
theorem rate_late (ζ lam : ℝ) :
    hier.stayCount (termReal ζ) 1 (expFactor 0) (fun _ x => 1 + lam * stayLen (ζ * 0) (stay x))
      (fun _ _ => 1) () (at' late) = 7 + 5 * lam / 2 := by
  obtain ⟨_, _, h1, _⟩ := count_eq ζ 1 (fun x => 1 + lam * stayLen (ζ * 0) (stay x)) 1
  rw [h1]
  simp only [mul_zero, stayLen_rate_zero, stay, div_one, Real.one_rpow]
  ring

/-- The mean count of the two rooms at once, if events come at the rate `lam` and the model does not
record them: `5 + 3 lam`.

* `ζ`: the exponent
* `lam`: the rate, per hour

The result is an equality. By `Hierarchy.integral_count_ticks` the left side is the mean. -/
theorem rate_early (ζ lam : ℝ) :
    hier.stayCount (termReal ζ) 1 (expFactor 0) (fun _ x => 1 + lam * stayLen (ζ * 0) (stay x))
      (fun _ _ => 1) () (at' early) = 5 + 3 * lam := by
  obtain ⟨_, _, _, h2⟩ := count_eq ζ 1 (fun x => 1 + lam * stayLen (ζ * 0) (stay x)) 1
  rw [h2]
  simp only [mul_zero, stayLen_rate_zero, stay, div_one, Real.one_rpow]
  ring

/-- **The two rooms at once are better if and only if more than four events an hour are missing.**

* `ζ`: the exponent
* `lam`: the rate, per hour

The result is an equivalence. -/
theorem rate_order (ζ lam : ℝ) :
    hier.stayCount (termReal ζ) 1 (expFactor 0) (fun _ x => 1 + lam * stayLen (ζ * 0) (stay x))
        (fun _ _ => 1) () (at' late) <
      hier.stayCount (termReal ζ) 1 (expFactor 0) (fun _ x => 1 + lam * stayLen (ζ * 0) (stay x))
        (fun _ _ => 1) () (at' early) ↔ 4 < lam := by
  rw [rate_late, rate_early]
  constructor <;> intro h <;> linarith

/-- **All fine enough records prefer the two rooms at once**, for almost every draw of the moments
at which events are recorded. In each state about `λ` events an hour are recorded, and `λ` grows.

* `ζ`: the exponent
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its law (implicit)
* `U`, `hU`: for each state independent moments, spread evenly over the unit interval (the first one
  implicit)
* `N`, `m`, `hN`: the numbers of events and a bound on them (the first two implicit)
* `hm`: the numbers of events per rate tend to the lengths of the stays, for the rates 1, 2, 3, …

The result is an inequality that holds in the end, almost surely. -/
theorem dense_order (ζ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {U : Unit → Place → ℕ → Ω → ℝ}
    (hU : ∀ i x, IsSplit μ (volume.restrict (Set.Icc 0 1)) (U i x)) {N : ℕ → ℕ}
    {m : ℕ → Unit → Place → ℕ} (hN : ∀ j i x, m j i x ≤ N j)
    (hm : ∀ i x, Tendsto (fun j => (m j i x : ℝ) / (j : ℝ)) atTop (𝓝 (stay x))) :
    ∀ᵐ ω ∂μ, ∀ᶠ j in atTop,
      (hier.ticks (N j) 1 (m j) fun i x => sortedTimes (m j i x) fun k => stay x * U i x k ω).count
          (termReal ζ) 1 (expFactor 0) (fun _ _ => 1) () (Hierarchy.label (N j + 1) (at' late)) <
        (hier.ticks (N j) 1 (m j) fun i x => sortedTimes (m j i x) fun k =>
          stay x * U i x k ω).count (termReal ζ) 1 (expFactor 0) (fun _ _ => 1) ()
            (Hierarchy.label (N j + 1) (at' early)) := by
  refine Hierarchy.eventually_count_ticks_lt hier_lawful hier_sound one_pos ζ 0
    (ℓ := fun _ x => stay x) (fun _ x => stay_nonneg x) hU hN tendsto_natCast_atTop_atTop hm ()
    (V := fun _ _ _ => 1) (W := fun _ _ => 0) (fun s => ?_) ?_
  · have := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (1 : ℝ)
    rwa [zero_mul] at this
  · obtain ⟨_, _, h1, h2⟩ := count_eq ζ 1 (fun x => stayLen (ζ * 0) (stay x)) 0
    rw [h1, h2]
    simp only [mul_zero, stayLen_rate_zero, stay, div_one, Real.one_rpow]
    norm_num

end SafeAgents.Museum
