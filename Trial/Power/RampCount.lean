import Trial.Power.CompoundCut
import Trial.Power.RampModel

/-!
# The two robots at the ramp: the counts and the powerlessness at every situation

For the example of `Trial/Power/RampModel.lean`, read with one, two or three levels, with the
metric for a hierarchy (`Hierarchy.metricV`, `metricVL`, `metricQ`). The persons do not discount,
volumes are 1, and what comes after the evening counts 1 for each person (`Fits`).

* **The counts** (`count_noon`, `count_stop`, `count_ramp`, …). During the day a person can do each
  of the things there are, or none: `worth`. At the stop there is that for each place within reach:
  `choice`. At the ramp there is one goal more, to be across, and the chance that the minibus is
  still there enters as a mean. No count depends on `ζ`, because no person aims at anything that can
  fail.
* **The powerlessness over time** (`metricVL_ramp`, `metricVL_run`, `metricVL_out`) has three
  phases: at the street, on the way, during the day. `phases` is its form.
* **The robots' choice** (`metricQ_eq`): the value of a joint action is the level L of the situation
  that it leads to.
-/

namespace SafeAgents

namespace Ramp

/-- **What is assumed about the parameters of the metric** in this example: positive exponents and
a positive discount rate of the robots, but nothing about their values; volumes are measured in
waypoints, and the persons do not discount.

* `P`: the parameters

The result is a proposition, the conjunction of the fields. -/
structure Fits (P : MetricPar) : Prop where
  /-- `ζ` is positive -/
  ζ_pos : 0 < P.ζ
  /-- `ξ` is positive -/
  ξ_pos : 0 < P.ξ
  /-- `η` is positive -/
  η_pos : 0 < P.η
  /-- the robots discount -/
  ω_pos : 0 < P.ωr
  /-- a waypoint has the volume 1 -/
  unit : P.p₀ = 1
  /-- the persons do not discount -/
  patient : P.ωH = 0

/-- **The powerlessness of a moment** in which Ada has the count `a` and Ben the count `b`:
`(a^(−ξ/ζ) + b^(−ξ/ζ))^(η/ξ)`.

* `P`: the parameters of the metric
* `a`, `b`: the counts

The result is a real. -/
noncomputable def low2 (P : MetricPar) (a b : ℝ) : ℝ :=
  (a ^ (-(P.ξ / P.ζ)) + b ^ (-(P.ξ / P.ζ))) ^ (P.η / P.ξ)

/-- **A powerlessness count with three phases**: `o` until the time `t`, then `k` until the time
`T`, then `u` for the time `T'`, and `v` at the end, all discounted at the rate `ω`.

* `ω`: the discount rate
* `T`, `T'`, `v`: the end of the second phase, the length of the third one, the value at the end
* `t`: the end of the first phase
* `o`, `k`, `u`: the powerlessness in the three phases

The result is a real. -/
noncomputable def phases (ω T T' v t o k u : ℝ) : ℝ :=
  o * stayExp ω t + expFactor ω t * (k * stayExp ω (T - t) + expFactor ω (T - t) *
    (u * stayExp ω T' + expFactor ω T' * v))

namespace Street

variable {g : Street}

/-! ### The counts -/

variable (g) in
/-- **The count of a person when the day begins**: one goal for each thing there is to do, and the
goal that ends there.

* `g`: the street
* `h`: the person
* `m`: which robot waited on the ramp
* `z`: whether the person is in town

The result is a real. -/
noncomputable def worth (h : Who) (m : Bool × Bool) (z : Bool) : ℝ := 1 + g.things h m z

variable (g) in
/-- **The count of a person at the stop**: that of the day for each place within reach, and the goal
that ends there.

* `g`: the street
* `h`: the person
* `m`: which robot waited on the ramp
* `b`: whether the minibus is still there

The result is a real. -/
noncomputable def choice (h : Who) (m : Bool × Bool) (b : Bool) : ℝ :=
  1 + ∑ z ∈ reach h b, g.worth h m z

variable (g) in
/-- **The count of a person at the ramp**, if the minibus will be there with the probability `p`.

* `g`: the street
* `h`: the person
* `m`: which robot waits on the ramp
* `p`: the probability

The result is a real. -/
noncomputable def atRamp (h : Who) (m : Bool × Bool) (p : ℝ) : ℝ :=
  1 + (p * g.choice h m true + (1 - p) * g.choice h m false)

variable (g) in
/-- **The count of the metric** in the example, with the value 1 at the evening.

* `g`, `w`, `c`: as in `Street.tree`
* `P`: the parameters of the metric
* `h`: the person
* the last argument: the situation

The result is a real. -/
noncomputable def count (w c : Bool) (P : MetricPar) (h : Who) : Sit Lev LevSt → ℝ :=
  (g.tree w c).metricV P (fun _ _ => 1) h

/-- At a state that is no exit and starts no refined stretch no hand-over takes place.

* `g`, `w`, `c`: as in `Street.tree` (implicit)
* `i`, `x`: the level and its state (implicit)
* `ht`: the state is not terminal
* `he`: no finer level is entered there
* `up`: the chain above

The result is an equality. -/
theorem hand_quiet {w c : Bool} {i : Lev} {x : LevSt i}
    (ht : ((g.tree w c).model i).terminal x = false) (he : (g.tree w c).enter i x = none)
    (up : Sit Lev LevSt) : (g.tree w c).hand (⟨i, x⟩ :: up) = none := by
  rw [Hierarchy.hand_cons, ite_eq_right (by simp [ht]), Hierarchy.enterStep, he]
  rfl

/-- Every waypoint of the example has the term 1 in the count.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `ζ`: the exponent
* `i`, `x`: the level and its state
* `h`: the person
* `y`: the waypoint

The result is an equality. -/
theorem wayTerm_eq (w c : Bool) (ζ : ℝ) (i : Lev) (h : Who) (x : LevSt i)
    (y : Option ℕ × LevSt i) :
    ((g.tree w c).model i).wayTerm (termReal ζ) 1 (expFactor 0) h x y = 1 := by
  have h1 : ((g.tree w c).model i).wayW h y / 1 = 1 := by
    obtain ⟨a, z⟩ := y
    cases i <;> cases a <;> simp [WayModel.wayW, tree, dayM, wayM, crossM]
  have h2 : ((g.tree w c).model i).aimQ (expFactor 0) h x y = 1 := by
    cases i <;> exact (Meas.expect_pure _ _).trans (by simp [expFactor])
  rw [WayModel.wayTerm, h1, h2, termReal, Real.one_rpow, Real.one_rpow, one_mul]

variable {P : MetricPar}

/-- The count of the metric with the parameters of the example written out.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `h`: the person

The result is an equality of functions. -/
theorem count_def (hP : Fits P) (w c : Bool) (h : Who) : g.count w c P h =
    (g.tree w c).count (termReal P.ζ) 1 (expFactor 0) (fun _ _ => 1) h := by
  unfold count Hierarchy.metricV
  rw [hP.unit, hP.patient]

/-- **One event of the count**: the sum of the counts at the waypoints, and 1.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `h`: the person
* `i`, `x`, `up`: the level, its state and the chain above (implicit)
* `ht`, `he`: as in `hand_quiet`

The result is an equality. -/
theorem count_step (hP : Fits P) (w c : Bool) (h : Who) {i : Lev} {x : LevSt i}
    {up : Sit Lev LevSt} (ht : ((g.tree w c).model i).terminal x = false)
    (he : (g.tree w c).enter i x = none) :
    g.count w c P h (⟨i, x⟩ :: up) =
      1 + ∑ y ∈ ((g.tree w c).model i).ways h x, g.count w c P h (⟨i, y.2⟩ :: up) := by
  have hl := (tree_numbers g w c).lawful.1
  rw [count_def hP]
  refine (Hierarchy.count_move _ hl.hand hl.way (termReal P.ζ) 1 (expFactor 0) _ h
    (hand_quiet ht he up) ht).trans (congrArg (1 + ·) (Finset.sum_congr rfl fun y _ => ?_))
  rw [wayTerm_eq, one_mul]

/-- **The count at an exit** is the mean of the counts after it.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `h`: the person
* `i`, `e`: the level and its state (implicit)
* `ht`: the state is an exit
* `jy`, `up`: the old state of the coarser level and the chain above it

The result is an equality. -/
theorem count_leave (hP : Fits P) (w c : Bool) (h : Who) {i : Lev} {e : LevSt i}
    (ht : ((g.tree w c).model i).terminal e = true) (jy : Σ i, LevSt i) (up : Sit Lev LevSt) :
    g.count w c P h (⟨i, e⟩ :: jy :: up) = Meas.expect ((g.tree w c).exit i e) fun x' =>
      g.count w c P h (⟨(g.tree w c).parent i, x'⟩ :: up) := by
  rw [count_def hP]
  exact Hierarchy.count_exit (tree_numbers g w c).lawful.1 (termReal P.ζ) 1 (expFactor 0) _ h ht
    jy up

/-- The count when the day begins.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `h`: the person
* `m`, `p`: the state, as in `DaySt.noon`

The result is an equality. -/
theorem count_noon (hP : Fits P) (w c : Bool) (h : Who) (m p : Bool × Bool) :
    g.count w c P h [⟨.day, .noon m p⟩] = g.worth h m (h.of p) := by
  rw [count_step hP w c h (i := .day) (x := DaySt.noon m p) rfl rfl]
  refine congrArg (1 + ·) ((Finset.sum_map _ _ _).trans ?_)
  have h1 : g.count w c P h [⟨.day, .night⟩] = 1 := by
    rw [count_def hP]
    exact Hierarchy.count_edge _ (termReal P.ζ) 1 (expFactor 0) _ h
      (by rw [Hierarchy.hand_cons]; rfl) rfl
  exact (Finset.sum_congr rfl fun k _ => h1).trans (by simp)

/-- The count after the robots' choice, if the day is the only level.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `h`: the person
* `m`: which robot waits on the ramp

The result is an equality. -/
theorem count_out (hP : Fits P) (w c : Bool) (h : Who) (m : Bool × Bool) :
    g.count w c P h [⟨.day, .out m⟩] = g.choice h m true := by
  rw [count_step hP w c h (i := .day) (x := DaySt.out m) rfl rfl]
  refine congrArg (1 + ·) ((Finset.sum_map _ _ _).trans ?_)
  have : reach h true = Finset.univ := by cases h <;> rfl
  rw [this]
  exact Finset.sum_congr rfl fun z _ => (count_noon hP w c h m _).trans (by rw [of_aim])

/-- The count when a person has arrived where the day is spent.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `h`: the person
* `m`, `p`: the state, as in `WaySt.done`
* `jy`: the old state of the day

The result is an equality. -/
theorem count_done (hP : Fits P) (w c : Bool) (h : Who) (m p : Bool × Bool)
    (jy : Σ i, LevSt i) : g.count w c P h [⟨.way, .done m p⟩, jy] = g.worth h m (h.of p) :=
  (count_leave hP w c h (i := .way) (e := WaySt.done m p) rfl jy []).trans
    ((Meas.expect_pure _ _).trans (count_noon hP w c h m p))

/-- The count at the stop.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `h`: the person
* `m`, `t`, `b`: the state, as in `WaySt.stop`
* `jy`: the old state of the day

The result is an equality. -/
theorem count_stop (hP : Fits P) (w c : Bool) (h : Who) (m : Bool × Bool) (t : ℝ) (b : Bool)
    (jy : Σ i, LevSt i) : g.count w c P h [⟨.way, .stop m t b⟩, jy] = g.choice h m b := by
  rw [count_step hP w c h (i := .way) (x := WaySt.stop m t b) rfl rfl]
  refine congrArg (1 + ·) ((Finset.sum_map _ _ _).trans ?_)
  exact Finset.sum_congr rfl fun z _ => (count_done hP w c h m _ jy).trans (by rw [of_aim])

/-- The count after the robots' choice, if the way is the finest level: the minibus will be there.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `h`: the person
* `m`: which robot waits on the ramp
* `jy`: the old state of the day

The result is an equality. -/
theorem count_run (hP : Fits P) (w c : Bool) (h : Who) (m : Bool × Bool) (jy : Σ i, LevSt i) :
    g.count w c P h [⟨.way, .run m⟩, jy] = g.atRamp h m 1 := by
  rw [count_step hP w c h (i := .way) (x := WaySt.run m) rfl rfl, atRamp, one_mul, sub_self,
    zero_mul, add_zero]
  exact congrArg (1 + ·) ((Finset.sum_singleton _ _).trans (count_stop hP w c h m _ true jy))

/-- The count when Ada is across: the mean over whether the minibus is still there.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `h`: the person
* `m`, `t`: the state, as in `CrossSt.across`
* `ky`, `jy`: the old states of the way and of the day

The result is an equality. -/
theorem count_across (hP : Fits P) (w c : Bool) (h : Who) (m : Bool × Bool) (t : ℝ)
    (ky jy : Σ i, LevSt i) : g.count w c P h [⟨.crossing, .across m t⟩, ky, jy] =
      g.inTime t * g.choice h m true + (1 - g.inTime t) * g.choice h m false := by
  refine (count_leave hP w c h (i := .crossing) (e := CrossSt.across m t) rfl ky [jy]).trans
    ((Meas.expect_map _ _ _).trans ((expect_busLaw t _).trans ?_))
  rw [← count_stop hP w c h m t true jy, ← count_stop hP w c h m t false jy]
  rfl

/-- **The count after the robots' choice, with all three levels**: Ada's arrival at the stop, a
moment of the crossing, decides with which probability the minibus is still there.

* `g`, `w`, `c`: as in `Street.tree` (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `h`: the person
* `m`, `x`: the state, as in `CrossSt.run`
* `ky`, `jy`: the old states of the way and of the day

The result is an equality. -/
theorem count_ramp (hP : Fits P) (w c : Bool) (h : Who) (m : Bool × Bool) (x : ℝ)
    (ky jy : Σ i, LevSt i) : g.count w c P h [⟨.crossing, .run m x⟩, ky, jy] =
      g.atRamp h m (g.inTime (g.arrive m x)) := by
  rw [count_step hP w c h (i := .crossing) (x := CrossSt.run m x) rfl rfl]
  exact congrArg (1 + ·) ((Finset.sum_singleton _ _).trans (count_across hP w c h m _ ky jy))

/-! ### The powerlessness over time -/

variable (g) in
/-- **The powerlessness count of the metric** in the example, with the value `v` at the evening.

* `g`, `w`, `c`: as in `Street.tree`
* `P`: the parameters of the metric
* `v`: the value at the evening
* the last argument: the situation

The result is a real. -/
noncomputable def lowOver (w c : Bool) (P : MetricPar) (v : ℝ) : Sit Lev LevSt → ℝ :=
  (g.tree w c).metricVL P (fun _ _ => 1) (fun _ => v)

variable (g) in
/-- The powerlessness of a moment in the example.

* `g`, `w`, `c`: as in `Street.tree`
* `P`: the parameters of the metric
* `s`: the situation

The result is a real. -/
noncomputable def lowAt (w c : Bool) (P : MetricPar) (s : Sit Lev LevSt) : ℝ :=
  low2 P (g.count w c P .ada s) (g.count w c P .ben s)

/-- The powerlessness count as the solution of its recursion.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `w`, `c`, `v`: as in `lowOver`

The result is an equality of functions. -/
theorem lowOver_def (hg : g.Ok) (hP : Fits P) (w c : Bool) (v : ℝ) : g.lowOver w c P v =
    (g.tree w c).lowCount (g.lowAt w c P) (stayExp P.ωr) (expFactor P.ωr) (fun _ => v) := by
  have hl := (tree_numbers g w c).lawful.1
  refine (Hierarchy.metricVL_eq (m := P) hl (tree_sound hg w c) (hP.unit ▸ zero_le_one)
    (fun _ _ => le_rfl) _).trans ?_
  refine congrArg (fun l => (g.tree w c).lowCount l (stayExp P.ωr) (expFactor P.ωr) fun _ => v)
    (funext fun s => ?_)
  rw [lowWeight, lowAgg, sum_who]
  exact congrArg (· ^ _) (congrArg₂ (· + ·) (one_mul _) (one_mul _))

/-- **One event of the powerlessness count.**

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `w`, `c`, `v`: as in `lowOver`
* `i`, `x`, `x'`, `up`: the level, its state, the next one, and the chain above (implicit)
* `d`: how long the event takes (implicit)
* `ht`, `he`: as in `hand_quiet`
* `hm`: that is the event from `x` if nobody aims at anything

The result is an equality. -/
theorem lowOver_step (hg : g.Ok) (hP : Fits P) (w c : Bool) (v : ℝ) {i : Lev} {x x' : LevSt i}
    {up : Sit Lev LevSt} {d : ℝ} (ht : ((g.tree w c).model i).terminal x = false)
    (he : (g.tree w c).enter i x = none)
    (hm : ((g.tree w c).model i).moveLaw x = Meas.pure (d, x')) :
    g.lowOver w c P v (⟨i, x⟩ :: up) = g.lowAt w c P (⟨i, x⟩ :: up) * stayExp P.ωr d +
      expFactor P.ωr d * g.lowOver w c P v (⟨i, x'⟩ :: up) := by
  obtain ⟨hl, hf⟩ := (tree_numbers g w c).lawful
  rw [lowOver_def hg hP]
  refine (Hierarchy.lowCount_move _ hl.hand hf _ _ _ _ (hand_quiet ht he up) ht).trans ?_
  rw [hm]
  exact Meas.expect_pure _ _

/-- **The powerlessness count at an exit** is its mean after the exit.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `w`, `c`, `v`: as in `lowOver`
* `i`, `e`: the level and its state (implicit)
* `ht`: the state is an exit
* `jy`, `up`: the old state of the coarser level and the chain above it

The result is an equality. -/
theorem lowOver_leave (hg : g.Ok) (hP : Fits P) (w c : Bool) (v : ℝ) {i : Lev} {e : LevSt i}
    (ht : ((g.tree w c).model i).terminal e = true) (jy : Σ i, LevSt i) (up : Sit Lev LevSt) :
    g.lowOver w c P v (⟨i, e⟩ :: jy :: up) = Meas.expect ((g.tree w c).exit i e) fun x' =>
      g.lowOver w c P v (⟨(g.tree w c).parent i, x'⟩ :: up) := by
  obtain ⟨hl, hf⟩ := (tree_numbers g w c).lawful
  rw [lowOver_def hg hP]
  have e1 : (g.tree w c).hand (⟨i, e⟩ :: jy :: up) = some (Meas.map
      (fun x' => (⟨(g.tree w c).parent i, x'⟩ : Σ i, LevSt i) :: up) ((g.tree w c).exit i e)) := by
    rw [Hierarchy.hand_cons]
    simp [ht, Hierarchy.exitStep]
  rw [Hierarchy.lowCount_hand _ hl.hand hf _ _ _ _ e1, Meas.expect_map]

variable (g) in
/-- The powerlessness count when the day begins.

* `g`: the street
* `P`, `v`: the parameters of the metric and the value at the evening
* `m`, `p`: the state, as in `DaySt.noon`

The result is a real. -/
noncomputable def later (P : MetricPar) (v : ℝ) (m p : Bool × Bool) : ℝ :=
  low2 P (g.worth .ada m p.1) (g.worth .ben m p.2) * stayExp P.ωr g.day + expFactor P.ωr g.day * v

/-- The powerlessness count of the metric when the day begins.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `w`, `c`, `v`: as in `lowOver`
* `m`, `p`: the state, as in `DaySt.noon`

The result is an equality. -/
theorem lowOver_noon (hg : g.Ok) (hP : Fits P) (w c : Bool) (v : ℝ) (m p : Bool × Bool) :
    g.lowOver w c P v [⟨.day, .noon m p⟩] = g.later P v m p := by
  have h1 : g.lowOver w c P v [⟨.day, .night⟩] = v := by
    rw [lowOver_def hg hP]
    exact Hierarchy.lowCount_edge _ _ _ _ _ (by rw [Hierarchy.hand_cons]; rfl) rfl
  rw [lowOver_step hg hP w c v (i := .day) (x := DaySt.noon m p) (x' := DaySt.night)
    (d := g.day) rfl rfl rfl, lowAt, count_noon hP, count_noon hP, h1]
  rfl

/-- **The powerlessness count after the robots' choice, if the day is the only level.**

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `w`, `c`, `v`: as in `lowOver`
* `m`: which robot waits on the ramp

The result is an equality. -/
theorem lowOver_out (hg : g.Ok) (hP : Fits P) (w c : Bool) (v : ℝ) (m : Bool × Bool) :
    g.lowOver w c P v [⟨.day, .out m⟩] =
      low2 P (g.choice .ada m true) (g.choice .ben m true) * stayExp P.ωr g.morning +
        expFactor P.ωr g.morning * g.later P v m (true, true) := by
  rw [lowOver_step hg hP w c v (i := .day) (x := DaySt.out m)
    (x' := DaySt.noon m (true, true)) (d := g.morning) rfl rfl rfl, lowAt, count_out hP,
    count_out hP, lowOver_noon hg hP]

variable (g) in
/-- The powerlessness count at the stop.

* `g`: the street
* `P`, `v`: the parameters of the metric and the value at the evening
* `m`, `t`, `b`: the state, as in `WaySt.stop`

The result is a real. -/
noncomputable def fromStop (P : MetricPar) (v : ℝ) (m : Bool × Bool) (t : ℝ) (b : Bool) : ℝ :=
  low2 P (g.choice .ada m b) (g.choice .ben m b) * stayExp P.ωr (g.morning - t) +
    expFactor P.ωr (g.morning - t) * g.later P v m (b, true)

/-- The powerlessness count of the metric at the stop: Ada goes to town if the minibus is still
there, Ben in any case.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `w`, `c`, `v`: as in `lowOver`
* `m`, `t`, `b`: the state, as in `WaySt.stop`
* `jy`: the old state of the day

The result is an equality. -/
theorem lowOver_stop (hg : g.Ok) (hP : Fits P) (w c : Bool) (v : ℝ) (m : Bool × Bool) (t : ℝ)
    (b : Bool) (jy : Σ i, LevSt i) :
    g.lowOver w c P v [⟨.way, .stop m t b⟩, jy] = g.fromStop P v m t b := by
  rw [lowOver_step hg hP w c v (i := .way) (x := WaySt.stop m t b)
    (x' := WaySt.done m (b, true)) (d := g.morning - t) rfl rfl rfl, lowAt, count_stop hP,
    count_stop hP]
  exact congrArg (fun a => _ + expFactor P.ωr (g.morning - t) * a)
    ((lowOver_leave hg hP w c v (i := .way) (e := WaySt.done m (b, true)) rfl jy []).trans
      ((Meas.expect_pure _ _).trans (lowOver_noon hg hP w c v m (b, true))))

variable (g) in
/-- **The powerlessness count after the robots' choice** in closed form, if Ada comes to the stop at
the time `t` and the minibus is there with the probability `p`.

* `g`: the street
* `P`, `v`: the parameters of the metric and the value at the evening
* `m`: which robot waits on the ramp
* `t`, `p`: the time and the probability

The result is a real: three phases, with means over whether the minibus is there in the second and
in the third. -/
noncomputable def lowForm (P : MetricPar) (v : ℝ) (m : Bool × Bool) (t p : ℝ) : ℝ :=
  phases P.ωr g.morning g.day v t (low2 P (g.atRamp .ada m p) (g.atRamp .ben m p))
    (p * low2 P (g.choice .ada m true) (g.choice .ben m true) +
      (1 - p) * low2 P (g.choice .ada m false) (g.choice .ben m false))
    (p * low2 P (g.worth .ada m true) (g.worth .ben m true) +
      (1 - p) * low2 P (g.worth .ada m false) (g.worth .ben m true))

/-- The closed form by the values at the stop.

* `g`: the street (implicit)
* `P`: the parameters of the metric (implicit)
* `v`, `m`, `t`, `p`: as in `lowForm`

The result is an equality. -/
theorem lowForm_eq (v : ℝ) (m : Bool × Bool) (t p : ℝ) : g.lowForm P v m t p =
    low2 P (g.atRamp .ada m p) (g.atRamp .ben m p) * stayExp P.ωr t + expFactor P.ωr t *
      (p * g.fromStop P v m t true + (1 - p) * g.fromStop P v m t false) := by
  simp only [lowForm, phases, fromStop, later]
  ring

/-- **The powerlessness count after the robots' choice, if the way is the finest level.**

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `w`, `c`, `v`: as in `lowOver`
* `m`: which robot waits on the ramp
* `jy`: the old state of the day

The result is an equality. -/
theorem lowOver_run (hg : g.Ok) (hP : Fits P) (w c : Bool) (v : ℝ) (m : Bool × Bool)
    (jy : Σ i, LevSt i) : g.lowOver w c P v [⟨.way, .run m⟩, jy] =
      g.lowForm P v m (g.arrive (false, false) g.far) 1 := by
  rw [lowOver_step hg hP w c v (i := .way) (x := WaySt.run m)
    (x' := WaySt.stop m (g.arrive (false, false) g.far) true)
    (d := g.arrive (false, false) g.far) rfl rfl rfl, lowAt, count_run hP, count_run hP,
    lowOver_stop hg hP, lowForm_eq, one_mul, sub_self, zero_mul, add_zero]

/-- **The powerlessness count after the robots' choice, with all three levels.** The moment at which
Ada comes to the stop is computed by the crossing, the probability by the way.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `w`, `c`, `v`: as in `lowOver`
* `m`, `x`: the state, as in `CrossSt.run`
* `ky`, `jy`: the old states of the way and of the day

The result is an equality. -/
theorem lowOver_ramp (hg : g.Ok) (hP : Fits P) (w c : Bool) (v : ℝ) (m : Bool × Bool) (x : ℝ)
    (ky jy : Σ i, LevSt i) : g.lowOver w c P v [⟨.crossing, .run m x⟩, ky, jy] =
      g.lowForm P v m (g.arrive m x) (g.inTime (g.arrive m x)) := by
  rw [lowOver_step hg hP w c v (i := .crossing) (x := CrossSt.run m x)
    (x' := CrossSt.across m (g.arrive m x)) (d := g.arrive m x) rfl rfl rfl, lowAt, count_ramp hP,
    count_ramp hP, lowForm_eq]
  refine congrArg (fun a => _ + expFactor P.ωr (g.arrive m x) * a) ?_
  refine (lowOver_leave hg hP w c v (i := .crossing) (e := CrossSt.across m (g.arrive m x)) rfl ky
    [jy]).trans ((Meas.expect_map _ _ _).trans ((expect_busLaw (g.arrive m x) _).trans ?_))
  exact congrArg₂ (fun a b => g.inTime (g.arrive m x) * a + (1 - g.inTime (g.arrive m x)) * b)
    (lowOver_stop hg hP w c v m _ true jy) (lowOver_stop hg hP w c v m _ false jy)

/-! ### The value of a joint action of the robots -/

variable (g) in
/-- **The value of a joint action** by the metric, `Hierarchy.metricQ`.

* `g`, `w`, `c`: as in `Street.tree`
* `P`, `v`: the parameters of the metric and the value at the evening
* `s`: the situation
* `m`: the action: which robot waits on the ramp

The result is a value in bits. -/
noncomputable def value (w c : Bool) (P : MetricPar) (v : ℝ) (s : Sit Lev LevSt)
    (m : Bool × Bool) : ℝ :=
  (g.tree w c).metricQ P (fun _ _ => 1) (fun _ => v) s m

/-- The value of an action is the level L of the situation that it leads to.

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `w`, `c`, `v`: as in `lowOver`
* `i`, `x`, `x'`, `up`: the level, its state, the next one, and the chain above (implicit)
* `m`: the action (implicit)
* `hm`: it leads from `x` to `x'` at once

The result is an equality. -/
theorem value_eq (hg : g.Ok) (hP : Fits P) (w c : Bool) (v : ℝ) {i : Lev} {x x' : LevSt i}
    {up : Sit Lev LevSt} {m : Bool × Bool}
    (hm : ((g.tree w c).model i).moveLawOf x m = Meas.pure (0, x')) :
    g.value w c P v (⟨i, x⟩ :: up) m = levelL P.η (g.lowOver w c P v (⟨i, x'⟩ :: up)) := by
  obtain ⟨hl, hf⟩ := (tree_numbers g w c).lawful
  have h1 : (g.tree w c).afterLow (g.lowOver w c P v) m (⟨i, x⟩ :: up) =
      Meas.expect (((g.tree w c).model i).moveLawOf x m) fun y =>
        Meas.expect ((g.tree w c).settle (⟨i, y.2⟩ :: up)) (g.lowOver w c P v) := rfl
  have h2 : (g.tree w c).afterLow (g.lowOver w c P v) m (⟨i, x⟩ :: up) =
      g.lowOver w c P v (⟨i, x'⟩ :: up) := by
    rw [h1, hm, Meas.expect_pure, lowOver_def hg hP]
    exact (Hierarchy.lowCount_settle (g.tree w c) hl.hand hf _ _ _ _ _).symm
  exact congrArg (levelL P.η) h2

variable (g) in
/-- **The value of a joint action if the day is the only level**: at dawn, where the robots choose
then.

* `g`: the street
* `P`, `v`: the parameters of the metric and the value at the evening
* `m`: which robot waits on the ramp

The result is a value in bits. -/
noncomputable def value₁ (P : MetricPar) (v : ℝ) (m : Bool × Bool) : ℝ :=
  g.value false false P v [⟨.day, .dawn⟩] m

variable (g) in
/-- **The value of a joint action with two levels**, the day and the way: at the start of the way.

* `g`, `P`, `v`, `m`: as in `value₁`

The result is a value in bits. -/
noncomputable def value₂ (P : MetricPar) (v : ℝ) (m : Bool × Bool) : ℝ :=
  g.value true false P v [⟨.way, .start⟩, ⟨.day, .dawn⟩] m

variable (g) in
/-- **The value of a joint action with all three levels**: at the start of the crossing, with Ada
`x` metres away from the ramp.

* `g`, `P`, `v`, `m`: as in `value₁`
* `x`: the distance

The result is a value in bits. -/
noncomputable def value₃ (P : MetricPar) (v x : ℝ) (m : Bool × Bool) : ℝ :=
  g.value true true P v [⟨.crossing, .start x⟩, ⟨.way, .start⟩, ⟨.day, .dawn⟩] m

/-- **The value with one level in closed form.**

* `g`, `hg`: the street, with numbers that fit the story (`g` implicit)
* `P`, `hP`: the parameters of the metric, which fit (`P` implicit)
* `v`, `m`: as in `value₁`

The result is an equality. -/
theorem value₁_eq (hg : g.Ok) (hP : Fits P) (v : ℝ) (m : Bool × Bool) : g.value₁ P v m =
    levelL P.η (low2 P (g.choice .ada m true) (g.choice .ben m true) * stayExp P.ωr g.morning +
      expFactor P.ωr g.morning * g.later P v m (true, true)) :=
  (value_eq hg hP false false v (i := .day) (x' := DaySt.out m) rfl).trans
    (congrArg _ (lowOver_out hg hP _ _ v m))

/-- **The value with two levels in closed form.**

* `g`, `hg`, `P`, `hP`, `v`, `m`: as in `value₁_eq`

The result is an equality. -/
theorem value₂_eq (hg : g.Ok) (hP : Fits P) (v : ℝ) (m : Bool × Bool) : g.value₂ P v m =
    levelL P.η (g.lowForm P v m (g.arrive (false, false) g.far) 1) :=
  (value_eq hg hP true false v (i := .way) (x' := WaySt.run m) rfl).trans
    (congrArg _ (lowOver_run hg hP _ _ v m _))

/-- **The value with three levels in closed form.**

* `g`, `hg`, `P`, `hP`, `v`, `m`: as in `value₁_eq`
* `x`: Ada's distance from the ramp

The result is an equality. -/
theorem value₃_eq (hg : g.Ok) (hP : Fits P) (v x : ℝ) (m : Bool × Bool) : g.value₃ P v x m =
    levelL P.η (g.lowForm P v m (g.arrive m x) (g.inTime (g.arrive m x))) :=
  (value_eq hg hP true true v (i := .crossing) (x' := CrossSt.run m x) rfl).trans
    (congrArg _ (lowOver_ramp hg hP _ _ v m x _ _))

end Street

end Ramp

end SafeAgents
