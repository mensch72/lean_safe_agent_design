import Trial.Power.BirthsSeenLists

/-!
# Births and deaths over time: metrics that may look at the whole life

`Trial/Power/BirthsSeenLists.lean` characterises three rules on who is counted, among the metrics
that see of a human only whether it lives at the evaluation and whether it lives where the powers
are added up. Here a metric may look at the **whole life**: in which situations the human lives, all
of them, past ones and others that can no longer come about. The kind of a player is then the set of
situations in which it lives, and the axioms at one moment leave one weight for each such set, for
each situation `s` of the evaluation and each place `u` of the sum (`wholeAxioms_iff`). So a weight
may depend on how long somebody will live, on when they were born, and so on.

The axioms over time:

* `AxiomWholeReach`: **only what can still come about matters**: two lives that agree in every
  situation that can be reached from the evaluation can be exchanged,
* `AxiomWholeAbsent`: who lives in no situation from now on changes nothing,
* `AxiomWholeUnborn`: who does not live now, but in a situation still to come, changes nothing,
* `AxiomWholeDeathNow`: an earlier death of somebody who lives now changes nothing now,
* `AxiomWholeOwn`: the metric's own later values suffice.

| Axioms over time | leave exactly | theorem |
|---|---|---|
| reach, death, own values | everybody counts at all times (`countAll`) | `whole_all_iff` |
| reach, absent, own values | who lives there counts (`countThere`) | `whole_there_iff` |
| absent, unborn, death | who lives now counts, at all later places (`countNow`) | `whole_now_iff` |
| absent, death, own values | nothing: they contradict each other | `not_whole` |

So nothing is gained by looking at more of a life: each list leaves the same rule as before, and the
contradiction does not need the first axiom.

**What is assumed.** There are at least two situations; with only one there are no births and
deaths. For the direction from the axioms to the weights, courses of events with one step suffice
(`oneStep`), and one in which nothing happens (`stays`).
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {S : Type}

/-! ### Metrics that may look at the whole life -/

/-- **A power of groups that may look at whole lives**: for every type of situations, every
situation of the evaluation and every place of the sum, the power of a group whose players come
each with the set of situations in which they live, a number of humans and a power. -/
abbrev WholePower : Type 1 :=
  (S : Type) → [Nontrivial S] → S → S → Multiset ((S → Prop) × ℝ × ℝ) → ℝ

/-- the group at a situation, each player with the set of situations in which it lives.

* `S`: the situations (implicit)
* `m`: the population of lives
* `u`: the situation where the powers are added up

The result is a group with kinds. -/
def wholeGroup (m : Population (Life S)) (u : S) : Multiset ((S → Prop) × ℝ × ℝ) :=
  m.map fun q => (q.2.alive, q.1, q.2.power u)

/-- **Long-term powerlessness made of such a power**, as counted from one evaluation.

* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `F`, `p`: the course of events and the parameters
* `Φ`: the power of groups
* `m`: the population of lives
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is a real; less is more power. -/
noncomputable def wholeFrom [Nontrivial S] (F : Flow S) (p : LongPar) (Φ : WholePower)
    (m : Population (Life S)) (s u : S) : ℝ :=
  longLow F p (fun x => lowOf p.η (Φ S s x (wholeGroup m x))) u

/-- long-term powerlessness at the situation of the evaluation.

* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `F`, `p`, `Φ`, `m`, `s`: as in `wholeFrom`

The result is a real; long-term power is `−(1/η) log₂` of it. -/
noncomputable def wholeAt [Nontrivial S] (F : Flow S) (p : LongPar) (Φ : WholePower)
    (m : Population (Life S)) (s : S) : ℝ :=
  wholeFrom F p Φ m s s

/-- the life of humans who always live, as a kind.

* `S`: the situations -/
def everywhere (S : Type) : S → Prop := fun _ => True

/-- **The axioms at one moment**, for given parameters: those of `kinds_iff`, with the whole life as
the kind of a player, and the published metric for groups of humans who always live.

* `ξ`: the exponent of the published metric
* `Φ`: the power of groups

The result is a proposition, the conjunction of the fields. -/
structure WholeAxioms (ξ : ℝ) (Φ : WholePower) : Prop where
  /-- players can be split, a further player changes no comparison, common gains count in full -/
  kinds : ∀ (S : Type) [Nontrivial S] (s u : S), KindGroupAxioms (everywhere S) (Φ S s u)
  /-- if all always live, the power is the published one -/
  living : ∀ (S : Type) [Nontrivial S] (s u : S) (m : Multiset (ℝ × ℝ)), IsProfile m →
    Φ S s u (ofKind (everywhere S) m) = aggOf ξ m

/-- the type of weights that may depend on the whole life: for the situations, the situation of the
evaluation, the place of the sum and the set of situations in which a human lives. -/
abbrev WholeWeight : Type 1 := (S : Type) → [Nontrivial S] → S → S → (S → Prop) → ℝ

/-- **The metric with given weights of whole lives.**

* `ξ`: the exponent
* `c`: the weights
* `Φ`: the power of groups

The result is a proposition: for every evaluation and place the power has these weights, none is
negative, and who always lives counts in full. -/
def HasWholeWeights (ξ : ℝ) (c : WholeWeight) (Φ : WholePower) : Prop :=
  ∀ (S : Type) [Nontrivial S] (s u : S), HasKindWeights (everywhere S) ξ (c S s u) (Φ S s u)

/-- **The axioms at one moment leave one weight for each life.**

* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `Φ`: the power of groups (implicit)

The result is the equivalence. -/
theorem wholeAxioms_iff {ξ : ℝ} (hξ : 0 < ξ) {Φ : WholePower} :
    WholeAxioms ξ Φ ↔ ∃ c, HasWholeWeights ξ c Φ := by
  constructor
  · rintro ⟨h1, h2⟩
    have hex : ∀ (S : Type) (i : Nontrivial S) (s u : S), ∃ c,
        HasKindWeights (everywhere S) ξ c (@Φ S i s u) := fun S i s u =>
      (kinds_living_iff hξ _ _).1 ⟨h1 S s u, h2 S s u⟩
    choose c hc using hex
    exact ⟨fun S i s u => c S i s u, fun S i s u => hc S i s u⟩
  · rintro ⟨c, h⟩
    exact ⟨fun S _ s u => ((kinds_living_iff hξ _ _).2 ⟨_, h S s u⟩).1,
      fun S _ s u => ((kinds_living_iff hξ _ _).2 ⟨_, h S s u⟩).2⟩

/-! ### The axioms over time -/

/-- the type of axioms over time on such powers, for given parameters. -/
abbrev WholeAxiom : Type 1 := LongPar → WholePower → Prop

/-- **Only what can still come about matters**: two lives that agree, in their powers and in whether
they are lived, in every situation that can be reached from `s`, can be exchanged at `s`. -/
def AxiomWholeReach : WholeAxiom := fun p Φ => ∀ (S : Type) [Nontrivial S] (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l l' : Life S) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → (∀ u, 0 ≤ l'.power u) →
    (∀ u, F.Reach s u → l.power u = l'.power u ∧ (l.alive u ↔ l'.alive u)) →
      wholeAt F p Φ ((ω, l) ::ₘ m) s = wholeAt F p Φ ((ω, l') ::ₘ m) s

/-- **Absent human**: a player who is alive in no situation that can still be reached changes
nothing now. -/
def AxiomWholeAbsent : WholeAxiom := fun p Φ => ∀ (S : Type) [Nontrivial S] (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l : Life S) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → (∀ u, F.Reach s u → ¬ l.alive u) →
      wholeAt F p Φ ((ω, l) ::ₘ m) s = wholeAt F p Φ m s

/-- **The unborn do not count**: a player who is not alive at `s` and is alive in a situation that
can be reached from `s` changes nothing at `s`. -/
def AxiomWholeUnborn : WholeAxiom := fun p Φ => ∀ (S : Type) [Nontrivial S] (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l : Life S) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → ¬ l.alive s → (∃ u, F.Reach s u ∧ l.alive u) →
      wholeAt F p Φ ((ω, l) ::ₘ m) s = wholeAt F p Φ m s

/-- **An earlier death of somebody who lives now changes nothing now.** -/
def AxiomWholeDeathNow : WholeAxiom := fun p Φ => ∀ (S : Type) [Nontrivial S] (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l l' : Life S) (D : S → Prop) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → Shorter F l l' D s → l.alive s →
      wholeAt F p Φ ((ω, l') ::ₘ m) s = wholeAt F p Φ ((ω, l) ::ₘ m) s

/-- **The metric's own later values suffice**: away from the edge, two populations with the same
power at `s`, and with the same long-term powerlessness in every next situation *when it is
evaluated there*, have the same long-term powerlessness at `s`. -/
def AxiomWholeOwn : WholeAxiom := fun p Φ => ∀ (S : Type) [Nontrivial S] (F : Flow S)
  (m m' : Population (Life S)) (s : S), Populated m → Populated m' → ¬ F.edge s →
    Φ S s s (wholeGroup m s) = Φ S s s (wholeGroup m' s) →
    (∀ u, F.Moves s u → wholeAt F p Φ m u = wholeAt F p Φ m' u) →
      wholeAt F p Φ m s = wholeAt F p Φ m' s

/-! ### Courses of events without chance -/

/-- **A course of events without chance**: every situation `x` with `r x ≠ 0` lasts for the time 1
and leads to `g x`; the others last for ever.

* `S`: the situations (implicit)
* `r`: how many steps are still to come
* `g`: the next situation
* `h`: each step lowers `r`

The result is a course of events. -/
noncomputable def path (r : S → ℕ) (g : S → S) (h : ∀ x, r x ≠ 0 → r (g x) < r x) : Flow S where
  next x := Meas.pure (1, g x)
  edge x := r x = 0
  rank := r
  prob _ _ := Meas.isProb_pure _
  wait_nonneg _ _ m hm := by rw [eq_of_mem_support_pure hm]; exact zero_le_one
  lower x hx m hm := by rw [eq_of_mem_support_pure hm]; exact h x hx

section Path

variable {r : S → ℕ} {g : S → S} {h : ∀ x, r x ≠ 0 → r (g x) < r x}

/-- the only possible step.

* `S`, `r`, `g`, `h`: as in `path` (implicit)
* `x`, `u`: two situations (implicit)

The result is that `x` leads to `u` exactly if a step is still to come and `u` is `g x`. -/
theorem path_moves {x u : S} : (path r g h).Moves x u ↔ r x ≠ 0 ∧ u = g x := by
  constructor
  · rintro ⟨hx, d, hd⟩
    exact ⟨hx, congrArg Prod.snd (eq_of_mem_support_pure hd)⟩
  · rintro ⟨hx, rfl⟩
    refine ⟨hx, 1, ?_⟩
    show (1, g x) ∈ (Meas.pure (1, g x) : Meas ℝ (ℝ × S)).support
    rw [Finsupp.mem_support_iff]
    simp [Meas.pure]

/-- every situation lasts for some time.

* `S`, `r`, `g`, `h`: as in `path` (implicit)
* `x`: a situation

The result is the condition of `longLow_strict`. -/
theorem path_lasts (x : S) : (path r g h).Lasts x := by
  by_cases hx : r x = 0
  · exact Or.inl hx
  · refine Or.inr ⟨(1, g x), ?_, one_pos⟩
    show (1, g x) ∈ (Meas.pure (1, g x) : Meas ℝ (ℝ × S)).support
    rw [Finsupp.mem_support_iff]
    simp [Meas.pure]

/-- the value at a situation with a step still to come.

* `S`, `r`, `g`, `h`: as in `path` (implicit)
* `p`, `y`: the parameters and the present powerlessness
* `x`, `hx`: the situation, from which a step leads on (`x` implicit)

The result is the discounted sum over the present and what follows. -/
theorem path_value (p : LongPar) (y : S → ℝ) {x : S} (hx : r x ≠ 0) :
    longLow (path r g h) p y x = p.κ * (1 - expFactor p.r 1) * y x +
      expFactor p.r 1 * longLow (path r g h) p y (g x) := by
  rw [longLow_step (F := path r g h) hx]
  show Meas.expect (Meas.pure (1, g x)) _ = _
  rw [Meas.expect_pure]

end Path

open Classical in
/-- **One step**: from `a` to `b`; every other situation lasts for ever.

* `S`: the situations (implicit)
* `a`, `b`, `h`: two different situations (`a`, `b` implicit)

The result is a course of events. -/
noncomputable def oneStep {a b : S} (h : a ≠ b) : Flow S :=
  path (fun x => if x = a then 1 else 0) (fun _ => b) fun x hx => by
    show (if b = a then 1 else 0) < (if x = a then 1 else 0)
    rw [ite_eq_right (Ne.symm h)]
    exact Nat.pos_of_ne_zero hx

/-- the steps in this course of events.

* `S`, `a`, `b`, `h`: as in `oneStep`
* `x`, `u`: two situations (implicit)

The result is that only `a` leads on, to `b`. -/
theorem oneStep_moves {a b : S} (h : a ≠ b) {x u : S} :
    (oneStep h).Moves x u ↔ x = a ∧ u = b := by
  classical
  refine path_moves.trans (and_congr_left' ⟨fun hx => ?_, fun hx => ?_⟩)
  · by_contra hne
    exact hx (ite_eq_right hne)
  · show (if x = a then 1 else 0) ≠ 0
    rw [ite_eq_left hx]
    exact one_ne_zero

/-- the situations that can be reached.

* `S`, `a`, `b`, `h`: as in `oneStep`
* `u`, `hu`: a situation that can be reached from `a` (`u` implicit)

The result is that it is one of the two. -/
theorem oneStep_reach {a b : S} (h : a ≠ b) {u : S} (hu : (oneStep h).Reach a u) :
    u = a ∨ u = b := by
  induction hu with
  | refl => exact Or.inl rfl
  | tail _ hm _ => exact Or.inr ((oneStep_moves h).1 hm).2

/-- the value before the step.

* `S`, `a`, `b`, `h`: as in `oneStep`
* `p`, `y`: the parameters and the present powerlessness

The result is the discounted sum over the two situations. -/
theorem oneStep_value {a b : S} (h : a ≠ b) (p : LongPar) (y : S → ℝ) :
    longLow (oneStep h) p y a =
      p.κ * (1 - expFactor p.r 1) * y a + expFactor p.r 1 * p.κ * y b := by
  have ha : ¬ (oneStep h).edge a := ((oneStep_moves h).2 ⟨rfl, rfl⟩).1
  have hb : (oneStep h).edge b := by
    by_contra hb
    exact Ne.symm h ((oneStep_moves h).1 (path_moves.2 ⟨hb, rfl⟩)).1
  have e : longLow (oneStep h) p y a = p.κ * (1 - expFactor p.r 1) * y a +
      expFactor p.r 1 * longLow (oneStep h) p y b := path_value p y ha
  rw [e, longLow_edge hb, mul_assoc (expFactor p.r 1)]

/-- where nothing happens, only the situation itself can be reached.

* `S`: the situations (implicit)
* `s`, `u`, `hu`: two situations, the second can be reached from the first (`s`, `u` implicit)

The result is that they are the same. -/
theorem stays_reach {s u : S} (hu : (stays (S := S)).Reach s u) : u = s := by
  induction hu with
  | refl => rfl
  | tail _ hm _ => exact absurd trivial hm.1

/-! ### The test lives -/

section Test

variable [Nontrivial S] {p : LongPar} {c : WholeWeight} {Φ : WholePower}

/-- humans who live in given situations and have the power 0.

* `S`: the situations (implicit)
* `a`: the situations in which they live

The result is a life. -/
def lived (a : S → Prop) : Life S := ⟨fun _ => 0, a⟩

/-- one human who always lives, with the power 0.

* `S`: the situations

The result is a population. -/
def lone (S : Type) : Population (Life S) := {(1, always fun _ => 0)}

omit [Nontrivial S] in
/-- this is a population for the axioms, and with one human more it still is.

* `S`: the situations (implicit)
* `a`: the situations in which the further human lives

The result is the conjunction. -/
theorem populated_lone (a : S → Prop) : Populated (lone S) ∧ Populated ((1, lived a) ::ₘ lone S) :=
  have h := populated_always (S := S) one_pos fun _ => le_rfl
  ⟨h, h.cons one_pos fun _ => le_rfl⟩

/-- a population for the axioms is a group with somebody who always lives.

* `S`: the situations (implicit)
* `m`, `hm`: the population (`m` implicit)
* `u`: the situation where the powers are added up

The result is the condition of the axioms at one moment. -/
theorem Populated.whole {S : Type} {m : Population (Life S)} (hm : Populated m) (u : S) :
    IsKindGroup (everywhere S) (wholeGroup m u) := by
  obtain ⟨q, hq, ha⟩ := hm.peopled.2
  refine ⟨⟨_, Multiset.mem_map_of_mem _ hq, funext fun x => eq_true (ha x)⟩, fun r hr => ?_,
    fun r hr => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    exact hm.peopled.1 q hq
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    exact hm.nonneg q hq u

/-- the sum of powerlessness, with one player more.

* `S`: the situations (implicit)
* `ξ`, `d`: the exponent and the weights of the lives
* `ω`, `l`, `m`: the further player and the population
* `u`: the situation where the powers are added up

The result is the equation. -/
theorem kindLow_whole_cons {S : Type} (ξ : ℝ) (d : (S → Prop) → ℝ) (ω : ℝ) (l : Life S)
    (m : Population (Life S)) (u : S) : kindLow ξ d (wholeGroup ((ω, l) ::ₘ m) u) =
      ω * d l.alive * lowOf ξ (l.power u) + kindLow ξ d (wholeGroup m u) := by
  rw [wholeGroup, Multiset.map_cons, kindLow_cons, wholeGroup]

/-- the sums of the test: 1 for the human who always lives, and the weight of the further one.

* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights
* `s`, `u`: the situation of the evaluation, and the place of the sum
* `a`: the situations in which the further human lives

The result is the two values. -/
theorem kindLow_lone (h : HasWholeWeights p.ξ c Φ) (s u : S) (a : S → Prop) :
    kindLow p.ξ (c S s u) (wholeGroup (lone S) u) = 1 ∧
      kindLow p.ξ (c S s u) (wholeGroup ((1, lived a) ::ₘ lone S) u) = c S s u a + 1 := by
  have e : kindLow p.ξ (c S s u) (wholeGroup (lone S) u) = 1 := by
    show kindLow p.ξ (c S s u) (wholeGroup ((1, always fun _ => 0) ::ₘ 0) u) = 1
    rw [kindLow_whole_cons]
    show 1 * c S s u (everywhere S) * lowOf p.ξ 0 + _ = 1
    rw [(h S s u).one, lowOf_zero, wholeGroup, Multiset.map_zero, kindLow, Multiset.map_zero,
      Multiset.sum_zero, one_mul, one_mul, add_zero]
  refine ⟨e, ?_⟩
  rw [kindLow_whole_cons, e, one_mul]
  show c S s u a * lowOf p.ξ 0 + 1 = _
  rw [lowOf_zero, mul_one]

/-- **the test for a human who does not count**: if a further human changes nothing, its weight is
0 wherever one can get, in every situation that lasts for some time.

* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights
* `F`: the course of events (implicit)
* `s`, `u`, `hu`, `hl`: the situation of the evaluation and a later one, which lasts for some time
  (`s`, `u` implicit)
* `a`: the situations in which the further human lives
* `e`: it changes nothing at `s`

The result is that its weight is 0. -/
theorem zero_of_same (h : HasWholeWeights p.ξ c Φ) {F : Flow S} {s u : S} (hu : F.Reach s u)
    (hl : F.Lasts u) (a : S → Prop) (e : wholeAt F p Φ ((1, lived a) ::ₘ lone S) s =
      wholeAt F p Φ (lone S) s) : c S s u a = 0 := by
  obtain ⟨h0, ha⟩ := populated_lone a
  have hle : ∀ x : S, lowOf p.η (Φ S s x (wholeGroup (lone S) x)) ≤
      lowOf p.η (Φ S s x (wholeGroup ((1, lived a) ::ₘ lone S) x)) := fun x => by
    rw [(h S s x).low_le_iff p.η_pos p.ξ_pos (h0.whole x) (ha.whole x), (kindLow_lone h s x a).1,
      (kindLow_lone h s x a).2]
    exact le_add_of_nonneg_left ((h S s x).nonneg a)
  by_contra hne
  refine (longLow_strict p hu (fun x _ => hle x) hl (lt_of_le_of_ne (hle u) fun hq => hne ?_)).ne
    e.symm
  rwa [(h S s u).low_eq_iff p.η_pos p.ξ_pos (h0.whole u) (ha.whole u), (kindLow_lone h s u a).1,
    (kindLow_lone h s u a).2, eq_comm, add_eq_right] at hq

/-- **the test where nothing happens, for two humans**: if they give the same value, they have the
same weight.

* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights
* `s`: the situation of the evaluation (implicit)
* `a`, `a'`: the situations in which the further human lives, in two cases (implicit)
* `e`: the values at `s` are the same

The result is that the weights at `s` are the same. -/
theorem stays_same (h : HasWholeWeights p.ξ c Φ) {s : S} {a a' : S → Prop}
    (e : wholeAt stays p Φ ((1, lived a) ::ₘ lone S) s =
      wholeAt stays p Φ ((1, lived a') ::ₘ lone S) s) : c S s s a = c S s s a' := by
  rwa [wholeAt, wholeFrom, wholeAt, wholeFrom, longLow_edge trivial, longLow_edge trivial,
    mul_right_inj' p.κ_pos.ne', (h S s s).low_eq_iff p.η_pos p.ξ_pos ((populated_lone a).2.whole s)
      ((populated_lone a').2.whole s), (kindLow_lone h s s a).2, (kindLow_lone h s s a').2,
    add_left_inj] at e

/-- **the test with one step, for two humans who count alike at first**: if they give the same
value, they count alike after the step as well.

* `S`, `[Nontrivial S]`: the situations, at least two (implicit)
* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the power has these weights
* `s`, `u`, `hsu`: the two situations (`s`, `u` implicit)
* `a`, `a'`: the situations in which the further human lives, in two cases (implicit)
* `hs`: the weights at `s` are the same
* `e`: the values at `s` are the same

The result is that the weights at `u` are the same. -/
theorem oneStep_same (h : HasWholeWeights p.ξ c Φ) {s u : S} (hsu : s ≠ u) {a a' : S → Prop}
    (hs : c S s s a = c S s s a')
    (e : wholeAt (oneStep hsu) p Φ ((1, lived a) ::ₘ lone S) s =
      wholeAt (oneStep hsu) p Φ ((1, lived a') ::ₘ lone S) s) : c S s u a = c S s u a' := by
  have ha := (populated_lone a).2
  have ha' := (populated_lone a').2
  have e1 := ((h S s s).low_eq_iff p.η_pos p.ξ_pos (ha.whole s) (ha'.whole s)).2 (by
    rw [(kindLow_lone h s s a).2, (kindLow_lone h s s a').2, hs])
  rwa [wholeAt, wholeFrom, wholeAt, wholeFrom, oneStep_value, oneStep_value, e1, add_right_inj,
    mul_right_inj' (step_pos p).2.ne',
    (h S s u).low_eq_iff p.η_pos p.ξ_pos (ha.whole u) (ha'.whole u), (kindLow_lone h s u a).2,
    (kindLow_lone h s u a').2, add_left_inj] at e

end Test

end Births

end SafeAgents
