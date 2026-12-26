import Trial.Power.WeightedLivesOrder

/-!
# Trial: births and deaths over time, who is counted

Definitions for review (plan rule 37). The setting: a **course of events** (`Flow`: from every
situation the joint law of the wait and of the next situation, up to an edge), and a population of
**lives** (`Life`): a player for `ω > 0` humans has a power in every situation and is alive in some
of them. The power is given by the same formulas whether the player is alive or not (goals do not
end at death), so a life has it everywhere. `stays` is the course of events in which nothing
happens; `Hierarchy.flow` reads a course of events off a timed hierarchy, `markedLives` the lives
off its players, their powers and the datum `alive`.

**Who is counted** (`CountRule`) in the aggregate power at a situation `u`, when long-term power is
evaluated at `s`:

* (A) `countAll`: every player of the model, alive or not; `countEver`: every player who is alive in
  some situation of the model;
* (B) `countThere`: the players alive at `u`, where the sum is taken;
* (C) `countNow`: the players alive at `s`, where long-term power is evaluated, at all later `u`.

**Long-term power** is the recursion of the weighted metric, written for the powerlessness
`V = 2^(−η L)`, of which less is more power, with the wait `D` and the next situation `u′`:
`V(u) = E[κ (1 − e^(−r D)) 2^(−η P(u)) + e^(−r D) V(u′)]`, where `P(u) = −(1/ξ) log₂` of the sum of
`ω 2^(−ξ I(u))` over those who are counted (`present_eq`). The last situation of the model lasts
for ever, `V(u) = κ 2^(−η P(u))`; so the value at the edge depends on the set that is counted. Under
(C) the recursion runs with the set of the evaluation, so there is one function for each set
(`lowFrom`), and a version reads it at the situation of the evaluation (`lowAt`).

The axioms, asked for models in which somebody lives in every situation (`Peopled`):
`AxiomDummy`, `AxiomAbsent`, `AxiomDeath`, `AxiomDead`, `AxiomUnborn`, `AxiomCutSet`,
`AxiomCutOwn`, `AxiomSameOrder`. This file proves where they hold, `BirthsTimeVerdicts.lean` where
they fail, with the table; `BirthsTimeHier.lean` shows that every course of events occurs in a
hierarchy. None is required, and no version is chosen.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

/-! ### Courses of events and lives -/

/-- **A course of events.**

* `S`: the situations

The result is the type of such data. -/
structure Flow (S : Type) where
  /-- the joint law of the wait and of the next situation -/
  next : S → Meas ℝ (ℝ × S)
  /-- the situations after which the model says nothing -/
  edge : S → Prop
  /-- a rank that every step lowers -/
  rank : S → ℕ
  /-- away from the edge the next step has a law -/
  prob : ∀ s, ¬ edge s → Meas.IsProb (next s)
  /-- no wait is negative -/
  wait_nonneg : ∀ s, ¬ edge s → ∀ m ∈ (next s).support, 0 ≤ m.1
  /-- the next situations have a lower rank -/
  lower : ∀ s, ¬ edge s → ∀ m ∈ (next s).support, rank m.2 < rank s

/-- the course of events in which nothing happens: every situation lasts for ever, and the model
says nothing beyond any of them.

* `S`: the situations (implicit)

The result is a course of events. -/
def stays {S : Type} : Flow S where
  next _ := 0
  edge _ := True
  rank _ := 0
  prob _ h := absurd trivial h
  wait_nonneg _ h := absurd trivial h
  lower _ h := absurd trivial h

/-- the course of events of a timed hierarchy.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `hT`: it is timed

The result is a course of events on its situations. -/
noncomputable def _root_.SafeAgents.Hierarchy.flow {H A Ar ι : Type} {St : ι → Type}
    (Hy : Hierarchy ℝ ℝ H A Ar ι St) (hT : Hy.Timed) : Flow (Sit ι St) where
  next := Hy.nextLaw
  edge := Hy.IsEdge
  rank := Hy.rank
  prob _ h := (hT.nextLaw_spec le_rfl h).1
  wait_nonneg _ h m hm := ((hT.nextLaw_spec le_rfl h).2 m hm).1
  lower _ h m hm := ((hT.nextLaw_spec le_rfl h).2 m hm).2

/-- **A life**, marked with births and deaths.

* `S`: the situations

The result is the type of such lives. -/
structure Life (S : Type) where
  /-- the power in every situation, also before the birth and after the death -/
  power : S → ℝ
  /-- the situations in which the player is alive -/
  alive : S → Prop

/-- the marked lives of the players of a hierarchy.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy, which has the numbers of humans
* `I`, `alive`: the power of each player, and whether it is alive, in each situation

The result is a population of lives. -/
def markedLives {H A Ar ι : Type} {St : ι → Type} [Fintype H] (Hy : Hierarchy ℝ ℝ H A Ar ι St)
    (I : H → Sit ι St → ℝ) (alive : H → Sit ι St → Prop) : Population (Life (Sit ι St)) :=
  Finset.univ.val.map fun h => (Hy.humans h, ⟨I h, alive h⟩)

variable {S : Type}

/-- one step from a situation that is not at the edge.

* `S`: the situations (implicit)
* `F`: the course of events
* `s`, `u`: the situation and a next one

The result is a proposition. -/
def Flow.Moves (F : Flow S) (s u : S) : Prop := ¬ F.edge s ∧ ∃ d, (d, u) ∈ (F.next s).support

/-- the second situation can be reached from the first, in any number of steps, also none.

* `S`: the situations (implicit)
* `F`: the course of events

The result is a relation between situations. -/
def Flow.Reach (F : Flow S) : S → S → Prop := ReflTransGen F.Moves

/-! ### Who is counted -/

/-- **Who is counted**: whether a life counts at the situation `u` (the last argument) in an
evaluation at `s` (the one before), for every type of situations. -/
abbrev CountRule : Type 1 := (S : Type) → Life S → S → S → Prop

/-- **(A), all players of the model**, alive or not. -/
def countAll : CountRule := fun _ _ _ _ => True

/-- **(A), all who are alive in some situation of the model.** -/
def countEver : CountRule := fun _ l _ _ => ∃ u, l.alive u

/-- **(B), those alive where the sum is taken.** -/
def countThere : CountRule := fun _ l _ u => l.alive u

/-- **(C), those alive where long-term power is evaluated**, at all later situations. -/
def countNow : CountRule := fun _ l s _ => l.alive s

/-! ### Long-term powerlessness -/

/-- **The parameters over time.** -/
structure LongPar where
  /-- the exponent `ξ` of the sum over humans -/
  ξ : ℝ
  /-- the exponent `η` over time -/
  η : ℝ
  /-- the unit `κ` of long-term power -/
  κ : ℝ
  /-- the rate `r` of the robot's discounting -/
  r : ℝ
  /-- `ξ` is positive -/
  ξ_pos : 0 < ξ
  /-- `η` is positive -/
  η_pos : 0 < η
  /-- `κ` is positive -/
  κ_pos : 0 < κ
  /-- `r` is positive -/
  r_pos : 0 < r

open Classical in
/-- the powerlessness of those who are counted, `∑ ω 2^(−ξ I(u))`.

* `S`: the situations (implicit)
* `p`: the parameters
* `w`: who is counted
* `m`: the population of lives
* `s`, `u`: the situation of the evaluation, and the one where the sum is taken

The result is a real, 0 if nobody is counted. -/
noncomputable def counted (p : LongPar) (w : CountRule) (m : Population (Life S)) (s u : S) : ℝ :=
  (m.map fun q => if w S q.2 s u then q.1 * lowOf p.ξ (q.2.power u) else 0).sum

/-- the present powerlessness `2^(−η P(u))` of those who are counted.

* `S`: the situations (implicit)
* `p`, `w`, `m`, `s`, `u`: as in `counted`

The result is a real, 0 if nobody is counted (then `P = ⊤`). -/
noncomputable def present (p : LongPar) (w : CountRule) (m : Population (Life S)) (s u : S) : ℝ :=
  counted p w m s u ^ (p.η / p.ξ)

/-- `present` is `2^(−η P)` for `P = −(1/ξ) log₂` of the sum over those who are counted.

* `S`: the situations (implicit)
* `p`, `w`, `m`, `s`, `u`: as in `counted`
* `h`: the sum is positive, that is, somebody is counted

The result is that equation. -/
theorem present_eq (p : LongPar) (w : CountRule) (m : Population (Life S)) (s u : S)
    (h : 0 < counted p w m s u) :
    present p w m s u = lowOf p.η (levelL p.ξ (counted p w m s u)) :=
  (lowOf_levelL_rpow p.η p.ξ h).symm

open Classical in
/-- one step of the recursion.

* `S`: the situations (implicit)
* `F`: the course of events
* `p`: the parameters
* `y`: the present powerlessness
* `u`, `v`: the situation, and the values at the later ones

The result is the value at `u`. -/
noncomputable def longStep (F : Flow S) (p : LongPar) (y : S → ℝ) (u : S) (v : S → ℝ) : ℝ :=
  if F.edge u then p.κ * y u else Meas.expect (F.next u) fun m =>
    p.κ * (1 - expFactor p.r m.1) * y u + expFactor p.r m.1 * v m.2

/-- **Long-term powerlessness** `2^(−η L)` for a given present powerlessness `y`.

* `S`: the situations (implicit)
* `F`, `p`, `y`: as in `longStep`

The result is a function on the situations (`longLow_edge`, `longLow_step`). -/
noncomputable def longLow (F : Flow S) (p : LongPar) (y : S → ℝ) : S → ℝ :=
  rankFix F.rank (longStep F p y) fun _ => 0

/-- **The family of long-term powerlessness**: at `u`, with those counted whom the evaluation at `s`
counts.

* `S`: the situations (implicit)
* `F`, `p`: the course of events and the parameters
* `w`, `m`, `s`, `u`: as in `counted`

The result is a real. -/
noncomputable def lowFrom (F : Flow S) (p : LongPar) (w : CountRule) (m : Population (Life S))
    (s u : S) : ℝ := longLow F p (present p w m s) u

/-- **A version of long-term powerlessness** `2^(−η L(s))`: the family at the situation of the
evaluation. Long-term power is `L(s) = −(1/η) log₂` of it.

* `S`: the situations (implicit)
* `F`, `p`, `w`, `m`, `s`: as in `lowFrom`

The result is a real. -/
noncomputable def lowAt (F : Flow S) (p : LongPar) (w : CountRule) (m : Population (Life S))
    (s : S) : ℝ := lowFrom F p w m s s

/-! ### The axioms -/

/-- positive numbers of humans, and some player who is alive in every situation.

* `S`: the situations (implicit)
* `m`: the population of lives

The result is a proposition. -/
def Peopled (m : Population (Life S)) : Prop :=
  PosNumbers m ∧ ∃ q ∈ m, ∀ u, q.2.alive u

/-- the type of the axioms on who is counted, for given parameters. -/
abbrev BirthAxiom : Type 1 := LongPar → CountRule → Prop

/-- **Dummy human**: a player who is alive in no situation changes nothing. -/
def AxiomDummy : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l : Life S), 0 < ω → Peopled m → (∀ u, ¬ l.alive u) → ∀ s,
    lowAt F p w ((ω, l) ::ₘ m) s = lowAt F p w m s

/-- **Absent human**: a player who is alive in no situation that can still be reached changes
nothing now. -/
def AxiomAbsent : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l : Life S) (s : S), 0 < ω → Peopled m → (∀ u, F.Reach s u → ¬ l.alive u) →
    lowAt F p w ((ω, l) ::ₘ m) s = lowAt F p w m s

/-- **The dead do not count**: a player who was alive before `s` and is alive neither at `s` nor in
any situation that can still be reached changes nothing at `s`. -/
def AxiomDead : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l : Life S) (s : S), 0 < ω → Peopled m → (∃ u, F.Reach u s ∧ l.alive u) →
    (∀ u, F.Reach s u → ¬ l.alive u) → lowAt F p w ((ω, l) ::ₘ m) s = lowAt F p w m s

/-- **The unborn do not count**: a player who is not alive at `s` and is alive in a situation that
can be reached from `s` changes nothing at `s`. -/
def AxiomUnborn : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l : Life S) (s : S), 0 < ω → Peopled m → ¬ l.alive s →
    (∃ u, F.Reach s u ∧ l.alive u) → lowAt F p w ((ω, l) ::ₘ m) s = lowAt F p w m s

/-- **No gain from a death**: if a player dies earlier, namely is no longer alive in a set `D` of
situations that no step leaves, and nothing else changes, then long-term power before the death
does not rise: long-term powerlessness does not fall. The life `l'` is the shorter one. Part of a
player: write the player as two (`lowFrom_split`), one of whom dies. -/
def AxiomDeath : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l l' : Life S) (D : S → Prop) (s : S), 0 < ω → Peopled m →
    (∀ u v, D u → F.Moves u v → D v) → (∃ u, l.alive u ∧ ¬ D u) → l'.power = l.power →
    (∀ u, l'.alive u ↔ l.alive u ∧ ¬ D u) → ¬ D s →
    lowAt F p w ((ω, l) ::ₘ m) s ≤ lowAt F p w ((ω, l') ::ₘ m) s

/-- **The values for the set of the evaluation suffice**: away from the edge, two populations with
the same powerlessness at `s`, and with the same long-term powerlessness in every next situation *as
counted from `s`*, have the same long-term powerlessness at `s`. So a model can be cut after one
step, and step by step anywhere, if the values at the cut are given for that set. -/
def AxiomCutSet : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m m' : Population (Life S))
  (s : S), Peopled m → Peopled m' → ¬ F.edge s → counted p w m s s = counted p w m' s s →
    (∀ u, F.Moves s u → lowFrom F p w m s u = lowFrom F p w m' s u) →
    lowAt F p w m s = lowAt F p w m' s

/-- **The version's own values suffice**: the same with the values that the version itself has in
the next situations, when it is evaluated there. -/
def AxiomCutOwn : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m m' : Population (Life S))
  (s : S), Peopled m → Peopled m' → ¬ F.edge s → counted p w m s s = counted p w m' s s →
    (∀ u, F.Moves s u → lowAt F p w m u = lowAt F p w m' u) →
    lowAt F p w m s = lowAt F p w m' s

/-- **The earlier and the later robot rank alike**: if `s'` can be reached from `s`, two next
situations of `s'` compare in the same way as counted from `s` and as counted from `s'`. -/
def AxiomSameOrder : BirthAxiom := fun p w => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (s s' : S), Peopled m → F.Reach s s' → ∀ u v, F.Moves s' u → F.Moves s' v →
    (lowFrom F p w m s u ≤ lowFrom F p w m s v ↔ lowFrom F p w m s' u ≤ lowFrom F p w m s' v)

/-! ### The recursion -/

variable {F : Flow S} {p : LongPar} {w : CountRule} {m : Population (Life S)}

/-- the defining equation of the recursion.

* `S`: the situations (implicit)
* `F`, `p`, `y`: as in `longStep`
* `u`: the situation

The result is that equation. -/
theorem longLow_eq (F : Flow S) (p : LongPar) (y : S → ℝ) (u : S) :
    longLow F p y u = longStep F p y u (longLow F p y) :=
  rankFix_eq (fun s v v' hv => by
    unfold longStep
    split_ifs with h
    · rfl
    · exact Meas.expect_congr fun a ha => by rw [hv a.2 (F.lower s h a ha)]) _ u

/-- the value at the edge.

* `S`: the situations (implicit)
* `F`: the course of events (implicit)
* `p`: the parameters (implicit)
* `y`, `u`: the present powerlessness and the situation (implicit)
* `h`: it is at the edge

The result is `longLow F p y u = p.κ * y u`. -/
theorem longLow_edge {y : S → ℝ} {u : S} (h : F.edge u) : longLow F p y u = p.κ * y u := by
  rw [longLow_eq, longStep, ite_eq_left h]

/-- the value away from the edge.

* `S`: the situations (implicit)
* `F`: the course of events (implicit)
* `p`: the parameters (implicit)
* `y`, `u`: the present powerlessness and the situation (implicit)
* `h`: it is not at the edge

The result is the expectation over the next step. -/
theorem longLow_step {y : S → ℝ} {u : S} (h : ¬ F.edge u) :
    longLow F p y u = Meas.expect (F.next u) fun m =>
      p.κ * (1 - expFactor p.r m.1) * y u + expFactor p.r m.1 * longLow F p y m.2 := by
  rw [longLow_eq, longStep, ite_eq_right h]

/-- **More present powerlessness in the situations that can be reached is more long-term
powerlessness.**

* `S`: the situations (implicit)
* `F`: the course of events (implicit)
* `p`: the parameters
* `y`, `y'`: two courses of present powerlessness (implicit)
* `s`: the situation
* `h`: the first is not above the second where `s` can lead

The result is `longLow F p y s ≤ longLow F p y' s`. -/
theorem longLow_mono (p : LongPar) {y y' : S → ℝ} (s : S)
    (h : ∀ u, F.Reach s u → y u ≤ y' u) : longLow F p y s ≤ longLow F p y' s := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    have h0 := h s ReflTransGen.refl
    by_cases hs : F.edge s
    · rw [longLow_edge hs, longLow_edge hs]
      exact mul_le_mul_of_nonneg_left h0 p.κ_pos.le
    · rw [longLow_step hs, longLow_step hs]
      refine Meas.expect_mono (F.prob s hs).1 fun a ha => ?_
      have h1 := ih _ (hn ▸ F.lower s hs a ha) a.2
        (fun u hu => h u (ReflTransGen.head ⟨hs, a.1, ha⟩ hu)) rfl
      have h2 : expFactor p.r a.1 ≤ 1 := Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg p.r_pos.le (F.wait_nonneg s hs a ha)))
      exact add_le_add (mul_le_mul_of_nonneg_left h0 (mul_nonneg p.κ_pos.le (sub_nonneg.2 h2)))
        (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)

/-- long-term powerlessness reads only the situations that can be reached.

* `S`: the situations (implicit)
* `F`: the course of events (implicit)
* `p`: the parameters
* `y`, `y'`: two courses of present powerlessness (implicit)
* `s`: the situation
* `h`: they agree where `s` can lead

The result is `longLow F p y s = longLow F p y' s`. -/
theorem longLow_congr (p : LongPar) {y y' : S → ℝ} (s : S)
    (h : ∀ u, F.Reach s u → y u = y' u) : longLow F p y s = longLow F p y' s :=
  le_antisymm (longLow_mono p s fun u hu => (h u hu).le) (longLow_mono p s fun u hu => (h u hu).ge)

/-- the sum over those who are counted, with one player more.

* `S`: the situations (implicit)
* `p`, `w`: the parameters and who is counted
* `ω`, `l`: the player's number of humans and life
* `m`: the others
* `s`, `u`: as in `counted`

The result is the two cases. -/
theorem counted_cons (p : LongPar) (w : CountRule) (ω : ℝ) (l : Life S)
    (m : Population (Life S)) (s u : S) :
    (w S l s u → counted p w ((ω, l) ::ₘ m) s u =
      ω * lowOf p.ξ (l.power u) + counted p w m s u) ∧
    (¬ w S l s u → counted p w ((ω, l) ::ₘ m) s u = counted p w m s u) := by
  classical
  rw [counted, Multiset.map_cons, Multiset.sum_cons, counted]
  exact ⟨fun h => by rw [ite_eq_left h], fun h => by rw [ite_eq_right h, zero_add]⟩

/-! ### Where the axioms hold -/

/-- **"Split" over time**: under every rule of counting, a player for `a + b` humans counts as two
players for `a` and `b` humans with the same life. So the death of `a` of the `a + b` humans is the
death of a player, to which `AxiomDeath` applies.

* `S`: the situations (implicit)
* `F`, `p`, `w`: the course of events, the parameters, and who is counted
* `a`, `b`, `l`: the numbers of humans of the two players, and their life
* `m`: the others

The result is the equality of the two families. -/
theorem lowFrom_split (F : Flow S) (p : LongPar) (w : CountRule) (a b : ℝ) (l : Life S)
    (m : Population (Life S)) :
    lowFrom F p w ((a + b, l) ::ₘ m) = lowFrom F p w ((a, l) ::ₘ (b, l) ::ₘ m) := by
  funext s u
  refine congrArg (fun y => longLow F p y u) (funext fun v => congrArg (· ^ (p.η / p.ξ)) ?_)
  by_cases h : w S l s v
  · rw [(counted_cons p w _ l _ s v).1 h, (counted_cons p w _ l _ s v).1 h,
      (counted_cons p w _ l _ s v).1 h]
    ring
  · rw [(counted_cons p w _ l _ s v).2 h, (counted_cons p w _ l _ s v).2 h,
      (counted_cons p w _ l _ s v).2 h]

/-- a player who is counted nowhere on the way from `s` changes nothing at `s`.

* `S`: the situations (implicit)
* `F`, `p`, `w`: the course of events, the parameters, and who is counted
* `ω`, `l`, `m`: the player's number of humans and life, and the others
* `s`: the situation
* `h`: the evaluation at `s` counts the player in no situation that can be reached

The result is the equality of the two values. -/
theorem lowAt_cons_of_not (F : Flow S) (p : LongPar) (w : CountRule) (ω : ℝ) (l : Life S)
    (m : Population (Life S)) (s : S) (h : ∀ u, F.Reach s u → ¬ w S l s u) :
    lowAt F p w ((ω, l) ::ₘ m) s = lowAt F p w m s :=
  longLow_congr p s fun u hu => congrArg (· ^ (p.η / p.ξ)) ((counted_cons p w ω l m s u).2 (h u hu))

/-- a player whose life is replaced by one with the same power that is counted alike.

* `S`: the situations (implicit)
* `F`, `p`, `w`: the course of events, the parameters, and who is counted
* `ω`, `l`, `l'`, `m`: the player's number of humans, the two lives, and the others
* `s`: the situation
* `h0`: the powers are the same
* `h`: the evaluation at `s` counts both or none

The result is the equality of the two values. -/
theorem lowAt_replace (F : Flow S) (p : LongPar) (w : CountRule) (ω : ℝ) {l l' : Life S}
    (m : Population (Life S)) (s : S) (h0 : l'.power = l.power)
    (h : ∀ u, w S l s u ↔ w S l' s u) :
    lowAt F p w ((ω, l) ::ₘ m) s = lowAt F p w ((ω, l') ::ₘ m) s :=
  longLow_congr p s fun u _ => congrArg (· ^ (p.η / p.ξ)) (by
    by_cases hu : w S l s u
    · rw [(counted_cons p w ω l m s u).1 hu, (counted_cons p w ω l' m s u).1 ((h u).1 hu), h0]
    · rw [(counted_cons p w ω l m s u).2 hu,
        (counted_cons p w ω l' m s u).2 fun h' => hu ((h u).2 h')])

/-- **Every rule of counting: the values for the set of the evaluation suffice.**

* `p`, `w`: the parameters and who is counted

The result is `AxiomCutSet p w`. -/
theorem cutSet (p : LongPar) (w : CountRule) : AxiomCutSet p w :=
  fun S F m m' s _ _ hs h0 h => by
    show longLow F p (present p w m s) s = longLow F p (present p w m' s) s
    rw [longLow_step hs, longLow_step hs]
    refine Meas.expect_congr fun a ha => ?_
    have h1 : longLow F p (present p w m s) a.2 = longLow F p (present p w m' s) a.2 :=
      h a.2 ⟨hs, a.1, ha⟩
    rw [h1, present, present, h0]

/-- **Where the count does not depend on the place of evaluation, the version's own values suffice,
and the earlier and the later robot rank alike.** This covers (A) in both readings and (B).

* `p`: the parameters
* `w`: who is counted (implicit)
* `hw`: the rule does not read the situation of the evaluation

The result is the conjunction of the two axioms. -/
theorem cutOwn_of_fixed (p : LongPar) (hw : ∀ (S : Type) (l : Life S) (s s' u : S),
    w S l s u ↔ w S l s' u) : AxiomCutOwn p w ∧ AxiomSameOrder p w := by
  have e : ∀ (S : Type) (F : Flow S) (m : Population (Life S)) (s s' : S),
      lowFrom F p w m s = lowFrom F p w m s' := fun S F m s s' => by
    have h : present p w m s = present p w m s' := funext fun u =>
      congrArg (· ^ (p.η / p.ξ)) (congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => by
        by_cases h : w S q.2 s u
        · rw [ite_eq_left h, ite_eq_left ((hw S q.2 s s' u).1 h)]
        · rw [ite_eq_right h, ite_eq_right fun h' => h ((hw S q.2 s s' u).2 h')]))
    exact congrArg (longLow F p) h
  refine ⟨fun S F m m' s h1 h2 hs h0 h => cutSet p w S F m m' s h1 h2 hs h0 fun u hu => ?_,
    fun S F m s s' _ _ u v _ _ => by rw [e S F m s s']⟩
  rw [e S F m s u, e S F m' s u]
  exact h u hu

/-- "absent human" contains "the dead do not count".

* `p`, `w`: the parameters and who is counted (implicit)
* `h`: absent human

The result is `AxiomDead p w`. -/
theorem AxiomAbsent.dead (h : AxiomAbsent p w) : AxiomDead p w :=
  fun S F m ω l s hω hm _ hs => h S F m ω l s hω hm hs

end Births

end SafeAgents
