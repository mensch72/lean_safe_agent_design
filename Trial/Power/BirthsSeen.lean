import Trial.AxiomPool.Newborn
import Trial.Power.BirthsKinds

/-!
# Births and deaths over time: how much who counts, by what is seen of a life

`Trial/Power/BirthsTime.lean` compares given rules on who is counted when humans are born and die.
Here the rule is not given. Long-term power is evaluated at a situation `s`, and the power of the
group is taken at a later situation `u`; a metric sees of each human

* whether it **lives now**, at `s`, and
* whether it **lives there**, at `u`,

and the axioms of `Trial/Power/BirthsKinds.lean` for groups with players of such kinds leave one
weight for each of the four kinds (`seenAxioms_iff`): the sum of powerlessness at `u` is
`∑ ω c(now, there) 2^(−ξ I(u))`. Those who live at both moments count in full, `c(1,1) = 1`, since
without births and deaths the metric is the published one. Three weights remain open: `c(1,0)` for
those who live now but no longer there, `c(0,1)` for those who live there but not yet now, and
`c(0,0)` for those who live at neither moment.

**The axioms over time say what these three weights are**; each line is an equivalence, proved in
`Trial/Power/BirthsSeenAxioms.lean`:

| Axiom | holds exactly if | theorem |
|---|---|---|
| who lives in no situation still to come, nor now, changes nothing | `c(0,0) = 0` | `absent_iff` |
| who is not yet born changes nothing | `c(0,0) = c(0,1) = 0` | `unborn_iff` |
| an earlier death changes nothing before it | `c(1,0) = 1`, `c(0,1) = c(0,0)` | `deathSame_iff` |
| the same for the death of somebody who lives now | `c(1,0) = 1` | `deathNow_iff` |
| nothing is gained by an earlier death | `c(1,0) ≥ 1`, `c(0,0) ≥ c(0,1)` | `noGain_iff` |
| a later loss of power of the unborn is a loss | `c(0,1) > 0` | `loss_iff` |
| the metric's own later values suffice | `c(0,1) = 1`, `c(1,0) = c(0,0)` | `own_iff` |
| the earlier and the later robot rank alike | the same | `order_iff` |

What follows for lists of axioms is in `Trial/Power/BirthsSeenLists.lean`: each two of *absent*,
*death* and *own values* single out one of the three rules of `BirthsTime.lean`, and all three
contradict each other. No rule is chosen.

**What is assumed.** Of a life the metric sees only the two facts above and the power at `u`, which
is not negative; it does not see age, or how long somebody has been dead. All axioms ask for
situations and courses of events of any form; for the direction from the axiom to the weights one
small example (`fork`, with four situations) suffices.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {S : Type}

/-! ### What is seen of a life -/

/-- **What is seen of a human** when long-term power is evaluated at one situation and the powers
are added up at a later one: whether the human lives at the first (first entry), and whether it
lives at the second (second entry). -/
abbrev SeenKind : Type := Bool × Bool

open Classical in
/-- the kind of a life.

* `S`: the situations (implicit)
* `l`: the life
* `s`, `u`: the situation of the evaluation, and the one where the powers are added up

The result is the pair of the two facts. -/
noncomputable def seen (l : Life S) (s u : S) : SeenKind :=
  (decide (l.alive s), decide (l.alive u))

/-- the kind of a life, from the two facts.

* `S`: the situations (implicit)
* `l`: the life (implicit)
* `s`, `u`: the situation of the evaluation, and the one where the powers are added up (implicit)
* `a`, `b`, `ha`, `hb`: whether it lives at the first and at the second (`a`, `b` implicit)

The result is the kind. -/
theorem seen_eq {l : Life S} {s u : S} {a b : Bool} (ha : l.alive s ↔ a = true)
    (hb : l.alive u ↔ b = true) : seen l s u = (a, b) := by
  unfold seen
  simp only [ha, hb, Bool.decide_eq_true]

/-- the group at a later situation, as it is seen from the evaluation.

* `S`: the situations (implicit)
* `m`: the population of lives
* `s`, `u`: the situation of the evaluation, and the one where the powers are added up

The result is a group with kinds. -/
noncomputable def seenGroup (m : Population (Life S)) (s u : S) :
    Multiset (SeenKind × ℝ × ℝ) :=
  m.map fun q => (seen q.2 s u, q.1, q.2.power u)

/-- **A power of groups** whose players live now or not, and there or not. -/
abbrev SeenPower : Type := Multiset (SeenKind × ℝ × ℝ) → ℝ

/-- **Long-term powerlessness made of such a power**, as counted from one evaluation.

* `S`: the situations (implicit)
* `F`, `p`: the course of events and the parameters
* `Φ`: the power of a group with kinds
* `m`: the population of lives
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is a real; less is more power. -/
noncomputable def seenFrom (F : Flow S) (p : LongPar) (Φ : SeenPower) (m : Population (Life S))
    (s u : S) : ℝ :=
  longLow F p (fun x => lowOf p.η (Φ (seenGroup m s x))) u

/-- long-term powerlessness at the situation of the evaluation.

* `S`: the situations (implicit)
* `F`, `p`, `Φ`, `m`, `s`: as in `seenFrom`

The result is a real; long-term power is `−(1/η) log₂` of it. -/
noncomputable def seenAt (F : Flow S) (p : LongPar) (Φ : SeenPower) (m : Population (Life S))
    (s : S) : ℝ :=
  seenFrom F p Φ m s s

/-- **A population for the axioms**: positive numbers of humans, somebody lives in every situation,
and no power is negative.

* `S`: the situations (implicit)
* `m`: the population

The result is a proposition, the conjunction of the fields. -/
structure Populated (m : Population (Life S)) : Prop where
  /-- positive numbers, and somebody lives in every situation -/
  peopled : Peopled m
  /-- no power is negative -/
  nonneg : ∀ q ∈ m, ∀ u, 0 ≤ q.2.power u

/-! ### One weight for each kind -/

/-- **The axioms at one moment**, for given parameters: those of `kinds_iff` for the four kinds, and
the published metric for groups whose players all live at both moments.

* `ξ`: the exponent of the published metric
* `Φ`: the power of a group with kinds

The result is a proposition, the conjunction of the fields. -/
structure SeenAxioms (ξ : ℝ) (Φ : SeenPower) : Prop where
  /-- players can be split, a further player changes no comparison, common gains count in full -/
  kinds : KindGroupAxioms (true, true) Φ
  /-- if all live at both moments, the power is the published one -/
  living : ∀ m, IsProfile m → Φ (ofKind (true, true) m) = aggOf ξ m

/-- **The metric with given weights**: `Φ = −(1/ξ) log₂ ∑ ω c(kind) 2^(−ξ x)`, where no weight is
negative and who lives at both moments counts in full.

* `ξ`: the exponent
* `c`: the weight of each kind
* `Φ`: the power of a group with kinds

The result is a proposition. -/
abbrev HasWeights (ξ : ℝ) (c : SeenKind → ℝ) (Φ : SeenPower) : Prop :=
  HasKindWeights (true, true) ξ c Φ

/-- **The axioms at one moment leave one weight for each kind.**

* `ξ`, `hξ`: the exponent, which is positive (`ξ` implicit)
* `Φ`: the power of a group with kinds (implicit)

The result is the equivalence. -/
theorem seenAxioms_iff {ξ : ℝ} (hξ : 0 < ξ) {Φ : SeenPower} :
    SeenAxioms ξ Φ ↔ ∃ c, HasWeights ξ c Φ := by
  rw [← kinds_living_iff hξ]
  exact ⟨fun h => ⟨h.kinds, h.living⟩, fun h => ⟨h.1, h.2⟩⟩

/-! ### First facts -/

section Basic

variable {p : LongPar} {c : SeenKind → ℝ} {Φ : SeenPower} {F : Flow S}

/-- a populated group is one with a player who lives at both moments.

* `S`: the situations (implicit)
* `m`, `hm`: the population (`m` implicit)
* `s`, `u`: the situation of the evaluation, and the one where the powers are added up

The result is the condition of the axioms at one moment. -/
theorem Populated.group {m : Population (Life S)} (hm : Populated m) (s u : S) :
    IsKindGroup (true, true) (seenGroup m s u) := by
  obtain ⟨q, hq, ha⟩ := hm.peopled.2
  refine ⟨⟨_, Multiset.mem_map_of_mem _ hq, ?_⟩, fun r hr => ?_, fun r hr => ?_⟩
  · exact seen_eq (iff_of_true (ha s) rfl) (iff_of_true (ha u) rfl)
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    exact hm.peopled.1 q hq
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    exact hm.nonneg q hq u

/-- one player more keeps the population one for the axioms.

* `S`: the situations (implicit)
* `m`, `hm`: the population (`m` implicit)
* `ω`, `hω`: the number of the further humans, which is positive (`ω` implicit)
* `l`, `hl`: their life, with powers that are not negative (`l` implicit)

The result is the same for the larger population. -/
theorem Populated.cons {m : Population (Life S)} (hm : Populated m) {ω : ℝ} (hω : 0 < ω)
    {l : Life S} (hl : ∀ u, 0 ≤ l.power u) : Populated ((ω, l) ::ₘ m) := by
  obtain ⟨q, hq, ha⟩ := hm.peopled.2
  refine ⟨⟨Multiset.forall_mem_cons.2 ⟨hω, hm.peopled.1⟩, q, Multiset.mem_cons_of_mem hq, ha⟩,
    fun r hr => ?_⟩
  rcases Multiset.mem_cons.1 hr with rfl | hr
  exacts [hl, hm.nonneg r hr]

/-- the sum of powerlessness, with one player more.

* `S`: the situations (implicit)
* `ξ`, `c`: the exponent and the weights
* `ω`, `l`: the further player
* `m`: the population
* `s`, `u`: the situation of the evaluation, and the one where the powers are added up

The result is the equation. -/
theorem kindLow_seen_cons (ξ : ℝ) (c : SeenKind → ℝ) (ω : ℝ) (l : Life S)
    (m : Population (Life S)) (s u : S) : kindLow ξ c (seenGroup ((ω, l) ::ₘ m) s u) =
      ω * c (seen l s u) * lowOf ξ (l.power u) + kindLow ξ c (seenGroup m s u) := by
  rw [seenGroup, Multiset.map_cons, kindLow_cons, seenGroup]

/-- long-term powerlessness does not rise if the sum rises in no situation that can be reached.

* `S`, `F`: the situations and the course of events (implicit)
* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights
* `m`, `m'`, `hm`, `hm'`: two populations (`m`, `m'` implicit)
* `s`: the situation of the evaluation
* `hle`: the first sum is not above the second where `s` can lead

The result is the inequality. -/
theorem HasWeights.seenAt_mono (h : HasWeights p.ξ c Φ) {m m' : Population (Life S)}
    (hm : Populated m) (hm' : Populated m') (s : S)
    (hle : ∀ u, F.Reach s u →
      kindLow p.ξ c (seenGroup m s u) ≤ kindLow p.ξ c (seenGroup m' s u)) :
    seenAt F p Φ m s ≤ seenAt F p Φ m' s :=
  longLow_mono p s fun u hu =>
    (h.low_le_iff p.η_pos p.ξ_pos (hm.group s u) (hm'.group s u)).2 (hle u hu)

/-- long-term powerlessness is the same if the sum is the same wherever one can get.

* `S`, `F`: the situations and the course of events (implicit)
* `p`, `c`, `Φ`: the parameters, the weights and the power of groups (implicit)
* `h`: the metric has these weights
* `m`, `m'`, `hm`, `hm'`: two populations (`m`, `m'` implicit)
* `s`: the situation of the evaluation
* `he`: the two sums agree where `s` can lead

The result is the equation. -/
theorem HasWeights.seenAt_congr (h : HasWeights p.ξ c Φ) {m m' : Population (Life S)}
    (hm : Populated m) (hm' : Populated m') (s : S)
    (he : ∀ u, F.Reach s u →
      kindLow p.ξ c (seenGroup m s u) = kindLow p.ξ c (seenGroup m' s u)) :
    seenAt F p Φ m s = seenAt F p Φ m' s :=
  longLow_congr p s fun u hu =>
    (h.low_eq_iff p.η_pos p.ξ_pos (hm.group s u) (hm'.group s u)).2 (he u hu)

/-- one step of the recursion.

* `S`, `F`, `p`, `Φ`: the situations, the course of events, the parameters and the power of groups
  (implicit)
* `m`: the population
* `s'`, `s`: the situation of the evaluation, and the one whose value is asked for (`s` implicit)
* `he`: `s` is not at the edge

The result is the expectation over the next step. -/
theorem seenFrom_step (m : Population (Life S)) (s' : S) {s : S} (he : ¬ F.edge s) :
    seenFrom F p Φ m s' s = Meas.expect (F.next s) fun a =>
      p.κ * (1 - expFactor p.r a.1) * lowOf p.η (Φ (seenGroup m s' s)) +
        expFactor p.r a.1 * seenFrom F p Φ m s' a.2 := longLow_step he

end Basic

/-! ### The axioms over time -/

/-- the type of axioms over time on a power of groups, for given parameters. -/
abbrev SeenAxiom : Type := LongPar → SeenPower → Prop

/-- **Absent human**: a player who is alive in no situation that can still be reached changes
nothing now. -/
def AxiomSeenAbsent : SeenAxiom := fun p Φ => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l : Life S) (s : S), 0 < ω → Populated m → (∀ u, 0 ≤ l.power u) →
    (∀ u, F.Reach s u → ¬ l.alive u) → seenAt F p Φ ((ω, l) ::ₘ m) s = seenAt F p Φ m s

/-- **The unborn do not count**: a player who is not alive at `s` and is alive in a situation that
can be reached from `s` changes nothing at `s`. -/
def AxiomSeenUnborn : SeenAxiom := fun p Φ => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l : Life S) (s : S), 0 < ω → Populated m → (∀ u, 0 ≤ l.power u) → ¬ l.alive s →
    (∃ u, F.Reach s u ∧ l.alive u) → seenAt F p Φ ((ω, l) ::ₘ m) s = seenAt F p Φ m s

/-- **Shorter**: the second life is the first with an earlier death, before which the evaluation
takes place: it is no longer lived in the situations `D`, which no step leaves; nothing else
changes.

* `S`: the situations (implicit)
* `F`: the course of events
* `l`, `l'`: the life, and the life with the earlier death
* `D`: the situations after the earlier death
* `s`: the situation of the evaluation

The result is a proposition, the conjunction of the fields. -/
structure Shorter (F : Flow S) (l l' : Life S) (D : S → Prop) (s : S) : Prop where
  /-- no step leads out of `D` -/
  closed : ∀ u v, D u → F.Moves u v → D v
  /-- the shorter life is lived somewhere -/
  lived : ∃ u, l.alive u ∧ ¬ D u
  /-- the powers are the same -/
  power : l'.power = l.power
  /-- the shorter life is not lived in `D`, and as before elsewhere -/
  alive : ∀ u, l'.alive u ↔ l.alive u ∧ ¬ D u
  /-- the evaluation takes place before the earlier death -/
  before : ¬ D s

/-- **An earlier death changes nothing before it.** -/
def AxiomSeenDeathSame : SeenAxiom := fun p Φ => ∀ (S : Type) (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l l' : Life S) (D : S → Prop) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → Shorter F l l' D s →
      seenAt F p Φ ((ω, l') ::ₘ m) s = seenAt F p Φ ((ω, l) ::ₘ m) s

/-- **An earlier death of somebody who lives now changes nothing now.** -/
def AxiomSeenDeathNow : SeenAxiom := fun p Φ => ∀ (S : Type) (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l l' : Life S) (D : S → Prop) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → Shorter F l l' D s → l.alive s →
      seenAt F p Φ ((ω, l') ::ₘ m) s = seenAt F p Φ ((ω, l) ::ₘ m) s

/-- **No gain from a death**: an earlier death does not lower long-term powerlessness before it. -/
def AxiomSeenNoGain : SeenAxiom := fun p Φ => ∀ (S : Type) (F : Flow S)
  (m : Population (Life S)) (ω : ℝ) (l l' : Life S) (D : S → Prop) (s : S), 0 < ω → Populated m →
    (∀ u, 0 ≤ l.power u) → Shorter F l l' D s →
      seenAt F p Φ ((ω, l) ::ₘ m) s ≤ seenAt F p Φ ((ω, l') ::ₘ m) s

/-- **A later loss of power of humans who are not yet born is a loss now**: they live at a situation
`t` that can be reached and lasts, have strictly less power there, and nowhere more. -/
def AxiomSeenLoss : SeenAxiom := fun p Φ => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l l' : Life S) (s t : S), 0 < ω → Populated m → (∀ u, 0 ≤ l'.power u) → ¬ l.alive s →
    (∀ u, l'.alive u ↔ l.alive u) → (∀ u, l'.power u ≤ l.power u) → F.Reach s t → F.Lasts t →
    l.alive t → l'.power t < l.power t →
      seenAt F p Φ ((ω, l) ::ₘ m) s < seenAt F p Φ ((ω, l') ::ₘ m) s

/-- **The metric's own later values suffice**: away from the edge, two populations with the same
power at `s`, and with the same long-term powerlessness in every next situation *when it is
evaluated there*, have the same long-term powerlessness at `s`. -/
def AxiomSeenOwn : SeenAxiom := fun p Φ => ∀ (S : Type) (F : Flow S) (m m' : Population (Life S))
  (s : S), Populated m → Populated m' → ¬ F.edge s → Φ (seenGroup m s s) = Φ (seenGroup m' s s) →
    (∀ u, F.Moves s u → seenAt F p Φ m u = seenAt F p Φ m' u) →
      seenAt F p Φ m s = seenAt F p Φ m' s

/-- **The earlier and the later robot rank alike**: if `s'` can be reached from `s`, two next
situations of `s'` compare in the same way as counted from `s` and as counted from `s'`. -/
def AxiomSeenOrder : SeenAxiom := fun p Φ => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (s s' : S), Populated m → F.Reach s s' → ∀ u v, F.Moves s' u → F.Moves s' v →
    (seenFrom F p Φ m s u ≤ seenFrom F p Φ m s v ↔
      seenFrom F p Φ m s' u ≤ seenFrom F p Φ m s' v)

/-! ### The example -/

/-- a human who lives before the present or not, now or not, and at the end or not.

* `b`, `n`, `e`: whether it lives at `before`, at `now`, and at both ends
* `x`: its power in each situation

The result is a life in the example. -/
def lifeOf (b n e : Bool) (x : Four → ℝ) : Life Four :=
  ⟨x, fun | .before => b = true | .now => n = true | _ => e = true⟩

/-- what is seen of such a life.

* `b`, `n`, `e`, `x`: as in `lifeOf`

The result is the conjunction of the kinds that are used. -/
theorem seen_lifeOf (b n e : Bool) (x : Four → ℝ) :
    seen (lifeOf b n e x) .before .before = (b, b) ∧ seen (lifeOf b n e x) .before .now = (b, n) ∧
    seen (lifeOf b n e x) .before .left = (b, e) ∧ seen (lifeOf b n e x) .before .right = (b, e) ∧
    seen (lifeOf b n e x) .now .now = (n, n) ∧ seen (lifeOf b n e x) .now .left = (n, e) ∧
    seen (lifeOf b n e x) .now .right = (n, e) ∧ seen (lifeOf b n e x) .left .left = (e, e) ∧
    seen (lifeOf b n e x) .right .right = (e, e) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact seen_eq Iff.rfl Iff.rfl

/-- humans who live in every situation.

* `S`: the situations (implicit)
* `z`: their power in each situation

The result is a life. -/
def always (z : S → ℝ) : Life S := ⟨z, fun _ => True⟩

/-- a population of one player who lives in every situation.

* `S`: the situations (implicit)
* `N`, `hN`: the number of humans, which is positive (`N` implicit)
* `z`, `hz`: their powers, which are not negative (`z` implicit)

The result is that it is a population for the axioms. -/
theorem populated_always {N : ℝ} (hN : 0 < N) {z : S → ℝ} (hz : ∀ u, 0 ≤ z u) :
    Populated ({(N, always z)} : Population (Life S)) :=
  ⟨⟨fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact hN,
    _, Multiset.mem_singleton_self _, fun _ => trivial⟩,
    fun q hq u => by rw [Multiset.mem_singleton.1 hq]; exact hz u⟩

/-- the sum for one player who lives in every situation.

* `S`: the situations (implicit)
* `ξ`, `c`, `h1`: the exponent and the weights, 1 for who lives at both moments (`c` implicit)
* `N`, `z`: the number of humans and their powers
* `s`, `u`: the situation of the evaluation, and the one where the powers are added up

The result is the equation. -/
theorem kindLow_always (ξ : ℝ) {c : SeenKind → ℝ} (h1 : c (true, true) = 1) (N : ℝ) (z : S → ℝ)
    (s u : S) : kindLow ξ c (seenGroup ({(N, always z)} : Population (Life S)) s u) =
      N * lowOf ξ (z u) := by
  have e : seen (always z) s u = (true, true) :=
    seen_eq (iff_of_true trivial rfl) (iff_of_true trivial rfl)
  show kindLow ξ c (seenGroup ((N, always z) ::ₘ 0) s u) = _
  rw [kindLow_seen_cons, e, h1, mul_one, seenGroup, Multiset.map_zero, kindLow, Multiset.map_zero,
    Multiset.sum_zero, add_zero]
  rfl

/-- the value at `before`.

* `p`, `y`: the parameters and the present powerlessness

The result is its value, with the discount of one step. -/
theorem fork_before (p : LongPar) (y : Four → ℝ) : longLow fork p y .before =
    p.κ * (1 - expFactor p.r 1) * y .before + expFactor p.r 1 * longLow fork p y .now := by
  rw [longLow_step fork_not_edge.1]
  show Meas.expect (Meas.pure (1, Four.now)) _ = _
  rw [Meas.expect_pure]

/-- the discount of one step lies strictly between 0 and 1.

* `p`: the parameters

The result is that the two factors of the recursion are positive. -/
theorem step_pos (p : LongPar) :
    0 < p.κ * (1 - expFactor p.r 1) ∧ 0 < expFactor p.r 1 * p.κ := by
  have h : expFactor p.r 1 < 1 := by
    rw [expFactor, mul_one]
    exact exp_neg_lt_one p.r_pos
  exact ⟨mul_pos p.κ_pos (sub_pos.2 h), mul_pos (expFactor_pos _ _) p.κ_pos⟩

end Births

end SafeAgents
