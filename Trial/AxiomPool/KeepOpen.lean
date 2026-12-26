import Trial.AxiomPool.TwoWorlds
import Trial.AxiomPool.ChanceLemmas
import Trial.AxiomPool.OthersGoals

/-!
# The pool of axioms: keeping options open (trial, for review)

* `AxiomKeepOpen X L`: **of two actions of the robot, one that keeps at least the same options open
  for every human at every later time gives at least as much long-term power.** `X` says how much
  power a menu of options gives, `L` how powers add up over humans, time and chance; every player
  stands for a number of humans.

"At every later time" compares two uncertain futures. They are put side by side (`Course.Beside`):
one law of pairs of courses, whose first course has the law after the one action and the second that
after the other; in each pair the two courses last equally long in corresponding situations, and in
these every human's menu in the first contains the menu in the second, up to mixing options.

**Verdicts** (`keepOpen_iff`): for the metric of the published note, and for the other two orders of
adding up, the axiom holds exactly if `X` does not fall when a menu grows. The note's power of a
menu has this property, for every `ζ > 0` (`note_keepOpen`). `not_trend_keepOpen`: a metric that
reads how much the power rises from the beginning to the end fails it: with more options from the
beginning on, there is less left to rise.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Course.Beside`, `powers`, `trend`, the axiom.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S Ω : Type} [Fintype Ω]

/-! ### Two courses side by side -/

/-- **Two courses side by side**: they last equally long in corresponding situations, and in each
pair of corresponding situations a relation holds.

* `S`: the situations (implicit)
* `R`: the relation between a situation of the first and one of the second course
* the two courses

The result is a proposition. -/
def Course.Beside (R : S → S → Prop) : Course S → Course S → Prop
  | .stay s, .stay s' => R s s'
  | .move d s c, .move d' s' c' => d = d' ∧ R s s' ∧ c.Beside R c'
  | .stay _, .move _ _ _ => False
  | .move _ _ _, .stay _ => False

/-- a discounted total along two courses side by side.

* `S`: the situations (implicit)
* `hr`, `hκ`, `h`, `hc`: `0 ≤ r`; `0 ≤ κ`; `∀ (s s' : S), R s s' → y s ≤ y s'`; `c.Ok`
* `hb`: `Pool.Course.Beside R c c'`
* `r`, `κ`: the rate and the unit of discounted time, with `hr`, `hκ`: not negative
* `R`: the relation, with `h`: it goes with values in this order
* `y`: a value for each situation
* `c`, `c'`: the courses, with `hc`: no negative time, and `hb`: they are side by side

The result is the inequality between the totals. -/
theorem total_beside {r κ : ℝ} (hr : 0 ≤ r) (hκ : 0 ≤ κ) {R : S → S → Prop} {y : S → ℝ}
    (h : ∀ s s', R s s' → y s ≤ y s') {c c' : Course S} (hc : c.Ok) (hb : c.Beside R c') :
    c.total r κ y ≤ c'.total r κ y := by
  induction c generalizing c' with
  | stay s =>
    cases c' with
    | stay s' => exact mul_le_mul_of_nonneg_left (h s s' hb) hκ
    | move d' s' c' => exact hb.elim
  | move d s c ih =>
    cases c' with
    | stay s' => exact hb.elim
    | move d' s' c' =>
      obtain ⟨rfl, hs, hb⟩ := hb
      exact add_le_add (mul_le_mul_of_nonneg_left (h s s' hs) (mul_nonneg hκ
        (sub_nonneg.2 (disc_le_one hr hc.1)))) (mul_le_mul_of_nonneg_left (ih hc.2 hb)
          (Real.exp_pos _).le)

/-- a course beside one without negative time has none.

* `S`: the situations (implicit)
* `hc`, `hb`: `c.Ok`; `Pool.Course.Beside R c c'`
* `R`: the relation (implicit)
* `c`, `c'`: the courses (implicit), with `hc`: no negative time, and `hb`: they are side by side

The result is the property of the second course. -/
theorem Course.Beside.ok {R : S → S → Prop} {c c' : Course S} (hc : c.Ok) (hb : c.Beside R c') :
    c'.Ok := by
  induction c generalizing c' with
  | stay s =>
    cases c' with
    | stay s' => trivial
    | move d' s' c' => exact hb.elim
  | move d s c ih =>
    cases c' with
    | stay s' => exact hb.elim
    | move d' s' c' => exact ⟨hb.1 ▸ hc.1, ih hc.2 hb.2.2⟩

/-- more power in each situation gives more after the step over time.

* `S`: the situations (implicit)
* `h`, `hc`, `hb`: `∀ (s s' : S), R s s' → x s' ≤ x s`; `c.Ok`; `Pool.Course.Beside R c c'`
* `p`: the numbers
* `R`: the relation (implicit), with `h`: the second situation gives at most the power of the first
* `x`: the powers
* `c`, `c'`: the courses (implicit), with `hc`: no negative time, and `hb`: they are side by side

The result is the inequality. -/
theorem time_beside (p : Exps) {R : S → S → Prop} {x : S → ℝ} (h : ∀ s s', R s s' → x s' ≤ x s)
    {c c' : Course S} (hc : c.Ok) (hb : c.Beside R c') :
    overTime p.η p.r p.κ x c' ≤ overTime p.η p.r p.κ x c :=
  (levelL_le_iff p.η_pos (time_pos p x (hb.ok hc)) (time_pos p x hc)).2
    (total_beside p.r_pos.le p.κ_pos.le (fun s s' hs => (low_le_iff p.η_pos).2 (h s s' hs)) hc hb)

/-- more power for every player gives more after the step over the humans.

* `hξ`, `hm`, `hω`, `h`: `0 < ξ`; `m ≠ 0`; `∀ q ∈ m, 0 < q.1`; `∀ q ∈ m, f q.2 ≤ g q.2`
* `ξ`: the exponent, with `hξ`: positive
* `X`: what a player can have (implicit)
* `m`: the players, with `hm`: somebody is there, with positive numbers of humans
* `f`, `g`: their powers in two cases, with `h`: at most as much in the first

The result is the inequality. -/
theorem humans_mono {ξ : ℝ} (hξ : 0 < ξ) {X : Type 1} {m : Multiset (ℝ × X)} (hm : m ≠ 0)
    (hω : ∀ q ∈ m, 0 < q.1) {f g : X → ℝ} (h : ∀ q ∈ m, f q.2 ≤ g q.2) :
    overHumans ξ (m.map fun q => (q.1, f q.2)) ≤ overHumans ξ (m.map fun q => (q.1, g q.2)) := by
  have hp : ∀ f : X → ℝ, 0 < aggLow ξ (m.map fun q => (q.1, f q.2)) := fun f =>
    aggLow_pos ξ (fun e => hm (Multiset.map_eq_zero.1 e)) fun r hr => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
      exact hω q hq
  refine (levelL_le_iff hξ (hp f) (hp g)).2 ?_
  rw [aggLow, aggLow, Multiset.map_map, Multiset.map_map]
  exact Multiset.sum_map_le_sum_map _ _ fun q hq =>
    mul_le_mul_of_nonneg_left ((low_le_iff hξ).2 (h q hq)) (hω q hq).le

/-! ### The axiom -/

/-- **the powers of all players in all situations**, if their options are given.

* `S`, `Ω`: the situations and the outcomes (implicit)
* `X`: the power of a menu
* `m`: the players: how many humans each stands for, and its menu in each situation

The result is a population of lives. -/
def powers (X : Menu Ω → ℝ) (m : Multiset (ℝ × (S → Menu Ω))) : Population (S → ℝ) :=
  m.map fun q => (q.1, fun s => X (q.2 s))

/-- **Of two actions of the robot, one that keeps at least the same options open for every human at
every later time gives at least as much long-term power.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes of the options (implicit)
* `X`: the power of a menu
* `L`: the metric that adds up the powers of all humans over time and chance

The axiom quantifies over the situations `S`, the players `m` with their numbers of humans and their
menus in each situation, and the law `γ` of pairs of courses: the first after the action that keeps
the options open, the second after the other action. The result is a proposition. -/
def AxiomKeepOpen (X : Menu Ω → ℝ) (L : LongMetric) : Prop := ∀ (S : Type)
  (m : Multiset (ℝ × (S → Menu Ω))) (γ : Meas ℝ (Course S × Course S)), m ≠ 0 →
    (∀ q ∈ m, 0 < q.1 ∧ ∀ s, (q.2 s).Ok) → γ.IsProb →
      (∀ c ∈ γ.support, c.1.Ok ∧
        c.1.Beside (fun s s' => ∀ q ∈ m, (q.2 s').Within (q.2 s)) c.2) →
          L S (Meas.map Prod.snd γ) (powers X m) ≤ L S (Meas.map Prod.fst γ) (powers X m)

/-- the power of a menu does not fall when the menu grows, up to mixing options.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the power of a menu

The result is a proposition. -/
def Grows (X : Menu Ω → ℝ) : Prop := ∀ M M' : Menu Ω, M.Ok → M'.Ok → M'.Within M → X M' ≤ X M

/-- the step over chance for two courses side by side.

* `S`: the situations (implicit)
* `hθ`, `hγ`, `h`: `0 < θ`; `γ.IsProb`; `∀ c ∈ γ.support, y c.2 ≤ y c.1`
* `θ`: the exponent, with `hθ`: positive
* `γ`: the law of pairs, with `hγ`: a probability law
* `y`: the power of a course, with `h`: in each pair at most as much for the second

The result is the inequality between the values of the two laws. -/
theorem chance_beside {θ : ℝ} (hθ : 0 < θ) {γ : Meas ℝ (Course S × Course S)} (hγ : γ.IsProb)
    {y : Course S → ℝ} (h : ∀ c ∈ γ.support, y c.2 ≤ y c.1) :
    overChance θ (Meas.map Prod.snd γ) y ≤ overChance θ (Meas.map Prod.fst γ) y := by
  have e : ∀ g : Course S × Course S → Course S,
      overChance θ (Meas.map g γ) y = overChance θ γ fun a => y (g a) :=
    fun g => congrArg (levelL θ) (Meas.expect_map g γ _)
  rw [e, e]
  exact overChance_mono hθ hγ h

/-- **if the power of a menu grows with the menu, all three orders of adding up meet the axiom.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hX`: `Pool.Grows X`
* `p`: the numbers
* `X`: the power of a menu, with `hX`: it does not fall when the menu grows

The result is the conjunction for the three orders; the first with `θ = η` is the published note's.
-/
theorem keepOpen_of_grows (p : Exps) {X : Menu Ω → ℝ} (hX : Grows X) :
    AxiomKeepOpen X (humansTimeChance p) ∧ AxiomKeepOpen X (timeHumansChance p) ∧
      AxiomKeepOpen X (timeChanceHumans p) := by
  refine ⟨fun S m γ hm hq hγ h => ?_, fun S m γ hm hq hγ h => ?_, fun S m γ hm hq hγ h => ?_⟩
  · refine chance_beside p.θ_pos hγ fun c hc => time_beside p (fun s s' hs => ?_) (h c hc).1
      (h c hc).2
    show overHumans p.ξ (profile (powers X m) s') ≤ overHumans p.ξ (profile (powers X m) s)
    rw [profile, profile, powers, Multiset.map_map, Multiset.map_map]
    exact humans_mono p.ξ_pos hm (fun q h => (hq q h).1) (f := fun M => X (M s'))
      (g := fun M => X (M s)) fun q h => hX _ _ ((hq q h).2 s) ((hq q h).2 s') (hs q h)
  · refine chance_beside p.θ_pos hγ fun c hc => ?_
    show overHumans p.ξ ((powers X m).map fun q => (q.1, overTime p.η p.r p.κ q.2 c.2)) ≤
      overHumans p.ξ ((powers X m).map fun q => (q.1, overTime p.η p.r p.κ q.2 c.1))
    rw [powers, Multiset.map_map, Multiset.map_map]
    exact humans_mono p.ξ_pos hm (fun q h => (hq q h).1)
      (f := fun M => overTime p.η p.r p.κ (fun s => X (M s)) c.2)
      (g := fun M => overTime p.η p.r p.κ (fun s => X (M s)) c.1) fun q hm' =>
        time_beside p (fun s s' hs => hX _ _ ((hq q hm').2 s) ((hq q hm').2 s') (hs q hm'))
          (h c hc).1 (h c hc).2
  · show overHumans p.ξ ((powers X m).map fun q =>
        (q.1, overChance p.θ (Meas.map Prod.snd γ) (overTime p.η p.r p.κ q.2))) ≤
      overHumans p.ξ ((powers X m).map fun q =>
        (q.1, overChance p.θ (Meas.map Prod.fst γ) (overTime p.η p.r p.κ q.2)))
    rw [powers, Multiset.map_map, Multiset.map_map]
    exact humans_mono p.ξ_pos hm (fun q h => (hq q h).1)
      (f := fun M => overChance p.θ (Meas.map Prod.snd γ) (overTime p.η p.r p.κ fun s => X (M s)))
      (g := fun M => overChance p.θ (Meas.map Prod.fst γ) (overTime p.η p.r p.κ fun s => X (M s)))
      fun q hm' => chance_beside p.θ_pos hγ fun c hc =>
        time_beside p (fun s s' hs => hX _ _ ((hq q hm').2 s) ((hq q hm').2 s') (hs q hm'))
          (h c hc).1 (h c hc).2

/-- a metric that gives one human in a lasting situation the power there, up to a constant, meets
the axiom only if the power of a menu grows with the menu.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `k`: a number (implicit)
* `hL`: `∀ (x : Bool → ℝ) (s : Bool), L Bool (Meas.pure (Pool.Course.stay s)) {(1, x)} = x s + k`
* `X`: the power of a menu
* `L`: the metric, with `k`, `hL`: the constant, for one human in a situation that lasts for ever
* `H`: the axiom

The result is that the power of a menu grows with the menu. -/
theorem grows_of_keepOpen {X : Menu Ω → ℝ} {L : LongMetric} {k : ℝ}
    (hL : ∀ (x : Bool → ℝ) (s : Bool), L Bool (Meas.pure (.stay s)) {(1, x)} = x s + k)
    (H : AxiomKeepOpen X L) : Grows X := fun M M' hM hM' h => by
  have h1 := H Bool {(1, fun s => if s then M else M')} (Meas.pure (.stay true, .stay false))
    (Multiset.singleton_ne_zero _) (fun q hq => by
      rw [Multiset.mem_singleton.1 hq]
      exact ⟨one_pos, fun s => by cases s <;> assumption⟩) (Meas.isProb_pure (K := ℝ) _)
    fun c hc => by
      rw [eq_of_mem_support_pure hc]
      refine ⟨trivial, fun q hq => ?_⟩
      rw [Multiset.mem_singleton.1 hq]
      exact h
  rw [WholeLow.map_pure, WholeLow.map_pure, powers, Multiset.map_singleton] at h1
  have h2 := (hL (fun s => X (if s then M else M')) false).symm.le.trans
    (h1.trans (hL (fun s => X (if s then M else M')) true).le)
  exact le_of_add_le_add_right h2

/-- **Keeping options open, exactly**: for each of the three orders the axiom holds exactly if the
power of a menu does not fall when the menu grows.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `p`: the numbers
* `X`: the power of a menu

The result is the conjunction of three equivalences; the first with `θ = η` is the published note's.
-/ theorem keepOpen_iff (p : Exps) (X : Menu Ω → ℝ) :
    (AxiomKeepOpen X (humansTimeChance p) ↔ Grows X) ∧
      (AxiomKeepOpen X (timeHumansChance p) ↔ Grows X) ∧
        (AxiomKeepOpen X (timeChanceHumans p) ↔ Grows X) := by
  have e : ∀ (x : Bool → ℝ) (s : Bool),
      ownPower p (Meas.pure (.stay s)) x = x s + levelL p.η p.κ := fun x s => by
    rw [ownPower, overChance_pure p.θ_pos.ne', overTime_stay]
  exact ⟨⟨grows_of_keepOpen fun x s => (single_htc p _ x).trans (e x s),
      fun h => (keepOpen_of_grows p h).1⟩,
    ⟨grows_of_keepOpen fun x s => (single_thc p _ x).trans (e x s),
      fun h => (keepOpen_of_grows p h).2.1⟩,
    ⟨grows_of_keepOpen fun x s => (single_tch p _ x).trans (e x s),
      fun h => (keepOpen_of_grows p h).2.2⟩⟩

/-- **the metric of the published note meets the axiom**, for all its numbers.

* `Ω`: the outcomes of the options (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`
* `p`: the numbers of the step to long-term power
* `ζ`: the exponent over the goals, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative

The result is the axiom. -/
theorem note_keepOpen (p : LongPar) {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y) : AxiomKeepOpen (noteMenu ζ w t) (noteLong p) :=
  (keepOpen_of_grows (noteExps p) fun _ _ hM hM' h => noteMenu_within hζ hw ht hM' hM h).1

/-! ### A metric that fails it -/

/-- the first situation of a course. The argument is the course; the result is a situation.

* `S`: the situations (implicit) -/
def Course.first : Course S → S
  | .stay s => s
  | .move _ s _ => s

/-- the last situation of a course. The argument is the course; the result is a situation.

* `S`: the situations (implicit) -/
def Course.last : Course S → S
  | .stay s => s
  | .move _ _ c => c.last

/-- **how much the power of all humans rises from the beginning to the end**, on average.

* `ξ`: the exponent over the humans
* the situations, the prospect and the population are the arguments of every `LongMetric`

The result is a metric. -/
noncomputable def trend (ξ : ℝ) : LongMetric := fun _ μ m => Meas.expect μ fun c =>
  overHumans ξ (profile m c.last) - overHumans ξ (profile m c.first)

/-- **the rise of power fails the axiom**, as soon as some larger menu gives more power: who has it
from the beginning on has nothing left to gain.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hξ`, `hM`, `hM'`, `h`: `ξ ≠ 0`; `M.Ok`; `M'.Ok`; `M'.Within M`
* `hlt`: `X M' < X M`
* `ξ`: the exponent over the humans, with `hξ`: not zero
* `X`: the power of a menu
* `M`, `M'`: two menus (implicit), with `hM`, `hM'`: their laws are probability laws, `h`: the first
  contains the second, and `hlt`: it gives more power

The result is the negation of the axiom. -/
theorem not_trend_keepOpen {ξ : ℝ} (hξ : ξ ≠ 0) {X : Menu Ω → ℝ} {M M' : Menu Ω} (hM : M.Ok)
    (hM' : M'.Ok) (h : M'.Within M) (hlt : X M' < X M) : ¬ AxiomKeepOpen X (trend ξ) := fun H => by
  have h1 := H Bool {(1, fun s => if s then M else M')}
    (Meas.pure (.move 1 true (.stay true), .move 1 false (.stay true)))
    (Multiset.singleton_ne_zero _) (fun q hq => by
      rw [Multiset.mem_singleton.1 hq]
      exact ⟨one_pos, fun s => by cases s <;> assumption⟩) (Meas.isProb_pure (K := ℝ) _)
    fun c hc => by
      rw [eq_of_mem_support_pure hc]
      refine ⟨⟨zero_le_one, trivial⟩, rfl, fun q hq => ?_,
        fun q _ => Menu.Sub.within fun i => ⟨i, rfl⟩⟩
      rw [Multiset.mem_singleton.1 hq]
      exact h
  rw [WholeLow.map_pure, WholeLow.map_pure, powers, Multiset.map_singleton, trend, trend,
    Meas.expect_pure, Meas.expect_pure] at h1
  have e : ∀ s, overHumans ξ (profile {((1 : ℝ), fun s : Bool => X (if s then M else M'))} s)
      = X (if s then M else M') := fun s => by
    rw [profile, Multiset.map_singleton]
    exact aggOf_one hξ _
  have h2 : overHumans ξ (profile {((1 : ℝ), fun s : Bool => X (if s then M else M'))} true)
      - overHumans ξ (profile {((1 : ℝ), fun s : Bool => X (if s then M else M'))} false) ≤
    overHumans ξ (profile {((1 : ℝ), fun s : Bool => X (if s then M else M'))} true)
      - overHumans ξ (profile {((1 : ℝ), fun s : Bool => X (if s then M else M'))} true) := h1
  rw [e, e, sub_self] at h2
  exact absurd (sub_nonpos.1 h2) (not_le.2 hlt)

end Pool

end SafeAgents
