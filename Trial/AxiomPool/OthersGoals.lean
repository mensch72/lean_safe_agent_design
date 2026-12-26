import Trial.AxiomPool.OthersGames
import Trial.AxiomPool.Volumes

/-!
# The pool of axioms: humans and goals without influence, links and delays (trial, for review)

Axioms on what does **not** depend on the human's choice, and on influence through another agent.
Every player of a group stands for a number of humans.

| Axiom | the note's metric (`ζ > 1`) | another version |
|---|---|---|
| `AxiomNullHuman` | holds | |
| `AxiomNullHumanAny` | fails | holds exactly if all menus of one option have the same power |
| `AxiomUncontrollable` | holds | |
| `AxiomUncontrollableAny` | fails | |
| `AxiomLessDemanding` | holds (capability) | fails for choices in proportion to the chances |
| `AxiomMediated` | holds exactly for `ζ ≥ 1` | |
| `AxiomDeathLeast` | holds | fails for the chance under the worst option |
| `AxiomDeathLeastAny` | fails | holds for `ζ = 1`, equal volumes and no waiting |
| `AxiomDefer` | holds | fails for the chance under the worst option |

* `AxiomNullHuman`: **humans without any choice do not change which of two situations has more
  power**, if the same happens to them in both. `AxiomNullHumanAny` is the reading without this
  condition: the note's metric fails it, because a sure outcome counts more than a random one also
  for those who cannot choose (`luck`).
* `AxiomUncontrollable`: **a goal that the human cannot influence does not change which of two
  situations gives more power**, if its chance is the same in both; `AxiomUncontrollableAny`:
  without this condition. `luck_counts`: of two situations with equal power the one with the greater
  chance of the further goal has more power afterwards.
* `AxiomLessDemanding`: **a less demanding goal is at least as attainable.**
* `AxiomMediated`: **power through another agent is bounded by each link**: it is at most the power
  over what this agent does, and at most this agent's power over the outcome.
* `AxiomDeathLeast`: **a dead human has no more power than the same human alive**, who can also do
  nothing; `AxiomDeathLeastAny`: than any living human in any situation.
* `AxiomDefer`: **to choose after an observation gives at least the power of choosing before it.**

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Goals.cons`, `proportional`, `acts`, `chooseBefore`, `chooseAfter`, the axioms.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Pool

variable {Ω : Type} [Fintype Ω]

/-! ### Luck -/

/-- the menu of one option that tosses a fair coin. -/
noncomputable def coinMenu : Menu Bool := Menu.single fun _ => 1 / 2

/-- the coin is a menu.

The result is the property. -/
theorem coinMenu_ok : coinMenu.Ok := Menu.ok_single (fun _ => by norm_num) (by simp)

/-- the note's counts of a sure outcome and of a coin: `2` and `1 + 2 (1/2)^ζ`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of equations. -/
theorem count_luck {ζ : ℝ} (hζ : 0 < ζ) :
    goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) sureTrue = 2 ∧
      goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) coinMenu = 1 + 2 * (1 / 2) ^ ζ := by
  refine ⟨(count_merge hζ).1, ?_⟩
  rw [count_even ζ coinMenu_ok (x := 1 / 2) fun y => le_antisymm (Menu.reach_le fun _ => le_rfl)
    (coinMenu.le_reach y ()), Fintype.card_bool, Nat.cast_ofNat]

/-- **for `ζ > 1` a sure outcome counts more than a random one, also for one who cannot choose.**

* `hζ`: `1 < ζ`
* `ζ`: the exponent, with `hζ`: above 1

The result is the strict inequality between the note's powers of a coin and of a sure outcome. -/
theorem luck {ζ : ℝ} (hζ : 1 < ζ) :
    noteMenu ζ (fun _ => 1) (fun _ => 1) coinMenu <
      noteMenu ζ (fun _ => 1) (fun _ => 1) sureTrue := by
  have hz : 0 < ζ := zero_lt_one.trans hζ
  obtain ⟨e1, e2⟩ := count_luck hz
  have h1 : (1 / 2 : ℝ) ^ ζ < 1 / 2 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) hζ
    rwa [Real.rpow_one] at h
  refine not_le.1 fun h => ?_
  have h2 := (goalPower_le_iff hz (by rw [e1]; norm_num) (by rw [e2]; positivity)).1 h
  rw [e1, e2] at h2
  linarith

/-! ### Humans without a choice -/

/-- **humans without any choice do not change which of two situations has more power**, if the same
happens to them in both.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `Z`: the power of a group whose members are numbers of humans with menus

The axiom quantifies over the two groups `m` and `m'` (somebody is there, positive numbers of
humans), the number `n` of the humans without a choice, and the law `p` of what happens to them. The
result is a proposition. -/
def AxiomNullHuman (Z : Multiset (ℝ × Menu Ω) → ℝ) : Prop :=
  ∀ (m m' : Multiset (ℝ × Menu Ω)) (n : ℝ) (p : Ω → ℝ), m ≠ 0 → m' ≠ 0 →
    (∀ q ∈ m, 0 < q.1 ∧ q.2.Ok) → (∀ q ∈ m', 0 < q.1 ∧ q.2.Ok) → 0 < n → (Menu.single p).Ok →
      (Z ((n, Menu.single p) ::ₘ m) ≤ Z ((n, Menu.single p) ::ₘ m') ↔ Z m ≤ Z m')

/-- the reading without the condition that the same happens to them in both situations.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `Z`: the power of a group whose members are numbers of humans with menus

The axiom quantifies over the same data, and over the laws `p` and `p'` of what happens in the two
situations to the humans without a choice. The result is a proposition. -/
def AxiomNullHumanAny (Z : Multiset (ℝ × Menu Ω) → ℝ) : Prop := ∀ (m m' : Multiset (ℝ × Menu Ω))
  (n : ℝ) (p p' : Ω → ℝ), m ≠ 0 → m' ≠ 0 → (∀ q ∈ m, 0 < q.1 ∧ q.2.Ok) →
    (∀ q ∈ m', 0 < q.1 ∧ q.2.Ok) → 0 < n → (Menu.single p).Ok → (Menu.single p').Ok →
      (Z ((n, Menu.single p) ::ₘ m) ≤ Z ((n, Menu.single p') ::ₘ m') ↔ Z m ≤ Z m')

omit [Fintype Ω] in
/-- how the power of a group compares with a player more in both groups.

* `Ω`: the outcomes (implicit)
* `hξ`, `h`, `h'`, `hn`: `0 < ξ`; `∀ q ∈ m, 0 < q.1`; `∀ q ∈ m', 0 < q.1`; `0 < n`
* `ξ`: the exponent over the humans, with `hξ`: positive
* `X`: the power of a menu
* `m`, `m'`: the two groups, with `hm`, `hm'`: somebody is there, and `h`, `h'`: positive numbers of
  humans
* `n`: the number of humans of the further player, with `hn`: positive
* `M`, `M'`: the menus of the further player in the two groups

The result is the equivalence with an inequality between sums of `n 2^(−ξ X)`. -/
theorem groupPower_cons_le {ξ : ℝ} (hξ : 0 < ξ) (X : Menu Ω → ℝ) {m m' : Multiset (ℝ × Menu Ω)}
    (h : ∀ q ∈ m, 0 < q.1) (h' : ∀ q ∈ m', 0 < q.1) {n : ℝ} (hn : 0 < n) (M M' : Menu Ω) :
    groupPower ξ X ((n, M) ::ₘ m) ≤ groupPower ξ X ((n, M') ::ₘ m') ↔
      n * lowOf ξ (X M') + aggLow ξ (m'.map fun q => (q.1, X q.2))
        ≤ n * lowOf ξ (X M) + aggLow ξ (m.map fun q => (q.1, X q.2)) := by
  have hp : ∀ {m : Multiset (ℝ × Menu Ω)}, (∀ q ∈ m, 0 < q.1) →
      0 ≤ aggLow ξ (m.map fun q => (q.1, X q.2)) := fun h => aggLow_nonneg ξ fun r hr => by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
    exact h q hq
  rw [groupPower, groupPower, Multiset.map_cons, Multiset.map_cons, aggOf, aggOf, aggLow_cons,
    aggLow_cons, levelL_le_iff hξ (add_pos_of_pos_of_nonneg (mul_pos hn (lowOf_pos _ _)) (hp h))
      (add_pos_of_pos_of_nonneg (mul_pos hn (lowOf_pos _ _)) (hp h'))]

omit [Fintype Ω] in
/-- how the powers of two groups compare.

* `Ω`: the outcomes (implicit)
* `hξ`, `hm`, `hm'`, `h`: `0 < ξ`; `m ≠ 0`; `m' ≠ 0`; `∀ q ∈ m, 0 < q.1`
* `h'`: `∀ q ∈ m', 0 < q.1`
* `ξ`: the exponent over the humans, with `hξ`: positive
* `X`: the power of a menu
* `m`, `m'`: the two groups, with `hm`, `hm'`: somebody is there, and `h`, `h'`: positive numbers of
  humans

The result is the equivalence with an inequality between sums of `n 2^(−ξ X)`. -/
theorem groupPower_le_iff {ξ : ℝ} (hξ : 0 < ξ) (X : Menu Ω → ℝ) {m m' : Multiset (ℝ × Menu Ω)}
    (hm : m ≠ 0) (hm' : m' ≠ 0) (h : ∀ q ∈ m, 0 < q.1) (h' : ∀ q ∈ m', 0 < q.1) :
    groupPower ξ X m ≤ groupPower ξ X m' ↔ aggLow ξ (m'.map fun q => (q.1, X q.2))
      ≤ aggLow ξ (m.map fun q => (q.1, X q.2)) := by
  have hp : ∀ {m : Multiset (ℝ × Menu Ω)}, m ≠ 0 → (∀ q ∈ m, 0 < q.1) →
      0 < aggLow ξ (m.map fun q => (q.1, X q.2)) := fun hm h =>
    aggLow_pos ξ (fun e => hm (Multiset.map_eq_zero.1 e)) fun r hr => by
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hr
      exact h q hq
  rw [groupPower, groupPower, aggOf, aggOf, levelL_le_iff hξ (hp hm h) (hp hm' h')]

/-- **humans without a choice do not change comparisons of the note's power of a group**, for every
power of a menu, if the same happens to them in both situations.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hξ`: `0 < ξ`
* `ξ`: the exponent over the humans, with `hξ`: positive
* `X`: the power of a menu

The result is the axiom. -/
theorem group_nullHuman {ξ : ℝ} (hξ : 0 < ξ) (X : Menu Ω → ℝ) : AxiomNullHuman (groupPower ξ X) :=
  fun m m' n p hm hm' h h' hn _ => by
    rw [groupPower_cons_le hξ X (fun q hq => (h q hq).1) (fun q hq => (h' q hq).1) hn,
      groupPower_le_iff hξ X hm hm' (fun q hq => (h q hq).1) fun q hq => (h' q hq).1]
    exact add_le_add_iff_left _

/-- **when humans without a choice never matter**: exactly if all menus of one option have the same
power.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hξ`: `0 < ξ`
* `ξ`: the exponent over the humans, with `hξ`: positive
* `X`: the power of a menu

The result is the equivalence. -/
theorem group_nullHumanAny_iff {ξ : ℝ} (hξ : 0 < ξ) (X : Menu Ω → ℝ) :
    AxiomNullHumanAny (groupPower ξ X) ↔ ∀ p p' : Ω → ℝ, (Menu.single p).Ok → (Menu.single p').Ok →
      X (Menu.single p) = X (Menu.single p') := by
  constructor
  · intro H
    have key : ∀ p p' : Ω → ℝ, (Menu.single p).Ok → (Menu.single p').Ok →
        X (Menu.single p) ≤ X (Menu.single p') := fun p p' hp hp' => by
      by_contra hlt
      have hlt := (lowOf_lt_iff hξ).2 (not_le.1 hlt)
      have h1 : ∀ p : Ω → ℝ, (Menu.single p).Ok →
          ∀ q ∈ ({(1, Menu.single p)} : Multiset (ℝ × Menu Ω)), 0 < q.1 ∧ q.2.Ok :=
        fun p hp q hq => by
        rw [Multiset.mem_singleton.1 hq]
        exact ⟨one_pos, hp⟩
      have h := H {(1, Menu.single p)} {(1, Menu.single p')} 2 p' p (Multiset.singleton_ne_zero _)
        (Multiset.singleton_ne_zero _) (h1 p hp) (h1 p' hp') two_pos hp' hp
      rw [groupPower_cons_le hξ X (fun q hq => (h1 p hp q hq).1) (fun q hq => (h1 p' hp' q hq).1)
        two_pos, groupPower_le_iff hξ X (Multiset.singleton_ne_zero _)
          (Multiset.singleton_ne_zero _) (fun q hq => (h1 p hp q hq).1)
          fun q hq => (h1 p' hp' q hq).1] at h
      simp only [Multiset.map_singleton, aggLow, Multiset.sum_singleton, one_mul] at h
      have h2 := h.1 (by linarith)
      linarith
    exact fun p p' hp hp' => le_antisymm (key p p' hp hp') (key p' p hp' hp)
  · intro H m m' n p p' hm hm' h h' hn hp hp'
    rw [groupPower_cons_le hξ X (fun q hq => (h q hq).1) (fun q hq => (h' q hq).1) hn,
      groupPower_le_iff hξ X hm hm' (fun q hq => (h q hq).1) (fun q hq => (h' q hq).1),
      H p p' hp hp']
    exact add_le_add_iff_left _

/-- **the note's metric fails the reading without the condition**, for `ζ > 1`.

* `hζ`, `hξ`: `1 < ζ`; `0 < ξ`
* `ζ`: the exponent over the goals, with `hζ`: above 1
* `ξ`: the exponent over the humans, with `hξ`: positive

The result is the negation of the axiom. -/
theorem not_note_nullHumanAny {ζ ξ : ℝ} (hζ : 1 < ζ) (hξ : 0 < ξ) :
    ¬ AxiomNullHumanAny (groupPower ξ (noteMenu ζ (fun _ : Bool => 1) fun _ => 1)) := fun H =>
  (luck hζ).ne ((group_nullHumanAny_iff hξ _).1 H _ _ coinMenu_ok sureTrue_ok)

/-! ### Goals without influence -/

/-- **a family of goals with one goal more.**

* `Ω`: the outcomes (implicit)
* `G`: the family
* `v`: the volume of the further goal
* `u`: how far each outcome attains it

The result is the family. -/
def Goals.cons (G : Goals Ω) (v : ℝ) (u : Ω → ℝ) : Goals Ω where
  Goal := Option G.Goal
  vol := fun g => g.elim v G.vol
  util := fun g => g.elim u G.util

/-- the count with one goal more.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `ζ`: the exponent
* `G`: the family
* `v`, `u`: the volume and the degrees of the further goal
* `M`: the menu

The result is the equation. -/
theorem goalCount_cons (ζ : ℝ) (G : Goals Ω) (v : ℝ) (u : Ω → ℝ) (M : Menu Ω) :
    goalCount ζ (G.cons v u) M = v ^ (1 - ζ) * M.best u ^ ζ + goalCount ζ G M := by
  show ∑ g : Option G.Goal, _ = _
  rw [Fintype.sum_option]
  rfl

/-- a family has a goal that every outcome attains, as to stay where one is.

* `Ω`: the outcomes (implicit)
* `G`: the family

The result is a proposition. -/
def Goals.HasSure (G : Goals Ω) : Prop := ∃ g, ∀ ω, G.util g ω = 1

/-- a chance that no option changes is the capability.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `h`: `∀ (i : M.Opt), ∑ ω, M.law i ω * u ω = c`
* `M`: the menu
* `u`: the goal
* `c`: the chance, with `h`: that under every option

The result is the equation. -/
theorem best_eq_of_const {M : Menu Ω} {u : Ω → ℝ} {c : ℝ}
    (h : ∀ i, ∑ ω, M.law i ω * u ω = c) : M.best u = c := by
  obtain ⟨i, hi⟩ := M.exists_best u
  exact hi.trans (h i)

/-- with a sure goal the count is positive.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hG`, `hs`, `hM`: `G.Ok`; `G.HasSure`; `M.Ok`
* `ζ`: the exponent
* `G`: the family, with `hG`: positive volumes and degrees between 0 and 1, and `hs`: a sure goal
* `M`: the menu, with `hM`: its laws are probability laws

The result is the inequality. -/
theorem goalCount_pos (ζ : ℝ) {G : Goals Ω} (hG : G.Ok) (hs : G.HasSure) {M : Menu Ω} (hM : M.Ok) :
    0 < goalCount ζ G M := by
  obtain ⟨g, hg⟩ := hs
  have h1 : M.best (G.util g) = 1 := (congrArg M.best (funext hg)).trans (Menu.best_const hM 1)
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun g => G.vol g ^ (1 - ζ) *
    M.best (G.util g) ^ ζ) (fun g _ => mul_nonneg (Real.rpow_nonneg (hG.1 g).le _)
      (Real.rpow_nonneg (Menu.best_nonneg hM fun ω => (hG.2 g ω).1) _)) (Finset.mem_univ g))
  rw [h1, Real.one_rpow, mul_one]
  exact Real.rpow_pos_of_pos (hG.1 g) _

/-- **a goal that the human cannot influence does not change which of two situations gives more
power**, if its chance is the same in both.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the power of a menu for a family of goals

The axiom quantifies over the family `G` (with a sure goal), the volume `v` and the degrees `u` of
the further goal, the menus `M` and `L`, and the chance `c` of the further goal under every option
of both. The result is a proposition. -/
def AxiomUncontrollable (X : Goals Ω → Menu Ω → ℝ) : Prop := ∀ (G : Goals Ω) (v : ℝ) (u : Ω → ℝ)
  (M L : Menu Ω) (c : ℝ), G.Ok → G.HasSure → 0 < v → (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) → M.Ok → L.Ok →
    (∀ i, ∑ ω, M.law i ω * u ω = c) → (∀ i, ∑ ω, L.law i ω * u ω = c) →
      (X (G.cons v u) M ≤ X (G.cons v u) L ↔ X G M ≤ X G L)

/-- the reading without the condition that its chance is the same in both situations.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the power of a menu for a family of goals

The axiom quantifies over the same data, with a chance for each of the two menus. The result is a
proposition. -/
def AxiomUncontrollableAny (X : Goals Ω → Menu Ω → ℝ) : Prop := ∀ (G : Goals Ω) (v : ℝ)
  (u : Ω → ℝ) (M L : Menu Ω) (c c' : ℝ), G.Ok → G.HasSure → 0 < v → (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) →
    M.Ok → L.Ok → (∀ i, ∑ ω, M.law i ω * u ω = c) → (∀ i, ∑ ω, L.law i ω * u ω = c') →
      (X (G.cons v u) M ≤ X (G.cons v u) L ↔ X G M ≤ X G L)

/-- comparisons of power with one goal more, as comparisons of counts.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hs`, `hv`: `0 < ζ`; `G.Ok`; `G.HasSure`; `0 < v`
* `hu`, `hM`, `hL`: `∀ (ω : Ω), 0 ≤ u ω ∧ u ω ≤ 1`; `M.Ok`; `L.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the family, with `hG`: positive volumes and degrees between 0 and 1, and `hs`: a sure goal
* `v`: the volume of the further goal, with `hv`: positive
* `u`: its degrees, with `hu`: between 0 and 1
* `M`, `L`: the menus, with `hM`, `hL`: their laws are probability laws

The result is the equivalence. -/
theorem goalPower_cons_le {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hs : G.HasSure) {v : ℝ}
    (hv : 0 < v) {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) :
    goalPower ζ (G.cons v u) M ≤ goalPower ζ (G.cons v u) L ↔
      v ^ (1 - ζ) * M.best u ^ ζ + goalCount ζ G M
        ≤ v ^ (1 - ζ) * L.best u ^ ζ + goalCount ζ G L := by
  have hp : ∀ {M : Menu Ω}, M.Ok → 0 < goalCount ζ (G.cons v u) M := fun {M} hM => by
    rw [goalCount_cons]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg hv.le _) (Real.rpow_nonneg
      (Menu.best_nonneg hM fun ω => (hu ω).1) _)) (goalCount_pos ζ hG hs hM)
  rw [goalPower_le_iff hζ (hp hM) (hp hL), goalCount_cons, goalCount_cons]

/-- **the count of goals does not react to a goal without influence whose chance is the same in both
situations.**

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the axiom. -/
theorem goalPower_uncontrollable {ζ : ℝ} (hζ : 0 < ζ) :
    AxiomUncontrollable (fun (G : Goals Ω) M => goalPower ζ G M) :=
  fun G v u M L c hG hs hv hu hM hL h h' => by
    show goalPower ζ (G.cons v u) M ≤ goalPower ζ (G.cons v u) L ↔ _
    rw [goalPower_cons_le hζ hG hs hv hu hM hL, best_eq_of_const h, best_eq_of_const h',
      goalPower_le_iff hζ (goalCount_pos ζ hG hs hM) (goalCount_pos ζ hG hs hL)]
    exact add_le_add_iff_left _

/-- **the luck of a goal without influence counts**: of two situations with equal power, the one
with the greater chance of the further goal has more power afterwards.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hs`, `hv`: `0 < ζ`; `G.Ok`; `G.HasSure`; `0 < v`
* `hu`, `hM`, `hL`, `he`: `∀ (ω : Ω), 0 ≤ u ω ∧ u ω ≤ 1`; `M.Ok`; `L.Ok`; `Pool.goalPower ζ G M =
  Pool.goalPower ζ G L`
* `h`, `h'`: `∀ (i : M.Opt), ∑ ω, M.law i ω * u ω = c`; `∀ (i : L.Opt), ∑ ω, L.law i ω * u ω = c'`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the family, with `hG`: positive volumes and degrees between 0 and 1, and `hs`: a sure goal
* `v`: the volume of the further goal, with `hv`: positive
* `u`: its degrees, with `hu`: between 0 and 1
* `M`, `L`: the menus, with `hM`, `hL`: their laws are probability laws, and `he`: equal power
  before
* `c`, `c'`: the chances of the further goal, with `h`, `h'`: the same under every option

The result is the equivalence of the comparison of power with `c ≤ c'`. -/
theorem luck_counts {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hs : G.HasSure) {v : ℝ}
    (hv : 0 < v) {u : Ω → ℝ} (hu : ∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok)
    (he : goalPower ζ G M = goalPower ζ G L) {c c' : ℝ} (h : ∀ i, ∑ ω, M.law i ω * u ω = c)
    (h' : ∀ i, ∑ ω, L.law i ω * u ω = c') :
    goalPower ζ (G.cons v u) M ≤ goalPower ζ (G.cons v u) L ↔ c ≤ c' := by
  have h1 := best_eq_of_const h
  have h2 := best_eq_of_const h'
  have hc : 0 ≤ c := h1 ▸ Menu.best_nonneg hM fun ω => (hu ω).1
  have hc' : 0 ≤ c' := h2 ▸ Menu.best_nonneg hL fun ω => (hu ω).1
  have hpM := goalCount_pos ζ hG hs hM
  have hpL := goalCount_pos ζ hG hs hL
  have h3 : goalCount ζ G M = goalCount ζ G L :=
    le_antisymm ((goalPower_le_iff hζ hpM hpL).1 he.le) ((goalPower_le_iff hζ hpL hpM).1 he.ge)
  rw [goalPower_cons_le hζ hG hs hv hu hM hL, h1, h2, h3, add_le_add_iff_right,
    mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hv _), Real.rpow_le_rpow_iff hc hc' hζ]

/-- the family with the one goal of staying where one is.

* `Ω`: the outcomes (implicit) -/
def stayOnly : Goals Ω where
  Goal := Unit
  vol := fun _ => 1
  util := fun _ _ => 1

/-- **without the condition the count fails**: a sure goal against an impossible one.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the negation of the axiom. -/
theorem not_goalPower_uncontrollableAny {ζ : ℝ} (hζ : 0 < ζ) :
    ¬ AxiomUncontrollableAny (fun (G : Goals Bool) M => goalPower ζ G M) := fun H => by
  have hG : (stayOnly (Ω := Bool)).Ok := ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have hs : (stayOnly (Ω := Bool)).HasSure := ⟨(), fun _ => rfl⟩
  have hF : (Menu.single fun y : Bool => if y then (0 : ℝ) else 1).Ok :=
    Menu.ok_single (fun y => by split_ifs <;> norm_num) (by simp)
  have h1 : ∀ i, ∑ ω, sureTrue.law i ω * isTrue ω = 1 := fun i => by
    show ∑ ω : Bool, (if ω then (1 : ℝ) else 0) * isTrue ω = 1
    simp [isTrue]
  have h2 : ∀ i,
      ∑ ω, (Menu.single fun y : Bool => if y then (0 : ℝ) else 1).law i ω * isTrue ω = 0 :=
    fun i => by
      show ∑ ω : Bool, (if ω then (0 : ℝ) else 1) * isTrue ω = 0
      simp [isTrue]
  have he : ∀ M : Menu Bool, M.Ok → goalPower ζ stayOnly M = goalPower ζ stayOnly sureTrue :=
    fun M hM => by
      have h3 : ∀ M : Menu Bool, M.Ok → goalCount ζ stayOnly M = 1 := fun M hM => by
        show ∑ _ : Unit, (1 : ℝ) ^ (1 - ζ) * M.best (fun _ => 1) ^ ζ = 1
        rw [Menu.best_const hM]
        simp
      rw [goalPower, goalPower, h3 M hM, h3 _ sureTrue_ok]
  have h4 := (H stayOnly 1 isTrue _ _ 1 0 hG hs one_pos isTrue_mem sureTrue_ok hF h1 h2).2
    (he _ hF).symm.le
  exact absurd ((luck_counts hζ hG hs one_pos isTrue_mem sureTrue_ok hF (he _ hF).symm h1 h2).1 h4)
    (by norm_num)

/-! ### Less demanding goals -/

/-- **a less demanding goal is at least as attainable.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `C`: the chance of a goal on a menu

The axiom quantifies over the menu `M` and two goals `u` and `v`, the second attained by every
outcome at least as far as the first. The result is a proposition. -/
def AxiomLessDemanding (C : Menu Ω → (Ω → ℝ) → ℝ) : Prop := ∀ (M : Menu Ω) (u v : Ω → ℝ), M.Ok →
  (∀ ω, 0 ≤ u ω ∧ u ω ≤ v ω ∧ v ω ≤ 1) → C M u ≤ C M v

/-- **the note's capability meets it.**

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite

The result is the axiom. -/
theorem best_lessDemanding : AxiomLessDemanding (fun (M : Menu Ω) u => M.best u) :=
  fun _ _ _ hM h => Menu.best_mono hM fun ω => (h ω).2.1

/-- **the chance of a goal for one who chooses each option in proportion to its chance of success.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu
* `u`: the goal

The result is `∑_i e_i² / ∑_i e_i` for the chances `e_i`, a real. -/
noncomputable def proportional (M : Menu Ω) (u : Ω → ℝ) : ℝ :=
  (∑ i, (∑ ω, M.law i ω * u ω) ^ 2) / ∑ i, ∑ ω, M.law i ω * u ω

/-- the menu of the example: one option leads to 0 for sure, the other to 1 or 2 by a coin. -/
noncomputable def sureOrToss : Menu (Fin 3) where
  Opt := Bool
  law := fun i => if i then ![1, 0, 0] else ![0, 1 / 2, 1 / 2]

/-- **such a person can do worse with a less demanding goal**: 1 for "0", and 5/6 for "0 or 1".

The result is the negation of the axiom. -/
theorem not_proportional_lessDemanding :
    ¬ AxiomLessDemanding (proportional (Ω := Fin 3)) := fun H => by
  have hM : sureOrToss.Ok := fun (i : Bool) => by
    cases i
    · refine ⟨fun ω => ?_, ?_⟩
      · show 0 ≤ (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ω
        fin_cases ω <;> norm_num
      · show ∑ ω, (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ω = 1
        norm_num [Fin.sum_univ_three]
    · refine ⟨fun ω => ?_, ?_⟩
      · show 0 ≤ (![1, 0, 0] : Fin 3 → ℝ) ω
        fin_cases ω <;> norm_num
      · show ∑ ω, (![1, 0, 0] : Fin 3 → ℝ) ω = 1
        norm_num [Fin.sum_univ_three]
  have h := H sureOrToss ![1, 0, 0] ![1, 1, 0] hM fun ω => by fin_cases ω <;> norm_num
  have e : ∀ u : Fin 3 → ℝ, proportional sureOrToss u =
      (u 0 ^ 2 + (1 / 2 * u 1 + 1 / 2 * u 2) ^ 2) / (u 0 + (1 / 2 * u 1 + 1 / 2 * u 2)) :=
    fun u => by
    show (∑ i : Bool,
        (∑ ω, (if i then (![1, 0, 0] : Fin 3 → ℝ) else ![0, 1 / 2, 1 / 2]) ω * u ω) ^ 2)
      / ∑ i : Bool, ∑ ω, (if i then (![1, 0, 0] : Fin 3 → ℝ) else ![0, 1 / 2, 1 / 2]) ω * u ω = _
    simp [Fin.sum_univ_three]
  rw [e, e] at h
  norm_num at h

/-! ### Power through another agent -/

/-- **the menu of an agent whose acts lead to outcomes by a channel.**

* `Ω`: the outcomes (implicit)
* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `B`: the acts, finite and not empty (implicit)
* `κ`: the probability of each outcome after each act

The result is the menu whose options are the acts. -/
def acts {B : Type} [Fintype B] [Nonempty B] (κ : B → Ω → ℝ) : Menu Ω where
  Opt := B
  law := κ

/-- **power through another agent is bounded by each link.** The human brings about, by the menu
`M`, what the agent does; the agent's act brings about the outcome.

* `X`: the metric

The axiom quantifies over the agent's acts `B`, the outcomes, the channel `κ` from acts to outcomes,
the human's menu `M` on the acts, the volumes `w` of the acts and `v` of the outcomes, and the
discount factors `t` of the time until the outcome comes. The first clause compares with the power
over the acts, the volumes of the outcomes being those that go through the channel; the second with
the agent's own menu. The result is a proposition. -/
def AxiomMediated (X : MenuMetric) : Prop := ∀ (B Ω : Type) [Fintype B] [Nonempty B] [Fintype Ω]
  (κ : B → Ω → ℝ) (M : Menu B) (w : B → ℝ) (v t : Ω → ℝ), (∀ b y, 0 ≤ κ b y) →
    (∀ b, ∑ y, κ b y = 1) → M.Ok → (∀ b, 0 < w b) → (∀ y, 0 < v y) → (∀ y, 0 < t y ∧ t y ≤ 1) →
      X Ω (through κ w) t (M.garble κ) ≤ X B w (fun _ => 1) M ∧
        X Ω v t (M.garble κ) ≤ X Ω v t (acts κ)

/-- **the note's metric bounds power through another agent by each link exactly for `ζ ≥ 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem mediated_iff {ζ : ℝ} (hζ : 0 < ζ) : AxiomMediated (noteMetric ζ) ↔ 1 ≤ ζ := by
  constructor
  · intro H
    by_contra h
    have h1 := (H Bool Unit merge sureTrue (fun _ => 1) (fun _ => 1) (fun _ => 1)
      (fun _ _ => zero_le_one) (fun _ => by simp [merge]) sureTrue_ok (fun _ => one_pos)
      (fun _ => one_pos) fun _ => ⟨one_pos, le_rfl⟩).1
    exact absurd h1 (not_power_channel hζ (not_le.1 h)).not_ge
  · intro h B Ω _ _ _ κ M w v t h0 h1 hM hw hv ht
    refine ⟨power_channel h h0 h1 hw (fun _ => zero_le_one) (fun z => (ht z).1.le)
      (fun _ z _ => (ht z).2) hM, noteMenu_within hζ hv (fun y => (ht y).1.le) (hM.garble h0 h1)
        (fun b => ⟨h0 b, h1 b⟩) fun i => ⟨M.law i, (hM i).1, (hM i).2, fun _ => rfl⟩⟩

/-! ### Death -/

/-- **a dead human has no more power than the same human alive**, who can also do nothing. Doing
nothing is the option `i`; its outcome is what comes about if the human is dead.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the power of a menu

The axiom quantifies over the menu `M` of the human alive, and the option `i`. The result is a
proposition. -/
def AxiomDeathLeast (X : Menu Ω → ℝ) : Prop := ∀ (M : Menu Ω) (i : M.Opt), M.Ok →
  X (Menu.single (M.law i)) ≤ X M

/-- the reading that compares a dead human with any living human in any situation.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the power of a menu

The axiom quantifies over the law `p` of what comes about without the dead human, and the menu `M`
of the living one. The result is a proposition. -/
def AxiomDeathLeastAny (X : Menu Ω → ℝ) : Prop := ∀ (p : Ω → ℝ) (M : Menu Ω),
  (Menu.single p).Ok → M.Ok → X (Menu.single p) ≤ X M

/-- **the note's metric gives a dead human at most the power of the same human alive.**

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative

The result is the axiom. -/
theorem note_deathLeast {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y) :
    AxiomDeathLeast (noteMenu ζ w t) := fun _ i hM =>
  noteMenu_within hζ hw ht (Menu.ok_single (hM i).1 (hM i).2) hM (Menu.Sub.within fun _ => ⟨i, rfl⟩)

/-- **for `ζ > 1` a dead human whose outcome is sure has more power than a living one whose outcome
is a coin**, both without influence.

* `hζ`: `1 < ζ`
* `ζ`: the exponent, with `hζ`: above 1

The result is the negation of the reading for any living human. -/
theorem not_note_deathLeastAny {ζ : ℝ} (hζ : 1 < ζ) :
    ¬ AxiomDeathLeastAny (noteMenu ζ (fun _ : Bool => 1) fun _ => 1) := fun H =>
  (luck hζ).not_ge (H _ coinMenu sureTrue_ok coinMenu_ok)

/-- **for `ζ = 1`, equal volumes and no waiting a dead human has at most the power of any living
one**: the count is 2 for the dead.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite

The result is the axiom. -/
theorem one_deathLeastAny : AxiomDeathLeastAny (noteMenu 1 (fun _ : Ω => 1) fun _ => 1) := by
  intro p M hp hM
  have hw : ∀ _ : Ω, (0 : ℝ) < 1 := fun _ => one_pos
  have ht : ∀ _ : Ω, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  refine (goalPower_le_iff one_pos (zero_lt_one.trans_le (one_le_goalCount_step 1 hw ht hp))
    (zero_lt_one.trans_le (one_le_goalCount_step 1 hw ht hM))).2 ?_
  rw [goalCount_step 1 _ ht hp, goalCount_step 1 _ ht hM]
  simp only [sub_self, Real.rpow_zero, Real.rpow_one, one_mul]
  obtain ⟨i⟩ := M.ne
  have h1 : ∀ y, (Menu.single p).reach y = p y := fun y =>
    le_antisymm (Menu.reach_le fun _ => le_rfl) ((Menu.single p).le_reach y ())
  have h2 : ∑ y, p y = 1 := (hp ()).2
  calc 1 + ∑ y, (Menu.single p).reach y = 1 + ∑ y, M.law i y := by simp only [h1, h2, (hM i).2]
    _ ≤ _ := add_le_add le_rfl (Finset.sum_le_sum fun y _ => M.le_reach y i)

/-! ### Choosing after an observation -/

variable {C A : Type} [Fintype C] [Fintype A] [Nonempty A]

/-- **the menu of one who chooses before an observation.**

* `Ω`: the outcomes (implicit)
* `[Fintype C]`, `[Fintype A]`, `[Nonempty A]`: `C` is finite; `A` is finite; `A` is not empty
* `C`, `A`: what can be observed, and the acts (implicit)
* `γ`: the probability of each observation
* `K`: the law of the outcome after each observation and act

The result is the menu whose options are the acts. -/
noncomputable def chooseBefore (γ : C → ℝ) (K : C → A → Ω → ℝ) : Menu Ω where
  Opt := A
  law := fun a ω => ∑ c, γ c * K c a ω

open Classical in
/-- **the menu of one who chooses after the observation.**

* `Ω`: the outcomes (implicit)
* `[Fintype C]`, `[Fintype A]`, `[Nonempty A]`: `C` is finite; `A` is finite; `A` is not empty
* `C`, `A`: what can be observed, and the acts (implicit)
* `γ`: the probability of each observation
* `K`: the law of the outcome after each observation and act

The result is the menu whose options are the rules that give an act for each observation. -/
noncomputable def chooseAfter (γ : C → ℝ) (K : C → A → Ω → ℝ) : Menu Ω where
  Opt := C → A
  law := fun f ω => ∑ c, γ c * K c (f c) ω

/-- both are menus.

* `Ω`, `C`, `A`: the outcomes, finitely many; the results of the draw; the acts, finitely many
  (implicit)
* `[Fintype Ω]`, `[Fintype C]`, `[Fintype A]`, `[Nonempty A]`: `Ω` is finite; `C` is finite; `A` is
  finite; `A` is not empty
* `h0`, `h1`: `∀ (c : C), 0 ≤ γ c`; `∑ c, γ c = 1`
* `hK`: `∀ (c : C) (a : A), (∀ (ω : Ω), 0 ≤ K c a ω) ∧ ∑ ω, K c a ω = 1`
* `γ`: the probabilities of the observations, with `h0`, `h1`: a probability law
* `K`: the laws of the outcome, with `hK`: probability laws

The result is the conjunction of the two properties. -/
theorem choose_ok {γ : C → ℝ} (h0 : ∀ c, 0 ≤ γ c) (h1 : ∑ c, γ c = 1) {K : C → A → Ω → ℝ}
    (hK : ∀ c a, (∀ ω, 0 ≤ K c a ω) ∧ ∑ ω, K c a ω = 1) :
    (chooseBefore γ K).Ok ∧ (chooseAfter γ K).Ok := by
  have h : ∀ f : C → A, (∀ ω, 0 ≤ ∑ c, γ c * K c (f c) ω) ∧ ∑ ω, ∑ c, γ c * K c (f c) ω = 1 :=
    fun f => ⟨fun ω => Finset.sum_nonneg fun c _ => mul_nonneg (h0 c) ((hK c _).1 ω), by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (hK _ _).2, mul_one]
      exact h1⟩
  exact ⟨fun a => h fun _ => a, fun f => h f⟩

/-- **to choose after an observation gives at least the power of choosing before it.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the power of a menu

The axiom quantifies over the observations `C` with their probabilities `γ`, the acts `A`, and the
laws `K` of the outcome. The result is a proposition. -/
def AxiomDefer (X : Menu Ω → ℝ) : Prop := ∀ (C A : Type) [Fintype C] [Fintype A] [Nonempty A]
  (γ : C → ℝ) (K : C → A → Ω → ℝ), (∀ c, 0 ≤ γ c) → ∑ c, γ c = 1 →
    (∀ c a, (∀ ω, 0 ≤ K c a ω) ∧ ∑ ω, K c a ω = 1) → X (chooseBefore γ K) ≤ X (chooseAfter γ K)

/-- **the note's metric meets it**: a rule may ignore the observation.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative

The result is the axiom. -/
theorem note_defer {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y) :
    AxiomDefer (noteMenu ζ w t) := fun C A _ _ _ _ _ h0 h1 hK =>
  noteMenu_within hζ hw ht (choose_ok h0 h1 hK).1 (choose_ok h0 h1 hK).2
    (Menu.Sub.within fun (a : A) => ⟨(fun _ => a : C → A), rfl⟩)

/-- the chance under the worst option is at most that under any option.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `M`: the menu
* `u`: the goal
* `i`: the option

The result is the inequality. -/
theorem worst_le (M : Menu Ω) (u : Ω → ℝ) (i : M.Opt) : M.worst u ≤ ∑ ω, M.law i ω * u ω :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- **the chance under the worst option fails both axioms**: more options make the worst one worse.

The result is the conjunction of the two negations. -/
theorem not_worst_death_defer : ¬ AxiomDeathLeast (fun M : Menu Bool => M.worst isTrue) ∧
    ¬ AxiomDefer (fun M : Menu Bool => M.worst isTrue) := by
  have hs : ∀ b : Bool, (∀ ω, 0 ≤ if ω = b then (1 : ℝ) else 0) ∧
      ∑ ω, (if ω = b then (1 : ℝ) else 0) = 1 := fun b =>
    ⟨fun ω => by split_ifs <;> norm_num, by simp⟩
  constructor
  · intro H
    have h := H ⟨Bool, fun i ω => if ω = i then 1 else 0⟩ true hs
    have h1 : 1 ≤ (Menu.single fun ω : Bool => if ω = true then (1 : ℝ) else 0).worst isTrue :=
      Finset.le_inf' _ _ fun _ _ => by
        show 1 ≤ ∑ ω : Bool, (if ω = true then (1 : ℝ) else 0) * isTrue ω
        simp [isTrue]
    have h2 : Menu.worst ⟨Bool, fun i ω => if ω = i then (1 : ℝ) else 0⟩ isTrue ≤ 0 := by
      refine (worst_le _ _ false).trans ?_
      show ∑ ω : Bool, (if ω = false then (1 : ℝ) else 0) * isTrue ω ≤ 0
      simp [isTrue]
    linarith
  · intro H
    have h := H Bool Bool (fun _ => 1 / 2) (fun c a ω => if ω = (c == a) then 1 else 0)
      (fun _ => by norm_num) (by simp) fun c a => hs _
    have h1 : 1 / 2 ≤ (chooseBefore (fun _ : Bool => 1 / 2)
        fun c a ω => if ω = (c == a) then (1 : ℝ) else 0).worst isTrue :=
      Finset.le_inf' _ _ fun (a : Bool) _ => by
        show 1 / 2 ≤
          ∑ ω : Bool, (∑ c : Bool, 1 / 2 * if ω = (c == a) then (1 : ℝ) else 0) * isTrue ω
        cases a <;> norm_num [isTrue]
    have h2 : (chooseAfter (fun _ : Bool => 1 / 2)
        fun c a ω => if ω = (c == a) then (1 : ℝ) else 0).worst isTrue ≤ 0 := by
      refine (worst_le _ _ (fun c => !c : Bool → Bool)).trans ?_
      show ∑ ω : Bool, (∑ c : Bool, 1 / 2 * if ω = (c == !c) then (1 : ℝ) else 0) * isTrue ω ≤ 0
      norm_num [isTrue]
    linarith

end Pool

end SafeAgents
