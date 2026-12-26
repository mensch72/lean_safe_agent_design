import Trial.AxiomPool.OptionsLemmas

/-!
# The pool of axioms: freedom of choice, more options (trial, for review)

Axioms on one human's menu that ask what more options, other options or no choice do to power.

**One axiom gives the others.** `AxiomEveryGoal U`: a menu that serves every goal in `U` at least as
well gives at least as much power. A metric that meets it, for any set `U` of goals, also meets the
seven axioms below it in the table (`AxiomEveryGoal.rest`). The metric of the published note meets
it for its own goals, to stay and to reach a waypoint (`note_options`), in one round and in
several (`tree_options`).

| Axiom | the note's metric | a metric that fails |
|---|---|---|
| `AxiomEveryGoal` | holds | the number of different options (`lawCount`) |
| `AxiomMenuOnly` | holds | the number of options (`optionCount`) |
| `AxiomMoreOptions` | holds | a human who chooses blindly (`blind`) |
| `AxiomCoins` | holds | the number of different options |
| `AxiomNeverBetter` | holds | the number of different options |
| `AxiomCopy` | holds | the number of options |
| `AxiomChoiceHelps` | holds | a human who chooses blindly |
| `AxiomFurther` | holds | a human who chooses blindly |
| `AxiomTwoOptions` | holds | the chance of one outcome |

The verdicts are for goals that read the landing only; `OptionsActs.lean` has the reading in which
the own act is a part of the waypoint, where `AxiomCopy` fails.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: the axioms; the metrics that fail are in `OptionsLemmas.lean`.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type} [Fintype Ω]

/-! ### The axioms -/

/-- **a menu that is no worse for any goal gives no less power.** The set of the goals that count is
a part of the axiom: the smaller it is, the more the axiom asks.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `U`: the goals that count
* `X`: the metric of menus

The axiom quantifies over two menus `M` and `L`. The result is a proposition. -/
def AxiomEveryGoal (U : Set (Ω → ℝ)) (X : Menu Ω → ℝ) : Prop :=
  ∀ M L : Menu Ω, M.Ok → L.Ok → (∀ u ∈ U, M.best u ≤ L.best u) → X M ≤ X L

/-- **power depends only on what the human can bring about**: two menus with the same lotteries on
the outcomes, mixtures of options included, give equal power. Names and numbers of the options do
not count.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over two menus `M` and `L`. The result is a proposition. -/
def AxiomMenuOnly (X : Menu Ω → ℝ) : Prop :=
  ∀ M L : Menu Ω, M.Ok → L.Ok → M.Within L → L.Within M → X M = X L

/-- **more options do not lower power**: every option of the first menu is one of the second.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over two menus `M` and `L`. The result is a proposition. -/
def AxiomMoreOptions (X : Menu Ω → ℝ) : Prop :=
  ∀ M L : Menu Ω, M.Ok → L.Ok → M.Sub L → X M ≤ X L

/-- **to toss a coin between options is no further option**: a mixture of options adds nothing.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menu `M` and the probabilities `r` of its options in the mixture. The
result is a proposition. -/
def AxiomCoins (X : Menu Ω → ℝ) : Prop := ∀ (M : Menu Ω) (r : M.Opt → ℝ), M.Ok → (∀ i, 0 ≤ r i) →
  ∑ i, r i = 1 → X (M.add fun ω => ∑ i, r i * M.law i ω) = X M

/-- **an option that is never the best one adds nothing**: for every goal that counts, some old
option serves it at least as well.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `U`: the goals that count
* `X`: the metric of menus

The axiom quantifies over the menu `M` and the law `p` of the new option. The result is a
proposition. -/
def AxiomNeverBetter (U : Set (Ω → ℝ)) (X : Menu Ω → ℝ) : Prop := ∀ (M : Menu Ω) (p : Ω → ℝ),
  M.Ok → (Menu.single p).Ok → (∀ u ∈ U, ∑ ω, p ω * u ω ≤ M.best u) → X (M.add p) = X M

/-- **a second copy of an option adds nothing**: the copy has the same consequences.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menu `M` and its option `i`. The result is a proposition. -/
def AxiomCopy (X : Menu Ω → ℝ) : Prop :=
  ∀ (M : Menu Ω) (i : M.Opt), M.Ok → X (M.add (M.law i)) = X M

/-- **no choice gives no more power than a choice**, in the reading that compares a menu with each
of its own options: to lose the choice and to get one of the options does not raise power. The
stricter reading, for any fate and any menu, is `AxiomLeastPower` in `OptionsChance.lean`.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menu `M` and its option `i`. The result is a proposition. -/
def AxiomChoiceHelps (X : Menu Ω → ℝ) : Prop :=
  ∀ (M : Menu Ω) (i : M.Opt), M.Ok → X (Menu.single (M.law i)) ≤ X M

/-- **two options that differ more give no less power**, in the reading on a line: `q` differs from
`p` more than every law between `p` and `q` does. The stricter reading, in which one number of
difference decides for all pairs, is `AxiomDissimilar` in `OptionsChance.lean`.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the laws `p` and `q` of two options and the weight `c` of `p` in the law
between them. The result is a proposition. -/
def AxiomFurther (X : Menu Ω → ℝ) : Prop := ∀ (p q : Ω → ℝ) (c : ℝ), (Menu.single p).Ok →
  (Menu.single q).Ok → 0 ≤ c → c ≤ 1 →
    X ((Menu.single p).add fun ω => c * p ω + (1 - c) * q ω) ≤ X ((Menu.single p).add q)

/-- **two different options give more power than one of them alone.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the laws `p` and `q` of the options, in both orders. The result is a
proposition. -/
def AxiomTwoOptions (X : Menu Ω → ℝ) : Prop := ∀ p q : Ω → ℝ, (Menu.single p).Ok →
  (Menu.single q).Ok → p ≠ q → X (Menu.single p) < X ((Menu.single p).add q)

/-! ### One axiom gives seven others -/

/-- if more goals count, the axiom asks less.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `h`, `H`: `U ⊆ U'`; `Pool.AxiomEveryGoal U X`
* `U`, `U'`: two sets of goals, with `h`: the first is a part of the second
* `X`: the metric, with `H`: it meets the axiom for the first set

The result is the axiom for the second set. -/
theorem AxiomEveryGoal.more {U U' : Set (Ω → ℝ)} (h : U ⊆ U') {X : Menu Ω → ℝ}
    (H : AxiomEveryGoal U X) : AxiomEveryGoal U' X := fun M L hM hL hu =>
  H M L hM hL fun u hm => hu u (h hm)

/-- if more options do not lower power, a choice does not either.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `H`: `Pool.AxiomMoreOptions X`
* `X`: the metric, with `H`: more options do not lower it

The result is the axiom. -/
theorem AxiomMoreOptions.choiceHelps {X : Menu Ω → ℝ} (H : AxiomMoreOptions X) :
    AxiomChoiceHelps X := fun _ i hM => H _ _ (fun _ => hM i) hM fun _ => ⟨i, rfl⟩

/-- if only the lotteries count, a copy adds nothing.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `H`: `Pool.AxiomMenuOnly X`
* `X`: the metric, with `H`: it depends only on the lotteries

The result is the axiom. -/
theorem AxiomMenuOnly.copy {X : Menu Ω → ℝ} (H : AxiomMenuOnly X) : AxiomCopy X := fun M i hM => by
  refine H _ _ (hM.add (hM i).1 (hM i).2) hM (Menu.Sub.within fun j => ?_)
    (Menu.Sub.within fun j => ⟨some j, rfl⟩)
  cases j with
  | none => exact ⟨i, rfl⟩
  | some j => exact ⟨j, rfl⟩

/-- if options that are never the best add nothing, mixtures add nothing.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `H`: `Pool.AxiomNeverBetter U X`
* `U`: the goals that count
* `X`: the metric, with `H`: options that are never the best add nothing

The result is the axiom. -/
theorem AxiomNeverBetter.coins {U : Set (Ω → ℝ)} {X : Menu Ω → ℝ} (H : AxiomNeverBetter U X) :
    AxiomCoins X := fun M r hM h0 h1 => by
  have hw : (Menu.single fun ω => ∑ i, r i * M.law i ω).Within M := fun _ =>
    ⟨r, h0, h1, fun _ => rfl⟩
  refine H M _ hM (Menu.ok_single (fun ω => Finset.sum_nonneg fun i _ =>
    mul_nonneg (h0 i) ((hM i).1 ω)) ?_) fun u _ => ?_
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fun i => (hM i).2, mul_one, h1]
  · have h := hw.best_le u
    rwa [Menu.best_single] at h

/-- **a metric that reads what a menu does for each goal meets the other axioms**, whatever the set
of the goals that count.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `H`: `Pool.AxiomEveryGoal U X`
* `U`: the goals that count
* `X`: the metric, with `H`: a menu that is no worse for any of these goals gives no less power

The result is the conjunction of the seven axioms. -/
theorem AxiomEveryGoal.rest {U : Set (Ω → ℝ)} {X : Menu Ω → ℝ} (H : AxiomEveryGoal U X) :
    AxiomMenuOnly X ∧ AxiomMoreOptions X ∧ AxiomCoins X ∧ AxiomNeverBetter U X ∧ AxiomCopy X ∧
      AxiomChoiceHelps X ∧ AxiomFurther X := by
  have h1 : AxiomMenuOnly X := fun M L hM hL h h' => le_antisymm
    (H _ _ hM hL fun u _ => h.best_le u) (H _ _ hL hM fun u _ => h'.best_le u)
  have h2 : AxiomMoreOptions X := fun M L hM hL h => H _ _ hM hL fun u _ => h.within.best_le u
  have h3 : AxiomNeverBetter U X := fun M p hM hp h => by
    have hA : (M.add p).Ok := hM.add (hp ()).1 (hp ()).2
    have hb : ∀ u ∈ U, (M.add p).best u = M.best u := fun u hu => by
      rw [Menu.best_add]
      exact max_eq_left (h u hu)
    exact le_antisymm (H _ _ hA hM fun u hu => (hb u hu).le) (H _ _ hM hA fun u hu => (hb u hu).ge)
  refine ⟨h1, h2, h3.coins, h3, h1.copy, h2.choiceHelps, fun p q c hp hq h0 hc => ?_⟩
  have hm := ok_between hp hq h0 hc
  refine H _ _ (hp.add (hm ()).1 (hm ()).2) (hp.add (hq ()).1 (hq ()).2) fun u _ => ?_
  rw [Menu.best_add, Menu.best_add, Menu.best_single]
  refine max_le (le_max_left _ _) ?_
  have hs : ∑ ω, (c * p ω + (1 - c) * q ω) * u ω
      = c * ∑ ω, p ω * u ω + (1 - c) * ∑ ω, q ω * u ω := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [hs]
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (∑ ω, p ω * u ω) (∑ ω, q ω * u ω)) h0,
    mul_le_mul_of_nonneg_left (le_max_right (∑ ω, p ω * u ω) (∑ ω, q ω * u ω)) (sub_nonneg.2 hc)]

/-! ### The metric of the published note -/

/-- **power as a count of goals reads what a menu does for each goal.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`: `0 < ζ`; `G.Ok`; `G.HasSure`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the goals, with `hG`, `hS`: a proper family that contains to stay

The result is the axiom for these goals. -/
theorem goals_everyGoal {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.HasSure) :
    AxiomEveryGoal (Set.range G.util) (goalPower ζ G) := fun _ _ hM hL h =>
  (options_le_iff hζ hG hS hM hL).2 (goalCount_mono hζ.le hG hM fun g => h _ ⟨g, rfl⟩)

/-- **the note's metric after one round meets the axioms on more options**: the first axiom for its
own goals, and with it the seven others.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: between 0 and 1

The result is the conjunction of the eight axioms. -/
theorem note_options {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) :
    AxiomEveryGoal (Set.range (stepGoals w t).util) (noteMenu ζ w t) ∧
      AxiomMenuOnly (noteMenu ζ w t) ∧ AxiomMoreOptions (noteMenu ζ w t) ∧
      AxiomCoins (noteMenu ζ w t) ∧
      AxiomNeverBetter (Set.range (stepGoals w t).util) (noteMenu ζ w t) ∧
      AxiomCopy (noteMenu ζ w t) ∧ AxiomChoiceHelps (noteMenu ζ w t) ∧
      AxiomFurther (noteMenu ζ w t) :=
  have h := goals_everyGoal hζ (stepGoals_ok hw ht) (options_stays_step w t)
  ⟨h, h.rest⟩

/-- **the note's metric in several rounds meets the first axiom, and with it the others**: here a
menu is a set of plans, and an outcome is a whole play of the tree.

* `hζ`, `hr`, `hT`: `0 < ζ`; `0 ≤ r`; `T.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the discount rate, with `hr`: not negative
* `T`: the tree, with `hT`: its data are in order

The result is the axiom; the power of the tree is the value of this metric at the menu `T.menu` of
its plans (`Tree.power_eq_goalPower`). -/
theorem tree_options {ζ : ℝ} (hζ : 0 < ζ) {r : ℝ} (hr : 0 ≤ r) {T : Tree} (hT : T.Ok) :
    AxiomEveryGoal (Set.range (T.itins r).util) (goalPower ζ (T.itins r)) :=
  goals_everyGoal hζ (Tree.ok_itins hr hT) (options_stays_itins r T)

/-- **two options give more power than each alone, exactly if the goals tell all laws apart**: for
two different laws some goal is attained better under the second.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`: `0 < ζ`; `G.Ok`; `G.HasSure`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the goals, with `hG`, `hS`: a proper family that contains to stay

The result is the equivalence. -/
theorem goals_twoOptions_iff {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.HasSure) :
    AxiomTwoOptions (goalPower ζ G) ↔ ∀ p q : Ω → ℝ, (Menu.single p).Ok → (Menu.single q).Ok →
      p ≠ q → ∃ g, ∑ ω, p ω * G.util g ω < ∑ ω, q ω * G.util g ω := by
  refine forall₂_congr fun p q => forall₃_congr fun hp hq _ => ?_
  have hA : ((Menu.single p).add q).Ok := hp.add (hq ()).1 (hq ()).2
  have hle : ∀ g, (Menu.single p).best (G.util g) ≤ ((Menu.single p).add q).best (G.util g) :=
    fun g => by rw [Menu.best_add]; exact le_max_left _ _
  rw [lt_iff_le_and_ne, and_iff_right ((options_le_iff hζ hG hS hp hA).2
    (goalCount_mono hζ.le hG hp hle)), Ne, options_eq_goalwise hζ hG hS hp hA hle, not_forall]
  refine exists_congr fun g => ?_
  rw [Menu.best_add, Menu.best_single, eq_comm, max_eq_left_iff, not_le]

/-- **the note's metric gives two different options more power than one of them alone.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive and at most 1

The result is the axiom. -/
theorem note_twoOptions {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) : AxiomTwoOptions (noteMenu ζ w t) := by
  refine (goals_twoOptions_iff hζ (stepGoals_ok hw fun y => ⟨(ht y).1.le, (ht y).2⟩)
    (options_stays_step w t)).2 fun p q hp hq hn => ?_
  obtain ⟨y, hy⟩ := exists_lt_law hp hq hn
  have hs : ∀ l : Ω → ℝ, ∑ ω, l ω * (stepGoals w t).util (some y) ω = l y * t y := fun l => by
    classical
    simp [stepGoals]
  exact ⟨some y, by rw [hs, hs]; exact mul_lt_mul_of_pos_right hy (ht y).1⟩

/-! ### Metrics that fail -/

/-- **the number of options does not meet the axioms on names and copies**: a copy counts again.

The result is the conjunction of the two negations. -/
theorem optionCount_fails :
    ¬ AxiomCopy (optionCount (Ω := Bool)) ∧ ¬ AxiomMenuOnly (optionCount (Ω := Bool)) := by
  have h : ¬ AxiomCopy (optionCount (Ω := Bool)) := fun H => by
    have h1 := H _ () (ok_sureOf true)
    have hc : Fintype.card ((Menu.single (sureOf true)).add
        ((Menu.single (sureOf true)).law ())).Opt = 2 :=
      (Fintype.card_congr (Equiv.refl (Option Unit))).trans (by simp)
    have hs : Fintype.card (Menu.single (sureOf true)).Opt = 1 :=
      (Fintype.card_congr (Equiv.refl Unit)).trans (by simp)
    rw [optionCount, optionCount, hc, hs] at h1
    norm_num at h1
  exact ⟨h, fun H => h H.copy⟩

/-- **the number of different options meets none of the axioms on goals and mixtures**, whatever the
goals that count: a coin toss between two options counts as a third option.

* `U`: the goals that count

The result is the conjunction of the three negations. -/
theorem lawCount_fails (U : Set (Bool → ℝ)) :
    ¬ AxiomCoins (lawCount (Ω := Bool)) ∧ ¬ AxiomNeverBetter U (lawCount (Ω := Bool)) ∧
      ¬ AxiomEveryGoal U (lawCount (Ω := Bool)) := by
  have h : ¬ AxiomCoins (lawCount (Ω := Bool)) := fun H => by
    have hs : ∀ f : Option Unit → ℝ,
        ∑ i : ((Menu.single (sureOf true)).add (sureOf false)).Opt, f i = f none + f (some ()) :=
      fun f => (Fintype.sum_equiv (Equiv.refl (Option Unit)) _ f fun _ => rfl).trans (by simp)
    refine (lawCount_lt fun i e => ?_).ne' (H ((Menu.single (sureOf true)).add (sureOf false))
      (fun _ => 1 / 2) ((ok_sureOf true).add (ok_sureOf false ()).1 (ok_sureOf false ()).2)
      (fun _ => by norm_num) ((hs fun _ => 1 / 2).trans (by norm_num)))
    have h1 := congrFun e true
    have h2 := hs fun i => 1 / 2 * ((Menu.single (sureOf true)).add (sureOf false)).law i true
    have h3 : ((Menu.single (sureOf true)).add (sureOf false)).law (none : Option Unit) true = 0 :=
      sureOf_ne (by simp)
    have h4 : ((Menu.single (sureOf true)).add (sureOf false)).law (some () : Option Unit) true
        = 1 := sureOf_self true
    beta_reduce at h1 h2
    rw [h2, h3, h4] at h1
    cases i with
    | none => exact absurd (h3.symm.trans h1) (by norm_num)
    | some i => exact absurd (h4.symm.trans h1) (by norm_num)
  exact ⟨h, fun H => h H.coins, fun H => h H.rest.2.2.1⟩

/-- the chance 1/2 counts for less than one half of a sure goal if `ζ > 1`.

* `hζ`: `1 < ζ`
* `ζ`: the exponent, with `hζ`: greater than 1

The result is the inequality. -/
theorem half_rpow_lt {ζ : ℝ} (hζ : 1 < ζ) : (1 / 2 : ℝ) ^ ζ < 1 / 2 := by
  simpa using Real.rpow_lt_rpow_of_exponent_gt (x := 1 / 2) (by norm_num) (by norm_num) hζ

/-- **the note's metric for a human who chooses blindly fails the axioms on more options** if
`ζ > 1`: with one more option the human reaches each outcome less reliably.

* `hζ`: `1 < ζ`
* `ζ`: the exponent, with `hζ`: greater than 1

The result is the conjunction of the three negations. -/
theorem blind_fails {ζ : ℝ} (hζ : 1 < ζ) :
    ¬ AxiomChoiceHelps (blind (noteMenu (Ω := Bool) ζ (fun _ => 1) fun _ => 1)) ∧
      ¬ AxiomMoreOptions (blind (noteMenu (Ω := Bool) ζ (fun _ => 1) fun _ => 1)) ∧
      ¬ AxiomFurther (blind (noteMenu (Ω := Bool) ζ (fun _ => 1) fun _ => 1)) := by
  have hz : 0 < ζ := zero_lt_one.trans hζ
  have hG := stepGoals_ok (Ω := Bool) (fun _ => one_pos) fun _ => ⟨zero_le_one, le_refl (1 : ℝ)⟩
  have h1 : (fun ω => (sureOf false ω + sureOf true ω) / 2 : Bool → ℝ) = fun _ => 1 / 2 := by
    funext ω
    cases ω <;> simp [sureOf]
  have hE : (Menu.single fun _ : Bool => (1 / 2 : ℝ)).Ok :=
    Menu.ok_single (fun _ => by norm_num) (by norm_num)
  have key : noteMenu ζ (fun _ => 1) (fun _ => 1) (Menu.single fun _ : Bool => (1 / 2 : ℝ))
      < noteMenu ζ (fun _ => 1) (fun _ => 1) (Menu.single (sureOf true)) := by
    refine (options_lt_iff hz hG (options_stays_step _ _) hE (ok_sureOf true)).2 ?_
    rw [options_count_plain ζ hE, options_count_plain ζ (ok_sureOf true)]
    simp only [reach_single, Fintype.sum_bool, sureOf_self, sureOf_ne (Bool.false_ne_true),
      Real.one_rpow, Real.zero_rpow hz.ne']
    linarith [half_rpow_lt hζ]
  have h : ¬ AxiomChoiceHelps (blind (noteMenu (Ω := Bool) ζ (fun _ => 1) fun _ => 1)) := by
    intro H
    have h2 := H ((Menu.single (sureOf true)).add (sureOf false)) (some ())
      ((ok_sureOf true).add (ok_sureOf false ()).1 (ok_sureOf false ()).2)
    rw [blind_two, h1] at h2
    have h3 : blind (noteMenu (Ω := Bool) ζ (fun _ => 1) fun _ => 1) (Menu.single (sureOf true))
        = noteMenu ζ (fun _ => 1) (fun _ => 1) (Menu.single (sureOf true)) := by
      unfold blind
      congr 2
      funext ω
      have hs : Fintype.card (Menu.single (sureOf true)).Opt = 1 :=
        (Fintype.card_congr (Equiv.refl Unit)).trans (by simp)
      rw [hs, Nat.cast_one, div_one]
      exact (Fintype.sum_equiv (Equiv.refl Unit) _ (fun _ => sureOf true ω) fun _ => rfl).trans
        (by simp)
    exact absurd (h3.symm.le.trans h2) (not_le.2 key)
  refine ⟨h, fun H => h H.choiceHelps, fun H => ?_⟩
  have h2 := H (sureOf true) (sureOf false) 1 (ok_sureOf true) (ok_sureOf false) zero_le_one le_rfl
  rw [blind_two, blind_two, h1] at h2
  have h3 : (fun ω => (1 * sureOf true ω + (1 - 1) * sureOf false ω + sureOf true ω) / 2 : Bool → ℝ)
      = sureOf true := funext fun ω => by ring
  rw [h3] at h2
  exact absurd h2 (not_le.2 key)

/-- **the chance of one outcome gives two options no more power than one alone** if the first makes
the outcome sure.

The result is the negation. -/
theorem oneOutcome_fails : ¬ AxiomTwoOptions fun M : Menu Bool => M.reach true := fun H => by
  have h := H _ _ (ok_sureOf true) (ok_sureOf false) fun e => by
    have h1 := congrFun e true
    rw [sureOf_self, sureOf_ne (by simp)] at h1
    exact one_ne_zero h1
  beta_reduce at h
  rw [reach_add, reach_single, sureOf_self, sureOf_ne (by simp)] at h
  norm_num at h

end Pool

end SafeAgents
