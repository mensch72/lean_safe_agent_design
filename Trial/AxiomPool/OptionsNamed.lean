import Trial.AxiomPool.OptionsActs
import Trial.AxiomPool.OptionsGoals
import Trial.AxiomPool.OptionsWidths

/-!
# The pool of axioms: options whose own act is a part of the waypoint (trial, for review)

In the published note a waypoint is by default the own act together with its landing; "the landing
only" is a variant. The other files on options have the verdicts for the variant (`noteMenu`); this
file has them for the default (`noteActs`). There the count of a menu is 1 plus the sum of the
shares of its acts (`count_acts`), so that every further act gives more power (`acts_add_lt`), also
a copy.

| Axiom | landing only | act and landing |
|---|---|---|
| `AxiomMenuOnly` | holds | fails; `AxiomSameActs` holds |
| `AxiomMoreOptions` | holds | fails; `AxiomMoreActs` holds |
| `AxiomCoins` | holds | fails; `AxiomCoinPicks` holds |
| `AxiomCloseMenus` | holds | fails; `AxiomCloseActs` holds |
| `AxiomOverlap` | holds | fails; `AxiomOverlapActs` holds |
| `AxiomChanceInclusion` | holds | only (A); `AxiomChanceMoreActs` holds |
| `AxiomNeverBetter`, `AxiomEveryGoal`, `AxiomCopy` | hold | fail |
| `AxiomChoiceHelps`, `AxiomTwoOptions` | hold | hold |
| `AxiomNoHelp` | holds | holds: every further act helps |
| `AxiomAttributes`, `AxiomSameFate`, `AxiomNeutral` | hold | hold |
| `AxiomFurther` | holds | only (A) |
| `AxiomNoChoice`, `AxiomLeastPower` | only (A) | only (A) |
| `AxiomBestOption` | for one landing only | fails |
| `AxiomDifference` | (A) and two landings | fails |
| `AxiomNewOutcome` | holds | holds |
| `AxiomCommonOption` | fails | holds |
| `AxiomFlexibility` | for up to two landings | holds |

(A) stands for: `ζ = 1` and all landings are equally far in time. "Only (A)" is an exact condition
if there are two landings or more (`acts_equal_iff`, `note_noChoice_iff`).

**Acts with names.** Where an axiom fails only because it reads a menu as a set of laws, so that a
copy is the same option to the axiom and a second act to the metric, there is a second reading of
the sentence, in which acts keep their names. Both versions of the note's metric meet it
(`acts_named`). For every metric it follows from the literal reading (`named_of_literal`); the axiom
about a coin is the literal one for lotteries over the pairs of an act and its landing.
`OptionsNamedMore.lean` has a metric that each new axiom excludes, and the remaining axioms.

`AxiomNeverBetter` and `AxiomEveryGoal` fail for goals that read the landing. For goals that read
the pairs, `note_options` has them: it holds for every set of outcomes, so also for the set of
pairs.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Menu.part` and the six axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type} [Fintype Ω]

/-! ### Axioms in which acts keep their names -/

/-- **the same acts give the same power**: `AxiomMenuOnly` in the reading in which acts keep their
names. The acts of the two menus correspond one to one, and those that correspond have the same law.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menus `M` and `L` and over the correspondence `e`. The result is a
proposition. -/
def AxiomSameActs (X : Menu Ω → ℝ) : Prop := ∀ (M L : Menu Ω) (e : M.Opt ≃ L.Opt), M.Ok → L.Ok →
  (∀ i, L.law (e i) = M.law i) → X M = X L

/-- **more acts do not give less power**: `AxiomMoreOptions` in the reading in which acts keep their
names. Different acts of the first menu are different acts of the second, with the same laws.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menus `M` and `L` and over the map `f` that finds each act of `M` in
`L`. The result is a proposition. -/
def AxiomMoreActs (X : Menu Ω → ℝ) : Prop := ∀ (M L : Menu Ω) (f : M.Opt → L.Opt), M.Ok → L.Ok →
  Function.Injective f → (∀ i, L.law (f i) = M.law i) → X M ≤ X L

/-- **a coin that picks one of the acts adds nothing**: `AxiomCoins` in the reading in which acts
keep their names. The goals read the act that the coin picks; the coin is no act of its own.

* `X`: the metric, for all sets of outcomes

The axiom quantifies over the outcomes `Ω`, their volumes `w` and discount factors `t`, the menu `M`
and the probabilities `r` with which the coin picks the acts. The result is a proposition. -/
def AxiomCoinPicks (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M : Menu Ω)
  (r : M.Opt → ℝ), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → (∀ i, 0 ≤ r i) →
    ∑ i, r i = 1 → X (M.Opt × Ω) (fun x => w x.2) (fun x => t x.2)
        (M.recorded.add fun x => r x.1 * M.law x.1 x.2)
      = X (M.Opt × Ω) (fun x => w x.2) (fun x => t x.2) M.recorded

/-- **if the laws of the acts change little, power changes little**: `AxiomCloseMenus` in the
reading in which acts keep their names.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menu `M` and the tolerance `ε`, asks for a distance `δ`, and then
quantifies over the menus `L` whose acts correspond one to one, by `e`, to those of `M`. The result
is a proposition. -/
def AxiomCloseActs (X : Menu Ω → ℝ) : Prop := ∀ M : Menu Ω, M.Ok → ∀ ε > 0, ∃ δ > 0,
  ∀ (L : Menu Ω) (e : M.Opt ≃ L.Opt), L.Ok →
    (∀ i, ∑ ω, |M.law i ω - L.law (e i) ω| ≤ δ) → |X L - X M| < ε

/-- **a move of chance before the choice does not change whether more acts give more power**:
`AxiomChanceInclusion` in the reading in which acts keep their names.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menus `M` and `L`, the map `f` that finds each act of `M` in `L`, the
menu `K` that comes otherwise, and the probability `c`. The result is a proposition. -/
def AxiomChanceMoreActs (X : Menu Ω → ℝ) : Prop := ∀ (M L K : Menu Ω) (f : M.Opt → L.Opt) (c : ℝ),
  M.Ok → L.Ok → K.Ok → Function.Injective f → (∀ i, L.law (f i) = M.law i) → 0 < c → c ≤ 1 →
    (X M < X L → X (Menu.mix c M K) < X (Menu.mix c L K)) ∧
      (X M = X L → X (Menu.mix c M K) = X (Menu.mix c L K))

/-- **the menu with some of the acts.**

* `hS`: `S.Nonempty`
* `Ω`: the outcomes (implicit)
* `M`: the menu
* `S`: the acts that stay, with `hS`: at least one

The result is a menu. -/
def Menu.part {Ω : Type} (M : Menu Ω) (S : Finset M.Opt) (hS : S.Nonempty) : Menu Ω :=
  haveI : Nonempty S := hS.to_subtype
  { Opt := S, law := fun i => M.law i.1 }

/-- **acts can overlap**: `AxiomOverlap` in the reading in which acts keep their names. The two
menus are parts of one menu, so that an act that both have is counted once.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menu `M` and two sets `S` and `T` of its acts that share an act. The
result is a proposition. -/
def AxiomOverlapActs (X : Menu Ω → ℝ) : Prop := ∀ (M : Menu Ω) [DecidableEq M.Opt]
  (S T : Finset M.Opt) (h : (S ∩ T).Nonempty), M.Ok →
    X (M.part (S ∪ T) (h.mono Finset.inter_subset_union)) + X (M.part (S ∩ T) h)
      ≤ X (M.part S (h.mono Finset.inter_subset_left))
        + X (M.part T (h.mono Finset.inter_subset_right))

/-- **the readings with names follow from the literal ones**, for every metric.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `X`: the metric

The result is a conjunction of implications; the second and the third are between the new axioms
and `AxiomChoiceHelps`. -/
theorem named_of_literal (X : Menu Ω → ℝ) : (AxiomMoreOptions X → AxiomMoreActs X) ∧
    (AxiomMoreActs X → AxiomSameActs X) ∧ (AxiomMoreActs X → AxiomChoiceHelps X) ∧
    (AxiomCloseMenus X → AxiomCloseActs X) ∧ (AxiomChanceInclusion X → AxiomChanceMoreActs X) ∧
    (AxiomMenuOnly X → AxiomOverlap X → AxiomOverlapActs X) := by
  refine ⟨fun H M L f hM hL _ h => H M L hM hL fun i => ⟨f i, h i⟩, fun H M L e hM hL h =>
    le_antisymm (H M L e hM hL e.injective h) (H L M e.symm hL hM e.symm.injective fun j => by
      rw [← h, e.apply_symm_apply]), fun H M i hM => H _ M (fun _ => i) (fun _ => hM i) hM
        (fun (_ _ : Unit) _ => rfl) fun _ => rfl, fun H M hM ε hε => ?_,
    fun H M L K f c hM hL hK _ h h0 h1 => H M L K c hM hL hK h0 h1
      (Menu.Sub.within fun i => ⟨f i, h i⟩), fun H1 H2 M _ S T h hM => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := H M hM ε hε
    refine ⟨δ, hδ, fun L e hL h1 => h L hL (fun i => ⟨e i, h1 i⟩) fun j => ⟨e.symm j, ?_⟩⟩
    have h2 := h1 (e.symm j)
    rw [e.apply_symm_apply] at h2
    exact (Finset.sum_congr rfl fun ω _ => abs_sub_comm _ _).trans_le h2
  · have hp : ∀ (S : Finset M.Opt) hS, (M.part S hS).Ok := fun S hS i => hM i.1
    have hS := h.mono (Finset.inter_subset_left (s₁ := S) (s₂ := T))
    have hT := h.mono (Finset.inter_subset_right (s₁ := S) (s₂ := T))
    rw [H1 _ ((M.part S hS).or (M.part T hT)) (hp _ _) ((hp _ _).or (hp _ _))
      (Menu.Sub.within fun i => (Finset.mem_union.1 i.2).elim (fun h => ⟨Sum.inl ⟨i.1, h⟩, rfl⟩)
        fun h => ⟨Sum.inr ⟨i.1, h⟩, rfl⟩)
      (Menu.Sub.within fun (i : S ⊕ T) => match i with
        | Sum.inl i => ⟨⟨i.1, Finset.mem_union_left _ i.2⟩, rfl⟩
        | Sum.inr i => ⟨⟨i.1, Finset.mem_union_right _ i.2⟩, rfl⟩)]
    exact H2 _ _ _ (hp _ _) (hp _ _) (hp _ _)
      (fun i => ⟨⟨i.1, (Finset.mem_inter.1 i.2).1⟩, rfl⟩)
      fun i => ⟨⟨i.1, (Finset.mem_inter.1 i.2).2⟩, rfl⟩

/-! ### The share of an act -/

omit [Fintype Ω] in
/-- sums over the options of a menu with one option, of two menus together, and after a move of
chance.

* `Ω`: the outcomes (implicit)
* `p`: the law of the one option
* `M`, `L`: the two menus
* `c`: the probability of the first menu
* `f`: a number for each law

The result is the conjunction of the three equations. -/
theorem sum_laws (p : Ω → ℝ) (M L : Menu Ω) (c : ℝ) (f : (Ω → ℝ) → ℝ) :
    ∑ i, f ((Menu.single p).law i) = f p ∧
      ∑ i, f ((M.or L).law i) = ∑ i, f (M.law i) + ∑ j, f (L.law j) ∧
      ∑ x, f ((Menu.mix c M L).law x)
        = ∑ i, ∑ j, f fun ω => c * M.law i ω + (1 - c) * L.law j ω :=
  ⟨(Fintype.sum_equiv (Equiv.refl Unit) _ (fun _ => f p) fun _ => rfl).trans (by simp),
    (Fintype.sum_equiv (Equiv.refl (M.Opt ⊕ L.Opt)) _ (fun i => f (Sum.elim M.law L.law i))
      fun _ => rfl).trans (Fintype.sum_sum_type _), Fintype.sum_prod_type _⟩

/-- **the note's metric reads the sum of the shares of the acts.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hM`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `hL`: `L.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative
* `M`, `L`: the menus, with `hM`, `hL`: their options are probability laws

The result: the value of `M`, and when `M` has less or equal power than `L`. -/
theorem acts_value {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y)
    {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) :
    noteActs ζ w t M = 1 / ζ * Real.logb 2 (1 + ∑ i, actShare ζ w t (M.law i)) ∧
      (noteActs ζ w t M < noteActs ζ w t L ↔
        ∑ i, actShare ζ w t (M.law i) < ∑ i, actShare ζ w t (L.law i)) ∧
      (noteActs ζ w t M = noteActs ζ w t L ↔
        ∑ i, actShare ζ w t (M.law i) = ∑ i, actShare ζ w t (L.law i)) := by
  refine ⟨?_, lt_iff_lt_of_le_iff_le (acts_le_iff hζ hw ht hL hM), le_antisymm_iff.trans
    ((and_congr (acts_le_iff hζ hw ht hM hL) (acts_le_iff hζ hw ht hL hM)).trans
      le_antisymm_iff.symm)⟩
  unfold noteActs noteMenu goalPower
  rw [count_acts ζ w ht hM]

/-- without a choice the two readings of the goals agree.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome (implicit)
* `ht`, `hp`: `∀ (y : Ω), 0 ≤ t y`; `(Pool.Menu.single p).Ok`
* `ζ`: the exponent
* `w`: the volumes, `t`: the discount factors, with `ht`: not negative
* `p`: the law of the only option, with `hp`: a probability law

The result: the count, and the equality of the two metrics. -/
theorem acts_single (ζ : ℝ) (w : Ω → ℝ) {t : Ω → ℝ} (ht : ∀ y, 0 ≤ t y) {p : Ω → ℝ}
    (hp : (Menu.single p).Ok) :
    goalCount ζ (stepGoals w t) (Menu.single p) = 1 + actShare ζ w t p ∧
      noteActs ζ w t (Menu.single p) = noteMenu ζ w t (Menu.single p) := by
  have h1 : goalCount ζ (stepGoals w t) (Menu.single p) = 1 + actShare ζ w t p := by
    rw [goalCount_step ζ w ht hp]
    simp only [reach_single, actShare]
  refine ⟨h1, ?_⟩
  unfold noteActs noteMenu goalPower
  rw [count_acts ζ w ht hp, h1, (sum_laws p (Menu.single p) (Menu.single p) 0 _).1]

/-- **every further act gives more power**, also one with the same law as another act.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hM`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y`; `M.Ok`
* `hp`: `(Pool.Menu.single p).Ok`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive
* `M`: the menu, with `hM`: its options are probability laws
* `p`: the law of the new act, with `hp`: a probability law

The result is the strict inequality. -/
theorem acts_add_lt {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 < t y)
    {M : Menu Ω} (hM : M.Ok) {p : Ω → ℝ} (hp : (Menu.single p).Ok) :
    noteActs ζ w t M < noteActs ζ w t (M.add p) := by
  refine (acts_value hζ hw (fun y => (ht y).le) hM (ok_add hM hp)).2.1.2 ?_
  rw [sum_add_law]
  exact lt_add_of_pos_left _ (actShare_pos ζ hw ht hp)

/-! ### The literal axioms -/

/-- **six axioms hold as they stand**: a choice helps; two options give more power than one; an
option that does not help never helps (since every further act helps, there is no such option);
menus of sure options count attributes; equal sure outcomes give equal power; names of landings do
not count.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `ζ`, `w`: as in `acts_add_lt`
* `t`: the discount factors, with `ht`: positive and at most 1

The result is the conjunction. -/
theorem acts_met {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) : AxiomChoiceHelps (noteActs ζ w t) ∧
      AxiomTwoOptions (noteActs ζ w t) ∧ AxiomNoHelp (noteActs ζ w t) ∧
      AxiomAttributes (noteActs ζ w t) ∧ AxiomSameFate w t (noteActs ζ w t) ∧
      AxiomNeutral w t (noteActs ζ w t) := by
  have h0 := fun y => (ht y).1.le
  have ht' : ∀ y, 0 ≤ t y ∧ t y ≤ 1 := fun y => ⟨h0 y, (ht y).2⟩
  have hs : ∀ {M : Menu Ω}, M.Ok → ∀ i, 0 < actShare ζ w t (M.law i) := fun hM i =>
    actShare_pos ζ hw (fun y => (ht y).1) fun _ => hM i
  refine ⟨fun M i hM => ?_, fun p q hp hq _ => acts_add_lt hζ hw (fun y => (ht y).1) hp hq,
    fun M L K hM hL _ h => ?_, ?_, fun y z h1 h2 => ?_, fun π M hM h1 h2 => ?_⟩
  · refine (acts_le_iff hζ hw h0 (fun _ => hM i) hM).2 ?_
    rw [(sum_laws _ M M 0 _).1]
    exact Finset.single_le_sum (f := fun j => actShare ζ w t (M.law j)) (fun j _ => (hs hM j).le)
      (Finset.mem_univ i)
  · have h1 := (acts_value hζ hw h0 (hM.or hL) hM).2.2.1 h
    rw [(sum_laws (fun _ => 0) M L 0 _).2.1] at h1
    linarith [Finset.sum_pos (fun j _ => hs hL j) (Finset.univ_nonempty (α := L.Opt))]
  · obtain ⟨κ, Q, hQ, l, has, h1, h2, h3⟩ := note_attributes hζ hw ht'
    refine ⟨κ, Q, hQ, l, has, h1, h2, fun S hS => ?_⟩
    rw [← h3 S hS]
    unfold noteActs noteMenu goalPower
    rw [count_acts ζ w h0 (ok_sureMenu S hS), goalCount_step ζ w h0 (ok_sureMenu S hS),
      ← Finset.sum_subset (Finset.subset_univ S) fun y _ hy => by
        rw [reach_sureMenu, ite_eq_right hy, mul_zero, Real.zero_rpow hζ.ne', mul_zero]]
    refine congrArg (fun x => (2 : ℝ) ^ (κ * (1 / ζ * Real.logb 2 (1 + x))))
      ((Finset.sum_coe_sort S fun y => actShare ζ w t (sureOf y)).trans
        (Finset.sum_congr rfl fun y hy => ?_))
    have h4 := (acts_single ζ w h0 (ok_sureOf y)).1
    rw [count_sureOf hζ w h0] at h4
    rw [reach_sureMenu, ite_eq_left hy, mul_one, add_left_cancel h4]
  · rw [(acts_single ζ w h0 (ok_sureOf y)).2, (acts_single ζ w h0 (ok_sureOf z)).2]
    exact note_sameFate hζ hw ht' y z h1 h2
  · refine (acts_value hζ hw h0 (ok_rename π hM) hM).2.2.2 (Finset.sum_congr rfl fun i _ => ?_)
    refine (Equiv.sum_comp π _).symm.trans (Finset.sum_congr rfl fun y _ => ?_)
    rw [h1, h2, show (M.rename π).law i (π y) = M.law i y from
      congrArg (M.law i) (π.symm_apply_apply y)]

/-- **nine axioms fail as they stand, since a copy of an act is a second act.** They read a menu as
a set of laws, or as the greatest chances of the landings.

* `[Fintype Ω]`, `[Nonempty Ω]`: `Ω` is finite; `Ω` is not empty
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y`
* `Ω`: the landings, at least one
* `ζ`, `w`, `t`: as in `acts_add_lt`

The result is the conjunction of the negations; the fourth and the fifth are for every set `U` of
goals that read the landing. -/
theorem acts_count_copies [Nonempty Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y) : ¬ AxiomMenuOnly (noteActs ζ w t) ∧ ¬ AxiomMoreOptions (noteActs ζ w t) ∧
      ¬ AxiomCoins (noteActs ζ w t) ∧ (∀ U, ¬ AxiomNeverBetter U (noteActs ζ w t)) ∧
      (∀ U, ¬ AxiomEveryGoal U (noteActs ζ w t)) ∧ ¬ AxiomCloseMenus (noteActs ζ w t) ∧
      ¬ AxiomOverlap (noteActs ζ w t) ∧ ¬ AxiomBestOption (noteActs ζ w t) ∧
      ¬ AxiomDifference (noteActs ζ w t) := by
  obtain ⟨y⟩ := ‹Nonempty Ω›
  obtain ⟨p, hp⟩ : ∃ p : Ω → ℝ, (Menu.single p).Ok := ⟨_, ok_sureOf y⟩
  have hA := ok_add hp hp
  have hlt := acts_add_lt hζ hw ht hp hp
  have one := fun f => (sum_laws p (Menu.single p) (Menu.single p) 0 f).1
  have c1 : ¬ AxiomMenuOnly (noteActs ζ w t) := fun H =>
    haveI : Nonempty Ω := ⟨y⟩
    acts_not_copy hζ hw ht H.copy
  have c3 : ¬ AxiomCoins (noteActs ζ w t) := fun H => by
    have h := H (Menu.single p) (fun _ => 1) hp (fun _ => zero_le_one) (one fun _ => 1)
    rw [show (fun ω => ∑ i, 1 * (Menu.single p).law i ω) = p from
      funext fun ω => (one fun q => 1 * q ω).trans (one_mul _)] at h
    exact hlt.ne' h
  refine ⟨c1, fun H => ?_, c3, fun U H => c3 H.coins, fun U H => c1 H.rest.1, fun H => ?_,
    fun H => ?_, fun H => ?_, fun H => ?_⟩
  · exact absurd (H _ _ hA hp fun (i : Option Unit) => ⟨(), by cases i <;> rfl⟩) (not_le.2 hlt)
  · obtain ⟨δ, hδ, h⟩ := H _ hp _ (sub_pos.2 hlt)
    have h0 : ∑ ω, |p ω - p ω| ≤ δ := by simpa using hδ.le
    exact lt_irrefl _ ((le_abs_self _).trans_lt (h _ hA (fun _ => ⟨some (), h0⟩)
      fun (i : Option Unit) => ⟨(), by cases i <;> exact h0⟩))
  · have h := H _ _ _ hp hp hp (fun i => ⟨i, rfl⟩) fun i => ⟨i, rfl⟩
    have h1 := (acts_le_iff hζ hw (fun y => (ht y).le) (hp.or hp) hp).1 (by linarith)
    rw [(sum_laws p (Menu.single p) (Menu.single p) 0 _).2.1, one] at h1
    linarith [actShare_pos ζ hw ht hp]
  · obtain ⟨(i : Option Unit), hi⟩ := H _ hA
    cases i <;> exact absurd hi (not_le.2 hlt)
  · refine absurd (H _ _ hA hp fun z => ?_) (not_le.2 hlt)
    rw [width_single, Menu.width, reach_add, reach_single, max_self, sub_nonpos]
    exact Finset.le_inf' _ _ fun (i : Option Unit) _ => by cases i <;> exact le_rfl

/-- the share of an act changes continuously with its law.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome
* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, `t`: the discount factors

The result is the continuity. -/
theorem continuous_actShare {ζ : ℝ} (hζ : 0 < ζ) (w t : Ω → ℝ) : Continuous (actShare ζ w t) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul
    ((continuous_const.mul (continuous_apply y)).rpow_const fun _ => Or.inr hζ.le)

/-- **four axioms hold exactly if every act has the same share**, whatever its law: for `ζ = 1` and
all landings equally far in time. They are: no choice is worth the same whatever happens; no choice
is least power; options further apart give no less power; and chance before the choice keeps the
order of a menu and a part of it, where the part may have copies.

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `Ω`: the landings, at least two
* `ζ`, `w`, `t`: as in `acts_met`

The result is the conjunction of the equivalences. -/
theorem acts_equal_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) :
    (AxiomNoChoice (noteActs ζ w t) ↔ ζ = 1 ∧ ∀ y z, t y = t z) ∧
      (AxiomLeastPower (noteActs ζ w t) ↔ ζ = 1 ∧ ∀ y z, t y = t z) ∧
      (AxiomFurther (noteActs ζ w t) ↔ ζ = 1 ∧ ∀ y z, t y = t z) ∧
      (AxiomChanceInclusion (noteActs ζ w t) ↔ ζ = 1 ∧ ∀ y z, t y = t z) := by
  have h0 := fun y => (ht y).1.le
  have hs : ∀ {p : Ω → ℝ}, (Menu.single p).Ok → 0 < actShare ζ w t p := fun hp =>
    actShare_pos ζ hw (fun y => (ht y).1) hp
  have one := fun (p : Ω → ℝ) f => (sum_laws p (Menu.single p) (Menu.single p) 0 f).1
  have hN : AxiomNoChoice (noteActs ζ w t) ↔ ζ = 1 ∧ ∀ y z, t y = t z :=
    (forall₄_congr fun p q hp hq => by
      rw [(acts_single ζ w h0 hp).2, (acts_single ζ w h0 hq).2]).trans (note_noChoice_iff hζ hw ht)
  have hE : AxiomNoChoice (noteActs ζ w t) ↔ ∀ p q : Ω → ℝ, (Menu.single p).Ok →
      (Menu.single q).Ok → actShare ζ w t p ≤ actShare ζ w t q := by
    have h1 : ∀ {p q : Ω → ℝ}, (Menu.single p).Ok → (Menu.single q).Ok →
        (noteActs ζ w t (Menu.single p) ≤ noteActs ζ w t (Menu.single q) ↔
          actShare ζ w t p ≤ actShare ζ w t q) := fun {p q} hp hq => by
      rw [acts_le_iff hζ hw h0 hp hq, one, one]
    exact ⟨fun H p q hp hq => (h1 hp hq).1 (H p q hp hq).le, fun H p q hp hq =>
      le_antisymm ((h1 hp hq).2 (H p q hp hq)) ((h1 hq hp).2 (H q p hq hp))⟩
  refine ⟨hN, (leastPower_iff _).trans ((and_iff_left (acts_met hζ hw ht).1).trans hN),
    Iff.trans ⟨fun H => hE.2 fun p q hp hq => ?_, fun H p q c hp hq hc0 hc1 => ?_⟩ hN,
    Iff.trans ⟨fun H => hE.2 fun p q hp hq => ?_, fun H M L K c hM hL hK hc0 hc1 _ => ?_⟩ hN⟩
  · have h := H p q 1 hp hq zero_le_one le_rfl
    rw [show (fun ω => 1 * p ω + (1 - 1) * q ω) = p from funext fun ω => by ring,
      acts_le_iff hζ hw h0 (ok_add hp hp) (ok_add hp hq), sum_add_law, sum_add_law] at h
    exact le_of_add_le_add_right h
  · have hr := ok_between hp hq hc0 hc1
    rw [acts_le_iff hζ hw h0 (ok_add hp hr) (ok_add hp hq), sum_add_law, sum_add_law]
    exact add_le_add (hE.1 H _ _ hr hq) le_rfl
  · by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (actShare ζ w t q / (actShare ζ w t p - actShare ζ w t q))
    rw [div_lt_iff₀ (sub_pos.2 hlt)] at hn
    have hq0 := hs hq
    have hc : Continuous fun c : ℝ => actShare ζ w t fun ω => c * p ω + (1 - c) * q ω :=
      (continuous_actShare hζ w t).comp (continuous_pi fun ω => by fun_prop)
    have hb : actShare ζ w t (fun ω => 0 * p ω + (1 - 0) * q ω)
        < (n + 2) / (n + 1) * actShare ζ w t q := by
      rw [show (fun ω => 0 * p ω + (1 - 0) * q ω) = q from funext fun ω => by ring]
      exact lt_mul_of_one_lt_left hq0 ((one_lt_div (by positivity)).2 (by linarith))
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 ((hc.tendsto 0).eventually_lt_const hb)
    have hc0 : 0 < min 1 (ε / 2) := lt_min one_pos (half_pos hε)
    have h1 := h (y := min 1 (ε / 2)) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
      exact (min_le_right _ _).trans_lt (half_lt_self hε))
    set c := min 1 (ε / 2)
    have hc1 : c ≤ 1 := min_le_left _ _
    let A : Menu Ω := { Opt := Fin (n + 3), law := fun _ => q }
    let B : Menu Ω := { Opt := Fin (n + 1), law := fun _ => p }
    have hA : A.Ok := fun _ => hq ()
    have hB : B.Ok := fun _ => hp ()
    have hBq := ok_add hB hq
    have h2 := (H A (B.add q) (Menu.single q) c hA hBq hq hc0 hc1
      (Menu.Sub.within fun _ => ⟨none, rfl⟩)).1 (by
        refine (acts_value hζ hw h0 hA hBq).2.1.2 ?_
        rw [sum_add_law]
        simp only [A, B, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        linarith)
    have h3 := (acts_value hζ hw h0 (hA.mix hc0.le hc1 hq) (hBq.mix hc0.le hc1 hq)).2.1.1 h2
    rw [(sum_laws q A (Menu.single q) c _).2.2,
      (sum_laws q (B.add q) (Menu.single q) c _).2.2] at h3
    have h4 : ∀ r : Ω → ℝ, ∑ j, actShare ζ w t (fun ω => c * r ω
        + (1 - c) * (Menu.single q).law j ω) = actShare ζ w t fun ω => c * r ω + (1 - c) * q ω :=
      fun r => one q fun q' => actShare ζ w t fun ω => c * r ω + (1 - c) * q' ω
    simp only [h4] at h3
    rw [sum_add_law B q fun r => actShare ζ w t fun ω => c * r ω + (1 - c) * q ω,
      show (fun ω => c * q ω + (1 - c) * q ω) = q from funext fun ω => by ring] at h3
    simp only [A, B, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      show (fun ω => c * q ω + (1 - c) * q ω) = q from funext fun ω => by ring] at h3
    push_cast at h3
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at h1
    linarith
  · obtain ⟨y⟩ : Nonempty Ω := inferInstance
    have h1 : ∀ {N : Menu Ω}, N.Ok → ∑ i, actShare ζ w t (N.law i)
        = Fintype.card N.Opt * actShare ζ w t (sureOf y) := fun {N} hN => by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i _ => le_antisymm (hE.1 H _ _ (fun _ => hN i) (ok_sureOf y))
        (hE.1 H _ _ (ok_sureOf y) fun _ => hN i)
    have h2 : ∀ N : Menu Ω, (Fintype.card (Menu.mix c N K).Opt : ℝ)
        = Fintype.card N.Opt * Fintype.card K.Opt := fun N => by
      rw [← Nat.cast_mul]
      exact congrArg _ (Fintype.card_prod _ _)
    have h3 : (0 : ℝ) < Fintype.card K.Opt := Nat.cast_pos.2 Fintype.card_pos
    have h4 := hs (ok_sureOf y)
    have h5 := acts_value hζ hw h0 hM hL
    have h6 := acts_value hζ hw h0 (hM.mix hc0.le hc1 hK) (hL.mix hc0.le hc1 hK)
    rw [h1 hM, h1 hL] at h5
    rw [h1 (hM.mix hc0.le hc1 hK), h1 (hL.mix hc0.le hc1 hK), h2, h2] at h6
    refine ⟨fun h => h6.2.1.2 ?_, fun h => h6.2.2.2 ?_⟩
    · exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right
        (lt_of_mul_lt_mul_right (h5.2.1.1 h) h4.le) h3) h4
    · rw [mul_right_cancel₀ h4.ne' (h5.2.2.1 h)]

/-! ### The readings in which acts keep their names -/

/-- a sum over some of the terms, all of them positive, is less than the whole sum unless it has all
terms.

* `[Fintype A]`, `[Fintype B]`: `A` is finite; `B` is finite
* `hf`, `hg`: `Function.Injective f`; `∀ (b : B), 0 < g b`
* `A`, `B`: the two index sets (implicit), finite
* `f`: where the terms are, with `hf`: different places
* `g`: the terms, with `hg`: positive

The result: the inequality, and when it is an equality. -/
theorem sum_injective {A B : Type} [Fintype A] [Fintype B] {f : A → B} (hf : Function.Injective f)
    {g : B → ℝ} (hg : ∀ b, 0 < g b) :
    ∑ a, g (f a) ≤ ∑ b, g b ∧ (∑ a, g (f a) = ∑ b, g b ↔ Function.Surjective f) := by
  have h1 : ∑ a, g (f a) = ∑ b ∈ Finset.univ.map ⟨f, hf⟩, g b :=
    (Finset.sum_map Finset.univ ⟨f, hf⟩ g).symm
  rw [h1]
  refine ⟨Finset.sum_le_univ_sum_of_nonneg fun b => (hg b).le, fun h b => ?_, fun h => ?_⟩
  · by_contra hb
    refine (Finset.sum_lt_sum_of_subset (Finset.subset_univ _) (Finset.mem_univ b) ?_ (hg b)
      fun c _ _ => (hg c).le).ne h
    simpa using hb
  · refine Finset.sum_subset (Finset.subset_univ _) fun b _ hb => ?_
    obtain ⟨a, rfl⟩ := h b
    exact absurd (Finset.mem_map_of_mem ⟨f, hf⟩ (Finset.mem_univ a)) hb

/-- **both readings of the note's metric meet the six axioms with names.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `ζ`, `w`, `t`: as in `acts_met`

The result: five axioms for `noteActs`, the same five for `noteMenu`, and the one about a coin,
which reads the pairs of an act and its landing. -/
theorem acts_named {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) : (AxiomSameActs (noteActs ζ w t) ∧
      AxiomMoreActs (noteActs ζ w t) ∧ AxiomCloseActs (noteActs ζ w t) ∧
      AxiomChanceMoreActs (noteActs ζ w t) ∧ AxiomOverlapActs (noteActs ζ w t)) ∧
    (AxiomSameActs (noteMenu ζ w t) ∧ AxiomMoreActs (noteMenu ζ w t) ∧
      AxiomCloseActs (noteMenu ζ w t) ∧ AxiomChanceMoreActs (noteMenu ζ w t) ∧
      AxiomOverlapActs (noteMenu ζ w t)) ∧ AxiomCoinPicks (noteMetric ζ) := by
  have h0 := fun y => (ht y).1.le
  have ht' : ∀ y, 0 ≤ t y ∧ t y ≤ 1 := fun y => ⟨h0 y, (ht y).2⟩
  have hs : ∀ {M : Menu Ω}, M.Ok → ∀ i, 0 < actShare ζ w t (M.law i) := fun hM i =>
    actShare_pos ζ hw (fun y => (ht y).1) fun _ => hM i
  have hpos : ∀ {M : Menu Ω}, M.Ok → 0 < 1 + ∑ i, actShare ζ w t (M.law i) := fun hM =>
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hs hM i).le)
  have more : AxiomMoreActs (noteActs ζ w t) := fun M L f hM hL hf h => by
    refine (acts_le_iff hζ hw h0 hM hL).2 ?_
    simp only [← h]
    exact (sum_injective hf (hs hL)).1
  have hO := note_options hζ hw ht'
  have hR := note_redundant hζ hw ht'
  have hL := named_of_literal (noteMenu ζ w t)
  refine ⟨⟨(named_of_literal _).2.1 more, more, fun M hM ε hε => ?_, fun M L K f c hM hL hK hf h
    hc0 hc1 => ?_, fun M _ S T h hM => ?_⟩, ⟨hL.2.1 (hL.1 hO.2.2.1), hL.1 hO.2.2.1,
      hL.2.2.2.1 hR.2.1, hL.2.2.2.2.1 hR.2.2.1, hL.2.2.2.2.2 hO.2.1 hR.2.2.2⟩,
    fun Ω' _ w' t' M r hw' ht' hM hr0 hr1 => ?_⟩
  · let F : (M.Opt → Ω → ℝ) → ℝ := fun l => 1 / ζ * Real.logb 2 (1 + ∑ i, actShare ζ w t (l i))
    have hc : Continuous fun l : M.Opt → Ω → ℝ => 1 + ∑ i, actShare ζ w t (l i) :=
      continuous_const.add (continuous_finsetSum _ fun i _ =>
        (continuous_actShare hζ w t).comp (continuous_apply i))
    have hF : ContinuousAt F M.law := continuousAt_const.mul (ContinuousAt.comp
      (g := Real.logb 2) (f := fun l : M.Opt → Ω → ℝ => 1 + ∑ i, actShare ζ w t (l i))
        (Real.continuousAt_logb (hpos hM).ne') hc.continuousAt)
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hF ε hε
    refine ⟨δ / 2, half_pos hδ, fun L e hL h2 => ?_⟩
    have h3 := @h (fun i => L.law (e i)) ((dist_pi_lt_iff hδ).2 fun i => (dist_pi_lt_iff hδ).2
      fun ω => by
        rw [Real.dist_eq, abs_sub_comm]
        exact ((Finset.single_le_sum (f := fun ω => |M.law i ω - L.law (e i) ω|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ ω)).trans (h2 i)).trans_lt (half_lt_self hδ))
    rw [Real.dist_eq] at h3
    rwa [(acts_value hζ hw h0 hL hM).1, (acts_value hζ hw h0 hM hL).1, ← Equiv.sum_comp e]
  · have hsum : ∑ i, actShare ζ w t (M.law i) = ∑ i, actShare ζ w t (L.law (f i)) := by
      simp only [h]
    have t1 := (acts_value hζ hw h0 hM hL).2.2.trans
      ((by rw [hsum] : _ ↔ _).trans (sum_injective hf (hs hL)).2)
    have hMK := hM.mix hc0.le hc1 hK
    have hLK := hL.mix hc0.le hc1 hK
    let F : (Menu.mix c M K).Opt → (Menu.mix c L K).Opt := Prod.map f id
    have hFi : Function.Injective F := hf.prodMap Function.injective_id
    have hFl : ∀ x, (Menu.mix c L K).law (F x) = (Menu.mix c M K).law x := fun x =>
      funext fun ω => congrArg (fun p : Ω → ℝ => c * p ω + (1 - c) * K.law x.2 ω) (h x.1)
    have hsum' : ∑ x, actShare ζ w t ((Menu.mix c M K).law x)
        = ∑ x, actShare ζ w t ((Menu.mix c L K).law (F x)) := by simp only [hFl]
    have t2 := (acts_value hζ hw h0 hMK hLK).2.2.trans
      ((by rw [hsum'] : _ ↔ _).trans (sum_injective hFi (hs hLK)).2)
    have sF : Function.Surjective F ↔ Function.Surjective f := ⟨fun s j => by
      obtain ⟨k⟩ := K.ne
      obtain ⟨x, hx⟩ := s (j, k)
      exact ⟨x.1, congrArg Prod.fst hx⟩, fun s => s.prodMap Function.surjective_id⟩
    exact ⟨fun h => lt_of_le_of_ne (more _ _ F hMK hLK hFi hFl) fun e =>
      h.ne (t1.2 (sF.1 (t2.1 e))), fun e => t2.2 (sF.2 (t1.1 e))⟩
  · have hp : ∀ (S : Finset M.Opt) hS, (M.part S hS).Ok := fun S hS i => hM i.1
    have hv : ∀ (S : Finset M.Opt) hS, noteActs ζ w t (M.part S hS)
        = 1 / ζ * Real.logb 2 (1 + ∑ i ∈ S, actShare ζ w t (M.law i)) := fun S hS => by
      rw [(acts_value hζ hw h0 (hp S hS) (hp S hS)).1]
      exact congrArg (fun x => 1 / ζ * Real.logb 2 (1 + x))
        (Finset.sum_coe_sort S fun i => actShare ζ w t (M.law i))
    have h1 : ∀ S : Finset M.Opt, 0 < 1 + ∑ i ∈ S, actShare ζ w t (M.law i) := fun S =>
      add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hs hM i).le)
    have key : ∀ a b s u : ℝ, a + b = s + u → b ≤ s → b ≤ u →
        (1 + a) * (1 + b) ≤ (1 + s) * (1 + u) := fun a b s u e h h' => by
      obtain rfl : a = s + u - b := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
    have h3 : ∀ {U : Finset M.Opt}, S ∩ T ⊆ U → ∑ i ∈ S ∩ T, actShare ζ w t (M.law i)
        ≤ ∑ i ∈ U, actShare ζ w t (M.law i) := fun hU =>
      Finset.sum_le_sum_of_subset_of_nonneg hU fun i _ _ => (hs hM i).le
    rw [hv, hv, hv, hv, ← mul_add, ← mul_add, ← Real.logb_mul (h1 _).ne' (h1 _).ne',
      ← Real.logb_mul (h1 _).ne' (h1 _).ne']
    exact mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two (mul_pos (h1 _) (h1 _))
      (mul_pos (h1 _) (h1 _))).2 (key _ _ _ _ Finset.sum_union_inter (h3 Finset.inter_subset_left)
        (h3 Finset.inter_subset_right))) (one_div_pos.2 hζ).le
  · have h := (note_options hζ (fun x : M.Opt × Ω' => hw' x.2) fun x =>
      ⟨(ht' x.2).1.le, (ht' x.2).2⟩).2.2.2.1 M.recorded r hM.recorded hr0 hr1
    have e : (fun x : M.Opt × Ω' => ∑ i, r i * M.recorded.law i x)
        = fun x => r x.1 * M.law x.1 x.2 := funext fun x => by
      refine (Finset.sum_eq_single x.1 (fun i _ hi => ?_) fun h =>
        absurd (Finset.mem_univ _) h).trans (congrArg _ (ite_eq_left rfl))
      rw [show M.recorded.law i x = 0 from ite_eq_right fun e => hi e.symm, mul_zero]
    exact (congrArg (fun q => noteMenu ζ (fun x : M.Opt × Ω' => w' x.2) (fun x => t' x.2)
      (M.recorded.add q)) e.symm).trans h

end Pool

end SafeAgents
