import Trial.AxiomPool.OptionsChance

/-!
# The pool of axioms: prevention, best options, and what a choice changes (trial, for review)

| Axiom | the note's metric | another version |
|---|---|---|
| `AxiomPrevention`: to attain and to prevent rank alike | two outcomes: holds; more: fails | |
| `AxiomBestOptionGoal`: for one goal only the best option counts | holds | fails for blind choice |
| `AxiomBestOption`: a menu is as good as one of its options | only for a single outcome | |
| `AxiomDifference`: only what the choice changes counts | `ζ = 1`, equal times, two outcomes | |

* `AxiomPrevention`: the verdicts are for outcomes of equal volume that take no time. With two
  outcomes, to prevent one is to attain the other. With three, a third sure option gives more to
  attain and nothing more to prevent (`note_prevention_fails`).
* `AxiomBestOption` fails for every metric in which two different options give more power than each
  alone (`AxiomTwoOptions.notBestOption`).
* `AxiomDifference`: power reads only the widths, the greatest minus the least chance of each
  outcome. A metric that meets it does not count luck (`AxiomDifference.noChoice`), so that the
  note's metric can meet it only for `ζ = 1` and equal times; for two outcomes of equal volume that
  take no time it does exactly for `ζ = 1` (`note_difference_two_iff`). The general condition is in
  `OptionsDifference.lean`. The version `widthPower` meets the axiom, for every `ζ`.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `avoidGoals`, `Menu.width`, `widthPower`, the axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type} [Fintype Ω]

/-! ### The axioms -/

/-- **the power to attain outcomes and the power to prevent them rank menus alike.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric with the goals to attain each outcome
* `Y`: the metric with the goals to prevent each outcome

The axiom quantifies over two menus `M` and `L`. The result is a proposition. -/
def AxiomPrevention (X Y : Menu Ω → ℝ) : Prop :=
  ∀ M L : Menu Ω, M.Ok → L.Ok → (X M ≤ X L ↔ Y M ≤ Y L)

/-- **a menu is no better than one of its options alone.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menu `M` and asks for its option `i`. The result is a proposition. -/
def AxiomBestOption (X : Menu Ω → ℝ) : Prop :=
  ∀ M : Menu Ω, M.Ok → ∃ i, X M ≤ X (Menu.single (M.law i))

/-- **for one goal a menu is as good as its best option**: the reading of `AxiomBestOption` for each
goal by itself.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `C`: the version of capability: a number for each menu and goal

The axiom quantifies over the menu `M` and the goal `u` with degrees in [0, 1]. The result is a
proposition. -/
def AxiomBestOptionGoal (C : Menu Ω → (Ω → ℝ) → ℝ) : Prop := ∀ (M : Menu Ω) (u : Ω → ℝ), M.Ok →
  (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) → (∀ i, C (Menu.single (M.law i)) u ≤ C M u) ∧
    ∃ i, C M u = C (Menu.single (M.law i)) u

omit [Fintype Ω] in
/-- **how much the choice changes the chance of an outcome**: the greatest minus the least chance.

* `Ω`: the outcomes (implicit)
* `M`: the menu
* `y`: the outcome

The result is a real number. -/
noncomputable def Menu.width (M : Menu Ω) (y : Ω) : ℝ :=
  M.reach y - Finset.univ.inf' Finset.univ_nonempty fun i => M.law i y

/-- **a goal counts only as far as the choice changes its chance**: a menu with no smaller width for
any outcome gives no less power.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over two menus `M` and `L`. The result is a proposition. -/
def AxiomDifference (X : Menu Ω → ℝ) : Prop :=
  ∀ M L : Menu Ω, M.Ok → L.Ok → (∀ y, M.width y ≤ L.width y) → X M ≤ X L

/-! ### To attain and to prevent -/

open Classical in
/-- **the goals to prevent each outcome**, and to stay: all of volume 1, and no time counts.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many

The result is a family of goals. -/
noncomputable def avoidGoals (Ω : Type) [Fintype Ω] : Goals Ω where
  Goal := Option Ω
  vol := fun _ => 1
  util := fun g ω => g.elim 1 fun y => if ω = y then 0 else 1

/-- the goals to prevent are a proper family that contains to stay.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many

The result is the conjunction of the two properties. -/
theorem avoidGoals_ok (Ω : Type) [Fintype Ω] : (avoidGoals Ω).Ok ∧ (avoidGoals Ω).HasSure := by
  refine ⟨⟨fun _ => one_pos, fun g ω => ?_⟩, ⟨none, fun _ => rfl⟩⟩
  cases g with
  | none => exact ⟨zero_le_one, le_rfl⟩
  | some y =>
    simp only [avoidGoals, Option.elim]
    split_ifs <;> norm_num

open Classical in
/-- the count for the goals to prevent.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `ζ`: the exponent
* `M`: the menu, with `hM`: its options are probability laws

The result is the equation. -/
theorem count_avoid (ζ : ℝ) {M : Menu Ω} (hM : M.Ok) : goalCount ζ (avoidGoals Ω) M
    = 1 + ∑ y, M.best (fun ω => if ω = y then 0 else 1) ^ ζ := by
  refine (Fintype.sum_option fun g : Option Ω =>
    (avoidGoals Ω).vol g ^ (1 - ζ) * M.best ((avoidGoals Ω).util g) ^ ζ).trans ?_
  have h1 : M.best ((avoidGoals Ω).util none) = 1 := Menu.best_const hM 1
  have h2 : ∀ g : Option Ω, (avoidGoals Ω).vol g = 1 := fun _ => rfl
  simp only [h1, h2, Real.one_rpow, one_mul]
  rfl

/-- **with two outcomes, the power to attain and the power to prevent are equal**, for every
exponent: to prevent one is to attain the other.

* `ζ`: the exponent

The result is the axiom, for two outcomes of equal volume that take no time. -/
theorem note_prevention_two (ζ : ℝ) :
    AxiomPrevention (noteMenu (Ω := Bool) ζ (fun _ => 1) fun _ => 1)
      (goalPower ζ (avoidGoals Bool)) := by
  have key : ∀ {M : Menu Bool}, M.Ok →
      noteMenu ζ (fun _ => 1) (fun _ => 1) M = goalPower ζ (avoidGoals Bool) M := fun {M} hM => by
    have h1 : (fun ω : Bool => if ω = true then (0 : ℝ) else 1) = sureOf false := by
      funext ω
      cases ω <;> simp [sureOf]
    have h2 : (fun ω : Bool => if ω = false then (0 : ℝ) else 1) = sureOf true := by
      funext ω
      cases ω <;> simp [sureOf]
    unfold noteMenu goalPower
    rw [options_count_plain ζ hM, count_avoid ζ hM, Fintype.sum_bool, Fintype.sum_bool]
    have h3 : M.best (fun ω => if ω = true then 0 else 1) = M.reach false := by
      rw [reach_eq_best, ← h1]
    have h4 : M.best (fun ω => if ω = false then 0 else 1) = M.reach true := by
      rw [reach_eq_best, ← h2]
    rw [← h3, ← h4, add_comm (_ ^ ζ)]
    congr!
  intro M L hM hL
  rw [key hM, key hL]

/-- **with three outcomes, the two rank menus differently**, for every exponent: who can choose
between two sure outcomes can prevent every outcome, so that a third sure option gives nothing
more to prevent; but it gives more to attain.

* `[Fintype Ω]`: `Ω` is finite
* `h`, `hζ`: `2 < Fintype.card Ω`; `0 < ζ`
* `Ω`: the outcomes, with `h`: more than two
* `ζ`: the exponent, with `hζ`: positive

The result is the negation. -/
theorem note_prevention_fails (h : 2 < Fintype.card Ω) {ζ : ℝ} (hζ : 0 < ζ) :
    ¬ AxiomPrevention (noteMenu ζ (fun _ => 1) fun _ => 1) (goalPower ζ (avoidGoals Ω)) := by
  classical
  intro H
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 h
  have h1 : ∀ {S : Finset Ω} (hS : S.Nonempty), a ∈ S → b ∈ S →
      goalCount ζ (avoidGoals Ω) (sureMenu S hS) = 1 + ∑ _y : Ω, (1 : ℝ) := fun {S} hS ha hb => by
    have hM := ok_sureMenu S hS
    rw [count_avoid ζ hM]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    obtain ⟨z, hz, hn⟩ : ∃ z ∈ S, z ≠ y := by
      by_cases e : a = y
      · exact ⟨b, hb, fun e' => hab (e.trans e'.symm)⟩
      · exact ⟨a, ha, e⟩
    have h2 : ∑ ω, sureOf z ω * (if ω = y then (0 : ℝ) else 1) = 1 := by
      rw [sum_sureOf z fun ω => if ω = y then (0 : ℝ) else 1]
      exact ite_eq_right hn
    have h3 : (sureMenu S hS).best (fun ω => if ω = y then (0 : ℝ) else 1) = 1 :=
      le_antisymm (Menu.best_le_one hM fun ω => by split_ifs <;> norm_num)
        (h2.ge.trans ((sureMenu S hS).le_best (fun ω => if ω = y then (0 : ℝ) else 1)
          (⟨z, hz⟩ : S)))
    exact (congrArg (fun x : ℝ => x ^ ζ) h3).trans (Real.one_rpow ζ)
  have hA : ({a, b} : Finset Ω).Nonempty := ⟨a, by simp⟩
  have hB : ({a, b, c} : Finset Ω).Nonempty := ⟨a, by simp⟩
  have hG := avoidGoals_ok Ω
  have ht : ∀ _ : Ω, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have h2 := (H _ _ (ok_sureMenu _ hB) (ok_sureMenu _ hA)).2
    ((options_le_iff hζ hG.1 hG.2 (ok_sureMenu _ hB) (ok_sureMenu _ hA)).2
      (by rw [h1 hB (by simp) (by simp), h1 hA (by simp) (by simp)]))
  have h3 := (options_le_iff hζ (stepGoals_ok (fun _ => one_pos) ht) (options_stays_step _ _)
    (ok_sureMenu _ hB) (ok_sureMenu _ hA)).1 h2
  rw [options_count_plain ζ (ok_sureMenu _ hB), options_count_plain ζ (ok_sureMenu _ hA),
    add_le_add_iff_left] at h3
  refine absurd h3 (not_le.2 (Finset.sum_lt_sum (fun y _ => ?_) ⟨c, Finset.mem_univ c, ?_⟩))
  · refine Real.rpow_le_rpow (Menu.reach_nonneg (ok_sureMenu _ hA) y) ?_ hζ.le
    rw [reach_sureMenu, reach_sureMenu]
    by_cases e : y ∈ ({a, b} : Finset Ω)
    · have e' : y ∈ ({a, b, c} : Finset Ω) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at e ⊢
        tauto
      rw [ite_eq_left e, ite_eq_left e']
    · rw [ite_eq_right e]
      split_ifs <;> norm_num
  · rw [reach_sureMenu, reach_sureMenu, ite_eq_right (by simp [hac.symm, hbc.symm]),
      ite_eq_left (by simp), Real.zero_rpow hζ.ne', Real.one_rpow]
    exact one_pos

/-! ### The best option -/

/-- **for one goal the note's capability is that of the best option.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite

The result is the axiom. -/
theorem best_bestOptionGoal : AxiomBestOptionGoal (Menu.best (Ω := Ω)) := fun M u _ _ => by
  refine ⟨fun i => ?_, ?_⟩
  · rw [Menu.best_single]
    exact M.le_best u i
  · obtain ⟨i, hi⟩ := M.exists_best u
    exact ⟨i, by rw [hi, Menu.best_single]⟩

/-- **a human who chooses blindly does not attain a goal as well as its best option does.**

The result is the negation. -/
theorem blind_not_bestOptionGoal :
    ¬ AxiomBestOptionGoal fun (M : Menu Bool) u => blind (fun K => K.best u) M := fun H => by
  have a1 : sureOf true true = 1 := sureOf_self true
  have a2 : sureOf true false = 0 := sureOf_ne (by simp)
  have a3 : sureOf false true = 0 := sureOf_ne (by simp)
  have h := (H ((Menu.single (sureOf true)).add (sureOf false)) (sureOf true)
    (ok_add (ok_sureOf true) (ok_sureOf false)) fun ω => by cases ω <;> simp [a1, a2]).1 (some ())
  have h1 : blind (fun K => K.best (sureOf true)) (Menu.single (sureOf true)) = 1 := by
    have hs : Fintype.card (Menu.single (sureOf true)).Opt = 1 :=
      (Fintype.card_congr (Equiv.refl Unit)).trans (by simp)
    have hl : ∀ ω, ∑ i, (Menu.single (sureOf true)).law i ω = sureOf true ω := fun ω =>
      (Fintype.sum_equiv (Equiv.refl Unit) _ (fun _ => sureOf true ω) fun _ => rfl).trans (by simp)
    unfold blind
    simp only [hs, hl, Nat.cast_one, div_one]
    rw [Menu.best_single, sum_sureOf, a1]
  beta_reduce at h
  rw [blind_two, Menu.best_single, Fintype.sum_bool, a1, a2, a3] at h
  have h2 := h1.symm.le.trans h
  norm_num at h2

/-- **if two different options give more power than each alone, a menu can be better than each of
its options**, for every metric that does not read the order of the options.

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `H`, `h`: `Pool.AxiomTwoOptions X`; `Pool.AxiomMenuOnly X`
* `Ω`: the outcomes, at least two
* `X`: the metric, with `H`: two different options give more than each alone, and `h`: only the
  lotteries count

The result is the negation. -/
theorem AxiomTwoOptions.notBestOption [Nontrivial Ω] {X : Menu Ω → ℝ} (H : AxiomTwoOptions X)
    (h : AxiomMenuOnly X) : ¬ AxiomBestOption X := fun hB => by
  obtain ⟨y, z, hn⟩ := exists_pair_ne Ω
  have hy := ok_sureOf y
  have hz := ok_sureOf z
  have hne : sureOf y ≠ sureOf z := fun e => by
    have h1 := congrFun e y
    rw [sureOf_self, sureOf_ne hn] at h1
    exact one_ne_zero h1
  have h1 := H _ _ hy hz hne
  have h2 := H _ _ hz hy hne.symm
  have h3 : X ((Menu.single (sureOf z)).add (sureOf y))
      = X ((Menu.single (sureOf y)).add (sureOf z)) := h _ _ (ok_add hz hy) (ok_add hy hz)
      (Menu.Sub.within fun (i : Option Unit) => by
        cases i with
        | none => exact ⟨some (), rfl⟩
        | some i => exact ⟨none, rfl⟩)
      (Menu.Sub.within fun (i : Option Unit) => by
        cases i with
        | none => exact ⟨some (), rfl⟩
        | some i => exact ⟨none, rfl⟩)
  obtain ⟨(i : Option Unit), hi⟩ := hB _ (ok_add hy hz)
  cases i with
  | none => exact absurd (h3.le.trans hi) (not_le.2 h2)
  | some i => exact absurd hi (not_le.2 h1)

/-- **in the note's metric every menu is as good as one of its options exactly if there is at most
one outcome.**

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `Ω`: the outcomes, finitely many
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive and at most 1

The result is the equivalence. -/
theorem note_bestOption_iff {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) : AxiomBestOption (noteMenu ζ w t) ↔ Subsingleton Ω := by
  have hO := note_options hζ hw fun y => ⟨(ht y).1.le, (ht y).2⟩
  constructor
  · intro H
    by_contra hn
    have := not_subsingleton_iff_nontrivial.1 hn
    exact (note_twoOptions hζ hw ht).notBestOption hO.2.1 H
  · intro _ M hM
    obtain ⟨i⟩ := M.ne
    refine ⟨i, hO.2.2.1 _ _ hM (fun _ => hM i) fun j => ⟨(), ?_⟩⟩
    by_contra hne
    have hi : (Menu.single (M.law i)).Ok := fun _ => hM i
    have hj : (Menu.single (M.law j)).Ok := fun _ => hM j
    obtain ⟨x, hx⟩ := exists_lt_law hi hj hne
    obtain ⟨x', hx'⟩ := exists_lt_law hj hi (Ne.symm hne)
    rw [Subsingleton.elim x' x] at hx'
    exact lt_asymm hx hx'

/-! ### What the choice changes -/

omit [Fintype Ω] in
/-- without a choice nothing is changed.

* `Ω`: the outcomes (implicit)
* `p`: the law of the outcome
* `y`: the outcome

The result is the equation. -/
theorem width_single (p : Ω → ℝ) (y : Ω) : (Menu.single p).width y = 0 := by
  rw [Menu.width, reach_single, sub_eq_zero]
  exact le_antisymm (Finset.le_inf' _ _ fun _ _ => le_rfl)
    (Finset.inf'_le (f := fun i => (Menu.single p).law i y) (Finset.mem_univ ()))

/-- **a metric that counts only what the choice changes gives equal power to all who have no
choice.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `H`: `Pool.AxiomDifference X`
* `X`: the metric, with `H`: only the widths count

The result is the axiom. -/
theorem AxiomDifference.noChoice {X : Menu Ω → ℝ} (H : AxiomDifference X) : AxiomNoChoice X :=
  fun p q hp hq => le_antisymm (H _ _ hp hq fun y => by rw [width_single, width_single])
    (H _ _ hq hp fun y => by rw [width_single, width_single])

/-- **the note's metric counts more than what the choice changes**, but possibly for `ζ = 1` with
all waypoints equally far in time.

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`, `hw`, `ht`, `H`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`;
  `Pool.AxiomDifference (Pool.noteMenu ζ w t)`
* `Ω`: the outcomes, at least two
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive and at most 1

The result is the implication: the axiom holds only under this condition. -/
theorem note_difference [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) (H : AxiomDifference (noteMenu ζ w t)) :
    ζ = 1 ∧ ∀ y z, t y = t z := (note_noChoice_iff hζ hw ht).1 H.noChoice

/-- **for two outcomes of equal volume that take no time, the note's metric counts exactly what the
choice changes if and only if `ζ = 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem note_difference_two_iff {ζ : ℝ} (hζ : 0 < ζ) :
    AxiomDifference (noteMenu (Ω := Bool) ζ (fun _ => 1) fun _ => 1) ↔ ζ = 1 := by
  have ht : ∀ _ : Bool, (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 := fun _ => ⟨one_pos, le_rfl⟩
  have ht' : ∀ _ : Bool, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  refine ⟨fun H => (note_difference hζ (fun _ => one_pos) ht H).1, ?_⟩
  rintro rfl M L hM hL h
  have key : ∀ {K : Menu Bool}, K.Ok →
      goalCount 1 (stepGoals (fun _ => 1) fun _ => 1) K = 2 + K.width true := fun {K} hK => by
    have hs : ∀ i, K.law i false = 1 - K.law i true := fun i => by
      have h1 := (hK i).2
      rw [Fintype.sum_bool] at h1
      linarith
    have hf : (Finset.univ.inf' Finset.univ_nonempty fun i => K.law i true)
        = 1 - K.reach false := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ => ?_)
      · obtain ⟨i, hi⟩ := K.exists_reach false
        rw [hi, hs i, sub_sub_cancel]
        exact Finset.inf'_le (f := fun i => K.law i true) (Finset.mem_univ i)
      · linarith [K.le_reach false i, hs i]
    rw [options_count_plain 1 hK, Fintype.sum_bool, Real.rpow_one, Real.rpow_one, Menu.width, hf]
    ring
  refine (options_le_iff one_pos (stepGoals_ok (fun _ => one_pos) ht') (options_stays_step _ _)
    hM hL).2 ?_
  rw [key hM, key hL]
  linarith [h true]

/-- **the version of the note's metric that counts only what the choice changes**: the widths take
the place of the greatest chances.

* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome
* `Ω`: the outcomes (implicit), finitely many
* `ζ`: the exponent
* `w`: the volumes, `t`: the discount factors
* `M`: the menu

The result is a real number, in bits. -/
noncomputable def widthPower (ζ : ℝ) (w t : Ω → ℝ) (M : Menu Ω) : ℝ :=
  1 / ζ * Real.logb 2 (1 + ∑ y, w y ^ (1 - ζ) * (t y * M.width y) ^ ζ)

/-- **this version meets the axiom**, for every exponent; so it gives equal power, 0, to all who
have no choice.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative

The result is the axiom, and the value for each law `p` without a choice. -/
theorem width_difference {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y) :
    AxiomDifference (widthPower ζ w t) ∧ ∀ p, widthPower ζ w t (Menu.single p) = 0 := by
  have hn : ∀ (M : Menu Ω) y, 0 ≤ M.width y := fun M y => by
    obtain ⟨i⟩ := M.ne
    exact sub_nonneg.2 ((Finset.inf'_le (f := fun i => M.law i y) (Finset.mem_univ i)).trans
      (M.le_reach y i))
  have h1 : ∀ M : Menu Ω, 0 < 1 + ∑ y, w y ^ (1 - ζ) * (t y * M.width y) ^ ζ := fun M =>
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun y _ => mul_nonneg
      (Real.rpow_nonneg (hw y).le _) (Real.rpow_nonneg (mul_nonneg (ht y) (hn M y)) _))
  refine ⟨fun M L _ _ h => mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two (h1 M)
    (h1 L)).2 (add_le_add le_rfl (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (mul_nonneg (ht y) (hn M y)) (mul_le_mul_of_nonneg_left (h y) (ht y))
        hζ.le)
      (Real.rpow_nonneg (hw y).le _)))) (one_div_pos.2 hζ).le, fun p => ?_⟩
  simp only [widthPower, width_single, mul_zero, Real.zero_rpow hζ.ne', Finset.sum_const_zero,
    add_zero, Real.logb_one]

end Pool

end SafeAgents
