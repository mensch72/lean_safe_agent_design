import Trial.AxiomPool.OptionsChance

/-!
# The pool of axioms: whether the own act counts (trial, for review)

In the published note a waypoint is a pair: the own act and the landing. If the goals read only the
landing, two acts with the same landing are one way to reach it. This gives **two versions of the
note's metric** on menus: `noteMenu`, for goals that read the landing only, and `noteActs`, for
goals that read the pair (each act has the volume 1). `count_acts`: the second count adds up over
the acts, so that no act makes another one redundant.

| Axiom | landing only | act and landing |
|---|---|---|
| `AxiomCopy`: a second copy of an option adds nothing | holds (`note_options`) | fails |
| `AxiomNewOutcome`: a common new option that opens a new outcome | holds | holds |
| `AxiomCommonOption`: any common new option | fails | holds |
| `AxiomFlexibility`: some option is not redundant | exactly up to two outcomes | holds |

A metric that fails `AxiomNewOutcome`: the chance of a goal that two outcomes attain
(`oneGoal_fails`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `noteActs`, `Menu.drop`, the axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type} [Fintype Ω]

/-! ### The note's metric with the own act as a part of the waypoint -/

/-- **the note's metric for goals that read the own act and the landing.** Each act has the volume
1, so that the pair has the volume of its landing.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the landings (implicit), finitely many
* `ζ`: the exponent
* `w`: the volume of each landing
* `t`: the discount factor of the time until each landing
* `M`: the menu

The result is a real number, in bits. -/
noncomputable def noteActs (ζ : ℝ) (w t : Ω → ℝ) (M : Menu Ω) : ℝ :=
  noteMenu ζ (fun x => w x.2) (fun x => t x.2) M.recorded

/-- **what one act adds to the count** if goals read acts: the sum over its landings.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the landings (implicit), finitely many
* `ζ`: the exponent
* `w`, `t`: the volumes and the discount factors of the landings
* `p`: the law of the landing under the act

The result is a real number. -/
noncomputable def actShare (ζ : ℝ) (w t p : Ω → ℝ) : ℝ := ∑ y, w y ^ (1 - ζ) * (t y * p y) ^ ζ

/-- **the count adds up over the acts.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome (implicit)
* `ht`, `hM`: `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `ζ`: the exponent
* `w`: the volumes, `t`: the discount factors, with `ht`: not negative
* `M`: the menu, with `hM`: its options are probability laws

The result is the equation. -/
theorem count_acts (ζ : ℝ) (w : Ω → ℝ) {t : Ω → ℝ} (ht : ∀ y, 0 ≤ t y) {M : Menu Ω} (hM : M.Ok) :
    goalCount ζ (stepGoals (fun x : M.Opt × Ω => w x.2) fun x => t x.2) M.recorded
      = 1 + ∑ i, actShare ζ w t (M.law i) := by
  rw [goalCount_step ζ _ (fun x => ht x.2) hM.recorded, Fintype.sum_prod_type]
  simp only [Menu.reach_recorded hM, actShare]

/-- power ranks menus by what their acts add.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hM`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `hL`: `L.Ok`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative
* `M`, `L`: the menus, with `hM`, `hL`: their options are probability laws

The result is the equivalence. -/
theorem acts_le_iff {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y)
    {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) : noteActs ζ w t M ≤ noteActs ζ w t L ↔
      ∑ i, actShare ζ w t (M.law i) ≤ ∑ i, actShare ζ w t (L.law i) := by
  have h : ∀ {K : Menu Ω}, K.Ok →
      0 < goalCount ζ (stepGoals (fun x : K.Opt × Ω => w x.2) fun x => t x.2) K.recorded := by
    intro K hK
    rw [count_acts ζ w ht hK]
    exact add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => Finset.sum_nonneg
      fun y _ => mul_nonneg (Real.rpow_nonneg (hw y).le _)
        (Real.rpow_nonneg (mul_nonneg (ht y) ((hK i).1 y)) _))
  unfold noteActs noteMenu
  rw [goalPower_le_iff hζ (h hM) (h hL), count_acts ζ w ht hM, count_acts ζ w ht hL,
    add_le_add_iff_left]

/-- an act adds something.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hw`, `ht`, `hp`: `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y`; `(Pool.Menu.single p).Ok`
* `ζ`: the exponent
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive
* `p`: the law of the landing, with `hp`: a probability law

The result is the inequality. -/
theorem actShare_pos (ζ : ℝ) {w t p : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 < t y)
    (hp : (Menu.single p).Ok) : 0 < actShare ζ w t p := by
  have h1 : ∑ y, p y = 1 := (hp ()).2
  obtain ⟨y, hy, h⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : Ω => (0 : ℝ))
    (g := p) (by rw [h1]; simp)
  exact Finset.sum_pos' (fun z _ => mul_nonneg (Real.rpow_nonneg (hw z).le _)
    (Real.rpow_nonneg (mul_nonneg (ht z).le ((hp ()).1 z)) _)) ⟨y, hy, mul_pos
      (Real.rpow_pos_of_pos (hw y) _) (Real.rpow_pos_of_pos (mul_pos (ht y) h) _)⟩

omit [Fintype Ω] in
/-- a sum over the options after one more option.

* `Ω`: the outcomes (implicit)
* `M`: the menu
* `p`: the new option
* `f`: what is added up, a function of the law

The result is the equation. -/
theorem sum_add_law (M : Menu Ω) (p : Ω → ℝ) (f : (Ω → ℝ) → ℝ) :
    ∑ i, f ((M.add p).law i) = f p + ∑ i, f (M.law i) :=
  (Fintype.sum_equiv (Equiv.refl (Option M.Opt)) _ (fun i => f (i.elim p M.law)) fun _ => rfl).trans
    (Fintype.sum_option _)

/-! ### The axioms -/

/-- **the same new option does not change which of two menus gives more power**: neither menu has
the option yet.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menus `M` and `L` and the law `p` of the new option. The result is a
proposition. -/
def AxiomCommonOption (X : Menu Ω → ℝ) : Prop := ∀ (M L : Menu Ω) (p : Ω → ℝ), M.Ok → L.Ok →
  (Menu.single p).Ok → (∀ i, M.law i ≠ p) → (∀ i, L.law i ≠ p) →
    (X (M.add p) ≤ X (L.add p) ↔ X M ≤ X L)

/-- **the same new option does not change which of two menus gives more power**, in the reading in
which the option opens something new: it leads for sure to an outcome that neither menu can reach.
For any new option it is `AxiomCommonOption`.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menus `M` and `L` and the new outcome `y`. The result is a
proposition. -/
def AxiomNewOutcome (X : Menu Ω → ℝ) : Prop := ∀ (M L : Menu Ω) (y : Ω), M.Ok → L.Ok →
  (∀ i, M.law i y = 0) → (∀ i, L.law i y = 0) →
    (X (M.add (sureOf y)) ≤ X (L.add (sureOf y)) ↔ X M ≤ X L)

omit [Fintype Ω] in
open Classical in
/-- **a menu without one of its options.**

* `h`: `∃ j, j ≠ i`
* `Ω`: the outcomes (implicit)
* `M`: the menu
* `i`: the option that is taken away, with `h`: there is another one

The result is a menu. -/
noncomputable def Menu.drop (M : Menu Ω) (i : M.Opt) (h : ∃ j, j ≠ i) : Menu Ω :=
  haveI : Nonempty {j // j ≠ i} := h.elim fun j hj => ⟨⟨j, hj⟩⟩
  { Opt := {j // j ≠ i}, law := fun j => M.law j.1 }

/-- without one option the others are still probability laws.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h`: `M.Ok`; `∃ j, j ≠ i`
* `M`: the menu, with `hM`: its options are probability laws
* `i`: the option that is taken away, with `h`: there is another one

The result is the property. -/
theorem ok_drop {M : Menu Ω} (hM : M.Ok) (i : M.Opt) (h : ∃ j, j ≠ i) : (M.drop i h).Ok :=
  fun (j : {j // j ≠ i}) => hM j.1

/-- **in every menu with two options or more, some option is not redundant**: without it power is
lower. The options have different laws.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menu `M` and asks for its option `i`. The result is a proposition. -/
def AxiomFlexibility (X : Menu Ω → ℝ) : Prop := ∀ M : Menu Ω, M.Ok → Function.Injective M.law →
  (∃ i j : M.Opt, i ≠ j) → ∃ i, ∃ h, X (M.drop i h) < X M

/-- the axiom for all new options gives the one for options that open a new outcome.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `H`: `Pool.AxiomCommonOption X`
* `X`: the metric, with `H`: it meets the axiom for all new options

The result is the axiom. -/
theorem AxiomCommonOption.newOutcome {X : Menu Ω → ℝ} (H : AxiomCommonOption X) :
    AxiomNewOutcome X := fun M L y hM hL h1 h2 => H M L _ hM hL (ok_sureOf y)
  (fun i e => one_ne_zero ((sureOf_self y).symm.trans ((congrFun e y).symm.trans (h1 i))))
  fun i e => one_ne_zero ((sureOf_self y).symm.trans ((congrFun e y).symm.trans (h2 i)))

/-! ### Goals that read the act and the landing -/

/-- **with the own act in the waypoint, a common new option changes no comparison**: it adds the
same amount to both counts.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: not negative

The result is the axiom, for all new options. -/
theorem acts_commonOption {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y) : AxiomCommonOption (noteActs ζ w t) := fun M L p hM hL hp _ _ => by
  rw [acts_le_iff hζ hw ht (ok_add hM hp) (ok_add hL hp), acts_le_iff hζ hw ht hM hL,
    sum_add_law, sum_add_law, add_le_add_iff_left]

/-- **with the own act in the waypoint, a second copy of an option adds power**: the copy is a new
act with goals of its own.

* `[Fintype Ω]`, `[Nonempty Ω]`: `Ω` is finite; `Ω` is not empty
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y`
* `Ω`: the landings, at least one
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive

The result is the negation. -/
theorem acts_not_copy [Nonempty Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y) : ¬ AxiomCopy (noteActs ζ w t) := fun H => by
  obtain ⟨y⟩ := ‹Nonempty Ω›
  have hM := ok_sureOf y
  have h := (acts_le_iff hζ hw (fun y => (ht y).le) (ok_add hM hM) hM).1 (H _ () hM).le
  rw [sum_add_law] at h
  linarith [actShare_pos ζ hw ht hM]

/-- **with the own act in the waypoint, no option is redundant**: each act has goals of its own.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive

The result is the axiom. -/
theorem acts_flexibility {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y) : AxiomFlexibility (noteActs ζ w t) := by
  classical
  rintro M hM - ⟨i, j, hij⟩
  refine ⟨i, ⟨j, hij.symm⟩, not_le.1 fun h => ?_⟩
  have h1 := (acts_le_iff hζ hw (fun y => (ht y).le) hM (ok_drop hM i _)).1 h
  have h2 : ∑ k, actShare ζ w t (M.law k)
      = actShare ζ w t (M.law i) + ∑ k, actShare ζ w t ((M.drop i ⟨j, hij.symm⟩).law k) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine congrArg _ ((Finset.sum_subtype _ (fun k => by simp) _).trans
      (Fintype.sum_equiv (Equiv.refl {k // k ≠ i}) _ _ fun _ => rfl))
  linarith [actShare_pos ζ hw ht (fun _ => hM i : (Menu.single (M.law i)).Ok)]

/-! ### Goals that read the landing only -/

/-- **a common option that opens a new outcome changes no comparison of the note's metric**: it adds
the weight of this outcome to both counts.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: between 0 and 1

The result is the axiom. -/
theorem note_newOutcome {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) : AxiomNewOutcome (noteMenu ζ w t) := by
  classical
  intro M L y hM hL h1 h2
  have h0 := fun y => (ht y).1
  have hG := stepGoals_ok hw ht
  have hS := options_stays_step w t
  have key : ∀ {K : Menu Ω}, K.Ok → (∀ i, K.law i y = 0) →
      goalCount ζ (stepGoals w t) (K.add (sureOf y))
        = goalCount ζ (stepGoals w t) K + w y ^ (1 - ζ) * t y ^ ζ := fun {K} hK h => by
    have hr : K.reach y = 0 := le_antisymm (Menu.reach_le fun i => (h i).le) (K.reach_nonneg hK y)
    rw [goalCount_step ζ w h0 (ok_add hK (ok_sureOf y)), goalCount_step ζ w h0 hK,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase _ (fun z => w z ^ (1 - ζ) * (t z * K.reach z) ^ ζ)
        (Finset.mem_univ y), Finset.sum_congr rfl fun z hz => by
          rw [reach_add, sureOf_ne (Finset.ne_of_mem_erase hz), max_eq_left (K.reach_nonneg hK z)],
      reach_add, hr, sureOf_self, max_eq_right zero_le_one, mul_one, mul_zero,
      Real.zero_rpow hζ.ne', mul_zero]
    ring
  refine (options_le_iff hζ hG hS (ok_add hM (ok_sureOf y)) (ok_add hL (ok_sureOf y))).trans
    (Iff.trans ?_ (options_le_iff hζ hG hS hM hL).symm)
  rw [key hM h1, key hL h2, add_le_add_iff_right]

/-- **another common option can change the comparison** if goals read the landing only, for every
exponent and two outcomes of equal volume and time: a new lottery that leads mostly to one outcome
helps a human who has only the other one.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the negation. -/
theorem note_not_commonOption {ζ : ℝ} (hζ : 0 < ζ) :
    ¬ AxiomCommonOption (noteMenu (Ω := Bool) ζ (fun _ => 1) fun _ => 1) := fun H => by
  have ht : ∀ _ : Bool, (0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hT := ok_sureOf true
  have hF := ok_sureOf false
  have a1 : sureOf true true = 1 := sureOf_self true
  have a2 : sureOf true false = 0 := sureOf_ne (by simp)
  have a3 : sureOf false true = 0 := sureOf_ne (by simp)
  have a4 : sureOf false false = 1 := sureOf_self false
  have hp := ok_between hT hF (c := 3 / 4) (by norm_num) (by norm_num)
  have h := (H _ _ _ hF hT hp
    (fun _ e => by
      have h1 : sureOf false true = 3 / 4 * sureOf true true + (1 - 3 / 4) * sureOf false true :=
        congrFun e true
      rw [a1, a3] at h1
      norm_num at h1)
    fun _ e => by
      have h1 : sureOf true true = 3 / 4 * sureOf true true + (1 - 3 / 4) * sureOf false true :=
        congrFun e true
      rw [a1, a3] at h1
      norm_num at h1).2 (note_sameFate hζ (fun _ => one_pos) ht true false rfl rfl).ge
  have h1 := (options_le_iff hζ (stepGoals_ok (fun _ => one_pos) ht) (options_stays_step _ _)
    (ok_add hF hp) (ok_add hT hp)).1 h
  rw [options_count_plain ζ (ok_add hF hp), options_count_plain ζ (ok_add hT hp)] at h1
  have m1 : max (0 : ℝ) (3 / 4 * 1 + (1 - 3 / 4) * 0) = 3 / 4 := by norm_num
  have m2 : max (1 : ℝ) (3 / 4 * 0 + (1 - 3 / 4) * 1) = 1 := by norm_num
  have m3 : max (1 : ℝ) (3 / 4 * 1 + (1 - 3 / 4) * 0) = 1 := by norm_num
  have m4 : max (0 : ℝ) (3 / 4 * 0 + (1 - 3 / 4) * 1) = 1 / 4 := by norm_num
  have h2 : (1 / 4 : ℝ) ^ ζ < (3 / 4 : ℝ) ^ ζ := Real.rpow_lt_rpow (by norm_num) (by norm_num) hζ
  simp only [reach_add, reach_single, Fintype.sum_bool, a1, a2, a3, a4, m1, m2, m3, m4,
    Real.one_rpow] at h1
  linarith

/-- **if goals read the landing only and there are three outcomes, every option can be redundant**:
in the menu of the three even lotteries over two of them, each outcome is reached equally well by
two options. This is so for every exponent and all volumes and times.

* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome (implicit)
* `h`, `ht`: `2 < Fintype.card Ω`; `∀ (y : Ω), 0 ≤ t y`
* `Ω`: the outcomes, with `h`: more than two
* `ζ`: the exponent
* `w`: the volumes, `t`: the discount factors, with `ht`: not negative

The result is the negation. -/
theorem note_not_flexibility (h : 2 < Fintype.card Ω) (ζ : ℝ) (w : Ω → ℝ) {t : Ω → ℝ}
    (ht : ∀ y, 0 ≤ t y) : ¬ AxiomFlexibility (noteMenu ζ w t) := fun H => by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 h
  let e : Fin 3 → Ω := ![a, b, c]
  have he : Function.Injective e := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [e, hab, hac, hbc, hab.symm, hac.symm, hbc.symm]
  have h01 : ∀ x ω : Ω, 0 ≤ sureOf x ω := fun x ω => (ok_sureOf x ()).1 ω
  let s : Ω → ℝ := fun ω => ∑ k, sureOf (e k) ω
  let M : Menu Ω := { Opt := Fin 3, law := fun i ω => (s ω - sureOf (e i) ω) / 2 }
  have hM : M.Ok := fun (i : Fin 3) => ⟨fun ω => div_nonneg (sub_nonneg.2
    (Finset.single_le_sum (f := fun k => sureOf (e k) ω) (fun k _ => h01 _ ω)
      (Finset.mem_univ i))) zero_le_two, by
    have h1 : ∀ x : Ω, ∑ ω, sureOf x ω = 1 := fun x => (ok_sureOf x ()).2
    have h2 : ∑ ω, (s ω - sureOf (e i) ω) / 2 = 1 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_comm]
      simp only [h1]
      norm_num
    exact h2⟩
  have hr : ∀ (i : Fin 3) (hi : ∃ j : M.Opt, j ≠ i) (ω : Ω), (M.drop i hi).reach ω = M.reach ω := by
    intro i hi ω
    refine le_antisymm (Menu.reach_le fun j => M.le_reach ω j.1) ?_
    have h3 : ∀ i : Fin 3, ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k := by decide
    obtain ⟨j, hj, hw⟩ : ∃ j : Fin 3, j ≠ i ∧ ω ≠ e j := by
      obtain ⟨j, k, h1, h2, h3⟩ := h3 i
      by_cases h : ω = e j
      · exact ⟨k, h2, fun h' => h3 (he (h.symm.trans h'))⟩
      · exact ⟨j, h1, h⟩
    refine le_trans (Menu.reach_le fun k => ?_) ((M.drop i hi).le_reach ω ⟨j, hj⟩)
    have h4 : (s ω - sureOf (e k) ω) / 2 ≤ (s ω - sureOf (e j) ω) / 2 := by
      rw [sureOf_ne hw]
      linarith [h01 (e k) ω]
    exact h4
  obtain ⟨i, hi, hl⟩ := H M hM (fun (i j : Fin 3) hij => by
    by_contra hn
    have h1 : (s (e i) - sureOf (e i) (e i)) / 2 = (s (e i) - sureOf (e j) (e i)) / 2 :=
      congrFun hij (e i)
    rw [sureOf_self, sureOf_ne fun h => hn (he h)] at h1
    linarith) ⟨(0 : Fin 3), (1 : Fin 3), (by decide : (0 : Fin 3) ≠ 1)⟩
  refine hl.ne ?_
  unfold noteMenu goalPower
  rw [goalCount_step ζ w ht (ok_drop hM i hi), goalCount_step ζ w ht hM]
  simp only [hr i hi]

/-- **up to two outcomes, some option of every menu is not redundant** if goals read the landing
only: the option that reaches one of the outcomes best is the only one that does.

* `[Fintype Ω]`: `Ω` is finite
* `h`, `hζ`, `hw`, `ht`: `Fintype.card Ω ≤ 2`; `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧
  t y ≤ 1`
* `Ω`: the outcomes, with `h`: at most two
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: positive and at most 1

The result is the axiom. -/
theorem note_flexibility_two (h : Fintype.card Ω ≤ 2) {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ}
    (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 < t y ∧ t y ≤ 1) : AxiomFlexibility (noteMenu ζ w t) := by
  have ht' : ∀ y, 0 ≤ t y ∧ t y ≤ 1 := fun y => ⟨(ht y).1.le, (ht y).2⟩
  rintro M hM hinj ⟨i₀, j₀, hij⟩
  have hs : ∀ i, (Menu.single (M.law i)).Ok := fun i _ => hM i
  obtain ⟨y, -⟩ := exists_lt_law (hs i₀) (hs j₀) fun e => hij (hinj e)
  obtain ⟨i, hi⟩ := M.exists_reach y
  have hi' : ∃ j, j ≠ i := by
    by_cases h1 : i₀ = i
    · exact ⟨j₀, fun h2 => hij (h1.trans h2.symm)⟩
    · exact ⟨i₀, h1⟩
  have hlt : ∀ j, j ≠ i → M.law j y < M.law i y := fun j hj => by
    refine lt_of_le_of_ne ((M.le_reach y j).trans hi.le) fun e => ?_
    obtain ⟨z, hz⟩ := exists_lt_law (hs j) (hs i) fun e => hj (hinj e)
    obtain ⟨x, hx⟩ := exists_lt_law (hs i) (hs j) fun e => hj (hinj e.symm)
    refine absurd (Fintype.two_lt_card_iff.2 ⟨x, y, z, ?_, ?_, ?_⟩) (not_lt.2 h)
    · rintro rfl; exact hx.ne e.symm
    · rintro rfl; exact lt_asymm hx hz
    · rintro rfl; exact hz.ne e
  have hD : (M.drop i hi').Ok := ok_drop hM i hi'
  have hle : ∀ g, (M.drop i hi').best ((stepGoals w t).util g) ≤ M.best ((stepGoals w t).util g) :=
    fun g => (Menu.Sub.within (M := M.drop i hi') (L := M) fun j => ⟨j.1, rfl⟩).best_le _
  have hG := stepGoals_ok hw ht'
  have hS := options_stays_step w t
  refine ⟨i, hi', lt_of_le_of_ne ((options_le_iff hζ hG hS hD hM).2
    (goalCount_mono hζ.le hG hD hle)) fun e => ?_⟩
  have h1 := (options_eq_goalwise hζ hG hS hD hM hle).1 e (some y)
  have hb : ∀ K : Menu Ω, K.best ((stepGoals w t).util (some y)) = t y * K.reach y := fun K => by
    classical
    rw [← K.best_point (ht y).1.le y]
    refine congrArg K.best (funext fun ω => ?_)
    simp only [stepGoals, Option.elim]
  rw [hb, hb] at h1
  obtain ⟨j, hj⟩ := (M.drop i hi').exists_reach y
  have h2 := mul_left_cancel₀ (ht y).1.ne' h1
  rw [hj, hi] at h2
  exact (hlt j.1 j.2).ne h2

/-- **the chance of a goal that two outcomes attain changes with a common new outcome**: it is sure
after it, whatever it was before.

The result is the negation. -/
theorem oneGoal_fails :
    ¬ AxiomNewOutcome fun M : Menu (Fin 3) => M.best fun y => if y = 0 then 0 else 1 := fun H => by
  have h := H (Menu.single (sureOf 1)) (Menu.single (sureOf 0)) 2 (ok_sureOf 1) (ok_sureOf 0)
    (fun _ => sureOf_ne (by decide)) fun _ => sureOf_ne (by decide)
  beta_reduce at h
  rw [Menu.best_add, Menu.best_add, Menu.best_single, Menu.best_single, sum_sureOf, sum_sureOf,
    sum_sureOf] at h
  norm_num at h

end Pool

end SafeAgents
