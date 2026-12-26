import Trial.AxiomPool.OptionsNamed

/-!
# The pool of axioms: more on options whose own act is a part of the waypoint (trial, for review)

What `OptionsNamed.lean` leaves open: a metric that each axiom with names excludes (`named_fail`),
and the axioms that are not in its table, where a waypoint is the own act together with its landing
(`noteActs`).

| Axiom | landing only | act and landing |
|---|---|---|
| `AxiomFailure`, if the failure is no waypoint | holds | holds |
| `AxiomNeutral`, for any renaming of landings | (B) | (B) |
| `AxiomDissimilar` | only (A) | only (A) |
| `AxiomBestOptionGoal` | holds | holds: it is about any set of outcomes |
| `AxiomChanceFirst`, `AxiomChanceAverage` | hold | hold: they are about any tree |
| `AxiomChanceHidden`, `AxiomChanceLinear` | exactly if `ζ = 1` | fail |
| `AxiomReveals` | exactly if `ζ ≠ 1` | exactly if `ζ ≠ 1` |
| `AxiomProduct` | holds | holds |
| `AxiomPrevention` | for two landings, not for more | only if `ζ = 1` |

(A) stands for: `ζ = 1` and all landings are equally far in time, an exact condition for two
landings or more. (B) stands for: exactly if the renaming keeps the weights `w_y^(1−ζ) t_y^ζ` of the
landings.

* The waypoints of a tree can be of any type, so also pairs of an act and its landing; the theorems
  `note_chanceFirst` and `note_chanceAverage` then speak of goals that read the own act.
* `AxiomReveals`: the exact condition is for two landings or more. `AxiomPrevention`: for landings
  of equal volume that take no time; that `ζ = 1` is needed is for two landings or more.
* `acts_width`: for goals that read the own act, all that happens is due to the choice as soon as
  there are two acts. So the version of the metric that counts only what the choice changes
  (`widthPower`) differs from the note's metric only for a human without a choice.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definition for
review: `nameReader`.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type} [Fintype Ω]

/-! ### Metrics that the axioms with names exclude -/

open Classical in
/-- **a metric that reads the name of an act**: the chance of an outcome under the act with the name
`true`, if the acts are called `true` and `false`.

* `Ω`: the outcomes (implicit)
* `y`: the outcome
* `M`: the menu

The result is a real number: the chance, or 0 if the acts have other names. -/
noncomputable def nameReader {Ω : Type} (y : Ω) (M : Menu Ω) : ℝ :=
  if h : M.Opt = Bool then M.law (cast h.symm true) y else 0

/-- **each axiom with names excludes some metric**: `AxiomSameActs` one that reads the name of an
act; `AxiomMoreActs` a human who chooses blindly; `AxiomCloseActs` and `AxiomChanceMoreActs` the
number of outcomes that can be made sure; `AxiomOverlapActs` the number of pairs of acts;
`AxiomCoinPicks` the number of different laws.

* `hζ`: `1 < ζ`
* `ζ`: the exponent, with `hζ`: greater than 1

The result is the conjunction of the negations. -/
theorem named_fail {ζ : ℝ} (hζ : 1 < ζ) : ¬ AxiomSameActs (nameReader true) ∧
    ¬ AxiomMoreActs (blind (noteMenu (Ω := Bool) ζ (fun _ => 1) fun _ => 1)) ∧
    ¬ AxiomCloseActs (surely (Ω := Bool)) ∧ ¬ AxiomChanceMoreActs (surely (Ω := Bool)) ∧
    ¬ AxiomOverlapActs (fun M : Menu Unit => (Fintype.card M.Opt : ℝ) ^ 2) ∧
    ¬ AxiomCoinPicks fun _ _ _ _ M => lawCount M := by
  have a1 : sureOf true true = 1 := sureOf_self true
  have a2 : sureOf true false = 0 := sureOf_ne (by simp)
  have a3 : sureOf false true = 0 := sureOf_ne (by simp)
  have a4 : sureOf false false = 1 := sureOf_self false
  let N : Menu Bool := { Opt := Bool, law := sureOf }
  have hN : N.Ok := fun b => ok_sureOf b ()
  refine ⟨fun H => ?_, fun H => (blind_fails hζ).1 ((named_of_literal _).2.2.1 H), fun H => ?_,
    fun H => ?_, fun H => ?_, fun H => ?_⟩
  · let L : Menu Bool := { Opt := Bool, law := fun b => sureOf !b }
    have h := H N L Equiv.boolNot hN (fun b => ok_sureOf (!b) ()) fun b => by cases b <;> rfl
    have h1 : nameReader true N = sureOf true true := dite_eq_left rfl
    have h2 : nameReader true L = sureOf false true := dite_eq_left rfl
    rw [h1, h2, a1, a3] at h
    exact one_ne_zero h
  · obtain ⟨δ, hδ, h⟩ := H _ (ok_sureOf true) 1 one_pos
    have h0 : 0 < min (1 / 2) (δ / 2) := lt_min (by norm_num) (half_pos hδ)
    have h1 := min_le_left (1 / 2) (δ / 2)
    have h2 := min_le_right (1 / 2) (δ / 2)
    set x := min (1 / 2) (δ / 2)
    have h3 := h (Menu.single fun ω => x * sureOf false ω + (1 - x) * sureOf true ω)
      (Equiv.refl Unit) (ok_between (ok_sureOf false) (ok_sureOf true) h0.le
        (h1.trans (by norm_num))) fun _ => by
        refine (Fintype.sum_bool _).trans_le (le_of_eq_of_le (b := 2 * x) ?_ (by linarith))
        change |sureOf true true - (x * sureOf false true + (1 - x) * sureOf true true)|
          + |sureOf true false - (x * sureOf false false + (1 - x) * sureOf true false)| = 2 * x
        rw [a1, a2, a3, a4, show (1 : ℝ) - (x * 0 + (1 - x) * 1) = x by ring,
          show (0 : ℝ) - (x * 1 + (1 - x) * 0) = -x by ring, abs_neg, abs_of_pos h0]
        ring
    simp only [surely, Fintype.sum_bool, reach_single, a1, a2, a3, a4] at h3
    rw [ite_eq_right (by linarith : ¬ x * 0 + (1 - x) * 1 = 1),
      ite_eq_right (by linarith : ¬ x * 1 + (1 - x) * 0 = 1)] at h3
    norm_num at h3
  · have hE : (Menu.single fun _ : Bool => (1 / 2 : ℝ)).Ok :=
      Menu.ok_single (fun _ => by norm_num) (by norm_num)
    have h := (H (Menu.single (sureOf true)) ((Menu.single (sureOf true)).add (sureOf false)) _
      (fun _ => some ()) (1 / 2) (ok_sureOf true) (ok_add (ok_sureOf true) (ok_sureOf false)) hE
      (fun (_ _ : Unit) _ => rfl) (fun _ => rfl) (by norm_num) (by norm_num)).1 (by
        simp only [surely, Fintype.sum_bool, reach_add, reach_single, a1, a2, a3, a4]
        norm_num)
    have hm : ∀ (M L : Menu Bool) (y : Bool), (Menu.mix (1 / 2) M L).reach y
        = 1 / 2 * M.reach y + (1 - 1 / 2) * L.reach y := reach_mix (by norm_num) (by norm_num)
    simp only [surely, Fintype.sum_bool, hm, reach_add, reach_single, a1, a2, a3, a4] at h
    norm_num at h
  · have key : ∀ (M : Menu Unit) [DecidableEq M.Opt] (S T : Finset M.Opt), (S ∩ T).Nonempty →
        M.Ok → (S ∪ T).card ^ 2 + (S ∩ T).card ^ 2 ≤ S.card ^ 2 + T.card ^ 2 :=
      fun M _ S T h hM => by
        have hc : ∀ (S : Finset M.Opt) hS, Fintype.card (M.part S hS).Opt = S.card :=
          fun S _ => Fintype.card_coe S
        have h1 := H M S T h hM
        simp only [hc] at h1
        exact_mod_cast h1
    exact absurd (key { Opt := Fin 3, law := fun _ => sureOf () } ({0, 1} : Finset (Fin 3))
      ({1, 2} : Finset (Fin 3)) ⟨1, by decide⟩ fun _ => ok_sureOf () ()) (by decide)
  · have h := H Bool (fun _ => 1) (fun _ => 1) N (fun _ => 1 / 2) (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) hN (fun _ => by norm_num)
      ((Fintype.sum_bool _).trans (by norm_num))
    refine (lawCount_lt fun (i : Bool) e => ?_).ne' h
    have h1 : N.recorded.law i (true, true) = 1 / 2 * sureOf true true := congrFun e (true, true)
    cases i with
    | true =>
      rw [show N.recorded.law true (true, true) = sureOf true true from ite_eq_left rfl, a1] at h1
      norm_num at h1
    | false =>
      rw [show N.recorded.law false (true, true) = 0 from ite_eq_right (by simp), a1] at h1
      norm_num at h1

/-! ### Renamings, a failure, and what the choice changes -/

/-- **a renaming of the landings changes no power exactly if it keeps their weights.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`
* `ζ`, `w`: as in `acts_add_lt`
* `t`: the discount factors, with `ht`: between 0 and 1
* `π`: the renaming

The result is the equivalence. -/
theorem acts_rename_iff {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) (π : Equiv.Perm Ω) :
    (∀ M : Menu Ω, M.Ok → noteActs ζ w t (M.rename π) = noteActs ζ w t M) ↔
      ∀ y, w (π y) ^ (1 - ζ) * t (π y) ^ ζ = w y ^ (1 - ζ) * t y ^ ζ := by
  have h0 := fun y => (ht y).1
  have key : ∀ p q : Ω → ℝ, (Menu.single p).Ok → (Menu.single q).Ok →
      (noteMenu ζ w t (Menu.single p) = noteMenu ζ w t (Menu.single q) ↔
        actShare ζ w t p = actShare ζ w t q) := fun p q hp hq => by
    refine (options_eq_iff hζ (stepGoals_ok hw ht) (options_stays_step w t) hp hq).trans ?_
    rw [(acts_single ζ w h0 hp).1, (acts_single ζ w h0 hq).1, add_right_inj]
  have sure : ∀ y, actShare ζ w t (sureOf y) = w y ^ (1 - ζ) * t y ^ ζ := fun y =>
    add_left_cancel ((acts_single ζ w h0 (ok_sureOf y)).1.symm.trans (count_sureOf hζ w h0 y))
  refine ⟨fun H y => ?_, fun H M hM => ?_⟩
  · have h1 : (fun z => sureOf y (π.symm z)) = sureOf (π y) := funext fun z => by
      by_cases h : z = π y
      · rw [h, π.symm_apply_apply, sureOf_self, sureOf_self]
      · rw [sureOf_ne h, sureOf_ne fun e => h (by rw [← e, π.apply_symm_apply])]
    have h2 : noteActs ζ w t (Menu.single fun z => sureOf y (π.symm z))
        = noteActs ζ w t (Menu.single (sureOf y)) := H (Menu.single (sureOf y)) (ok_sureOf y)
    rw [h1, (acts_single ζ w h0 (ok_sureOf (π y))).2, (acts_single ζ w h0 (ok_sureOf y)).2,
      key _ _ (ok_sureOf (π y)) (ok_sureOf y), sure, sure] at h2
    exact h2
  · refine (acts_value hζ hw h0 (ok_rename π hM) hM).2.2.2 (Finset.sum_congr rfl fun i _ => ?_)
    have hi : (Menu.single (M.law i)).Ok := fun _ => hM i
    have hr : (Menu.single fun z => M.law i (π.symm z)).Ok := ok_rename π hi
    exact (key _ _ hr hi).1 ((note_rename_iff hζ hw ht π).2 H (Menu.single (M.law i)) hi)

/-- **the same probability of a failure keeps the order of menus**, if the failure is no waypoint.

* `Ω`: the landings, at least two (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`, `hf`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`; `t f = 0`
* `ζ`, `w`: as in `acts_add_lt`
* `t`: the discount factors, with `ht`: not negative
* `f`: the failure, with `hf`: it is no waypoint

The result is the axiom. -/
theorem acts_failure {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y)
    {f : Ω} (hf : t f = 0) : AxiomFailure f (noteActs ζ w t) := fun M L c hM hL h0 h1 => by
  have hF := ok_sureOf f
  have key : ∀ {K : Menu Ω}, K.Ok →
      ∑ x, actShare ζ w t ((Menu.mix c K (Menu.single (sureOf f))).law x)
        = c ^ ζ * ∑ i, actShare ζ w t (K.law i) := fun {K} hK => by
    rw [(sum_laws (sureOf f) K (Menu.single (sureOf f)) c _).2.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ((sum_laws (sureOf f) K K c fun q =>
      actShare ζ w t fun ω => c * K.law i ω + (1 - c) * q ω).1).trans ?_
    rw [actShare, actShare, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : t y * (c * K.law i y + (1 - c) * sureOf f y) = c * (t y * K.law i y) := by
      by_cases h : y = f
      · rw [h, hf]; ring
      · rw [sureOf_ne h]; ring
    rw [h2, Real.mul_rpow h0.le (mul_nonneg (ht y) ((hK i).1 y))]
    ring
  rw [acts_le_iff hζ hw ht (hM.mix h0.le h1 hF) (hL.mix h0.le h1 hF), acts_le_iff hζ hw ht hM hL,
    key hM, key hL, mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos h0 _)]

/-- **with two acts or more, all that happens is due to the choice**, if the goals read the own act:
the version of the note's metric that counts only what the choice changes (`widthPower`) is the
note's metric. For each act there is another one, under which this act does not happen.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome (implicit)
* `ht`, `hM`, `h`: `∀ (y : Ω), 0 ≤ t y`; `M.Ok`; `∀ (i : M.Opt), ∃ j, j ≠ i`
* `ζ`: the exponent
* `w`: the volumes, `t`: the discount factors, with `ht`: not negative
* `M`: the menu, with `hM`: its options are probability laws, and `h`: each act has another one

The result is the equation. -/
theorem acts_width (ζ : ℝ) (w : Ω → ℝ) {t : Ω → ℝ} (ht : ∀ y, 0 ≤ t y) {M : Menu Ω} (hM : M.Ok)
    (h : ∀ i : M.Opt, ∃ j, j ≠ i) :
    widthPower ζ (fun x : M.Opt × Ω => w x.2) (fun x => t x.2) M.recorded = noteActs ζ w t M := by
  have hw : ∀ x, M.recorded.width x = M.recorded.reach x := fun x => by
    obtain ⟨j, hj⟩ := h x.1
    have h0 : M.recorded.law j x = 0 := ite_eq_right fun e => hj e.symm
    refine sub_eq_self.2 (le_antisymm (le_of_le_of_eq (Finset.inf'_le
      (f := fun i => M.recorded.law i x) (Finset.mem_univ j)) h0) (Finset.le_inf' _ _ fun i _ =>
        (hM.recorded i).1 x))
  unfold noteActs noteMenu goalPower widthPower
  rw [goalCount_step ζ _ (fun x => ht x.2) hM.recorded]
  simp only [hw]

/-- **one number of difference decides about pairs of acts exactly if every act has the same
share**, as for the landing only (`note_dissimilar_iff`). Then all pairs give equal power.

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `Ω`: the landings, at least two
* `ζ`, `w`, `t`: as in `acts_met`

The result is the equivalence. -/
theorem acts_dissimilar_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) :
    AxiomDissimilar (noteActs ζ w t) ↔ ζ = 1 ∧ ∀ y z, t y = t z := by
  have h0 := fun y => (ht y).1.le
  have one := fun p : Ω → ℝ => (sum_laws p (Menu.single p) (Menu.single p) 0 (actShare ζ w t)).1
  have h1 : ∀ {p q : Ω → ℝ}, (Menu.single p).Ok → (Menu.single q).Ok →
      (noteActs ζ w t (Menu.single p) = noteActs ζ w t (Menu.single q) ↔
        actShare ζ w t p = actShare ζ w t q) := fun {p q} hp hq => by
    rw [(acts_value hζ hw h0 hp hq).2.2, one, one]
  refine Iff.trans ⟨fun ⟨d, hd, H⟩ p q hp hq => (h1 hp hq).2 ?_, fun H => ⟨fun _ _ => 0,
    fun _ _ _ _ => rfl, fun p q p' q' hp hq hp' hq' => ?_⟩⟩ (acts_equal_iff hζ hw ht).1
  · rw [acts_le_iff hζ hw h0 (ok_add hp hq) (ok_add hp' hq'), sum_add_law, sum_add_law, one, one,
      (h1 hp hp').1 (H p p' hp hp'), (h1 hq hq').1 (H q q' hq hq')]
    simp
  · have h := le_antisymm ((H p p q q hp hp hq hq).2 (hd p q hp hq).le)
      ((H q q p p hq hq hp hp).2 (hd p q hp hq).ge)
    have h2 := (acts_value hζ hw h0 (ok_add hp hp) (ok_add hq hq)).2.2.1 h
    rw [sum_add_law, sum_add_law, one, one] at h2
    linarith

/-! ### Hidden chance and two unrelated situations -/

/-- **if the result of a move of chance is no waypoint, the same move before two menus can change
their order**, for every exponent: the plan for both results is the act, so that a menu with more
acts gains more.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result: the two axioms on such moves fail. For `noteMenu` they hold for `ζ = 1`
(`note_chanceHidden_iff`). -/
theorem acts_not_chanceHidden {ζ : ℝ} (hζ : 0 < ζ) :
    ¬ AxiomChanceHidden (fun _ _ w t => noteActs ζ w t) ∧
      ¬ AxiomChanceLinear (fun _ _ w t => noteActs ζ w t) := by
  have key : ¬ AxiomChanceHidden (fun _ _ w t => noteActs ζ w t) := fun H => by
    have ht : ∀ y : Bool, 0 < (if y then (1 : ℝ) else 1 / 2) ∧ (if y then (1 : ℝ) else 1 / 2) ≤ 1 :=
      fun y => by cases y <;> norm_num
    have hw : ∀ _ : Bool, (0 : ℝ) < 1 := fun _ => one_pos
    have h := ((acts_equal_iff hζ hw ht).2.2.2.1 fun M L K c hM hL hK h0 h1 _ =>
      ⟨fun h => not_le.1 fun h' => absurd ((H Bool _ _ L M K c hw ht hL hM hK h0 h1).1 h')
        (not_le.2 h), fun h => le_antisymm ((H Bool _ _ M L K c hw ht hM hL hK h0 h1).2 h.le)
          ((H Bool _ _ L M K c hw ht hL hM hK h0 h1).2 h.ge)⟩).2 true false
    norm_num at h
  exact ⟨key, fun H => key H.hidden⟩

/-- **the power over two unrelated situations is the sum of the powers over each.** The goals of the
pair are the pairs of goals: in each situation to stay, or an act with its landing.

* `Ω`, `Ω'`: the outcomes, the outcomes (implicit)
* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hw`, `ht`, `hw'`, `ht'`: `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`; `∀ (y : Ω'), 0 <
  w' y`; `∀ (y : Ω'), 0 ≤ t' y ∧ t' y ≤ 1`
* `hM`, `hL`: `M.Ok`; `L.Ok`
* `ζ`: the exponent
* `w`, `w'`: the volumes for the two situations, with `hw`, `hw'`: positive
* `t`, `t'`: the discount factors, with `ht`, `ht'`: between 0 and 1
* `M`, `L`: the two menus, with `hM`, `hL`: their options are probability laws

The result is the equation. -/
theorem acts_product {Ω' : Type} [Fintype Ω'] (ζ : ℝ) {w t : Ω → ℝ} {w' t' : Ω' → ℝ}
    (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) (hw' : ∀ y, 0 < w' y)
    (ht' : ∀ y, 0 ≤ t' y ∧ t' y ≤ 1) {M : Menu Ω} {L : Menu Ω'} (hM : M.Ok) (hL : L.Ok) :
    goalPower ζ ((stepGoals (fun x : M.Opt × Ω => w x.2) fun x => t x.2).prod
        (stepGoals (fun x : L.Opt × Ω' => w' x.2) fun x => t' x.2)) (M.recorded.prod L.recorded)
      = noteActs ζ w t M + noteActs ζ w' t' L :=
  goals_product ζ _ _ _ _ _ _ (stepGoals_ok (fun x => hw x.2) fun x => ht x.2)
    (stepGoals_ok (fun x => hw' x.2) fun x => ht' x.2) (options_stays_step _ _)
    (options_stays_step _ _) hM.recorded hL.recorded

/-! ### What the ranking tells about the volumes -/

/-- a comparison of all whole multiples of two numbers tells their ratio.

* `ha`, `hb`, `hb'`: `0 < a`; `0 < b`; `0 < b'`
* `h`: `∀ (m n : ℕ), (↑m + 1) * a ≤ (↑n + 1) * b → (↑m + 1) * a' ≤ (↑n + 1) * b'`
* `a`, `b`: the two numbers, with `ha`, `hb`: positive
* `a'`, `b'`: two other numbers, with `hb'`: the second is positive, and `h`: a multiple of `a'` is
  at most a multiple of `b'` if the same holds for `a` and `b`

The result: `a'` is to `b'` at most as `a` is to `b`. -/
theorem ratio_le {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : 0 < b')
    (h : ∀ m n : ℕ, (m + 1) * a ≤ (n + 1) * b → (m + 1) * a' ≤ (n + 1) * b') :
    a' * b ≤ b' * a := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (b * b' / (a' * b - b' * a))
  rw [div_lt_iff₀ (sub_pos.2 hlt)] at hm
  have h1 := Nat.lt_floor_add_one ((m + 1) * a / b)
  have h2 := Nat.floor_le (a := (m + 1) * a / b) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right (h m _ ((div_lt_iff₀ hb).1 h1).le) hb.le
  have h4 := mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).1 h2) hb'.le
  linarith

/-- **the ranking of menus tells the volumes exactly if `ζ ≠ 1`**, up to a common factor, as for the
landing only (`note_reveals_iff`).

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `Ω`: the landings, at least two
* `ζ`: the exponent, with `hζ`: positive
* `t`: the discount factors, with `ht`: positive and at most 1

The result is the equivalence. -/
theorem acts_reveals_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) {t : Ω → ℝ}
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) : AxiomReveals (fun w => noteActs ζ w t) ↔ ζ ≠ 1 := by
  have h0 := fun y => (ht y).1.le
  have ht' : ∀ y, 0 ≤ t y ∧ t y ≤ 1 := fun y => ⟨h0 y, (ht y).2⟩
  constructor
  · rintro H rfl
    refine (note_reveals_iff one_pos ht).1 (fun w w' hw hw' _ => H w w' hw hw'
      fun M L hM hL => ?_) rfl
    have e : ∀ p, actShare 1 w t p = actShare 1 w' t p := fun p => by simp [actShare]
    beta_reduce
    rw [acts_le_iff one_pos hw h0 hM hL, acts_le_iff one_pos hw' h0 hM hL]
    simp only [e]
  · intro hz w w' hw hw' H
    have hpos : ∀ {v : Ω → ℝ}, (∀ y, 0 < v y) → ∀ y, 0 < v y ^ (1 - ζ) * t y ^ ζ := fun hv y =>
      mul_pos (Real.rpow_pos_of_pos (hv y) _) (Real.rpow_pos_of_pos (ht y).1 _)
    have sure : ∀ (v : Ω → ℝ) y, actShare ζ v t (sureOf y) = v y ^ (1 - ζ) * t y ^ ζ := fun v y =>
      add_left_cancel ((acts_single ζ v h0 (ok_sureOf y)).1.symm.trans (count_sureOf hζ v h0 y))
    have hC : ∀ x y (m n : ℕ), (m + 1) * (w x ^ (1 - ζ) * t x ^ ζ)
        ≤ (n + 1) * (w y ^ (1 - ζ) * t y ^ ζ) ↔ (m + 1) * (w' x ^ (1 - ζ) * t x ^ ζ)
          ≤ (n + 1) * (w' y ^ (1 - ζ) * t y ^ ζ) := fun x y m n => by
      let M : Menu Ω := { Opt := Fin (m + 1), law := fun _ => sureOf x }
      let L : Menu Ω := { Opt := Fin (n + 1), law := fun _ => sureOf y }
      have hM : M.Ok := fun _ => ok_sureOf x ()
      have hL : L.Ok := fun _ => ok_sureOf y ()
      have h := H M L hM hL
      beta_reduce at h
      rw [acts_le_iff hζ hw h0 hM hL, acts_le_iff hζ hw' h0 hM hL] at h
      simp only [M, L, sure, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        at h
      push_cast at h
      exact h
    obtain ⟨y⟩ : Nonempty Ω := inferInstance
    have hc := div_pos (hpos hw' y) (hpos hw y)
    have hx : ∀ x, w' x ^ (1 - ζ) * t x ^ ζ = w' y ^ (1 - ζ) * t y ^ ζ
        / (w y ^ (1 - ζ) * t y ^ ζ) * (w x ^ (1 - ζ) * t x ^ ζ) := fun x => by
      rw [div_mul_eq_mul_div, eq_div_iff (hpos hw y).ne']
      refine le_antisymm (ratio_le (hpos hw x) (hpos hw y) (hpos hw' y) fun m n =>
        (hC x y m n).1) ?_
      have h := ratio_le (hpos hw' x) (hpos hw' y) (hpos hw y) fun m n => (hC x y m n).2
      linarith
    have cnt : ∀ (v : Ω → ℝ) {K : Menu Ω}, K.Ok → goalCount ζ (stepGoals v t) K
        = 1 + ∑ x, v x ^ (1 - ζ) * t x ^ ζ * K.reach x ^ ζ := fun v {K} hK => by
      rw [goalCount_step ζ v h0 hK]
      exact congrArg _ (Finset.sum_congr rfl fun x _ => by
        rw [Real.mul_rpow (h0 x) (K.reach_nonneg hK x), mul_assoc])
    refine (note_reveals_iff hζ ht).2 hz w w' hw hw' fun M L hM hL => ?_
    refine (options_le_iff hζ (stepGoals_ok hw ht') (options_stays_step w t) hM hL).trans
      (Iff.trans ?_ (options_le_iff hζ (stepGoals_ok hw' ht') (options_stays_step w' t) hM hL).symm)
    have hs : ∀ K : Menu Ω, ∑ x, w' x ^ (1 - ζ) * t x ^ ζ * K.reach x ^ ζ = w' y ^ (1 - ζ)
        * t y ^ ζ / (w y ^ (1 - ζ) * t y ^ ζ) * ∑ x, w x ^ (1 - ζ) * t x ^ ζ * K.reach x ^ ζ :=
      fun K => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, ← hx x]
    rw [cnt w hM, cnt w hL, cnt w' hM, cnt w' hL, add_le_add_iff_left, add_le_add_iff_left,
      hs, hs, mul_le_mul_iff_right₀ hc]

/-! ### To attain and to prevent -/

/-- **to attain and to prevent rank menus alike only for `ζ = 1`**, where the goals are to attain,
or to prevent, one pair of an act and a landing. Who has two acts can prevent each pair, by the
other act, whatever the laws of the acts are; but the power to attain reads these laws.

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`: `0 < ζ`
* `Ω`: the landings, at least two
* `ζ`: the exponent, with `hζ`: positive
* `H`: the axiom, for landings of equal volume that take no time

The result is the necessary condition. -/
theorem acts_prevention [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ)
    (H : AxiomPrevention (noteActs (Ω := Ω) ζ (fun _ => 1) fun _ => 1)
      fun M => goalPower ζ (avoidGoals (M.Opt × Ω)) M.recorded) : ζ = 1 := by
  classical
  have ht : ∀ _ : Ω, (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 := fun _ => ⟨one_pos, le_rfl⟩
  have key : ∀ {p : Ω → ℝ}, (Menu.single p).Ok → goalCount ζ
      (avoidGoals (((Menu.single p).add p).Opt × Ω)) ((Menu.single p).add p).recorded
        = 1 + ∑ _x : Option Unit × Ω, (1 : ℝ) := fun {p} hp => by
    have hA := (ok_add hp hp).recorded
    rw [count_avoid ζ hA]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    obtain ⟨j, hj⟩ : ∃ j : Option Unit, j ≠ x.1 := by
      by_cases h : x.1 = none
      · exact ⟨some (), fun e => Option.some_ne_none () (e.trans h)⟩
      · exact ⟨none, fun e => h e.symm⟩
    refine (congrArg (· ^ ζ) (le_antisymm (Menu.best_le_one hA fun z => ?_) ?_)).trans
      (Real.one_rpow ζ)
    · split_ifs <;> norm_num
    · refine le_trans (le_of_eq ((hA j).2.symm.trans (Finset.sum_congr rfl fun z _ => ?_)))
        (Menu.le_best _ _ j)
      by_cases hz : z = x
      · rw [show ((Menu.single p).add p).recorded.law j z = 0 from
          ite_eq_right fun e => hj (by rw [← hz, e]), zero_mul]
      · rw [ite_eq_right hz, mul_one]
  refine ((acts_equal_iff hζ (fun _ => one_pos) ht).1.1 fun p q hp hq => ?_).1
  have hle : ∀ {p q : Ω → ℝ}, (Menu.single p).Ok → (Menu.single q).Ok →
      noteActs ζ (fun _ => 1) (fun _ => 1) (Menu.single p)
        ≤ noteActs ζ (fun _ => 1) (fun _ => 1) (Menu.single q) := fun {p q} hp hq => by
    have h := (H _ _ (ok_add hp hp) (ok_add hq hq)).2
      (congrArg (fun x => 1 / ζ * Real.logb 2 x) ((key hp).trans (key hq).symm)).le
    rw [acts_le_iff hζ (fun _ => one_pos) (fun _ => zero_le_one) (ok_add hp hp) (ok_add hq hq),
      sum_add_law, sum_add_law] at h
    rw [acts_le_iff hζ (fun _ => one_pos) (fun _ => zero_le_one) hp hq]
    have one := fun p : Ω → ℝ => (sum_laws p (Menu.single p) (Menu.single p) 0
      (actShare ζ (fun _ => 1) fun _ => 1)).1
    rw [one, one] at h ⊢
    linarith
  exact le_antisymm (hle hp hq) (hle hq hp)

end Pool

end SafeAgents
