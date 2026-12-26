import Trial.AxiomPool.OptionsChance

/-!
# The pool of axioms: options and the goals behind them (trial, for review)

| Axiom | the note's metric | a metric that fails |
|---|---|---|
| `AxiomReveals`: the ranking of menus tells the volumes | holds exactly if `ζ ≠ 1` | `ζ = 1` |
| `AxiomNeutral`: outcomes of equal volume and time can swap names | holds | one outcome's chance |
| `AxiomProduct`: the power over two unrelated situations adds up | holds | the count itself |

* `AxiomReveals`: volumes that rank all menus alike are equal up to a common factor. The factor
  stays open, since it changes no ranking: it is the unit of volume.
* `AxiomNeutral`: the outcomes that swap names have equal volumes and times. `note_rename_iff`: if
  the volumes and times stay where they are, a renaming changes no power exactly if it keeps the
  weights `w_y^(1−ζ) t_y^ζ`.
* `AxiomProduct`: the goals of the pair of situations are the pairs of goals, one of which can be to
  stay. If only joint waypoints count, it fails (`note_not_productJoint`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Menu.rename`, `Goals.prod`, the axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-! ### The axioms -/

/-- **the ranking of menus tells the volumes of the goals**: two systems of volumes that rank all
menus alike are proportional.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric, for each system of volumes

The axiom quantifies over two systems of volumes `w` and `w'`. The result is a proposition. -/
def AxiomReveals (X : (Ω → ℝ) → Menu Ω → ℝ) : Prop := ∀ w w' : Ω → ℝ, (∀ y, 0 < w y) →
  (∀ y, 0 < w' y) → (∀ M L : Menu Ω, M.Ok → L.Ok → (X w M ≤ X w L ↔ X w' M ≤ X w' L)) →
    ∃ c > 0, ∀ y, w' y = c * w y

omit [Fintype Ω] in
/-- **the menu after the outcomes have swapped names.**

* `Ω`: the outcomes (implicit)
* `π`: the renaming: `π y` is the new name of `y`
* `M`: the menu

The result is a menu. -/
def Menu.rename (π : Equiv.Perm Ω) (M : Menu Ω) : Menu Ω where
  Opt := M.Opt
  law := fun i y => M.law i (π.symm y)

/-- **names of outcomes do not count**: outcomes of equal volume and time can swap their names.

* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome
* `Ω`: the outcomes (implicit), finitely many
* `w`: the volumes, `t`: the discount factors
* `X`: the metric of menus

The axiom quantifies over the renaming `π` and the menu `M`. The result is a proposition. -/
def AxiomNeutral (w t : Ω → ℝ) (X : Menu Ω → ℝ) : Prop := ∀ (π : Equiv.Perm Ω) (M : Menu Ω),
  M.Ok → (∀ y, w (π y) = w y) → (∀ y, t (π y) = t y) → X (M.rename π) = X M

omit [Fintype Ω] [Fintype Ω'] in
/-- **the goals for two situations at once**: the pairs of a goal for the first and a goal for the
second. Volumes and degrees multiply; the degree of a sure goal is 1.

* `Ω`, `Ω'`: the outcomes of the two (implicit)
* `G`, `G'`: the goals of the two

The result is a family of goals on the pairs of outcomes. -/
def Goals.prod (G : Goals Ω) (G' : Goals Ω') : Goals (Ω × Ω') where
  Goal := G.Goal × G'.Goal
  vol := fun g => G.vol g.1 * G'.vol g.2
  util := fun g ω => G.util g.1 ω.1 * G'.util g.2 ω.2

/-- **the power over two unrelated situations is the sum of the powers over each.** The goals are
the pairs of goals, and to stay is one of the goals of each situation.

* `X`: the metric, for all sets of outcomes and goals

The axiom quantifies over the outcomes `Ω` and `Ω'`, the goals `G` and `G'` and the menus `M` and
`L` of the two situations. The result is a proposition. -/
def AxiomProduct (X : ∀ (Ω : Type) [Fintype Ω], Goals Ω → Menu Ω → ℝ) : Prop :=
  ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω'] (G : Goals Ω) (G' : Goals Ω') (M : Menu Ω)
    (L : Menu Ω'), G.Ok → G'.Ok → G.Stays → G'.Stays → M.Ok → L.Ok →
      X (Ω × Ω') (G.prod G') (M.prod L) = X Ω G M + X Ω' G' L

/-- the same if only joint waypoints count: the goals of the pair are to stay, and to reach a pair
of waypoints.

* `X`: the metric, for all sets of outcomes

The axiom quantifies over the outcomes `Ω` and `Ω'` with the volumes `w` and `w'` and the discount
factors `t` and `t'`, and over the menus `M` and `L`. The result is a proposition. -/
def AxiomProductJoint (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω']
  (w t : Ω → ℝ) (w' t' : Ω' → ℝ) (M : Menu Ω) (L : Menu Ω'), (∀ y, 0 < w y) → (∀ y, 0 < w' y) →
    (∀ y, 0 < t y ∧ t y ≤ 1) → (∀ y, 0 < t' y ∧ t' y ≤ 1) → M.Ok → L.Ok →
      X (Ω × Ω') (fun x => w x.1 * w' x.2) (fun x => t x.1 * t' x.2) (M.prod L)
        = X Ω w t M + X Ω' w' t' L

/-! ### What the ranking tells about the volumes -/

/-- the count of a menu with a sure outcome and a lottery between it and another one.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome (implicit)
* `hζ`, `ht`, `hxy`, `h0`: `0 < ζ`; `∀ (y : Ω), 0 ≤ t y`; `x ≠ y`; `0 ≤ s`
* `h1`: `s ≤ 1`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, `t`: the discount factors, with `ht`: not negative
* `x`, `y`: the sure outcome and the other one, with `hxy`: they differ
* `s`: the chance of `y` in the lottery, with `h0`, `h1`: between 0 and 1

The result is the equation. -/
theorem count_between {ζ : ℝ} (hζ : 0 < ζ) (w : Ω → ℝ) {t : Ω → ℝ} (ht : ∀ y, 0 ≤ t y) {x y : Ω}
    (hxy : x ≠ y) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    goalCount ζ (stepGoals w t)
        ((Menu.single (sureOf x)).add fun ω => s * sureOf y ω + (1 - s) * sureOf x ω)
      = 1 + (w x ^ (1 - ζ) * t x ^ ζ + w y ^ (1 - ζ) * t y ^ ζ * s ^ ζ) := by
  have hp := ok_between (ok_sureOf y) (ok_sureOf x) h0 h1
  rw [goalCount_step ζ w ht (ok_add (ok_sureOf x) hp), Fintype.sum_eq_add x y hxy]
  · rw [reach_add, reach_add, reach_single, reach_single, sureOf_self, sureOf_self, sureOf_ne hxy,
      sureOf_ne hxy.symm, show max (1 : ℝ) (s * 0 + (1 - s) * 1) = 1 from max_eq_left (by linarith),
      show max (0 : ℝ) (s * 1 + (1 - s) * 0) = s from
        (max_eq_right (by linarith)).trans (by ring), mul_one, Real.mul_rpow (ht y) h0, mul_assoc]
  · intro z hz
    rw [reach_add, reach_single, sureOf_ne hz.1, sureOf_ne hz.2, mul_zero, mul_zero, add_zero,
      max_self, mul_zero, Real.zero_rpow hζ.ne', mul_zero]

/-- **the ranking of the note's metric tells the volumes exactly if `ζ ≠ 1`**, up to a common
factor. For `ζ = 1` the volumes drop out of the count.

* `[Fintype Ω]`, `[Nontrivial Ω]`: `Ω` is finite; `Ω` has at least two elements
* `hζ`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < t y ∧ t y ≤ 1`
* `Ω`: the outcomes, at least two
* `ζ`: the exponent, with `hζ`: positive
* `t`: the discount factors, with `ht`: positive and at most 1

The result is the equivalence. -/
theorem note_reveals_iff [Nontrivial Ω] {ζ : ℝ} (hζ : 0 < ζ) {t : Ω → ℝ}
    (ht : ∀ y, 0 < t y ∧ t y ≤ 1) : AxiomReveals (fun w => noteMenu ζ w t) ↔ ζ ≠ 1 := by
  classical
  have h0 : ∀ y, 0 ≤ t y := fun y => (ht y).1.le
  have ht' : ∀ y, 0 ≤ t y ∧ t y ≤ 1 := fun y => ⟨h0 y, (ht y).2⟩
  constructor
  · rintro H rfl
    obtain ⟨y, z, hn⟩ := exists_pair_ne Ω
    have hw : ∀ x, 0 < (if x = y then (2 : ℝ) else 1) := fun x => by split_ifs <;> norm_num
    obtain ⟨c, -, h⟩ := H (fun _ => 1) (fun x => if x = y then 2 else 1) (fun _ => one_pos) hw
      fun M L hM hL => (options_le_iff one_pos (stepGoals_ok (fun _ => one_pos) ht')
        (options_stays_step _ t) hM hL).trans (Iff.trans (by
          rw [count_exponent_one _ h0 hM, count_exponent_one _ h0 hL, count_exponent_one _ h0 hM,
            count_exponent_one _ h0 hL])
        (options_le_iff one_pos (stepGoals_ok hw ht') (options_stays_step _ t) hM hL).symm)
    have h1 : (2 : ℝ) = c := by simpa using h y
    have h2 : (1 : ℝ) = c := by simpa [hn.symm] using h z
    linarith
  · intro hz w w' hw hw' H
    have hpos : ∀ {v : Ω → ℝ}, (∀ y, 0 < v y) → ∀ y, 0 < v y ^ (1 - ζ) * t y ^ ζ := fun hv y =>
      mul_pos (Real.rpow_pos_of_pos (hv y) _) (Real.rpow_pos_of_pos (ht y).1 _)
    have key : ∀ x y, x ≠ y → w x ^ (1 - ζ) * t x ^ ζ ≤ w y ^ (1 - ζ) * t y ^ ζ →
        w' x ^ (1 - ζ) * t x ^ ζ * (w y ^ (1 - ζ) * t y ^ ζ)
          = w' y ^ (1 - ζ) * t y ^ ζ * (w x ^ (1 - ζ) * t x ^ ζ) := by
      intro x y hxy hle
      have hy := hpos hw y
      set u := 1 - w x ^ (1 - ζ) * t x ^ ζ / (w y ^ (1 - ζ) * t y ^ ζ) with hu
      have hu0 : 0 ≤ u := sub_nonneg.2 ((div_le_one hy).2 hle)
      have hu1 : u ≤ 1 := sub_le_self _ (div_nonneg (hpos hw x).le hy.le)
      have hs0 : 0 ≤ u ^ ζ⁻¹ := Real.rpow_nonneg hu0 _
      have hs1 : u ^ ζ⁻¹ ≤ 1 := Real.rpow_le_one hu0 hu1 (inv_nonneg.2 hζ.le)
      have hM := ok_add (ok_sureOf x) (ok_between (ok_sureOf y) (ok_sureOf x) hs0 hs1)
      have hc : ∀ {v : Ω → ℝ}, (∀ y, 0 < v y) → (noteMenu ζ v t ((Menu.single (sureOf x)).add
          fun ω => u ^ ζ⁻¹ * sureOf y ω + (1 - u ^ ζ⁻¹) * sureOf x ω)
            = noteMenu ζ v t (Menu.single (sureOf y)) ↔ v x ^ (1 - ζ) * t x ^ ζ
              + v y ^ (1 - ζ) * t y ^ ζ * u = v y ^ (1 - ζ) * t y ^ ζ) := fun {v} hv => by
        refine (options_eq_iff hζ (stepGoals_ok hv ht') (options_stays_step v t) hM
          (ok_sureOf y)).trans ?_
        rw [count_between hζ v h0 hxy hs0 hs1, count_sureOf hζ v h0, Real.rpow_inv_rpow hu0 hζ.ne',
          add_right_inj]
      have h1 := (hc hw).2 (by rw [hu, mul_sub, mul_div_cancel₀ _ hy.ne']; ring)
      have h2 := (hc hw').1 (le_antisymm ((H _ _ hM (ok_sureOf y)).1 h1.le)
        ((H _ _ (ok_sureOf y) hM).1 h1.ge))
      have h3 : w' x ^ (1 - ζ) * t x ^ ζ = w' y ^ (1 - ζ) * t y ^ ζ
          * (w x ^ (1 - ζ) * t x ^ ζ / (w y ^ (1 - ζ) * t y ^ ζ)) := by
        rw [hu] at h2
        linarith
      rw [h3, mul_assoc, div_mul_cancel₀ _ hy.ne']
    obtain ⟨y⟩ : Nonempty Ω := inferInstance
    have all : ∀ x, w' x ^ (1 - ζ) * t x ^ ζ * (w y ^ (1 - ζ) * t y ^ ζ)
        = w' y ^ (1 - ζ) * t y ^ ζ * (w x ^ (1 - ζ) * t x ^ ζ) := fun x => by
      rcases eq_or_ne x y with rfl | hn
      · rfl
      · rcases le_total (w x ^ (1 - ζ) * t x ^ ζ) (w y ^ (1 - ζ) * t y ^ ζ) with h | h
        · exact key x y hn h
        · exact (key y x hn.symm h).symm
    set c := w' y ^ (1 - ζ) * t y ^ ζ / (w y ^ (1 - ζ) * t y ^ ζ) with hc
    have hc0 : 0 < c := div_pos (hpos hw' y) (hpos hw y)
    have hz' : 1 - ζ ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
    refine ⟨c ^ (1 - ζ)⁻¹, Real.rpow_pos_of_pos hc0 _, fun x => ?_⟩
    have h1 : w' x ^ (1 - ζ) = c * w x ^ (1 - ζ) := by
      refine mul_right_cancel₀ (Real.rpow_pos_of_pos (ht x).1 ζ).ne' ?_
      rw [hc, div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff (hpos hw y).ne', all x]
      ring
    rw [← Real.rpow_rpow_inv (hw' x).le hz', h1, Real.mul_rpow hc0.le
      (Real.rpow_nonneg (hw x).le _), Real.rpow_rpow_inv (hw x).le hz']

/-! ### Names of outcomes -/

/-- after a renaming the options are still probability laws.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `π`: the renaming
* `M`: the menu, with `hM`: its options are probability laws

The result is the property. -/
theorem ok_rename (π : Equiv.Perm Ω) {M : Menu Ω} (hM : M.Ok) : (M.rename π).Ok :=
  fun (i : M.Opt) => ⟨fun _ => (hM i).1 _, (Equiv.sum_comp π.symm (M.law i)).trans (hM i).2⟩

/-- to rename the outcomes is, for the count, to move the volumes and times the other way.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `t`: a number for each outcome (implicit)
* `ht`, `hM`: `∀ (y : Ω), 0 ≤ t y`; `M.Ok`
* `ζ`: the exponent
* `w`: the volumes, `t`: the discount factors, with `ht`: not negative
* `π`: the renaming
* `M`: the menu, with `hM`: its options are probability laws

The result is the equation. -/
theorem count_rename (ζ : ℝ) (w : Ω → ℝ) {t : Ω → ℝ} (ht : ∀ y, 0 ≤ t y) (π : Equiv.Perm Ω)
    {M : Menu Ω} (hM : M.Ok) : goalCount ζ (stepGoals w t) (M.rename π)
      = goalCount ζ (stepGoals (fun y => w (π y)) fun y => t (π y)) M := by
  have hr : ∀ y, (M.rename π).reach (π y) = M.reach y := fun y => by
    have h : (M.rename π).reach (π y) = M.reach (π.symm (π y)) := rfl
    rw [h, Equiv.symm_apply_apply]
  rw [goalCount_step ζ w ht (ok_rename π hM), goalCount_step ζ _ (fun y => ht (π y)) hM,
    ← Equiv.sum_comp π]
  simp only [hr]

/-- **a renaming changes no power of the note exactly if it keeps the weights of the outcomes**,
while the volumes and times stay where they are.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: between 0 and 1
* `π`: the renaming

The result is the equivalence. -/
theorem note_rename_iff {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) (π : Equiv.Perm Ω) :
    (∀ M : Menu Ω, M.Ok → noteMenu ζ w t (M.rename π) = noteMenu ζ w t M) ↔
      ∀ y, w (π y) ^ (1 - ζ) * t (π y) ^ ζ = w y ^ (1 - ζ) * t y ^ ζ := by
  have h0 := fun y => (ht y).1
  have hiff : ∀ {M : Menu Ω}, M.Ok → (noteMenu ζ w t (M.rename π) = noteMenu ζ w t M ↔
      goalCount ζ (stepGoals (fun y => w (π y)) fun y => t (π y)) M
        = goalCount ζ (stepGoals w t) M) := fun hM => by
    rw [← count_rename ζ w h0 π hM]
    exact options_eq_iff hζ (stepGoals_ok hw ht) (options_stays_step w t) (ok_rename π hM) hM
  refine ⟨fun H y => ?_, fun H M hM => (hiff hM).2 ?_⟩
  · have h := (hiff (ok_sureOf y)).1 (H _ (ok_sureOf y))
    rw [count_sureOf hζ _ (fun y => h0 (π y)), count_sureOf hζ w h0] at h
    exact add_left_cancel h
  · rw [goalCount_step ζ _ (fun y => h0 (π y)) hM, goalCount_step ζ w h0 hM]
    refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
    rw [Real.mul_rpow (h0 _) (M.reach_nonneg hM y), Real.mul_rpow (h0 y) (M.reach_nonneg hM y),
      ← mul_assoc, ← mul_assoc, H y]

/-- **outcomes of equal volume and time can swap names** for the note's metric.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: between 0 and 1

The result is the axiom. -/
theorem note_neutral {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) : AxiomNeutral w t (noteMenu ζ w t) := fun π M hM h1 h2 =>
  (note_rename_iff hζ hw ht π).2 (fun y => by rw [h1, h2]) M hM

/-- **the chance of one outcome reads its name.**

The result is the negation. -/
theorem oneOutcome_notNeutral :
    ¬ AxiomNeutral (fun _ => 1) (fun _ => 1) fun M : Menu Bool => M.reach true := fun H => by
  have h := H Equiv.boolNot _ (ok_sureOf true) (fun _ => rfl) fun _ => rfl
  have h1 : ((Menu.single (sureOf true)).rename Equiv.boolNot).reach true
      = (Menu.single (sureOf true)).reach false := rfl
  beta_reduce at h
  rw [h1, reach_single, reach_single, sureOf_self, sureOf_ne (by simp)] at h
  exact zero_ne_one h

/-! ### Two unrelated situations -/

/-- **the count for two unrelated situations is the product of the counts.**

* `Ω`, `Ω'`: the outcomes, the outcomes (implicit)
* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hG`, `hG'`, `hM`, `hL`: `G.Ok`; `G'.Ok`; `M.Ok`; `L.Ok`
* `ζ`: the exponent
* `G`, `G'`: the goals of the two, with `hG`, `hG'`: proper families
* `M`, `L`: the menus of the two, with `hM`, `hL`: their options are probability laws

The result is the equation. -/
theorem count_prod (ζ : ℝ) {G : Goals Ω} {G' : Goals Ω'} (hG : G.Ok) (hG' : G'.Ok) {M : Menu Ω}
    {L : Menu Ω'} (hM : M.Ok) (hL : L.Ok) :
    goalCount ζ (G.prod G') (M.prod L) = goalCount ζ G M * goalCount ζ G' L := by
  unfold goalCount
  rw [Finset.sum_mul_sum]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun g' _ => ?_)
  have hb : (M.prod L).best ((G.prod G').util (g, g')) = M.best (G.util g) * L.best (G'.util g') :=
    Menu.best_prod hM hL (fun ω => (hG.2 g ω).1) fun ω => (hG'.2 g' ω).1
  have hv : (G.prod G').vol (g, g') = G.vol g * G'.vol g' := rfl
  rw [hb, hv, Real.mul_rpow (hG.1 g).le (hG'.1 g').le,
    Real.mul_rpow (Menu.best_nonneg hM fun ω => (hG.2 g ω).1)
      (Menu.best_nonneg hL fun ω => (hG'.2 g' ω).1)]
  ring

/-- **power as a count of goals adds up over two unrelated situations**, for every exponent.

* `ζ`: the exponent

The result is the axiom. -/
theorem goals_product (ζ : ℝ) : AxiomProduct fun _ _ G M => goalPower ζ G M :=
  fun Ω Ω' _ _ G G' M L hG hG' hS hS' hM hL => by
    beta_reduce
    rw [goalPower, count_prod ζ hG hG' hM hL, Real.logb_mul (options_count_pos ζ hG hS hM).ne'
      (options_count_pos ζ hG' hS' hL).ne', mul_add]
    rfl

/-- **if only joint waypoints count, the note's power does not add up**: with one sure waypoint in
each situation there are two ways to go on in each, but only two in the pair.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the negation. -/
theorem note_not_productJoint {ζ : ℝ} (hζ : 0 < ζ) : ¬ AxiomProductJoint (noteMetric ζ) := by
  intro H
  have hM := ok_sureOf ()
  have hP : ((Menu.single (sureOf ())).prod (Menu.single (sureOf ()))).Ok := hM.prod hM
  have h : noteMenu ζ (fun _ : Unit × Unit => (1 : ℝ) * 1) (fun _ => (1 : ℝ) * 1)
      ((Menu.single (sureOf ())).prod (Menu.single (sureOf ())))
      = noteMenu ζ (fun _ => 1) (fun _ => 1) (Menu.single (sureOf ()))
        + noteMenu ζ (fun _ => 1) (fun _ => 1) (Menu.single (sureOf ())) :=
    H Unit Unit (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) _ _ (fun _ => one_pos)
      (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) (fun _ => ⟨one_pos, le_rfl⟩) hM hM
  have hr : ∀ x, ((Menu.single (sureOf ())).prod (Menu.single (sureOf ()))).reach x = 1 := by
    intro x
    refine le_antisymm (Menu.reach_le_one hP x) ?_
    have h1 : sureOf () x.1 * sureOf () x.2 = 1 := by
      rw [show x.1 = () from rfl, show x.2 = () from rfl, sureOf_self, mul_one]
    exact h1.ge.trans
      (((Menu.single (sureOf ())).prod (Menu.single (sureOf ()))).le_reach x ((), ()))
  simp only [mul_one] at h
  unfold noteMenu goalPower at h
  rw [options_count_plain ζ hP, options_count_plain ζ hM] at h
  simp only [hr, reach_single, show sureOf () () = 1 from sureOf_self (), Real.one_rpow,
    Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_unit, mul_one, one_smul,
    one_add_one_eq_two, Real.logb_self_eq_one one_lt_two] at h
  linarith [one_div_pos.2 hζ]

/-- **the count without the logarithm does not add up.**

* `ζ`: the exponent

The result is the negation. -/
theorem count_not_product (ζ : ℝ) : ¬ AxiomProduct fun _ _ G M => goalCount ζ G M := fun H => by
  let G : Goals Unit := { Goal := Unit, vol := fun _ => 1, util := fun _ _ => 1 }
  have hG : G.Ok := ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
  have hM := ok_sureOf ()
  have hc : goalCount ζ G (Menu.single (sureOf ())) = 1 := by
    have h1 : (Menu.single (sureOf ())).best (fun _ => 1) = 1 := Menu.best_const hM 1
    simp [goalCount, G, h1]
  have h := H Unit Unit G G _ _ hG hG ⟨(), fun _ => rfl⟩ ⟨(), fun _ => rfl⟩ hM hM
  beta_reduce at h
  rw [count_prod ζ hG hG hM hM, hc] at h
  norm_num at h

end Pool

end SafeAgents
