import Trial.AxiomPool.ShortList

/-!
# Trial: The short list of axioms for one round: each is needed, and a fifth one gives `ζ > 1`

`ShortList.lean` shows that four axioms single out the formula of the published note for one round,
for exactly one `ζ > 0`. Here:

* **`shortList_needed`**: for each of the four axioms there is a metric that fails it and meets the
  other three.

| fails only | the metric |
|---|---|
| `AxiomContributions` | the greatest capability per volume over the goals, in bits |
| `AxiomProduct` | `y + sin(2π y)/10`, where `y` is the formula for `ζ = 1` |
| `AxiomSplitGoals` | the formula for `ζ = 2` with all volumes set to 1 |
| `AxiomHalf` | twice the formula for `ζ = 1` |

* **`sureBetter_iff`**: the formula meets `AxiomSureBetter` (two goals that can each be attained
  half as well give less power than the one goal they replace, if each has its full volume) exactly
  if `ζ > 1`. So the five axioms together single out the formula with `ζ > 1`
  (`shortList_above_one`), the range that the published note assumes.
* **`shortList_rounds`**: a metric with the four axioms, applied to the menu of the plans for
  several rounds, with the itineraries as goals (`Trees.lean`), is the metric that the note defines
  by its recursion `V = 1 + ∑_y w(y)^(1−ζ) (d(y) q(y))^ζ V(y)`, for exactly one `ζ > 0`. The axioms
  speak about one choice only; that a game of several rounds is read as the choice of a plan is the
  assumption that is added. The times between the waypoints are fixed here.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Goals.twoHalves`, `AxiomSureBetter`.
-/

namespace SafeAgents.Pool

variable {Ω : Type}

/-! ### The four examples -/

/-- the greatest capability per volume over the goals, in bits.

The result is a metric. -/
noncomputable def bestGoalMetric : GoalMetric := fun _ _ G M =>
  Real.logb 2 (⨆ g, M.best (G.util g) / G.vol g)

/-- the formula for `ζ = 1`, plus a small wave with the period of one bit.

The result is a metric. -/
noncomputable def waveMetric : GoalMetric := fun _ _ G M =>
  goalPower 1 G M + Real.sin (2 * Real.pi * goalPower 1 G M) / 10

/-- the goals with all volumes set to 1.

* `Ω`: the outcomes (implicit)
* `G`: the goals

The result is the family of goals. -/
def Goals.flat (G : Goals Ω) : Goals Ω where
  Goal := G.Goal
  vol := fun _ => 1
  util := G.util

/-- the greatest value over the goals is attained, and bounds the others.

* `[Fintype ι]`, `[Nonempty ι]`: `ι` is finite; `ι` is not empty
* `ι`: the names, finitely many and at least one (implicit)
* `f`: the values

The result: a name whose value is the supremum, and the bound. -/
theorem sup_attained {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → ℝ) :
    (∃ i, f i = ⨆ i, f i) ∧ ∀ i, f i ≤ ⨆ i, f i :=
  ⟨exists_eq_ciSup_of_finite, fun i => le_ciSup (Set.finite_range f).bddAbove i⟩

/-- **the greatest capability per volume meets all axioms but the one on contributions**: a second
goal like the first adds nothing.

The result is the four verdicts. -/
theorem bestGoalMetric_verdicts : ¬ AxiomContributions bestGoalMetric ∧
    AxiomProduct bestGoalMetric ∧ AxiomSplitGoals bestGoalMetric ∧ AxiomHalf bestGoalMetric := by
  have pos : ∀ {Ω : Type} [Fintype Ω] {G : Goals Ω} {M : Menu Ω}, G.Ok → G.Capable M →
      Nonempty G.Goal ∧ 0 < ⨆ g, M.best (G.util g) / G.vol g := fun {Ω _ G M} hG hc => by
    obtain ⟨g, hg⟩ := hc
    have : Nonempty G.Goal := ⟨g⟩
    exact ⟨this, (div_pos hg (hG.1 g)).trans_le ((sup_attained _).2 g)⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨Φ, ψ, hΦ, h0, hX⟩
    have ha : 0 < ψ 1 1 := (h0 1 one_pos).2.symm.trans_lt
      ((h0 1 one_pos).1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ one_pos)
    have e : ∀ {ι : Type} [Fintype ι] [Nonempty ι],
        Φ ((Fintype.card ι : ℝ) * ψ 1 1) = 0 := fun {ι _ _} => by
      have hb : sureUnit.best (fun _ => 1) = 1 := Menu.best_const sureUnit_ok 1
      have h := hX Unit (tableGoals (fun _ : ι => 1) fun _ => 1) sureUnit
        ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩ sureUnit_ok
        ⟨Classical.arbitrary ι, one_pos.trans_eq hb.symm⟩
      have s : ∑ g, ψ ((tableGoals (fun _ : ι => 1) fun _ => 1).vol g)
          (sureUnit.best ((tableGoals (fun _ : ι => 1) fun _ => 1).util g)) =
            (Fintype.card ι : ℝ) * ψ 1 1 := by
        show ∑ _ : ι, ψ 1 (sureUnit.best fun _ => 1) = _
        rw [hb, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [s] at h
      rw [← h]
      show Real.logb 2 (⨆ _ : ι, sureUnit.best (fun _ => 1) / 1) = 0
      rw [hb, ciSup_const, div_one, Real.logb_one]
    have e1 := (e (ι := Unit)).trans (e (ι := Bool)).symm
    have := hΦ.injOn (by simpa using ha) (by simpa using ha) e1
    simp only [Fintype.card_unit, Fintype.card_bool, Nat.cast_one, Nat.cast_ofNat, one_mul] at this
    linarith
  · intro Ω Ω' _ _ G G' M L hG hG' hs hs' hM hL
    obtain ⟨n1, p1⟩ := pos hG (capable_of_stays hM hs)
    obtain ⟨n2, p2⟩ := pos hG' (capable_of_stays hL hs')
    show Real.logb 2 _ = Real.logb 2 _ + Real.logb 2 _
    rw [← Real.logb_mul p1.ne' p2.ne']
    congr 1
    have v : ∀ g : G.Goal × G'.Goal, (M.prod L).best ((G.prod G').util g) / (G.prod G').vol g =
        M.best (G.util g.1) / G.vol g.1 * (L.best (G'.util g.2) / G'.vol g.2) := fun g => by
      rw [div_mul_div_comm]
      exact congrArg (· / _) (Menu.best_prod hM hL (fun ω => (hG.2 g.1 ω).1)
        fun ω => (hG'.2 g.2 ω).1)
    obtain ⟨⟨g, hg⟩, b1⟩ := sup_attained fun g => M.best (G.util g) / G.vol g
    obtain ⟨⟨g', hg'⟩, b2⟩ := sup_attained fun g => L.best (G'.util g) / G'.vol g
    show (⨆ g : G.Goal × G'.Goal, _) = _
    rw [iSup_congr v]
    refine le_antisymm (ciSup_le fun x => ?_) ?_
    · exact mul_le_mul (b1 x.1) (b2 x.2) (div_nonneg (Menu.best_nonneg hL fun ω =>
        (hG'.2 x.2 ω).1) (hG'.1 x.2).le) p1.le
    · rw [← hg, ← hg']
      exact (sup_attained fun x : G.Goal × G'.Goal => M.best (G.util x.1) / G.vol x.1 *
        (L.best (G'.util x.2) / G'.vol x.2)).2 (g, g')
  · intro Ω _ G ρ M hG hM hc hρ
    obtain ⟨n1, -⟩ := pos hG hc
    show Real.logb 2 (⨆ g : G.Goal × Bool, _) = Real.logb 2 _
    congr 1
    have v : ∀ g : G.Goal × Bool, M.best ((G.split ρ).util g) / (G.split ρ).vol g =
        M.best (G.util g.1) / G.vol g.1 := fun g => by
      have hr : 0 < if g.2 then ρ g.1 else 1 - ρ g.1 := by
        split_ifs
        · exact (hρ g.1).1
        · exact sub_pos.2 (hρ g.1).2
      show M.best (fun ω => (if g.2 then ρ g.1 else 1 - ρ g.1) * G.util g.1 ω) /
        ((if g.2 then ρ g.1 else 1 - ρ g.1) * G.vol g.1) = _
      rw [Menu.best_smul M hr.le, mul_div_mul_left _ _ hr.ne']
    rw [iSup_congr v]
    refine le_antisymm (ciSup_le fun x => (sup_attained fun g =>
      M.best (G.util g) / G.vol g).2 x.1) (ciSup_le fun g => ?_)
    exact (sup_attained fun x : G.Goal × Bool => M.best (G.util x.1) / G.vol x.1).2 (g, true)
  · intro Ω _ G M hG hM hc
    obtain ⟨n1, p1⟩ := pos hG hc
    show Real.logb 2 (⨆ g : G.Goal, M.best (fun ω => 1 / 2 * G.util g ω) / G.vol g) =
      Real.logb 2 _ - 1
    have v : ∀ g : G.Goal, M.best (fun ω => 1 / 2 * G.util g ω) / G.vol g =
        1 / 2 * (M.best (G.util g) / G.vol g) := fun g => by
      rw [Menu.best_smul M (by norm_num), mul_div_assoc]
    rw [iSup_congr v, ← Real.mul_iSup_of_nonneg (by norm_num), Real.logb_mul (by norm_num) p1.ne',
      one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    ring

/-- **a strictly increasing function of a metric** keeps the axiom on contributions and the axiom on
divisions by a lot.

* `hC`, `hS`, `hf`: `Pool.AxiomContributions X`; `Pool.AxiomSplitGoals X`; `StrictMono f`
* `X`: the metric (implicit), with `hC`, `hS`: it meets the two axioms
* `f`: the function (implicit), with `hf`: strictly increasing

The result is the two axioms for `f ∘ X`. -/
theorem increasing_keeps {X : GoalMetric} (hC : AxiomContributions X) (hS : AxiomSplitGoals X)
    {f : ℝ → ℝ} (hf : StrictMono f) :
    AxiomContributions (fun Ω _ G M => f (X Ω G M)) ∧
      AxiomSplitGoals fun Ω _ G M => f (X Ω G M) := by
  obtain ⟨Φ, ψ, hΦ, h0, hX⟩ := hC
  exact ⟨⟨fun x => f (Φ x), ψ, hf.comp_strictMonoOn hΦ, h0, fun Ω _ G M hG hM hc =>
    congrArg f (hX Ω G M hG hM hc)⟩, fun Ω _ G ρ M hG hM hc hρ =>
    congrArg f (hS Ω G ρ M hG hM hc hρ)⟩

/-- the function `y + sin(2π y)/10` is strictly increasing.

The result is that it is. -/
theorem wave_strictMono : StrictMono fun y : ℝ => y + Real.sin (2 * Real.pi * y) / 10 :=
  fun a b hab => by
    have h := (abs_le.1 (Real.abs_sin_sub_sin_le (2 * Real.pi * a) (2 * Real.pi * b))).2
    have e : |2 * Real.pi * a - 2 * Real.pi * b| = 2 * Real.pi * (b - a) := by
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith [Real.pi_pos])]
      ring
    rw [e] at h
    have hp := Real.pi_lt_four
    beta_reduce
    nlinarith

/-- **the formula with a small wave fails only the axiom on products**: a table with the power `1/4`
has the value `1/4 + 1/10`, and two of them together have `1/2`.

The result is the four verdicts. -/
theorem waveMetric_verdicts : AxiomContributions waveMetric ∧ ¬ AxiomProduct waveMetric ∧
    AxiomSplitGoals waveMetric ∧ AxiomHalf waveMetric := by
  obtain ⟨hC, hP, hS, hH⟩ := shortList_holds one_pos (X := fun _ _ G M => goalPower 1 G M)
    fun _ _ _ _ _ _ _ => rfl
  obtain ⟨h1, h2⟩ := increasing_keeps hC hS wave_strictMono
  refine ⟨h1, fun H => ?_, h2, fun Ω _ G M hG hM hc => ?_⟩
  · -- a sure goal, and one of capability `2^(1/4) − 1`
    have hc0 : (0 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) - 1 :=
      sub_nonneg.2 (Real.one_le_rpow one_le_two (by norm_num))
    have hc1 : (2 : ℝ) ^ (1 / 4 : ℝ) - 1 ≤ 1 := by
      have := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num : (1 / 4 : ℝ) ≤ 1)
      rw [Real.rpow_one] at this
      linarith
    let G : Goals Unit := tableGoals (fun _ : Bool => 1)
      fun i => if i then 1 else 2 ^ (1 / 4 : ℝ) - 1
    have hG : G.Ok := ⟨fun _ => one_pos, fun (i : Bool) _ => by
      show 0 ≤ (if i then (1 : ℝ) else 2 ^ (1 / 4 : ℝ) - 1) ∧
        (if i then (1 : ℝ) else 2 ^ (1 / 4 : ℝ) - 1) ≤ 1
      cases i
      · exact ⟨hc0, hc1⟩
      · exact ⟨zero_le_one, le_rfl⟩⟩
    have hs : G.HasSure := ⟨true, fun _ => rfl⟩
    have e1 : goalPower 1 G sureUnit = 1 / 4 := by
      rw [goalPower, count_table, Fintype.sum_bool]
      simp only [ite_true, Bool.false_eq_true, ite_false, Real.one_rpow, Real.rpow_one, one_mul,
        add_sub_cancel, div_one]
      exact Real.logb_rpow two_pos (by norm_num)
    have e2 := hP Unit Unit G G sureUnit sureUnit hG hG hs hs sureUnit_ok sureUnit_ok
    have e3 := H Unit Unit G G sureUnit sureUnit hG hG hs hs sureUnit_ok sureUnit_ok
    simp only [waveMetric] at e3
    beta_reduce at e2
    rw [e2, e1, show 2 * Real.pi * (1 / 4 + 1 / 4) = Real.pi by ring,
      show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi, Real.sin_pi_div_two] at e3
    norm_num at e3
  · have e := hH Ω G M hG hM hc
    simp only [waveMetric]
    beta_reduce at e
    rw [e, show 2 * Real.pi * (goalPower 1 G M - 1) = 2 * Real.pi * goalPower 1 G M - 2 * Real.pi
      by ring, Real.sin_sub_two_pi]
    ring

/-- **the formula for `ζ = 2` without the volumes fails only the axiom on divisions by a lot**: two
halves of a sure goal have the count `1/4 + 1/4`.

The result is the four verdicts. -/
theorem flat_verdicts : AxiomContributions (fun _ _ G M => goalPower 2 G.flat M) ∧
    AxiomProduct (fun _ _ G M => goalPower 2 G.flat M) ∧
    ¬ AxiomSplitGoals (fun _ _ G M => goalPower 2 G.flat M) ∧
    AxiomHalf (fun _ _ G M => goalPower 2 G.flat M) := by
  obtain ⟨⟨Φ, ψ, hΦ, h0, hX⟩, hP, -, hH⟩ := shortList_holds two_pos
    (X := fun _ _ G M => goalPower 2 G M) fun _ _ _ _ _ _ _ => rfl
  have ok : ∀ {Ω : Type} {G : Goals Ω}, G.Ok → G.flat.Ok := fun {Ω G} hG =>
    ⟨fun _ => one_pos, hG.2⟩
  refine ⟨⟨Φ, fun _ => ψ 1, hΦ, fun _ _ => h0 1 one_pos, fun Ω _ G M hG hM hc =>
    hX Ω G.flat M (ok hG) hM hc⟩, fun Ω Ω' _ _ G G' M L hG hG' hs hs' hM hL => ?_, fun H => ?_,
    fun Ω _ G M hG hM hc => hH Ω G.flat M (ok hG) hM hc⟩
  · refine Eq.trans ?_ (hP Ω Ω' G.flat G'.flat M L (ok hG) (ok hG') hs hs' hM hL)
    beta_reduce
    rw [goalPower, goalPower]
    refine congrArg (fun x => 1 / 2 * Real.logb 2 x) (Finset.sum_congr rfl fun g _ => ?_)
    show (1 : ℝ) ^ _ * _ = (1 * 1 : ℝ) ^ _ * _
    rw [one_mul]
    rfl
  · have hb : ∀ r : ℝ, sureUnit.best (fun _ => r) = r := Menu.best_const sureUnit_ok
    have h := H Unit (tableGoals (fun _ : Unit => 1) fun _ => 1) (fun _ => 1 / 2) sureUnit
      ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩ sureUnit_ok
      ⟨(), one_pos.trans_eq (hb 1).symm⟩ fun _ => by norm_num
    have e1 : goalCount 2 (tableGoals (fun _ : Unit => 1) fun _ => 1).flat sureUnit = 1 := by
      show ∑ _ : Unit, (1 : ℝ) ^ (1 - 2 : ℝ) * sureUnit.best (fun _ => 1) ^ (2 : ℝ) = 1
      rw [hb]
      simp
    have e2 : goalCount 2 ((tableGoals (fun _ : Unit => 1) fun _ => 1).split
        fun _ => 1 / 2).flat sureUnit = 1 / 2 := by
      show ∑ g : Unit × Bool, (1 : ℝ) ^ (1 - 2 : ℝ) *
        sureUnit.best (fun _ => (if g.2 then 1 / 2 else 1 - 1 / 2) * 1) ^ (2 : ℝ) = 1 / 2
      simp only [hb, Fintype.sum_prod_type, Fintype.sum_bool, Finset.univ_unique,
        Finset.sum_singleton, ite_true, Bool.false_eq_true, ite_false, Real.one_rpow, one_mul,
        mul_one, Real.rpow_two]
      norm_num
    beta_reduce at h
    rw [goalPower, goalPower, e1, e2, one_div (2 : ℝ), Real.logb_inv,
      Real.logb_self_eq_one one_lt_two, Real.logb_one] at h
    norm_num at h

/-- **twice the formula for `ζ = 1` fails only the axiom on the unit.**

The result is the four verdicts. -/
theorem double_verdicts : AxiomContributions (fun _ _ G M => 2 * goalPower 1 G M) ∧
    AxiomProduct (fun _ _ G M => 2 * goalPower 1 G M) ∧
    AxiomSplitGoals (fun _ _ G M => 2 * goalPower 1 G M) ∧
    ¬ AxiomHalf (fun _ _ G M => 2 * goalPower 1 G M) := by
  obtain ⟨hC, hP, hS, hH⟩ := shortList_holds one_pos (X := fun _ _ G M => goalPower 1 G M)
    fun _ _ _ _ _ _ _ => rfl
  obtain ⟨h1, h2⟩ := increasing_keeps hC hS (f := fun y => 2 * y) fun a b hab => by
    beta_reduce
    linarith
  refine ⟨h1, fun Ω Ω' _ _ G G' M L hG hG' hs hs' hM hL => ?_, h2, fun H => ?_⟩
  · have := hP Ω Ω' G G' M L hG hG' hs hs' hM hL
    beta_reduce at this ⊢
    rw [this, mul_add]
  · have hG : (tableGoals (fun _ : Unit => 1) fun _ => 1).Ok :=
      ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
    have hc : (tableGoals (fun _ : Unit => 1) fun _ => 1).Capable sureUnit :=
      ⟨(), one_pos.trans_eq (Menu.best_const sureUnit_ok 1).symm⟩
    have e1 := H Unit _ sureUnit hG sureUnit_ok hc
    have e2 := hH Unit _ sureUnit hG sureUnit_ok hc
    beta_reduce at e1 e2
    rw [e2] at e1
    linarith

/-- **None of the four axioms can be dropped**: for each there is a metric that fails it and meets
the other three.

The result is the conjunction of the four statements. -/
theorem shortList_needed :
    (∃ X, ¬ AxiomContributions X ∧ AxiomProduct X ∧ AxiomSplitGoals X ∧ AxiomHalf X) ∧
      (∃ X, AxiomContributions X ∧ ¬ AxiomProduct X ∧ AxiomSplitGoals X ∧ AxiomHalf X) ∧
      (∃ X, AxiomContributions X ∧ AxiomProduct X ∧ ¬ AxiomSplitGoals X ∧ AxiomHalf X) ∧
      ∃ X, AxiomContributions X ∧ AxiomProduct X ∧ AxiomSplitGoals X ∧ ¬ AxiomHalf X :=
  ⟨⟨_, bestGoalMetric_verdicts⟩, ⟨_, waveMetric_verdicts⟩, ⟨_, flat_verdicts⟩, _, double_verdicts⟩

/-! ### The range `ζ > 1` -/

/-- **every goal replaced by two goals of the same volume that are attained half as well.**

* `Ω`: the outcomes (implicit)
* `G`: the goals

The result is the family of goals. -/
noncomputable def Goals.twoHalves (G : Goals Ω) : Goals Ω where
  Goal := G.Goal × Bool
  vol := fun g => G.vol g.1
  util := fun g ω => 1 / 2 * G.util g.1 ω

/-- **one goal gives more power than two goals that can each be attained half as well**, if each of
the two has the volume of the one.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, the goals `G`, one of which can be attained, and the
menu `M`; all goals are replaced at once. The result is a proposition. -/
def AxiomSureBetter (X : GoalMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω)
  (M : Menu Ω), G.Ok → M.Ok → G.Capable M → X Ω G.twoHalves M < X Ω G M

/-- **the formula of the note meets `AxiomSureBetter` exactly if `ζ > 1`.** In the proof: the power
falls by `(ζ − 1)/ζ` bits.

* `hζ`: `0 < ζ`
* `h`: `∀ (Ω : Type) [inst : Fintype Ω] (G : Pool.Goals Ω) (M : Pool.Menu Ω), G.Ok → M.Ok →
  G.Capable M → X Ω G M = Pool.goalPower ζ G M`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `X`: the metric (implicit), with `h`: it agrees with `goalPower ζ`

The result is the equivalence. -/
theorem sureBetter_iff {ζ : ℝ} (hζ : 0 < ζ) {X : GoalMetric}
    (h : ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → M.Ok → G.Capable M →
      X Ω G M = goalPower ζ G M) : AxiomSureBetter X ↔ 1 < ζ := by
  have key : ∀ {Ω : Type} [Fintype Ω] {G : Goals Ω} {M : Menu Ω}, G.Ok → M.Ok → G.Capable M →
      X Ω G.twoHalves M = X Ω G M - (ζ - 1) / ζ := fun {Ω _ G M} hG hM hc => by
    have hG' : G.twoHalves.Ok := ⟨fun g => hG.1 g.1, fun g ω =>
      ⟨mul_nonneg (by norm_num) (hG.2 g.1 ω).1,
        mul_at_most_one (by norm_num) (hG.2 g.1 ω).1 (hG.2 g.1 ω).2⟩⟩
    have hc' : G.twoHalves.Capable M := by
      obtain ⟨g, hg⟩ := hc
      refine ⟨(g, true), ?_⟩
      show 0 < M.best fun ω => 1 / 2 * G.util g ω
      rw [Menu.best_smul M (by norm_num)]
      exact mul_pos (by norm_num) hg
    have cnt : goalCount ζ G.twoHalves M = 2 * goalCount ζ G.half M := by
      show ∑ g : G.Goal × Bool, G.vol g.1 ^ (1 - ζ) *
        M.best (fun ω => 1 / 2 * G.util g.1 ω) ^ ζ = 2 * ∑ g : G.Goal, G.vol g ^ (1 - ζ) *
          M.best (fun ω => 1 / 2 * G.util g ω) ^ ζ
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [Fintype.sum_bool, two_mul]
    rw [h _ _ _ hG' hM hc', h _ _ _ hG hM hc, goalPower, goalPower, cnt, count_half ζ hG hM,
      Real.logb_mul two_ne_zero (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (goalCount_pos_of_capable ζ hG hM hc)).ne',
      Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne'
        (goalCount_pos_of_capable ζ hG hM hc).ne', Real.logb_rpow_eq_mul_logb_of_pos (by norm_num),
      one_div 2, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
    field_simp
    ring
  constructor
  · intro H
    have hG : (tableGoals (fun _ : Unit => 1) fun _ => 1).Ok :=
      ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩
    have hc : (tableGoals (fun _ : Unit => 1) fun _ => 1).Capable sureUnit :=
      ⟨(), one_pos.trans_eq (Menu.best_const sureUnit_ok 1).symm⟩
    have h1 := H Unit _ sureUnit hG sureUnit_ok hc
    rw [key hG sureUnit_ok hc] at h1
    have h2 : 0 < (ζ - 1) / ζ := by linarith
    have := (div_pos_iff_of_pos_right hζ).1 h2
    linarith
  · intro h1 Ω _ G M hG hM hc
    rw [key hG hM hc]
    have := div_pos (sub_pos.2 h1) hζ
    linarith

/-- **Five axioms single out the formula with `ζ > 1`**, the range of the published note.

* `X`: the metric (implicit)

The result is the equivalence. -/
theorem shortList_above_one {X : GoalMetric} :
    (AxiomContributions X ∧ AxiomProduct X ∧ AxiomSplitGoals X ∧ AxiomHalf X ∧
      AxiomSureBetter X) ↔ ∃! ζ : ℝ, 1 < ζ ∧ ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω),
        G.Ok → M.Ok → G.Capable M → X Ω G M = goalPower ζ G M := by
  constructor
  · rintro ⟨hC, hP, hS, hH, hB⟩
    obtain ⟨ζ, ⟨hζ, h⟩, hu⟩ := shortList_iff.1 ⟨hC, hP, hS, hH⟩
    exact ⟨ζ, ⟨(sureBetter_iff hζ h).1 hB, h⟩, fun ζ' h' => hu ζ' ⟨one_pos.trans h'.1, h'.2⟩⟩
  · rintro ⟨ζ, ⟨hζ, h⟩, -⟩
    have hz := one_pos.trans hζ
    obtain ⟨hC, hP, hS, hH⟩ := shortList_holds hz h
    exact ⟨hC, hP, hS, hH, (sureBetter_iff hz h).2 hζ⟩

/-! ### Several rounds -/

/-- **the recursion of the note follows from the four axioms**, if a game of several rounds is read
as the choice of a plan, with the itineraries as goals: the metric is then the one of the note, for
exactly one `ζ > 0`, every discount rate and every game.

* `hX`: `Pool.AxiomContributions X ∧ Pool.AxiomProduct X ∧ Pool.AxiomSplitGoals X ∧ Pool.AxiomHalf
  X`
* `X`: the metric (implicit), with `hX`: it meets the four axioms

The result is the exponent with the equation. -/
theorem shortList_rounds {X : GoalMetric} (hX : AxiomContributions X ∧ AxiomProduct X ∧
    AxiomSplitGoals X ∧ AxiomHalf X) : ∃! ζ : ℝ, 0 < ζ ∧ ∀ (r : ℝ) (T : Tree), 0 ≤ r → T.Ok →
      X T.Play (T.itins r) T.menu = T.power ζ r := by
  obtain ⟨ζ, ⟨hζ, h⟩, -⟩ := shortList_iff.1 hX
  have key : ∀ (r : ℝ) (T : Tree), 0 ≤ r → T.Ok →
      X T.Play (T.itins r) T.menu = T.power ζ r := fun r T hr hT => by
    have hM := Tree.ok_menu hT
    rw [h _ _ _ (Tree.ok_itins hr hT) hM (capable_of_stays hM (options_stays_itins r T)),
      Tree.power_eq_goalPower ζ hr hT]
  refine ⟨ζ, ⟨hζ, key⟩, fun ζ' h' => ?_⟩
  -- one round with one sure waypoint of volume 1 that is reached at once: the power is `1/ζ`
  let T : Tree := .round Unit sureUnit (fun _ => 1) (fun _ => 0) fun _ => .stop
  have hT : T.Ok := ⟨sureUnit_ok, fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩
  have val : ∀ z : ℝ, T.power z 0 = 1 / z := fun z => by
    have e : T.count z 0 = 2 := by
      show 1 + ∑ y : Unit, (1 : ℝ) ^ (1 - z) * (expFactor 0 0 * sureUnit.reach y) ^ z * 1 = 2
      rw [Finset.univ_unique, Finset.sum_singleton, reach_eq_one sureUnit_ok ⟨(), rfl⟩, expFactor,
        zero_mul, neg_zero, Real.exp_zero, one_mul, Real.one_rpow, Real.one_rpow]
      norm_num
    rw [Tree.power, e, Real.logb_self_eq_one one_lt_two, mul_one]
  have e := (h'.2 0 T le_rfl hT).symm.trans (key 0 T le_rfl hT)
  rw [val, val] at e
  exact inv_injective (by simpa using e)

end SafeAgents.Pool
