import Trial.AxiomPool.ChannelsLoss

/-!
# The pool of axioms without goals: numbers of outcomes and of options (trial, for review)

| Axiom | the note's metric, for `ζ > 0` | another version |
|---|---|---|
| `AxiomSureNumber` | holds | fails for the number of options |
| `AxiomReachCeiling` | holds | fails for the number of options |
| `AxiomOptionCeiling` | holds exactly for `ζ ≥ 1` | fails for the number of reachable outcomes |
| `AxiomApart` | holds | fails for the chance of the surest outcome |
| `AxiomToggle` | holds, with the amount `1/ζ` | fails for the chance of the surest goal |
| `AxiomToggleJoint` | fails | |
| `AxiomSeparable`, `AxiomProfile` | holds | fails for the number of options |

* `AxiomSureNumber`: **if nothing is random, power tells the number of outcomes that the person can
  choose.** The reading: it is one strictly increasing function of this number, for outcomes of
  volume 1 that come at once. For the note's metric it is `(1/ζ) log₂ (1 + n)`: to stay is a goal
  too. So the reading with `log₂ n` itself fails: one sure outcome has the power `1/ζ`
  (`note_sureUnit`).
* `AxiomReachCeiling`, `AxiomOptionCeiling`: **chance creates no power.** Power is at most that of a
  choice among as many sure outcomes as there are outcomes within reach, and as there are options.
* `AxiomApart`: **the powers of two separate sets of options add up**, if the person chooses one
  option of either and no outcome is in common. The reading: they add up on one fixed scale; for the
  note's metric this is the count above 1, `2^(ζ X) − 1`.
* `AxiomToggle`: **a free binary choice, beside all other things, adds a fixed amount of power.**
  The reading: the goals of the pair are the pairs of goals, and the switch has the two goals "on"
  and "off". In `AxiomToggleJoint` the outcomes of the pair are the waypoints: then the count above
  1 doubles, which is no fixed amount in bits.
* `AxiomSeparable`: **power is an increasing function of a sum of contributions of the single
  outcomes**, each of which reads the volume and the greatest discounted chance of its outcome.
  `AxiomProfile`, which follows: **power depends only on how surely each outcome can be reached.**

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `optionMetric`, `surestMetric`, `Menu.Certain`, `Menu.apart`, `Goals.times`, `onOff`, the
axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-! ### Two other metrics, and two copies of one option -/

/-- **the metric that counts the options**: `log₂` of their number. -/
noncomputable def optionMetric : MenuMetric := fun _ _ _ _ M => Real.logb 2 (Fintype.card M.Opt)

/-- **the chance of the surest outcome**, as a metric. -/
noncomputable def surestMetric : MenuMetric := fun _ _ _ _ M => ⨆ y, M.reach y

/-- the menu of two copies of one option: both lead to the only outcome. -/
noncomputable def twoCopies : Menu Unit := acts fun (_ : Bool) _ => 1

/-- the two options and the only outcome: a menu, whose outcome is reached for sure.

The result is the pair of the two properties. -/
theorem twoCopies_ok : twoCopies.Ok ∧ ∀ y, twoCopies.reach y = 1 := by
  have h : twoCopies.Ok := fun _ => ⟨fun _ => zero_le_one, by
    show ∑ _ : Unit, (1 : ℝ) = 1
    simp⟩
  exact ⟨h, fun _ => reach_eq_one h ⟨true, rfl⟩⟩

/-- the number of options in the two menus that have one outcome.

* `w`, `t`: volumes and discount factors, which this metric does not read

The result is the pair of equations. -/
theorem optionMetric_unit (w t : Unit → ℝ) :
    optionMetric Unit w t sureUnit = 0 ∧ optionMetric Unit w t twoCopies = 1 := by
  constructor
  · show Real.logb 2 (Fintype.card Unit) = 0
    simp
  · show Real.logb 2 (Fintype.card Bool) = 1
    simp

/-- **one sure outcome has the power `1/ζ` in the note's metric**: to stay and to go there are two
goals.

* `ζ`: the exponent

The result is the equation. -/
theorem note_sureUnit (ζ : ℝ) : noteMenu ζ (fun _ => 1) (fun _ => 1) sureUnit = 1 / ζ := by
  show 1 / ζ * Real.logb 2 _ = _
  rw [count_even ζ sureUnit_ok (x := 1) fun _ => reach_eq_one sureUnit_ok ⟨(), rfl⟩, Real.one_rpow,
    Fintype.card_unit]
  norm_num

/-! ### Sure outcomes, and ceilings -/

/-- **nothing is random**: each option leads to one outcome for sure.

* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu

The result is a proposition. -/
def Menu.Certain (M : Menu Ω) : Prop := ∀ i, ∃ y, M.law i y = 1

/-- **if nothing is random, power tells the number of outcomes that the person can choose.** The
reading: it is one strictly increasing function of this number, for outcomes of volume 1 that come
at once.

* `X`: the metric

The axiom asks for the function `φ`, and quantifies over the outcomes `Ω` and the menu `M` without
chance. The result is a proposition. -/
def AxiomSureNumber (X : MenuMetric) : Prop := ∃ φ : ℕ → ℝ, StrictMono φ ∧
  ∀ (Ω : Type) [Fintype Ω] (M : Menu Ω), M.Ok → M.Certain →
    X Ω (fun _ => 1) (fun _ => 1) M = φ M.reachable.card

/-- **power is at most that of a choice among as many sure outcomes as there are outcomes within
reach.** The outcomes have volume 1.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their discount factors `t`, the menu `M`, and the set
`B` of sure outcomes, at least as many as those within reach. The result is a proposition. -/
def AxiomReachCeiling (X : MenuMetric) : Prop := ∀ (Ω B : Type) [Fintype Ω] [Fintype B] [Nonempty B]
  (t : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → M.reachable.card ≤ Fintype.card B →
    X Ω (fun _ => 1) t M ≤ X B (fun _ => 1) (fun _ => 1) (pickOne B)

/-- **power is at most that of a choice among as many sure outcomes as there are options**: chance
creates no power. The outcomes have at least the volume 1.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `w` and discount factors `t`, the menu
`M`, and the set `B` of sure outcomes, at least as many as the options. The result is a proposition.
-/
def AxiomOptionCeiling (X : MenuMetric) : Prop := ∀ (Ω B : Type) [Fintype Ω] [Fintype B]
  [Nonempty B] (w t : Ω → ℝ) (M : Menu Ω), (∀ y, 1 ≤ w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok →
    Fintype.card M.Opt ≤ Fintype.card B → X Ω w t M ≤ X B (fun _ => 1) (fun _ => 1) (pickOne B)

open Classical in
/-- the number of outcomes within reach, as a sum.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu

The result is the equation. -/
theorem sum_reachable {Ω : Type} [Fintype Ω] (M : Menu Ω) :
    ∑ y, (if 0 < M.reach y then (1 : ℝ) else 0) = M.reachable.card := by
  rw [Finset.sum_boole]
  rfl

/-- **without chance the note's metric is `(1/ζ) log₂ (1 + n)`**, where `n` is the number of
outcomes within reach, for outcomes of volume 1 that come at once.

* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hM`, `hc`: `0 < ζ`; `M.Ok`; `M.Certain`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: its options are probability laws, `hc`: each fixes the
  outcome

The result is the equation. -/
theorem note_sureNumber_eq {ζ : ℝ} (hζ : 0 < ζ) {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok)
    (hc : M.Certain) : noteMetric ζ Ω (fun _ => 1) (fun _ => 1) M =
      1 / ζ * Real.logb 2 (1 + M.reachable.card) := by
  classical
  show 1 / ζ * Real.logb 2 _ = 1 / ζ * Real.logb 2 (1 + (M.reachable.card : ℝ))
  rw [goalCount_step ζ _ (fun _ => zero_le_one) hM, ← sum_reachable M]
  congr 3
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Real.one_rpow, one_mul, one_mul]
  have hr : M.reach y = 0 ∨ M.reach y = 1 := by
    obtain ⟨i, hi⟩ := M.exists_reach y
    obtain ⟨x, hx⟩ := hc i
    by_cases hxy : x = y
    · exact Or.inr (by rw [hi, ← hxy, hx])
    · left
      rw [hi]
      have := Finset.sum_erase_add _ (M.law i) (Finset.mem_univ x)
      rw [(hM i).2, hx] at this
      have h0 : ∑ z ∈ Finset.univ.erase x, M.law i z = 0 := by linarith
      exact (Finset.sum_eq_zero_iff_of_nonneg fun z _ => (hM i).1 z).1 h0 y
        (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩)
  rcases hr with h | h
  · rw [h, Real.zero_rpow hζ.ne']
    simp
  · rw [h, Real.one_rpow]
    simp

/-- **the note's metric tells the number of sure outcomes** (`note_sureNumber_eq`), **and has the
ceiling of the outcomes within reach**, for every positive `ζ`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of the two axioms. -/
theorem note_sureNumber {ζ : ℝ} (hζ : 0 < ζ) :
    AxiomSureNumber (noteMetric ζ) ∧ AxiomReachCeiling (noteMetric ζ) := by
  classical
  have h1 : ∀ {Ω : Type} [Fintype Ω] (y : Ω), (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  constructor
  · refine ⟨fun n => 1 / ζ * Real.logb 2 (1 + n), fun a b h => ?_,
      fun Ω _ M hM hc => note_sureNumber_eq hζ hM hc⟩
    exact mul_lt_mul_of_pos_left ((Real.logb_lt_logb_iff one_lt_two (by positivity)
      (by positivity)).2 (by gcongr)) (by positivity)
  · intro Ω B _ _ _ t M ht hM hB
    refine (channels_le_iff hζ h1 (fun y => (ht y).1.le) h1 h1 hM (pickOne_ok B).1).2 ?_
    rw [goalCount_step ζ _ (fun y => (ht y).1.le) hM, count_pickOne]
    refine add_le_add le_rfl (le_trans ?_ (Nat.cast_le.2 hB))
    rw [← sum_reachable M]
    refine Finset.sum_le_sum fun y _ => ?_
    have hr := Menu.reach_nonneg hM y
    rw [Real.one_rpow, one_mul]
    split_ifs with h
    · exact Real.rpow_le_one (mul_nonneg (ht y).1.le hr)
        ((mul_le_of_le_one_left hr (ht y).2).trans (Menu.reach_le_one hM y)) hζ.le
    · rw [le_antisymm (not_lt.1 h) hr, mul_zero, Real.zero_rpow hζ.ne']

/-- **power is at most that of as many sure outcomes as there are options, exactly if `ζ ≥ 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem optionCeiling_iff {ζ : ℝ} (hζ : 0 < ζ) : AxiomOptionCeiling (noteMetric ζ) ↔ 1 ≤ ζ := by
  constructor
  · intro H
    have h := H Bool Unit (fun _ => 1) (fun _ => 1) coinMenu (fun _ => le_rfl)
      (fun _ => ⟨one_pos, le_rfl⟩) coinMenu_ok le_rfl
    refine (coin_sure_iff hζ).1.1 (h.trans (le_of_eq ?_))
    show 1 / ζ * Real.logb 2 _ = 1 / ζ * Real.logb 2 _
    rw [count_pickOne, (count_luck hζ).1, Fintype.card_unit]
    norm_num
  · intro h Ω B _ _ _ w t M hw ht hM hB
    have hw0 : ∀ y, 0 < w y := fun y => zero_lt_one.trans_le (hw y)
    refine (channels_le_iff hζ (fun y => (hw0 y).le) (fun y => (ht y).1.le) (fun _ => zero_le_one)
      (fun _ => zero_le_one) hM (pickOne_ok B).1).2 ?_
    rw [goalCount_step ζ _ (fun y => (ht y).1.le) hM, count_pickOne]
    refine add_le_add le_rfl (le_trans ?_ (Nat.cast_le.2 hB))
    calc ∑ y, w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ ≤ ∑ y, ∑ i, M.law i y := by
          refine Finset.sum_le_sum fun y _ => ?_
          have hr := Menu.reach_nonneg hM y
          have h0 := mul_nonneg (ht y).1.le hr
          have h2 : t y * M.reach y ≤ M.reach y := mul_le_of_le_one_left hr (ht y).2
          have h3 := Real.rpow_le_rpow_of_exponent_ge' h0 (h2.trans (Menu.reach_le_one hM y))
            zero_le_one h
          rw [Real.rpow_one] at h3
          obtain ⟨i, hi⟩ := M.exists_reach y
          calc _ ≤ 1 * (t y * M.reach y) ^ ζ := mul_le_mul_of_nonneg_right
                (Real.rpow_le_one_of_one_le_of_nonpos (hw y) (by linarith)) (Real.rpow_nonneg h0 _)
            _ ≤ M.law i y := by rw [one_mul, ← hi]; exact h3.trans h2
            _ ≤ _ := Finset.single_le_sum (f := fun i => M.law i y) (fun j _ => (hM j).1 y)
                (Finset.mem_univ i)
      _ = Fintype.card M.Opt := by
          rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => (hM i).2]
          simp

/-- **other metrics**: the number of options reads copies of an option, so it fails the first two
axioms; the number of reachable outcomes counts what chance spreads, so it fails the third.

The result is the triple of the negations. -/
theorem numbers_fail : ¬ AxiomSureNumber optionMetric ∧ ¬ AxiomReachCeiling optionMetric ∧
    ¬ AxiomOptionCeiling reachMetric := by
  classical
  refine ⟨fun ⟨φ, _, H⟩ => ?_, fun H => ?_, fun H => ?_⟩
  · have h1 := H Unit sureUnit sureUnit_ok fun _ => ⟨(), rfl⟩
    have h2 := H Unit twoCopies twoCopies_ok.1 fun _ => ⟨(), rfl⟩
    have e : sureUnit.reachable = twoCopies.reachable := by
      ext y
      simp only [Menu.reachable, Finset.mem_filter_univ, twoCopies_ok.2,
        reach_eq_one sureUnit_ok ⟨(), rfl⟩]
    rw [(optionMetric_unit _ _).1, e] at h1
    rw [(optionMetric_unit _ _).2, ← h1] at h2
    exact one_ne_zero h2
  · have h := H Unit Unit (fun _ => 1) twoCopies (fun _ => ⟨one_pos, le_rfl⟩) twoCopies_ok.1
      (by simpa using Finset.card_le_univ twoCopies.reachable)
    rw [(optionMetric_unit _ _).2] at h
    have : optionMetric Unit (fun _ => 1) (fun _ => 1) (pickOne Unit) = 0 := by
      show Real.logb 2 (Fintype.card Unit) = 0
      simp
    rw [this] at h
    exact absurd h (by norm_num)
  · have h := H Bool Unit (fun _ => 1) (fun _ => 1) coinMenu (fun _ => le_rfl)
      (fun _ => ⟨one_pos, le_rfl⟩) coinMenu_ok le_rfl
    rw [(reachMetric_coin_sure _ _).1] at h
    have h2 : (pickOne Unit).reachable.card ≤ 1 := by
      simpa using Finset.card_le_univ (pickOne Unit).reachable
    have : reachMetric Unit (fun _ => 1) (fun _ => 1) (pickOne Unit) ≤ 0 := by
      show Real.logb 2 (pickOne Unit).reachable.card ≤ 0
      interval_cases (pickOne Unit).reachable.card <;> simp
    linarith

/-! ### Separate sets of options -/

/-- **two menus without a common outcome, of which the person takes one option.**

* `Ω`, `Ω'`: the outcomes of the first and of the second menu, finitely many (implicit)
* `M`, `L`: the menus

The result is a menu on the outcomes of both. -/
noncomputable def Menu.apart (M : Menu Ω) (L : Menu Ω') : Menu (Ω ⊕ Ω') where
  Opt := M.Opt ⊕ L.Opt
  law := Sum.elim (fun i => Sum.elim (M.law i) fun _ => 0) fun j => Sum.elim (fun _ => 0) (L.law j)

/-- the two menus together are a menu, and reach what each of them reaches.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hM`, `hL`: `M.Ok`; `L.Ok`
* `Ω`, `Ω'`: the outcomes of the first and of the second menu, finitely many (implicit)
* `M`, `L`: the menus, with `hM`, `hL`: their laws are probability laws

The result is the triple of the properties. -/
theorem apart_ok {M : Menu Ω} {L : Menu Ω'} (hM : M.Ok) (hL : L.Ok) : (M.apart L).Ok ∧
    (∀ y, (M.apart L).reach (Sum.inl y) = M.reach y) ∧
      ∀ z, (M.apart L).reach (Sum.inr z) = L.reach z := by
  refine ⟨fun i => ?_, fun y => le_antisymm (Menu.reach_le fun i => ?_) ?_, fun z =>
    le_antisymm (Menu.reach_le fun i => ?_) ?_⟩
  · rcases i with i | j
    · exact ⟨fun y => by rcases y with y | z; exacts [(hM i).1 y, le_rfl], by
        rw [Fintype.sum_sum_type]
        show ∑ y, M.law i y + ∑ _ : Ω', (0 : ℝ) = 1
        rw [(hM i).2, Finset.sum_const_zero, add_zero]⟩
    · exact ⟨fun y => by rcases y with y | z; exacts [le_rfl, (hL j).1 z], by
        rw [Fintype.sum_sum_type]
        show ∑ _ : Ω, (0 : ℝ) + ∑ z, L.law j z = 1
        rw [(hL j).2, Finset.sum_const_zero, zero_add]⟩
  · rcases i with i | j
    exacts [M.le_reach y i, Menu.reach_nonneg hM y]
  · obtain ⟨i, hi⟩ := M.exists_reach y
    rw [hi]
    exact (M.apart L).le_reach (Sum.inl y) (Sum.inl i)
  · rcases i with i | j
    exacts [Menu.reach_nonneg hL z, L.le_reach z j]
  · obtain ⟨j, hj⟩ := L.exists_reach z
    rw [hj]
    exact (M.apart L).le_reach (Sum.inr z) (Sum.inr j)

/-- **the powers of two separate sets of options add up.** The reading: on one strictly increasing
scale.

* `X`: the metric

The axiom asks for the scale `φ`, and quantifies over the outcomes `Ω`, `Ω'` of the two menus `M`,
`L`, their volumes `w`, `w'` and discount factors `t`, `t'`. The result is a proposition. -/
def AxiomApart (X : MenuMetric) : Prop := ∃ φ : ℝ → ℝ, StrictMono φ ∧ ∀ (Ω Ω' : Type) [Fintype Ω]
  [Fintype Ω'] (w t : Ω → ℝ) (w' t' : Ω' → ℝ) (M : Menu Ω) (L : Menu Ω'), (∀ y, 0 < w y) →
    (∀ y, 0 < t y ∧ t y ≤ 1) → (∀ z, 0 < w' z) → (∀ z, 0 < t' z ∧ t' z ≤ 1) → M.Ok → L.Ok →
      φ (X (Ω ⊕ Ω') (Sum.elim w w') (Sum.elim t t') (M.apart L)) = φ (X Ω w t M) + φ (X Ω' w' t' L)

/-- **in the note's metric the counts above 1 of separate sets of options add up**, for every
positive `ζ`; the chance of the surest outcome adds up on no scale.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of the two verdicts. -/
theorem apart_verdicts {ζ : ℝ} (hζ : 0 < ζ) :
    AxiomApart (noteMetric ζ) ∧ ¬ AxiomApart surestMetric := by
  constructor
  · refine ⟨fun x => 2 ^ (ζ * x) - 1, fun a b h => sub_lt_sub_right (scale_strict hζ h) 1, ?_⟩
    intro Ω Ω' _ _ w t w' t' M L hw ht hw' ht' hM hL
    obtain ⟨ho, h1, h2⟩ := apart_ok hM hL
    have hs : ∀ y, 0 ≤ Sum.elim t t' y := fun y => by
      rcases y with y | z
      exacts [(ht y).1.le, (ht' z).1.le]
    show (2 : ℝ) ^ (ζ * noteMenu ζ _ _ _) - 1
      = 2 ^ (ζ * noteMenu ζ _ _ _) - 1 + (2 ^ (ζ * noteMenu ζ _ _ _) - 1)
    rw [scale_note hζ (fun y => by rcases y with y | z; exacts [(hw y).le, (hw' z).le]) hs ho,
      scale_note hζ (fun y => (hw y).le) (fun y => (ht y).1.le) hM,
      scale_note hζ (fun y => (hw' y).le) (fun y => (ht' y).1.le) hL, goalCount_step ζ _ hs ho,
      goalCount_step ζ _ (fun y => (ht y).1.le) hM, goalCount_step ζ _ (fun y => (ht' y).1.le) hL,
      Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, h1, h2]
    ring
  · rintro ⟨φ, hφ, H⟩
    have key : ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (M : Menu Ω) (x : ℝ), M.Ok →
        (∀ y, M.reach y = x) → φ x = 0 := fun Ω _ _ M x hM hx => by
      have h := H Ω Ω (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) M M (fun _ => one_pos)
        (fun _ => ⟨one_pos, le_rfl⟩) (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) hM hM
      obtain ⟨-, h1, h2⟩ := apart_ok hM hM
      have e1 : (M.apart M).reach = fun _ => x := by
        funext y
        rcases y with y | y
        exacts [(h1 y).trans (hx y), (h2 y).trans (hx y)]
      have e2 : M.reach = fun _ => x := funext hx
      unfold surestMetric at h
      rw [e1, e2, ciSup_const, ciSup_const] at h
      linarith
    have a := key Bool coinMenu (1 / 2) coinMenu_ok fun y =>
      le_antisymm (Menu.reach_le fun _ => le_rfl) (coinMenu.le_reach y ())
    have b := key Unit sureUnit 1 sureUnit_ok fun _ => reach_eq_one sureUnit_ok ⟨(), rfl⟩
    exact absurd (hφ (show (1 / 2 : ℝ) < 1 by norm_num)) (by rw [a, b]; exact lt_irrefl _)

/-! ### A free binary choice -/

/-- **the pairs of goals of two families**: a pair is attained as far as both are.

* `Ω`, `Ω'`: the outcomes that the goals of the first and of the second family read, finitely many
  (implicit)
* `G`, `H`: the families

The result is a family for the pairs of outcomes; volumes and degrees are multiplied. -/
def Goals.times (G : Goals Ω) (H : Goals Ω') : Goals (Ω × Ω') where
  Goal := G.Goal × H.Goal
  vol := fun g => G.vol g.1 * H.vol g.2
  util := fun g ω => G.util g.1 ω.1 * H.util g.2 ω.2

/-- **the count of the pairs of goals is the product of the counts.**

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hG`, `hH`, `hM`, `hL`: `G.Ok`; `H.Ok`; `M.Ok`; `L.Ok`
* `Ω`, `Ω'`: the outcomes of the first and of the second menu, finitely many (implicit)
* `ζ`: the exponent
* `G`, `H`: the families of goals, with `hG`, `hH`: volumes positive, degrees between 0 and 1
* `M`, `L`: the menus, with `hM`, `hL`: their laws are probability laws

The result is the equation. -/
theorem count_times (ζ : ℝ) {G : Goals Ω} (hG : G.Ok) {H : Goals Ω'} (hH : H.Ok) {M : Menu Ω}
    (hM : M.Ok) {L : Menu Ω'} (hL : L.Ok) :
    goalCount ζ (G.times H) (M.prod L) = goalCount ζ G M * goalCount ζ H L := by
  unfold goalCount
  rw [Finset.sum_mul_sum]
  refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun g _ =>
    Finset.sum_congr rfl fun h _ => ?_)
  show (G.vol g * H.vol h) ^ (1 - ζ)
    * (M.prod L).best (fun ω => G.util g ω.1 * H.util h ω.2) ^ ζ = _
  rw [Menu.best_prod hM hL (fun ω => (hG.2 g ω).1) (fun ω => (hH.2 h ω).1),
    Real.mul_rpow (hG.1 g).le (hH.1 h).le, Real.mul_rpow
      (Menu.best_nonneg hM fun ω => (hG.2 g ω).1) (Menu.best_nonneg hL fun ω => (hH.2 h ω).1)]
  ring

/-- **the two goals of a switch**: that it is on, and that it is off, each of volume 1. -/
noncomputable def onOff : Goals Bool where
  Goal := Bool
  vol := fun _ => 1
  util := fun g ω => if ω = g then 1 else 0

/-- **a free binary choice, beside all other things, adds a fixed amount of power**, the same
whatever the person can do and wants otherwise. The reading: the goals of the pair are the pairs of
goals, and the switch has the two goals "on" and "off".

* `X`: the power for each family of goals and each menu

The axiom asks for the amount `c`, and quantifies over the outcomes `Ω`, the goals `G` (one of them
is attained in any case: to stay), and the menu `M`. The result is a proposition. -/
def AxiomToggle (X : ∀ (Ω : Type) [Fintype Ω], Goals Ω → Menu Ω → ℝ) : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ (Ω : Type) [Fintype Ω] (G : Goals Ω) (M : Menu Ω), G.Ok → G.HasSure → M.Ok →
    X (Ω × Bool) (G.times onOff) (M.prod (pickOne Bool)) = X Ω G M + c

/-- the reading in which the outcomes of the pair are the waypoints, with the volumes and the times
that they have without the switch.

* `X`: the metric

The axiom asks for the amount `c`, and quantifies over the outcomes `Ω`, their volumes `w` and
discount factors `t`, and the menu `M`. The result is a proposition. -/
def AxiomToggleJoint (X : MenuMetric) : Prop := ∃ c : ℝ, ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ)
  (M : Menu Ω), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok →
    X (Ω × Bool) (fun y => w y.1) (fun y => t y.1) (M.prod (pickOne Bool)) = X Ω w t M + c

/-- the two goals of the switch are proper, and each is attained for sure by some option.

The result is the pair of the two facts. -/
theorem onOff_facts : onOff.Ok ∧ ∀ g : Bool, (pickOne Bool).best (onOff.util g) = 1 := by
  refine ⟨⟨fun _ => one_pos, fun (g : Bool) ω => ?_⟩, fun g => ?_⟩
  · show (0 : ℝ) ≤ (if ω = g then 1 else 0) ∧ (if ω = g then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  · have := (pickOne Bool).best_point zero_le_one g
    rw [(pickOne_ok Bool).2, one_mul] at this
    rw [← this]
    rfl

/-- **a free binary choice adds the amount `1/ζ` to the note's metric**, for all goals, if the goals
of the pair are the pairs of goals.

* `[Fintype Ω]`: `Ω` is finite
* `hG`, `hs`, `hM`: `G.Ok`; `G.HasSure`; `M.Ok`
* `ζ`: the exponent
* `Ω`: the outcomes, finitely many (implicit)
* `G`: the goals (implicit), with `hG`: proper, `hs`: one of them is attained in any case
* `M`: the menu (implicit), with `hM`: its options are probability laws

The result is the equation. -/
theorem note_toggle_eq (ζ : ℝ) {Ω : Type} [Fintype Ω] {G : Goals Ω} {M : Menu Ω}
    (hG : G.Ok) (hs : G.HasSure) (hM : M.Ok) :
    goalPower ζ (G.times onOff) (M.prod (pickOne Bool)) = goalPower ζ G M + 1 / ζ := by
  obtain ⟨ho, hb⟩ := onOff_facts
  have e : goalCount ζ onOff (pickOne Bool) = 2 := by
    show ∑ g : Bool, (1 : ℝ) ^ (1 - ζ) * (pickOne Bool).best (onOff.util g) ^ ζ = 2
    simp only [hb, Real.one_rpow, mul_one]
    norm_num
  show 1 / ζ * Real.logb 2 (goalCount ζ (G.times onOff) (M.prod (pickOne Bool)))
    = 1 / ζ * Real.logb 2 (goalCount ζ G M) + 1 / ζ
  rw [count_times ζ hG ho hM (pickOne_ok Bool).1, e,
    Real.logb_mul (goalCount_pos ζ hG hs hM).ne' two_ne_zero, Real.logb_self_eq_one one_lt_two]
  ring

/-- **a free binary choice adds a fixed amount to the note's metric** (`1/ζ`, `note_toggle_eq`), for
every positive `ζ` and all goals, if the goals of the pair are the pairs of goals; the chance of the
surest goal stays the same.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of the two verdicts. -/
theorem toggle_verdicts {ζ : ℝ} (hζ : 0 < ζ) : AxiomToggle (fun _ _ G M => goalPower ζ G M) ∧
    ¬ AxiomToggle fun _ _ G M => ⨆ g, M.best (G.util g) := by
  obtain ⟨ho, hb⟩ := onOff_facts
  constructor
  · exact ⟨1 / ζ, by positivity, fun Ω _ G M hG hs hM => note_toggle_eq ζ hG hs hM⟩
  · rintro ⟨c, hc, H⟩
    have h := H Unit { Goal := Unit, vol := fun _ => 1, util := fun _ _ => 1 } sureUnit
      ⟨fun _ => one_pos, fun _ _ => ⟨zero_le_one, le_rfl⟩⟩ ⟨(), fun _ => rfl⟩ sureUnit_ok
    set G : Goals Unit := { Goal := Unit, vol := fun _ => 1, util := fun _ _ => 1 }
    have e1 : ∀ g : Unit × Bool,
        (sureUnit.prod (pickOne Bool)).best ((G.times onOff).util g) = 1 := fun g => by
      refine (Menu.best_prod sureUnit_ok (pickOne_ok Bool).1 (u := fun _ => 1)
        (v := onOff.util g.2) (fun _ => zero_le_one) fun ω => (ho.2 g.2 ω).1).trans ?_
      rw [Menu.best_const sureUnit_ok, hb, one_mul]
    have e2 : (⨆ _ : Unit, sureUnit.best fun _ => 1) = 1 := by
      rw [ciSup_const, Menu.best_const sureUnit_ok]
    have e3 : (⨆ g : Unit × Bool,
        (sureUnit.prod (pickOne Bool)).best ((G.times onOff).util g)) = 1 := by
      rw [iSup_congr e1, ciSup_const]
    exact hc.ne' (by linarith [e3.symm.trans (h.trans (congrArg (· + c) e2))])

/-- **with the outcomes of the pair as waypoints no fixed amount is added**, for no positive `ζ`:
the count of one sure outcome goes from 2 to 3, that of a binary choice from 3 to 5.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the negation of the axiom. -/
theorem not_note_toggleJoint {ζ : ℝ} (hζ : 0 < ζ) : ¬ AxiomToggleJoint (noteMetric ζ) := by
  rintro ⟨c, H⟩
  have hl : ∀ (B : Type) [Fintype B] [Nonempty B] (b : B), (pickOne B).law b b = 1 :=
    fun B _ _ b => by
      unfold pickOne acts
      simp
  have key : ∀ (B : Type) [Fintype B] [Nonempty B], 1 / ζ * Real.logb 2 (1 + 2 * Fintype.card B)
      = 1 / ζ * Real.logb 2 (1 + Fintype.card B) + c := fun B _ _ => by
    have h := H B (fun _ => 1) (fun _ => 1) (pickOne B) (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) (pickOne_ok B).1
    have hp := (pickOne_ok B).1.prod (pickOne_ok Bool).1
    change 1 / ζ * Real.logb 2 (goalCount ζ _ _) = 1 / ζ * Real.logb 2 (goalCount ζ _ _) + c at h
    rw [count_pickOne, count_even ζ hp (x := 1) fun y => reach_eq_one hp ⟨(y.1, y.2), by
      show (pickOne B).law y.1 y.1 * (pickOne Bool).law y.2 y.2 = 1
      rw [hl, hl, mul_one]⟩, Real.one_rpow, mul_one, Fintype.card_prod, Fintype.card_bool] at h
    push_cast at h
    rw [mul_comm (2 : ℝ), h]
  have h1 := key Unit
  have h2 := key Bool
  rw [Fintype.card_unit] at h1
  rw [Fintype.card_bool] at h2
  norm_num at h1 h2
  have h3 : Real.logb 2 5 + Real.logb 2 2 = Real.logb 2 3 + Real.logb 2 3 := by
    have hz : ζ⁻¹ ≠ 0 := by positivity
    refine mul_left_cancel₀ hz ?_
    rw [Real.logb_self_eq_one one_lt_two]
    linarith
  rw [← Real.logb_mul (by norm_num) (by norm_num),
    ← Real.logb_mul (by norm_num) (by norm_num)] at h3
  have := Real.logb_injOn_pos one_lt_two (show (0 : ℝ) < 5 * 2 by norm_num)
    (show (0 : ℝ) < 3 * 3 by norm_num) h3
  norm_num at this

/-! ### Separability -/

/-- **power is an increasing function of a sum of contributions of the single outcomes.** The
contribution of an outcome reads its volume and the greatest discounted chance to reach it, does not
fall when this chance grows, and is 0 for an outcome out of reach.

* `X`: the metric

The axiom asks for the contributions `ψ` and the function `Φ`, and quantifies over the outcomes `Ω`,
their volumes `w` and discount factors `t`, and the menu `M`. The result is a proposition. -/
def AxiomSeparable (X : MenuMetric) : Prop := ∃ (Φ : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ),
  MonotoneOn Φ (Set.Ici 0) ∧ (∀ v, 0 < v → MonotoneOn (ψ v) (Set.Ici 0) ∧ ψ v 0 = 0) ∧
    ∀ (Ω : Type) [Fintype Ω] (w t : Ω → ℝ) (M : Menu Ω), (∀ y, 0 < w y) →
      (∀ y, 0 < t y ∧ t y ≤ 1) → M.Ok → X Ω w t M = Φ (∑ y, ψ (w y) (t y * M.reach y))

/-- **power depends only on how surely each outcome can be reached.** The reading: together with the
volumes, and with the discount factors in the chances.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, `Ω'` of the two menus `M`, `M'`, the correspondence `e`
between them, the volumes `w`, `w'` and the discount factors `t`, `t'`; corresponding outcomes have
equal volumes and equal greatest discounted chances. The result is a proposition. -/
def AxiomProfile (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω')
  (w t : Ω → ℝ) (w' t' : Ω' → ℝ) (M : Menu Ω) (M' : Menu Ω'), (∀ y, 0 < w y) →
    (∀ y, 0 < t y ∧ t y ≤ 1) → (∀ z, 0 < t' z ∧ t' z ≤ 1) → M.Ok → M'.Ok → (∀ y, w' (e y) = w y) →
      (∀ y, t' (e y) * M'.reach (e y) = t y * M.reach y) → X Ω w t M = X Ω' w' t' M'

/-- a metric that is separable over the outcomes reads only how surely each of them can be reached.

* `h`: `Pool.AxiomSeparable X`
* `X`: the metric, with `h`: it is separable

The result is the second axiom. -/
theorem AxiomSeparable.profile {X : MenuMetric} (h : AxiomSeparable X) : AxiomProfile X := by
  obtain ⟨Φ, ψ, -, -, H⟩ := h
  intro Ω Ω' _ _ e w t w' t' M M' hw ht ht' hM hM' ew er
  have hw' : ∀ z, 0 < w' z := fun z => by
    rw [← e.apply_symm_apply z, ew]
    exact hw _
  rw [H Ω w t M hw ht hM, H Ω' w' t' M' hw' ht' hM']
  exact congrArg Φ (Fintype.sum_equiv e _ _ fun y => by rw [ew, er])

/-- **the note's metric is separable over the outcomes**, for every positive `ζ`, and so it reads
only how surely each outcome can be reached; the number of options does neither, since it reads
copies of an option.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the four verdicts. -/
theorem separable_verdicts {ζ : ℝ} (hζ : 0 < ζ) :
    (AxiomSeparable (noteMetric ζ) ∧ AxiomProfile (noteMetric ζ)) ∧
      ¬ AxiomSeparable optionMetric ∧ ¬ AxiomProfile optionMetric := by
  have h1 : AxiomSeparable (noteMetric ζ) := by
    refine ⟨fun s => 1 / ζ * Real.logb 2 (1 + s), fun v c => v ^ (1 - ζ) * c ^ ζ,
      StrictMonoOn.monotoneOn fun a ha b _ h => ?_,
      fun v hv => ⟨StrictMonoOn.monotoneOn fun a ha b _ h => ?_, ?_⟩, fun Ω _ w t M _ ht hM => ?_⟩
    · have ha' : (0 : ℝ) ≤ a := ha
      exact mul_lt_mul_of_pos_left ((Real.logb_lt_logb_iff one_lt_two (by positivity)
        (by linarith)).2 (by linarith)) (by positivity)
    · exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha h hζ) (Real.rpow_pos_of_pos hv _)
    · show v ^ (1 - ζ) * (0 : ℝ) ^ ζ = 0
      rw [Real.zero_rpow hζ.ne', mul_zero]
    · show 1 / ζ * Real.logb 2 _ = _
      rw [goalCount_step ζ w (fun y => (ht y).1.le) hM]
  have h2 : ¬ AxiomProfile optionMetric := fun H => by
    have h := H Unit Unit (Equiv.refl _) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
      sureUnit twoCopies (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩)
      (fun _ => ⟨one_pos, le_rfl⟩) sureUnit_ok twoCopies_ok.1 (fun _ => rfl) fun y => by
        rw [twoCopies_ok.2, reach_eq_one sureUnit_ok ⟨(), rfl⟩]
    rw [(optionMetric_unit _ _).1, (optionMetric_unit _ _).2] at h
    exact zero_ne_one h
  exact ⟨⟨h1, h1.profile⟩, fun h => h2 h.profile, h2⟩

end Pool

end SafeAgents
