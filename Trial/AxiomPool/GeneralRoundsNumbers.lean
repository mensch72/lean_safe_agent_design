import Trial.AxiomPool.ChannelsMeaning
import Trial.AxiomPool.ChannelsNumbers
import Trial.AxiomPool.GeneralRounds
import Trial.AxiomPool.RoundsAfter

/-!
# The pool of axioms without goals: numbers of ends and of ways in a game (trial, for review)

`ChannelsNumbers.lean` and `ChannelsMeaning.lean` compare power in one round with the number of
outcomes, with the number of options and with information. Here the same is done for a whole game.
There are two ways to count, and they lead to different verdicts: only the ends of the game count
(an end is a complete play), or every landing counts, with the way to it.

| Axiom | what is counted | the note's metric, for `ζ > 0` |
|---|---|---|
| `AxiomSureNumberRounds` | the ends (`Tree.ends`) | fails |
| | the landings, with the ways to them (`Tree.ways`) | holds |
| `AxiomReachCeilingRounds` | the ends | fails |
| | the landings, with the ways to them | holds for `r ≥ 0` |
| `AxiomOptionCeilingRounds` | the plans | fails |
| | the option sequences (`Tree.sequences`) | for `r ≥ 0` holds exactly for `ζ ≥ 1` |
| `AxiomInfoFloorRounds` | | holds exactly for `ζ ≤ 1` |

All four speak of landings of volume 1 (`AxiomOptionCeilingRounds`: at least 1); in the first and
the last nobody has to wait.

* `AxiomSureNumberRounds N`: **if nothing is random, power tells the number `N`** of things that the
  person can choose. The reading: it is one strictly increasing function of this number.
* `AxiomReachCeilingRounds N`, `AxiomOptionCeilingRounds N`: **chance creates no power.** Power is
  at most that of a free choice among `N` sure landings, where `N` counts what is within reach, or
  what the person can do.
* `AxiomInfoFloorRounds`: **power is at least the information that the end of the game carries about
  the plan**, whatever the law by which the plan is drawn (the greatest such information is known as
  empowerment).

The example for the verdicts "fails" (`not_power_ends`): a person whom nothing can stop passes one
landing and then a second one. There is one plan and one end, and the count is 3; for a choice with
one sure landing it is 2.

The axioms for ways and for option sequences imply those for one round (`numbers_oneRound`), and so
does the one on information (`AxiomInfoFloorRounds.oneRound`). Two metrics that look at the next
round only fail them: the number of options fails the first two, and the number of landings within
reach fails the third (`not_nextRound_numbers`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Tree.Every`, `Tree.Sure`, `Tree.ends`, `Tree.ways`, `Tree.sequences`, the axioms.
-/

namespace SafeAgents

namespace Pool

namespace Tree

/-! ### What is counted -/

/-- **every landing of a game has a property**, which speaks of its volume and its waiting time.

* `P`: the property
* the last argument is the game

The result is a proposition. -/
def Every (P : ℝ → ℝ → Prop) : Tree → Prop
  | .stop => True
  | @round _ _ _ w d next => (∀ y, P (w y) (d y)) ∧ ∀ y, (next y).Every P

/-- **nothing is random in a game**: in every round each option leads to one landing for sure.

The argument is the game; the result is a proposition. -/
def Sure : Tree → Prop
  | .stop => True
  | @round _ _ M _ _ next => M.Certain ∧ ∀ y, (next y).Sure

/-- **the number of ends within reach**: of the complete plays that have a positive probability for
some plan.

* `T`: the game

The result is a number. -/
noncomputable def ends (T : Tree) : ℕ := T.menu.reachable.card

/-- **the number of landings within reach, each with the way to it**: of the itineraries, other than
to stay, that have a positive probability for some plan.

The argument is the game; the result is a number, 0 if the game is over. -/
noncomputable def ways : Tree → ℕ
  | .stop => 0
  | @round _ _ M _ _ next => ∑ y ∈ M.reachable, (1 + (next y).ways)

/-- **the number of option sequences**, of all lengths from 1 on: an option of the next round, alone
or followed by a sequence for the rounds after it. Where the games after the landings differ, the
largest number counts.

The argument is the game; the result is a number, 0 if the game is over. -/
noncomputable def sequences : Tree → ℕ
  | .stop => 0
  | @round _ _ M _ _ next =>
    Fintype.card M.Opt * (1 + Finset.univ.sup fun y => (next y).sequences)

/-- if each option fixes the landing, a landing is reached with probability 0 or 1.

* `[Fintype Y]`: `Y` is finite
* `hM`, `hc`: `M.Ok`; `M.Certain`
* `Y`: the landings, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: its options are probability laws, and `hc`: each option leads
  to one landing for sure
* `y`: the landing

The result is the alternative. -/
theorem reach_certain {Y : Type} [Fintype Y] {M : Menu Y} (hM : M.Ok) (hc : M.Certain) (y : Y) :
    M.reach y = 0 ∨ M.reach y = 1 := by
  classical
  obtain ⟨i, hi⟩ := M.exists_reach y
  obtain ⟨x, hx⟩ := hc i
  by_cases hxy : x = y
  · exact .inr (by rw [hi, ← hxy, hx])
  · have h := Finset.sum_erase_add _ (M.law i) (Finset.mem_univ x)
    rw [(hM i).2, hx] at h
    exact .inl (hi.trans ((Finset.sum_eq_zero_iff_of_nonneg fun z _ => (hM i).1 z).1
      (by linarith) y (Finset.mem_erase.2 ⟨Ne.symm hxy, Finset.mem_univ y⟩)))

/-- **the count of a game and the number of landings within reach**, for volumes 1.

* `hζ`, `hT`: `0 < ζ`; `T.Ok`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate
* `T`: the game (implicit), with `hT`: in order

The result is a pair. The count is at most 1 plus this number, if the discount rate is not negative;
and it is 1 plus this number, if nothing is random and nobody has to wait. -/
theorem count_ways {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T : Tree} (hT : T.Ok) :
    (0 ≤ r → T.Every (fun v _ => v = 1) → T.count ζ r ≤ 1 + T.ways) ∧
      (T.Every (fun v a => v = 1 ∧ a = 0) → T.Sure → T.count ζ r = 1 + T.ways) := by
  classical
  induction T with
  | stop => exact ⟨fun _ _ => by simp [count, ways], fun _ _ => by simp [count, ways]⟩
  | round Y M w d next ih =>
    have e : ((round Y M w d next).ways : ℝ)
        = ∑ y, if 0 < M.reach y then 1 + ((next y).ways : ℝ) else 0 := by
      rw [ways, Nat.cast_sum, Menu.reachable, Finset.sum_filter]
      push_cast
      rfl
    rw [count_round, e]
    constructor
    · intro hr hv
      refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => ?_)
      have h0 := Menu.reach_nonneg hT.1 y
      have p : 0 ≤ expFactor r (d y) := (Real.exp_pos _).le
      rw [factor, hv.1 y, Real.one_rpow, one_mul]
      split_ifs with h
      · exact (mul_le_of_le_one_left (count_pos ζ r (hT.2.2.2 y)).le (Real.rpow_le_one
          (mul_nonneg p h0) ((mul_le_of_le_one_left h0 (expFactor_le_one hr (hT.2.2.1 y))).trans
            (Menu.reach_le_one hT.1 y)) hζ.le)).trans ((ih y (hT.2.2.2 y)).1 hr (hv.2 y))
      · rw [le_antisymm (not_lt.1 h) h0, mul_zero, Real.zero_rpow hζ.ne', zero_mul]
    · intro hv hs
      refine congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
      rw [factor, (hv.1 y).1, (hv.1 y).2, expFactor_zero, Real.one_rpow, one_mul, one_mul]
      rcases reach_certain hT.1 hs.1 y with h | h
      · simp [h, Real.zero_rpow hζ.ne']
      · simp [h, (ih y (hT.2.2.2 y)).2 (hv.2 y) (hs.2 y)]

/-- **the count of a game is at most 1 plus the number of option sequences**, for `ζ ≥ 1` and
volumes of at least 1.

* `hζ`, `hr`, `hT`, `hv`: `1 ≤ ζ`; `0 ≤ r`; `T.Ok`; `Pool.Tree.Every (fun v x ↦ 1 ≤ v) T`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the discount rate (implicit), with `hr`: not negative
* `T`: the game (implicit), with `hT`: in order, and `hv`: all volumes are at least 1

The result is the inequality. -/
theorem count_sequences {ζ r : ℝ} (hζ : 1 ≤ ζ) (hr : 0 ≤ r) {T : Tree} (hT : T.Ok)
    (hv : T.Every fun v _ => 1 ≤ v) : T.count ζ r ≤ 1 + T.sequences := by
  induction T with
  | stop => simp [count, sequences]
  | round Y M w d next ih =>
    set S : ℕ := Finset.univ.sup fun y => (next y).sequences with hS
    have h : ∀ y, factor ζ r M w d y * (next y).count ζ r
        ≤ (∑ i, M.law i y) * (1 + S) := fun y => by
      have h0 := Menu.reach_nonneg hT.1 y
      have p : 0 ≤ expFactor r (d y) * M.reach y := mul_nonneg (Real.exp_pos _).le h0
      have h2 := mul_le_of_le_one_left h0 (expFactor_le_one hr (hT.2.2.1 y))
      have h3 := Real.rpow_le_rpow_of_exponent_ge' p (h2.trans (Menu.reach_le_one hT.1 y))
        zero_le_one hζ
      rw [Real.rpow_one] at h3
      obtain ⟨i, hi⟩ := M.exists_reach y
      refine mul_le_mul ?_ ((ih y (hT.2.2.2 y) (hv.2 y)).trans (add_le_add le_rfl (Nat.cast_le.2
        (Finset.le_sup (f := fun y => (next y).sequences) (Finset.mem_univ y)))))
        (count_pos ζ r (hT.2.2.2 y)).le (Finset.sum_nonneg fun i _ => (hT.1 i).1 y)
      calc _ ≤ 1 * (expFactor r (d y) * M.reach y) ^ ζ := mul_le_mul_of_nonneg_right
            (Real.rpow_le_one_of_one_le_of_nonpos (hv.1 y) (by linarith)) (Real.rpow_nonneg p _)
        _ ≤ M.law i y := by rw [one_mul, ← hi]; exact h3.trans h2
        _ ≤ _ := Finset.single_le_sum (f := fun i => M.law i y) (fun j _ => (hT.1 j).1 y)
            (Finset.mem_univ i)
    rw [count_round]
    refine add_le_add le_rfl ((Finset.sum_le_sum fun y _ => h y).trans (le_of_eq ?_))
    rw [← Finset.sum_mul, Finset.sum_comm, Finset.sum_congr rfl fun i _ => (hT.1 i).2]
    simp [sequences, hS]

/-- the power of a game compared with that of a free choice among sure landings.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `hζ`, `hT`: `0 < ζ`; `T.Ok`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate
* `T`: the game (implicit), with `hT`: in order
* `B`: the sure landings, finite and not empty

The result: it is at most this power exactly if the count is at most `1 + |B|`. -/
theorem power_le_hall {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) {T : Tree} (hT : T.Ok) (B : Type) [Fintype B]
    [Nonempty B] : T.power ζ r ≤ (hall B 0).power ζ r ↔ T.count ζ r ≤ 1 + Fintype.card B := by
  rw [power_le_iff hζ r hT (ok_hall B le_rfl), count_hall, expFactor_zero, Real.one_rpow, mul_one]

end Tree

/-! ### The axioms -/

/-- **if nothing is random, power tells a number**: it is a strictly increasing function of the
number `N`, for landings of volume 1 without waiting.

* `N`: what is counted in a game
* `X`: the metric

The axiom asks for the function `φ`, and quantifies over the game `T`, in order. The result is a
proposition. -/
def AxiomSureNumberRounds (N : Tree → ℕ) (X : Tree → ℝ) : Prop := ∃ φ : ℕ → ℝ, StrictMono φ ∧
  ∀ T : Tree, T.Ok → T.Every (fun v a => v = 1 ∧ a = 0) → T.Sure → X T = φ (N T)

/-- **power is at most that of a free choice among as many sure landings as there are things within
reach**, for landings of volume 1.

* `N`: what is counted in a game
* `X`: the metric

The axiom quantifies over the game `T`, in order, and the finite and not empty type `B` of at least
`N T` sure landings; `Tree.hall B 0` is the free choice among them. The result is a proposition. -/
def AxiomReachCeilingRounds (N : Tree → ℕ) (X : Tree → ℝ) : Prop := ∀ (T : Tree) (B : Type)
  [Fintype B] [Nonempty B], T.Ok → T.Every (fun v _ => v = 1) → N T ≤ Fintype.card B →
    X T ≤ X (.hall B 0)

/-- **chance creates no power**: power is at most that of a free choice among as many sure landings
as there are things that the person can do, for landings of volume 1 or more.

* `N`: what is counted in a game
* `X`: the metric

The axiom quantifies over the game `T`, in order, and the finite and not empty type `B` of at least
`N T` sure landings; `Tree.hall B 0` is the free choice among them. The result is a proposition. -/
def AxiomOptionCeilingRounds (N : Tree → ℕ) (X : Tree → ℝ) : Prop := ∀ (T : Tree) (B : Type)
  [Fintype B] [Nonempty B], T.Ok → T.Every (fun v _ => 1 ≤ v) → N T ≤ Fintype.card B →
    X T ≤ X (.hall B 0)

/-- **power is at least the information that the end of the game carries about the plan**, for
landings of volume 1 without waiting.

* `X`: the metric

The axiom quantifies over the game `T`, in order, and the law `p` with which the plan is drawn. The
outcome is the complete play. The result is a proposition. -/
def AxiomInfoFloorRounds (X : Tree → ℝ) : Prop := ∀ (T : Tree) (p : T.menu.Opt → ℝ), T.Ok →
  T.Every (fun v a => v = 1 ∧ a = 0) → (∀ s, 0 ≤ p s) → ∑ s, p s = 1 → T.menu.info p ≤ X T

/-! ### Only the ends count: the note's metric fails -/

/-- **if only the ends count, the note's metric fails the three axioms on numbers**, for every
positive `ζ`: a landing on the way counts too.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate

The result is the triple of negations, for the number of ends, the same number, and the number of
plans. -/
theorem not_power_ends {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    ¬ AxiomSureNumberRounds Tree.ends (Tree.power ζ r) ∧
      ¬ AxiomReachCeilingRounds Tree.ends (Tree.power ζ r) ∧
        ¬ AxiomOptionCeilingRounds (fun T => Fintype.card T.Plan) (Tree.power ζ r) := by
  have o1 : (Tree.stop.pass 1 0).Ok := Tree.Ok.pass (T := .stop) trivial one_pos le_rfl
  have o2 : ((Tree.stop.pass 1 0).pass 1 0).Ok := o1.pass one_pos le_rfl
  have c1 : (Tree.stop.pass 1 0).count ζ r = 2 := by
    rw [Tree.count_pass, Tree.count, expFactor_zero]
    norm_num
  have c2 : ((Tree.stop.pass 1 0).pass 1 0).count ζ r = 3 := by
    rw [Tree.count_pass, c1, expFactor_zero]
    norm_num
  have one : ∀ T : Tree, T.Ok → Subsingleton T.Play → T.ends = 1 := fun T hT hs => by
    obtain ⟨x, hx⟩ := exists_reach_pos (Tree.ok_menu hT)
    exact le_antisymm ((Finset.card_le_univ _).trans (Fintype.card_le_one_iff_subsingleton.2 hs))
      (Finset.card_pos.2 ⟨x, by simp [Menu.reachable, hx]⟩)
  have e1 := one _ o1 (show Subsingleton (Σ _ : Unit, Unit) from ⟨fun ⟨_, _⟩ ⟨_, _⟩ => rfl⟩)
  have e2 := one _ o2 (show Subsingleton (Σ _ : Unit, Σ _ : Unit, Unit) from
    ⟨fun ⟨_, _, _⟩ ⟨_, _, _⟩ => rfl⟩)
  have s : only.Certain := fun _ => ⟨(), rfl⟩
  have no : ¬ ((Tree.stop.pass 1 0).pass 1 0).power ζ r ≤ (Tree.hall Unit 0).power ζ r := by
    rw [Tree.power_le_hall hζ r o2, c2, Fintype.card_unit]
    norm_num
  have p2 : Subsingleton ((Tree.stop.pass 1 0).pass 1 0).Plan :=
    inferInstanceAs (Subsingleton (Unit × (Unit → Unit × (Unit → Unit))))
  refine ⟨fun ⟨φ, _, H⟩ => ?_, fun H => no (H _ Unit o2 ⟨fun _ => rfl, fun _ => ⟨fun _ => rfl,
    fun _ => trivial⟩⟩ e2.le), fun H => no (H _ Unit o2 ⟨fun _ => le_rfl, fun _ => ⟨fun _ => le_rfl,
      fun _ => trivial⟩⟩ (Fintype.card_le_one_iff_subsingleton.2 p2))⟩
  have h1 := H _ o1 ⟨fun _ => ⟨rfl, rfl⟩, fun _ => trivial⟩ ⟨s, fun _ => trivial⟩
  have h2 := H _ o2 ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨fun _ => ⟨rfl, rfl⟩, fun _ => trivial⟩⟩
    ⟨s, fun _ => ⟨s, fun _ => trivial⟩⟩
  rw [e1] at h1
  rw [e2, ← h1, Tree.power_eq_iff hζ r o2 o1, c1, c2] at h2
  norm_num at h2

/-! ### Every landing counts, with the way to it -/

/-- **if every landing counts, with the way to it, the note's metric tells the number of sure ways,
and has the ceiling of the ways within reach**, for every positive `ζ`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate

The result is the pair of the two axioms, the second for a discount rate that is not negative. -/
theorem note_ways {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomSureNumberRounds Tree.ways (Tree.power ζ r) ∧
      (0 ≤ r → AxiomReachCeilingRounds Tree.ways (Tree.power ζ r)) := by
  refine ⟨⟨fun n => 1 / ζ * Real.logb 2 (1 + n), fun a b h => ?_, fun T hT hv hs => ?_⟩,
    fun hr T B _ _ hT hv hB => (Tree.power_le_hall hζ r hT B).2
      (((Tree.count_ways hζ r hT).1 hr hv).trans (add_le_add le_rfl (Nat.cast_le.2 hB)))⟩
  · exact mul_lt_mul_of_pos_left ((Real.logb_lt_logb_iff one_lt_two (by positivity)
      (by positivity)).2 (by gcongr)) (by positivity)
  · rw [Tree.power, (Tree.count_ways hζ r hT).2 hv hs]

/-- **the note's metric has the ceiling of the option sequences exactly for `ζ ≥ 1`.**

* `hζ`, `hr`: `0 < ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate (implicit), with `hr`: not negative

The result is the equivalence. -/
theorem optionSequences_iff {ζ : ℝ} (hζ : 0 < ζ) {r : ℝ} (hr : 0 ≤ r) :
    AxiomOptionCeilingRounds Tree.sequences (Tree.power ζ r) ↔ 1 ≤ ζ := by
  refine ⟨fun H => ?_, fun h T B _ _ hT hv hB => (Tree.power_le_hall hζ r hT B).2
    ((Tree.count_sequences h hr hT hv).trans (add_le_add le_rfl (Nat.cast_le.2 hB)))⟩
  have k := H (.oneRound coinMenu (fun _ => 1) fun _ => 0) Unit
    ⟨coinMenu_ok, fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩
    ⟨fun _ => le_rfl, fun _ => trivial⟩ (by simp [Tree.oneRound, Tree.sequences]; rfl)
  refine (coin_sure_iff hζ).1.1 (((power_now ζ r coinMenu_ok _).symm.trans_le k).trans_eq ?_)
  rw [Tree.power, Tree.count_hall, expFactor_zero]
  show _ = 1 / ζ * Real.logb 2 _
  rw [(count_luck hζ).1, Fintype.card_unit, Real.one_rpow]
  norm_num

/-- **the axioms on numbers for games imply those for one round**, if every landing counts and if
the option sequences count.

* `hr`: `0 ≤ r`
* `X`: the metric on games
* `r`: the discount rate (implicit), with `hr`: not negative

The result is a triple of implications: the metric, read on one round, meets the axiom for one
round. -/
theorem numbers_oneRound (X : Tree → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (AxiomSureNumberRounds Tree.ways X → AxiomSureNumber (onOneRound r X)) ∧
      (AxiomReachCeilingRounds Tree.ways X → AxiomReachCeiling (onOneRound r X)) ∧
        (AxiomOptionCeilingRounds Tree.sequences X → AxiomOptionCeiling (onOneRound r X)) := by
  have h0 : timeFor r 1 = 0 := by simp [timeFor]
  have ew : ∀ (Ω : Type) [Fintype Ω] (M : Menu Ω) (w d : Ω → ℝ),
      (Tree.oneRound M w d).ways = M.reachable.card := fun Ω _ M w d => by
    simp [Tree.oneRound, Tree.ways]
  have es : ∀ (Ω : Type) [Fintype Ω] (M : Menu Ω) (w d : Ω → ℝ), M.Ok →
      (Tree.oneRound M w d).sequences = Fintype.card M.Opt := fun Ω _ M w d hM => by
    simp [Tree.oneRound, Tree.sequences]
  have eh : ∀ (B : Type) [Fintype B] [Nonempty B], X (.hall B 0)
      = onOneRound r X B (fun _ => 1) (fun _ => 1) (pickOne B) := fun B _ _ => by
    rw [onOneRound, h0]
    rfl
  refine ⟨fun ⟨φ, hφ, H⟩ => ⟨φ, hφ, fun Ω _ M hM hc => ?_⟩, fun H Ω B _ _ _ t M ht hM hB => ?_,
    fun H Ω B _ _ _ w t M hw ht hM hB => ?_⟩
  · rw [← ew Ω M (fun _ => 1) fun _ => timeFor r 1]
    exact H _ (ok_oneRound hr (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) hM)
      ⟨fun _ => ⟨rfl, h0⟩, fun _ => trivial⟩ ⟨hc, fun _ => trivial⟩
  · rw [← eh]
    exact H _ B (ok_oneRound hr (fun _ => one_pos) ht hM) ⟨fun _ => rfl, fun _ => trivial⟩
      ((ew Ω M _ _).le.trans hB)
  · rw [← eh]
    exact H _ B (ok_oneRound hr (fun y => one_pos.trans_le (hw y)) ht hM)
      ⟨hw, fun _ => trivial⟩ ((es Ω M _ _ hM).le.trans hB)

/-- **metrics that look at the next round only and fail the axioms on numbers**: the number of
options reads copies of an option; the number of landings within reach rises by chance.

The result is the triple of negations. -/
theorem not_nextRound_numbers : ¬ AxiomSureNumberRounds Tree.ways (nextRound optionMetric) ∧
    ¬ AxiomReachCeilingRounds Tree.ways (nextRound optionMetric) ∧
      ¬ AxiomOptionCeilingRounds Tree.sequences (nextRound reachMetric) :=
  ⟨fun H => numbers_fail.1 ((numbers_oneRound _ (r := 0) le_rfl).1 H),
    fun H => numbers_fail.2.1 ((numbers_oneRound _ (r := 0) le_rfl).2.1 H),
    fun H => numbers_fail.2.2 ((numbers_oneRound _ (r := 0) le_rfl).2.2 H)⟩

/-! ### The information that the end of the game carries about the plan -/

/-- if all volumes are 1 and nobody has to wait, a complete play has volume 1 and comes at once.

* `hv`: `Pool.Tree.Every (fun v a ↦ v = 1 ∧ a = 0) T`
* `T`: the game (implicit), with `hv`: all volumes are 1 and all waiting times 0
* `x`: the complete play

The result is the pair of equations. -/
theorem play_every {T : Tree} (hv : T.Every fun v a => v = 1 ∧ a = 0) (x : T.Play) :
    T.playVol x = 1 ∧ T.playTime x = 0 := by
  induction T with
  | stop => exact ⟨rfl, rfl⟩
  | round Y M w d next ih =>
    obtain ⟨h1, h2⟩ := ih x.1 (hv.2 x.1) x.2
    exact ⟨by rw [Tree.playVol, h1, (hv.1 x.1).1, one_mul],
      by rw [Tree.playTime, h2, (hv.1 x.1).2, add_zero]⟩

/-- **the axiom on information for games implies the one for one round.**

* `H`: `Pool.AxiomInfoFloorRounds X`
* `X`: the metric on games (implicit), with `H`: it meets the axiom
* `r`: the discount rate

The result: the metric, read on one round, meets the axiom for one round. -/
theorem AxiomInfoFloorRounds.oneRound {X : Tree → ℝ} (H : AxiomInfoFloorRounds X) (r : ℝ) :
    AxiomInfoFloor (onOneRound r X) := fun Ω _ M p hM h0 h1 => by
  have hd : timeFor r 1 = 0 := by simp [timeFor]
  let T := Tree.oneRound M (fun _ => 1) fun _ => timeFor r 1
  let e : T.menu.Opt ≃ M.Opt :=
    ⟨fun s => s.1, fun i => (i, fun _ => ()), fun _ => rfl, fun _ => rfl⟩
  let f : T.Play ≃ Ω := ⟨fun x => x.1, fun y => ⟨y, ()⟩, fun _ => rfl, fun _ => rfl⟩
  have k := H T (fun s => p (e s))
    ⟨hM, fun _ => one_pos, fun _ => hd.ge, fun _ => trivial⟩
    ⟨fun _ => ⟨rfl, hd⟩, fun _ => trivial⟩ (fun s => h0 _)
    ((Fintype.sum_equiv e _ _ fun _ => rfl).trans h1)
  refine le_trans (le_of_eq ?_) k
  have hl : ∀ s x, T.menu.law s x = M.law (e s) (f x) := fun s x => mul_one _
  refine (Fintype.sum_equiv e _ _ fun s => Fintype.sum_equiv f _ _ fun x => ?_).symm
  rw [hl, Fintype.sum_equiv e (fun s => p (e s) * T.menu.law s x)
    (fun j => p j * M.law j (f x)) fun s => by rw [hl]]

/-- **the note's metric is at least the information that the end of the game carries about the plan
exactly for `ζ ≤ 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate

The result is the equivalence. -/
theorem infoFloorRounds_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomInfoFloorRounds (Tree.power ζ r) ↔ ζ ≤ 1 := by
  constructor
  · intro H
    refine (infoFloor_iff hζ).1.1 fun Ω _ M p hM h0 h1 => (H.oneRound r Ω M p hM h0 h1).trans ?_
    have hd : timeFor r 1 = 0 := by simp [timeFor]
    show (Tree.oneRound M (fun _ => 1) fun _ => timeFor r 1).power ζ r ≤ noteMenu ζ _ _ M
    rw [hd, power_now ζ r hM]
  · intro h T p hT hv h0 h1
    have hr := Menu.reach_nonneg (Tree.ok_menu hT)
    have hV := Tree.one_le_count ζ r hT
    obtain ⟨x, hx⟩ := exists_reach_pos (Tree.ok_menu hT)
    refine (info_le (Tree.ok_menu hT) h0 h1).trans ((Real.logb_le_logb_of_le one_lt_two
      (Finset.sum_pos' (fun y _ => hr y) ⟨x, Finset.mem_univ x, hx⟩)
      (le_trans ?_ (Tree.endCount_le_count ζ r hT).1)).trans
        (le_mul_of_one_le_left (Real.logb_nonneg one_lt_two hV) ((one_le_div hζ).2 h)))
    rw [Tree.endCount_eq_sum ζ r hT]
    refine Finset.sum_le_sum fun x _ => ?_
    have k := Real.rpow_le_rpow_of_exponent_ge' (hr x) (Menu.reach_le_one (Tree.ok_menu hT) x)
      hζ.le h
    rw [Real.rpow_one] at k
    rwa [(play_every hv x).1, (play_every hv x).2, expFactor_zero, Real.one_rpow, one_mul, one_mul]

end Pool

end SafeAgents
