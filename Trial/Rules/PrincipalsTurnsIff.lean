import Trial.Rules.PrincipalsTurnsVeto

/-!
# Taking turns: only one lot before the play has a small say, and only it gives shares

The robot draws a schedule by lot and helps by it (`turns`). Take weights that add up to 1.

**`turns_iff`**: for plays with at most `K` choices these are equivalent:

1. a report of a person changes the probability of an event by at most the weight of this person
   (`SmallSayUpTo`);
2. each person gets at least their weight times what the robot would do for them alone
   (`ShareUpTo`);
3. each person is helped in all of the first `K` choices with a chance equal to their weight;
4. the schedule is one lot before the play, with the weights as chances.

So who takes turns, or draws again, however rarely, gives up both promises as soon as plays can be
long enough. The versions for all plays are `turns_smallSay_iff` and `turns_shareOfPlay_iff`.
`PrincipalsTurnsRenew.lean` calculates how fast the promises get weaker if the lot is drawn again
now and then, and `PrincipalsTurnsSpread.lean` shows what taking turns is good for: less risk.

Definitions: `SmallSayUpTo`, `ShareUpTo`.
-/

namespace SafeAgents.Constrained.Course

open Finset

variable {Ω I S : Type}

/-- **a small say, for plays with at most `K` choices**: a report of person `i` changes the
probability of an event by at most the weight of this person.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `K`: a number of choices
* `w`: the weight of each person
* `P`: a way to help several persons

The result is a proposition. -/
def SmallSayUpTo [DecidableEq I] (K : ℕ) (w : I → ℝ) (P : Helps I Ω) : Prop :=
  ∀ (x : I → Ω → ℝ) (T : Course Ω), T.Ok → choices T ≤ K → ∀ (i : I) (y u : Ω → ℝ),
    (∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) → |P (Function.update x i y) T u - P x T u| ≤ w i

/-- **a share for each person, for plays with at most `K` choices**: above a lower bound of their
values, person `i` gets at least their weight times what the robot would do for them alone.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `K`: a number of choices
* `α`: the strength of the help for each person
* `w`: the weight of each person
* `P`: a way to help several persons

The result is a proposition. -/
def ShareUpTo (K : ℕ) (α w : I → ℝ) (P : Helps I Ω) : Prop :=
  ∀ (x : I → Ω → ℝ) (T : Course Ω), T.Ok → choices T ≤ K → ∀ (i : I) (m : ℝ),
    (∀ ω, m ≤ x i ω) → w i * (alone (α i) (x i) T (x i) - m) ≤ P x T (x i) - m

/-- with a small say, the chance of a person to be helped at least once is at most their weight.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `hα`: `∀ (i : I), α i ≠ 0`
* `α`: the strength of the help for each person (implicit), with `hα`: not zero
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot (implicit)
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `K`: a number of choices (implicit)
* `w`: the weight of each person (implicit), with `hs`: it bounds the say
* `hs`: `SmallSayUpTo K w (turns α σ h)`
* `i`: a person

The result is the inequality. -/
theorem sometime_le_of_say [Fintype S] [DecidableEq I] {α : I → ℝ} (hα : ∀ i, α i ≠ 0)
    {σ : S → ℝ} (hσ : IsLaw σ) {h : S → ℕ → I} {a b : Ω} (hab : a ≠ b) {K : ℕ} {w : I → ℝ}
    (hs : SmallSayUpTo K w (turns α σ h : Helps I Ω)) (i : I) : sometime σ h K i ≤ w i := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, y, T, hT, hK, h1⟩ := turns_say_sharp hα hσ h hab K i hε
  have h2 := (le_abs_self _).trans (hs x T hT hK.le i y (event {a}) (event_between {a}))
  linarith

/-- with a share, the chance of a person to be helped always is at least their weight.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `hα`: `∀ (i : I), 0 < α i`
* `α`: the strength of the help for each person (implicit), with `hα`: positive
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot (implicit)
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `K`: a number of choices (implicit)
* `w`: the weight of each person (implicit), with `hs`: their share
* `hs`: `ShareUpTo K α w (turns α σ h)`
* `h0`: `0 ≤ w i`
* `h1`: `w i ≤ 1`
* `i`: a person (implicit), with `h0` and `h1`: with a weight between 0 and 1

The result is the inequality. -/
theorem le_always_of_share [Fintype S] {α : I → ℝ} (hα : ∀ i, 0 < α i) {σ : S → ℝ}
    (hσ : IsLaw σ) {h : S → ℕ → I} {a b : Ω} (hab : a ≠ b) {K : ℕ} {w : I → ℝ}
    (hs : ShareUpTo K α w (turns α σ h : Helps I Ω)) {i : I} (h0 : 0 ≤ w i) (h1 : w i ≤ 1) :
    w i ≤ always σ h K i := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨x, T, c, hT, hK, hc, hx, h2, h3⟩ := turns_share_sharp hα hσ h hab K i (half_pos hε)
  have h4 := hs x T hT hK.le i 0 hx
  rw [sub_zero, sub_zero] at h4
  have h5 := (mul_le_mul_of_nonneg_left h2 h0).trans (h4.trans h3)
  have h6 : w i * (1 - ε / 2) ≤ always σ h K i + ε / 2 :=
    le_of_mul_le_mul_right (by linarith) hc
  nlinarith

/-- **among all schedules, only one lot before the play has a small say, and only it gives shares**,
for plays with at most `K` choices.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `hα`: `∀ (i : I), 0 < α i`
* `α`: the strength of the help for each person (implicit), with `hα`: positive
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `hK`: `0 < K`
* `K`: a number of choices (implicit), with `hK`: at least one
* `hw`: `IsLaw w`
* `w`: the weight of each person (implicit), with `hw`: a law

The result: the four statements are equivalent. -/
theorem turns_iff [Fintype S] [Fintype I] [DecidableEq I] {α : I → ℝ} (hα : ∀ i, 0 < α i)
    {σ : S → ℝ} (hσ : IsLaw σ) (h : S → ℕ → I) {a b : Ω} (hab : a ≠ b) {K : ℕ} (hK : 0 < K)
    {w : I → ℝ} (hw : IsLaw w) :
    List.TFAE [SmallSayUpTo K w (turns α σ h : Helps I Ω),
      ShareUpTo K α w (turns α σ h : Helps I Ω),
      ∀ i, always σ h K i = w i,
      ∀ (x : I → Ω → ℝ) (T : Course Ω), choices T ≤ K → ∀ u,
        turns α σ h x T u = lotOnce α w x T u] := by
  have eq_of_le : (∀ i, w i ≤ always σ h K i) → ∀ i, always σ h K i = w i := by
    intro h1 i
    have h2 : ∑ i, w i = ∑ i, always σ h K i :=
      le_antisymm (sum_le_sum fun i _ => h1 i) ((always_sum_le hσ h hK).trans hw.2.ge)
    exact ((sum_eq_sum_iff_of_le fun i _ => h1 i).1 h2 i (mem_univ i)).symm
  tfae_have 1 → 3 := fun hs => eq_of_le fun i => by
    have h1 := always_ge hσ h K i
    have h2 : ∑ j ∈ univ.erase i, sometime σ h K j ≤ ∑ j ∈ univ.erase i, w j :=
      sum_le_sum fun j _ => sometime_le_of_say (fun i => (hα i).ne') hσ hab hs j
    have h3 := sum_erase_eq_sub (f := w) (mem_univ i)
    rw [hw.2] at h3
    linarith
  tfae_have 2 → 3 := fun hs => eq_of_le fun i => le_always_of_share hα hσ hab hs (hw.1 i)
    (hw.2 ▸ single_le_sum (fun j _ => hw.1 j) (mem_univ i))
  tfae_have 3 → 4 := fun h1 x T hT u => turns_eq_lotOnce hσ hK hw.2 h1 x hT u
  tfae_have 4 → 1 := fun h1 x T hT hTK i y u hu => by
    rw [h1 _ T hTK, h1 _ T hTK]
    exact once_say α hw.1 x i y hT hu
  tfae_have 4 → 2 := fun h1 x T hT hTK i m hm => by
    rw [h1 _ T hTK]
    exact once_share α hw x i hT hm
  tfae_finish

/-- **a small say in all plays**: a schedule by lot has it exactly if it is one lot before the play
with the weights as chances.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `hα`: `∀ (i : I), 0 < α i`
* `α`: the strength of the help for each person (implicit), with `hα`: positive
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `hw`: `IsLaw w`
* `w`: the weight of each person (implicit), with `hw`: a law

The result is the equivalence. -/
theorem turns_smallSay_iff [Fintype S] [Fintype I] [DecidableEq I] {α : I → ℝ}
    (hα : ∀ i, 0 < α i) {σ : S → ℝ} (hσ : IsLaw σ) (h : S → ℕ → I) {a b : Ω} (hab : a ≠ b)
    {w : I → ℝ} (hw : IsLaw w) :
    SmallSayOnPlay w (turns α σ h : Helps I Ω) ↔
      ∀ (x : I → Ω → ℝ) T u, turns α σ h x T u = lotOnce α w x T u := by
  constructor
  · intro hs x T u
    have e : SmallSayUpTo (choices T + 1) w (turns α σ h : Helps I Ω) ↔
        ∀ (x : I → Ω → ℝ) (T' : Course Ω), choices T' ≤ choices T + 1 → ∀ u,
          turns α σ h x T' u = lotOnce α w x T' u :=
      (turns_iff hα hσ h hab (Nat.succ_pos _) hw).out 1 4
    exact e.1 (fun x T hT _ => hs x T hT) x T (Nat.le_succ _) u
  · intro h1 x T hT i y u hu
    rw [h1, h1]
    exact once_say α hw.1 x i y hT hu

/-- **a share in all plays**: a schedule by lot gives each person their share exactly if it is one
lot before the play with the weights as chances.

* `Ω`: the ends of the play (implicit)
* `I`: the persons (implicit)
* `S`: the schedules that can be drawn (implicit)
* `[Fintype S]`: finitely many schedules
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `hα`: `∀ (i : I), 0 < α i`
* `α`: the strength of the help for each person (implicit), with `hα`: positive
* `hσ`: `IsLaw σ`
* `σ`: the chance of each schedule (implicit), with `hσ`: a law
* `h`: for each schedule, who is helped in the first, second, … choice of the robot
* `hab`: `a ≠ b`
* `a`, `b`: two ends (implicit), with `hab`: they are different
* `hw`: `IsLaw w`
* `w`: the weight of each person (implicit), with `hw`: a law

The result is the equivalence. -/
theorem turns_shareOfPlay_iff [Fintype S] [Fintype I] [DecidableEq I] {α : I → ℝ}
    (hα : ∀ i, 0 < α i) {σ : S → ℝ} (hσ : IsLaw σ) (h : S → ℕ → I) {a b : Ω} (hab : a ≠ b)
    {w : I → ℝ} (hw : IsLaw w) :
    ShareOfPlay α w (turns α σ h : Helps I Ω) ↔
      ∀ (x : I → Ω → ℝ) T u, turns α σ h x T u = lotOnce α w x T u := by
  constructor
  · intro hs x T u
    have e : ShareUpTo (choices T + 1) α w (turns α σ h : Helps I Ω) ↔
        ∀ (x : I → Ω → ℝ) (T' : Course Ω), choices T' ≤ choices T + 1 → ∀ u,
          turns α σ h x T' u = lotOnce α w x T' u :=
      (turns_iff hα hσ h hab (Nat.succ_pos _) hw).out 2 4
    exact e.1 (fun x T hT _ => hs x T hT) x T (Nat.le_succ _) u
  · intro h1 x T hT i m hm
    rw [h1]
    exact once_share α hw x i hT hm

end SafeAgents.Constrained.Course
