import Trial.AxiomPool.OthersBelief

/-!
# Can both sides get at the same time what their numbers say?

A number for the person says what she or he can reach, and the same rule gives a number for the
others and their goal. Do the two numbers fit together? `AxiomAtOnce` asks that for any two goals,
one of each side, some common behaviour gives both sides at least their numbers.

* **`atOnce_iff`**: `AxiomAtOnce`, and the demand that what a lot of the person makes sure of is
  counted (`AxiomCountsSure`), hold exactly for the sure chance with secret lots, `sureHidden`.
  Neither of the two demands speaks of the axioms in `OthersReadings.lean`; the same reading comes
  out.
* `believed_not_atOnce`: with a belief the numbers of the two sides cannot always be reached at
  once, whatever the belief is.
* `seeing_not_atOnce`: nor can they if each side is credited with an answer to what the other side
  does.
* `shown_atOnce`: with `sureShown` they can, but it does not count all that a lot makes sure of
  (`atOnce_needed` in `OthersNeeded.lean`).

**Matching pennies** (`pennies`) tells the readings apart: both sides show heads or tails, and the
person wants the same side. The numbers are 0 (when seen), 1/2 (secret lots) and 1 (when seeing),
see `pennies_values`.

**Any number of persons.** `everybody_atOnce`: the sure chances of all persons, one goal each, can
be reached at once. With three persons or more there can be more to share out: if three persons
vote, nobody can make anything sure (`vote_sure`), and yet both possible results can have the chance
1/2 (`vote_atOnce`). So `atOnce_iff` is a statement about two sides.
-/

namespace SafeAgents.Others

open Finset

/-! ## both sides at once -/

/-- **the numbers of both sides can be reached at once**: for any goal of the person and any goal of
the others there is one law on the pairs of options that gives both sides at least their numbers.
The number of the others comes from the same reading, with the sides exchanged.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomAtOnce (f : Reading) : Prop :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M N : A → B → ℝ),
    Chances M → Chances N → ∃ σ : A × B → ℝ, IsLaw σ ∧ f A B M ≤ ∑ k, σ k * M k.1 k.2 ∧
      f B A (fun b a => N a b) ≤ ∑ k, σ k * N k.1 k.2

/-- **what can be made sure of is counted**: if some lot of the person gives at least the chance `c`
against each option of the others, the reading is at least `c`.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomCountsSure (f : Reading) : Prop :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M : A → B → ℝ) (x : A → ℝ)
    (c : ℝ), Chances M → IsLaw x → (∀ b, c ≤ ownMix x M b) → c ≤ f A B M

/-- what can be made sure of is counted exactly if the reading is at least the sure chance with
secret lots, on all tables of chances.

* `f`: the reading

The result is an equivalence. -/
theorem countsSure_iff (f : Reading) : AxiomCountsSure f ↔
    ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M : A → B → ℝ),
      Chances M → sureHidden M ≤ f A B M :=
  ⟨fun h A B _ _ _ _ M hM =>
    let ⟨x, hx, h1⟩ := (sureHidden_spec M).1
    h A B M x _ hM hx h1,
  fun h A B _ _ _ _ M _ _ hM hx h1 => (le_sureHidden hx h1).trans (h A B M hM)⟩

/-- the mean of a table if both sides draw independently, as a mean over the lot of the others.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `x`: the lot of the person: a weight for each own option
* `y`: the lot of the others: a weight for each of their options
* `M`: the chance of the goal for each pair of options

The result is an equation. -/
theorem sum_apart {A B : Type} [Fintype A] [Fintype B] (x : A → ℝ) (y : B → ℝ) (M : A → B → ℝ) :
    ∑ k : A × B, x k.1 * y k.2 * M k.1 k.2 = ∑ b, y b * ownMix x M b := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [ownMix, mul_sum]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

/-- the sure chances of both sides, with secret lots, can be reached at once: both play the lot that
makes their number sure.

The result: `hidden` has the axiom. -/
theorem hidden_atOnce : AxiomAtOnce hidden := by
  intro A B _ _ _ _ M N _ _
  obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec M
  obtain ⟨⟨y, hy, h2⟩, _⟩ := sureHidden_spec fun b a => N a b
  refine ⟨fun k => x k.1 * y k.2, prodLaw hx hy, ?_, ?_⟩
  · exact (sum_apart x y M).symm ▸ le_mean hy h1
  · rw [sum_apart x y N, mix_swap]
    exact le_mean hx h2

/-- **The only reading that counts what can be made sure of and that both sides can reach at once**
is the sure chance with secret lots. Reason: if the others want the opposite goal, the two numbers
add up to 1 at most, and what the others can make sure of is 1 minus the sure chance of the person.

* `f`: the reading

The result is an equivalence. -/
theorem atOnce_iff (f : Reading) :
    (AxiomCountsSure f ∧ AxiomAtOnce f) ↔ SameOnChances f hidden := by
  constructor
  · rintro ⟨h1, h2⟩ A B _ _ _ _ M hM
    have h1' := (countsSure_iff f).1 h1
    refine le_antisymm ?_ (h1' A B M hM)
    have hN : Chances fun a b => 1 - M a b := fun a b => by
      constructor <;> linarith [(hM a b).1, (hM a b).2]
    obtain ⟨σ, hσ, g1, g2⟩ := h2 A B M _ hM hN
    have g3 := h1' B A (fun b a => 1 - M a b) fun b a => hN a b
    rw [sureHidden_opposite] at g3
    have e : ∑ k : A × B, σ k * (1 - M k.1 k.2) = 1 - ∑ k, σ k * M k.1 k.2 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, hσ.2]
    rw [e] at g2
    change f A B M ≤ sureHidden M
    linarith
  · intro h
    refine ⟨(countsSure_iff f).2 fun A B _ _ _ _ M hM => (h A B M hM).ge,
      fun A B _ _ _ _ M N hM hN => ?_⟩
    rw [h A B M hM, h B A _ fun b a => hN a b]
    exact hidden_atOnce A B M N hM hN

/-- a reading that uses a belief counts at least what can be made sure of: the best answer to a
belief is at least as good as a lot that works against everything.

* `β`: the belief about the others (implicit)
* `hβ`: `β.Ok`

The result: the reading has the axiom. -/
theorem believed_countsSure {β : Belief} (hβ : β.Ok) : AxiomCountsSure (believed β) :=
  fun A B _ _ _ _ M x c _ hx h => by
    refine (le_mean (hβ B) h).trans ((mix_swap x (β B) M).trans_le ?_)
    exact mean_le hx (bestMean_spec (β B) M).1

/-- **With a belief both sides cannot always get their numbers at once**, whatever the belief is.
For otherwise the reading would be the sure chance by `atOnce_iff`, and that one does not add up.

* `β`: the belief about the others (implicit)
* `hβ`: `β.Ok`

The result: the reading does not have the axiom. -/
theorem believed_not_atOnce {β : Belief} (hβ : β.Ok) : ¬ AxiomAtOnce (believed β) := fun h => by
  have e := (atOnce_iff _).1 ⟨believed_countsSure hβ, h⟩
  obtain ⟨g1, _, _, g4⟩ := hidden_axioms
  refine not_adds_of_others (f := believed β) (g1.congr e) (AxiomOthers.congr e ?_)
    (believed_axioms hβ).2.2.2.2
  intro A B B' _ _ _ _ _ _ j M hM
  classical
  have := g4 A B B' (fun b => Pi.single (j b) 1) M hM fun b => point_law (j b)
  refine this.trans_eq (congrArg _ (funext fun a => funext fun b => ?_))
  simp [otherMix, Pi.single_apply]

/-! ## matching pennies -/

/-- **matching pennies**: both sides show heads or tails; the person reaches the goal if both show
the same.

* `a`: the side that the person shows
* `b`: the side that the others show

The result is 1 if the two options are the same and 0 otherwise. -/
noncomputable def pennies (a b : Bool) : ℝ := if a = b then 1 else 0

/-- the table of matching pennies has entries between 0 and 1.

The result: `Chances pennies`. -/
theorem pennies_chances : Chances pennies := fun a b => by
  unfold pennies
  split_ifs <;> simp

/-- a fair coin is a law.

The result: 1/2 for each of the two sides is a law. -/
theorem even_law : IsLaw fun _ : Bool => (1 / 2 : ℝ) := ⟨fun _ => by norm_num, by norm_num⟩

/-- **three numbers for the same game**: in matching pennies the sure chance is 0 if the others see
the option of the person, 1/2 if nobody sees the lot of the other side, and 1 if the person sees the
option of the others.

The result: the three equations. -/
theorem pennies_values : sureShown pennies = 0 ∧ sureHidden pennies = 1 / 2 ∧
    sureSeeing pennies = 1 := by
  refine ⟨le_antisymm (sureShown_le fun a => ⟨!a, by cases a <;> simp [pennies]⟩)
    (le_sureShown true fun b => (pennies_chances true b).1),
    sureHidden_eq even_law even_law (fun b => ?_) (fun a => ?_),
    le_antisymm (sureSeeing_le true fun a => (pennies_chances a true).2)
      (le_sureSeeing fun b => ⟨b, by simp [pennies]⟩)⟩
  · cases b <;> simp [ownMix, pennies]
  · cases a <;> simp [otherMix, pennies]

/-- the reading for a person who sees what the others do counts at least what can be made sure of.

The result: `seeing` has the axiom. -/
theorem seeing_countsSure : AxiomCountsSure seeing := fun A B _ _ _ _ M _ c _ hx h => by
  obtain ⟨b, hb⟩ := (sureSeeing_spec M).1
  exact (h b).trans (mean_le hx hb)

/-- if each side is credited with an answer to what the other side does, both numbers cannot always
be reached at once: in matching pennies both would be 1.

The result: `seeing` does not have the axiom. -/
theorem seeing_not_atOnce : ¬ AxiomAtOnce seeing := fun h => by
  have e := (atOnce_iff _).1 ⟨seeing_countsSure, h⟩ Bool Bool pennies pennies_chances
  have e' : sureSeeing pennies = sureHidden pennies := e
  rw [pennies_values.2.2, pennies_values.2.1] at e'
  norm_num at e'

/-- **the order of the three readings**: to be seen is worth at most as much as a secret lot, and a
secret lot at most as much as to see the others.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options

The result: the two inequalities. -/
theorem sureShown_le_hidden {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (M : A → B → ℝ) : sureShown M ≤ sureHidden M ∧ sureHidden M ≤ sureSeeing M := by
  classical
  constructor
  · obtain ⟨a, ha⟩ := (sureShown_spec M).1
    exact le_sureHidden (point_law a) fun b => by simpa [ownMix, Pi.single_apply] using ha b
  · obtain ⟨b, hb⟩ := (sureSeeing_spec M).1
    exact sureHidden_le (point_law b) fun a => by simpa [otherMix, Pi.single_apply] using hb a

/-- the sure chances of both sides, each if seen, can be reached at once.

The result: `shown` has the axiom. -/
theorem shown_atOnce : AxiomAtOnce shown := fun A B _ _ _ _ M N hM hN => by
  obtain ⟨σ, hσ, h1, h2⟩ := hidden_atOnce A B M N hM hN
  exact ⟨σ, hσ, (sureShown_le_hidden M).1.trans h1, (sureShown_le_hidden _).1.trans h2⟩

/-! ## any number of persons -/

section Several

variable {I : Type} [Fintype I] [DecidableEq I] {A : I → Type} [∀ i, Fintype (A i)]

/-- all persons draw independently: the chance of a list of options is the product of the chances of
the entries.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `A`: for each person, the options (implicit)
* `x`: for each person, a lot over the own options
* `a`: a list of options, one for each person

The result is a number. -/
noncomputable def apart (x : ∀ i, A i → ℝ) (a : ∀ i, A i) : ℝ := ∏ i, x i (a i)

/-- if each person has a law, the products are a law on the lists of options.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `A`: for each person, the options (implicit)
* `[(i : I) → Fintype (A i)]`: each person has finitely many options
* `x`: for each person, a lot over the own options (implicit)
* `hx`: `∀ (i : I), IsLaw (x i)`

The result: `apart x` is a law. -/
theorem apart_law {x : ∀ i, A i → ℝ} (hx : ∀ i, IsLaw (x i)) : IsLaw (apart x) := by
  refine ⟨fun a => prod_nonneg fun i _ => (hx i).1 _, ?_⟩
  have := Finset.prod_univ_sum (fun i => (univ : Finset (A i))) fun i a => x i a
  simp only [(hx _).2, prod_const_one, Fintype.piFinset_univ] at this
  exact this.symm

/-- if all persons draw independently and person `i` then draws once more, nothing changes in the
mean.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `A`: for each person, the options (implicit)
* `[(i : I) → Fintype (A i)]`: each person has finitely many options
* `x`: for each person, a lot over the own options (implicit)
* `hx`: `∀ (i : I), IsLaw (x i)`
* `i`: a person
* `M`: the chance of the goal for each list of options

The result is an equation. -/
theorem draw_again {x : ∀ i, A i → ℝ} (hx : ∀ i, IsLaw (x i)) (i : I) (M : (∀ j, A j) → ℝ) :
    ∑ r, apart x r * ∑ a, x i a * M (Function.update r i a) = ∑ r, apart x r * M r := by
  have e1 : ∑ r, apart x r * ∑ a, x i a * M (Function.update r i a) =
      ∑ k : (∀ j, A j) × A i, apart x k.1 * x i k.2 * M (Function.update k.1 i k.2) := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun r _ => by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  have e2 : ∑ r, apart x r * M r = ∑ k : (∀ j, A j) × A i, apart x k.1 * x i k.2 * M k.1 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun r _ => ?_
    calc apart x r * M r = (∑ a, x i a) * (apart x r * M r) := by rw [(hx i).2, one_mul]
      _ = _ := by rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
  let s : (∀ j, A j) × A i → (∀ j, A j) × A i := fun k => (Function.update k.1 i k.2, k.1 i)
  have hs : Function.Involutive s := fun k => by
    refine Prod.ext ?_ ?_
    · simp [s]
    · simp [s]
  rw [e1, e2, ← Equiv.sum_comp hs.toPerm fun k : (∀ j, A j) × A i =>
    apart x k.1 * x i k.2 * M k.1]
  refine sum_congr rfl fun k _ => ?_
  have w : apart x (Function.update k.1 i k.2) * x i (k.1 i) = apart x k.1 * x i k.2 := by
    unfold apart
    rw [← mul_prod_erase univ (fun j => x j (Function.update k.1 i k.2 j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => x j (k.1 j)) (mem_univ i), Function.update_self,
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
    ring
  change _ = apart x (Function.update k.1 i k.2) * x i (k.1 i) * M (Function.update k.1 i k.2)
  rw [w]

variable [∀ i, Nonempty (A i)]

/-- **what person `i` can make sure of**: the sure chance with secret lots in the game of this
person against all others together. The options of the others are given by a whole list of options,
whose entry for `i` is replaced by the choice of `i`.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `A`: for each person, the options (implicit)
* `[(i : I) → Fintype (A i)]`: each person has finitely many options
* `[∀ (i : I), Nonempty (A i)]`: each person has at least one option
* `M`: the chance of the goal for each list of options
* `i`: a person

The result is a number. -/
noncomputable def sureOf (M : (∀ j, A j) → ℝ) (i : I) : ℝ :=
  sureHidden fun (a : A i) (r : ∀ j, A j) => M (Function.update r i a)

/-- **The sure chances of all persons can be reached at once**, one goal for each person: all play
the lot that makes their number sure.

* `I`: the persons (implicit)
* `[Fintype I]`: finitely many persons
* `[DecidableEq I]`: it can be decided whether two persons are the same
* `A`: for each person, the options (implicit)
* `[(i : I) → Fintype (A i)]`: each person has finitely many options
* `[∀ (i : I), Nonempty (A i)]`: each person has at least one option
* `M`: for each person, the chance of the own goal for each list of options

The result: a law on the lists of options that gives each person at least the sure chance. -/
theorem everybody_atOnce (M : I → (∀ j, A j) → ℝ) :
    ∃ σ : (∀ j, A j) → ℝ, IsLaw σ ∧ ∀ i, sureOf (M i) i ≤ ∑ r, σ r * M i r := by
  have h := fun i => (sureHidden_spec fun (a : A i) (r : ∀ j, A j) =>
    M i (Function.update r i a)).1
  choose x hx h1 using h
  refine ⟨apart x, apart_law hx, fun i => ?_⟩
  rw [← draw_again hx i (M i)]
  exact le_mean (apart_law hx) (h1 i)

end Several

/-! ## three persons vote -/

/-- three persons vote for or against something; the entry is 1 if the majority decides as `g` says.

* `g`: the result that counts
* `a`: the three votes

The result is 1 or 0. -/
noncomputable def voteFor (g : Bool) (a : Fin 3 → Bool) : ℝ :=
  if ((a 0 && a 1) || (a 0 && a 2) || (a 1 && a 2)) = g then 1 else 0

/-- the entries of `voteFor` are not negative.

* `g`: the result that counts
* `a`: the three votes

The result is an inequality. -/
theorem voteFor_nonneg (g : Bool) (a : Fin 3 → Bool) : 0 ≤ voteFor g a := by
  unfold voteFor
  split_ifs <;> simp

/-- in a vote of three persons nobody alone can make any result sure, for the two other ones can
outvote each person.

* `i`: a person
* `g`: the result that counts

The result: the sure chance is 0. -/
theorem vote_sure (i : Fin 3) (g : Bool) : sureOf (voteFor g) i = 0 := by
  obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec
    fun (a : Bool) (r : Fin 3 → Bool) => voteFor g (Function.update r i a)
  apply le_antisymm
  · refine (h1 fun _ => !g).trans_eq (sum_eq_zero fun a _ => ?_)
    have : voteFor g (Function.update (fun _ => !g) i a) = 0 := by
      fin_cases i <;> cases a <;> cases g <;> simp [voteFor, Function.update]
    exact (congrArg (x a * ·) this).trans (mul_zero _)
  · exact le_sureHidden hx fun r => sum_nonneg fun a _ => mul_nonneg (hx.1 a)
      (voteFor_nonneg g _)

/-- **more than the sure chances can be shared out** if there are three persons: with a common coin,
"yes" and "no" each win with chance 1/2, though nobody can make sure of anything.

The result: a law on the lists of votes that gives each of the two results the chance 1/2. -/
theorem vote_atOnce : ∃ σ : (Fin 3 → Bool) → ℝ, IsLaw σ ∧
    ∀ g, ∑ a, σ a * voteFor g a = 1 / 2 := by
  let σ : (Fin 3 → Bool) → ℝ := fun a => (if a = (fun _ => true) then 1 / 2 else 0) +
    if a = (fun _ => false) then 1 / 2 else 0
  refine ⟨σ, ⟨fun a => add_nonneg ?_ ?_, ?_⟩, fun g => ?_⟩
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · simp only [σ, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    norm_num
  · simp only [σ, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    cases g <;> simp [voteFor]

end SafeAgents.Others
