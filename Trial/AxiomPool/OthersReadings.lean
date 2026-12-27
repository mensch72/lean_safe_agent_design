import Trial.AxiomPool.OthersValue

/-!
# Which number describes what a person can reach while others act, too

A **reading** gives one number for each game of a person against the others (`Reading`): the chance
of the goal that is to count. It gets the table of the chances for all pairs of options, and nothing
else. All axioms speak only of tables with entries between 0 and 1 (`Chances`).

**Four axioms** that all readings of caution share:

* `AxiomSure`: if the chance is `c` whatever anybody does, the reading is `c`;
* `AxiomRise`: if no chance falls, the reading does not fall;
* `AxiomOwn`: with only some of the own options the reading is not higher;
* `AxiomOthers`: if the others keep only some of their options, the reading is not lower.

`between`: they leave an interval. Its lower end `sureShown` is what the person can make sure of if
the others see the own option first (the best of the least chances). Its upper end `sureSeeing` is
what the person can make sure of after a look at what the others do (the least of the best chances).

**Who sees what** picks one point (each list of axioms holds for exactly one reading):

| further axiom | reading | theorem |
|---|---|---|
| one own option gives as much as all of them (`AxiomShown`) | `sureShown` | `shown_iff` |
| one option of the others prevents as much as all (`AxiomSeeing`) | `sureSeeing` | `seeing_iff` |
| options that are lots add nothing new (see below) | `sureHidden` | `hidden_iff` |

The last line means two axioms, `AxiomOwnLots` for the person and `AxiomOthersLots` for the others.
They take the place of `AxiomOwn` and `AxiomOthers`. This is a version of a theorem of Vilkas
(1963), who asks that the two sides are treated alike in the place of `AxiomOthersLots`; see also
Norde and Voorneveld (2004).

**Goals that name the own option** (`named_goal`): if the goal is "I take the option `a`, and then
this happens", as for the waypoints of the published note, the interval is a point. Each reading
that has the four axioms then gives the least chance over all options of the others, and it does not
matter who sees what.

`OthersNeeded.lean` shows that none of the axioms can be left out. `OthersBelief.lean` has the
readings that use a belief about the others.
-/

namespace SafeAgents.Others

open Finset

/-- **a reading**: one number for each table of chances, for any finite lists `A` of options of the
person and `B` of options of the others.

The result is a type; its elements are functions that take the two lists and the table. -/
abbrev Reading : Type 1 :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B], (A → B → ℝ) → ℝ

/-- all entries of a table are chances, that is, numbers between 0 and 1.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `M`: the chance of the goal for each pair of options

The result is a statement. -/
def Chances {A B : Type} (M : A → B → ℝ) : Prop := ∀ a b, 0 ≤ M a b ∧ M a b ≤ 1

/-- two readings give the same number for each table of chances.

* `f`: a reading
* `g`: a second reading

The result is a statement. -/
def SameOnChances (f g : Reading) : Prop :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M : A → B → ℝ),
    Chances M → f A B M = g A B M

/-! ## axioms -/

/-- **a sure chance counts as it is**: if the chance of the goal is `c` whatever anybody does, the
reading is `c`.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomSure (f : Reading) : Prop :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (c : ℝ),
    0 ≤ c → c ≤ 1 → f A B (fun _ _ => c) = c

/-- **higher chances never lower the number**: if no entry of a table is higher than in a second
one, the reading of the second one is at least as high.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomRise (f : Reading) : Prop :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M N : A → B → ℝ),
    Chances M → Chances N → (∀ a b, M a b ≤ N a b) → f A B M ≤ f A B N

/-- **fewer own options never help**: if the person can choose only among the options `i a'` of a
list, some of them perhaps named twice, the reading is not higher than for the whole list.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomOwn (f : Reading) : Prop :=
  ∀ (A A' B : Type) [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A'] [Fintype B] [Nonempty B]
    (i : A' → A) (M : A → B → ℝ), Chances M → f A' B (fun a b => M (i a) b) ≤ f A B M

/-- **fewer options of the others never hurt**: if the others can choose only among the options `j
b'` of their list, the reading is not lower than for the whole list.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomOthers (f : Reading) : Prop :=
  ∀ (A B B' : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype B'] [Nonempty B']
    (j : B' → B) (M : A → B → ℝ), Chances M → f A B M ≤ f A B' (fun a b => M a (j b))

/-- **own lots add nothing new**: if each option in a second list of the person is a lot over the
options in the first list, the reading for the second list is not higher. With lots that pick one
option for certain this is `AxiomOwn`.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomOwnLots (f : Reading) : Prop :=
  ∀ (A A' B : Type) [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A'] [Fintype B] [Nonempty B]
    (x : A' → A → ℝ) (M : A → B → ℝ), Chances M → (∀ a, IsLaw (x a)) →
      f A' B (fun a b => ownMix (x a) M b) ≤ f A B M

/-- **lots of the others add nothing new**: if each option in a second list of the others is a lot
over their options in the first list, the reading for the second list is not lower. With lots that
pick one option for certain this is `AxiomOthers`.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomOthersLots (f : Reading) : Prop :=
  ∀ (A B B' : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype B'] [Nonempty B']
    (y : B' → B → ℝ) (M : A → B → ℝ), Chances M → (∀ b, IsLaw (y b)) →
      f A B M ≤ f A B' (fun a b => otherMix (y b) M a)

/-- **one own option is enough**: some option of the person, taken alone, has a reading at least as
high as all of them together. So a choice that the others cannot foresee is worth nothing. This fits
if the others see what the person does before they act.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomShown (f : Reading) : Prop :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M : A → B → ℝ),
    Chances M → ∃ a, f A B M ≤ f Unit B (fun _ b => M a b)

/-- **one option of the others is enough**: some option of the others, taken alone, has a reading at
most as high as all of them together. This fits if the person sees what the others do before
choosing.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomSeeing (f : Reading) : Prop :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M : A → B → ℝ),
    Chances M → ∃ b, f A Unit (fun a _ => M a b) ≤ f A B M

/-! ## transport -/

section Congr

variable {f g : Reading}

/-- lots of the person over rows of chances give chances.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `A'`: the new options (implicit)
* `[Fintype A]`: finitely many options of the person
* `M`: the chance of the goal for each pair of options (implicit)
* `hM`: `Chances M`
* `x`: for each new option, a lot over the options of the person (implicit)
* `hx`: `∀ (a : A'), IsLaw (x a)`

The result: the new table has entries between 0 and 1. -/
theorem Chances.mix {A B A' : Type} [Fintype A] {M : A → B → ℝ} (hM : Chances M)
    {x : A' → A → ℝ} (hx : ∀ a, IsLaw (x a)) : Chances fun a b => ownMix (x a) M b :=
  fun a b => ⟨le_mean (hx a) fun k => (hM k b).1, mean_le (hx a) fun k => (hM k b).2⟩

/-- lots of the others over columns of chances give chances.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `B'`: the new options (implicit)
* `[Fintype B]`: finitely many options of the others
* `M`: the chance of the goal for each pair of options (implicit)
* `hM`: `Chances M`
* `y`: for each new option, a lot over the options of the others (implicit)
* `hy`: `∀ (b : B'), IsLaw (y b)`

The result: the new table has entries between 0 and 1. -/
theorem Chances.mix' {A B B' : Type} [Fintype B] {M : A → B → ℝ} (hM : Chances M)
    {y : B' → B → ℝ} (hy : ∀ b, IsLaw (y b)) : Chances fun a b => otherMix (y b) M a :=
  fun a b => ⟨le_mean (hy b) fun k => (hM a k).1, mean_le (hy b) fun k => (hM a k).2⟩

/-- a table that takes its rows and columns from a table of chances is a table of chances.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `A'`: the rows of the new table (implicit)
* `B'`: the columns of the new table (implicit)
* `M`: the chance of the goal for each pair of options (implicit)
* `hM`: `Chances M`
* `i`: which option of the person stands in each new row
* `j`: which option of the others stands in each new column

The result: the new table has entries between 0 and 1. -/
theorem Chances.sub {A B A' B' : Type} {M : A → B → ℝ} (hM : Chances M) (i : A' → A) (j : B' → B) :
    Chances fun a b => M (i a) (j b) := fun a b => hM (i a) (j b)

/-- the axiom reads only tables of chances, so it passes from one reading to another one that agrees
with it there.

* `f`: the reading (implicit)
* `g`: a second reading (implicit)
* `h`: `SameOnChances f g`
* `hg`: `AxiomSure g`

The result: `f` has the axiom. -/
theorem AxiomSure.congr (h : SameOnChances f g) (hg : AxiomSure g) : AxiomSure f :=
  fun A B _ _ _ _ c h0 h1 => (h A B _ fun _ _ => ⟨h0, h1⟩).trans (hg A B c h0 h1)

/-- the axiom passes to a reading that agrees on tables of chances.

* `f`: the reading (implicit)
* `g`: a second reading (implicit)
* `h`: `SameOnChances f g`
* `hg`: `AxiomRise g`

The result: `f` has the axiom. -/
theorem AxiomRise.congr (h : SameOnChances f g) (hg : AxiomRise g) : AxiomRise f :=
  fun A B _ _ _ _ M N hM hN hMN => by rw [h A B M hM, h A B N hN]; exact hg A B M N hM hN hMN

/-- the axiom passes to a reading that agrees on tables of chances.

* `f`: the reading (implicit)
* `g`: a second reading (implicit)
* `h`: `SameOnChances f g`
* `hg`: `AxiomOwn g`

The result: `f` has the axiom. -/
theorem AxiomOwn.congr (h : SameOnChances f g) (hg : AxiomOwn g) : AxiomOwn f :=
  fun A A' B _ _ _ _ _ _ i M hM => by
    rw [h A B M hM, h A' B (fun a b => M (i a) b) (hM.sub i id)]; exact hg A A' B i M hM

/-- the axiom passes to a reading that agrees on tables of chances.

* `f`: the reading (implicit)
* `g`: a second reading (implicit)
* `h`: `SameOnChances f g`
* `hg`: `AxiomOthers g`

The result: `f` has the axiom. -/
theorem AxiomOthers.congr (h : SameOnChances f g) (hg : AxiomOthers g) : AxiomOthers f :=
  fun A B B' _ _ _ _ _ _ j M hM => by
    rw [h A B M hM, h A B' (fun a b => M a (j b)) (hM.sub id j)]; exact hg A B B' j M hM

/-- the axiom passes to a reading that agrees on tables of chances.

* `f`: the reading (implicit)
* `g`: a second reading (implicit)
* `h`: `SameOnChances f g`
* `hg`: `AxiomOwnLots g`

The result: `f` has the axiom. -/
theorem AxiomOwnLots.congr (h : SameOnChances f g) (hg : AxiomOwnLots g) : AxiomOwnLots f :=
  fun A A' B _ _ _ _ _ _ x M hM hx => by
    rw [h A B M hM, h A' B _ (hM.mix hx)]; exact hg A A' B x M hM hx

/-- the axiom passes to a reading that agrees on tables of chances.

* `f`: the reading (implicit)
* `g`: a second reading (implicit)
* `h`: `SameOnChances f g`
* `hg`: `AxiomOthersLots g`

The result: `f` has the axiom. -/
theorem AxiomOthersLots.congr (h : SameOnChances f g) (hg : AxiomOthersLots g) :
    AxiomOthersLots f := fun A B B' _ _ _ _ _ _ y M hM hy => by
  rw [h A B M hM, h A B' _ (hM.mix' hy)]; exact hg A B B' y M hM hy

/-- the axiom passes to a reading that agrees on tables of chances.

* `f`: the reading (implicit)
* `g`: a second reading (implicit)
* `h`: `SameOnChances f g`
* `hg`: `AxiomShown g`

The result: `f` has the axiom. -/
theorem AxiomShown.congr (h : SameOnChances f g) (hg : AxiomShown g) : AxiomShown f :=
  fun A B _ _ _ _ M hM => by
    obtain ⟨a, ha⟩ := hg A B M hM
    refine ⟨a, ?_⟩
    rw [h A B M hM, h Unit B (fun _ b => M a b) (hM.sub (fun _ : Unit => a) id)]; exact ha

/-- the axiom passes to a reading that agrees on tables of chances.

* `f`: the reading (implicit)
* `g`: a second reading (implicit)
* `h`: `SameOnChances f g`
* `hg`: `AxiomSeeing g`

The result: `f` has the axiom. -/
theorem AxiomSeeing.congr (h : SameOnChances f g) (hg : AxiomSeeing g) : AxiomSeeing f :=
  fun A B _ _ _ _ M hM => by
    obtain ⟨b, hb⟩ := hg A B M hM
    refine ⟨b, ?_⟩
    rw [h A B M hM, h A Unit (fun a _ => M a b) (hM.sub id fun _ : Unit => b)]; exact hb

end Congr

/-! ## the readings -/

section Values

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- **the sure chance if the others see the own option first**: for each option of the person take
the least chance over all options of the others, then the best of these numbers.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options

The result is a number. -/
noncomputable def sureShown (M : A → B → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun a => univ.inf' univ_nonempty fun b => M a b

/-- **the sure chance if the person sees the option of the others first**: for each option of the
others take the best chance over all own options, then the least of these numbers.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options

The result is a number. -/
noncomputable def sureSeeing (M : A → B → ℝ) : ℝ :=
  univ.inf' univ_nonempty fun b => univ.sup' univ_nonempty fun a => M a b

/-- some own option gives at least the number `sureShown M` against all options of the others, and
against each own option the others have one that allows no more.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options

The result: the two statements. -/
theorem sureShown_spec (M : A → B → ℝ) :
    (∃ a, ∀ b, sureShown M ≤ M a b) ∧ ∀ a, ∃ b, M a b ≤ sureShown M := by
  constructor
  · obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := A))
      fun a => univ.inf' univ_nonempty fun b => M a b
    exact ⟨a, fun b => ha.trans_le (inf'_le _ (mem_univ b))⟩
  · intro a
    obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := B)) fun b => M a b
    exact ⟨b, hb.symm.trans_le (le_sup' (fun a => univ.inf' univ_nonempty fun b => M a b)
      (mem_univ a))⟩

/-- some option of the others allows at most the number `sureSeeing M`, whatever the person does,
and to each option of the others the person has an answer that gives at least this number.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options

The result: the two statements. -/
theorem sureSeeing_spec (M : A → B → ℝ) :
    (∃ b, ∀ a, M a b ≤ sureSeeing M) ∧ ∀ b, ∃ a, sureSeeing M ≤ M a b := by
  constructor
  · obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := B))
      fun b => univ.sup' univ_nonempty fun a => M a b
    exact ⟨b, fun a => (le_sup' (fun a => M a b) (mem_univ a)).trans_eq hb.symm⟩
  · intro b
    obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := A)) fun a => M a b
    exact ⟨a, (inf'_le (fun b => univ.sup' univ_nonempty fun a => M a b) (mem_univ b)).trans_eq ha⟩

/-- what one own option gives against all options of the others is at most `sureShown M`.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options (implicit)
* `v`: a number (implicit)
* `a`: an option of the person
* `h`: `∀ (b : B), v ≤ M a b`

The result is an inequality. -/
theorem le_sureShown {M : A → B → ℝ} {v : ℝ} (a : A) (h : ∀ b, v ≤ M a b) : v ≤ sureShown M :=
  let ⟨b, hb⟩ := (sureShown_spec M).2 a
  (h b).trans hb

/-- if the others have an answer to each own option that allows at most `v`, then `sureShown M` is
at most `v`.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options (implicit)
* `v`: a number (implicit)
* `h`: `∀ (a : A), ∃ b, M a b ≤ v`

The result is an inequality. -/
theorem sureShown_le {M : A → B → ℝ} {v : ℝ} (h : ∀ a, ∃ b, M a b ≤ v) : sureShown M ≤ v :=
  let ⟨a, ha⟩ := (sureShown_spec M).1
  let ⟨b, hb⟩ := h a
  (ha b).trans hb

/-- if some option of the others allows at most `v`, then `sureSeeing M` is at most `v`.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options (implicit)
* `v`: a number (implicit)
* `b`: an option of the others
* `h`: `∀ (a : A), M a b ≤ v`

The result is an inequality. -/
theorem sureSeeing_le {M : A → B → ℝ} {v : ℝ} (b : B) (h : ∀ a, M a b ≤ v) : sureSeeing M ≤ v :=
  let ⟨a, ha⟩ := (sureSeeing_spec M).2 b
  ha.trans (h a)

/-- if the person has an answer to each option of the others that gives at least `v`, then
`sureSeeing M` is at least `v`.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options (implicit)
* `v`: a number (implicit)
* `h`: `∀ (b : B), ∃ a, v ≤ M a b`

The result is an inequality. -/
theorem le_sureSeeing {M : A → B → ℝ} {v : ℝ} (h : ∀ b, ∃ a, v ≤ M a b) : v ≤ sureSeeing M :=
  let ⟨b, hb⟩ := (sureSeeing_spec M).1
  let ⟨a, ha⟩ := h b
  ha.trans (hb a)

end Values

/-- the reading `sureShown`, as a function of the two lists and the table.

The result is a reading. -/
noncomputable def shown : Reading := fun _ _ _ _ _ _ M => sureShown M
/-- the reading `sureSeeing`, as a function of the two lists and the table.

The result is a reading. -/
noncomputable def seeing : Reading := fun _ _ _ _ _ _ M => sureSeeing M
/-- the reading `sureHidden`, as a function of the two lists and the table.

The result is a reading. -/
noncomputable def hidden : Reading := fun _ _ _ _ _ _ M => sureHidden M

/-! ## four axioms leave an interval -/

/-- **The four axioms leave an interval**: each reading that has them lies between what the person
can make sure of when seen and what the person can make sure of when seeing.

* `f`: the reading (implicit)
* `h1`: `AxiomSure f`
* `h2`: `AxiomRise f`
* `h3`: `AxiomOwn f`
* `h4`: `AxiomOthers f`
* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options (implicit)
* `hM`: `Chances M`

The result: the two inequalities. -/
theorem between {f : Reading} (h1 : AxiomSure f) (h2 : AxiomRise f) (h3 : AxiomOwn f)
    (h4 : AxiomOthers f) {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {M : A → B → ℝ} (hM : Chances M) : sureShown M ≤ f A B M ∧ f A B M ≤ sureSeeing M := by
  constructor
  · obtain ⟨a, ha⟩ := (sureShown_spec M).1
    obtain ⟨b, hb⟩ := (sureShown_spec M).2 a
    have c0 : 0 ≤ sureShown M := le_sureShown a fun b => (hM a b).1
    have c1 : sureShown M ≤ 1 := (ha b).trans (hM a b).2
    calc sureShown M = f Unit B fun _ _ => sureShown M := (h1 Unit B _ c0 c1).symm
      _ ≤ f Unit B fun _ b => M a b := h2 Unit B _ _ (fun _ _ => ⟨c0, c1⟩)
        (hM.sub (fun _ : Unit => a) id) fun _ b => ha b
      _ ≤ f A B M := h3 A Unit B (fun _ => a) M hM
  · obtain ⟨b, hb⟩ := (sureSeeing_spec M).1
    obtain ⟨a, ha⟩ := (sureSeeing_spec M).2 b
    have c0 : 0 ≤ sureSeeing M := (hM a b).1.trans (hb a)
    have c1 : sureSeeing M ≤ 1 := ha.trans (hM a b).2
    calc f A B M ≤ f A Unit fun a _ => M a b := h4 A B Unit (fun _ => b) M hM
      _ ≤ f A Unit fun _ _ => sureSeeing M := h2 A Unit _ _ (hM.sub id fun _ : Unit => b)
        (fun _ _ => ⟨c0, c1⟩) fun a _ => hb a
      _ = sureSeeing M := h1 A Unit _ c0 c1

/-! ## who sees what -/

/-- for a goal that names the own option `a`, the sure chance when seen is the least chance over the
options of the others.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `[DecidableEq A]`: it can be decided whether two options of the person are the same
* `a`: the option of the person that the goal names
* `q`: the chance of the goal for each option of the others, if the person takes the option `a`
  (implicit)
* `hq`: `∀ (b : B), 0 ≤ q b`

The result is an equation. -/
theorem named_shown {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [DecidableEq A] (a : A) {q : B → ℝ} (hq : ∀ b, 0 ≤ q b) :
    sureShown (fun a' b => if a' = a then q b else 0) = univ.inf' univ_nonempty q := by
  obtain ⟨b₀, _, h₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := B)) q
  apply le_antisymm
  · refine sureShown_le fun a' => ⟨b₀, ?_⟩
    rw [h₀]
    split_ifs
    exacts [le_rfl, hq b₀]
  · refine le_sureShown a fun b => ?_
    exact (inf'_le q (mem_univ b)).trans_eq (ite_eq_left rfl).symm

/-- for a goal that names the own option `a`, the sure chance when seeing is the least chance over
the options of the others, too.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `[DecidableEq A]`: it can be decided whether two options of the person are the same
* `a`: the option of the person that the goal names
* `q`: the chance of the goal for each option of the others, if the person takes the option `a`
  (implicit)
* `hq`: `∀ (b : B), 0 ≤ q b`

The result is an equation. -/
theorem named_seeing {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [DecidableEq A] (a : A) {q : B → ℝ} (hq : ∀ b, 0 ≤ q b) :
    sureSeeing (fun a' b => if a' = a then q b else 0) = univ.inf' univ_nonempty q := by
  obtain ⟨b₀, _, h₀⟩ := exists_mem_eq_inf' (univ_nonempty (α := B)) q
  apply le_antisymm
  · refine sureSeeing_le b₀ fun a' => ?_
    rw [h₀]
    split_ifs
    exacts [le_rfl, hq b₀]
  · refine le_sureSeeing fun b => ⟨a, ?_⟩
    exact (inf'_le q (mem_univ b)).trans_eq (ite_eq_left rfl).symm

/-- **Goals that name the own option**: if the goal is reached only with the option `a`, each
reading with the four axioms gives the least chance over what the others may do.

* `f`: the reading (implicit)
* `h1`: `AxiomSure f`
* `h2`: `AxiomRise f`
* `h3`: `AxiomOwn f`
* `h4`: `AxiomOthers f`
* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `[DecidableEq A]`: it can be decided whether two options of the person are the same
* `a`: the option of the person that the goal names
* `q`: the chance of the goal for each option of the others, if the person takes the option `a`
  (implicit)
* `hq`: `∀ (b : B), 0 ≤ q b ∧ q b ≤ 1`

The result is an equation. -/
theorem named_goal {f : Reading} (h1 : AxiomSure f) (h2 : AxiomRise f) (h3 : AxiomOwn f)
    (h4 : AxiomOthers f) {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [DecidableEq A] (a : A) {q : B → ℝ} (hq : ∀ b, 0 ≤ q b ∧ q b ≤ 1) :
    f A B (fun a' b => if a' = a then q b else 0) = univ.inf' univ_nonempty q := by
  have hM : Chances fun a' b => if a' = a then q b else 0 := fun a' b => by
    dsimp only
    split_ifs
    exacts [hq b, ⟨le_rfl, zero_le_one⟩]
  obtain ⟨g1, g2⟩ := between h1 h2 h3 h4 hM
  rw [named_shown a fun b => (hq b).1] at g1
  rw [named_seeing a fun b => (hq b).1] at g2
  exact le_antisymm g2 g1

/-- what the person can make sure of when seen has the four axioms, and one own option is enough for
it.

The result: the five statements about `shown`. -/
theorem shown_axioms : AxiomSure shown ∧ AxiomRise shown ∧ AxiomOwn shown ∧ AxiomOthers shown ∧
    AxiomShown shown := by
  refine ⟨fun A B _ _ _ _ c _ _ => ?_, fun A B _ _ _ _ M N _ _ h => ?_,
    fun A A' B _ _ _ _ _ _ i M _ => ?_, fun A B B' _ _ _ _ _ _ j M _ => ?_,
    fun A B _ _ _ _ M _ => ?_⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    exact le_antisymm (sureShown_le fun _ => ⟨b, le_rfl⟩) (le_sureShown a fun _ => le_rfl)
  · obtain ⟨a, ha⟩ := (sureShown_spec M).1
    exact le_sureShown a fun b => (ha b).trans (h a b)
  · obtain ⟨a, ha⟩ := (sureShown_spec fun a b => M (i a) b).1
    exact le_sureShown (i a) ha
  · obtain ⟨a, ha⟩ := (sureShown_spec M).1
    exact le_sureShown a fun b => ha (j b)
  · obtain ⟨a, ha⟩ := (sureShown_spec M).1
    exact ⟨a, le_sureShown () ha⟩

/-- **If one own option is enough**: a reading has the four axioms and `AxiomShown` exactly if it is
`sureShown` on all tables of chances.

* `f`: the reading

The result is an equivalence. -/
theorem shown_iff (f : Reading) : (AxiomSure f ∧ AxiomRise f ∧ AxiomOwn f ∧ AxiomOthers f ∧
    AxiomShown f) ↔ SameOnChances f shown := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩ A B _ _ _ _ M hM
    refine le_antisymm ?_ (between h1 h2 h3 h4 hM).1
    obtain ⟨a, ha⟩ := h5 A B M hM
    refine ha.trans (((between h1 h2 h3 h4 (hM.sub (fun _ : Unit => a) id)).2).trans ?_)
    obtain ⟨b, hb⟩ := (sureShown_spec M).2 a
    exact sureSeeing_le b fun _ => hb
  · intro h
    obtain ⟨g1, g2, g3, g4, g5⟩ := shown_axioms
    exact ⟨g1.congr h, g2.congr h, g3.congr h, g4.congr h, g5.congr h⟩

/-- what the person can make sure of when seeing has the four axioms, and one option of the others
is enough for it.

The result: the five statements about `seeing`. -/
theorem seeing_axioms : AxiomSure seeing ∧ AxiomRise seeing ∧ AxiomOwn seeing ∧
    AxiomOthers seeing ∧ AxiomSeeing seeing := by
  refine ⟨fun A B _ _ _ _ c _ _ => ?_, fun A B _ _ _ _ M N _ _ h => ?_,
    fun A A' B _ _ _ _ _ _ i M _ => ?_, fun A B B' _ _ _ _ _ _ j M _ => ?_,
    fun A B _ _ _ _ M _ => ?_⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    exact le_antisymm (sureSeeing_le b fun _ => le_rfl) (le_sureSeeing fun _ => ⟨a, le_rfl⟩)
  · obtain ⟨b, hb⟩ := (sureSeeing_spec N).1
    exact sureSeeing_le b fun a => (h a b).trans (hb a)
  · obtain ⟨b, hb⟩ := (sureSeeing_spec M).1
    exact sureSeeing_le b fun a => hb (i a)
  · obtain ⟨b, hb⟩ := (sureSeeing_spec fun a b => M a (j b)).1
    exact sureSeeing_le (j b) hb
  · obtain ⟨b, hb⟩ := (sureSeeing_spec M).1
    exact ⟨b, sureSeeing_le () hb⟩

/-- **If one option of the others is enough**: a reading has the four axioms and `AxiomSeeing`
exactly if it is `sureSeeing` on all tables of chances.

* `f`: the reading

The result is an equivalence. -/
theorem seeing_iff (f : Reading) : (AxiomSure f ∧ AxiomRise f ∧ AxiomOwn f ∧ AxiomOthers f ∧
    AxiomSeeing f) ↔ SameOnChances f seeing := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩ A B _ _ _ _ M hM
    refine le_antisymm (between h1 h2 h3 h4 hM).2 ?_
    obtain ⟨b, hb⟩ := h5 A B M hM
    refine le_trans ?_ (((between h1 h2 h3 h4 (hM.sub id fun _ : Unit => b)).1).trans hb)
    obtain ⟨a, ha⟩ := (sureSeeing_spec M).2 b
    exact le_sureShown a fun _ => ha
  · intro h
    obtain ⟨g1, g2, g3, g4, g5⟩ := seeing_axioms
    exact ⟨g1.congr h, g2.congr h, g3.congr h, g4.congr h, g5.congr h⟩

/-- a lot over lots is one lot.

* `A`: the options of the person (implicit)
* `A'`: the options of the person that are lots (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype A']`: the second list of the person is finite
* `x`: for each of them, a lot over the first options
* `z`: a lot over the options that are lots
* `M`: the chance of the goal for each pair of options
* `b`: an option of the others

The result is an equation. -/
theorem mix_mix {A A' B : Type} [Fintype A] [Fintype A'] (x : A' → A → ℝ) (z : A' → ℝ)
    (M : A → B → ℝ) (b : B) :
    ownMix z (fun a b => ownMix (x a) M b) b = ownMix (fun a => ∑ k, z k * x k a) M b := by
  simp only [ownMix, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun k _ => by ring

/-- a lot over lots is a law.

* `A`: the options of the person (implicit)
* `A'`: the options of the person that are lots (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype A']`: the second list of the person is finite
* `x`: for each of them, a lot over the first options (implicit)
* `hx`: `∀ (a : A'), IsLaw (x a)`
* `z`: a lot over the options that are lots (implicit)
* `hz`: `IsLaw z`

The result: the mixed weights are a law on `A`. -/
theorem lot_of_lots {A A' : Type} [Fintype A] [Fintype A'] {x : A' → A → ℝ}
    (hx : ∀ a, IsLaw (x a)) {z : A' → ℝ} (hz : IsLaw z) : IsLaw fun a => ∑ k, z k * x k a := by
  refine ⟨fun a => sum_nonneg fun k _ => mul_nonneg (hz.1 k) ((hx k).1 a), ?_⟩
  rw [sum_comm]
  simp only [← mul_sum, (hx _).2, mul_one, hz.2]

/-- the only law on a list with one entry.

The result: the weight 1 is a law. -/
theorem isLaw_unit : IsLaw fun _ : Unit => (1 : ℝ) := ⟨fun _ => zero_le_one, by simp⟩

/-- the sure chance with secret lots has the four axioms, with lots in the place of fewer options.

The result: the four statements about `hidden`. -/
theorem hidden_axioms : AxiomSure hidden ∧ AxiomRise hidden ∧ AxiomOwnLots hidden ∧
    AxiomOthersLots hidden := by
  refine ⟨fun A B _ _ _ _ c _ _ => ?_, fun A B _ _ _ _ M N _ _ h => ?_,
    fun A A' B _ _ _ _ _ _ x M _ hx => ?_, fun A B B' _ _ _ _ _ _ y M _ hy => ?_⟩
  · obtain ⟨⟨x, hx, _⟩, y, hy, _⟩ := sureHidden_spec fun (_ : A) (_ : B) => c
    exact sureHidden_eq hx hy (fun b => le_mean hx fun _ => le_rfl)
      fun a => mean_le hy fun _ => le_rfl
  · obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec M
    exact le_sureHidden hx fun b => (h1 b).trans
      (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a b) (hx.1 a))
  · obtain ⟨⟨z, hz, h1⟩, _⟩ := sureHidden_spec fun a b => ownMix (x a) M b
    exact le_sureHidden (lot_of_lots hx hz) fun b => (h1 b).trans_eq (mix_mix x z M b)
  · obtain ⟨_, z, hz, h2⟩ := sureHidden_spec fun a b => otherMix (y b) M a
    exact sureHidden_le (lot_of_lots hy hz) fun a =>
      (mix_mix y z (fun b a => M a b) a).symm.trans_le (h2 a)

/-- **If lots add nothing new, for neither side**: a reading has `AxiomSure`, `AxiomRise`,
`AxiomOwnLots` and `AxiomOthersLots` exactly if it is the sure chance with secret lots,
`sureHidden`, on all tables of chances.

* `f`: the reading

The result is an equivalence. -/
theorem hidden_iff (f : Reading) : (AxiomSure f ∧ AxiomRise f ∧ AxiomOwnLots f ∧
    AxiomOthersLots f) ↔ SameOnChances f hidden := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ A B _ _ _ _ M hM
    obtain ⟨⟨x, hx, g1⟩, y, hy, g2⟩ := sureHidden_spec M
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    have c0 : 0 ≤ sureHidden M := (le_mean hy fun b => (hM a b).1).trans (g2 a)
    have c1 : sureHidden M ≤ 1 := (g1 b).trans (mean_le hx fun a => (hM a b).2)
    apply le_antisymm
    · calc f A B M ≤ f A Unit fun a _ => otherMix y M a :=
            h4 A B Unit (fun _ => y) M hM fun _ => hy
        _ ≤ f A Unit fun _ _ => sureHidden M := h2 A Unit _ _ (hM.mix' fun _ : Unit => hy)
          (fun _ _ => ⟨c0, c1⟩) fun a _ => g2 a
        _ = sureHidden M := h1 A Unit _ c0 c1
    · calc sureHidden M = f Unit B fun _ _ => sureHidden M := (h1 Unit B _ c0 c1).symm
        _ ≤ f Unit B fun _ b => ownMix x M b := h2 Unit B _ _ (fun _ _ => ⟨c0, c1⟩)
          (hM.mix fun _ : Unit => hx) fun _ b => g1 b
        _ ≤ f A B M := h3 A Unit B (fun _ => x) M hM fun _ => hx
  · intro h
    obtain ⟨g1, g2, g3, g4⟩ := hidden_axioms
    exact ⟨g1.congr h, g2.congr h, g3.congr h, g4.congr h⟩

end SafeAgents.Others
