import Trial.AxiomPool.OthersBelief

/-!
# A belief about the other people and caution about the robot

The other readings treat all others alike. In a paper of Heitzig and Potham (2025, equation (1)) a
person assesses an option in a mixed way: for each thing that the other people may do, take the
least chance over what the robot may do, and then the mean over the other people. So the person has
a belief about the people and is cautious about the robot. In that paper this number predicts what
the person does.

There are three sides here: the person (`A`), the other people (`P`) and the robot (`R`). The
reading is

  `max_a ∑_p β_p min_r M(a, p, r)`  (`cautious`).

**`cautious_iff`**: a reading has this form for some belief `β` exactly if

* a sure chance counts as it is, higher chances never lower the number, fewer own options never
  help, one own option is enough (`TrioSure`, `TrioRise`, `TrioOwn`, `TrioShown`);
* **fewer options of the robot never hurt**, also if what is left to the robot depends on what the
  people do (`TrioRobot`);
* **one reply is enough for the robot**: what it prevents with all options it prevents with one
  fixed reply to each option of the people (`TrioReply`);
* if the robot has one option only, chances of exclusive goals add up (`TrioAdds`).

Without a choice of the robot this is the reading for a belief (`cautious_no_robot`), and without
other people it is what the person can make sure of when seen (`cautious_no_people`). In this
version the robot sees what the people do. A version in which it does not, with the least outside of
the mean, is not treated here.
-/

namespace SafeAgents.Others

open Finset

/-- **a reading for three sides**: one number for each table of chances, for finite lists `A` of
options of the person, `P` of the other people and `R` of the robot.

The result is a type; its elements are functions that take the three lists and the table. -/
abbrev TrioReading : Type 1 :=
  ∀ (A P R : Type) [Fintype A] [Nonempty A] [Fintype P] [Nonempty P] [Fintype R] [Nonempty R],
    (A → P → R → ℝ) → ℝ

/-- all entries of a table are chances, that is, numbers between 0 and 1.

* `A`: the options of the person (implicit)
* `P`: the options of the other people (implicit)
* `R`: the options of the robot (implicit)
* `M`: the chance of the goal for each choice of the person, the other people and the robot

The result is a statement. -/
def TrioChances {A P R : Type} (M : A → P → R → ℝ) : Prop := ∀ a p r, 0 ≤ M a p r ∧ M a p r ≤ 1

/-- a sure chance counts as it is: if the chance is `c` whatever anybody does, the reading is `c`.

* `f`: the reading for three sides

The result is a statement about `f`. -/
def TrioSure (f : TrioReading) : Prop :=
  ∀ (A P R : Type) [Fintype A] [Nonempty A] [Fintype P] [Nonempty P] [Fintype R] [Nonempty R]
    (c : ℝ), 0 ≤ c → c ≤ 1 → f A P R (fun _ _ _ => c) = c

/-- higher chances never lower the number.

* `f`: the reading for three sides

The result is a statement about `f`. -/
def TrioRise (f : TrioReading) : Prop :=
  ∀ (A P R : Type) [Fintype A] [Nonempty A] [Fintype P] [Nonempty P] [Fintype R] [Nonempty R]
    (M N : A → P → R → ℝ), TrioChances M → TrioChances N → (∀ a p r, M a p r ≤ N a p r) →
      f A P R M ≤ f A P R N

/-- fewer own options never help, nor do other names or repetitions in the list.

* `f`: the reading for three sides

The result is a statement about `f`. -/
def TrioOwn (f : TrioReading) : Prop :=
  ∀ (A A' P R : Type) [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A'] [Fintype P] [Nonempty P]
    [Fintype R] [Nonempty R] (i : A' → A) (M : A → P → R → ℝ), TrioChances M →
      f A' P R (fun a p r => M (i a) p r) ≤ f A P R M

/-- one own option is enough: some option of the person, taken alone, has a reading at least as high
as all of them together.

* `f`: the reading for three sides

The result is a statement about `f`. -/
def TrioShown (f : TrioReading) : Prop :=
  ∀ (A P R : Type) [Fintype A] [Nonempty A] [Fintype P] [Nonempty P] [Fintype R] [Nonempty R]
    (M : A → P → R → ℝ), TrioChances M → ∃ a, f A P R M ≤ f Unit P R (fun _ p r => M a p r)

/-- **fewer options of the robot never hurt**: if the robot can choose only among the options `j p
r` when the people do `p`, the reading is not lower than for the whole list.

* `f`: the reading for three sides

The result is a statement about `f`. -/
def TrioRobot (f : TrioReading) : Prop :=
  ∀ (A P R R' : Type) [Fintype A] [Nonempty A] [Fintype P] [Nonempty P] [Fintype R] [Nonempty R]
    [Fintype R'] [Nonempty R'] (j : P → R' → R) (M : A → P → R → ℝ), TrioChances M →
      f A P R M ≤ f A P R' (fun a p r => M a p (j p r))

/-- **one reply of the robot is enough**: if the person has one option only, what the robot prevents
with all its options it also prevents with one fixed reply `ρ p` to each option `p` of the people.

* `f`: the reading for three sides

The result is a statement about `f`. -/
def TrioReply (f : TrioReading) : Prop :=
  ∀ (P R : Type) [Fintype P] [Nonempty P] [Fintype R] [Nonempty R] (M : P → R → ℝ),
    (∀ p r, 0 ≤ M p r ∧ M p r ≤ 1) →
      ∃ ρ : P → R, f Unit P Unit (fun _ p _ => M p (ρ p)) ≤ f Unit P R (fun _ => M)

/-- **chances of exclusive goals add up** if the person and the robot have one option each.

* `f`: the reading for three sides

The result is a statement about `f`. -/
def TrioAdds (f : TrioReading) : Prop :=
  ∀ (P : Type) [Fintype P] [Nonempty P] (r r' : P → ℝ), (∀ p, 0 ≤ r p) → (∀ p, 0 ≤ r' p) →
    (∀ p, r p + r' p ≤ 1) → f Unit P Unit (fun _ p _ => r p + r' p) =
      f Unit P Unit (fun _ p _ => r p) + f Unit P Unit (fun _ p _ => r' p)

section Value

variable {A P R : Type} [Fintype A] [Nonempty A] [Fintype P] [Fintype R] [Nonempty R]

/-- the least chance over what the robot may do, then the mean over the people, then the best own
option.

* `A`: the options of the person (implicit)
* `P`: the options of the other people (implicit)
* `R`: the options of the robot (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype P]`: finitely many options of the other people
* `[Fintype R]`: finitely many options of the robot
* `[Nonempty R]`: the robot has at least one option
* `y`: a weight for each option of the other people
* `M`: the chance of the goal for each choice of the person, the other people and the robot

The result is a number. -/
noncomputable def cautiousMean (y : P → ℝ) (M : A → P → R → ℝ) : ℝ :=
  bestMean y fun a p => univ.inf' univ_nonempty fun r => M a p r

omit [Fintype A] [Nonempty A] [Fintype P] in
/-- what defines the least chance over the options of the robot: it is at most each entry, and it is
one of them.

* `A`: the options of the person (implicit)
* `P`: the options of the other people (implicit)
* `R`: the options of the robot (implicit)
* `[Fintype R]`: finitely many options of the robot
* `[Nonempty R]`: the robot has at least one option
* `M`: the chance of the goal for each choice of the person, the other people and the robot
* `a`: an option of the person
* `p`: an option of the other people

The result: the two statements. -/
theorem least_spec (M : A → P → R → ℝ) (a : A) (p : P) :
    (∀ r, (univ.inf' univ_nonempty fun r => M a p r) ≤ M a p r) ∧
      ∃ r, (univ.inf' univ_nonempty fun r => M a p r) = M a p r :=
  ⟨fun r => inf'_le _ (mem_univ r), by
    obtain ⟨r, _, h⟩ := exists_mem_eq_inf' (univ_nonempty (α := R)) fun r => M a p r
    exact ⟨r, h⟩⟩

end Value

/-- **the mixed reading**: a belief `β` about the other people, and the least over the options of
the robot, which sees what the people do.

* `β`: the belief about the other people

The result is a reading for three sides. -/
noncomputable def cautious (β : Belief) : TrioReading := fun _ P _ _ _ _ _ _ _ M =>
  cautiousMean (β P) M

/-- the mixed reading has all seven axioms.

* `β`: the belief about the other people (implicit)
* `hβ`: `β.Ok`

The result: the seven statements. -/
theorem cautious_axioms {β : Belief} (hβ : β.Ok) : TrioSure (cautious β) ∧ TrioRise (cautious β) ∧
    TrioOwn (cautious β) ∧ TrioShown (cautious β) ∧ TrioRobot (cautious β) ∧
      TrioReply (cautious β) ∧ TrioAdds (cautious β) := by
  have mono : ∀ {A P : Type} [Fintype A] [Nonempty A] [Fintype P] [Nonempty P] {M N : A → P → ℝ},
      (∀ a p, M a p ≤ N a p) → bestMean (β P) M ≤ bestMean (β P) N := by
    intro A P _ _ _ _ M N h
    obtain ⟨a, e⟩ := (bestMean_spec (β P) M).2
    exact e.trans_le ((sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h a p)
      ((hβ P).1 p)).trans ((bestMean_spec (β P) N).1 a))
  refine ⟨fun A P R _ _ _ _ _ _ c h0 h1 => ?_, fun A P R _ _ _ _ _ _ M N _ _ h => ?_,
    fun A A' P R _ _ _ _ _ _ _ _ i M _ => ?_, fun A P R _ _ _ _ _ _ M _ => ?_,
    fun A P R R' _ _ _ _ _ _ _ _ j M _ => ?_, fun P R _ _ _ _ M _ => ?_,
    fun P _ _ r r' _ _ _ => ?_⟩
  · simp only [cautious, cautiousMean, inf'_const]
    exact (believed_axioms hβ).1 A P c h0 h1
  · refine mono fun a p => ?_
    obtain ⟨r, e⟩ := (least_spec N a p).2
    exact e.symm ▸ ((least_spec M a p).1 r).trans (h a p r)
  · obtain ⟨a, e⟩ := (bestMean_spec (β P) fun a p => univ.inf' univ_nonempty
      fun r => M (i a) p r).2
    exact e.trans_le ((bestMean_spec (β P) fun a p => univ.inf' univ_nonempty
      fun r => M a p r).1 (i a))
  · obtain ⟨a, e⟩ := (bestMean_spec (β P) fun a p => univ.inf' univ_nonempty
      fun r => M a p r).2
    exact ⟨a, (e.trans (bestMean_unit (β P) _).symm).le⟩
  · refine mono fun a p => ?_
    obtain ⟨r, e⟩ := (least_spec (fun a p r => M a p (j p r)) a p).2
    exact e.symm ▸ (least_spec M a p).1 (j p r)
  · choose ρ hρ using fun p => (least_spec (fun (_ : Unit) => M) () p).2
    refine ⟨ρ, ?_⟩
    exact mono (M := fun (_ : Unit) p => univ.inf' univ_nonempty fun _ : Unit => M p (ρ p))
      (N := fun _ p => univ.inf' univ_nonempty fun r => M p r) fun _ p =>
        ((least_spec (fun (_ : Unit) p (_ : Unit) => M p (ρ p)) () p).1 ()).trans (hρ p).ge
  · simp only [cautious, cautiousMean, inf'_const, bestMean_unit, mul_add, sum_add_distrib]

/-- **A belief about the people and caution about the robot**: a reading for three sides has the
seven axioms exactly if it is the mixed reading for some belief, on all tables of chances.

* `f`: the reading for three sides

The result is an equivalence. -/
theorem cautious_iff (f : TrioReading) : (TrioSure f ∧ TrioRise f ∧ TrioOwn f ∧ TrioShown f ∧
    TrioRobot f ∧ TrioReply f ∧ TrioAdds f) ↔ ∃ β : Belief, β.Ok ∧
      ∀ (A P R : Type) [Fintype A] [Nonempty A] [Fintype P] [Nonempty P] [Fintype R] [Nonempty R]
        (M : A → P → R → ℝ), TrioChances M → f A P R M = cautious β A P R M := by
  classical
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have key := fun (P : Type) [Fintype P] [Nonempty P] =>
      mean_of_adds (φ := fun r : P → ℝ => f Unit P Unit fun _ p _ => r p)
        (h1 Unit P Unit 0 le_rfl zero_le_one) (h1 Unit P Unit 1 zero_le_one le_rfl)
        (fun r r' h h' hrr => h2 Unit P Unit _ _ (fun _ p _ => h p) (fun _ p _ => h' p)
          fun _ p _ => hrr p) (h7 P)
    refine ⟨fun P _ _ p => f Unit P Unit fun _ q _ => (Pi.single p 1 : P → ℝ) q,
      fun P _ _ => (key P).1, fun A P R _ _ _ _ _ _ M hM => ?_⟩
    have low := fun a p => (least_spec M a p).2
    choose ρ hρ using low
    have val : ∀ a, f Unit P Unit (fun _ p _ => M a p (ρ a p)) = otherMix
        (fun p => f Unit P Unit fun _ q _ => (Pi.single p 1 : P → ℝ) q)
        (fun a p => univ.inf' univ_nonempty fun r => M a p r) a := fun a => by
      rw [(key P).2 (fun p => M a p (ρ a p)) fun p => hM a p _]
      exact sum_congr rfl fun p _ => by rw [← hρ]
    apply le_antisymm
    · obtain ⟨a, ha⟩ := h4 A P R M hM
      refine ha.trans ((h5 Unit P R Unit (fun p _ => ρ a p) (fun _ p r => M a p r)
        fun _ => hM a).trans ?_)
      exact (val a).trans_le ((bestMean_spec _ _).1 a)
    · obtain ⟨a, e⟩ := (bestMean_spec
        (fun p => f Unit P Unit fun _ q _ => (Pi.single p 1 : P → ℝ) q)
        fun a p => univ.inf' univ_nonempty fun r => M a p r).2
      obtain ⟨ρ', h'⟩ := h6 P R (M a) (hM a)
      refine e.trans_le (((val a).symm.trans_le ?_).trans
        (h'.trans (h3 A Unit P R (fun _ => a) M hM)))
      exact h2 Unit P Unit _ _ (fun _ p _ => hM a p _) (fun _ p _ => hM a p _)
        fun _ p _ => (hρ a p).symm.trans_le ((least_spec M a p).1 _)
  · rintro ⟨β, hβ, h⟩
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := cautious_axioms hβ
    refine ⟨fun A P R _ _ _ _ _ _ c h0 h1 => ?_, fun A P R _ _ _ _ _ _ M N hM hN hMN => ?_,
      fun A A' P R _ _ _ _ _ _ _ _ i M hM => ?_, fun A P R _ _ _ _ _ _ M hM => ?_,
      fun A P R R' _ _ _ _ _ _ _ _ j M hM => ?_, fun P R _ _ _ _ M hM => ?_,
      fun P _ _ r r' h0 h0' h1 => ?_⟩
    · rw [h A P R _ fun _ _ _ => ⟨h0, h1⟩]
      exact g1 A P R c h0 h1
    · rw [h A P R M hM, h A P R N hN]
      exact g2 A P R M N hM hN hMN
    · rw [h A P R M hM, h A' P R (fun a p r => M (i a) p r) fun a p r => hM (i a) p r]
      exact g3 A A' P R i M hM
    · obtain ⟨a, ha⟩ := g4 A P R M hM
      refine ⟨a, ?_⟩
      rw [h A P R M hM, h Unit P R (fun _ p r => M a p r) fun _ => hM a]
      exact ha
    · rw [h A P R M hM, h A P R' (fun a p r => M a p (j p r)) fun a p r => hM a p _]
      exact g5 A P R R' j M hM
    · obtain ⟨ρ, hρ⟩ := g6 P R M hM
      refine ⟨ρ, ?_⟩
      rw [h Unit P Unit (fun _ p _ => M p (ρ p)) fun _ p _ => hM p _, h Unit P R _ fun _ => hM]
      exact hρ
    · rw [h Unit P Unit _ fun _ p _ => ⟨add_nonneg (h0 p) (h0' p), h1 p⟩,
        h Unit P Unit _ fun _ p _ => ⟨h0 p, by linarith [h1 p, h0' p]⟩,
        h Unit P Unit _ fun _ p _ => ⟨h0' p, by linarith [h1 p, h0 p]⟩]
      exact g7 P r r' h0 h0' h1

/-- if the robot has no choice, the mixed reading is the one for a belief about the others.

* `β`: the belief about the other people
* `A`: the options of the person (implicit)
* `P`: the options of the other people (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype P]`: finitely many options of the other people
* `[Nonempty P]`: the other people have at least one option
* `M`: the chance of the goal for each option of the person and each option of the other people

The result is an equation. -/
theorem cautious_no_robot (β : Belief) {A P : Type} [Fintype A] [Nonempty A] [Fintype P]
    [Nonempty P] (M : A → P → ℝ) :
    cautious β A P Unit (fun a p _ => M a p) = believed β A P M := by
  simp only [cautious, cautiousMean, inf'_const, believed]

/-- if there are no other people who have a choice, the mixed reading is what the person can make
sure of when seen.

* `β`: the belief about the other people (implicit)
* `hβ`: `β.Ok`
* `A`: the options of the person (implicit)
* `R`: the options of the robot (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype R]`: finitely many options of the robot
* `[Nonempty R]`: the robot has at least one option
* `M`: the chance of the goal for each option of the person and each option of the robot

The result is an equation. -/
theorem cautious_no_people {β : Belief} (hβ : β.Ok) {A R : Type} [Fintype A] [Nonempty A]
    [Fintype R] [Nonempty R] (M : A → R → ℝ) :
    cautious β A Unit R (fun a _ r => M a r) = sureShown M := by
  have h := (hβ Unit).2
  simp only [Fintype.sum_unique] at h
  unfold cautious cautiousMean bestMean sureShown
  congr 1
  funext a
  simp only [otherMix, Fintype.sum_unique]
  rw [show β Unit default = 1 from h, one_mul]

end SafeAgents.Others
