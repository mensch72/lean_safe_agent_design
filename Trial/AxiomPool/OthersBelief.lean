import Trial.AxiomPool.OthersReadings
import Trial.Steer.StrategicNull

/-!
# A belief about the others

The readings of `OthersReadings.lean` ask what a person can make sure of. The metric of the
published note does something else. It takes a belief about what the others do, and counts the mean
chance. This file says when this is so, and what it excludes.

* **`believed_iff`**: `AxiomSure`, `AxiomRise`, `AxiomOwn`, `AxiomShown` and **chances of exclusive
  goals add up** (`AxiomAdds`) hold exactly if there is a law `β` on each list of options of the
  others such that the reading is the best mean chance `max_a ∑_b β_b M(a, b)`. So a belief need not
  be assumed. It follows from the demand that for one own option the chance of "one goal or the
  other one" is the sum of the two chances if both cannot happen.
* **`not_adds_of_others`**: this demand and `AxiomOthers` exclude each other. A number that uses a
  belief can fall if the others lose an option.
* **`not_adds_of_list`**: a belief cannot be read off a list of options either. If names and
  repetitions in the list of the others do not matter (`AxiomList`), chances do not add up. So a
  belief is a piece of information of its own.
* `list_pair`: if names and repetitions do not matter, then for one own option only the least and
  the greatest chance count (after Arrow and Hurwicz).

`mean_of_adds` is the lemma behind it: a function of rows of chances that adds up and does not fall
is a mean.
-/

namespace SafeAgents.Others

open Finset

/-! ## a function of rows that adds up is a mean -/

/-- a function `φ` of rows of chances that gives 0 for the row of zeros and 1 for the row of ones,
does not fall, and adds up, is a mean. The weight of `b` is what `φ` gives for the row with a 1 at
`b` and zeros elsewhere.

* `B`: the options of the others (implicit)
* `[Fintype B]`: finitely many options of the others
* `[DecidableEq B]`: it can be decided whether two options of the others are the same
* `φ`: a number for each row of chances (implicit)
* `h0`: `(φ fun x ↦ 0) = 0`
* `h1`: `(φ fun x ↦ 1) = 1`
* `hr`: `∀ (r r' : B → ℝ), (∀ (b : B), 0 ≤ r b ∧ r b ≤ 1) → (∀ (b : B), 0 ≤ r' b ∧ r' b ≤ 1) → (∀ (b
  : B), r b ≤ r' b) → φ r ≤ φ r'`
* `ha`: `∀ (r r' : B → ℝ), (∀ (b : B), 0 ≤ r b) → (∀ (b : B), 0 ≤ r' b) → (∀ (b : B), r b + r' b ≤
  1) → (φ fun b ↦ r b + r' b) = φ r + φ r'`

The result: the weights are a law, and `φ r` is the mean of `r` for each row `r` of chances. -/
theorem mean_of_adds {B : Type} [Fintype B] [DecidableEq B] {φ : (B → ℝ) → ℝ}
    (h0 : φ (fun _ => 0) = 0) (h1 : φ (fun _ => 1) = 1)
    (hr : ∀ r r' : B → ℝ, (∀ b, 0 ≤ r b ∧ r b ≤ 1) → (∀ b, 0 ≤ r' b ∧ r' b ≤ 1) →
      (∀ b, r b ≤ r' b) → φ r ≤ φ r')
    (ha : ∀ r r' : B → ℝ, (∀ b, 0 ≤ r b) → (∀ b, 0 ≤ r' b) → (∀ b, r b + r' b ≤ 1) →
      φ (fun b => r b + r' b) = φ r + φ r') :
    IsLaw (fun b => φ (Pi.single b 1)) ∧
      ∀ r : B → ℝ, (∀ b, 0 ≤ r b ∧ r b ≤ 1) → φ r = ∑ b, φ (Pi.single b 1) * r b := by
  have single_mem : ∀ (b : B) (t : ℝ), 0 ≤ t → t ≤ 1 → ∀ c, 0 ≤ (Pi.single b t : B → ℝ) c ∧
      (Pi.single b t : B → ℝ) c ≤ 1 := fun b t h0 h1 c => by
    by_cases h : c = b
    · subst h; simpa using ⟨h0, h1⟩
    · simp [h]
  have one : ∀ (b : B) (t : ℝ), 0 ≤ t → t ≤ 1 → φ (Pi.single b t) = φ (Pi.single b 1) * t := by
    intro b t ht0 ht1
    refine Steerability.additive_unitInterval_linear (fun t => φ (Pi.single b t))
      (fun s hs t ht hst => hr _ _ (single_mem b s hs.1 hs.2) (single_mem b t ht.1 ht.2)
        fun c => ?_) (fun s t hs ht hst => ?_) t ⟨ht0, ht1⟩
    · by_cases h : c = b
      · subst h; simpa using hst
      · simp [h]
    · have := ha (Pi.single b s) (Pi.single b t)
        (fun c => (single_mem b s hs (by linarith) c).1)
        (fun c => (single_mem b t ht (by linarith) c).1) fun c => by
          by_cases h : c = b
          · subst h; simpa using hst
          · simp [h]
      rw [← this]
      exact congrArg φ (funext fun c => by rw [← Pi.add_apply, ← Pi.single_add])
  have sum : ∀ r : B → ℝ, (∀ b, 0 ≤ r b ∧ r b ≤ 1) → φ r = ∑ b, φ (Pi.single b 1) * r b := by
    intro r hr'
    have key : ∀ s : Finset B, φ (fun c => if c ∈ s then r c else 0) =
        ∑ b ∈ s, φ (Pi.single b 1) * r b := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using h0
      | insert b s hb ih =>
        rw [sum_insert hb, ← ih, ← one b _ (hr' b).1 (hr' b).2, ← ha]
        · refine congrArg φ (funext fun c => ?_)
          by_cases h : c = b
          · subst h; simp [hb]
          · simp [h]
        · exact fun c => (single_mem b _ (hr' b).1 (hr' b).2 c).1
        · intro c
          split_ifs
          exacts [(hr' c).1, le_rfl]
        · intro c
          by_cases h : c = b
          · subst h; simpa [hb] using (hr' c).2
          · by_cases h' : c ∈ s
            · simpa [h, h'] using (hr' c).2
            · simp [h, h']
    simpa using key univ
  refine ⟨⟨fun b => ?_, ?_⟩, sum⟩
  · rw [← h0]
    exact hr _ _ (fun _ => ⟨le_rfl, zero_le_one⟩) (single_mem b 1 zero_le_one le_rfl)
      fun c => (single_mem b 1 zero_le_one le_rfl c).1
  · simpa [h1] using (sum (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩).symm

/-! ## a belief about the others -/

/-- **chances of exclusive goals add up**: if the person has one option only, and two goals cannot
both be reached, then the reading for "one of the two" is the sum of the two readings.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomAdds (f : Reading) : Prop :=
  ∀ (B : Type) [Fintype B] [Nonempty B] (r r' : B → ℝ), (∀ b, 0 ≤ r b) → (∀ b, 0 ≤ r' b) →
    (∀ b, r b + r' b ≤ 1) →
      f Unit B (fun _ b => r b + r' b) = f Unit B (fun _ => r) + f Unit B (fun _ => r')

/-- a number for each option of the others, for each finite list of them.

The result is a type; its elements are functions that take the list. -/
abbrev Belief : Type 1 := ∀ (B : Type) [Fintype B] [Nonempty B], B → ℝ

/-- the numbers are a law on each list.

* `β`: the belief about the others

The result is a statement. -/
def Belief.Ok (β : Belief) : Prop := ∀ (B : Type) [Fintype B] [Nonempty B], IsLaw (β B)

/-- the best mean chance: the mean of the row over the options of the others, for the best own
option.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `y`: a weight for each option of the others
* `M`: the chance of the goal for each pair of options

The result is a number. -/
noncomputable def bestMean {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (y : B → ℝ)
    (M : A → B → ℝ) : ℝ := univ.sup' univ_nonempty (otherMix y M)

/-- no own option has a higher mean than `bestMean`, and one has this mean.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `y`: a weight for each option of the others
* `M`: the chance of the goal for each pair of options

The result: the two statements. -/
theorem bestMean_spec {A B : Type} [Fintype A] [Nonempty A] [Fintype B] (y : B → ℝ)
    (M : A → B → ℝ) : (∀ a, otherMix y M a ≤ bestMean y M) ∧ ∃ a, bestMean y M = otherMix y M a :=
  ⟨fun a => le_sup' _ (mem_univ a), by
    obtain ⟨a, _, h⟩ := exists_mem_eq_sup' (univ_nonempty (α := A)) (otherMix y M)
    exact ⟨a, h⟩⟩

/-- with one own option the best mean is the mean of its row.

* `B`: the options of the others (implicit)
* `[Fintype B]`: finitely many options of the others
* `y`: a weight for each option of the others
* `r`: a row: the chance of the goal for each option of the others

The result is an equation. -/
theorem bestMean_unit {B : Type} [Fintype B] (y r : B → ℝ) :
    bestMean y (fun _ : Unit => r) = ∑ b, y b * r b := by
  obtain ⟨_, a, h⟩ := bestMean_spec y fun _ : Unit => r
  exact h

/-- the reading that uses a belief: the best mean chance, where the options of the others have the
weights `β`.

* `β`: the belief about the others

The result is a reading. -/
noncomputable def believed (β : Belief) : Reading := fun _ B _ _ _ _ M => bestMean (β B) M

/-- the axiom passes to a reading that agrees on tables of chances.

* `f`: the reading (implicit)
* `g`: a second reading (implicit)
* `h`: `SameOnChances f g`
* `hg`: `AxiomAdds g`

The result: `f` has the axiom. -/
theorem AxiomAdds.congr {f g : Reading} (h : SameOnChances f g) (hg : AxiomAdds g) : AxiomAdds f :=
  fun B _ _ r r' h0 h0' h1 => by
    rw [h Unit B _ fun _ b => ⟨add_nonneg (h0 b) (h0' b), h1 b⟩,
      h Unit B _ fun _ b => ⟨h0 b, by linarith [h1 b, h0' b]⟩,
      h Unit B _ fun _ b => ⟨h0' b, by linarith [h1 b, h0 b]⟩]
    exact hg B r r' h0 h0' h1

/-- weights that add up to 1, positive or not, give a reading in which a sure chance counts as it
is, fewer own options never help, one own option is enough, and chances add up.

* `β`: weights for each list of options of the others (implicit)
* `hβ`: `∀ (B : Type) [Fintype B] [Nonempty B], ∑ b, β B b = 1`

The result: the four statements. -/
theorem bestMean_axioms {β : Belief}
    (hβ : ∀ (B : Type) [Fintype B] [Nonempty B], ∑ b, β B b = 1) : AxiomSure (believed β) ∧
      AxiomOwn (believed β) ∧ AxiomShown (believed β) ∧ AxiomAdds (believed β) := by
  refine ⟨fun A B _ _ _ _ c _ _ => ?_, fun A A' B _ _ _ _ _ _ i M _ => ?_,
    fun A B _ _ _ _ M _ => ?_, fun B _ _ r r' _ _ _ => ?_⟩
  · obtain ⟨a, h⟩ := (bestMean_spec (β B) fun (_ : A) (_ : B) => c).2
    refine h.trans ?_
    rw [otherMix, ← sum_mul, hβ B, one_mul]
  · obtain ⟨a, e⟩ := (bestMean_spec (β B) fun a b => M (i a) b).2
    exact e.trans_le ((bestMean_spec (β B) M).1 (i a))
  · obtain ⟨a, e⟩ := (bestMean_spec (β B) M).2
    exact ⟨a, (e.trans (bestMean_unit (β B) (M a)).symm).le⟩
  · simp only [believed, bestMean_unit, mul_add, sum_add_distrib]

/-- a reading that uses a belief has all five axioms of `believed_iff`.

* `β`: the belief about the others (implicit)
* `hβ`: `β.Ok`

The result: the five statements. -/
theorem believed_axioms {β : Belief} (hβ : β.Ok) : AxiomSure (believed β) ∧
    AxiomRise (believed β) ∧ AxiomOwn (believed β) ∧ AxiomShown (believed β) ∧
      AxiomAdds (believed β) := by
  obtain ⟨g1, g3, g4, g5⟩ := bestMean_axioms fun B _ _ => (hβ B).2
  refine ⟨g1, fun A B _ _ _ _ M N _ _ h => ?_, g3, g4, g5⟩
  obtain ⟨a, e⟩ := (bestMean_spec (β B) M).2
  exact e.trans_le ((sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h a b)
    ((hβ B).1 b)).trans ((bestMean_spec (β B) N).1 a))

/-- **The best mean chance over a belief**: a reading has the five axioms exactly if there is a law
on each list of options of the others such that the reading is the best mean chance on all tables of
chances.

* `f`: the reading

The result is an equivalence. -/
theorem believed_iff (f : Reading) : (AxiomSure f ∧ AxiomRise f ∧ AxiomOwn f ∧ AxiomShown f ∧
    AxiomAdds f) ↔ ∃ β : Belief, β.Ok ∧ SameOnChances f (believed β) := by
  classical
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have key := fun (B : Type) [Fintype B] [Nonempty B] =>
      mean_of_adds (φ := fun r : B → ℝ => f Unit B fun _ => r) (h1 Unit B 0 le_rfl zero_le_one)
        (h1 Unit B 1 zero_le_one le_rfl)
        (fun r r' h h' hrr => h2 Unit B _ _ (fun _ => h) (fun _ => h') fun _ => hrr) (h5 B)
    refine ⟨fun B _ _ b => f Unit B fun _ => Pi.single b 1, fun B _ _ => (key B).1,
      fun A B _ _ _ _ M hM => ?_⟩
    apply le_antisymm
    · obtain ⟨a, ha⟩ := h4 A B M hM
      exact ha.trans (((key B).2 (M a) (hM a)).trans_le ((bestMean_spec _ M).1 a))
    · obtain ⟨a, e⟩ := (bestMean_spec (fun b => f Unit B fun _ => Pi.single b 1) M).2
      exact e.trans_le (((key B).2 (M a) (hM a)).symm.trans_le
        (h3 A Unit B (fun _ => a) M hM))
  · rintro ⟨β, hβ, h⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := believed_axioms hβ
    exact ⟨g1.congr h, g2.congr h, g3.congr h, g4.congr h, g5.congr h⟩

/-! ## two conflicts -/

/-- **A belief about the others or more options never help: not both.** If a sure chance counts as
it is and fewer options of the others never hurt, then chances of exclusive goals do not add up.

* `f`: the reading (implicit)
* `h1`: `AxiomSure f`
* `h2`: `AxiomOthers f`

The result: `f` does not have `AxiomAdds`. -/
theorem not_adds_of_others {f : Reading} (h1 : AxiomSure f) (h2 : AxiomOthers f) :
    ¬ AxiomAdds f := by
  intro h
  have e := h Bool (fun b => if b then 1 else 0) (fun b => if b then 0 else 1)
    (fun b => by cases b <;> simp) (fun b => by cases b <;> simp) fun b => by cases b <;> simp
  have e1 : f Unit Bool (fun _ b => if b then 1 else 0) ≤ 0 :=
    (h2 Unit Bool Unit (fun _ => false) (fun _ b => if b then 1 else 0)
      fun _ b => by cases b <;> simp).trans_eq (by simpa using h1 Unit Unit 0 le_rfl zero_le_one)
  have e2 : f Unit Bool (fun _ b => if b then 0 else 1) ≤ 0 :=
    (h2 Unit Bool Unit (fun _ => true) (fun _ b => if b then 0 else 1)
      fun _ b => by cases b <;> simp).trans_eq (by simpa using h1 Unit Unit 0 le_rfl zero_le_one)
  have e3 : (fun (_ : Unit) (b : Bool) => (if b then (1 : ℝ) else 0) + if b then 0 else 1) =
      fun _ _ => 1 := funext fun _ => funext fun b => by cases b <;> simp
  rw [e3, h1 Unit Bool 1 zero_le_one le_rfl] at e
  linarith

/-- **only the list counts**: a second list of the others that has the same options, perhaps under
other names or named several times, does not change the reading.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomList (f : Reading) : Prop :=
  ∀ (A B B' : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype B'] [Nonempty B']
    (j : B' → B) (M : A → B → ℝ), Function.Surjective j → Chances M →
      f A B' (fun a b => M a (j b)) = f A B M

/-- **A belief cannot be read off a list.** If a sure chance counts as it is and names and
repetitions in the list of the others do not matter, then chances of exclusive goals do not add up.

* `f`: the reading (implicit)
* `h1`: `AxiomSure f`
* `h2`: `AxiomList f`

The result: `f` does not have `AxiomAdds`. -/
theorem not_adds_of_list {f : Reading} (h1 : AxiomSure f) (h2 : AxiomList f) : ¬ AxiomAdds f := by
  intro h
  let pair : Unit → Bool → ℝ := fun _ b => if b then 1 else 0
  have hp : Chances pair := fun _ b => by cases b <;> simp [pair]
  have g : ∀ j : Fin 3 → Bool, Function.Surjective j →
      f Unit (Fin 3) (fun _ b => if j b then 1 else 0) = f Unit Bool pair := fun j hj =>
    h2 Unit Bool (Fin 3) j pair hj hp
  have a0 := g ![true, false, false] (by decide)
  have a1 := g ![false, true, false] (by decide)
  have a2 := g ![false, false, true] (by decide)
  have a3 := g ![true, true, false] (by decide)
  have b1 := h (Fin 3) (fun b => if (![true, false, false] : Fin 3 → Bool) b then 1 else 0)
    (fun b => if (![false, true, false] : Fin 3 → Bool) b then 1 else 0)
    (fun b => by split_ifs <;> simp) (fun b => by split_ifs <;> simp)
    (fun b => by fin_cases b <;> simp)
  have b2 := h (Fin 3) (fun b => if (![true, true, false] : Fin 3 → Bool) b then 1 else 0)
    (fun b => if (![false, false, true] : Fin 3 → Bool) b then 1 else 0)
    (fun b => by split_ifs <;> simp) (fun b => by split_ifs <;> simp)
    (fun b => by fin_cases b <;> simp)
  have c1 : (fun (_ : Unit) (b : Fin 3) =>
      (if (![true, false, false] : Fin 3 → Bool) b then (1 : ℝ) else 0) +
        if (![false, true, false] : Fin 3 → Bool) b then 1 else 0) =
      fun _ b => if (![true, true, false] : Fin 3 → Bool) b then 1 else 0 :=
    funext fun _ => funext fun b => by fin_cases b <;> simp
  have c2 : (fun (_ : Unit) (b : Fin 3) =>
      (if (![true, true, false] : Fin 3 → Bool) b then (1 : ℝ) else 0) +
        if (![false, false, true] : Fin 3 → Bool) b then 1 else 0) = fun _ _ => 1 :=
    funext fun _ => funext fun b => by fin_cases b <;> simp
  rw [c1, a3, a0, a1] at b1
  rw [c2, a3, a2, h1 Unit (Fin 3) 1 zero_le_one le_rfl] at b2
  linarith

/-- **Only the least and the greatest chance count** if names and repetitions do not matter and the
reading does not fall when chances rise: with one own option the reading is the one for two options
of the others, one with the least and one with the greatest chance.

* `f`: the reading (implicit)
* `h1`: `AxiomRise f`
* `h2`: `AxiomList f`
* `B`: the options of the others (implicit)
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `r`: a row: the chance of the goal for each option of the others (implicit)
* `hr`: `∀ (b : B), 0 ≤ r b ∧ r b ≤ 1`
* `b₀`: an option of the others with the least chance (implicit)
* `b₁`: an option of the others with the greatest chance (implicit)
* `h0`: `∀ (b : B), r b₀ ≤ r b`
* `h3`: `∀ (b : B), r b ≤ r b₁`

The result is an equation. -/
theorem list_pair {f : Reading} (h1 : AxiomRise f) (h2 : AxiomList f) {B : Type} [Fintype B]
    [Nonempty B] {r : B → ℝ} (hr : ∀ b, 0 ≤ r b ∧ r b ≤ 1) {b₀ b₁ : B} (h0 : ∀ b, r b₀ ≤ r b)
    (h3 : ∀ b, r b ≤ r b₁) :
    f Unit B (fun _ => r) = f Unit Bool fun _ b => if b then r b₁ else r b₀ := by
  classical
  have hp : Chances fun (_ : Unit) (b : Bool) => if b then r b₁ else r b₀ := fun _ b => by
    cases b
    exacts [hr b₀, hr b₁]
  by_cases hb : r b₀ = r b₁
  · have c : ∀ b, r b = r b₀ := fun b => le_antisymm ((h3 b).trans hb.ge) (h0 b)
    have e1 := h2 Unit Unit B (fun _ => ()) (fun _ _ => r b₀)
      (fun _ => ⟨b₀, rfl⟩) fun _ _ => hr b₀
    have e2 := h2 Unit Unit Bool (fun _ => ()) (fun _ _ => r b₀)
      (fun _ => ⟨true, rfl⟩) fun _ _ => hr b₀
    rw [show (fun _ : Unit => r) = fun _ _ => r b₀ from funext fun _ => funext c, e1, ← e2]
    exact congrArg _ (funext fun _ => funext fun b => by cases b <;> simp [hb])
  · have ne : b₁ ≠ b₀ := fun h => hb (by rw [h])
    have s1 := h2 Unit Bool B (fun b => decide (b ≠ b₀)) _
      (fun x => by cases x; exacts [⟨b₀, by simp⟩, ⟨b₁, by simp [ne]⟩]) hp
    have s2 := h2 Unit Bool B (fun b => decide (b = b₁)) _
      (fun x => by cases x; exacts [⟨b₀, by simp [ne.symm]⟩, ⟨b₁, by simp⟩]) hp
    apply le_antisymm
    · rw [← s1]
      refine h1 Unit B _ _ (fun _ => hr) (fun a b => hp a _) fun _ b => ?_
      by_cases h : b = b₀
      · simp [h]
      · simpa [h] using h3 b
    · rw [← s2]
      refine h1 Unit B _ _ (fun a b => hp a _) (fun _ => hr) fun _ b => ?_
      by_cases h : b = b₁
      · simp [h]
      · simpa [h] using h0 b

end SafeAgents.Others
