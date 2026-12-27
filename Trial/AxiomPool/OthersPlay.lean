import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Trial.AxiomPool.OthersValue

/-!
# What a person can make sure of in a whole play

In a play with several moves (`Contest`), the person and the others choose at the same time in each
move; then chance picks how the play goes on, with probabilities that depend on both choices. All
see what happened and may remember everything. A plan says which lot to use in each situation
(`OwnPlan`, `OtherPlan`).

* **`sureIn_isGreatest`**: the greatest mean value at the end that a plan makes sure of, against
  each plan of the others, is found from the end backwards: in each move take the sure chance
  `sureHidden` of the game whose entries are the numbers for the next situations (`sureIn`). So one
  does not need to look at whole plans. (Shapley proved the like for plays that need not end.)
* `both_in_play`: what the two sides can make sure of, for one goal each, can be reached in the same
  play.
* **`sureAlong_isGreatest`**: if the goal is a path, that is, a list of situations one after the
  other, then the greatest chance that a plan makes sure of is the product of the sure chances of
  the single moves. The published note computes the chance of a list of waypoints as a product as
  well. So its formula can be used with sure chances in the place of believed ones.
* `total_move`: the sum over all paths, each with a power of its sure chance, is found move by move,
  as in the published note (here without weights for the paths and without discounting).
* **`total_fewer`**: if the others have fewer options, now or later, this sum does not fall. So with
  sure chances no new option of anybody else raises the power of a person.
-/

namespace SafeAgents.Others

open Finset

variable {Ω : Type}

/-- **a play of a person against the others**: either the play is over, or both sides choose at the
same time and chance picks the next situation.

* `Ω`: the ends of the play

The result is a type; its elements are the plays. -/
inductive Contest (Ω : Type) : Type
  /-- The play is over.

  * `ω`: the end that is reached -/
  | done (ω : Ω) : Contest Ω
  /-- Both sides choose at the same time, then chance picks the next situation.

  * `n`: the person has `n + 1` options (implicit)
  * `k`: the others have `k + 1` options (implicit)
  * `m`: there are `m + 1` next situations (implicit)
  * `p`: the chance of each next situation, for each option of the person and of the others
  * `next`: the play that follows in each next situation -/
  | move {n k m : ℕ} (p : Fin (n + 1) → Fin (k + 1) → Fin (m + 1) → ℝ)
      (next : Fin (m + 1) → Contest Ω) : Contest Ω

namespace Contest

/-- in each move the chances of the next situations form a law, for each pair of options.

* `Ω`: the ends of the play (implicit)

The result: a statement for each play. -/
def Ok : Contest Ω → Prop
  | done _ => True
  | move p next => (∀ i j, IsLaw (p i j)) ∧ ∀ c, (next c).Ok

/-- the chances in the play are not negative. This is all that most proofs need.

* `Ω`: the ends of the play (implicit)

The result: a statement for each play. -/
def Nonneg : Contest Ω → Prop
  | done _ => True
  | move p next => (∀ i j c, 0 ≤ p i j c) ∧ ∀ c, (next c).Nonneg

/-- laws have no negative chances.

* `Ω`: the ends of the play (implicit)
* `T`: the play (implicit)

The result: `T.Ok` implies `T.Nonneg`. -/
theorem Ok.nonneg : ∀ {T : Contest Ω}, T.Ok → T.Nonneg
  | done _, _ => trivial
  | move _ _, h => ⟨fun i j => (h.1 i j).1, fun c => (h.2 c).nonneg⟩

/-- **a plan of the person**: a weight for each own option in the first move, and a plan for each
way in which the play can go on, given by both choices and the next situation.

* `Ω`: the ends of the play (implicit)

The result: a type for each play. -/
def OwnPlan : Contest Ω → Type
  | done _ => Unit
  | move (n := n) (k := k) (m := m) _ next => (Fin (n + 1) → ℝ) ×
      (Fin (n + 1) → Fin (k + 1) → (c : Fin (m + 1)) → OwnPlan (next c))

/-- **a plan of the others**: the same with their options.

* `Ω`: the ends of the play (implicit)

The result: a type for each play. -/
def OtherPlan : Contest Ω → Type
  | done _ => Unit
  | move (n := n) (k := k) (m := m) _ next => (Fin (k + 1) → ℝ) ×
      (Fin (n + 1) → Fin (k + 1) → (c : Fin (m + 1)) → OtherPlan (next c))

/-- in each situation the weights of the plan of the person are a law.

* `Ω`: the ends of the play (implicit)
* `T`: the play

The result: a statement for each plan. -/
def OwnOk : (T : Contest Ω) → T.OwnPlan → Prop
  | done _, _ => True
  | move _ next, x => IsLaw x.1 ∧ ∀ i j c, OwnOk (next c) (x.2 i j c)

/-- in each situation the weights of the plan of the others are a law.

* `Ω`: the ends of the play (implicit)
* `T`: the play

The result: a statement for each plan. -/
def OtherOk : (T : Contest Ω) → T.OtherPlan → Prop
  | done _, _ => True
  | move _ next, y => IsLaw y.1 ∧ ∀ i j c, OtherOk (next c) (y.2 i j c)

/-- the mean value at the end if both sides follow their plans. If `u` is 1 at the ends where the
goal is reached and 0 elsewhere, this is the chance of the goal.

* `Ω`: the ends of the play (implicit)
* `u`: a value for each end
* `T`: the play

The result: a number for each plan of the person and each plan of the others. -/
noncomputable def reach (u : Ω → ℝ) : (T : Contest Ω) → T.OwnPlan → T.OtherPlan → ℝ
  | done ω, _, _ => u ω
  | move p next, x, y => ∑ i, x.1 i * ∑ j, y.1 j *
      ∑ c, p i j c * reach u (next c) (x.2 i j c) (y.2 i j c)

/-- **the sure value of a play**, found from the end backwards: at an end it is the value of the
end; in a move it is the sure chance with secret lots in the game that has the sure values of what
follows as entries.

* `Ω`: the ends of the play (implicit)
* `u`: a value for each end

The result: a number for each play. -/
noncomputable def sureIn (u : Ω → ℝ) : Contest Ω → ℝ
  | done ω => u ω
  | move p next => sureHidden fun i j => ∑ c, p i j c * sureIn u (next c)

/-- one move: if a lot of the person makes `v` sure in a table `M`, and a second table `N` is
nowhere lower, then `v` is reached in `N` as well.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `x`: the lot of the person: a weight for each own option (implicit)
* `y`: the lot of the others: a weight for each of their options (implicit)
* `M`: a first table (implicit)
* `N`: a second table (implicit)
* `v`: a number (implicit)
* `hx`: `IsLaw x`
* `hy`: `IsLaw y`
* `h`: `∀ (b : B), v ≤ ownMix x M b`
* `hN`: `∀ (a : A) (b : B), M a b ≤ N a b`

The result is an inequality. -/
theorem node_ge {A B : Type} [Fintype A] [Fintype B] {x : A → ℝ} {y : B → ℝ} {M N : A → B → ℝ}
    {v : ℝ} (hx : IsLaw x) (hy : IsLaw y) (h : ∀ b, v ≤ ownMix x M b) (hN : ∀ a b, M a b ≤ N a b) :
    v ≤ ∑ a, x a * ∑ b, y b * N a b :=
  ((le_mean hy h).trans_eq (mix_swap x y M)).trans (sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hN a b) (hy.1 b))
      (hx.1 a))

/-- one move: if a lot of the others allows at most `v` in a table `M`, and a second table `N` is
nowhere higher, then no more than `v` is reached in `N`.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Fintype B]`: finitely many options of the others
* `x`: the lot of the person: a weight for each own option (implicit)
* `y`: the lot of the others: a weight for each of their options (implicit)
* `M`: a first table (implicit)
* `N`: a second table (implicit)
* `v`: a number (implicit)
* `hx`: `IsLaw x`
* `hy`: `IsLaw y`
* `h`: `∀ (a : A), otherMix y M a ≤ v`
* `hN`: `∀ (a : A) (b : B), N a b ≤ M a b`

The result is an inequality. -/
theorem node_le {A B : Type} [Fintype A] [Fintype B] {x : A → ℝ} {y : B → ℝ} {M N : A → B → ℝ}
    {v : ℝ} (hx : IsLaw x) (hy : IsLaw y) (h : ∀ a, otherMix y M a ≤ v)
    (hN : ∀ a b, N a b ≤ M a b) : ∑ a, x a * ∑ b, y b * N a b ≤ v :=
  (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (hN a b) (hy.1 b)) (hx.1 a)).trans (mean_le hx h)

/-- some plan of the person gives at least the sure value, whatever the others plan.

* `Ω`: the ends of the play (implicit)
* `u`: a value for each end
* `T`: the play

The result: for a play without negative chances, such a plan. -/
theorem sureIn_guaranteed (u : Ω → ℝ) : ∀ T : Contest Ω, T.Nonneg →
    ∃ x : T.OwnPlan, T.OwnOk x ∧ ∀ y : T.OtherPlan, T.OtherOk y → T.sureIn u ≤ T.reach u x y
  | done _, _ => ⟨(), trivial, fun _ _ => le_rfl⟩
  | move p next, h => by
    choose z hz g using fun c => sureIn_guaranteed u (next c) (h.2 c)
    obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec fun i j => ∑ c, p i j c * (next c).sureIn u
    refine ⟨(x, fun _ _ c => z c), ⟨hx, fun _ _ c => hz c⟩, fun y hy => ?_⟩
    exact node_ge hx hy.1 h1 fun i j => sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (g c _ (hy.2 i j c)) (h.1 i j c)

/-- some plan of the others allows at most the sure value, whatever the person plans.

* `Ω`: the ends of the play (implicit)
* `u`: a value for each end
* `T`: the play

The result: for a play without negative chances, such a plan. -/
theorem sureIn_prevented (u : Ω → ℝ) : ∀ T : Contest Ω, T.Nonneg →
    ∃ y : T.OtherPlan, T.OtherOk y ∧ ∀ x : T.OwnPlan, T.OwnOk x → T.reach u x y ≤ T.sureIn u
  | done _, _ => ⟨(), trivial, fun _ _ => le_rfl⟩
  | move p next, h => by
    choose z hz g using fun c => sureIn_prevented u (next c) (h.2 c)
    obtain ⟨_, y, hy, h2⟩ := sureHidden_spec fun i j => ∑ c, p i j c * (next c).sureIn u
    refine ⟨(y, fun _ _ c => z c), ⟨hy, fun _ _ c => hz c⟩, fun x hx => ?_⟩
    exact node_le hx.1 hy h2 fun i j => sum_le_sum fun c _ =>
      mul_le_mul_of_nonneg_left (g c _ (hx.2 i j c)) (h.1 i j c)

/-- **The sure value is the greatest number that some plan of the person makes sure of**, against
all plans of the others.

* `Ω`: the ends of the play (implicit)
* `u`: a value for each end
* `T`: the play (implicit)
* `hT`: `T.Nonneg`

The result: it is one of these numbers, and none of them is greater. -/
theorem sureIn_isGreatest (u : Ω → ℝ) {T : Contest Ω} (hT : T.Nonneg) :
    IsGreatest {v | ∃ x : T.OwnPlan, T.OwnOk x ∧
      ∀ y : T.OtherPlan, T.OtherOk y → v ≤ T.reach u x y} (T.sureIn u) := by
  refine ⟨sureIn_guaranteed u T hT, ?_⟩
  rintro v ⟨x, hx, h⟩
  obtain ⟨y, hy, g⟩ := sureIn_prevented u T hT
  exact (h y hy).trans (g x hx)

/-! ## both sides at once -/

/-- the chance to miss a goal is 1 minus the chance to reach it.

* `Ω`: the ends of the play (implicit)
* `u`: a value for each end
* `T`: the play

The result: for a play with laws and two plans with laws, an equation. -/
theorem reach_opposite (u : Ω → ℝ) : ∀ (T : Contest Ω), T.Ok → ∀ (x : T.OwnPlan) (y : T.OtherPlan),
    T.OwnOk x → T.OtherOk y → T.reach (fun ω => 1 - u ω) x y = 1 - T.reach u x y
  | done _, _, _, _, _, _ => rfl
  | move p next, h, x, y, hx, hy => by
    have e : ∀ i j, ∑ c, p i j c * (next c).reach (fun ω => 1 - u ω) (x.2 i j c) (y.2 i j c) =
        1 - ∑ c, p i j c * (next c).reach u (x.2 i j c) (y.2 i j c) := fun i j => by
      have e1 : ∑ c, p i j c * (next c).reach (fun ω => 1 - u ω) (x.2 i j c) (y.2 i j c) =
          ∑ c, (p i j c - p i j c * (next c).reach u (x.2 i j c) (y.2 i j c)) :=
        sum_congr rfl fun c _ => by
          rw [reach_opposite u (next c) (h.2 c) _ _ (hx.2 i j c) (hy.2 i j c)]
          ring
      rw [e1, sum_sub_distrib, (h.1 i j).2]
    simp only [reach, e, mul_sub, mul_one, sum_sub_distrib, hy.1.2, hx.1.2]

/-- **both sides can get in the same play what they can make sure of**, the person for the goal `u`
and the others for the goal `v`. What the others can make sure of for `v` is 1 minus the sure value
of the person for the opposite of `v`.

* `Ω`: the ends of the play (implicit)
* `u`: a value for each end, for the person
* `v`: a value for each end, for the others
* `T`: the play (implicit)
* `hT`: `T.Ok`

The result: a plan for each side, and the two inequalities. -/
theorem both_in_play (u v : Ω → ℝ) {T : Contest Ω} (hT : T.Ok) :
    ∃ (x : T.OwnPlan) (y : T.OtherPlan), T.OwnOk x ∧ T.OtherOk y ∧
      T.sureIn u ≤ T.reach u x y ∧ 1 - T.sureIn (fun ω => 1 - v ω) ≤ T.reach v x y := by
  obtain ⟨x, hx, h1⟩ := sureIn_guaranteed u T hT.nonneg
  obtain ⟨y, hy, h2⟩ := sureIn_prevented (fun ω => 1 - v ω) T hT.nonneg
  refine ⟨x, y, hx, hy, h1 y hy, ?_⟩
  have := h2 x hx
  rw [reach_opposite v T hT x y hx hy] at this
  linarith

/-! ## goals that are paths -/

/-- **a path in a play**: it stops, or it names the next situation and goes on from there.

* `Ω`: the ends of the play (implicit)

The result: a type for each play. -/
def Way : Contest Ω → Type
  | done _ => Unit
  | move (m := m) _ next => Option ((c : Fin (m + 1)) × Way (next c))

/-- the chance that the play goes along a path if both sides follow their plans.

* `Ω`: the ends of the play (implicit)
* `T`: the play

The result: a number for each path, each plan of the person and each plan of the others. -/
noncomputable def along : (T : Contest Ω) → T.Way → T.OwnPlan → T.OtherPlan → ℝ
  | done _, _, _, _ => 1
  | move _ _, none, _, _ => 1
  | move p next, some ⟨c, w⟩, x, y => ∑ i, x.1 i * ∑ j, y.1 j *
      (p i j c * along (next c) w (x.2 i j c) (y.2 i j c))

/-- **the product of the sure chances of the moves along a path**: in each move, the sure chance
with secret lots that the next situation is the one that the path names.

* `Ω`: the ends of the play (implicit)
* `T`: the play

The result: a number for each path. -/
noncomputable def sureAlong : (T : Contest Ω) → T.Way → ℝ
  | done _, _ => 1
  | move _ _, none => 1
  | move p next, some ⟨c, w⟩ => sureHidden (fun i j => p i j c) * sureAlong (next c) w

/-- the product along a path is not negative.

* `Ω`: the ends of the play (implicit)
* `T`: the play

The result: for a play without negative chances and each path, an inequality. -/
theorem sureAlong_nonneg : ∀ (T : Contest Ω), T.Nonneg → ∀ w : T.Way, 0 ≤ T.sureAlong w
  | done _, _, _ => zero_le_one
  | move _ _, _, none => zero_le_one
  | move p next, h, some ⟨c, w⟩ => by
    refine mul_nonneg ?_ (sureAlong_nonneg (next c) (h.2 c) w)
    obtain ⟨_, y, hy, h2⟩ := sureHidden_spec fun i j => p i j c
    exact (sum_nonneg fun j _ => mul_nonneg (hy.1 j) (h.1 0 j c)).trans (h2 0)

/-- both sides have a plan, for example one that always picks the first option.

* `Ω`: the ends of the play (implicit)
* `T`: the play

The result: a plan with laws for each side. -/
theorem plans_ok : ∀ T : Contest Ω, (∃ x, T.OwnOk x) ∧ ∃ y, T.OtherOk y
  | done _ => ⟨⟨(), trivial⟩, (), trivial⟩
  | move p next => by
    choose x hx using fun c => (plans_ok (next c)).1
    choose y hy using fun c => (plans_ok (next c)).2
    exact ⟨⟨(Pi.single 0 1, fun _ _ c => x c), point_law 0, fun _ _ c => hx c⟩,
      (Pi.single 0 1, fun _ _ c => y c), point_law 0, fun _ _ c => hy c⟩

/-- some plan of the person gives the path at least the product of the sure chances, whatever the
others plan.

* `Ω`: the ends of the play (implicit)
* `T`: the play

The result: for a play without negative chances and each path, such a plan. -/
theorem sureAlong_guaranteed : ∀ (T : Contest Ω), T.Nonneg → ∀ w : T.Way,
    ∃ x : T.OwnPlan, T.OwnOk x ∧ ∀ y : T.OtherPlan, T.OtherOk y → T.sureAlong w ≤ T.along w x y
  | done _, _, _ => ⟨(), trivial, fun _ _ => le_rfl⟩
  | move p next, _, none => by
    obtain ⟨x, hx⟩ := (plans_ok (move p next)).1
    exact ⟨x, hx, fun _ _ => le_rfl⟩
  | move p next, h, some ⟨c, w⟩ => by
    classical
    obtain ⟨z, hz, g⟩ := sureAlong_guaranteed (next c) (h.2 c) w
    choose z' hz' using fun c => (plans_ok (next c)).1
    obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec fun i j => p i j c
    refine ⟨(x, fun _ _ d => if e : d = c then e ▸ z else z' d), ⟨hx, fun _ _ d => ?_⟩,
      fun y hy => ?_⟩
    · by_cases e : d = c
      · subst e; simpa using hz
      · simpa [e] using hz' d
    · refine node_ge (M := fun i j => p i j c * (next c).sureAlong w) hx hy.1 (fun j => ?_)
        fun i j => ?_
      · have : ownMix x (fun i j => p i j c * (next c).sureAlong w) j =
            ownMix x (fun i j => p i j c) j * (next c).sureAlong w := by
          simp only [ownMix, sum_mul]
          exact sum_congr rfl fun i _ => by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (h1 j) (sureAlong_nonneg _ (h.2 c) w)
      · refine mul_le_mul_of_nonneg_left ?_ (h.1 i j c)
        simpa using g _ (hy.2 i j c)

/-- some plan of the others gives the path at most the product of the sure chances, whatever the
person plans.

* `Ω`: the ends of the play (implicit)
* `T`: the play

The result: for a play without negative chances and each path, such a plan. -/
theorem sureAlong_prevented : ∀ (T : Contest Ω), T.Nonneg → ∀ w : T.Way,
    ∃ y : T.OtherPlan, T.OtherOk y ∧ ∀ x : T.OwnPlan, T.OwnOk x → T.along w x y ≤ T.sureAlong w
  | done _, _, _ => ⟨(), trivial, fun _ _ => le_rfl⟩
  | move p next, _, none => by
    obtain ⟨y, hy⟩ := (plans_ok (move p next)).2
    exact ⟨y, hy, fun _ _ => le_rfl⟩
  | move p next, h, some ⟨c, w⟩ => by
    classical
    obtain ⟨z, hz, g⟩ := sureAlong_prevented (next c) (h.2 c) w
    choose z' hz' using fun c => (plans_ok (next c)).2
    obtain ⟨_, y, hy, h2⟩ := sureHidden_spec fun i j => p i j c
    refine ⟨(y, fun _ _ d => if e : d = c then e ▸ z else z' d), ⟨hy, fun _ _ d => ?_⟩,
      fun x hx => ?_⟩
    · by_cases e : d = c
      · subst e; simpa using hz
      · simpa [e] using hz' d
    · refine node_le (M := fun i j => p i j c * (next c).sureAlong w) hx.1 hy (fun i => ?_)
        fun i j => ?_
      · have : otherMix y (fun i j => p i j c * (next c).sureAlong w) i =
            otherMix y (fun i j => p i j c) i * (next c).sureAlong w := by
          simp only [otherMix, sum_mul]
          exact sum_congr rfl fun j _ => by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (h2 i) (sureAlong_nonneg _ (h.2 c) w)
      · refine mul_le_mul_of_nonneg_left ?_ (h.1 i j c)
        simpa using g _ (hx.2 i j c)

/-- **For a goal that is a path the sure chances are multiplied**: the greatest chance of the path
that some plan of the person makes sure of is the product of the sure chances of the moves.

* `Ω`: the ends of the play (implicit)
* `T`: the play (implicit)
* `hT`: `T.Nonneg`
* `w`: the path

The result: it is one of these numbers, and none of them is greater. -/
theorem sureAlong_isGreatest {T : Contest Ω} (hT : T.Nonneg) (w : T.Way) :
    IsGreatest {v | ∃ x : T.OwnPlan, T.OwnOk x ∧
      ∀ y : T.OtherPlan, T.OtherOk y → v ≤ T.along w x y} (T.sureAlong w) := by
  refine ⟨sureAlong_guaranteed T hT w, ?_⟩
  rintro v ⟨x, hx, h⟩
  obtain ⟨y, hy, g⟩ := sureAlong_prevented T hT w
  exact (h y hy).trans (g x hx)

/-! ## the sum over all paths -/

/-- there are finitely many paths in a play.

* `Ω`: the ends of the play (implicit)
* `T`: the play

The result is the instance. -/
noncomputable instance ways : (T : Contest Ω) → Fintype T.Way
  | done _ => inferInstanceAs (Fintype Unit)
  | move (m := m) _ next =>
    haveI := fun c => ways (next c)
    inferInstanceAs (Fintype (Option ((c : Fin (m + 1)) × Way (next c))))

/-- **the sum over all paths of the play**, each with a power of its sure chance. With exponent 1 or
more, chances that are spread over many paths count less than sure ones.

* `Ω`: the ends of the play (implicit)
* `ζ`: the exponent
* `T`: the play

The result is a number. -/
noncomputable def total (ζ : ℝ) (T : Contest Ω) : ℝ := ∑ w : T.Way, T.sureAlong w ^ ζ

/-- if the play is over, there is one path, and it is sure.

* `Ω`: the ends of the play (implicit)
* `ζ`: the exponent
* `ω`: an end

The result: the sum is 1. -/
theorem total_done (ζ : ℝ) (ω : Ω) : (done ω).total ζ = 1 := by
  change ∑ _w : Unit, (1 : ℝ) ^ ζ = 1
  simp

/-- the sure chance of a table without negative entries is not negative.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options (implicit)
* `hM`: `∀ (a : A) (b : B), 0 ≤ M a b`

The result is an inequality. -/
theorem sureHidden_nonneg {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    {M : A → B → ℝ} (hM : ∀ a b, 0 ≤ M a b) : 0 ≤ sureHidden M := by
  obtain ⟨_, y, hy, h⟩ := sureHidden_spec M
  exact (sum_nonneg fun b _ => mul_nonneg (hy.1 b) (hM _ b)).trans (h (Classical.arbitrary A))

/-- **the sum over all paths, move by move**: 1 for the path that stops here, plus, for each next
situation, a power of its sure chance times the sum over all paths from there.

* `Ω`: the ends of the play (implicit)
* `n`: the person has `n + 1` options (implicit)
* `k`: the others have `k + 1` options (implicit)
* `m`: there are `m + 1` next situations (implicit)
* `ζ`: the exponent
* `p`: the chance of each next situation, for each option of the person and each option of the
  others
* `next`: the play that follows in each next situation
* `h`: `(Contest.move p next).Nonneg`

The result is an equation. -/
theorem total_move {n k m : ℕ} (ζ : ℝ) (p : Fin (n + 1) → Fin (k + 1) → Fin (m + 1) → ℝ)
    (next : Fin (m + 1) → Contest Ω) (h : (move p next).Nonneg) : (move p next).total ζ =
      1 + ∑ c, sureHidden (fun i j => p i j c) ^ ζ * (next c).total ζ := by
  change ∑ w : Option ((c : Fin (m + 1)) × Way (next c)), (move p next).sureAlong w ^ ζ = _
  rw [Fintype.sum_option]
  congr 1
  · change (1 : ℝ) ^ ζ = 1
    exact Real.one_rpow ζ
  · rw [Fintype.sum_sigma]
    refine sum_congr rfl fun c _ => ?_
    rw [total, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    change (sureHidden (fun i j => p i j c) * (next c).sureAlong w) ^ ζ = _
    exact Real.mul_rpow (sureHidden_nonneg fun i j => h.1 i j c) (sureAlong_nonneg _ (h.2 c) w)

/-- **the others have fewer options, now or later**: the first play arises from the second one if in
each move the others can choose only among some of their options. The person keeps all options, and
each remaining option works as before.

* `Ω`: the ends of the play (implicit)

The result is a relation between plays; its proofs are built with the two rules. -/
inductive Fewer : Contest Ω → Contest Ω → Prop
  /-- A play that is over.

  * `ω`: the end that is reached -/
  | done (ω : Ω) : Fewer (done ω) (done ω)
  /-- The others keep only the options `j b` in the first move, and they have fewer options in the
  rest of the play in the same sense.

  * `n`: the person has `n + 1` options (implicit)
  * `k`: the others have `k + 1` options in the second play (implicit)
  * `k'`: the others have `k' + 1` options in the first play (implicit)
  * `m`: there are `m + 1` next situations (implicit)
  * `p`: the chance of each next situation in the second play, for each pair of options
  * `j`: which options the others keep
  * `next'`: the first play from each next situation on
  * `next`: the second play from each next situation on
  * `h`: `∀ (c : Fin (m + 1)), Fewer (next' c) (next c)` -/
  | move {n k k' m : ℕ} (p : Fin (n + 1) → Fin (k + 1) → Fin (m + 1) → ℝ)
      (j : Fin (k' + 1) → Fin (k + 1)) (next' next : Fin (m + 1) → Contest Ω)
      (h : ∀ c, Fewer (next' c) (next c)) :
      Fewer (move (fun a b c => p a (j b) c) next') (move p next)

/-- if the chances in a play are not negative, neither are they with fewer options of the others.

* `Ω`: the ends of the play (implicit)
* `T'`: the play in which the others have fewer options (implicit)
* `T`: the play with all options of the others (implicit)
* `h`: `T'.Fewer T`

The result: `T.Nonneg` implies the same for the play `T'`. -/
theorem Fewer.nonneg {T' T : Contest Ω} (h : Fewer T' T) : T.Nonneg → T'.Nonneg := by
  induction h with
  | done ω => exact id
  | move p j next' next h ih => exact fun g => ⟨fun a b c => g.1 a (j b) c, fun c => ih c (g.2 c)⟩

/-- the sum over all paths is not negative.

* `Ω`: the ends of the play (implicit)
* `ζ`: the exponent
* `T`: the play (implicit)
* `hT`: `T.Nonneg`

The result is an inequality. -/
theorem total_nonneg (ζ : ℝ) {T : Contest Ω} (hT : T.Nonneg) : 0 ≤ T.total ζ :=
  sum_nonneg fun w _ => Real.rpow_nonneg (sureAlong_nonneg T hT w) ζ

/-- **With fewer options of the others the sum over all paths does not fall.**

* `Ω`: the ends of the play (implicit)
* `ζ`: the exponent (implicit)
* `hζ`: `0 ≤ ζ`
* `T'`: the play in which the others have fewer options (implicit)
* `T`: the play with all options of the others (implicit)
* `h`: `T'.Fewer T`

The result: for a play without negative chances, an inequality. -/
theorem total_fewer {ζ : ℝ} (hζ : 0 ≤ ζ) {T' T : Contest Ω} (h : Fewer T' T) :
    T.Nonneg → T.total ζ ≤ T'.total ζ := by
  induction h with
  | done ω => exact fun _ => le_rfl
  | move p j next' next h ih =>
    intro g
    rw [total_move ζ p next g, total_move ζ _ next' ((Fewer.move p j next' next h).nonneg g)]
    refine add_le_add le_rfl (sum_le_sum fun c _ => ?_)
    refine mul_le_mul (Real.rpow_le_rpow (sureHidden_nonneg fun a b => g.1 a b c) ?_ hζ)
      (ih c (g.2 c)) (total_nonneg ζ (g.2 c))
        (Real.rpow_nonneg (sureHidden_nonneg fun a b => g.1 a (j b) c) ζ)
    obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec fun a b => p a b c
    exact le_sureHidden hx fun b => h1 (j b)

end Contest

end SafeAgents.Others
