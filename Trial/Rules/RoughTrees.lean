import Trial.Rules.RoughBoth
import Trial.Rules.RoughGrowsLevel

/-!
# A world whose situations are finite trees, for errors of the model

`RoughBothLeast.lean` shows that the bounds of `RoughBoth.lean` cannot be improved. For this it
needs, for each number of moves, two hierarchies in which power and long-term level are far apart.
This file builds one pair of hierarchies that serves for all numbers of moves. Its situations are
finite trees (`Tree`), so a situation itself says what can still happen.

## The world

There are one person, one model and a robot with two actions: help and turn away. Every tree has a
sign, `true` or `false`.

* An end (`Tree.edge`) has two numbers: the power and the long-term level there.
* Before the end, a tree (`Tree.node`) has a way, four branches and four times. If the robot helps,
  the person can go along the way. This takes no time and succeeds only with some chance. Each
  action of the robot has two outcomes. Each of them takes its time and leads to one of the four
  branches.

The two hierarchies `grove m ε ε₀ true` and `grove m ε ε₀ false` have the same trees. They differ in
two respects.

* There are only two chances, `1/(2^ε + 1)` and `2^ε/(2^ε + 1)` (`share`). The outcomes of an action
  have one of them each, and the way succeeds with one of them. In the other hierarchy the two
  chances are exchanged. So no chance differs by more than `ε` bits.
* At an end whose sign is not the one of the hierarchy, the power is higher by `ε₀` bits and the
  long-term level lower by `ε₀` bits (`gap`).

So by the signs in a tree one can choose the direction of each error.

## What the next file uses

`Reads` lists all that is used of the two counts of a tree: two bounds, their values at an end, and
how they follow from the counts of the way and of the branches. `grove_reads` says that all this
holds if the robot follows its soft rule.
-/

namespace SafeAgents.Rough
open Hierarchy Constrained OpenHier

/-- A finite tree: all that can still happen from a situation of the example. -/
inductive Tree : Type
  /-- An end.

  * `s`: the sign: in the hierarchy with the other sign the power here is higher by `ε₀` bits and
    the long-term level lower by `ε₀` bits
  * `e`: the power here in the hierarchy `s`, in bits; only its absolute value counts
  * `f`: minus the long-term level here in the hierarchy `s`, in bits -/
  | edge (s : Bool) (e f : ℝ)
  /-- A situation before the end.

  * `s`: the sign: in the hierarchy `s` the way succeeds with the smaller chance and the outcome `b
    = a` of an action `a` has the greater one; in the other hierarchy it is the other way round
  * `w`: the tree to which the way of the person leads; it is open only if the robot helps
  * `k`: the four branches, by the action of the robot (`true`: help) and its outcome
  * `T`: how long the move takes, for each action and outcome; only the absolute value counts -/
  | node (s : Bool) (w : Tree) (k : Bool → Bool → Tree) (T : Bool → Bool → ℝ)

namespace Tree

/-- The sign of a tree. -/
def sign : Tree → Bool
  | edge s _ _ => s
  | node s _ _ _ => s

/-- Whether a tree is an end. -/
def isEdge : Tree → Bool
  | edge _ _ _ => true
  | node _ _ _ _ => false

/-- The tree to which the way of the person leads. For an end it is the end itself. -/
def way : Tree → Tree
  | edge s e f => edge s e f
  | node _ w _ _ => w

/-- The four branches of a tree, by the action of the robot and its outcome. For an end they are the
end itself. -/
def kid : Tree → Bool → Bool → Tree
  | edge s e f => fun _ _ => edge s e f
  | node _ _ k _ => k

/-- How long a move takes, by the action of the robot and its outcome. For an end it is 0. -/
def time : Tree → Bool → Bool → ℝ
  | edge _ _ _ => fun _ _ => 0
  | node _ _ _ T => T

/-- The number of moves left: the length of the longest path to an end. -/
def depth : Tree → ℕ
  | edge _ _ _ => 0
  | node _ w k _ => 1 + max w.depth (max (max (k true true).depth (k true false).depth)
      (max (k false true).depth (k false false).depth))

/-- The power at an end, in bits. For other trees the number 0 stands here; it is never read. -/
noncomputable def power : Tree → ℝ
  | edge _ e _ => |e|
  | node _ _ _ _ => 0

/-- Minus the long-term level at an end, in bits. For other trees the number 0 stands here; it is
never read. -/
noncomputable def low : Tree → ℝ
  | edge _ _ f => f
  | node _ _ _ _ => 0

/-- The power at an end is not negative.

* `t`: the tree

The result is the inequality. -/
theorem power_nonneg : ∀ t : Tree, 0 ≤ t.power
  | edge _ e _ => abs_nonneg e
  | node _ _ _ _ => le_rfl

/-- After the way of the person fewer moves are left.

* `t`: the tree (implicit)
* `h`: the tree is not an end

The result is the inequality. -/
theorem way_depth {t : Tree} (h : t.isEdge = false) : t.way.depth < t.depth := by
  cases t with
  | edge s e f => exact absurd h (by simp [isEdge])
  | node s w k T =>
    simp only [way, depth]
    omega

/-- After an action of the robot fewer moves are left.

* `t`: the tree (implicit)
* `h`: the tree is not an end
* `a`: the action
* `b`: its outcome

The result is the inequality. -/
theorem kid_depth {t : Tree} (h : t.isEdge = false) (a b : Bool) :
    (t.kid a b).depth < t.depth := by
  cases t with
  | edge s e f => exact absurd h (by simp [isEdge])
  | node s w k T =>
    simp only [kid, depth]
    cases a <;> cases b <;> omega

/-- If all four branches have `n` moves left and the way leads to at most `n`, the tree has `n + 1`
moves left.

* `s`: the sign of the tree (implicit)
* `w`: the tree to which the way leads (implicit)
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome (implicit)
* `T`: how long each outcome takes (implicit)
* `n`: the number of moves left in the branches (implicit)
* `hw`: after the way at most `n` moves are left
* `hk`: in each branch `n` moves are left

The result is the equation. -/
theorem depth_node {s : Bool} {w : Tree} {k : Bool → Bool → Tree} {T : Bool → Bool → ℝ} {n : ℕ}
    (hw : w.depth ≤ n) (hk : ∀ a b, (k a b).depth = n) : (node s w k T).depth = n + 1 := by
  simp only [depth, hk]
  omega

end Tree

/-- The situations of the only model: all finite trees. The argument, the name of the model, plays
no role. -/
abbrev TreeSt (_ : Unit) : Type := Tree

/-- The two chances of the example: `1/(2^ε + 1)` and `2^ε/(2^ε + 1)`. Their sum is 1, and the
second one is `2^ε` times the first one.

* `ε`: the error of the chances, in bits
* `c`: `true` for the first one, `false` for the second one

The result is the chance. -/
noncomputable def share (ε : ℝ) (c : Bool) : ℝ := (if c then 1 else 2 ^ ε) / (2 ^ ε + 1)

/-- The mean of two values with these two chances.

* `ε`: the error of the chances, in bits
* `c`: the outcome with the chance `2^ε/(2^ε + 1)`
* `f`: the value of each outcome

The result is a number. -/
noncomputable def avg (ε : ℝ) (c : Bool) (f : Bool → ℝ) : ℝ :=
  share ε (!c) * f true + share ε c * f false

/-- The outcome of an action that has the chance `2^ε/(2^ε + 1)`.

* `r`: which of the two hierarchies
* `s`: the sign of the tree
* `a`: the action of the robot, `true` for help

The result: `a` itself if tree and hierarchy have the same sign, else the other outcome. -/
def turn (r s a : Bool) : Bool := xor (xor r s) a

/-- By how many bits the values at an end are higher.

* `ε₀`: the error of the values at the end, in bits
* `r`: which of the two hierarchies
* `s`: the sign of the end

The result: 0 if the end and the hierarchy have the same sign, else `ε₀`. -/
noncomputable def gap (ε₀ : ℝ) (r s : Bool) : ℝ := if r = s then 0 else ε₀

variable {m : MetricPar} {ε ε₀ : ℝ} {r : Bool}

/-- Both chances are positive.

* `ε`: the error of the chances, in bits
* `c`: which of the two chances

The result is the inequality. -/
theorem share_pos (ε : ℝ) (c : Bool) : 0 < share ε c := by
  have h : (0 : ℝ) < 2 ^ ε := Real.rpow_pos_of_pos two_pos _
  cases c <;> simp only [share] <;> norm_num <;> positivity

/-- The sum of the two chances is 1.

* `ε`: the error of the chances, in bits
* `c`: which of them stands second

The result is the equation. -/
theorem share_add (ε : ℝ) (c : Bool) : share ε (!c) + share ε c = 1 := by
  have h : (0 : ℝ) < 2 ^ ε := Real.rpow_pos_of_pos two_pos _
  have h1 : (2 : ℝ) ^ ε + 1 ≠ 0 := by positivity
  cases c <;> simp only [share] <;> norm_num <;> field_simp; ring

/-- The second chance is `2^ε` times the first one.

* `ε`: the error of the chances, in bits

The result is the equation. -/
theorem share_false (ε : ℝ) : share ε false = 2 ^ ε * share ε true := by
  simp only [share]
  norm_num
  ring

/-- Both chances are at most 1.

* `ε`: the error of the chances, in bits
* `c`: which of the two chances

The result is the inequality. -/
theorem share_le (ε : ℝ) (c : Bool) : share ε c ≤ 1 := by
  have h := share_add ε c
  have h1 := share_pos ε (!c)
  linarith

/-- The two chances differ by at most `ε` bits.

* `ε`: the error of the chances, in bits (implicit)
* `hε`: the error of the chances is not negative
* `c`, `c'`: which chances are compared

The result is the bound, in both directions. -/
theorem share_near (hε : 0 ≤ ε) (c c' : Bool) : Upto ε (share ε c) (share ε c') := by
  have h1 : (1 : ℝ) ≤ 2 ^ ε := Real.one_le_rpow one_le_two hε
  have h2 := share_pos ε true
  have h3 := share_false ε
  have h4 : share ε true ≤ 2 ^ ε * share ε true := le_mul_of_one_le_left h2.le h1
  have h5 : share ε true ≤ 2 ^ ε * (2 ^ ε * share ε true) :=
    h4.trans (le_mul_of_one_le_left (h2.le.trans h4) h1)
  cases c <;> cases c' <;> constructor <;> (try simp only [h3]) <;> first
    | exact h4
    | exact h5
    | exact le_rfl
    | exact le_mul_of_one_le_left (h2.le.trans h4) h1

/-- If the two chances are exchanged, the mean changes by at most `ε` bits.

* `ε`: the error of the chances, in bits (implicit)
* `hε`: the error of the chances is not negative
* `c`, `c'`: which outcome has the greater chance, in the first mean and in the second one
* `f`, `hf`: the value of each outcome, never negative

The result is the bound, in both directions. -/
theorem avg_near (hε : 0 ≤ ε) (c c' : Bool) {f : Bool → ℝ} (hf : ∀ b, 0 ≤ f b) :
    Upto ε (avg ε c f) (avg ε c' f) := by
  unfold avg
  rw [mul_comm _ (f true), mul_comm _ (f false), mul_comm _ (f true), mul_comm _ (f false)]
  exact ((share_near hε _ _).const_mul (hf _)).add ((share_near hε _ _).const_mul (hf _))

/-- The mean of two positive values is positive.

* `ε`: the error of the chances, in bits (implicit)
* `c`: which outcome has the greater chance
* `f`, `hf`: the value of each outcome, positive

The result is the inequality. -/
theorem avg_pos (c : Bool) {f : Bool → ℝ} (hf : ∀ b, 0 < f b) : 0 < avg ε c f :=
  add_pos (mul_pos (share_pos _ _) (hf _)) (mul_pos (share_pos _ _) (hf _))

/-- The mean is at most a common upper bound of the two values.

* `ε`: the error of the chances, in bits (implicit)
* `c`: which outcome has the greater chance
* `f`: the value of each outcome (implicit)
* `B`, `hf`: an upper bound of both values

The result is the inequality. -/
theorem avg_le (c : Bool) {f : Bool → ℝ} {B : ℝ} (hf : ∀ b, f b ≤ B) : avg ε c f ≤ B := by
  have h1 := mul_le_mul_of_nonneg_left (hf true) (share_pos ε (!c)).le
  have h2 := mul_le_mul_of_nonneg_left (hf false) (share_pos ε c).le
  have h3 := share_add ε c
  calc avg ε c f ≤ share ε (!c) * B + share ε c * B := add_le_add h1 h2
    _ = B := by rw [← add_mul, h3, one_mul]

/-- What happens after an action of the robot: the chance of each time with the tree that follows.

* `ε`: the error of the chances, in bits
* `r`: which of the two hierarchies
* `t`: the tree
* `a`: the action of the robot, `true` for help

The result is a list of chances over pairs of a time and a tree. -/
noncomputable def treeLaw (ε : ℝ) (r : Bool) (t : Tree) (a : Bool) : Meas ℝ (ℝ × Tree) :=
  share ε (!turn r t.sign a) • Meas.pure (|t.time a true|, t.kid a true) +
    share ε (turn r t.sign a) • Meas.pure (|t.time a false|, t.kid a false)

/-- A mean over what happens after an action is the mean `avg` of two values.

* `ε`: the error of the chances, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `t`: the tree
* `a`: the action of the robot
* `w`: the value of a time with the tree that follows

The result is the equation. -/
theorem expect_treeLaw (t : Tree) (a : Bool) (w : ℝ × Tree → ℝ) :
    Meas.expect (treeLaw ε r t a) w =
      avg ε (turn r t.sign a) fun b => w (|t.time a b|, t.kid a b) := by
  rw [treeLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
    Meas.expect_pure, smul_eq_mul, smul_eq_mul]
  rfl

/-- After an action only its two outcomes can occur.

* `ε`: the error of the chances, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `t`: the tree (implicit)
* `a`: the action of the robot (implicit)
* `y`, `h`: a pair of a time and a tree that has a chance

The result: `y` belongs to one of the two outcomes `b`. -/
theorem treeLaw_mem {t : Tree} {a : Bool} {y : ℝ × Tree} (h : y ∈ (treeLaw ε r t a).support) :
    ∃ b, y = (|t.time a b|, t.kid a b) := by
  classical
  rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
  · exact ⟨true, Finset.mem_singleton.1
      (Finsupp.support_single_subset (Finsupp.support_smul h))⟩
  · exact ⟨false, Finset.mem_singleton.1
      (Finsupp.support_single_subset (Finsupp.support_smul h))⟩

/-- The chances of what happens after an action are not negative, and their sum is 1.

* `ε`: the error of the chances, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `t`: the tree
* `a`: the action of the robot

The result is this property. -/
theorem treeLaw_isProb (t : Tree) (a : Bool) : (treeLaw ε r t a).IsProb := by
  have h := share_add ε (turn r t.sign a)
  rw [treeLaw, show share ε (turn r t.sign a) = 1 - share ε (!turn r t.sign a) by linarith]
  exact WholeLow.isProb_mixture (Meas.isProb_pure _) (Meas.isProb_pure _)
    ⟨(share_pos _ _).le, share_le _ _⟩

/-- **The two hierarchies of the example**, one for each value of `r`. There are one person, one
model and two actions of the robot; `true` stands for help. The person has one option, the way. It
is open only if the robot helps, and it takes no time.

* `m`: the numbers of the metric
* `ε`: the error of the chances, in bits
* `ε₀`: the error of the values at the end, in bits
* `r`: which of the two hierarchies

The result is a hierarchy of models with the values at its end. -/
noncomputable def grove (m : MetricPar) (ε ε₀ : ℝ) (r : Bool) :
    OpenHier Unit Unit Bool Unit TreeSt where
  base :=
    { model := fun _ =>
        { terminal := Tree.isEdge
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ t => {(none, t.way)}
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => 0
          robotMenu := fun _ => Finset.univ
          moveLawOf := treeLaw ε r
          rank := Tree.depth }
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ x => Meas.pure x
      rank := fun s => match s with
        | [] => 0
        | ix :: up => ix.2.depth + (up.map fun ix => ix.2.depth + 1).sum }
  aimOf _ _ t _ a := if a then share ε (!(xor r t.sign)) • Meas.pure 0 else 0
  par := m
  edgeV _ s := match s with
    | [] => 1
    | ix :: _ => (2 : ℝ) ^ (m.ζ * (ix.2.power + gap ε₀ r ix.2.sign))
  edgeVL s := match s with
    | [] => 1
    | ix :: _ => (2 : ℝ) ^ (m.η * (ix.2.low + gap ε₀ r ix.2.sign))

/-- The situation in which the only model is at a given tree.

* `t`: the tree

The result is a list with one entry. -/
def spot (t : Tree) : Sit Unit TreeSt := [⟨(), t⟩]

/-- When one model hands over to another one in the example. A situation with one entry never does,
so this concerns only longer lists, which no play from `spot t` reaches.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `s`, `μ`, `h`: a situation from which there is a hand-over, and the chances of what follows

The result: the first entry is an end `x`, and it takes the place of the entry below. -/
theorem grove_hand {s : Sit Unit TreeSt} {μ : Meas ℝ (Sit Unit TreeSt)}
    (h : (grove m ε ε₀ r).base.hand s = some μ) :
    ∃ (x : Tree) (j : Σ i, TreeSt i) (up : Sit Unit TreeSt), x.isEdge = true ∧
      s = (⟨(), x⟩ : Σ i, TreeSt i) :: j :: up ∧
        μ = Meas.pure ((⟨(), x⟩ : Σ i, TreeSt i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] =>
    cases hx : x.isEdge <;>
      exact absurd h (by simp [hand, enterStep, exitStep, grove, hx])
  | ⟨_, x⟩ :: j :: up =>
    cases hx : x.isEdge with
    | true =>
      refine ⟨x, j, up, hx, rfl, ?_⟩
      have h1 : (grove m ε ε₀ r).base.hand ((⟨(), x⟩ : Σ i, TreeSt i) :: j :: up) =
          some (Meas.pure ((⟨(), x⟩ : Σ i, TreeSt i) :: up)) := by
        simp [hand, exitStep, grove, hx, Meas.map, Meas.pure]
      exact (Option.some.inj (h1.symm.trans h)).symm
    | false => exact absurd h (by simp [hand, enterStep, grove, hx])

/-- In a situation with one entry there is no hand-over.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `t`: the tree

The result is the equation. -/
theorem grove_spot (t : Tree) : (grove m ε ε₀ r).base.hand (spot t) = none := by
  cases hx : t.isEdge <;> simp [hand, enterStep, exitStep, grove, spot, hx]

/-- In the example the number of moves left is the depth of the tree.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `t`: the tree

The result is the equation. -/
theorem grove_rank (t : Tree) : (grove m ε ε₀ r).base.rank (spot t) = t.depth := by
  simp [grove, spot]

/-- In both hierarchies every move leaves fewer moves, and before the end the robot has an action.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `r`: which of the two hierarchies (implicit)

The result: the hierarchy meets `Ok`. -/
theorem grove_ok : (grove m ε ε₀ r).Ok where
  hand s μ hμ s' hs' := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := grove_hand hμ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
    simp only [grove, List.map_cons, List.sum_cons]
    omega
  way i x up hh ht _ y hy := by
    obtain rfl := Finset.mem_singleton.1 hy
    exact Nat.add_lt_add_right (Tree.way_depth ht) _
  act i x up hh ht a _ y hy := by
    obtain ⟨b, rfl⟩ := treeLaw_mem hy
    exact Nat.add_lt_add_right (Tree.kid_depth ht a b) _
  menu s hs he := ⟨true, by
    match s with
    | [] => exact absurd he (by simp [atEdge])
    | ⟨_, x⟩ :: up => exact Finset.mem_univ _⟩

/-- The values at an end are never lowered.

* `ε₀`: the error of the values at the end, in bits (implicit)
* `h0`: the error of the values is not negative
* `r`: which of the two hierarchies
* `s`: the sign of the end

The result is the inequality. -/
theorem gap_nonneg (h0 : 0 ≤ ε₀) (r s : Bool) : 0 ≤ gap ε₀ r s := by
  unfold gap
  split_ifs
  · exact le_rfl
  · exact h0

/-- In the two hierarchies the values at an end differ by at most `ε₀` bits.

* `ε₀`: the error of the values at the end, in bits (implicit)
* `h0`: the error of the values is not negative
* `r`, `r'`: the hierarchies that are compared
* `s`: the sign of the end

The result is the bound. -/
theorem gap_near (h0 : 0 ≤ ε₀) (r r' s : Bool) : |gap ε₀ r s - gap ε₀ r' s| ≤ ε₀ := by
  have h1 : |ε₀| = ε₀ := abs_of_nonneg h0
  unfold gap
  split_ifs <;> simp [h0, h1]

/-- The chances and values of both hierarchies are as the metric needs them.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `hζ`: the exponent for sure chances is positive
* `hp`: the volume with which the metric compares is positive
* `hω`: the robot discounts
* `h0`: the error of the values is not negative

The result: the hierarchy meets `Sound`. -/
theorem grove_sound (hζ : 0 < m.ζ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀) :
    (grove m ε ε₀ r).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp.le
  zeta := hζ
  humans _ := zero_lt_one
  aim i h x y a := by
    cases a with
    | true =>
      intro d
      show 0 ≤ (share ε (!(xor r x.sign)) • Meas.pure (0 : ℝ) : Meas ℝ ℝ) d
      rw [Finsupp.smul_apply]
      exact mul_nonneg (share_pos _ _).le ((Meas.isProb_pure (K := ℝ) (0 : ℝ)).1 d)
    | false => exact le_rfl
  move _ x _ a _ := treeLaw_isProb x a
  dur _ x _ a _ y hy := by
    obtain ⟨b, rfl⟩ := treeLaw_mem hy
    exact abs_nonneg _
  handed s μ hμ := by
    obtain ⟨x, j, up, hx, rfl, rfl⟩ := grove_hand hμ
    exact Meas.isProb_pure _
  rate := hω
  one_le_edge _ s := by
    match s with
    | [] => exact le_rfl
    | ix :: _ =>
      exact Real.one_le_rpow one_le_two
        (mul_nonneg hζ.le (add_nonneg ix.2.power_nonneg (gap_nonneg h0 _ _)))
  edge_pos s := by
    match s with
    | [] => exact zero_lt_one
    | ix :: _ => exact Real.rpow_pos_of_pos two_pos _

/-- The long-term counts at the end differ by at most `η ε₀` bits, so the long-term levels there by
at most `ε₀` bits.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `hη`: the exponent of the long-term level is positive
* `h0`: the error of the values is not negative
* `r`, `r'`: the hierarchies that are compared
* `s`: the situation

The result is the bound, in both directions. -/
theorem grove_edge (hη : 0 ≤ m.η) (h0 : 0 ≤ ε₀) (r r' : Bool) (s : Sit Unit TreeSt) :
    Upto (m.η * ε₀) ((grove m ε ε₀ r).edgeVL s) ((grove m ε ε₀ r').edgeVL s) := by
  match s with
  | [] => exact upto_self (mul_nonneg hη h0) zero_le_one
  | ix :: _ =>
    refine upto_two_rpow ?_
    rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_nonneg hη]
    exact mul_le_mul_of_nonneg_left (gap_near h0 _ _ _) hη

/-- **The two hierarchies are close to each other**: no chance differs by more than `ε` bits, and no
power at an end by more than `ε₀` bits. All times are the same.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `hζ`: the exponent for sure chances is positive
* `hη`: the exponent of the long-term level is positive
* `hω`: the robot discounts
* `hε`: the error of the chances is not negative
* `h0`: the error of the values is not negative
* `r`, `r'`: the hierarchies that are compared

The result: the hierarchies meet `Near`. -/
theorem grove_near (hζ : 0 ≤ m.ζ) (hη : 0 ≤ m.η) (hω : 0 < m.ωr) (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀)
    (r r' : Bool) :
    Near (grove m ε ε₀ r) (grove m ε ε₀ r') ε ε₀ := by
  refine ⟨rfl, rfl, fun s => Iff.rfl, fun s μ μ' k1 k2 a => ?_, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ x _ a => ?_, fun _ x _ a _ u v hu hv => ?_,
    fun _ x _ a _ v hv => ?_, fun j s => ?_, fun s => ?_⟩
  · obtain rfl : μ = μ' := Option.some.inj (k1.symm.trans k2)
    have : 0 ≤ μ a := by
      obtain ⟨x, j, up, hx, rfl, rfl⟩ := grove_hand k1
      exact (Meas.isProb_pure (K := ℝ) _).1 a
    exact upto_self (mul_nonneg (le_min hζ zero_le_one) hε) this
  · cases a with
    | true =>
      show Upto ε (Meas.expect (share ε (!(xor r x.sign)) • Meas.pure 0) _)
        (Meas.expect (share ε (!(xor r' x.sign)) • Meas.pure 0) _)
      rw [Meas.expect_smul, Meas.expect_smul, Meas.expect_pure, smul_eq_mul, smul_eq_mul,
        mul_comm (share _ _), mul_comm (share _ _)]
      exact (share_near hε _ _).const_mul (Real.exp_pos _).le
    | false =>
      show Upto ε (Meas.expect 0 _) (Meas.expect 0 _)
      rw [Meas.expect_zero]
      exact upto_self hε le_rfl
  · show Upto ε (Meas.expect (treeLaw ε r x a) _) (Meas.expect (treeLaw ε r' x a) _)
    rw [expect_treeLaw, expect_treeLaw]
    refine avg_near hε _ _ fun b => add_nonneg (mul_nonneg hu ?_)
      (mul_nonneg (Real.exp_pos _).le (hv _))
    exact stayExp_nonneg hω (abs_nonneg _)
  · show Upto ε (Meas.expect (treeLaw ε r x a) _) (Meas.expect (treeLaw ε r' x a) _)
    rw [expect_treeLaw, expect_treeLaw]
    exact avg_near hε _ _ fun b => hv _
  · match s with
    | [] => exact upto_self (mul_nonneg hζ h0) zero_le_one
    | ix :: _ =>
      refine upto_two_rpow ?_
      rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_nonneg hζ]
      exact mul_le_mul_of_nonneg_left (gap_near h0 _ _ _) hζ
  · match s with
    | [] => exact upto_self (mul_nonneg (add_nonneg zero_le_one hη) h0) zero_le_one
    | ix :: _ =>
      refine upto_two_rpow ?_
      rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_nonneg hη]
      exact (mul_le_mul_of_nonneg_left (gap_near h0 _ _ _) hη).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) h0)

variable {p : Sit Unit TreeSt → Bool → ℝ}

/-- The count of the person before the end: 1 plus the term of the way.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `p`: the chances with which the robot acts (implicit)
* `t`, `ht`: a tree that is not an end

The result is the equation. -/
theorem grove_V {t : Tree} (ht : t.isEdge = false) : (grove m ε ε₀ r).V p () (spot t) =
    1 + termReal m.ζ (1 / m.p₀) (p (spot t) true * share ε (!(xor r t.sign))) *
      (grove m ε ε₀ r).V p () (spot t.way) := by
  rw [spot, V_move grove_ok p () (grove_spot t) ht]
  show 1 + ∑ y ∈ {((none : Option Unit), t.way)}, _ = _
  rw [Finset.sum_singleton]
  show 1 + termReal m.ζ ((1 * 1) / m.p₀) (∑ a : Bool, p (spot t) a *
    Meas.expect ((grove m ε ε₀ r).aimOf () () t (none, t.way) a) (expFactor m.ωH)) * _ = _
  have h1 : Meas.expect ((grove m ε ε₀ r).aimOf () () t (none, t.way) true) (expFactor m.ωH) =
      share ε (!(xor r t.sign)) := by
    show Meas.expect (share ε (!(xor r t.sign)) • Meas.pure 0) _ = _
    rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul, expFactor, mul_zero, neg_zero,
      Real.exp_zero, mul_one]
  have h2 : Meas.expect ((grove m ε ε₀ r).aimOf () () t (none, t.way) false) (expFactor m.ωH) =
      0 := Meas.expect_zero _
  rw [Fintype.sum_bool, h1, h2, mul_zero, add_zero, one_mul]
  rfl

/-- The long-term count before the end: a mean over the actions of the robot and their outcomes.
Each outcome has the value of the power now, for the time it takes, and the discounted long-term
count of its branch.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `p`: the chances with which the robot acts (implicit)
* `t`, `ht`: a tree that is not an end

The result is the equation. -/
theorem grove_VL {t : Tree} (ht : t.isEdge = false) : (grove m ε ε₀ r).VL p (spot t) =
    ∑ a : Bool, p (spot t) a * avg ε (turn r t.sign a) fun b =>
      (2 : ℝ) ^ (-(m.η * (grove m ε ε₀ r).P p (spot t))) * stayExp m.ωr |t.time a b| +
        expFactor m.ωr |t.time a b| * (grove m ε ε₀ r).VL p (spot (t.kid a b)) := by
  rw [spot, VL_move grove_ok p (grove_spot t) ht]
  show ∑ a : Bool, p (spot t) a * Meas.expect (treeLaw ε r t a) _ = _
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [expect_treeLaw]
  rfl

/-- With one person the power is the logarithm of the count of this person, divided by `ζ`.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `p`: the chances with which the robot acts (implicit)
* `hξ`: the exponent that compares the persons is not 0
* `s`: the situation

The result is the equation. -/
theorem grove_P (hξ : m.ξ ≠ 0) (s : Sit Unit TreeSt) : (grove m ε ε₀ r).P p s =
    levelI m.ζ ((grove m ε ε₀ r).V p () s) := by
  show levelP m.ξ (fun _ : Unit => (1 : ℝ))
    (fun _ => levelI m.ζ ((grove m ε ε₀ r).V p () s)) = _
  rw [levelP, Fintype.sum_unique, one_mul, Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- The chance of help by the soft rule: `1/(1 + (X/Y)^(β/η))`. A smaller long-term count means a
higher long-term level.

* `m`: the numbers of the metric
* `X`: the mean long-term count after help
* `Y`: the mean long-term count after turning away

The result is the chance. -/
noncomputable def odds (m : MetricPar) (X Y : ℝ) : ℝ := 1 / (1 + (X / Y) ^ (m.β / m.η))

/-- With the soft rule the robot helps with the chance `odds` of the mean long-term counts after its
two actions.

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `r`: which of the two hierarchies (implicit)
* `p`, `hc`: the chances with which the robot acts, by the soft rule
* `hN`: the chances and values are as the metric needs them
* `t`, `ht`: a tree that is not an end

The result: the chances of the two actions. -/
theorem grove_chance (hN : (grove m ε ε₀ r).Sound) (hc : (grove m ε ε₀ r).Consistent p) {t : Tree}
    (ht : t.isEdge = false) :
    p (spot t) true = odds m
      (avg ε (turn r t.sign true) fun b => (grove m ε ε₀ r).VL p (spot (t.kid true b)))
      (avg ε (turn r t.sign false) fun b => (grove m ε ε₀ r).VL p (spot (t.kid false b))) ∧
      p (spot t) false = 1 - p (spot t) true := by
  have hp := consistent_laws grove_ok hc
  have l0 : ∀ s, 0 < (grove m ε ε₀ r).VL p s := fun s => VL_pos grove_ok hN hp s
  obtain ⟨X, hX⟩ : ∃ X, X = fun a : Bool => avg ε (turn r t.sign a) fun b =>
    (grove m ε ε₀ r).VL p (spot (t.kid a b)) := ⟨_, rfl⟩
  have X0 : ∀ a, 0 < X a := fun a => hX ▸ avg_pos _ fun b => l0 _
  have key : ∀ c : ℝ, 0 < c → (2 : ℝ) ^ (m.β * levelL m.η c) = c ^ (-(m.β / m.η)) := fun c hc => by
    rw [levelL, show m.β * (-(1 / m.η) * Real.logb 2 c) = Real.logb 2 c * (-(m.β / m.η)) by ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hc]
  have q1 : ∀ a, (grove m ε ε₀ r).Q p (spot t) a = levelL m.η (X a) := fun a => by
    rw [spot, Q_eq grove_ok]
    show levelL m.η (Meas.expect (treeLaw ε r t a) _) = _
    rw [expect_treeLaw, hX]
    rfl
  have h1 : ∀ c, p (spot t) c = softRule (Finset.univ : Finset Bool) m.β
      (fun c => (grove m ε ε₀ r).Q p (spot t) c) c := fun c => hc (spot t) ⟨grove_spot t, ht⟩ c
  have h4 := h1 true
  have h5 := h1 false
  simp only [softRule, Finset.mem_univ, ite_true, Fintype.sum_bool, q1, key _ (X0 _)] at h4 h5
  have a1 := Real.rpow_pos_of_pos (X0 true) (-(m.β / m.η))
  have a2 := Real.rpow_pos_of_pos (X0 false) (-(m.β / m.η))
  have h6 : p (spot t) true = odds m (X true) (X false) := by
    have b1 := Real.rpow_pos_of_pos (X0 true) (m.β / m.η)
    have b2 := Real.rpow_pos_of_pos (X0 false) (m.β / m.η)
    rw [h4, odds, Real.rpow_neg (X0 _).le, Real.rpow_neg (X0 _).le,
      Real.div_rpow (X0 _).le (X0 _).le]
    field_simp
  refine ⟨h6.trans (by rw [hX]), ?_⟩
  rw [h4, h5]
  field_simp
  ring

/-- The chance with which the robot helps at a tree, from the long-term counts of its four branches.

* `m`: the numbers of the metric
* `ε`: the error of the chances, in bits
* `W`: the long-term count of each tree in each hierarchy
* `r`: which of the two hierarchies
* `s`: the sign of the tree
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome

The result is the chance. -/
noncomputable def help (m : MetricPar) (ε : ℝ) (W : Bool → Tree → ℝ) (r s : Bool)
    (k : Bool → Bool → Tree) : ℝ :=
  odds m (avg ε (turn r s true) fun b => W r (k true b))
    (avg ε (turn r s false) fun b => W r (k false b))

/-- The mean of four numbers, one for each action of the robot and each outcome, with the chances of
the soft rule and of the outcomes.

* `m`: the numbers of the metric
* `ε`: the error of the chances, in bits
* `W`: the long-term count of each tree in each hierarchy
* `r`: which of the two hierarchies
* `s`: the sign of the tree
* `k`: the four branches, by the action of the robot (`true`: help) and its outcome
* `f`: the four numbers

The result is a number. -/
noncomputable def blend (m : MetricPar) (ε : ℝ) (W : Bool → Tree → ℝ) (r s : Bool)
    (k : Bool → Bool → Tree) (f : Bool → Bool → ℝ) : ℝ :=
  help m ε W r s k * avg ε (turn r s true) (f true) +
    (1 - help m ε W r s k) * avg ε (turn r s false) (f false)

/-- **All that is used of the counts of the example**: two bounds, their values at an end, and how
they follow from the counts of the way and of the branches.

* `m`: the numbers of the metric
* `ε`: the error of the chances, in bits
* `ε₀`: the error of the values at the end, in bits
* `C`: the count of the person at each tree, in each hierarchy
* `W`: the long-term count at each tree, in each hierarchy

The result: these numbers belong together in this way. -/
structure Reads (m : MetricPar) (ε ε₀ : ℝ) (C W : Bool → Tree → ℝ) : Prop where
  /-- No count is below 1. -/
  one_le : ∀ r t, 1 ≤ C r t
  /-- Every long-term count is positive. -/
  pos : ∀ r t, 0 < W r t
  /-- The count at an end is `2^ζ` to the power there. -/
  edgeC : ∀ r s e f, C r (.edge s e f) = 2 ^ (m.ζ * (|e| + gap ε₀ r s))
  /-- The long-term count at an end is `2^(-η)` to the long-term level there. -/
  edgeW : ∀ r s e f, W r (.edge s e f) = 2 ^ (m.η * (f + gap ε₀ r s))
  /-- The count before the end: 1 plus the term of the way, which succeeds only if the robot helps.
  -/
  nodeC : ∀ r s w k T, C r (.node s w k T) =
    1 + (1 / m.p₀) ^ (1 - m.ζ) * (help m ε W r s k * share ε (!(xor r s))) ^ m.ζ * C r w
  /-- The long-term count before the end: the part of the power now, for as long as the move takes,
  and the discounted long-term counts of the branches. -/
  nodeW : ∀ r s w k T, W r (.node s w k T) = C r (.node s w k T) ^ (-(m.η / m.ζ)) *
      blend m ε W r s k (fun a b => stayExp m.ωr |T a b|) +
    blend m ε W r s k (fun a b => expFactor m.ωr |T a b| * W r (k a b))

/-- **If the robot follows the soft rule in both hierarchies, their counts are as `Reads` says.**

* `m`: the numbers of the metric (implicit)
* `ε`: the error of the chances, in bits (implicit)
* `ε₀`: the error of the values at the end, in bits (implicit)
* `hζ`: the exponent for sure chances is positive
* `hξ`: the exponent that compares the persons is positive
* `hp`: the volume with which the metric compares is positive
* `hω`: the robot discounts
* `h0`: the error of the values is not negative
* `p`, `hc`: the chances with which the robot acts in each hierarchy, by the soft rule

The result: `Reads` for the counts of the two hierarchies. -/
theorem grove_reads (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hp : 0 < m.p₀) (hω : 0 < m.ωr) (h0 : 0 ≤ ε₀)
    {p : Bool → Sit Unit TreeSt → Bool → ℝ} (hc : ∀ r, (grove m ε ε₀ r).Consistent (p r)) :
    Reads m ε ε₀ (fun r t => (grove m ε ε₀ r).V (p r) () (spot t))
      fun r t => (grove m ε ε₀ r).VL (p r) (spot t) where
  one_le r t := one_le_V grove_ok (grove_sound hζ hp hω h0) (consistent_laws grove_ok (hc r)) _ _
  pos r t := VL_pos grove_ok (grove_sound hζ hp hω h0) (consistent_laws grove_ok (hc r)) _
  edgeC r s e f := V_edge (p r) () (grove_spot _) rfl
  edgeW r s e f := VL_edge (p r) (grove_spot _) rfl
  nodeC r s w k T := by
    rw [grove_V rfl, (grove_chance (grove_sound hζ hp hω h0) (hc r) rfl).1]
    rfl
  nodeW r s w k T := by
    have h1 : 0 < (grove m ε ε₀ r).V (p r) () (spot (.node s w k T)) := zero_lt_one.trans_le
      (one_le_V grove_ok (grove_sound hζ hp hω h0) (consistent_laws grove_ok (hc r)) _ _)
    have h2 : (2 : ℝ) ^ (-(m.η * (grove m ε ε₀ r).P (p r) (spot (.node s w k T)))) =
        (grove m ε ε₀ r).V (p r) () (spot (.node s w k T)) ^ (-(m.η / m.ζ)) := by
      rw [grove_P hξ.ne', levelI, show ∀ x : ℝ, -(m.η * (1 / m.ζ * x)) = x * (-(m.η / m.ζ)) from
        fun x => by ring, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) h1]
    have h3 := grove_chance (grove_sound hζ hp hω h0) (hc r) (t := .node s w k T) rfl
    have h4 : p r (spot (.node s w k T)) true =
        help m ε (fun r t => (grove m ε ε₀ r).VL (p r) (spot t)) r s k := h3.1
    rw [grove_VL rfl, Fintype.sum_bool, h3.2, h4, h2]
    simp only [blend, avg, Tree.time, Tree.kid, Tree.sign]
    ring

end SafeAgents.Rough
