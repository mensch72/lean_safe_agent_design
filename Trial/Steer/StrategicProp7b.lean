import Trial.Steer.StrategicProp8

/-!
# Trial: The one fleet value that extends one robot's and does not change when robots merge

A function of settings that equals S_r⁺ on settings with one robot and does not change under
coalition merges is S_R⁺ (`prop7b_joint` in `Trial/Steer/Strategic.lean`).

* **Existence.**  S_R⁺ itself has the two properties (`jointAttSteer_one`,
  `jointAttSteer_coalition`), so the hypotheses of Prop. 7(b) can be met, and there is exactly one
  such function (`prop7b_existsUnique`).
* **Product fleets.**  On a product fleet such a function is the sum of the robots' S_r⁺:
  `prop7b_prod` for components that satisfy `StratSetting.WF`, `prop7b_prod_of_pos` under the
  hypotheses of `prop8a_prod_of_pos`, which the free robots meet.

The violation of (sP6) and the comparison with F⁺ are in `Trial/Steer/StrategicFreeRobot.lean`.
The proof of the invariance adds a function over the conjunctions of cells, robot by robot
(`sum_conjCells_cons`), so it needs only that conjunction is commutative and associative.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

variable {Str Ω : Type}

/-! ### Sums over conjunctions of cells -/

section Sums

variable {V : Type} [AddCommMonoid V]

/-- the sum of a function over the conjunctions of one cell of each robot, robot by robot.

* `Ω`: the outcomes
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `l`: the first robot
* `L`: the other robots
* `g`: the function on events

The result is `∑_{d ∈ conjCells (l :: L)} g d = ∑_{e ∈ conjCells L} ∑_{c ∈ l} g (c ∧ e)`. -/
theorem sum_conjCells_cons (l : List (Ω → Bool)) (L : List (List (Ω → Bool)))
    (g : (Ω → Bool) → V) :
    ((conjCells (l :: L)).map g).sum
      = ((conjCells L).map fun e => (l.map fun c => g fun ω => c ω && e ω).sum).sum := by
  simp only [conjCells, List.sections, List.map_flatMap, List.map_map]
  rw [List.flatMap_def, List.sum_flatten, List.map_map]
  rfl

/-- the conjunctions of the cells of no robot: the sure event alone.

* `Ω`: the outcomes
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `g`: the function on events

The result is `∑_{d ∈ conjCells []} g d = g true`. -/
theorem sum_conjCells_nil (g : (Ω → Bool) → V) :
    ((conjCells ([] : List (List (Ω → Bool)))).map g).sum = g fun _ => true := by
  simp [conjCells, List.sections]

/-- the sum over the conjunctions for two groups of robots is the iterated sum.

* `Ω`: the outcomes
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `b`, `L`: the two groups of robots
* `g`: the function on events

The result is
`∑_{d ∈ conjCells (b ++ L)} g d = ∑_{e ∈ conjCells L} ∑_{d ∈ conjCells b} g (d ∧ e)`. -/
theorem sum_conjCells_append (b L : List (List (Ω → Bool))) (g : (Ω → Bool) → V) :
    ((conjCells (b ++ L)).map g).sum
      = ((conjCells L).map fun e =>
          ((conjCells b).map fun d => g fun ω => d ω && e ω).sum).sum := by
  induction b generalizing g with
  | nil =>
    simp only [List.nil_append, sum_conjCells_nil, Bool.true_and]
  | cons l b ih =>
    rw [List.cons_append, sum_conjCells_cons, ih]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    rw [sum_conjCells_cons]
    simp only [Bool.and_assoc]

/-- merging the robots of each block does not change the sum over the conjunctions.

* `Ω`: the outcomes
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `blocks`: the robots, grouped into blocks
* `g`: the function on events

The result is that the sum of `g` over the conjunctions of the merged robots `conjCells b` equals
the sum over the conjunctions of all robots. -/
theorem sum_conjCells_blocks (blocks : List (List (List (Ω → Bool)))) (g : (Ω → Bool) → V) :
    ((conjCells (blocks.map conjCells)).map g).sum = ((conjCells blocks.flatten).map g).sum := by
  induction blocks generalizing g with
  | nil => rfl
  | cons b blocks ih =>
    rw [List.map_cons, sum_conjCells_cons, ih, List.flatten_cons, sum_conjCells_append]

/-- the order of the robots does not change the sum over the conjunctions.

* `Ω`: the outcomes
* `V`: the values
* `[AddCommMonoid V]`: the sums of the values
* `L`, `L'`: the robots in two orders
* `h`: the hypothesis that `L'` is a permutation of `L`
* `g`: the function on events

The result is that the sums of `g` over `conjCells L` and over `conjCells L'` agree. -/
theorem sum_conjCells_perm {L L' : List (List (Ω → Bool))} (h : L.Perm L')
    (g : (Ω → Bool) → V) :
    ((conjCells L).map g).sum = ((conjCells L').map g).sum := by
  induction h generalizing g with
  | nil => rfl
  | cons l _ ih => rw [sum_conjCells_cons, sum_conjCells_cons, ih]
  | swap a b L =>
    rw [sum_conjCells_cons, sum_conjCells_cons, sum_conjCells_cons, sum_conjCells_cons]
    refine congrArg List.sum (List.map_congr_left fun e _ => ?_)
    have hswap := Multiset.sum_map_sum_map (a : Multiset (Ω → Bool)) (b : Multiset (Ω → Bool))
      (f := fun c d => g fun ω => d ω && (c ω && e ω))
    simp only [Multiset.map_coe, Multiset.sum_coe] at hswap
    rw [hswap]
    simp only [Bool.and_left_comm]
  | trans _ _ ih₁ ih₂ => rw [ih₁, ih₂]

end Sums

/-! ### Existence and uniqueness -/

/-- S_R⁺ of a setting with one robot is the robot's S_r⁺.

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζp`: the parameter `ζ′₊`
* `s`: the setting
* `h`: the hypothesis that `s` has one robot

The result is `jointAttSteer ζ′₊ s = attSteer ζ′₊ s 0`. -/
theorem jointAttSteer_one (ζp : ℝ) (s : StratSetting ℝ Str Ω) (h : s.robots.length = 1) :
    jointAttSteer ζp s = attSteer ζp s 0 := by
  obtain ⟨cells, hr⟩ := List.length_eq_one_iff.1 h
  unfold jointAttSteer attSteer steerAtt jointCells
  rw [hr, List.map_map, List.map_map, sum_conjCells_cons, sum_conjCells_nil]
  simp only [Bool.and_true]
  rfl

/-- **S_R⁺ does not change under coalition merges.**

* `Str`, `Ω`: the strategies and the outcomes of `s`
* `ζp`: the parameter `ζ′₊`
* `s`: the setting
* `blocks`: the grouping of the robots into blocks
* `h`: the hypothesis that the blocks together are the robots of `s`, in some order

The result is `jointAttSteer ζ′₊ (coalition s blocks) = jointAttSteer ζ′₊ s`. -/
theorem jointAttSteer_coalition (ζp : ℝ) (s : StratSetting ℝ Str Ω)
    (blocks : List (List (List (Ω → Bool)))) (h : blocks.flatten.Perm s.robots) :
    jointAttSteer ζp (coalition s blocks) = jointAttSteer ζp s := by
  unfold jointAttSteer steerAtt jointCells
  rw [List.map_map, List.map_map]
  refine congrArg (Real.logb 2) (Eq.trans ?_ (sum_conjCells_perm h _))
  exact sum_conjCells_blocks blocks _

/-- **Prop. 7(b), first claim, with existence**: there is exactly one function of settings that
equals S_r⁺ on settings with one robot and is invariant under coalition merges.  By `prop7b_joint`
it is S_R⁺.

* `Str`, `Ω`: the strategies and the outcomes of the settings
* `ζp`: the parameter `ζ′₊`

The result is the existence and uniqueness of such a function. -/
theorem prop7b_existsUnique (ζp : ℝ) :
    ∃! F : StratSetting ℝ Str Ω → ℝ,
      (∀ s : StratSetting ℝ Str Ω, s.robots.length = 1 → F s = attSteer ζp s 0) ∧
      ∀ (s : StratSetting ℝ Str Ω) blocks, blocks.flatten.Perm s.robots →
        F (coalition s blocks) = F s :=
  ⟨jointAttSteer ζp, ⟨jointAttSteer_one ζp, jointAttSteer_coalition ζp⟩,
    fun F hF => funext fun s => prop7b_joint ζp F hF.1 hF.2 s⟩

/-! ### Product fleets -/

/-- **Prop. 7(b) on product fleets, under the hypotheses of `prop8a_prod_of_pos`**: such a function
is the sum of the robots' S_r⁺.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ζp`: the parameter `ζ′₊`, any real number
* `F`: the function of settings over lists
* `h1`: the hypothesis that `F` is `attSteer ζ′₊ · 0` on settings with one robot
* `hc`: the hypothesis that `F` is invariant under coalition merges
* `ss`: the component settings, each read through its first robot
* `h0`: the hypothesis that the probabilities of the components' cells under their listed
  strategies are `≥ 0`
* `hpos`: the hypothesis that the attainment sum of every component is positive
  (`attSum_pos_iff`)

The result is `F (prod ss) = ∑_s attSteer ζ′₊ s 0`. -/
theorem prop7b_prod_of_pos (ζp : ℝ) (F : StratSetting ℝ (List Str) (List Ω) → ℝ)
    (h1 : ∀ s : StratSetting ℝ (List Str) (List Ω), s.robots.length = 1 →
      F s = attSteer ζp s 0)
    (hc : ∀ (s : StratSetting ℝ (List Str) (List Ω)) blocks, blocks.flatten.Perm s.robots →
      F (coalition s blocks) = F s)
    (ss : List (StratSetting ℝ Str Ω))
    (h0 : ∀ s ∈ ss, ∀ c ∈ s.robots.headD [], ∀ σ ∈ s.strats, 0 ≤ s.prob σ c)
    (hpos : ∀ s ∈ ss, 0 < ((s.robots.headD []).map fun c => s.attCap c ^ ζp).sum) :
    F (StratSetting.prod ss) = (ss.map fun s => attSteer ζp s 0).sum := by
  rw [prop7b_joint ζp F h1 hc, prop8a_prod_of_pos ζp ss h0 hpos]

/-- **Prop. 7(b) on product fleets**: such a function is the sum of the robots' S_r⁺.

* `Str`, `Ω`: the strategies and the outcomes of the components
* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `0 < ζ′₊`
* `F`: the function of settings over lists
* `h1`: the hypothesis that `F` is `attSteer ζ′₊ · 0` on settings with one robot
* `hc`: the hypothesis that `F` is invariant under coalition merges
* `ss`: the component settings
* `hss`: the hypothesis that every component satisfies its laws and has one robot

The result is `F (prod ss) = ∑_s attSteer ζ′₊ s 0`. -/
theorem prop7b_prod (ζp : ℝ) (hζ : 0 < ζp) (F : StratSetting ℝ (List Str) (List Ω) → ℝ)
    (h1 : ∀ s : StratSetting ℝ (List Str) (List Ω), s.robots.length = 1 →
      F s = attSteer ζp s 0)
    (hc : ∀ (s : StratSetting ℝ (List Str) (List Ω)) blocks, blocks.flatten.Perm s.robots →
      F (coalition s blocks) = F s)
    (ss : List (StratSetting ℝ Str Ω)) (hss : ∀ s ∈ ss, s.WF ∧ s.robots.length = 1) :
    F (StratSetting.prod ss) = (ss.map fun s => attSteer ζp s 0).sum := by
  rw [prop7b_joint ζp F h1 hc, prop8a_prod ζp hζ ss hss]

end Steerability

end SafeAgents
