import Trial.Rules.VersionsManyGardenNumbers
import Trial.Rules.VersionsManyWorld

/-!
# Gardens that are always left to a later block: with an exponent `ζ ≥ 1` a ceiling is not enough

The note's rule asks for a policy that the rule gives back when the numbers are computed for this
policy. Where every play ends there is exactly one
(`OpenHier.consistent_exactly_one`, `SafeAgents/Rules/HierRule.lean`). Now let plays go on for ever
and let infinitely many situations be possible. If each move takes time, the numbers of goals have a
ceiling that no policy raises, and `ζ < 1`, then some policy fits (`OpenHier.steady_ceiling`,
`Trial/Rules/VersionsManyCeiling.lean`). For every `ζ ≥ 1` this fails, for all `ω_H ≥ 0` and all
positive `ξ`, `η`, `β`, `p₀`, `ω_r`: here is a world with one human and a robot whose data meet all
other assumptions, and no policy fits.

**The story.** A road has blocks, and each block has gates. A person is on the road. At each gate
the robot decides whether to open a garden. If it does, the person can go into the garden if they
want to. But then those who want to go on along the road get past this gate more rarely, by the
factor `1 - 1/N`, where `N` is the number of gates of the block. (At each gate there are several
ways on, so many that they make up for what the person loses by waiting for one move.) The robot
does not know what the person wants; it expects that they want nothing in particular. Such a person
gets to a meadow if the gate is closed. If it is open they end in the ditch beside the road or, with
a small chance, get to a lobby. From the lobby one can get to a hall that offers very much, but
through many locks. At each lock the robot decides again: if it opens the lock, a person who wants
nothing in particular ends where there is nothing to do; if it does not, they get home with a small
chance, and from there one can get back to the road. So the better the prospects on the road, the
more rarely the robot opens a lock, the less the lobby is worth, and the more rarely it opens a
garden. As there are many locks, this is almost a threshold. The thresholds rise from block to
block.

**Why no policy fits.** All gardens of a block together are worth more than its threshold. So before
each block the prospects are at least about as good as its threshold: if they were worse, the robot
would open the gardens of this block. But the threshold of the block before is lower, on its own
scale. So there the robot leaves the gardens closed: the next block will do it. This holds for every
block. So hardly any garden is ever opened, and then the prospects are poor far out, which is a
contradiction. (In a play that is cut off somewhere there is no such puzzle, since a rule that looks
only at what comes later can be worked out from the end.)

**What the example uses.** Each move takes one unit of time, and nobody can be in the same place
twice (`stage_lt`): the play has no end only because the road has none. Where play ends beside the
road, the number of goals and the value of `V_L` are given, as in the published note, where they
come from outside the model; they differ from place to place, and the values of `V_L` are bounded.
A garden of block `i` adds `2 ^ i` goals if the robot opens it for sure. If the numbers of goals
grew at most linearly with the number of moves, some policy would fit (`OpenHier.steady_slow`,
`Trial/Rules/VersionsManySlow.lean`).

* **`world_ok`**, **`garden_ok`**: the world and its data obey their laws, each move takes time, the
  numbers of goals have a ceiling, and for every policy all cuts converge.
* `count_start`, `count_gate`, `count_lobby`, `count_lock`, `count_home`: the numbers of goals,
  place by place.
* **`no_policy`**: no policy is consistent with the note's rule in all situations, if the numbers
  that belong to a policy are the limits of the cuts.
* **`ceiling_not_enough`**: so none of the assumptions of `steady_ceiling` replaces `ζ < 1`.

Definitions: `Garden.Spot`, `Garden.Deed`, `Garden.waysOn`, `Garden.onward`, `Garden.toNext`,
`Garden.extra`, `Garden.world`, `Garden.worth`, `Garden.low`, `Garden.garden`, `Garden.stage`,
`Garden.ceil`.
-/

namespace SafeAgents.OpenHier.Garden

open Hierarchy Constrained Filter Topology

/-! ### The world -/

/-- **The places.** -/
inductive Spot
  /-- on the road, in block `i`, with `j` gates of this block still to come

  * `i`: the block
  * `j`: the number of gates -/
  | road (i j : ℕ)
  /-- in the lobby to which people may get if a gate is open

  * `i`: the block
  * `j`: the number of gates that come after this one -/
  | lobby (i j : ℕ)
  /-- before the hall behind the lobby, with `l` locks still to come; for `l = 0`: in the hall

  * `i`, `j`: the block, and the number of gates that come after this one
  * `l`: the number of locks -/
  | lock (i j l : ℕ)
  /-- at home, from where one can get to the road after this gate

  * `i`, `j`: the block, and the number of gates that come after this one -/
  | home (i j : ℕ)
  /-- in the garden behind a gate

  * `i`: the block -/
  | garden (i : ℕ)
  /-- in the meadow beside a gate

  * `i`, `j`: the block, and the number of gates that come after this one -/
  | meadow (i j : ℕ)
  /-- in the ditch beside the road

  * `i`, `j`: the block, and the number of gates that come after this place -/
  | ditch (i j : ℕ)
  /-- where there is nothing to do -/
  | empty

/-- **What people can do.** -/
inductive Deed
  /-- nothing in particular -/
  | wander
  /-- go into the garden -/
  | enter
  /-- go on

  * `c`: which way one takes -/
  | go (c : ℕ)
  deriving DecidableEq

/-- **The number of ways on** at each gate: so many that they make up for what people lose by
waiting for one move.

* `m`: the numbers of the metric

The result is a number, at least `e ^ (ζ ω_H)`. -/
noncomputable def waysOn (m : MetricPar) : ℕ := ⌈(near m)⁻¹⌉₊

/-- **The chance to get on by one of these ways**, if nothing else is in the way.

* `m`: the numbers of the metric

The result is a number from `(0, 1]`. -/
noncomputable def onward (m : MetricPar) : ℝ := (waysOn m * near m) ^ (-(1 / m.ζ))

/-- **The chance to get from one block to the next one** by one of these ways. It is so small that a
large later block counts as much as this one, if both have the same share of their scale to offer.

* `m`: the numbers of the metric
* `z`: the sizes
* `i`: the first of the two blocks

The result is a number from `(0, 1]`. -/
noncomputable def toNext (m : MetricPar) (z : Sizes) (i : ℕ) : ℝ :=
  onward m * (z.scale i / z.scale (i + 1)) ^ (1 / m.ζ)

/-- **How much everything else adds at each place on the road**: at most this.

* `m`: the numbers of the metric

The result is a number. -/
noncomputable def extra (m : MetricPar) : ℝ := waysOn m + 4

/-- **The world**, see the file header. The robot has two actions; `true` opens the gate, or the
lock. Where it has nothing to open, both do the same.

* `m`: the numbers of the metric
* `z`: the sizes

The result is a world with one human and a robot. -/
noncomputable def world (m : MetricPar) (z : Sizes) : OneHumanWorld Deed Bool Spot where
  ends x := match x with
    | .road _ _ => false
    | .lobby _ _ => false
    | .lock _ _ (_ + 1) => false
    | .home _ _ => false
    | _ => true
  menu x := match x with
    | .road _ 0 => insert .wander ((Finset.range (waysOn m)).image .go)
    | .road _ (_ + 1) => insert .wander (insert .enter ((Finset.range (waysOn m)).image .go))
    | .lobby _ _ => {.wander, .go 0}
    | .lock _ _ (_ + 1) => {.wander, .go 0}
    | .home _ _ => {.wander, .go 0}
    | _ => {.wander}
  idle _ := .wander
  acts _ := Finset.univ
  law x a r := match x, a with
    | .road i 0, .go _ =>
      OneHumanWorld.luck (toNext m z i) (.road (i + 1) (z.gates (i + 1))) (.ditch i 0)
    | .road i 0, _ => Meas.pure (.ditch i 0)
    | .road i (j + 1), .go _ =>
      OneHumanWorld.luck (onward m * cond r (1 - 1 / (z.gates i : ℝ)) 1) (.road i j) (.ditch i j)
    | .road i (j + 1), .enter => Meas.pure (cond r (.garden i) (.ditch i j))
    | .road i (j + 1), .wander =>
      cond r (OneHumanWorld.luck (z.slip i j) (.lobby i j) (.ditch i j)) (Meas.pure (.meadow i j))
    | .lobby i j, .go _ => Meas.pure (.lock i j (z.locks i j))
    | .lobby i j, _ => Meas.pure (.ditch i j)
    | .lock i j (l + 1), .go _ => Meas.pure (cond r (.lock i j l) .empty)
    | .lock i j (_ + 1), _ =>
      cond r (Meas.pure .empty) (OneHumanWorld.luck (z.stray i j) (.home i j) .empty)
    | .home i j, .go _ => Meas.pure (.road i j)
    | _, _ => Meas.pure .empty

/-- **The numbers of goals where play ends.**

* `m`: the numbers of the metric
* `z`: the sizes
* the last argument: the place; the number is read only where play ends

The result is a number. -/
noncomputable def worth (m : MetricPar) (z : Sizes) : Spot → ℝ
  | .lock i j _ => z.hall i j
  | .garden i => z.garden i / near m
  | _ => 1

/-- **The values of `V_L` where play ends.**

* `z`: the sizes
* the last argument: the place; the value is read only where play ends

The result is a number. -/
def low (z : Sizes) : Spot → ℝ
  | .meadow i j => z.meadow i j
  | .ditch i j => z.ditch i j
  | _ => 1

/-- **The data of the example.**

* `m`: the numbers of the metric and the rule
* `z`: the sizes

The result is the data of the metric and the rule for the world. -/
noncomputable def garden (m : MetricPar) (z : Sizes) : OpenHier Unit Deed Bool Unit fun _ => Spot :=
  (world m z).data m (worth m z) (low z)

variable {m : MetricPar} {z : Sizes}

/-! ### The world obeys its laws -/

/-- The weight of a sure move is from `(0, 1]`.

* `m`: the numbers (implicit)
* `hζ`, `hωH`: `ζ` is positive, and `ω_H` is not negative

The result is the conjunction of two bounds. -/
theorem near_mem (hζ : 0 < m.ζ) (hωH : 0 ≤ m.ωH) : 0 < near m ∧ near m ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (Real.exp_pos _) _, Real.rpow_le_one (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by linarith)) hζ.le⟩

/-- There are enough ways on.

* `m`: the numbers (implicit)

The result is an inequality. -/
theorem one_le_ways (m : MetricPar) : 1 ≤ waysOn m * near m := by
  have h1 : 0 < near m := Real.rpow_pos_of_pos (Real.exp_pos _) _
  rw [← inv_mul_cancel₀ h1.ne']
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) h1.le

/-- The chance to get on is from `(0, 1]`.

* `m`: the numbers (implicit)
* `hζ`: `ζ` is positive

The result is the conjunction of two bounds. -/
theorem onward_mem (hζ : 0 < m.ζ) : 0 < onward m ∧ onward m ≤ 1 :=
  ⟨Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_ways m)) _,
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_ways m) (by
      have := one_div_pos.2 hζ
      linarith)⟩

/-- **All ways on together** make up for the waiting: they count as much as one sure move that takes
no time.

* `m`: the numbers (implicit)
* `hζ`: `ζ` is positive
* `s`, `hs`: a factor of the chances, not negative (the first implicit)

The result is an equation. -/
theorem ways_weight (hζ : 0 < m.ζ) {s : ℝ} (hs : 0 ≤ s) :
    waysOn m * (Real.exp (-m.ωH) * (onward m * s)) ^ m.ζ = s ^ m.ζ := by
  have h1 := one_le_ways m
  have h2 := (onward_mem hζ).1.le
  have h3 : onward m ^ m.ζ = (waysOn m * near m)⁻¹ := by
    rw [onward, ← Real.rpow_mul (by linarith), neg_mul, one_div_mul_cancel hζ.ne',
      Real.rpow_neg_one]
  rw [Real.mul_rpow (Real.exp_pos _).le (mul_nonneg h2 hs), Real.mul_rpow h2 hs, h3]
  show (waysOn m : ℝ) * (near m * ((waysOn m * near m)⁻¹ * s ^ m.ζ)) = s ^ m.ζ
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by linarith), one_mul]

/-- The scale of a block is a share of that of the next one.

* `m`, `z`: the numbers and the sizes (implicit)
* `C`, `hz`: the sizes fit together (the first implicit)
* `i`: the block

The result is the conjunction of two bounds. -/
theorem ratio_mem {C : ℝ} (hz : z.Fine m C) (i : ℕ) :
    0 ≤ z.scale i / z.scale (i + 1) ∧ z.scale i / z.scale (i + 1) ≤ 1 := by
  have h1 := hz.one_le_scale i
  have h2 := hz.one_le_scale (i + 1)
  refine ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 ?_⟩
  exact mul_le_mul (hz.garden_mono (Nat.le_succ i))
    (by exact_mod_cast hz.gates_mono (Nat.le_succ i)) (Nat.cast_nonneg _)
    (by linarith [hz.garden_one (i + 1)])

/-- The chance to get to the next block is from `[0, 1]`.

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`: `ζ` is positive
* `C`, `hz`: the sizes fit together (the first implicit)
* `i`: the block

The result is the conjunction of two bounds. -/
theorem toNext_mem (hζ : 0 < m.ζ) {C : ℝ} (hz : z.Fine m C) (i : ℕ) :
    0 ≤ toNext m z i ∧ toNext m z i ≤ 1 := by
  have h1 := onward_mem hζ
  have h2 := ratio_mem hz i
  have h3 := Real.rpow_nonneg h2.1 (1 / m.ζ)
  exact ⟨mul_nonneg h1.1.le h3, (mul_le_of_le_one_left h3 h1.2).trans
    (Real.rpow_le_one h2.1 h2.2 (one_div_pos.2 hζ).le)⟩

/-- **The world obeys its laws.**

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`: `ζ` is positive
* `C`, `hC`, `hz`: a constant that is not negative, for which the sizes fit together (the first
  implicit)

The result is a proposition. -/
theorem world_ok (hζ : 0 < m.ζ) {C : ℝ} (hC : 0 ≤ C) (hz : z.Fine m C) : (world m z).Ok where
  idle_mem x := by
    rcases x with ⟨i, _ | j⟩ | ⟨i, j⟩ | ⟨i, j, _ | l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _ <;>
      simp [world]
  acts_ne _ := ⟨true, Finset.mem_univ _⟩
  law x a r := by
    have hw := onward_mem hζ
    have hslip : ∀ i j, z.slip i j ≤ 1 := fun i j => by
      have h1 := hz.slip_le i j
      have h2 := (hz.slip_pos i j).le
      have h3 : 1 ≤ 2 + 4 * (z.locks i j : ℝ) + z.hall i j := by
        linarith [hz.hall_one i j, Nat.cast_nonneg (α := ℝ) (z.locks i j)]
      exact (le_mul_of_one_le_right h2 h3).trans h1
    have hstray : ∀ i j, z.stray i j ≤ 1 := fun i j => by
      have h1 := hz.stray_le i j
      have h2 := (hz.stray_pos i j).le
      exact (le_mul_of_one_le_right h2 (by linarith [hz.one_le_top hC i j])).trans h1
    have hgate : ∀ i, 0 ≤ onward m * cond r (1 - 1 / (z.gates i : ℝ)) 1 ∧
        onward m * cond r (1 - 1 / (z.gates i : ℝ)) 1 ≤ 1 := fun i => by
      have h1 : (1 : ℝ) ≤ z.gates i := by exact_mod_cast hz.gates_pos i
      have h2 : 1 / (z.gates i : ℝ) ≤ 1 := (div_le_one (by linarith)).2 h1
      have h3 : 0 ≤ 1 / (z.gates i : ℝ) := by positivity
      have h4 : 0 ≤ cond r (1 - 1 / (z.gates i : ℝ)) 1 ∧
          cond r (1 - 1 / (z.gates i : ℝ)) 1 ≤ 1 := by
        cases r
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨sub_nonneg.2 h2, sub_le_self _ h3⟩
      exact ⟨mul_nonneg hw.1.le h4.1, (mul_le_of_le_one_left h4.1 hw.2).trans h4.2⟩
    rcases x with ⟨i, _ | j⟩ | ⟨i, j⟩ | ⟨i, j, _ | l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _ <;>
      rcases a with _ | _ | c
    · exact Meas.isProb_pure _
    · exact Meas.isProb_pure _
    · exact OneHumanWorld.isProb_luck (toNext_mem hζ hz i).1 (toNext_mem hζ hz i).2 _ _
    · cases r
      · exact Meas.isProb_pure _
      · exact OneHumanWorld.isProb_luck (hz.slip_pos i j).le (hslip i j) _ _
    · exact Meas.isProb_pure _
    · exact OneHumanWorld.isProb_luck (hgate i).1 (hgate i).2 _ _
    · exact Meas.isProb_pure _
    · exact Meas.isProb_pure _
    · exact Meas.isProb_pure _
    · exact Meas.isProb_pure _
    · exact Meas.isProb_pure _
    · exact Meas.isProb_pure _
    · cases r
      · exact OneHumanWorld.isProb_luck (hz.stray_pos i j).le (hstray i j) _ _
      · exact Meas.isProb_pure _
    · cases r
      · exact OneHumanWorld.isProb_luck (hz.stray_pos i j).le (hstray i j) _ _
      · exact Meas.isProb_pure _
    all_goals exact Meas.isProb_pure _

/-- **How far a place is** on the way through the world: first whether play has ended, then the
block, the gate, the part of the way beside this gate, and the locks.

* the last argument: the place

The result is a list of five numbers; the first one that differs decides which place is further. -/
def stage : Spot → ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ
  | .road i j => toLex (0, toLex (i, toLex (-j, toLex (3, 0))))
  | .lobby i j => toLex (0, toLex (i, toLex (-j, toLex (0, 0))))
  | .lock _ _ 0 => toLex (1, toLex (0, toLex (0, toLex (0, 0))))
  | .lock i j (l + 1) => toLex (0, toLex (i, toLex (-j, toLex (1, -l))))
  | .home i j => toLex (0, toLex (i, toLex (-j, toLex (2, 0))))
  | _ => toLex (1, toLex (0, toLex (0, toLex (0, 0))))

/-- **Nobody can be in the same place twice**: each move leads to a place that is further.

* `m`, `z`: the numbers and the sizes
* `x`, `hx`: a place where play does not end
* `a`, `r`: what the person and the robot do
* `y`, `hy`: a place where the move can end

The result is an inequality in the order of the stages. -/
theorem stage_lt (m : MetricPar) (z : Sizes) (x : Spot) (hx : (world m z).ends x = false) (a : Deed)
    (r : Bool) (y : Spot) (hy : y ∈ ((world m z).law x a r).support) : stage x < stage y := by
  classical
  have hp : ∀ {u y : Spot}, y ∈ (Meas.pure u : Meas ℝ Spot).support → y = u := fun h =>
    Finset.mem_singleton.1 (Finsupp.support_single_subset h)
  have hl : ∀ {c : ℝ} {u v y : Spot}, y ∈ (OneHumanWorld.luck c u v).support → y = u ∨ y = v :=
    fun h => (Finset.mem_union.1 (Finsupp.support_add h)).imp
      (fun h => hp (Finsupp.support_smul h)) fun h => hp (Finsupp.support_smul h)
  have key : ∀ {e i j k l e' i' j' k' l' : ℤ},
      (e < e' ∨ e = e' ∧ (i < i' ∨ i = i' ∧ (j < j' ∨ j = j' ∧ (k < k' ∨ k = k' ∧ l < l')))) →
        (toLex (e, toLex (i, toLex (j, toLex (k, l)))) : ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ ×ₗ ℤ) <
          toLex (e', toLex (i', toLex (j', toLex (k', l')))) := fun h => by
    simpa only [Prod.Lex.toLex_lt_toLex] using h
  rcases x with ⟨i, _ | j⟩ | ⟨i, j⟩ | ⟨i, j, _ | l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _
  case road.zero =>
    rcases a with _ | _ | c
    · rw [hp hy]; exact key (by omega)
    · rw [hp hy]; exact key (by omega)
    · rcases hl hy with rfl | rfl <;> exact key (by omega)
  case road.succ =>
    rcases a with _ | _ | c
    · cases r
      · rw [hp hy]; exact key (by omega)
      · rcases hl hy with rfl | rfl <;> exact key (by omega)
    · cases r <;> rw [hp hy] <;> exact key (by omega)
    · rcases hl hy with rfl | rfl <;> exact key (by omega)
  case lobby =>
    rcases a with _ | _ | c
    · rw [hp hy]; exact key (by omega)
    · rw [hp hy]; exact key (by omega)
    · rw [hp hy]
      cases h : z.locks i j <;> exact key (by omega)
  case lock.succ =>
    rcases a with _ | _ | c
    · cases r
      · rcases hl hy with rfl | rfl <;> exact key (by omega)
      · rw [hp hy]; exact key (by omega)
    · cases r
      · rcases hl hy with rfl | rfl <;> exact key (by omega)
      · rw [hp hy]; exact key (by omega)
    · cases r
      · rw [hp hy]; exact key (by omega)
      · rw [hp hy]
        cases l <;> exact key (by omega)
  case home =>
    rcases a with _ | _ | c <;> rw [hp hy] <;> exact key (by omega)
  all_goals exact absurd hx (by simp [world])

/-- The numbers of goals where play ends are at least 1.

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`, `hωH`: `ζ` is positive, and `ω_H` is not negative
* `C`, `hz`: the sizes fit together (the first implicit)
* `x`: the place

The result is an inequality. -/
theorem one_le_worth (hζ : 0 < m.ζ) (hωH : 0 ≤ m.ωH) {C : ℝ} (hz : z.Fine m C) (x : Spot) :
    1 ≤ worth m z x := by
  have h1 := near_mem hζ hωH
  rcases x with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _
  case lock => exact hz.hall_one i j
  case garden => exact (one_le_div h1.1).2 (h1.2.trans (hz.garden_one i))
  all_goals exact le_rfl

/-- The values of `V_L` where play ends are positive and bounded.

* `m`, `z`: the numbers and the sizes (implicit)
* `hω`: `ω_r` is positive
* `C`, `hz`: the sizes fit together (the first implicit)
* `x`: the place

The result is the conjunction of two bounds. -/
theorem low_mem (hω : 0 < m.ωr) {C : ℝ} (hz : z.Fine m C) (x : Spot) :
    0 < low z x ∧ low z x ≤ 1 + 2 * stayExp m.ωr 1 := by
  have hc : 0 < stayExp m.ωr 1 := by
    rw [stayExp, expFactor, mul_one]
    exact div_pos (sub_pos.2 (by rw [Real.exp_lt_one_iff]; linarith)) hω
  rcases x with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _
  case meadow =>
    refine ⟨hz.meadow_pos i j, ?_⟩
    show z.meadow i j ≤ _
    linarith [hz.meadow_le i j]
  case ditch =>
    refine ⟨hz.ditch_pos i j, ?_⟩
    show z.ditch i j ≤ _
    linarith [hz.ditch_le i j]
  all_goals
    refine ⟨zero_lt_one, ?_⟩
    show (1 : ℝ) ≤ _
    linarith

/-! ### The numbers of goals, place by place -/

/-- A sum over what people can do between two blocks.

* `n`: the number of ways on
* `g`: the numbers
* `t`, `h`: all ways on count the same (the first implicit)

The result is an equation. -/
theorem sum_start (n : ℕ) (g : Deed → ℝ) {t : ℝ} (h : ∀ c, g (.go c) = t) :
    ∑ a ∈ insert .wander ((Finset.range n).image Deed.go), g a = g .wander + n * t := by
  rw [Finset.sum_insert (by simp), Finset.sum_image fun i _ j _ h => by simpa using h,
    Finset.sum_congr rfl fun c _ => h c, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A sum over what people can do at a gate.

* `n`: the number of ways on
* `g`: the numbers
* `t`, `h`: all ways on count the same (the first implicit)

The result is an equation. -/
theorem sum_gate (n : ℕ) (g : Deed → ℝ) {t : ℝ} (h : ∀ c, g (.go c) = t) :
    ∑ a ∈ insert .wander (insert .enter ((Finset.range n).image Deed.go)), g a =
      g .wander + (g .enter + n * t) := by
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_image fun i _ j _ h => by simpa using h, Finset.sum_congr rfl fun c _ => h c,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- A chance, discounted, to the power `ζ`, is from `[0, 1]`.

* `m`: the numbers (implicit)
* `hζ`, `hωH`: `ζ` is positive, and `ω_H` is not negative
* `s`, `h0`, `h1`: the chance (the first implicit)

The result is the conjunction of two bounds. -/
theorem weight_mem (hζ : 0 < m.ζ) (hωH : 0 ≤ m.ωH) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 ≤ (Real.exp (-m.ωH) * s) ^ m.ζ ∧ (Real.exp (-m.ωH) * s) ^ m.ζ ≤ 1 := by
  have h2 := mul_nonneg (Real.exp_pos (-m.ωH)).le h0
  refine ⟨Real.rpow_nonneg h2 _, Real.rpow_le_one h2 ?_ hζ.le⟩
  exact (mul_le_of_le_one_left h0 (Real.exp_le_one_iff.2 (by linarith))).trans h1

/-- **The number of goals between two blocks**, up to a constant.

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`, `hωH`: `ζ` is positive, and `ω_H` is not negative
* `C`, `hz`: the sizes fit together (the first implicit)
* `q`, `h1`: the chances of the robot's actions; they add up to 1 (the first implicit)
* `f`, `hf`: the numbers after the move, which are not negative (the first implicit)
* `i`: the first of the two blocks
* `hd`: in the ditch there is at most one goal

The result is the conjunction of a lower and an upper bound. -/
theorem count_start (hζ : 0 < m.ζ) (hωH : 0 ≤ m.ωH) {C : ℝ} (hz : z.Fine m C) {q : Bool → ℝ}
    (h1 : q true + q false = 1) {f : Spot → ℝ} (hf : ∀ y, 0 ≤ f y) (i : ℕ)
    (hd : f (.ditch i 0) ≤ 1) :
    1 + z.scale i / z.scale (i + 1) * f (.road (i + 1) (z.gates (i + 1))) ≤
        (world m z).count m (worth m z) q f (.road i 0) ∧
      (world m z).count m (worth m z) q f (.road i 0) ≤ extra m +
        z.scale i / z.scale (i + 1) * f (.road (i + 1) (z.gates (i + 1))) := by
  have h1' : ∑ r ∈ (world m z).acts (.road i 0), q r = 1 := (Fintype.sum_bool _).trans h1
  have ht := toNext_mem hζ hz i
  have hK := near_mem hζ hωH
  have e1 : (world m z).adds m q f (.road i 0) .wander = near m * f (.ditch i 0) :=
    OneHumanWorld.adds_sure hζ h1' f fun _ _ => rfl
  have e2 : ∀ c, (world m z).adds m q f (.road i 0) (.go c) =
      (Real.exp (-m.ωH) * toNext m z i) ^ m.ζ * f (.road (i + 1) (z.gates (i + 1))) +
        (Real.exp (-m.ωH) * (1 - toNext m z i)) ^ m.ζ * f (.ditch i 0) := fun c => by
    refine (OneHumanWorld.adds_luck hζ q f (by simp) (c := fun _ => toNext m z i)
      fun _ _ => rfl).trans ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, h1', one_mul, one_mul]
  have e3 : waysOn m * (Real.exp (-m.ωH) * toNext m z i) ^ m.ζ =
      z.scale i / z.scale (i + 1) := by
    rw [toNext, ways_weight hζ (Real.rpow_nonneg (ratio_mem hz i).1 _),
      ← Real.rpow_mul (ratio_mem hz i).1, one_div_mul_cancel hζ.ne', Real.rpow_one]
  have e : (world m z).count m (worth m z) q f (.road i 0) = 1 + (near m * f (.ditch i 0) +
      (z.scale i / z.scale (i + 1) * f (.road (i + 1) (z.gates (i + 1))) +
        waysOn m * ((Real.exp (-m.ωH) * (1 - toNext m z i)) ^ m.ζ * f (.ditch i 0)))) := by
    show 1 + ∑ a ∈ insert .wander ((Finset.range (waysOn m)).image Deed.go),
      (world m z).adds m q f (.road i 0) a = _
    rw [sum_start _ _ e2, e1, mul_add, ← mul_assoc, e3]
  have h2 := weight_mem hζ hωH (sub_nonneg.2 ht.2) (sub_le_self 1 ht.1)
  have h3 : 0 ≤ (Real.exp (-m.ωH) * (1 - toNext m z i)) ^ m.ζ * f (.ditch i 0) :=
    mul_nonneg h2.1 (hf _)
  have h4 : (Real.exp (-m.ωH) * (1 - toNext m z i)) ^ m.ζ * f (.ditch i 0) ≤ 1 :=
    (mul_le_of_le_one_left (hf _) h2.2).trans hd
  have h5 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (waysOn m)) h3
  have h6 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) (waysOn m))
  have h7 := mul_nonneg hK.1.le (hf (.ditch i 0))
  have h8 := (mul_le_of_le_one_left (hf (.ditch i 0)) hK.2).trans hd
  rw [e, extra]
  constructor <;> linarith

/-- **The number of goals at a gate**, up to a constant.

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`, `hωH`: `ζ` is at least 1, and `ω_H` is not negative
* `C`, `hC`, `hz`: a constant that is not negative, for which the sizes fit together (the first
  implicit)
* `q`, `h0`, `h1`: the chances of the robot's actions (the first implicit)
* `f`, `hf`: the numbers after the move, which are not negative (the first implicit)
* `i`, `j`: the block, and the number of its gates that come after this one
* `hl`, `hd`, `hm`: the numbers of goals in the lobby, in the ditch and in the meadow add little

The result is the conjunction of a lower and an upper bound. -/
theorem count_gate (hζ : 1 ≤ m.ζ) (hωH : 0 ≤ m.ωH) {C : ℝ} (hC : 0 ≤ C) (hz : z.Fine m C)
    {q : Bool → ℝ} (h0 : ∀ r, 0 ≤ q r) (h1 : q true + q false = 1) {f : Spot → ℝ}
    (hf : ∀ y, 0 ≤ f y) (i j : ℕ) (hl : z.slip i j * f (.lobby i j) ≤ 1)
    (hd : f (.ditch i j) ≤ 1) (hm : f (.meadow i j) ≤ 1) :
    1 + (near m * f (.garden i) * q true ^ m.ζ +
          (1 - q true / z.gates i) ^ m.ζ * f (.road i j)) ≤
        (world m z).count m (worth m z) q f (.road i (j + 1)) ∧
      (world m z).count m (worth m z) q f (.road i (j + 1)) ≤ extra m +
        (near m * f (.garden i) * q true ^ m.ζ +
          (1 - q true / z.gates i) ^ m.ζ * f (.road i j)) := by
  have hζ0 := zero_lt_one.trans_le hζ
  have hw := world_ok hζ0 hC hz
  have h1' : ∑ r ∈ (world m z).acts (.road i (j + 1)), q r = 1 := (Fintype.sum_bool _).trans h1
  have hK := near_mem hζ0 hωH
  have ho := onward_mem hζ0
  have hN : (1 : ℝ) ≤ z.gates i := by exact_mod_cast hz.gates_pos i
  have hq : q true ≤ 1 := by linarith [h0 false]
  have hs : 0 ≤ 1 - q true / z.gates i ∧ 1 - q true / z.gates i ≤ 1 :=
    ⟨sub_nonneg.2 ((div_le_one (by linarith)).2 (hq.trans hN)),
      sub_le_self _ (div_nonneg (h0 _) (by linarith))⟩
  -- what people add who want nothing in particular
  have e1 := OneHumanWorld.adds_nonneg (m := m) hw h0 hf (x := .road i (j + 1)) .wander
  have e1' : (world m z).adds m q f (.road i (j + 1)) .wander ≤ 2 := by
    refine (OneHumanWorld.adds_le hw hζ hωH h0 h1' hf _).trans ?_
    refine (Fintype.sum_bool _).trans_le ?_
    show q true * Meas.expect (OneHumanWorld.luck (z.slip i j) (.lobby i j) (.ditch i j)) f +
      q false * Meas.expect (Meas.pure (.meadow i j)) f ≤ 2
    rw [OneHumanWorld.expect_luck, Meas.expect_pure]
    have h2 : (1 - z.slip i j) * f (.ditch i j) ≤ 1 :=
      (mul_le_of_le_one_left (hf _) (sub_le_self 1 (hz.slip_pos i j).le)).trans hd
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hl h2) (h0 true)
    have h4 := mul_le_mul_of_nonneg_left hm (h0 false)
    linarith [h0 false]
  -- what the garden adds
  have e2 : (world m z).adds m q f (.road i (j + 1)) .enter =
      near m * f (.garden i) * q true ^ m.ζ +
        (Real.exp (-m.ωH) * q false) ^ m.ζ * f (.ditch i j) := by
    refine (OneHumanWorld.adds_luck hζ0 q f (y := .garden i) (z := .ditch i j) (by simp)
      (c := fun r => cond r 1 0) fun r _ => ?_).trans ?_
    · cases r
      · exact (OneHumanWorld.luck_zero _ _).symm
      · exact (OneHumanWorld.luck_one _ _).symm
    · rw [show ∑ r ∈ (world m z).acts (.road i (j + 1)), q r * cond r 1 0 = q true from
        (Fintype.sum_bool _).trans (by simp),
        show ∑ r ∈ (world m z).acts (.road i (j + 1)), q r * (1 - cond r 1 0) = q false from
        (Fintype.sum_bool _).trans (by simp), Real.mul_rpow (Real.exp_pos _).le (h0 _)]
      show near m * q true ^ m.ζ * f (.garden i) + _ = _
      ring
  -- what the ways on add
  have e3 : ∀ c, (world m z).adds m q f (.road i (j + 1)) (.go c) =
      (Real.exp (-m.ωH) * (onward m * (1 - q true / z.gates i))) ^ m.ζ * f (.road i j) +
        (Real.exp (-m.ωH) * (1 - onward m * (1 - q true / z.gates i))) ^ m.ζ *
          f (.ditch i j) := fun c => by
    refine (OneHumanWorld.adds_luck hζ0 q f (by simp)
      (c := fun r => onward m * cond r (1 - 1 / (z.gates i : ℝ)) 1) fun _ _ => rfl).trans ?_
    have e : ∑ r ∈ (world m z).acts (.road i (j + 1)),
        q r * (onward m * cond r (1 - 1 / (z.gates i : ℝ)) 1) =
          onward m * (1 - q true / z.gates i) := by
      refine (Fintype.sum_bool _).trans ?_
      show q true * (onward m * (1 - 1 / (z.gates i : ℝ))) + q false * (onward m * 1) = _
      rw [show q false = 1 - q true by linarith]
      ring
    have e' : ∑ r ∈ (world m z).acts (.road i (j + 1)),
        q r * (1 - onward m * cond r (1 - 1 / (z.gates i : ℝ)) 1) =
          1 - onward m * (1 - q true / z.gates i) := by
      refine Eq.trans ?_ (congrArg₂ (· - ·) h1' e)
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [e, e']
  have e : (world m z).count m (worth m z) q f (.road i (j + 1)) =
      1 + ((world m z).adds m q f (.road i (j + 1)) .wander +
        ((near m * f (.garden i) * q true ^ m.ζ +
          (Real.exp (-m.ωH) * q false) ^ m.ζ * f (.ditch i j)) +
        ((1 - q true / z.gates i) ^ m.ζ * f (.road i j) + waysOn m *
          ((Real.exp (-m.ωH) * (1 - onward m * (1 - q true / z.gates i))) ^ m.ζ *
            f (.ditch i j))))) := by
    show 1 + ∑ a ∈ insert .wander (insert .enter ((Finset.range (waysOn m)).image Deed.go)),
      (world m z).adds m q f (.road i (j + 1)) a = _
    rw [sum_gate _ _ e3, e2, mul_add, ← mul_assoc, ways_weight hζ0 hs.1]
  have h2 := weight_mem hζ0 hωH (h0 false) (by linarith [h0 true])
  have h3 : 0 ≤ (Real.exp (-m.ωH) * q false) ^ m.ζ * f (.ditch i j) := mul_nonneg h2.1 (hf _)
  have h4 : (Real.exp (-m.ωH) * q false) ^ m.ζ * f (.ditch i j) ≤ 1 :=
    (mul_le_of_le_one_left (hf _) h2.2).trans hd
  have h5 : 0 ≤ onward m * (1 - q true / z.gates i) ∧ onward m * (1 - q true / z.gates i) ≤ 1 :=
    ⟨mul_nonneg ho.1.le hs.1, (mul_le_of_le_one_left hs.1 ho.2).trans hs.2⟩
  have h6 := weight_mem hζ0 hωH (sub_nonneg.2 h5.2) (sub_le_self 1 h5.1)
  have h7 : 0 ≤ (Real.exp (-m.ωH) * (1 - onward m * (1 - q true / z.gates i))) ^ m.ζ *
      f (.ditch i j) := mul_nonneg h6.1 (hf _)
  have h8 : (Real.exp (-m.ωH) * (1 - onward m * (1 - q true / z.gates i))) ^ m.ζ *
      f (.ditch i j) ≤ 1 := (mul_le_of_le_one_left (hf _) h6.2).trans hd
  have h9 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (waysOn m)) h7
  have h10 := mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg (α := ℝ) (waysOn m))
  rw [e, extra]
  constructor <;> linarith

/-- **The number of goals in the lobby.**

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`: `ζ` is positive
* `q`, `h1`: the chances of the robot's actions; they add up to 1 (the first implicit)
* `f`: the numbers after the move
* `i`, `j`: the gate

The result is an equation. -/
theorem count_lobby (hζ : 0 < m.ζ) {q : Bool → ℝ} (h1 : q true + q false = 1) (f : Spot → ℝ)
    (i j : ℕ) : (world m z).count m (worth m z) q f (.lobby i j) =
      1 + (near m * f (.ditch i j) + near m * f (.lock i j (z.locks i j))) := by
  have h1' : ∑ r ∈ (world m z).acts (.lobby i j), q r = 1 := (Fintype.sum_bool _).trans h1
  show 1 + ∑ a ∈ {Deed.wander, Deed.go 0}, (world m z).adds m q f (.lobby i j) a = _
  rw [Finset.sum_pair (by simp)]
  exact congrArg (1 + ·) (congrArg₂ (· + ·)
    (OneHumanWorld.adds_sure hζ h1' f fun _ _ => rfl)
    (OneHumanWorld.adds_sure hζ h1' f fun _ _ => rfl))

/-- **The number of goals at home.**

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`: `ζ` is positive
* `q`, `h1`: the chances of the robot's actions; they add up to 1 (the first implicit)
* `f`: the numbers after the move
* `i`, `j`: the gate

The result is an equation. -/
theorem count_home (hζ : 0 < m.ζ) {q : Bool → ℝ} (h1 : q true + q false = 1) (f : Spot → ℝ)
    (i j : ℕ) : (world m z).count m (worth m z) q f (.home i j) =
      1 + (near m * f .empty + near m * f (.road i j)) := by
  have h1' : ∑ r ∈ (world m z).acts (.home i j), q r = 1 := (Fintype.sum_bool _).trans h1
  show 1 + ∑ a ∈ {Deed.wander, Deed.go 0}, (world m z).adds m q f (.home i j) a = _
  rw [Finset.sum_pair (by simp)]
  exact congrArg (1 + ·) (congrArg₂ (· + ·)
    (OneHumanWorld.adds_sure hζ h1' f fun _ _ => rfl)
    (OneHumanWorld.adds_sure hζ h1' f fun _ _ => rfl))

/-- **The number of goals at a lock**, up to a constant.

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`, `hωH`: `ζ` is at least 1, and `ω_H` is not negative
* `C`, `hC`, `hz`: a constant that is not negative, for which the sizes fit together (the first
  implicit)
* `q`, `h0`, `h1`: the chances of the robot's actions (the first implicit)
* `f`, `hf`: the numbers after the move, which are not negative (the first implicit)
* `i`, `j`, `l`: the gate, and the number of locks that come after this one
* `hh`, `he`: the numbers of goals at home and in the empty place add little

The result is the conjunction of a lower and an upper bound. -/
theorem count_lock (hζ : 1 ≤ m.ζ) (hωH : 0 ≤ m.ωH) {C : ℝ} (hC : 0 ≤ C) (hz : z.Fine m C)
    {q : Bool → ℝ} (h0 : ∀ r, 0 ≤ q r) (h1 : q true + q false = 1) {f : Spot → ℝ}
    (hf : ∀ y, 0 ≤ f y) (i j l : ℕ) (hh : z.stray i j * f (.home i j) ≤ 1)
    (he : f .empty ≤ 1) :
    (Real.exp (-m.ωH) * q true) ^ m.ζ * f (.lock i j l) ≤
        (world m z).count m (worth m z) q f (.lock i j (l + 1)) ∧
      (world m z).count m (worth m z) q f (.lock i j (l + 1)) ≤
        4 + (Real.exp (-m.ωH) * q true) ^ m.ζ * f (.lock i j l) := by
  have hζ0 := zero_lt_one.trans_le hζ
  have hw := world_ok hζ0 hC hz
  have h1' : ∑ r ∈ (world m z).acts (.lock i j (l + 1)), q r = 1 := (Fintype.sum_bool _).trans h1
  have e1 := OneHumanWorld.adds_nonneg (m := m) hw h0 hf (x := .lock i j (l + 1)) .wander
  have e1' : (world m z).adds m q f (.lock i j (l + 1)) .wander ≤ 2 := by
    refine (OneHumanWorld.adds_le hw hζ hωH h0 h1' hf _).trans ?_
    refine (Fintype.sum_bool _).trans_le ?_
    show q true * Meas.expect (Meas.pure .empty) f +
      q false * Meas.expect (OneHumanWorld.luck (z.stray i j) (.home i j) .empty) f ≤ 2
    rw [OneHumanWorld.expect_luck, Meas.expect_pure]
    have h2 : (1 - z.stray i j) * f .empty ≤ 1 :=
      (mul_le_of_le_one_left (hf _) (sub_le_self 1 (hz.stray_pos i j).le)).trans he
    have h3 := mul_le_mul_of_nonneg_left (add_le_add hh h2) (h0 false)
    have h4 := mul_le_mul_of_nonneg_left he (h0 true)
    linarith [h0 true]
  have e2 : (world m z).adds m q f (.lock i j (l + 1)) (.go 0) =
      (Real.exp (-m.ωH) * q true) ^ m.ζ * f (.lock i j l) +
        (Real.exp (-m.ωH) * q false) ^ m.ζ * f .empty := by
    refine (OneHumanWorld.adds_luck hζ0 q f (y := .lock i j l) (z := .empty) (by simp)
      (c := fun r => cond r 1 0) fun r _ => ?_).trans ?_
    · cases r
      · exact (OneHumanWorld.luck_zero _ _).symm
      · exact (OneHumanWorld.luck_one _ _).symm
    · rw [show ∑ r ∈ (world m z).acts (.lock i j (l + 1)), q r * cond r 1 0 = q true from
        (Fintype.sum_bool _).trans (by simp),
        show ∑ r ∈ (world m z).acts (.lock i j (l + 1)), q r * (1 - cond r 1 0) = q false from
        (Fintype.sum_bool _).trans (by simp)]
  have e : (world m z).count m (worth m z) q f (.lock i j (l + 1)) =
      1 + ((world m z).adds m q f (.lock i j (l + 1)) .wander +
        ((Real.exp (-m.ωH) * q true) ^ m.ζ * f (.lock i j l) +
          (Real.exp (-m.ωH) * q false) ^ m.ζ * f .empty)) := by
    show 1 + ∑ a ∈ {Deed.wander, Deed.go 0}, (world m z).adds m q f (.lock i j (l + 1)) a = _
    rw [Finset.sum_pair (by simp), e2]
  have h2 := weight_mem hζ0 hωH (h0 false) (by linarith [h0 true])
  have h3 := mul_nonneg h2.1 (hf .empty)
  have h4 := (mul_le_of_le_one_left (hf .empty) h2.2).trans he
  rw [e]
  constructor <;> linarith

/-! ### The numbers of goals have a ceiling -/

/-- **A ceiling for the numbers of goals**, whatever the robot does.

* `m`: the numbers of the metric
* `z`: the sizes
* the last argument: the place

The result is a number. -/
noncomputable def ceil (m : MetricPar) (z : Sizes) : Spot → ℝ
  | .road i j => z.top (extra m) i j
  | .lobby i j => 2 + 4 * z.locks i j + z.hall i j
  | .lock i j l => 4 * l + z.hall i j
  | .home i j => 2 + z.top (extra m) i j
  | .garden i => z.garden i / near m
  | _ => 1

/-- The constant is not negative.

* `m`: the numbers

The result is an inequality. -/
theorem extra_nonneg (m : MetricPar) : 0 ≤ extra m := by
  rw [extra]
  positivity

/-- The ceiling is at least 1.

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`, `hωH`: `ζ` is positive, and `ω_H` is not negative
* `hz`: the sizes fit together
* `x`: the place

The result is an inequality. -/
theorem one_le_ceil (hζ : 0 < m.ζ) (hωH : 0 ≤ m.ωH) (hz : z.Fine m (extra m)) (x : Spot) :
    1 ≤ ceil m z x := by
  have h0 := hz.one_le_top (extra_nonneg m)
  have h1 := near_mem hζ hωH
  rcases x with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _
  · exact h0 i j
  · show 1 ≤ 2 + 4 * (z.locks i j : ℝ) + z.hall i j
    linarith [hz.hall_one i j, Nat.cast_nonneg (α := ℝ) (z.locks i j)]
  · show 1 ≤ 4 * (l : ℝ) + z.hall i j
    linarith [hz.hall_one i j, Nat.cast_nonneg (α := ℝ) l]
  · show 1 ≤ 2 + z.top (extra m) i j
    linarith [h0 i j]
  · exact (one_le_div h1.1).2 (h1.2.trans (hz.garden_one i))
  all_goals exact le_rfl

/-- Where play ends the ceiling is at least the given number.

* `m`, `z`: the numbers and the sizes (implicit)
* `x`, `hx`: a place where play ends

The result is an inequality. -/
theorem worth_le_ceil (x : Spot) (hx : (world m z).ends x = true) :
    worth m z x ≤ ceil m z x := by
  rcases x with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, _ | l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _
  case lock.zero =>
    show z.hall i j ≤ 4 * ((0 : ℕ) : ℝ) + z.hall i j
    simp
  case road => exact absurd hx (by simp [world])
  case lobby => exact absurd hx (by simp [world])
  case lock.succ => exact absurd hx (by simp [world])
  case home => exact absurd hx (by simp [world])
  all_goals exact le_rfl

/-- **One step does not raise the ceiling**, whatever the robot does.

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`, `hωH`: `ζ` is at least 1, and `ω_H` is not negative
* `hz`: the sizes fit together
* `x`: the place
* `q`, `h0`, `h1`: the chances of the robot's actions (the first implicit)

The result is an inequality. -/
theorem ceil_step (hζ : 1 ≤ m.ζ) (hωH : 0 ≤ m.ωH) (hz : z.Fine m (extra m)) (x : Spot)
    {q : Bool → ℝ} (h0 : ∀ r, 0 ≤ q r) (h1 : q true + q false = 1) :
    (world m z).count m (worth m z) q (ceil m z) x ≤ ceil m z x := by
  have hζ0 := zero_lt_one.trans_le hζ
  have hC := extra_nonneg m
  have hK := near_mem hζ0 hωH
  have hq : q true ≤ 1 := by linarith [h0 false]
  have hf : ∀ y, 0 ≤ ceil m z y := fun y => zero_le_one.trans (one_le_ceil hζ0 hωH hz y)
  rcases x with ⟨i, _ | j⟩ | ⟨i, j⟩ | ⟨i, j, _ | l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _
  · exact (count_start hζ0 hωH hz h1 hf i le_rfl).2.trans (hz.top_start hC i)
  · refine (count_gate hζ hωH hC hz h0 h1 hf i j (hz.slip_le i j) le_rfl le_rfl).2.trans ?_
    refine le_trans (le_of_eq ?_) (hz.top_gate hζ hC (h0 true) hq i j)
    show extra m + (near m * (z.garden i / near m) * q true ^ m.ζ + _) = _
    rw [mul_div_cancel₀ _ hK.1.ne']
    rfl
  · rw [count_lobby hζ0 h1]
    show 1 + (near m * 1 + near m * (4 * (z.locks i j : ℝ) + z.hall i j)) ≤
      2 + 4 * (z.locks i j : ℝ) + z.hall i j
    have h2 := mul_le_of_le_one_left (hf (.lock i j (z.locks i j))) hK.2
    have h3 : near m * (4 * (z.locks i j : ℝ) + z.hall i j) ≤
      4 * (z.locks i j : ℝ) + z.hall i j := h2
    linarith
  · show z.hall i j ≤ 4 * ((0 : ℕ) : ℝ) + z.hall i j
    simp
  · refine (count_lock hζ hωH hC hz h0 h1 hf i j l (hz.stray_le i j) le_rfl).2.trans ?_
    have h2 := mul_le_of_le_one_left (hf (.lock i j l)) (weight_mem hζ0 hωH (h0 true) hq).2
    show 4 + _ ≤ 4 * ((l + 1 : ℕ) : ℝ) + z.hall i j
    have h3 : ceil m z (.lock i j l) = 4 * (l : ℝ) + z.hall i j := rfl
    push_cast
    linarith
  · rw [count_home hζ0 h1]
    show 1 + (near m * 1 + near m * z.top (extra m) i j) ≤ 2 + z.top (extra m) i j
    have h2 : near m * z.top (extra m) i j ≤ z.top (extra m) i j :=
      mul_le_of_le_one_left (hf (.road i j)) hK.2
    linarith
  all_goals exact le_rfl

/-- **The data obey all laws**, each move takes time, the numbers of goals have a ceiling, and for
every policy all cuts converge.

* `m`, `z`: the numbers and the sizes (implicit)
* `hζ`, `hωH`, `hξ`, `hη`, `hp₀`, `hω`: `ζ` is at least 1, `ω_H` is not negative, and `ξ`, `η`, `p₀`
  and `ω_r` are positive
* `hz`: the sizes fit together

The result is a conjunction. -/
theorem garden_ok (hζ : 1 ≤ m.ζ) (hωH : 0 ≤ m.ωH) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hp₀ : 0 < m.p₀)
    (hω : 0 < m.ωr) (hz : z.Fine m (extra m)) :
    (world m z).Ok ∧ (garden m z).base.HandLaw ∧ (garden m z).Sound ∧
      (∀ s, (garden m z).Moves s → ((garden m z).base.menuAt s).Nonempty) ∧
      (garden m z).TimeShrinks (Real.exp (-m.ωr)) (1 + 2 * stayExp m.ωr 1) ∧
      (∃ C, (garden m z).Ceiling C) ∧
      ∀ p, (garden m z).Laws p →
        (∀ h s, Tendsto (fun n => (garden m z).countWithin p h n s) atTop
          (𝓝 ((garden m z).countForever p h s))) ∧
        ∀ s, Tendsto (fun n => (garden m z).lowWithin p ((garden m z).countForever p) n s) atTop
          (𝓝 ((garden m z).lowForever p s)) := by
  have hζ0 := zero_lt_one.trans_le hζ
  have hw : (world m z).Ok := world_ok hζ0 (extra_nonneg m) hz
  have hS : (garden m z).Sound := OneHumanWorld.sound hw hζ0 hp₀ hω (one_le_worth hζ0 hωH hz)
    fun x => (low_mem hω hz x).1
  have hH : (garden m z).base.HandLaw := OneHumanWorld.handLaw
  have hc : 0 < stayExp m.ωr 1 := by
    rw [stayExp, expFactor, mul_one]
    exact div_pos (sub_pos.2 (by rw [Real.exp_lt_one_iff]; linarith)) hω
  have hT : (garden m z).TimeShrinks (Real.exp (-m.ωr)) (1 + 2 * stayExp m.ωr 1) :=
    OneHumanWorld.time_shrinks hw hω (by linarith) fun x => (low_mem hω hz x).2
  obtain ⟨C, hC⟩ : ∃ C, (garden m z).Ceiling C := OneHumanWorld.ceiling_of hp₀
    (one_le_ceil hζ0 hωH hz) (fun x _ q h0 h1 => ceil_step hζ hωH hz x h0
      ((Fintype.sum_bool _).symm.trans h1)) worth_le_ceil
  have ht : ∀ p, (garden m z).Laws p → ∀ h s, Tendsto (fun n => (garden m z).countWithin p h n s)
      atTop (𝓝 ((garden m z).countForever p h s)) := fun p hp h s =>
    countForever_tendsto hS hp h fun n => hC.within_le hS hp h n s
  refine ⟨hw, hH, hS, fun s hs => ?_, hT, ⟨C, hC⟩, fun p hp => ⟨ht p hp, fun s => ?_⟩⟩
  · match s, hs with
    | [], hs => exact absurd hs.2 (by simp [atEdge])
    | ix :: up, _ => exact ⟨true, Finset.mem_univ _⟩
  · exact (hT.low_settles hH hS hξ hη (fun p hp k s =>
      ge_of_tendsto' (ht p hp k s) fun n => one_le_countWithin hS hp k n s) s).tendsto_at hp

/-! ### No policy fits -/

/-- **No policy is consistent with the note's rule in all situations**, if the numbers that belong
to a policy are the limits of the cuts.

* `m`: the numbers (implicit)
* `hζ`, `hωH`, `hξ`, `hη`, `hβ`, `hp₀`, `hω`: `ζ` is at least 1, `ω_H` is not negative, and `ξ`,
  `η`, `β`, `p₀` and `ω_r` are positive
* `z`, `a`, `b`, `c`, `d`, `ht`: sizes for which the robot's choice at the gates is almost a
  threshold, and the thresholds rise from block to block (the first five implicit)

The result is a negation. -/
theorem no_policy (hζ : 1 ≤ m.ζ) (hωH : 0 ≤ m.ωH) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {a b : ℕ → ℝ} {c : ℝ} {d : ℕ → ℝ}
    (ht : Thresholds z m (extra m) a b c d) :
    ¬∃ p, (garden m z).Laws p ∧
      ∀ F, (garden m z).Steady F p ((garden m z).countForever p) ((garden m z).lowForever p) := by
  rintro ⟨p, hp, h⟩
  have hz : z.Fine m (extra m) := ht.toFine
  have hζ0 := zero_lt_one.trans_le hζ
  have hK := near_mem hζ0 hωH
  have hC := extra_nonneg m
  obtain ⟨hw, -, hS, -, -, ⟨C, hCe⟩, -⟩ := garden_ok hζ hωH hξ hη hp₀ hω hz
  have hb : ∀ s, ∃ b, ∀ n, (garden m z).countWithin p () n s ≤ b := fun s =>
    ⟨C () s, fun n => hCe.within_le hS hp () n s⟩
  -- the numbers and the chances of the robot's actions
  obtain ⟨V, hV⟩ : ∃ V : Spot → ℝ, ∀ x, V x = (garden m z).countForever p () [⟨(), x⟩] :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : Spot → ℝ, ∀ x, W x = (garden m z).lowForever p [⟨(), x⟩] :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Spot → Bool → ℝ, ∀ x r, Q x r = p [⟨(), x⟩] r := ⟨_, fun _ _ => rfl⟩
  have hQ1 : ∀ x, (world m z).ends x = false → (∀ r, 0 ≤ Q x r) ∧ Q x true + Q x false = 1 :=
    fun x hx => by
      have h1 := OneHumanWorld.laws_acts hp hx []
      refine ⟨fun r => by rw [hQ]; exact h1.1 r, ?_⟩
      rw [hQ, hQ]
      exact (Fintype.sum_bool _).symm.trans h1.2
  have hV1 : ∀ x, 1 ≤ V x := fun x => by
    rw [hV]
    exact (h {[⟨(), x⟩]}).counts.one_le () _ (Finset.mem_singleton_self _)
  have hV0 : ∀ x, 0 ≤ V x := fun x => zero_le_one.trans (hV1 x)
  have hrec : ∀ x, V x = (world m z).count m (worth m z) (Q x) V x := fun x => by
    rw [hV, countForever_eq hS hp () hb]
    refine (OneHumanWorld.count_step hp₀ p _ x [] fun _ => rfl).trans ?_
    exact congrArg₂ (fun q f => (world m z).count m (worth m z) q f x)
      (funext fun r => (hQ x r).symm) (funext fun y => (hV y).symm)
  have hVend : ∀ x, (world m z).ends x = true → V x = worth m z x := fun x hx => by
    rw [hrec, OneHumanWorld.count, ite_eq_left hx]
  have hle : ∀ {B : Spot → ℝ}, (∀ x, 1 ≤ B x) →
      (∀ x, (world m z).count m (worth m z) (Q x) B x ≤ B x) → ∀ x, V x ≤ B x := fun h1 h2 x => by
    rw [hV]
    refine le_of_tendsto' (countForever_tendsto hS hp () (hb _).choose_spec) fun n =>
      OneHumanWorld.within_le hw hp₀ hp h1 (fun x => ?_) n x
    exact (congrArg (fun q => (world m z).count m (worth m z) q _ x)
      (funext fun r => (hQ x r).symm)).trans_le (h2 x)
  -- the values of `V_L`
  have hWend : ∀ x, (world m z).ends x = true → W x = low z x := fun x hx => by
    rw [hW]
    exact (h {[⟨(), x⟩]}).lows.edge _ (Finset.mem_singleton_self _) (OneHumanWorld.hand_one x) hx
  have hWpos : ∀ x, 0 < W x := fun x => by
    rw [hW]
    exact (h {[⟨(), x⟩]}).lows.pos _ (Finset.mem_singleton_self _)
  have hWmove : ∀ x, (world m z).ends x = false → W x = V x ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 +
      Real.exp (-m.ωr) * (Q x true * Meas.expect ((world m z).law x .wander true) W +
        Q x false * Meas.expect ((world m z).law x .wander false) W) := fun x hx => by
    have h0 : (garden m z).LowsOn {[(⟨(), x⟩ : Σ _ : Unit, Spot)]} p ((garden m z).countForever p)
        ((garden m z).lowForever p) := (h _).lows
    have h1 := OneHumanWorld.low_step (V := (garden m z).countForever p)
      (W := (garden m z).lowForever p) hw hξ hp hx
      (zero_lt_one.trans_le ((hV1 x).trans_eq (hV x))) h0
    have h2 : ∀ g : Bool → ℝ, ∑ r ∈ (world m z).acts x, g r = g true + g false :=
      fun g => Fintype.sum_bool g
    have e : W = fun y => (garden m z).lowForever p [⟨(), y⟩] := funext hW
    rw [h2] at h1
    rw [hW, hV, hQ, hQ, e]
    exact h1
  have hrule : ∀ x, (world m z).ends x = false → Q x true =
      Meas.expect ((world m z).law x .wander false) W ^ (m.β / m.η) /
        (Meas.expect ((world m z).law x .wander true) W ^ (m.β / m.η) +
          Meas.expect ((world m z).law x .wander false) W ^ (m.β / m.η)) := fun x hx => by
    have e : W = fun y => (garden m z).lowForever p [⟨(), y⟩] := funext hW
    have h1 : ∀ r, 0 < Meas.expect ((world m z).law x .wander r) W := fun r =>
      WholeLow.expect_pos_on (hw.law x .wander r) fun y _ => hWpos y
    have h2 := OneHumanWorld.rule_two (β := m.β) (η := m.η) h1
    have h3 : (garden m z).Moves [⟨(), x⟩] := OneHumanWorld.moves hx []
    rw [hQ, (h {[⟨(), x⟩]}).rule _ (Finset.mem_singleton_self _) h3 true, ← h2]
    show softRule (Finset.univ : Finset Bool) m.β (fun r => levelL m.η ((garden m z).after
      ((garden m z).lowForever p) [⟨(), x⟩] r)) true = _
    rw [e]
    exact congrArg (fun f => softRule (Finset.univ : Finset Bool) m.β f true)
      (funext fun r => congrArg (levelL m.η) (OneHumanWorld.after_eq _ x [] r))
  -- the numbers beside the road
  have hditch : ∀ i j, V (.ditch i j) = 1 := fun i j => hVend _ rfl
  have hmeadow : ∀ i j, V (.meadow i j) = 1 := fun i j => hVend _ rfl
  have hempty : V .empty = 1 := hVend _ rfl
  have hgarden : ∀ i, near m * V (.garden i) = z.garden i := fun i => by
    rw [hVend (.garden i) rfl]
    exact mul_div_cancel₀ _ hK.1.ne'
  have htop : ∀ x, V x ≤ ceil m z x := hle (one_le_ceil hζ0 hωH hz) fun x => by
    cases hx : (world m z).ends x with
    | false => exact ceil_step hζ hωH hz x (hQ1 x hx).1 (hQ1 x hx).2
    | true =>
      rw [OneHumanWorld.count, ite_eq_left hx]
      exact worth_le_ceil x hx
  have hslip : ∀ i j, z.slip i j * V (.lobby i j) ≤ 1 := fun i j =>
    (mul_le_mul_of_nonneg_left (htop _) (hz.slip_pos i j).le).trans (hz.slip_le i j)
  have hstray : ∀ i j, z.stray i j * V (.home i j) ≤ 1 := fun i j =>
    (mul_le_mul_of_nonneg_left (htop _) (hz.stray_pos i j).le).trans (hz.stray_le i j)
  have hhome : ∀ i j, V (.home i j) = 1 + near m + near m * V (.road i j) := fun i j => by
    rw [hrec, count_home hζ0 (hQ1 _ rfl).2, hempty]
    ring
  have hlobby : ∀ i j, V (.lobby i j) =
      1 + (near m + near m * V (.lock i j (z.locks i j))) := fun i j => by
    rw [hrec, count_lobby hζ0 (hQ1 _ rfl).2, hditch, mul_one]
  have hWhome : ∀ i j, W (.home i j) = (1 + near m + near m * V (.road i j)) ^ (-(m.η / m.ζ)) *
      stayExp m.ωr 1 + Real.exp (-m.ωr) := fun i j => by
    rw [hWmove _ rfl, hhome]
    have h1 : ∀ r, Meas.expect ((world m z).law (.home i j) .wander r) W = 1 := fun r =>
      (Meas.expect_pure _ _).trans (hWend .empty rfl)
    rw [h1, h1, mul_one, mul_one, (hQ1 (.home i j) rfl).2, mul_one]
  have hWlobby : ∀ i j, W (.lobby i j) = V (.lobby i j) ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 +
      Real.exp (-m.ωr) * z.ditch i j := fun i j => by
    rw [hWmove _ rfl]
    have h1 : ∀ r, Meas.expect ((world m z).law (.lobby i j) .wander r) W = z.ditch i j :=
      fun r => (Meas.expect_pure _ _).trans (hWend (.ditch i j) rfl)
    rw [h1, h1, ← add_mul, (hQ1 (.lobby i j) rfl).2, one_mul]
  -- the locks
  have hlockQ : ∀ i j l, Q (.lock i j (l + 1)) true =
      lockChance m (z.stray i j) (V (.road i j)) := fun i j l => by
    have h1 : Meas.expect ((world m z).law (.lock i j (l + 1)) .wander true) W = 1 :=
      (Meas.expect_pure _ _).trans (hWend .empty rfl)
    have h2 : Meas.expect ((world m z).law (.lock i j (l + 1)) .wander false) W =
        closedLow m (z.stray i j) (V (.road i j)) := by
      refine (OneHumanWorld.expect_luck _ _ _ _).trans ?_
      rw [hWend .empty rfl, hWhome]
      exact congrArg (_ + ·) (mul_one _)
    rw [hrule _ rfl, h1, h2, Real.one_rpow]
    rfl
  have hw1 : ∀ i j, 0 < lockWeight m (z.stray i j) (V (.road i j)) ∧
      lockWeight m (z.stray i j) (V (.road i j)) ≤ 1 := fun i j => by
    have h1 : z.stray i j ≤ 1 := (le_mul_of_one_le_right (hz.stray_pos i j).le (by
      linarith [hz.one_le_top hC i j])).trans (hz.stray_le i j)
    have h2 := lockWeight_falls hζ0 hη hβ hω hωH (hz.stray_pos i j) h1
    exact ⟨h2.2.1 _ (hV0 _), h2.2.2.1 _ (hV0 _)⟩
  have hlock : ∀ i j l,
      lockWeight m (z.stray i j) (V (.road i j)) ^ l * z.hall i j ≤ V (.lock i j l) ∧
        V (.lock i j l) ≤
          4 * l + lockWeight m (z.stray i j) (V (.road i j)) ^ l * z.hall i j := by
    intro i j l
    induction l with
    | zero =>
      rw [hVend (.lock i j 0) rfl, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_add]
      exact ⟨le_rfl, le_rfl⟩
    | succ l ih =>
      have h1 := count_lock hζ hωH hC hz (hQ1 (.lock i j (l + 1)) rfl).1
        (hQ1 (.lock i j (l + 1)) rfl).2 hV0 i j l (hstray i j) hempty.le
      rw [← hrec, hlockQ] at h1
      have h2 := hw1 i j
      have h3 := mul_le_mul_of_nonneg_left ih.1 h2.1.le
      have h4 := mul_le_mul_of_nonneg_left ih.2 h2.1.le
      have h5 : lockWeight m (z.stray i j) (V (.road i j)) * (4 * l) ≤ 4 * l :=
        mul_le_of_le_one_left (by positivity) h2.2
      rw [mul_add] at h4
      rw [pow_succ', mul_assoc]
      push_cast
      exact ⟨h3.trans h1.1, h1.2.trans (by
        show 4 + lockWeight m (z.stray i j) (V (.road i j)) * V (.lock i j l) ≤ _
        linarith)⟩
  have hlob : ∀ i j,
      near m * (lockWeight m (z.stray i j) (V (.road i j)) ^ z.locks i j * z.hall i j) ≤
          V (.lobby i j) ∧
        V (.lobby i j) ≤ 2 + 4 * z.locks i j +
          lockWeight m (z.stray i j) (V (.road i j)) ^ z.locks i j * z.hall i j := fun i j => by
    have h1 := hlock i j (z.locks i j)
    have h2 := mul_le_mul_of_nonneg_left h1.1 hK.1.le
    have h3 := mul_le_of_le_one_left (hV0 (.lock i j (z.locks i j))) hK.2
    rw [hlobby]
    constructor <;> linarith [hK.1, hK.2]
  -- the robot's choice at a gate
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℕ → ℝ, ∀ i j, A i j = z.slip i j *
      (V (.lobby i j) ^ (-(m.η / m.ζ)) * stayExp m.ωr 1 + Real.exp (-m.ωr) * z.ditch i j) +
        (1 - z.slip i j) * z.ditch i j := ⟨_, fun _ _ => rfl⟩
  have hA' : ∀ i j, Meas.expect ((world m z).law (.road i (j + 1)) .wander true) W = A i j :=
    fun i j => by
      refine (OneHumanWorld.expect_luck _ _ _ _).trans ?_
      rw [hWend (.ditch i j) rfl, hWlobby, hA]
      rfl
  have hgate : ∀ i j, Q (.road i (j + 1)) true = z.meadow i j ^ (m.β / m.η) /
      (A i j ^ (m.β / m.η) + z.meadow i j ^ (m.β / m.η)) := fun i j => by
    have h1 : Meas.expect ((world m z).law (.road i (j + 1)) .wander false) W = z.meadow i j :=
      (Meas.expect_pure _ _).trans (hWend (.meadow i j) rfl)
    rw [hrule _ rfl, hA', h1]
  have hA0 : ∀ i j, 0 < A i j := fun i j => by
    rw [← hA']
    exact WholeLow.expect_pos_on (hw.law _ _ _) fun y _ => hWpos y
  have hAp : ∀ i j, 0 < A i j ^ (m.β / m.η) := fun i j => Real.rpow_pos_of_pos (hA0 i j) _
  have hMp : ∀ i j, 0 < z.meadow i j ^ (m.β / m.η) := fun i j =>
    Real.rpow_pos_of_pos (hz.meadow_pos i j) _
  -- the numbers on the road
  have hq0 : ∀ i j, 0 ≤ Q (.road i (j + 1)) true ∧ Q (.road i (j + 1)) true ≤ 1 := fun i j => by
    have h1 := hQ1 (.road i (j + 1)) rfl
    exact ⟨h1.1 _, by linarith [h1.1 false]⟩
  refine no_numbers hζ (g := z.garden) (fun i => by linarith [hz.garden_one i]) hz.garden_mono
    hz.gates_pos hC hz.rest_nonneg hz.rest_step ht.rest_zero ht.low_nonneg ht.low_le ht.rise
    ht.bound_pos ht.bound_le ht.small ht.small' (x := fun i j => V (.road i j))
    (q := fun i j => Q (.road i (j + 1)) true) (fun i j => hV0 _) (fun i j => (hq0 i j).1)
    (fun i j => (hq0 i j).2) (fun i j hx => ?_) (fun i j hx => ?_) (fun i j => ?_) (fun i => ?_)
    (fun y hy0 hy1 hy2 i => ?_)
  · -- poor prospects
    have h1 := ht.below i j _ _ (hV0 _) hx (hlob i j).1
    rw [← hA] at h1
    have h2 := Real.rpow_le_rpow (hA0 i j).le h1 (div_pos hβ hη).le
    show 1 / 2 ≤ Q (.road i (j + 1)) true
    rw [hgate, div_le_div_iff₀ two_pos (add_pos (hAp i j) (hMp i j))]
    linarith
  · -- good prospects
    have h1 := ht.above i j _ _ hx (hV1 _) (hlob i j).2
    rw [← hA] at h1
    show Q (.road i (j + 1)) true ≤ d i
    rw [hgate, div_le_iff₀ (add_pos (hAp i j) (hMp i j))]
    have h2 : 0 ≤ d i := by
      by_contra hne
      have h3 := mul_neg_of_neg_of_pos (not_le.1 hne) (hAp i j)
      linarith [hMp i j]
    linarith [mul_nonneg h2 (hMp i j).le]
  · -- a step on the road
    have h1 := (count_gate hζ hωH hC hz (hQ1 (.road i (j + 1)) rfl).1
      (hQ1 (.road i (j + 1)) rfl).2 hV0 i j (hslip i j) (hditch i j).le (hmeadow i j).le).1
    rw [← hrec, hgarden] at h1
    exact h1
  · -- from one block to the next one
    have h1 := (count_start hζ0 hωH hz (hQ1 (.road i 0) rfl).2 hV0 i (hditch i 0).le).1
    rw [← hrec] at h1
    exact h1
  · -- the numbers are the least solution
    let B : Spot → ℝ := fun x => match x with
      | .road i j => min (V (.road i j)) (y i j)
      | x => V x
    have hC4 : 1 ≤ extra m := by
      rw [extra]
      linarith [Nat.cast_nonneg (α := ℝ) (waysOn m)]
    have hy : ∀ i j, 1 ≤ y i j := fun i j => by
      cases j with
      | zero =>
        refine hC4.trans (le_trans (le_add_of_nonneg_right ?_) (hy2 i))
        exact mul_nonneg (ratio_mem hz i).1 (hy0 _ _)
      | succ j =>
        refine hC4.trans (le_trans (le_add_of_nonneg_right ?_) (hy1 i j))
        have h1 : (1 : ℝ) ≤ z.gates i := by exact_mod_cast hz.gates_pos i
        exact add_nonneg (mul_nonneg (by linarith [hz.garden_one i])
          (Real.rpow_nonneg (hq0 i j).1 _)) (mul_nonneg (Real.rpow_nonneg (sub_nonneg.2
            ((div_le_one (by linarith)).2 ((hq0 i j).2.trans h1))) _) (hy0 _ _))
    have hB1 : ∀ x, 1 ≤ B x := fun x => by
      rcases x with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _
      case road => exact le_min (hV1 _) (hy i j)
      all_goals exact hV1 _
    have hBV : ∀ x, B x ≤ V x := fun x => by
      rcases x with ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _
      case road => exact min_le_left _ _
      all_goals exact le_rfl
    have hB0 : ∀ x, 0 ≤ B x := fun x => zero_le_one.trans (hB1 x)
    have hstep : ∀ x, (world m z).count m (worth m z) (Q x) B x ≤ V x := fun x => by
      cases hx : (world m z).ends x with
      | false => exact (OneHumanWorld.count_mono hw (hQ1 x hx).1 hBV).trans (hrec x).ge
      | true =>
        rw [hrec x, OneHumanWorld.count, OneHumanWorld.count, ite_eq_left hx, ite_eq_left hx]
    refine (hle hB1 (fun x => ?_) (.road i 0)).trans (min_le_right _ _)
    rcases x with ⟨i, _ | j⟩ | ⟨i, j⟩ | ⟨i, j, l⟩ | ⟨i, j⟩ | i | ⟨i, j⟩ | ⟨i, j⟩ | _
    · refine le_min (hstep _) (le_trans ?_ (hy2 i))
      refine (count_start hζ0 hωH hz (hQ1 (.road i 0) rfl).2 hB0 i (hditch i 0).le).2.trans ?_
      exact add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (ratio_mem hz i).1) _
    · refine le_min (hstep _) (le_trans ?_ (hy1 i j))
      refine (count_gate hζ hωH hC hz (hQ1 (.road i (j + 1)) rfl).1 (hQ1 (.road i (j + 1)) rfl).2
        hB0 i j (hslip i j) (hditch i j).le (hmeadow i j).le).2.trans ?_
      have h1 : (1 : ℝ) ≤ z.gates i := by exact_mod_cast hz.gates_pos i
      have h2 : near m * B (.garden i) = z.garden i := hgarden i
      rw [h2]
      exact add_le_add_right (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (Real.rpow_nonneg (sub_nonneg.2 ((div_le_one (by linarith)).2
          ((hq0 i j).2.trans h1))) _)) _) _
    all_goals exact hstep _

/-- **With an exponent `ζ ≥ 1` a ceiling is not enough.** For all such numbers of the metric and the
rule, with `ω_H` not negative and `ξ`, `η`, `β`, `p₀` and `ω_r` positive, there is a world with one
human and a robot whose data meet all the other assumptions of `OpenHier.steady_ceiling`, and no
policy is consistent with the note's rule in all situations.

* `m`: the numbers
* `hζ`, `hωH`, `hξ`, `hη`, `hβ`, `hp₀`, `hω`: these conditions

The result: the world, with the numbers of goals and the values of `V_L` where play ends. -/
theorem ceiling_not_enough (m : MetricPar) (hζ : 1 ≤ m.ζ) (hωH : 0 ≤ m.ωH) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hβ : 0 < m.β) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) :
    ∃ (w : OneHumanWorld Deed Bool Spot) (v l : Spot → ℝ), w.Ok ∧ (∀ x, 1 ≤ v x) ∧ (∀ x, 0 < l x) ∧
      (∃ C, (w.data m v l).Ceiling C) ∧ (∃ q B, (w.data m v l).TimeShrinks q B) ∧
      (w.data m v l).base.HandLaw ∧ (w.data m v l).Sound ∧
      (∀ s, (w.data m v l).Moves s → ((w.data m v l).base.menuAt s).Nonempty) ∧
      ¬∃ p, (w.data m v l).Laws p ∧
        ∀ F, (w.data m v l).Steady F p ((w.data m v l).countForever p)
          ((w.data m v l).lowForever p) := by
  have hζ0 := zero_lt_one.trans_le hζ
  obtain ⟨z, a, b, c, d, ht⟩ := thresholds_exist hζ hη hβ hω hωH (extra_nonneg m)
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := garden_ok hζ hωH hξ hη hp₀ hω ht.toFine
  exact ⟨world m z, worth m z, low z, h1, one_le_worth hζ0 hωH ht.toFine,
    fun x => (low_mem hω ht.toFine x).1, h6, ⟨_, _, h5⟩, h2, h3, h4,
    no_policy hζ hωH hξ hη hβ hp₀ hω ht⟩

end SafeAgents.OpenHier.Garden
