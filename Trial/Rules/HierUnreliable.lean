import Trial.Rules.HierReal
import Trial.Rules.RoughTables

/-!
# A robot that nobody can rely on

Each morning a robot opens one of two doors, and a person can go through the door that is open. Both
doors are equally good. What counts for the person is that he or she can know which door will be
open.

* `Doors.doors`: the example, as a hierarchy with one model.
* `Doors.V_steady`: if the robot always opens the same door, the number `V` behind the person's
  power grows by 1 with each morning. `Doors.V_toss`: if it tosses a coin, `V` is a geometric sum
  with the ratio `2 ^ (1 - ζ)`; for `ζ > 1` it never exceeds `1 / (1 - 2 ^ (1 - ζ))`
  (`Doors.V_toss_lt`).
* **`Doors.actions_are_free`**: each single action costs nothing, so the robot that tosses a coin
  keeps an account of its actions in which there is nothing at all. **`Doors.power_is_gone`**:
  nevertheless its share of the person's `V` falls below any bound if there are enough mornings.
* **`Doors.toss_costs`**: an account of lotteries sees it: a toss costs at least
  `(1 - 2 ^ (1 - ζ)) / 2`.

So for `ζ > 1` limits on power need accounts of lotteries (`Trial/Rules/HierLottery.lean`). For
`ζ ≤ 1` accounts of actions are enough (`OpenHier.personLoss_le_mean`). A robot that cannot afford
the toss may have two best lotteries here: `Doors.two_best` in `Trial/Rules/HierOneBest.lean`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

open OpenHier (keepTo)

namespace Doors

open Pile (One sit)

/-- **A robot opens one of two doors each morning.** A state says how many mornings are to come and
which door was open last. The person can aim at going through either door, and gets there if the
robot opens it.

* `ζ`: the exponent of the level `I`

The result is a hierarchy. -/
noncomputable def doors (ζ : ℝ) : OpenHier Unit Unit Bool Unit (One (ℕ × Bool)) where
  base :=
    { model := fun _ =>
        { terminal := fun x => decide (x.1 = 0)
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ x => {(none, (x.1 - 1, false)), (none, (x.1 - 1, true))}
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => 0
          robotMenu := fun _ => univ
          moveLawOf := fun x a => Meas.pure ((1 : ℝ), (x.1 - 1, a))
          rank := fun x => x.1 }
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ x => Meas.pure x
      rank := fun s => match s with
        | [] => 0
        | ix :: up => ix.2.1 + (up.map fun ix => ix.2.1 + 1).sum }
  aimOf _ _ _ y a := if y.2.2 = a then Meas.pure 1 else 0
  par := ⟨ζ, 1, 1, 1, 1, 0, 1⟩
  edgeV _ _ := 1
  edgeVL _ := 1

variable {ζ : ℝ}

/-- When the last morning is over the model is left.

* `ζ`: the exponent of the level `I` (implicit)
* `c`, `j`, `up`: the last open door, and the states of the chain above, at least one

The result is an equation. -/
theorem hand_over (c : Bool) (j : Σ i, One (ℕ × Bool) i) (up : Sit Unit (One (ℕ × Bool))) :
    (doors ζ).base.hand ((⟨(), (0, c)⟩ : Σ i, One (ℕ × Bool) i) :: j :: up) =
      some (Meas.pure ((⟨(), (0, c)⟩ : Σ i, One (ℕ × Bool) i) :: up)) := by
  simp [hand, exitStep, doors, Meas.map, Meas.pure]

/-- While mornings are to come nothing is handed over.

* `ζ`: the exponent of the level `I` (implicit)
* `t`: how many mornings are to come after this one
* `c`: the last open door
* `up`: the chain above

The result is an equation. -/
theorem hand_none (t : ℕ) (c : Bool) (up : Sit Unit (One (ℕ × Bool))) :
    (doors ζ).base.hand ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) = none := by
  cases up <;> simp [hand, enterStep, doors]

/-- With one state nothing is handed over.

* `ζ`: the exponent of the level `I` (implicit)
* `c`: the last open door

The result is an equation. -/
theorem hand_last (c : Bool) :
    (doors ζ).base.hand [(⟨(), (0, c)⟩ : Σ i, One (ℕ × Bool) i)] = none := by
  simp [hand, exitStep, doors]

/-- The robot chooses while mornings are to come.

* `ζ`, `t`, `c`, `up`: as in `hand_none`

The result says that the robot chooses there. -/
theorem moves (t : ℕ) (c : Bool) (up : Sit Unit (One (ℕ × Bool))) :
    (doors ζ).Moves ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) :=
  ⟨hand_none t c up, by simp [atEdge, doors]⟩

/-- A situation where the robot chooses has a morning to come.

* `ζ`: the exponent of the level `I` (implicit)
* `s`, `h`: a situation where the robot chooses

The result is what such a situation looks like. -/
theorem of_moves {s : Sit Unit (One (ℕ × Bool))} (h : (doors ζ).Moves s) :
    ∃ t c up, s = (⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up := by
  match s with
  | [] => exact absurd h.2 (by simp [atEdge])
  | ⟨_, (0, c)⟩ :: up => exact absurd h.2 (by simp [atEdge, doors])
  | ⟨_, (t + 1, c)⟩ :: up => exact ⟨t, c, up, rfl⟩

/-- The hierarchy is lawful.

* `ζ`: the exponent of the level `I` (implicit)

The result says that the example is well formed. -/
theorem doors_ok : (doors ζ).Ok where
  hand s μ hμ s' hs' := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | ⟨_, (0, c)⟩ :: [] => exact absurd ((hand_last c).symm.trans hμ) (by simp)
    | ⟨_, (t + 1, c)⟩ :: up => exact absurd ((hand_none t c up).symm.trans hμ) (by simp)
    | ⟨_, (0, c)⟩ :: j :: up =>
      obtain rfl := Option.some.inj ((hand_over c j up).symm.trans hμ)
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
      simp only [doors, List.map_cons, List.sum_cons]
      omega
  way i x up hh ht _ y hy := by
    have hx : x.1 ≠ 0 := by simpa [doors] using ht
    simp only [doors, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> simp only [doors] <;> omega
  act i x up hh ht a _ m hm := by
    have hx : x.1 ≠ 0 := by simpa [doors] using ht
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    simp only [doors]
    omega
  menu s hs he := by
    obtain ⟨t, c, up, rfl⟩ := of_moves ⟨hs, he⟩
    exact Finset.univ_nonempty

/-- Its laws are laws of chances.

* `ζ`: the exponent of the level `I` (implicit)
* `hζ`: it is positive

The result says that the example is well formed. -/
theorem doors_sound (hζ : 0 < ζ) : (doors ζ).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := zero_le_one
  zeta := hζ
  humans _ := zero_lt_one
  aim _ _ _ y a := by
    show Meas.NonNeg (if y.2.2 = a then Meas.pure (1 : ℝ) else 0)
    split_ifs
    · exact (Meas.isProb_pure _).1
    · exact fun _ => le_rfl
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ _ _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact zero_le_one
  handed s μ hμ := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | ⟨_, (0, c)⟩ :: [] => exact absurd ((hand_last c).symm.trans hμ) (by simp)
    | ⟨_, (t + 1, c)⟩ :: up => exact absurd ((hand_none t c up).symm.trans hμ) (by simp)
    | ⟨_, (0, c)⟩ :: j :: up =>
      obtain rfl := Option.some.inj ((hand_over c j up).symm.trans hμ)
      exact Meas.isProb_pure _
  rate := zero_lt_one
  one_le_edge _ _ := le_rfl
  edge_pos _ := zero_lt_one

/-- **One step for the person**: with the chance `p true` of the one door and `p false` of the
other.

* `ζ`, `t`, `c`, `up`: as in `hand_none`
* `p`: the probabilities of the two doors this morning
* `v`: the later values

The result is an equation. -/
theorem step_doors (p : Bool → ℝ) (t : ℕ) (c : Bool) (up : Sit Unit (One (ℕ × Bool)))
    (v : Sit Unit (One (ℕ × Bool)) → ℝ) :
    (doors ζ).personStep () p ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) v =
      1 + (p false ^ ζ * v ((⟨(), (t, false)⟩ : Σ i, One (ℕ × Bool) i) :: up) +
        p true ^ ζ * v ((⟨(), (t, true)⟩ : Σ i, One (ℕ × Bool) i) :: up)) := by
  have h1 : ((none, (t, false)) : Option Unit × (ℕ × Bool)) ≠ (none, (t, true)) := by simp
  show 1 + ∑ y ∈ ({(none, (t, false)), (none, (t, true))} : Finset (Option Unit × (ℕ × Bool))), _ =
      _
  rw [Finset.sum_pair h1]
  simp [doors, termReal, expFactor, WayModel.wayW, Meas.expect_pure]

/-- One step of `V` in the example, for any policy.

* `ζ`: the exponent of the level `I` (implicit)
* `p`: the robot's behaviour
* `t`: how many mornings are to come after this one
* `c`: the last open door
* `up`: the chain above

The result is an equation. -/
theorem V_step (p : Sit Unit (One (ℕ × Bool)) → Bool → ℝ) (t : ℕ) (c : Bool)
    (up : Sit Unit (One (ℕ × Bool))) :
    (doors ζ).V p () ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) =
      1 + (p ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) false ^ ζ *
          (doors ζ).V p () ((⟨(), (t, false)⟩ : Σ i, One (ℕ × Bool) i) :: up) +
        p ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) true ^ ζ *
          (doors ζ).V p () ((⟨(), (t, true)⟩ : Σ i, One (ℕ × Bool) i) :: up)) :=
  (OpenHier.V_personStep doors_ok p () (moves t c up)).trans (step_doors _ t c up _)

/-- When the last morning is over `V` is 1.

* `ζ`: the exponent of the level `I` (implicit)
* `p`: the robot's behaviour
* `c`: the last open door
* `up`: the chain above

The result is an equation. -/
theorem V_over (p : Sit Unit (One (ℕ × Bool)) → Bool → ℝ) (c : Bool) :
    ∀ up, (doors ζ).V p () ((⟨(), (0, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) = 1
  | [] => OpenHier.V_edge p () (hand_last c) (by simp [atEdge, doors])
  | j :: up => by
    rw [OpenHier.V_hand doors_ok p () (hand_over c j up), Meas.expect_pure]
    exact V_over p c up

/-- If both doors have the same value from tomorrow on, `V` follows a simple rule: a robot whose
lottery has the same sum `r` of the powers `p ^ ζ` each morning gives the sum `1 + r + … + r ^ t`.

* `ζ`: the exponent of the level `I` (implicit)
* `p`: the robot's behaviour (implicit)
* `r`, `hp`: the sum of the powers `p ^ ζ` of the two probabilities; it is the same each morning
* `up`: the chain above
* `t`: how many mornings are to come
* `c`: the last open door

The result is an equation. -/
theorem V_sum {p : Sit Unit (One (ℕ × Bool)) → Bool → ℝ} {r : ℝ}
    (hp : ∀ s, (doors ζ).Moves s → p s false ^ ζ + p s true ^ ζ = r)
    (up : Sit Unit (One (ℕ × Bool))) : ∀ t c,
      (doors ζ).V p () ((⟨(), (t, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) =
        ∑ k ∈ range (t + 1), r ^ k
  | 0, c => by simp [V_over]
  | t + 1, c => by
    rw [V_step, V_sum hp up t false, V_sum hp up t true, ← add_mul, hp _ (moves t c up),
      Finset.sum_range_succ' _ (t + 1), pow_zero, add_comm, Finset.mul_sum]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun k _ => (pow_succ' r k).symm)

/-- **If the robot always opens the same door**, the number `V` grows by 1 with each morning.

* `ζ`: the exponent of the level `I` (implicit)
* `hζ`: it is positive
* `b`: the door that it always opens
* `t`: how many mornings are to come
* `c`: the last open door
* `up`: the chain above

The result is an equation. -/
theorem V_steady (hζ : 0 < ζ) (b : Bool) (t : ℕ) (c : Bool) (up : Sit Unit (One (ℕ × Bool))) :
    (doors ζ).V (keepTo fun _ => b) () ((⟨(), (t, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) = t + 1 := by
  rw [V_sum (r := 1) (fun s _ => ?_)]
  · simp
  · cases b <;> simp [keepTo, Real.zero_rpow hζ.ne']

/-- The robot that tosses a coin each morning. -/
noncomputable def toss (_ : Sit Unit (One (ℕ × Bool))) (_ : Bool) : ℝ := 1 / 2

/-- The powers of the two halves add up to `2 ^ (1 - ζ)`.

* `ζ`: the exponent of the level `I` (implicit)

The result is an equation. -/
theorem halves : ((1 : ℝ) / 2) ^ ζ + (1 / 2) ^ ζ = 2 ^ (1 - ζ) := by
  rw [← two_mul, one_div, Real.inv_rpow zero_le_two, Real.rpow_sub two_pos, Real.rpow_one,
      div_eq_mul_inv]

/-- **If the robot tosses a coin each morning**, `V` is a geometric sum.

* `ζ`: the exponent of the level `I` (implicit)
* `t`: how many mornings are to come
* `c`: the last open door
* `up`: the chain above

The result is an equation. -/
theorem V_toss (t : ℕ) (c : Bool) (up : Sit Unit (One (ℕ × Bool))) :
    (doors ζ).V toss () ((⟨(), (t, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) =
      ∑ k ∈ range (t + 1), ((2 : ℝ) ^ (1 - ζ)) ^ k :=
  V_sum (fun _ _ => halves) up t c

/-- For `ζ > 1` the ratio is less than 1.

* `ζ`: the exponent of the level `I` (implicit)
* `hζ`: it is greater than 1

The result is an inequality. -/
theorem ratio_lt (hζ : 1 < ζ) : (2 : ℝ) ^ (1 - ζ) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.2 hζ)

/-- **For `ζ > 1` a robot that tosses a coin leaves a bounded `V`**, however many mornings are to
come.

* `ζ`: the exponent of the level `I` (implicit)
* `hζ`: it is greater than 1
* `t`: how many mornings are to come
* `c`: the last open door
* `up`: the chain above

The result is an inequality. -/
theorem V_toss_lt (hζ : 1 < ζ) (t : ℕ) (c : Bool) (up : Sit Unit (One (ℕ × Bool))) :
    (doors ζ).V toss () ((⟨(), (t, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) <
      1 / (1 - (2 : ℝ) ^ (1 - ζ)) := by
  have h0 : (0 : ℝ) < 2 ^ (1 - ζ) := Real.rpow_pos_of_pos two_pos _
  have h1 : 0 < 1 - (2 : ℝ) ^ (1 - ζ) := sub_pos.2 (ratio_lt hζ)
  rw [V_toss, lt_div_iff₀ h1]
  have h2 := geom_sum_mul ((2 : ℝ) ^ (1 - ζ)) (t + 1)
  have h3 : 0 < ((2 : ℝ) ^ (1 - ζ)) ^ (t + 1) := pow_pos h0 _
  linarith

/-- **Each single action costs nothing**: whichever door the robot opens, from tomorrow on it can
keep to the plan, and the person loses nothing.

* `ζ`: the exponent of the level `I` (implicit)
* `hζ`: it is positive
* `s`, `hs`: a situation where the robot chooses
* `a`: the door that it opens

The result is an equation. -/
theorem actions_are_free (hζ : 0 < ζ) {s : Sit Unit (One (ℕ × Bool))} (hs : (doors ζ).Moves s)
    (a : Bool) : (doors ζ).personLoss (fun _ => false) () s (keepTo (fun _ => a) s) = 0 := by
  obtain ⟨t, c, up, rfl⟩ := of_moves hs
  have h1 : (doors ζ).personStep () (keepTo (fun _ => a)
      ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up))
        ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up)
          ((doors ζ).V (keepTo fun _ => false) ()) =
      (doors ζ).V (keepTo fun _ => false) () ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) :=
          by
    rw [step_doors, V_steady hζ, V_steady hζ, V_steady hζ]
    cases a <;> simp [keepTo, Real.zero_rpow hζ.ne'] <;> ring
  rw [OpenHier.personLoss, h1, V_steady hζ, div_self (by positivity), sub_self, max_self]

/-- **The robot that tosses a coin keeps an account of its actions in which there is nothing.**

* `ζ`: the exponent of the level `I` (implicit)
* `hζ`: it is positive

The result says that the robot keeps this account. -/
theorem toss_keeps (hζ : 0 < ζ) : (doors ζ).KeepsLot (fun (_ : Unit) _ => ()) (fun _ => toss)
    (fun _ => True) (fun s p => meanAct ((doors ζ).base.menuAt s) p fun a =>
      (doors ζ).personLoss (fun _ => false) () s (keepTo (fun _ => a) s)) fun _ => 0 where
  laws _ s _ hs := by
    obtain ⟨t, c, up, rfl⟩ := of_moves hs
    refine ⟨fun _ => by norm_num [toss], fun a ha =>
        absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha, ?_⟩
    show ((univ : Finset Bool).toList.map fun _ => (1 : ℝ) / 2).sum = 1
    rw [Finset.sum_map_toList]
    norm_num
  stays _ _ _ _ := trivial
  nonneg _ _ := le_rfl
  pays _ s _ hs := by
    exact (add_zero _).trans_le (Finset.sum_nonpos fun a _ =>
      (mul_eq_zero_of_right _ (actions_are_free hζ hs a)).le)

/-- **And yet the person's power is gone**: for `ζ > 1` the person's `V` is less than any share
`δ > 0` of what the plan would give, if there are enough mornings. In bits: the loss of power grows
without bound.

* `ζ`: the exponent of the level `I` (implicit)
* `hζ`: it is greater than 1
* `δ`, `hδ`: a share, a positive number

The result is a number of mornings from which on it holds. -/
theorem power_is_gone (hζ : 1 < ζ) {δ : ℝ} (hδ : 0 < δ) : ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ c up,
    (doors ζ).V toss () ((⟨(), (t, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) <
      δ * (doors ζ).V (keepTo fun _ => false) () ((⟨(), (t, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) :=
          by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - (2 : ℝ) ^ (1 - ζ)) / δ)
  refine ⟨n, fun t ht c up => (V_toss_lt hζ t c up).trans ?_⟩
  rw [V_steady (zero_lt_one.trans hζ), mul_comm]
  rw [div_lt_iff₀ hδ] at hn
  refine hn.trans_le (mul_le_mul_of_nonneg_right ?_ hδ.le)
  exact (Nat.cast_le.2 ht).trans (le_add_of_nonneg_right zero_le_one)

/-- What a toss costs in an account of lotteries.

* `ζ`: the exponent of the level `I` (implicit)
* `hζ`: it is at least 1
* `t`: how many mornings are to come after this one
* `c`: the last open door
* `up`: the chain above

The result is an equation. -/
theorem toss_loss (hζ : 1 ≤ ζ) (t : ℕ) (c : Bool) (up : Sit Unit (One (ℕ × Bool))) :
    (doors ζ).personLoss (fun _ => false) () ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up)
      (fun _ => 1 / 2) = (1 - (2 : ℝ) ^ (1 - ζ)) * ((t + 1) / (t + 2)) := by
  have h0 : 0 < ζ := zero_lt_one.trans_le hζ
  have h1 : (2 : ℝ) ^ (1 - ζ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (sub_nonpos.2 hζ)
  have h2 : (0 : ℝ) < t + 2 := by positivity
  rw [OpenHier.personLoss, step_doors, V_steady h0, V_steady h0, V_steady h0, ← add_mul, halves]
  push_cast
  rw [show (t : ℝ) + 1 + 1 = t + 2 by ring]
  have h3 : 1 - (1 + (2 : ℝ) ^ (1 - ζ) * (t + 1)) / (t + 2) =
      (1 - (2 : ℝ) ^ (1 - ζ)) * ((t + 1) / (t + 2)) := by
    field_simp
    ring
  rw [h3]
  exact max_eq_right (mul_nonneg (sub_nonneg.2 h1) (by positivity))

/-- **An account of lotteries sees the toss**: each toss costs at least `(1 - 2 ^ (1 - ζ)) / 2`, so
that a robot can pay for a few tosses only.

* `ζ`: the exponent of the level `I` (implicit)
* `hζ`: it is at least 1
* `t`: how many mornings are to come after this one
* `c`: the last open door
* `up`: the chain above

The result is an inequality. -/
theorem toss_costs (hζ : 1 ≤ ζ) (t : ℕ) (c : Bool) (up : Sit Unit (One (ℕ × Bool))) :
    (1 - (2 : ℝ) ^ (1 - ζ)) / 2 ≤ (doors ζ).personLoss (fun _ => false) ()
      ((⟨(), (t + 1, c)⟩ : Σ i, One (ℕ × Bool) i) :: up) fun _ => 1 / 2 := by
  have h1 : (2 : ℝ) ^ (1 - ζ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos one_le_two (sub_nonpos.2 hζ)
  rw [toss_loss hζ, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h1)
  rw [inv_eq_one_div, div_le_div_iff₀ two_pos (by positivity)]
  have : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  linarith

end Doors

end SafeAgents
