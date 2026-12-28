import Trial.Rules.ChainHier

/-!
# A ride in a lift: why the way back has to know the place

A person takes a lift, either to visit a friend or to get to work. A detailed model describes the
ride, and it is the same in both cases. After the ride the person is at the friend's place or in the
office, and what they can do there differs.

* `exit_forgets`: in an ordinary hierarchy the count at an exit does not depend on the state where
  the model was entered, since the law of the way back reads the exit only.
* `ride`: the example as a hierarchy whose laws may read the chain above a model. `ride_visit`,
  `ride_work`: at the end of the ride the counts are those of the two places.
* `ride_not_open`: so no ordinary hierarchy with one model of the ride gives these numbers. It needs
  a copy of the model for each place (`ChainHier.copies`), or states of the ride that carry the
  place.
-/

namespace SafeAgents

open Hierarchy Constrained

/-- **An ordinary hierarchy forgets at an exit where the model was entered.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `hN`: its laws
* `p`: the behaviour of the robot
* `h`: the person
* `ix`, `hx`: a model at one of its exits
* `jy`, `jz`: two states of models in which it may have been entered
* `up`: the rest of the chain

The result: the counts are the same. -/
theorem OpenHier.exit_forgets {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}
    (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (h : H) {ix : Σ i, St i}
    (hx : (N.base.model ix.1).terminal ix.2 = true) (jy jz : Σ i, St i) (up : Sit ι St) :
    N.V p h (ix :: jy :: up) = N.V p h (ix :: jz :: up) := by
  have e : ∀ j : Σ i, St i, N.base.hand (ix :: j :: up) = some (Meas.map
      (fun x' => (⟨N.base.parent ix.1, x'⟩ : Σ i, St i) :: up) (N.base.exit ix.1 ix.2)) :=
    fun j => by
      rw [hand_cons, ite_eq_left hx]
      rfl
  rw [V_hand hN p h (e jy), V_hand hN p h (e jz)]

namespace ChainHier

/-- the states of the two models: before the ride, after it, and in the lift. -/
inductive Spot : Type
  /-- on the way to a friend -/
  | visit : Spot
  /-- on the way to work -/
  | work : Spot
  /-- at the friend's place -/
  | friend : Spot
  /-- in the office -/
  | office : Spot
  /-- in the lift -/
  | inside : Spot
  /-- the ride is over -/
  | out : Spot
  deriving DecidableEq

/-- where a ride leads that was begun on the way to `x`.

* the argument: the state where the lift was entered

The result is a state of the coarse model. -/
def Spot.aim : Spot → Spot
  | .visit => .friend
  | _ => .office

/-- the number of steps that are left.

* the argument: the state of the finest model

The result is a number. -/
def Spot.left : Spot → ℕ
  | .visit => 3
  | .work => 3
  | .inside => 2
  | .out => 1
  | _ => 0

/-- **A day with a ride in a lift.** The model `false` is the day, the model `true` is the ride. The
ride is entered on the way to a friend and on the way to work. It takes the time 1, and it leads to
the friend or to the office, according to where it was entered.

* `m`: the numbers of the metric
* `v`, `w`: the counts at the friend's place and in the office

The result is the hierarchy with its numbers. -/
noncomputable def ride (m : MetricPar) (v w : ℝ) :
    ChainHier Unit Unit Unit Bool fun _ => Spot where
  model _ i :=
    { terminal := fun x => if i then x ≠ Spot.inside else x ≠ Spot.visit ∧ x ≠ Spot.work
      stateW := fun _ => 1
      actW := fun _ _ => 1
      ways := fun _ _ => {(none, Spot.out)}
      aimLaw := fun _ _ _ => 0
      moveLaw := fun _ => 0
      robotMenu := fun _ => Finset.univ
      moveLawOf := fun _ _ => Meas.pure (1, Spot.out)
      rank := Spot.left }
  root := false
  above _ _ := false
  enter _ i x := if i then none else if x = Spot.visit ∨ x = Spot.work then
    some ⟨true, Meas.pure Spot.inside⟩ else none
  exit
    | [], _, _ => 0
    | jy :: _, i, x => if i ∧ x = Spot.out then Meas.pure jy.2.aim else 0
  aimOf _ _ _ _ _ _ := Meas.pure 1
  humans _ := 1
  rank
    | [] => 0
    | ix :: _ => ix.2.left
  par := m
  edgeV _ s := match s with
    | ⟨_, Spot.friend⟩ :: _ => v
    | ⟨_, Spot.office⟩ :: _ => w
    | _ => 1
  edgeVL _ := 1

variable {m : MetricPar} {v w : ℝ}

/-- after the ride the play goes on where it leads.

* `m`, `v`, `w`: the numbers of the example (implicit)
* `x`: the state where the lift was entered
* `up`: the rest of the chain

The result is the law of the hand-over. -/
theorem ride_out (x : Spot) (up : Sit Bool fun _ => Spot) :
    (ride m v w).hand (⟨true, Spot.out⟩ :: ⟨false, x⟩ :: up) =
      some (Meas.pure (⟨false, x.aim⟩ :: up)) := by
  simp [hand, exitStep, ride, Meas.map, Meas.pure]

/-- every play of the example ends, and the robot always has an action.

* `m`, `v`, `w`: the numbers of the example (implicit)

The result is `ChainHier.Ok`. -/
theorem ride_ok : (ride m v w).Ok where
  hand s μ hμ s' hs' := by
    match s with
    | [] => exact absurd hμ (by simp [hand])
    | ⟨false, x⟩ :: [] =>
      cases x <;> simp [hand, exitStep, ride] at hμ <;> subst hμ <;>
        obtain ⟨z, hz, rfl⟩ := exists_of_mem_support_map' hs' <;>
        obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hz) <;>
        simp [ride, Spot.left]
    | ⟨true, x⟩ :: [] => cases x <;> simp [hand, exitStep, ride] at hμ
    | ⟨false, x⟩ :: jy :: up =>
      cases x <;> simp [hand, exitStep, ride] at hμ <;> subst hμ <;>
        (obtain ⟨z, hz, rfl⟩ := exists_of_mem_support_map' hs'
         first
         | exact absurd hz (Finset.notMem_empty _)
         | (obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hz)
            simp [ride, Spot.left]))
    | ⟨true, x⟩ :: jy :: up =>
      cases x <;> simp [hand, exitStep, ride] at hμ <;> subst hμ <;>
        (obtain ⟨z, hz, rfl⟩ := exists_of_mem_support_map' hs'
         first
         | exact absurd hz (Finset.notMem_empty _)
         | (obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hz)
            cases jy.2 <;> simp [ride, Spot.left, Spot.aim]))
  way ix up hs h y hy := by
    obtain rfl := Finset.mem_singleton.1 hy
    obtain ⟨i, x⟩ := ix
    obtain ⟨h1, h2⟩ := hs
    cases i <;> cases x <;> simp [hand, atEdge, exitStep, ride] at h1 h2
    simp [ride, Spot.left]
  act ix up hs a ha k hk := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hk)
    obtain ⟨i, x⟩ := ix
    obtain ⟨h1, h2⟩ := hs
    cases i <;> cases x <;> simp [hand, atEdge, exitStep, ride] at h1 h2
    simp [ride, Spot.left]
  menu s hs := by
    cases s with
    | nil => exact absurd hs.2 (by simp [atEdge])
    | cons ix up => exact ⟨(), Finset.mem_univ _⟩

/-- **After the ride to the friend** the person has the possibilities of the friend's place.

* `m`, `v`, `w`: the numbers of the example (implicit)
* `p`: the behaviour of the robot, which has no choice

The result is the count at the end of the ride. -/
theorem ride_visit (p : Sit Bool (fun _ => Spot) → Unit → ℝ) :
    (ride m v w).V p () [⟨true, Spot.out⟩, ⟨false, Spot.visit⟩] = v := by
  rw [V_hand ride_ok p () (ride_out Spot.visit []), Meas.expect_pure]
  exact V_edge p () (by simp [hand, exitStep, ride, Spot.aim]) (by simp [atEdge, ride, Spot.aim])

/-- **After the ride to work** the person has the possibilities of the office.

* `m`, `v`, `w`: the numbers of the example (implicit)
* `p`: the behaviour of the robot, which has no choice

The result is the count at the end of the ride. -/
theorem ride_work (p : Sit Bool (fun _ => Spot) → Unit → ℝ) :
    (ride m v w).V p () [⟨true, Spot.out⟩, ⟨false, Spot.work⟩] = w := by
  rw [V_hand ride_ok p () (ride_out Spot.work []), Meas.expect_pure]
  exact V_edge p () (by simp [hand, exitStep, ride, Spot.aim]) (by simp [atEdge, ride, Spot.aim])

/-- **No ordinary hierarchy with one model of the ride gives these counts**, if the two places offer
different numbers of possibilities.

* `m`, `v`, `w`: the numbers of the example (implicit)
* `hvw`: the two counts differ
* `p`: the behaviour of the robot
* `N`: an ordinary hierarchy with the same situations
* `hN`: its laws
* `ht`: the end of the ride is an exit

The result: the counts of `N` are not those of the example. -/
theorem ride_not_open (hvw : v ≠ w) (p : Sit Bool (fun _ => Spot) → Unit → ℝ)
    {N : OpenHier Unit Unit Unit Bool fun _ => Spot} (hN : N.Ok)
    (ht : (N.base.model true).terminal Spot.out = true) :
    ¬ ∀ s, N.V p () s = (ride m v w).V p () s := fun h => by
  have h1 := h [⟨true, Spot.out⟩, ⟨false, Spot.visit⟩]
  have h2 := h [⟨true, Spot.out⟩, ⟨false, Spot.work⟩]
  rw [ride_visit] at h1
  rw [ride_work] at h2
  exact hvw (h1.symm.trans ((OpenHier.exit_forgets hN p ()
    (ix := (⟨true, Spot.out⟩ : Σ _ : Bool, Spot)) ht _ _ []).trans h2))

end ChainHier

end SafeAgents
