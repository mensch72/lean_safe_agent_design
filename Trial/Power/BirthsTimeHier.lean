import Trial.Power.BirthsTimeVerdicts
import Trial.Power.WholeLowReal

/-!
# Trial: births and deaths over time, on hierarchies

`Hierarchy.flow` makes a course of events of every timed hierarchy, so the axioms that hold in
`BirthsTime.lean` hold on hierarchies. This file shows the converse direction, for the axioms that
fail: **every course of events occurs in a hierarchy** with one node, whose states are the
situations, for any players and any positive numbers of humans (`exists_hier`). At the situation
`[s]`, the chain with the one state `s`, every rule of counting of the table has the value that it
has at `s` in the course of events. So the counterexamples of `BirthsTimeVerdicts.lean`, which are
statements about such values, occur in hierarchies, **with the powers and the lives as given data**:
nobody has a goal in the model built here, so nothing is said about whether powers that are computed
from goals take these values.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {S H A Ar : Type}

open Classical in
/-- the model whose moves are a course of events. Nobody has a goal, all weights are 1, and the
robot has the one action `ar`.

* `S`, `H`, `A`, `Ar`: the situations, the players and the actions (implicit)
* `F`: the course of events
* `ar`: the robot's action

The result is a model with the states `S`. -/
noncomputable def flowModel (F : Flow S) (ar : Ar) : WayModel ℝ ℝ H A Ar S where
  terminal x := decide (F.edge x)
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw := F.next
  robotMenu _ := {ar}
  moveLawOf x _ := F.next x
  rank := F.rank

/-- the hierarchy whose only model is `flowModel`.

* `S`, `H`, `A`, `Ar`: as in `flowModel` (implicit)
* `F`: the course of events
* `ω`: the numbers of humans that the players stand for
* `ar`: the robot's action

The result is a hierarchy with one node. -/
noncomputable def flowHier (F : Flow S) (ω : H → ℝ) (ar : Ar) :
    Hierarchy ℝ ℝ H A Ar Unit (fun _ => S) where
  model _ := flowModel F ar
  humans := ω
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank s := (s.map fun ix => F.rank ix.2 + 1).sum

/-- the hierarchy of a course of events is timed.

* `S`, `H`, `A`, `Ar`: the situations, the players, the actions, the robot's actions (implicit)
* `F`, `ω`, `ar`: as in `flowHier`
* `hω`: the numbers of humans are positive

The result is `Timed`. -/
theorem flowHier_timed (F : Flow S) {ω : H → ℝ} (hω : ∀ h, 0 < ω h) (ar : Ar) :
    (flowHier F ω ar : Hierarchy ℝ ℝ H A Ar Unit _).Timed := by
  classical
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, hω, ?_, ?_⟩, ?_, ?_⟩
  · rintro (_ | ⟨⟨i, x⟩, up⟩) μ hμ s' hs'
    · cases hμ
    · rw [Hierarchy.hand_cons] at hμ
      split_ifs at hμ with hx
      · cases up with
        | nil => cases hμ
        | cons iy up =>
          have e : μ = Meas.map (fun x' => (⟨(), x'⟩ : Σ _ : Unit, S) :: up) (Meas.pure x) :=
            (Option.some.inj hμ).symm
          rw [e, map_pure] at hs'
          rw [eq_of_mem_support_pure hs']
          simp only [flowHier, List.map_cons, List.sum_cons]
          omega
      · cases hμ
  · intro i x up _ _ h' y hy
    exact absurd hy (Finset.notMem_empty y)
  · intro i x _ h' y hy
    exact absurd hy (Finset.notMem_empty y)
  · intro i
    exact ⟨fun _ => one_pos, fun _ _ => one_pos,
      fun _ _ _ => ⟨fun _ => le_rfl, by
        rw [show (flowHier F ω ar : Hierarchy ℝ ℝ H A Ar Unit _).model i = flowModel F ar from rfl]
        simp [flowModel, Meas.mass]⟩,
      fun x hx => F.prob x (of_decide_eq_false hx), fun _ _ => Finset.singleton_nonempty ar,
      fun x hx _ _ => F.prob x (of_decide_eq_false hx)⟩
  · intro i x cμ hcμ
    cases hcμ
  · intro c e _
    exact Meas.isProb_pure e
  · intro i x up _ hx m hm
    have h := F.lower x (of_decide_eq_false hx) m hm
    simp only [flowHier, List.map_cons, List.sum_cons]
    omega
  · intro i x hx m hm
    exact F.wait_nonneg x (of_decide_eq_false hx) m hm

/-- at a chain with one state there is no hand-over, and the edge is that of the course of events.

* `S`, `H`, `A`, `Ar`: the situations, the players, the actions, the robot's actions (implicit)
* `F`, `ω`, `ar`: as in `flowHier`
* `x`: the state

The result is the conjunction. -/
theorem flowHier_one (F : Flow S) (ω : H → ℝ) (ar : Ar) (x : S) :
    (flowHier F ω ar : Hierarchy ℝ ℝ H A Ar Unit _).hand [⟨(), x⟩] = none ∧
    ((flowHier F ω ar : Hierarchy ℝ ℝ H A Ar Unit _).IsEdge [⟨(), x⟩] ↔ F.edge x) := by
  classical
  have h : (flowHier F ω ar : Hierarchy ℝ ℝ H A Ar Unit _).hand [⟨(), x⟩] = none := by
    rw [Hierarchy.hand_cons]
    split_ifs <;> rfl
  exact ⟨h, fun h' => of_decide_eq_true h'.2, fun h' => ⟨h, decide_eq_true h'⟩⟩

/-- **The recursion on the hierarchy is that on the course of events.**

* `S`, `H`, `A`, `Ar`: the situations, the players, the actions, the robot's actions (implicit)
* `F`, `ω`, `ar`: as in `flowHier`
* `hω`: the numbers of humans are positive
* `p`, `y`: the parameters, and the present powerlessness on the chains
* `s`: the state

The result is the equality of long-term powerlessness at the chain `[s]` and at `s`. -/
theorem longLow_flowHier (F : Flow S) {ω : H → ℝ} (hω : ∀ h, 0 < ω h) (ar : Ar) (p : LongPar)
    (y : Sit Unit (fun _ => S) → ℝ) (s : S) :
    longLow ((flowHier F ω ar : Hierarchy ℝ ℝ H A Ar Unit _).flow (flowHier_timed F hω ar)) p y
      [⟨(), s⟩] = longLow F p (fun u => y [⟨(), u⟩]) s := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    obtain ⟨h1, h2⟩ := flowHier_one (H := H) (A := A) F ω ar s
    by_cases hs : F.edge s
    · rw [longLow_edge (h2.2 hs), longLow_edge hs]
    · rw [longLow_step (fun h => hs (h2.1 h)), longLow_step hs]
      show Meas.expect ((flowHier F ω ar : Hierarchy ℝ ℝ H A Ar Unit _).nextLaw _) _ = _
      rw [Hierarchy.nextLaw_move _ h1, Meas.expect_map]
      refine Meas.expect_congr fun a ha => ?_
      have h3 := ih _ (hn ▸ F.lower s hs a ha) a.2 rfl
      exact congrArg
        (fun v => p.κ * (1 - expFactor p.r a.1) * y [⟨(), s⟩] + expFactor p.r a.1 * v) h3

/-- the state of a chain: that of its finest model, and `s₀` for the empty chain.

* `S`: the situations (implicit)
* `s₀`: a state
* the last argument: the chain

The result is a state. -/
def headOf (s₀ : S) : Sit Unit (fun _ => S) → S
  | [] => s₀
  | ix :: _ => ix.2

/-- a life in a course of events, read on the chains of the hierarchy.

* `S`: the situations (implicit)
* `s₀`: a state, for the empty chain
* `l`: the life

The result is a life on the chains. -/
def onChains (s₀ : S) (l : Life S) : Life (Sit Unit fun _ => S) :=
  ⟨fun c => l.power (headOf s₀ c), fun c => l.alive (headOf s₀ c)⟩

/-- **Every course of events occurs in a hierarchy**: for any players and positive numbers of
humans there is a timed hierarchy with one node in which each of the four rules of counting has, at
the chains with one state, the values that it has in the course of events.

* `S`, `H`, `A`, `Ar`: the situations, the players and the actions (implicit)
* `[Nonempty Ar]`: the robot has an action
* `F`: the course of events
* `ω`, `hω`: the numbers of humans, which are positive
* `s₀`: a situation

The result is that hierarchy with the equality of the two families of values. -/
theorem exists_hier [Nonempty Ar] (F : Flow S) (ω : H → ℝ) (hω : ∀ h, 0 < ω h) (s₀ : S) :
    ∃ (Hy : Hierarchy ℝ ℝ H A Ar Unit (fun _ => S)) (hT : Hy.Timed), Hy.humans = ω ∧
      ∀ (p : LongPar) (w : CountRule),
        w = countAll ∨ w = countEver ∨ w = countThere ∨ w = countNow →
        ∀ (m : Population (Life S)) (s u : S),
          lowFrom (Hy.flow hT) p w (m.map fun q => (q.1, onChains s₀ q.2)) [⟨(), s⟩] [⟨(), u⟩] =
            lowFrom F p w m s u := by
  classical
  obtain ⟨ar⟩ := ‹Nonempty Ar›
  refine ⟨flowHier F ω ar, flowHier_timed F hω ar, rfl, fun p w hw m s u => ?_⟩
  have h : ∀ (l : Life S) (v : S), w _ (onChains s₀ l) [⟨(), s⟩] [⟨(), v⟩] ↔ w S l s v := by
    intro l v
    rcases hw with rfl | rfl | rfl | rfl
    · exact Iff.rfl
    · exact ⟨fun ⟨c, hc⟩ => ⟨headOf s₀ c, hc⟩, fun ⟨x, hx⟩ => ⟨[⟨(), x⟩], hx⟩⟩
    · exact Iff.rfl
    · exact Iff.rfl
  refine (longLow_flowHier F hω ar p _ u).trans ?_
  refine congrArg (fun y => longLow F p y u) (funext fun v => congrArg (· ^ (p.η / p.ξ)) ?_)
  rw [counted, counted, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => ?_)
  show (if w _ (onChains s₀ q.2) [⟨(), s⟩] [⟨(), v⟩] then q.1 * lowOf p.ξ (q.2.power v) else 0) = _
  by_cases h' : w S q.2 s v
  · rw [ite_eq_left h', ite_eq_left ((h q.2 v).2 h')]
  · rw [ite_eq_right h', ite_eq_right fun h'' => h' ((h q.2 v).1 h'')]

end Births

end SafeAgents
