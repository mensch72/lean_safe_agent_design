import Trial.Power.WholeLowHier

/-!
# Trial: all data of one move occur, already with one model and one move

The rule of a long-term power (`WholeLow.HasRule`, `WholeLowHier.lean`) is a function of a present
power and of a law on pairs (wait, later value). This file shows that the hierarchies leave no
such data out: for every present power `p` and every law `lam` of a move there is a hierarchy with
one model and finitely many states, in which the start has the present power `p` and the data
`lam` (`exists_oneMove`). The later values are the continuation values at the edge.

So a long-term power determines its rule (`HasRule.rule_unique`), and an axiom on the rule is an
axiom on the long-term power: every instance of it can be read in models with one move
(`HasRule.exists_eq`).

The players do nothing in these models: they have no goals, and their numbers `ω_h` are free. The
robot has one action.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {D H A Ar : Type}

namespace WholeLow

open Classical in
/-- the landing that carries a pair (wait, later value): the wait stays, and the pair itself becomes
the state, so that each pair of the law has a landing of its own.

* `D`: the durations (implicit)
* `lam`: the law
* `m`: the pair

The result is the wait and the state; the start `none` for a pair outside the support, which does
not occur. -/
noncomputable def landingOf (lam : Meas ℝ (D × ℝ)) (m : D × ℝ) : D × Option lam.support :=
  (m.1, if h : m ∈ lam.support then some ⟨m, h⟩ else none)

/-- **The model of one move**: from the start `none` one move with the law `lam`, and every landing
is terminal. Nobody has a goal, all weights are 1, and the robot has the one action `ar`.

* `D`, `H`, `A`, `Ar`: as in `WayModel` (implicit)
* `ar`: the robot's action
* `lam`: the law of the wait and the later value

The result is a model with finitely many states. -/
noncomputable def oneMoveModel (ar : Ar) (lam : Meas ℝ (D × ℝ)) :
    WayModel ℝ D H A Ar (Option lam.support) where
  terminal x := x.isSome
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := Meas.map (landingOf lam) lam
  robotMenu _ := {ar}
  moveLawOf _ _ := Meas.map (landingOf lam) lam
  rank x := if x.isSome then 0 else 1

/-- **The hierarchy of one move**: its only model is `oneMoveModel`.

* `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `ω`: the numbers of humans that the players stand for
* `ar`: the robot's action
* `lam`: the law of the wait and the later value

The result is a hierarchy with one node. -/
noncomputable def oneMoveHier (ω : H → ℝ) (ar : Ar) (lam : Meas ℝ (D × ℝ)) :
    Hierarchy ℝ D H A Ar Unit (fun _ => Option lam.support) where
  model _ := oneMoveModel ar lam
  humans := ω
  root := ()
  parent _ := ()
  depth _ := 0
  enter _ _ := none
  exit _ e := Meas.pure e
  rank s := (s.map fun ix => if ix.2.isSome then 1 else 2).sum

/-- the start of the hierarchy of one move.

* `D`: the durations (implicit)
* `lam`: the law of the wait and the later value

The result is a situation. -/
def oneMoveStart (lam : Meas ℝ (D × ℝ)) : Sit Unit (fun _ => Option lam.support) := [⟨(), none⟩]

/-- the continuation value at the edge of the hierarchy of one move: a landing has the later value
that it carries.

* `D`: the durations (implicit)
* `lam`: the law of the wait and the later value
* the last argument: the situation

The result is a real; 0 at chains that do not matter. -/
def oneMoveEdge (lam : Meas ℝ (D × ℝ)) : Sit Unit (fun _ => Option lam.support) → ℝ
  | ⟨_, some m⟩ :: _ => m.1.2
  | _ => 0

/-- a landing of the law is a state that is not the start.

* `D`: the durations (implicit)
* `lam`: the law (implicit)
* `m`: the pair (implicit)
* `h`: it is in the support

The result is `landingOf lam m = (m.1, some ⟨m, h⟩)`. -/
theorem landingOf_of_mem {lam : Meas ℝ (D × ℝ)} {m : D × ℝ} (h : m ∈ lam.support) :
    landingOf lam m = (m.1, some ⟨m, h⟩) := by
  rw [landingOf, dite_eq_left h]

/-- **The hierarchy of one move is timed**: rank laws, sound data, no negative wait.

* `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `ω`: the numbers of humans (implicit)
* `hω`: they are positive
* `ar`: the robot's action
* `lam`: the law (implicit)
* `h`: it is the law of a move

The result is `Hierarchy.Timed` of `oneMoveHier ω ar lam`. -/
theorem oneMove_timed [Zero D] [LE D] {ω : H → ℝ} (hω : ∀ h, 0 < ω h) (ar : Ar)
    {lam : Meas ℝ (D × ℝ)} (h : IsMoveLaw lam) :
    (oneMoveHier ω ar lam : Hierarchy ℝ D H A Ar Unit _).Timed := by
  have hland : ∀ n ∈ (Meas.map (landingOf lam) lam).support, 0 ≤ n.1 ∧ n.2.isSome := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := exists_of_mem_support_map hn
    rw [landingOf_of_mem hm]
    exact ⟨h.wait_nonneg m hm, rfl⟩
  have hp : Meas.IsProb (Meas.map (landingOf lam) lam) := h.prob.map _
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, hω, ?_, ?_⟩, ?_, ?_⟩
  · -- a hand-over is an exit from a longer chain: one state fewer
    rintro (_ | ⟨⟨i, x⟩, up⟩) μ hμ s' hs'
    · cases hμ
    · cases x with
      | none => cases hμ
      | some m =>
        cases up with
        | nil => cases hμ
        | cons iy up =>
          have e : μ = Meas.map (fun x' => (⟨(), x'⟩ : Σ _ : Unit, Option lam.support) :: up)
              (Meas.pure (some m)) := (Option.some.inj hμ).symm
          rw [e, map_pure] at hs'
          rw [eq_of_mem_support_pure hs']
          simp only [oneMoveHier, List.map_cons, List.sum_cons, Option.isSome_some, ite_true]
          split <;> omega
  · intro i x up _ _ h' y hy
    exact absurd hy (Finset.notMem_empty y)
  · intro i x _ h' y hy
    exact absurd hy (Finset.notMem_empty y)
  · intro i
    exact ⟨fun _ => one_pos, fun _ _ => one_pos,
      fun _ _ _ => ⟨fun _ => le_rfl, by
        rw [show (oneMoveHier ω ar lam : Hierarchy ℝ D H A Ar Unit _).model i =
          oneMoveModel ar lam from rfl]
        simp [oneMoveModel, Meas.mass]⟩,
      fun _ _ => hp, fun _ _ => Finset.singleton_nonempty ar, fun _ _ _ _ => hp⟩
  · intro i x cμ hcμ
    cases hcμ
  · intro c e _
    exact Meas.isProb_pure e
  · intro i x up _ hx m hm
    have h2 := (hland m hm).2
    have h1 : x.isSome = false := hx
    simp only [oneMoveHier, List.map_cons, List.sum_cons, h1, h2, ite_true]
    simp
  · intro i x _ m hm
    exact (hland m hm).1

/-- **The data of the one move are the given law**: whatever has the continuation values at the edge
gives the start the data `lam`.

* `D`, `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `[Zero D]`: the wait 0 of a hand-over
* `ω`: the numbers of humans
* `ar`: the robot's action
* `lam`: the law
* `v`: the value of each situation
* `hv`: at the edge it is `oneMoveEdge lam`

The result is `nextData v (oneMoveStart lam) = lam`. -/
theorem oneMove_data [Zero D] (ω : H → ℝ) (ar : Ar) (lam : Meas ℝ (D × ℝ))
    (v : Sit Unit (fun _ => Option lam.support) → ℝ)
    (hv : ∀ s, (oneMoveHier ω ar lam : Hierarchy ℝ D H A Ar Unit _).IsEdge s →
      v s = oneMoveEdge lam s) :
    (oneMoveHier ω ar lam : Hierarchy ℝ D H A Ar Unit _).nextData v (oneMoveStart lam) = lam := by
  rw [Hierarchy.nextData, oneMoveStart, Hierarchy.nextLaw_move _ rfl, Meas.map_map]
  show Meas.map _ (Meas.map (landingOf lam) lam) = lam
  rw [Meas.map_map]
  refine (map_congr (g := id) fun m hm => ?_).trans Finsupp.mapDomain_id
  simp only [Function.comp, landingOf_of_mem hm, id]
  rw [hv _ ⟨rfl, rfl⟩]
  rfl

/-- **All data of one move occur**: for every law of a move there is a timed hierarchy with one
node, finitely many states and given numbers of humans, a situation off the edge, and continuation
values, such that the data of the next step there are that law.

* `D`, `H`, `A`, `Ar`: as in `Hierarchy`
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `[Nonempty Ar]`: the robot has an action
* `ω`: the numbers of humans
* `hω`: they are positive
* `lam`: the law
* `h`: it is the law of a move

The result is those states, the hierarchy, the situation and the continuation values. -/
theorem exists_oneMove (D H A Ar : Type) [Zero D] [LE D] [Nonempty Ar] (ω : H → ℝ)
    (hω : ∀ h, 0 < ω h) (lam : Meas ℝ (D × ℝ)) (h : IsMoveLaw lam) :
    ∃ (St : Unit → Type) (_ : ∀ i, Finite (St i)) (Hy : Hierarchy ℝ D H A Ar Unit St)
      (s : Sit Unit St) (Lbar : Sit Unit St → ℝ), Hy.Timed ∧ Hy.humans = ω ∧ ¬ Hy.IsEdge s ∧
        ∀ v : Sit Unit St → ℝ, (∀ s', Hy.IsEdge s' → v s' = Lbar s') → Hy.nextData v s = lam := by
  obtain ⟨ar⟩ := ‹Nonempty Ar›
  refine ⟨_, fun _ => inferInstance, oneMoveHier ω ar lam, oneMoveStart lam, oneMoveEdge lam,
    oneMove_timed hω ar h, rfl, fun he => ?_, oneMove_data ω ar lam⟩
  exact Bool.false_ne_true he.2

/-! ### A long-term power determines its rule -/

/-- **Every value of the rule is a value of the long-term power** in a hierarchy with one move.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `[Nonempty Ar]`: the robot has an action
* `L`: the long-term power (implicit)
* `R`: the rule (implicit)
* `hL`: `L` has the rule `R`
* `p`: the present power
* `lam`: the law
* `h`: it is the law of a move

The result is a timed hierarchy with one node, continuation values and a situation at which `L`,
for the constant present power `p`, is `R p lam`; the hierarchy, the situation and the
continuation values depend on `lam` only. -/
theorem HasRule.exists_eq [Zero D] [LE D] [Nonempty Ar] {L : HierLong D H A Ar} {R : MoveRule D}
    (hL : HasRule L R) (lam : Meas ℝ (D × ℝ)) (h : IsMoveLaw lam) :
    ∃ (St : Unit → Type) (Hy : Hierarchy ℝ D H A Ar Unit St) (s : Sit Unit St)
      (Lbar : Sit Unit St → ℝ), Hy.Timed ∧ ∀ p : ℝ, L Unit St Hy (fun _ => p) Lbar s = R p lam := by
  obtain ⟨St, _, Hy, s, Lbar, hT, _, hs, hv⟩ :=
    exists_oneMove D H A Ar (fun _ => 1) (fun _ => one_pos) lam h
  refine ⟨St, Hy, s, Lbar, hT, fun p => ?_⟩
  rw [hL.step Unit St Hy hT _ Lbar s hs, hv _ fun s' hs' => hL.edge Unit St Hy hT _ Lbar s' hs']

/-- **The rule is determined by the long-term power**: two rules of one long-term power agree at
every present power and every law of a move.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `[Nonempty Ar]`: the robot has an action
* `L`: the long-term power (implicit)
* `R`, `R'`: the two rules (implicit)
* `h`, `h'`: both are rules of `L`
* `p`: the present power
* `lam`: the law
* `hlam`: it is the law of a move

The result is `R p lam = R' p lam`. -/
theorem HasRule.rule_unique [Zero D] [LE D] [Nonempty Ar] {L : HierLong D H A Ar}
    {R R' : MoveRule D} (h : HasRule L R) (h' : HasRule L R') (p : ℝ) (lam : Meas ℝ (D × ℝ))
    (hlam : IsMoveLaw lam) : R p lam = R' p lam := by
  obtain ⟨St, _, Hy, s, Lbar, hT, _, hs, hv⟩ :=
    exists_oneMove D H A Ar (fun _ => 1) (fun _ => one_pos) lam hlam
  have e := h.step Unit St Hy hT (fun _ => p) Lbar s hs
  rw [h'.step Unit St Hy hT (fun _ => p) Lbar s hs,
    hv _ fun s' hs' => h.edge Unit St Hy hT _ Lbar s' hs'] at e
  exact e.symm

/-- a long-term power has each rule that agrees with one of its rules on the laws of moves.

* `D`, `H`, `A`, `Ar`: as in `HierLong` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `h0`: the wait 0 is not negative
* `L`: the long-term power (implicit)
* `R`, `R'`: the two rules (implicit)
* `h`: `R` is a rule of `L`
* `e`: the two rules agree on the laws of moves

The result is `HasRule L R'`. -/
theorem HasRule.congr [Zero D] [LE D] (h0 : (0 : D) ≤ 0) {L : HierLong D H A Ar}
    {R R' : MoveRule D} (h : HasRule L R)
    (e : ∀ (p : ℝ) (lam : Meas ℝ (D × ℝ)), IsMoveLaw lam → R p lam = R' p lam) :
    HasRule L R' :=
  ⟨h.edge, fun ι St Hy hT pow Lbar s hs => by
    rw [h.step ι St Hy hT pow Lbar s hs, e _ _ (hT.isMoveLaw_nextData h0 _ hs)]⟩

end WholeLow

end SafeAgents
