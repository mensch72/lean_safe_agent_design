import Trial.Models.ReorderPerm

/-!
# Trial: the capability of a goal under reorderings of hidden sub-moves (plan task 4.4)

The library's linear metrics for goals are GAC (reach goals) and the sequence capability
(waypoint-sequence goals); `EventGameForm.capability` is the capability of either goal type under
an aiming map.  GAC is treated in `Trial/Models/ReorderMetrics.lean`.  Here the sequence capability
is read leg by leg as a linear metric that reads the model at its waypoints only
(`EventGameForm.seqFrom_eq_waypointValue`), and the capability of every goal is shown to be the
same in two models related by a reordering (`PlayedForm.IsModelReordering.capability_eq`), in
particular in two orders of the hidden moves of simultaneous events
(`GroupEvents.capability_eq`).

A sequence goal changes the policy at every waypoint, so its legs are compared from the waypoint
states: the set `W` from which the models are compared must contain the next waypoints of its
states under the policy of every leg (`EventGameForm.WaypointClosed`).

No invariance is claimed for responsibility (plan 4.4; ruling 53).
-/

namespace SafeAgents

variable {S : GameSig} {X K V : Type}

namespace EventGameForm

/-! ### The part of a linear metric that reads the next waypoint -/

/-- a linear metric without continuation is its value for no contribution plus the expectation of
the contribution at the next waypoint

* `S`, `X`, `K`, `V`: the signature, the states, the scalars and the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the event game form
* `hG`: every move lowers the rank
* `w`: the weight of each move
* `σ`: the state policy
* `hσ`: it charges only actions of the menus
* `r`: the contribution of a waypoint, by its state
* `cont`: the continuation value at terminal states
* `x`: the state

The result is `V_{r, cont}(x) = V_{0, cont}(x) + (G.nextWaypointAt w σ x).expect r`. -/
theorem waypointValue_eq_add [Semiring K] [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K) (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (r cont : X → V) (x : X) :
    G.waypointValue w σ r (fun _ => 0) cont x
      = G.waypointValue w σ (fun _ => 0) (fun _ => 0) cont x
        + (G.nextWaypointAt w σ x).expect r := by
  rw [G.expect_nextWaypointAt hG w σ hσ]
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [G.waypointValue_eq hG w σ hσ r, G.waypointValue_eq hG w σ hσ (fun _ => 0),
      G.waypointValue_eq hG w σ hσ r (fun _ => 0) (fun _ => 0)]
    simp only [zero_smul, add_zero, ite_self, zero_add]
    rw [add_assoc, ← FinDist.expect_add_fun]
    congr 1
    rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
    apply Meas.expect_congr
    intro m hm
    have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
    have hlt := hG m hmove.2.1
    rw [hmove.1, hN] at hlt
    split_ifs
    · simp
    · exact ih _ hlt _ rfl

/-! ### The sequence capability, leg by leg -/

section Seq

variable [Semiring K]

/-- the capability of the rest of a waypoint sequence when `j` cells are passed: the solution of
the library's system on pairs (state, number of cells passed), at `(x, j)`

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `w`: the weight of each move
* `legs`: the legs of the sequence goal: the policy in force and the cell, in order
* `cont`: the continuation value: `cont x j` at a terminal state `x` when `j` cells are passed
* `j`: the number of cells passed
* `x`: the state

The result is a scalar; at `j = 0` it is `G.seqCap w legs cont x`. -/
noncomputable def seqFrom (G : EventGameForm S X K) (w : Move S X → K) (legs : List (Leg S X K))
    (cont : X → ℕ → K) (j : ℕ) (x : X) : K :=
  linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst legs.length cont)
    (G.seqKernel w legs).toKern (x, j)

variable (G : EventGameForm S X K)

/-- the defining equation of the capability of the rest of a sequence

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `hG`: every move lowers the rank
* `w`: the weight of each move
* `legs`, `hlegs`: the legs, whose policies charge only actions of the menus
* `cont`: the continuation value
* `j`, `x`: the number of cells passed and the state

The result is the constant of the system plus the expectation under its kernel. -/
theorem seqFrom_eq (hG : G.RankLaw) (w : Move S X → K) (legs : List (Leg S X K))
    (hlegs : ∀ l ∈ legs, l.1.OnMenu G) (cont : X → ℕ → K) (j : ℕ) (x : X) :
    G.seqFrom w legs cont j x = G.seqConst legs.length cont (x, j)
      + (G.seqKernel w legs (x, j)).expect fun s => G.seqFrom w legs cont s.2 s.1 := by
  unfold seqFrom
  rw [G.seqSolve_eq hG w legs hlegs cont (x, j), FinDist.expect_toFinsupp]

/-- a finished sequence has the capability 1

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `hG`: every move lowers the rank
* `w`: the weight of each move
* `legs`, `hlegs`: the legs, whose policies charge only actions of the menus
* `cont`: the continuation value
* `j`, `hj`: a number of cells passed that is at least the number of legs
* `x`: the state

The result is `G.seqFrom w legs cont j x = 1`. -/
theorem seqFrom_of_length_le (hG : G.RankLaw) (w : Move S X → K) (legs : List (Leg S X K))
    (hlegs : ∀ l ∈ legs, l.1.OnMenu G) (cont : X → ℕ → K) {j : ℕ} (hj : legs.length ≤ j) (x : X) :
    G.seqFrom w legs cont j x = 1 := by
  rw [G.seqFrom_eq hG w legs hlegs]
  simp [seqConst, seqKernel, hj]

/-- **each leg of a waypoint sequence is a linear metric that reads the model at its waypoints
only**: the next waypoint contributes the capability of the rest of the sequence if it lies in the
cell of the leg, and 0 otherwise

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `G`: the event game form
* `hG`: every move lowers the rank
* `w`: the weight of each move
* `legs`, `hlegs`: the legs, whose policies charge only actions of the menus
* `cont`: the continuation value
* `j`, `l`, `hl`: the number of cells passed and the leg in force
* `x`: the state

The result is the equality of `G.seqFrom w legs cont j x` with that metric. -/
theorem seqFrom_eq_waypointValue (hG : G.RankLaw) (w : Move S X → K) (legs : List (Leg S X K))
    (hlegs : ∀ l ∈ legs, l.1.OnMenu G) (cont : X → ℕ → K) {j : ℕ} {l : Leg S X K}
    (hl : legs[j]? = some l) (x : X) :
    G.seqFrom w legs cont j x
      = G.waypointValue w l.1 (fun z => if l.2 z then G.seqFrom w legs cont (j + 1) z else 0)
          (fun _ => 0) (fun y => cont y j) x := by
  have hj : j < legs.length := (List.getElem?_eq_some_iff.1 hl).1
  have hσ := hlegs l (List.mem_of_getElem? hl)
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    rw [G.seqFrom_eq hG w legs hlegs, G.waypointValue_eq hG w l.1 hσ]
    congr 1
    · simp [seqConst, hj]
    · simp only [seqKernel, hl, FinDist.expect_map, FinDist.expect_reweight]
      rw [← FinDist.expect_toFinsupp, ← FinDist.expect_toFinsupp]
      apply Meas.expect_congr
      intro m hm
      have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
      have hlt := hG m hmove.2.1
      rw [hmove.1, hN] at hlt
      cases hwp : G.wp m.e m.y with
      | true => cases hc : l.2 m.dst <;> simp
      | false => simpa using ih _ hlt _ rfl

end Seq

end EventGameForm

/-! ### Invariance of the capabilities of goals -/

namespace PlayedForm

variable [CommSemiring K] {W : X → Prop} {G G' : EventGameForm S X K} {w w' : Move S X → K}

/-- **the sequence capability depends on the model only through the next-waypoint kernels and the
terminal values of its legs**: two models that agree on these have the same sequence capability

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `G`, `G'`, `w`, `w'`: the two models with their weights
* `hG`, `hG'`: the rank laws
* `legs`, `legs'`, `hlegs`, `hlegs'`: the legs in the two models, on the menus
* `h`: leg by leg the cells are the same; on `W` the values without contributions, for every
  continuation value, and the next-waypoint kernels agree; and `W` contains the next waypoints of
  its states
* `cont`: the continuation value
* `x`, `hx`: a state of `W`

The result is that the sequence capabilities at `x` agree. -/
theorem _root_.SafeAgents.EventGameForm.seqCap_congr (hG : G.RankLaw) (hG' : G'.RankLaw)
    {legs legs' : List (EventGameForm.Leg S X K)} (hlegs : ∀ l ∈ legs, l.1.OnMenu G)
    (hlegs' : ∀ l ∈ legs', l.1.OnMenu G')
    (h : List.Forall₂ (fun l l' => l.2 = l'.2 ∧
      (∀ cont x, W x → G.waypointValue w l.1 (fun _ => (0 : K)) (fun _ => 0) cont x
        = G'.waypointValue w' l'.1 (fun _ => 0) (fun _ => 0) cont x) ∧
      (∀ x, W x → G.nextWaypointAt w l.1 x = G'.nextWaypointAt w' l'.1 x) ∧
      G.WaypointClosed w l.1 W) legs legs') (cont : X → ℕ → K) {x : X} (hx : W x) :
    G.seqCap w legs cont x = G'.seqCap w' legs' cont x := by
  have hlen := h.length_eq
  suffices H : ∀ n j, legs.length ≤ j + n → ∀ x, W x →
      G.seqFrom w legs cont j x = G'.seqFrom w' legs' cont j x from
    H legs.length 0 (by omega) x hx
  intro n
  induction n with
  | zero =>
    intro j hj x _
    rw [G.seqFrom_of_length_le hG w legs hlegs cont (by omega),
      G'.seqFrom_of_length_le hG' w' legs' hlegs' cont (by omega)]
  | succ n ih =>
    intro j hj x hx
    by_cases hlt : j < legs.length
    · have hlt' : j < legs'.length := hlen ▸ hlt
      obtain ⟨hcell, hval, hker, hcl⟩ := h.get hlt hlt'
      have hl : legs[j]? = some legs[j] := List.getElem?_eq_getElem hlt
      have hl' : legs'[j]? = some legs'[j] := List.getElem?_eq_getElem hlt'
      rw [G.seqFrom_eq_waypointValue hG w legs hlegs cont hl,
        G'.seqFrom_eq_waypointValue hG' w' legs' hlegs' cont hl',
        G.waypointValue_eq_add hG w _ (hlegs _ (List.getElem_mem hlt)),
        G'.waypointValue_eq_add hG' w' _ (hlegs' _ (List.getElem_mem hlt'))]
      simp only [List.get_eq_getElem] at hval hker hcell hcl
      rw [hval _ x hx, ← hker x hx]
      congr 1
      apply Meas.expect_congr
      intro z hz
      rw [hcell, ih (j + 1) (by omega) z (hcl x hx z hz)]
    · rw [G.seqFrom_of_length_le hG w legs hlegs cont (by omega),
        G'.seqFrom_of_length_le hG' w' legs' hlegs' cont (by omega)]

/-- **invariance of the sequence capability under reorderings of hidden sub-moves**

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `G`, `G'`, `w`, `w'`: the two models with their weights
* `hG`, `hG'`: the rank laws
* `legs`, `legs'`, `hlegs`, `hlegs'`: the legs in the two models, on the menus
* `h`: leg by leg the cells are the same, the second model with the policy of the leg is a
  reordering of the first, and `W` contains the next waypoints of its states
* `cont`: the continuation value
* `x`, `hx`: a state of `W`

The result is that the sequence capabilities at `x` agree. -/
theorem seqCap_eq (hG : G.RankLaw) (hG' : G'.RankLaw)
    {legs legs' : List (EventGameForm.Leg S X K)} (hlegs : ∀ l ∈ legs, l.1.OnMenu G)
    (hlegs' : ∀ l ∈ legs', l.1.OnMenu G')
    (h : List.Forall₂ (fun l l' => l.2 = l'.2 ∧ IsReordering W ⟨G, l.1, w⟩ ⟨G', l'.1, w'⟩ ∧
      G.WaypointClosed w l.1 W) legs legs') (cont : X → ℕ → K) {x : X} (hx : W x) :
    G.seqCap w legs cont x = G'.seqCap w' legs' cont x :=
  EventGameForm.seqCap_congr hG hG' hlegs hlegs' (h.imp fun _ _ ⟨hcell, hre, hcl⟩ =>
    ⟨hcell, fun cont _ hx => hre.waypointValue_eq _ _ cont hx,
      fun _ hx => hre.nextWaypointAt_eq hx, hcl⟩) cont hx

/-- **invariance of the capability of a goal, of either type, under reorderings of hidden
sub-moves**: for every aiming map on the menus, two models related by a reordering give the same
capability of every goal

* `S`, `X`, `K`: the signature, the states and the scalars
* `[CommSemiring K]`: weights commute
* `W`: the states from which the models are compared
* `G`, `G'`, `w`, `w'`: the two models with their weights
* `h`: the second model is a reordering of the first
* `hG`, `hG'`: the rank laws
* `aim`, `haim`: the aiming map, whose profiles charge only actions of the menus
* `hW`: `W` contains the next waypoints of its states, whatever cell is aimed at (read for
  sequence goals only)
* `cont`: the continuation value at terminal states
* `goal`: the meaning of the goal
* `x`, `hx`: a state of `W`

The result is that the capabilities of `goal` at `x` agree. -/
theorem IsModelReordering.capability_eq (h : IsModelReordering W (G, w) (G', w'))
    (hG : G.RankLaw) (hG' : G'.RankLaw) {aim : AimPolicy S X K} (haim : ∀ c, (aim c).OnMenu)
    (hW : ∀ c, G.WaypointClosed w (G.lift (aim c)) W) (cont : X → K) (goal : Meaning X) {x : X}
    (hx : W x) : G.capability w aim cont goal x = G'.capability w' aim cont goal x := by
  cases goal with
  | reach g => exact (h.isReordering (haim g)).gac_eq g cont hx
  | waypoints cells =>
    refine seqCap_eq hG hG' ?_ ?_ ?_ _ hx
    · intro l hl
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hl
      exact fun e _ a ha => haim c e _ a ha
    · intro l hl
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hl
      exact fun e _ a ha => haim c e _ a ha
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun c _ => ⟨rfl, h.isReordering (haim c), hW c⟩

end PlayedForm

/-- **the capability of a goal, of either type, does not depend on the order in which the hidden
moves of simultaneous events are written down**, for every aiming map on the menus

* `S`, `X`, `R`, `K`: the signature, the states between events, the records and the scalars
* `[CommSemiring K]`: weights commute
* `M`: the model without the orders
* `ord`, `ord'`: the two orders
* `h`: the laws of the first order
* `δ`, `hδ`: a weight function on laws of waiting times, 1 for no wait
* `hp`: at every state the second order is a permutation of the first
* `aim`, `haim`: the aiming map, whose profiles charge only actions of the menus
* `cont`: the continuation value at terminal states
* `goal`: the meaning of the goal
* `z`: the state

The result is that the capabilities of `goal` at `z` agree. -/
theorem GroupEvents.capability_eq [CommSemiring K] {R : Type} {M : GroupEvents S X R K}
    {ord ord' : X → List S.E} (h : M.Law ord) {δ : WaitLaw K → K} (hδ : δ WaitLaw.none = 1)
    (hp : ∀ x, (ord x).Perm (ord' x)) {aim : AimPolicy S (X × (S.E → Option R)) K}
    (haim : ∀ c, (aim c).OnMenu) (cont : X × (S.E → Option R) → K)
    (goal : Meaning (X × (S.E → Option R))) (z : X × (S.E → Option R)) :
    (M.game ord).capability ((M.game ord).weight δ) aim cont goal z
      = (M.game ord').capability ((M.game ord').weight δ) aim cont goal z := by
  cases goal with
  | reach g => exact gac_eq h hδ hp (haim g) g cont z
  | waypoints cells =>
    refine EventGameForm.seqCap_congr (W := fun _ => True) h.rankLaw (h.perm hp).rankLaw
      ?_ ?_ ?_ _ trivial
    · intro l hl
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hl
      exact fun e _ a ha => haim c e _ a ha
    · intro l hl
      obtain ⟨c, _, rfl⟩ := List.mem_map.1 hl
      exact fun e _ a ha => haim c e _ a ha
    · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun c _ => ⟨rfl, fun cont x _ => waypointValue_eq h hδ hp (haim c) _ _ cont x,
        fun x _ => nextWaypointAt_eq h hδ hp (haim c) x, fun _ _ _ _ => trivial⟩

/-! ### The permutation theorems are not empty -/

/-- **two orders of one event with two players and a chance move give different models that satisfy
all laws**, so the theorems of `GroupEvents` relate different models.  The member `0` of the group
is chance, which tosses a fair coin; the members `1` and `2` are players with two actions.  It has
no parameters; the result is the existence of such a model over `ℚ` with two orders. -/
theorem GroupEvents.exists_orders_ne :
    ∃ (S : GameSig) (M : GroupEvents S Bool Bool ℚ) (ord ord' : Bool → List S.E),
      M.Law ord ∧ (∀ x, (ord x).Perm (ord' x)) ∧ (ord true).length = 3 ∧
        (∃ e ∈ ord true, S.kind (S.owner e) = .chance) ∧ M.game ord ≠ M.game ord' := by
  let S : GameSig :=
    { M := Fin 3, E := Fin 3, B := Unit, A := Bool
      kind := fun i => if i = 0 then .chance else .player, owner := id
      menu := fun e _ => if e = 0 then [false] else [false, true] }
  refine ⟨S, ⟨fun _ _ => (),
    fun _ e a => if e = (0 : Fin 3) then ⟨[(false, 1 / 2), (true, 1 / 2)]⟩ else FinDist.pure a,
    fun x _ => if x then FinDist.pure false else FinDist.zero, fun _ _ => WaitLaw.none,
    fun _ => 0⟩, fun x => if x then [0, 1, 2] else [], fun x => if x then [2, 1, 0] else [],
    ⟨?_, ?_⟩, ?_, rfl, ⟨(0 : Fin 3), by simp, rfl⟩, ?_⟩
  · intro x
    cases x
    · simp
    · simp
      decide
  · intro x f x' hx
    cases x with
    | false =>
      obtain ⟨_, hw, -⟩ := hx
      simp [FinDist.zero] at hw
    | true => simp [FinDist.Charges.of_pure hx]
  · intro x
    cases x
    · simp
    · exact (List.reverse_perm [(0 : Fin 3), 1, 2]).symm
  · intro h
    have := congrArg (fun G => ((G.pre (true, fun _ => none)).entries.map fun p => p.1.1)) h
    simp [game, next, FinDist.pure] at this
    exact absurd (show (0 : Fin 3) = 2 from this) (by decide)

end SafeAgents
