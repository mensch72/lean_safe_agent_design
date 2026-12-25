import SafeAgents.Power.Metrics
import SafeAgents.Models.Waypoints

/-!
# The capability of a waypoint sequence, by its first leg (boundary values 0)

Lemmas for the weighted trajectory count (plan, task 3.2 (b)); they name library objects only.

* `Meas.expect_ite_eq`: the expectation of an indicator times a value.
* `EventGameForm.seqSolve_cons_succ`: the sequence system of `l :: rest` at `(x, j + 1)` is the
  system of `rest` at `(x, j)` (exact lumping along `(x, j) ↦ (x, j + 1)`).
* `EventGameForm.seqCap_cons_zero`: with boundary values 0, the capability of a sequence is the
  expectation, under the kernel to the next waypoint of the first leg's policy, of the capability
  of the remaining sequence at the landing state if it lies in the first cell, and of 0 otherwise.
* `EventGameForm.seqCap_cons_point`: at a one-state cell `{a}` this is the product of the weight
  of `a` under that kernel and the capability of the remaining sequence at `a`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- the expectation of an indicator times a value: `E_{y ∼ d}[v if y = a, else 0] = d(a) • v`.

* `K`: the scalars
* `α`: the outcomes
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `[DecidableEq α]`: equality of outcomes is decidable
* `d`: the measure
* `a`: the outcome of the indicator
* `v`: the value

The result is `Meas.expect d (fun y => if y = a then v else 0) = d a • v`. -/
theorem Meas.expect_ite_eq {K α V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    [DecidableEq α] (d : Meas K α) (a : α) (v : V) :
    Meas.expect d (fun y => if y = a then v else 0) = d a • v := by
  simp only [Meas.expect, smul_ite, smul_zero, Finsupp.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finsupp.notMem_support_iff.1 h, zero_smul]

namespace EventGameForm

variable {S : GameSig} {X K : Type} (G : EventGameForm S X K) [Semiring K]

/-- **The sequence system after the first leg**: the solution of the system of `l :: rest` at
`(x, j + 1)` is the solution of the system of `rest` at `(x, j)`, with the boundary values
shifted by one cell.

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of every move
* `l`: the first leg
* `rest`: the remaining legs
* `hl`: the policy of the first leg charges menu actions only
* `hrest`: the policy of every remaining leg charges menu actions only
* `cont`: the boundary values: `cont x j` at a terminal state `x` when `j` cells are passed
* `x`: the state
* `j`: the number of cells passed of `rest`

The result is the equality of the two solutions. -/
theorem seqSolve_cons_succ (hG : G.RankLaw) (w : Move S X → K) (l : Leg S X K)
    (rest : List (Leg S X K)) (hl : l.1.OnMenu G) (hrest : ∀ l' ∈ rest, l'.1.OnMenu G)
    (cont : X → ℕ → K) (x : X) (j : ℕ) :
    linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst (l :: rest).length cont)
        (G.seqKernel w (l :: rest)).toKern (x, j + 1)
      = linSolve (fun s : X × ℕ => G.rank s.1)
        (G.seqConst rest.length fun x j => cont x (j + 1)) (G.seqKernel w rest).toKern (x, j) := by
  have hlegs : ∀ l' ∈ l :: rest, l'.1.OnMenu G := by
    intro l' hl'
    rcases List.mem_cons.1 hl' with rfl | hl'
    · exact hl
    · exact hrest l' hl'
  have hc : (G.seqConst (l :: rest).length cont) ∘ (fun s : X × ℕ => (s.1, s.2 + 1))
      = G.seqConst rest.length fun x j => cont x (j + 1) := by
    funext s
    simp [seqConst]
  have h := linSolve_lump_toKern (fun s : X × ℕ => (s.1, s.2 + 1))
    (G.seqKernel_rankDecreasing hG w rest hrest)
    (G.seqKernel_rankDecreasing hG w (l :: rest) hlegs)
    (G.seqConst (l :: rest).length cont) (by
      rintro ⟨y, i⟩
      show ((G.seqKernel w rest (y, i)).map _).toFinsupp
        = (G.seqKernel w (l :: rest) (y, i + 1)).toFinsupp
      unfold seqKernel
      simp only [List.getElem?_cons_succ]
      cases rest[i]? with
      | none => rfl
      | some st =>
        simp only [FinDist.toFinsupp_map, Meas.map_map]
        congr 1
        funext m
        simp only [Function.comp_apply]
        split_ifs <;> rfl)
  rw [hc] at h
  exact (congrFun h (x, j)).symm

/-- **The sequence system at its first leg, with boundary values 0**: the solution at `(x, 0)` is
the expectation, under the kernel to the next waypoint of the first leg's policy, of the solution
at `(y, 1)` for a landing state `y` in the first cell, and of 0 for the other landing states.

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of every move
* `σ`: the policy of the first leg
* `c`: the cell of the first leg
* `rest`: the remaining legs
* `hσ`: `σ` charges menu actions only
* `hrest`: the policy of every remaining leg charges menu actions only
* `x`: the state

The result is that equation. -/
theorem seqSolve_zero_eq_nextWaypointAt (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (c : X → Bool) (rest : List (Leg S X K)) (hσ : σ.OnMenu G)
    (hrest : ∀ l ∈ rest, l.1.OnMenu G) (x : X) :
    linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst ((σ, c) :: rest).length fun _ _ => 0)
        (G.seqKernel w ((σ, c) :: rest)).toKern (x, 0)
      = (G.nextWaypointAt w σ x).expect fun y =>
          if c y then linSolve (fun s : X × ℕ => G.rank s.1)
            (G.seqConst ((σ, c) :: rest).length fun _ _ => 0)
            (G.seqKernel w ((σ, c) :: rest)).toKern (y, 1) else 0 := by
  have hlegs : ∀ l ∈ (σ, c) :: rest, l.1.OnMenu G := by
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact hσ
    · exact hrest l hl
  obtain ⟨N, hN⟩ : ∃ N, G.rank x = N := ⟨_, rfl⟩
  induction N using Nat.strong_induction_on generalizing x with
  | _ N ih =>
    have hc0 : G.seqConst ((σ, c) :: rest).length (fun _ _ => (0 : K)) (x, 0) = 0 := by
      simp [seqConst]
    have hk0 : G.seqKernel w ((σ, c) :: rest) (x, 0)
        = ((G.moveLawAt w σ x).reweight fun m =>
            if G.wp m.e m.y && !c m.dst then 0 else 1).map fun m =>
              (m.dst, if G.wp m.e m.y then 0 + 1 else 0) := rfl
    rw [G.seqSolve_eq hG w _ hlegs, G.nextWaypointAt_eq hG w σ hσ x, hc0, hk0, zero_add,
      FinDist.expect_toFinsupp, FinDist.expect_map, FinDist.expect_reweight]
    simp only [← FinDist.expect_toFinsupp]
    conv_rhs => rw [← Meas.bind_eq_expect, Meas.expect_bind]
    apply Meas.expect_congr
    intro m hm
    have hmove := G.moveLawAt_charges hσ (FinDist.charges_of_mem_support hm)
    cases hwp : G.wp m.e m.y with
    | true =>
      cases hcm : c m.dst <;> simp [hcm]
    | false =>
      have hlt := hG m hmove.2.1
      rw [hmove.1] at hlt
      simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, one_smul]
      exact ih (G.rank m.dst) (by rw [← hN]; exact hlt) (x := m.dst) rfl

/-- **The capability of a waypoint sequence, by its first leg** (boundary values 0): the
expectation, under the kernel to the next waypoint of the first leg's policy `σ`, of the
capability of the remaining sequence at the landing state `y` if `y` lies in the first cell `c`,
and of 0 otherwise.  In a formula:
`C(c :: rest)(x) = ∑_y q_σ(y | x) [y ∈ c] C(rest)(y)`, with `q_σ = G.nextWaypointAt w σ`.

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of every move
* `σ`: the policy of the first leg
* `c`: the cell of the first leg
* `rest`: the remaining legs
* `hσ`: `σ` charges menu actions only
* `hrest`: the policy of every remaining leg charges menu actions only
* `x`: the state

The result is that equation for `G.seqCap` with the boundary values 0. -/
theorem seqCap_cons_zero (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K)
    (c : X → Bool) (rest : List (Leg S X K)) (hσ : σ.OnMenu G)
    (hrest : ∀ l ∈ rest, l.1.OnMenu G) (x : X) :
    G.seqCap w ((σ, c) :: rest) (fun _ _ => 0) x
      = (G.nextWaypointAt w σ x).expect fun y =>
          if c y then G.seqCap w rest (fun _ _ => 0) y else 0 := by
  rw [seqCap, G.seqSolve_zero_eq_nextWaypointAt hG w σ c rest hσ hrest x]
  refine Meas.expect_congr fun y _ => ?_
  congr 1
  exact G.seqSolve_cons_succ hG w (σ, c) rest hσ hrest (fun _ _ => 0) y 0

/-- **The capability of a waypoint sequence whose first cell is one state** (boundary values
0): the weight of that state under the kernel to the next waypoint of the first leg's policy,
times the capability of the remaining sequence at that state.  In a formula:
`C({a} :: rest)(x) = q_σ(a | x) · C(rest)(a)`.

* `S`: the signature of the game form
* `X`: the states
* `K`: the scalars
* `G`: the event game form
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq X]`: equality of states is decidable
* `hG`: the rank law of `G` (every move lowers the rank)
* `w`: the weight of every move
* `σ`: the policy of the first leg
* `a`: the state of the first cell
* `rest`: the remaining legs
* `hσ`: `σ` charges menu actions only
* `hrest`: the policy of every remaining leg charges menu actions only
* `x`: the state

The result is that equation. -/
theorem seqCap_cons_point [DecidableEq X] (hG : G.RankLaw) (w : Move S X → K)
    (σ : StatePolicy S X K) (a : X) (rest : List (Leg S X K)) (hσ : σ.OnMenu G)
    (hrest : ∀ l ∈ rest, l.1.OnMenu G) (x : X) :
    G.seqCap w ((σ, fun y => decide (y = a)) :: rest) (fun _ _ => 0) x
      = G.nextWaypointAt w σ x a * G.seqCap w rest (fun _ _ => 0) a := by
  rw [G.seqCap_cons_zero hG w σ _ rest hσ hrest x, ← smul_eq_mul, ← Meas.expect_ite_eq]
  refine Meas.expect_congr fun y _ => ?_
  by_cases hy : y = a
  · subst hy
    simp
  · simp [hy]

end EventGameForm

end SafeAgents
