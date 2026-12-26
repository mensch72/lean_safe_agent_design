import SafeAgents.Mind.InferenceOcc

/-!
# The fibres of the occupation measure are the filter (plan task 5.2)

Two statements of task 5.2 on the definitions of `SafeAgents/Mind/Belief.lean`, proved:

* `fibre_mass_le_one`: under `MemTicks` a fibre of the occupation measure has mass at most 1.
* `fwd_eq_fibre`: **the filter theorem, rank form**: for a memory that records the view, the
  filter from the start state is the fibre of the occupation measure at the readings.

The general facts on which they, `BeliefPath.lean`, `BeliefExact.lean` and `BeliefFactor.lean`
rest:

* `FD.expect_filter`, `FD.expect_eq_zero`, `FD.expect_apply`, `expect_moveLaw_eq_zero`: means over
  finite laws.
* `occ_rank_le`, `occ_reaches`, `occ_mem_prefix`: a state charged by `occ G σ x` has at most the
  rank of `x`, ends a history from `x`, and its memory extends that of `x` if the memory records
  the view.
* `fibre_pure`, `fibre_occ_eq`, `fibre_occ_eq_zero`, `mass_fibre_eq_expect`, `mass_fibre_occ_eq`:
  the fibres of the occupation measure and their masses, by the first move.
* `bayesStep_expect`, `bayesStep_smul`, `bayesStep_charges`, `fwd_toFinsupp_eq_expect`,
  `fwd_pure_cons`: the step of the filter and the filter are linear in the belief.

Both proofs go by induction along the moves (`rank_induction`) or on the readings; neither lists
paths.  `fwd_eq_fibre` uses the rank law and a policy on the menus only.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem : Type}

/-! ## Means over finite laws -/

/-- the mean over a filtered law is the mean of the function set to 0 outside the filter.

* `K`: the scalars, the weights
* `α`: the points
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: values with weights in `K`
* `p`: the test
* `d`: the law
* `f`: the function

The result is `(d.filter p).expect f = d.expect fun a => if p a = true then f a else 0`. -/
theorem FD.expect_filter [Semiring K] {α V : Type} [AddCommMonoid V] [Module K V] (p : α → Bool)
    (d : FinDist K α) (f : α → V) :
    (d.filter p).expect f = d.expect fun a => if p a = true then f a else 0 := by
  have h : ∀ L : List (α × K), ((L.filter fun q => p q.1).map fun q => q.2 • f q.1).sum
      = (L.map fun q => q.2 • if p q.1 = true then f q.1 else 0).sum := by
    intro L
    induction L with
    | nil => rfl
    | cons e L ih => by_cases he : p e.1 = true <;> simp [he, ih]
  exact h d.entries

/-- the mean of a function that is 0 at the charged points is 0.

* `K`: the scalars, the weights
* `α`: the points
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: values with weights in `K`
* `d`: the law
* `f`: the function
* `h`: `f` is 0 at the points that `d` charges

The result is `d.expect f = 0`. -/
theorem FD.expect_eq_zero [Semiring K] {α V : Type} [AddCommMonoid V] [Module K V]
    (d : FinDist K α) (f : α → V) (h : ∀ a, d.Charges a → f a = 0) : d.expect f = 0 := by
  rw [FinDist.expect_congr d f (fun _ => 0) fun p hp hp0 => h p.1 ⟨p.2, hp, hp0⟩]
  simp [FinDist.expect]

/-- a mean of measures, read at a point.

* `X`: the points of the measures
* `K`: the scalars, the weights
* `[Semiring K]`: weights are added and multiplied
* `α`: the points of the law
* `d`: the law
* `g`: the measures
* `x`: the point

The result is `(d.expect g) x = d.expect fun a => g a x`. -/
theorem FD.expect_apply [Semiring K] {α : Type} (d : FinDist K α) (g : α → Meas K X) (x : X) :
    (d.expect g) x = d.expect fun a => g a x :=
  FD.map_expect (Finsupp.lapply x) d g

/-- the mean over the law of the next move of a function that is 0 at the moves is 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: values with weights in `K`
* `G`: the form
* `σ`: the state policy
* `hσ`: σ plays actions of the menus only
* `x`: the state
* `f`: the function
* `h`: `f` is 0 at the moves from `x`

The result is `(G.moveLaw σ x).expect f = 0`. -/
theorem expect_moveLaw_eq_zero [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (x : X)
    (f : Move S X → V) (h : ∀ m, G.IsMove m → m.src = x → f m = 0) :
    (G.moveLaw σ x).expect f = 0 :=
  FD.expect_eq_zero _ _ fun m hm => by
    obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ hm
    exact h m hmv hs

/-! ## The states that the occupation measure charges -/

/-- the occupation measure at `x` charges states of at most the rank of `x`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ plays actions of the menus only
* `x`: the start state
* `y`: a state
* `hy`: the occupation measure charges `y`

The result is `G.rank y ≤ G.rank x`. -/
theorem occ_rank_le [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hG : G.RankLaw) (hσ : σ.OnMenu G) (x y : X) (hy : occ G σ x y ≠ 0) :
    G.rank y ≤ G.rank x :=
  occ_support_inv G σ hG hσ (fun y => G.rank y ≤ G.rank x)
    (fun m hm h => (hG m hm).le.trans h) x le_rfl y hy

/-- a state charged by the occupation measure at `x` ends a history from `x`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ plays actions of the menus only
* `x`: the start state
* `y`: a state
* `hy`: the occupation measure charges `y`

The result is a history `h` from `x` with `endState x h = y`. -/
theorem occ_reaches [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (hG : G.RankLaw) (hσ : σ.OnMenu G) (x y : X) (hy : occ G σ x y ≠ 0) :
    ∃ h, G.IsHistory x h ∧ EventGameForm.endState x h = y :=
  occ_support_inv G σ hG hσ (fun y => ∃ h, G.IsHistory x h ∧ EventGameForm.endState x h = y)
    (fun m hm ⟨h, hh, he⟩ => ⟨h ++ [m],
      Aspiration.isHistory_append_singleton G h x m hh he.symm hm,
      Aspiration.endState_append_singleton x h m⟩)
    x ⟨[], trivial, rfl⟩ y hy

/-- for a memory that appends the readings, the memory in a state charged by the occupation
measure at `x` extends the memory in `x`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: weights are added and multiplied
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `mem`: the memory, a list of readings
* `hG`: `G` satisfies the rank law
* `hσ`: σ plays actions of the menus only
* `hm`: `mem` is a memory that appends the readings
* `x`: the start state
* `y`: a state
* `hy`: the occupation measure charges `y`

The result is `∃ l, mem y = mem x ++ l`. -/
theorem occ_mem_prefix [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (see : Sensor S X Ω) (mem : X → List Ω) (hG : G.RankLaw) (hσ : σ.OnMenu G)
    (hm : MemoryOf G see mem fun μ ω => μ ++ [ω]) (x y : X) (hy : occ G σ x y ≠ 0) :
    ∃ l, mem y = mem x ++ l :=
  occ_support_inv G σ hG hσ (fun y => ∃ l, mem y = mem x ++ l)
    (fun m hmv ⟨l, hl⟩ => ⟨l ++ [see.ofMove m], by
      rw [(hm m hmv).2, (hm m hmv).1, hl]
      exact List.append_assoc _ _ _⟩)
    x ⟨[], (List.append_nil _).symm⟩ y hy

/-! ## The fibres of the occupation measure -/

/-- the fibre of a point mass.

* `X`: the states
* `K`: the scalars, the weights
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Mem]`: the fibres
* `mem`: the memory read in each state
* `x`: the state
* `μ`: the memory

The result is: the point mass at `x` if `x` has the memory `μ`, and 0 otherwise. -/
theorem fibre_pure [Semiring K] [DecidableEq Mem] (mem : X → Mem) (x : X) (μ : Mem) :
    fibre mem (Meas.pure x : Meas K X) μ = if mem x = μ then Meas.pure x else 0 := by
  split_ifs with h
  · exact Finsupp.filter_single_of_pos _ h
  · exact Finsupp.filter_single_of_neg _ h

/-- the fibre of the occupation measure, by the first move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Mem]`: the fibres
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ plays actions of the menus only
* `mem`: the memory read in each state
* `μ`: the memory
* `x`: the start state

The result is: the point mass at `x` if `x` has the memory `μ`, plus the mean of the fibres at
the landing states. -/
theorem fibre_occ_eq [Semiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (hG : G.RankLaw) (hσ : σ.OnMenu G) (mem : X → Mem) (μ : Mem) (x : X) :
    fibre mem (occ G σ x) μ = (if mem x = μ then Meas.pure x else 0)
      + (G.moveLaw σ x).expect fun m => fibre mem (occ G σ m.dst) μ := by
  let φ : Meas K X →ₗ[K] Meas K X :=
    { toFun := fun j => fibre mem j μ
      map_add' := fun _ _ => Finsupp.filter_add
      map_smul' := fun _ _ => Finsupp.filter_smul }
  calc fibre mem (occ G σ x) μ = φ (occ G σ x) := rfl
    _ = φ (Meas.pure x) + (G.moveLaw σ x).expect fun m => φ (occ G σ m.dst) := by
        rw [occ_eq G σ hG hσ x, map_add, FD.map_expect]
    _ = _ := by rw [show φ (Meas.pure x) = _ from fibre_pure mem x μ]; rfl

/-- a fibre of the occupation measure at a memory that no charged state has is 0.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Mem]`: the fibres
* `G`: the form
* `σ`: the state policy
* `mem`: the memory read in each state
* `μ`: the memory
* `x`: the start state
* `h`: no charged state has the memory `μ`

The result is `fibre mem (occ G σ x) μ = 0`. -/
theorem fibre_occ_eq_zero [Semiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (mem : X → Mem) (μ : Mem) (x : X)
    (h : ∀ y, occ G σ x y ≠ 0 → mem y ≠ μ) : fibre mem (occ G σ x) μ = 0 := by
  ext y
  rw [fibre, Finsupp.filter_apply]
  split_ifs with hy
  · by_contra h0
    exact h y h0 hy
  · rfl

/-- the mass of a fibre is the mean of its indicator.

* `X`: the states
* `K`: the scalars, the weights
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Mem]`: the fibres
* `mem`: the memory read in each state
* `j`: the measure
* `μ`: the memory

The result is that the mass of `fibre mem j μ` is the mean under `j` of the function that is 1 on
the states with memory `μ` and 0 elsewhere. -/
theorem mass_fibre_eq_expect [Semiring K] [DecidableEq Mem] (mem : X → Mem) (j : Meas K X)
    (μ : Mem) :
    Meas.mass (fibre mem j μ) = Meas.expect j fun y => if mem y = μ then (1 : K) else 0 := by
  rw [fibre, Meas.mass, Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter,
    Meas.expect, Finsupp.sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : mem y = μ <;> simp [h]

/-- the mass of a fibre of the occupation measure, by the first move.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Mem]`: the fibres
* `G`: the form
* `σ`: the state policy
* `hG`: `G` satisfies the rank law
* `hσ`: σ plays actions of the menus only
* `mem`: the memory read in each state
* `μ`: the memory
* `x`: the start state

The result is: 1 if `x` has the memory `μ`, plus the mean of the masses at the landing states. -/
theorem mass_fibre_occ_eq [Semiring K] [DecidableEq Mem] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (hG : G.RankLaw) (hσ : σ.OnMenu G) (mem : X → Mem) (μ : Mem) (x : X) :
    Meas.mass (fibre mem (occ G σ x) μ) = (if mem x = μ then 1 else 0)
      + (G.moveLaw σ x).expect fun m => Meas.mass (fibre mem (occ G σ m.dst) μ) := by
  simp only [mass_fibre_eq_expect, Meas.expect_eq_linearCombination]
  rw [occ_eq G σ hG hσ x, map_add, FD.map_expect, ← Meas.expect_eq_linearCombination,
    Meas.expect_pure]

/-- a memory that ticks from a state ticks from the landing state of every move from it.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Zero K]`: the weight 0
* `G`: the form
* `x₀`: the state
* `mem`: the memory read in each state
* `ht`: the memory ticks from `x₀`
* `m`: the move
* `hm`: `m` is a move of `G`
* `hs`: `m` starts at `x₀`

The result is `MemTicks G m.dst mem`. -/
theorem memTicks_move [Zero K] {G : EventGameForm S X K D} {x₀ : X} {mem : X → Mem}
    (ht : MemTicks G x₀ mem) {m : Move S X} (hm : G.IsMove m) (hs : m.src = x₀) :
    MemTicks G m.dst mem := by
  intro h h' hh' hpre heq
  have := ht (m :: h) (m :: h') ⟨hs, hm, hh'⟩ (List.cons_prefix_cons.2 ⟨rfl, hpre⟩)
    (by rw [endState_cons, endState_cons, heq])
  exact (List.cons.inj this).2

/-- under `MemTicks`, well-formedness and a policy at the draws, the mass of a fibre of the
occupation measure is at most 1 (it is the mass of the complete histories that reach the memory
`μ`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Mem`: the memories
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Mem]`: the fibres
* `G`: the form
* `σ`: the state policy
* `x₀`: the start state
* `mem`: the memory read in each state
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `ht`: the memory ticks from `x₀`
* `μ`: the memory

The result is `Meas.mass (fibre mem (occ G σ x₀) μ) ≤ 1`.  The proof goes along the moves: if the
state has the memory `μ`, no later state has it, so the mass is 1; otherwise the mass is the mean
of the masses at the landing states. -/
theorem fibre_mass_le_one [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    [DecidableEq Mem] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (x₀ : X)
    (mem : X → Mem) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (ht : MemTicks G x₀ mem) (μ : Mem) :
    Meas.mass (fibre mem (occ G σ x₀) μ) ≤ 1 := by
  have hR := hG.rank_lt
  have hM := hσ.onMenu
  revert ht
  revert x₀
  refine rank_induction G hR
    (fun x => MemTicks G x mem → Meas.mass (fibre mem (occ G σ x) μ) ≤ 1) fun x ih ht => ?_
  rw [mass_fibre_occ_eq G σ hR hM]
  by_cases hx : mem x = μ
  · rw [ite_eq_left hx, expect_moveLaw_eq_zero G σ hM x _ fun m hm hs => ?_, add_zero]
    have h0 : fibre mem (occ G σ m.dst) μ = 0 :=
      fibre_occ_eq_zero G σ mem μ m.dst fun y hy hyμ => by
        obtain ⟨h, hh, he⟩ := occ_reaches G σ hR hM m.dst y hy
        have := ht [] (m :: h) ⟨hs, hm, hh⟩ List.nil_prefix
          (by rw [endState_cons, he, hyμ]; exact hx)
        cases this
    rw [h0]
    simp [Meas.mass]
  · rw [ite_eq_right hx, zero_add, ← FinDist.expect_toFinsupp]
    have hs := (G.moveLaw_isSubProb hG hσ x).toFinsupp
    refine (Meas.expect_mono hs.1 (g := fun _ => (1 : K)) fun m hmem => ?_).trans ?_
    · obtain ⟨hs', hm, -⟩ := G.moveLaw_charges hM (FinDist.charges_of_mem_support hmem)
      exact ih m hm hs' (memTicks_move ht hm hs')
    · rw [← Meas.mass_eq_expect]
      exact hs.2

/-! ## The filter is linear in the belief -/

section Step

variable [Semiring K] [DecidableEq Ω] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
  (see : Sensor S X Ω)

/-- the mean over one unnormalised step of the filter.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `V`: the values
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: values with weights in `K`
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b`: the belief
* `ω`: the reading
* `f`: the function

The result is the mean over `b` and over the next move of `f` at the landing state, over the moves
that show `ω`. -/
theorem bayesStep_expect {V : Type} [AddCommMonoid V] [Module K V] (b : FinDist K X) (ω : Ω)
    (f : X → V) :
    (bayesStep G σ see b ω).expect f = b.expect fun y =>
      (G.moveLaw σ y).expect fun m => if see.ofMove m = ω then f m.dst else 0 := by
  unfold bayesStep
  rw [FinDist.expect_map, FD.expect_filter, FinDist.expect_bind]
  simp only [decide_eq_true_eq]

/-- the unnormalised step of the filter commutes with a constant factor.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b`, `b'`: the two beliefs
* `c`: the factor
* `h`: as measures, `b` is `c • b'`
* `ω`: the reading

The result is that the step of `b` is `c •` the step of `b'`, as measures. -/
theorem bayesStep_smul {b b' : FinDist K X} {c : K} (h : b.toFinsupp = c • b'.toFinsupp) (ω : Ω) :
    (bayesStep G σ see b ω).toFinsupp = c • (bayesStep G σ see b' ω).toFinsupp := by
  rw [FinDist.toFinsupp, FinDist.toFinsupp, bayesStep_expect, bayesStep_expect,
    ← FinDist.expect_toFinsupp b, ← FinDist.expect_toFinsupp b', h, Meas.expect_smul]

/-- the states charged by a step of the filter are the landing states of the moves from charged
states that show the reading.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `hσ`: σ plays actions of the menus only
* `b`: the belief
* `ω`: the reading
* `y`: the state
* `h`: the step of `b` at `ω` charges `y`

The result is a move `m` of `G` from a state charged by `b`, with the reading `ω`, that lands in
`y`. -/
theorem bayesStep_charges (hσ : σ.OnMenu G) {b : FinDist K X} {ω : Ω} {y : X}
    (h : (bayesStep G σ see b ω).Charges y) :
    ∃ m, b.Charges m.src ∧ G.IsMove m ∧ see.ofMove m = ω ∧ m.dst = y := by
  obtain ⟨m, ⟨w, hw, hw0⟩, hy⟩ := FinDist.charges_map_iff.1 h
  obtain ⟨hw1, hω⟩ := List.mem_filter.1 hw
  obtain ⟨x, hx, hm⟩ := FinDist.Charges.of_bind ⟨w, hw1, hw0⟩
  obtain ⟨hs, hmv, -⟩ := G.moveLaw_charges hσ hm
  exact ⟨m, hs ▸ hx, hmv, of_decide_eq_true hω, hy⟩

/-- **the filter is linear in the belief**: it is the mean of the filters from the point masses.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `b`: the start belief
* `o`: the readings

The result is the equation of the filter from `b`, as a measure, and the mean over `b` of the
filters from the point masses. -/
theorem fwd_toFinsupp_eq_expect (b : FinDist K X) (o : List Ω) :
    (fwd G σ see b o).toFinsupp
      = b.expect fun y => (fwd G σ see (FinDist.pure y) o).toFinsupp := by
  induction o generalizing b with
  | nil =>
    simp only [fwd, List.foldl_nil, FinDist.toFinsupp_pure]
    rfl
  | cons ω o ih =>
    simp only [fwd_cons]
    rw [ih, bayesStep_expect]
    refine congrArg b.expect (funext fun y => ?_)
    rw [ih, bayesStep_expect, FinDist.expect_pure]

/-- the filter from a point mass, split at its first reading.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Ω]`: the test of the reading
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `x`: the start state
* `ω`: the first reading
* `o`: the other readings

The result is the mean, over the next moves that show `ω`, of the filters from the landing states
over the other readings. -/
theorem fwd_pure_cons (x : X) (ω : Ω) (o : List Ω) :
    (fwd G σ see (FinDist.pure x) (ω :: o)).toFinsupp
      = (G.moveLaw σ x).expect fun m => if see.ofMove m = ω then
          (fwd G σ see (FinDist.pure m.dst) o).toFinsupp else 0 := by
  rw [fwd_cons, fwd_toFinsupp_eq_expect, bayesStep_expect, FinDist.expect_pure]

/-! ## The filter theorem, rank form -/

/-- the filter from the point mass at any state is the fibre of the occupation measure of this
state, at its memory extended by the readings.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`: weights are added and multiplied
* `[DecidableEq Ω]`: the test of the readings
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `mem`: the memory, a list of readings
* `hG`: `G` satisfies the rank law
* `hσ`: σ plays actions of the menus only
* `hm`: `mem` is a memory that appends the readings
* `o`: the readings
* `x`: the start state

The result is `(fwd G σ see (FinDist.pure x) o).toFinsupp = fibre mem (occ G σ x) (mem x ++ o)`.
-/
theorem fwd_pure_eq_fibre (mem : X → List Ω) (hG : G.RankLaw) (hσ : σ.OnMenu G)
    (hm : MemoryOf G see mem fun μ ω => μ ++ [ω]) (o : List Ω) (x : X) :
    (fwd G σ see (FinDist.pure x) o).toFinsupp = fibre mem (occ G σ x) (mem x ++ o) := by
  have hd : ∀ m, G.IsMove m → mem m.dst = mem m.src ++ [see.ofMove m] := fun m hmv => by
    rw [(hm m hmv).2, (hm m hmv).1]
  induction o generalizing x with
  | nil =>
    rw [List.append_nil, fibre_occ_eq G σ hG hσ, ite_eq_left rfl,
      expect_moveLaw_eq_zero G σ hσ x _ fun m hmv hs => ?_, add_zero]
    · exact FinDist.toFinsupp_pure x
    · refine fibre_occ_eq_zero G σ mem (mem x) m.dst fun y hy h => ?_
      obtain ⟨l, hl⟩ := occ_mem_prefix G σ see mem hG hσ hm m.dst y hy
      rw [hl, hd m hmv, hs] at h
      simp at h
  | cons ω o ih =>
    rw [fwd_pure_cons, fibre_occ_eq G σ hG hσ, ite_eq_right (by simp), zero_add]
    refine expect_moveLaw_congr G σ hσ x _ _ fun m hmv hs => ?_
    split_ifs with h
    · rw [ih m.dst, hd m hmv, hs, h, List.append_assoc]
      rfl
    · symm
      refine fibre_occ_eq_zero G σ mem _ m.dst fun y hy hc => h ?_
      obtain ⟨l, hl⟩ := occ_mem_prefix G σ see mem hG hσ hm m.dst y hy
      rw [hl, hd m hmv, hs, List.append_assoc] at hc
      exact (List.cons.inj (List.append_cancel_left hc)).1

end Step

/-- **the filter theorem, rank form** (task 5.2): for a memory that records the view, the filter
from `x₀` is the fibre of the occupation measure at the readings.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `[DecidableEq Ω]`, `[DecidableEq X]`: the tests of readings and states
* `G`: the form
* `σ`: the state policy
* `see`: the sensor
* `mem`: the memory, a list of readings
* `x₀`: the start state
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws
* `hr`: `mem` records the view from `x₀`
* `o`: the readings

The result is `(fwd G σ see (FinDist.pure x₀) o).toFinsupp = fibre mem (occ G σ x₀) o`. -/
theorem fwd_eq_fibre [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D] [DecidableEq Ω]
    [DecidableEq X] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (mem : X → List Ω) (x₀ : X) (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hr : RecordsView G see mem x₀) (o : List Ω) :
    (fwd G σ see (FinDist.pure x₀) o).toFinsupp = fibre mem (occ G σ x₀) o := by
  have h := fwd_pure_eq_fibre G σ see mem hG.rank_lt hσ.onMenu hr.1 o x₀
  rwa [hr.2, List.nil_append] at h

end Mind
end SafeAgents
