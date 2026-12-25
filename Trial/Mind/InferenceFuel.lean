import Trial.Mind.InferenceTower

/-!
# Trial: the horizon of the sophisticated recursion, at the readings of moves (plan task 2.7)

The recursion reads the value of an updated memory at the readings of moves only, as long as the
decision rule reads the action values on the menu only (`ReadsMenu`).  So `sophV_fuel` of
`Trial/Mind/Inference.lean` holds for a rule that believes only successors at the readings of
moves, for any notion of "the memory holds the state possible" that contains the support of the
measure, and at a horizon equal to the largest rank (a state of rank 0 of a well-formed model is
terminal).

* `ReadsMenu`; `softWith_readsMenu`, `efeArgmin_readsMenu`: the candidate decision rules satisfy it.
* `sophQ_congr_moves`, `sophV_congr_moves`: the action value on the menu and the value read the
  values of the updated memories at the readings of moves only.
* `sophV_fuel_of_moves`, `sophV_fuel_le_of_moves`: a horizon at least the rank of every state held
  possible does not change the value; `sophFixed_fuel`: the same for a fixed procedure.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-! ### Decision rules that read the menu -/

/-- **the decision rule reads the action values on the menu only**: at every memory, event type and
information state, two assignments of values that agree on the menu give the same law.

* `S`, `X`, `K`: the signature, the states and the scalars
* `V`: the values
* `rule`: the decision rule, reading the memory, the label and the action values

The result is a proposition. -/
def ReadsMenu {V : Type} (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) : Prop :=
  ∀ b e β q q', (∀ a ∈ S.menu e β, q a = q' a) → rule b e β q = rule b e β q'

/-- the soft rule reads the action values on the menu only.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`: the division
* `ex`: the exponential

The result is `ReadsMenu (softWith ex)`. -/
theorem softWith_readsMenu [Field K] (ex : K → K) :
    ReadsMenu (softWith ex : FinDist K X → S.E → S.B → (S.A → K) → FinDist K S.A) := by
  intro b e β q q' h
  have h1 : (S.menu e β).map (fun a' => ex (q a')) = (S.menu e β).map fun a' => ex (q' a') :=
    List.map_congr_left fun a ha => by rw [h a ha]
  simp only [softWith, h1, FinDist.mk.injEq]
  exact List.map_congr_left fun a ha => by rw [h a ha]

/-- the reference rule reads the action values on the menu only.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[LinearOrder K]`: the comparison
* `tie`: the tie rule

The result is `ReadsMenu (efeArgmin tie)`. -/
theorem efeArgmin_readsMenu [LinearOrder K] (tie : List S.A → FinDist K S.A) :
    ReadsMenu (efeArgmin tie : FinDist K X → S.E → S.B → (S.A → K) → FinDist K S.A) := by
  intro b e β q q' h
  have h1 : leastOf (S.menu e β) q = leastOf (S.menu e β) q' := by
    unfold leastOf
    refine List.filter_congr fun a ha => ?_
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun a' => forall_congr' fun ha' => ?_
    rw [h a ha, h a' ha']
  simp only [efeArgmin, h1]

/-! ### What the recursion reads -/

/-- **the value of an action of the menu reads the values of the updated memories at the readings
of moves only**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`, `rule'`: the two decision rules
* `n`, `n'`: the two numbers of moves after this one
* `b`: the memory
* `hval`: the two values agree at the updated memory for the reading of every move
* `e`: the event type
* `β`: the information state
* `a`: the action
* `ha`: `a` is on the menu at `(e, β)`

The result is `sophQ … rule n b e β a = sophQ … rule' n' b e β a`. -/
theorem sophQ_congr_moves [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule rule' : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (n n' : ℕ)
    (b : FinDist K X) (hval : ∀ m, G.IsMove m →
      sophV G σ see U r cost rule n (U G σ see b (see.ofMove m))
        = sophV G σ see U r cost rule' n' (U G σ see b (see.ofMove m)))
    (e : S.E) (β : S.B) (a : S.A) (ha : a ∈ S.menu e β) :
    sophQ G σ see U r cost rule n b e β a = sophQ G σ see U r cost rule' n' b e β a := by
  simp only [sophQ]
  congr 1
  refine FinDist.expect_congr _ _ _ fun ω hω hω0 => ?_
  obtain ⟨y', hy', hω'⟩ := FinDist.Charges.of_bind ⟨ω.2, hω, hω0⟩
  obtain ⟨p, ⟨v, hv, hv0⟩, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_reweight hy')
  obtain ⟨hv, hpe⟩ := List.mem_filter.1 hv
  simp only [decide_eq_true_eq] at hpe
  obtain ⟨x₁, -, hx₁⟩ := FinDist.Charges.of_bind ⟨v, hv, hv0⟩
  obtain ⟨x', hx', hs⟩ := FinDist.charges_map_iff.1 hω'
  have hmove : G.IsMove ⟨x₁, e, p.2, a, x'⟩ := by
    refine ⟨by rw [← hpe.1]; exact hx₁, ?_, hx'⟩
    show a ∈ S.menu e (G.infoAt e p.2)
    rw [← hpe.1, hpe.2, hpe.1]
    exact ha
  have := hval _ hmove
  simp only [Sensor.ofMove, hs] at this
  exact this

/-- **the value reads the values of the updated memories at the readings of moves only**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`: the inverse in `normalise`
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`, `rule'`: the two decision rules
* `n`, `n'`: the two numbers of moves after the next
* `hσ`: σ charges only actions of the menu
* `b`: the memory
* `hmenu`: the law of `rule` at `b` charges only actions of the menu
* `hlaw`: the two rules give the same law at `b`
* `hval`: the two values agree at the updated memory for the reading of every move

The result is `sophV … rule (n + 1) b = sophV … rule' (n' + 1) b`. -/
theorem sophV_congr_moves [Field K] {V : Type} [AddCommMonoid V] [Module K V]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (see : Sensor S X Ω)
    (U : UpdateRule S X K D Ω) (r : S.M) (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule rule' : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A) (n n' : ℕ)
    (hσ : σ.OnMenu G) (b : FinDist K X)
    (hmenu : ∀ e β a, (rule b e β (sophQ G σ see U r cost rule n b e β)).Charges a →
      a ∈ S.menu e β)
    (hlaw : ∀ e β, rule b e β (sophQ G σ see U r cost rule n b e β)
      = rule' b e β (sophQ G σ see U r cost rule' n' b e β))
    (hval : ∀ m, G.IsMove m → sophV G σ see U r cost rule n (U G σ see b (see.ofMove m))
        = sophV G σ see U r cost rule' n' (U G σ see b (see.ofMove m))) :
    sophV G σ see U r cost rule (n + 1) b = sophV G σ see U r cost rule' (n' + 1) b := by
  rw [sophV_succ, sophV_succ]
  refine FinDist.expect_congr _ _ _ fun q hq hq0 => ?_
  obtain ⟨x, -, hx⟩ := FinDist.Charges.of_bind ⟨q.2, hq, hq0⟩
  obtain ⟨⟨e, y⟩, w⟩ := q
  simp only
  split_ifs with h
  · rw [← hlaw]
    exact FinDist.expect_congr _ _ _ fun a ha ha0 => sophQ_congr_moves G σ see U r cost rule rule'
      n n' b hval e _ a.1 (hmenu e _ a.1 ⟨a.2, ha, ha0⟩)
  · refine FinDist.expect_congr _ _ _ fun a ha ha0 => ?_
    refine FinDist.expect_congr _ _ _ fun x' hx' hx'0 => ?_
    exact hval ⟨x, e, y, a.1, x'.1⟩ ⟨hx, hσ _ _ _ ⟨a.2, ha, ha0⟩, ⟨x'.2, hx', hx'0⟩⟩

/-! ### The horizon -/

/-- **a horizon at least the rank of every state that the memory holds possible does not change the
value**, for a decision rule that reads the menu and an updating rule that believes only
successors at the readings of moves (compare `sophV_fuel`: every reading, ranks below the
horizon).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hrule`: for every memory and action values at each label, the rule is a policy
* `hmenu`: the rule reads the action values on the menu only
* `Poss`: the states that a memory holds possible, a relation
* `hPoss`: a memory holds every state of its support as a measure possible
* `hU`: at `(G, σ, see)` and the reading of a move, a state that the updated memory holds possible
  is a successor of a state that the memory held possible
* `n`: the horizon (bound in the result)
* `b`: the memory (bound in the result)

The result is: if every state that `b` holds possible has a rank at most `n`, then
`sophV … rule n b = sophV … rule (n + 1) b`. -/
theorem sophV_fuel_of_moves [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hrule : ∀ b (q : S.E → S.B → S.A → V), Profile.IsPolicy fun e β => rule b e β (q e β))
    (hmenu : ReadsMenu rule)
    (Poss : FinDist K X → X → Prop) (hPoss : ∀ b x, b.toFinsupp x ≠ 0 → Poss b x)
    (hU : ∀ b m x', G.IsMove m → Poss (U G σ see b (see.ofMove m)) x' →
      ∃ x, Poss b x ∧ G.Succ x x') :
    ∀ (n : ℕ) (b : FinDist K X), (∀ x, Poss b x → G.rank x ≤ n) →
      sophV G σ see U r cost rule n b = sophV G σ see U r cost rule (n + 1) b := by
  intro n
  induction n with
  | zero =>
    intro b hb
    rw [sophV_zero, sophV_succ, FinDist.expect_bind, ← FinDist.expect_toFinsupp,
      normalise_toFinsupp, Meas.expect_smul,
      Meas.expect_congr (g := fun _ => (0 : V)) fun x hx => ?_]
    · rw [expect_const_meas, smul_zero, smul_zero]
    · have ht := isTerminal_of_rank_eq_zero G σ hG hσ x
        (Nat.le_zero.1 (hb x (hPoss b x (Finsupp.mem_support_iff.1 hx))))
      simp only [FinDist.expect, List.isEmpty_iff.1 ht, List.map_nil, List.sum_nil]
  | succ n ih =>
    intro b hb
    have key : ∀ m, G.IsMove m → sophV G σ see U r cost rule n (U G σ see b (see.ofMove m))
        = sophV G σ see U r cost rule (n + 1) (U G σ see b (see.ofMove m)) := by
      intro m hm
      refine ih _ fun x' hx' => ?_
      obtain ⟨x, hx, m', hm', hs, hd⟩ := hU b m x' hm hx'
      have h1 := hG.rank_lt m' hm'
      have h2 := hb x hx
      rw [hs, hd] at h1
      omega
    exact sophV_congr_moves G σ see U r cost rule rule n (n + 1) hσ.onMenu b
      (fun e β a ha => (hrule b (sophQ G σ see U r cost rule n b)).onMenu e β a ha)
      (fun e β => hmenu b e β _ _ fun a ha =>
        sophQ_congr_moves G σ see U r cost rule rule n (n + 1) b key e β a ha) key

/-- the value stays the same for every larger horizon, under the hypotheses of
`sophV_fuel_of_moves`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `rule`: the decision rule
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hrule`: for every memory and action values at each label, the rule is a policy
* `hmenu`: the rule reads the action values on the menu only
* `Poss`: the states that a memory holds possible, a relation
* `hPoss`: a memory holds every state of its support as a measure possible
* `hU`: at `(G, σ, see)` and the reading of a move, a state that the updated memory holds possible
  is a successor of a state that the memory held possible
* `n`, `m`: the two horizons
* `hnm`: `n ≤ m`
* `b`: the memory
* `hb`: every state that `b` holds possible has a rank at most `n`

The result is `sophV … rule n b = sophV … rule m b`. -/
theorem sophV_fuel_le_of_moves [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V)
    (rule : FinDist K X → S.E → S.B → (S.A → V) → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hrule : ∀ b (q : S.E → S.B → S.A → V), Profile.IsPolicy fun e β => rule b e β (q e β))
    (hmenu : ReadsMenu rule)
    (Poss : FinDist K X → X → Prop) (hPoss : ∀ b x, b.toFinsupp x ≠ 0 → Poss b x)
    (hU : ∀ b m x', G.IsMove m → Poss (U G σ see b (see.ofMove m)) x' →
      ∃ x, Poss b x ∧ G.Succ x x')
    (n m : ℕ) (hnm : n ≤ m) (b : FinDist K X) (hb : ∀ x, Poss b x → G.rank x ≤ n) :
    sophV G σ see U r cost rule n b = sophV G σ see U r cost rule m b := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    exact ih.trans (sophV_fuel_of_moves G σ see U r cost rule hG hσ hrule hmenu Poss hPoss hU m b
      fun x hx => (hb x hx).trans hm)

/-- **a horizon at least the rank of every state that the memory holds possible does not change the
value of a fixed procedure**, for an updating rule that believes only successors at the readings
of moves.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the model
* `Ω`: the readings
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field of weights
* `[WaitWF D]`: well-formedness of the laws of waiting times
* `V`: the values
* `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over `K`
* `G`: the model
* `σ`: the state policy
* `see`: the sensor
* `U`: the updating rule
* `r`: the agent
* `cost`: the cost
* `pol`: the procedure
* `hG`: `G` is well formed
* `hσ`: σ is a policy at the draws of `G`
* `hpol`: for every memory the procedure is a policy
* `Poss`: the states that a memory holds possible, a relation
* `hPoss`: a memory holds every state of its support as a measure possible
* `hU`: at `(G, σ, see)` and the reading of a move, a state that the updated memory holds possible
  is a successor of a state that the memory held possible
* `n`: the horizon
* `b`: the memory
* `hb`: every state that `b` holds possible has a rank at most `n`

The result is `sophFixed … n b = sophFixed … (n + 1) b`. -/
theorem sophFixed_fuel [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {V : Type} [AddCommMonoid V] [Module K V] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (r : S.M)
    (cost : FinDist K X → S.E → S.B → S.A → V) (pol : FinDist K X → S.E → S.B → FinDist K S.A)
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hpol : ∀ μ, Profile.IsPolicy (pol μ))
    (Poss : FinDist K X → X → Prop) (hPoss : ∀ b x, b.toFinsupp x ≠ 0 → Poss b x)
    (hU : ∀ b m x', G.IsMove m → Poss (U G σ see b (see.ofMove m)) x' →
      ∃ x, Poss b x ∧ G.Succ x x')
    (n : ℕ) (b : FinDist K X) (hb : ∀ x, Poss b x → G.rank x ≤ n) :
    sophFixed G σ see U r cost pol n b = sophFixed G σ see U r cost pol (n + 1) b :=
  sophV_fuel_of_moves G σ see U r cost (fun b e β _ => pol b e β) hG hσ (fun b _ => hpol b)
    (fun _ _ _ _ _ _ => rfl) Poss hPoss hU n b hb

end Mind
end SafeAgents
