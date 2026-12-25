import SafeAgents.Power.TrajCountSeq
import SafeAgents.Power.TrajCountRank
import SafeAgents.Power.Axioms.Capability

/-!
# Trial: the weighted trajectory count and its agreement theorem (Phase B, task 3.2 (b))

The count of a human `h` on a finite world model `W` with the record `H`, defined by its count
kernel at the finest resolution (the cells are the single states, the aims are the states).

* **Definitions, for review** (plan rule 37): the states of positive importance
  (`WorldModel.posStates`), the step capability towards one state (`HumanModel.aimStep`,
  Assumption T: the policy for the one target), the weight of one step of the count kernel
  (`HumanModel.trajStep`), the count kernel (`HumanModel.trajKernel`), the count
  (`HumanModel.trajCount`), and the contribution of a goal with a natural exponent
  (`powContribution`).
* **`V = 1 + K_h V`** (`HumanModel.trajCount_eq`): the count is an instance of the linear core.
* **The agreement theorem** (`HumanModel.trajCount_hasIntegral`, from the form with a general
  contribution function `HumanModel.trajCount_hasIntegral_of`): the count at `x` is the integral
  over the trajectory goal set at the finest resolution of the contributions
  `μ(g) · (C(g)/μ(g))^ζ` (`= μ(g)^(1−ζ) · C(g)^ζ`, `powContribution_eq_zpow`), with the boundary
  values 0; the count kernel is 0 at the states of importance 0 by its definition.
* **Volume 1** (`HumanModel.trajCount_hasIntegral_unweighted`): the count is `∑_g C(g)^ζ`.

**Status**: every theorem is proved in Lean, with the standard axioms only; the statements stay
in `Trial/` because the definitions are for review. The exponent `ζ` is a natural number at
least 1 here (the exact layer); the form with a general contribution function is the entry for
real exponents.

The trial imports `SafeAgents.Power.TrajCountSeq`, `SafeAgents.Power.TrajCountRank` and
`SafeAgents.Power.Axioms.Capability`.
-/

namespace SafeAgents

variable {S : GameSig} {X K F : Type}

/-! ## The definitions -/

/-- **The states of positive importance**: the list, without repetitions, of the states `a`
with `Ψ({a}) > 0`, where `Ψ` is the importance measure of `W`.  Why this form: the count kernel
is 0 at the states of importance 0, so it is listed over these states only, and the trajectory
goals at the finest resolution are exactly the lists over them.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order in which positivity is decided
* `[DecidableEq X]`: equality of states is decidable
* `W`: the world model, read for its importance measure Ψ only

The result is the list of those states. -/
def WorldModel.posStates [Field K] [LinearOrder K] [DecidableEq X] (W : WorldModel S X K) :
    List X :=
  W.importance.points.dedup.filter fun a => decide (0 < W.importance.weight a)

/-- **The step capability towards one state** `q_h(a | x)`: the weight of the state `a` under
the kernel to the next waypoint from `x`, when `h` aims at `a` (the closed policy
`H.aimed G π h a`).  Why this form: under Assumption T (ruling 19) a sequence goal is pursued
one target at a time, so the step towards `a` is taken under the policy for the one target `a`;
it is the capability of the one-step trajectory goal `[a]` with boundary values 0
(`HumanModel.aimStep_eq_seqCap`).

* `S`, `F`, `X`, `K`: the signature, the goal families of the record, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `H`: the record, whose aims are the states
* `G`: the event game form
* `w`: the weight of every move (the metric's discounting)
* `π`: the profile of the modeller's own movers
* `h`: the human
* `x`: the start
* `a`: the target state

The result is a scalar. -/
noncomputable def HumanModel.aimStep [Semiring K] (H : HumanModel S F X X K)
    (G : EventGameForm S X K) (w : Move S X → K) (π : Profile S K) (h : S.M) (x a : X) : K :=
  G.nextWaypointAt w (H.aimed G π h a) x a

/-- **The weight of one step of the count kernel**:
`K_h(x, a) = κ(Ψ({a})/p₀, q_h(a | x))`, the contribution `κ` of a goal with the volume
`Ψ({a})/p₀` of the cell `{a}` and the capability `q_h(a | x)` of the step.  With
`κ(μ, C) = μ^(1−ζ) · C^ζ` it is the kernel `μ([a])^(1−ζ) · q(a | x)^ζ` of the specification
(`notes/model-design.md`, Section 5.4).  Why a general `κ`: the exponent is a natural number on
the exact layer and a real number over ℝ; the two contributions are instances.

* `S`, `F`, `X`, `K`: the signature, the goal families of the record, the states and the scalars
* `[Field K]`: the scalars form a field
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose aims are the states
* `W`: the world model
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `κ`: the contribution function: `κ μ C` for a goal of volume `μ` and capability `C`
* `p₀`: the reference mass
* `x`: the start
* `a`: the target state

The result is a scalar. -/
noncomputable def HumanModel.trajStep [Field K] [DecidableEq X] (H : HumanModel S F X X K)
    (W : WorldModel S X K) (w : Move S X → K) (π : Profile S K) (h : S.M) (κ : K → K → K)
    (p₀ : K) (x a : X) : K :=
  κ (W.importance.weight a / p₀) (H.aimStep W.toEventGameForm w π h x a)

/-- **The count kernel** `K_h` of the human `h`, as data: from `x`, the weighted list over the
states `a` of positive importance with the weights `K_h(x, a)` (`HumanModel.trajStep`).  A state
of importance 0 is not listed: `K_h(x, a) = 0` where `Ψ({a}) = 0`.

* `S`, `F`, `X`, `K`: the signature, the goal families of the record, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order in which positivity is decided
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose aims are the states
* `W`: the world model
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `κ`: the contribution function
* `p₀`: the reference mass

The result is a finite kernel on the states, given by data. -/
noncomputable def HumanModel.trajKernel [Field K] [LinearOrder K] [DecidableEq X]
    (H : HumanModel S F X X K) (W : WorldModel S X K) (w : Move S X → K) (π : Profile S K)
    (h : S.M) (κ : K → K → K) (p₀ : K) : FinKernel K X X := fun x =>
  FinDist.ofFn W.posStates (H.trajStep W w π h κ p₀ x)

/-- **The weighted trajectory count** `V_h` of the human `h`: the solution of `V = 1 + K_h V`
for the count kernel `K_h` (`HumanModel.trajKernel`), an instance of the linear core
(`linSolve`).  In a formula: `V_h(x) = ∑_n (K_h^n 1)(x)`, the sum over the sequences of states
of positive importance of the products of the step weights (`HumanModel.trajCount_eq`,
`linSolve_one_eq_sum_pathWeight`).  It is defined at the finest resolution; the agreement
theorem (`HumanModel.trajCount_hasIntegral`) says that it is the integral over the trajectory
goals of their contributions.

* `S`, `F`, `X`, `K`: the signature, the goal families of the record, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order in which positivity is decided
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose aims are the states
* `W`: the world model
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `κ`: the contribution function
* `p₀`: the reference mass

The result is the count as a function of the state. -/
noncomputable def HumanModel.trajCount [Field K] [LinearOrder K] [DecidableEq X]
    (H : HumanModel S F X X K) (W : WorldModel S X K) (w : Move S X → K) (π : Profile S K)
    (h : S.M) (κ : K → K → K) (p₀ : K) : X → K :=
  linSolve W.rank (fun _ => 1) (H.trajKernel W w π h κ p₀).toKern

/-- **The contribution of a goal to the count, with a natural exponent**:
`μ · (C/μ)^ζ` for the volume `μ` and the capability `C` of the goal; for `μ ≠ 0` it is
`μ^(1−ζ) · C^ζ` (`powContribution_eq_zpow`).  Why this form: it needs no negative power, and
it is the first form of the specification (`notes/model-design.md`, Section 5.4).

* `K`: the scalars
* `[Field K]`: the scalars form a field
* `ζ`: the exponent, a natural number
* `μ`: the volume of the goal
* `C`: the capability of the goal

The result is a scalar. -/
def powContribution [Field K] (ζ : ℕ) (μ C : K) : K := μ * (C / μ) ^ ζ

/-- the legs of the trajectory goal `l` at the finest resolution: for each state `a` of `l`,
the closed policy in which `h` aims at `a`, with the cell `{a}`.

* `S`, `F`, `X`, `K`: the signature, the goal families of the record, the states and the scalars
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose aims are the states
* `G`: the event game form
* `π`: the profile of the modeller's own movers
* `h`: the human
* `l`: the trajectory goal, a list of states

The result is the list of the legs. -/
def HumanModel.trajLegs [DecidableEq X] (H : HumanModel S F X X K) (G : EventGameForm S X K)
    (π : Profile S K) (h : S.M) (l : List X) : List (EventGameForm.Leg S X K) :=
  (l.map (H.aimed G π h)).zip (l.map fun s y => decide (y = s))

/-! ## The contribution with a natural exponent -/

/-- the contribution is `μ^(1−ζ) · C^ζ` for a volume other than 0.

* `K`: the scalars
* `[Field K]`: the scalars form a field
* `ζ`: the exponent
* `μ`: the volume
* `C`: the capability
* `hμ`: `μ ≠ 0`

The result is `powContribution ζ μ C = μ ^ (1 - (ζ : ℤ)) * C ^ ζ`. -/
theorem powContribution_eq_zpow [Field K] (ζ : ℕ) {μ : K} (C : K) (hμ : μ ≠ 0) :
    powContribution ζ μ C = μ ^ (1 - (ζ : ℤ)) * C ^ ζ := by
  rw [powContribution, div_pow, zpow_sub₀ hμ, zpow_one, zpow_natCast]
  ring

/-- the contribution of volume 1 and capability 1 is 1.

* `K`: the scalars
* `[Field K]`: the scalars form a field
* `ζ`: the exponent

The result is `powContribution ζ 1 1 = 1`. -/
theorem powContribution_one_one [Field K] (ζ : ℕ) : powContribution ζ (1 : K) 1 = 1 := by
  simp [powContribution]

/-- the contribution of capability 0 is 0, for an exponent at least 1.

* `K`: the scalars
* `[Field K]`: the scalars form a field
* `ζ`: the exponent
* `hζ`: `1 ≤ ζ`
* `μ`: the volume

The result is `powContribution ζ μ 0 = 0`. -/
theorem powContribution_zero [Field K] {ζ : ℕ} (hζ : 1 ≤ ζ) (μ : K) :
    powContribution ζ μ 0 = 0 := by
  rw [powContribution, zero_div, zero_pow (by omega), mul_zero]

/-- the contribution is multiplicative in the pair (volume, capability).

* `K`: the scalars
* `[Field K]`: the scalars form a field
* `ζ`: the exponent
* `μ₁`, `μ₂`: two volumes
* `c₁`, `c₂`: two capabilities

The result is
`powContribution ζ (μ₁ * μ₂) (c₁ * c₂) = powContribution ζ μ₁ c₁ * powContribution ζ μ₂ c₂`. -/
theorem powContribution_mul [Field K] (ζ : ℕ) (μ₁ μ₂ c₁ c₂ : K) :
    powContribution ζ (μ₁ * μ₂) (c₁ * c₂)
      = powContribution ζ μ₁ c₁ * powContribution ζ μ₂ c₂ := by
  simp only [powContribution]
  rw [mul_div_mul_comm, mul_pow]
  ring

/-! ## The states of positive importance -/

/-- membership in `WorldModel.posStates`: the states of positive importance.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order in which positivity is decided
* `[DecidableEq X]`: equality of states is decidable
* `W`: the world model
* `a`: the state

The result is `a ∈ W.posStates ↔ 0 < W.importance.weight a`. -/
theorem WorldModel.mem_posStates [Field K] [LinearOrder K] [DecidableEq X]
    (W : WorldModel S X K) {a : X} : a ∈ W.posStates ↔ 0 < W.importance.weight a := by
  simp only [WorldModel.posStates, List.mem_filter, List.mem_dedup, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hn
  rw [FinDist.weight_eq_zero_of_not_mem_points _ _ hn] at h
  exact lt_irrefl _ h

/-- `WorldModel.posStates` has no repetitions.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order in which positivity is decided
* `[DecidableEq X]`: equality of states is decidable
* `W`: the world model

The result is `W.posStates.Nodup`. -/
theorem WorldModel.posStates_nodup [Field K] [LinearOrder K] [DecidableEq X]
    (W : WorldModel S X K) : W.posStates.Nodup :=
  (List.nodup_dedup _).filter _

/-! ## `V = 1 + K_h V` -/

/-- the step capability towards `a` is the capability of the one-step trajectory goal `[a]`
with the boundary values 0.

* `S`, `F`, `X`, `K`: the signature, the goal families of the record, the states and the scalars
* `[Semiring K]`: the scalars form a semiring
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose aims are the states
* `G`: the event game form
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `hG`: the rank law of `G`
* `hσ`: every aimed policy charges menu actions only
* `x`: the start
* `a`: the target state

The result is `H.aimStep G w π h x a = G.seqCap w (H.trajLegs G π h [a]) (fun _ _ => 0) x`. -/
theorem HumanModel.aimStep_eq_seqCap [Semiring K] [DecidableEq X] (H : HumanModel S F X X K)
    (G : EventGameForm S X K) (w : Move S X → K) (π : Profile S K) (h : S.M)
    (hG : G.RankLaw) (hσ : ∀ a, (H.aimed G π h a).OnMenu G) (x a : X) :
    H.aimStep G w π h x a = G.seqCap w (H.trajLegs G π h [a]) (fun _ _ => 0) x := by
  have h1 : G.seqCap w (H.trajLegs G π h [a]) (fun _ _ => 0) x
      = G.nextWaypointAt w (H.aimed G π h a) x a * G.seqCap w [] (fun _ _ => 0) a :=
    G.seqCap_cons_point hG w (H.aimed G π h a) a [] (hσ a) (fun _ hl => absurd hl (by simp)) x
  rw [h1, G.seqCap_nil, mul_one]
  rfl

/-- **A step of nonzero weight lowers the rank**, for a contribution function that is 0 at
the capability 0.

* `S`, `F`, `X`, `K`: the signature, the goal families of the record, the states and the scalars
* `[Field K]`: the scalars form a field
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose aims are the states
* `W`: the world model
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `κ`: the contribution function
* `p₀`: the reference mass
* `hG`: the rank law of `W`
* `hσ`: every aimed policy charges menu actions only
* `hκ0`: `κ μ 0 = 0` for every `μ`
* `x`, `a`: the start and the target of the step
* `hne`: the weight of the step is not 0

The result is `W.rank a < W.rank x`. -/
theorem HumanModel.trajStep_rank_lt [Field K] [DecidableEq X] (H : HumanModel S F X X K)
    (W : WorldModel S X K) (w : Move S X → K) (π : Profile S K) (h : S.M) (κ : K → K → K)
    (p₀ : K) (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    (hκ0 : ∀ μ, κ μ 0 = 0) (x a : X) (hne : H.trajStep W w π h κ p₀ x a ≠ 0) :
    W.rank a < W.rank x := by
  refine W.toEventGameForm.nextWaypointAt_rank_lt hG w _ (hσ a) x a fun hq => hne ?_
  show κ _ (W.toEventGameForm.nextWaypointAt w (H.aimed W.toEventGameForm π h a) x a) = 0
  rw [hq, hκ0]

/-- **`V = 1 + K_h V`**: the weighted trajectory count is the solution of the linear system of
its count kernel.  In a formula: `V_h(x) = 1 + ∑_{a : Ψ({a}) > 0} K_h(x, a) · V_h(a)`.

* `S`, `F`, `X`, `K`: the signature, the goal families of the record, the states and the scalars
* `[Field K]`, `[LinearOrder K]`: the scalars, with the order in which positivity is decided
* `[DecidableEq X]`: equality of states is decidable
* `H`: the record, whose aims are the states
* `W`: the world model
* `w`: the weight of every move
* `π`: the profile of the modeller's own movers
* `h`: the human
* `κ`: the contribution function
* `p₀`: the reference mass
* `hG`: the rank law of `W`
* `hσ`: every aimed policy charges menu actions only
* `hκ0`: `κ μ 0 = 0` for every `μ`
* `x`: the state

The result is that equation. -/
theorem HumanModel.trajCount_eq [Field K] [LinearOrder K] [DecidableEq X]
    (H : HumanModel S F X X K) (W : WorldModel S X K) (w : Move S X → K) (π : Profile S K)
    (h : S.M) (κ : K → K → K) (p₀ : K) (hG : W.toEventGameForm.RankLaw)
    (hσ : ∀ a, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm)
    (hκ0 : ∀ μ, κ μ 0 = 0) (x : X) :
    H.trajCount W w π h κ p₀ x
      = 1 + (W.posStates.map fun a =>
          H.trajStep W w π h κ p₀ x a * H.trajCount W w π h κ p₀ a).sum :=
  linSolve_one_ofFn_eq W.rank (H.trajStep W w π h κ p₀) W.posStates
    (fun x a _ => H.trajStep_rank_lt W w π h κ p₀ hG hσ hκ0 x a) x

end SafeAgents
