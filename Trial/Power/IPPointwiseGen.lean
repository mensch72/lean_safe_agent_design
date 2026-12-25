import SafeAgents.Power.Axioms.Capability
import SafeAgents.Power.Axioms.Parallel
import Trial.Power.IPPointwise

/-!
# Individual power, pointwise, for any goal set (trial, general layer)

Task 3.2 (a) of the plan (Phase B): "the paper's `I_h` for any goal set, computed pointwise
from the GAC values".  On the general layer a goal set has a carrier, which need not be listed,
and a volume for each goal (`GoalSet`).  `notes/model-design.md` (Sections 5.4 and 6.6) reads
the sum of the paper's equation (2) as the integral over the goal set of the contributions
`μ(g) · (C(g)/μ(g))^ζ = μ(g)^(1−ζ) · C(g)^ζ` of its goals.

* `goalContribution`: the contribution of one goal, for a natural exponent, over a division
  ring; for the volume `1` it is `C^z` (`goalContribution_one`), and for `z + 1` it is
  `C^(z+1) / μ^z` (`goalContribution_succ`).
* `GoalSet.IsPowerCount`: the count-level individual power of a goal set, as a relation between
  the values of capability at one state (`cap g` for each goal label) and the count: the
  integral `GoalFamily.HasIntegral` of the contributions.  `HumanModel.IsPowerCount` is the
  instance for the capability `HumanModel.cap` of the library, the linear metric.
* Laws: the count is unique (`GoalSet.IsPowerCount.unique`); it depends on the capabilities
  only through their values at the goals of the carrier (`GoalSet.isPowerCount_congr`); for a
  listed carrier it is the sum of the contributions (`GoalSet.isPowerCount_of_listed`); for an
  unweighted listed goal set it is the paper's sum `listPowSum` (`GoalSet.isPowerCount_unweighted`)
  and at least `1` if some goal is certain (`GoalSet.one_le_of_isPowerCount`).
* Over `ℝ`: an individual power object of the paper's form on the general layer
  (`IPSumFormGen` with `x ↦ x^z` and `y ↦ lam · ld y`) is `lam · ld` of the count
  (`ipPointwise_gen_form`).

The definitions are for review (plan rule 37).  The note is `notes/phase-b-ip-lp.md`.
-/

namespace SafeAgents

variable {S : GameSig} {Γ A X K D : Type}

/-! ### The contribution of a goal -/

/-- **The contribution of a goal to the count**: `μ · (c/μ)^z`, for a goal with the volume `μ`
and the capability `c`.  It is the volume times the `z`-th power of the capability per unit of
volume, so that merging goals of equal capability per volume adds their contributions
(`notes/model-design.md`, Section 5.4).  For `μ = 1` it is `c^z`, the summand of the EMPO
paper's individual power.

* `K`: the scalars (implicit)
* `[DivisionRing K]`: the arithmetic of the scalars, with division
* `z`: the exponent `ζ`, a natural number
* `μ`: the volume of the goal
* `c`: the capability for the goal

The result is `μ * (c / μ) ^ z`, a scalar. -/
def goalContribution [DivisionRing K] (z : ℕ) (μ c : K) : K := μ * (c / μ) ^ z

/-- The contribution of a goal of volume `1` is the power of the capability.

* `K`: the scalars (implicit)
* `[DivisionRing K]`: the arithmetic of the scalars
* `z`: the exponent
* `c`: the capability

The result is `goalContribution z 1 c = c ^ z`. -/
theorem goalContribution_one [DivisionRing K] (z : ℕ) (c : K) :
    goalContribution z 1 c = c ^ z := by
  unfold goalContribution
  rw [div_one, one_mul]

/-- **The contribution in the form `μ^(1−ζ) · c^ζ`**, for the exponent `ζ = z + 1` and a volume
that is not `0`.

* `K`: the scalars (implicit)
* `[Field K]`: the scalars form a field
* `z`: the exponent minus one
* `μ`: the volume (implicit)
* `hμ`: `μ ≠ 0`
* `c`: the capability

The result is `goalContribution (z + 1) μ c = c ^ (z + 1) / μ ^ z`. -/
theorem goalContribution_succ [Field K] (z : ℕ) {μ : K} (hμ : μ ≠ 0) (c : K) :
    goalContribution (z + 1) μ c = c ^ (z + 1) / μ ^ z := by
  unfold goalContribution
  rw [div_pow, pow_succ μ z, ← mul_div_assoc, mul_comm μ, mul_div_mul_right _ _ hμ]

/-! ### Integrals over a goal family (devices) -/

/-- The integral over a goal family reads the integrand only at the goals of the carrier.

* `Γ`, `A`: the goal labels and the aims (implicit)
* `Mn`: the kind of meaning of the family (implicit)
* `V`: the values of the integrand (implicit)
* `[AddCommMonoid V]`: the sums of values
* `𝒢`: the goal family (implicit)
* `f`, `f'`: the integrands (implicit)
* `hff`: `f` and `f'` agree at every goal of the carrier
* `v`: the value (implicit)
* `h`: the integral of `f` is `v`

The result is that the integral of `f'` is `v`. -/
theorem GoalFamily.hasIntegral_congr {Mn V : Type} [AddCommMonoid V] {𝒢 : GoalFamily Γ A Mn}
    {f f' : Γ → V} (hff : ∀ g, 𝒢.carrier g → f g = f' g) {v : V} (h : 𝒢.HasIntegral f v) :
    𝒢.HasIntegral f' v := by
  obtain ⟨l, hnd, hl, hsupp, hsum⟩ := h
  refine ⟨l, hnd, hl, fun g hg hne => hsupp g hg ?_, ?_⟩
  · rw [hff g hg]
    exact hne
  · rw [← hsum]
    exact congrArg List.sum (List.map_congr_left fun g hg => (hff g (hl g hg)).symm)

/-- The integral over a goal family whose carrier is listed is the sum over the list.

* `Γ`, `A`: the goal labels and the aims (implicit)
* `Mn`: the kind of meaning of the family (implicit)
* `V`: the values of the integrand (implicit)
* `[AddCommMonoid V]`: the sums of values
* `𝒢`: the goal family (implicit)
* `gl`: the list of the goals (implicit)
* `hnd`: `gl` has no repetitions
* `hgl`: the goals of the carrier are exactly the entries of `gl`
* `f`: the integrand

The result is `𝒢.HasIntegral f (gl.map f).sum`. -/
theorem GoalFamily.hasIntegral_of_listed {Mn V : Type} [AddCommMonoid V]
    {𝒢 : GoalFamily Γ A Mn} {gl : List Γ} (hnd : gl.Nodup)
    (hgl : ∀ g, 𝒢.carrier g ↔ g ∈ gl) (f : Γ → V) : 𝒢.HasIntegral f (gl.map f).sum :=
  ⟨gl, hnd, fun g hg => (hgl g).2 hg, fun g hg _ => (hgl g).1 hg, rfl⟩

/-! ### The count of a goal set -/

/-- **The count-level individual power of a goal set, as a relation**: `v` is the integral over
the goal set `𝒢` of the contributions `μ(g) · (C(g)/μ(g))^z` of its goals, where `cap g` is the
capability for the goal `g` at the state considered.  It is the argument of the logarithm in the
EMPO paper's individual power, for any goal set with volumes; it reads the capabilities at one
state only (pointwise).  It is a relation because the carrier of a goal set need not be finite:
the integral exists when only finitely many goals contribute.

* `Γ`, `A`, `X`, `K`: the goal labels, the aims, the states and the scalars (implicit)
* `[DivisionRing K]`: the arithmetic of the scalars, with division
* `𝒢`: the goal set
* `z`: the exponent `ζ`, a natural number
* `cap`: the capability for each goal label, at one state
* `v`: the claimed count

The result is a proposition. -/
def GoalSet.IsPowerCount [DivisionRing K] (𝒢 : GoalSet Γ A X K) (z : ℕ) (cap : Γ → K) (v : K) :
    Prop :=
  𝒢.HasIntegral (fun g => goalContribution z (𝒢.volume g) (cap g)) v

/-- **The count-level individual power of a human of the record**, for the capability of the
library (the linear metric `HumanModel.cap`): `GoalSet.IsPowerCount` of the goal set of `h` with
the capabilities at the state `x`.

* `S`: the signature of the model (implicit)
* `Γ`, `A`, `X`, `K`: the goal labels, the aims, the states and the scalars (implicit)
* `D`: the type of the laws of waiting times of the form (implicit)
* `[Field K]`: the scalars form a field
* `H`: the modeller's record, whose goal families are goal sets with volume
* `G`: the event game form evaluated
* `w`: the weight of every move (the discounting)
* `π`: the own policy
* `h`: the human
* `cont`: the continuation values at terminal states, as in `HumanModel.capability`
* `z`: the exponent `ζ`, a natural number
* `x`: the state
* `v`: the claimed count

The result is a proposition. -/
def HumanModel.IsPowerCount [Field K] (H : HumanModel S (GoalSet Γ A X K) A X K)
    (G : EventGameForm S X K D) (w : Move S X → K) (π : Profile S K) (h : S.M)
    (cont : X → ℕ → K) (z : ℕ) (x : X) (v : K) : Prop :=
  (H.goals h).IsPowerCount z (fun g => H.cap G w π h cont g x) v

/-- The count of a goal set is unique.

* `Γ`, `A`, `X`, `K`: as in `GoalSet.IsPowerCount` (implicit)
* `[DivisionRing K]`: the arithmetic of the scalars
* `𝒢`: the goal set (implicit)
* `z`: the exponent (implicit)
* `cap`: the capabilities (implicit)
* `v`, `v'`: two counts (implicit)
* `h`, `h'`: both are counts of `𝒢` for `cap`

The result is `v = v'`. -/
theorem GoalSet.IsPowerCount.unique [DivisionRing K] {𝒢 : GoalSet Γ A X K} {z : ℕ}
    {cap : Γ → K} {v v' : K} (h : 𝒢.IsPowerCount z cap v) (h' : 𝒢.IsPowerCount z cap v') :
    v = v' :=
  GoalFamily.HasIntegral.unique h h'

/-- **The count is computed from the capabilities at the goals of the set**: capabilities that
agree at every goal of the carrier have the same count.

* `Γ`, `A`, `X`, `K`: as in `GoalSet.IsPowerCount` (implicit)
* `[DivisionRing K]`: the arithmetic of the scalars
* `𝒢`: the goal set (implicit)
* `z`: the exponent (implicit)
* `cap`, `cap'`: the capabilities (implicit)
* `hcc`: they agree at every goal of the carrier
* `v`: the count (implicit)
* `h`: `v` is the count for `cap`

The result is that `v` is the count for `cap'`. -/
theorem GoalSet.isPowerCount_congr [DivisionRing K] {𝒢 : GoalSet Γ A X K} {z : ℕ}
    {cap cap' : Γ → K} (hcc : ∀ g, 𝒢.carrier g → cap g = cap' g) {v : K}
    (h : 𝒢.IsPowerCount z cap v) : 𝒢.IsPowerCount z cap' v :=
  GoalFamily.hasIntegral_congr (f := fun g => goalContribution z (𝒢.volume g) (cap g))
    (f' := fun g => goalContribution z (𝒢.volume g) (cap' g))
    (fun g hg => congrArg (goalContribution z (𝒢.volume g)) (hcc g hg)) h

/-- **The count of a goal set with a listed carrier** is the sum of the contributions.

* `Γ`, `A`, `X`, `K`: as in `GoalSet.IsPowerCount` (implicit)
* `[DivisionRing K]`: the arithmetic of the scalars
* `𝒢`: the goal set
* `z`: the exponent
* `cap`: the capabilities
* `gl`: the list of the goals (implicit)
* `hnd`: `gl` has no repetitions
* `hgl`: the goals of the carrier are exactly the entries of `gl`

The result is `IsPowerCount` with the value `∑_{g ∈ gl} μ(g) · (cap g / μ(g))^z`. -/
theorem GoalSet.isPowerCount_of_listed [DivisionRing K] (𝒢 : GoalSet Γ A X K) (z : ℕ)
    (cap : Γ → K) {gl : List Γ} (hnd : gl.Nodup) (hgl : ∀ g, 𝒢.carrier g ↔ g ∈ gl) :
    𝒢.IsPowerCount z cap (gl.map fun g => goalContribution z (𝒢.volume g) (cap g)).sum :=
  GoalFamily.hasIntegral_of_listed hnd hgl _

/-- **The count of an unweighted listed goal set is the paper's sum** `∑_g C^z`, the power sum
of the list of capabilities.

* `Γ`, `A`, `X`, `K`: as in `GoalSet.IsPowerCount` (implicit)
* `[DivisionRing K]`: the arithmetic of the scalars
* `𝒢`: the goal set
* `h𝒢`: every goal of the carrier has the volume `1`
* `z`: the exponent
* `cap`: the capabilities
* `gl`: the list of the goals (implicit)
* `hnd`: `gl` has no repetitions
* `hgl`: the goals of the carrier are exactly the entries of `gl`

The result is `IsPowerCount` with the value `listPowSum z (gl.map cap)`. -/
theorem GoalSet.isPowerCount_unweighted [DivisionRing K] (𝒢 : GoalSet Γ A X K)
    (h𝒢 : 𝒢.Unweighted) (z : ℕ) (cap : Γ → K) {gl : List Γ} (hnd : gl.Nodup)
    (hgl : ∀ g, 𝒢.carrier g ↔ g ∈ gl) : 𝒢.IsPowerCount z cap (listPowSum z (gl.map cap)) := by
  have h := 𝒢.isPowerCount_of_listed z cap hnd hgl
  have he : (gl.map fun g => goalContribution z (𝒢.volume g) (cap g)).sum =
      listPowSum z (gl.map cap) := by
    simp only [listPowSum, List.map_map, Function.comp_def]
    refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
    rw [h𝒢 g ((hgl g).2 hg), goalContribution_one]
  rw [he] at h
  exact h

/-- **A certain goal gives a count of at least one**, for an unweighted listed goal set and
capabilities that are not negative: the hypothesis that the paper's coverage condition (G1)
provides at a state.

* `Γ`, `A`, `X`, `K`: as in `GoalSet.IsPowerCount` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `𝒢`: the goal set (implicit)
* `h𝒢`: every goal of the carrier has the volume `1`
* `z`: the exponent (implicit)
* `cap`: the capabilities (implicit)
* `gl`: the list of the goals (implicit)
* `hnd`: `gl` has no repetitions
* `hgl`: the goals of the carrier are exactly the entries of `gl`
* `h0`: the capability for every goal of the carrier is `≥ 0`
* `g₀`: a goal (implicit)
* `hg₀`: `g₀` is in the carrier
* `h1`: the capability for `g₀` is `1`
* `v`: the count (implicit)
* `hv`: `v` is the count of `𝒢` for `cap`

The result is `1 ≤ v`. -/
theorem GoalSet.one_le_of_isPowerCount [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {𝒢 : GoalSet Γ A X K} (h𝒢 : 𝒢.Unweighted) {z : ℕ} {cap : Γ → K} {gl : List Γ}
    (hnd : gl.Nodup) (hgl : ∀ g, 𝒢.carrier g ↔ g ∈ gl) (h0 : ∀ g, 𝒢.carrier g → 0 ≤ cap g)
    {g₀ : Γ} (hg₀ : 𝒢.carrier g₀) (h1 : cap g₀ = 1) {v : K} (hv : 𝒢.IsPowerCount z cap v) :
    1 ≤ v := by
  rw [hv.unique (𝒢.isPowerCount_unweighted h𝒢 z cap hnd hgl)]
  refine one_le_listPowSum z (fun x hx => ?_) (List.mem_map.2 ⟨g₀, (hgl g₀).1 hg₀, h1⟩)
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
  exact h0 g ((hgl g).2 hg)

/-! ### Over the reals -/

/-- **Individual power of the paper's form on the general layer is the scaled logarithm of the
count**: if `I` is `lam · ld ∑_g C^ζ` on the domain `𝒟` with the natural exponent `ζ = z`
(`IPSumFormGen`), then at an unweighted listed goal set the count exists and `I` is `lam · ld`
of it.

* `S`: the signature of the model (implicit)
* `Γ`, `X`: the goal labels and the states (implicit)
* `C`: goal-attainment capability on the general layer (implicit)
* `I`: individual power on the general layer (implicit)
* `𝒟`: the domain (implicit)
* `lam`: the scale factor (implicit)
* `z`: the exponent (implicit)
* `hI`: `I` has the form `lam · ld ∑_g C^(z : ℝ)` on `𝒟`
* `W`: the world model (implicit)
* `H`: the modeller's record (implicit)
* `π`: the own policy (implicit)
* `h𝒟`: `(W, H, π)` is in the domain
* `h`: the human
* `x`: the state
* `gl`: the list of the goals of `h` (implicit)
* `hnd`: `gl` has no repetitions
* `hgl`: the goals of `h` are exactly the entries of `gl`
* `hU`: the goal set of `h` is unweighted

The result is a count `v` of the goal set of `h` for the capabilities `C.val W H π h · x`, with
`I.val W H π h x = lam * Real.logb 2 v`. -/
theorem ipPointwise_gen_form {C : GACObject ℝ} {I : IPObject ℝ} {𝒟 : GenDomain ℝ} {lam : ℝ}
    {z : ℕ} (hI : IPSumFormGen C I 𝒟 (fun x => x ^ (z : ℝ)) fun y => lam * Real.logb 2 y)
    {W : WorldModel S X ℝ} {H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ} {π : Profile S ℝ}
    (h𝒟 : 𝒟 W H π) (h : S.M) (x : X) {gl : List Γ} (hnd : gl.Nodup)
    (hgl : ∀ g, (H.goals h).carrier g ↔ g ∈ gl) (hU : (H.goals h).Unweighted) :
    ∃ v, (H.goals h).IsPowerCount z (fun g => C.val W H π h g x) v ∧
      I.val W H π h x = lam * Real.logb 2 v := by
  refine ⟨listPowSum z (gl.map fun g => C.val W H π h g x),
    (H.goals h).isPowerCount_unweighted hU z _ hnd hgl, ?_⟩
  rw [hI W H π h x gl h𝒟 hnd hgl]
  simp only [listPowSum, List.map_map, Function.comp_def, Real.rpow_natCast]

end SafeAgents
