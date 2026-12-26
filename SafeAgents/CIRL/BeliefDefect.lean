import SafeAgents.CIRL.BeliefAlg

/-!
# The defect of a memory as a posterior (plan task 5.3)

Technical lemmas for `SafeAgents/CIRL/BeliefPost.lean` (the proof of `cirlStep_exact`); nothing here
carries a modelling choice.

* **The defect of a memory.**  `postDefect` (the integrand whose mean under a measure is 0 exactly
  if the memory is a posterior of the label), `isPosteriorOf_of_postDefect`,
  `expect_postDefect` (at a belief of mass 1 the mean over the belief is 0).
* **The next belief.**  `expect_mul_eq_zero_of_next` (a mean of 0 under the next belief gives a
  mean of 0 with the likelihood under this one), `weight_nonneg_of_atDraws`.
-/

namespace SafeAgents
namespace CIRL

variable {S : GameSig} {X K D Γ : Type}

/-! ### The defect of a memory -/

/-- the defect of a memory `μ` at the label `θ₀`: `μ(θ₀) − [θ = θ₀]` at the states with memory
`μ` and label `θ`, and 0 elsewhere; its mean under a measure is `μ(θ₀)` times the mass of the
states with memory `μ` minus the mass of those with the label `θ₀` too

* `X`, `K`, `Γ`: the world states, the scalars and the labels
* `[Field K]`: the subtraction
* `[DecidableEq K]`, `[DecidableEq Γ]`: memories and labels are compared
* `μ`: the memory, a belief
* `θ₀`: the label at which the posterior is tested
* `z`: the state (world, label, memory)

The result is an element of `K`. -/
def postDefect [Field K] [DecidableEq K] [DecidableEq Γ] (μ : FinDist K Γ) (θ₀ : Γ)
    (z : (X × Γ) × FinDist K Γ) : K :=
  if z.2 = μ then μ.weight θ₀ - (if z.1.2 = θ₀ then 1 else 0) else 0

/-- the mean of a function under a measure restricted to the states with a memory

* `X`, `K`: the states and the scalars
* `Mem`: the memories
* `[Semiring K]`: the sums and products
* `[DecidableEq Mem]`: memories are compared
* `mem`: the memory of a state
* `j`: the measure
* `μ`: the memory
* `f`: the function

The result is `E_{j restricted to mem = μ}[f] = E_j[1[mem = μ] f]`. -/
theorem expect_fibre {Mem : Type} [Semiring K] [DecidableEq Mem] (mem : X → Mem) (j : Meas K X)
    (μ : Mem) (f : X → K) :
    Meas.expect (Mind.fibre mem j μ) f = Meas.expect j fun y => if mem y = μ then f y else 0 := by
  unfold Meas.expect Mind.fibre
  rw [Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter, Finsupp.sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  show (if mem y = μ then j y • f y else 0) = j y • if mem y = μ then f y else 0
  split_ifs
  · rfl
  · exact (smul_zero _).symm

/-- the weight of a point in an image measure is the mean of an indicator

* `X`, `K`: the states and the scalars
* `Y`: the points of the image
* `[Semiring K]`: the sums and products
* `[DecidableEq Y]`: points are compared
* `f`: the map
* `j`: the measure
* `b`: the point

The result is `(f_* j)(b) = E_j[1[f = b]]`. -/
theorem map_apply_eq_expect {Y : Type} [Semiring K] [DecidableEq Y] (f : X → Y) (j : Meas K X)
    (b : Y) : Meas.map f j b = Meas.expect j fun a => if f a = b then (1 : K) else 0 := by
  rw [Meas.map_eq_bind, Meas.bind_apply]
  refine Meas.expect_congr fun a _ => ?_
  exact Finsupp.single_apply

/-- **a memory whose defects have mean 0 is a posterior**

* `X`, `K`, `Γ`: the world states, the scalars and the labels
* `[Field K]`: the field of the scalars
* `[DecidableEq K]`, `[DecidableEq Γ]`: memories and labels are compared
* `μ`: the memory, a belief
* `j`: the measure on the states (world, label, memory)
* `h`: the mean of the defect of `μ` at every label is 0

The result is that `μ` is a posterior of the law of the label under `j` restricted to the states
with memory `μ`. -/
theorem isPosteriorOf_of_postDefect [Field K] [DecidableEq K] [DecidableEq Γ] (μ : FinDist K Γ)
    (j : Meas K ((X × Γ) × FinDist K Γ)) (h : ∀ θ₀, Meas.expect j (postDefect μ θ₀) = 0) :
    Mind.IsPosteriorOf μ.toFinsupp
      (Meas.map (fun z => z.1.2) (Mind.fibre Prod.snd j μ)) := by
  intro θ₀
  rw [Meas.mass_map, Meas.mass_eq_expect, expect_fibre, map_apply_eq_expect, expect_fibre,
    FinDist.toFinsupp_apply]
  refine sub_eq_zero.1 (Eq.trans ?_ (h θ₀))
  simp only [Meas.expect, Finsupp.sum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold postDefect
  split_ifs <;> ring

/-- at a belief of mass 1 the mean over the belief of the defects at the states with that belief
as memory is 0

* `X`, `K`, `Γ`: the world states, the scalars and the labels
* `[Field K]`: the field of the scalars
* `[DecidableEq K]`, `[DecidableEq Γ]`: memories and labels are compared
* `μ`: the memory whose defect is read
* `θ₀`: the label at which it is read
* `x`: the world state
* `b`: the belief
* `hb`: `b` has mass 1

The result is `E_{θ ∼ b}[postDefect μ θ₀ ((x, θ), b)] = 0`. -/
theorem expect_postDefect [Field K] [DecidableEq K] [DecidableEq Γ] (μ : FinDist K Γ) (θ₀ : Γ)
    (x : X) {b : FinDist K Γ} (hb : b.mass = 1) :
    (b.expect fun θ => postDefect μ θ₀ ((x, θ), b)) = 0 := by
  by_cases h : b = μ
  · subst h
    have e : (fun θ => postDefect b θ₀ ((x, θ), b))
        = fun θ => b.weight θ₀ * 1 + -1 * (if θ = θ₀ then (1 : K) else 0) := by
      funext θ
      simp only [postDefect, ite_true]
      ring
    rw [e, FinDist.expect_add_fun, FinDist.expect_const_mul, FinDist.expect_const_mul,
      ← FinDist.mass_eq_expect, ← FinDist.weight_eq_expect, hb]
    ring
  · have e : (fun θ => postDefect μ θ₀ ((x, θ), b)) = fun _ => (0 : K) :=
      funext fun θ => ite_eq_right h
    rw [e]
    exact expect_zero_fun b

/-! ### The next belief -/

/-- a mean of 0 under the next belief gives a mean of 0 with the likelihood under this belief:
for a belief `b` with a non-negative denotation and a likelihood `g ≥ 0`, if the normalised
reweighting `b′` of `b` by `g` has `E_{b′}[u] = 0` whenever its mass is 1, then `E_b[g u] = 0`
(where the mean likelihood is 0, by non-negativity)

* `K`: the scalars
* `α`: the points (the labels)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `b`: the belief
* `hb`: the denotation of `b` is non-negative
* `g`: the likelihood
* `hg`: `g` is non-negative
* `u`: the integrand
* `h`: the mean of `u` under the next belief is 0 if the next belief has mass 1

The result is `E_b[g · u] = 0`. -/
theorem expect_mul_eq_zero_of_next {α : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {b : FinDist K α} (hb : Meas.NonNeg b.toFinsupp) {g : α → K} (hg : ∀ θ, 0 ≤ g θ) (u : α → K)
    (h : (Mind.normalise (b.reweight g)).mass = 1 →
      (Mind.normalise (b.reweight g)).expect u = 0) :
    (b.expect fun θ => g θ * u θ) = 0 := by
  have ht : (b.reweight g).mass = b.expect g := by
    rw [FinDist.mass_eq_expect, FinDist.expect_reweight]
    simp only [smul_eq_mul, mul_one]
  by_cases h0 : b.expect g = 0
  · exact expect_mul_eq_zero hb hg h0 u
  · have h1 : (Mind.normalise (b.reweight g)).mass = 1 := by
      rw [Mind.normalise_mass, ht, mul_inv_cancel₀ h0]
    have h2 := h h1
    rw [expect_normalise, FinDist.expect_reweight, ht] at h2
    simp only [smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero h0)

/-- a policy at the draws has non-negative weights at every charged draw

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `G`: the event game form
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `x`: the state
* `p`: the draw, an event type and a pre-event state
* `hp`: `p` is charged from `x`
* `a`: the action

The result is `0 ≤ (σ p.1 p.2).weight a`; at an empty menu the weight is 0. -/
theorem weight_nonneg_of_atDraws [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : EventGameForm S X K D} {σ : StatePolicy S X K} (hσ : σ.IsPolicyAtDraws G) {x : X}
    {p : S.E × X} (hp : (G.pre x).Charges p) (a : S.A) : 0 ≤ (σ p.1 p.2).weight a := by
  by_cases hne : G.menuAt p.1 p.2 = []
  · refine le_of_eq (FinDist.weight_eq_zero_of_not_charges _ _ fun hc => ?_).symm
    exact List.not_mem_nil (hne ▸ hσ.onMenu p.1 p.2 a hc)
  · exact weight_nonneg (hσ.prob x p hp hne).1 a

end CIRL
end SafeAgents
