import Trial.Rules.FleetSecrets

/-!
# Two ways to pay for secrets

By `Trial/Rules/FleetSecrets.lean` a robot can cost people power by what it keeps secret, although
its accounts see nothing. Here are two ways to close this gap. With both the promise of the accounts
holds in full for people who do not know the secret.

* **`OpenHier.KeepsSeen.person_ge`: the robot pays for the lottery that people see.** At each choice
  people see a mixture: for each value of the secret the lottery that goes with it, weighted by how
  likely they hold this value after all that has happened (`OpenHier.seenLot`). If the robot pays
  from its account what this mixture takes from a person, and the account holds at most `a`, the
  person has at least `1 − a` times the number `V` under the plan. Somebody has to follow what
  people believe.
* **`OpenHier.KeepsLot.secret_ge`: the robot pays for the goal that suffers most.** At each choice
  it pays the greatest share that its lottery takes from the chance of any single waypoint
  (`OpenHier.chanceLoss`), for the true value of the secret only. If the accounts hold at most `a`,
  the person has at least `(1 − a)^ζ` times the number `V` under the plan, **whatever he or she
  believes about the secret**. In bits the loss is at most `log₂(1/(1 − a))`
  (`OpenHier.KeepsLot.secret_bits_ge`).
* **`Team.Affords.secret_chances`, `Team.Affords.secretP_chances`**: the second way works for a
  fleet in which each robot has its own account and its own secret, for each person and for the
  power of all.

The second way is strict: who blocks any single way of a person completely has to pay the whole
account. In the example `SecretDoors` the robot could open another door than that of the plan only
with a small chance. The first way charges there what the secret really costs.

Definitions: `OpenHier.seenLot`, `OpenHier.KeepsSeen`, `OpenHier.chanceLoss`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset Responsibility

namespace OpenHier

variable {H A Ar ι M Ω : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}

/-! ### The robot pays for the lottery that people see -/

/-- **The lottery that people see** if they do not know the secret: the mean of the lotteries for
its values, with their weights.

* `Ar`, `Ω`: the robot's actions, and the values of the secret (implicit)
* `[Fintype Ω]`: the secret has finitely many values
* `p`: the lottery for each value
* `ν`: the weight of each value
* `a`: the action

The result is the chance of this action. -/
noncomputable def seenLot [Fintype Ω] (p : Ω → Ar → ℝ) (ν : Ω → ℝ) (a : Ar) : ℝ :=
  (∑ w, ν w * p w a) / ∑ w, ν w

/-- The chance to reach a waypoint, for the lottery that people see.

* `H`, `A`, `Ar`, `ι`, `Ω`, `St`: the players, their actions, the robot's actions, the names of the
  models, the values of the secret, the states of each model (implicit)
* `N`: the data (implicit)
* `[Fintype Ω]`: the secret has finitely many values
* `p`: the lottery for each value
* `ν`, `hν`: the weight of each value; none is negative
* `h`, `ix`, `y`: the person, the present model with its state, and the waypoint

The result is an equation. -/
theorem wayChance_seenLot [Fintype Ω] (p : Ω → Ar → ℝ) {ν : Ω → ℝ} (hν : ∀ w, 0 ≤ ν w) (h : H)
    (ix : Σ i, St i) (y : Option A × St ix.1) :
    ∑ w, ν w * N.wayChance (p w) h ix y = (∑ w, ν w) * N.wayChance (seenLot p ν) h ix y := by
  rcases (Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => hν w).eq_or_lt with h0 | h0
  · have h1 : ∀ w, ν w = 0 := fun w =>
      (Finset.sum_eq_zero_iff_of_nonneg fun w _ => hν w).1 h0.symm w (Finset.mem_univ w)
    simp [h1]
  · unfold wayChance seenLot
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ h0.ne', Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => (mul_assoc _ _ _).symm

/-- **The robot keeps an account of what people see.** What is left in it may depend on the contents
of the memories for all values of the secret, and on how likely a person holds each value after what
has happened. Each lottery is paid as people see it.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: the players, their actions, the robot's actions, the names of
  the models, what the memory can hold, the values of the secret, the states of each model
  (implicit)
* `N`: the data
* `[Fintype Ω]`: the secret has finitely many values
* `up`: how the memory changes after a situation, for each value of the secret
* `q`: the robot's behaviour for each value of the secret and each content of its memory
* `h`: the person
* `I`: which memories and weights can arise
* `cost`: what a lottery costs in a situation
* `left`: what is left in the account

The result is a structure of propositions. -/
structure KeepsSeen [Fintype Ω] (N : OpenHier H A Ar ι St) (up : Ω → M → Sit ι St → M)
    (q : Ω → M → Sit ι St → Ar → ℝ) (h : H) (I : (Ω → M) → (Ω → ℝ) → Prop)
    (cost : Sit ι St → (Ar → ℝ) → ℝ) (left : (Ω → M) → (Ω → ℝ) → ℝ) : Prop where
  /-- no weight is negative -/
  weight : ∀ m ν, I m ν → ∀ w, 0 ≤ ν w
  /-- what is left is not negative -/
  nonneg : ∀ m ν, I m ν → 0 ≤ left m ν
  /-- each lottery can be paid -/
  affords : ∀ m ν s, I m ν → N.Moves s → cost s (seenLot (fun w => q w (m w) s) ν) ≤ left m ν
  /-- what follows is among what can arise -/
  stays : ∀ m ν ix rest, I m ν → N.Moves (ix :: rest) → ∀ y ∈ (N.base.model ix.1).ways h ix.2,
    I (fun w => up w (m w) (ix :: rest))
      fun w => ν w * N.wayChance (q w (m w) (ix :: rest)) h ix y
  /-- each lottery is paid -/
  pays : ∀ m ν ix rest, I m ν → N.Moves (ix :: rest) → ∀ y ∈ (N.base.model ix.1).ways h ix.2,
    cost (ix :: rest) (seenLot (fun w => q w (m w) (ix :: rest)) ν) +
      left (fun w => up w (m w) (ix :: rest))
        (fun w => ν w * N.wayChance (q w (m w) (ix :: rest)) h ix y) ≤ left m ν

/-- **The promise if the robot pays for the lottery that people see**: a person who does not know
the secret has at least the share `1 − left` of the number `V` under the plan.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `KeepsSeen` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`, `h`: as in `KeepsSeen` (implicit)
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `d`, `hd`: the default plan; its action is on the menu
* `I`, `left`, `hk`: which memories and weights can arise, and what is left in the account of what
  people see
* `hq`: for no value of the secret the robot has negative chances
* `h1`: never more than the whole is in the account
* `s`: the situation

The result is an inequality for all memories and weights that can arise. If the weights are a law,
their sum is 1, and the factor with the power `ζ` is 1. -/
theorem KeepsSeen.person_ge [Fintype Ω] {up : Ω → M → Sit ι St → M}
    {q : Ω → M → Sit ι St → Ar → ℝ} {h : H} (hN : N.Ok) (hS : N.Sound) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {I : (Ω → M) → (Ω → ℝ) → Prop}
    {left : (Ω → M) → (Ω → ℝ) → ℝ} (hk : N.KeepsSeen up q h I (N.personLoss d h) left)
    (hq : ∀ w m s, N.Moves s → ∀ a, 0 ≤ q w m s a) (h1 : ∀ m ν, I m ν → left m ν ≤ 1)
    (s : Sit ι St) : ∀ m ν, I m ν →
      (1 - left m ν) * ((∑ w, ν w) ^ N.par.ζ * N.V (keepTo d) h s) ≤ N.secretV up q h s m ν := by
  have hV : ∀ s, 0 < N.V (keepTo d) h s := fun s =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  have hp : ∀ m ν, I m ν → 0 ≤ (∑ w, ν w) ^ N.par.ζ := fun m ν hm =>
    Real.rpow_nonneg (Finset.sum_nonneg fun w _ => hk.weight m ν hm w) _
  refine hier_induction hN (T := fun s => ∀ m ν, I m ν →
      (1 - left m ν) * ((∑ w, ν w) ^ N.par.ζ * N.V (keepTo d) h s) ≤ N.secretV up q h s m ν)
    (fun s μ hμ ih m ν hm => ?_) (fun s hs he m ν hm => ?_) (fun s hs ih m ν hm => ?_) s
  · rw [secretV_hand hN hμ, V_hand hN _ h hμ]
    have h2 := Meas.expect_smul_fun μ ((1 - left m ν) * (∑ w, ν w) ^ N.par.ζ) (N.V (keepTo d) h)
    simp only [smul_eq_mul] at h2
    rw [← mul_assoc, ← h2]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' =>
      (mul_assoc _ _ _).trans_le (ih s' hs' m ν hm)
  · rw [secretV_edge hs he, ← V_edge (keepTo d) h hs he]
    exact mul_le_of_le_one_left (mul_nonneg (hp m ν hm) (hV s).le)
      (sub_le_self _ (hk.nonneg m ν hm))
  · match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: rest, hs, ih =>
      rw [secretV_move hN hs]
      -- `l`: the price, `L`: what was in the account
      obtain ⟨l, hl⟩ : ∃ l, l = N.personLoss d h (ix :: rest)
        (seenLot (fun w => q w (m w) (ix :: rest)) ν) := ⟨_, rfl⟩
      have hl0 : 0 ≤ l := hl ▸ le_max_left _ _
      have hlL : l ≤ left m ν := hl ▸ hk.affords m ν _ hm hs
      have hL1 := h1 m ν hm
      have hc : 0 ≤ 1 - (left m ν - l) := by linarith
      have hW : 0 ≤ ∑ w, ν w := Finset.sum_nonneg fun w _ => hk.weight m ν hm w
      have hr : ∀ y, 0 ≤ N.wayChance (seenLot (fun w => q w (m w) (ix :: rest)) ν) h ix y :=
        fun y => wayChance_nonneg hS (fun a => div_nonneg (Finset.sum_nonneg fun w _ =>
          mul_nonneg (hk.weight m ν hm w) (hq w _ _ hs a)) hW) h ix y
      -- one step for the lottery that people see
      have h3 : (1 - l) * N.V (keepTo d) h (ix :: rest) ≤ 1 +
          ∑ y ∈ (N.base.model ix.1).ways h ix.2,
            ((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) *
              N.wayChance (seenLot (fun w => q w (m w) (ix :: rest)) ν) h ix y ^ N.par.ζ *
                N.V (keepTo d) h ((⟨ix.1, y.2⟩ : Σ i, St i) :: rest) := by
        have h4 : 1 - N.personStep h (seenLot (fun w => q w (m w) (ix :: rest)) ν) (ix :: rest)
            (N.V (keepTo d) h) / N.V (keepTo d) h (ix :: rest) ≤ l := hl ▸ le_max_right _ _
        have h5 := mul_le_mul_of_nonneg_right (sub_le_comm.1 h4) (hV (ix :: rest)).le
        rwa [div_mul_cancel₀ _ (hV _).ne'] at h5
      have h6 : ∀ y ∈ (N.base.model ix.1).ways h ix.2, (1 - (left m ν - l)) *
          ((∑ w, ν w) ^ N.par.ζ * (((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) *
            N.wayChance (seenLot (fun w => q w (m w) (ix :: rest)) ν) h ix y ^ N.par.ζ *
              N.V (keepTo d) h ((⟨ix.1, y.2⟩ : Σ i, St i) :: rest))) ≤
          ((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) *
            N.secretV up q h ((⟨ix.1, y.2⟩ : Σ i, St i) :: rest)
              (fun w => up w (m w) (ix :: rest))
              fun w => ν w * N.wayChance (q w (m w) (ix :: rest)) h ix y := fun y hy => by
        have h7 := ih _ (hN.way ix.1 ix.2 rest hs.1 hs.2 h y hy) _ _
          (hk.stays m ν ix rest hm hs y hy)
        have h8 := hk.pays m ν ix rest hm hs y hy
        rw [← hl] at h8
        rw [wayChance_seenLot _ (hk.weight m ν hm), Real.mul_rpow hW (hr y)] at h7
        have h9 : 0 ≤ (∑ w, ν w) ^ N.par.ζ *
            N.wayChance (seenLot (fun w => q w (m w) (ix :: rest)) ν) h ix y ^ N.par.ζ *
              N.V (keepTo d) h ((⟨ix.1, y.2⟩ : Σ i, St i) :: rest) :=
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hW _) (Real.rpow_nonneg (hr y) _)) (hV _).le
        have h10 := (mul_le_mul_of_nonneg_right (show 1 - (left m ν - l) ≤ _ by linarith) h9).trans
          h7
        refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h10 (volume_pow_nonneg hS h ix y))
        ring
      have h11 := Finset.sum_le_sum h6
      rw [← Finset.mul_sum, ← Finset.mul_sum] at h11
      have h12 : (1 - (left m ν - l)) * (∑ w, ν w) ^ N.par.ζ ≤ (∑ w, ν w) ^ N.par.ζ :=
        mul_le_of_le_one_left (Real.rpow_nonneg hW _) (by linarith)
      have h13 := mul_le_mul_of_nonneg_left h3
        (mul_nonneg hc (Real.rpow_nonneg hW N.par.ζ))
      have h14 : (1 - left m ν) * ((∑ w, ν w) ^ N.par.ζ * N.V (keepTo d) h (ix :: rest)) ≤
          (1 - (left m ν - l)) * (∑ w, ν w) ^ N.par.ζ *
            ((1 - l) * N.V (keepTo d) h (ix :: rest)) := by
        have h15 : 0 ≤ (∑ w, ν w) ^ N.par.ζ * N.V (keepTo d) h (ix :: rest) :=
          mul_nonneg (Real.rpow_nonneg hW _) (hV _).le
        have h16 : 1 - left m ν ≤ (1 - (left m ν - l)) * (1 - l) := by nlinarith
        refine (mul_le_mul_of_nonneg_right h16 h15).trans (le_of_eq ?_)
        ring
      refine h14.trans (h13.trans ?_)
      rw [mul_add, mul_one]
      refine add_le_add h12 ((le_of_eq ?_).trans h11)
      ring

/-! ### The robot pays for the goal that suffers most -/

variable (N) in
/-- **The greatest share that a lottery takes from the chance of any single waypoint**, compared
with the plan.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data
* `d`: the default plan
* `h`: the person
* the last two arguments: the situation, and the lottery

The result is a number between 0 and 1 if the lottery has no negative chances. A waypoint that
cannot be reached under the plan does not count. -/
noncomputable def chanceLoss (d : Sit ι St → Ar) (h : H) : Sit ι St → (Ar → ℝ) → ℝ
  | [], _ => 0
  | ix :: up, p => max 0 (lmax (fun y =>
      (N.wayChance (keepTo d (ix :: up)) h ix y - N.wayChance p h ix y) /
        N.wayChance (keepTo d (ix :: up)) h ix y) ((N.base.model ix.1).ways h ix.2).toList)

/-- This share is not negative.

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `d`, `h`: as in `chanceLoss`
* `s`, `p`: the situation, and the lottery

The result is an inequality. -/
theorem chanceLoss_nonneg (d : Sit ι St → Ar) (h : H) (s : Sit ι St) (p : Ar → ℝ) :
    0 ≤ N.chanceLoss d h s p := by
  match s with
  | [] => exact le_rfl
  | ix :: up => exact le_max_left _ _

/-- Each waypoint keeps the rest of its chance.

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `d`, `h`: as in `chanceLoss`
* `hS`: its laws are laws of chances
* `ix`, `up`: the situation: the present model with its state, and the rest
* `p`, `hp`: the lottery; no chance is negative
* `y`, `hy`: a waypoint

The result is an inequality. -/
theorem chanceLoss_ge (hS : N.Sound) (d : Sit ι St → Ar) (h : H) (ix : Σ i, St i) (up : Sit ι St)
    {p : Ar → ℝ} (hp : ∀ a, 0 ≤ p a) {y : Option A × St ix.1}
    (hy : y ∈ (N.base.model ix.1).ways h ix.2) :
    (1 - N.chanceLoss d h (ix :: up) p) * N.wayChance (keepTo d (ix :: up)) h ix y ≤
      N.wayChance p h ix y := by
  have h0 : 0 ≤ N.wayChance (keepTo d (ix :: up)) h ix y :=
    wayChance_nonneg hS (fun a => by unfold keepTo; split_ifs <;> norm_num) h ix y
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, mul_zero]
    exact wayChance_nonneg hS hp h ix y
  · have h2 : (N.wayChance (keepTo d (ix :: up)) h ix y - N.wayChance p h ix y) /
        N.wayChance (keepTo d (ix :: up)) h ix y ≤ N.chanceLoss d h (ix :: up) p :=
      (le_lmax (fun y => (N.wayChance (keepTo d (ix :: up)) h ix y - N.wayChance p h ix y) /
        N.wayChance (keepTo d (ix :: up)) h ix y) (Finset.mem_toList.2 hy)).trans (le_max_right _ _)
    have h3 := (div_le_iff₀ h1).1 h2
    linarith

/-- The plan costs nothing.

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `d`, `h`: as in `chanceLoss`
* `s`: the situation

The result is an equation. -/
theorem chanceLoss_plan (d : Sit ι St → Ar) (h : H) (s : Sit ι St) :
    N.chanceLoss d h s (keepTo d s) = 0 := by
  match s with
  | [] => rfl
  | ix :: up =>
    refine max_eq_left ?_
    by_cases h1 : ((N.base.model ix.1).ways h ix.2).toList = []
    · rw [h1]; exact le_rfl
    · exact lmax_le _ h1 fun y _ => by rw [sub_self, zero_div]

/-- The cost depends continuously on the lottery.

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `d`, `h`: as in `chanceLoss`
* `s`: the situation

The result is that it is continuous. -/
theorem chanceLoss_cont (d : Sit ι St → Ar) (h : H) (s : Sit ι St) :
    Continuous (N.chanceLoss d h s) := by
  match s with
  | [] => exact continuous_const
  | ix :: up =>
    refine continuous_const.max (continuous_lminmax fun y _ => Continuous.div_const
      (continuous_const.sub ?_) _).2
    exact continuous_finsetSum _ fun a _ => (continuous_apply a).mul continuous_const

/-- **The promise if the robot pays for the goal that suffers most.** For each value of the secret
it keeps its own account. Then the number of a person with any weights `ν` for the values is at
least the sum of the weights, each times what is not in the account for its value, to the power `ζ`,
times the number `V` under the plan. So it does not matter what the person believes, nor whether it
is true.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`, `h`: as in `secretV` (implicit)
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `d`, `hd`: the default plan; its action is on the menu
* `I`, `left`, `hk`: for each value of the secret, which contents of the memory are admissible, and
  what is left in the account of the goal that suffers most
* `h1`: never more than the whole is in an account
* `s`: the situation

The result is an inequality for all contents of the memories and all weights that are not
negative. -/
theorem KeepsLot.secret_ge [Fintype Ω] {up : Ω → M → Sit ι St → M}
    {q : Ω → M → Sit ι St → Ar → ℝ} {h : H} (hN : N.Ok) (hS : N.Sound) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {I : Ω → M → Prop} {left : Ω → M → ℝ}
    (hk : ∀ w, N.KeepsLot (up w) (q w) (I w) (N.chanceLoss d h) (left w))
    (h1 : ∀ w m, I w m → left w m ≤ 1) (s : Sit ι St) :
    ∀ (m : Ω → M) (ν : Ω → ℝ), (∀ w, I w (m w)) → (∀ w, 0 ≤ ν w) →
      (∑ w, ν w * (1 - left w (m w))) ^ N.par.ζ * N.V (keepTo d) h s ≤
        N.secretV up q h s m ν := by
  have hV : ∀ s, 0 < N.V (keepTo d) h s := fun s =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  have h0 : ∀ (m : Ω → M) (ν : Ω → ℝ), (∀ w, I w (m w)) → (∀ w, 0 ≤ ν w) →
      0 ≤ ∑ w, ν w * (1 - left w (m w)) := fun m ν hm hν =>
    Finset.sum_nonneg fun w _ => mul_nonneg (hν w) (sub_nonneg.2 (h1 w _ (hm w)))
  have h2 : ∀ (m : Ω → M) (ν : Ω → ℝ), (∀ w, I w (m w)) → (∀ w, 0 ≤ ν w) →
      (∑ w, ν w * (1 - left w (m w))) ^ N.par.ζ ≤ (∑ w, ν w) ^ N.par.ζ := fun m ν hm hν =>
    Real.rpow_le_rpow (h0 m ν hm hν) (Finset.sum_le_sum fun w _ =>
      mul_le_of_le_one_right (hν w) (sub_le_self _ ((hk w).nonneg _ (hm w)))) hS.zeta.le
  refine hier_induction hN (T := fun s => ∀ (m : Ω → M) (ν : Ω → ℝ), (∀ w, I w (m w)) →
      (∀ w, 0 ≤ ν w) → (∑ w, ν w * (1 - left w (m w))) ^ N.par.ζ * N.V (keepTo d) h s ≤
        N.secretV up q h s m ν)
    (fun s μ hμ ih m ν hm hν => ?_) (fun s hs he m ν hm hν => ?_) (fun s hs ih m ν hm hν => ?_) s
  · rw [secretV_hand hN hμ, V_hand hN _ h hμ]
    have h3 := Meas.expect_smul_fun μ ((∑ w, ν w * (1 - left w (m w))) ^ N.par.ζ)
      (N.V (keepTo d) h)
    simp only [smul_eq_mul] at h3
    rw [← h3]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m ν hm hν
  · rw [secretV_edge hs he, ← V_edge (keepTo d) h hs he]
    exact mul_le_mul_of_nonneg_right (h2 m ν hm hν) (hV s).le
  · match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: rest, hs, ih =>
      rw [secretV_move hN hs, V_move hN _ h hs.1 hs.2, mul_add, mul_one, Finset.mul_sum]
      refine add_le_add (h2 m ν hm hν) (Finset.sum_le_sum fun y hy => ?_)
      have hq : ∀ w a, 0 ≤ q w (m w) (ix :: rest) a := fun w =>
        ((hk w).laws _ _ (hm w) hs).1
      have hx : 0 ≤ N.wayChance (keepTo d (ix :: rest)) h ix y :=
        wayChance_nonneg hS (fun a => by unfold keepTo; split_ifs <;> norm_num) h ix y
      have hm' : ∀ w, I w (up w (m w) (ix :: rest)) := fun w => (hk w).stays _ _ (hm w) hs
      have h3 := ih _ (hN.way ix.1 ix.2 rest hs.1 hs.2 h y hy)
        (fun w => up w (m w) (ix :: rest))
        (fun w => ν w * N.wayChance (q w (m w) (ix :: rest)) h ix y) hm'
        fun w => mul_nonneg (hν w) (wayChance_nonneg hS (hq w) h ix y)
      -- what the account loses in this step, the chance of this waypoint can lose at most
      have h4 : N.wayChance (keepTo d (ix :: rest)) h ix y * ∑ w, ν w * (1 - left w (m w)) ≤
          ∑ w, ν w * N.wayChance (q w (m w) (ix :: rest)) h ix y *
            (1 - left w (up w (m w) (ix :: rest))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun w _ => ?_
        have h5 := chanceLoss_ge hS d h ix rest (hq w) hy
        have h6 := (hk w).pays _ _ (hm w) hs
        have h7 := chanceLoss_nonneg (N := N) d h (ix :: rest) (q w (m w) (ix :: rest))
        have h8 := (hk w).nonneg _ (hm' w)
        have h9 := sub_nonneg.2 (h1 w _ (hm' w))
        have h10 : (1 - left w (m w)) * N.wayChance (keepTo d (ix :: rest)) h ix y ≤
            N.wayChance (q w (m w) (ix :: rest)) h ix y *
              (1 - left w (up w (m w) (ix :: rest))) := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_right h5 h9)
          rw [mul_right_comm]
          exact mul_le_mul_of_nonneg_right (by nlinarith) hx
        calc _ = ν w * ((1 - left w (m w)) * N.wayChance (keepTo d (ix :: rest)) h ix y) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h10 (hν w)
          _ = _ := by ring
      have h11 := Real.rpow_le_rpow (mul_nonneg hx (h0 m ν hm hν)) h4 hS.zeta.le
      rw [Real.mul_rpow hx (h0 m ν hm hν)] at h11
      have h12 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h11 (hV ((⟨ix.1, y.2⟩ : Σ i, St i) :: rest)).le).trans h3)
        (volume_pow_nonneg hS h ix y)
      refine (le_of_eq ?_).trans h12
      unfold termReal wayChance
      ring

/-- **The same in bits**: the power of a person who does not know the secret is at most
`log₂(1/(1 − a))` bits lower than under the plan, if never more than `a < 1` is in the accounts at
the start. This holds for all that the person may believe about the secret.

* `H`, `A`, `Ar`, `ι`, `M`, `Ω`, `St`: as in `secretV` (implicit)
* `N`, `[Fintype Ω]`, `up`, `q`, `h`: as in `secretV` (implicit)
* `hN`, `hS`, `d`, `hd`, `I`, `left`, `hk`, `h1`, `s`: as in `KeepsLot.secret_ge`
* `m`, `hm`: the contents of the memories at the start
* `a`, `ha`, `hl`: a number less than 1; at most this is left in each account at the start
* `μ`, `hμ`: how likely the person holds each value, a law

The result is an inequality, in bits. -/
theorem KeepsLot.secret_bits_ge [Fintype Ω] {up : Ω → M → Sit ι St → M}
    {q : Ω → M → Sit ι St → Ar → ℝ} {h : H} (hN : N.Ok) (hS : N.Sound) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {I : Ω → M → Prop} {left : Ω → M → ℝ}
    (hk : ∀ w, N.KeepsLot (up w) (q w) (I w) (N.chanceLoss d h) (left w))
    (h1 : ∀ w m, I w m → left w m ≤ 1) (s : Sit ι St) {m : Ω → M} (hm : ∀ w, I w (m w)) {a : ℝ}
    (ha : a < 1) (hl : ∀ w, left w (m w) ≤ a) {μ : Ω → ℝ} (hμ : IsLaw μ) :
    levelI N.par.ζ (N.V (keepTo d) h s) - Rough.bitsLost a ≤
      levelI N.par.ζ (N.secretV up q h s m μ) := by
  have h2 : 0 < N.V (keepTo d) h s :=
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  have ha' : 0 < 1 - a := sub_pos.2 ha
  have h3 : 1 - a ≤ ∑ w, μ w * (1 - left w (m w)) := by
    calc 1 - a = ∑ w, μ w * (1 - a) := by rw [← Finset.sum_mul, hμ.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (sub_le_sub_left (hl w) 1) (hμ.1 w)
  have h4 := (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha'.le h3 hS.zeta.le) h2.le).trans
    (KeepsLot.secret_ge hN hS hd hk h1 s m μ hm hμ.1)
  have h5 := Real.logb_le_logb_of_le one_lt_two (mul_pos (Real.rpow_pos_of_pos ha' _) h2) h4
  rw [Real.logb_mul (Real.rpow_pos_of_pos ha' _).ne' h2.ne',
    Real.logb_rpow_eq_mul_logb_of_pos ha'] at h5
  have h6 := mul_le_mul_of_nonneg_left h5 (one_div_nonneg.2 hS.zeta.le)
  unfold levelI Rough.bitsLost
  refine (le_of_eq ?_).trans h6
  rw [mul_add, ← mul_assoc, one_div_mul_cancel hS.zeta.ne', one_mul]
  ring

end OpenHier

/-! ### A fleet in which each robot has an account and a secret of its own -/

namespace Team

open OpenHier

variable {H A Rb Act B Γ Θ ι J Ω : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] [Fintype Ω] {d : Sit ι St → Rb → Act}
  {u : Rb → J → ℝ} {y : J → Sit ι St → Rb → (Act → ℝ) → ℝ}
  {f : Ω → (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}

/-- **What a fleet promises to a person, whatever it keeps secret.** Each robot pays from its own
account for what its lottery can take, whatever the others do, from the goal that suffers most. If
all accounts for this person together hold at most `a < 1`, he or she has at most `log₂(1/(1 − a))`
bits less power than under the plan, for all secrets and for all that he or she believes about them.
The secret `w` can be made of one secret for each robot.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `Ω`, `St`: the types of the team, as in `Team`;
  `J` are the names of the accounts, and `Ω` the values of the secret (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`: finitely many robots; equality of robots is decided
* `[DecidableEq Act]`: equality of a robot's actions is decided
* `[Fintype Ω]`: the secret has finitely many values
* `d`: the default plan of the team (implicit)
* `u`: what one unit of each account of each robot is worth (implicit)
* `y`: what each robot pays for its lottery in each account (implicit)
* `f`, `hf`: the behaviour for each value of the secret; each robot can afford what it does
* `hT`: the laws of the team
* `hS`: its chances are probabilities, and the signs of the metric
* `hd`: the plan is on the menu
* `hu`: no unit has a negative worth
* `h`: the person (implicit)
* `j`, `hy`: the account for this person; in it each robot pays at least its charge
* `s`: the situation
* `m`, `a`, `ha`, `hm`: what the accounts hold for each value of the secret; less than 1 together
* `μ`, `hμ`: how likely the person holds each value, a law

The result is an inequality, in bits. -/
theorem Affords.secret_chances (hf : ∀ w, T.Affords u y (f w)) (hT : T.Ok) (hS : T.hier.Sound)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hu : ∀ i j, 0 ≤ u i j) {h : H} {j : J}
    (hy : ∀ s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) (T.hier.chanceLoss d h s) (d s) i r ≤ y j s i r)
    (s : Sit ι St) {m : Ω → Rb → J → ℕ} {a : ℝ} (ha : a < 1)
    (hm : ∀ w, ∑ i, u i j * m w i j ≤ a) {μ : Ω → ℝ} (hμ : IsLaw μ) :
    levelI T.hier.par.ζ (T.hier.V (keepTo d) h s) - Rough.bitsLost a ≤
      levelI T.hier.par.ζ
        (T.hier.secretV (fun w => spent (f w)) (fun w => lots (f w)) h s m μ) := by
  have h1 : ∀ w, T.hier.KeepsLot (spent (f w)) (lots (f w)) (fun m' => ∀ i j, m' i j ≤ m w i j)
      (T.hier.chanceLoss d h) fun m' => ∑ i, u i j * m' i j := fun w =>
    (hf w).keeps hT hu (fun s hs _ hq => cost_le_sum hT hs (hd s hs) (chanceLoss_cont d h s)
      (chanceLoss_plan d h s).le (hy s hs) hq) (m w)
  exact KeepsLot.secret_bits_ge hT.hier hS hd h1 (fun w m' hm' =>
    ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hm' i j))
      (hu i j)).trans (hm w)).trans ha.le) s (fun _ _ _ => le_rfl) ha hm hμ

/-- **The same for the power of all people**, each of whom may believe something else.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `Ω`, `St`, `T`, `[Fintype Rb]`,
  `[DecidableEq Rb]`, `[DecidableEq Act]`, `[Fintype Ω]`: as in `Affords.secret_chances`
* `[Fintype H]`, `[Nonempty H]`: finitely many players, at least one
* `d`, `u`, `y`, `f`, `hf`, `hT`, `hS`, `hd`, `hu`, `s`, `m`: as in `Affords.secret_chances`
* `hξ`: the exponent for inequality between persons is positive
* `acc`, `hy`: the account for each person; in it each robot pays at least its charge
* `a`, `ha`, `hm`: what the accounts of each person hold at most, less than 1
* `μ`, `hμ`: how likely each person holds each value of the secret, a law for each

The result is an inequality, in bits. -/
theorem Affords.secretP_chances [Fintype H] [Nonempty H] (hf : ∀ w, T.Affords u y (f w)) (hT : T.Ok)
    (hS : T.hier.Sound) (hξ : 0 < T.hier.par.ξ)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hu : ∀ i j, 0 ≤ u i j) {acc : H → J}
    (hy : ∀ h s, T.hier.Moves s → ∀ i, ∀ r ∈ lawsOn (T.menu s i).toList,
      lotCharge (T.menu s) (T.hier.chanceLoss d h s) (d s) i r ≤ y (acc h) s i r)
    (s : Sit ι St) {m : Ω → Rb → J → ℕ} {a : ℝ} (ha : a < 1)
    (hm : ∀ h w, ∑ i, u i (acc h) * m w i (acc h) ≤ a) {μ : H → Ω → ℝ} (hμ : ∀ h, IsLaw (μ h)) :
    T.hier.P (keepTo d) s - Rough.bitsLost a ≤
      T.hier.secretP (fun w => spent (f w)) (fun w => lots (f w)) s m μ := by
  have h1 : ∀ h, -Rough.bitsLost a + levelI T.hier.par.ζ (T.hier.V (keepTo d) h s) ≤
      levelI T.hier.par.ζ
        (T.hier.secretV (fun w => spent (f w)) (fun w => lots (f w)) h s m (μ h)) := fun h => by
    have h2 := Affords.secret_chances hf hT hS hd hu (hy h) s ha (hm h) (hμ h)
    linarith
  have h3 := Rough.levelP_le_of_le hξ hS.humans h1
  rw [Rough.levelP_add hξ.ne' hS.humans] at h3
  rw [P_eq, secretP]
  linarith

end Team

end SafeAgents
