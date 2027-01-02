import Trial.Rules.FleetTransfers
import Mathlib.Basic.Real.Pointwise

/-!
# What allowances cost in help

A campaign is a finite lottery over initial backgrounds and situations of an actual
`SafeAgents.Fleet`.  Its allowance in each account is the expected sum of the robots' accounts,
and its help is the expected terminal value under `Fleet.play`.  Thus lotteries over allowances
are feasible campaigns, rather than an extra abstract assumption.
-/

namespace SafeAgents

namespace FleetHelp

open Finset
open scoped Pointwise

variable {Ω S Rb Act J : Type}

/-- **A fleet help problem.** `fleet` is the actual fleet, `turns` its horizon, `help` the terminal
number whose mean is maximized, and `helpBound` a uniform upper bound for that number. `lawful`
says that all transition laws are probabilities and that the world does not write accounts.
`start` is a zero-account initial state, with `start_zero` recording that property for every robot
and every limit.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.

The result is the structure of actual fleet help problems.
-/
structure Problem (Ω S Rb Act J : Type) [Fintype Rb] where
  /-- The fleet whose plays are optimized. -/
  fleet : Fleet Ω S Rb Act J
  /-- The number of turns in a campaign. -/
  turns : ℕ
  /-- The terminal number whose expectation is called help. -/
  help : S → ℝ
  /-- A uniform upper bound for `help`. -/
  helpBound : ℝ
  /-- Every terminal help value is at most `helpBound`. -/
  help_le : ∀ s, help s ≤ helpBound
  /-- All fleet transition laws are probabilities and preserve accounts in the world step. -/
  lawful : fleet.Lawful
  /-- An initial background and situation with empty accounts. -/
  start : Ω × S
  /-- Every account of every robot and limit is zero at `start`. -/
  start_zero : ∀ i j, fleet.acc start.1 i j = 0

variable [Fintype Rb] (p : Problem Ω S Rb Act J)

/-- **The total account at one initial state.** `p` is the help problem, `x` the initial background
and situation, and `j` the limit. The result is the sum over robots of the real-valued accounts.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `x`: the initial background and situation.
* `j`: the limit or account index.
-/
noncomputable def accountTotal (x : Ω × S) (j : J) : ℝ :=
  ∑ i, (p.fleet.acc x.1 i j : ℝ)

/-- **The mean allowance of an initial lottery.** `p` is the help problem, `μ` the lottery over
initial states, and `j` the limit. The result is the expectation of `accountTotal p x j`.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `μ`: the finite measure on initial states.
* `j`: the limit or account index.
-/
noncomputable def meanAllowance (μ : Meas ℝ (Ω × S)) (j : J) : ℝ :=
  Meas.expect μ (fun x => accountTotal p x j)

/-- **The expected terminal help from one initial state.** `p` is the help problem and `x` the
initial background and situation. The result is the expectation of `p.help` under the actual
`p.fleet.play p.turns` law.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `x`: the initial background and situation.
-/
noncomputable def terminalHelp (x : Ω × S) : ℝ :=
  Meas.expect (p.fleet.play p.turns x.1 x.2) (fun z => p.help z.2)

/-- **The mean help of an initial lottery.** `p` is the help problem and `μ` the lottery over
initial states. The result is the expectation of `terminalHelp p x`.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `μ`: the finite measure on initial states.
-/
noncomputable def meanHelp (μ : Meas ℝ (Ω × S)) : ℝ :=
  Meas.expect μ (terminalHelp p)

/-- **A feasible campaign.** `p` is the help problem, `A` the allowance bound for each limit, and
`μ` the initial lottery. The lottery must be a probability, every initial state in its support must
have nonnegative accounts for every robot and limit, and every mean allowance must be at most the
corresponding component of `A`.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.
* `μ`: the finite measure on initial states.

The result is the proposition that `μ` is a feasible campaign at `A`.
-/
def Feasible (A : J → ℝ) (μ : Meas ℝ (Ω × S)) : Prop :=
  μ.IsProb ∧
    (∀ x ∈ μ.support, ∀ i j, 0 ≤ p.fleet.acc x.1 i j) ∧
    ∀ j, meanAllowance p μ j ≤ A j

/-- **The attainable mean-help values.** `p` is the help problem and `A` the componentwise
allowance bound. This set contains `meanHelp p μ` for exactly the feasible initial lotteries `μ`.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.

The result is the set of mean-help values attained by feasible campaigns.
-/
def values (A : J → ℝ) : Set ℝ :=
  {r | ∃ μ, Feasible p A μ ∧ meanHelp p μ = r}

/-- **The supremum of mean help with these allowances.** `p` is the help problem and `A` the
componentwise allowance bound. The result is the supremum of `values p A`; the zero start and the
uniform help bound supply the nonemptiness and boundedness needed on nonnegative allowances.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.
-/
noncomputable def optimalHelp (A : J → ℝ) : ℝ :=
  sSup (values p A)

/-- Mass is additive for two real finite measures `μ` and `ν`.

* `Ω`: the background type.
* `S`: the situation type.
* `μ`: the finite measure on initial states.
* `ν`: the second finite measure on initial states.

The result is additivity of total mass.
-/
theorem mass_add_real (μ ν : Meas ℝ (Ω × S)) :
    Meas.mass (μ + ν) = Meas.mass μ + Meas.mass ν := by
  rw [Meas.mass_eq_expect, Meas.expect_add, ← Meas.mass_eq_expect, ← Meas.mass_eq_expect]

/-- Mass scales by the real factor `t` for the finite measure `μ`.

* `Ω`: the background type.
* `S`: the situation type.
* `t`: the real scalar or mixture weight.
* `μ`: the finite measure on initial states.

The result is homogeneity of total mass.
-/
theorem mass_smul_real (t : ℝ) (μ : Meas ℝ (Ω × S)) :
    Meas.mass (t • μ) = t * Meas.mass μ := by
  rw [Meas.mass_eq_expect, Meas.expect_smul, ← Meas.mass_eq_expect]
  rfl

/-- **Mixing preserves feasibility.** `p` is the help problem; `A` and `B` are the two allowance
bounds; `t ∈ [0,1]` is the weight on the first campaign; and `μ`, `ν` are feasible at `A`, `B`.
The mixture `t • μ + (1 - t) • ν` is feasible at the corresponding mixture of allowances.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.
* `B`: the second allowance bound.
* `t`: the real scalar or mixture weight.
* `ht0`: nonnegativity of `t`.
* `ht1`: the inequality `t ≤ 1`.
* `μ`: the finite measure on initial states.
* `ν`: the second finite measure on initial states.
* `hμ`: the stated probability or feasibility hypothesis for `μ`.
* `hν`: the stated feasibility hypothesis for `ν`.

The result is feasibility of the mixed campaign at the mixed allowance.
-/
theorem feasible_mix {A B : J → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    {μ ν : Meas ℝ (Ω × S)} (hμ : Feasible p A μ) (hν : Feasible p B ν) :
    Feasible p (fun j => t * A j + (1 - t) * B j) (t • μ + (1 - t) • ν) := by
  classical
  have ht0' : 0 ≤ 1 - t := sub_nonneg.2 ht1
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rw [Meas.nonNeg_iff]
      intro x
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg ht0 ((Meas.nonNeg_iff μ).1 hμ.1.1 x))
        (mul_nonneg ht0' ((Meas.nonNeg_iff ν).1 hν.1.1 x))
    · rw [mass_add_real, mass_smul_real, mass_smul_real, hμ.1.2, hν.1.2]
      ring
  · intro x hx
    have hx' := Finsupp.support_add hx
    rcases Finset.mem_union.1 hx' with hxμ | hxν
    · exact hμ.2.1 x (Finsupp.support_smul hxμ)
    · exact hν.2.1 x (Finsupp.support_smul hxν)
  · intro j
    have hμj := hμ.2.2 j
    have hνj := hν.2.2 j
    simp only [meanAllowance, Meas.expect_add, Meas.expect_smul, smul_eq_mul] at *
    exact add_le_add (mul_le_mul_of_nonneg_left hμj ht0)
      (mul_le_mul_of_nonneg_left hνj ht0')

/-- **Mean allowance is linear in the initial lottery.** `p` is the help problem, `t` the first
weight, `μ` and `ν` the two lotteries, and `j` the limit.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `t`: the real scalar or mixture weight.
* `μ`: the finite measure on initial states.
* `ν`: the second finite measure on initial states.
* `j`: the limit or account index.

The result is linearity of mean allowance in the initial lottery.
-/
theorem meanAllowance_mix (t : ℝ) (μ ν : Meas ℝ (Ω × S)) (j : J) :
    meanAllowance p (t • μ + (1 - t) • ν) j =
      t * meanAllowance p μ j + (1 - t) * meanAllowance p ν j := by
  simp only [meanAllowance, Meas.expect_add, Meas.expect_smul, smul_eq_mul]

/-- **Mean help is linear in the initial lottery.** `p` is the help problem, `t` the first weight,
and `μ`, `ν` the two lotteries.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `t`: the real scalar or mixture weight.
* `μ`: the finite measure on initial states.
* `ν`: the second finite measure on initial states.

The result is linearity of mean help in the initial lottery.
-/
theorem meanHelp_mix (t : ℝ) (μ ν : Meas ℝ (Ω × S)) :
    meanHelp p (t • μ + (1 - t) • ν) = t * meanHelp p μ + (1 - t) * meanHelp p ν := by
  simp only [meanHelp, Meas.expect_add, Meas.expect_smul, smul_eq_mul]

/-- The zero-account start is feasible for every componentwise nonnegative allowance `A`.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.
* `hA`: the stated hypothesis about `A`.

The result is feasibility of the zero-account start.
-/
theorem feasible_start {A : J → ℝ} (hA : ∀ j, 0 ≤ A j) : Feasible p A (Meas.pure p.start) := by
  classical
  refine ⟨Meas.isProb_pure _, ?_, ?_⟩
  · intro x hx
    have hx' : x = p.start := by simpa [Meas.pure] using hx
    subst x
    intro i j
    rw [p.start_zero]
  · intro j
    simpa [meanAllowance, accountTotal, p.start_zero] using hA j

/-- The attainable-value set is nonempty for every componentwise nonnegative allowance `A`.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.
* `hA`: the stated hypothesis about `A`.

The result is nonemptiness of the attainable-value set.
-/
theorem values_nonempty {A : J → ℝ} (hA : ∀ j, 0 ≤ A j) : (values p A).Nonempty := by
  exact ⟨meanHelp p (Meas.pure p.start), Meas.pure p.start, feasible_start p hA, rfl⟩

/-- **A uniform bound on campaign help.** `p` is the help problem and `μ` any probability lottery
on initial states. The actual fleet recursion bounds `meanHelp p μ` by `p.helpBound`.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `μ`: the finite measure on initial states.
* `hμ`: the stated probability or feasibility hypothesis for `μ`.

The result is the uniform bound `meanHelp p μ ≤ p.helpBound`.
-/
theorem meanHelp_le {μ : Meas ℝ (Ω × S)} (hμ : μ.IsProb) : meanHelp p μ ≤ p.helpBound := by
  calc
    meanHelp p μ ≤ Meas.expect μ (fun _ => p.helpBound) := by
      apply Meas.expect_mono hμ.1
      intro x hx
      exact p.lawful.mean_le p.help_le p.turns x.1 x.2
    _ = p.helpBound := by rw [expect_const, hμ.2, one_mul]

/-- The attainable-value set is bounded above by `p.helpBound`, for every allowance `A`.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.

The result is boundedness above of the attainable-value set.
-/
theorem values_bddAbove (A : J → ℝ) : BddAbove (values p A) := by
  rw [bddAbove_def]
  refine ⟨p.helpBound, ?_⟩
  rintro r ⟨μ, hμ, rfl⟩
  exact meanHelp_le p hμ.1

/-- **Optimal help does not fall when allowances rise.** `p` is the help problem, `A` and `B` are
componentwise allowance bounds, `hA` says `A` is nonnegative, and `hAB` says `A ≤ B` componentwise.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.
* `B`: the second allowance bound.
* `hA`: the stated hypothesis about `A`.
* `hAB`: the componentwise comparison of `A` and `B`.

The result is `optimalHelp p A ≤ optimalHelp p B`.
-/
theorem optimalHelp_mono {A B : J → ℝ} (hA : ∀ j, 0 ≤ A j) (hAB : ∀ j, A j ≤ B j) :
    optimalHelp p A ≤ optimalHelp p B := by
  apply csSup_le_csSup (values_bddAbove p B) (values_nonempty p hA)
  rintro r ⟨μ, hμ, rfl⟩
  exact ⟨μ, ⟨hμ.1, hμ.2.1, fun j => (hμ.2.2 j).trans (hAB j)⟩, rfl⟩

/-- **Mixed campaigns attain the mixed values.** `p` is the help problem, `A` and `B` are allowance
bounds, and `t ∈ [0,1]` is the first weight. Every pointwise mixture of a value at `A` and a value
at `B` is attainable at the corresponding mixed allowance.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.
* `B`: the second allowance bound.
* `t`: the real scalar or mixture weight.
* `ht0`: nonnegativity of `t`.
* `ht1`: the inequality `t ≤ 1`.

The result is attainability of every mixed value at the mixed allowance.
-/
theorem values_mix_subset {A B : J → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • values p A + (1 - t) • values p B ⊆
      values p (fun j => t * A j + (1 - t) * B j) := by
  classical
  intro r hr
  rw [Set.mem_add] at hr
  obtain ⟨x, hx, y, hy, rfl⟩ := hr
  rw [Set.mem_smul_set] at hx hy
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨μ, hμ, rfl⟩ := hu
  obtain ⟨ν, hν, rfl⟩ := hv
  refine ⟨t • μ + (1 - t) • ν, feasible_mix p ht0 ht1 hμ hν, ?_⟩
  simpa only [smul_eq_mul] using meanHelp_mix p t μ ν

/-- **Optimal help is concave along every allowance segment.** `p` is the help problem; `A` and `B`
are componentwise nonnegative allowance bounds; and `t ∈ [0,1]` is the weight on `A`. The proof
mixes the actual initial lotteries and uses linearity of both allowance and help.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.
* `B`: the second allowance bound.
* `hA`: the stated hypothesis about `A`.
* `hB`: the stated nonnegativity hypothesis for `B`.
* `t`: the real scalar or mixture weight.
* `ht0`: nonnegativity of `t`.
* `ht1`: the inequality `t ≤ 1`.

The result is the stated segment inequality for optimal help.
-/
theorem optimalHelp_concave {A B : J → ℝ} (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * optimalHelp p A + (1 - t) * optimalHelp p B ≤
      optimalHelp p (fun j => t * A j + (1 - t) * B j) := by
  have hneA := values_nonempty p hA
  have hneB := values_nonempty p hB
  have hbdA := values_bddAbove p A
  have hbdB := values_bddAbove p B
  have hsub := values_mix_subset p ht0 ht1 (A := A) (B := B)
  have hne : (t • values p A + (1 - t) • values p B).Nonempty :=
    (hneA.smul_set (a := t)).add (hneB.smul_set (a := 1 - t))
  calc
    t * optimalHelp p A + (1 - t) * optimalHelp p B =
        sSup (t • values p A + (1 - t) • values p B) := by
      rw [csSup_add (hneA.smul_set (a := t)) ?_ (hneB.smul_set (a := 1 - t)) ?_,
        Real.sSup_smul_of_nonneg ht0, Real.sSup_smul_of_nonneg (sub_nonneg.2 ht1)]
      · rfl
      · rw [bddAbove_def] at hbdA ⊢
        obtain ⟨b, hb⟩ := hbdA
        by_cases ht : t = 0
        · subst t
          exact ⟨0, by
            rintro r ⟨x, hx, rfl⟩
            simp⟩
        · refine ⟨t * b, ?_⟩
          rintro r ⟨x, hx, rfl⟩
          simp only [smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hb x hx) ht0
      · rw [bddAbove_def] at hbdB ⊢
        obtain ⟨b, hb⟩ := hbdB
        refine ⟨(1 - t) * b, ?_⟩
        rintro r ⟨x, hx, rfl⟩
        simp only [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hb x hx) (sub_nonneg.2 ht1)
    _ ≤ optimalHelp p (fun j => t * A j + (1 - t) * B j) := by
      apply csSup_le hne
      intro r hr
      exact le_csSup (values_bddAbove p _) (hsub hr)

/-- **Standard concavity on the nonnegative allowance orthant.** `p` is the help problem and `J`:
the index type of limits. The domain is `Set.Ici 0` in `J → ℝ`; this is `optimalHelp_concave`
written with the two weights `a` and `b` satisfying `a + b = 1`.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.

The result is concavity on the nonnegative allowance orthant.
-/
theorem optimalHelp_concaveOn :
    ConcaveOn ℝ (Set.Ici (0 : J → ℝ)) (optimalHelp p) := by
  refine ⟨convex_Ici _, ?_⟩
  intro A hA B hB a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  subst b
  have h := optimalHelp_concave p (A := A) (B := B) (fun j => hA j) (fun j => hB j) ha ha1
  have hfun : a • A + (1 - a) • B = (fun j => a * A j + (1 - a) * B j) := by
    funext j
    simp
  rw [hfun]
  simpa only [smul_eq_mul] using h

/-- **A share of every allowance buys at least the same share of the additional help.** `p` is the
help problem, `C` is componentwise nonnegative, `l ∈ [0,1]`, and `A j ≥ l * C j` for every limit
`j`. Then the optimal help at `A` is at least `U(0) + l * (U(C) - U(0))`. This is the chord
inequality for `optimalHelp_concave`, followed by monotonicity from `l • C` to `A`.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.
* `C`: the reference allowance bound.
* `l`: the share of the reference allowance.
* `hC`: the stated positivity or nonnegativity hypothesis for `C`.
* `hl0`: nonnegativity of the share.
* `hl1`: the share is at most one.
* `hA`: the stated hypothesis about `A`.

The result is the stated componentwise allowance-share lower bound.
-/
theorem optimalHelp_share_vector {A C : J → ℝ} {l : ℝ} (hC : ∀ j, 0 ≤ C j)
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hA : ∀ j, l * C j ≤ A j) :
    optimalHelp p (fun _ => 0) + l * (optimalHelp p C - optimalHelp p (fun _ => 0)) ≤
      optimalHelp p A := by
  have hconc := optimalHelp_concave p hC (fun _ => le_refl 0) hl0 hl1
  have hmono := optimalHelp_mono p (A := fun j => l * C j) (B := A)
    (fun j => mul_nonneg hl0 (hC j)) hA
  simp only [mul_zero, add_zero] at hconc
  linarith

/-- **The one-harm allowance-share bound.** `p` has one limit, `0 ≤ A ≤ C`, and `0 < C`. Then
`U(A) ≥ U(0) + (A/C) * (U(C) - U(0))`. In particular, one tenth of the allowance retains at least
one tenth of the additional help. No saturation hypothesis at `C` is needed for this chord bound.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `A`: the allowance bound, componentwise when limits are indexed.
* `C`: the reference allowance bound.
* `hA0`: nonnegativity of `A`.
* `hAC`: the inequality `A ≤ C`.
* `hC`: the stated positivity or nonnegativity hypothesis for `C`.

The result is `U(A) ≥ U(0) + (A/C) * (U(C) - U(0))`.
-/
theorem optimalHelp_one_share (p : Problem Ω S Rb Act Unit) {A C : ℝ}
    (hA0 : 0 ≤ A) (hAC : A ≤ C) (hC : 0 < C) :
    optimalHelp p (fun _ => 0) +
        (A / C) * (optimalHelp p (fun _ => C) - optimalHelp p (fun _ => 0)) ≤
      optimalHelp p (fun _ => A) := by
  have hl0 : 0 ≤ A / C := div_nonneg hA0 hC.le
  have hl1 : A / C ≤ 1 := (div_le_one hC).2 hAC
  have h := optimalHelp_share_vector p (A := fun _ => A) (C := fun _ => C) (l := A / C)
    (fun _ => hC.le) hl0 hl1 (fun _ => by rw [div_mul_cancel₀ _ hC.ne'])
  exact h

/-- **One-step marginal help bounds the whole actual play.** `F` is a lawful fleet, `P` its prices,
`j` the harm account, `help` the terminal number, `planned n s` the mean help if all keep to the
plan for `n` further turns, and `ρ ≥ 0` the greatest additional help per unit price. `hR` says all
books are right. `hzero` identifies the zero-horizon planned value with `help`; `hstep` is the real
one-action inequality: taking `a` once and then following the plan raises planned help by at most
`ρ` times the sum of prices. The result bounds every `n`-turn play by planned help plus `ρ` times
the initial total account.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `J`: the limit or account index type.
* `[Fintype Rb]`: finitely many robots.
* `F`: the actual fleet.
* `P`: the default plan and prices.
* `j`: the limit or account index.
* `help`: the terminal number whose mean is help.
* `planned`: the mean-help table for following the plan.
* `ρ`: the additional help per unit price.
* `hF`: the fleet is lawful.
* `hR`: all books are right for `P`.
* `hzero`: the zero-horizon planned value equals `help`.
* `hstep`: the one-action marginal-help inequality.
* `hρ`: nonnegativity of `ρ`.
* `n`: the number of turns.
* `ω`: the fleet background.
* `s`: the situation.
-/
theorem expect_play_le_planned_add (F : Fleet Ω S Rb Act J) (P : Prices S Rb Act J) (j : J)
    (help : S → ℝ) (planned : ℕ → S → ℝ) {ρ : ℝ} (hF : F.Lawful) (hR : F.Checked P)
    (hzero : ∀ s, planned 0 s = help s)
    (hstep : ∀ n ω s a, P.Allowed s a →
      Meas.expect (F.world ω s a) (fun z => planned n z.2) ≤
        planned (n + 1) s + ρ * ∑ i, (P.price j s i (a i) : ℝ))
    (hρ : 0 ≤ ρ) : ∀ n ω s, (∀ i k, 0 ≤ F.acc ω i k) →
      Meas.expect (F.play n ω s) (fun z => help z.2) ≤
        planned n s + ρ * ∑ i, (F.acc ω i j : ℝ) := by
  intro n
  induction n with
  | zero =>
      intro ω s hω
      simp only [Fleet.play, Meas.expect_pure, hzero]
      have htotal : 0 ≤ ∑ i, (F.acc ω i j : ℝ) :=
        Finset.sum_nonneg fun i _ => by exact_mod_cast hω i j
      have h := mul_nonneg hρ htotal
      linarith
  | succ n ih =>
      intro ω s hω
      rw [Fleet.play_succ]
      calc
        Meas.expect (F.acts ω s) (fun y => Meas.expect (F.world y.1 s y.2) fun z =>
            Meas.expect (F.play n z.1 z.2) (fun z' => help z'.2)) ≤
            Meas.expect (F.acts ω s) (fun _ => planned (n + 1) s +
              ρ * ∑ i, (F.acc ω i j : ℝ)) := by
          apply Meas.expect_mono (hF.acts ω s).1
          intro y hy
          have hright := hR ω s hω y hy
          have hallowed : P.Allowed s y.2 := fun i => (hright i).known
          have hynonneg : ∀ i k, 0 ≤ F.acc y.1 i k := fun i k => (hright i).nonneg k
          have hworld := hF.world ω s y hy
          have hcont : Meas.expect (F.world y.1 s y.2) (fun z =>
              Meas.expect (F.play n z.1 z.2) (fun z' => help z'.2)) ≤
              Meas.expect (F.world y.1 s y.2) (fun z => planned n z.2 +
                ρ * ∑ i, (F.acc z.1 i j : ℝ)) := by
            apply Meas.expect_mono hworld.1
            intro z hz
            apply ih
            rw [hF.still ω s y hy z hz]
            exact hynonneg
          have hconst : Meas.expect (F.world y.1 s y.2) (fun z => planned n z.2 +
              ρ * ∑ i, (F.acc z.1 i j : ℝ)) =
              Meas.expect (F.world y.1 s y.2) (fun z => planned n z.2) +
                ρ * ∑ i, (F.acc y.1 i j : ℝ) := by
            rw [Meas.expect_add_fun]
            congr 1
            calc
              Meas.expect (F.world y.1 s y.2) (fun z => ρ * ∑ i, (F.acc z.1 i j : ℝ)) =
                  Meas.expect (F.world y.1 s y.2) (fun _ => ρ * ∑ i, (F.acc y.1 i j : ℝ)) := by
                apply Meas.expect_congr
                intro z hz
                rw [hF.still ω s y hy z hz]
              _ = ρ * ∑ i, (F.acc y.1 i j : ℝ) := by
                rw [expect_const, hworld.2, one_mul]
          rw [hconst] at hcont
          have hstep' := hstep n y.1 s y.2 hallowed
          have hbooks : (∑ i, (P.price j s i (y.2 i) : ℝ)) +
              (∑ i, (F.acc y.1 i j : ℝ)) ≤ ∑ i, (F.acc ω i j : ℝ) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun i _ => by exact_mod_cast (hright i).pays j
          have hbooks' := mul_le_mul_of_nonneg_left hbooks hρ
          linarith
        _ = planned (n + 1) s + ρ * ∑ i, (F.acc ω i j : ℝ) := by
          rw [expect_const, (hF.acts ω s).2, one_mul]

/-- **Campaign help under a marginal bound.** `p` is a one-limit help problem, `P` its prices,
`planned` the planned-help table, and `ρ` the marginal-help bound. If `μ` is feasible, its mean
help is at most the initial mean of `planned p.turns` plus `ρ` times its mean allowance. This is
the expectation of `expect_play_le_planned_add` over the actual initial lottery.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `P`: the default plan and prices.
* `planned`: the mean-help table for following the plan.
* `ρ`: the additional help per unit price.
* `hR`: all books are right for `P`.
* `hzero`: the zero-horizon planned value equals `help`.
* `hstep`: the one-action marginal-help inequality.
* `hρ`: nonnegativity of `ρ`.
* `A`: the allowance bound, componentwise when limits are indexed.
* `μ`: the finite measure on initial states.
* `hμ`: the stated probability or feasibility hypothesis for `μ`.

The result is the planned-help plus marginal-allowance bound for `μ`.
-/
theorem meanHelp_le_planned_add (p : Problem Ω S Rb Act Unit) (P : Prices S Rb Act Unit)
    (planned : ℕ → S → ℝ) {ρ : ℝ} (hR : p.fleet.Checked P)
    (hzero : ∀ s, planned 0 s = p.help s)
    (hstep : ∀ n ω s a, P.Allowed s a →
      Meas.expect (p.fleet.world ω s a) (fun z => planned n z.2) ≤
        planned (n + 1) s + ρ * ∑ i, (P.price () s i (a i) : ℝ))
    (hρ : 0 ≤ ρ) {A : Unit → ℝ} {μ : Meas ℝ (Ω × S)} (hμ : Feasible p A μ) :
    meanHelp p μ ≤ Meas.expect μ (fun x => planned p.turns x.2) +
      ρ * meanAllowance p μ () := by
  calc
    meanHelp p μ ≤ Meas.expect μ (fun x => planned p.turns x.2 +
        ρ * accountTotal p x ()) := by
      apply Meas.expect_mono hμ.1.1
      intro x hx
      exact expect_play_le_planned_add p.fleet P () p.help planned p.lawful hR hzero hstep hρ
        p.turns x.1 x.2 (hμ.2.1 x hx)
    _ = Meas.expect μ (fun x => planned p.turns x.2) + ρ * meanAllowance p μ () := by
      rw [Meas.expect_add_fun]
      congr 1
      simpa only [meanAllowance, smul_eq_mul] using
        (Meas.expect_smul_fun μ ρ (fun x => accountTotal p x ()))

/-- **The marginal cost of help, relative to the zero-allowance optimum.** `p` is a one-limit help
problem, `P`, `planned`, and `ρ` are as in `meanHelp_le_planned_add`, and `A ≥ 0`. `hplan` says that
for every feasible initial lottery `μ`, the planned continuation is available as a feasible
zero-allowance campaign `ν`, with mean help equal to the initial mean of `planned p.turns`. Then
`U(A) ≤ U(0) + ρ * A`. The one-action hypothesis, not a whole-play help assumption, is what bounds
the additional help.

* `Ω`: the background type.
* `S`: the situation type.
* `Rb`: the robot type.
* `Act`: the action type.
* `[Fintype Rb]`: finitely many robots.
* `p`: the fleet help problem.
* `P`: the default plan and prices.
* `planned`: the mean-help table for following the plan.
* `ρ`: the additional help per unit price.
* `hR`: all books are right for `P`.
* `hzero`: the zero-horizon planned value equals `help`.
* `hstep`: the one-action marginal-help inequality.
* `hρ`: nonnegativity of `ρ`.
* `hplan`: the planned continuation is feasible at zero allowance.
* `A`: the allowance bound, componentwise when limits are indexed.
* `hA`: the stated hypothesis about `A`.

The result is `U(A) ≤ U(0) + ρ * A`.
-/
theorem optimalHelp_le_zero_add_of_marginal (p : Problem Ω S Rb Act Unit)
    (P : Prices S Rb Act Unit) (planned : ℕ → S → ℝ) {ρ : ℝ} (hR : p.fleet.Checked P)
    (hzero : ∀ s, planned 0 s = p.help s)
    (hstep : ∀ n ω s a, P.Allowed s a →
      Meas.expect (p.fleet.world ω s a) (fun z => planned n z.2) ≤
        planned (n + 1) s + ρ * ∑ i, (P.price () s i (a i) : ℝ))
    (hρ : 0 ≤ ρ)
    (hplan : ∀ {A : Unit → ℝ} {μ : Meas ℝ (Ω × S)}, Feasible p A μ →
      ∃ ν, Feasible p (fun _ => 0) ν ∧
        meanHelp p ν = Meas.expect μ (fun x => planned p.turns x.2))
    {A : ℝ} (hA : 0 ≤ A) :
    optimalHelp p (fun _ => A) ≤ optimalHelp p (fun _ => 0) + ρ * A := by
  apply csSup_le (values_nonempty p (A := fun _ => A) (fun _ => hA))
  rintro r ⟨μ, hμ, rfl⟩
  have hcamp := meanHelp_le_planned_add p P planned hR hzero hstep hρ hμ
  obtain ⟨ν, hν, hνhelp⟩ := hplan hμ
  have hνle : meanHelp p ν ≤ optimalHelp p (fun _ => 0) :=
    le_csSup (values_bddAbove p _) ⟨ν, hν, rfl⟩
  have hcost := hμ.2.2 ()
  have hcost' := mul_le_mul_of_nonneg_left hcost hρ
  rw [← hνhelp] at hcamp
  dsimp only at hcost'
  linarith

end FleetHelp

end SafeAgents
