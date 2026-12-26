import Trial.Rules.HierPlay

/-!
# The note's rule where situations recur (trial)

Where every play ends, exactly one policy of the robot is consistent with the note's rule
`π(a|s) ∝ 2^(β Q(s,a))`, if `Q` is computed for what the robot will really do
(`OpenHier.consistent_exactly_one`). Here a situation may come back, and plays need not end. A
policy gives the robot's law in each situation; it does not count how often the situation has
occurred.

The numbers of the metric are then solutions of the note's recursions instead of values that are
computed from the end. Let `F` be a finite set of situations that a play does not leave
(`OpenHier.StaysIn`).

* `CountsOn F p V`: the numbers `V` are at least 1 and solve the recursion for the weighted numbers
  of goals under the policy `p`. **There is at most one such solution** (`CountsOn.unique`), so it
  is the number that the metric for endless plays has where it is finite.
* `LowsOn F p V W`: the numbers `W` are positive and solve the recursion for `V_L`.
* `Steady F p V W`: moreover the note's rule gives the policy `p` back.

Where time goes on (`TimeRuns`) there is also at most one solution `W` (`LowsOn.unique`), and the
equations alone make it positive (`lowsOn_of_eq`).

* `Trial/Rules/EndlessRuleEnds.lean`: where every play ends this is the rule that is known already.
* `Trial/Rules/EndlessRuleExists.lean`: some policy is consistent (`steady_exists`).
* `Trial/Rules/EndlessRuleExample.lean`: there may be several; an example with exactly three.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))

/-- **A finite set of situations that a play does not leave**: not by a hand-over, not by a move,
and not on the way to a waypoint of a human.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `F`: the set

The result is a proposition. -/
structure StaysIn : Prop where
  /-- a hand-over leads into the set

  * `s`, `μ`: a situation of the set where a hand-over is due, and its law
  * `s'`: a situation that may be handed over to -/
  hand : ∀ s ∈ F, ∀ μ, N.base.hand s = some μ → ∀ s' ∈ μ.support, s' ∈ F
  /-- a move leads into the set

  * `ix`, `up`: a situation of the set where the robot chooses
  * `a`, `m`: an action of its menu, and a duration and landing that may happen -/
  move : ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    ∀ a ∈ N.base.menuAt (ix :: up), ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
      (⟨ix.1, m.2⟩ : Σ i, St i) :: up ∈ F
  /-- the waypoints lie in the set

  * `ix`, `up`: a situation of the set where the robot chooses
  * `h`, `y`: a human, and one of their waypoints there -/
  way : ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    ∀ h, ∀ y ∈ (N.base.model ix.1).ways h ix.2, (⟨ix.1, y.2⟩ : Σ i, St i) :: up ∈ F

/-- **The weight of a waypoint in the recursion**: `(Ψ(y)/p₀)^(1−ζ) q(y)^ζ`, where `q(y)` is the
discounted chance of the waypoint for a human who aims at it, under the policy of the robot.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy
* `h`: the human
* `ix`, `up`: the state of the finest model with its name, and the chain above it
* `y`: the waypoint

The result is a number. -/
noncomputable def wayTerm (p : Sit ι St → Ar → ℝ) (h : H) (ix : Σ i, St i) (up : Sit ι St)
    (y : Option A × St ix.1) : ℝ :=
  termReal N.par.ζ ((N.base.model ix.1).wayW h y / N.par.p₀)
    (∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
      Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH))

/-- **Numbers that solve the recursion for the weighted numbers of goals**, on a set of situations
and under a policy of the robot.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `F`: the set
* `p`: the policy
* `V`: a number for each human and situation

The result is a proposition. -/
structure CountsOn (p : Sit ι St → Ar → ℝ) (V : H → Sit ι St → ℝ) : Prop where
  /-- the numbers are at least 1

  * `h`, `s`: the human and the situation -/
  one_le : ∀ h, ∀ s ∈ F, 1 ≤ V h s
  /-- at a hand-over it is the mean

  * `h`, `s`, `μ`: the human, the situation, and the law of the hand-over -/
  hand : ∀ h, ∀ s ∈ F, ∀ μ, N.base.hand s = some μ → V h s = Meas.expect μ (V h)
  /-- at the edge it is the given number

  * `h`, `s`: the human and the situation -/
  edge : ∀ h, ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true → V h s = N.edgeV h s
  /-- where the robot chooses it is 1 plus the sum over the waypoints

  * `h`: the human
  * `ix`, `up`: the state of the finest model with its name, and the chain above it -/
  move : ∀ h (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    V h (ix :: up) = 1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2,
      N.wayTerm p h ix up y * V h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)

/-- **The power of all, from the weighted numbers of goals.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `V`: a number for each human and situation
* `s`: the situation

The result is a number. -/
noncomputable def powerOf [Fintype H] (V : H → Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  levelP N.par.ξ N.base.humans fun h => levelI N.par.ζ (V h s)

/-- **What one move adds to `V_L`, with what comes later**: while the move lasts the power of all
counts, and afterwards the discounted value of the landing.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `V`, `W`: the weighted numbers of goals, and the values of `V_L`
* `ix`, `up`: the state of the finest model with its name, and the chain above it
* `a`: the action of the robot

The result is a mean over the duration and the landing of the move. -/
noncomputable def lowAfter [Fintype H] (V : H → Sit ι St → ℝ) (W : Sit ι St → ℝ) (ix : Σ i, St i)
    (up : Sit ι St) (a : Ar) : ℝ :=
  Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) fun m =>
    (2 : ℝ) ^ (-(N.par.η * N.powerOf V (ix :: up))) * stayExp N.par.ωr m.1 +
      expFactor N.par.ωr m.1 * W ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)

/-- **Numbers that solve the recursion for `V_L`**, on a set of situations and under a policy of the
robot.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `F`: the set
* `p`: the policy
* `V`: the weighted numbers of goals
* `W`: a number for each situation

The result is a proposition. -/
structure LowsOn [Fintype H] (p : Sit ι St → Ar → ℝ) (V : H → Sit ι St → ℝ) (W : Sit ι St → ℝ) :
    Prop where
  /-- the numbers are positive

  * `s`: the situation -/
  pos : ∀ s ∈ F, 0 < W s
  /-- at a hand-over it is the mean

  * `s`, `μ`: the situation, and the law of the hand-over -/
  hand : ∀ s ∈ F, ∀ μ, N.base.hand s = some μ → W s = Meas.expect μ W
  /-- at the edge it is the given number

  * `s`: the situation -/
  edge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true → W s = N.edgeVL s
  /-- where the robot chooses it is a mean over the robot's action and the move

  * `ix`, `up`: the state of the finest model with its name, and the chain above it -/
  move : ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    W (ix :: up) = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
      N.lowAfter V W ix up a

/-- **The note's rule for given values of `V_L`**: an action gets a probability in proportion to
`2^(β Q)`, where `Q` is the level of the mean of `V_L` after the move.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `W`: the values of `V_L`
* `s`, `a`: the situation and the action

The result is a number; it is 0 for an action that is not on the menu. -/
noncomputable def ruleOf (W : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) : ℝ :=
  softRule (N.base.menuAt s) N.par.β (fun c => levelL N.par.η (N.after W s c)) a

/-- **A policy that the note's rule gives back, with the numbers that belong to it.** The numbers
solve the recursions of the metric under the policy, and the rule computed from them is the policy.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `F`: a finite set of situations that a play does not leave
* `p`: the policy: a law for each situation, however often it comes back
* `V`: the weighted numbers of goals
* `W`: the values of `V_L`

The result is a proposition on the situations of the set. -/
structure Steady [Fintype H] (p : Sit ι St → Ar → ℝ) (V : H → Sit ι St → ℝ) (W : Sit ι St → ℝ) :
    Prop where
  /-- the weighted numbers of goals solve their recursion -/
  counts : N.CountsOn F p V
  /-- the values of `V_L` solve theirs -/
  lows : N.LowsOn F p V W
  /-- the rule gives the policy back

  * `s`, `a`: a situation where the robot chooses, and an action -/
  rule : ∀ s ∈ F, N.Moves s → ∀ a, p s a = N.ruleOf W s a

variable {N F}

/-! ### At most one solution -/

/-- the weight of a waypoint is not negative.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `hS`: the signs of the data
* `p`: a policy
* `h`, `ix`, `up`, `y`: the human, the situation and the waypoint
* `hq`: the policy gives no action of the menu a negative weight there

The result is an inequality. -/
theorem wayTerm_nonneg (hS : N.Sound) {p : Sit ι St → Ar → ℝ} (h : H) {ix : Σ i, St i}
    {up : Sit ι St} (y : Option A × St ix.1)
    (hq : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2, 0 ≤ p (ix :: up) a) :
    0 ≤ N.wayTerm p h ix up y := by
  have h1 : 0 ≤ ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
      Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) :=
    Finset.sum_nonneg fun a ha => mul_nonneg (hq a ha)
      (Finset.sum_nonneg fun d _ => mul_nonneg (hS.aim ix.1 h ix.2 y a d) (Real.exp_pos _).le)
  have h2 : 0 ≤ (N.base.model ix.1).wayW h y := by
    refine mul_nonneg ?_ (hS.stateW _ _)
    cases y.1 with
    | none => exact zero_le_one
    | some b => exact hS.actW _ _ _
  exact mul_nonneg (Real.rpow_nonneg (div_nonneg h2 hS.unit) _) (Real.rpow_nonneg h1 _)

/-- **A maximum principle for plays in which situations recur.** Let `V` be positive on a finite set
that a play does not leave, and at a hand-over its own mean. Suppose that `D` is not positive at the
edge and at most its own mean at a hand-over. Suppose further: if `D ≤ c V` everywhere, with strict
inequality at the situations of lower rank, then `D < c V` where the robot chooses. Then `D` is not
positive.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `s`: the situation
* `hH`, `hS`, `hF`: hand-overs lower the rank; the signs of the data; the set is not left
* `V`, `hV`, `hV'`: a positive function that is its own mean at a hand-over
* `D`, `h1`, `h2`, `h3`: the other function, and the three assumptions on it

The result is `D ≤ 0` on the set. -/
theorem max_principle (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) {V D : Sit ι St → ℝ}
    (hV : ∀ s ∈ F, 0 < V s)
    (hV' : ∀ s ∈ F, ∀ μ, N.base.hand s = some μ → V s = Meas.expect μ V)
    (h1 : ∀ s ∈ F, ∀ μ, N.base.hand s = some μ → D s ≤ Meas.expect μ D)
    (h2 : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true → D s ≤ 0)
    (h3 : ∀ s ∈ F, N.Moves s → ∀ c, 0 < c → (∀ s' ∈ F, D s' ≤ c * V s') →
      (∀ s' ∈ F, N.base.rank s' < N.base.rank s → D s' < c * V s') → D s < c * V s) :
    ∀ s ∈ F, D s ≤ 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨s₀, hs₀, h₀⟩ := hne
  obtain ⟨s₁, hs₁, hmax⟩ := Finset.exists_max_image F (fun s => D s / V s) ⟨s₀, hs₀⟩
  have hc : 0 < D s₁ / V s₁ := (div_pos h₀ (hV s₀ hs₀)).trans_le (hmax s₀ hs₀)
  generalize hce : D s₁ / V s₁ = c at hc hmax
  have hle : ∀ s ∈ F, D s ≤ c * V s := fun s hs => (div_le_iff₀ (hV s hs)).1 (hmax s hs)
  -- among the situations where the ratio is greatest, one of least rank
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (F.filter fun s => D s = c * V s) N.base.rank
    ⟨s₁, Finset.mem_filter.2 ⟨hs₁, (div_eq_iff (hV s₁ hs₁).ne').1 hce⟩⟩
  obtain ⟨hsF, hse⟩ := Finset.mem_filter.1 hs
  have hlow : ∀ s' ∈ F, N.base.rank s' < N.base.rank s → D s' < c * V s' := fun s' hs' hr =>
    lt_of_le_of_ne (hle s' hs') fun e =>
      absurd (hmin s' (Finset.mem_filter.2 ⟨hs', e⟩)) (not_le.2 hr)
  cases hh : N.base.hand s with
  | some μ =>
    have h4 : 0 < Meas.expect μ fun s' => c * V s' - D s' :=
      WholeLow.expect_pos_on (hS.handed s μ hh) fun s' hs' =>
        sub_pos.2 (hlow s' (hF.hand s hsF μ hh s' hs') (hH s μ hh s' hs'))
    have h5 : (Meas.expect μ fun s' => c * V s' - D s') =
        c * Meas.expect μ V - Meas.expect μ D := by
      simp only [Meas.expect, Finsupp.sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [h5, ← hV' s hsF μ hh] at h4
    linarith [h1 s hsF μ hh]
  | none =>
    cases he : N.base.atEdge s with
    | true => exact absurd (h2 s hsF hh he) (not_le.2 (hse ▸ mul_pos hc (hV s hsF)))
    | false => exact absurd hse (h3 s hsF ⟨hh, he⟩ c hc hle hlow).ne

/-- **A policy that gives laws on the menus of a set.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `F`: the set
* `p`: the policy

The result is a proposition on the situations of the set where the robot chooses. -/
def LawsIn (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St)) (p : Sit ι St → Ar → ℝ) : Prop :=
  ∀ s ∈ F, N.Moves s → p s ∈ lawsOn (N.base.menuAt s).toList

/-- **Numbers that one round of the recursion does not lower lie below the solution.** Suppose that
`U` is at most what one round makes of it. Then `U ≤ V`, if `V` solves the recursion.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `s`: the situation
* `hH`, `hS`, `hF`: hand-overs lower the rank; the signs of the data; the set is not left
* `p`, `hp`: a policy that gives laws on the menus
* `V`, `hV`: a solution
* `h`: the human
* `U`, `h1`, `h2`, `h3`: the numbers, and the assumption at a hand-over, at the edge, and where the
  robot chooses

The result is an inequality on the set. -/
theorem CountsOn.le_of_round (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F)
    {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) {V : H → Sit ι St → ℝ} (hV : N.CountsOn F p V)
    (h : H) {U : Sit ι St → ℝ}
    (h1 : ∀ s ∈ F, ∀ μ, N.base.hand s = some μ → U s ≤ Meas.expect μ U)
    (h2 : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true → U s ≤ N.edgeV h s)
    (h3 : ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
      U (ix :: up) ≤ 1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2,
        N.wayTerm p h ix up y * U ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)) :
    ∀ s ∈ F, U s ≤ V h s := by
  have key := max_principle (N := N) (F := F) hH hS hF (V := V h) (D := fun s => U s - V h s)
    (fun s hs => zero_lt_one.trans_le (hV.one_le h s hs)) (hV.hand h)
    (fun s hs μ hμ => by
      have e : (Meas.expect μ fun s => U s - V h s) = Meas.expect μ U - Meas.expect μ (V h) := by
        simp only [Meas.expect, Finsupp.sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [e, ← hV.hand h s hs μ hμ]
      exact sub_le_sub_right (h1 s hs μ hμ) _)
    (fun s hs hn he => sub_nonpos.2 ((h2 s hs hn he).trans (hV.edge h s hs hn he).ge)) ?_
  · exact fun s hs => sub_nonpos.1 (key s hs)
  intro s hs hm c hc hle _
  match s, hs, hm with
  | [], _, hm => exact absurd hm.2 (by simp [atEdge])
  | ix :: up, hs, hm =>
    have hw : ∀ y, 0 ≤ N.wayTerm p h ix up y := fun y => wayTerm_nonneg hS h y fun a ha =>
      (hp _ hs hm).1 a
    have e1 := h3 ix up hs hm
    have e2 := hV.move h ix up hs hm
    have e3 : ∑ y ∈ (N.base.model ix.1).ways h ix.2,
          N.wayTerm p h ix up y * U ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) -
        ∑ y ∈ (N.base.model ix.1).ways h ix.2,
          N.wayTerm p h ix up y * V h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) ≤
        c * ∑ y ∈ (N.base.model ix.1).ways h ix.2,
          N.wayTerm p h ix up y * V h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun y hy => ?_
      have := mul_le_mul_of_nonneg_left (hle _ (hF.way ix up hs hm h y hy)) (hw y)
      linarith
    show U (ix :: up) - V h (ix :: up) < c * V h (ix :: up)
    nlinarith

/-- **There is at most one solution of the recursion for the weighted numbers of goals.** So such a
solution is the number that belongs to the policy.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `s`: the situation
* `hH`, `hS`, `hF`: hand-overs lower the rank; the signs of the data; the set is not left
* `p`, `hp`: a policy that gives laws on the menus
* `V`, `V'`, `hV`, `hV'`: two solutions
* `h`: the human

The result is that they agree on the set. -/
theorem CountsOn.unique (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F)
    {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) {V V' : H → Sit ι St → ℝ} (hV : N.CountsOn F p V)
    (hV' : N.CountsOn F p V') (h : H) : ∀ s ∈ F, V h s = V' h s := fun s hs =>
  le_antisymm
    (hV'.le_of_round hH hS hF hp h (fun s hs μ hμ => (hV.hand h s hs μ hμ).le)
      (fun s hs hn he => (hV.edge h s hs hn he).le) (fun ix up hs hm => (hV.move h ix up hs hm).le)
      s hs)
    (hV.le_of_round hH hS hF hp h (fun s hs μ hμ => (hV'.hand h s hs μ hμ).le)
      (fun s hs hn he => (hV'.edge h s hs hn he).le)
      (fun ix up hs hm => (hV'.move h ix up hs hm).le) s hs)

/-! ### Long-term power -/

/-- **Time goes on**: every action of the robot takes time with positive probability, or else it
leads to situations of lower rank only. So in every loop some move can take time.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `F`: the set

The result is a proposition on the situations of the set where the robot chooses. -/
def TimeRuns (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St)) : Prop :=
  ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    ∀ a ∈ N.base.menuAt (ix :: up),
      (∃ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support, 0 < m.1) ∨
      ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
        N.base.rank ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) < N.base.rank (ix :: up)

/-- the mean of a function that is at most `c`, and less at some point that may happen, is less than
`c`.

* `X`: the points
* `μ`, `hμ`: a probability
* `f`, `c`: the function and the bound
* `h`, `h'`: the two assumptions

The result is an inequality. -/
theorem expect_lt_of {X : Type} {μ : Meas ℝ X} (hμ : Meas.IsProb μ) {f : X → ℝ} {c : ℝ}
    (h : ∀ x ∈ μ.support, f x ≤ c) (h' : ∃ x ∈ μ.support, f x < c) : Meas.expect μ f < c := by
  obtain ⟨x, hx, hlt⟩ := h'
  have e : c = ∑ x ∈ μ.support, μ x * c := by
    rw [← Finset.sum_mul, show ∑ x ∈ μ.support, μ x = 1 from hμ.2, one_mul]
  rw [show Meas.expect μ f = ∑ x ∈ μ.support, μ x * f x from rfl, e]
  have hpos : ∀ x ∈ μ.support, 0 < μ x := fun x hx =>
    lt_of_le_of_ne (hμ.1 x) (Ne.symm (Finsupp.mem_support_iff.1 hx))
  exact Finset.sum_lt_sum (fun x hx => mul_le_mul_of_nonneg_left (h x hx) (hpos x hx).le)
    ⟨x, hx, mul_lt_mul_of_pos_left hlt (hpos x hx)⟩

/-- **The linear part of one round of the recursion for `V_L`**: the mean at a hand-over, 0 at the
edge, and the discounted mean after the move where the robot chooses.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy
* `f`: a function on the situations
* `s`: the situation

The result is a number. -/
noncomputable def lowPart (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ) (f : Sit ι St → ℝ)
    (s : Sit ι St) : ℝ :=
  match N.base.hand s with
  | some μ => Meas.expect μ f
  | none => if N.base.atEdge s = true then 0 else
      ∑ a ∈ N.base.menuAt s, p s a *
        mean (fun i x => (N.base.model i).moveLawOf x a) (fun d s' => expFactor N.par.ωr d * f s') s

/-- **The part of the recursion for `V_L` that is given**: 0 at a hand-over, the given value at the
edge, and the value of the power of all during the move where the robot chooses.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `N`: the data
* `p`: the policy
* `V`: the weighted numbers of goals
* `s`: the situation

The result is a number. -/
noncomputable def lowGiven [Fintype H] (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ)
    (V : H → Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  match N.base.hand s with
  | some _ => 0
  | none => if N.base.atEdge s = true then N.edgeVL s else
      ∑ a ∈ N.base.menuAt s, p s a * mean (fun i x => (N.base.model i).moveLawOf x a)
        (fun d _ => (2 : ℝ) ^ (-(N.par.η * N.powerOf V s)) * stayExp N.par.ωr d) s

/-- the mean of a sum.

* `X`: the points
* `μ`: a finite measure
* `f`, `g`: two functions

The result is an equation. -/
theorem expect_add' {X : Type} (μ : Meas ℝ X) (f g : X → ℝ) :
    (Meas.expect μ fun x => f x + g x) = Meas.expect μ f + Meas.expect μ g := by
  simp only [Meas.expect, Finsupp.sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => mul_add _ _ _

/-- the mean of a multiple.

* `X`: the points
* `μ`: a finite measure
* `c`, `f`: a number and a function

The result is an equation. -/
theorem expect_mul' {X : Type} (μ : Meas ℝ X) (c : ℝ) (f : X → ℝ) :
    (Meas.expect μ fun x => c * f x) = c * Meas.expect μ f := by
  simp only [Meas.expect, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    show μ x * (c * f x) = c * (μ x * f x)
    ring

/-- **The recursion for `V_L` is one linear system**: a function solves it if and only if it is the
given part plus the linear part of itself.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `[Fintype H]`: finitely many humans
* `p`, `V`: the policy and the weighted numbers of goals
* `W`: a function on the situations

The result is an equivalence with the three equations of `LowsOn`. -/
theorem low_iff [Fintype H] {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ} :
    (∀ s ∈ F, W s = N.lowGiven p V s + N.lowPart p W s) ↔
      (∀ s ∈ F, ∀ μ, N.base.hand s = some μ → W s = Meas.expect μ W) ∧
      (∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true → W s = N.edgeVL s) ∧
      ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
        W (ix :: up) = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
          N.lowAfter V W ix up a := by
  have hmove : ∀ (ix : Σ i, St i) (up : Sit ι St), N.Moves (ix :: up) →
      N.lowGiven p V (ix :: up) + N.lowPart p W (ix :: up) =
        ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a * N.lowAfter V W ix up a := by
    intro ix up hm
    unfold lowGiven lowPart
    rw [hm.1]
    simp only [hm.2, Bool.false_eq_true, ite_false]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← mul_add]
    exact congrArg _ (expect_add' _ _ _).symm
  constructor
  · intro h
    refine ⟨fun s hs μ hμ => ?_, fun s hs hn he => ?_, fun ix up hs hm => (h _ hs).trans
      (hmove ix up hm)⟩
    · have := h s hs
      unfold lowGiven lowPart at this
      rw [hμ] at this
      simpa using this
    · have := h s hs
      unfold lowGiven lowPart at this
      rw [hn] at this
      simpa [he] using this
  · rintro ⟨h1, h2, h3⟩ s hs
    cases hμ : N.base.hand s with
    | some μ =>
      unfold lowGiven lowPart
      rw [hμ]
      simpa using h1 s hs μ hμ
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        unfold lowGiven lowPart
        rw [hμ]
        simpa [he] using h2 s hs hμ he
      | false =>
        match s, hs, hμ, he with
        | [], _, _, he => exact absurd he (by simp [atEdge])
        | ix :: up, hs, hμ, he => exact (h3 ix up hs ⟨hμ, he⟩).trans (hmove ix up ⟨hμ, he⟩).symm

/-- the discount of a move that takes time is less than 1, and every discount is at most 1.

* `ω`, `hω`: a positive rate
* `d`, `hd`: a duration that is not negative

The result is a pair of statements. -/
theorem disc_le {ω : ℝ} (hω : 0 < ω) {d : ℝ} (hd : 0 ≤ d) :
    expFactor ω d ≤ 1 ∧ (0 < d → expFactor ω d < 1) := by
  refine ⟨Real.exp_le_one_iff.2 ?_, fun h => (Real.exp_lt_exp.2 ?_).trans_eq Real.exp_zero⟩
  · have := mul_nonneg hω.le hd
    linarith
  · have := mul_pos hω h
    linarith

/-- **After a move the discounted mean is less than a bound that holds everywhere.** Let `f ≤ c` on
the set, with `f < c` at the situations of lower rank, and let `c` be positive. Then the discounted
mean of `f` after every action is less than `c`, if time goes on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `hS`, `hF`, `hT`: the signs of the data; the set is not left; time goes on
* `ix`, `up`, `hs`, `hm`: a situation of the set where the robot chooses
* `a`, `ha`: an action of its menu
* `f`, `c`, `hc`, `h1`, `h2`: the function, the bound and the assumptions

The result is an inequality. -/
theorem disc_mean_lt (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F) {ix : Σ i, St i}
    {up : Sit ι St} (hs : ix :: up ∈ F) (hm : N.Moves (ix :: up)) {a : Ar}
    (ha : a ∈ N.base.menuAt (ix :: up)) {f : Sit ι St → ℝ} {c : ℝ} (hc : 0 < c)
    (h1 : ∀ s ∈ F, f s ≤ c)
    (h2 : ∀ s ∈ F, N.base.rank s < N.base.rank (ix :: up) → f s < c) :
    Meas.expect ((N.base.model ix.1).moveLawOf ix.2 a) (fun m =>
      expFactor N.par.ωr m.1 * f ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)) < c := by
  have hp := hS.move ix.1 ix.2 hm.2 a ha
  have hd := hS.dur ix.1 ix.2 hm.2 a ha
  have hle : ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
      expFactor N.par.ωr m.1 * f ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) ≤ c := fun m hm' => by
    have e1 : 0 < expFactor N.par.ωr m.1 := Real.exp_pos _
    have e2 := (disc_le hS.rate (hd m hm')).1
    have e3 := h1 _ (hF.move ix up hs hm a ha m hm')
    calc expFactor N.par.ωr m.1 * f _ ≤ expFactor N.par.ωr m.1 * c :=
          mul_le_mul_of_nonneg_left e3 e1.le
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right e2 hc.le
      _ = c := one_mul c
  refine expect_lt_of hp hle ?_
  rcases hT ix up hs hm a ha with ⟨m, hm', h0⟩ | hr
  · refine ⟨m, hm', ?_⟩
    have e1 : 0 < expFactor N.par.ωr m.1 := Real.exp_pos _
    calc expFactor N.par.ωr m.1 * f _ ≤ expFactor N.par.ωr m.1 * c :=
          mul_le_mul_of_nonneg_left (h1 _ (hF.move ix up hs hm a ha m hm')) e1.le
      _ < 1 * c := mul_lt_mul_of_pos_right ((disc_le hS.rate h0.le).2 h0) hc
      _ = c := one_mul c
  · obtain ⟨m, hm'⟩ : ((N.base.model ix.1).moveLawOf ix.2 a).support.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hp.2
      rw [show Meas.mass _ = ∑ x ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
        ((N.base.model ix.1).moveLawOf ix.2 a) x from rfl, h] at this
      exact absurd this (by simp)
    refine ⟨m, hm', ?_⟩
    have e1 : 0 < expFactor N.par.ωr m.1 := Real.exp_pos _
    have e3 := h2 _ (hF.move ix up hs hm a ha m hm') (hr m hm')
    calc expFactor N.par.ωr m.1 * f _ < expFactor N.par.ωr m.1 * c := mul_lt_mul_of_pos_left e3 e1
      _ ≤ 1 * c := mul_le_mul_of_nonneg_right (disc_le hS.rate (hd m hm')).1 hc.le
      _ = c := one_mul c

/-- a mean over the actions of numbers that are less than `c` is less than `c`.

* `Ar`: the robot's actions (implicit)
* `t`: the menu
* `q`, `hq`: a law on it
* `g`, `c`, `h`: the numbers and the bound

The result is an inequality. -/
theorem sum_lt_of_laws {t : Finset Ar} {q : Ar → ℝ} (hq : q ∈ lawsOn t.toList) {g : Ar → ℝ} {c : ℝ}
    (h : ∀ a ∈ t, g a < c) : ∑ a ∈ t, q a * g a < c := by
  have h1 := sum_laws hq
  have e : c = ∑ a ∈ t, q a * c := by rw [← Finset.sum_mul, h1, one_mul]
  have hex : ∃ a ∈ t, 0 < q a := by
    by_contra hne
    push Not at hne
    have := Finset.sum_nonpos hne
    rw [h1] at this
    exact absurd this (by norm_num)
  obtain ⟨a, ha, h0⟩ := hex
  rw [e]
  exact Finset.sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (h a ha).le (hq.1 a))
    ⟨a, ha, mul_lt_mul_of_pos_left (h a ha) h0⟩

/-- **The linear part of the recursion for `V_L` gives back only the function 0**, if time goes on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `s`: the situation
* `hH`, `hS`, `hF`, `hT`: hand-overs lower the rank; the signs of the data; the set is not left;
  time goes on
* `p`, `hp`: a policy that gives laws on the menus
* `f`, `hf`: a function that the linear part gives back

The result is that the function is at most 0 on the set; the same holds for `−f`. -/
theorem lowPart_zero (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) {f : Sit ι St → ℝ}
    (hf : ∀ s ∈ F, f s ≤ N.lowPart p f s) : ∀ s ∈ F, f s ≤ 0 := by
  refine max_principle (N := N) (F := F) hH hS hF (V := fun _ => 1) (D := f)
    (fun _ _ => zero_lt_one) (fun s _ μ hμ => ?_) (fun s hs μ hμ => ?_) (fun s hs hn he => ?_) ?_
  · have := (hS.handed s μ hμ).2
    simpa [Meas.expect, Meas.mass] using this.symm
  · have := hf s hs
    unfold lowPart at this
    rwa [hμ] at this
  · have := hf s hs
    unfold lowPart at this
    rw [hn] at this
    simpa [he] using this
  · intro s hs hm c hc h1 h2
    match s, hs, hm, h2 with
    | [], _, hm, _ => exact absurd hm.2 (by simp [atEdge])
    | ix :: up, hs, hm, h2 =>
      have h := hf _ hs
      unfold lowPart at h
      rw [hm.1] at h
      simp only [hm.2, Bool.false_eq_true, ite_false] at h
      rw [mul_one]
      refine h.trans_lt (sum_lt_of_laws (hp _ hs hm) fun a ha => ?_)
      exact disc_mean_lt hS hF hT hs hm ha hc (fun s hs => (h1 s hs).trans_eq (mul_one c))
        fun s hs hr => (h2 s hs hr).trans_eq (mul_one c)

/-- the mean over a move is linear.

* `ι`, `St`: the names of the models, the states of each model (implicit)
* `law`: a law of moves, for each model and state
* `c`, `f`, `g`: a number and two functions of the duration and the next situation
* `s`: the situation

The result is an equation. -/
theorem mean_lin (law : (i : ι) → St i → Meas ℝ (ℝ × St i)) (c : ℝ) (f g : ℝ → Sit ι St → ℝ)
    (s : Sit ι St) :
    mean law (fun d s' => c * f d s' + g d s') s = c * mean law f s + mean law g s := by
  match s with
  | [] => simp [mean]
  | ix :: up =>
    have h1 := expect_add' (law ix.1 ix.2)
      (fun m => c * f m.1 ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))
      (fun m => g m.1 ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))
    rw [expect_mul'] at h1
    exact h1

/-- the linear part is linear.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `p`: the policy
* `c`, `f`, `g`: a number and two functions
* `s`: the situation

The result is an equation. -/
theorem lowPart_lin (p : Sit ι St → Ar → ℝ) (c : ℝ) (f g : Sit ι St → ℝ) (s : Sit ι St) :
    N.lowPart p (fun s => c * f s + g s) s = c * N.lowPart p f s + N.lowPart p g s := by
  unfold lowPart
  cases N.base.hand s with
  | some μ =>
    show (Meas.expect μ fun s => c * f s + g s) = c * Meas.expect μ f + Meas.expect μ g
    rw [expect_add' μ (fun s => c * f s) g, expect_mul']
  | none =>
    cases N.base.atEdge s with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show (fun d s' => expFactor N.par.ωr d * (c * f s' + g s')) = fun d s' =>
        c * (expFactor N.par.ωr d * f s') + expFactor N.par.ωr d * g s' from
          funext fun d => funext fun s' => by ring, mean_lin]
      ring

/-- **There is at most one solution of the recursion for `V_L`**, if time goes on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `s`: the situation
* `[Fintype H]`: finitely many humans
* `hH`, `hS`, `hF`, `hT`: hand-overs lower the rank; the signs of the data; the set is not left;
  time goes on
* `p`, `hp`, `V`: a policy that gives laws on the menus, and the weighted numbers of goals
* `W`, `W'`, `hW`, `hW'`: two solutions

The result is that they agree on the set. -/
theorem LowsOn.unique [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F)
    (hT : N.TimeRuns F) {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) {V : H → Sit ι St → ℝ}
    {W W' : Sit ι St → ℝ} (hW : N.LowsOn F p V W) (hW' : N.LowsOn F p V W') :
    ∀ s ∈ F, W s = W' s := by
  have key : ∀ {W W' : Sit ι St → ℝ}, N.LowsOn F p V W → N.LowsOn F p V W' →
      ∀ s ∈ F, W s ≤ W' s := fun {W W'} hW hW' s hs => by
    have e := low_iff.2 ⟨hW.hand, hW.edge, hW.move⟩
    have e' := low_iff.2 ⟨hW'.hand, hW'.edge, hW'.move⟩
    have h := lowPart_zero hH hS hF hT hp (f := fun s => -1 * W' s + W s) (fun s hs => by
      rw [lowPart_lin]
      linarith [e s hs, e' s hs]) s hs
    linarith
  exact fun s hs => le_antisymm (key hW hW' s hs) (key hW' hW s hs)

/-- the weight of a stay is not negative, and positive for a stay that takes time.

* `ω`, `hω`: a positive rate
* `d`, `hd`: a duration that is not negative

The result is a pair of statements. -/
theorem stay_nonneg {ω : ℝ} (hω : 0 < ω) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ stayExp ω d ∧ (0 < d → 0 < stayExp ω d) :=
  ⟨div_nonneg (sub_nonneg.2 (disc_le hω hd).1) hω.le,
    fun h => div_pos (sub_pos.2 ((disc_le hω hd).2 h)) hω⟩

/-- a probability has some point that may happen.

* `X`: the points
* `μ`, `hμ`: a probability

The result is that its support is not empty. -/
theorem support_nonempty {X : Type} {μ : Meas ℝ X} (hμ : Meas.IsProb μ) : μ.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := hμ.2
  rw [show Meas.mass μ = ∑ x ∈ μ.support, μ x from rfl, h] at this
  exact absurd this (by simp)

/-- **What a move adds, with a value that comes later, exceeds a bound that is not positive**: if
the later value is at least `w ≤ 0`, so is the whole; and the whole is more if the move takes time
or if the later value is more.

* `ω`, `hω`: a positive rate
* `d`, `hd`: a duration that is not negative
* `k`, `hk`: a positive weight
* `w`, `hw`, `x`, `hx`: the bound, and the value that comes later

The result is a pair of statements. -/
theorem low_step {ω : ℝ} (hω : 0 < ω) {d : ℝ} (hd : 0 ≤ d) {k : ℝ} (hk : 0 < k) {w x : ℝ}
    (hw : w ≤ 0) (hx : w ≤ x) :
    w ≤ k * stayExp ω d + expFactor ω d * x ∧
      (0 < d ∨ w < x → w < k * stayExp ω d + expFactor ω d * x) := by
  obtain ⟨c2, c3⟩ := stay_nonneg hω hd
  have c4 : 0 < expFactor ω d := Real.exp_pos _
  have c5 := (disc_le hω hd).1
  have c7 : w ≤ expFactor ω d * w := by nlinarith
  have c8 := mul_le_mul_of_nonneg_left hx c4.le
  have c9 := mul_nonneg hk.le c2
  refine ⟨by linarith, fun h => ?_⟩
  rcases h with h | h
  · linarith [mul_pos hk (c3 h)]
  · linarith [mul_lt_mul_of_pos_left h c4]

/-- the mean of a function that is at least `c`, and more at some point that may happen, is more
than `c`.

* `X`: the points
* `μ`, `hμ`: a probability
* `f`, `c`: the function and the bound
* `h`, `h'`: the two assumptions

The result is an inequality. -/
theorem lt_expect_of {X : Type} {μ : Meas ℝ X} (hμ : Meas.IsProb μ) {f : X → ℝ} {c : ℝ}
    (h : ∀ x ∈ μ.support, c ≤ f x) (h' : ∃ x ∈ μ.support, c < f x) : c < Meas.expect μ f := by
  obtain ⟨x, hx, hlt⟩ := h'
  have := expect_lt_of hμ (f := fun x => -1 * f x) (c := -1 * c)
    (fun x hx => by linarith [h x hx]) ⟨x, hx, by linarith⟩
  rw [expect_mul'] at this
  linarith

/-- **After every action the value is more than a bound that is not positive** and holds everywhere,
strictly at situations of lower rank, if time goes on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `[Fintype H]`: finitely many humans
* `hS`, `hF`, `hT`: the signs of the data; the set is not left; time goes on
* `V`, `W`: the weighted numbers of goals, and a function on the situations
* `ix`, `up`, `hs`, `hm`: a situation of the set where the robot chooses
* `a`, `ha`: an action of its menu
* `w`, `hw`, `h1`, `h2`: the bound and the assumptions

The result is an inequality. -/
theorem lt_lowAfter [Fintype H] (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (V : H → Sit ι St → ℝ) {W : Sit ι St → ℝ} {ix : Σ i, St i} {up : Sit ι St} (hs : ix :: up ∈ F)
    (hm : N.Moves (ix :: up)) {a : Ar} (ha : a ∈ N.base.menuAt (ix :: up)) {w : ℝ} (hw : w ≤ 0)
    (h1 : ∀ s ∈ F, w ≤ W s) (h2 : ∀ s ∈ F, N.base.rank s < N.base.rank (ix :: up) → w < W s) :
    w < N.lowAfter V W ix up a := by
  have hq := hS.move ix.1 ix.2 hm.2 a ha
  have hd := hS.dur ix.1 ix.2 hm.2 a ha
  have hk : 0 < (2 : ℝ) ^ (-(N.par.η * N.powerOf V (ix :: up))) := Real.rpow_pos_of_pos two_pos _
  have hF' := hF.move ix up hs hm a ha
  refine lt_expect_of hq (fun m hm' => (low_step hS.rate (hd m hm') hk hw (h1 _ (hF' m hm'))).1) ?_
  rcases hT ix up hs hm a ha with ⟨m, hm', h⟩ | hr
  · exact ⟨m, hm', (low_step hS.rate (hd m hm') hk hw (h1 _ (hF' m hm'))).2 (Or.inl h)⟩
  · obtain ⟨m, hm'⟩ := support_nonempty hq
    exact ⟨m, hm', (low_step hS.rate (hd m hm') hk hw (h1 _ (hF' m hm'))).2
      (Or.inr (h2 _ (hF' m hm') (hr m hm')))⟩

/-- **A solution of the recursion for `V_L` is positive**, if time goes on. So the three equations
suffice.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `[Fintype H]`: finitely many humans
* `hH`, `hS`, `hF`, `hT`: hand-overs lower the rank; the signs of the data; the set is not left;
  time goes on
* `p`, `hp`, `V`: a policy that gives laws on the menus, and the weighted numbers of goals
* `W`, `hW`: a function that solves the linear system

The result is that the function has all properties of `LowsOn`. -/
theorem lowsOn_of_eq [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F)
    (hT : N.TimeRuns F) {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) {V : H → Sit ι St → ℝ}
    {W : Sit ι St → ℝ} (hW : ∀ s ∈ F, W s = N.lowGiven p V s + N.lowPart p W s) :
    N.LowsOn F p V W := by
  classical
  obtain ⟨h1, h2, h3⟩ := low_iff.1 hW
  refine ⟨?_, h1, h2, h3⟩
  by_contra hne
  push Not at hne
  obtain ⟨s₀, hs₀, h₀⟩ := hne
  obtain ⟨s₁, hs₁, hmin⟩ := Finset.exists_min_image F W ⟨s₀, hs₀⟩
  -- among the situations where the value is least, one of least rank
  obtain ⟨s, hs, hrank⟩ := Finset.exists_min_image (F.filter fun s => W s = W s₁) N.base.rank
    ⟨s₁, Finset.mem_filter.2 ⟨hs₁, rfl⟩⟩
  obtain ⟨hsF, hse⟩ := Finset.mem_filter.1 hs
  have hle : ∀ s' ∈ F, W s ≤ W s' := fun s' hs' => hse ▸ hmin s' hs'
  have hlow : ∀ s' ∈ F, N.base.rank s' < N.base.rank s → W s < W s' := fun s' hs' hr =>
    lt_of_le_of_ne (hle s' hs') fun e => absurd
      (hrank s' (Finset.mem_filter.2 ⟨hs', e.symm.trans hse⟩)) (not_le.2 hr)
  have h0 : W s ≤ 0 := (hle s₀ hs₀).trans h₀
  cases hh : N.base.hand s with
  | some μ =>
    obtain ⟨x, hx⟩ := support_nonempty (hS.handed s μ hh)
    exact absurd (h1 s hsF μ hh) (lt_expect_of (hS.handed s μ hh)
      (fun s' hs' => hle s' (hF.hand s hsF μ hh s' hs'))
      ⟨x, hx, hlow x (hF.hand s hsF μ hh x hx) (hH s μ hh x hx)⟩).ne
  | none =>
    cases he : N.base.atEdge s with
    | true => exact absurd ((hS.edge_pos s).trans_eq (h2 s hsF hh he).symm) (not_lt.2 h0)
    | false =>
      match s, hsF, hh, he, hle, hlow, h0 with
      | [], _, _, he, _, _, _ => exact absurd he (by simp [atEdge])
      | ix :: up, hsF, hh, he, hle, hlow, h0 =>
        have hm : N.Moves (ix :: up) := ⟨hh, he⟩
        have h7 := sum_lt_of_laws (hp _ hsF hm) (g := fun a => -1 * N.lowAfter V W ix up a)
          (c := -1 * W (ix :: up)) fun a ha => by
            linarith [lt_lowAfter hS hF hT V hsF hm ha h0 hle hlow]
        have h8 : ∑ a ∈ N.base.menuAt (ix :: up), p (ix :: up) a * (-1 * N.lowAfter V W ix up a) =
            -1 * W (ix :: up) := by
          rw [h3 ix up hsF hm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
        exact absurd h8 h7.ne

/-- Only the weighted numbers of goals on the set matter for the recursion of `V_L`.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `[Fintype H]`: finitely many humans
* `p`: the policy
* `V`, `V'`, `h`: two families of numbers that agree on the set
* `W`, `hW`: the values of `V_L` for the first one

The result is that they solve the recursion for the second one, too. -/
theorem LowsOn.of_counts [Fintype H] {p : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ}
    (h : ∀ k, ∀ s ∈ F, V k s = V' k s) {W : Sit ι St → ℝ} (hW : N.LowsOn F p V W) :
    N.LowsOn F p V' W :=
  ⟨hW.pos, hW.hand, hW.edge, fun ix up hs hm => (hW.move ix up hs hm).trans
    (Finset.sum_congr rfl fun a _ => by
      have e : N.powerOf V (ix :: up) = N.powerOf V' (ix :: up) :=
        congrArg (levelP N.par.ξ N.base.humans) (funext fun k => congrArg _ (h k _ hs))
      unfold lowAfter
      rw [e])⟩

/-! ### The rule -/

/-- **The rule gives a law on the menu.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `W`: the values of `V_L`
* `s`, `h`: a situation where the robot has some action

The result is that the numbers of the rule form a law. -/
theorem ruleOf_mem (N : OpenHier H A Ar ι St) (W : Sit ι St → ℝ) {s : Sit ι St}
    (h : (N.base.menuAt s).Nonempty) : N.ruleOf W s ∈ lawsOn (N.base.menuAt s).toList :=
  ⟨fun a => softRule_nonneg _ _ _ a, fun a ha => ite_eq_right fun h' =>
    ha (Finset.mem_toList.2 h'), by
      rw [Finset.sum_map_toList]
      exact softRule_sum h _ _⟩

/-- **A consistent policy gives laws on the menus.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `[Fintype H]`: finitely many humans
* `p`, `V`, `W`, `h`: the policy with its numbers
* `hm`: the robot has some action wherever it chooses

The result is a proposition on the situations of the set. -/
theorem Steady.laws [Fintype H] {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ}
    (h : N.Steady F p V W) (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty) :
    N.LawsIn F p := fun s hs hs' => by
  rw [show p s = N.ruleOf W s from funext (h.rule s hs hs')]
  exact ruleOf_mem N W (hm s hs hs')

/-- **The rule reads the values of `V_L` on the set only.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: the set (implicit)
* `hF`: the set is not left
* `W`, `W'`, `h`: two functions that agree on the set
* `s`, `hs`, `hm`, `a`: a situation of the set where the robot chooses, and an action

The result is an equation. -/
theorem ruleOf_congr (hF : N.StaysIn F) {W W' : Sit ι St → ℝ} (h : ∀ s ∈ F, W s = W' s)
    {s : Sit ι St} (hs : s ∈ F) (hm : N.Moves s) (a : Ar) : N.ruleOf W s a = N.ruleOf W' s a := by
  have key : ∀ c ∈ N.base.menuAt s, N.after W s c = N.after W' s c := fun c hc => by
    match s, hs, hm, hc with
    | [], _, _, _ => rfl
    | ix :: up, hs, hm, hc =>
      exact Meas.expect_congr fun m hm' => h _ (hF.move ix up hs hm c hc m hm')
  have key' : ∀ c ∈ N.base.menuAt s, (2 : ℝ) ^ (N.par.β * levelL N.par.η (N.after W s c)) =
      (2 : ℝ) ^ (N.par.β * levelL N.par.η (N.after W' s c)) := fun c hc => by rw [key c hc]
  unfold ruleOf softRule
  by_cases ha : a ∈ N.base.menuAt s
  · rw [ite_eq_left ha, ite_eq_left ha]
    exact congrArg₂ (· / ·) (key' a ha) (Finset.sum_congr rfl key')
  · rw [ite_eq_right ha, ite_eq_right ha]

end OpenHier

end SafeAgents
