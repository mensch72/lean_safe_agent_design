import Trial.Rules.EndlessRule
import Trial.Rules.LinearOn

/-!
# The numbers of the metric depend continuously on the robot's policy, where situations recur
(trial)

A play stays in a finite set of situations, in which situations may recur
(`Trial/Rules/EndlessRule.lean`). For each policy of the robot the weighted numbers of goals and the
values of `V_L` solve two linear systems.

* `lowsOn_exists`: if time goes on, the values of `V_L` exist for every policy.
* `counts_continuous`: if the weighted numbers of goals are finite for each policy of a family, they
  depend continuously on it.
* `lows_continuous`: so do the values of `V_L`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-! ### Long-term power -/

/-- the linear part of the recursion for `V_L` reads a function on the set only.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: a finite set of situations (implicit)
* `hF`: the set is not left
* `p`: the policy
* `f`, `g`, `h`: two functions that agree on the set
* `s`, `hs`: a situation of the set

The result is an equation. -/
theorem lowPart_loc (hF : N.StaysIn F) (p : Sit ι St → Ar → ℝ) {f g : Sit ι St → ℝ}
    (h : ∀ s ∈ F, f s = g s) {s : Sit ι St} (hs : s ∈ F) : N.lowPart p f s = N.lowPart p g s := by
  unfold lowPart
  cases hh : N.base.hand s with
  | some μ => exact Meas.expect_congr fun s' hs' => h s' (hF.hand s hs μ hh s' hs')
  | none =>
    cases he : N.base.atEdge s with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Finset.sum_congr rfl fun a ha => congrArg _ ?_
      match s, hs, hh, he, ha with
      | [], _, _, _, _ => rfl
      | ix :: up, hs, hh, he, ha =>
        exact Meas.expect_congr fun m hm => congrArg _ (h _ (hF.move ix up hs ⟨hh, he⟩ a ha m hm))

/-- **The recursion for `V_L` is a linear system that has exactly one solution**, if time goes on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: a finite set of situations (implicit)
* `hH`, `hS`, `hF`, `hT`: hand-overs lower the rank; the signs of the data; the set is not left;
  time goes on
* `p`, `hp`: a policy that gives laws on the menus

The result is the laws of a linear system on the set. -/
theorem lowPart_linear (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F) (hT : N.TimeRuns F)
    {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) : LinearOn F (N.lowPart p) where
  lin c f g s _ := lowPart_lin p c f g s
  loc _ _ h _ hs := lowPart_loc hF p h hs
  zero f hf s hs := by
    refine le_antisymm (lowPart_zero hH hS hF hT hp (fun s hs => (hf s hs).le) s hs) ?_
    have h := lowPart_zero hH hS hF hT hp (f := fun s => -1 * f s + (fun _ => 0) s) (fun s hs => by
      rw [lowPart_lin, ← hf s hs]
      have h0 : N.lowPart p (fun _ => 0) s = 0 := by
        have := lowPart_lin (N := N) p 1 (fun _ => 0) (fun _ => 0) s
        simp only [mul_zero, add_zero, one_mul] at this
        linarith
      rw [h0]) s hs
    simp only [add_zero] at h
    linarith

/-- **The values of `V_L` exist for every policy**, if time goes on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: a finite set of situations (implicit)
* `[Fintype H]`: finitely many humans
* `hH`, `hS`, `hF`, `hT`: hand-overs lower the rank; the signs of the data; the set is not left;
  time goes on
* `p`, `hp`: a policy that gives laws on the menus
* `V`: the weighted numbers of goals

The result is that the recursion has a positive solution. -/
theorem lowsOn_exists [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F)
    (hT : N.TimeRuns F) {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) (V : H → Sit ι St → ℝ) :
    ∃ W, N.LowsOn F p V W := by
  obtain ⟨W, hW⟩ := (lowPart_linear hH hS hF hT hp).exists_solution (N.lowGiven p V)
  exact ⟨W, lowsOn_of_eq hH hS hF hT hp hW⟩

/-! ### The weighted numbers of goals -/

/-- **The linear part of one round of the recursion for the weighted numbers of goals.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `p`: the policy
* `h`: the human
* `f`: a function on the situations
* `s`: the situation

The result is a number. -/
noncomputable def countPart (N : OpenHier H A Ar ι St) (p : Sit ι St → Ar → ℝ) (h : H)
    (f : Sit ι St → ℝ) (s : Sit ι St) : ℝ :=
  match N.base.hand s with
  | some μ => Meas.expect μ f
  | none => if N.base.atEdge s = true then 0 else
      match s with
      | [] => 0
      | ix :: up => ∑ y ∈ (N.base.model ix.1).ways h ix.2,
          N.wayTerm p h ix up y * f ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)

/-- **The part of that recursion that is given**: 0 at a hand-over, the given number at the edge,
and 1 where the robot chooses.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data
* `h`: the human
* `s`: the situation

The result is a number. -/
noncomputable def countGiven (N : OpenHier H A Ar ι St) (h : H) (s : Sit ι St) : ℝ :=
  match N.base.hand s with
  | some _ => 0
  | none => if N.base.atEdge s = true then N.edgeV h s else 1

/-- **The recursion for the weighted numbers of goals of a human is one linear system.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: a finite set of situations (implicit)
* `p`, `h`: the policy and the human
* `f`: a function on the situations

The result is an equivalence with the three equations of `CountsOn`. -/
theorem count_iff {p : Sit ι St → Ar → ℝ} {h : H} {f : Sit ι St → ℝ} :
    (∀ s ∈ F, f s = N.countGiven h s + N.countPart p h f s) ↔
      (∀ s ∈ F, ∀ μ, N.base.hand s = some μ → f s = Meas.expect μ f) ∧
      (∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true → f s = N.edgeV h s) ∧
      ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
        f (ix :: up) = 1 + ∑ y ∈ (N.base.model ix.1).ways h ix.2,
          N.wayTerm p h ix up y * f ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
  constructor
  · intro H'
    refine ⟨fun s hs μ hμ => ?_, fun s hs hn he => ?_, fun ix up hs hm => ?_⟩
    · have := H' s hs
      unfold countGiven countPart at this
      rw [hμ] at this
      simpa using this
    · have := H' s hs
      unfold countGiven countPart at this
      rw [hn] at this
      simpa [he] using this
    · have := H' _ hs
      unfold countGiven countPart at this
      rw [hm.1] at this
      simpa [hm.2] using this
  · rintro ⟨h1, h2, h3⟩ s hs
    cases hμ : N.base.hand s with
    | some μ =>
      unfold countGiven countPart
      rw [hμ]
      simpa using h1 s hs μ hμ
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        unfold countGiven countPart
        rw [hμ]
        simpa [he] using h2 s hs hμ he
      | false =>
        match s, hs, hμ, he with
        | [], _, _, he => exact absurd he (by simp [atEdge])
        | ix :: up, hs, hμ, he =>
          unfold countGiven countPart
          rw [hμ]
          simpa [he] using h3 ix up hs ⟨hμ, he⟩

/-- the linear part of the recursion for the weighted numbers of goals is linear.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `p`, `h`: the policy and the human
* `c`, `f`, `g`: a number and two functions
* `s`: the situation

The result is an equation. -/
theorem countPart_lin (p : Sit ι St → Ar → ℝ) (h : H) (c : ℝ) (f g : Sit ι St → ℝ)
    (s : Sit ι St) : N.countPart p h (fun s => c * f s + g s) s =
      c * N.countPart p h f s + N.countPart p h g s := by
  unfold countPart
  cases N.base.hand s with
  | some μ =>
    show (Meas.expect μ fun s => c * f s + g s) = c * Meas.expect μ f + Meas.expect μ g
    rw [expect_add' μ (fun s => c * f s) g, expect_mul']
  | none =>
    cases N.base.atEdge s with
    | true => simp
    | false =>
      match s with
      | [] => simp
      | ix :: up =>
        simp only [Bool.false_eq_true, ite_false]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ => by ring

/-- it reads a function on the set only.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: a finite set of situations (implicit)
* `hF`: the set is not left
* `p`, `h`: the policy and the human
* `f`, `g`, `hfg`: two functions that agree on the set
* `s`, `hs`: a situation of the set

The result is an equation. -/
theorem countPart_loc (hF : N.StaysIn F) (p : Sit ι St → Ar → ℝ) (h : H) {f g : Sit ι St → ℝ}
    (hfg : ∀ s ∈ F, f s = g s) {s : Sit ι St} (hs : s ∈ F) :
    N.countPart p h f s = N.countPart p h g s := by
  unfold countPart
  cases hh : N.base.hand s with
  | some μ => exact Meas.expect_congr fun s' hs' => hfg s' (hF.hand s hs μ hh s' hs')
  | none =>
    cases he : N.base.atEdge s with
    | true => rfl
    | false =>
      match s, hs, hh, he with
      | [], _, _, _ => rfl
      | ix :: up, hs, hh, he =>
        simp only [Bool.false_eq_true, ite_false]
        exact Finset.sum_congr rfl fun y hy => congrArg _ (hfg _ (hF.way ix up hs ⟨hh, he⟩ h y hy))

/-- **Where the weighted numbers of goals are finite, their recursion is a linear system that has
exactly one solution.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `N`: the data (implicit)
* `F`: a finite set of situations (implicit)
* `hH`, `hS`, `hF`: hand-overs lower the rank; the signs of the data; the set is not left
* `p`, `hp`: a policy that gives laws on the menus
* `V`, `hV`: a solution whose values are at least 1
* `h`: the human

The result is the laws of a linear system on the set. -/
theorem countPart_linear (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F)
    {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) {V : H → Sit ι St → ℝ} (hV : N.CountsOn F p V)
    (h : H) : LinearOn F (N.countPart p h) where
  lin c f g s _ := countPart_lin p h c f g s
  loc _ _ hfg _ hs := countPart_loc hF p h hfg hs
  zero f hf s hs := by
    have eV := count_iff.2 ⟨hV.hand h, hV.edge h, hV.move h⟩
    have key : ∀ c : ℝ, c * f s ≤ 0 := fun c => by
      have e : ∀ s ∈ F, (fun s => c * f s + V h s) s = N.countGiven h s +
          N.countPart p h (fun s => c * f s + V h s) s := fun s hs => by
        rw [countPart_lin, ← hf s hs]
        show c * f s + V h s = _
        linarith [eV s hs]
      obtain ⟨h1, h2, h3⟩ := count_iff.1 e
      have := hV.le_of_round hH hS hF hp h (fun s hs μ hμ => (h1 s hs μ hμ).le)
        (fun s hs hn he => (h2 s hs hn he).le) (fun ix up hs hm => (h3 ix up hs hm).le) s hs
      have h' : c * f s + V h s ≤ V h s := this
      linarith
    linarith [key 1, key (-1)]

/-! ### Continuity in the policy -/

variable {X : Type} [TopologicalSpace X]

/-- a mean of functions that depend continuously on a parameter does so, too.

* `[TopologicalSpace X]`: the topology of `X`
* `X`: the parameters
* `Y`: the points
* `μ`: a finite measure
* `f`, `h`: a function for each parameter, continuous in the parameter at each point of the support

The result is continuity. -/
theorem expect_continuous {Y : Type} {μ : Meas ℝ Y} {f : X → Y → ℝ}
    (h : ∀ y ∈ μ.support, Continuous fun x => f x y) : Continuous fun x => Meas.expect μ (f x) :=
  continuous_finsetSum _ fun y hy => continuous_const.mul (h y hy)

/-- the weight of a waypoint in the recursion depends continuously on the policy.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[TopologicalSpace X]`: the topology of `X`
* `N`: the data (implicit)
* `X`: the parameters
* `hS`: the signs of the data
* `h`, `ix`, `up`, `y`: the human, the situation and the waypoint
* `q`, `hc`: a family of policies, continuous in the parameter in this situation

The result is continuity in the parameter. -/
theorem wayTerm_continuous (hS : N.Sound) (h : H) {ix : Σ i, St i} {up : Sit ι St}
    (y : Option A × St ix.1) {q : X → Sit ι St → Ar → ℝ}
    (hc : ∀ a, Continuous fun x => q x (ix :: up) a) :
    Continuous fun x => N.wayTerm (q x) h ix up y :=
  continuous_const.mul ((continuous_finsetSum _ fun a _ => (hc a).mul continuous_const).rpow_const
    fun _ => Or.inr hS.zeta.le)

/-- **The weighted numbers of goals depend continuously on the robot's policy** where they are
finite.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[TopologicalSpace X]`: the topology of `X`
* `N`: the data (implicit)
* `F`: a finite set of situations (implicit)
* `h`: the human
* `s`: the situation
* `X`: the parameters of a family of policies
* `hH`, `hS`, `hF`: hand-overs lower the rank; the signs of the data; the set is not left
* `q`, `hq`, `hc`: a family of policies that give laws on the menus, continuous in the parameter
* `V`, `hV`: the weighted numbers of goals for each policy of the family

The result is continuity in the parameter, for each human and each situation of the set. -/
theorem counts_continuous (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F)
    {q : X → Sit ι St → Ar → ℝ} (hq : ∀ x, N.LawsIn F (q x))
    (hc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a) {V : X → H → Sit ι St → ℝ}
    (hV : ∀ x, N.CountsOn F (q x) (V x)) (h : H) :
    ∀ s ∈ F, Continuous fun x => V x h s := by
  refine solution_continuous (T := fun x => N.countPart (q x) h) (b := fun _ => N.countGiven h)
    (fun x => countPart_linear hH hS hF (hq x) (hV x) h) (fun f s hs => ?_)
    (fun _ _ => continuous_const)
    fun x => count_iff.2 ⟨(hV x).hand h, (hV x).edge h, (hV x).move h⟩
  unfold countPart
  cases hh : N.base.hand s with
  | some μ => exact continuous_const
  | none =>
    cases he : N.base.atEdge s with
    | true => exact continuous_const
    | false =>
      match s, hs, hh, he with
      | [], _, _, _ => exact continuous_const
      | ix :: up, hs, hh, he =>
        simp only [Bool.false_eq_true, ite_false]
        exact continuous_finsetSum _ fun y _ =>
          (wayTerm_continuous hS h y (hc _ hs)).mul continuous_const

/-- the power of all is continuous where the weighted numbers of goals are, and at least 1.

* `H`, `A`, `Ar`, `ι`, `St`, `X`: the players, the players' actions, the robot's actions, the names
  of the models, the states of each model, the parameters of a family of policies (implicit)
* `[TopologicalSpace X]`: the topology of `X`
* `N`: the data (implicit)
* `[Fintype H]`: finitely many humans
* `hS`: the signs of the data
* `V`, `h1`, `h2`: the weighted numbers of goals for each parameter, at least 1 and continuous
* `s`: the situation

The result is continuity in the parameter. -/
theorem powerOf_continuous [Fintype H] (hS : N.Sound) {V : X → H → Sit ι St → ℝ} {s : Sit ι St}
    (h1 : ∀ x h, 1 ≤ V x h s) (h2 : ∀ h, Continuous fun x => V x h s) :
    Continuous fun x => N.powerOf (V x) s := by
  have hI : ∀ h, Continuous fun x => levelI N.par.ζ (V x h s) := fun h =>
    continuous_const.mul (((h2 h).log fun x => (zero_lt_one.trans_le (h1 x h)).ne').div_const _)
  have hsum : Continuous fun x => ∑ h, N.base.humans h *
      (2 : ℝ) ^ (-(N.par.ξ * levelI N.par.ζ (V x h s))) :=
    continuous_finsetSum _ fun h _ => continuous_const.mul
      (Continuous.rpow continuous_const (continuous_const.mul (hI h)).neg fun _ =>
        Or.inl two_ne_zero)
  rcases isEmpty_or_nonempty H with hE | hne
  · have e : ∀ x, N.powerOf (V x) s = -(1 / N.par.ξ) * Real.logb 2 0 := fun x => by
      unfold powerOf levelP
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact continuous_const.congr fun x => (e x).symm
  · refine continuous_const.mul ((hsum.log fun x => ?_).div_const _)
    exact (Finset.sum_pos (fun h _ => mul_pos (hS.humans h) (Real.rpow_pos_of_pos two_pos _))
      Finset.univ_nonempty).ne'

/-- **The values of `V_L` depend continuously on the robot's policy**, if time goes on.

* `H`, `A`, `Ar`, `ι`, `St`: the players, the players' actions, the robot's actions, the names of
  the models, the states of each model (implicit)
* `[TopologicalSpace X]`: the topology of `X`
* `N`: the data (implicit)
* `F`: a finite set of situations (implicit)
* `s`: the situation
* `X`: the parameters of a family of policies
* `[Fintype H]`: finitely many humans
* `hH`, `hS`, `hF`, `hT`: hand-overs lower the rank; the signs of the data; the set is not left;
  time goes on
* `q`, `hq`, `hc`: a family of policies that give laws on the menus, continuous in the parameter
* `V`, `hV`: the weighted numbers of goals for each policy of the family
* `W`, `hW`: the values of `V_L` for each policy of the family

The result is continuity in the parameter at each situation of the set. -/
theorem lows_continuous [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound) (hF : N.StaysIn F)
    (hT : N.TimeRuns F) {q : X → Sit ι St → Ar → ℝ} (hq : ∀ x, N.LawsIn F (q x))
    (hc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a) {V : X → H → Sit ι St → ℝ}
    (hV : ∀ x, N.CountsOn F (q x) (V x)) {W : X → Sit ι St → ℝ}
    (hW : ∀ x, N.LowsOn F (q x) (V x) (W x)) : ∀ s ∈ F, Continuous fun x => W x s := by
  refine solution_continuous (T := fun x => N.lowPart (q x)) (b := fun x => N.lowGiven (q x) (V x))
    (fun x => lowPart_linear hH hS hF hT (hq x)) (fun f s hs => ?_) (fun s hs => ?_)
    fun x => low_iff.2 ⟨(hW x).hand, (hW x).edge, (hW x).move⟩
  · unfold lowPart
    cases N.base.hand s with
    | some μ => exact continuous_const
    | none =>
      cases N.base.atEdge s with
      | true => exact continuous_const
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        exact continuous_finsetSum _ fun a _ => (hc s hs a).mul continuous_const
  · unfold lowGiven
    cases N.base.hand s with
    | some μ => exact continuous_const
    | none =>
      cases N.base.atEdge s with
      | true => exact continuous_const
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine continuous_finsetSum _ fun a _ => (hc s hs a).mul ?_
        have hP := powerOf_continuous hS (V := V) (s := s) (fun x h => (hV x).one_le h s hs)
          fun h => counts_continuous hH hS hF hq hc hV h s hs
        match s, hP with
        | [], _ => exact continuous_const
        | ix :: up, hP =>
          exact expect_continuous fun m _ => (Continuous.rpow continuous_const
            (continuous_const.mul hP).neg fun _ => Or.inl two_ne_zero).mul continuous_const

end OpenHier

end SafeAgents
