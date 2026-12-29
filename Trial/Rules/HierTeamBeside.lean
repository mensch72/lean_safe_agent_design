import Trial.Rules.HierTeamAccount

/-!
# Robots that keep their accounts beside robots that keep no limits

Several robots choose at the same time. Some of them keep an account for each limit and pay for
their shares, as in `Trial/Rules/HierTeamAccount.lean`; the others do whatever they want. What do
the accounts of the former still promise (`notes/proposed-rule.md`, Section 9.9)?

* **`OpenHier.KeepsAccount.planned_beside`**: an account that covers the costs of the choices up to
  `σ` per choice. Then the sum over the play exceeds the one of the default plan by at most what the
  account holds, and `σ` for each choice to come.
* **`Team.keeps_beside`**: the accounts of the robots of a group `G` together are an account for the
  sum of their shares, whatever the others do.
* **`Team.beside`**: the sum over the play exceeds the one of the arrangement by at most the
  allowances of the robots of `G`, and `σ` for each choice to come, if the other robots together can
  make it worse by at most `σ` with one choice. So the robots of `G` cannot be drawn along.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

namespace OpenHier

variable {H A Ar ι M : Type} {St : ι → Type} {N : OpenHier H A Ar ι St}
  {up : M → Sit ι St → Ar → M} {q : M → Sit ι St → Ar → ℝ}

/-- **An account that covers the costs up to `σ` per choice**: then the sum over the play exceeds
    the
one of the default plan by at most what the account holds, and `σ` for each choice to come.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the robot keeps in memory, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `up`, `q`: how the memory changes with a choice, and what the robot does (implicit)
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `c`, `hc`: what a play adds up; later parts count at most fully
* `d`: the default plan (implicit)
* `I`, `y`, `left`, `h`: the memories that can occur, a cost, what the account holds; the account is
  kept
* `σ`, `hσ`, `hy`: what an action adds to the sum of the plan is at most its cost `y` and `σ`
* `k`, `hk`: a bound on the number of choices to come
* `s`: the situation
* `m`, `hm`: the memory, one that can occur

The result is an inequality. -/
theorem KeepsAccount.planned_beside (hN : N.Ok) (hS : N.Sound) {c : Tally ι St Ar}
    (hc : ∀ D, 0 ≤ D → 0 ≤ c.fade D ∧ c.fade D ≤ 1) {d : Sit ι St → Ar} {I : M → Prop}
    {y : M → Sit ι St → Ar → ℝ} {left : M → ℝ} (h : N.KeepsAccount up q I y left) {σ : ℝ}
    (hσ : 0 ≤ σ) (hy : ∀ m s, I m → N.Moves s → ∀ a ∈ N.base.menuAt s,
      N.excess c d s a ≤ y m s a + σ) {k : Sit ι St → ℕ} (hk : N.Choices k) (s : Sit ι St) {m : M}
    (hm : I m) : N.total c up q s m ≤ N.planned c d s + k s * σ + left m :=
  h.total_le hN hS hc (f := fun s => N.planned c d s + k s * σ)
    (fun s hs he => by
      rw [planned_edge hs he]
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k s)) hσ])
    (fun s μ hμ => by
      refine (Meas.expect_mono (hS.handed s μ hμ).1 (g := fun s' => N.planned c d s' +
        k s * σ) fun s' hs' => ?_).trans ?_
      · have h9 : (k s' : ℝ) ≤ k s := by exact_mod_cast hk.hand s μ hμ s' hs'
        have h10 := mul_le_mul_of_nonneg_right h9 hσ
        linarith
      · rw [Meas.expect_add_fun, compound_expect_const, (hS.handed s μ hμ).2, mul_one,
          planned_hand hN hμ])
    (fun s m hm hs a ha => by
      have h9 := moveMean_le hS hs ha (k := (k s - 1) * σ)
        (g := fun D s' => c.during s a D + c.fade D * (N.planned c d s' + k s' * σ))
        (g' := fun D s' => c.during s a D + c.fade D * N.planned c d s')
          fun ix up' e' m hm hD => by
            subst e'
            have h10 : (k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up') : ℝ) + 1 ≤ k (ix :: up') := by
              exact_mod_cast hk.move ix up' hs a ha m hm
            have h11 := mul_le_mul_of_nonneg_right (sub_le_sub_right h10 1) hσ
            have h12 := mul_le_mul_of_nonneg_right (hc _ hD).2 (mul_nonneg
              (Nat.cast_nonneg (α := ℝ) (k ((⟨ix.1, m.2⟩ : Σ i, St i) :: up'))) hσ)
            linarith
      linarith [step_le_excess (N := N) (c := c) (d := d) s a, hy m s hm hs a ha]) s m hm

end OpenHier

namespace Team

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type} {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]

/-- **The robots with accounts together keep an account for the sum of their shares**, whatever the
others do.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[Fintype J]`: finitely many robots and limits
* `[DecidableEq Rb]`, `[DecidableEq Act]`: equality of robots and of actions is decided
* `hT`: the team is well formed
* `d`: the arrangement: the part of each robot in every situation (implicit)
* `w`: what speaks for an action of a robot apart from the limits (implicit)
* `y`, `hy`: the share that each robot pays for each limit; the arranged part is free
* `K`: how strongly each robot reads each of its accounts (implicit)
* `q`: what each robot does, given its own accounts (implicit)
* `U`, `n`, `hw`: no action is liked more than the arranged part by more than `U`, and there are at
  most `n` actions
* `G`, `hG`: the robots that keep accounts, at least one
* `h`: each of them makes the soft choice with its accounts
* `ho`: the others choose in any way by lotteries over their menus
* `C`, `hC`, `hK`: a budget of one choice for each robot with accounts; its constants are greater
* `j`: one of the limits

The result says that the account is kept. -/
theorem keeps_beside [Fintype J] (hT : T.Ok) {d : Sit ι St → Rb → Act}
    {w : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {y : J → Sit ι St → Rb → Act → ℝ} {K : Rb → J → ℝ}
    {q : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {U C : Rb → ℝ} {n : Rb → ℕ} {G : Finset Rb}
    (hG : G.Nonempty) (h : ∀ i ∈ G, ∀ m s, (∀ j, 0 < m j) → T.hier.Moves s →
      q i m s ∈ lawsOn (T.menu s i).toList ∧
        ∀ x ∈ T.menu s i, q i m s x = Real.exp (w i m s x - ∑ j, K i j / m j * y j s i x) /
          ∑ c ∈ T.menu s i, Real.exp (w i m s c - ∑ j, K i j / m j * y j s i c))
    (ho : ∀ i ∉ G, ∀ m s, T.hier.Moves s → q i m s ∈ lawsOn (T.menu s i).toList)
    (hy : T.FreeParts d y) (hw : T.WishesWithin d w U n)
    (hC : ∀ i ∈ G, IsBudget (U i) (n i) (C i)) (hK : ∀ i ∈ G, ∀ j, C i < K i j) (j : J) :
    T.hier.KeepsAccount (T.payEach y q) (withOwn q) (fun m => ∀ i ∈ G, ∀ j, 0 < m i j)
      (fun _ s a => ∑ i ∈ G, y j s i (a i)) fun m => ∑ i ∈ G, m i j := by
  classical
  obtain ⟨q₀, h₀⟩ := T.exists_thrifty hT w y K
  have h' : T.Thrifty w y K fun i => if i ∈ G then q i else q₀ i := fun i m s hm hs => by
    by_cases hi : i ∈ G
    · simp only [hi, ite_true]
      exact h i hi m s hm hs
    · simp only [hi, ite_false]
      exact h₀ i m s hm hs
  have hlaw : ∀ (m : Rb → J → ℝ) s, (∀ i ∈ G, ∀ j, 0 < m i j) → T.hier.Moves s →
      (fun i => q i (m i) s) ∈ lawsOf (T.menu s) := fun m s hm hs i => by
    by_cases hi : i ∈ G
    · exact (h i hi (m i) s (hm i hi) hs).1
    · exact ho i hi (m i) s hs
  refine OpenHier.KeepsAccount.sum hG fun i hi => ?_
  refine ⟨fun m s hm hs => hT.laws hs (hlaw m s hm hs),
    fun m s hm hs a _ _ i' hi' j' => ?_, fun m hm => (hm i hi j).le, fun m s hm hs => ?_⟩
  · have hK0 : ∀ j, 0 < K i' j := fun j => (hC i' hi').1.trans_lt (hK i' hi' j)
    have h1 := h'.mean_share_le hy hw (hC i' hi') hK0 (hm i' hi') hs j'
    simp only [hi', ite_true] at h1
    have h2 : m i' j' * (C i' / K i' j') < m i' j' * 1 :=
      mul_lt_mul_of_pos_left ((div_lt_one (hK0 j')).2 (hK i' hi' j')) (hm i' hi' j')
    show 0 < m i' j' - _
    linarith
  · have hq := hlaw m s hm hs
    have h1 := OpenHier.meanAct_lin (T.hier.base.menuAt s) (withOwn q m s)
      (fun a => y j s i (a i)) (fun _ => 1) 1
        (m i j - ∑ x ∈ T.menu s i, q i (m i) s x * y j s i x)
    have h2 : meanAct (T.hier.base.menuAt s) (withOwn q m s) (fun _ => 1) = 1 :=
      OpenHier.meanAct_const (hT.laws hs hq) 1
    rw [h2, mean_own hT hs hq i (y j s i)] at h1
    refine le_of_eq ((congrArg _ (funext fun a => ?_)).trans (h1.trans (by ring)))
    show y j s i (a i) + (m i j - _) = _
    ring

/-- **Robots that keep their accounts add at most their own allowances, also beside robots that keep
no limits**: the sum over the play exceeds the one of the arrangement by
    at most the allowances of the
former, and `σ` for each choice to come, where `σ` is what the others together can make worse with
one choice.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `J`, `St`: the players, their actions, the robots, the
  actions of one robot, the parts of a proposal (tasks of an overseer, present goals, types of the
  principal), the names of the models, the names of the limits, the states of each model (implicit)
* `T`: the team (implicit)
* `[Fintype Rb]`, `[Fintype J]`: finitely many robots and limits
* `[DecidableEq Rb]`, `[DecidableEq Act]`: equality of robots and of actions is decided
* `hT`: the team is well formed
* `hS`: the signs of the metric, and all chances are probabilities
* `c`, `hc`: what a play adds up for each limit; later parts count at most fully
* `d`, `hd`: the arrangement: the part of each robot in every situation; it is available
* `w`: what speaks for an action of a robot apart from the limits (implicit)
* `K`: how strongly each robot reads each of its accounts (implicit)
* `q`: what each robot does, given its own accounts (implicit)
* `U`, `n`, `hw`: no action is liked more than the arranged part by more than `U`, and there are at
  most `n` actions
* `G`, `hG`: the robots that keep accounts, at least one
* `h`: each of them makes the soft choice with its accounts and pays for its share
* `ho`: the others choose in any way by lotteries over their menus
* `C`, `hC`, `hK`: a budget of one choice for each robot with accounts; its constants are greater
* `σ`, `hσ`, `hs`: the shares of the others add up to at most `σ` in one choice
* `j`: one of the limits
* `k`, `hk`: a bound on the number of choices to come
* `s`: the situation
* `m`, `hm`: what the accounts hold; those of the robots of `G` hold something

The result is an inequality. -/
theorem beside [Fintype J] (hT : T.Ok) (hS : T.hier.Sound) {c : J → OpenHier.Tally ι St (Rb → Act)}
    (hc : ∀ j D, 0 ≤ D → 0 ≤ (c j).fade D ∧ (c j).fade D ≤ 1) {d : Sit ι St → Rb → Act}
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    {w : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {K : Rb → J → ℝ}
    {q : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {U C : Rb → ℝ} {n : Rb → ℕ} {G : Finset Rb}
    (hG : G.Nonempty) (h : ∀ i ∈ G, ∀ m s, (∀ j, 0 < m j) → T.hier.Moves s →
      q i m s ∈ lawsOn (T.menu s i).toList ∧
        ∀ x ∈ T.menu s i, q i m s x = Real.exp (w i m s x -
            ∑ j, K i j / m j * T.share d (T.hier.excess (c j) d) s i x) /
          ∑ x' ∈ T.menu s i, Real.exp (w i m s x' -
            ∑ j, K i j / m j * T.share d (T.hier.excess (c j) d) s i x'))
    (ho : ∀ i ∉ G, ∀ m s, T.hier.Moves s → q i m s ∈ lawsOn (T.menu s i).toList)
    (hw : T.WishesWithin d w U n) (hC : ∀ i ∈ G, IsBudget (U i) (n i) (C i))
    (hK : ∀ i ∈ G, ∀ j, C i < K i j) {σ : ℝ} (hσ : 0 ≤ σ) (j : J)
    (hs : ∀ s, T.hier.Moves s → ∀ a ∈ T.hier.base.menuAt s,
      ∑ i ∈ Gᶜ, T.share d (T.hier.excess (c j) d) s i (a i) ≤ σ)
    {k : Sit ι St → ℕ} (hk : T.hier.Choices k) (s : Sit ι St) {m : Rb → J → ℝ}
    (hm : ∀ i ∈ G, ∀ j, 0 < m i j) :
    T.hier.total (c j) (T.payEach (fun j => T.share d (T.hier.excess (c j) d)) q) (withOwn q) s m ≤
      T.hier.planned (c j) d s + k s * σ + ∑ i ∈ G, m i j := by
  have : Nonempty Rb := ⟨hG.choose⟩
  refine (keeps_beside hT hG h ho (freeParts_share hT d _ ) hw hC hK j).planned_beside hT.hier hS
    (hc j) hσ (fun m s _ hs' a ha => ?_) hk s hm
  refine (le_sum_share hT hs' (hd s hs') (OpenHier.excess_plan hT.hier hs' (hd s hs')) ha).trans ?_
  rw [← Finset.sum_add_sum_compl G]
  linarith [hs s hs' a ha]

end Team

end SafeAgents
