import SafeAgents.Rules.HierRule

/-!
# Only the situations that can come about matter

A situation is a list of states, the one of the finest model first. Many such lists can never come
about: a chain in which a model stands below a state that does not enter it, for example. The
metric is defined for them, too. This file shows that this does no harm.

* `OpenHier.Kept`: a set of situations that no hand-over and no move leaves.
* `V_on`, `P_on`, `VL_on`, `Q_on`: inside such a set the metric depends only on what the robot does
  there.
* `consistentOn_unique`, `consistentOn_iff`: exactly one behaviour in the set fits the soft rule,
  and it is the one of the whole hierarchy.
* `closed_isSit`: in a tree of models the proper situations (`Hierarchy.IsSit`) are such a set.
  Hand-overs and moves lead from proper situations to proper ones.
-/

namespace SafeAgents.OpenHier

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type} {N : OpenHier H A Ar ι St} {C : Sit ι St → Prop}

/-- **A set of situations that no hand-over and no move leaves.**

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `N`: the hierarchy
* `C`: the set

The result is a proposition, the conjunction of the fields. -/
structure Kept (N : OpenHier H A Ar ι St) (C : Sit ι St → Prop) : Prop where
  /-- a hand-over leads into the set again -/
  hand : ∀ s μ, C s → N.base.hand s = some μ → ∀ s' ∈ μ.support, C s'
  /-- so does a waypoint of a person -/
  way : ∀ ix up, C (ix :: up) → N.Moves (ix :: up) → ∀ h,
    ∀ y ∈ (N.base.model ix.1).ways h ix.2, C ((⟨ix.1, y.2⟩ : Σ i, St i) :: up)
  /-- so does a move, whatever the robot does -/
  act : ∀ ix up, C (ix :: up) → N.Moves (ix :: up) → ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
    ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support, C ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)

/-- **What a person can reach depends only on what the robot does in the set**, from now on.

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `C`: the hierarchy and the set (implicit)
* `hN`: the laws of the hierarchy
* `hC`: no hand-over and no move leaves the set
* `p`, `p'`: two behaviours of the robot (implicit)
* `n`, `hp`: they agree in the situations of the set with a rank below `n` where the robot chooses
* `h`: the person
* `s`, `hs`, `hn`: a situation of the set with a rank below `n`

The result: the counts are equal there. -/
theorem V_on (hN : N.Ok) (hC : N.Kept C) {p p' : Sit ι St → Ar → ℝ} {n : ℕ}
    (hp : ∀ s, C s → N.Moves s → N.base.rank s < n → p s = p' s) (h : H) (s : Sit ι St)
    (hs : C s) (hn : N.base.rank s < n) : N.V p h s = N.V p' h s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [V_hand hN p h hμ, V_hand hN p' h hμ]
      exact Meas.expect_congr fun s' hs' => ih _ (hk ▸ hN.hand s μ hμ s' hs') s'
        (hC.hand s μ hs hμ s' hs') ((hN.hand s μ hμ s' hs').trans hn) rfl
    | none =>
      cases he : N.base.atEdge s with
      | true => rw [V_edge p h hμ he, V_edge p' h hμ he]
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [V_move hN p h hμ ht, V_move hN p' h hμ ht, hp _ hs ⟨hμ, he⟩ hn]
          refine congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => ?_)
          have hw := hN.way ix.1 ix.2 up hμ ht h y hy
          rw [ih _ (hk ▸ hw) _ (hC.way ix up hs ⟨hμ, he⟩ h y hy) (hw.trans hn) rfl]

/-- **So does the power of all.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `C`: the hierarchy and the set (implicit)
* `[Fintype H]`: finitely many persons
* `hN`, `hC`: the laws of the hierarchy, and that nothing leaves the set
* `p`, `p'`: two behaviours of the robot (implicit)
* `n`, `hp`: they agree in the situations of the set with a rank below `n` where the robot chooses
* `s`, `hs`, `hn`: a situation of the set with a rank below `n`

The result: the powers are equal there. -/
theorem P_on [Fintype H] (hN : N.Ok) (hC : N.Kept C) {p p' : Sit ι St → Ar → ℝ} {n : ℕ}
    (hp : ∀ s, C s → N.Moves s → N.base.rank s < n → p s = p' s) (s : Sit ι St)
    (hs : C s) (hn : N.base.rank s < n) : N.P p s = N.P p' s := by
  rw [P_eq, P_eq]
  exact congrArg _ (funext fun h => by rw [V_on hN hC hp h s hs hn])

/-- **So does the long-term count.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `C`: the hierarchy and the set (implicit)
* `[Fintype H]`: finitely many persons
* `hN`, `hC`: the laws of the hierarchy, and that nothing leaves the set
* `p`, `p'`: two behaviours of the robot (implicit)
* `n`, `hp`: they agree in the situations of the set with a rank below `n` where the robot chooses
* `s`, `hs`, `hn`: a situation of the set with a rank below `n`

The result: the values of `V_L` are equal there. -/
theorem VL_on [Fintype H] (hN : N.Ok) (hC : N.Kept C) {p p' : Sit ι St → Ar → ℝ} {n : ℕ}
    (hp : ∀ s, C s → N.Moves s → N.base.rank s < n → p s = p' s) (s : Sit ι St)
    (hs : C s) (hn : N.base.rank s < n) : N.VL p s = N.VL p' s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [VL_hand hN p hμ, VL_hand hN p' hμ]
      exact Meas.expect_congr fun s' hs' => ih _ (hk ▸ hN.hand s μ hμ s' hs') s'
        (hC.hand s μ hs hμ s' hs') ((hN.hand s μ hμ s' hs').trans hn) rfl
    | none =>
      cases he : N.base.atEdge s with
      | true => rw [VL_edge p hμ he, VL_edge p' hμ he]
      | false =>
        cases s with
        | nil => exact absurd he (by simp [atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          rw [VL_move hN p hμ ht, VL_move hN p' hμ ht, hp _ hs ⟨hμ, he⟩ hn, P_on hN hC hp _ hs hn]
          refine Finset.sum_congr rfl fun a ha => congrArg _ (Meas.expect_congr fun m hm => ?_)
          have hw := hN.act ix.1 ix.2 up hμ ht a ha m hm
          rw [ih _ (hk ▸ hw) _ (hC.act ix up hs ⟨hμ, he⟩ a ha m hm) (hw.trans hn) rfl]

/-- **The value of an action depends only on what the robot does later in the set.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `C`: the hierarchy and the set (implicit)
* `[Fintype H]`: finitely many persons
* `hN`, `hC`: the laws of the hierarchy, and that nothing leaves the set
* `p`, `p'`: two behaviours of the robot (implicit)
* `s`, `hs`, `hm`: a situation of the set where the robot chooses
* `hp`: the behaviours agree in all later situations of the set where the robot chooses
* `a`, `ha`: an action of the menu

The result: the two values are equal. -/
theorem Q_on [Fintype H] (hN : N.Ok) (hC : N.Kept C) {p p' : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (hs : C s) (hm : N.Moves s)
    (hp : ∀ s', C s' → N.Moves s' → N.base.rank s' < N.base.rank s → p s' = p' s')
    {a : Ar} (ha : a ∈ N.base.menuAt s) : N.Q p s a = N.Q p' s a := by
  cases s with
  | nil => exact absurd ha (Finset.notMem_empty a)
  | cons ix up =>
    rw [Q_eq hN, Q_eq hN]
    exact congrArg _ (Meas.expect_congr fun m hm' =>
      VL_on hN hC hp _ (hC.act ix up hs hm a ha m hm') (hN.act ix.1 ix.2 up hm.1 hm.2 a ha m hm'))

/-- **The behaviour fits the soft rule in every situation of a set.**

* `H`, `A`, `Ar`, `ι`, `St`: the types of the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `N`: the hierarchy
* `C`: the set
* `p`: the behaviour

The result is a proposition. For the set of all situations it is `OpenHier.Consistent`
(`consistentOn_univ`). -/
def ConsistentOn [Fintype H] (N : OpenHier H A Ar ι St) (C : Sit ι St → Prop)
    (p : Sit ι St → Ar → ℝ) : Prop :=
  ∀ s, C s → N.Moves s → ∀ a, p s a = softRule (N.base.menuAt s) N.par.β (N.Q p s) a

/-- the soft rule of the metric, written with the values of the actions.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `p`: a behaviour of the robot
* `s`: a situation
* `a`: an action

The result is the equation. -/
theorem metricPi_eq [Fintype H] (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) :
    (N.under p).metricPi N.par (fun h s => N.edgeV h (flat s)) (fun s => N.edgeVL (flat s))
      (lift s) a = softRule (N.base.menuAt s) N.par.β (N.Q p s) a := by
  cases s <;> rfl

/-- **For the set of all situations nothing new is said.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many persons
* `p`: a behaviour of the robot (implicit)

The result is the equivalence with `OpenHier.Consistent`. -/
theorem consistentOn_univ [Fintype H] {p : Sit ι St → Ar → ℝ} :
    N.ConsistentOn (fun _ => True) p ↔ N.Consistent p :=
  ⟨fun h s hs a => (h s trivial hs a).trans (metricPi_eq p s a).symm,
    fun h s _ hs a => (h s hs a).trans (metricPi_eq p s a)⟩

/-- the soft rule reads the values of the actions of the menu only.

* `Ar`: the actions (implicit)
* `M`: the menu (implicit)
* `β`: the exponent (implicit)
* `q`, `q'`, `h`: two valuations that agree on the menu
* `a`: an action

The result: the two probabilities are equal. -/
theorem softRule_on {M : Finset Ar} {β : ℝ} {q q' : Ar → ℝ} (h : ∀ a ∈ M, q a = q' a) (a : Ar) :
    softRule M β q a = softRule M β q' a := by
  unfold softRule
  by_cases ha : a ∈ M
  · rw [ite_eq_left ha, ite_eq_left ha, h a ha,
      Finset.sum_congr rfl fun c hc => by rw [h c hc]]
  · rw [ite_eq_right ha, ite_eq_right ha]

/-- **Two behaviours that fit the soft rule in the set agree there.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `C`: the hierarchy and the set (implicit)
* `[Fintype H]`: finitely many persons
* `hN`, `hC`: the laws of the hierarchy, and that nothing leaves the set
* `p`, `hp`, `p'`, `hp'`: the two behaviours
* `s`, `hs`, `hm`: a situation of the set where the robot chooses

The result: they are the same there. -/
theorem consistentOn_unique [Fintype H] (hN : N.Ok) (hC : N.Kept C) {p p' : Sit ι St → Ar → ℝ}
    (hp : N.ConsistentOn C p) (hp' : N.ConsistentOn C p') (s : Sit ι St) (hs : C s)
    (hm : N.Moves s) : p s = p' s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    funext a
    rw [hp s hs hm a, hp' s hs hm a]
    exact softRule_on (fun c hc => Q_on hN hC hs hm (fun s' h1 h2 h3 => ih _ (hk ▸ h3) s' h1 h2 rfl)
      hc) a

/-- **The behaviour that fits the soft rule in the set is that of the whole hierarchy.**

* `H`, `A`, `Ar`, `ι`, `St`, `N`, `C`: the hierarchy and the set (implicit)
* `[Fintype H]`: finitely many persons
* `hN`, `hC`: the laws of the hierarchy, and that nothing leaves the set
* `p₀`, `h0`: the behaviour that fits the rule in the whole hierarchy
  (`OpenHier.consistent_exactly_one`)
* `p`: a behaviour

The result: `p` fits the rule in the set if and only if it is the same as `p₀` there. -/
theorem consistentOn_iff [Fintype H] (hN : N.Ok) (hC : N.Kept C) {p₀ : Sit ι St → Ar → ℝ}
    (h0 : N.Consistent p₀) (p : Sit ι St → Ar → ℝ) :
    N.ConsistentOn C p ↔ ∀ s, C s → N.Moves s → p s = p₀ s := by
  have h1 : N.ConsistentOn C p₀ := fun s _ hm a => consistentOn_univ.2 h0 s trivial hm a
  refine ⟨fun h s hs hm => consistentOn_unique hN hC h h1 s hs hm, fun h s hs hm a => ?_⟩
  rw [h s hs hm, h1 s hs hm a]
  exact softRule_on (fun c hc => Q_on hN hC hs hm (fun s' h2 h3 _ => (h s' h2 h3).symm) hc) a

/-- a chain below a state is proper whatever the state of its first model is.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `ix`, `up`: a situation (implicit)
* `hs`: it is proper
* `x`: another state of its finest model

The result: the situation with this state is proper, too. -/
theorem isSit_state {ix : Σ i, St i} {up : Sit ι St} (hs : N.base.IsSit (ix :: up)) (x : St ix.1) :
    N.base.IsSit ((⟨ix.1, x⟩ : Σ i, St i) :: up) := by
  cases up with
  | nil => exact hs
  | cons jy up => exact hs

/-- **Hand-overs and moves lead from proper situations to proper ones**, in a tree of models.

* `H`, `A`, `Ar`, `ι`, `St`, `N`: the hierarchy (implicit)
* `ht`: the models form a tree

The result: the proper situations are closed. So the metric and the soft rule in proper situations
depend only on what the robot does in proper situations. -/
theorem closed_isSit (ht : N.base.IsTree) : N.Kept N.base.IsSit where
  hand s μ hs hμ s' hs' := by
    cases s with
    | nil => exact hs.elim
    | cons ix up =>
      rw [hand_cons] at hμ
      split_ifs at hμ with hx
      · cases up with
        | nil => exact absurd hμ (by simp [exitStep])
        | cons jy up =>
          obtain rfl := Option.some.inj hμ
          obtain ⟨x', _, rfl⟩ := exists_of_mem_support_map' hs'
          obtain ⟨⟨ν, hν⟩, h2⟩ := hs
          have e : N.base.parent ix.1 = jy.1 := (ht.enter_child _ _ _ hν).1
          obtain ⟨j, y⟩ := jy
          simp only at e
          subst e
          exact isSit_state h2 x'
      · obtain ⟨cμ, h1, h2⟩ := Option.map_eq_some_iff.1 hμ
        subst h2
        obtain ⟨z, _, rfl⟩ := exists_of_mem_support_map' hs'
        exact ⟨⟨cμ.2, h1⟩, hs⟩
  way _ _ hs _ _ _ _ := isSit_state hs _
  act _ _ hs _ _ _ _ _ := isSit_state hs _

end SafeAgents.OpenHier
