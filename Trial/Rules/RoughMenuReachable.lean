import Trial.Rules.RoughRule

/-!
# Robot menus that differ only above a rank horizon

`menuVariant` changes nothing in an `OpenHier` except the robot menus.  The
predicate `MenuAgreeBelow` says that two hierarchies have the same menu at every
move situation below a rank horizon.  We prove that the metric and the soft rule
below that horizon do not see menu changes above it.  The final theorem transfers
`near_rule` through such a menu variant; it does not reprove the rough bound.
-/

namespace SafeAgents
namespace Rough
namespace MenuReachable

open Hierarchy Constrained Finset

variable {H A Ar ι : Type} {St : ι → Type}

/-- Change only the robot menus of a hierarchy.  All laws, ranks, weights, edge
values and metric parameters are definitionally unchanged. -/
def menuVariant (N : OpenHier H A Ar ι St) (menu : ∀ i, St i → Finset Ar) :
    OpenHier H A Ar ι St where
  base := { N.base with
    model := fun i => { (N.base.model i) with robotMenu := menu i } }
  aimOf := N.aimOf
  par := N.par
  edgeV := N.edgeV
  edgeVL := N.edgeVL

variable {N N' : OpenHier H A Ar ι St}

@[simp] theorem menuVariant_par (menu : ∀ i, St i → Finset Ar) :
    (menuVariant N menu).par = N.par := rfl

@[simp] theorem menuVariant_rank (menu : ∀ i, St i → Finset Ar) :
    (menuVariant N menu).base.rank = N.base.rank := rfl

@[simp] theorem menuVariant_hand (menu : ∀ i, St i → Finset Ar) :
    (menuVariant N menu).base.hand = N.base.hand := rfl

@[simp] theorem menuVariant_atEdge (menu : ∀ i, St i → Finset Ar) :
    (menuVariant N menu).base.atEdge = N.base.atEdge := rfl

@[simp] theorem menuVariant_robotMenu (menu : ∀ i, St i → Finset Ar) (i : ι) (x : St i) :
    ((menuVariant N menu).base.model i).robotMenu x = menu i x := rfl

@[simp] theorem menuVariant_menuAt_cons (menu : ∀ i, St i → Finset Ar)
    (ix : Σ i, St i) (up : Sit ι St) :
    (menuVariant N menu).base.menuAt (ix :: up) = menu ix.1 ix.2 := rfl

/-- Menu mismatch is an actual difference at some state, not merely a difference
in the action type or in the names of actions. -/
def MenuMismatch (N M : OpenHier H A Ar ι St) : Prop :=
  ∃ i x, (M.base.model i).robotMenu x ≠ (N.base.model i).robotMenu x

/-- The menus agree at every move situation of the first hierarchy below the
horizon supplied by the explicit rank function `r`.  Keeping `r` explicit is
important: `Near` does not identify the rank functions of its two hierarchies. -/
def MenuAgreeBelow (N M : OpenHier H A Ar ι St) (r : Sit ι St → ℕ) (n : ℕ) : Prop :=
  ∀ s, N.Moves s → r s < n → M.base.menuAt s = N.base.menuAt s

/-- A `Near` pair has no menu mismatch. -/
theorem Near.not_menuMismatch {ε ε₀ : ℝ} (h : Near N N' ε ε₀) :
    ¬ MenuMismatch N N' := by
  rintro ⟨i, x, hx⟩
  exact hx (h.menu i x)

/-- A `Near` pair agrees on menus below every rank horizon. -/
theorem Near.menuAgreeBelow {ε ε₀ : ℝ} (h : Near N N' ε ε₀)
    (r : Sit ι St → ℕ) (n : ℕ) : MenuAgreeBelow N N' r n := by
  intro s _ _
  exact h.menuAt s

/-- Changing menus does not change where the robot moves. -/
theorem menuVariant_moves (menu : ∀ i, St i → Finset Ar) (s : Sit ι St) :
    (menuVariant N menu).Moves s ↔ N.Moves s := Iff.rfl

/-- The count is unchanged below a horizon on whose move situations the menus
agree.  Only the rank laws and the two one-step equations are used here. -/
theorem V_menuVariant (hN : N.Ok) {menu : ∀ i, St i → Finset Ar}
    (hM : (menuVariant N menu).Ok) {n : ℕ}
    (hmenu : MenuAgreeBelow N (menuVariant N menu) N.base.rank n)
    (p : Sit ι St → Ar → ℝ) (j : H) (s : Sit ι St) (hs : N.base.rank s < n) :
    N.V p j s = (menuVariant N menu).V p j s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [OpenHier.V_hand hN p j hμ, OpenHier.V_hand hM p j hμ]
      exact Meas.expect_congr fun s' hs' =>
        ih _ (hk ▸ hN.hand s μ hμ s' hs') s' ((hN.hand s μ hμ s' hs').trans hs) rfl
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        rw [OpenHier.V_edge (N := N) p j hμ he,
          OpenHier.V_edge (N := menuVariant N menu) p j hμ he]
        rfl
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have hMove : N.Moves (ix :: up) := ⟨hμ, he⟩
          rw [OpenHier.V_move hN p j hμ ht, OpenHier.V_move hM p j hμ ht]
          have hm : ((menuVariant N menu).base.model ix.1).robotMenu ix.2 =
              (N.base.model ix.1).robotMenu ix.2 := by
            simpa [Hierarchy.menuAt] using hmenu (ix :: up) hMove hs
          rw [hm]
          refine congrArg (1 + ·) (Finset.sum_congr rfl fun y hy => ?_)
          have hw := hN.way ix.1 ix.2 up hμ ht j y hy
          rw [ih _ (hk ▸ hw) _ (hw.trans hs) rfl]
          rfl

/-- The power of all is unchanged below the same horizon. -/
theorem P_menuVariant [Fintype H] (hN : N.Ok) {menu : ∀ i, St i → Finset Ar}
    (hM : (menuVariant N menu).Ok) {n : ℕ}
    (hmenu : MenuAgreeBelow N (menuVariant N menu) N.base.rank n)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (hs : N.base.rank s < n) :
    N.P p s = (menuVariant N menu).P p s := by
  rw [OpenHier.P_eq, OpenHier.P_eq]
  apply congrArg (levelP N.par.ξ N.base.humans)
  funext j
  apply congrArg (levelI N.par.ζ)
  exact V_menuVariant hN hM hmenu p j s hs

/-- The long-term count is unchanged below the same horizon. -/
theorem VL_menuVariant [Fintype H] (hN : N.Ok) {menu : ∀ i, St i → Finset Ar}
    (hM : (menuVariant N menu).Ok) {n : ℕ}
    (hmenu : MenuAgreeBelow N (menuVariant N menu) N.base.rank n)
    (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (hs : N.base.rank s < n) :
    N.VL p s = (menuVariant N menu).VL p s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    cases hμ : N.base.hand s with
    | some μ =>
      rw [OpenHier.VL_hand hN p hμ, OpenHier.VL_hand hM p hμ]
      exact Meas.expect_congr fun s' hs' =>
        ih _ (hk ▸ hN.hand s μ hμ s' hs') s' ((hN.hand s μ hμ s' hs').trans hs) rfl
    | none =>
      cases he : N.base.atEdge s with
      | true =>
        rw [OpenHier.VL_edge (N := N) p hμ he,
          OpenHier.VL_edge (N := menuVariant N menu) p hμ he]
        rfl
      | false =>
        cases s with
        | nil => exact absurd he (by simp [Hierarchy.atEdge])
        | cons ix up =>
          have ht : (N.base.model ix.1).terminal ix.2 = false := he
          have hMove : N.Moves (ix :: up) := ⟨hμ, he⟩
          rw [OpenHier.VL_move hN p hμ ht, OpenHier.VL_move hM p hμ ht]
          rw [P_menuVariant hN hM hmenu p (ix :: up) hs]
          have hm : ((menuVariant N menu).base.model ix.1).robotMenu ix.2 =
              (N.base.model ix.1).robotMenu ix.2 := by
            simpa [Hierarchy.menuAt] using hmenu (ix :: up) hMove hs
          rw [hm]
          refine Finset.sum_congr rfl fun a ha => congrArg (p (ix :: up) a * ·) ?_
          apply Meas.expect_congr
          intro m hm
          have hw := hN.act ix.1 ix.2 up hμ ht a ha m hm
          rw [ih _ (hk ▸ hw) _ (hw.trans hs) rfl]
          rfl

/-- The value of a menu action is unchanged below the same horizon. -/
theorem Q_menuVariant [Fintype H] (hN : N.Ok) {menu : ∀ i, St i → Finset Ar}
    (hM : (menuVariant N menu).Ok) {n : ℕ}
    (hmenu : MenuAgreeBelow N (menuVariant N menu) N.base.rank n)
    (p : Sit ι St → Ar → ℝ) {s : Sit ι St} (hMove : N.Moves s)
    (hs : N.base.rank s < n) {a : Ar} (ha : a ∈ N.base.menuAt s) :
    N.Q p s a = (menuVariant N menu).Q p s a := by
  cases s with
  | nil => exact absurd ha (by simp [Hierarchy.menuAt])
  | cons ix up =>
    rw [OpenHier.Q_eq hN, OpenHier.Q_eq hM, menuVariant_par]
    apply congrArg (levelL N.par.η)
    apply Meas.expect_congr
    intro m hm
    apply VL_menuVariant hN hM hmenu p
    exact (hN.act ix.1 ix.2 up hMove.1 hMove.2 a ha m hm).trans hs

/-- `V_menuVariant` for two policies that agree below a second horizon. -/
theorem V_menuVariant_congr (hN : N.Ok) {menu : ∀ i, St i → Finset Ar}
    (hM : (menuVariant N menu).Ok) {n k : ℕ}
    (hmenu : MenuAgreeBelow N (menuVariant N menu) N.base.rank n)
    {p p' : Sit ι St → Ar → ℝ}
    (hp : ∀ t, N.Moves t → N.base.rank t < k → p t = p' t)
    (j : H) (s : Sit ι St) (hsN : N.base.rank s < n) (hsK : N.base.rank s < k) :
    N.V p j s = (menuVariant N menu).V p' j s := by
  refine (V_menuVariant hN hM hmenu p j s hsN).trans ?_
  exact OpenHier.V_congr hM j (fun t ht htk => hp t ht htk) s hsK

/-- `P_menuVariant` for two policies that agree below a second horizon. -/
theorem P_menuVariant_congr [Fintype H] (hN : N.Ok) {menu : ∀ i, St i → Finset Ar}
    (hM : (menuVariant N menu).Ok) {n k : ℕ}
    (hmenu : MenuAgreeBelow N (menuVariant N menu) N.base.rank n)
    {p p' : Sit ι St → Ar → ℝ}
    (hp : ∀ t, N.Moves t → N.base.rank t < k → p t = p' t)
    (s : Sit ι St) (hsN : N.base.rank s < n) (hsK : N.base.rank s < k) :
    N.P p s = (menuVariant N menu).P p' s := by
  refine (P_menuVariant hN hM hmenu p s hsN).trans ?_
  exact OpenHier.P_congr hM (fun t ht htk => hp t ht htk) s hsK

/-- `VL_menuVariant` for two policies that agree below a second horizon. -/
theorem VL_menuVariant_congr [Fintype H] (hN : N.Ok) {menu : ∀ i, St i → Finset Ar}
    (hM : (menuVariant N menu).Ok) {n k : ℕ}
    (hmenu : MenuAgreeBelow N (menuVariant N menu) N.base.rank n)
    {p p' : Sit ι St → Ar → ℝ}
    (hp : ∀ t, N.Moves t → N.base.rank t < k → p t = p' t)
    (s : Sit ι St) (hsN : N.base.rank s < n) (hsK : N.base.rank s < k) :
    N.VL p s = (menuVariant N menu).VL p' s := by
  refine (VL_menuVariant hN hM hmenu p s hsN).trans ?_
  exact OpenHier.VL_congr hM (fun t ht htk => hp t ht htk) s hsK

/-- The long-term level is unchanged for policies that agree below the horizon. -/
theorem L_menuVariant_congr [Fintype H] (hN : N.Ok) {menu : ∀ i, St i → Finset Ar}
    (hM : (menuVariant N menu).Ok) {n k : ℕ}
    (hmenu : MenuAgreeBelow N (menuVariant N menu) N.base.rank n)
    {p p' : Sit ι St → Ar → ℝ}
    (hp : ∀ t, N.Moves t → N.base.rank t < k → p t = p' t)
    (s : Sit ι St) (hsN : N.base.rank s < n) (hsK : N.base.rank s < k) :
    N.L p s = (menuVariant N menu).L p' s := by
  rw [L_eq, L_eq, menuVariant_par]
  exact congrArg (levelL N.par.η) (VL_menuVariant_congr hN hM hmenu hp s hsN hsK)

/-- `Q_menuVariant` for two policies that agree at all later move situations. -/
theorem Q_menuVariant_congr [Fintype H] (hN : N.Ok) {menu : ∀ i, St i → Finset Ar}
    (hM : (menuVariant N menu).Ok) {n : ℕ}
    (hmenu : MenuAgreeBelow N (menuVariant N menu) N.base.rank n)
    {p p' : Sit ι St → Ar → ℝ} {s : Sit ι St} (hMove : N.Moves s)
    (hsN : N.base.rank s < n)
    (hp : ∀ t, N.Moves t → N.base.rank t < N.base.rank s → p t = p' t)
    {a : Ar} (ha : a ∈ N.base.menuAt s) :
    N.Q p s a = (menuVariant N menu).Q p' s a := by
  refine (Q_menuVariant hN hM hmenu p hMove hsN ha).trans ?_
  exact OpenHier.Q_congr hM hMove (fun t ht hlt => hp t ht hlt)
    ((hmenu s hMove hsN).symm ▸ ha)

/-- Consistent soft-rule policies agree below a horizon on which the menus agree.
The induction is on rank: later agreement gives equality of every action value,
and the present menu equality then gives equality of the two soft rules. -/
theorem consistent_menuVariant_below [Fintype H] (hN : N.Ok)
    {menu : ∀ i, St i → Finset Ar} (hM : (menuVariant N menu).Ok) {n : ℕ}
    (hmenu : MenuAgreeBelow N (menuVariant N menu) N.base.rank n)
    {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hcM : (menuVariant N menu).Consistent p')
    (s : Sit ι St) (hMove : N.Moves s) (hs : N.base.rank s < n) :
    p s = p' s := by
  induction hk : N.base.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    have hMoveM : (menuVariant N menu).Moves s := hMove
    funext a
    rw [consistent_soft hc hMove, consistent_soft hcM hMoveM]
    rw [hmenu s hMove hs, menuVariant_par]
    by_cases ha : a ∈ N.base.menuAt s
    · have later : ∀ t, N.Moves t → N.base.rank t < N.base.rank s → p t = p' t := by
        intro t ht hlt
        exact ih _ (hk ▸ hlt) t ht (hlt.trans hs) rfl
      have hQ : ∀ b ∈ N.base.menuAt s,
          N.Q p s b = (menuVariant N menu).Q p' s b :=
        fun b hb => Q_menuVariant_congr hN hM hmenu hMove hs later hb
      unfold softRule
      rw [ite_eq_left ha, ite_eq_left ha, hQ a ha]
      apply congrArg (fun z : ℝ =>
        (2 : ℝ) ^ (N.par.β * (menuVariant N menu).Q p' s a) / z)
      · apply Finset.sum_congr rfl
        intro b hb
        rw [hQ b hb]
    · simp [softRule, ha]

/-- **The existing `near_rule` bound survives menu changes above a rank horizon.**
Here `N'` is the normalized reference hierarchy in the `Near` pair and
`menuVariant N' menu` may have arbitrary other menus above rank `n`.  Below `n`
its menus agree with `N'`.  The proof applies `near_rule` to `N` and `N'`, then
uses the invariance theorems above; it does not reprove the error bound.

Only `Ok` of the menu variant is needed for this transfer.  `Sound` of the
variant is unnecessary because positivity in the rough bound is used only for
the original `Near` pair. -/
theorem near_rule_menuVariant [Fintype H] [Nonempty H] {ε ε₀ : ℝ}
    (h : Near N N' ε ε₀) (hN : N.Ok) (hN' : N'.Ok) (hS : N.Sound) (hS' : N'.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (h0 : 0 ≤ ε₀) {menu : ∀ i, St i → Finset Ar}
    (hM : (menuVariant N' menu).Ok) {n : ℕ}
    (hmenu : MenuAgreeBelow N' (menuVariant N' menu) N'.base.rank n)
    {p p' q : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    (hcM : (menuVariant N' menu).Consistent q) (s : Sit ι St)
    (hs : N'.base.rank s < n) :
    (∀ j, |levelI N.par.ζ (N.V p j s) -
        levelI N.par.ζ ((menuVariant N' menu).V q j s)| ≤
      bound N.par ε ε₀ (N.base.rank s)) ∧
    |N.P p s - (menuVariant N' menu).P q s| ≤ bound N.par ε ε₀ (N.base.rank s) ∧
    |N.L p s - (menuVariant N' menu).L q s| ≤
      (1 + 1 / N.par.η) * bound N.par ε ε₀ (N.base.rank s) ∧
    (N.Moves s → ∀ a ∈ N.base.menuAt s,
      Upto (bound N.par ε ε₀ (N.base.rank s)) (p s a) (q s a)) := by
  have hpol : ∀ t, N'.Moves t → N'.base.rank t < n → p' t = q t :=
    fun t ht htn => consistent_menuVariant_below hN' hM hmenu hc' hcM t ht htn
  have hV : ∀ j, N'.V p' j s = (menuVariant N' menu).V q j s :=
    fun j => V_menuVariant_congr hN' hM hmenu hpol j s hs hs
  have hP : N'.P p' s = (menuVariant N' menu).P q s :=
    P_menuVariant_congr hN' hM hmenu hpol s hs hs
  have hL : N'.L p' s = (menuVariant N' menu).L q s :=
    L_menuVariant_congr hN' hM hmenu hpol s hs hs
  have hbound := near_rule h hN hN' hS hS' hξ hη hβ hε h0 hc hc' s
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    rw [← hV j]
    exact hbound.1 j
  · rw [← hP]
    exact hbound.2.1
  · rw [← hL]
    exact hbound.2.2.1
  · intro hMove a ha
    have hMove' : N'.Moves s := (h.moves s).2 hMove
    have hq : p' s = q s := hpol s hMove' hs
    rw [← hq]
    exact hbound.2.2.2 hMove a ha

end MenuReachable
end Rough
end SafeAgents
