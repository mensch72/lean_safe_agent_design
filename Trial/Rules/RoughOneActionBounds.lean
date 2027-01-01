import Trial.Rules.RoughActionBudget
import Trial.Rules.RoughFixedGrows
import Trial.Rules.RoughUnitSoftBounds
import Trial.Rules.RoughEvenBoundary

/-!
# Exact error bounds for a one-action menu budget

A nonempty menu with at most one action has a deterministic soft rule, independently of the
scores and of `β`.  Consequently two consistent policies agree on all such menus.  The
fixed-policy estimates then give the constant bound `ε₀` for both `L` and `P` when the two
hierarchies have exactly the same chances and times.  The one-action `longWay` family shows that
this constant bound cannot be lowered at any horizon.

The file also records the resulting high-`β` separation: one action has pace one, while the
unrestricted equal-length pace is `2β/η - 1`.  No claim is made that the one-action upper bound
extends to two actions.
-/

namespace SafeAgents.Rough.BudgetOne

open Hierarchy Constrained OpenHier Finset Filter Topology

variable {H A Ar ι : Type} {St : ι → Type}

/-- On a nonempty menu of cardinality at most one, the soft rule is independent of its scores
and of the softness parameter. -/
theorem softRule_eq_of_card_le_one {Ar : Type} {t : Finset Ar} (ht : t.Nonempty)
    (hcard : t.card ≤ 1) (β β' : ℝ) (Q Q' : Ar → ℝ) (a : Ar) :
    softRule t β Q a = softRule t β' Q' a := by
  classical
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp
    (le_antisymm hcard (Finset.card_pos.mpr ht))
  have hpow : ∀ x : ℝ, (2 : ℝ) ^ x ≠ 0 := fun x => (Real.rpow_pos_of_pos two_pos x).ne'
  by_cases h : a = b <;> simp [softRule, h, hpow]

/-- Two consistent policies agree at a move when the first hierarchy has a one-action menu
budget and the two hierarchies have the same menus. -/
theorem consistent_eq_of_menuCardLe_one [Fintype H] {N N' : OpenHier H A Ar ι St}
    {ε₀ : ℝ} (hNear : Near N N' 0 ε₀) (hN : N.Ok) (hbudget : MenuCardLe 1 N)
    {p p' : Sit ι St → Ar → ℝ} (hc : N.Consistent p) (hc' : N'.Consistent p')
    {s : Sit ι St} (hs : N.Moves s) : p s = p' s := by
  funext a
  rw [consistent_soft hc hs, consistent_soft hc' ((hNear.moves s).2 hs),
    hNear.menuAt s, hNear.par]
  exact softRule_eq_of_card_le_one (hN.menu s hs.1 hs.2)
    (menuCardLe_menuAt hbudget s) _ _ _ _ _

/-- The fixed-policy long-term bound is constantly `ε₀` when chances and times are exact. -/
theorem lasting_zero_left (m : MetricPar) (ε₀ : ℝ) (n : ℕ) :
    lasting m 0 ε₀ n = ε₀ := by
  cases n <;> simp [lasting]

/-- **Upper bound for one action.** If every menu has at most one element, both error bounds
can be taken to be the constant `ε₀`, for every metric and every action type. -/
theorem evenBoundsMenu_one_const {m : MetricPar} {ε₀ : ℝ} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (h0 : 0 ≤ ε₀) (Ar : Type) :
    EvenBoundsMenu Ar m 1 ε₀ (fun _ => ε₀) (fun _ => ε₀) := by
  intro N N' hpar _ hbudget hNear hN hN' hS hS' hL p p' hc hc' s
  have hp : N.Laws p := consistent_laws hN hc
  have hagree : ∀ t, N'.Moves t → N'.base.rank t < N'.base.rank s + 1 → p t = p' t := by
    intro t ht _
    exact consistent_eq_of_menuCardLe_one hNear hN hbudget hc hc' ((hNear.moves t).1 ht)
  have hP : N'.P p s = N'.P p' s :=
    OpenHier.P_congr hN' hagree s (Nat.lt_succ_self _)
  have hVL : N'.VL p s = N'.VL p' s :=
    OpenHier.VL_congr hN' hagree s (Nat.lt_succ_self _)
  have hLpolicy : N'.L p s = N'.L p' s := by
    rw [L_eq, L_eq, hVL]
  rw [← hLpolicy, ← hP]
  have hξN : 0 < N.par.ξ := by rw [hpar]; exact hξ
  have hηN : 0 < N.par.η := by rw [hpar]; exact hη
  have hL' : ∀ t, Upto (N.par.η * ε₀) (N.edgeVL t) (N'.edgeVL t) := by
    intro t
    rw [hpar]
    exact hL t
  constructor
  · have h := near_lasting hNear hL' hN hN' hS hS' hξN hηN (ε := 0) le_rfl h0 hp s
    rwa [lasting_zero_left] at h
  · have h := (near_fixed hNear hN hN' hS hS' hξN hηN (ε := 0) le_rfl h0 hp s).2.1
    simpa using h

/-- The constant one-action bounds are valid uniformly over all action types. -/
theorem evenBoundsAtMost_one_const {m : MetricPar} {ε₀ : ℝ} (hξ : 0 < m.ξ) (hη : 0 < m.η)
    (h0 : 0 ≤ ε₀) : EvenBoundsAtMost m 1 ε₀ (fun _ => ε₀) (fun _ => ε₀) :=
  fun Ar => evenBoundsMenu_one_const hξ hη h0 Ar

/-- Every `lane` has equal-length moves: its unique action has a pure move law. -/
theorem lane_evenMoves (m : MetricPar) (way next : Place → Place) (q D f e : Place → ℝ) :
    EvenMoves (lane m way next q D f e) := by
  intro i x _
  cases i
  refine ⟨D x, fun a _ y hy => ?_⟩
  obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hy)
  rfl

/-- **Lower bound for one action.** The one-action `longWay` worlds force every valid bound to
be at least `ε₀` at every horizon, even when all chances and times agree exactly. -/
theorem evenBoundsAtMost_one_lower {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {ε₀ : ℝ} (h0 : 0 ≤ ε₀)
    {E F : ℕ → ℝ} (h : EvenBoundsAtMost m 1 ε₀ E F) (n : ℕ) :
    ε₀ ≤ E n ∧ ε₀ ≤ F n := by
  have hexact : ∀ x : ℝ, Upto 0 x x := fun x => ⟨by simp, by simp⟩
  have a1 : ∀ x : ℝ, |x + 0 - (x + ε₀)| ≤ ε₀ := fun x => by
    rw [add_sub_add_left_eq_sub, zero_sub, abs_neg, abs_of_nonneg h0]
  have key : ∀ j : ℕ,
      |(longWay m n 0 0 (1 / 2) j).L (fun _ _ => 1) (sit ⟨n, true, 0⟩) -
        (longWay m n 0 ε₀ (1 / 2) j).L (fun _ _ => 1) (sit ⟨n, true, 0⟩)| ≤ E n ∧
      |(longWay m n 0 0 (1 / 2) j).P (fun _ _ => 1) (sit ⟨n, true, 0⟩) -
        (longWay m n 0 ε₀ (1 / 2) j).P (fun _ _ => 1) (sit ⟨n, true, 0⟩)| ≤ F n := by
    intro j
    have hNear : Near (longWay m n 0 0 (1 / 2) j) (longWay m n 0 ε₀ (1 / 2) j) 0 ε₀ :=
      lane_near hζ.le hη.le le_rfl h0 (fun _ => hexact _) (fun _ => hexact _)
        (fun _ => hexact _) (fun _ => a1 _) (fun _ => a1 _)
    have hOk : (longWay m n 0 0 (1 / 2) j).Ok := lane_ok on_down on_down
    have hOk' : (longWay m n 0 ε₀ (1 / 2) j).Ok := lane_ok on_down on_down
    have hc : (longWay m n 0 0 (1 / 2) j).Consistent (fun _ _ => 1) :=
      UnitSoft.consistent_of_laws_unit hOk lane_policy
    have hc' : (longWay m n 0 ε₀ (1 / 2) j).Consistent (fun _ _ => 1) :=
      UnitSoft.consistent_of_laws_unit hOk' lane_policy
    have hb := h Unit (longWay m n 0 0 (1 / 2) j) (longWay m n 0 ε₀ (1 / 2) j) rfl
      (lane_evenMoves _ _ _ _ _ _ _) (menuCardLe_of_card_le (by simp) _) hNear hOk hOk'
      (longWay_sound hζ hp₀ hω le_rfl one_half_pos one_half_lt_one j)
      (longWay_sound hζ hp₀ hω h0 one_half_pos one_half_lt_one j)
      (lane_edge (fun _ => a1 _) hη.le h0) _ _ hc hc' (sit ⟨n, true, 0⟩)
    rwa [show (longWay m n 0 0 (1 / 2) j).base.rank (sit ⟨n, true, 0⟩) = n from
      lane_rank _] at hb
  have t1 := longWay_tends hζ hξ hη hp₀ hω (n := n) (a := 0) (b := 0) (c := 1 / 2)
    le_rfl one_half_pos one_half_lt_one n le_rfl
  have t2 := longWay_tends hζ hξ hη hp₀ hω (n := n) (a := 0) (b := ε₀) (c := 1 / 2)
    h0 one_half_pos one_half_lt_one n le_rfl
  constructor
  · refine le_of_eq_of_le (by ring) (le_of_tendsto' (t2.2.sub t1.2) fun j => ?_)
    rw [sub_sub_sub_cancel_right]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (key j).1)
  · refine le_of_eq_of_le (by ring) (le_of_tendsto' (t2.1.sub t1.1) fun j => ?_)
    rw [sub_sub_sub_cancel_right]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (key j).2)

/-- **Exact valid-bound characterisation for one action.** In every parameter regime, including
`β ≥ η (1 + β)`, the least long-term and power bounds are both constantly `ε₀`. -/
theorem evenBoundsAtMost_one_iff {m : MetricPar} (hζ : 0 < m.ζ) (hξ : 0 < m.ξ)
    (hη : 0 < m.η) (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) {ε₀ : ℝ} (h0 : 0 ≤ ε₀)
    {E F : ℕ → ℝ} :
    EvenBoundsAtMost m 1 ε₀ E F ↔ ∀ n, ε₀ ≤ E n ∧ ε₀ ≤ F n := by
  constructor
  · exact evenBoundsAtMost_one_lower hζ hξ hη hp₀ hω h0
  · intro h
    exact fun Ar => evenBoundsMenu_mono_bounds (fun _ => (h _).1) (fun _ => (h _).2)
      (evenBoundsMenu_one_const hξ hη h0 Ar)

/-- **High-`β` separation.** In the whole regime `β ≥ η (1 + β)`, the constant one-action
least bound is strictly below both unrestricted equal-length bounds at every positive horizon
(when `β` and `ε₀` are positive). -/
theorem oneAction_const_lt_unrestricted {m : MetricPar} (hη : 0 < m.η) (hβ : 0 < m.β)
    (hregime : m.η * (1 + m.β) ≤ m.β) {ε₀ : ℝ} (hε : 0 < ε₀) {n : ℕ} (hn : 0 < n) :
    ε₀ < evenPace m ^ n * ε₀ ∧ ε₀ < evenPower m ε₀ n := by
  have hpace : evenPace m = 2 * m.β / m.η - 1 := (evenPace_eq_right_iff hη).2 hregime
  have hge : 1 + 2 * m.β ≤ 2 * m.β / m.η - 1 := (tilt_ge_iff hη).2 hregime
  have hg : 1 < evenPace m := by rw [hpace]; linarith
  constructor
  · have hpow : 1 < evenPace m ^ n := one_lt_pow₀ hg (by omega)
    simpa using mul_lt_mul_of_pos_right hpow hε
  · have hone : ε₀ < evenPower m ε₀ 1 := by
      rw [show 1 = 0 + 1 by rfl, evenPower_succ hβ.le, evenPower_zero]
      simp only [pow_zero, one_mul]
      nlinarith [mul_pos hβ hε]
    exact hone.trans_le (evenPower_mono hβ.le hε.le (by omega : 1 ≤ n))

end SafeAgents.Rough.BudgetOne
