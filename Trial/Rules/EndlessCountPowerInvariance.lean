import Trial.Rules.EndlessRuleOne

/-!
# Policy independence of count solutions and present power

The count recursion reads the robot policy only through `wayTerm`.  We isolate that
dependency, prove transfer of count solutions between policies with the same waypoint
terms, and deduce equality of `powerOf`.  The `NoHand` corollary allows power to vary
from situation to situation while remaining independent of the lawful policy and of the
chosen count solution.
-/

namespace SafeAgents.OpenHier

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- Two policies have the same waypoint terms at every move situation of `F`. -/
def WayTermsOn (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (p q : Sit ι St → Ar → ℝ) : Prop :=
  ∀ (h : H) (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    ∀ y ∈ (N.base.model ix.1).ways h ix.2,
      N.wayTerm p h ix up y = N.wayTerm q h ix up y

/-- Equality of waypoint terms is symmetric. -/
theorem WayTermsOn.symm {p q : Sit ι St → Ar → ℝ} (h : N.WayTermsOn F p q) :
    N.WayTermsOn F q p :=
  fun g ix up hs hm y hy => (h g ix up hs hm y hy).symm

/-- A count solution transfers to any policy with the same waypoint terms.  No lawfulness
or menu-nonemptiness hypothesis is needed for this algebraic transfer. -/
theorem CountsOn.of_wayTermsOn {p q : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ}
    (hway : N.WayTermsOn F p q) (hV : N.CountsOn F p V) : N.CountsOn F q V where
  one_le := hV.one_le
  hand := hV.hand
  edge := hV.edge
  move h ix up hs hm := by
    refine (hV.move h ix up hs hm).trans (congrArg (1 + ·) ?_)
    apply Finset.sum_congr rfl
    intro y hy
    rw [hway h ix up hs hm y hy]

/-- Count solutions for policies with equal waypoint terms agree on `F`. -/
theorem CountsOn.unique_of_wayTermsOn (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) {p q : Sit ι St → Ar → ℝ} (hq : N.LawsIn F q)
    {V V' : H → Sit ι St → ℝ} (hway : N.WayTermsOn F p q)
    (hV : N.CountsOn F p V) (hV' : N.CountsOn F q V') (h : H) :
    ∀ s ∈ F, V h s = V' h s :=
  CountsOn.unique hH hS hF hq (hV.of_wayTermsOn hway) hV' h

/-- Present power reads only the count values at the given situation. -/
theorem powerOf_congr [Fintype H] {V V' : H → Sit ι St → ℝ} {s : Sit ι St}
    (h : ∀ g, V g s = V' g s) : N.powerOf V s = N.powerOf V' s := by
  unfold powerOf
  exact congrArg (levelP N.par.ξ N.base.humans) (funext fun g =>
    congrArg (levelI N.par.ζ) (h g))

/-- Equal waypoint terms make present power independent of the policy and of the
chosen count solution.  The power may still vary arbitrarily between situations. -/
theorem powerOf_eq_of_wayTermsOn [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) {p q : Sit ι St → Ar → ℝ} (hq : N.LawsIn F q)
    {V V' : H → Sit ι St → ℝ} (hway : N.WayTermsOn F p q)
    (hV : N.CountsOn F p V) (hV' : N.CountsOn F q V') :
    ∀ s ∈ F, N.powerOf V s = N.powerOf V' s := by
  have hcounts : ∀ g, ∀ s ∈ F, V g s = V' g s := fun g =>
    CountsOn.unique_of_wayTermsOn hH hS hF hq hway hV hV' g
  intro s hs
  exact powerOf_congr (N := N) fun g => hcounts g s hs

/-- `NoHand` and lawfulness imply equality of all waypoint terms: each policy's
action average collapses to the common value at any selected menu action. -/
theorem wayTermsOn_of_noHand (hN : N.NoHand F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p q : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) (hq : N.LawsIn F q) :
    N.WayTermsOn F p q := by
  intro g ix up hs hmv y hy
  obtain ⟨a₀, ha₀⟩ := hm _ hs hmv
  have key : ∀ {r : Sit ι St → Ar → ℝ}, N.LawsIn F r →
      ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, r (ix :: up) a *
        Meas.expect (N.aimOf ix.1 g ix.2 y a) (expFactor N.par.ωH) =
      Meas.expect (N.aimOf ix.1 g ix.2 y a₀) (expFactor N.par.ωH) := by
    intro r hr
    have e := (hr _ hs hmv).2.2
    rw [Finset.sum_map_toList] at e
    rw [Finset.sum_congr rfl fun a ha => congrArg (r (ix :: up) a * ·)
      (hN ix up hs hmv g y hy a ha a₀ ha₀), ← Finset.sum_mul]
    exact (congrArg (· * _) e).trans (one_mul _)
  unfold wayTerm
  rw [key hp, key hq]

/-- Under `NoHand`, all lawful policies and all their count solutions give the same
present power at each situation.  This is the policy-independent, situation-dependent
power case; it does not assert that a common long-term value `W₀` exists. -/
theorem powerOf_eq_of_noHand [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hN : N.NoHand F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p p' : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) (hp' : N.LawsIn F p')
    {V V' : H → Sit ι St → ℝ} (hV : N.CountsOn F p V) (hV' : N.CountsOn F p' V') :
    ∀ s ∈ F, N.powerOf V s = N.powerOf V' s :=
  powerOf_eq_of_wayTermsOn hH hS hF hp' (wayTermsOn_of_noHand hN hm hp hp') hV hV'

end SafeAgents.OpenHier
