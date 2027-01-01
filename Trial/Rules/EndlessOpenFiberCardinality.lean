import Trial.Rules.EndlessPolicyFiber
import Trial.Rules.EndlessBoundarySolutionFiber

/-!
# Global fibers and unread coordinates

The coupled equations determine only the policy coordinates at moves in the closed set,
and determine levels and counts only on that set.  This file makes the resulting global
fibers explicit: they are preimages under a forced-policy projection, and any unread
coordinate gives an infinite family of representatives.  The constructions are general
and use the existing congruence theorems rather than any particular room example.
-/

namespace SafeAgents.OpenHier.OpenFiberCardinality

open Hierarchy Constrained Set Function
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.CoupledDirectL
open SafeAgents.OpenHier.PolicyFiber
open SafeAgents.OpenHier.BoundarySolutionFiber

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-! ### The forced-policy projection -/

/-- The part of a policy read by the coupled equations.  All other coordinates are set to
zero, giving a canonical representative of a global policy fiber. -/
noncomputable def readPolicy (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (p : Sit ι St → Ar → ℝ) : Sit ι St → Ar → ℝ := by
  classical
  exact fun s a => if s ∈ F ∧ N.Moves s then p s a else 0

theorem readPolicy_apply_of_forced {p : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (hs : s ∈ F) (hm : N.Moves s) (a : Ar) :
    readPolicy N F p s a = p s a := by
  simp [readPolicy, hs, hm]

theorem readPolicy_apply_of_unforced {p : Sit ι St → Ar → ℝ} {s : Sit ι St}
    (hs : s ∉ F ∨ ¬N.Moves s) (a : Ar) :
    readPolicy N F p s a = 0 := by
  rcases hs with hs | hs <;> simp [readPolicy, hs]

/-- Two policies have the same forced projection exactly when they agree at every read
coordinate. -/
theorem readPolicy_eq_iff {p p' : Sit ι St → Ar → ℝ} :
    readPolicy N F p = readPolicy N F p' ↔
      ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a := by
  constructor
  · intro h s hs hm a
    have hcoord := congrFun (congrFun h s) a
    rwa [readPolicy_apply_of_forced hs hm, readPolicy_apply_of_forced hs hm] at hcoord
  · intro h
    funext s a
    by_cases hs : s ∈ F
    · by_cases hm : N.Moves s
      · rw [readPolicy_apply_of_forced hs hm, readPolicy_apply_of_forced hs hm,
          h s hs hm a]
      · rw [readPolicy_apply_of_unforced (Or.inr hm),
          readPolicy_apply_of_unforced (Or.inr hm)]
    · rw [readPolicy_apply_of_unforced (Or.inl hs),
        readPolicy_apply_of_unforced (Or.inl hs)]

/-- The forced projection is idempotent. -/
theorem readPolicy_idempotent (p : Sit ι St → Ar → ℝ) :
    readPolicy N F (readPolicy N F p) = readPolicy N F p := by
  apply readPolicy_eq_iff.2
  intro s hs hm a
  rw [readPolicy_apply_of_forced hs hm]

/-- A forced projection of a member is a canonical member of the same fixed-count,
fixed-level policy fiber. -/
theorem readPolicy_mem_fiber [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (hp : p ∈ Fiber N F V L) :
    readPolicy N F p ∈ Fiber N F V L := by
  apply (mem_fiber_iff hp).2
  intro s hs hm a
  exact readPolicy_apply_of_forced hs hm a

/-- The same canonical representative works when counts are existentially quantified. -/
theorem readPolicy_mem_levelFiber [Fintype H] {p : Sit ι St → Ar → ℝ}
    {L : Sit ι St → ℝ} (hp : p ∈ LevelFiber N F L) :
    readPolicy N F p ∈ LevelFiber N F L := by
  apply (mem_levelFiber_iff hp).2
  intro s hs hm a
  exact readPolicy_apply_of_forced hs hm a

/-- **Exact quotient description of a policy fiber.**  Membership depends only on the
forced projection, so the fiber is a preimage of one point under `readPolicy`. -/
theorem fiber_eq_readPolicy_preimage [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (hp : p ∈ Fiber N F V L) :
    Fiber N F V L = {p' | readPolicy N F p' = readPolicy N F p} := by
  ext p'
  constructor
  · intro hp'
    exact readPolicy_eq_iff.2 ((mem_fiber_iff hp).1 hp')
  · intro h
    exact (mem_fiber_iff hp).2 (readPolicy_eq_iff.1 h)

/-- The level-only policy fiber has the same forced-projection description. -/
theorem levelFiber_eq_readPolicy_preimage [Fintype H] {p : Sit ι St → Ar → ℝ}
    {L : Sit ι St → ℝ} (hp : p ∈ LevelFiber N F L) :
    LevelFiber N F L = {p' | readPolicy N F p' = readPolicy N F p} := by
  ext p'
  constructor
  · intro hp'
    exact readPolicy_eq_iff.2 ((mem_levelFiber_iff hp).1 hp')
  · intro h
    exact (mem_levelFiber_iff hp).2 (readPolicy_eq_iff.1 h)

/-! ### One unread policy coordinate gives an infinite fiber -/

/-- Add `r` at one policy coordinate and leave every other coordinate unchanged. -/
noncomputable def shiftPolicy (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) (r : ℝ) :
    Sit ι St → Ar → ℝ := by
  classical
  exact fun t b => if t = s ∧ b = a then p t b + r else p t b

theorem shiftPolicy_apply_same (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (a : Ar) (r : ℝ) :
    shiftPolicy p s a r s a = p s a + r := by
  simp [shiftPolicy]

/-- Shifting an unread coordinate preserves a fixed-count, fixed-level coupled fiber. -/
theorem shiftPolicy_mem_fiber [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (hp : p ∈ Fiber N F V L)
    {s : Sit ι St} (hs : s ∉ F ∨ ¬N.Moves s) (a : Ar) (r : ℝ) :
    shiftPolicy p s a r ∈ Fiber N F V L := by
  apply (mem_fiber_iff hp).2
  intro t ht hm b
  by_cases hts : t = s
  · subst t
    rcases hs with hsF | hsm
    · exact (hsF ht).elim
    · exact (hsm hm).elim
  · simp [shiftPolicy, hts]

/-- Shifting an unread coordinate also preserves the level-only policy fiber. -/
theorem shiftPolicy_mem_levelFiber [Fintype H] {p : Sit ι St → Ar → ℝ}
    {L : Sit ι St → ℝ} (hp : p ∈ LevelFiber N F L)
    {s : Sit ι St} (hs : s ∉ F ∨ ¬N.Moves s) (a : Ar) (r : ℝ) :
    shiftPolicy p s a r ∈ LevelFiber N F L := by
  obtain ⟨V, hV⟩ := hp
  exact ⟨V, shiftPolicy_mem_fiber hV hs a r⟩

/-- **Infinite global policy fiber.**  If even one coordinate is not read, arbitrary real
shifts at that coordinate give pairwise distinct members of the same fiber. -/
theorem infinite_fiber_of_unforced [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (hp : p ∈ Fiber N F V L)
    {s : Sit ι St} (hs : s ∉ F ∨ ¬N.Moves s) (a : Ar) :
    (Fiber N F V L).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun r : ℝ => shiftPolicy p s a r)
  · intro r r' h
    have hcoord := congrFun (congrFun h s) a
    change shiftPolicy p s a r s a = shiftPolicy p s a r' s a at hcoord
    rw [shiftPolicy_apply_same, shiftPolicy_apply_same] at hcoord
    linarith
  · intro r
    exact shiftPolicy_mem_fiber hp hs a r

/-- The level-only policy fiber is likewise infinite whenever a coordinate is unread. -/
theorem infinite_levelFiber_of_unforced [Fintype H] {p : Sit ι St → Ar → ℝ}
    {L : Sit ι St → ℝ} (hp : p ∈ LevelFiber N F L)
    {s : Sit ι St} (hs : s ∉ F ∨ ¬N.Moves s) (a : Ar) :
    (LevelFiber N F L).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun r : ℝ => shiftPolicy p s a r)
  · intro r r' h
    have hcoord := congrFun (congrFun h s) a
    change shiftPolicy p s a r s a = shiftPolicy p s a r' s a at hcoord
    rw [shiftPolicy_apply_same, shiftPolicy_apply_same] at hcoord
    linarith
  · intro r
    exact shiftPolicy_mem_levelFiber hp hs a r

/-! ### Off-closed-set level and count fibers -/

/-- Add `r` to one real-valued function at one point. -/
noncomputable def shiftAt {α : Type} (f : α → ℝ) (s : α) (r : ℝ) : α → ℝ := by
  classical
  exact fun t => if t = s then f t + r else f t

theorem shiftAt_apply_same {α : Type} (f : α → ℝ) (s : α) (r : ℝ) :
    shiftAt f s r s = f s + r := by
  simp [shiftAt]

theorem shiftAt_apply_of_ne {α : Type} {f : α → ℝ} {s t : α} (r : ℝ) (hst : t ≠ s) :
    shiftAt f s r t = f t := by
  simp [shiftAt, hst]

/-- Real shifts at a fixed point form an injective family of functions. -/
theorem shiftAt_injective {α : Type} (f : α → ℝ) (s : α) :
    Function.Injective (fun r : ℝ => shiftAt f s r) := by
  intro r r' h
  have hcoord := congrFun h s
  change shiftAt f s r s = shiftAt f s r' s at hcoord
  rw [shiftAt_apply_same, shiftAt_apply_same] at hcoord
  linarith

/-- A family of real shifts contained in a set makes that set infinite. -/
theorem infinite_of_shiftAt_mem {α : Type} {f : α → ℝ} {s : α} {S : Set (α → ℝ)}
    (h : ∀ r : ℝ, shiftAt f s r ∈ S) : S.Infinite :=
  Set.infinite_of_injective_forall_mem (shiftAt_injective f s) h

/-- All level families supporting fixed policy and counts. -/
def LevelSolutionFiber [Fintype H] (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (p : Sit ι St → Ar → ℝ) (V : H → Sit ι St → ℝ) : Set (Sit ι St → ℝ) :=
  {L' | Coupled N F p V L'}

/-- All count families supporting fixed policy and levels. -/
def CountSolutionFiber [Fintype H] (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (p : Sit ι St → Ar → ℝ) (L : Sit ι St → ℝ) : Set (H → Sit ι St → ℝ) :=
  {V' | Coupled N F p V' L}

/-- Shifting a level off the closed set preserves every coupled solution. -/
theorem shiftAt_mem_levelSolutionFiber [Fintype H] (hF : N.StaysIn F)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (hc : Coupled N F p V L) {s : Sit ι St} (hs : s ∉ F) (r : ℝ) :
    shiftAt L s r ∈ LevelSolutionFiber N F p V := by
  apply coupled_congr_levels_on hF ?_ hc
  intro t ht
  have hts : t ≠ s := by
    intro hts
    subst t
    exact hs ht
  exact (shiftAt_apply_of_ne r hts).symm

/-- **Infinite level fiber off the closed set.** -/
theorem infinite_levelSolutionFiber_of_off [Fintype H] (hF : N.StaysIn F)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (hc : Coupled N F p V L) {s : Sit ι St} (hs : s ∉ F) :
    (LevelSolutionFiber N F p V).Infinite := by
  apply infinite_of_shiftAt_mem (f := L) (s := s)
  intro r
  exact shiftAt_mem_levelSolutionFiber hF hc hs r

/-- Shift all goal counts at one situation; this is useful when the goal type is arbitrary. -/
noncomputable def shiftCounts (V : H → Sit ι St → ℝ) (s : Sit ι St) (r : ℝ) :
    H → Sit ι St → ℝ :=
  fun g => shiftAt (V g) s r

/-- Shifting counts off the closed set preserves every coupled solution. -/
theorem shiftCounts_mem_countSolutionFiber [Fintype H] (hF : N.StaysIn F)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (hc : Coupled N F p V L) {s : Sit ι St} (hs : s ∉ F) (r : ℝ) :
    shiftCounts V s r ∈ CountSolutionFiber N F p L := by
  apply coupled_congr_counts_on hF ?_ hc
  intro g t ht
  have hts : t ≠ s := by
    intro hts
    subst t
    exact hs ht
  exact (shiftAt_apply_of_ne r hts).symm

/-- The all-goal count shift is injective, as seen at any chosen goal and the shifted
situation. -/
theorem shiftCounts_injective (V : H → Sit ι St → ℝ) (s : Sit ι St) (g : H) :
    Function.Injective (fun r : ℝ => shiftCounts V s r) := by
  intro r r' h
  have hcoord := congrFun (congrFun h g) s
  change shiftAt (V g) s r s = shiftAt (V g) s r' s at hcoord
  rw [shiftAt_apply_same, shiftAt_apply_same] at hcoord
  linarith

/-- **Infinite count fiber off the closed set.**  The chosen goal `g` is only used to
witness injectivity; the shift changes every goal at the off-set situation. -/
theorem infinite_countSolutionFiber_of_off [Fintype H] (hF : N.StaysIn F)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (hc : Coupled N F p V L) {s : Sit ι St} (hs : s ∉ F) (g : H) :
    (CountSolutionFiber N F p L).Infinite := by
  apply Set.infinite_of_injective_forall_mem (f := fun r : ℝ => shiftCounts V s r)
  · exact shiftCounts_injective V s g
  · intro r
    exact shiftCounts_mem_countSolutionFiber hF hc hs r

/-! ### The concrete zero-exponent room -/

/-- In the zero-exponent room, the forced home policy coexists with an infinite global
policy fiber because the away edge coordinate is not read. -/
theorem zero_eta_fiber_infinite :
    (Fiber CoupledZeroEta.data EndlessRoom.places CoupledZeroEta.counts
      CoupledZeroEta.zeroLevel).Infinite := by
  let hp : CoupledZeroEta.policy ∈ Fiber CoupledZeroEta.data EndlessRoom.places
      CoupledZeroEta.counts CoupledZeroEta.zeroLevel := CoupledZeroEta.coupled_zero
  exact infinite_fiber_of_unforced hp (Or.inr zero_eta_not_moves_away) true

/-- The same infinite-fiber phenomenon remains when the supporting counts are allowed to
vary, as in the level-only policy fiber. -/
theorem zero_eta_levelFiber_infinite :
    (LevelFiber CoupledZeroEta.data EndlessRoom.places
      CoupledZeroEta.zeroLevel).Infinite := by
  let hp : CoupledZeroEta.policy ∈ LevelFiber CoupledZeroEta.data EndlessRoom.places
      CoupledZeroEta.zeroLevel :=
    ⟨CoupledZeroEta.counts, CoupledZeroEta.coupled_zero⟩
  exact infinite_levelFiber_of_unforced hp (Or.inr zero_eta_not_moves_away) true

end SafeAgents.OpenHier.OpenFiberCardinality
