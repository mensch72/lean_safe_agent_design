import Trial.Rules.EndlessCoupledDirect
import Trial.Rules.EndlessCoupledSteadyEquivalence
import Trial.Rules.EndlessCoupledZeroEta
import Trial.Rules.EndlessCoupledVaryingCounterexample
import Trial.Rules.HierLack

/-!
# Policy fibers of coupled level-reading rooms

For fixed levels, the coupled policy fiber is described exactly by the move equations, whether
counts are fixed too or existentially quantified.  In particular, no strict-maximizer separation
is needed: the soft rule determines one probability vector even when action scores tie.
Coordinates outside move situations in the closed set are genuinely free.  The final examples
separate this policy-fiber statement from non-uniqueness of the levels themselves.
-/

namespace SafeAgents.OpenHier.PolicyFiber

open Hierarchy Constrained
open SafeAgents.OpenHier.SelfReferential
open SafeAgents.OpenHier.CoupledDirectL

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- All policies supporting fixed counts and levels in a coupled solution. -/
def Fiber [Fintype H] (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (V : H → Sit ι St → ℝ) (L : Sit ι St → ℝ) : Set (Sit ι St → Ar → ℝ) :=
  {p | Coupled N F p V L}

/-- All policies supporting a fixed level family, with their counts existentially quantified. -/
def LevelFiber [Fintype H] (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (L : Sit ι St → ℝ) : Set (Sit ι St → Ar → ℝ) :=
  {p | ∃ V, Coupled N F p V L}

/-- **Exact policy-fiber characterization.**  Once counts and levels are fixed, precisely the
policy values at move situations in `F` are forced.  This uses no closedness, soundness,
nonzero-exponent, menu, or score-separation hypothesis. -/
theorem mem_fiber_iff [Fintype H] {p p' : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ}
    (hp : p ∈ Fiber N F V L) :
    p' ∈ Fiber N F V L ↔ ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  change Coupled N F p V L at hp
  change Coupled N F p' V L ↔ _
  constructor
  · intro hp' s hs hm a
    exact (hp'.rule s hs hm a).trans (hp.rule s hs hm a).symm
  · intro h
    exact coupled_congr_policy (fun s hs hm a => (h s hs hm a).symm) hp

/-- **Exact level-only policy fiber.**  Fixing just `L` forces precisely the policy values at
move situations in `F`; the supporting counts may vary, but they create no additional policy
freedom at those moves. -/
theorem mem_levelFiber_iff [Fintype H] {p p' : Sit ι St → Ar → ℝ} {L : Sit ι St → ℝ}
    (hp : p ∈ LevelFiber N F L) :
    p' ∈ LevelFiber N F L ↔ ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  constructor
  · intro hp' s hs hm a
    obtain ⟨V, hV⟩ := hp
    obtain ⟨V', hV'⟩ := hp'
    exact (hV'.rule s hs hm a).trans (hV.rule s hs hm a).symm
  · intro h
    obtain ⟨V, hV⟩ := hp
    exact ⟨V, coupled_congr_policy (fun s hs hm a => (h s hs hm a).symm) hV⟩

/-- Every coordinate not read by the coupled equations can be changed while preserving the
same counts and levels.  Thus the fiber is a singleton only after restriction to forced moves,
not necessarily as a set of whole policy functions. -/
theorem exists_mem_fiber_ne_of_unforced [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (hp : p ∈ Fiber N F V L)
    {s : Sit ι St} (hs : s ∉ F ∨ ¬N.Moves s) (a : Ar) :
    ∃ p' ∈ Fiber N F V L, p' s a ≠ p s a := by
  classical
  let p' : Sit ι St → Ar → ℝ := fun t b => if t = s then p t b + 1 else p t b
  have hp' : p' ∈ Fiber N F V L := (mem_fiber_iff hp).2 (by
    intro t ht hm b
    by_cases hts : t = s
    · subst t
      rcases hs with hsF | hsm
      · exact (hsF ht).elim
      · exact (hsm hm).elim
    · simp [p', hts])
  refine ⟨p', hp', ?_⟩
  simp [p']

/-- The same coordinate freedom holds when only the levels, rather than the counts, are fixed. -/
theorem exists_mem_levelFiber_ne_of_unforced [Fintype H] {p : Sit ι St → Ar → ℝ}
    {L : Sit ι St → ℝ} (hp : p ∈ LevelFiber N F L)
    {s : Sit ι St} (hs : s ∉ F ∨ ¬N.Moves s) (a : Ar) :
    ∃ p' ∈ LevelFiber N F L, p' s a ≠ p s a := by
  obtain ⟨V, hV⟩ := hp
  obtain ⟨p', hp', hne⟩ := exists_mem_fiber_ne_of_unforced hV hs a
  exact ⟨p', ⟨V, hp'⟩, hne⟩

/-- At positive softness, strict action-score separation is exactly strict policy separation.
This is a comparison within one determined policy vector, not an extra uniqueness hypothesis. -/
theorem ruleOfLevels_lt_iff {L : Sit ι St → ℝ} (hβ : 0 < N.par.β)
    {s : Sit ι St} {a b : Ar} (ha : a ∈ N.base.menuAt s) (hb : b ∈ N.base.menuAt s) :
    ruleOfLevels N L s a < ruleOfLevels N L s b ↔
      levelL N.par.η (N.after (lowValues N.par.η L) s a) <
        levelL N.par.η (N.after (lowValues N.par.η L) s b) := by
  exact soft_lt_iff hβ ha hb

/-- A tie between two action scores gives them equal soft-rule probabilities; it does not create
an additional policy degree of freedom. -/
theorem ruleOfLevels_eq_of_score_eq {L : Sit ι St → ℝ} {s : Sit ι St} {a b : Ar}
    (ha : a ∈ N.base.menuAt s) (hb : b ∈ N.base.menuAt s)
    (h : levelL N.par.η (N.after (lowValues N.par.η L) s a) =
      levelL N.par.η (N.after (lowValues N.par.η L) s b)) :
    ruleOfLevels N L s a = ruleOfLevels N L s b := by
  rw [ruleOfLevels, ruleOfLevels, softRule, softRule, ite_eq_left ha, ite_eq_left hb, h]

/-- On a closed set, different coupled policies at a move force the level vectors to differ
somewhere in that set.  This is the contrapositive of fixed-level policy determination. -/
theorem exists_level_ne_of_policy_ne [Fintype H] (hF : N.StaysIn F)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {L L' : Sit ι St → ℝ}
    (hp : Coupled N F p V L) (hp' : Coupled N F p' V' L')
    {s : Sit ι St} (hs : s ∈ F) (hm : N.Moves s) {a : Ar} (hne : p s a ≠ p' s a) :
    ∃ t ∈ F, L t ≠ L' t := by
  by_contra h
  have hL : ∀ t ∈ F, L t = L' t := by
    intro t ht
    by_contra hne'
    exact h ⟨t, ht, hne'⟩
  exact hne (coupled_policy_eq_of_levels_eq hF hp hp' hL s hs hm a)

/-! ### The zero-`η` room: forced moves and free edge coordinates -/

/-- The outside situation is an edge, not a move, in the concrete zero-exponent room. -/
theorem zero_eta_not_moves_away : ¬CoupledZeroEta.data.Moves EndlessRoom.away := by
  intro hm
  have he : CoupledZeroEta.data.base.atEdge EndlessRoom.away = true := by
    exact EndlessRoom.edge_away
  rw [hm.2] at he
  simp at he

/-- In the fixed zero-level fiber, the policy at the home move is exactly the reference policy,
even when its supporting counts are allowed to vary. -/
theorem zero_eta_home_policy_forced {p' : Sit Unit EndlessRoom.Room → Bool → ℝ}
    (hp' : p' ∈ LevelFiber CoupledZeroEta.data EndlessRoom.places
      CoupledZeroEta.zeroLevel) (a : Bool) :
    p' EndlessRoom.home a = CoupledZeroEta.policy EndlessRoom.home a :=
  (mem_levelFiber_iff (show CoupledZeroEta.policy ∈ LevelFiber CoupledZeroEta.data
    EndlessRoom.places CoupledZeroEta.zeroLevel from
      ⟨CoupledZeroEta.counts, CoupledZeroEta.coupled_zero⟩)).1 hp' EndlessRoom.home
    EndlessRoom.home_mem CoupledZeroEta.moves_home a

/-- The same fixed zero levels also support a different whole policy function: its value at the
non-move edge coordinate can be changed.  This does not contradict home-policy uniqueness, and
it is separate from the level non-uniqueness proved in `CoupledZeroEta`. -/
theorem zero_eta_unforced_edge_policy :
    ∃ p' ∈ LevelFiber CoupledZeroEta.data EndlessRoom.places CoupledZeroEta.zeroLevel,
      p' EndlessRoom.away true ≠ CoupledZeroEta.policy EndlessRoom.away true := by
  exact exists_mem_levelFiber_ne_of_unforced
    (show CoupledZeroEta.policy ∈ LevelFiber CoupledZeroEta.data EndlessRoom.places
      CoupledZeroEta.zeroLevel from ⟨CoupledZeroEta.counts, CoupledZeroEta.coupled_zero⟩)
    (Or.inr zero_eta_not_moves_away) true

/-- Two different zero-`η` level families have the same forced policy at every move.  Thus level
non-uniqueness need not produce policy non-uniqueness on the situations where policy is read. -/
theorem zero_eta_level_change_preserves_forced_policy :
    ∃ L L', Coupled CoupledZeroEta.data EndlessRoom.places
        CoupledZeroEta.policy CoupledZeroEta.counts L ∧
      Coupled CoupledZeroEta.data EndlessRoom.places
        CoupledZeroEta.policy CoupledZeroEta.counts L' ∧
      L EndlessRoom.home ≠ L' EndlessRoom.home ∧
      ∀ p ∈ LevelFiber CoupledZeroEta.data EndlessRoom.places L,
        ∀ p' ∈ LevelFiber CoupledZeroEta.data EndlessRoom.places L',
          ∀ s ∈ EndlessRoom.places, CoupledZeroEta.data.Moves s → ∀ a, p s a = p' s a := by
  obtain ⟨L, L', hL, hL', hne⟩ := CoupledZeroEta.zero_eta_levels_not_unique
  refine ⟨L, L', hL, hL', hne, ?_⟩
  intro p hp p' hp' s hs hm a
  rw [(mem_levelFiber_iff (show CoupledZeroEta.policy ∈ LevelFiber CoupledZeroEta.data
    EndlessRoom.places L from ⟨CoupledZeroEta.counts, hL⟩)).1 hp s hs hm a,
    (mem_levelFiber_iff (show CoupledZeroEta.policy ∈ LevelFiber CoupledZeroEta.data
      EndlessRoom.places L' from ⟨CoupledZeroEta.counts, hL'⟩)).1 hp' s hs hm a]

/-! ### The varying-power room: distinct policies have distinct home levels -/

open SafeAgents.OpenHier.VaryingPowerCounterexample
open SafeAgents.OpenHier.EndlessRoomDifferent

/-- The two explicit varying-power coupled solutions can be chosen with their canonical low-value
specifications.  Consequently their home levels, not only their home policies, are different. -/
theorem varying_policies_have_distinct_home_levels :
    ∃ p p' L L', Coupled data places p counts L ∧ Coupled data places p' counts L' ∧
      p home true ≠ p' home true ∧ L home ≠ L' home := by
  obtain ⟨L, hL, hlow⟩ :=
    SafeAgents.OpenHier.CoupledSteadyEquivalence.exists_coupled_of_steady_with_lowValues
      (N := data) (F := places) staysIn
      (by norm_num [data, metric, roomData]) first_steady
  obtain ⟨L', hL', hlow'⟩ :=
    SafeAgents.OpenHier.CoupledSteadyEquivalence.exists_coupled_of_steady_with_lowValues
      (N := data) (F := places) staysIn
      (by norm_num [data, metric, roomData]) second_steady
  refine ⟨policy (64 / 65) (1 / 65), policy (25 / 26) (1 / 26), L, L', hL, hL', ?_, ?_⟩
  · norm_num [policy]
  · intro h
    have hh : lowValues data.par.η L home = lowValues data.par.η L' home :=
      congrArg (SafeAgents.WholeLow.lowOf data.par.η) h
    rw [hlow home home_mem, hlow' home home_mem] at hh
    norm_num [home, vals] at hh

end SafeAgents.OpenHier.PolicyFiber
