import Trial.AxiomPool.OthersUniformPotential

/-!
# State-dependent one-sided potentials on finite mean-payoff arenas

The reward shift in this file subtracts the value at the *source* of each
edge.  Uniform memoryless optimality bounds every state value on a simple
compatible cycle by that cycle's raw mean: the same recorded memoryless
response realizes the cycle from each of its states.  Summing these bounds
shows that all compatible closed walks have nonnegative shifted weight.
The usual finite-path infimum then gives a value-tight Max certificate.
The Min certificate follows in the negated, owner-swapped arena.
-/

namespace SafeAgents.Others.ValueTightGlobal

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.HistoryOptimality
open SafeAgents.Others.ClosedWalkOptimality
open SafeAgents.Others.PathPotential
open SafeAgents.Others.UniformPotential

variable {S A : Type*}

/-- Subtract a state-dependent value from the reward at each edge source. -/
def stateShiftArena (G : Arena S A) (v : S → ℝ) : Arena S A where
  owner := G.owner
  valid := G.valid
  step := G.step
  reward s a := G.reward s a - v s
  exists_valid := G.exists_valid

@[simp] theorem stateShiftArena_owner (G : Arena S A) (v : S → ℝ) (s : S) :
    (stateShiftArena G v).owner s = G.owner s := rfl

@[simp] theorem stateShiftArena_valid (G : Arena S A) (v : S → ℝ) (s : S) (a : A) :
    (stateShiftArena G v).valid s a = G.valid s a := rfl

@[simp] theorem stateShiftArena_step (G : Arena S A) (v : S → ℝ) (s : S) (a : A) :
    (stateShiftArena G v).step s a = G.step s a := rfl

@[simp] theorem stateShiftArena_reward (G : Arena S A) (v : S → ℝ) (s : S) (a : A) :
    (stateShiftArena G v).reward s a = G.reward s a - v s := rfl

@[simp] theorem validPath_stateShiftArena (G : Arena S A) (v : S → ℝ)
    (σ : S → A) (s : S) (l : List (S × A)) :
    ValidPath (stateShiftArena G v) σ s l ↔ ValidPath G σ s l := by
  induction l generalizing s with
  | nil => simp [ValidPath]
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [validPath_cons]
      rw [ih]
      simp only [stateShiftArena]

@[simp] theorem endState_stateShiftArena (G : Arena S A) (v : S → ℝ)
    (s : S) (l : List (S × A)) :
    endState (stateShiftArena G v) s l = endState G s l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [endState_cons]
      rw [ih]
      simp only [stateShiftArena]

/-- On a valid path, the shifted weight is the raw weight minus the sum of
the values at the recorded edge sources. -/
theorem pathWeight_stateShiftArena (G : Arena S A) (v : S → ℝ) (σ : S → A)
    {s : S} {l : List (S × A)} (hl : ValidPath G σ s l) :
    pathWeight (stateShiftArena G v) s l =
      pathWeight G s l - (l.map (fun e => v e.1)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      rw [validPath_cons] at hl
      obtain ⟨rfl, _ha, _hσ, hl⟩ := hl
      simp only [pathWeight_cons, List.map_cons, List.sum_cons,
        stateShiftArena_reward, stateShiftArena_step]
      rw [ih hl]
      ring

private lemma list_sum_le_length_mul {α : Type*} (f : α → ℝ) (m : ℝ) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ m) →
      (l.map f).sum ≤ (l.length : ℝ) * m
  | [], _ => by simp
  | a :: l, h => by
      have ha : f a ≤ m := h a (by simp)
      have htail : ∀ x ∈ l, f x ≤ m := by
        intro x hx
        exact h x (by simp [hx])
      have ih := list_sum_le_length_mul f m l htail
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      linarith

/-- A simple compatible closed walk has nonnegative state-shifted weight.
The same memoryless response recorded on the walk realizes its raw cycle mean
from every edge-source state, so uniform lower bounds apply at every state. -/
theorem nonneg_pathWeight_stateShiftArena_of_simple_closed
    [Fintype S] [Fintype A] (G : Arena S A) (v : S → ℝ) (σ : S → A)
    (hlower : ∀ x τ, MinValid G τ → v x ≤ profileValue G σ τ x)
    {t : S} {c : List (S × A)} (hc : ValidPath G σ t c)
    (hclosed : endState G t c = t) (hcne : c ≠ [])
    (hnodup : (c.map Prod.fst).Nodup) :
    0 ≤ pathWeight (stateShiftArena G v) t c := by
  classical
  have hcposNat : 0 < c.length := List.length_pos_iff.mpr hcne
  have hcpos : (0 : ℝ) < (c.length : ℝ) := by exact_mod_cast hcposNat
  let τ : S → A := m8ListAction G c
  have hτc : ∀ {y : S} {a : A}, (y, a) ∈ c → τ y = a := by
    intro y a hy
    exact m8ListAction_eq_of_mem hnodup hy
  have hτvalid : MinValid G τ := by
    intro y _hy
    exact m8ListAction_valid_of_validPath G σ hc y
  have hbound : ∀ x ∈ c.map Prod.fst,
      v x ≤ pathWeight G t c / (c.length : ℝ) := by
    intro x hx
    obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hx
    have hkc : k < c.length := by simpa using hk
    have hget := validPath_get G σ hc hkc
    simp only [List.getElem_map] at hkEq
    have hstart : endState G t (c.take k) = x := hget.1.symm.trans hkEq
    let d := c.rotate k
    obtain ⟨hdvalid, hdclosed, hdweight⟩ :=
      validPath_rotate_closed G σ hc hclosed hkc.le
    rw [hstart] at hdvalid hdclosed hdweight
    have hdne : d ≠ [] := by
      rw [← List.length_pos_iff,
        show d.length = c.length from List.length_rotate c k,
        List.length_pos_iff]
      exact hcne
    have hdpos : 0 < d.length := List.length_pos_iff.mpr hdne
    have hτd : ∀ {y : S} {a : A}, (y, a) ∈ d → τ y = a := by
      intro y a hy
      apply hτc
      exact List.mem_rotate.mp hy
    have hplay : play G σ τ x d.length = x := by
      have h := m8play_eq_endState_take_of_validPath G σ τ hdvalid hτd
        (k := d.length) (le_refl _)
      rw [List.take_length] at h
      exact h.trans hdclosed
    have heq : (step G σ τ)^[0] x = (step G σ τ)^[d.length] x := by
      change x = play G σ τ x d.length
      exact hplay.symm
    have hcycle := m8cycleWeight_zero_eq_pathWeight G σ τ hdvalid hτd
    have hvalue : profileValue G σ τ x = pathWeight G t c / (c.length : ℝ) := by
      rw [profileValue_eq_cycleWeight_of_repeat G σ τ x hdpos heq]
      simp only [Nat.sub_zero]
      rw [hcycle, hdweight,
        show d.length = c.length from List.length_rotate c k]
    have hxbound := hlower x τ hτvalid
    rwa [hvalue] at hxbound
  have hsum : (c.map (fun e => v e.1)).sum ≤
      (c.length : ℝ) * (pathWeight G t c / (c.length : ℝ)) := by
    apply list_sum_le_length_mul
    intro e he
    apply hbound e.1
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  have hraw : (c.length : ℝ) * (pathWeight G t c / (c.length : ℝ)) =
      pathWeight G t c := by
    field_simp
  rw [pathWeight_stateShiftArena G v σ hc]
  linarith

/-- Uniform profile lower bounds rule out every negative reachable closed
walk for the state-dependent reward shift. -/
theorem allReachableClosedWalksNonNeg_stateShiftArena
    [Fintype S] [Fintype A] (G : Arena S A) (v : S → ℝ) (σ : S → A)
    (hlower : ∀ x τ, MinValid G τ → v x ≤ profileValue G σ τ x) :
    ∀ s, AllReachableClosedWalksNonNeg (stateShiftArena G v) σ s := by
  intro s t c hc
  by_contra hnonpos
  have hneg : pathWeight (stateShiftArena G v) t c < 0 := lt_of_not_ge hnonpos
  obtain ⟨u, d, ⟨⟨p, hp, hpend, hd, hdne, hdclosed⟩, hnodup, hdneg⟩⟩ :=
    exists_simpleNegativeReachableClosedWalk (stateShiftArena G v) σ hc hneg
  have hdG : ValidPath G σ u d := (validPath_stateShiftArena G v σ u d).mp hd
  have hdclosedG : endState G u d = u := by
    rw [← endState_stateShiftArena G v u d]
    exact hdclosed
  have hnonneg := nonneg_pathWeight_stateShiftArena_of_simple_closed
    G v σ hlower hdG hdclosedG hdne hnodup
  exact (not_le_of_gt hdneg) hnonneg

end SafeAgents.Others.ValueTightGlobal


namespace SafeAgents.Others.ValueTightGlobal

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.PathPotential

variable {S A : Type*}

/-- A one-sided lower certificate with an arbitrary state-dependent mean. -/
def StateMaxLowerCertificate (G : Arena S A) (v : S → ℝ) (V : S → ℝ)
    (σ : Strategy G) : Prop :=
  (∀ s, G.owner s = .max →
    v s + V s - V (G.step s (σ.choose s)) ≤ G.reward s (σ.choose s)) ∧
  (∀ s a, G.owner s = .min → G.valid s a →
    v s + V s - V (G.step s a) ≤ G.reward s a)

/-- A one-sided upper certificate with an arbitrary state-dependent mean. -/
def StateMinUpperCertificate (G : Arena S A) (v : S → ℝ) (W : S → ℝ)
    (τ : Strategy G) : Prop :=
  (∀ s, G.owner s = .min →
    G.reward s (τ.choose s) ≤ v s + W s - W (G.step s (τ.choose s))) ∧
  (∀ s a, G.owner s = .max → G.valid s a →
    G.reward s a ≤ v s + W s - W (G.step s a))

/-- The proposed value-tight Max lower certificate. -/
def ValueTightMaxCertificate [Fintype S] [Fintype A] (G : Arena S A)
    (V : S → ℝ) (σ : Strategy G) : Prop :=
  StateMaxLowerCertificate G (maxMinValue G) V σ

/-- The proposed value-tight Min upper certificate. -/
def ValueTightMinCertificate [Fintype S] [Fintype A] (G : Arena S A)
    (W : S → ℝ) (τ : Strategy G) : Prop :=
  StateMinUpperCertificate G (maxMinValue G) W τ

/-- The infimum of all state-shifted finite-path totals compatible with `σ`
at Max states. -/
noncomputable def valueLowerPotential (G : Arena S A) (v : S → ℝ)
    (σ : S → A) (s : S) : ℝ :=
  sInf (pathValues (stateShiftArena G v) σ s)

theorem valueLowerPotential_le_pathWeight (G : Arena S A) (v : S → ℝ)
    (σ : S → A) {s : S}
    (hb : BddBelow (pathValues (stateShiftArena G v) σ s))
    {l : List (S × A)} (hl : ValidPath (stateShiftArena G v) σ s l) :
    valueLowerPotential G v σ s ≤ pathWeight (stateShiftArena G v) s l := by
  exact csInf_le hb ⟨l, hl, rfl⟩

theorem le_valueLowerPotential (G : Arena S A) (v : S → ℝ) (σ : S → A)
    {s : S} {x : ℝ}
    (hx : ∀ y ∈ pathValues (stateShiftArena G v) σ s, x ≤ y) :
    x ≤ valueLowerPotential G v σ s := by
  exact le_csInf (pathValues_nonempty _ _ _) hx

/-- Prepending a compatible edge preserves validity in the state-shifted arena. -/
theorem validPath_stateShiftArena_cons_compatible (G : Arena S A) (v : S → ℝ)
    (σ : S → A) {s : S} {a : A} (ha : G.valid s a)
    (hσa : G.owner s = .max → a = σ s) {l : List (S × A)}
    (hl : ValidPath (stateShiftArena G v) σ (G.step s a) l) :
    ValidPath (stateShiftArena G v) σ s ((s, a) :: l) := by
  rw [validPath_cons]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · exact ha
  · intro h
    apply hσa
    simpa only [stateShiftArena_owner] using h
  · simpa only [stateShiftArena_step] using hl

/-- One compatible edge satisfies the value-tight Bellman inequality. -/
theorem valueLowerPotential_edge (G : Arena S A) (v : S → ℝ) (σ : S → A)
    (hb : ∀ s, BddBelow (pathValues (stateShiftArena G v) σ s))
    {s : S} {a : A} (ha : G.valid s a)
    (hσa : G.owner s = .max → a = σ s) :
    v s + valueLowerPotential G v σ s -
        valueLowerPotential G v σ (G.step s a) ≤ G.reward s a := by
  have hlow : valueLowerPotential G v σ s - (G.reward s a - v s) ≤
      valueLowerPotential G v σ (G.step s a) := by
    apply le_valueLowerPotential
    intro y hy
    obtain ⟨l, hl, rfl⟩ := hy
    have hle := valueLowerPotential_le_pathWeight G v σ (hb s)
      (validPath_stateShiftArena_cons_compatible G v σ ha hσa hl)
    rw [pathWeight_cons] at hle
    change valueLowerPotential G v σ s ≤
      (G.reward s a - v s) + pathWeight (stateShiftArena G v) (G.step s a) l at hle
    linarith
  linarith

/-- Nonnegative state-shifted closed walks give a global value-tight Max
lower certificate with the explicit infimum path potential. -/
theorem stateMaxLowerCertificate_of_closedWalks [Fintype S] [Fintype A]
    (G : Arena S A) (v : S → ℝ) (σ : S → A) (hσ : MaxValid G σ)
    (hc : ∀ s, AllReachableClosedWalksNonNeg (stateShiftArena G v) σ s) :
    StateMaxLowerCertificate G v (valueLowerPotential G v σ)
      (maxStrategy G σ hσ) := by
  have hb : ∀ s, BddBelow (pathValues (stateShiftArena G v) σ s) :=
    bddBelow_pathValues_of_closedWalks (stateShiftArena G v) σ hc
  constructor
  · intro s hs
    rw [maxStrategy_choose_of_max G σ hσ hs]
    exact valueLowerPotential_edge G v σ hb (hσ s hs) (fun _ => rfl)
  · intro s a hs ha
    apply valueLowerPotential_edge G v σ hb ha
    intro hmax
    simp [hs] at hmax

/-- A uniform memoryless lower bound at every start state gives the explicit
state-dependent Max lower certificate. -/
theorem stateMaxLowerCertificate_of_uniform_lower [Fintype S] [Fintype A]
    (G : Arena S A) (v : S → ℝ) (σ : S → A) (hσ : MaxValid G σ)
    (hlower : ∀ x τ, MinValid G τ → v x ≤ profileValue G σ τ x) :
    StateMaxLowerCertificate G v (valueLowerPotential G v σ)
      (maxStrategy G σ hσ) :=
  stateMaxLowerCertificate_of_closedWalks G v σ hσ
    (allReachableClosedWalksNonNeg_stateShiftArena G v σ hlower)

end SafeAgents.Others.ValueTightGlobal


namespace SafeAgents.Others.ValueTightGlobal

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.PathPotential
open SafeAgents.Others.UniformPotential

variable {S A : Type*}

/-- Transport a total strategy from the negated, owner-swapped arena. -/
def negSwapStrategy (G : Arena S A)
    (σ : Strategy (negArena (swapArena G))) : Strategy G where
  choose := σ.choose
  valid := σ.valid

/-- A state-dependent Max lower certificate in the negated, owner-swapped
arena becomes a Min upper certificate after negating the potential. -/
theorem stateMinUpperCertificate_of_negSwap_maxLower (G : Arena S A)
    (v : S → ℝ) (V : S → ℝ) (σ : Strategy (negArena (swapArena G)))
    (h : StateMaxLowerCertificate (negArena (swapArena G)) (fun s => -v s) V σ) :
    StateMinUpperCertificate G v (fun s => -V s) (negSwapStrategy G σ) := by
  constructor
  · intro s hs
    have hs' : (negArena (swapArena G)).owner s = .max := by
      cases ho : G.owner s <;> simp [negArena, swapArena, ho] at hs ⊢
    have hh := h.1 s hs'
    change G.reward s (σ.choose s) ≤
      v s + (-V s) - -V (G.step s (σ.choose s))
    simp only [negArena_step, negArena_reward, swapArena_step, swapArena_reward] at hh
    linarith
  · intro s a hs ha
    have hs' : (negArena (swapArena G)).owner s = .min := by
      cases ho : G.owner s <;> simp [negArena, swapArena, ho] at hs ⊢
    have hh := h.2 s a hs' ha
    change G.reward s a ≤ v s + (-V s) - -V (G.step s a)
    simp only [negArena_step, negArena_reward, swapArena_step, swapArena_reward] at hh
    linarith

/-- The explicit Min potential: minus the dual Max infimum path potential. -/
noncomputable def valueUpperPotential (G : Arena S A) (v : S → ℝ)
    (τ : S → A) (s : S) : ℝ :=
  -valueLowerPotential (negArena (swapArena G)) (fun x => -v x) τ s

/-- The explicit total Min strategy induced by the dual Max construction. -/
noncomputable def valueMinStrategy [Fintype S] [Fintype A] (G : Arena S A)
    (τ : S → A) (hτ : MinValid G τ) : Strategy G :=
  negSwapStrategy G (maxStrategy (negArena (swapArena G)) τ
    ((maxValid_negSwap_iff G τ).mpr hτ))

/-- A uniform memoryless upper bound at every start state gives the explicit
state-dependent Min upper certificate, by dualizing the Max construction. -/
theorem stateMinUpperCertificate_of_uniform_upper [Fintype S] [Fintype A]
    (G : Arena S A) (v : S → ℝ) (τ : S → A) (hτ : MinValid G τ)
    (hupper : ∀ x σ, MaxValid G σ → profileValue G σ τ x ≤ v x) :
    StateMinUpperCertificate G v (valueUpperPotential G v τ)
      (valueMinStrategy G τ hτ) := by
  have hτD : MaxValid (negArena (swapArena G)) τ :=
    (maxValid_negSwap_iff G τ).mpr hτ
  have hlowerD : ∀ x σ, MinValid (negArena (swapArena G)) σ →
      -v x ≤ profileValue (negArena (swapArena G)) τ σ x := by
    intro x σ hσ
    have hσG : MaxValid G σ := (minValid_negSwap_iff G σ).mp hσ
    have h := hupper x σ hσG
    rw [profileValue_negSwap G τ σ x]
    linarith
  have hcertD := stateMaxLowerCertificate_of_uniform_lower
    (negArena (swapArena G)) (fun x => -v x) τ hτD hlowerD
  unfold valueUpperPotential valueMinStrategy
  exact (stateMinUpperCertificate_of_negSwap_maxLower G v
    (valueLowerPotential (negArena (swapArena G)) (fun x => -v x) τ)
    (maxStrategy (negArena (swapArena G)) τ hτD) hcertD)

/-- Every finite arena admits the explicit value-tight global Max lower
certificate and Min upper certificate, built from one uniform optimal pair. -/
theorem exists_valueTight_global_certificates [Fintype S] [Fintype A]
    (G : Arena S A) :
    ∃ V W : S → ℝ, ∃ σ τ : Strategy G,
      ValueTightMaxCertificate G V σ ∧ ValueTightMinCertificate G W τ := by
  obtain ⟨σ, τ, hσ, hτ, hopt⟩ := exists_uniformMemorylessOptimal G
  refine ⟨valueLowerPotential G (maxMinValue G) σ,
    valueUpperPotential G (maxMinValue G) τ,
    maxStrategy G σ hσ, valueMinStrategy G τ hτ, ?_, ?_⟩
  · exact stateMaxLowerCertificate_of_uniform_lower G (maxMinValue G) σ hσ
      (fun x τ' hτ' => (hopt x).1 τ' hτ')
  · exact stateMinUpperCertificate_of_uniform_upper G (maxMinValue G) τ hτ
      (fun x σ' hσ' => (hopt x).2 σ' hσ')

/-- Separate Max-side existence, with the same explicit potential. -/
theorem exists_valueTightMaxCertificate [Fintype S] [Fintype A]
    (G : Arena S A) :
    ∃ V : S → ℝ, ∃ σ : Strategy G, ValueTightMaxCertificate G V σ := by
  obtain ⟨V, _W, σ, _τ, hσ, _hτ⟩ := exists_valueTight_global_certificates G
  exact ⟨V, σ, hσ⟩

/-- Separate Min-side existence, with the same explicit potential. -/
theorem exists_valueTightMinCertificate [Fintype S] [Fintype A]
    (G : Arena S A) :
    ∃ W : S → ℝ, ∃ τ : Strategy G, ValueTightMinCertificate G W τ := by
  obtain ⟨_V, W, _σ, τ, _hσ, hτ⟩ := exists_valueTight_global_certificates G
  exact ⟨W, τ, hτ⟩

end SafeAgents.Others.ValueTightGlobal


namespace SafeAgents.Others.ValueTightGlobal

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff

variable {S A : Type*}

/-- One edge of a play following a state-dependent Max certificate. -/
theorem edge_lower_of_stateMaxCertificate {G : Arena S A} {s : S}
    (p : Play G s) {v V : S → ℝ} {σ : Strategy G}
    (hV : StateMaxLowerCertificate G v V σ) (hp : FollowsMax G p σ) (n : ℕ) :
    v (p.state n) + V (p.state n) - V (p.state (n + 1)) ≤ p.rewardAt n := by
  simp only [Play.rewardAt]
  rw [p.state_succ n]
  cases howner : G.owner (p.state n) with
  | max =>
      rw [hp n howner]
      exact hV.1 _ howner
  | min =>
      exact hV.2 _ _ howner (p.valid n)

/-- One edge of a play following a state-dependent Min certificate. -/
theorem edge_upper_of_stateMinCertificate {G : Arena S A} {s : S}
    (p : Play G s) {v W : S → ℝ} {τ : Strategy G}
    (hV : StateMinUpperCertificate G v W τ) (hp : FollowsMin G p τ) (n : ℕ) :
    p.rewardAt n ≤ v (p.state n) + W (p.state n) - W (p.state (n + 1)) := by
  simp only [Play.rewardAt]
  rw [p.state_succ n]
  cases howner : G.owner (p.state n) with
  | max =>
      exact hV.2 _ _ howner (p.valid n)
  | min =>
      rw [hp n howner]
      exact hV.1 _ howner

/-- Finite-horizon telescoping for a state-dependent Max lower certificate.
The state values remain inside the sum; they cannot in general be replaced by
the initial state's value without a separate monotonicity argument. -/
theorem rewardSum_lower_of_stateMaxCertificate {G : Arena S A} {s : S}
    (p : Play G s) {v V : S → ℝ} {σ : Strategy G}
    (hV : StateMaxLowerCertificate G v V σ) (hp : FollowsMax G p σ) (n : ℕ) :
    (∑ k ∈ range n, v (p.state k)) + V s - V (p.state n) ≤ p.rewardSum n := by
  induction n with
  | zero => simp [p.state_zero]
  | succ n ih =>
      rw [p.rewardSum_succ, Finset.sum_range_succ]
      have h := edge_lower_of_stateMaxCertificate p hV hp n
      linarith

/-- Finite-horizon telescoping for a state-dependent Min upper certificate. -/
theorem rewardSum_upper_of_stateMinCertificate {G : Arena S A} {s : S}
    (p : Play G s) {v W : S → ℝ} {τ : Strategy G}
    (hV : StateMinUpperCertificate G v W τ) (hp : FollowsMin G p τ) (n : ℕ) :
    p.rewardSum n ≤ (∑ k ∈ range n, v (p.state k)) + W s - W (p.state n) := by
  induction n with
  | zero => simp [p.state_zero]
  | succ n ih =>
      rw [p.rewardSum_succ, Finset.sum_range_succ]
      have h := edge_upper_of_stateMinCertificate p hV hp n
      linarith

/-- The value-tight Max certificate gives the corresponding finite-horizon
lower bound with `maxMinValue` evaluated along the play. -/
theorem rewardSum_lower_of_valueTightMaxCertificate [Fintype S] [Fintype A]
    {G : Arena S A} {s : S} (p : Play G s) {V : S → ℝ} {σ : Strategy G}
    (hV : ValueTightMaxCertificate G V σ) (hp : FollowsMax G p σ) (n : ℕ) :
    (∑ k ∈ range n, maxMinValue G (p.state k)) + V s - V (p.state n) ≤
      p.rewardSum n :=
  rewardSum_lower_of_stateMaxCertificate p hV hp n

/-- The value-tight Min certificate gives the corresponding finite-horizon
upper bound with `maxMinValue` evaluated along the play. -/
theorem rewardSum_upper_of_valueTightMinCertificate [Fintype S] [Fintype A]
    {G : Arena S A} {s : S} (p : Play G s) {W : S → ℝ} {τ : Strategy G}
    (hV : ValueTightMinCertificate G W τ) (hp : FollowsMin G p τ) (n : ℕ) :
    p.rewardSum n ≤ (∑ k ∈ range n, maxMinValue G (p.state k)) +
      W s - W (p.state n) :=
  rewardSum_upper_of_stateMinCertificate p hV hp n

end SafeAgents.Others.ValueTightGlobal
