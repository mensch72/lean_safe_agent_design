import Trial.AxiomPool.OthersJointProfile
import Trial.AxiomPool.OthersPathPotential
import Trial.AxiomPool.OthersRestrictedArena

/-!
# Fixed-strategy reachable domains for mean-payoff certificates

Graph reachability by arbitrary valid edges can be strictly larger than the
set of states that can occur when Max follows a fixed strategy.  This file
defines the latter domain, identifies it with `HistoryEnergy.ValidPath`, and
transports certificates on its `m8RestrictArena` restriction back to every
original play following the strategy.
-/

namespace SafeAgents.Others.FixedReachable

open Filter
open scoped Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.JointProfile
open SafeAgents.Others.PathPotential
open SafeAgents.Others.RestrictedArena

variable {S A : Type*}

/-- One valid edge compatible with the fixed Max function `σ`. -/
def FixedMaxEdge (G : Arena S A) (σ : S → A) (x y : S) : Prop :=
  ∃ a, G.valid x a ∧ (G.owner x = .max → a = σ x) ∧ G.step x a = y

/-- States reachable from `s` using only edges compatible with `σ` at Max
states.  At Min states every valid action remains allowed. -/
def FixedMaxReachable (G : Arena S A) (σ : S → A) (s t : S) : Prop :=
  Relation.ReflTransGen (FixedMaxEdge G σ) s t

/-- The initial state is fixed-strategy reachable from itself. -/
theorem fixedMaxReachable_refl (G : Arena S A) (σ : S → A) (s : S) :
    FixedMaxReachable G σ s s :=
  Relation.ReflTransGen.refl

/-- Append one compatible edge to a fixed-strategy reachability witness. -/
theorem FixedMaxReachable.tail {G : Arena S A} {σ : S → A} {s t u : S}
    (h : FixedMaxReachable G σ s t) {a : A} (ha : G.valid t a)
    (hσa : G.owner t = .max → a = σ t) (hstep : G.step t a = u) :
    FixedMaxReachable G σ s u :=
  Relation.ReflTransGen.tail h ⟨a, ha, hσa, hstep⟩

/-- A valid fixed-Max finite path gives fixed-strategy reachability of its
endpoint. -/
theorem fixedMaxReachable_of_validPath (G : Arena S A) (σ : S → A)
    {s : S} (l : List (S × A)) (hl : ValidPath G σ s l) :
    FixedMaxReachable G σ s (endState G s l) := by
  induction l generalizing s with
  | nil => exact fixedMaxReachable_refl G σ s
  | cons e l ih =>
      rcases e with ⟨x, a⟩
      rw [validPath_cons] at hl
      obtain ⟨rfl, ha, hσa, hl⟩ := hl
      rw [endState_cons]
      exact Relation.ReflTransGen.head ⟨a, ha, hσa, rfl⟩ (ih hl)

/-- Conversely, fixed-strategy reachability is witnessed by a valid finite
path. -/
theorem exists_validPath_of_fixedMaxReachable (G : Arena S A) (σ : S → A)
    {s t : S} (h : FixedMaxReachable G σ s t) :
    ∃ l : List (S × A), ValidPath G σ s l ∧ endState G s l = t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], validPath_nil G σ s, rfl⟩
  | head hxy hrest ih =>
      rename_i x y
      rcases hxy with ⟨a, ha, hσa, hstep⟩
      obtain ⟨l, hl, hend⟩ := ih
      refine ⟨(x, a) :: l, ?_, ?_⟩
      · rw [validPath_cons]
        refine ⟨rfl, ha, hσa, ?_⟩
        rwa [hstep]
      · simp only [endState_cons]
        rwa [hstep]

/-- The relation and finite-path formulations of fixed-strategy reachability
coincide. -/
theorem fixedMaxReachable_iff_validPath (G : Arena S A) (σ : S → A) {s t : S} :
    FixedMaxReachable G σ s t ↔
      ∃ l : List (S × A), ValidPath G σ s l ∧ endState G s l = t :=
  ⟨exists_validPath_of_fixedMaxReachable G σ,
    fun ⟨l, hl, hend⟩ => hend ▸ fixedMaxReachable_of_validPath G σ l hl⟩

/-- Every state has a valid compatible successor remaining in the domain. -/
theorem fixedMaxReachable_hasValid (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) : ∀ t, FixedMaxReachable G σ s t →
    ∃ a, G.valid t a ∧ FixedMaxReachable G σ s (G.step t a) := by
  intro t ht
  by_cases ho : G.owner t = .max
  · exact ⟨σ t, hσ t ho, ht.tail (hσ t ho) (fun _ => rfl) rfl⟩
  · obtain ⟨a, ha⟩ := G.exists_valid t
    refine ⟨a, ha, ht.tail ha ?_ rfl⟩
    intro hmax
    exact (ho hmax).elim

/-- The arena restricted to states reachable with `σ` fixed at Max states. -/
noncomputable def fixedMaxReachableArena (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) : Arena {t // FixedMaxReachable G σ s t} A :=
  m8RestrictArena G (FixedMaxReachable G σ s)
    (fixedMaxReachable_hasValid G σ hσ s)

/-- Every play following `σ` stays in the fixed-strategy reachable domain. -/
theorem fixedMaxReachable_state (G : Arena S A) {σ : S → A} {s : S}
    (p : Play G s) (hp : FollowsFixedMax G p σ) (n : ℕ) :
    FixedMaxReachable G σ s (p.state n) := by
  induction n with
  | zero =>
      rw [p.state_zero]
      exact fixedMaxReachable_refl G σ s
  | succ n ih =>
      rw [p.state_succ n]
      exact ih.tail (p.valid n) (hp n) rfl

/-- The restricted owner is the original owner. -/
@[simp] theorem fixedMaxReachableArena_owner (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) (t : {t // FixedMaxReachable G σ s t}) :
    (fixedMaxReachableArena G σ hσ s).owner t = G.owner t.1 := by
  classical
  rfl

/-- Validity in the fixed-strategy reachable restriction. -/
@[simp] theorem fixedMaxReachableArena_valid (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) (t : {t // FixedMaxReachable G σ s t}) (a : A) :
    (fixedMaxReachableArena G σ hσ s).valid t a ↔
      G.valid t.1 a ∧ FixedMaxReachable G σ s (G.step t.1 a) := by
  classical
  rfl

/-- Rewards are unchanged by the fixed-strategy reachable restriction. -/
@[simp] theorem fixedMaxReachableArena_reward (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) (t : {t // FixedMaxReachable G σ s t}) (a : A) :
    (fixedMaxReachableArena G σ hσ s).reward t a = G.reward t.1 a := by
  classical
  rfl

/-- On a valid restricted edge, the restricted successor is the original one. -/
theorem fixedMaxReachableArena_step_of_valid (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) {t : {t // FixedMaxReachable G σ s t}} {a : A}
    (ha : (fixedMaxReachableArena G σ hσ s).valid t a) :
    (fixedMaxReachableArena G σ hσ s).step t a = ⟨G.step t.1 a, ha.2⟩ := by
  classical
  exact m8RestrictArena_step_of_valid ha

/-- The original Max-valid function restricts to the fixed-strategy domain. -/
theorem maxValid_fixedMaxReachableArena (G : Arena S A) {σ : S → A}
    (hσ : MaxValid G σ) (s : S) :
    MaxValid (fixedMaxReachableArena G σ hσ s) (fun t => σ t.1) := by
  intro t ht
  have ha : G.valid t.1 (σ t.1) := hσ t.1 ht
  exact ⟨ha, t.2.tail ha (fun _ => rfl) rfl⟩

/-- The total Max strategy induced on the fixed-strategy reachable arena. -/
noncomputable def fixedMaxReachableMaxStrategy (G : Arena S A) {σ : S → A}
    (hσ : MaxValid G σ) (s : S) : Strategy (fixedMaxReachableArena G σ hσ s) :=
  maxStrategy (fixedMaxReachableArena G σ hσ s) (fun t => σ t.1)
    (maxValid_fixedMaxReachableArena G hσ s)

@[simp] theorem fixedMaxReachableMaxStrategy_choose_of_max (G : Arena S A)
    {σ : S → A} (hσ : MaxValid G σ) (s : S)
    {t : {t // FixedMaxReachable G σ s t}}
    (ht : (fixedMaxReachableArena G σ hσ s).owner t = .max) :
    (fixedMaxReachableMaxStrategy G hσ s).choose t = σ t.1 := by
  exact maxStrategy_choose_of_max (fixedMaxReachableArena G σ hσ s)
    (fun t => σ t.1) (maxValid_fixedMaxReachableArena G hσ s) ht

/-- An original play following `σ` also follows its restriction. -/
theorem followsMaxOn_fixedMaxReachableMaxStrategy (G : Arena S A) {σ : S → A}
    (hσ : MaxValid G σ) {s : S} (p : Play G s) (hp : FollowsFixedMax G p σ) :
    m8FollowsMaxOn p (fixedMaxReachable_state G p hp)
      (fixedMaxReachableMaxStrategy G hσ s) := by
  intro n hn
  have hn' : (fixedMaxReachableArena G σ hσ s).owner
      ⟨p.state n, fixedMaxReachable_state G p hp n⟩ = .max := hn
  change p.action n = (fixedMaxReachableMaxStrategy G hσ s).choose
    ⟨p.state n, fixedMaxReachable_state G p hp n⟩
  rw [fixedMaxReachableMaxStrategy_choose_of_max G hσ s hn']
  exact hp n hn

/-- A lower certificate on the fixed-strategy reachable arena gives the lower
Cesàro guarantee for every original history-dependent opposing play. -/
theorem liminf_cesaro_ge_of_fixedMaxReachable_maxCertificate
    [Fintype S] [Fintype A] (G : Arena S A) {σ : S → A} (hσ : MaxValid G σ)
    {s : S} {μ : ℝ} {V : {t // FixedMaxReachable G σ s t} → ℝ}
    (hV : MaxLowerCertificate (fixedMaxReachableArena G σ hσ s) μ V
      (fixedMaxReachableMaxStrategy G hσ s))
    (p : Play G s) (hp : FollowsFixedMax G p σ) :
    μ ≤ liminf (fun n => p.cesaro n) atTop := by
  classical
  exact liminf_cesaro_ge_of_restricted_maxCertificate
    (G := G) (D := FixedMaxReachable G σ s)
    (hD := fixedMaxReachable_hasValid G σ hσ s)
    (fixedMaxReachable_refl G σ s) p (fixedMaxReachable_state G p hp) hV
    (followsMaxOn_fixedMaxReachableMaxStrategy G hσ p hp)

/-- The same transport with the total `toMaxStrategy` follow hypothesis. -/
theorem liminf_cesaro_ge_of_fixedMaxReachable_maxCertificate_toMaxStrategy
    [Fintype S] [Fintype A] (G : Arena S A) {σ : S → A} (hσ : MaxValid G σ)
    {s : S} {μ : ℝ} {V : {t // FixedMaxReachable G σ s t} → ℝ}
    (hV : MaxLowerCertificate (fixedMaxReachableArena G σ hσ s) μ V
      (fixedMaxReachableMaxStrategy G hσ s))
    (p : Play G s) (hp : FollowsMax G p (toMaxStrategy G σ hσ)) :
    μ ≤ liminf (fun n => p.cesaro n) atTop := by
  apply liminf_cesaro_ge_of_fixedMaxReachable_maxCertificate G hσ hV p
  intro n hn
  have h := hp n hn
  rwa [choose_toMaxStrategy_of_max G σ hσ hn] at h

/-! ## Transport of shifted finite paths from the restriction -/

/-- Forget the subtype proof in one restricted edge. -/
def underlyingEdge {D : S → Prop} (e : {s // D s} × A) : S × A :=
  (e.1.1, e.2)

/-- Forget all subtype proofs in a restricted finite path. -/
def underlyingEdges {D : S → Prop} (l : List ({s // D s} × A)) : List (S × A) :=
  l.map underlyingEdge

/-- Validity transports from a restricted arena to an arena with the same
owners, valid edges and successor values. -/
theorem validPath_underlyingEdges_of_congr {D : S → Prop}
    (H : Arena {s // D s} A) (G : Arena S A) (σ : S → A)
    (howner : ∀ t, H.owner t = G.owner t.1)
    (hvalid : ∀ t a, H.valid t a → G.valid t.1 a)
    (hstep : ∀ t a, H.valid t a → (H.step t a).1 = G.step t.1 a)
    {t : {s // D s}} {l : List ({s // D s} × A)}
    (hl : ValidPath H (fun t => σ t.1) t l) :
    ValidPath G σ t.1 (underlyingEdges l) := by
  induction l generalizing t with
  | nil => exact validPath_nil G σ t.1
  | cons e l ih =>
      rcases e with ⟨u, a⟩
      rw [validPath_cons] at hl
      obtain ⟨rfl, ha, hσa, hl⟩ := hl
      simp only [underlyingEdges, List.map_cons, underlyingEdge]
      rw [validPath_cons]
      refine ⟨rfl, hvalid _ _ ha, ?_, ?_⟩
      · intro ho
        apply hσa
        rwa [howner]
      · have hi := ih hl
        have hs := hstep _ _ ha
        rwa [hs] at hi

/-- Endpoints transport from a restricted arena when successor values agree. -/
theorem endState_underlyingEdges_of_congr {D : S → Prop}
    (H : Arena {s // D s} A) (G : Arena S A) (σ : S → A)
    (hstep : ∀ t a, H.valid t a → (H.step t a).1 = G.step t.1 a)
    {t : {s // D s}} {l : List ({s // D s} × A)}
    (hl : ValidPath H (fun t => σ t.1) t l) :
    endState G t.1 (underlyingEdges l) = (endState H t l).1 := by
  induction l generalizing t with
  | nil => simp [underlyingEdges]
  | cons e l ih =>
      rcases e with ⟨u, a⟩
      rw [validPath_cons] at hl
      obtain ⟨rfl, ha, _hσa, hl⟩ := hl
      have hi := ih hl
      have hs := hstep _ _ ha
      simp only [underlyingEdges, List.map_cons, underlyingEdge, endState_cons]
      rw [← hs]
      exact hi

/-- Path weights transport when valid edges have the same rewards and
successor values. -/
theorem pathWeight_underlyingEdges_of_congr {D : S → Prop}
    (H : Arena {s // D s} A) (G : Arena S A) (σ : S → A)
    (hreward : ∀ t a, H.valid t a → H.reward t a = G.reward t.1 a)
    (hstep : ∀ t a, H.valid t a → (H.step t a).1 = G.step t.1 a)
    {t : {s // D s}} {l : List ({s // D s} × A)}
    (hl : ValidPath H (fun t => σ t.1) t l) :
    pathWeight G t.1 (underlyingEdges l) = pathWeight H t l := by
  induction l generalizing t with
  | nil => simp [underlyingEdges]
  | cons e l ih =>
      rcases e with ⟨u, a⟩
      rw [validPath_cons] at hl
      obtain ⟨rfl, ha, _hσa, hl⟩ := hl
      have hi := ih hl
      have hs := hstep _ _ ha
      have hr := hreward _ _ ha
      simp only [underlyingEdges, List.map_cons, underlyingEdge, pathWeight_cons]
      rw [← hr, ← hs]
      have h2 : pathWeight G (H.step u a).1 (List.map underlyingEdge l) =
          pathWeight H (H.step u a) l := hi
      rw [h2]

/-- Successor values agree between the shifted fixed-strategy restriction and
the shifted original arena. -/
theorem shiftFixedMaxReachable_step_val (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) (μ : ℝ)
    {t : {t // FixedMaxReachable G σ s t}} {a : A}
    (ha : (shiftArena (fixedMaxReachableArena G σ hσ s) μ).valid t a) :
    ((shiftArena (fixedMaxReachableArena G σ hσ s) μ).step t a).1 =
      (shiftArena G μ).step t.1 a := by
  classical
  exact congrArg Subtype.val (fixedMaxReachableArena_step_of_valid G σ hσ s ha)

/-- Rewards agree between the shifted fixed-strategy restriction and the
shifted original arena. -/
theorem shiftFixedMaxReachable_reward (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) (μ : ℝ)
    (t : {t // FixedMaxReachable G σ s t}) (a : A) :
    (shiftArena (fixedMaxReachableArena G σ hσ s) μ).reward t a =
      (shiftArena G μ).reward t.1 a := by
  rfl

/-- Validity of a shifted path in the fixed-strategy restriction transports to
the shifted original arena. -/
theorem validPath_shiftFixedMaxReachableArena (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) (μ : ℝ)
    {t : {t // FixedMaxReachable G σ s t}} {l : List ({t // FixedMaxReachable G σ s t} × A)}
    (hl : ValidPath (shiftArena (fixedMaxReachableArena G σ hσ s) μ)
      (fun t => σ t.1) t l) :
    ValidPath (shiftArena G μ) σ t.1 (underlyingEdges l) := by
  refine validPath_underlyingEdges_of_congr
    (shiftArena (fixedMaxReachableArena G σ hσ s) μ) (shiftArena G μ) σ
    (fun _ => rfl) (fun _ _ ha => ha.1)
    (fun _ _ ha => shiftFixedMaxReachable_step_val G σ hσ s μ ha) hl

/-- Endpoints of shifted restricted paths transport to the original arena. -/
theorem endState_shiftFixedMaxReachableArena (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) (μ : ℝ)
    {t : {t // FixedMaxReachable G σ s t}} {l : List ({t // FixedMaxReachable G σ s t} × A)}
    (hl : ValidPath (shiftArena (fixedMaxReachableArena G σ hσ s) μ)
      (fun t => σ t.1) t l) :
    endState (shiftArena G μ) t.1 (underlyingEdges l) =
      (endState (shiftArena (fixedMaxReachableArena G σ hσ s) μ) t l).1 := by
  exact endState_underlyingEdges_of_congr
    (shiftArena (fixedMaxReachableArena G σ hσ s) μ) (shiftArena G μ) σ
    (fun _ _ ha => shiftFixedMaxReachable_step_val G σ hσ s μ ha) hl

/-- Weights of shifted restricted paths transport to the original arena. -/
theorem pathWeight_shiftFixedMaxReachableArena (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) (s : S) (μ : ℝ)
    {t : {t // FixedMaxReachable G σ s t}} {l : List ({t // FixedMaxReachable G σ s t} × A)}
    (hl : ValidPath (shiftArena (fixedMaxReachableArena G σ hσ s) μ)
      (fun t => σ t.1) t l) :
    pathWeight (shiftArena G μ) t.1 (underlyingEdges l) =
      pathWeight (shiftArena (fixedMaxReachableArena G σ hσ s) μ) t l := by
  exact pathWeight_underlyingEdges_of_congr
    (shiftArena (fixedMaxReachableArena G σ hσ s) μ) (shiftArena G μ) σ
    (fun _ _ _ => shiftFixedMaxReachable_reward G σ hσ s μ _ _)
    (fun _ _ ha => shiftFixedMaxReachable_step_val G σ hσ s μ ha) hl

end SafeAgents.Others.FixedReachable
