import Trial.AxiomPool.OthersMeanPayoffDeterminacy
import Trial.AxiomPool.OthersTwoStateGeneral

/-!
# Domain audit and arbitrary-play corollaries for mean-payoff certificates

This file proves two independent additions to the mean-payoff API:

* matching one-sided certificates force both Cesàro limits of **every** play
  following both strategies, not just of the generated profile play;
* a strongly connected finite arena (whose whole state space is reachable from
  either state) can have different `maxMinValue`s at different starts. Thus an
  SCC or a reachable set is not, without an additional constant-value
  hypothesis, a valid domain for one common potential mean.
-/

namespace SafeAgents.Others.PotentialDomainAudit

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.TwoStateGeneral

variable {S A : Type*}

/-! ## The both-strategies corollary for an arbitrary valid play -/

/-- Matching lower and upper certificates determine both Cesàro limits of any
valid play following both certified strategies. The opposing actions need not
be memoryless; here both components are followed simultaneously. -/
theorem liminf_eq_and_limsup_eq_of_certificates [Fintype S] [Fintype A]
    {G : Arena S A} {s : S} {μ : ℝ} {V W : S → ℝ} {σ τ : Strategy G}
    (hσ : MaxLowerCertificate G μ V σ) (hτ : MinUpperCertificate G μ W τ)
    (p : Play G s) (hpσ : FollowsMax G p σ) (hpτ : FollowsMin G p τ) :
    liminf (fun n => p.cesaro n) atTop = μ ∧
      limsup (fun n => p.cesaro n) atTop = μ := by
  have hlow := liminf_cesaro_ge_of_maxCertificate p hσ hpσ
  have hupp := limsup_cesaro_le_of_minCertificate p hτ hpτ
  obtain ⟨C, hC⟩ := exists_abs_cesaro_le G p
  have hle : liminf (fun n => p.cesaro n) atTop ≤
      limsup (fun n => p.cesaro n) atTop := by
    apply Filter.liminf_le_limsup
    · refine Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x1 ≤ x2) ⟨C, ?_⟩
      intro n
      exact (abs_le.mp (hC n)).2
    · refine Filter.isBoundedUnder_of (r := fun x1 x2 : ℝ => x2 ≤ x1) ⟨-C, ?_⟩
      intro n
      exact (abs_le.mp (hC n)).1
  exact ⟨le_antisymm (hle.trans hupp) hlow, le_antisymm hupp (hlow.trans hle)⟩

/-- Specialization of the arbitrary-play corollary to the finite max-min value
at the initial state. -/
theorem liminf_eq_maxMinValue_and_limsup_eq_maxMinValue_of_certificates
    [Fintype S] [Fintype A] {G : Arena S A} {s : S} {V W : S → ℝ} {σ τ : Strategy G}
    (hσ : MaxLowerCertificate G (maxMinValue G s) V σ)
    (hτ : MinUpperCertificate G (maxMinValue G s) W τ)
    (p : Play G s) (hpσ : FollowsMax G p σ) (hpτ : FollowsMin G p τ) :
    liminf (fun n => p.cesaro n) atTop = maxMinValue G s ∧
      limsup (fun n => p.cesaro n) atTop = maxMinValue G s :=
  liminf_eq_and_limsup_eq_of_certificates hσ hτ p hpσ hpτ

/-! ## A strongly connected arena with start-dependent values -/

/-- A valid one-edge transition relation on an arena. -/
def m8ValidEdge (G : Arena S A) (s t : S) : Prop :=
  ∃ a, G.valid s a ∧ G.step s a = t

/-- Strong connectivity of the valid-edge graph, using reflexive-transitive
closure so that paths may have any finite length. -/
def m8StronglyConnected (G : Arena S A) : Prop :=
  ∀ s t, Relation.ReflTransGen (m8ValidEdge G) s t

/-- Two states, all actions valid. Max owns `false`, Min owns `true`, and the
action is also the successor state. Only Max's `false → false` edge has reward
`1`; every other edge has reward `0`. The two cross edges make the graph
strongly connected. -/
def m8SCCArena : Arena Bool Bool where
  owner := fun s => match s with
    | false => .max
    | true => .min
  valid := fun _ _ => True
  step := fun _ a => a
  reward := fun s a => match s, a with
    | false, false => 1
    | _, _ => 0
  exists_valid := fun _ => ⟨false, trivial⟩

/-- Max stays at `false`; this is relevant only at Max-owned states. -/
def m8SCCMax : Bool → Bool := fun _ => false

/-- Min stays at `true`; this is relevant only at Min-owned states. -/
def m8SCCMin : Bool → Bool := fun _ => true

theorem m8SCCArena_owner_false : m8SCCArena.owner false = .max := rfl

theorem m8SCCArena_owner_true : m8SCCArena.owner true = .min := rfl

theorem m8SCCMax_mem : m8SCCMax ∈ maxStrategies m8SCCArena := by
  rw [mem_maxStrategies]
  intro s _hs
  cases s <;> simp [m8SCCMax, m8SCCArena]

theorem m8SCCMin_mem : m8SCCMin ∈ minStrategies m8SCCArena := by
  rw [mem_minStrategies]
  intro s _hs
  cases s <;> simp [m8SCCMin, m8SCCArena]

/-- The valid-edge graph of `m8SCCArena` is strongly connected. -/
theorem m8SCCArena_stronglyConnected : m8StronglyConnected m8SCCArena := by
  intro s t
  cases s <;> cases t
  · exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    exact ⟨true, by simp [m8SCCArena], by simp [m8SCCArena]⟩
  · apply Relation.ReflTransGen.single
    exact ⟨false, by simp [m8SCCArena], by simp [m8SCCArena]⟩
  · exact Relation.ReflTransGen.refl

/-- In particular, every state is reachable from `false` (and dually from
`true`) in this example. -/
theorem m8SCCArena_reachable_from_false (t : Bool) :
    Relation.ReflTransGen (m8ValidEdge m8SCCArena) false t :=
  m8SCCArena_stronglyConnected false t

/-- From `false`, Max's staying strategy earns reward `1` forever against every
memoryless Min response. -/
theorem m8SCC_profileValue_max_false (τ : Bool → Bool)
    (_hτ : τ ∈ minStrategies m8SCCArena) :
    profileValue m8SCCArena m8SCCMax τ false = 1 := by
  rw [profileValue_eq_cycleMeanOf (G := m8SCCArena)
    m8SCCArena_owner_false m8SCCArena_owner_true]
  cases h : τ true <;>
    norm_num [cycleMeanOf, m8SCCArena, m8SCCMax, h]

/-- From `false`, Min's staying strategy holds every memoryless Max strategy to
at most `1`. -/
theorem m8SCC_profileValue_min_false_le (σ : Bool → Bool)
    (_hσ : σ ∈ maxStrategies m8SCCArena) :
    profileValue m8SCCArena σ m8SCCMin false ≤ 1 := by
  rw [profileValue_eq_cycleMeanOf (G := m8SCCArena)
    m8SCCArena_owner_false m8SCCArena_owner_true]
  cases h : σ false <;>
    norm_num [cycleMeanOf, m8SCCArena, m8SCCMin, h]

/-- From `true`, Max's staying strategy guarantees at least `0` against every
memoryless Min response. -/
theorem m8SCC_zero_le_profileValue_max_true (τ : Bool → Bool)
    (_hτ : τ ∈ minStrategies m8SCCArena) :
    0 ≤ profileValue m8SCCArena m8SCCMax τ true := by
  rw [profileValue_eq_cycleMeanOf (G := m8SCCArena)
    m8SCCArena_owner_false m8SCCArena_owner_true]
  cases h : τ true <;>
    norm_num [cycleMeanOf, m8SCCArena, m8SCCMax, h]

/-- From `true`, Min's staying strategy holds every memoryless Max strategy to
at most `0`. -/
theorem m8SCC_profileValue_min_true_le (σ : Bool → Bool)
    (_hσ : σ ∈ maxStrategies m8SCCArena) :
    profileValue m8SCCArena σ m8SCCMin true ≤ 0 := by
  rw [profileValue_eq_cycleMeanOf (G := m8SCCArena)
    m8SCCArena_owner_false m8SCCArena_owner_true]
  cases h : σ false <;>
    norm_num [cycleMeanOf, m8SCCArena, m8SCCMin, h]

/-- The explicit strategies form a memoryless saddle at value `1` from `false`. -/
theorem m8SCC_memorylessDetermined_false :
    MemorylessDeterminedAt m8SCCArena false 1 := by
  constructor
  · exact ⟨m8SCCMax, m8SCCMax_mem, fun τ hτ =>
      (m8SCC_profileValue_max_false τ hτ).ge⟩
  · exact ⟨m8SCCMin, m8SCCMin_mem, fun σ hσ =>
      m8SCC_profileValue_min_false_le σ hσ⟩

/-- The same explicit strategies form a memoryless saddle at value `0` from
`true`. -/
theorem m8SCC_memorylessDetermined_true :
    MemorylessDeterminedAt m8SCCArena true 0 := by
  constructor
  · exact ⟨m8SCCMax, m8SCCMax_mem, fun τ hτ =>
      m8SCC_zero_le_profileValue_max_true τ hτ⟩
  · exact ⟨m8SCCMin, m8SCCMin_mem, fun σ hσ =>
      m8SCC_profileValue_min_true_le σ hσ⟩

theorem m8SCC_maxMinValue_false : maxMinValue m8SCCArena false = 1 :=
  (maxMinValue_eq_minMaxValue_of_determined m8SCCArena false
    m8SCC_memorylessDetermined_false).1

theorem m8SCC_maxMinValue_true : maxMinValue m8SCCArena true = 0 :=
  (maxMinValue_eq_minMaxValue_of_determined m8SCCArena true
    m8SCC_memorylessDetermined_true).1

/-- **Domain obstruction.** Strong connectivity, and even reachability of the
whole arena from the initial state, does not imply a single common value. -/
theorem m8SCC_maxMinValue_false_ne_true :
    maxMinValue m8SCCArena false ≠ maxMinValue m8SCCArena true := by
  rw [m8SCC_maxMinValue_false, m8SCC_maxMinValue_true]
  norm_num

/-- There cannot be matching global lower and upper certificates at one common
mean on this strongly connected arena.  The upper certificate on Max's
reward-`1` self-loop forces `1 ≤ μ`; the lower certificate on Min's reward-`0`
self-loop forces `μ ≤ 0`. -/
theorem m8SCC_no_matching_certificates {μ : ℝ} {V W : Bool → ℝ}
    {σ τ : Strategy m8SCCArena}
    (hσ : MaxLowerCertificate m8SCCArena μ V σ)
    (hτ : MinUpperCertificate m8SCCArena μ W τ) : False := by
  have hone := hτ.2 false false m8SCCArena_owner_false (by simp [m8SCCArena])
  have hzero := hσ.2 true true m8SCCArena_owner_true (by simp [m8SCCArena])
  norm_num [m8SCCArena] at hone hzero
  linarith

end SafeAgents.Others.PotentialDomainAudit
