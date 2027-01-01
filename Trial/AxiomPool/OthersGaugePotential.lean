import Trial.AxiomPool.OthersPathPotential
import Trial.AxiomPool.OthersPotentialDomainAudit

/-!
# Gauge normalization of mean-payoff potentials

A state-dependent gauge changes every edge reward by the corresponding
potential difference.  Finite-path weights telescope, one-sided certificates
are preserved, and on finite arenas boundedness of the canonical path
potentials is preserved.  In particular, no such normalization can remove the
matching-certificate obstruction on `m8SCCArena`.
-/

namespace SafeAgents.Others.GaugePotential

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.PathPotential
open SafeAgents.Others.PotentialDomainAudit
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)

variable {S A : Type*}

/-- Add a state-potential difference to every edge reward. -/
def gaugeArena (G : Arena S A) (φ : S → ℝ) : Arena S A where
  owner := G.owner
  valid := G.valid
  step := G.step
  reward s a := G.reward s a + φ s - φ (G.step s a)
  exists_valid := G.exists_valid

@[simp] theorem gaugeArena_owner (G : Arena S A) (φ : S → ℝ) (s : S) :
    (gaugeArena G φ).owner s = G.owner s := rfl

@[simp] theorem gaugeArena_valid (G : Arena S A) (φ : S → ℝ) (s : S) (a : A) :
    (gaugeArena G φ).valid s a = G.valid s a := rfl

@[simp] theorem gaugeArena_step (G : Arena S A) (φ : S → ℝ) (s : S) (a : A) :
    (gaugeArena G φ).step s a = G.step s a := rfl

@[simp] theorem gaugeArena_reward (G : Arena S A) (φ : S → ℝ) (s : S) (a : A) :
    (gaugeArena G φ).reward s a =
      G.reward s a + φ s - φ (G.step s a) := rfl

/-- Gauge changes do not alter endpoints of finite paths. -/
@[simp] theorem endState_gaugeArena (G : Arena S A) (φ : S → ℝ)
    (s : S) (l : List (S × A)) :
    endState (gaugeArena G φ) s l = endState G s l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [endState_cons, gaugeArena_step, ih]

/-- The gauge contribution to a finite-path weight telescopes. -/
theorem pathWeight_gaugeArena (G : Arena S A) (φ : S → ℝ)
    (s : S) (l : List (S × A)) :
    pathWeight (gaugeArena G φ) s l =
      pathWeight G s l + φ s - φ (endState G s l) := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [pathWeight_cons, gaugeArena_reward, gaugeArena_step,
        endState_cons, ih]
      ring

/-- Valid fixed-strategy paths are unchanged by a gauge change. -/
@[simp] theorem validPath_gaugeArena (G : Arena S A) (φ : S → ℝ)
    (σ : S → A) (s : S) (l : List (S × A)) :
    ValidPath (gaugeArena G φ) σ s l ↔ ValidPath G σ s l := by
  induction l generalizing s with
  | nil => simp [ValidPath]
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [validPath_cons, gaugeArena_valid, gaugeArena_owner,
        gaugeArena_step, ih]

/-- Transport a total strategy to the gauge arena, preserving its choices. -/
def gaugeStrategy (G : Arena S A) (φ : S → ℝ) (σ : Strategy G) :
    Strategy (gaugeArena G φ) where
  choose := σ.choose
  valid s := σ.valid s

/-- Transport a strategy back from the gauge arena, preserving its choices. -/
def ungaugedStrategy (G : Arena S A) (φ : S → ℝ)
    (σ : Strategy (gaugeArena G φ)) : Strategy G where
  choose := σ.choose
  valid s := σ.valid s

@[simp] theorem gaugeStrategy_choose (G : Arena S A) (φ : S → ℝ)
    (σ : Strategy G) (s : S) :
    (gaugeStrategy G φ σ).choose s = σ.choose s := rfl

@[simp] theorem ungaugedStrategy_choose (G : Arena S A) (φ : S → ℝ)
    (σ : Strategy (gaugeArena G φ)) (s : S) :
    (ungaugedStrategy G φ σ).choose s = σ.choose s := rfl

/-- A Max lower certificate transports forward with `V + φ`. -/
theorem maxLowerCertificate_gaugeArena (G : Arena S A) (μ : ℝ)
    (V φ : S → ℝ) (σ : Strategy G)
    (h : MaxLowerCertificate G μ V σ) :
    MaxLowerCertificate (gaugeArena G φ) μ (fun s => V s + φ s)
      (gaugeStrategy G φ σ) := by
  rcases h with ⟨hmax, hmin⟩
  constructor
  · intro s hs
    have h := hmax s hs
    change μ + (V s + φ s) -
        (V (G.step s (σ.choose s)) + φ (G.step s (σ.choose s))) ≤
      G.reward s (σ.choose s) + φ s - φ (G.step s (σ.choose s))
    linarith
  · intro s a hs ha
    have h := hmin s a hs ha
    change μ + (V s + φ s) - (V (G.step s a) + φ (G.step s a)) ≤
      G.reward s a + φ s - φ (G.step s a)
    linarith

/-- A Max lower certificate transports back with `V - φ`. -/
theorem maxLowerCertificate_of_gaugeArena (G : Arena S A) (μ : ℝ)
    (V φ : S → ℝ) (σ : Strategy (gaugeArena G φ))
    (h : MaxLowerCertificate (gaugeArena G φ) μ V σ) :
    MaxLowerCertificate G μ (fun s => V s - φ s)
      (ungaugedStrategy G φ σ) := by
  rcases h with ⟨hmax, hmin⟩
  constructor
  · intro s hs
    have h := hmax s hs
    change μ + V s - V (G.step s (σ.choose s)) ≤
      G.reward s (σ.choose s) + φ s - φ (G.step s (σ.choose s)) at h
    change μ + (V s - φ s) -
        (V (G.step s (σ.choose s)) - φ (G.step s (σ.choose s))) ≤
      G.reward s (σ.choose s)
    linarith
  · intro s a hs ha
    have h := hmin s a hs ha
    change μ + V s - V (G.step s a) ≤
      G.reward s a + φ s - φ (G.step s a) at h
    change μ + (V s - φ s) - (V (G.step s a) - φ (G.step s a)) ≤
      G.reward s a
    linarith

/-- A Min upper certificate transports forward with `V + φ`. -/
theorem minUpperCertificate_gaugeArena (G : Arena S A) (μ : ℝ)
    (V φ : S → ℝ) (τ : Strategy G)
    (h : MinUpperCertificate G μ V τ) :
    MinUpperCertificate (gaugeArena G φ) μ (fun s => V s + φ s)
      (gaugeStrategy G φ τ) := by
  rcases h with ⟨hmin, hmax⟩
  constructor
  · intro s hs
    have h := hmin s hs
    change G.reward s (τ.choose s) + φ s - φ (G.step s (τ.choose s)) ≤
      μ + (V s + φ s) -
        (V (G.step s (τ.choose s)) + φ (G.step s (τ.choose s)))
    linarith
  · intro s a hs ha
    have h := hmax s a hs ha
    change G.reward s a + φ s - φ (G.step s a) ≤
      μ + (V s + φ s) - (V (G.step s a) + φ (G.step s a))
    linarith

/-- A Min upper certificate transports back with `V - φ`. -/
theorem minUpperCertificate_of_gaugeArena (G : Arena S A) (μ : ℝ)
    (V φ : S → ℝ) (τ : Strategy (gaugeArena G φ))
    (h : MinUpperCertificate (gaugeArena G φ) μ V τ) :
    MinUpperCertificate G μ (fun s => V s - φ s)
      (ungaugedStrategy G φ τ) := by
  rcases h with ⟨hmin, hmax⟩
  constructor
  · intro s hs
    have h := hmin s hs
    change G.reward s (τ.choose s) + φ s - φ (G.step s (τ.choose s)) ≤
      μ + V s - V (G.step s (τ.choose s)) at h
    change G.reward s (τ.choose s) ≤
      μ + (V s - φ s) -
        (V (G.step s (τ.choose s)) - φ (G.step s (τ.choose s)))
    linarith
  · intro s a hs ha
    have h := hmax s a hs ha
    change G.reward s a + φ s - φ (G.step s a) ≤
      μ + V s - V (G.step s a) at h
    change G.reward s a ≤
      μ + (V s - φ s) - (V (G.step s a) - φ (G.step s a))
    linarith

/-- No state-dependent gauge can create matching global certificates on the
strongly connected two-state obstruction. -/
theorem m8SCC_no_matching_certificates_gaugeArena (φ : Bool → ℝ)
    {μ : ℝ} {V W : Bool → ℝ}
    {σ τ : Strategy (gaugeArena m8SCCArena φ)}
    (hσ : MaxLowerCertificate (gaugeArena m8SCCArena φ) μ V σ)
    (hτ : MinUpperCertificate (gaugeArena m8SCCArena φ) μ W τ) : False := by
  apply m8SCC_no_matching_certificates
    (V := fun s => V s - φ s) (W := fun s => W s - φ s)
    (σ := ungaugedStrategy m8SCCArena φ σ)
    (τ := ungaugedStrategy m8SCCArena φ τ)
  · exact maxLowerCertificate_of_gaugeArena m8SCCArena μ V φ σ hσ
  · exact minUpperCertificate_of_gaugeArena m8SCCArena μ W φ τ hτ

/-- Valid paths are unchanged by a gauge followed by a constant reward shift. -/
@[simp] theorem validPath_shiftGaugeArena (G : Arena S A) (μ : ℝ)
    (σ : S → A) (φ : S → ℝ) (s : S) (l : List (S × A)) :
    ValidPath (shiftArena (gaugeArena G φ) μ) σ s l ↔
      ValidPath (shiftArena G μ) σ s l := by
  induction l generalizing s with
  | nil => simp [ValidPath]
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [validPath_cons, shiftArena_valid, gaugeArena_valid,
        shiftArena_owner, gaugeArena_owner, shiftArena_step, gaugeArena_step, ih]

/-- Endpoints are unchanged by a gauge followed by a constant reward shift. -/
@[simp] theorem endState_shiftGaugeArena (G : Arena S A) (μ : ℝ)
    (φ : S → ℝ) (s : S) (l : List (S × A)) :
    endState (shiftArena (gaugeArena G φ) μ) s l = endState G s l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [endState_cons, shiftArena_step, gaugeArena_step, ih]

/-- Shifted finite-path weights change only by the telescoping endpoint term. -/
theorem pathWeight_shiftGaugeArena (G : Arena S A) (μ : ℝ)
    (φ : S → ℝ) (s : S) (l : List (S × A)) :
    pathWeight (shiftArena (gaugeArena G φ) μ) s l =
      pathWeight (shiftArena G μ) s l + φ s - φ (endState G s l) := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [pathWeight_cons, shiftArena_reward, gaugeArena_reward,
        shiftArena_step, gaugeArena_step, endState_cons, ih]
      ring

/-- On a finite state type, boundedness below of shifted path values is
preserved by a gauge change. -/
theorem bddBelow_pathValues_shiftGaugeArena [Fintype S]
    (G : Arena S A) (μ : ℝ) (σ : S → A) (φ : S → ℝ) (s : S)
    (hb : BddBelow (pathValues (shiftArena G μ) σ s)) :
    BddBelow (pathValues (shiftArena (gaugeArena G φ) μ) σ s) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨C, hC⟩ := (Set.finite_range φ).bddAbove
  refine ⟨B + φ s - C, ?_⟩
  intro x hx
  obtain ⟨l, hl, rfl⟩ := hx
  have hl' : ValidPath (shiftArena G μ) σ s l :=
    (validPath_shiftGaugeArena G μ σ φ s l).mp hl
  have hbound : B ≤ pathWeight (shiftArena G μ) s l := hB ⟨l, hl', rfl⟩
  have hφ : φ (endState G s l) ≤ C := hC ⟨endState G s l, rfl⟩
  rw [pathWeight_shiftGaugeArena]
  linarith

/-- Conversely, boundedness below after a gauge change implies boundedness
below before it. -/
theorem bddBelow_pathValues_of_shiftGaugeArena [Fintype S]
    (G : Arena S A) (μ : ℝ) (σ : S → A) (φ : S → ℝ) (s : S)
    (hb : BddBelow (pathValues (shiftArena (gaugeArena G φ) μ) σ s)) :
    BddBelow (pathValues (shiftArena G μ) σ s) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨C, hC⟩ := (Set.finite_range φ).bddBelow
  refine ⟨B - φ s + C, ?_⟩
  intro x hx
  obtain ⟨l, hl, rfl⟩ := hx
  have hl' : ValidPath (shiftArena (gaugeArena G φ) μ) σ s l :=
    (validPath_shiftGaugeArena G μ σ φ s l).mpr hl
  have hbound : B ≤ pathWeight (shiftArena (gaugeArena G φ) μ) s l :=
    hB ⟨l, hl', rfl⟩
  have hφ : C ≤ φ (endState G s l) := hC ⟨endState G s l, rfl⟩
  rw [pathWeight_shiftGaugeArena] at hbound
  linarith

/-- Boundedness below of shifted path values is gauge-invariant on finite
state types. -/
theorem bddBelow_pathValues_shiftGaugeArena_iff [Fintype S]
    (G : Arena S A) (μ : ℝ) (σ : S → A) (φ : S → ℝ) (s : S) :
    BddBelow (pathValues (shiftArena (gaugeArena G φ) μ) σ s) ↔
      BddBelow (pathValues (shiftArena G μ) σ s) :=
  ⟨bddBelow_pathValues_of_shiftGaugeArena G μ σ φ s,
    bddBelow_pathValues_shiftGaugeArena G μ σ φ s⟩

/-- On a finite state type, boundedness above of shifted path values is
preserved by a gauge change. -/
theorem bddAbove_pathValues_shiftGaugeArena [Fintype S]
    (G : Arena S A) (μ : ℝ) (σ : S → A) (φ : S → ℝ) (s : S)
    (hb : BddAbove (pathValues (shiftArena G μ) σ s)) :
    BddAbove (pathValues (shiftArena (gaugeArena G φ) μ) σ s) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨C, hC⟩ := (Set.finite_range φ).bddBelow
  refine ⟨B + φ s - C, ?_⟩
  intro x hx
  obtain ⟨l, hl, rfl⟩ := hx
  have hl' : ValidPath (shiftArena G μ) σ s l :=
    (validPath_shiftGaugeArena G μ σ φ s l).mp hl
  have hbound : pathWeight (shiftArena G μ) s l ≤ B := hB ⟨l, hl', rfl⟩
  have hφ : C ≤ φ (endState G s l) := hC ⟨endState G s l, rfl⟩
  rw [pathWeight_shiftGaugeArena]
  linarith

/-- Conversely, boundedness above after a gauge change implies boundedness
above before it. -/
theorem bddAbove_pathValues_of_shiftGaugeArena [Fintype S]
    (G : Arena S A) (μ : ℝ) (σ : S → A) (φ : S → ℝ) (s : S)
    (hb : BddAbove (pathValues (shiftArena (gaugeArena G φ) μ) σ s)) :
    BddAbove (pathValues (shiftArena G μ) σ s) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨C, hC⟩ := (Set.finite_range φ).bddAbove
  refine ⟨B - φ s + C, ?_⟩
  intro x hx
  obtain ⟨l, hl, rfl⟩ := hx
  have hl' : ValidPath (shiftArena (gaugeArena G φ) μ) σ s l :=
    (validPath_shiftGaugeArena G μ σ φ s l).mpr hl
  have hbound : pathWeight (shiftArena (gaugeArena G φ) μ) s l ≤ B :=
    hB ⟨l, hl', rfl⟩
  have hφ : φ (endState G s l) ≤ C := hC ⟨endState G s l, rfl⟩
  rw [pathWeight_shiftGaugeArena] at hbound
  linarith

/-- Boundedness above of shifted path values is gauge-invariant on finite
state types. -/
theorem bddAbove_pathValues_shiftGaugeArena_iff [Fintype S]
    (G : Arena S A) (μ : ℝ) (σ : S → A) (φ : S → ℝ) (s : S) :
    BddAbove (pathValues (shiftArena (gaugeArena G φ) μ) σ s) ↔
      BddAbove (pathValues (shiftArena G μ) σ s) :=
  ⟨bddAbove_pathValues_of_shiftGaugeArena G μ σ φ s,
    bddAbove_pathValues_shiftGaugeArena G μ σ φ s⟩

/-- Max-validity is unchanged by a gauge change. -/
theorem maxValid_gaugeArena (G : Arena S A) (φ : S → ℝ) (σ : S → A)
    (hσ : MaxValid G σ) : MaxValid (gaugeArena G φ) σ := by
  intro s hs
  exact hσ s hs

/-- Min-validity is unchanged by a gauge change. -/
theorem minValid_gaugeArena (G : Arena S A) (φ : S → ℝ) (τ : S → A)
    (hτ : MinValid G τ) : MinValid (gaugeArena G φ) τ := by
  intro s hs
  exact hτ s hs

/-- The canonical infimum path potential gives a Max lower certificate after
any gauge change whenever it did before. -/
theorem maxLowerCertificate_gaugeArena_of_bddBelow [Fintype S]
    (G : Arena S A) (μ : ℝ) (σ : S → A) (hσ : MaxValid G σ)
    (φ : S → ℝ)
    (hb : ∀ s, BddBelow (pathValues (shiftArena G μ) σ s)) :
    MaxLowerCertificate (gaugeArena G φ) μ
      (lowerPotential (gaugeArena G φ) μ σ)
      (maxStrategy (gaugeArena G φ) σ (maxValid_gaugeArena G φ σ hσ)) := by
  apply maxLowerCertificate_of_bddBelow
  intro s
  exact bddBelow_pathValues_shiftGaugeArena G μ σ φ s (hb s)

/-- Owner swap commutes with gauge normalization. -/
theorem swapArena_gaugeArena (G : Arena S A) (φ : S → ℝ) :
    swapArena (gaugeArena G φ) = gaugeArena (swapArena G) φ := rfl

/-- The canonical supremum path potential gives a Min upper certificate after
any gauge change whenever it did before. -/
theorem minUpperCertificate_gaugeArena_of_bddAbove [Fintype S]
    (G : Arena S A) (μ : ℝ) (τ : S → A) (hτ : MinValid G τ)
    (φ : S → ℝ)
    (hb : ∀ s, BddAbove (pathValues (shiftArena (swapArena G) μ) τ s)) :
    MinUpperCertificate (gaugeArena G φ) μ
      (fun s => upperPotential (swapArena (gaugeArena G φ)) μ τ s)
      (minStrategy (gaugeArena G φ) τ (minValid_gaugeArena G φ τ hτ)) := by
  apply minUpperCertificate_of_bddAbove
  intro s
  rw [swapArena_gaugeArena]
  exact bddAbove_pathValues_shiftGaugeArena (swapArena G) μ τ φ s (hb s)

/-- Existence of a global Max lower certificate is invariant under every
state-dependent gauge normalization. -/
theorem exists_maxLowerCertificate_gaugeArena_iff (G : Arena S A)
    (μ : ℝ) (φ : S → ℝ) :
    (∃ (V : S → ℝ) (σ : Strategy (gaugeArena G φ)),
      MaxLowerCertificate (gaugeArena G φ) μ V σ) ↔
    (∃ (V : S → ℝ) (σ : Strategy G), MaxLowerCertificate G μ V σ) := by
  constructor
  · rintro ⟨V, σ, h⟩
    exact ⟨fun s => V s - φ s, ungaugedStrategy G φ σ,
      maxLowerCertificate_of_gaugeArena G μ V φ σ h⟩
  · rintro ⟨V, σ, h⟩
    exact ⟨fun s => V s + φ s, gaugeStrategy G φ σ,
      maxLowerCertificate_gaugeArena G μ V φ σ h⟩

/-- Existence of a global Min upper certificate is invariant under every
state-dependent gauge normalization. -/
theorem exists_minUpperCertificate_gaugeArena_iff (G : Arena S A)
    (μ : ℝ) (φ : S → ℝ) :
    (∃ (V : S → ℝ) (τ : Strategy (gaugeArena G φ)),
      MinUpperCertificate (gaugeArena G φ) μ V τ) ↔
    (∃ (V : S → ℝ) (τ : Strategy G), MinUpperCertificate G μ V τ) := by
  constructor
  · rintro ⟨V, τ, h⟩
    exact ⟨fun s => V s - φ s, ungaugedStrategy G φ τ,
      minUpperCertificate_of_gaugeArena G μ V φ τ h⟩
  · rintro ⟨V, τ, h⟩
    exact ⟨fun s => V s + φ s, gaugeStrategy G φ τ,
      minUpperCertificate_gaugeArena G μ V φ τ h⟩

/-- A valid action at every state, used to construct both kinds of memoryless
strategy without any nonemptiness assumption on the state type. -/
noncomputable def allValidAction (G : Arena S A) (s : S) : A :=
  Classical.choose (G.exists_valid s)

theorem allValidAction_valid (G : Arena S A) (s : S) :
    G.valid s (allValidAction G s) :=
  Classical.choose_spec (G.exists_valid s)

theorem maxValid_allValidAction (G : Arena S A) :
    MaxValid G (allValidAction G) := by
  intro s _hs
  exact allValidAction_valid G s

theorem minValid_allValidAction (G : Arena S A) :
    MinValid G (allValidAction G) := by
  intro s _hs
  exact allValidAction_valid G s

/-- Nonnegative edge rewards give nonnegative finite-path weights. -/
theorem pathWeight_nonneg_of_nonneg_reward (G : Arena S A) (s : S)
    (l : List (S × A)) (hr : ∀ s a, 0 ≤ G.reward s a) :
    0 ≤ pathWeight G s l := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [pathWeight_cons]
      have hhead := hr s a
      have htail := ih (G.step s a)
      linarith

/-- Nonpositive edge rewards give nonpositive finite-path weights. -/
theorem pathWeight_nonpos_of_nonpos_reward (G : Arena S A) (s : S)
    (l : List (S × A)) (hr : ∀ s a, G.reward s a ≤ 0) :
    pathWeight G s l ≤ 0 := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [pathWeight_cons]
      have hhead := hr s a
      have htail := ih (G.step s a)
      linarith

/-- If `B` bounds all absolute rewards, shifting by `-B` makes every path
value nonnegative. -/
theorem bddBelow_pathValues_shift_of_abs_reward_le
    (G : Arena S A) (B : ℝ) (σ : S → A) (s : S)
    (hB : ∀ s a, |G.reward s a| ≤ B) :
    BddBelow (pathValues (shiftArena G (-B)) σ s) := by
  have hr : ∀ s a, 0 ≤ (shiftArena G (-B)).reward s a := by
    intro s a
    simp only [shiftArena_reward]
    have habs := hB s a
    have hneg := neg_abs_le (G.reward s a)
    linarith
  refine ⟨0, ?_⟩
  intro x hx
  obtain ⟨l, _hl, rfl⟩ := hx
  exact pathWeight_nonneg_of_nonneg_reward _ _ _ hr

/-- If `B` bounds all absolute rewards, shifting by `B` makes every path
value nonpositive. -/
theorem bddAbove_pathValues_shift_of_abs_reward_le
    (G : Arena S A) (B : ℝ) (σ : S → A) (s : S)
    (hB : ∀ s a, |G.reward s a| ≤ B) :
    BddAbove (pathValues (shiftArena G B) σ s) := by
  have hr : ∀ s a, (shiftArena G B).reward s a ≤ 0 := by
    intro s a
    simp only [shiftArena_reward]
    have habs := hB s a
    have hle := le_abs_self (G.reward s a)
    linarith
  refine ⟨0, ?_⟩
  intro x hx
  obtain ⟨l, _hl, rfl⟩ := hx
  exact pathWeight_nonpos_of_nonpos_reward _ _ _ hr

/-- Every finite arena has a global canonical Max lower certificate at the
explicit, generally non-optimal mean `-totalAbsReward G`. -/
theorem maxLowerCertificate_neg_totalAbsReward [Fintype S] [Fintype A]
    (G : Arena S A) :
    MaxLowerCertificate G (-totalAbsReward G)
      (lowerPotential G (-totalAbsReward G) (allValidAction G))
      (maxStrategy G (allValidAction G) (maxValid_allValidAction G)) := by
  apply maxLowerCertificate_of_bddBelow
  intro s
  exact bddBelow_pathValues_shift_of_abs_reward_le G (totalAbsReward G)
    (allValidAction G) s (abs_reward_le_totalAbsReward G)

/-- Every finite arena has a global canonical Min upper certificate at the
explicit, generally non-optimal mean `totalAbsReward G`. -/
theorem minUpperCertificate_totalAbsReward [Fintype S] [Fintype A]
    (G : Arena S A) :
    MinUpperCertificate G (totalAbsReward G)
      (fun s => upperPotential (swapArena G) (totalAbsReward G)
        (allValidAction G) s)
      (minStrategy G (allValidAction G) (minValid_allValidAction G)) := by
  apply minUpperCertificate_of_bddAbove
  intro s
  apply bddAbove_pathValues_shift_of_abs_reward_le (swapArena G)
    (totalAbsReward G) (allValidAction G) s
  intro t a
  exact abs_reward_le_totalAbsReward G t a

/-- Literal one-sided certificate existence is therefore automatic at an
extreme reward-bound normalization; the open issue is value-sensitive
normalization such as `μ = maxMinValue G s`. -/
theorem exists_oneSidedCertificates_of_finite [Fintype S] [Fintype A]
    (G : Arena S A) :
    (∃ (V : S → ℝ) (σ : Strategy G),
      MaxLowerCertificate G (-totalAbsReward G) V σ) ∧
    (∃ (W : S → ℝ) (τ : Strategy G),
      MinUpperCertificate G (totalAbsReward G) W τ) := by
  constructor
  · exact ⟨_, _, maxLowerCertificate_neg_totalAbsReward G⟩
  · exact ⟨_, _, minUpperCertificate_totalAbsReward G⟩

end SafeAgents.Others.GaugePotential
