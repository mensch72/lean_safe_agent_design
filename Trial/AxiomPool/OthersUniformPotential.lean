import Trial.AxiomPool.OthersMeanPayoffDeterminacy
import Trial.AxiomPool.OthersClosedWalkOptimality
import Trial.AxiomPool.OthersCesaroDual

/-!
# Uniform discounted optimality and global potentials on constant-value arenas

The usual frozen-subsequence argument is applied here to one strategy pair for
all start states.  Only the scalar normalized value needs a further
subsequence, and that subsequence may depend on the start state.  On an arena
whose max-min value is constant, the resulting uniform bounds imply the
closed-walk hypotheses for the global path-potential certificates.
-/

namespace SafeAgents.Others.UniformPotential

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy (MaxValid MinValid)
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.DiscountedSaddle
open SafeAgents.Others.DiscountedLimit
  (discountSeq discountSeq_nonneg discountSeq_lt_one tendsto_discountSeq)
open SafeAgents.Others.ClosedWalkOptimality
open SafeAgents.Others.PathPotential
open SafeAgents.Others.CesaroDual

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Extract one subsequence on which both discounted greedy strategies are
constant.  Unlike `exists_frozen_subsequence`, this step does not choose a
start state or a convergent value. -/
lemma exists_frozen_strategy_pair (G : Arena S A) :
    ∃ σ τ : S → A, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ n, seqMax G (φ n) = σ) ∧ (∀ n, seqMin G (φ n) = τ) := by
  classical
  have hfreq0 : ∃ᶠ n in atTop, ∃ p : (S → A) × (S → A),
      (seqMax G n, seqMin G n) = p :=
    Frequently.of_forall (fun n => ⟨(seqMax G n, seqMin G n), rfl⟩)
  obtain ⟨⟨σ, τ⟩, hp⟩ := Filter.frequently_exists.mp hfreq0
  obtain ⟨φ, hφmono, hφ⟩ := extraction_of_frequently_atTop hp
  refine ⟨σ, τ, φ, hφmono, ?_, ?_⟩
  · intro n
    exact congrArg Prod.fst (hφ n)
  · intro n
    exact congrArg Prod.snd (hφ n)

/-- Along a frozen strategy subsequence, the limiting normalized value is a
lower bound for every memoryless Min response. -/
lemma frozen_value_le_profileValue (G : Arena S A) (s : S) {C : ℝ}
    (hC : ∀ s a, |G.reward s a| ≤ C) {v : ℝ} {σ : S → A} {χ : ℕ → ℕ}
    (hv : Tendsto (fun n => normalizedSeqValue G s (χ n)) atTop (𝓝 v))
    (hσ : ∀ n, seqMax G (χ n) = σ)
    (hδ : Tendsto (fun n => discountSeq (χ n)) atTop (𝓝 1))
    (τ' : S → A) (hτ' : MinValid G τ') :
    v ≤ profileValue G σ τ' s := by
  have hpos : ∀ᶠ n in atTop, 0 < discountSeq (χ n) :=
    hδ.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlt : ∀ᶠ n in atTop, discountSeq (χ n) < 1 :=
    Eventually.of_forall fun n => discountSeq_lt_one (χ n)
  have hR : Tendsto (fun n => (1 - discountSeq (χ n)) *
      profileDiscounted G σ τ' s (discountSeq (χ n))) atTop
      (𝓝 (profileValue G σ τ' s)) :=
    tendsto_normalized_profileDiscounted G σ τ' s
      (C := C) (fun n => profileReward_abs_le_of_arena_bound G σ τ' s hC n)
      hδ hpos hlt
  apply le_of_tendsto_of_tendsto hv hR
  filter_upwards with n
  have hδn0 : 0 ≤ discountSeq (χ n) := discountSeq_nonneg _
  have hδn1 : discountSeq (χ n) < 1 := discountSeq_lt_one _
  have hle := value_le_profileDiscounted_greedyMax G hδn0 hδn1 τ' hτ' s
  have hσn : greedyMaxAction G (discountSeq (χ n))
      (G.value (discountSeq_nonneg (χ n)) (discountSeq_lt_one (χ n))) = σ := by
    simpa [seqMax, seqValue] using hσ n
  rw [hσn] at hle
  have hm := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hδn1.le)
  simpa [normalizedSeqValue, seqValue] using hm

/-- Along a frozen strategy subsequence, every memoryless Max response has
profile value at most the limiting normalized value. -/
lemma profileValue_le_frozen_value (G : Arena S A) (s : S) {C : ℝ}
    (hC : ∀ s a, |G.reward s a| ≤ C) {v : ℝ} {τ : S → A} {χ : ℕ → ℕ}
    (hv : Tendsto (fun n => normalizedSeqValue G s (χ n)) atTop (𝓝 v))
    (hτ : ∀ n, seqMin G (χ n) = τ)
    (hδ : Tendsto (fun n => discountSeq (χ n)) atTop (𝓝 1))
    (σ' : S → A) (hσ' : MaxValid G σ') :
    profileValue G σ' τ s ≤ v := by
  have hpos : ∀ᶠ n in atTop, 0 < discountSeq (χ n) :=
    hδ.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlt : ∀ᶠ n in atTop, discountSeq (χ n) < 1 :=
    Eventually.of_forall fun n => discountSeq_lt_one (χ n)
  have hL : Tendsto (fun n => (1 - discountSeq (χ n)) *
      profileDiscounted G σ' τ s (discountSeq (χ n))) atTop
      (𝓝 (profileValue G σ' τ s)) :=
    tendsto_normalized_profileDiscounted G σ' τ s
      (C := C) (fun n => profileReward_abs_le_of_arena_bound G σ' τ s hC n)
      hδ hpos hlt
  apply le_of_tendsto_of_tendsto hL hv
  filter_upwards with n
  have hδn0 : 0 ≤ discountSeq (χ n) := discountSeq_nonneg _
  have hδn1 : discountSeq (χ n) < 1 := discountSeq_lt_one _
  have hle := profileDiscounted_greedyMin_le_value G hδn0 hδn1 σ' hσ' s
  have hτn : greedyMinAction G (discountSeq (χ n))
      (G.value (discountSeq_nonneg (χ n)) (discountSeq_lt_one (χ n))) = τ := by
    simpa [seqMin, seqValue] using hτ n
  rw [hτn] at hle
  have hm := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hδn1.le)
  simpa [normalizedSeqValue, seqValue] using hm

/-- One memoryless strategy pair is optimal simultaneously from every start
state, with each start's own finite max-min value. -/
def UniformMemorylessOptimal (G : Arena S A) (σ τ : S → A) : Prop :=
  MaxValid G σ ∧ MinValid G τ ∧ ∀ s,
    (∀ τ' : S → A, MinValid G τ' →
      maxMinValue G s ≤ profileValue G σ τ' s) ∧
    (∀ σ' : S → A, MaxValid G σ' →
      profileValue G σ' τ s ≤ maxMinValue G s)

/-- **Uniform finite memoryless determinacy.**  A single discounted greedy
strategy pair can be frozen globally; scalar compactness at each start then
shows that this pair is optimal from every start simultaneously. -/
theorem exists_uniformMemorylessOptimal (G : Arena S A) :
    ∃ σ τ : S → A, UniformMemorylessOptimal G σ τ := by
  classical
  obtain ⟨C, hC⟩ := exists_arena_reward_bound G
  obtain ⟨σ, τ, φ, hφ, hσ, hτ⟩ := exists_frozen_strategy_pair G
  have hσvalid : MaxValid G σ := by
    rw [← hσ 0]
    exact maxValid_seqMax G (φ 0)
  have hτvalid : MinValid G τ := by
    rw [← hτ 0]
    exact minValid_seqMin G (φ 0)
  refine ⟨σ, τ, hσvalid, hτvalid, fun s => ?_⟩
  let x : ℕ → ℝ := fun n => normalizedSeqValue G s (φ n)
  have hx : ∀ n, x n ∈ Set.Icc (-C) C := by
    intro n
    exact abs_le.mp (abs_normalizedSeqValue_le G s hC (φ n))
  obtain ⟨v, _hv, ψ, hψmono, hlim⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc (-C) C) hx
  let χ : ℕ → ℕ := φ ∘ ψ
  have hχ : StrictMono χ := hφ.comp hψmono
  have hχσ : ∀ n, seqMax G (χ n) = σ := by
    intro n
    simpa only [χ, Function.comp_def] using hσ (ψ n)
  have hχτ : ∀ n, seqMin G (χ n) = τ := by
    intro n
    simpa only [χ, Function.comp_def] using hτ (ψ n)
  have hδ : Tendsto (fun n => discountSeq (χ n)) atTop (𝓝 1) := by
    have h := tendsto_discountSeq.comp hχ.tendsto_atTop
    simpa only [Function.comp_def] using h
  have hvlim : Tendsto (fun n => normalizedSeqValue G s (χ n)) atTop (𝓝 v) := by
    simpa only [x, χ, Function.comp_def] using hlim
  have hlow : ∀ τ' : S → A, MinValid G τ' →
      v ≤ profileValue G σ τ' s := by
    intro τ' hτ'
    exact frozen_value_le_profileValue G s hC hvlim hχσ hδ τ' hτ'
  have hupp : ∀ σ' : S → A, MaxValid G σ' →
      profileValue G σ' τ s ≤ v := by
    intro σ' hσ'
    exact profileValue_le_frozen_value G s hC hvlim hχτ hδ σ' hσ'
  have hdet : MemorylessDeterminedAt G s v := by
    constructor
    · refine ⟨σ, mem_maxStrategies.mpr hσvalid, ?_⟩
      intro τ' hτ'
      exact hlow τ' (mem_minStrategies.mp hτ')
    · refine ⟨τ, mem_minStrategies.mpr hτvalid, ?_⟩
      intro σ' hσ'
      exact hupp σ' (mem_maxStrategies.mp hσ')
  have hvalue : maxMinValue G s = v :=
    (maxMinValue_eq_minMaxValue_of_determined G s hdet).1
  rw [hvalue]
  exact ⟨hlow, hupp⟩

/-! ## Global path potentials when the value is constant -/

/-- A uniform Max lower bound at a constant max-min value supplies all the
closed-walk signs needed by the global infimum path potential. -/
theorem maxLowerCertificate_of_constant_maxMinValue (G : Arena S A) (μ : ℝ)
    (σ : S → A) (hσ : MaxValid G σ)
    (hlower : ∀ (s : S) (τ' : S → A), MinValid G τ' →
      maxMinValue G s ≤ profileValue G σ τ' s)
    (hμ : ∀ s, maxMinValue G s = μ) :
    MaxLowerCertificate G μ (lowerPotential G μ σ) (maxStrategy G σ hσ) := by
  apply maxLowerCertificate_of_closedWalks G μ σ hσ
  intro s
  apply m8allReachableClosedWalksNonNeg_shift_of_le_profileValue G μ σ hσ s
  intro τ' hτ'
  have h := hlower s τ' hτ'
  rwa [hμ s] at h

/-- Max-valid functions in the negated, owner-swapped arena are exactly the
original Min-valid functions. -/
lemma maxValid_negSwap_iff (G : Arena S A) (σ : S → A) :
    MaxValid (negArena (swapArena G)) σ ↔ MinValid G σ := by
  constructor
  · intro h x hx
    exact h x (by simp [swapArena, hx])
  · intro h x hx
    have hxmin : G.owner x = .min := by
      cases ho : G.owner x with
      | max => simp [swapArena, ho] at hx
      | min => rfl
    exact h x hxmin

/-- Min-valid functions in the negated, owner-swapped arena are exactly the
original Max-valid functions. -/
lemma minValid_negSwap_iff (G : Arena S A) (τ : S → A) :
    MinValid (negArena (swapArena G)) τ ↔ MaxValid G τ := by
  constructor
  · intro h x hx
    exact h x (by simp [swapArena, hx])
  · intro h x hx
    have hxmax : G.owner x = .max := by
      cases ho : G.owner x with
      | max => rfl
      | min => simp [swapArena, ho] at hx
    exact h x hxmax

/-- Profile values in the negated, owner-swapped arena negate the original
value and exchange the strategy components. -/
lemma profileValue_negSwap (G : Arena S A) (σ τ : S → A) (s : S) :
    profileValue (negArena (swapArena G)) σ τ s = -profileValue G τ σ s := by
  rw [profileValue_negArena, profileValue_swapArena G τ σ s]

/-- The two ways of writing the dual shifted arena agree. -/
lemma shiftArena_negSwap (G : Arena S A) (μ : ℝ) :
    SafeAgents.Others.HistoryOptimality.shiftArena (negArena (swapArena G)) (-μ) =
      negArena (SafeAgents.Others.PathPotential.shiftArena (swapArena G) μ) := by
  cases G with
  | mk owner valid step reward exists_valid =>
      simp [SafeAgents.Others.HistoryOptimality.shiftArena,
        SafeAgents.Others.PathPotential.shiftArena, negArena, swapArena,
        sub_eq_add_neg, add_comm]

/-- A uniform Min upper bound at a constant max-min value supplies all the
closed-walk signs needed by the global supremum path potential. -/
theorem minUpperCertificate_of_constant_maxMinValue (G : Arena S A) (μ : ℝ)
    (τ : S → A) (hτ : MinValid G τ)
    (hupper : ∀ (s : S) (σ' : S → A), MaxValid G σ' →
      profileValue G σ' τ s ≤ maxMinValue G s)
    (hμ : ∀ s, maxMinValue G s = μ) :
    MinUpperCertificate G μ (fun s => upperPotential (swapArena G) μ τ s)
      (minStrategy G τ hτ) := by
  apply minUpperCertificate_of_closedWalks G μ τ hτ
  intro s
  have hτ' : MaxValid (negArena (swapArena G)) τ :=
    (maxValid_negSwap_iff G τ).mpr hτ
  have hlow : ∀ σ' : S → A, MinValid (negArena (swapArena G)) σ' →
      -μ ≤ profileValue (negArena (swapArena G)) τ σ' s := by
    intro σ' hσ'
    have hσ'G : MaxValid G σ' := (minValid_negSwap_iff G σ').mp hσ'
    have h := hupper s σ' hσ'G
    rw [hμ s] at h
    rw [profileValue_negSwap G τ σ' s]
    linarith
  have hclosed := m8allReachableClosedWalksNonNeg_shift_of_le_profileValue
    (negArena (swapArena G)) (-μ) τ hτ' s hlow
  rwa [shiftArena_negSwap] at hclosed

/-- **General global potential existence on a constant-value finite arena.**
The potentials are exactly the finite-path infimum and supremum from
`OthersPathPotential`; no additional boundedness hypothesis is needed because
uniform optimality proves the required closed-walk signs. -/
theorem exists_global_pathPotential_certificates_of_constant_maxMinValue
    (G : Arena S A) (μ : ℝ) (hμ : ∀ s, maxMinValue G s = μ) :
    ∃ σ τ : S → A, ∃ hσ : MaxValid G σ, ∃ hτ : MinValid G τ,
      MaxLowerCertificate G μ (lowerPotential G μ σ) (maxStrategy G σ hσ) ∧
      MinUpperCertificate G μ (fun s => upperPotential (swapArena G) μ τ s)
        (minStrategy G τ hτ) := by
  obtain ⟨σ, τ, hσ, hτ, hopt⟩ := exists_uniformMemorylessOptimal G
  refine ⟨σ, τ, hσ, hτ, ?_, ?_⟩
  · exact maxLowerCertificate_of_constant_maxMinValue G μ σ hσ
      (fun s τ' hτ' => (hopt s).1 τ' hτ') hμ
  · exact minUpperCertificate_of_constant_maxMinValue G μ τ hτ
      (fun s σ' hσ' => (hopt s).2 σ' hσ') hμ

/-- Constant-value global path certificates give history-independent optimal
strategies from every start, with the same certificates constructed above. -/
theorem exists_history_determinacy_of_constant_maxMinValue
    (G : Arena S A) (μ : ℝ) (hμ : ∀ s, maxMinValue G s = μ) (s : S) :
    ∃ σ τ : Strategy G,
      (∀ p : Play G s, FollowsMax G p σ →
        μ ≤ liminf (fun n => p.cesaro n) atTop) ∧
      (∀ p : Play G s, FollowsMin G p τ →
        limsup (fun n => p.cesaro n) atTop ≤ μ) := by
  obtain ⟨σ, τ, hσ, hτ, hlower, hupper⟩ :=
    exists_global_pathPotential_certificates_of_constant_maxMinValue G μ hμ
  refine ⟨maxStrategy G σ hσ, minStrategy G τ hτ, ?_⟩
  exact meanPayoff_determinacy_of_potentials hlower hupper s

end SafeAgents.Others.UniformPotential
