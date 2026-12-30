import Trial.Power.OwnReference.ParFiniteComponentBase
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A nondegenerate bounded zero-based component in an explicit `Par` family

The zero-based own-reference component in this example contains every scale in
`[0, log 3]` but is separated from all scales `≥ log 16`, because every own
reference at scale `log 16` is strictly above `7` while the graph never meets
the line `r = 7`.  Its scale projection is therefore a finite interval `[0, b]`
with `log 3 ≤ b < log 16`, not the whole nonnegative half-line.
-/

namespace SafeAgents.Constrained.ParFiniteComponent

open Set Filter Topology
open SafeAgents.Constrained
open SafeAgents.Constrained.ParGeneralOwnHomotopy
open SafeAgents.Constrained.ParGeneralOwnProjection

/-- The point `(0, 0)` is an own-reference graph point. -/
theorem finite_zero_own : own (finiteFamily 0) finitePoint 0 := by
  apply (finite_own_iff (by norm_num) (by norm_num)).2
  have hgap : finiteGap 0 = 0 := finiteGap_eq_zero_of_le_five (by norm_num)
  rw [hgap, zero_add]
  norm_num [Real.sigmoid_zero]

/-- The zero-scale graph point. -/
theorem finite_zero_mem : (0, 0) ∈ finiteGraph :=
  ⟨le_rfl, finite_zero_own⟩

/-- The explicit branch through scale zero. -/
noncomputable def finiteBranch (t : ℝ) : ℝ × ℝ :=
  (t, 20 * Real.sigmoid t - 10)

/-- The explicit branch is continuous. -/
theorem finiteBranch_continuous : Continuous finiteBranch := by
  change Continuous fun t : ℝ => (t, 20 * Real.sigmoid t - 10)
  fun_prop

/-- The value of the branch at scale zero. -/
theorem finiteBranch_zero : finiteBranch 0 = (0, 0) := by
  change ((0 : ℝ), 20 * Real.sigmoid 0 - 10) = (0, 0)
  rw [Real.sigmoid_zero]
  norm_num

/-- For `t ∈ [0, log 3]` the explicit branch lies in the complete graph. -/
theorem finiteBranch_mem_graph {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ Real.log 3) :
    finiteBranch t ∈ finiteGraph := by
  have hsig0 : Real.sigmoid (0 : ℝ) ≤ Real.sigmoid t := Real.sigmoid_le ht0
  have hsig3 : Real.sigmoid t ≤ Real.sigmoid (Real.log 3) := Real.sigmoid_le ht3
  rw [Real.sigmoid_zero] at hsig0
  rw [sigmoid_log_three] at hsig3
  have hrge : -10 ≤ 20 * Real.sigmoid t - 10 := by linarith
  have hrle : 20 * Real.sigmoid t - 10 ≤ 5 := by linarith
  have hown : own (finiteFamily t) finitePoint (20 * Real.sigmoid t - 10) := by
    apply (finite_own_iff hrge (by linarith)).2
    rw [finiteGap_eq_zero_of_le_five hrle, zero_add]
    ring
  change 0 ≤ t ∧ own (finiteFamily t) finitePoint (20 * Real.sigmoid t - 10)
  exact ⟨ht0, hown⟩

/-- Every scale in `[0, log 3]` belongs to the zero-based component. -/
theorem finiteBranch_mem_connectedComponent {t : ℝ} (ht0 : 0 ≤ t)
    (ht3 : t ≤ Real.log 3) :
    finiteBranch t ∈ connectedComponentIn finiteGraph (0, 0) := by
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hSpre : IsPreconnected (finiteBranch '' Icc 0 (Real.log 3)) :=
    isPreconnected_Icc.image finiteBranch finiteBranch_continuous.continuousOn
  have hSsub : finiteBranch '' Icc 0 (Real.log 3) ⊆ finiteGraph := by
    rintro p ⟨s, hs, rfl⟩
    exact finiteBranch_mem_graph hs.1 hs.2
  have hzero : (0, 0) ∈ finiteBranch '' Icc 0 (Real.log 3) :=
    ⟨0, ⟨le_rfl, hlog3⟩, finiteBranch_zero⟩
  have hsub := hSpre.subset_connectedComponentIn hzero hSsub
  exact hsub ⟨t, ⟨ht0, ht3⟩, rfl⟩

/-- The zero-based component projects onto at least `[0, log 3]`. -/
theorem finite_Icc_log_three_subset_fst_connectedComponent :
    Icc (0 : ℝ) (Real.log 3) ⊆
      Prod.fst '' connectedComponentIn finiteGraph (0, 0) := by
  intro t ht
  exact ⟨finiteBranch t, finiteBranch_mem_connectedComponent ht.1 ht.2, rfl⟩

/-- The zero-based component stays strictly below `r = 7`. -/
theorem finite_connectedComponentIn_subset_lt_seven :
    connectedComponentIn finiteGraph (0, 0) ⊆ {p : ℝ × ℝ | p.2 < 7} := by
  let p₀ : finiteGraph := ⟨(0, 0), finite_zero_mem⟩
  let U : Set finiteGraph := Subtype.val ⁻¹' {p : ℝ × ℝ | p.2 < 7}
  have hUopen : IsOpen U :=
    (isOpen_lt continuous_snd continuous_const).preimage continuous_subtype_val
  have hcont : Continuous fun q : finiteGraph => q.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hVopen : IsOpen {q : finiteGraph | (7 : ℝ) < q.1.2} :=
    isOpen_lt continuous_const hcont
  have hUcompl : U = {q : finiteGraph | (7 : ℝ) < q.1.2}ᶜ := by
    ext q
    simp only [U, mem_ofPred_eq, mem_preimage, mem_compl_iff]
    constructor
    · intro hq h7
      exact absurd h7 (not_lt.mpr hq.le)
    · intro hq
      have hle : q.1.2 ≤ 7 := le_of_not_gt hq
      by_contra hlt
      push Not at hlt
      have heq : q.1.2 = 7 := le_antisymm hle hlt
      have hown : own (finiteFamily q.1.1) finitePoint q.1.2 := q.2.2
      rw [heq] at hown
      exact finite_seven_not_own q.2.1 hown
  have hUclosed : IsClosed U := by
    rw [hUcompl]
    exact hVopen.isClosed_compl
  have hUclopen : IsClopen U := ⟨hUclosed, hUopen⟩
  have hmemU : p₀ ∈ U := by
    change (0 : ℝ) < 7
    norm_num
  have hsub : connectedComponent p₀ ⊆ U := hUclopen.connectedComponent_subset hmemU
  intro p hp
  rw [connectedComponentIn_eq_image finite_zero_mem] at hp
  rcases hp with ⟨q, hq, hqp⟩
  have hqU : q ∈ U := hsub hq
  change q.1.2 < 7 at hqU
  rw [← hqp]
  exact hqU

/-- Scale `log 16` does not belong to the zero-based component. -/
theorem finite_log_sixteen_not_mem_fst_connectedComponent :
    Real.log 16 ∉ Prod.fst '' connectedComponentIn finiteGraph (0, 0) := by
  rintro ⟨p, hp, hfirst⟩
  have hp7 : p.2 < 7 := finite_connectedComponentIn_subset_lt_seven hp
  have hpG : p ∈ finiteGraph := connectedComponentIn_subset finiteGraph (0, 0) hp
  have hown : own (finiteFamily (Real.log 16)) finitePoint p.2 := by
    have h := hpG.2
    change own (finiteFamily p.1) finitePoint p.2 at h
    rwa [hfirst] at h
  have hgt := finite_at_log_sixteen_gt_seven hown
  linarith

/-- The zero-based component projects onto a finite interval `[0, b]` with
`log 3 ≤ b < log 16`; in particular it is not the whole nonnegative half-line. -/
theorem finite_component_projection_eq_Icc :
    ∃ b : ℝ, Real.log 3 ≤ b ∧ b < Real.log 16 ∧
      Prod.fst '' connectedComponentIn finiteGraph (0, 0) = Icc 0 b := by
  rcases fst_connectedComponentIn_parOwnGraph_zero_eq_Icc_or_Ici
      finitePar_ok finitePoint_ok finite_zero_mem with ⟨b, hb⟩ | hIci
  · have hlog3mem : Real.log 3 ∈ Prod.fst '' connectedComponentIn finiteGraph (0, 0) :=
      finite_Icc_log_three_subset_fst_connectedComponent
        ⟨Real.log_nonneg (by norm_num), le_rfl⟩
    have hb_ge : Real.log 3 ≤ b := by
      change Real.log 3 ∈ Prod.fst '' connectedComponentIn
        (parOwnGraph finitePar finitePoint) (0, 0) at hlog3mem
      rw [hb] at hlog3mem
      exact hlog3mem.2
    have hb_lt : b < Real.log 16 := by
      by_contra h
      have hle : Real.log 16 ≤ b := le_of_not_gt h
      apply finite_log_sixteen_not_mem_fst_connectedComponent
      change Real.log 16 ∈ Prod.fst '' connectedComponentIn
        (parOwnGraph finitePar finitePoint) (0, 0)
      rw [hb]
      exact ⟨le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 16)), hle⟩
    exact ⟨b, hb_ge, hb_lt, hb⟩
  · exfalso
    apply finite_log_sixteen_not_mem_fst_connectedComponent
    change Real.log 16 ∈ Prod.fst '' connectedComponentIn
      (parOwnGraph finitePar finitePoint) (0, 0)
    rw [hIci]
    exact le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 16))

/-- In particular the zero-based component projection is not `Ici 0`. -/
theorem finite_component_projection_ne_Ici :
    Prod.fst '' connectedComponentIn finiteGraph (0, 0) ≠ Ici (0 : ℝ) := by
  rintro h
  obtain ⟨b, -, hb_lt, hIcc⟩ := finite_component_projection_eq_Icc
  have hmem : Real.log 16 ∈ Icc (0 : ℝ) b := by
    rw [← hIcc, h]
    exact le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 16))
  linarith [hmem.2]

end SafeAgents.Constrained.ParFiniteComponent
