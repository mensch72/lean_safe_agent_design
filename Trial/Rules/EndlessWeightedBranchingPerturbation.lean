import Trial.Rules.EndlessWeightedBranchingBanach
import Trial.Rules.EndlessBranchingQuantitativeDynamics

/-!
# Perturbation and Lipschitz dependence of weighted branching fixed points

The weighted branching Banach theorem
(`SafeAgents.OpenHier.WeightedBranchingBanach.branchMap_picard`) gives a unique
fixed point in `branchBox v` under a strict sup-norm contraction.  This file
proves quantitative dependence of that fixed point on the edge value `v` and
on the stochastic row weights `P`, `r`.

The main tools are:

* a metric perturbation lemma for fixed points of a contraction
  (`dist_fixedPoints_le_of_close`);
* weighted branching Lipschitz estimates on a general common interval box
  `[a, b]`, needed when the edge value changes and the invariant box moves;
* an edge-value Lipschitz bound `dist z z' ≤ |v - v'| / (1 - K)`;
* a row-weight Lipschitz bound with explicit row-wise `ℓ¹` perturbation of
  `P` and change of `r`;
* exact homogeneous affine sensitivity formulas, showing that the edge-value
  Lipschitz constant is sharp and that redistributing successor weights with
  the same row sum leaves the constant fixed point unchanged.
-/

namespace SafeAgents.OpenHier.WeightedBranchingPerturbation

open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.WeightedBranchingKernel
open SafeAgents.OpenHier.WeightedBranchingBanach

/-! ### Abstract metric perturbation bound -/

/-- If `F` is a `K`-contraction on `s`, `x` and `y` are fixed points in `s`
of `F` and `G` respectively, and `F` and `G` are uniformly `ε`-close on `s`,
then `dist x y ≤ ε / (1 - K)`. -/
theorem dist_fixedPoints_le_of_close
    {α : Type*} [PseudoMetricSpace α] {s : Set α}
    {F G : α → α} {x y : α} {K ε : ℝ}
    (hK1 : K < 1)
    (hlip : ∀ u ∈ s, ∀ v ∈ s, dist (F u) (F v) ≤ K * dist u v)
    (hFx : F x = x) (hGy : G y = y)
    (hx : x ∈ s) (hy : y ∈ s)
    (hclose : ∀ z ∈ s, dist (F z) (G z) ≤ ε) :
    dist x y ≤ ε / (1 - K) := by
  have h1 : dist (F x) (F y) ≤ K * dist x y := hlip x hx y hy
  have h2 : dist (F y) (G y) ≤ ε := hclose y hy
  have htri : dist x y ≤ dist (F x) (F y) + dist (F y) (G y) := by
    simpa [hFx, hGy] using dist_triangle x (F y) y
  have hden : 0 < 1 - K := sub_pos.mpr hK1
  have hineq : dist x y ≤ K * dist x y + ε := by linarith
  have h1K : (1 - K) * dist x y ≤ ε := by linarith
  rw [le_div_iff₀ hden]
  linarith

/-! ### General interval boxes and box radius -/

/-- The product interval box `[a, b]^ι`. -/
def intervalBox {ι : Type*} (a b : ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc a b

theorem mem_intervalBox {ι : Type*} {a b : ℝ} {w : ι → ℝ} :
    w ∈ intervalBox (ι := ι) a b ↔ ∀ i, w i ∈ Icc a b := by
  rw [intervalBox, Set.mem_pi]
  simp only [Set.mem_univ, forall_true_left]

theorem one_mem_intervalBox {ι : Type*} {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b) :
    (fun _ : ι => (1 : ℝ)) ∈ intervalBox (ι := ι) a b := by
  rw [mem_intervalBox]
  intro i
  exact ⟨ha, hb⟩

theorem intervalBox_closed {ι : Type*} (a b : ℝ) :
    IsClosed (intervalBox (ι := ι) a b) := by
  unfold intervalBox
  exact isClosed_set_pi fun _ _ => isClosed_Icc

/-- Radius of an interval `[a, b]` containing `1`, measuring maximal distance
from `1`. -/
noncomputable def boxRadius (a b : ℝ) : ℝ := max (1 - a) (b - 1)

theorem boxRadius_nonneg {a b : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b) :
    0 ≤ boxRadius a b := by
  unfold boxRadius
  exact le_max_of_le_left (sub_nonneg.mpr ha)

theorem abs_sub_one_le_boxRadius {a b x : ℝ} (ha : a ≤ 1) (hb : 1 ≤ b)
    (hx : x ∈ Icc a b) : |x - 1| ≤ boxRadius a b := by
  rcases le_total 1 x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have h₁ : x - 1 ≤ b - 1 := by linarith [hx.2]
    exact h₁.trans (le_max_right _ _)
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have h₁ : 1 - x ≤ 1 - a := by linarith [hx.1]
    have h₂ : -(x - 1) = 1 - x := by ring
    rw [h₂]
    exact h₁.trans (le_max_left _ _)

theorem Icc_min_one_max_subset_of_mem_interval {a b x : ℝ}
    (ha : a ≤ 1) (hb : 1 ≤ b) (hx : x ∈ Icc a b) :
    Icc (min 1 x) (max 1 x) ⊆ Icc a b := by
  intro y hy
  exact ⟨(le_min ha hx.1).trans hy.1, hy.2.trans (max_le hb hx.2)⟩

theorem branchBox_subset_intervalBox_of_mem {ι : Type*} {a b v : ℝ}
    (ha : a ≤ 1) (hb : 1 ≤ b) (hv : v ∈ Icc a b) :
    branchBox (ι := ι) v ⊆ intervalBox (ι := ι) a b := by
  intro w hw
  rw [mem_intervalBox]
  intro i
  exact Icc_min_one_max_subset_of_mem_interval ha hb hv ((mem_branchBox.1 hw) i)

/-! ### Outside values and branching maps on general interval boxes -/

theorem outside_mem_Icc_of_intervalBox {ι : Type*} [Fintype ι]
    {P : ι → ι → ℝ} {r : ι → ℝ} {a b v : ℝ}
    (hsw : StochasticWeights P r) (hv : v ∈ Icc a b)
    {w : ι → ℝ} (hw : w ∈ intervalBox (ι := ι) a b) (i : ι) :
    outside P r v w i ∈ Icc a b := by
  obtain ⟨hP, hr, hsum⟩ := hsw
  have hwi : ∀ j, w j ∈ Icc a b := (mem_intervalBox.1 hw)
  unfold outside
  constructor
  · have hrow : a = (∑ j, P i j) * a + r i * a := by
      rw [← add_mul, hsum i, one_mul]
    rw [hrow]
    have h₁ : (∑ j, P i j) * a = ∑ j, P i j * a :=
      Finset.sum_mul _ _ _
    rw [h₁]
    have h₂ : ∑ j, P i j * a ≤ ∑ j, P i j * w j :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hwi j).1 (hP i j)
    have h₃ : r i * a ≤ r i * v :=
      mul_le_mul_of_nonneg_left hv.1 (hr i)
    linarith
  · have hrow : b = (∑ j, P i j) * b + r i * b := by
      rw [← add_mul, hsum i, one_mul]
    rw [hrow]
    have h₁ : (∑ j, P i j) * b = ∑ j, P i j * b :=
      Finset.sum_mul _ _ _
    rw [h₁]
    have h₂ : ∑ j, P i j * w j ≤ ∑ j, P i j * b :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hwi j).2 (hP i j)
    have h₃ : r i * v ≤ r i * b :=
      mul_le_mul_of_nonneg_left hv.2 (hr i)
    linarith

theorem branchMap_mem_intervalBox {ι : Type*} [Fintype ι]
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ}
    {a b v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁0 : ∀ i, 0 < e₁ i) (he₁1 : ∀ i, e₁ i ≤ 1)
    (he₂0 : ∀ i, 0 < e₂ i) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (h1b : 1 ≤ b)
    (hv : v ∈ Icc a b)
    {w : ι → ℝ} (hw : w ∈ intervalBox (ι := ι) a b) :
    branchMap φ e₀ e₁ e₂ P r v w ∈ intervalBox (ι := ι) a b := by
  rw [mem_intervalBox]
  intro i
  have hout : outside P r v w i ∈ Icc a b :=
    outside_mem_Icc_of_intervalBox hsw hv hw i
  have hout_pos : 0 < outside P r v w i := ha0.trans_le hout.1
  have hmem := roomValueMap_mem_Icc (e₀ := e₀ i) (v := outside P r v w i)
    (e := levelDiscount φ (e₁ i) (e₂ i) (w i)) hout_pos
    (he₀0 i) (he₀1 i)
    (levelDiscount_pos (w := w i) hφ (he₁0 i) (he₂0 i))
    (levelDiscount_le_one (w := w i) hφ (he₁1 i) (he₂1 i))
  exact Icc_min_one_max_subset_of_mem_interval ha1 h1b hout hmem

/-- Read-level Lipschitz condition on a general interval box. -/
def LevelReadingLipschitzOnBox (φ : ℝ → ℝ) (a b L : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
    |φ (levelL 1 x) - φ (levelL 1 y)| ≤ L * |x - y|

/-- Per-room Lip coefficient on a general interval box. -/
noncomputable def branchLipBox {ι : Type*} [Fintype ι] (e₀ e₁ e₂ : ι → ℝ)
    (P : ι → ι → ℝ) (a b L : ℝ) (i : ι) : ℝ :=
  e₀ i * ((∑ j, P i j) + boxRadius a b * |e₁ i - e₂ i| * L)

/-- Box version of `abs_selfRoomMap_sub_le`. -/
theorem abs_selfRoomMap_sub_le_box {φ : ℝ → ℝ}
    {e₀ e₁ e₂ a b outside outside' own own' L : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀ : 0 ≤ e₀) (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1)
    (ha1 : a ≤ 1) (h1b : 1 ≤ b)
    (hout : outside ∈ Icc a b)
    (hL : |φ (levelL 1 own) - φ (levelL 1 own')| ≤ L * |own - own'|) :
    |selfRoomMap φ e₀ e₁ e₂ outside own - selfRoomMap φ e₀ e₁ e₂ outside' own'| ≤
      e₀ * (|outside - outside'| + boxRadius a b * |e₁ - e₂| * L * |own - own'|) := by
  have he : levelDiscount φ e₁ e₂ own ≤ 1 :=
    levelDiscount_le_one (w := own) hφ he₁ he₂
  have he' : levelDiscount φ e₁ e₂ own' ≤ 1 :=
    levelDiscount_le_one (w := own') hφ he₁ he₂
  have hbase := abs_roomValueMap_sub_le (e₀ := e₀) (v := outside)
    (e := levelDiscount φ e₁ e₂ own) (v' := outside')
    (e' := levelDiscount φ e₁ e₂ own') he₀ he he'
  have hone := abs_sub_one_le_boxRadius ha1 h1b hout
  have hlev := abs_levelDiscount_sub_le (e₁ := e₁) (e₂ := e₂) hL
  have hprod : |outside - 1| * |levelDiscount φ e₁ e₂ own - levelDiscount φ e₁ e₂ own'| ≤
      boxRadius a b * (|e₁ - e₂| * L * |own - own'|) :=
    mul_le_mul hone hlev (abs_nonneg _) (boxRadius_nonneg ha1 h1b)
  unfold selfRoomMap
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ he₀)
  nlinarith [hprod]

/-- Pointwise Lipschitz estimate on a general interval box. -/
theorem dist_branchMap_apply_le_on_intervalBox {ι : Type*} [Fintype ι]
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ}
    {a b v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i)
    (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r)
    (hL0 : 0 ≤ L)
    (hLall : LevelReadingLipschitzOnBox φ a b L)
    (ha1 : a ≤ 1) (h1b : 1 ≤ b)
    (hv : v ∈ Icc a b)
    (hbound : ∀ i, branchLipBox e₀ e₁ e₂ P a b L i ≤ K)
    {w w' : ι → ℝ}
    (hw : w ∈ intervalBox (ι := ι) a b)
    (hw' : w' ∈ intervalBox (ι := ι) a b)
    (i : ι) :
    dist (branchMap φ e₀ e₁ e₂ P r v w i)
      (branchMap φ e₀ e₁ e₂ P r v w' i) ≤ K * dist w w' := by
  have hwi := (mem_intervalBox.1 hw) i
  have hwi' := (mem_intervalBox.1 hw') i
  have hout := outside_mem_Icc_of_intervalBox hsw hv hw i
  have hout' := outside_mem_Icc_of_intervalBox hsw hv hw' i
  have hL_i : |φ (levelL 1 (w i)) - φ (levelL 1 (w' i))| ≤ L * |w i - w' i| :=
    hLall (w i) hwi (w' i) hwi'
  have hself := abs_selfRoomMap_sub_le_box (φ := φ) (e₀ := e₀ i)
    (e₁ := e₁ i) (e₂ := e₂ i) (a := a) (b := b)
    (outside := outside P r v w i) (outside' := outside P r v w' i)
    (own := w i) (own' := w' i) (L := L)
    hφ (he₀0 i).le (he₁1 i) (he₂1 i) ha1 h1b hout hL_i
  have houtdiff : |outside P r v w i - outside P r v w' i| ≤
      (∑ j, P i j) * dist w w' := by
    unfold outside
    have hsumsub : (∑ j, P i j * w j) - (∑ j, P i j * w' j) =
        ∑ j, P i j * (w j - w' j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hrewrite : (∑ j, P i j * w j + r i * v) - (∑ j, P i j * w' j + r i * v) =
        ∑ j, P i j * (w j - w' j) := by linarith
    rw [hrewrite]
    calc |∑ j, P i j * (w j - w' j)|
        ≤ ∑ j, |P i j * (w j - w' j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, P i j * dist w w' := by
          apply Finset.sum_le_sum
          intro j _
          rw [abs_mul, abs_of_nonneg (hsw.1 i j)]
          exact mul_le_mul_of_nonneg_left
            (by
              rw [← Real.dist_eq]
              exact (dist_pi_le_iff dist_nonneg).1 le_rfl j)
            (hsw.1 i j)
      _ = (∑ j, P i j) * dist w w' := (Finset.sum_mul _ _ _).symm
  have hownle : |w i - w' i| ≤ dist w w' := by
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff dist_nonneg).1 le_rfl i
  have hBR0 : 0 ≤ boxRadius a b := boxRadius_nonneg ha1 h1b
  have hLnn : 0 ≤ boxRadius a b * |e₁ i - e₂ i| * L :=
    mul_nonneg (mul_nonneg hBR0 (abs_nonneg _)) hL0
  have hinner : |outside P r v w i - outside P r v w' i| +
      boxRadius a b * |e₁ i - e₂ i| * L * |w i - w' i| ≤
      ((∑ j, P i j) + boxRadius a b * |e₁ i - e₂ i| * L) * dist w w' := by
    have hsecond : boxRadius a b * |e₁ i - e₂ i| * L * |w i - w' i| ≤
        (boxRadius a b * |e₁ i - e₂ i| * L) * dist w w' :=
      mul_le_mul_of_nonneg_left hownle hLnn
    linarith
  have hboundroom : e₀ i * (|outside P r v w i - outside P r v w' i| +
      boxRadius a b * |e₁ i - e₂ i| * L * |w i - w' i|) ≤
      e₀ i * ((∑ j, P i j) + boxRadius a b * |e₁ i - e₂ i| * L) * dist w w' := by
    calc e₀ i * (|outside P r v w i - outside P r v w' i| +
          boxRadius a b * |e₁ i - e₂ i| * L * |w i - w' i|)
        ≤ e₀ i * (((∑ j, P i j) + boxRadius a b * |e₁ i - e₂ i| * L) * dist w w') :=
          mul_le_mul_of_nonneg_left hinner (he₀0 i).le
      _ = e₀ i * ((∑ j, P i j) + boxRadius a b * |e₁ i - e₂ i| * L) * dist w w' := by
          ring
  have hfinal : e₀ i * ((∑ j, P i j) + boxRadius a b * |e₁ i - e₂ i| * L) * dist w w' ≤
      K * dist w w' := by
    have hb := hbound i
    calc e₀ i * ((∑ j, P i j) + boxRadius a b * |e₁ i - e₂ i| * L) * dist w w'
        = branchLipBox e₀ e₁ e₂ P a b L i * dist w w' := by
          unfold branchLipBox; rfl
      _ ≤ K * dist w w' := mul_le_mul_of_nonneg_right hb dist_nonneg
  exact (hself.trans hboundroom).trans hfinal

/-- Global sup-norm Lipschitz estimate on a general interval box. -/
theorem dist_branchMap_le_on_intervalBox {ι : Type*} [Fintype ι]
    {φ : ℝ → ℝ} {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ}
    {a b v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i)
    (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r)
    (hL0 : 0 ≤ L)
    (hLall : LevelReadingLipschitzOnBox φ a b L)
    (ha1 : a ≤ 1) (h1b : 1 ≤ b)
    (hv : v ∈ Icc a b)
    (hbound : ∀ i, branchLipBox e₀ e₁ e₂ P a b L i ≤ K)
    (hK0 : 0 ≤ K)
    {w w' : ι → ℝ}
    (hw : w ∈ intervalBox (ι := ι) a b)
    (hw' : w' ∈ intervalBox (ι := ι) a b) :
    dist (branchMap φ e₀ e₁ e₂ P r v w)
      (branchMap φ e₀ e₁ e₂ P r v w') ≤ K * dist w w' := by
  rw [dist_pi_le_iff (mul_nonneg hK0 dist_nonneg)]
  intro i
  exact dist_branchMap_apply_le_on_intervalBox hφ he₀0 he₁1 he₂1 hsw hL0 hLall
    ha1 h1b hv hbound hw hw' i

end SafeAgents.OpenHier.WeightedBranchingPerturbation
