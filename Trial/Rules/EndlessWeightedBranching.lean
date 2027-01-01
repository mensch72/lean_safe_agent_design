import Trial.Rules.EndlessSelfReferentialMoveLaws
import Trial.Rules.EndlessLevelReadingKernel
import Trial.Rules.EndlessChainGeneralLadder
import Mathlib.Topology.MetricSpace.Contracting

namespace SafeAgents.OpenHier.WeightedBranchingKernel

open Set Filter Topology Function
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.LevelReadingKernel

/-! ### Weighted branching room data -/

/-- The expected successor value plus the terminal edge payoff in room `i`. -/
noncomputable def outside {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (r : ι → ℝ) (v : ℝ) (w : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, P i j * w j) + r i * v

/-- Convex weights over successor rooms and the terminal edge. -/
def StochasticWeights {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (r : ι → ℝ) : Prop :=
  (∀ i j, 0 ≤ P i j) ∧ (∀ i, 0 ≤ r i) ∧ (∀ i, (∑ j, P i j) + r i = 1)

/-- The simultaneous room-update map of a weighted branching room system. -/
noncomputable def branchMap {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ)
    (P : ι → ι → ℝ) (r : ι → ℝ) (v : ℝ) (w : ι → ℝ) : ι → ℝ :=
  fun i => selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (outside P r v w i) (w i)

/-- The room-local fixed-point equations of weighted branching rooms. -/
def BranchFixed {ι : Type*} [Fintype ι] (φ : ℝ → ℝ) (e₀ e₁ e₂ : ι → ℝ)
    (P : ι → ι → ℝ) (r : ι → ℝ) (v : ℝ) (w : ι → ℝ) : Prop :=
  ∀ i, selfRoomMap φ (e₀ i) (e₁ i) (e₂ i) (outside P r v w i) (w i) = w i

theorem isFixedPt_branchMap_iff {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ} {w : ι → ℝ} :
    IsFixedPt (branchMap φ e₀ e₁ e₂ P r v) w ↔ BranchFixed φ e₀ e₁ e₂ P r v w := by
  constructor
  · intro h i
    exact congrFun h.eq i
  · intro h
    funext i
    exact h i

/-- The box spanned by the unit value and the terminal edge value in every room. -/
def branchBox {ι : Type*} (v : ℝ) : Set (ι → ℝ) :=
  Set.pi Set.univ fun _ => Set.Icc (min 1 v) (max 1 v)

theorem mem_branchBox {ι : Type*} {v : ℝ} {w : ι → ℝ} :
    w ∈ branchBox (ι := ι) v ↔ ∀ i, w i ∈ Icc (min 1 v) (max 1 v) := by
  rw [branchBox, Set.mem_pi]
  simp only [Set.mem_univ, forall_true_left]

theorem one_mem_branchBox {ι : Type*} (v : ℝ) :
    (fun _ : ι => (1 : ℝ)) ∈ branchBox (ι := ι) v := by
  rw [mem_branchBox]
  intro i
  exact ⟨min_le_left _ _, le_max_left _ _⟩

theorem branchBox_closed {ι : Type*} (v : ℝ) :
    IsClosed (branchBox (ι := ι) v) := by
  unfold branchBox
  exact isClosed_set_pi fun _ _ => isClosed_Icc

theorem branchBox_nonempty {ι : Type*} (v : ℝ) :
    (branchBox (ι := ι) v).Nonempty :=
  ⟨fun _ => 1, one_mem_branchBox v⟩

theorem one_mem_Icc_min_max (v : ℝ) : (1 : ℝ) ∈ Icc (min 1 v) (max 1 v) :=
  ⟨min_le_left _ _, le_max_left _ _⟩

/-- The interval between `1` and any point of `[min 1 v, max 1 v]` stays inside it. -/
theorem Icc_min_one_max_subset {v x : ℝ}
    (hx : x ∈ Icc (min 1 v) (max 1 v)) :
    Icc (min 1 x) (max 1 x) ⊆ Icc (min 1 v) (max 1 v) := by
  intro y hy
  exact ⟨(le_min (min_le_left _ _) hx.1).trans hy.1,
    hy.2.trans (max_le (le_max_left _ _) hx.2)⟩

/-- Distance from one is largest at the edge value inside the branching box. -/
theorem abs_sub_one_le_of_mem_Icc_min_max {v x : ℝ}
    (hx : x ∈ Icc (min 1 v) (max 1 v)) :
    |x - 1| ≤ |v - 1| := by
  rcases le_total 1 v with h | h
  · rw [min_eq_left h, max_eq_right h] at hx
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [hx.2]
  · rw [min_eq_right h, max_eq_left h] at hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [hx.1]

/-- The weighted outside value of a room in the box stays in the box. -/
theorem outside_mem_Icc {ι : Type*} [Fintype ι] {P : ι → ι → ℝ} {r : ι → ℝ}
    {v : ℝ} (hsw : StochasticWeights P r) {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v)
    (i : ι) : outside P r v w i ∈ Icc (min 1 v) (max 1 v) := by
  obtain ⟨hP, hr, hsum⟩ := hsw
  unfold outside
  have hwi : ∀ j, w j ∈ Icc (min 1 v) (max 1 v) := (mem_branchBox.1 hw)
  constructor
  · have hrow : min 1 v = (∑ j, P i j) * min 1 v + r i * min 1 v := by
      rw [← add_mul, hsum i, one_mul]
    rw [hrow]
    have h₁ : (∑ j, P i j) * min 1 v = ∑ j, P i j * min 1 v :=
      Finset.sum_mul _ _ _
    rw [h₁]
    have h₂ : ∑ j, P i j * min 1 v ≤ ∑ j, P i j * w j := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwi j).1 (hP i j)
    have h₃ : r i * min 1 v ≤ r i * v :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (hr i)
    linarith
  · have hrow : max 1 v = (∑ j, P i j) * max 1 v + r i * max 1 v := by
      rw [← add_mul, hsum i, one_mul]
    rw [hrow]
    have h₁ : (∑ j, P i j) * max 1 v = ∑ j, P i j * max 1 v :=
      Finset.sum_mul _ _ _
    rw [h₁]
    have h₂ : ∑ j, P i j * w j ≤ ∑ j, P i j * max 1 v := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hwi j).2 (hP i j)
    have h₃ : r i * v ≤ r i * max 1 v :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) (hr i)
    linarith

/-- The branch update maps the box into itself. -/
theorem branchMap_mem_branchBox {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ} {v : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i) (he₀1 : ∀ i, e₀ i ≤ 1)
    (he₁0 : ∀ i, 0 < e₁ i) (he₁1 : ∀ i, e₁ i ≤ 1)
    (he₂0 : ∀ i, 0 < e₂ i) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r) (hv : 0 < v)
    {w : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v) :
    branchMap φ e₀ e₁ e₂ P r v w ∈ branchBox (ι := ι) v := by
  rw [mem_branchBox]
  intro i
  have hout : outside P r v w i ∈ Icc (min 1 v) (max 1 v) :=
    outside_mem_Icc hsw hw i
  have hout_pos : 0 < outside P r v w i :=
    (lt_min zero_lt_one hv).trans_le hout.1
  have hmem := roomValueMap_mem_Icc (e₀ := e₀ i) (v := outside P r v w i)
    (e := levelDiscount φ (e₁ i) (e₂ i) (w i)) hout_pos
    (he₀0 i) (he₀1 i)
    (levelDiscount_pos (w := w i) hφ (he₁0 i) (he₂0 i))
    (levelDiscount_le_one (w := w i) hφ (he₁1 i) (he₂1 i))
  unfold branchMap selfRoomMap
  exact Icc_min_one_max_subset hout hmem

/-- The level discount as an affine function of the read probability. -/
theorem levelDiscount_eq_add (φ : ℝ → ℝ) (e₁ e₂ w : ℝ) :
    levelDiscount φ e₁ e₂ w = e₂ + φ (levelL 1 w) * (e₁ - e₂) := by
  unfold levelDiscount mixedDiscount
  ring

theorem levelDiscount_sub_eq (φ : ℝ → ℝ) (e₁ e₂ w w' : ℝ) :
    levelDiscount φ e₁ e₂ w - levelDiscount φ e₁ e₂ w' =
      (φ (levelL 1 w) - φ (levelL 1 w')) * (e₁ - e₂) := by
  unfold levelDiscount mixedDiscount
  ring

theorem abs_levelDiscount_sub_le {φ : ℝ → ℝ} {e₁ e₂ w w' L : ℝ}
    (hL : |φ (levelL 1 w) - φ (levelL 1 w')| ≤ L * |w - w'|) :
    |levelDiscount φ e₁ e₂ w - levelDiscount φ e₁ e₂ w'| ≤
      |e₁ - e₂| * L * |w - w'| := by
  rw [levelDiscount_sub_eq, abs_mul]
  calc |φ (levelL 1 w) - φ (levelL 1 w')| * |e₁ - e₂|
      ≤ (L * |w - w'|) * |e₁ - e₂| :=
        mul_le_mul_of_nonneg_right hL (abs_nonneg _)
    _ = |e₁ - e₂| * L * |w - w'| := by ring

/-- Lipschitz bound for `roomValueMap` in both the outside value and the discount. -/
theorem abs_roomValueMap_sub_le {e₀ v e v' e' : ℝ}
    (he₀ : 0 ≤ e₀) (he : e ≤ 1) (he' : e' ≤ 1) :
    |roomValueMap e₀ v e - roomValueMap e₀ v' e'| ≤
      e₀ * (|v - v'| + |v - 1| * |e - e'|) := by
  have hd : 0 < 2 - e := two_sub_pos he
  have hd' : 0 < 2 - e' := two_sub_pos he'
  have hden : 1 ≤ (2 - e) * (2 - e') := by
    have h1 : 1 ≤ 2 - e := one_le_two_sub he
    have h1' : 1 ≤ 2 - e' := one_le_two_sub he'
    nlinarith
  have hdiff : roomValueMap e₀ v e - roomValueMap e₀ v' e' =
      e₀ * ((v - 1) * (e - e') / ((2 - e) * (2 - e')) + (v - v') / (2 - e')) := by
    unfold roomValueMap
    field_simp [hd.ne', hd'.ne']
    ring
  rw [hdiff, abs_mul, abs_of_nonneg he₀]
  apply mul_le_mul_of_nonneg_left _ he₀
  have htri := abs_add_le
    ((v - 1) * (e - e') / ((2 - e) * (2 - e'))) ((v - v') / (2 - e'))
  have hterm₁ : |(v - 1) * (e - e') / ((2 - e) * (2 - e'))| ≤ |v - 1| * |e - e'| := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hd hd')]
    rw [div_le_iff₀ (mul_pos hd hd')]
    have hnn : 0 ≤ |v - 1| * |e - e'| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    nlinarith [hnn, hden]
  have hterm₂ : |(v - v') / (2 - e')| ≤ |v - v'| := by
    rw [abs_div, abs_of_pos hd', div_le_iff₀ hd']
    have h1' : 1 ≤ 2 - e' := one_le_two_sub he'
    nlinarith [abs_nonneg (v - v')]
  calc |(v - 1) * (e - e') / ((2 - e) * (2 - e')) + (v - v') / (2 - e')|
      ≤ |(v - 1) * (e - e') / ((2 - e) * (2 - e'))| + |(v - v') / (2 - e')| := htri
    _ ≤ |v - 1| * |e - e'| + |v - v'| := add_le_add hterm₁ hterm₂
    _ = |v - v'| + |v - 1| * |e - e'| := by ring


/-- The read level map `w ↦ φ (levelL 1 w)` is `L`-Lipschitz on the branching box. -/
def LevelReadingLipschitzOn (φ : ℝ → ℝ) (v L : ℝ) : Prop :=
  ∀ x ∈ Icc (min 1 v) (max 1 v), ∀ y ∈ Icc (min 1 v) (max 1 v),
    |φ (levelL 1 x) - φ (levelL 1 y)| ≤ L * |x - y|

/-- Lipschitz bound for a self-referential room map on the branching box. -/
theorem abs_selfRoomMap_sub_le {φ : ℝ → ℝ} {e₀ e₁ e₂ v outside outside' own own' L : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀ : 0 ≤ e₀) (he₁ : e₁ ≤ 1) (he₂ : e₂ ≤ 1)
    (hout : outside ∈ Icc (min 1 v) (max 1 v))
    (hL : |φ (levelL 1 own) - φ (levelL 1 own')| ≤ L * |own - own'|) :
    |selfRoomMap φ e₀ e₁ e₂ outside own - selfRoomMap φ e₀ e₁ e₂ outside' own'| ≤
      e₀ * (|outside - outside'| + |v - 1| * |e₁ - e₂| * L * |own - own'|) := by
  have he : levelDiscount φ e₁ e₂ own ≤ 1 :=
    levelDiscount_le_one (w := own) hφ he₁ he₂
  have he' : levelDiscount φ e₁ e₂ own' ≤ 1 :=
    levelDiscount_le_one (w := own') hφ he₁ he₂
  have hbase := abs_roomValueMap_sub_le (e₀ := e₀) (v := outside)
    (e := levelDiscount φ e₁ e₂ own) (v' := outside')
    (e' := levelDiscount φ e₁ e₂ own') he₀ he he'
  have hone := abs_sub_one_le_of_mem_Icc_min_max hout
  have hlev := abs_levelDiscount_sub_le (e₁ := e₁) (e₂ := e₂) hL
  have hprod : |outside - 1| * |levelDiscount φ e₁ e₂ own - levelDiscount φ e₁ e₂ own'| ≤
      |v - 1| * (|e₁ - e₂| * L * |own - own'|) :=
    mul_le_mul hone hlev (abs_nonneg _) (abs_nonneg _)
  unfold selfRoomMap
  refine hbase.trans (mul_le_mul_of_nonneg_left ?_ he₀)
  nlinarith [hprod]

/-- The per-room Lipschitz coefficient of the weighted branching update map. -/
noncomputable def branchLip {ι : Type*} [Fintype ι] (e₀ e₁ e₂ : ι → ℝ)
    (P : ι → ι → ℝ) (v L : ℝ) (i : ι) : ℝ :=
  e₀ i * ((∑ j, P i j) + |v - 1| * |e₁ i - e₂ i| * L)

/-- Pointwise Lipschitz estimate for the weighted branching update on the box. -/
theorem dist_branchMap_apply_le {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ} {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i)
    (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r)
    (hL0 : 0 ≤ L)
    (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, branchLip e₀ e₁ e₂ P v L i ≤ K)
    {w w' : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v) (hw' : w' ∈ branchBox (ι := ι) v)
    (i : ι) :
    dist (branchMap φ e₀ e₁ e₂ P r v w i) (branchMap φ e₀ e₁ e₂ P r v w' i) ≤
      K * dist w w' := by
  obtain ⟨hP, hr, hsum⟩ := hsw
  have hsw' : StochasticWeights P r := ⟨hP, hr, hsum⟩
  have hwi := (mem_branchBox.1 hw) i
  have hwi' := (mem_branchBox.1 hw') i
  have hout := outside_mem_Icc hsw' hw i
  have hout' := outside_mem_Icc hsw' hw' i
  have hL_i : |φ (levelL 1 (w i)) - φ (levelL 1 (w' i))| ≤ L * |w i - w' i| :=
    hLall (w i) hwi (w' i) hwi'
  have hself := abs_selfRoomMap_sub_le (φ := φ) (e₀ := e₀ i) (e₁ := e₁ i) (e₂ := e₂ i)
    (v := v) (outside := outside P r v w i) (outside' := outside P r v w' i)
    (own := w i) (own' := w' i) (L := L)
    hφ (he₀0 i).le (he₁1 i) (he₂1 i) hout hL_i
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
          rw [abs_mul, abs_of_nonneg (hP i j)]
          exact mul_le_mul_of_nonneg_left
            (by
              rw [← Real.dist_eq]
              exact (dist_pi_le_iff dist_nonneg).1 le_rfl j)
            (hP i j)
      _ = (∑ j, P i j) * dist w w' := (Finset.sum_mul _ _ _).symm
  have hownle : |w i - w' i| ≤ dist w w' := by
    rw [← Real.dist_eq]
    exact (dist_pi_le_iff dist_nonneg).1 le_rfl i
  have hLnn : 0 ≤ |v - 1| * |e₁ i - e₂ i| * L := by
    exact mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hL0
  have hinner : |outside P r v w i - outside P r v w' i| +
      |v - 1| * |e₁ i - e₂ i| * L * |w i - w' i| ≤
      ((∑ j, P i j) + |v - 1| * |e₁ i - e₂ i| * L) * dist w w' := by
    have hsecond : |v - 1| * |e₁ i - e₂ i| * L * |w i - w' i| ≤
        (|v - 1| * |e₁ i - e₂ i| * L) * dist w w' :=
      mul_le_mul_of_nonneg_left hownle hLnn
    linarith
  have hboundroom : e₀ i * (|outside P r v w i - outside P r v w' i| +
      |v - 1| * |e₁ i - e₂ i| * L * |w i - w' i|) ≤
      e₀ i * ((∑ j, P i j) + |v - 1| * |e₁ i - e₂ i| * L) * dist w w' := by
    calc e₀ i * (|outside P r v w i - outside P r v w' i| +
          |v - 1| * |e₁ i - e₂ i| * L * |w i - w' i|)
        ≤ e₀ i * (((∑ j, P i j) + |v - 1| * |e₁ i - e₂ i| * L) * dist w w') :=
          mul_le_mul_of_nonneg_left hinner (he₀0 i).le
      _ = e₀ i * ((∑ j, P i j) + |v - 1| * |e₁ i - e₂ i| * L) * dist w w' := by ring
  have hfinal : e₀ i * ((∑ j, P i j) + |v - 1| * |e₁ i - e₂ i| * L) * dist w w' ≤
      K * dist w w' := by
    have hb := hbound i
    calc e₀ i * ((∑ j, P i j) + |v - 1| * |e₁ i - e₂ i| * L) * dist w w'
        = branchLip e₀ e₁ e₂ P v L i * dist w w' := by unfold branchLip; rfl
      _ ≤ K * dist w w' := mul_le_mul_of_nonneg_right hb dist_nonneg
  exact (hself.trans hboundroom).trans hfinal

/-- Global sup-norm Lipschitz estimate for the weighted branching update on the box. -/
theorem dist_branchMap_le {ι : Type*} [Fintype ι] {φ : ℝ → ℝ}
    {e₀ e₁ e₂ : ι → ℝ} {P : ι → ι → ℝ} {r : ι → ℝ} {v L K : ℝ}
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (he₀0 : ∀ i, 0 < e₀ i)
    (he₁1 : ∀ i, e₁ i ≤ 1) (he₂1 : ∀ i, e₂ i ≤ 1)
    (hsw : StochasticWeights P r)
    (hL0 : 0 ≤ L)
    (hLall : LevelReadingLipschitzOn φ v L)
    (hbound : ∀ i, branchLip e₀ e₁ e₂ P v L i ≤ K)
    (hK0 : 0 ≤ K)
    {w w' : ι → ℝ} (hw : w ∈ branchBox (ι := ι) v) (hw' : w' ∈ branchBox (ι := ι) v) :
    dist (branchMap φ e₀ e₁ e₂ P r v w) (branchMap φ e₀ e₁ e₂ P r v w') ≤
      K * dist w w' := by
  rw [dist_pi_le_iff (mul_nonneg hK0 dist_nonneg)]
  intro i
  exact dist_branchMap_apply_le hφ he₀0 he₁1 he₂1 hsw hL0 hLall hbound hw hw' i


end SafeAgents.OpenHier.WeightedBranchingKernel
