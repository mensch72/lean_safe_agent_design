import Trial.Rules.EndlessChainGeneralLadder
import Trial.Rules.EndlessCyclicAffine

/-!
# The infinite one-way ray of uniform level-reading rooms

The finite chain ladder has a boundary edge at a finite depth.  On an infinite
ray there is no edge coordinate: room `n` leaves to room `n + 1`, and a ray
solution is a sequence `w : ℕ → ℝ` satisfying all room-local equations
`w n = selfRoomMap ... (w (n + 1)) (w n)`.

For a uniform reading probability and a common discount `δ`, every room is the
same affine map with slope `a = δ / (2 - δ)`.  We prove:

* the constant sequence `1` is always a ray solution;
* every finite truncation with edge value `v` is the usual finite ladder
  `w_N n = 1 + a ^ (N - n) (v - 1)` (for `n ≤ N`), and for `0 ≤ δ < 1` these
  truncations converge pointwise to the constant solution `1`;
* boundedness selects the constant solution: if `0 ≤ a < 1`, every bounded ray
  solution is `1`;
* without boundedness there are other solutions: at `δ = 1/2` the strictly
  increasing unbounded sequence `w n = 1 + 3 ^ n` satisfies every room equation.

Thus the finite-chain ladder limit is not the unique ray solution; it is the
unique bounded one.  This isolates the boundary condition that the finite
acyclic theory supplies for free.
-/

namespace SafeAgents.OpenHier.InfiniteRay

open Set Function Filter Topology
open SafeAgents.OpenHier.SelfReferentialMoveLaws
open SafeAgents.OpenHier.GeneralChainLadder

/-! ### Ray equations and the affine reduction -/

/-- The uniform ray system: every room has reading weight `q` and discount `δ`,
and the leaving landing of room `n` is room `n + 1`. -/
def RayFixedPoints (q δ : ℝ) (w : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, selfRoomMap (constantProbability q) δ δ δ (w (n + 1)) (w n) = w n

/-- In uniform data the scalar room map is the affine ladder map with slope
`ladderSlope δ`. -/
theorem ray_roomMap_eq_affine {q δ outside own : ℝ} (hδ : δ ≤ 1) :
    selfRoomMap (constantProbability q) δ δ δ outside own =
      1 + ladderSlope δ * (outside - 1) := by
  rw [selfRoomMap_constantProbability_equal_eq]
  unfold ladderSlope
  have hden : 2 - δ ≠ 0 := (two_sub_pos hδ).ne'
  field_simp [hden]

/-- A ray solution is exactly an affine recurrence with slope `ladderSlope δ`. -/
theorem rayFixedPoints_iff_affine {q δ : ℝ} (hδ : δ ≤ 1) {w : ℕ → ℝ} :
    RayFixedPoints q δ w ↔
      ∀ n : ℕ, w n = 1 + ladderSlope δ * (w (n + 1) - 1) := by
  constructor
  · intro h n
    have hn := h n
    rw [ray_roomMap_eq_affine hδ] at hn
    exact hn.symm
  · intro h n
    rw [ray_roomMap_eq_affine hδ]
    exact (h n).symm

/-- The constant all-ones family solves every uniform ray. -/
theorem rayFixedPoints_one (q δ : ℝ) : RayFixedPoints q δ (fun _ => 1) := by
  intro n
  simp [selfRoomMap, roomValueMap]

/-- The difference from `1` decays by one factor of `ladderSlope δ` per step. -/
theorem rayFixedPoints_sub_one_succ {q δ : ℝ} (hδ : δ ≤ 1) {w : ℕ → ℝ}
    (hw : RayFixedPoints q δ w) (n : ℕ) :
    w n - 1 = ladderSlope δ * (w (n + 1) - 1) := by
  have hn := (rayFixedPoints_iff_affine hδ).1 hw n
  linarith

/-- Iterating the affine recurrence `m` steps. -/
theorem rayFixedPoints_iterate_sub_one {q δ : ℝ} (hδ : δ ≤ 1) {w : ℕ → ℝ}
    (hw : RayFixedPoints q δ w) (n m : ℕ) :
    w n - 1 = (ladderSlope δ) ^ m * (w (n + m) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        w n - 1 = (ladderSlope δ) ^ m * (w (n + m) - 1) := ih
        _ = (ladderSlope δ) ^ m *
              (ladderSlope δ * (w (n + m + 1) - 1)) := by
              rw [rayFixedPoints_sub_one_succ hδ hw (n + m)]
        _ = (ladderSlope δ) ^ (m + 1) * (w (n + (m + 1)) - 1) := by
              rw [pow_succ]
              ring_nf

/-! ### Finite truncations of the ray -/

/-- The value at ray room `n` in the finite truncation with `N` rooms
`0, ..., N - 1` and terminal edge value `v` at coordinate `N`.
Rooms at or beyond the truncation boundary are set to the neutral value `1`. -/
noncomputable def rayTruncValue (δ v : ℝ) (N n : ℕ) : ℝ :=
  if h : n ≤ N then ladderValue N δ v ⟨n, Nat.lt_succ_of_le h⟩ else 1

/-- Explicit ladder formula for every room inside the truncation. -/
theorem rayTruncValue_eq {δ v : ℝ} (N n : ℕ) (hn : n ≤ N) :
    rayTruncValue δ v N n =
      1 + (ladderSlope δ) ^ (N - n) * (v - 1) := by
  simp [rayTruncValue, hn, ladderValue]

/-- Every room strictly inside the finite truncation satisfies the ray
equation, with its successor value supplied by the next coordinate (or the
terminal edge when it is the last room). -/
theorem rayTruncValue_fixed {q δ v : ℝ} (hδ : δ ≤ 1) {N n : ℕ} (hn : n < N) :
    selfRoomMap (constantProbability q) δ δ δ
        (rayTruncValue δ v N (n + 1)) (rayTruncValue δ v N n) =
      rayTruncValue δ v N n := by
  have h1 : n ≤ N := le_of_lt hn
  have h2 : n + 1 ≤ N := hn
  simp only [rayTruncValue, h1, h2]
  have hfix := ladderValue_fixed (q := q) (v := v) hδ ⟨n, hn⟩
  simpa [Fin.succ, Fin.castSucc] using hfix

/-- For a contracting uniform slope, finite truncations of the ray converge
pointwise to the constant solution `1`. -/
theorem rayTruncValue_tendsto_one {δ v : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (n : ℕ) :
    Tendsto (fun N : ℕ => rayTruncValue δ v N n) atTop (𝓝 1) := by
  have hδle : δ ≤ 1 := le_of_lt hδ1
  have hden : 0 < 2 - δ := two_sub_pos hδle
  have ha0 : 0 ≤ ladderSlope δ := div_nonneg hδ0 hden.le
  have ha1 : ladderSlope δ < 1 := by
    unfold ladderSlope
    rw [div_lt_one hden]
    linarith
  have hpow : Tendsto (fun N : ℕ => (ladderSlope δ) ^ (N - n)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).comp
      (tendsto_sub_atTop_nat n)
  have hlimit : Tendsto
      (fun N : ℕ => 1 + (ladderSlope δ) ^ (N - n) * (v - 1)) atTop (𝓝 1) := by
    simpa using (hpow.mul_const (v - 1)).const_add 1
  refine hlimit.congr' ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  exact (rayTruncValue_eq N n hN).symm

/-! ### Bounded uniqueness on the ray -/

/-- A ray solution bounded relative to `1` is the constant solution when the
uniform slope is contracting. -/
theorem rayFixedPoints_bounded_unique {q δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {w : ℕ → ℝ} (hw : RayFixedPoints q δ w)
    (hb : ∃ B : ℝ, ∀ n : ℕ, |w n - 1| ≤ B) :
    w = fun _ => 1 := by
  have hδle : δ ≤ 1 := le_of_lt hδ1
  have hden : 0 < 2 - δ := two_sub_pos hδle
  have ha0 : 0 ≤ ladderSlope δ := div_nonneg hδ0 hden.le
  have ha1 : ladderSlope δ < 1 := by
    unfold ladderSlope
    rw [div_lt_one hden]
    linarith
  obtain ⟨B, hB⟩ := hb
  funext n
  have hiter := rayFixedPoints_iterate_sub_one hδle hw n
  have hbound (m : ℕ) : |w n - 1| ≤ (ladderSlope δ) ^ m * B := by
    rw [hiter m, abs_mul, abs_pow, abs_of_nonneg ha0]
    exact mul_le_mul_of_nonneg_left (hB (n + m)) (pow_nonneg ha0 m)
  have hlim : Tendsto (fun m : ℕ => (ladderSlope δ) ^ m * B) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const B
  have hzero : |w n - 1| ≤ 0 :=
    ge_of_tendsto hlim (Filter.Eventually.of_forall hbound)
  have habs : |w n - 1| = 0 := le_antisymm hzero (abs_nonneg _)
  have : w n - 1 = 0 := abs_eq_zero.1 habs
  linarith

/-! ### An unbounded second ray solution -/

/-- The explicit unbounded ray solution at discount `1/2`. -/
noncomputable def rayUnbounded (n : ℕ) : ℝ := 1 + (3 : ℝ) ^ n

/-- `1 + 3 ^ n` satisfies every room equation at discount `1/2`. -/
theorem rayUnbounded_fixed (q : ℝ) : RayFixedPoints q (1 / 2) rayUnbounded := by
  intro n
  rw [ray_roomMap_eq_affine (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  unfold rayUnbounded
  unfold ladderSlope
  norm_num
  rw [pow_succ]
  ring

/-- The unbounded solution is positive at every room. -/
theorem rayUnbounded_pos (n : ℕ) : 0 < rayUnbounded n := by
  unfold rayUnbounded
  positivity

/-- The unbounded solution differs from the constant solution already at room
zero. -/
theorem rayUnbounded_ne_one : rayUnbounded ≠ fun _ : ℕ => (1 : ℝ) := by
  intro h
  have h0 := congrFun h 0
  simp [rayUnbounded] at h0

/-- Unboundedness of the second solution: no finite bound on the distance from
`1` holds. -/
theorem rayUnbounded_not_bounded :
    ¬ ∃ B : ℝ, ∀ n : ℕ, |rayUnbounded n - 1| ≤ B := by
  rintro ⟨B, hB⟩
  have hB' : ∀ n : ℕ, (3 : ℝ) ^ n ≤ B := by
    intro n
    have h := hB n
    have hdiff : rayUnbounded n - 1 = (3 : ℝ) ^ n := by
      unfold rayUnbounded; ring
    rw [hdiff, abs_of_nonneg (by positivity)] at h
    exact h
  have htop : Tendsto (fun n : ℕ => (3 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
  obtain ⟨n, hn⟩ := (htop.eventually (eventually_gt_atTop B)).exists
  exact lt_irrefl _ (lt_of_le_of_lt (hB' n) hn)

/-- **Non-uniqueness on the infinite ray.**  At discount `1/2` there are two
distinct positive ray solutions: the constant solution `1` and the unbounded
solution `1 + 3 ^ n`. -/
theorem rayFixedPoints_nonunique (q : ℝ) :
    ∃ w w' : ℕ → ℝ,
      RayFixedPoints q (1 / 2) w ∧ RayFixedPoints q (1 / 2) w' ∧
        (∀ n, 0 < w n) ∧ (∀ n, 0 < w' n) ∧ w ≠ w' := by
  refine ⟨fun _ => 1, rayUnbounded, rayFixedPoints_one q (1 / 2),
    rayUnbounded_fixed q, ?_, rayUnbounded_pos, ?_⟩
  · intro n; norm_num
  · exact rayUnbounded_ne_one.symm

end SafeAgents.OpenHier.InfiniteRay
