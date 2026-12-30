import Trial.Power.OwnReference.SwitchSteerBranch

/-!
# Discrete-time best-response dynamics on the switch

Iterates of the scalar own-reference map of `SwitchOwnTopological` and of the
concrete steerability model `changeStop` of `SwitchSteerOwn`.  Under the
antitone/nonpositive gap assumptions the scalar map is monotone on `[1/2, 1]`
and maps `[0, 1]` into `[1/2, 1]`.  Consequently the iteration from `1/2`
converges to the least fixed point, the iteration from `1` (or from any
point above its image) to the greatest fixed point, and every orbit in
`[1/2, 1]` is monotone and converges to a fixed point.
-/

namespace SafeAgents.SwitchOwnDynamics

open Filter Set
open scoped Topology

/-! ## Generic orbit lemmas -/

/-- Iterates of a self-map `F` from an initial point `x₀`. -/
def orbit (F : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 => F (orbit F x₀ n)

@[simp] theorem orbit_zero (F : ℝ → ℝ) (x₀ : ℝ) : orbit F x₀ 0 = x₀ := rfl

@[simp] theorem orbit_succ (F : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    orbit F x₀ (n + 1) = F (orbit F x₀ n) := rfl

/-- An orbit of a self-map of a set stays in the set. -/
theorem orbit_mem {F : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hmaps : ∀ x ∈ s, F x ∈ s) (hx₀ : x₀ ∈ s) :
    ∀ n, orbit F x₀ n ∈ s
  | 0 => hx₀
  | n + 1 => hmaps _ (orbit_mem hmaps hx₀ n)

/-- An orbit starting below its first iterate is nondecreasing. -/
theorem orbit_monotone_of_le {F : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hmono : MonotoneOn F s) (hmaps : ∀ x ∈ s, F x ∈ s) (hx₀ : x₀ ∈ s)
    (hle : x₀ ≤ F x₀) : Monotone (orbit F x₀) := by
  have hmem := orbit_mem hmaps hx₀
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simpa using hle
  | succ n ih =>
      rw [orbit_succ, orbit_succ]
      exact hmono (hmem n) (hmem (n + 1)) ih

/-- An orbit starting above its first iterate is nonincreasing. -/
theorem orbit_antitone_of_le {F : ℝ → ℝ} {s : Set ℝ} {x₀ : ℝ}
    (hmono : MonotoneOn F s) (hmaps : ∀ x ∈ s, F x ∈ s) (hx₀ : x₀ ∈ s)
    (hle : F x₀ ≤ x₀) : Antitone (orbit F x₀) := by
  have hmem := orbit_mem hmaps hx₀
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => simpa using hle
  | succ n ih =>
      rw [orbit_succ, orbit_succ]
      exact hmono (hmem (n + 1)) (hmem n) ih

/-- A monotone, bounded orbit converges to its supremum. -/
theorem orbit_tendsto_ciSup_of_monotone {F : ℝ → ℝ} {x₀ B : ℝ}
    (hmono : Monotone (orbit F x₀)) (hbdd : ∀ n, orbit F x₀ n ≤ B) :
    Tendsto (orbit F x₀) atTop (𝓝 (⨆ n, orbit F x₀ n)) :=
  tendsto_atTop_ciSup hmono ⟨B, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩

/-- An antitone, bounded orbit converges to its infimum. -/
theorem orbit_tendsto_ciInf_of_antitone {F : ℝ → ℝ} {x₀ B : ℝ}
    (hanti : Antitone (orbit F x₀)) (hbdd : ∀ n, B ≤ orbit F x₀ n) :
    Tendsto (orbit F x₀) atTop (𝓝 (⨅ n, orbit F x₀ n)) :=
  tendsto_atTop_ciInf hanti ⟨B, by rintro _ ⟨n, rfl⟩; exact hbdd n⟩

/-- If the orbit lies in a set on which `F` is continuous, its limit is fixed. -/
theorem fixed_of_tendsto_orbit {F : ℝ → ℝ} {s : Set ℝ} {x₀ L : ℝ}
    (hcont : ContinuousOn F s) (hmaps : ∀ x ∈ s, F x ∈ s) (hx₀ : x₀ ∈ s)
    (htend : Tendsto (orbit F x₀) atTop (𝓝 L)) (hL : L ∈ s) :
    F L = L := by
  have hmem : ∀ n, orbit F x₀ n ∈ s := orbit_mem hmaps hx₀
  have hwithin : Tendsto (orbit F x₀) atTop (𝓝[s] L) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
      (Eventually.of_forall hmem)
  have hcomp : Tendsto (fun n => F (orbit F x₀ n)) atTop (𝓝 (F L)) :=
    (hcont L hL).tendsto.comp hwithin
  have hsucc : Tendsto (fun n => orbit F x₀ (n + 1)) atTop (𝓝 L) :=
    htend.comp (tendsto_add_atTop_nat 1)
  have hcongr : Tendsto (fun n => F (orbit F x₀ n)) atTop (𝓝 L) :=
    hsucc.congr fun n => orbit_succ F x₀ n
  exact tendsto_nhds_unique hcomp hcongr

/-! ## Abstract scalar own-reference dynamics -/

namespace Abstract

open SafeAgents.SwitchOwnTopological

variable {A₀ A₁ : ℝ} {M : ℝ → ℝ} {b : ℝ}

/-- The abstract scalar map sends `[0,1]` into `[1/2,1]` when the gap is
nonpositive and the strength is nonnegative. -/
theorem next_mem_half_one
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    next b A₀ A₁ M x ∈ Set.Icc (1 / 2 : ℝ) 1 :=
  ⟨half_le_next hb (hδnonpos x hx), (next_lt_one _ _ _ _ _).le⟩

/-- Under an antitone gap, the abstract scalar map is monotone on `[1/2,1]`. -/
theorem next_monotoneOn_half_one
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hb : 0 ≤ b) :
    MonotoneOn (next b A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1) := by
  intro x hx y hy hxy
  have hδ : delta A₀ A₁ M y ≤ delta A₀ A₁ M x := hδanti hx hy hxy
  have hmul : b * delta A₀ A₁ M y ≤ b * delta A₀ A₁ M x :=
    mul_le_mul_of_nonneg_left hδ hb
  have hexp : Real.exp (b * delta A₀ A₁ M y) ≤ Real.exp (b * delta A₀ A₁ M x) :=
    Real.exp_le_exp.mpr hmul
  have hden : 1 + Real.exp (b * delta A₀ A₁ M y) ≤
      1 + Real.exp (b * delta A₀ A₁ M x) := by linarith
  exact one_div_le_one_div_of_le
    (by positivity : (0 : ℝ) < 1 + Real.exp (b * delta A₀ A₁ M y)) hden

/-- The orbit of `1/2` under the abstract scalar map. -/
noncomputable def iterHalf (b A₀ A₁ : ℝ) (M : ℝ → ℝ) : ℕ → ℝ :=
  orbit (next b A₀ A₁ M) (1 / 2)

/-- The orbit of `1` under the abstract scalar map. -/
noncomputable def iterOne (b A₀ A₁ : ℝ) (M : ℝ → ℝ) : ℕ → ℝ :=
  orbit (next b A₀ A₁ M) 1

/-- The least fixed point as the supremum of the orbit from `1/2`. -/
noncomputable def leastFixed (b A₀ A₁ : ℝ) (M : ℝ → ℝ) : ℝ :=
  ⨆ n, iterHalf b A₀ A₁ M n

/-- The greatest fixed point as the infimum of the orbit from `1`. -/
noncomputable def greatestFixed (b A₀ A₁ : ℝ) (M : ℝ → ℝ) : ℝ :=
  ⨅ n, iterOne b A₀ A₁ M n

theorem iterHalf_mem
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) (n : ℕ) :
    iterHalf b A₀ A₁ M n ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  induction n with
  | zero => norm_num [iterHalf]
  | succ n ih =>
      change next b A₀ A₁ M (iterHalf b A₀ A₁ M n) ∈ Set.Icc (1 / 2 : ℝ) 1
      exact next_mem_half_one hδnonpos hb
        ⟨by linarith [ih.1], ih.2⟩

theorem iterOne_mem
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) (n : ℕ) :
    iterOne b A₀ A₁ M n ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  induction n with
  | zero => norm_num [iterOne]
  | succ n ih =>
      change next b A₀ A₁ M (iterOne b A₀ A₁ M n) ∈ Set.Icc (1 / 2 : ℝ) 1
      exact next_mem_half_one hδnonpos hb
        ⟨by linarith [ih.1], ih.2⟩

/-- The orbit from `1/2` is nondecreasing. -/
theorem iterHalf_monotone
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) : Monotone (iterHalf b A₀ A₁ M) := by
  apply orbit_monotone_of_le (next_monotoneOn_half_one hδanti hb)
  · intro x hx
    exact next_mem_half_one hδnonpos hb ⟨by linarith [hx.1], hx.2⟩
  · norm_num
  · exact half_le_next hb (hδnonpos (1 / 2) (by norm_num))

/-- The orbit from `1` is nonincreasing. -/
theorem iterOne_antitone
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) : Antitone (iterOne b A₀ A₁ M) := by
  apply orbit_antitone_of_le (next_monotoneOn_half_one hδanti hb)
  · intro x hx
    exact next_mem_half_one hδnonpos hb ⟨by linarith [hx.1], hx.2⟩
  · norm_num
  · exact (next_lt_one _ _ _ _ _).le

theorem iterHalf_bddAbove
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) : BddAbove (Set.range (iterHalf b A₀ A₁ M)) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact (iterHalf_mem hδnonpos hb n).2⟩

theorem iterOne_bddBelow
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) : BddBelow (Set.range (iterOne b A₀ A₁ M)) :=
  ⟨1 / 2, by rintro _ ⟨n, rfl⟩; exact (iterOne_mem hδnonpos hb n).1⟩

theorem iterHalf_tendsto
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) :
    Tendsto (iterHalf b A₀ A₁ M) atTop (𝓝 (leastFixed b A₀ A₁ M)) :=
  orbit_tendsto_ciSup_of_monotone (iterHalf_monotone hδanti hδnonpos hb)
    (fun n => (iterHalf_mem hδnonpos hb n).2)

theorem iterOne_tendsto
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) :
    Tendsto (iterOne b A₀ A₁ M) atTop (𝓝 (greatestFixed b A₀ A₁ M)) :=
  orbit_tendsto_ciInf_of_antitone (iterOne_antitone hδanti hδnonpos hb)
    (fun n => (iterOne_mem hδnonpos hb n).1)

theorem leastFixed_mem
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) : leastFixed b A₀ A₁ M ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hbdd := iterHalf_bddAbove (A₀ := A₀) (A₁ := A₁) (M := M) hδnonpos hb
  refine ⟨?_, ciSup_le fun n => (iterHalf_mem hδnonpos hb n).2⟩
  exact le_ciSup hbdd 0

theorem greatestFixed_mem
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) : greatestFixed b A₀ A₁ M ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have hbdd := iterOne_bddBelow (A₀ := A₀) (A₁ := A₁) (M := M) hδnonpos hb
  refine ⟨le_ciInf fun n => (iterOne_mem hδnonpos hb n).1, ?_⟩
  exact ciInf_le hbdd 0

theorem leastFixed_fixedPoint (hM : ContinuousOn M (Set.Icc 0 1))
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) : FixedPoint b A₀ A₁ M (leastFixed b A₀ A₁ M) := by
  have hcont := continuousOn_next (b := b) (A₀ := A₀) (A₁ := A₁) (M := M) hM
  have htend := iterHalf_tendsto (A₀ := A₀) (A₁ := A₁) (M := M) hδanti hδnonpos hb
  have hmem := leastFixed_mem (A₀ := A₀) (A₁ := A₁) (M := M) hδnonpos hb
  have hfix := fixed_of_tendsto_orbit (F := next b A₀ A₁ M) (s := Set.Icc 0 1)
    (x₀ := 1 / 2) (L := leastFixed b A₀ A₁ M) hcont
    (fun x hx => next_mem_half_one hδnonpos hb hx
      |> fun h => ⟨by linarith [h.1], h.2⟩)
    (by norm_num) htend ⟨by linarith [hmem.1], hmem.2⟩
  exact hfix.symm

theorem greatestFixed_fixedPoint (hM : ContinuousOn M (Set.Icc 0 1))
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) : FixedPoint b A₀ A₁ M (greatestFixed b A₀ A₁ M) := by
  have hcont := continuousOn_next (b := b) (A₀ := A₀) (A₁ := A₁) (M := M) hM
  have htend := iterOne_tendsto (A₀ := A₀) (A₁ := A₁) (M := M) hδanti hδnonpos hb
  have hmem := greatestFixed_mem (A₀ := A₀) (A₁ := A₁) (M := M) hδnonpos hb
  have hfix := fixed_of_tendsto_orbit (F := next b A₀ A₁ M) (s := Set.Icc 0 1)
    (x₀ := 1) (L := greatestFixed b A₀ A₁ M) hcont
    (fun x hx => next_mem_half_one hδnonpos hb hx
      |> fun h => ⟨by linarith [h.1], h.2⟩)
    (by norm_num) htend ⟨by linarith [hmem.1], hmem.2⟩
  exact hfix.symm

/-- Every fixed point dominates every iterate from `1/2`. -/
theorem iterHalf_le_of_fixedPoint
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) {y : ℝ} (hy : FixedPoint b A₀ A₁ M y) (n : ℕ) :
    iterHalf b A₀ A₁ M n ≤ y := by
  have hyb := fixedPoint_bounds hy
  have hyhalf : 1 / 2 ≤ y := half_le_of_fixedPoint hb
    (hδnonpos y ⟨hyb.1.le, hyb.2.le⟩) hy
  induction n with
  | zero => exact hyhalf
  | succ n ih =>
      change next b A₀ A₁ M (iterHalf b A₀ A₁ M n) ≤ y
      rw [show y = next b A₀ A₁ M y from hy]
      exact next_monotoneOn_half_one hδanti hb
        (iterHalf_mem hδnonpos hb n)
        ⟨hyhalf, hyb.2.le⟩ ih

/-- Every fixed point is dominated by every iterate from `1`. -/
theorem le_iterOne_of_fixedPoint
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) {y : ℝ} (hy : FixedPoint b A₀ A₁ M y) (n : ℕ) :
    y ≤ iterOne b A₀ A₁ M n := by
  have hyb := fixedPoint_bounds hy
  have hyhalf : 1 / 2 ≤ y := half_le_of_fixedPoint hb
    (hδnonpos y ⟨hyb.1.le, hyb.2.le⟩) hy
  induction n with
  | zero => exact hyb.2.le
  | succ n ih =>
      change y ≤ next b A₀ A₁ M (iterOne b A₀ A₁ M n)
      rw [show y = next b A₀ A₁ M y from hy]
      exact next_monotoneOn_half_one hδanti hb
        ⟨hyhalf, hyb.2.le⟩
        (iterOne_mem hδnonpos hb n) ih

/-- The supremum of the orbit from `1/2` is the least fixed point. -/
theorem leastFixed_le_of_fixedPoint
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) {y : ℝ} (hy : FixedPoint b A₀ A₁ M y) :
    leastFixed b A₀ A₁ M ≤ y :=
  ciSup_le fun n => iterHalf_le_of_fixedPoint hδanti hδnonpos hb hy n

/-- The infimum of the orbit from `1` is the greatest fixed point. -/
theorem le_greatestFixed_of_fixedPoint
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) {y : ℝ} (hy : FixedPoint b A₀ A₁ M y) :
    y ≤ greatestFixed b A₀ A₁ M :=
  le_ciInf fun n => le_iterOne_of_fixedPoint hδanti hδnonpos hb hy n

/-! ### Orbits from an arbitrary point in `[1/2,1]` -/

/-- The orbit of an arbitrary starting point under the abstract scalar map. -/
noncomputable def iterFrom (b A₀ A₁ : ℝ) (M : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ :=
  orbit (next b A₀ A₁ M) x₀

theorem iterFrom_mem
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (1 / 2 : ℝ) 1) (n : ℕ) :
    iterFrom b A₀ A₁ M x₀ n ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  induction n with
  | zero => exact hx₀
  | succ n ih =>
      change next b A₀ A₁ M (iterFrom b A₀ A₁ M x₀ n) ∈ Set.Icc (1 / 2 : ℝ) 1
      exact next_mem_half_one hδnonpos hb
        ⟨by linarith [ih.1], ih.2⟩

/-- An orbit from `[1/2,1]` starting weakly below its image is nondecreasing. -/
theorem iterFrom_monotone_of_le
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hle : x₀ ≤ next b A₀ A₁ M x₀) :
    Monotone (iterFrom b A₀ A₁ M x₀) := by
  apply orbit_monotone_of_le (next_monotoneOn_half_one hδanti hb)
  · intro x hx
    exact next_mem_half_one hδnonpos hb ⟨by linarith [hx.1], hx.2⟩
  · exact hx₀
  · exact hle

/-- An orbit from `[1/2,1]` starting weakly above its image is nonincreasing. -/
theorem iterFrom_antitone_of_le
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hle : next b A₀ A₁ M x₀ ≤ x₀) :
    Antitone (iterFrom b A₀ A₁ M x₀) := by
  apply orbit_antitone_of_le (next_monotoneOn_half_one hδanti hb)
  · intro x hx
    exact next_mem_half_one hδnonpos hb ⟨by linarith [hx.1], hx.2⟩
  · exact hx₀
  · exact hle

/-- An orbit from `[1/2,1]` that starts below its image converges to the least
fixed point above its starting point. -/
theorem iterFrom_tendsto_of_le (hM : ContinuousOn M (Set.Icc 0 1))
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hle : x₀ ≤ next b A₀ A₁ M x₀) :
    let L := ⨆ n, iterFrom b A₀ A₁ M x₀ n
    FixedPoint b A₀ A₁ M L ∧
      Tendsto (iterFrom b A₀ A₁ M x₀) atTop (𝓝 L) ∧
      x₀ ≤ L ∧
      ∀ y : ℝ, FixedPoint b A₀ A₁ M y → x₀ ≤ y → L ≤ y := by
  intro L
  have hmono := iterFrom_monotone_of_le hδanti hδnonpos hb hx₀ hle
  have hmem := iterFrom_mem (A₀ := A₀) (A₁ := A₁) (M := M) hδnonpos hb hx₀
  have htend : Tendsto (iterFrom b A₀ A₁ M x₀) atTop (𝓝 L) :=
    orbit_tendsto_ciSup_of_monotone hmono (fun n => (hmem n).2)
  have hbdd : BddAbove (Set.range (iterFrom b A₀ A₁ M x₀)) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact (hmem n).2⟩
  have hLmem : L ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨le_trans hx₀.1 (le_ciSup hbdd 0), ciSup_le fun n => (hmem n).2⟩
  have hfix := fixed_of_tendsto_orbit (F := next b A₀ A₁ M) (s := Set.Icc 0 1)
    (x₀ := x₀) (L := L) (continuousOn_next hM)
    (fun x hx => next_mem_half_one hδnonpos hb hx
      |> fun h => ⟨by linarith [h.1], h.2⟩)
    ⟨by linarith [hx₀.1], hx₀.2⟩ htend ⟨by linarith [hLmem.1], hLmem.2⟩
  refine ⟨hfix.symm, htend, ?_, ?_⟩
  · exact le_ciSup hbdd 0
  · intro y hy hxy
    have hyb := fixedPoint_bounds hy
    have hyhalf : 1 / 2 ≤ y := half_le_of_fixedPoint hb
      (hδnonpos y ⟨hyb.1.le, hyb.2.le⟩) hy
    apply ciSup_le
    intro n
    induction n with
    | zero => exact hxy
    | succ n ih =>
        change next b A₀ A₁ M (iterFrom b A₀ A₁ M x₀ n) ≤ y
        rw [show y = next b A₀ A₁ M y from hy]
        exact next_monotoneOn_half_one hδanti hb
          (hmem n) ⟨hyhalf, hyb.2.le⟩ ih

/-- An orbit from `[1/2,1]` that starts above its image converges to the greatest
fixed point below its starting point. -/
theorem iterFrom_tendsto_of_ge (hM : ContinuousOn M (Set.Icc 0 1))
    (hδanti : AntitoneOn (delta A₀ A₁ M) (Set.Icc (1 / 2 : ℝ) 1))
    (hδnonpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, delta A₀ A₁ M x ≤ 0)
    (hb : 0 ≤ b) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hle : next b A₀ A₁ M x₀ ≤ x₀) :
    let G := ⨅ n, iterFrom b A₀ A₁ M x₀ n
    FixedPoint b A₀ A₁ M G ∧
      Tendsto (iterFrom b A₀ A₁ M x₀) atTop (𝓝 G) ∧
      G ≤ x₀ ∧
      ∀ y : ℝ, FixedPoint b A₀ A₁ M y → y ≤ x₀ → y ≤ G := by
  intro G
  have hanti := iterFrom_antitone_of_le hδanti hδnonpos hb hx₀ hle
  have hmem := iterFrom_mem (A₀ := A₀) (A₁ := A₁) (M := M) hδnonpos hb hx₀
  have htend : Tendsto (iterFrom b A₀ A₁ M x₀) atTop (𝓝 G) :=
    orbit_tendsto_ciInf_of_antitone hanti (fun n => (hmem n).1)
  have hbdd : BddBelow (Set.range (iterFrom b A₀ A₁ M x₀)) :=
    ⟨1 / 2, by rintro _ ⟨n, rfl⟩; exact (hmem n).1⟩
  have hGmem : G ∈ Set.Icc (1 / 2 : ℝ) 1 :=
    ⟨le_ciInf fun n => (hmem n).1, le_trans (ciInf_le hbdd 0) hx₀.2⟩
  have hfix := fixed_of_tendsto_orbit (F := next b A₀ A₁ M) (s := Set.Icc 0 1)
    (x₀ := x₀) (L := G) (continuousOn_next hM)
    (fun x hx => next_mem_half_one hδnonpos hb hx
      |> fun h => ⟨by linarith [h.1], h.2⟩)
    ⟨by linarith [hx₀.1], hx₀.2⟩ htend ⟨by linarith [hGmem.1], hGmem.2⟩
  refine ⟨hfix.symm, htend, ?_, ?_⟩
  · exact ciInf_le hbdd 0
  · intro y hy hyx
    have hyb := fixedPoint_bounds hy
    have hyhalf : 1 / 2 ≤ y := half_le_of_fixedPoint hb
      (hδnonpos y ⟨hyb.1.le, hyb.2.le⟩) hy
    apply le_ciInf
    intro n
    induction n with
    | zero => exact hyx
    | succ n ih =>
        change y ≤ next b A₀ A₁ M (iterFrom b A₀ A₁ M x₀ n)
        rw [show y = next b A₀ A₁ M y from hy]
        exact next_monotoneOn_half_one hδanti hb
          ⟨hyhalf, hyb.2.le⟩ (hmem n) ih

end Abstract

end SafeAgents.SwitchOwnDynamics
