import SafeAgents.Steer.StrategicForm

/-!
# One robot: the goal that is hardest to reach counts once more

The steerability `S` of one robot is singled out by six axioms and a unit
(`SafeAgents/Steer/StrategicForm.lean`). One of them says that what two lists of goals share does
not matter for which of the two is worse. This file shows that it cannot be left out: a goal may
count for more if it is the hardest one.

* `steerHardest w`: the sum of the `log₂ x_i` with the weight `1 − w`, plus `log₂` of the least
  capability with the weight `w`. For `w = 1/2` it is `(∑ log₂ x_i + log₂ min x_i)/2`: the hardest
  goal counts twice as much as every other one.
* **`steerHardest_verdicts`: for `0 < w < 1` it meets every other axiom and the unit, and it fails
  this one.** Example for `w = 1/2`: the capabilities `(1, 1/32)` are worse than `(1/8, 1/8)` if
  both lists have a third goal that is certain, and better if both have a third goal of capability
  `1/32`.
* `steerHardest_shift`: a discount of all capabilities by `γ` shifts it by
  `((1 − w) n + w) log₂ γ`, where `n` is the number of goals. So the shift reads the length of the
  list only (`Trial/Steer/VersionsDelay.lean`).

Definitions: `steerHardest`.
-/

namespace SafeAgents

namespace Steerability

open Set

/-- **The sum form in which the hardest goal counts once more**, with the weight `w`.

* `w`: the weight of the hardest goal; 0 gives `steerInf`, 1 gives `steerMin`
* `caps`: the capabilities

The result is a real number. -/
noncomputable def steerHardest (w : ℝ) (caps : List ℝ) : ℝ :=
  (1 - w) * steerInf caps + w * steerMin caps

/-! ### The least capability and the sum -/

/-- the least capability is the member that lies below all others.

* `l`, `m`: the list and a number (implicit)
* `hm`, `h`: it is a member, and it is at most every member

The result is the equation. -/
theorem steerMinCount_unique {l : List ℝ} {m : ℝ} (hm : m ∈ l) (h : ∀ x ∈ l, m ≤ x) :
    steerMinCount l = m :=
  le_antisymm (minD_le_member 1 l m hm) (h _ (minD_attained 1 l (List.ne_nil_of_mem hm)))

/-- the least capability does not read the order of the list.

* `l`, `l'`, `h`: two lists (implicit), one a rearrangement of the other

The result is the equation. -/
theorem steerMinCount_perm {l l' : List ℝ} (h : l.Perm l') :
    steerMinCount l = steerMinCount l' := by
  rcases eq_or_ne l' [] with rfl | hne
  · rw [h.eq_nil]
  · exact steerMinCount_unique (h.mem_iff.2 (minD_attained 1 l' hne)) fun x hx =>
      minD_le_member 1 l' x (h.mem_iff.1 hx)

/-- a further goal that is certain does not change the least capability.

* `l`, `hne`, `hl`: a list of capabilities (implicit) that is not empty

The result is the equation. -/
theorem steerMinCount_append_one {l : List ℝ} (hne : l ≠ []) (hl : ValuesIn (Ioc 0 1) l) :
    steerMinCount (l ++ [1]) = steerMinCount l :=
  steerMinCount_unique (List.mem_append_left _ (minD_attained 1 l hne)) fun x hx => by
    rcases List.mem_append.1 hx with h | h
    · exact minD_le_member 1 l x h
    · rw [List.mem_singleton.1 h]
      exact (hl _ (minD_attained 1 l hne)).2

/-- a common factor is a factor of the least capability.

* `γ`, `hγ`: the factor (implicit), positive
* `l`, `hne`: a list (implicit) that is not empty

The result is the equation. -/
theorem steerMinCount_map_mul {γ : ℝ} (hγ : 0 < γ) {l : List ℝ} (hne : l ≠ []) :
    steerMinCount (l.map (γ * ·)) = γ * steerMinCount l :=
  steerMinCount_unique (List.mem_map_of_mem (minD_attained 1 l hne)) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact mul_le_mul_of_nonneg_left (minD_le_member 1 l y hy) hγ.le

/-- a common factor adds its logarithm for every goal to the sum.

* `γ`, `hγ`: the factor (implicit), positive
* `l`: the list, with the proof that its members are positive

The result is the equation. -/
theorem steerInf_map_mul {γ : ℝ} (hγ : 0 < γ) : ∀ l : List ℝ, (∀ x ∈ l, 0 < x) →
    steerInf (l.map (γ * ·)) = steerInf l + l.length * Real.logb 2 γ
  | [], _ => by simp [steerInf]
  | x :: l, h => by
    have ih := steerInf_map_mul hγ l fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [steerInf, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih, Real.logb_mul hγ.ne' (h x List.mem_cons_self).ne']
    push_cast
    ring

/-- **A discount shifts this version by an amount that reads the number of goals only.**

* `w`: the weight of the hardest goal
* `γ`, `hγ`: the discount factor (implicit), positive
* `l`, `hne`, `hl`: a list of capabilities (implicit) that is not empty

The result is the equation. -/
theorem steerHardest_shift (w : ℝ) {γ : ℝ} (hγ : 0 < γ) {l : List ℝ} (hne : l ≠ [])
    (hl : ValuesIn (Ioc 0 1) l) : steerHardest w (l.map (γ * ·)) =
      steerHardest w l + ((1 - w) * l.length + w) * Real.logb 2 γ := by
  have h0 : 0 < steerMinCount l := (hl _ (minD_attained 1 l hne)).1
  rw [steerHardest, steerHardest, steerInf_map_mul hγ l fun x hx => (hl x hx).1, steerMin,
    steerMin, steerMinCount_map_mul hγ hne, Real.logb_mul hγ.ne' h0.ne']
  ring

/-! ### The verdicts -/

/-- the sum form meets all axioms.

The result is `PrevAxioms steerInf`. -/
theorem prevAxioms_steerInf : PrevAxioms steerInf :=
  prevForm_iff.1 (Or.inr ⟨1, one_pos, fun _ _ _ => (one_mul _).symm⟩)

/-- for a single goal this version is the logarithm of its capability.

* `w`: the weight of the hardest goal
* `x`: the capability

The result is the equation. -/
theorem steerHardest_single (w x : ℝ) : steerHardest w [x] = Real.logb 2 x := by
  rw [steerHardest, steerMin, steerMinCount_unique (m := x) (by simp) (by simp)]
  simp only [steerInf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **What two lists share matters for this version.** With `b = 1/(2 − w/2)`, the capabilities
`(1, 1/2)` are worse than `(2^(−b), 2^(−b))` beside a goal that is certain, and better beside a goal
of capability 1/2.

* `w`, `h0`, `h1`: the weight of the hardest goal (implicit), `0 < w < 1`

The result is that the axiom fails. -/
theorem steerHardest_not_sI3 {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    ¬ AxiomSP3a (Ioc 0 1) (steerHardest w) := fun h => by
  -- `x = 2^(−b)` with `1/2 < b < 1/(2 − w)`
  set b : ℝ := 1 / (2 - w / 2) with hb
  have hd : 0 < 2 - w / 2 := by linarith
  have hb1 : (2 - w / 2) * b = 1 := mul_one_div_cancel hd.ne'
  have hb0 : 0 < b := one_div_pos.2 hd
  have hb2 : b < 1 := by nlinarith
  set x : ℝ := (2 : ℝ) ^ (-b) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos two_pos _
  have hx1 : x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)
  have hxh : 1 / 2 ≤ x := by
    rw [hx, show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div]]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  have lx : Real.logb 2 x = -b := by
    rw [hx, Real.logb_rpow two_pos (by norm_num)]
  have lh : Real.logb 2 (1 / 2) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have m1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have mh : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have mx : x ∈ Ioc (0 : ℝ) 1 := ⟨hx0, hx1⟩
  have v2 : ∀ a c : ℝ, a ∈ Ioc (0 : ℝ) 1 → c ∈ Ioc (0 : ℝ) 1 → ValuesIn (Ioc 0 1) [a, c] :=
    fun a c ha hc y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ha
      · rw [List.mem_singleton.1 hy]; exact hc
  have hS : ∀ a c z m : ℝ, m ∈ [a, c, z] → (∀ y ∈ [a, c, z], m ≤ y) → steerHardest w [a, c, z] =
      (1 - w) * (Real.logb 2 a + Real.logb 2 c + Real.logb 2 z) + w * Real.logb 2 m :=
    fun a c z m hm hle => by
      rw [steerHardest, steerMin, steerMinCount_unique hm hle]
      simp only [steerInf, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  have key := h [1, 1 / 2] [] [x, x] [] 1 (1 / 2) rfl rfl (v2 _ _ m1 mh) (by simp [ValuesIn])
    (v2 _ _ mx mx) (by simp [ValuesIn]) m1 mh
  simp only [List.cons_append, List.nil_append] at key
  rw [hS 1 (1 / 2) 1 (1 / 2) (by simp) (by simp; norm_num),
    hS x x 1 x (by simp) (by simp [hx1]),
    hS 1 (1 / 2) (1 / 2) (1 / 2) (by simp) (by simp; norm_num),
    hS x x (1 / 2) (1 / 2) (by simp) (by
      intro y hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl <;> first | exact hxh | exact le_rfl),
    lx, lh, Real.logb_one] at key
  have k1 : (1 - w) * (0 + -1 + 0) + w * -1 < (1 - w) * (-b + -b + 0) + w * -b := by nlinarith
  have k2 := key.1 k1
  nlinarith

/-- **The verdicts for the version in which the hardest goal counts once more**: the order of the
goals does not matter; it rises with each capability and is continuous; what two lists share
matters; a goal that is certain adds nothing; delay keeps the order; single goals add up over
independent parts; the unit.

* `w`, `h0`, `h1`: the weight of the hardest goal (implicit), `0 < w < 1`

The result is the conjunction, in the order of the axioms of `PrevAxioms`. -/
theorem steerHardest_verdicts {w : ℝ} (h0 : 0 < w) (h1 : w < 1) :
    AxiomSP1a (Ioc 0 1) (steerHardest w) ∧ AxiomSP2a (Ioc 0 1) (steerHardest w) ∧
      ¬ AxiomSP3a (Ioc 0 1) (steerHardest w) ∧
      (∀ l : List ℝ, l ≠ [] → ValuesIn (Ioc 0 1) l →
        steerHardest w (l ++ [1]) = steerHardest w l) ∧
      (∀ (l l' : List ℝ) (γ : ℝ), 0 < γ → γ < 1 → l.length = l'.length →
        ValuesIn (Ioc 0 1) l → ValuesIn (Ioc 0 1) l' → steerHardest w l < steerHardest w l' →
          steerHardest w (l.map (γ * ·)) < steerHardest w (l'.map (γ * ·))) ∧
      (∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1,
        steerHardest w [x * y] = steerHardest w [x] + steerHardest w [y]) ∧
      steerHardest w [1 / 2] = -1 := by
  have hA := prevAxioms_steerInf
  refine ⟨fun l l' hl hp => ?_, ⟨fun l₁ l₂ x y h₁ h₂ hx hy hxy => ?_, fun l hl ε hε => ?_⟩,
    steerHardest_not_sI3 h0 h1, fun l hne hl => ?_, fun l l' γ hγ _ hlen hl hl' h => ?_,
    fun x hx y hy => ?_, ?_⟩
  · rw [steerHardest, steerHardest, hA.sI1 l l' hl hp, steerMin, steerMin, steerMinCount_perm hp]
  · exact add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left (hA.sI2.1 l₁ l₂ x y h₁ h₂ hx hy hxy) (by linarith))
      (mul_le_mul_of_nonneg_left (steerMin_sI2weak.1 l₁ l₂ x y h₁ h₂ hx hy hxy) h0.le)
  · obtain ⟨δ, hδ, H⟩ := hA.sI2.2 l hl ε hε
    obtain ⟨δ', hδ', H'⟩ := steerMin_sI2weak.2 l hl ε hε
    refine ⟨min δ δ', lt_min hδ hδ', fun l' hl' hn => ?_⟩
    have a1 := abs_lt.1 (H l' hl' (hn.imp fun _ _ h => lt_of_lt_of_le h (min_le_left _ _)))
    have a2 := abs_lt.1 (H' l' hl' (hn.imp fun _ _ h => lt_of_lt_of_le h (min_le_right _ _)))
    rw [steerHardest, steerHardest, abs_lt]
    constructor <;> nlinarith
  · rw [steerHardest, steerHardest, hA.sI4' l hne hl, steerMin, steerMin,
      steerMinCount_append_one hne hl]
  · have hne : l ≠ [] := by
      rintro rfl
      rw [List.length_eq_zero_iff.1 hlen.symm] at h
      exact lt_irrefl _ h
    have hne' : l' ≠ [] := by
      rintro rfl
      exact hne (List.length_eq_zero_iff.1 hlen)
    rw [steerHardest_shift w hγ hne hl, steerHardest_shift w hγ hne' hl', hlen]
    exact add_lt_add_left h _
  · rw [steerHardest_single, steerHardest_single, steerHardest_single,
      Real.logb_mul hx.1.ne' hy.1.ne']
  · rw [steerHardest_single, one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]

end Steerability

end SafeAgents
