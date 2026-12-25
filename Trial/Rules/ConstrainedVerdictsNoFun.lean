import Trial.Rules.ConstrainedVerdictsNo

/-!
# Which axioms the references that are given by a function fail (trial)

Statement 4 of the work on constrained rules, last part: `powerOnly`, `softMaxRef`, `softMeanRef`
and `stateLevel` on three actions, for **all** numbers with the signs of `Par.Ok`. The table is in
`Trial/Rules/ConstrainedVerdictsYes.lean`.

All four fail (K4), the true level, by the exclusion theorem `not_K1_K3_K4`: they are defined
everywhere and their reference does not move with the assistance values. So (K7), (K9) and (K10)
fail in the reading `actual`, although they hold for the reference that the rule uses:

* (K7): no action brings a decline from people's long-term power, and still not only assistance
  counts, because the reference is higher (`not_K7_actual`, `powerOnly_not_K7`);
* (K9): people's long-term power is at `L_crit`, and assistance counts all the same
  (`not_K9_actual`);
* (K10): an action brings a decline from people's long-term power that the rule does not see, or
  does not weigh enough (`not_K10_actual`, `not_K10_actual_far`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents.Constrained

open Set

/-! ### Power only -/

/-- **`powerOnly` fails (K5)**: it reads the present function.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is that (K5) fails. -/
theorem powerOnly_not_K5 {P : Par} (hP : P.Ok) :
    ¬ AxiomK5 (familyRule (A := Fin 3) powerOnly P) := by
  intro h
  have hb := (base_ge hP).1
  obtain ⟨r', hr', h'⟩ := h (pairPoint P.base (P.base + 1) 0 0 (fun _ => P.base) 0)
    (pairPoint_ok continuous_const) (fun _ => P.base + 1) (pairPoint_ok continuous_const) P.base _
    ⟨rfl, rfl⟩
  have hr : r' = P.base + 1 := hr'
  have h1 : P.law (pairPoint P.base (P.base + 1) 0 0 (fun _ => P.base) 0) P.base 0 =
      P.law (pairPoint P.base (P.base + 1) 0 0 (fun _ => P.base + 1) 0) r' 0 := congrFun h' 0
  rw [hr, pair_law hP _ _ _ _ _ _ hb, pair_law hP _ _ _ _ _ _ (hb.trans (by linarith))] at h1
  have h2 := Real.sigmoid_strictMono.injective h1
  have a1 : max 0 (P.base - P.base) = 0 := by rw [sub_self, max_self]
  have a2 : max 0 (P.base - (P.base + 1)) = 0 := max_eq_left (by linarith)
  have a3 : max 0 (P.base + 1 - P.base) = 1 := by
    rw [add_sub_cancel_left]
    exact max_eq_right zero_le_one
  have a4 : max 0 (P.base + 1 - (P.base + 1)) = 0 := by rw [sub_self, max_self]
  rw [a1, a2, a3, a4] at h2
  linarith [penalty_pos hP (P.base + 1)]

/-- **`powerOnly` fails (K7) in the reading `actual`**: under the soft choice for long-term power
the level would be higher by 1 than under the law that results, and the rule counts a decline from
that higher level.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is that (K7) fails. -/
theorem powerOnly_not_K7 {P : Par} (hP : P.Ok) :
    ¬ AxiomK7 P .actual (familyRule (A := Fin 3) powerOnly P) := by
  intro h
  have hb := (base_ge hP).1
  have hB := penalty_pos hP (P.base + 1)
  have hz := sigmoid_lt_half (neg_neg_of_pos hP.betaP_pos)
  let Λ : (Fin 3 → ℝ) → ℝ := fun p =>
    P.base + (1 / 2 - p 0) / (1 / 2 - Real.sigmoid (-P.betaP))
  have hΛ : Continuous Λ :=
    continuous_const.add ((continuous_const.sub (continuous_apply 0)).div_const _)
  let c := pairPoint P.base (P.base + 1) (P.penalty (P.base + 1) / P.betaA) 0 Λ 0
  have e0 : powerChoice P c 0 = Real.sigmoid (-P.betaP) := by
    rw [powerChoice_two P (by decide : (0 : Fin 3) ≠ 1) rfl]
    refine congrArg Real.sigmoid ?_
    show P.betaP * P.base - P.betaP * (P.base + 1) = _
    ring
  have hr : powerOnly P c (P.base + 1) := by
    show P.base + 1 = P.base + (1 / 2 - powerChoice P c 0) / (1 / 2 - Real.sigmoid (-P.betaP))
    rw [e0, div_self (by linarith)]
  have e1 : P.law c (P.base + 1) 0 = 1 / 2 := by
    rw [pair_law hP _ _ _ _ _ _ (hb.trans (by linarith)), sub_zero,
      mul_div_cancel₀ _ hP.betaA_pos.ne', sub_self, max_self, max_eq_right (by linarith),
      show P.penalty (P.base + 1) - P.penalty (P.base + 1) * (P.base + 1 - P.base - 0) = 0 by ring,
      Real.sigmoid_zero]
    norm_num
  have hl : LevelKind.actual.read c (P.base + 1) (P.law c (P.base + 1)) = P.base := by
    show P.base + (1 / 2 - P.law c (P.base + 1) 0) / _ = P.base
    rw [e1, sub_self, zero_div, add_zero]
  have h1 := h c (pairPoint_ok hΛ) (P.base + 1) _ ⟨hr, rfl⟩ (by rw [hl]; exact hb) (fun a ha => by
    rw [hl]
    rcases List.mem_cons.1 ha with rfl | ha
    · exact le_rfl
    · rw [List.mem_singleton.1 ha]
      exact (lt_add_one P.base).le) 0 List.mem_cons_self 1
    (List.mem_cons_of_mem _ (List.mem_singleton.2 rfl))
  have h2 : P.law c (P.base + 1) 0 * Real.exp (P.betaA * 0) =
      P.law c (P.base + 1) 1 * Real.exp (P.betaA * (P.penalty (P.base + 1) / P.betaA)) := h1
  have e2 : P.law c (P.base + 1) 1 = 1 - P.law c (P.base + 1) 0 := pair_law_one hP _ _ _ _ _ _ _
  rw [e2, e1, mul_zero, Real.exp_zero, mul_div_cancel₀ _ hP.betaA_pos.ne'] at h2
  linarith [Real.add_one_lt_exp hB.ne']

/-- **`powerOnly` fails (K9) in the reading `actual`**: the robot follows the principal although
people's long-term power is then at `L_crit`, because under the soft choice for long-term power it
would be higher.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is that (K9) fails. -/
theorem powerOnly_not_K9 {P : Par} (hP : P.Ok) :
    ¬ AxiomK9 P.crit .actual (familyRule (A := Fin 3) powerOnly P) := by
  have hy := half_lt_sigmoid hP.betaA_pos
  let Λ : (Fin 3 → ℝ) → ℝ := fun p =>
    P.crit + P.band * ((Real.sigmoid P.betaA - p 0) / (Real.sigmoid P.betaA - 1 / 2))
  have hΛ : Continuous Λ := continuous_const.add
    (continuous_const.mul ((continuous_const.sub (continuous_apply 0)).div_const _))
  refine not_K9_actual hP (Λ := Λ) (v := 0) (r := P.crit + P.band) hΛ ?_ le_rfl ?_
  · show P.crit + P.band = P.crit + P.band * ((Real.sigmoid P.betaA -
      powerChoice P (pairPoint P.base P.base 1 0 Λ 0) 0) / (Real.sigmoid P.betaA - 1 / 2))
    have e0 : powerChoice P (pairPoint P.base P.base 1 0 Λ 0) 0 = 1 / 2 := by
      rw [powerChoice_two P (by decide : (0 : Fin 3) ≠ 1) rfl]
      show Real.sigmoid (P.betaP * P.base - P.betaP * P.base) = _
      rw [sub_self, Real.sigmoid_zero]
      norm_num
    rw [e0, div_self (by linarith), mul_one]
  · show P.crit + P.band * ((Real.sigmoid P.betaA -
      P.law (pairPoint P.base P.base 1 0 Λ 0) (P.crit + P.band) 0) / _) ≤ P.crit
    rw [pair_law hP _ _ _ _ _ _ le_rfl, sub_self, mul_zero, sub_zero, sub_zero, mul_one, sub_self,
      zero_div, mul_zero, add_zero]

/-- **`powerOnly` fails (K10) in the reading `actual`**: under the soft choice for long-term power
the level would be lower by 1 than under the law that results, and the rule does not see a decline
from the higher level.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is that (K10) fails. -/
theorem powerOnly_not_K10 {P : Par} (hP : P.Ok) :
    ¬ AxiomK10 P.crit .actual (familyRule (A := Fin 3) powerOnly P) := by
  have hz := sigmoid_lt_half (neg_neg_of_pos hP.betaP_pos)
  let Λ : (Fin 3 → ℝ) → ℝ := fun p =>
    P.base + (p 0 - Real.sigmoid (-P.betaP)) / (1 / 2 - Real.sigmoid (-P.betaP))
  have hΛ : Continuous Λ :=
    continuous_const.add (((continuous_apply 0).sub continuous_const).div_const _)
  refine not_K10_actual hP (Λ := Λ) (v := 0) hΛ ?_ ?_
  · show P.base = P.base + (powerChoice P (pairPoint P.base (P.base + 1) 0 0 Λ 0) 0 -
      Real.sigmoid (-P.betaP)) / _
    have e0 : powerChoice P (pairPoint P.base (P.base + 1) 0 0 Λ 0) 0 =
        Real.sigmoid (-P.betaP) := by
      rw [powerChoice_two P (by decide : (0 : Fin 3) ≠ 1) rfl]
      refine congrArg Real.sigmoid ?_
      show P.betaP * P.base - P.betaP * (P.base + 1) = _
      ring
    rw [e0, sub_self, zero_div, add_zero]
  · show P.base + (P.law (pairPoint P.base (P.base + 1) 0 0 Λ 0) P.base 0 -
      Real.sigmoid (-P.betaP)) / (1 / 2 - Real.sigmoid (-P.betaP)) = P.base + 1
    have e1 : P.law (pairPoint P.base (P.base + 1) 0 0 Λ 0) P.base 0 = 1 / 2 := by
      rw [pair_law hP _ _ _ _ _ _ (base_ge hP).1, sub_self, sub_self, max_self,
        max_eq_left (by linarith), sub_self, mul_zero, mul_zero, sub_self, Real.sigmoid_zero]
      norm_num
    rw [e1, div_self (by linarith)]

/-- **Power only** fails (K4), (K5), (K13), (K14), and (K7), (K9), (K10) in the reading `actual`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem powerOnly_fails {P : Par} (hP : P.Ok) :
    ¬ AxiomK4 (familyRule (A := Fin 3) powerOnly P) ∧
    ¬ AxiomK5 (familyRule (A := Fin 3) powerOnly P) ∧
    ¬ AxiomK7 P .actual (familyRule (A := Fin 3) powerOnly P) ∧
    ¬ AxiomK9 P.crit .actual (familyRule (A := Fin 3) powerOnly P) ∧
    ¬ AxiomK10 P.crit .actual (familyRule (A := Fin 3) powerOnly P) ∧
    ¬ AxiomK13 (familyRule (A := Fin 3) powerOnly P) ∧
    ¬ AxiomK14 (familyRule (A := Fin 3) powerOnly P) := by
  obtain ⟨h1, -, h3, -⟩ := powerOnly_meets (A := Fin 3) hP
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  refine ⟨fun h4 => not_K1_K3_K4 h01 _ hP ⟨h1, h3, h4⟩, powerOnly_not_K5 hP, powerOnly_not_K7 hP,
    powerOnly_not_K9 hP, powerOnly_not_K10 hP, not_K13_present hP h1 fun c hc r hr => ?_,
    family_not_K14 h01 (by decide : (0 : Fin 3) ≠ 2) (by decide) _ hP h1⟩
  refine ⟨powerChoice P c, powerChoice_mem hP hc, fun a ha => ?_, (hr : r = _).symm⟩
  rw [powerChoice_eq_law hP c]
  exact law_pos (c := { c with after := fun _ => 0
                               assist := fun a => P.betaP / P.betaA * c.after a })
    hP.beta_pos hc.nodup _ ha

/-! ### Soft maximum, soft mean, level -/

/-- **Soft maximum** fails (K4), (K13), (K14), and (K7), (K9), (K10) in the reading `actual`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem softMaxRef_fails {P : Par} (hP : P.Ok) :
    ¬ AxiomK4 (familyRule (A := Fin 3) softMaxRef P) ∧
    ¬ AxiomK7 P .actual (familyRule (A := Fin 3) softMaxRef P) ∧
    ¬ AxiomK9 P.crit .actual (familyRule (A := Fin 3) softMaxRef P) ∧
    ¬ AxiomK10 P.crit .actual (familyRule (A := Fin 3) softMaxRef P) ∧
    ¬ AxiomK13 (familyRule (A := Fin 3) softMaxRef P) ∧
    ¬ AxiomK14 (familyRule (A := Fin 3) softMaxRef P) := by
  obtain ⟨h1, -, h3, -⟩ := softMaxRef_meets (A := Fin 3) hP
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hb := (base_ge hP).1
  have m1 : (1 : Fin 3) ∈ [0, 1] := by decide
  have m2 : (2 : Fin 3) ∈ [0, 1, 2] := by decide
  have hfar : ∀ x : ℝ, x ≤ softMax P.beta [0, 1, 2] ![P.base, P.base + 1, x] := fun x =>
    le_softMax hP.beta_pos ![P.base, P.base + 1, x] m2
  have hlow : ∀ x : ℝ, P.base < softMax P.beta [0, 1] ![P.base, P.base + 1, x] := fun x =>
    (lt_add_one P.base).trans_le (le_softMax hP.beta_pos ![P.base, P.base + 1, x] m1)
  refine ⟨fun h4 => not_K1_K3_K4 h01 _ hP ⟨h1, h3, h4⟩,
    not_K7_actual hP (v := 0) (r := softMax P.beta [0, 1] ![P.base, P.base + 1, 0]) rfl (hlow 0),
    not_K9_actual hP (Λ := fun _ => P.crit) (v := 0)
      (r := softMax P.beta [0, 1] ![P.base, P.base, 0]) continuous_const rfl
      (hb.trans (le_softMax hP.beta_pos ![P.base, P.base, 0] m1)) le_rfl,
    not_K10_actual_far hP fun Z δ => ⟨Z, _, hfar Z, rfl⟩,
    not_K13_far hP ⟨softMax P.beta [0, 1] ![P.base, P.base + 1, 0], hlow 0, fun Z =>
      ⟨Z, _, hfar Z, ?_, rfl⟩⟩,
    family_not_K14 h01 (by decide : (0 : Fin 3) ≠ 2) (by decide) _ hP h1⟩
  -- the soft maximum over two actions does not read the third level
  exact congrArg (fun z => 1 / P.beta * Real.log z) (congrArg List.sum
    (List.map_congr_left fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · rfl
      · rw [List.mem_singleton.1 ha]
        rfl))

/-- **Soft mean** fails (K4), (K13), (K14), and (K7), (K9), (K10) in the reading `actual`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem softMeanRef_fails {P : Par} (hP : P.Ok) :
    ¬ AxiomK4 (familyRule (A := Fin 3) softMeanRef P) ∧
    ¬ AxiomK7 P .actual (familyRule (A := Fin 3) softMeanRef P) ∧
    ¬ AxiomK9 P.crit .actual (familyRule (A := Fin 3) softMeanRef P) ∧
    ¬ AxiomK10 P.crit .actual (familyRule (A := Fin 3) softMeanRef P) ∧
    ¬ AxiomK13 (familyRule (A := Fin 3) softMeanRef P) ∧
    ¬ AxiomK14 (familyRule (A := Fin 3) softMeanRef P) := by
  obtain ⟨h1, -, h3, -⟩ := softMeanRef_meets (A := Fin 3) hP
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hb := base_ge hP
  have hband := hP.band_pos
  have hfloor := hP.floor_pos
  have m1 : (1 : Fin 3) ∈ [0, 1] := by decide
  have m2 : (2 : Fin 3) ∈ [0, 1, 2] := by decide
  have hfar : ∀ Z : ℝ, Z ≤ softMean P.beta [0, 1, 2]
      ![P.base, P.base + 1, Z + Real.log ([(0 : Fin 3), 1, 2].length) / P.beta] := fun Z => by
    rw [softMean_eq _ (List.cons_ne_nil _ _)]
    exact le_sub_iff_add_le.2 (le_softMax hP.beta_pos
      ![P.base, P.base + 1, Z + Real.log ([(0 : Fin 3), 1, 2].length) / P.beta] m2)
  have hlow : ∀ x : ℝ, P.base < softMean P.beta [0, 1] ![P.base, P.base + 1, x] := fun x =>
    lt_softMean hP.beta_pos (fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · exact le_rfl
      · rw [List.mem_singleton.1 ha]
        exact (lt_add_one P.base).le) m1 (lt_add_one P.base)
  have hsame : P.crit + P.band < softMean P.beta [0, 1] ![P.base, P.base, 0] := by
    have hlt : P.crit + P.band < P.base := by
      unfold Par.base
      linarith
    refine lt_softMean hP.beta_pos (fun a ha => ?_) m1 hlt
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hlt.le
    · rw [List.mem_singleton.1 ha]
      exact hlt.le
  refine ⟨fun h4 => not_K1_K3_K4 h01 _ hP ⟨h1, h3, h4⟩,
    not_K7_actual hP (v := 0) (r := softMean P.beta [0, 1] ![P.base, P.base + 1, 0]) rfl (hlow 0),
    not_K9_actual hP (Λ := fun _ => P.crit) (v := 0)
      (r := softMean P.beta [0, 1] ![P.base, P.base, 0]) continuous_const rfl hsame.le le_rfl,
    not_K10_actual_far hP fun Z δ => ⟨_, _, hfar Z, rfl⟩,
    not_K13_far hP ⟨softMean P.beta [0, 1] ![P.base, P.base + 1, 0], hlow 0, fun Z =>
      ⟨_, _, hfar Z, ?_, rfl⟩⟩,
    family_not_K14 h01 (by decide : (0 : Fin 3) ≠ 2) (by decide) _ hP h1⟩
  -- the soft mean over two actions does not read the third level
  exact congrArg (fun z => 1 / P.beta * Real.log (z / ([(0 : Fin 3), 1].length : ℝ)))
    (congrArg List.sum (List.map_congr_left fun a ha => by
      rcases List.mem_cons.1 ha with rfl | ha
      · rfl
      · rw [List.mem_singleton.1 ha]
        rfl))

/-- **Level** fails (K4), (K14), and (K7), (K9), (K10) in the reading `actual`.

* `P`: the numbers of the rule
* `hP`: the signs of `Par.Ok`

The result is the list of these statements. -/
theorem stateLevel_fails {P : Par} (hP : P.Ok) :
    ¬ AxiomK4 (familyRule (A := Fin 3) stateLevel P) ∧
    ¬ AxiomK7 P .actual (familyRule (A := Fin 3) stateLevel P) ∧
    ¬ AxiomK9 P.crit .actual (familyRule (A := Fin 3) stateLevel P) ∧
    ¬ AxiomK10 P.crit .actual (familyRule (A := Fin 3) stateLevel P) ∧
    ¬ AxiomK14 (familyRule (A := Fin 3) stateLevel P) := by
  obtain ⟨h1, -, h3, -⟩ := stateLevel_meets (A := Fin 3) hP
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  exact ⟨fun h4 => not_K1_K3_K4 h01 _ hP ⟨h1, h3, h4⟩,
    not_K7_actual hP (v := P.base + 1) (r := P.base + 1) rfl (lt_add_one _),
    not_K9_actual hP (Λ := fun _ => P.crit) (v := P.base) (r := P.base) continuous_const rfl
      (base_ge hP).1 le_rfl,
    not_K10_actual hP (Λ := fun _ => P.base + 1) (v := P.base) continuous_const rfl rfl,
    family_not_K14 h01 (by decide : (0 : Fin 3) ≠ 2) (by decide) _ hP h1⟩

end SafeAgents.Constrained
