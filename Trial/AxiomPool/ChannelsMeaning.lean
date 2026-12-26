import Trial.AxiomPool.ChannelsMixtures

/-!
# Trial: The pool of axioms without goals: power read as information, guesses or goals attained

| Axiom | the note's metric, for `ζ > 0` | another version |
|---|---|---|
| `AxiomInfoFloor` | holds exactly for `ζ ≤ 1` | |
| `AxiomCounts k` | holds exactly for `ζ = k` | |
| `AxiomGuess` | holds exactly for `ζ = 1` | |
| `AxiomRate` | fails | |

All four are about outcomes of volume 1 that come at once.

* `AxiomInfoFloor`: **power is at least the information that the outcome carries about the option**,
  whatever the law by which the option is drawn (the greatest such information is known as
  empowerment). For `ζ > 1` the note's metric is below it for a choice among many sure outcomes.
  `info_le`: the information is at most `log₂` of the sum of the greatest chances of the outcomes.
* `AxiomCounts k`: **`2^(k X)` is an expected number of goals attained**: for each goal the person
  makes `k` independent attempts, and the goal counts if all of them succeed; to stay always
  succeeds.
* `AxiomGuess`: **power tells how far the outcome betrays the option**: on one fixed scale it is the
  factor by which seeing the outcome raises the chance to guess an option that was drawn by a fair
  lot.
* `AxiomRate`: **power is the greatest rate at which the person can send messages through the
  outcome**, in bits for each use. The reading: the greatest information over all laws of the
  option; that this is the greatest rate is a classical theorem of information theory, which is not
  proved here.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Menu.info`, `Menu.again`, `Menu.guess`, the axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type} [Fintype Ω]

/-! ### Information -/

/-- **the information of the outcome about the option**, in bits (known as mutual information).

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu
* `p`: the law by which the option is drawn

The result is `∑_i p_i ∑_y P_i(y) log₂ (P_i(y) / q(y))`, with `q` the law of the outcome. -/
noncomputable def Menu.info (M : Menu Ω) (p : M.Opt → ℝ) : ℝ :=
  ∑ i, ∑ y, p i * M.law i y * Real.logb 2 (M.law i y / ∑ j, p j * M.law j y)

/-- **the information is at most `log₂` of the sum of the greatest chances of the outcomes.**

* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h0`, `h1`: `M.Ok`; `∀ (i : M.Opt), 0 ≤ p i`; `∑ i, p i = 1`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu, with `hM`: its laws are probability laws
* `p`: the law by which the option is drawn, with `h0`, `h1`: it is a probability law

The result is the inequality. -/
theorem info_le {M : Menu Ω} (hM : M.Ok) {p : M.Opt → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) :
    M.info p ≤ Real.logb 2 (∑ y, M.reach y) := by
  set S := ∑ y, M.reach y with hS
  set q : Ω → ℝ := fun y => ∑ j, p j * M.law j y with hq
  have hr := Menu.reach_nonneg hM
  have hS1 : 1 ≤ S := by
    obtain ⟨i⟩ := M.ne
    rw [← (hM i).2]
    exact Finset.sum_le_sum fun y _ => M.le_reach y i
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha : ∀ i y, 0 ≤ p i * M.law i y := fun i y => mul_nonneg (h0 i) ((hM i).1 y)
  have hqn : ∀ y, 0 ≤ q y := fun y => Finset.sum_nonneg fun j _ => ha j y
  have key : ∀ i y, p i * M.law i y * Real.log (M.law i y / q y)
      ≤ p i * M.law i y * (Real.log S - 1) + p i * M.law i y * (M.reach y / (q y * S)) := by
    intro i y
    rcases (ha i y).eq_or_lt with h | h
    · rw [← h]
      simp
    · have hP : 0 < M.law i y := lt_of_le_of_ne ((hM i).1 y) fun e => h.ne' (by rw [← e, mul_zero])
      have hq0 : 0 < q y := h.trans_le (Finset.single_le_sum (f := fun j => p j * M.law j y)
        (fun j _ => ha j y) (Finset.mem_univ i))
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ h.le
      have e : M.law i y / q y = S * (M.law i y / (q y * S)) := by
        field_simp
      have b := Real.log_le_sub_one_of_pos (show 0 < M.law i y / (q y * S) by positivity)
      have c : M.law i y / (q y * S) ≤ M.reach y / (q y * S) :=
        div_le_div_of_nonneg_right (M.le_reach y i) (by positivity)
      rw [e, Real.log_mul (by positivity) (by positivity)]
      linarith
  have hsum : ∑ i, ∑ y, p i * M.law i y = 1 := by
    simp only [← Finset.mul_sum, (hM _).2, mul_one, h1]
  have hsum2 : ∑ i, ∑ y, p i * M.law i y * (M.reach y / (q y * S)) ≤ 1 := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ y, M.reach y / S := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [← Finset.sum_mul]
          show q y * (M.reach y / (q y * S)) ≤ _
          rcases (hqn y).eq_or_lt with h | h
          · rw [← h, zero_mul]
            exact div_nonneg (hr y) (by linarith)
          · refine le_of_eq ?_
            field_simp
      _ = 1 := by rw [← Finset.sum_div, div_self (by linarith)]
  have e : M.info p = (∑ i, ∑ y, p i * M.law i y * Real.log (M.law i y / q y)) / Real.log 2 := by
    simp only [Menu.info, Real.logb, Finset.sum_div, mul_div_assoc]
    rfl
  rw [e, Real.logb]
  refine div_le_div_of_nonneg_right ?_ hl.le
  calc _ ≤ ∑ i, ∑ y, (p i * M.law i y * (Real.log S - 1)
          + p i * M.law i y * (M.reach y / (q y * S))) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun y _ => key i y
    _ = (Real.log S - 1) + ∑ i, ∑ y, p i * M.law i y * (M.reach y / (q y * S)) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
    _ ≤ Real.log S := by linarith

/-- **power is at least the information that the outcome carries about the option.**

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, the menu `M` and the law `p` by which the option is
drawn. The result is a proposition. -/
def AxiomInfoFloor (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (M : Menu Ω)
  (p : M.Opt → ℝ), M.Ok → (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    M.info p ≤ X Ω (fun _ => 1) (fun _ => 1) M

/-- **power is the greatest rate at which the person can send messages through the outcome.** The
reading: the least upper bound of the information over all laws of the option.

* `X`: the metric

The axiom quantifies over the outcomes `Ω` and the menu `M`. The result is a proposition. -/
def AxiomRate (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (M : Menu Ω), M.Ok →
  IsLUB {r | ∃ p : M.Opt → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ r = M.info p}
    (X Ω (fun _ => 1) (fun _ => 1) M)

/-- **the note's metric is at least the information exactly for `ζ ≤ 1`; for no positive `ζ` is it
the greatest rate**, since one sure outcome has the power `1/ζ` and carries no message.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of the two verdicts. -/
theorem infoFloor_iff {ζ : ℝ} (hζ : 0 < ζ) :
    (AxiomInfoFloor (noteMetric ζ) ↔ ζ ≤ 1) ∧ ¬ AxiomRate (noteMetric ζ) := by
  refine ⟨⟨fun H => ?_, fun h Ω _ M p hM h0 h1 => (info_le hM h0 h1).trans ?_⟩, fun H => ?_⟩
  · by_contra hc
    have hz : 0 < ζ - 1 := sub_pos.2 (not_le.1 hc)
    obtain ⟨n, hn⟩ := exists_nat_ge ((2 : ℝ) ^ (ζ - 1)⁻¹ + 1)
    have hn1 : (1 : ℝ) < n := by linarith [Real.rpow_pos_of_pos zero_lt_two (ζ - 1)⁻¹]
    have hn0 : 0 < n := by exact_mod_cast zero_lt_one.trans hn1
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    have hp : ∑ _ : Fin n, (1 : ℝ) / n = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have h := H (Fin n) (pickOne (Fin n)) (fun _ => 1 / n) (pickOne_ok _).1
      (fun _ => by positivity) hp
    have hs : ∀ i y : Fin n, (pickOne (Fin n)).law i y = if y = i then 1 else 0 := fun i y => by
      unfold pickOne acts
      by_cases hy : y = i <;> simp [hy]
    have hi : (pickOne (Fin n)).info (fun _ => 1 / n) = Real.logb 2 n := by
      show ∑ i : Fin n, ∑ y : Fin n, (1 : ℝ) / n * (pickOne (Fin n)).law i y * Real.logb 2
        ((pickOne (Fin n)).law i y / ∑ j : Fin n, 1 / n * (pickOne (Fin n)).law j y) = _
      have e1 : ∀ y : Fin n, ∑ j : Fin n, (1 : ℝ) / n * (pickOne (Fin n)).law j y = 1 / n :=
        fun y => by
          rw [Finset.sum_eq_single y (fun j _ hj => by simp [hs, Ne.symm hj]) (by simp)]
          simp [hs]
      have e2 : ∀ i : Fin n, ∑ y : Fin n, (1 : ℝ) / n * (pickOne (Fin n)).law i y * Real.logb 2
          ((pickOne (Fin n)).law i y / (1 / n)) = 1 / n * Real.logb 2 n := fun i => by
        rw [Finset.sum_eq_single i (fun y _ hy => by simp [hs, hy]) (by simp)]
        simp [hs]
      simp only [e1, e2]
      rw [← Finset.sum_mul, hp, one_mul]
    change _ ≤ 1 / ζ * Real.logb 2 (goalCount ζ _ _) at h
    rw [hi, count_pickOne, Fintype.card_fin, one_div, ← div_eq_inv_mul, le_div_iff₀ hζ, mul_comm,
      ← Real.logb_rpow_eq_mul_logb_of_pos (by linarith),
      Real.logb_le_logb one_lt_two (by positivity) (by positivity)] at h
    have h2 : (2 : ℝ) ≤ (n : ℝ) ^ (ζ - 1) := by
      have := Real.rpow_le_rpow (by positivity) (show (2 : ℝ) ^ (ζ - 1)⁻¹ ≤ n by linarith) hz.le
      rwa [← Real.rpow_mul zero_le_two, inv_mul_cancel₀ hz.ne', Real.rpow_one] at this
    have h3 : (n : ℝ) ^ ζ = (n : ℝ) ^ (ζ - 1) * n := by
      rw [← Real.rpow_add_one (by linarith), sub_add_cancel]
    rw [h3] at h
    nlinarith
  · have hr := Menu.reach_nonneg hM
    have h1' : ∀ _ : Ω, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
    have hV := one_le_count_of_nonneg ζ h1' h1' hM
    have hS : 0 < ∑ y, M.reach y := by
      obtain ⟨i⟩ := M.ne
      refine zero_lt_one.trans_le ?_
      rw [← (hM i).2]
      exact Finset.sum_le_sum fun y _ => M.le_reach y i
    have hle : ∑ y, M.reach y ≤ goalCount ζ (stepGoals (fun _ => 1) fun _ => 1) M := by
      rw [goalCount_step ζ _ h1' hM]
      refine (Finset.sum_le_sum fun y _ => ?_).trans (le_add_of_nonneg_left zero_le_one)
      have := Real.rpow_le_rpow_of_exponent_ge' (hr y) (Menu.reach_le_one hM y) hζ.le h
      rw [Real.rpow_one] at this
      rwa [Real.one_rpow, one_mul, one_mul]
    show _ ≤ 1 / ζ * Real.logb 2 _
    refine (Real.logb_le_logb_of_le one_lt_two hS hle).trans ?_
    exact le_mul_of_one_le_left (Real.logb_nonneg one_lt_two hV) ((one_le_div hζ).2 h)
  · have h := (H Unit sureUnit sureUnit_ok).2 (show (0 : ℝ) ∈ upperBounds _ from ?_)
    · change noteMenu ζ _ _ sureUnit ≤ 0 at h
      rw [note_sureUnit] at h
      exact absurd h (not_le.2 (by positivity))
    · rintro r ⟨p, h0, h1, rfl⟩
      refine (info_le sureUnit_ok h0 h1).trans (le_of_eq ?_)
      have : sureUnit.reach () = 1 := reach_eq_one sureUnit_ok ⟨(), rfl⟩
      simp [this]

/-! ### Attempts -/

/-- **`k` independent attempts with the same option.**

* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu of one attempt
* `k`: the number of attempts

The result is a menu on the lists of `k` outcomes. -/
def Menu.again (M : Menu Ω) (k : ℕ) : Menu (Fin k → Ω) where
  Opt := M.Opt
  law := fun i s => ∏ j, M.law i (s j)

/-- **`2^(k X)` is an expected number of goals attained.** For each goal the person makes `k`
independent attempts, and the goal counts if all of them succeed. The goals are the outcomes, and to
stay, which always succeeds.

* `k`: the number of attempts
* `X`: the metric

The axiom quantifies over the outcomes `Ω` and the menu `M`. The result is a proposition. -/
def AxiomCounts (k : ℕ) (X : MenuMetric) : Prop := ∀ (Ω : Type) [Fintype Ω] (M : Menu Ω), M.Ok →
  (2 : ℝ) ^ (k * X Ω (fun _ => 1) (fun _ => 1) M) = 1 + ∑ y, (M.again k).reach fun _ => y

/-- **the note's metric counts the goals attained in `k` attempts exactly for `ζ = k`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `k`: the number of attempts

The result is the equivalence. -/
theorem counts_iff {ζ : ℝ} (hζ : 0 < ζ) (k : ℕ) : AxiomCounts k (noteMetric ζ) ↔ ζ = k := by
  have hr : ∀ {Ω : Type} [Fintype Ω] (M : Menu Ω), M.Ok → ∀ y,
      ((M.again k).reach fun _ => y) = M.reach y ^ k := fun M hM y => by
    have hl : ∀ i : M.Opt, ((M.again k).law i fun _ => y) = M.law i y ^ k := fun i => by
      show ∏ _ : Fin k, M.law i y = _
      simp
    refine le_antisymm (Menu.reach_le fun (i : M.Opt) => (hl i).le.trans
      (pow_le_pow_left₀ ((hM i).1 y) (M.le_reach y i) k)) ?_
    obtain ⟨i, hi⟩ := M.exists_reach y
    rw [hi, ← hl]
    exact (M.again k).le_reach _ i
  constructor
  · intro H
    have h := H Unit sureUnit sureUnit_ok
    change (2 : ℝ) ^ (k * noteMenu ζ _ _ sureUnit) = _ at h
    have : sureUnit.reach () = 1 := reach_eq_one sureUnit_ok ⟨(), rfl⟩
    rw [note_sureUnit, Finset.univ_unique, Finset.sum_singleton, hr _ sureUnit_ok,
      show sureUnit.reach default = 1 from this, one_pow, one_add_one_eq_two] at h
    have h2 : (k : ℝ) * (1 / ζ) = 1 := by
      have := congrArg (Real.logb 2) h
      rwa [Real.logb_rpow two_pos (by norm_num), Real.logb_self_eq_one one_lt_two] at this
    field_simp at h2
    exact h2.symm
  · rintro rfl Ω _ M hM
    have h1 : ∀ _ : Ω, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
    show (2 : ℝ) ^ ((k : ℝ) * noteMenu k _ _ M) = _
    rw [scale_note hζ h1 h1 hM, goalCount_step _ _ h1 hM]
    simp only [Real.one_rpow, one_mul, hr M hM, Real.rpow_natCast]

/-! ### Guessing -/

/-- **the chance to guess the option from the outcome**, by the rule that guesses best, if the
option was drawn by a fair lot.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu

The result is the greatest value of `∑_y P(option = d(y), outcome = y)` over the rules `d`. -/
noncomputable def Menu.guess (M : Menu Ω) : ℝ :=
  ⨆ d : Ω → M.Opt, ∑ y, 1 / (Fintype.card M.Opt : ℝ) * M.law (d y) y

/-- **the best guess**: the number of options times the chance to guess right is the sum of the
greatest chances of the outcomes.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu

The result is the equation. -/
theorem guess_eq (M : Menu Ω) : Fintype.card M.Opt * M.guess = ∑ y, M.reach y := by
  classical
  have hc : (0 : ℝ) < Fintype.card M.Opt := by exact_mod_cast Fintype.card_pos
  choose d hd using M.exists_reach
  have e : M.guess = 1 / Fintype.card M.Opt * ∑ y, M.reach y := by
    refine le_antisymm (ciSup_le fun d' => ?_) ?_
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (M.le_reach y _) (by positivity)
    · refine le_trans (le_of_eq ?_) (le_ciSup (Set.finite_range _).bddAbove d)
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by rw [hd]
  rw [e, ← mul_assoc, mul_one_div_cancel hc.ne', one_mul]

/-- **power tells how far the outcome betrays the option.** The reading: on one strictly increasing
scale it is the factor by which seeing the outcome raises the chance to guess the option, drawn by a
fair lot; without the outcome this chance is 1 over the number of options.

* `X`: the metric

The axiom asks for the scale `φ`, and quantifies over the outcomes `Ω` and the menu `M`. The result
is a proposition. -/
def AxiomGuess (X : MenuMetric) : Prop := ∃ φ : ℝ → ℝ, StrictMono φ ∧ ∀ (Ω : Type) [Fintype Ω]
  (M : Menu Ω), M.Ok → φ (X Ω (fun _ => 1) (fun _ => 1) M) = M.guess / (1 / Fintype.card M.Opt)

/-- **the note's metric tells how far the outcome betrays the option exactly for `ζ = 1`**; there
the factor is the count without staying.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem guess_iff {ζ : ℝ} (hζ : 0 < ζ) : AxiomGuess (noteMetric ζ) ↔ ζ = 1 := by
  have hg : ∀ {Ω : Type} [Fintype Ω] (M : Menu Ω),
      M.guess / (1 / Fintype.card M.Opt) = ∑ y, M.reach y := fun M => by
    rw [div_div_eq_mul_div, div_one, mul_comm, guess_eq]
  constructor
  · rintro ⟨φ, hφ, H⟩
    have h1 := H Bool coinMenu coinMenu_ok
    have h2 := H Bool sureTrue sureTrue_ok
    have r1 : ∀ y, coinMenu.reach y = 1 / 2 := fun y =>
      le_antisymm (Menu.reach_le fun _ => le_rfl) (coinMenu.le_reach y ())
    have r2 : ∀ y, sureTrue.reach y = if y then 1 else 0 := fun y =>
      le_antisymm (Menu.reach_le fun _ => le_rfl) (sureTrue.le_reach y ())
    rw [hg, Fintype.sum_bool, r1, r1] at h1
    rw [hg, Fintype.sum_bool, r2, r2] at h2
    norm_num at h1 h2
    have e := hφ.injective (h1.trans h2.symm)
    exact le_antisymm ((coin_sure_iff hζ).2.1 e.ge) ((coin_sure_iff hζ).1.1 e.le)
  · rintro rfl
    refine ⟨fun x => 2 ^ (1 * x) - 1, fun a b h => sub_lt_sub_right (scale_strict hζ h) 1, ?_⟩
    intro Ω _ M hM
    have h1 : ∀ _ : Ω, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
    show (2 : ℝ) ^ (1 * noteMenu 1 _ _ M) - 1 = _
    rw [scale_note hζ h1 h1 hM, goalCount_step _ _ h1 hM, hg]
    simp only [Real.one_rpow, one_mul, Real.rpow_one, add_sub_cancel_left]

end Pool

end SafeAgents
