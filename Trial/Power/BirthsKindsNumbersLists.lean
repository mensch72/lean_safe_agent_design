import Trial.Power.BirthsKindsNumbersSeen

/-!
# Groups with players of several kinds, and a divisor: who counts, and when the divisor is constant

What `Trial/Power/BirthsKindsNumbers.lean` leaves are weights for the kinds and a divisor that reads
the numbers of all kinds. This file has three consequences.

* **A constant divisor** (`HasKindDivisor.separable_iff`): a further player changes no comparison of
  any two groups, also of different numbers, exactly if the divisor is the same for all groups. So
  the theorem of `Trial/Power/BirthsKinds.lean` is this case.
* **Only certain kinds count** (`counted_kinds_iff`): the axioms, and the rule that players of
  certain kinds count like the reference kind and all others change nothing, hold exactly for the
  sum over those who count, divided by a function of their number.
* **Births and deaths over time** (`divided_lists`): with the axioms and each two of the demands
  *absent*, *death* and *own values* of `Trial/Power/BirthsSeen.lean` this is what is left: those
  who count are everybody, those who live where the powers are put together, or those who live at
  the evaluation. All three demands contradict each other.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

variable {K : Type*} {k₀ : K} {ξ : ℝ} {c : K → ℝ} {u : (K →₀ ℝ) → ℝ}
  {Φ : Multiset (K × ℝ × ℝ) → ℝ}

/-! ### A constant divisor -/

/-- **A further player changes no comparison of any two groups exactly if the divisor is constant.**

* `K`, `k₀`, `ξ`, `c`, `u`, `Φ`: the kinds, the reference kind, the exponent, the weights, the
  divisor and the power of a group (implicit)
* `h`: the power has these weights and this divisor

The result is the equivalence. -/
theorem HasKindDivisor.separable_iff (h : HasKindDivisor k₀ ξ c u Φ) :
    (∀ (q : K × ℝ × ℝ) (m m' : Multiset (K × ℝ × ℝ)), 0 < q.2.1 → 0 ≤ q.2.2 → IsKindGroup k₀ m →
      IsKindGroup k₀ m' → (Φ (q ::ₘ m) ≤ Φ (q ::ₘ m') ↔ Φ m ≤ Φ m')) ↔
      ∀ m m', IsKindGroup k₀ m → IsKindGroup k₀ m' → u (kindNumbers m) = u (kindNumbers m') := by
  have hξ := h.pos
  constructor
  · intro hs
    -- in another unit it is a power of `kinds_iff`
    obtain ⟨u₁, hu₁⟩ : ∃ u₁, u₁ = u (Finsupp.single k₀ 1) := ⟨_, rfl⟩
    have hp : 0 < u₁ := hu₁ ▸ h.num_pos _
    have h' : HasKindDivisor k₀ ξ c (fun N => u N / u₁) fun m => Φ m + levelL ξ u₁ :=
      ⟨hξ, h.one, h.nonneg, fun N => div_pos (h.num_pos N) hp, fun m hm => by
        have hL := kindLow_pos ξ h.nonneg h.one hm
        rw [h.form m hm, kindDivided, kindDivided,
          ← levelL_mul ξ (div_pos hL (h.num_pos _)) hp]
        congr 1
        field_simp⟩
    have hg : KindGroupAxioms k₀ fun m => Φ m + levelL ξ u₁ :=
      { split := h'.axioms.split
        separable := fun q m m' hω hx hm hm' => by
          rw [add_le_add_iff_right, add_le_add_iff_right]
          exact hs q m m' hω hx hm hm'
        ratio := h'.axioms.ratio
        noComp := h'.axioms.noComp
        unit := fun x hx => by
          have hm := isKindGroup_ofKind k₀ (isProfile_one one_pos hx)
          show Φ (ofKind k₀ {(1, x)}) + levelL ξ u₁ = x
          rw [h.form _ hm, kindDivided, kindLow_ofKind ξ h.one, kindNumbers_ofKind, size_one,
            aggLow_singleton, one_mul, ← hu₁, ← levelL_mul ξ (div_pos (lowOf_pos _ _) hp) hp,
            div_mul_cancel₀ _ hp.ne', levelL_lowOf hξ.ne'] }
    obtain ⟨ξ', c', hξ', h1', hc', hf⟩ := (kinds_iff k₀ _).1 hg
    have h1 : HasKindDivisor k₀ ξ' c' (fun _ => 1) fun m => Φ m + levelL ξ u₁ :=
      ⟨hξ', h1', hc', fun _ => one_pos, fun m hm => by rw [hf m hm, kindDivided_one]⟩
    have hu := (kindsNumbers_unique h' h1).2.2
    have key : ∀ m, IsKindGroup k₀ m → u (kindNumbers m) = u₁ := fun m hm =>
      (div_eq_one_iff_eq hp.ne').1 (hu m hm)
    exact fun m m' hm hm' => (key m hm).trans (key m' hm').symm
  · intro hu q m m' hω hx hm hm'
    have hq := hm.cons hω hx
    have hq' := hm'.cons hω hx
    have hd : ∀ {g : Multiset (K × ℝ × ℝ)}, IsKindGroup k₀ g →
        0 < kindLow ξ c g / u (kindNumbers g) := fun hg =>
      div_pos (kindLow_pos ξ h.nonneg h.one hg) (h.num_pos _)
    rw [h.form _ hq, h.form _ hq', h.form _ hm, h.form _ hm', kindDivided, kindDivided, kindDivided,
      kindDivided, levelL_le_iff hξ (hd hq) (hd hq'), levelL_le_iff hξ (hd hm) (hd hm'),
      hu _ _ hq hq', hu _ _ hm hm', div_le_div_iff_of_pos_right (h.num_pos _),
      div_le_div_iff_of_pos_right (h.num_pos _), kindLow_cons, kindLow_cons, add_le_add_iff_left]

/-! ### Only certain kinds count -/

/-- how many beings of the kinds that count there are.

* `K`: the kinds (implicit)
* `w`: which kinds count
* `N`: the numbers of all kinds

The result is a real number. -/
noncomputable def countKinds (w : K → Bool) (N : K →₀ ℝ) : ℝ :=
  N.sum fun k ω => if w k = true then ω else 0

/-- the number and the powerlessness of those who count.

* `K`: the kinds (implicit)
* `w`: which kinds count
* `ξ`: the exponent
* `g`: the group

The result is that the number of those who count is read from the numbers of the kinds, and that
their powerlessness is the sum with the weight 1 for the kinds that count and 0 for the others. -/
theorem countedOf_spec (w : K → Bool) (ξ : ℝ) (g : Multiset (K × ℝ × ℝ)) :
    size (countedOf w g) = countKinds w (kindNumbers g) ∧
      aggLow ξ (countedOf w g) = kindLow ξ (fun k => if w k = true then 1 else 0) g := by
  induction g using Multiset.induction_on with
  | empty => simp [countedOf, size, countKinds, kindNumbers, aggLow, kindLow]
  | cons q g ih =>
    have hz : ∀ k : K, (if w k = true then (0 : ℝ) else 0) = 0 := fun k => ite_self _
    have hadd : ∀ (k : K) (x y : ℝ), (if w k = true then x + y else 0) =
        (if w k = true then x else 0) + if w k = true then y else 0 := fun k x y => by
      split_ifs
      · rfl
      · rw [add_zero]
    have e : countKinds w (Finsupp.single q.1 q.2.1 + kindNumbers g) =
        (if w q.1 = true then q.2.1 else 0) + countKinds w (kindNumbers g) := by
      rw [countKinds, Finsupp.sum_add_index' (h := fun k ω => if w k = true then ω else 0) hz hadd,
        Finsupp.sum_single_index (h := fun k ω => if w k = true then ω else 0) (hz q.1), countKinds]
    rw [kindNumbers_cons, e, kindLow_cons, ← ih.1, ← ih.2, countedOf_cons]
    split_ifs
    · exact ⟨size_cons _ _ _, by rw [aggLow_cons, mul_one]⟩
    · exact ⟨(zero_add _).symm, by rw [mul_zero, zero_mul, zero_add]⟩

/-- **The sum over those who count, divided by a function of their number, is a value with weights
and a divisor**: the weights are 1 and 0, and the divisor reads the number of those who count.

* `K`, `k₀`, `ξ`, `Φ`: the kinds, the reference kind, the exponent and the power of a group
  (implicit)
* `w`, `hw`: which kinds count; the reference kind does (`w` implicit)
* `hξ`: the exponent is positive
* `u`, `hu`: the divisor, positive for positive numbers (`u` implicit)
* `h`: the formula

The result is that `Φ` has weights and a divisor. -/
theorem hasKindDivisor_counted {w : K → Bool} (hw : w k₀ = true) (hξ : 0 < ξ) {u : ℝ → ℝ}
    (hu : ∀ N, 0 < N → 0 < u N)
    (h : ∀ g, IsKindGroup k₀ g → Φ g = dividedBy ξ u (countedOf w g)) :
    HasKindDivisor k₀ ξ (fun k => if w k = true then 1 else 0)
      (fun N => if 0 < countKinds w N then u (countKinds w N) else 1) Φ where
  pos := hξ
  one := ite_eq_left hw
  nonneg k := by split_ifs <;> norm_num
  num_pos N := by
    split_ifs with h0
    · exact hu _ h0
    · exact one_pos
  form g hg := by
    have hp := isProfile_countedOf hw hg
    have hN := size_pos' hp.ne_zero hp.allPos
    rw [(countedOf_spec w ξ g).1] at hN
    rw [h g hg, dividedBy, kindDivided, (countedOf_spec w ξ g).1, (countedOf_spec w ξ g).2,
      ite_eq_left hN]

/-- **The axioms, and a rule on who counts**: what is left is the sum over those who count, divided
by a function of their number.

* `w`, `hw`: which kinds count; who lives now and there does (`w` implicit)
* `Φ`: the power of a group

The result is the equivalence. -/
theorem counted_kinds_iff {w : SeenKind → Bool} (hw : w (true, true) = true) (Φ : SeenPower) :
    KindNumbersAxioms (true, true) Φ ∧ CountsOnly (true, true) w Φ ↔
      ∃ (ξ : ℝ) (u : ℝ → ℝ), 0 < ξ ∧ (∀ N, 0 < N → 0 < u N) ∧
        ∀ g, IsKindGroup (true, true) g → Φ g = dividedBy ξ u (countedOf w g) := by
  constructor
  · rintro ⟨h, hc⟩
    exact (counted_divided_iff hw Φ).1 ⟨h.oneKind, hc⟩
  · rintro ⟨ξ, u, hξ, hu, h⟩
    exact ⟨(hasKindDivisor_counted hw hξ hu h).axioms,
      ((counted_divided_iff hw Φ).2 ⟨ξ, u, hξ, hu, h⟩).2⟩

/-- **The lists over time**, with the axioms of `Trial/Power/BirthsKindsNumbers.lean` at one
moment: each two of the three demands leave the sum over everybody, over who lives there, or over
who lives now, divided by some function of the number of those who are summed up; and all three
contradict each other.

* `p`: the parameters over time
* `Φ`: the power of a group

The result is the conjunction of the three equivalences and of the contradiction. -/
theorem divided_lists (p : LongPar) (Φ : SeenPower) :
    (KindNumbersAxioms (true, true) Φ ∧ AxiomSeenDeathSame p Φ ∧ AxiomSeenOwn p Φ ↔
      ∃ (ξ : ℝ) (u : ℝ → ℝ), 0 < ξ ∧ (∀ N, 0 < N → 0 < u N) ∧
        ∀ g, IsKindGroup (true, true) g → Φ g = dividedBy ξ u (countedOf everybody g)) ∧
    (KindNumbersAxioms (true, true) Φ ∧ AxiomSeenAbsent p Φ ∧ AxiomSeenOwn p Φ ↔
      ∃ (ξ : ℝ) (u : ℝ → ℝ), 0 < ξ ∧ (∀ N, 0 < N → 0 < u N) ∧
        ∀ g, IsKindGroup (true, true) g → Φ g = dividedBy ξ u (countedOf livesThere g)) ∧
    (KindNumbersAxioms (true, true) Φ ∧ AxiomSeenAbsent p Φ ∧ AxiomSeenDeathSame p Φ ↔
      ∃ (ξ : ℝ) (u : ℝ → ℝ), 0 < ξ ∧ (∀ N, 0 < N → 0 < u N) ∧
        ∀ g, IsKindGroup (true, true) g → Φ g = dividedBy ξ u (countedOf livesNow g)) ∧
    ¬ (KindNumbersAxioms (true, true) Φ ∧ AxiomSeenAbsent p Φ ∧ AxiomSeenDeathSame p Φ ∧
      AxiomSeenOwn p Φ) := by
  refine ⟨?_, ?_, ?_, fun h => any_not_three p h.1.ratio h.2⟩
  · rw [← counted_kinds_iff (w := everybody) rfl]
    exact and_congr_right fun h => any_all_iff p h.ratio
  · rw [← counted_kinds_iff (w := livesThere) rfl]
    exact and_congr_right fun h => any_there_iff p h.ratio
  · rw [← counted_kinds_iff (w := livesNow) rfl]
    exact and_congr_right fun h => any_now_iff p Φ

end Births

end SafeAgents
