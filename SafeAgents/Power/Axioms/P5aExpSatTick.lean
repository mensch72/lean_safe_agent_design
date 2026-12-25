import SafeAgents.Power.Axioms.I6VerdictsClaim
import SafeAgents.Power.Axioms.P5aExpSat
import SafeAgents.Power.Axioms.P5aExpTick

/-!
# (P5a) with (A-P): which functions `f` occur on the Tick domain

The Tick analogue of `SafeAgents/Power/Axioms/P5aExpSat.lean`, with the same objects: the
capability `levelCEndGAC 1`, the individual power `P5aExp.ldIP` and the aggregates `P5aExp.aggPP` of
`P5aExp.sumAgg` and `P5aExp.prodAgg`.

* `P5aExp.tick_exp_iff`: **the functions `f` of (P5a) are exactly the functions `a e^(r x)`**.
* `P5aExp.tick_affine_or_exp_iff`: **those of (P5a) for equally many counted humans are exactly the
  functions `a x + b` and `a e^(r x) + b`**.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace P5aExp

variable {C : GACObject ℝ} {R : ℕ → ℕ → Prop} {Φ : List ℝ → ℝ} {f F : ℝ → ℝ}

/-- The individual power `ldIP C` is formula (2) with `λ = 1` and `ζ = 2` on the Tick domain.

* `C`: the capability object (implicit)

The result is the existence of `λ > 0` and `ζ > 1` with `I = λ ld ∑ C^ζ` on the realised
profiles. -/
theorem tick_ldIP : ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ),
    TickIPAt C (ldIP C) m v → v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum := by
  refine ⟨1, 2, one_pos, one_lt_two, ?_⟩
  rintro m v ⟨σ, h, x, goals, tg, vol, -, -, hL, hnd, -, rfl, rfl⟩
  rw [one_mul]
  exact congrArg (Real.logb 2) (sqSum_profile hL hnd x).symm

/-- The aggregate `aggPP C Φ` meets (P5a) on the Tick domain, where `Φ` keeps the order under a
common factor.

* `C`: the capability object (implicit)
* `R`: the relation on the numbers of counted humans (implicit)
* `Φ`: the function of the lists (implicit)
* `hΦ`: it keeps the order under a common factor

The result is `TickRel R C (aggPP C Φ)`. -/
theorem tick_aggPP_rel (hΦ : ScaleKeeps R Φ) : TickRel R C (aggPP C Φ) := by
  intro σ x₁ x₂ σ' x₁' x₂' γ hA hA' _ _ hR h0 _ hs hs' hlt
  have e : ∀ x, σ.ppv (aggPP C Φ) x = Φ (σ.humans.map fun h => sqSum C σ.W σ.H σ.π h x) :=
    fun x => by
      show Φ ((σ.H.relevant x).map _) = _
      rw [hA.1.relevant_eq x]
  have e' : ∀ x, σ'.ppv (aggPP C Φ) x =
      Φ (σ'.humans.map fun h => sqSum C σ'.W σ'.H σ'.π h x) := fun x => by
    show Φ ((σ'.H.relevant x).map _) = _
    rw [hA'.1.relevant_eq x]
  rw [e, e'] at hlt ⊢
  rw [map_scale σ.humans hA.1.listed hs, map_scale σ'.humans hA'.1.listed hs']
  refine hΦ _ _ _ (pow_pos h0 2) (by simpa using hR) ?_ ?_ hlt
  · intro y hy
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hy
    exact sqSum_nonneg h x₂
  · intro y hy
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hy
    exact sqSum_nonneg h x₂'

/-- The aggregate `aggPP C Φ` has the sum form (A-P) over `ldIP C` on the Tick domain, for a
capability with (C2a).

* `C`: the capability object (implicit)
* `Φ`: the function of the lists (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `h2`: `C` meets (C2a) on the Tick domain
* `hf`: `f` is continuous
* `hF`: `F` is strictly increasing
* `hΦ`: `Φ` is `F` of the sum of `f` over the logarithms

The result is `TickPPSumForm (ldIP C) (aggPP C Φ) f F`. -/
theorem tick_aggPP_sumForm (h2 : AxiomC2aTick C) (hf : Continuous f) (hF : StrictMono F)
    (hΦ : IsSumOf f F Φ) : TickPPSumForm (ldIP C) (aggPP C Φ) f F := by
  refine ⟨hf, hF.strictMonoOn _, ?_⟩
  rintro m v ⟨σ, x, hA, -, hx, rfl, rfl⟩
  show Φ ((σ.H.relevant x).map _) = _
  rw [hA.1.relevant_eq x, hΦ _ ?_, Multiset.map_coe, Multiset.sum_coe]
  · simp only [List.map_map]
    rfl
  · intro y hy
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hy
    obtain ⟨goals, tg, vol, hL⟩ := hA.1.listed h hh
    obtain ⟨g, hg, hpos⟩ := hA.2.2 h hh x hx
    exact sqSum_pos hL hg fun h0 => (h2 σ h g x hA ⟨hh, hg⟩ hx).1 h0 hpos

/-- **The hypotheses of the Tick claims are satisfiable**, for each function `Φ` with the two
properties: with the capability `levelCEndGAC 1`, the individual power `ldIP` and the aggregate
`aggPP Φ`.

* `R`: the relation on the numbers of counted humans (implicit)
* `Φ`: the function of the lists (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `hf`: `f` is continuous
* `hF`: `F` is strictly increasing
* `hΦ`: `Φ` is `F` of the sum of `f` over the logarithms
* `hR`: `Φ` keeps the order under a common factor

The result is some objects with the power form, formula (2), (A-P) with `f` and `F`, (P5a) for the
relation `R`, and realised profiles closed under common shifts by `δ < 0`. -/
theorem tick_sat (hf : Continuous f) (hF : StrictMono F) (hΦ : IsSumOf f F Φ)
    (hR : ScaleKeeps R Φ) :
    ∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ), TickGACPowForm C ∧
      (∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
        v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) ∧
      TickPPSumForm I P f F ∧ TickRel R C P ∧
      ∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
        ∃ w, TickPPAt I P (m.map fun a => a + δ) w := by
  refine ⟨levelCEndGAC 1, ldIP _, aggPP _ Φ, tickGACPowForm_levelCEndGAC, tick_ldIP,
    tick_aggPP_sumForm (levelCEndGAC_axiomC2aTick zero_le_one) hf hF hΦ, tick_aggPP_rel hR, ?_⟩
  rintro m v δ ⟨σ, x, -, hne, -, hm, -⟩ hδ
  have hm0 : m ≠ 0 := by
    rw [← hm]
    simpa using hne
  obtain ⟨hform, hmem⟩ := tickForm_of_pow tickGACPowForm_levelCEndGAC
  obtain ⟨lam, ζ, hlam, hζ, hI⟩ := tick_ldIP (C := levelCEndGAC 1)
  obtain ⟨σ', x₁, -, -, -, -, -, -, h1⟩ := tick_pair (aggPP (levelCEndGAC 1) Φ) hform hmem hlam
    (zero_lt_one.trans hζ) hI m hm0 δ hδ.le
  exact ⟨_, h1⟩

/-- **The functions `f` that (P5a) with (A-P) and formula (2) leaves on the Tick domain are exactly
the functions `a e^(r x)`**: the hypotheses of `FindingP5aExpWC` (`Trial/Power/TickReadings.lean`)
are met by some objects with the function `f` if and only if `f` is one of them.

* `f`: the function

The result is that equivalence. -/
theorem tick_exp_iff (f : ℝ → ℝ) :
    (∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (F : ℝ → ℝ), TickGACPowForm C ∧
      (∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
        v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) ∧
      TickPPSumForm I P f F ∧ AxiomP5aTick C P ∧
      ∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
        ∃ w, TickPPAt I P (m.map fun a => a + δ) w) ↔
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) := by
  constructor
  · rintro ⟨C, I, P, F, hC, hI, hP, h5, -⟩
    exact tick_exp_of_pow hC hI hP h5
  · rintro ⟨a, r, hf⟩
    obtain rfl : f = fun x => a * Real.exp (r * x) + 0 := funext fun x => by rw [hf, add_zero]
    obtain ⟨C, I, P, hC, hI, hP, h5, hcl⟩ := tick_sat (by fun_prop) strictMono_id
      (sumAgg_isSumOf a 0 r) (sumAgg_scaleKeeps a r)
    exact ⟨C, I, P, id, hC, hI, hP, tickRel_true.1 h5, hcl⟩

/-- **For (P5a) between situations with equally many counted humans the functions `f` on the Tick
domain are exactly the affine ones and `a e^(r x) + b`**.

* `f`: the function

The result is that the hypotheses, with (P5a) for equally many counted humans, are met by some
objects with the function `f` if and only if `f` is `a x + b` or `a e^(r x) + b` with `a ≠ 0`
(constants by `r = 0`). -/
theorem tick_affine_or_exp_iff (f : ℝ → ℝ) :
    (∃ (C : GACObject ℝ) (I : IPObject ℝ) (P : PPObject ℝ) (F : ℝ → ℝ), TickGACPowForm C ∧
      (∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
        v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum) ∧
      TickPPSumForm I P f F ∧ TickRel (fun i j => i = j) C P ∧
      ∀ (m : Multiset ℝ) (v δ : ℝ), TickPPAt I P m v → δ < 0 →
        ∃ w, TickPPAt I P (m.map fun a => a + δ) w) ↔
    ∃ a b r : ℝ, a ≠ 0 ∧
      ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b) := by
  constructor
  · rintro ⟨C, I, P, F, hC, ⟨lam, ζ, hlam, hζ, hI⟩, hP, h5, -⟩
    obtain ⟨hF, hmem⟩ := tickForm_of_pow hC
    exact tick_affine_or_exp hF hmem hlam (zero_lt_one.trans hζ) hI hP h5
  · rintro ⟨a, b, r, -, hf | hf⟩
    · obtain rfl : f = fun x => a * x + b := funext hf
      obtain ⟨C, I, P, h⟩ := tick_sat (by fun_prop) Real.exp_strictMono (prodAgg_isSumOf a b)
        (prodAgg_scaleKeeps_eq a b)
      exact ⟨C, I, P, _, h⟩
    · obtain rfl : f = fun x => a * Real.exp (r * x) + b := funext hf
      obtain ⟨C, I, P, h⟩ := tick_sat (by fun_prop) strictMono_id (sumAgg_isSumOf a b r)
        (sumAgg_scaleKeeps_eq a b r)
      exact ⟨C, I, P, _, h⟩

end P5aExp

end SafeAgents
