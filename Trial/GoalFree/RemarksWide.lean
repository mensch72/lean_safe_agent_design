import Trial.GoalFree.WideFive

/-!
# The five axioms on wide prospects do not keep infinite power out

The five axioms, asked of all wide prospects of a class (`FiveOn` in `WideFive.lean`), go with a
condition: with finitely many outcomes power is a real number. It cannot be left out: the constant
`∞` meets the five axioms themselves (`top_meets_five`), on every class.
-/

namespace SafeAgents.GoalFree

open MeasureTheory ProbabilityTheory Set

/-- **The constant `∞` meets the five axioms**, on every class of wide prospects.

* `D`: the class

The result: the five clauses of `FiveOn` on this class for the metric that is always `∞`; only the
condition that power is a real number if there are finitely many outcomes is missing. -/
theorem top_meets_five (D : WideProspect → Prop) :
    let Y : WideProspect → EReal := fun _ => ⊤
    (∀ (S : WideProspect) (Ω : Type) [MeasurableSpace Ω] (κ : Kernel S.Out Ω) [IsMarkovKernel κ],
      D S → D (S.noise κ) → Y (S.noise κ) ≤ Y S) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (v : Measure Ω) (A B : Type) [Nonempty A] [Nonempty B]
      (P : A → Measure (Ω × ℝ)) (Q : B → Measure (Ω × ℝ)), D ⟨Ω, A, P, v⟩ → D ⟨Ω, B, Q, v⟩ →
        (∀ a, ∃ q : PMF B, ∀ E, MeasurableSet E → ∀ t,
          P a (E ×ˢ Iic t) ≤ ∑' b, q b * Q b (E ×ˢ Iic t)) → Y ⟨Ω, A, P, v⟩ ≤ Y ⟨Ω, B, Q, v⟩) ∧
    (∀ S T : WideProspect, D S → D T → Y (S.andThen T) = Y S + Y T) ∧
    (∃ φ : EReal → EReal, StrictMono φ ∧ ∀ (C : Type) [Fintype C] (γ : C → ℝ)
      (U : C → WideProspect), (∀ c, 0 < γ c) → ∑ c, γ c = 1 → (∀ c, D (U c)) →
        φ (Y (WideProspect.lot γ U)) = ∑ c, ((γ c : ℝ) : EReal) * φ (Y (U c))) ∧
    ∀ S T : WideProspect, D S → D T → Y (S.coin T) = Y (S.choice T) - 1 := by
  classical
  intro Y
  refine ⟨fun _ _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl,
    fun _ _ _ _ => rfl, ⟨id, strictMono_id, fun C _ γ U h0 h1 _ => ?_⟩, fun _ _ _ _ => rfl⟩
  have e : ∀ c, ((γ c : ℝ) : EReal) * ⊤ = ⊤ := fun c => EReal.coe_mul_top_of_pos (h0 c)
  obtain ⟨c⟩ : Nonempty C := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at h1
  show (⊤ : EReal) = ∑ c, ((γ c : ℝ) : EReal) * ⊤
  rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.add_sum_erase _ _ (Finset.mem_univ c)]
  have h2 : (0 : EReal) ≤ ∑ _c' ∈ Finset.univ.erase c, ⊤ := Finset.sum_nonneg fun _ _ => le_top
  exact (EReal.top_add_of_ne_bot (EReal.bot_lt_zero.trans_le h2).ne').symm

end SafeAgents.GoalFree
