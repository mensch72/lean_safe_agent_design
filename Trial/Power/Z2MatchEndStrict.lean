import Trial.Power.Z2MatchEndModel

/-!
# Trial: The composition axiom asked only where capabilities multiply is strictly weaker

`not_axiomP8Z_of_logPowTick`: an aggregate that is the individual power of the one counted human,
for a power with formula (2) and a capability `C = G(E a^τ)`, does not meet (P8-Z).  The pair of the
proof is that of (I7-Z) (`SafeAgents/Power/Axioms/TickZ2.lean`): the second component stops inside
its event of duration 0, so that the product stops before the first component moves, and the power
at the product does not depend on the probability of a success in the first component.

`axiomP8ZMatch_and_not_axiomP8Z_sumOfIP`: so the sum `∑ I` of the powers `I = λ ld ∑ C^ζ` meets
(P8-Zm) and not (P8-Z) (wave 12, second round of task S3TI).  The corresponding statement for the
individual power is `exists_axiomI7ZMatch_not_axiomI7Z`, that for the general layer
`exists_axiomP8ZGenFaithful_not_axiomP8ZGen`.
-/

namespace SafeAgents

open Set Z2Gadget

/-- **(P8-Z) contradicts formula (2) for the aggregate of one human** on the Tick domain: if the
aggregate at the start states of the situations with one counted human is the individual power of
that human, and that power is `λ ld ∑ C^ζ` for a capability `C = G(E a^τ)`.  At the pair of the
proof the first component has the capabilities `G (a u)` and `G 1`, the product has `G 0` and
`G 1`; so by (P8-Z) the power at `G (a u)`, `G 1` is the same for `u = 0` and `u = 1`.

* `C`: the capability object (implicit)
* `I`: the individual power (implicit)
* `P`: the aggregate (implicit)
* `hC`: `C` has the mean form
* `lam`, `ζ`: the parameters of formula (2) (implicit)
* `hlam`, `hζ`: they are positive
* `hI`: formula (2) on every realised list of capabilities
* `hP`: `P(x) = I_h(x)` at the start states of the admissible situations with one counted human

The result is that `P` does not meet (P8-Z). -/
theorem not_axiomP8Z_of_logPowTick {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hC : MeanForm C) {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : ∀ (σ : TickSit ℝ) (h : σ.S.M) (x : σ.X), σ.Adm → σ.humans = [h] → σ.start x = true →
      σ.ppv P x = σ.ipv I h x) : ¬ AxiomP8Z P := by
  intro h8
  obtain ⟨G, a, ha, ha1, -, hGm, hG0, hform⟩ := hC
  let T : Fin 2 → St → Bool := ![fun x => decide (x = St.hit), fun _ => true]
  have hp₂ : ∀ _ : Fin 1, (0 : ℝ) ∈ Icc (0 : ℝ) 1 := fun _ => ⟨le_rfl, zero_le_one⟩
  have hA₂ : (sit 0 false allT fun _ => 0).Adm :=
    sit_adm (T := allT) (Or.inl rfl) (fun _ => rfl) hp₂ (g := 0) fun _ => rfl
  have key : ∀ u ∈ Icc (0 : ℝ) 1, lam * Real.logb 2 (G 1 ^ ζ) =
      lam * Real.logb 2 (G (a * u) ^ ζ + G 1 ^ ζ) +
        (sit 0 false allT fun _ => 0).ipv I Mv.human St.start := by
    intro u hu
    have hp₁ : ∀ g, (![u, 0] : Fin 2 → ℝ) g ∈ Icc (0 : ℝ) 1 := fun g => by
      fin_cases g
      exacts [hu, ⟨le_rfl, zero_le_one⟩]
    have hA₁ : (sit 1 true T ![u, 0]).Adm :=
      sit_adm (w := true) (Or.inr rfl) nofun hp₁ (g := 1) fun _ => rfl
    have hA : (par false T ![u, 0] allT fun _ => 0).Adm :=
      par_adm false hp₁ hp₂ (g₁ := 1) (fun _ => rfl) (g₂ := 0) fun _ => rfl
    have e₁ : (sit 1 true T ![u, 0]).ipv I Mv.human St.start =
        lam * Real.logb 2 (G (a * u) ^ ζ + G 1 ^ ζ) := by
      have hc : ∀ g : Fin 2, (sit 1 true T ![u, 0]).capv C Mv.human g St.start =
          (![G (a * u), G 1] : Fin 2 → ℝ) g := fun g =>
        (hform (sit 1 true T ![u, 0]) Mv.human g St.start hA₁
          ⟨List.mem_singleton.2 rfl, List.mem_finRange _⟩ rfl).trans
          ((congrArg G (tickDisc_sit ha 1 hA₁ g)).trans (by fin_cases g <;> simp [T]))
      have h := hI {G (a * u), G 1} ((sit 1 true T ![u, 0]).ipv I Mv.human St.start)
        ⟨_, Mv.human, St.start, List.finRange 2, _, _, hA₁, List.mem_singleton.2 rfl, rfl,
          List.nodup_finRange 2, rfl, congrArg (fun l : List ℝ => (l : Multiset ℝ))
            (List.map_congr_left (l := List.finRange 2) fun g _ => hc g), rfl⟩
      simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton] using h
    have e : (par false T ![u, 0] allT fun _ => 0).ipv I Mv.human (St.start, St.start, .fresh) =
        lam * Real.logb 2 (G 1 ^ ζ) := by
      have hc : ∀ g : Fin 2 × Fin 1, (par false T ![u, 0] allT fun _ => 0).capv C Mv.human g
          (St.start, St.start, .fresh) = (![G 0, G 1] : Fin 2 → ℝ) g.1 := fun g =>
        (hform (par false T ![u, 0] allT fun _ => 0) Mv.human g
          (St.start, St.start, .fresh) hA (par_isGoal _ _ _ _ _ g) rfl).trans
          ((congrArg G (tickDisc_cut ha hp₁ hp₂ hA g)).trans
            (by obtain ⟨g, g'⟩ := g; fin_cases g <;> simp [T, allT]))
      have h : TickIPAt C I {G 0, G 1}
          ((par false T ![u, 0] allT fun _ => 0).ipv I Mv.human (St.start, St.start, .fresh)) := by
        refine ⟨_, Mv.human, (St.start, St.start, .fresh), _, _, _, hA, List.mem_singleton.2 rfl,
          par_goals _ _ _ _ _ _, (List.nodup_finRange 2).product (List.nodup_finRange 1), rfl, ?_,
          rfl⟩
        exact congrArg (fun l : List ℝ => (l : Multiset ℝ))
          (List.map_congr_left (l := (List.finRange 2).product (List.finRange 1)) fun g _ => hc g)
      simpa only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, hG0, Real.zero_rpow hζ.ne', zero_add]
        using hI _ _ h
    have h := h8 (sit 1 true T ![u, 0]) (sit 0 false allT fun _ => 0) id id Mv.human St.start
      St.start hA₁ hA₂ ⟨hA.1, hA.2.1, fun h hh x hx => ?_⟩ rfl
      ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, ?_⟩
    · rw [hP _ Mv.human St.start hA₁ rfl rfl, hP _ Mv.human St.start hA₂ rfl rfl, e₁] at h
      rw [← h, ← e]
      exact (hP (par false T ![u, 0] allT fun _ => 0) Mv.human (St.start, St.start, .fresh) hA rfl
        rfl).symm
    · refine hA.2.2 h hh x ?_
      obtain ⟨x₁, x₂, φ⟩ := x
      cases φ <;> first | rfl | simp [parFreshStart, ParPhase.isFresh] at hx
    · intro μ hμ _
      rw [((isMove_iff 0 false μ).1 hμ).2]
      cases μ.a <;> rfl
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hGa : 0 < G a := hG0 ▸ hGm h0m ⟨ha.le, ha1.le⟩ ha
  have hG1 : 0 < G 1 := hG0 ▸ hGm h0m h1m zero_lt_one
  have k0 := key 0 h0m
  have k1 := key 1 h1m
  rw [mul_zero, hG0, Real.zero_rpow hζ.ne', zero_add] at k0
  rw [mul_one] at k1
  have hlt : Real.logb 2 (G 1 ^ ζ) < Real.logb 2 (G a ^ ζ + G 1 ^ ζ) :=
    Real.logb_lt_logb one_lt_two (Real.rpow_pos_of_pos hG1 ζ) (by
      have := Real.rpow_pos_of_pos hGa ζ
      linarith)
  have := mul_lt_mul_of_pos_left hlt hlam
  linarith

/-- **The sum of the powers `λ ld ∑ C^ζ` meets (P8-Zm) and not (P8-Z)** on the Tick domain [proved],
for the capability `levelCEndGAC 1` and all `λ, ζ > 0`; so (P8-Zm) is strictly weaker than (P8-Z).

* `lam`, `ζ`: the factor and the exponent (implicit)
* `hlam`, `hζ`: they are positive

The result is the conjunction of (P8-Zm) and the negation of (P8-Z) for the aggregate. -/
theorem axiomP8ZMatch_and_not_axiomP8Z_sumOfIP {lam ζ : ℝ} (hlam : 0 < lam) (hζ : 0 < ζ) :
    AxiomP8ZMatch (sumOfIP (powIP (levelCEndGAC 1) lam ζ)) ∧
      ¬ AxiomP8Z (sumOfIP (powIP (levelCEndGAC 1) lam ζ)) :=
  ⟨axiomP8ZMatch_of_SM (axiomP8ZSMMatch_sumOfIP (axiomI7ZSMMatch_powIP zero_le_one lam ζ)),
    not_axiomP8Z_of_logPowTick (meanForm_of_powForm tickGACPowForm_levelCEndGAC) hlam hζ
      (tickIPSumForm_of_SM (smIPSumForm_powIP zero_le_one hlam hζ)).2.2.2.2
      fun σ _ x hA hh _ => ppv_sumOfIP _ (σ := (levelCTimedOf σ).toSemiMarkovSit)
        (levelCTimedOf_adm hA).1 hh x⟩

end SafeAgents
