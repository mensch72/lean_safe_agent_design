import Trial.Mind.SatisficeTotals

/-!
# Trial: satisficing active inference, 1b: the fixed length of the episode (plan Section 5.11; task
9.3)

* `obsAt_isSubProb`: the law of the reading of `r`'s `(k + 1)`-th move is non-negative and has mass
  at most 1, with no hypothesis on the length of the play.
* `obsAt_isProb`: if every play has at least `T` moves of `r`, it is a probability for every
  `k < T`.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω : Type}

/-! ### The laws of the readings; the fixed length of the episode -/

section Length

variable [CommRing K] [PartialOrder K] [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D}
  {σ : StatePolicy S X K} {r : S.M} {step : X → ℕ}

/-- the law of the reading of `r`'s `(k + 1)`-th move is a sub-probability: non-negative, of mass at
most 1.  With no hypothesis on the length of the play.

* `hG`, `hσ`: `G.WF`; `σ.IsPolicyAtDraws G`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[CommRing K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: ordered weights and
  well-formed waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the closed state policy, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `n`: the horizon of each search for the next draw
* `x`: the start state
* `k`: the number of `r`'s moves before

The result is `(obsAt G σ see r n x k).IsSubProb`. -/
theorem obsAt_isSubProb (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (see : Sensor S X Ω) (r : S.M)
    (n : ℕ) (x : X) (k : ℕ) : (obsAt G σ see r n x k).IsSubProb := by
  have hc : ∀ n x p, (ownDrawList G σ r n x).Charges p → ∃ x₁, (G.pre x₁).Charges p := by
    intro n
    induction n with
    | zero => rintro x p ⟨w, hw, -⟩; exact absurd hw (List.not_mem_nil)
    | succ n ih =>
      intro x p hp
      obtain ⟨m, hm, hp⟩ := FinDist.Charges.of_bind hp
      obtain ⟨-, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
      split_ifs at hp with ho
      · obtain rfl := FinDist.Charges.of_pure hp
        exact ⟨m.src, hmv.1⟩
      · exact ih m.dst p hp
  have h1 : ∀ n x, (ownDrawList G σ r n x).IsSubProb := by
    intro n
    induction n with
    | zero => exact fun x => ⟨fun p hp => absurd hp (List.not_mem_nil), zero_le_one⟩
    | succ n ih =>
      intro x
      refine (G.moveLaw_isSubProb hG hσ x).bind fun p _ _ => ?_
      split_ifs
      · exact (FinDist.isProb_pure _).isSubProb
      · exact ih _
  have hlaw : ∀ k, (ownDrawLaw G σ r n x k).IsSubProb ∧
      ∀ p, (ownDrawLaw G σ r n x k).Charges p → ∃ x₁, (G.pre x₁).Charges p := by
    intro k
    induction k with
    | zero => exact ⟨h1 n x, hc n x⟩
    | succ k ih =>
      refine ⟨ih.1.bind fun p hp hp0 => ?_, fun p hp => ?_⟩
      · obtain ⟨x₁, hx₁⟩ := ih.2 p.1 ⟨p.2, hp, hp0⟩
        refine (hσ.prob x₁ p.1 hx₁ (hG.menu_ok x₁ p.1 hx₁).1).isSubProb.bind fun a ha ha0 => ?_
        exact (hG.land_prob x₁ p.1 hx₁ a.1 (hσ.onMenu _ _ _ ⟨a.2, ha, ha0⟩)).isSubProb.bind
          fun _ _ _ => h1 n _
      · obtain ⟨q, -, hp⟩ := FinDist.Charges.of_bind hp
        obtain ⟨a, -, hp⟩ := FinDist.Charges.of_bind hp
        obtain ⟨x', -, hp⟩ := FinDist.Charges.of_bind hp
        exact hc n x' p hp
  refine (hlaw k).1.bind fun p hp hp0 => ?_
  obtain ⟨x₁, hx₁⟩ := (hlaw k).2 p.1 ⟨p.2, hp, hp0⟩
  exact (hσ.prob x₁ p.1 hx₁ (hG.menu_ok x₁ p.1 hx₁).1).isSubProb.bind fun a ha ha0 =>
    ((hG.land_prob x₁ p.1 hx₁ a.1 (hσ.onMenu _ _ _ ⟨a.2, ha, ha0⟩)).map _).isSubProb

/-- **the place of the fixed length of the episode**: if every play has at least `T` moves of `r`
(every terminal state has a count of at least `T`), the law of the reading of `r`'s `(τ + 1)`-th
move is a probability for every `τ < T`.  So the risk at every step is the divergence of a
probability from the preference weights.  This is the only place where satisficing active inference
uses a hypothesis on the length.

* `hG`, `hσ`, `hstep`, `hT`: `G.WF`; `σ.IsPolicyAtDraws G`; `Mind.CountsMoves G r step`; `∀ (x : X),
  G.isTerminal x = true → T ≤ step x`
* `h0`, `hn`, `hτ`: `step x₀ = 0`; `G.rank x₀ < n`; `τ < T`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of
  the form
* `Ω`: the readings
* `[CommRing K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: ordered weights and
  well-formed waiting times
* `G`: the form, with `hG`: it is well formed
* `σ`: the closed state policy, with `hσ`: it is a policy at the draws
* `see`: the sensor
* `r`: the agent
* `step`: the number of `r`'s moves before a state, with `hstep`: it counts them
* `T`: the number of steps, with `hT`: every terminal state has a count of at least `T`
* `n`: the horizon of each search for the next draw
* `x₀`: the start state, with `h0`: no move of `r` before it, and `hn`: its rank is below `n`
* `τ`: the step, with `hτ`: it is below `T`

The result is `(obsAt G σ see r n x₀ τ).IsProb`. -/
theorem obsAt_isProb (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (see : Sensor S X Ω)
    (hstep : CountsMoves G r step) (T : ℕ) (hT : ∀ x, G.isTerminal x = true → T ≤ step x) (n : ℕ)
    (x₀ : X) (h0 : step x₀ = 0) (hn : G.rank x₀ < n) (τ : ℕ) (hτ : τ < T) :
    (obsAt G σ see r n x₀ τ).IsProb := by
  refine ⟨(obsAt_isSubProb hG hσ see r n x₀ τ).1, ?_⟩
  -- the total of the mass of the reading at the step `τ`
  let F : ℕ → S.E → X → S.A → K := fun k e y a => if k = τ then (ownObs G see e y a).mass else 0
  have hF : ∀ j, τ < j → F j = 0 := fun j hj => by
    funext e y a; exact ite_eq_right (by omega)
  have h1 : ∀ m x, G.rank x < m → step x ≤ τ → moveTotal G σ (ownCm r step F) x = 1 := by
    intro m
    induction m with
    | zero => exact fun x hx => absurd hx (Nat.not_lt_zero _)
    | succ m ih =>
      intro x hx hs
      have hpre : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left fun ht => by
        have := hT x ht; omega
      rw [moveTotal_eq hG.rank_lt hσ.onMenu]
      refine (expect_congr_charged _ _ (fun _ => (1 : K)) fun p hp => ?_).trans (by
        rw [expect_const_smul, hpre, one_smul])
      refine (expect_congr_charged _ _ (fun _ => (1 : K)) fun a ha => ?_).trans (by
        rw [expect_const_smul, (hσ.prob x p hp (hG.menu_ok x p hp).1).2, one_smul])
      have hl := (hG.land_prob x p hp a (hσ.onMenu _ _ a ha))
      refine (expect_congr_charged _ _ (fun _ => (1 : K)) fun x' hx' => ?_).trans (by
        rw [expect_const_smul, hl.2, one_smul])
      have hm : G.IsMove ⟨x, p.1, p.2, a, x'⟩ := ⟨hp, hσ.onMenu _ _ _ ha, hx'⟩
      have hr : G.rank x' < G.rank x := hG.rank_lt _ hm
      have hs' := hstep _ hm
      simp only at hs'
      by_cases ho : S.owner p.1 = r
      · simp only [ho, ite_true] at hs'
        by_cases he : step x = τ
        · rw [moveTotal_ownCm_eq_zero hG.rank_lt hσ.onMenu hstep F (m + 1) x' (by omega)
            fun j hj => hF j (by omega)]
          simp only [ownCm, ho, ite_true, F, he, add_zero]
          exact (hl.map _).2
        · rw [ih x' (by omega) (by omega)]
          simp only [ownCm, ho, ite_true, F, he, ite_false, zero_add]
      · simp only [ho, ite_false, add_zero] at hs'
        rw [ih x' (by omega) (by omega)]
        simp only [ownCm, ho, ite_false, zero_add]
  have h2 := moveTotal_eq_sum hG hσ hstep F n (τ + 1) x₀ hn fun j hj => hF j (by omega)
  rw [h1 n x₀ hn (by omega), h0] at h2
  simp only [zero_add, F] at h2
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun k hk => ?_, zero_add] at h2
  · simp only [obsAt, FinDist.mass_bind]
    simpa only [ite_true] using h2.symm
  · have : k ≠ τ := (Finset.mem_range.1 hk).ne
    simp only [this, ite_false, expect_const_smul, smul_zero]

end Length

end Mind
end SafeAgents
