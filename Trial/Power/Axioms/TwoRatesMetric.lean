import SafeAgents.Power.LPBellmanPaper
import SafeAgents.Power.Axioms.PaperC
import Trial.Power.Axioms.TwoRatesRounds

/-!
# Two-rates normalisation of the paper's long-term power

The least-loss plans in `Trial/Power/Axioms/TwoRatesRounds.lean` are variational
comparison objects for the candidate metric, not robot policies.  This file only
normalises the metric; it does not define or optimise a robot rule.

For one counted human put
`V(s) = ∑ g ∈ goals h, (paperC γh)^g(s)^ζ`.  With aggregate weight `ξ = 1/ζ`,
the step cost `2^(-η P(s))` is `V(s)^(-η/ζ)`, exactly the summand of
`roundLoss` with `θ = η/ζ`.  At `ρ = 1`, `2^(-paperLP)` is the expected
discounted sum of these step costs (`RoundModel.lpBellman_two_rpow_eq`).
-/

namespace SafeAgents.TwoRates

open SafeAgents

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- The count of goal capabilities whose negative `η/ζ` power is the step cost
in the two-rates rounds loss.  This is a metric quantity, not a robot policy. -/
noncomputable def twoRatesCount (γh ζ : ℝ) (M : RoundModel n St Ar Ah Γ ℝ)
    (π : St → FinDist ℝ Ar) (h : Fin n) (s : St) : ℝ :=
  ((M.goals h).map fun g => (paperC γh).val M π h g s ^ ζ).sum

/-- Coverage makes the two-rates count positive: some listed goal contains the
state and contributes `1^ζ = 1`; all the other capabilities are nonnegative. -/
theorem twoRatesCount_pos (γh ζ : ℝ) (hγh : 0 ≤ γh)
    (M : RoundModel n St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar)
    (hadm : Adm (roundDomain ℝ) M π) (h : Fin n) (s : St) :
    0 < twoRatesCount γh ζ M π h s := by
  obtain ⟨g, hg, ht⟩ := hadm.1.coverage h s
  unfold twoRatesCount
  refine lt_of_lt_of_le zero_lt_one ?_
  have hle : (paperC γh).val M π h g s ^ ζ ≤
      ((M.goals h).map fun g' => (paperC γh).val M π h g' s ^ ζ).sum := by
    apply List.single_le_sum (fun w hw => ?_) _ (List.mem_map_of_mem hg)
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hw
    exact Real.rpow_nonneg (paperC_nonneg hadm hg' hγh s) ζ
  rwa [paperC_target hadm hg ht, Real.one_rpow] at hle

/-- With one counted human and `ξ = 1/ζ`, the paper's present step cost is the
two-rates summand `V^(-η/ζ)`, where `V = twoRatesCount`. -/
theorem twoRates_presentCost (γh ζ η : ℝ) (M : RoundModel n St Ar Ah Γ ℝ)
    (π : St → FinDist ℝ Ar) (h : Fin n) (s : St)
    (hV : 0 < twoRatesCount γh ζ M π h s) :
    (2 : ℝ) ^ (-(η * (paperPP γh ζ (1 / ζ)).val M π [h] s)) =
      (twoRatesCount γh ζ M π h s) ^ (-(η / ζ)) := by
  have hP : (paperPP γh ζ (1 / ζ)).val M π [h] s =
      (1 / ζ) * Real.logb 2 (twoRatesCount γh ζ M π h s) := by
    unfold paperPP paperP ldSumPP paperIP paperI ldSumIP twoRatesCount
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [Real.logb_rpow two_pos (by norm_num)]
    simp
  rw [hP]
  have e : -(η * ((1 / ζ) * Real.logb 2 (twoRatesCount γh ζ M π h s))) =
      Real.logb 2 (twoRatesCount γh ζ M π h s) * (-(η / ζ)) := by
    ring
  rw [e, Real.rpow_mul zero_le_two, Real.rpow_logb two_pos (by norm_num) hV]

/-- At `ρ = 1`, `2^(-paperLP)` is the positive discounted cost `longCost`.
This is the paper's own Bellman theorem, specialised to its actual `P`, `T`, `L`
objects; no additional probabilistic argument is needed. -/
theorem two_rpow_neg_paperLP_longCost (γh ζ ξ γr η : ℝ) (hγr : 0 ≤ γr)
    (M : RoundModel n St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar)
    (hadm : Adm (roundDomain ℝ) M π) {who : List (Fin n)}
    (hwho : who.Nodup) (hne : who ≠ []) (s : St) :
    (2 : ℝ) ^ (-((paperLP γh ζ ξ γr η 1).val M π who s)) =
      M.longCost π M.joint γr
        (fun s' => (2 : ℝ) ^ (-(η * (paperPP γh ζ ξ).val M π who s'))) s := by
  unfold RoundModel.longCost
  simpa only [one_mul] using
    (RoundModel.lpBellman_two_rpow_eq (𝒟 := roundDomain ℝ)
      (P := paperPP γh ζ ξ) (T := paperTP γh ζ ξ γr η)
      (L := paperLP γh ζ ξ γr η 1) (lamT := 1) (lamL := 1)
      (γ := γr) (η := η) (ρ := 1) (κ := 1)
      (fun _ _ _ _ _ _ h => h) hγr (by norm_num) (by norm_num)
      (paperT_tpOfSeq (paperPP γh ζ ξ) γr η (roundDomain ℝ))
      (paperL_lpOfLaw (paperTP γh ζ ξ γr η) 1 (roundDomain ℝ))
      hadm hwho hne s)

/-- On a pure trajectory, `2^(-paperLP)` is the single discounted sum of the
two-rates step costs. -/
theorem two_rpow_neg_paperLP_of_restLaw_pure (γh ζ γr η : ℝ) (hγr : 0 ≤ γr)
    (M : RoundModel n St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar)
    (hadm : Adm (roundDomain ℝ) M π) (h : Fin n) (s : St) (rest : List St)
    (hrest : M.restLaw π M.joint s = FinDist.pure rest)
    (hV : ∀ s', 0 < twoRatesCount γh ζ M π h s') :
    (2 : ℝ) ^ (-((paperLP γh ζ (1 / ζ) γr η 1).val M π [h] s)) =
      discSum γr ((s :: rest).map fun s' =>
        (twoRatesCount γh ζ M π h s') ^ (-(η / ζ))) := by
  rw [two_rpow_neg_paperLP_longCost γh ζ (1 / ζ) γr η hγr M π hadm
    (List.nodup_singleton _) (by simp) s]
  unfold RoundModel.longCost
  rw [hrest, FinDist.expect_pure]
  apply congrArg (fun xs : List ℝ => discSum γr xs)
  apply List.map_congr_left
  intro s' _
  exact twoRates_presentCost γh ζ η M π h s' (hV s')

/-- On a pure trajectory, long-term power itself is minus the binary logarithm
of the discounted two-rates loss sum. -/
theorem paperLP_eq_neg_logb_discSum_of_restLaw_pure (γh ζ γr η : ℝ) (hγr : 0 ≤ γr)
    (M : RoundModel n St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar)
    (hadm : Adm (roundDomain ℝ) M π) (h : Fin n) (s : St) (rest : List St)
    (hrest : M.restLaw π M.joint s = FinDist.pure rest)
    (hV : ∀ s', 0 < twoRatesCount γh ζ M π h s') :
    (paperLP γh ζ (1 / ζ) γr η 1).val M π [h] s =
      -Real.logb 2 (discSum γr ((s :: rest).map fun s' =>
        (twoRatesCount γh ζ M π h s') ^ (-(η / ζ)))) := by
  have hpow := two_rpow_neg_paperLP_of_restLaw_pure γh ζ γr η hγr M π hadm h s rest hrest hV
  have hW : 0 < discSum γr ((s :: rest).map fun s' =>
      (twoRatesCount γh ζ M π h s') ^ (-(η / ζ))) := by
    rw [List.map_cons, discSum_cons]
    refine add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos (hV s) _) ?_
    exact mul_nonneg hγr (discSum_nonneg hγr fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      exact (Real.rpow_pos_of_pos (hV y) _).le)
  have hlog := congrArg (fun x : ℝ => Real.logb 2 x) hpow
  rw [Real.logb_rpow two_pos (by norm_num)] at hlog
  linarith

/-- The discounted sum over `List.range N` is exactly the rounds loss. -/
theorem discSum_range_roundLoss (g θ : ℝ) (V : ℕ → ℝ) (N : ℕ) :
    discSum g ((List.range N).map fun t => V t ^ (-θ)) = roundLoss g θ N V := by
  induction N with
  | zero => simp [discSum, roundLoss]
  | succ N ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, discSum_append_singleton,
        List.length_map, List.length_range, ih]
      simp only [roundLoss, Finset.sum_range_succ]

end SafeAgents.TwoRates
