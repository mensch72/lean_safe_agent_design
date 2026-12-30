import SafeAgents.Power.Axioms.TForms

/-!
# The second and third forms of Proposition 5 satisfy (T7a)

`FindingT7aExcludesFirst` in `SafeAgents/Power/Axioms/TForms.lean` excludes the first form of
Proposition 5 from (T7a). Here the second and third forms are shown to satisfy (T7a): a common
shift of every entry of the sequence adds the same constant to the logarithm of the discounted sum,
independently of the length.

* **`TPSecondForm.axiomT7a`**: the second form satisfies (T7a).
* **`TPThirdForm.axiomT7a`**: the third form satisfies (T7a).
-/

namespace SafeAgents

private theorem tpAt_ne_nil {P : RoundPPObject ℝ} {T : RoundTPObject ℝ} {𝒟 : RoundDomain ℝ}
    {xs : List ℝ} {v : ℝ} (h : TPAt P T 𝒟 xs v) : xs ≠ [] := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, rest, -, -, -, -, hseq, -⟩ := h
  rw [← hseq]
  simp [ppSeq]

private theorem logForm_axiomT7a {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
    {𝒟 : RoundDomain ℝ} {lam γ η : ℝ} (hγ : 0 < γ)
    (hseq : TPOfSeq P T 𝒟 fun xs =>
      lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))) :
    AxiomT7a P T 𝒟 := by
  intro xs ys δ a b a' b' hδ hxa hyb hxa' hyb' hab
  have hne_xs : xs ≠ [] := tpAt_ne_nil hxa
  have hne_ys : ys ≠ [] := tpAt_ne_nil hyb
  have hpos_x : 0 < discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))) :=
    discSum_map_pos hγ hne_xs fun x _ => Real.rpow_pos_of_pos two_pos _
  have hpos_y : 0 < discSum γ (ys.map fun y => (2 : ℝ) ^ (-(η * y))) :=
    discSum_map_pos hγ hne_ys fun y _ => Real.rpow_pos_of_pos two_pos _
  have hshift : ∀ ws : List ℝ,
      discSum γ ((ws.map fun x => x + δ).map fun x => (2 : ℝ) ^ (-(η * x))) =
        (2 : ℝ) ^ (-(η * δ)) *
          discSum γ (ws.map fun x => (2 : ℝ) ^ (-(η * x))) := by
    intro ws
    have emap : ((ws.map fun x => x + δ).map fun x => (2 : ℝ) ^ (-(η * x))) =
        (ws.map fun x => (2 : ℝ) ^ (-(η * x))).map ((2 : ℝ) ^ (-(η * δ)) * ·) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp]
      rw [show -(η * (x + δ)) = -(η * x) + -(η * δ) by ring]
      rw [Real.rpow_add two_pos, mul_comm]
    rw [emap, discSum_map_mul]
  have hcpos : (0 : ℝ) < (2 : ℝ) ^ (-(η * δ)) := Real.rpow_pos_of_pos two_pos _
  have e1 : a = lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))) := by
    simpa using hseq xs a hxa
  have e2 : b = lam * Real.logb 2 (discSum γ (ys.map fun y => (2 : ℝ) ^ (-(η * y)))) := by
    simpa using hseq ys b hyb
  have e3 : a' = lam * Real.logb 2
      (discSum γ ((xs.map fun x => x + δ).map fun x => (2 : ℝ) ^ (-(η * x)))) := by
    simpa using hseq (xs.map fun x => x + δ) a' hxa'
  have e4 : b' = lam * Real.logb 2
      (discSum γ ((ys.map fun y => y + δ).map fun y => (2 : ℝ) ^ (-(η * y)))) := by
    simpa using hseq (ys.map fun y => y + δ) b' hyb'
  rw [e1, e2] at hab
  rw [e3, e4, hshift xs, hshift ys, Real.logb_mul hcpos.ne' hpos_x.ne',
    Real.logb_mul hcpos.ne' hpos_y.ne']
  have h1 : lam * (Real.logb 2 ((2 : ℝ) ^ (-(η * δ))) +
        Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x))))) =
      lam * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))) +
        lam * Real.logb 2 ((2 : ℝ) ^ (-(η * δ))) := by ring
  have h2 : lam * (Real.logb 2 ((2 : ℝ) ^ (-(η * δ))) +
        Real.logb 2 (discSum γ (ys.map fun y => (2 : ℝ) ^ (-(η * y))))) =
      lam * Real.logb 2 (discSum γ (ys.map fun y => (2 : ℝ) ^ (-(η * y)))) +
        lam * Real.logb 2 ((2 : ℝ) ^ (-(η * δ))) := by ring
  rw [h1, h2]
  linarith [hab]

/-- **The second form of Proposition 5 satisfies (T7a)**: a common shift of every entry adds the same constant to the logarithm of the discounted sum, whatever the lengths of the two sequences.

* `P`, `T`, `𝒟`: the present aggregate power, the trajectory-specific power and the domain
* `h`: `T` has the second form of Proposition 5

The result is `AxiomT7a P T 𝒟`. -/
theorem TPSecondForm.axiomT7a {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
    {𝒟 : RoundDomain ℝ} (h : TPSecondForm P T 𝒟) : AxiomT7a P T 𝒟 := by
  obtain ⟨lam, γ, η, hl, hγ, -, hη, hseq⟩ := h
  exact logForm_axiomT7a hγ hseq

/-- **The third form of Proposition 5 satisfies (T7a)**, the same way as the second. -/
theorem TPThirdForm.axiomT7a {P : RoundPPObject ℝ} {T : RoundTPObject ℝ}
    {𝒟 : RoundDomain ℝ} (h : TPThirdForm P T 𝒟) : AxiomT7a P T 𝒟 := by
  obtain ⟨lam, γ, η, hl, hγ, -, hη, hseq⟩ := h
  have hseq' : TPOfSeq P T 𝒟 fun xs =>
      (-lam) * Real.logb 2 (discSum γ (xs.map fun x => (2 : ℝ) ^ (-(η * x)))) := by
    intro xs v hv
    have := hseq xs v hv
    simpa [neg_mul] using this
  exact logForm_axiomT7a hγ hseq'

end SafeAgents
