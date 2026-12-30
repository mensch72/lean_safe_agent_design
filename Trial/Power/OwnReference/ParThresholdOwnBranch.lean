import Trial.Power.OwnReference.ParOwnBranch

/-!
# OWN-reference homotopies in the threshold and band of the constrained family

At `lowPoint`, every own reference is nonpositive.  Consequently, whenever the critical
threshold is nonnegative, every such reference lies below the threshold.  The assistance weight
and all shortfalls then vanish, and the own-reference equation has the same explicit unique
solution for all the other parameters.  This file turns that observation into connected solution
graphs over arbitrary parameter sets, and specializes it to the threshold and band homotopies.
-/

namespace SafeAgents.Constrained.ParOwnBranch

open Set Topology
open SafeAgents.Constrained

/-- Changing the threshold preserves all the sign conditions on the other parameters. -/
theorem withCrit_ok {P : Par} (hP : P.Ok) (crit : ℝ) : (P.withCrit crit).Ok := by
  exact ⟨hP.beta_pos, hP.betaA_pos, hP.betaL_pos, hP.betaP_pos,
    hP.band_pos, hP.floor_pos, hP.scale_pos⟩

/-- Changing the band preserves validity exactly when the new band is positive. -/
theorem withBand_ok {P : Par} (hP : P.Ok) {band : ℝ} (hb : 0 < band) :
    (P.withBand band).Ok := by
  exact ⟨hP.beta_pos, hP.betaA_pos, hP.betaL_pos, hP.betaP_pos,
    hb, hP.floor_pos, hP.scale_pos⟩

/-- Below a nonnegative threshold, the two net scores at `lowPoint` differ by `β_P`. -/
theorem low_net_sub_of_nonneg_crit {P : Par} (hP : P.Ok) (hcrit : 0 ≤ P.crit)
    {r : ℝ} (hr : r ≤ 0) :
    P.net lowPoint r true - P.net lowPoint r false = P.betaP := by
  have hw : P.weight r = 0 := weight_low hP (hr.trans hcrit)
  rw [Par.net_eq, Par.net_eq, hw]
  have ht : r - 1 ≤ 0 := by linarith
  simp [lowPoint, max_eq_left ht, max_eq_left hr]

/-- Below a nonnegative threshold, `lowPoint` chooses `true` with probability `sigmoid β_P`. -/
theorem low_law_true_of_nonneg_crit {P : Par} (hP : P.Ok) (hcrit : 0 ≤ P.crit)
    {r : ℝ} (hr : r ≤ 0) :
    P.law lowPoint r true = Real.sigmoid P.betaP := by
  rw [law_two (a := true) (b := false) hP.beta_pos (by decide) rfl r,
    low_net_sub_of_nonneg_crit hP hcrit hr]

/-- **Closed form below a nonnegative threshold.**  At `lowPoint`, the own-reference equation
has exactly one solution, namely `lowRef P.betaP`, independently of the threshold, band, floor,
penalty coefficients, and assistance strength. -/
theorem low_own_iff_of_nonneg_crit {P : Par} (hP : P.Ok) (hcrit : 0 ≤ P.crit) (r : ℝ) :
    own P lowPoint r ↔ r = lowRef P.betaP := by
  constructor
  · intro h
    have hmem := law_mem (P := P) (c := lowPoint) hP.beta_pos
      (by simp [lowPoint]) (by simp [lowPoint]) r
    have hp0 : 0 ≤ P.law lowPoint r true := hmem.1 true
    have hp1 := lawsOn_le_one hmem true
    change -1 + P.law lowPoint r true / 2 = r at h
    have hr : r ≤ 0 := by linarith
    rw [low_law_true_of_nonneg_crit hP hcrit hr] at h
    dsimp [lowRef]
    linarith
  · intro hr
    have hrle : r ≤ 0 := by
      rw [hr]
      dsimp [lowRef]
      linarith [Real.sigmoid_le_one P.betaP]
    change -1 + P.law lowPoint r true / 2 = r
    rw [low_law_true_of_nonneg_crit hP hcrit hrle, hr]
    rfl

/-- The unique closed-form solution is also the least own reference. -/
theorem low_ownLeast_iff_of_nonneg_crit {P : Par} (hP : P.Ok) (hcrit : 0 ≤ P.crit) (r : ℝ) :
    ownLeast P lowPoint r ↔ r = lowRef P.betaP := by
  constructor
  · intro h
    exact (low_own_iff_of_nonneg_crit hP hcrit r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (low_own_iff_of_nonneg_crit hP hcrit (lowRef P.betaP)).2 rfl
    · intro y hy
      rw [(low_own_iff_of_nonneg_crit hP hcrit y).1 hy]

/-- The unique closed-form solution is also the greatest own reference. -/
theorem low_ownGreatest_iff_of_nonneg_crit {P : Par} (hP : P.Ok) (hcrit : 0 ≤ P.crit) (r : ℝ) :
    ownGreatest P lowPoint r ↔ r = lowRef P.betaP := by
  constructor
  · intro h
    exact (low_own_iff_of_nonneg_crit hP hcrit r).1 h.1
  · intro hr
    subst r
    constructor
    · exact (low_own_iff_of_nonneg_crit hP hcrit (lowRef P.betaP)).2 rfl
    · intro y hy
      rw [(low_own_iff_of_nonneg_crit hP hcrit y).1 hy]

/-- The own-reference solution graph of a real-parameter family at `lowPoint`, restricted to a
set `s` of parameter values. -/
def lowGraphOn (F : ℝ → Par) (s : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ s ∧ own (F p.1) lowPoint p.2}

/-- On a parameter set where every family member is valid and has nonnegative threshold, the
whole own-reference graph is the graph of the explicit continuous branch, not just a selection. -/
theorem lowGraphOn_eq {F : ℝ → Par} {s : Set ℝ}
    (hF : ∀ t ∈ s, (F t).Ok) (hcrit : ∀ t ∈ s, 0 ≤ (F t).crit) :
    lowGraphOn F s = (fun t => (t, lowRef (F t).betaP)) '' s := by
  ext p
  rcases p with ⟨t, r⟩
  constructor
  · rintro ⟨ht, hown⟩
    refine ⟨t, ht, ?_⟩
    simp only [Prod.mk.injEq, true_and]
    exact ((low_own_iff_of_nonneg_crit (hF t ht) (hcrit t ht) r).1 hown).symm
  · rintro ⟨u, hu, heq⟩
    have htu : u = t := congrArg Prod.fst heq
    have hur : lowRef (F u).betaP = r := congrArg Prod.snd heq
    subst u
    subst r
    refine ⟨hu, ?_⟩
    exact (low_own_iff_of_nonneg_crit (hF t hu) (hcrit t hu) _).2 rfl

/-- The explicit low-reference branch gives a connected own-reference solution graph over every
connected parameter set on which the closed-form hypotheses hold and `β_P` is continuous. -/
theorem isConnected_lowGraphOn {F : ℝ → Par} {s : Set ℝ}
    (hF : ∀ t ∈ s, (F t).Ok) (hcrit : ∀ t ∈ s, 0 ≤ (F t).crit)
    (hs : IsConnected s) (hcont : ContinuousOn (fun t => (F t).betaP) s) :
    IsConnected (lowGraphOn F s) := by
  rw [lowGraphOn_eq hF hcrit]
  exact hs.image (fun t => (t, lowRef (F t).betaP))
    (continuousOn_id.prodMk (continuous_lowRef.comp_continuousOn hcont))

/-- The parameter projection of the explicit low-reference graph is exactly its parameter set. -/
theorem fst_lowGraphOn {F : ℝ → Par} {s : Set ℝ}
    (hF : ∀ t ∈ s, (F t).Ok) (hcrit : ∀ t ∈ s, 0 ≤ (F t).crit) :
    Prod.fst '' lowGraphOn F s = s := by
  rw [lowGraphOn_eq hF hcrit]
  ext t
  constructor
  · rintro ⟨⟨u, r⟩, ⟨v, hv, heq⟩, hut⟩
    have hvu : v = u := congrArg Prod.fst heq
    have hvt : v = t := by
      rw [hvu]
      exact hut
    rwa [← hvt]
  · intro ht
    refine ⟨(t, lowRef (F t).betaP), ⟨t, ht, rfl⟩, rfl⟩

/-- The constrained family with only its critical threshold changed. -/
def lowCritFamily (betaA betaP crit : ℝ) : Par :=
  (strengthPar.withStrengths betaA betaP).withCrit crit

/-- The constrained family with only its band width changed. -/
def lowBandFamily (betaA betaP band : ℝ) : Par :=
  (strengthPar.withStrengths betaA betaP).withBand band

/-- Validity of the threshold family for positive strengths. -/
theorem lowCritFamily_ok {betaA betaP : ℝ} (hA : 0 < betaA) (hP : 0 < betaP)
    (crit : ℝ) : (lowCritFamily betaA betaP crit).Ok := by
  exact withCrit_ok (withStrengths_ok hA hP) crit

/-- Validity of the band family for positive strengths and a positive band. -/
theorem lowBandFamily_ok {betaA betaP : ℝ} (hA : 0 < betaA) (hP : 0 < betaP)
    {band : ℝ} (hb : 0 < band) : (lowBandFamily betaA betaP band).Ok := by
  exact withBand_ok (withStrengths_ok hA hP) hb

/-- The complete own-reference graph over the nonnegative threshold ray. -/
def lowCritGraph (betaA betaP : ℝ) : Set (ℝ × ℝ) :=
  lowGraphOn (lowCritFamily betaA betaP) (Ici 0)

/-- The complete own-reference graph over the positive band ray. -/
def lowBandGraph (betaA betaP : ℝ) : Set (ℝ × ℝ) :=
  lowGraphOn (lowBandFamily betaA betaP) (Ioi 0)

/-- **Threshold homotopy.**  For positive strengths, the complete own-reference solution graph
at `lowPoint` is connected over all nonnegative critical thresholds. -/
theorem isConnected_lowCritGraph {betaA betaP : ℝ} (hA : 0 < betaA) (hP : 0 < betaP) :
    IsConnected (lowCritGraph betaA betaP) := by
  rw [lowCritGraph]
  apply isConnected_lowGraphOn (F := lowCritFamily betaA betaP) (s := Ici 0)
  · intro t _
    exact lowCritFamily_ok hA hP t
  · intro t ht
    simpa [lowCritFamily, Par.withCrit] using ht
  · exact isConnected_Ici
  · change ContinuousOn (fun _ : ℝ => betaP) (Ici 0)
    exact continuousOn_const

/-- Every nonnegative threshold occurs on the connected low-reference threshold graph. -/
theorem fst_lowCritGraph {betaA betaP : ℝ} (hA : 0 < betaA) (hP : 0 < betaP) :
    Prod.fst '' lowCritGraph betaA betaP = Ici 0 := by
  rw [lowCritGraph]
  apply fst_lowGraphOn (F := lowCritFamily betaA betaP) (s := Ici 0)
  · intro t _
    exact lowCritFamily_ok hA hP t
  · intro t ht
    simpa [lowCritFamily, Par.withCrit] using ht

/-- **Band homotopy.**  For positive strengths, the complete own-reference solution graph at
`lowPoint` is connected over all positive band widths. -/
theorem isConnected_lowBandGraph {betaA betaP : ℝ} (hA : 0 < betaA) (hP : 0 < betaP) :
    IsConnected (lowBandGraph betaA betaP) := by
  rw [lowBandGraph]
  apply isConnected_lowGraphOn (F := lowBandFamily betaA betaP) (s := Ioi 0)
  · intro t ht
    exact lowBandFamily_ok hA hP ht
  · intro t _
    norm_num [lowBandFamily, Par.withBand, Par.withStrengths, strengthPar]
  · exact isConnected_Ioi
  · change ContinuousOn (fun _ : ℝ => betaP) (Ioi 0)
    exact continuousOn_const

/-- Every positive band width occurs on the connected low-reference band graph. -/
theorem fst_lowBandGraph {betaA betaP : ℝ} (hA : 0 < betaA) (hP : 0 < betaP) :
    Prod.fst '' lowBandGraph betaA betaP = Ioi 0 := by
  rw [lowBandGraph]
  apply fst_lowGraphOn (F := lowBandFamily betaA betaP) (s := Ioi 0)
  · intro t ht
    exact lowBandFamily_ok hA hP ht
  · intro t _
    norm_num [lowBandFamily, Par.withBand, Par.withStrengths, strengthPar]

end SafeAgents.Constrained.ParOwnBranch
