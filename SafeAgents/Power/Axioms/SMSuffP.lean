import SafeAgents.Power.Axioms.FirstPRound
import SafeAgents.Power.Axioms.SMGadgets
import SafeAgents.Power.Axioms.SMSuffI
import SafeAgents.Power.Axioms.Weighted

/-!
# An aggregate of level P that meets the hypotheses on the SemiMarkov domain, but (P4a)

The aggregate `smWLogSumPP I κ ξ`: `P = −κ ld Σ_h w_h 2^(−ξ I_h)`, the sum over the counted
humans with their weights (`notes/phase-a-g-semimarkov.md`, Section 3.4). For `κ, ξ > 0`:

* for every individual power object `I`, it meets (P1a), (P2a) and (P3a) with unit weights and
  has the log-sum form (`smWLogSumPP_axiomsP`), and it meets (P1a) and (Split) for weighted players
  and the continuity in a weight, and has the weighted log-sum form (`smWLogSumPP_axiomsW`);
* where `I` meets (I7-S), it meets (P8-S) (`smWLogSumPP_axiomP8S`);
* for `I = smLdSumIP (levelCEndGAC ω) λ`, it meets (P5-SC) (`smWLogSumPP_axiomP5SC`): a static
  component in which every counted human lies in `k` of its goals shifts every power by `λ ld k`.

(P4a) is not proved here: it asks that the old humans keep their powers when a human is added to a
model (`SemiMarkovModel.addHuman`), that is the capabilities with the discount weights of
`levelCEndGAC ω`, while the lemma of the operations (`SemiMarkovModel.domQB_addHuman_old`) has
the weight 1 and the laws of the model (`SemiMarkovModel.WF`), which the reading does not ask.
The variant with the laws of the models (`AxiomP4aSMWF`) holds for `smLdSumIP (levelCEndGAC ω) λ`
and `ξ > 0` (`smWLogSumPP_axiomP4aSMWF`, `SafeAgents/Power/Axioms/SMSuffP4.lean`), and so does
(P4a) as read, on every model with admissible situations (`smWLogSumPP_axiomP4aSM`,
`SafeAgents/Power/Axioms/SMSuffP4Plain.lean`, wave 11).
-/

namespace SafeAgents

open Set

/-! ### The aggregate -/

/-- **the weighted log-sum aggregate**: `P(x) = −κ ld Σ_h w_h 2^(−ξ I_h(x))`, the sum over the
humans whose power counts at `x`, `w_h` the weight of the record. The rule is that of `I`.

* `I`: the individual power object (level I) over ℝ
* `κ`, `ξ`: the factors of the form

The result is an aggregate object over ℝ. -/
noncomputable def smWLogSumPP (I : IPObject ℝ) (κ ξ : ℝ) : PPObject ℝ where
  rule := I.rule
  val := fun {_ _ _ _} W H π who x =>
    -κ * Real.logb 2 (((who x).map fun h => H.weight h * (2 : ℝ) ^ (-(ξ * I.val W H π h x))).sum)

/-- the value of the aggregate in a situation.

* `σ`: the situation of the SemiMarkov domain over ℝ
* `I`: the individual power object over ℝ
* `κ`, `ξ`: the factors of the form
* `x`: the state

The result is `σ.ppv (smWLogSumPP I κ ξ) x = −κ ld Σ_{h relevant at x} w_h 2^(−ξ I_h(x))`. -/
theorem SemiMarkovSit.ppv_smWLogSumPP (σ : SemiMarkovSit ℝ) (I : IPObject ℝ) (κ ξ : ℝ)
    (x : σ.X) :
    σ.ppv (smWLogSumPP I κ ξ) x = -κ * Real.logb 2
      (((σ.H.relevant x).map fun h => σ.H.weight h * (2 : ℝ) ^ (-(ξ * σ.ipv I h x))).sum) :=
  rfl

/-- a sum of positive weights times powers of 2 over a non-empty multiset is positive.

* `ξ`: the rate of the exponent (implicit)
* `m`: the weighted profile (implicit)
* `hne`: `m` is not empty
* `hpos`: every weight is positive

The result is `0 < Σ_{(w, x) ∈ m} w 2^(−ξ x)`. -/
theorem smW_sum_pos {ξ : ℝ} {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) (hpos : ∀ p ∈ m, 0 < p.1) :
    0 < (m.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have hall : ∀ p ∈ m, 0 < p.1 * (2 : ℝ) ^ (-(ξ * p.2)) := fun p hp =>
    mul_pos (hpos p hp) (Real.rpow_pos_of_pos two_pos _)
  refine lt_of_lt_of_le (hall a ha) (Multiset.single_le_sum (fun y hy => ?_) _
    (Multiset.mem_map.2 ⟨a, ha, rfl⟩))
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hy
  exact (hall p hp).le

/-- a sum of powers of 2 over a non-empty multiset is positive.

* `ξ`: the rate of the exponent (implicit)
* `m`: the profile (implicit)
* `hne`: `m` is not empty

The result is `0 < Σ_{x ∈ m} 2^(−ξ x)`. -/
theorem smU_sum_pos {ξ : ℝ} {m : Multiset ℝ} (hne : m ≠ 0) :
    0 < (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  refine lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos (-(ξ * a)))
    (Multiset.single_le_sum (fun y hy => ?_) _ (Multiset.mem_map.2 ⟨a, ha, rfl⟩))
  obtain ⟨p, -, rfl⟩ := Multiset.mem_map.1 hy
  exact (Real.rpow_pos_of_pos two_pos _).le

/-- **the realised weighted profiles of the aggregate**: not empty, with positive weights, and
the aggregate is `−κ ld Σ w 2^(−ξ x)`.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `m`: the weighted profile (implicit)
* `v`: the aggregate (implicit)
* `hmv`: `m` is realised with the aggregate `v` (`SMWPPAt`)

The result is `m ≠ 0`, `∀ p ∈ m, 0 < p.1` and `v = −κ ld Σ_{(w, x) ∈ m} w 2^(−ξ x)`. -/
theorem smWLogSumPP_wppAt {I : IPObject ℝ} {κ ξ : ℝ} {m : Multiset (ℝ × ℝ)} {v : ℝ}
    (hmv : SMWPPAt I (smWLogSumPP I κ ξ) m v) :
    m ≠ 0 ∧ (∀ p ∈ m, 0 < p.1) ∧
      v = -κ * Real.logb 2 (m.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum := by
  obtain ⟨σ, x, hA, hpos, hne, -, rfl, rfl⟩ := hmv
  refine ⟨by simpa using hne, fun p hp => ?_, ?_⟩
  · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hp)
    exact hpos x h (by rw [hA.1.relevant_eq x]; exact hh)
  · rw [σ.ppv_smWLogSumPP, hA.1.relevant_eq x, Multiset.map_coe, Multiset.sum_coe, List.map_map]
    rfl

/-- **the realised profiles of the aggregate with unit weights**: not empty, and the aggregate is
`−κ ld Σ 2^(−ξ x)`.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `hmv`: `m` is realised with the aggregate `v` (`SMPPAt`)

The result is `m ≠ 0` and `v = −κ ld Σ_{x ∈ m} 2^(−ξ x)`. -/
theorem smWLogSumPP_ppAt {I : IPObject ℝ} {κ ξ : ℝ} {m : Multiset ℝ} {v : ℝ}
    (hmv : SMPPAt I (smWLogSumPP I κ ξ) m v) :
    m ≠ 0 ∧ v = -κ * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  obtain ⟨σ, x, hA, hU, hne, -, rfl, rfl⟩ := hmv
  refine ⟨by simpa using hne, ?_⟩
  rw [σ.ppv_smWLogSumPP, hA.1.relevant_eq x, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  congr 3
  refine List.map_congr_left fun h hh => ?_
  simp only [Function.comp_apply, hU x h (by rw [hA.1.relevant_eq x]; exact hh), one_mul]

/-! ### The readings with unit weights and the weighted readings -/

/-- **the aggregate meets (P1a), (P2a) and (P3a) and has the log-sum form**, for every `I` and
`κ, ξ > 0`: the aggregate of a realised profile is `−κ ld` of the sum of `2^(−ξ x)`, strictly
decreasing in each entry and continuous in the profile (`firstP_sum_cont`).

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`

The result is the conjunction of (P1a), (P2a), (P3a) and `SMPPLogSumForm` for `I` and
`smWLogSumPP I κ ξ`. -/
theorem smWLogSumPP_axiomsP {I : IPObject ℝ} {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ) :
    AxiomP1aSM I (smWLogSumPP I κ ξ) ∧ AxiomP2aSM I (smWLogSumPP I κ ξ) ∧
      AxiomP3aSM I (smWLogSumPP I κ ξ) ∧ SMPPLogSumForm I (smWLogSumPP I κ ξ) := by
  have hreal := fun {m : Multiset ℝ} {v : ℝ} =>
    smWLogSumPP_ppAt (I := I) (κ := κ) (ξ := ξ) (m := m) (v := v)
  have hanti := firstP_negLogb_strictAntiOn hκ
  have he := firstP_exp_strictAnti hξ
  have hep : ∀ x : ℝ, 0 < (2 : ℝ) ^ (-(ξ * x)) := fun _ => Real.rpow_pos_of_pos two_pos _
  refine ⟨?_, ⟨?_, ?_⟩, ?_, κ, ξ, hκ, hξ, fun m v h => (hreal h).2⟩
  -- (P1a)
  · intro m v v' h₁ h₂
    rw [(hreal h₁).2, (hreal h₂).2]
  -- (P2a), monotone part
  · intro r x y v w hv hw hxy
    obtain ⟨-, rfl⟩ := hreal hv
    obtain ⟨hne, rfl⟩ := hreal hw
    have hS := smU_sum_pos (ξ := ξ) hne
    rw [Multiset.map_cons, Multiset.sum_cons] at hS ⊢
    rw [Multiset.map_cons, Multiset.sum_cons]
    have := he hxy
    exact hanti (mem_Ioi.2 hS) (mem_Ioi.2 (by linarith)) (by linarith)
  -- (P2a), continuous part
  · intro m v hmv ε hε
    obtain ⟨hne, rfl⟩ := hreal hmv
    have hS := smU_sum_pos (ξ := ξ) hne
    obtain ⟨η, hη, hlog⟩ := Metric.continuousAt_iff.1
      ((firstP_negLogb_continuousOn κ).continuousAt (Ioi_mem_nhds hS)) ε hε
    obtain ⟨δ, hδ, hnear⟩ := firstP_sum_cont (S := univ) (firstP_exp_continuous ξ).continuousOn
      (m := m) (fun _ _ => mem_univ _) hη
    refine ⟨δ, hδ, fun m' v' hm'v' hn => ?_⟩
    obtain ⟨-, rfl⟩ := hreal hm'v'
    have := hlog (by rw [Real.dist_eq]; exact hnear m' hn fun _ _ => mem_univ _)
    rwa [Real.dist_eq] at this
  -- (P3a)
  · intro r₁ r₂ z z' v₁ v₂ v₁' v₂' _ h₁ h₂ h₁' h₂'
    obtain ⟨hn₁, rfl⟩ := hreal h₁
    obtain ⟨hn₂, rfl⟩ := hreal h₂
    obtain ⟨hn₁', rfl⟩ := hreal h₁'
    obtain ⟨hn₂', rfl⟩ := hreal h₂'
    have hS₁ := smU_sum_pos (ξ := ξ) hn₁
    have hS₂ := smU_sum_pos (ξ := ξ) hn₂
    have hS₁' := smU_sum_pos (ξ := ξ) hn₁'
    have hS₂' := smU_sum_pos (ξ := ξ) hn₂'
    rw [hanti.lt_iff_gt (mem_Ioi.2 hS₁) (mem_Ioi.2 hS₂),
      hanti.lt_iff_gt (mem_Ioi.2 hS₁') (mem_Ioi.2 hS₂')]
    simp only [Multiset.map_cons, Multiset.sum_cons]
    constructor <;> intro h <;> linarith

/-- **the aggregate meets the weighted readings and has the weighted log-sum form**, for every
`I` and `κ, ξ > 0`: (P1a) for weighted players, (Split) (`(w₁ + w₂) e = w₁ e + w₂ e`) and the
continuity in a weight.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `hκ`: `0 < κ`
* `hξ`: `0 < ξ`

The result is the conjunction of `Weighted.AxiomP1a`, `Weighted.AxiomSplit` and
`AxiomPWContSM` for `I` and `smWLogSumPP I κ ξ`, and `SMPPWeightedLogSumForm`. -/
theorem smWLogSumPP_axiomsW {I : IPObject ℝ} {κ ξ : ℝ} (hκ : 0 < κ) (hξ : 0 < ξ) :
    Weighted.AxiomP1a (SMWPPAt I (smWLogSumPP I κ ξ)) ∧
      Weighted.AxiomSplit (SMWPPAt I (smWLogSumPP I κ ξ)) ∧
      AxiomPWContSM I (smWLogSumPP I κ ξ) ∧ SMPPWeightedLogSumForm I (smWLogSumPP I κ ξ) := by
  have hreal := fun {m : Multiset (ℝ × ℝ)} {v : ℝ} =>
    smWLogSumPP_wppAt (I := I) (κ := κ) (ξ := ξ) (m := m) (v := v)
  refine ⟨?_, ?_, ?_, κ, ξ, hκ, hξ, fun m v h => (hreal h).2.2⟩
  -- (P1a), weighted
  · intro m v v' h₁ h₂
    rw [(hreal h₁).2.2, (hreal h₂).2.2]
  -- (Split)
  · intro m w₁ w₂ x v v' _ _ h₁ h₂
    rw [(hreal h₁).2.2, (hreal h₂).2.2]
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, add_assoc]
  -- the continuity in a weight
  · intro r w x v hv ε hε
    obtain ⟨hne, hpos, rfl⟩ := hreal hv
    have hS := smW_sum_pos (ξ := ξ) hne hpos
    rw [Multiset.map_cons, Multiset.sum_cons] at hS
    obtain ⟨η, hη, hlog⟩ := Metric.continuousAt_iff.1
      ((firstP_negLogb_continuousOn κ).continuousAt (Ioi_mem_nhds hS)) ε hε
    have he : 0 < (2 : ℝ) ^ (-(ξ * x)) := Real.rpow_pos_of_pos two_pos _
    refine ⟨η / (2 : ℝ) ^ (-(ξ * x)), div_pos hη he, fun w' v' hv' hw => ?_⟩
    obtain ⟨-, -, rfl⟩ := hreal hv'
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have hd : |w' * (2 : ℝ) ^ (-(ξ * x)) + (r.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum -
        (w * (2 : ℝ) ^ (-(ξ * x)) + (r.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum)| < η := by
      rw [show w' * (2 : ℝ) ^ (-(ξ * x)) + (r.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum -
          (w * (2 : ℝ) ^ (-(ξ * x)) + (r.map fun p => p.1 * (2 : ℝ) ^ (-(ξ * p.2))).sum)
          = (w' - w) * (2 : ℝ) ^ (-(ξ * x)) by ring, abs_mul, abs_of_pos he]
      rwa [lt_div_iff₀ he] at hw
    have := hlog (by rw [Real.dist_eq]; exact hd)
    rwa [Real.dist_eq] at this

/-! ### Compositions with a static component -/

/-- **the aggregate of a composition with a static component**, unit weights in `σ₁`: if `I`
meets (I7-S) and every counted human `h` has the power `c` at `x₂` in `σ₂` (as `μ h`), the
aggregate at `(x₁, x₂, fresh)` is that at `x₁` plus `κ ξ c`.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `i7`: (I7-S) for `I`
* `σ₁`, `σ₂`: the two timed situations over ℝ (implicit)
* `μ`, `κm`: the matching of movers and its way back (implicit)
* `x₁`, `x₂`: the start states (implicit)
* `hP`: the composition with a static component (`StaticPairSM`)
* `hU`: `σ₁` has unit weights
* `hne`: `σ₁` has counted humans
* `c`: the power at `x₂`
* `hc`: every counted human `h` of `σ₁` has the power `c` as `μ h` at `x₂` in `σ₂`

The result is `P(x₁, x₂, fresh) − P(x₁) = κ ξ c`. -/
theorem smWLogSumPP_par_static {I : IPObject ℝ} {κ ξ : ℝ} (i7 : AxiomI7SSM I)
    {σ₁ σ₂ : TimedSit ℝ} {μ : σ₁.S.M → σ₂.S.M} {κm : σ₂.S.M → σ₁.S.M} {x₁ : σ₁.X} {x₂ : σ₂.X}
    (hP : StaticPairSM σ₁ σ₂ μ κm x₁ x₂) (hU : σ₁.Unit) (hne : σ₁.humans ≠ []) (c : ℝ)
    (hc : ∀ h ∈ σ₁.humans, σ₂.ipv I (μ h) x₂ = c) :
    (σ₁.par σ₂ μ κm).ppv (smWLogSumPP I κ ξ) (x₁, x₂, .fresh) - σ₁.ppv (smWLogSumPP I κ ξ) x₁
      = κ * ξ * c := by
  have hrel' : (σ₁.par σ₂ μ κm).H.relevant (x₁, x₂, .fresh) = σ₁.humans :=
    hP.2.2.1.1.1.relevant_eq _
  have hrel₁ : σ₁.H.relevant x₁ = σ₁.humans := hP.1.1.1.relevant_eq x₁
  have hw : ∀ h ∈ σ₁.humans, σ₁.H.weight h = 1 := fun h hh => hU x₁ h (hrel₁ ▸ hh)
  rw [SemiMarkovSit.ppv_smWLogSumPP (σ₁.par σ₂ μ κm).toSemiMarkovSit I κ ξ (x₁, x₂, .fresh),
    SemiMarkovSit.ppv_smWLogSumPP, hrel', hrel₁]
  have e₁ : (σ₁.humans.map fun h => σ₁.H.weight h * (2 : ℝ) ^ (-(ξ * σ₁.ipv I h x₁)))
      = σ₁.humans.map fun h => (2 : ℝ) ^ (-(ξ * σ₁.ipv I h x₁)) :=
    List.map_congr_left fun h hh => by rw [hw h hh, one_mul]
  have e' : (σ₁.humans.map fun h => (σ₁.par σ₂ μ κm).H.weight h *
      (2 : ℝ) ^ (-(ξ * (σ₁.par σ₂ μ κm).ipv I h (x₁, x₂, .fresh))))
      = σ₁.humans.map fun h => (2 : ℝ) ^ (-(ξ * c)) * (2 : ℝ) ^ (-(ξ * σ₁.ipv I h x₁)) := by
    refine List.map_congr_left fun h hh => ?_
    have hw' : (σ₁.par σ₂ μ κm).H.weight h = 1 := hw h hh
    rw [hw', one_mul, i7 σ₁ σ₂ μ κm h x₁ x₂ hP hh, hc h hh, ← Real.rpow_add two_pos]
    ring_nf
  rw [e₁, e', List.sum_map_mul_left, Real.logb_mul (Real.rpow_pos_of_pos two_pos _).ne'
    (firstP_exp_sum_pos ξ _ hne).ne', Real.logb_rpow two_pos (by norm_num)]
  ring

/-- **(P8-S) for the aggregate**, where `I` meets (I7-S): with one counted human and unit weights
the aggregate is `κ ξ I`, and (I7-S) adds the powers.

* `I`: the individual power object (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `i7`: (I7-S) for `I`

The result is `AxiomP8SSM (smWLogSumPP I κ ξ)`. -/
theorem smWLogSumPP_axiomP8S {I : IPObject ℝ} {κ ξ : ℝ} (i7 : AxiomI7SSM I) :
    AxiomP8SSM (smWLogSumPP I κ ξ) := by
  intro σ₁ σ₂ μ κm h x₁ x₂ hP hU₁ hU₂ hh
  have hrel₂ : σ₂.H.relevant x₂ = [μ h] := by
    rw [hP.2.1.1.1.relevant_eq x₂, hP.2.2.2.2.2.2.2, hh]
    rfl
  have hw₂ : σ₂.H.weight (μ h) = 1 := hU₂ x₂ (μ h) (by rw [hrel₂]; exact List.mem_singleton_self _)
  have hd := smWLogSumPP_par_static (κ := κ) (ξ := ξ) i7 hP hU₁ (by rw [hh]; simp)
    (σ₂.ipv I (μ h) x₂) fun h' hh' => by rw [hh, List.mem_singleton] at hh'; rw [hh']
  rw [sub_eq_iff_eq_add'] at hd
  rw [hd, SemiMarkovSit.ppv_smWLogSumPP σ₂.toSemiMarkovSit, hrel₂]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw₂, one_mul]
  rw [firstP_negLogb_exp]

/-- the sum over a list of 1 where a test holds and 0 elsewhere is the count.

* `α`: the type of the entries (implicit)
* `l`: the list
* `p`: the test

The result is `Σ_{a ∈ l} (if p a then 1 else 0) = l.countP p`. -/
theorem sum_map_ite_one {α : Type} (l : List α) (p : α → Bool) :
    (l.map fun a => if p a then (1 : ℝ) else 0).sum = (l.countP p : ℝ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases ha : p a = true
    · simp [ha, ih, add_comm]
    · simp [ha, ih]

/-- **the power at a static state where `k` goals hold** is `λ ld k`, for the object
`smLdSumIP (levelCEndGAC ω) λ`.

* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `σ`: the timed situation (implicit)
* `hA`: `σ` is admissible
* `hst`: `σ` is static
* `x`: the state (implicit)
* `hx`: `x` is a start state
* `k`: the number of goals (implicit)
* `hk`: every counted human lies in `k` of its goals at `x` (`GoalCountAt`)
* `h`: the human (implicit)
* `hh`: `h` is counted

The result is `σ.ipv (smLdSumIP (levelCEndGAC ω) λ) h x = λ ld k`. -/
theorem smLdSumIP_static_count {ω lam : ℝ} {σ : TimedSit ℝ} (hA : σ.Adm) (hst : σ.IsStatic)
    {x : σ.X} (hx : σ.start x = true) {k : ℕ}
    (hk : σ.GoalCountAt σ.humans x k) {h : σ.S.M} (hh : h ∈ σ.humans) :
    σ.ipv (smLdSumIP (levelCEndGAC ω) lam) h x = lam * Real.logb 2 k := by
  classical
  obtain ⟨goals, tg, vol, hL, hnd, hcount⟩ := hk h hh
  rw [σ.ipv_smLdSumIP _ _ hL, List.sum_toFinset _ hnd]
  have e : (goals.map fun g => σ.capv (levelCEndGAC ω) h g x)
      = goals.map fun g => if tg g x then (1 : ℝ) else 0 :=
    List.map_congr_left fun g hg =>
      levelCEnd_capv_static hA hst ⟨hh, by rw [hL]; exact hg⟩ hL hx
  have ht : (fun g => σ.target h g x) = fun g => tg g x := by
    funext g
    simp only [SemiMarkovSit.target, hL]
    rfl
  rw [e, sum_map_ite_one, ← hcount, ht]

/-- **(P5-SC) for the aggregate of `smLdSumIP (levelCEndGAC ω) λ`**: a static component in which
every counted human lies in `k` of its goals gives every counted human the power `λ ld k` there
(`smLdSumIP_static_count`), so it changes the aggregate by `κ ξ λ ld k`
(`smWLogSumPP_par_static`), whatever the situations.

* `ω`, `lam`: the rate and the factor `λ` (implicit)
* `κ`, `ξ`: the factors of the form (implicit)
* `hω`: `0 ≤ ω`

The result is `AxiomP5SCSM (smWLogSumPP (smLdSumIP (levelCEndGAC ω) λ) κ ξ)`. -/
theorem smWLogSumPP_axiomP5SC {ω lam κ ξ : ℝ} (hω : 0 ≤ ω) :
    AxiomP5SCSM (smWLogSumPP (smLdSumIP (levelCEndGAC ω) lam) κ ξ) := by
  intro σ₁ σ₂ μ κm x₁ x₂ σ₁' σ₂' μ' κm' x₁' x₂' k hP hU₁ _ hne hP' hU₁' _ hne' _ hk hk'
  have i7 := smLdSumIP_axiomI7S (lam := lam) hω
  rw [smWLogSumPP_par_static i7 hP hU₁ hne (lam * Real.logb 2 k) fun h hh =>
      smLdSumIP_static_count hP.2.1 hP.2.2.2.1 hP.2.2.2.2.2.1 hk
        (by rw [hP.2.2.2.2.2.2.2]; exact List.mem_map_of_mem hh),
    smWLogSumPP_par_static i7 hP' hU₁' hne' (lam * Real.logb 2 k) fun h hh =>
      smLdSumIP_static_count hP'.2.1 hP'.2.2.2.1 hP'.2.2.2.2.2.1 hk'
        (by rw [hP'.2.2.2.2.2.2.2]; exact List.mem_map_of_mem hh)]

/-! ### The weighted witnesses -/

namespace SemiMarkovSit

/-- **the situation with other weights**: `σ` with the weight `wt` of every mover in its record.

* `σ`: the situation of the SemiMarkov domain over ℝ
* `wt`: the weights

The result is the situation. -/
abbrev withWeight (σ : SemiMarkovSit ℝ) (wt : σ.S.M → ℝ) : SemiMarkovSit ℝ :=
  { σ with H := { σ.H with weight := wt } }

/-- **the situation with positive weights is admissible** where `σ` is: the weights enter only
the clause of the positive weights.

* `σ`: the situation (implicit)
* `hA`: `σ` is admissible
* `wt`: the weights (implicit)
* `hw`: they are positive

The result is `(σ.withWeight wt).Adm`. -/
theorem adm_withWeight {σ : SemiMarkovSit ℝ} (hA : σ.Adm) {wt : σ.S.M → ℝ}
    (hw : ∀ i, 0 < wt i) : (σ.withWeight wt).Adm :=
  have w := hA.1.dataWF.1
  ⟨{ hA.1 with
      dataWF := ⟨⟨w.own_player, w.relevant_nodup, w.relevant_believed, w.joint_isPolicy,
        w.cond_isPolicy⟩, hA.1.dataWF.2⟩
      posWeights := fun _ i _ => hw i }, hA.2.1, hA.2.2⟩

/-- **the power of `smLdSumIP (levelCEndGAC ω) λ` does not read the weights**.

* `σ`: the situation
* `wt`: the weights
* `ω`, `lam`: the rate and the factor `λ`
* `h`: the human
* `x`: the state

The result is that the power in `σ.withWeight wt` is that in `σ`. -/
theorem ipv_withWeight (σ : SemiMarkovSit ℝ) (wt : σ.S.M → ℝ) (ω lam : ℝ) (h : σ.S.M)
    (x : σ.X) :
    (σ.withWeight wt).ipv (smLdSumIP (levelCEndGAC ω) lam) h x
      = σ.ipv (smLdSumIP (levelCEndGAC ω) lam) h x :=
  rfl

end SemiMarkovSit

/-- **the object is 1 on a goal that holds**, at a start state, for a listed goal of a counted
human.

* `ω`: the rate (implicit)
* `σ`: the situation (implicit)
* `hA`: `σ` is admissible
* `h`, `g`: the human and the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `goals`, `tg`, `vol`: the listed goals of `h` (implicit)
* `hL`: the goal set of `h` is that list
* `x`: the state (implicit)
* `hx`: `x` is a start state
* `ht`: `g` holds at `x`

The result is `σ.capv (levelCEndGAC ω) h g x = 1`. -/
theorem levelCEnd_capv_of_target {ω : ℝ} {σ : SemiMarkovSit ℝ} (hA : σ.Adm) {h : σ.S.M}
    {g : σ.Γ} (hg : σ.IsGoal h g) {goals : List σ.Γ} {tg : σ.Γ → σ.X → Bool} {vol : σ.Γ → ℝ}
    (hL : σ.H.goals h = GoalSet.listed goals tg vol) {x : σ.X} (hx : σ.start x = true)
    (ht : tg g x = true) : σ.capv (levelCEndGAC ω) h g x = 1 := by
  obtain ⟨-, ha, -⟩ := SemiMarkovSit.levelCEnd_goal hA hg x
  have hm : (σ.H.goals h).meaning g = .reach (tg g) := by
    rw [hL]
    rfl
  unfold SemiMarkovSit.capv
  rw [levelCEndGAC_val_eq _ _ _ _ _ ω hm ha (levelCEnd_not_sub_of_start _ hA.1.starts hx)]
  unfold EventGameForm.gac
  simp only [ht, ↓reduceIte]

/-- **the specification of the witness**: one branch, no time, the goal surely.

It has no parameters; the result is the specification. -/
def smWitnessSpec : SMGadget.Spec Unit := ⟨0, fun _ => 1, fun _ => 0, fun _ => 1⟩

/-- the specification of the witness meets the laws of a specification.

It has no parameters; the result is `smWitnessSpec.WF`. -/
theorem smWitnessSpec_wf : smWitnessSpec.WF :=
  ⟨le_rfl, fun _ => zero_le_one, by simp [smWitnessSpec], fun _ => le_rfl, fun _ => zero_le_one,
    fun _ => le_rfl⟩

/-- **the witness with the weight `w`**: the gadget of `smWitnessSpec` with the weight `w` of
every mover.

* `w`: the weight

The result is the situation of the SemiMarkov domain over ℝ. -/
noncomputable def smWitness (w : ℝ) : SemiMarkovSit ℝ :=
  (SMGadget.sit smWitnessSpec).toSemiMarkovSit.withWeight fun _ => w

/-- **the power of the human of the witness at `goal ()`** is `λ`: both goals hold there, so the
sum of the capabilities is 2.

* `ω`, `lam`: the rate and the factor `λ`
* `w`: the weight

The result is `(smWitness w).ipv (smLdSumIP (levelCEndGAC ω) λ) human (goal ()) = λ`. -/
theorem smWitness_ipv (ω lam w : ℝ) :
    (smWitness w).ipv (smLdSumIP (levelCEndGAC ω) lam) SMGadget.Mv.human (SMGadget.St.goal ())
      = lam := by
  have hA := (SMGadget.sit_adm smWitnessSpec_wf).1
  have hL : (SMGadget.sit smWitnessSpec).H.goals SMGadget.Mv.human
      = GoalSet.listed [SMGadget.Gl.main, SMGadget.Gl.later] SMGadget.target fun _ => 1 := rfl
  have h₁ := levelCEnd_capv_of_target (ω := ω) hA (g := SMGadget.Gl.main)
    ⟨List.mem_singleton_self _, List.mem_cons_self⟩ hL (x := SMGadget.St.goal ()) rfl rfl
  have h₂ := levelCEnd_capv_of_target (ω := ω) hA (g := SMGadget.Gl.later)
    ⟨List.mem_singleton_self _, List.mem_cons_of_mem _ List.mem_cons_self⟩ hL
    (x := SMGadget.St.goal ()) rfl rfl
  unfold smWitness
  rw [SemiMarkovSit.ipv_withWeight, SemiMarkovSit.ipv_smLdSumIP _ _ _ hL,
    @List.sum_toFinset _ _ (fun a b => Classical.propDecidable (a = b)) _ _ _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [h₁, h₂]
  norm_num

/-- **one human of the power `λ` with the weight `w` is realised**, for every aggregate.

* `ω`, `lam`: the rate and the factor `λ`
* `P`: the aggregate object
* `w`: the weight (implicit)
* `hw`: `0 < w`

The result is `SMWPPAt (smLdSumIP (levelCEndGAC ω) λ) P {(w, λ)} v` with `v` the aggregate of
the witness. -/
theorem smWPPAt_witness (ω lam : ℝ) (P : PPObject ℝ) {w : ℝ} (hw : 0 < w) :
    SMWPPAt (smLdSumIP (levelCEndGAC ω) lam) P {(w, lam)}
      ((smWitness w).ppv P (SMGadget.St.goal ())) := by
  refine ⟨smWitness w, SMGadget.St.goal (),
    SemiMarkovSit.adm_withWeight (SMGadget.sit_adm smWitnessSpec_wf).1 fun _ => hw,
    fun _ _ _ => hw, List.cons_ne_nil _ _, rfl, ?_, rfl⟩
  change (([(w, (smWitness w).ipv (smLdSumIP (levelCEndGAC ω) lam) SMGadget.Mv.human
    (SMGadget.St.goal ()))] : List (ℝ × ℝ)) : Multiset (ℝ × ℝ)) = _
  rw [smWitness_ipv]
  rfl

end SafeAgents
