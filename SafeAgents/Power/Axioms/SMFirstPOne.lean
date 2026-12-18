import SafeAgents.Power.Axioms.SMIPC01Race

/-!
# The level P for one counted human on the SemiMarkov domain

Step Y7 of `notes/phase-a-g-semimarkov.md`, Section 6, for one counted human: under Q1 for
sequences and for lotteries, Q3, the level C, (I1a) to (I4b), (I7-S), (P1a), (P2a) and (P8-S),
the aggregate of a realised one-human profile `{x}` is `κ x` with `κ > 0`
(`SMIPC01.one_linear`).  (C01) is not used.

* `SMIPC01.logForm_filled`: without (C01), the level I has the logarithmic form
  `λ ld Σ φ(m)` on every realised profile `m` that is filled (entries in `[0, 1]`, one of them
  positive), which includes the profiles of the timed part: the static multiples
  (`smStaticMultiples`) and `logForm_of_static`.
* `SMIPC01.racePair`: the static pair of the gadget `SMIPC01.sit` and the static situation
  `SMIPC01.stat k` (`race_staticPair`) has one counted human and unit weights, and realises the
  aggregates of its two components and of its race product as one-human profiles.
* `SMIPC01.one_linear`: the gadget realises every real `x` as the power of its human, the static
  situation the power `λ ld k`, (I7-S) gives their sum in the race product, and (P8-S) with (P1a)
  the shift relation `F (x + λ ld k) = F x + F (λ ld k)` for the aggregate `F` of one human;
  (P2a) makes `F` continuous and increasing, and the shift lemma on the whole line
  (`shift_linear_line`) makes it linear.
-/

namespace SafeAgents

namespace SMIPC01

open SMGadget

section Filled

variable {C : GACObject ℝ} {I : IPObject ℝ}

/-- **The logarithmic form on the filled profiles, without (C01)**: under Q1 for sequences and
for lotteries, Q3, the level C, (I1a) to (I4b) and (I7-S), every realised profile `m` that is
filled has the power `λ ld Σ φ(m)`, with `λ > 0` and `φ` continuous and strictly increasing on
`[0, 1]`, `φ 0 = 0`, `φ 1 = 1`.  The level C realises every filled profile
(`realised_of_fill`) and gives the static multiples (`smStaticMultiples`), so
`logForm_of_static` applies.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hQ1`: Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: Q3 (`AdditiveOuter`)
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the end of the
  event
* `hI1`, `hI2`, `hI3`, `hI4`: (I1a), (I2a), (I3a) and (I4b)
* `hI7`: (I7-S)

The result is the existence of such `λ` and `φ`. -/
theorem logForm_filled (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I) :
    ∃ (lam : ℝ) (φ : ℝ → ℝ), 0 < lam ∧ ContinuousOn φ (Set.Icc 0 1) ∧
      StrictMonoOn φ (Set.Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → Fill m →
        v = lam * Real.logb 2 (m.map φ).sum :=
  logForm_of_static hQ1 hAO (realised_of_fill hQL hAO h1 h2 h3 h4 h5) hI1 hI2 hI3 hI4 hI7
    (smStaticMultiples I (smFirstTheoremGACEnd hQL hAO C h1 h2 h3 h4 h5)
      (SMLeak.capv_mem_Icc_of_axioms h1 h2 h3 h4 h5))

end Filled

section Pair

variable {C : GACObject ℝ}

/-- **A static pair with one counted human, its aggregates realised**: for a capability object
with the form `SMGACForm` and values in `[0, 1]` on the timed part, every filled profile `m` and
every `k ≥ 1`, the gadget `sit` with the capabilities `m` and the static situation `stat k`
(`race_staticPair`) form a static pair with the one counted human `human` and unit weights; the
human has the profile `m` in the first component and `k` ones in the second, and the aggregates
of the two components and of the race product at `(x₁, x₂, fresh)` are realised as one-human
profiles (`SMPPAt`), the race product with the fresh start states (`raceFresh`).

* `C`: the capability object (implicit)
* `I`: the individual power object
* `P`: the aggregate object
* `hF`: `C` has the form `SMGACForm`
* `hmem`: the capabilities of the timed part lie in `[0, 1]`
* `m`: the profile (implicit)
* `hm`: `m` is filled
* `k`: the number of goals of the static situation (implicit)
* `hk`: `1 ≤ k`

The result is such a static pair, with its human, start states and realisations. -/
theorem racePair (I : IPObject ℝ) (P : PPObject ℝ) (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {m : Multiset ℝ} (hm : Fill m) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M)
      (x₁ : σ₁.X) (x₂ : σ₂.X), StaticPairSM σ₁ σ₂ μ κ x₁ x₂ ∧ σ₁.Unit ∧ σ₂.Unit ∧
      σ₁.humans = [h] ∧ SMIPAt C I m (σ₁.ipv I h x₁) ∧
      SMIPAt C I (Multiset.replicate k 1) (σ₂.ipv I (μ h) x₂) ∧
      SMPPAt I P {σ₁.ipv I h x₁} (σ₁.ppv P x₁) ∧
      SMPPAt I P {σ₂.ipv I (μ h) x₂} (σ₂.ppv P x₂) ∧
      SMPPAt I P {(σ₁.par σ₂ μ κ).ipv I h (x₁, x₂, .fresh)}
        ((σ₁.par σ₂ μ κ).ppv P (x₁, x₂, .fresh)) := by
  obtain ⟨p, hpm⟩ := exists_point (rfl : Multiset.card m = Multiset.card m)
  have hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 := fun j =>
    hm.1 _ (hpm ▸ Multiset.mem_map_of_mem p (Finset.mem_univ_val j))
  have hpos : ∃ j, 0 < p j := by
    obtain ⟨y, hy, hy0⟩ := hm.2
    rw [← hpm] at hy
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy
    exact ⟨j, hy0⟩
  obtain ⟨q, D, pos, hs, ⟨j₀, hj₀⟩, hcap⟩ := realise_sit hF hmem p hp hpos
  have hk0 : 0 < k := hk
  have hmp : ((List.finRange (Multiset.card m)).map p : Multiset ℝ) = m := by
    rw [← List.ofFn_eq_map, ← Fin.univ_val_map]
    exact hpm
  have hU₁ : (sit (spec q D) (Multiset.card m) (tgt pos)).Unit := fun _ _ _ => rfl
  have hU₂ : (stat k).Unit := fun _ _ _ => rfl
  have hU₃ : (raceFresh (spec q D) (Multiset.card m) (tgt pos) k).Unit := fun _ _ _ => rfl
  refine ⟨sit (spec q D) (Multiset.card m) (tgt pos), stat k, id, id, Mv.human, St.root, (),
    race_staticPair hs j₀ hj₀ hk0, hU₁, hU₂, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨_, Mv.human, St.root, List.finRange (Multiset.card m), tgt pos, fun _ => 1,
      (sit_adm hs j₀ hj₀).1, List.mem_singleton_self _, rfl, List.nodup_finRange _, rfl, ?_, rfl⟩
    exact (congrArg _ (List.map_congr_left fun j _ => hcap j)).trans hmp
  · refine ⟨_, Mv.human, (), List.finRange k, fun _ _ => true, fun _ => 1, (stat_adm hk0).1,
      List.mem_singleton_self _, rfl, List.nodup_finRange _, rfl, ?_, rfl⟩
    rw [List.map_congr_left fun i _ => stat_capv hF hmem hk0 i]
    simp only [List.map_const', List.length_finRange]
    rfl
  · exact ⟨(sit (spec q D) (Multiset.card m) (tgt pos)).toSemiMarkovSit, St.root,
      (sit_adm hs j₀ hj₀).1, hU₁, List.cons_ne_nil _ _, rfl, rfl, rfl⟩
  · exact ⟨(stat k).toSemiMarkovSit, (), (stat_adm hk0).1, hU₂, List.cons_ne_nil _ _, rfl, rfl,
      rfl⟩
  · exact ⟨(raceFresh (spec q D) (Multiset.card m) (tgt pos) k).toSemiMarkovSit,
      (St.root, (), .fresh), (raceFresh_adm hs j₀ hj₀ hk0).1,
      hU₃, List.cons_ne_nil _ _, rfl, rfl, rfl⟩

end Pair

section One

variable {I : IPObject ℝ} {P : PPObject ℝ}

/-- **the aggregate of one counted human**: the aggregate of a realised one-human profile `{x}`
(a choice), and 0 where none is realised.

* `I`: the individual power object
* `P`: the aggregate object
* `x`: the power of the human

The result is that real number. -/
noncomputable def onePF (I : IPObject ℝ) (P : PPObject ℝ) (x : ℝ) : ℝ :=
  by classical exact if h : ∃ v, SMPPAt I P {x} v then h.choose else 0

/-- Under (P1a), `onePF` is the aggregate of every realisation of `{x}`.

* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `hP1`: (P1a)
* `x`, `v`: the power and the aggregate (implicit)
* `h`: `{x}` is realised with the aggregate `v`

The result is `onePF I P x = v`. -/
theorem onePF_eq (hP1 : AxiomP1aSM I P) {x v : ℝ} (h : SMPPAt I P {x} v) : onePF I P x = v := by
  have hx : ∃ v, SMPPAt I P {x} v := ⟨v, h⟩
  rw [onePF, dite_eq_left_of_eq_true (eq_true hx)]
  exact hP1 _ _ _ (Exists.choose_spec _) h

/-- **`P = κ I` on one-human profiles, without (C01)**: under Q1 for sequences and for lotteries,
Q3, the level C, (I1a) to (I4b), (I7-S), (P1a), (P2a) and (P8-S), there is `κ > 0` with `v = κ x`
for every realised one-human profile `{x}` with the aggregate `v`.  Every real `x` is the power of
the human of the gadget, whose filled profile `replicate N c` has `N φ(c) = 2^(x/λ)`
(`exists_replicate`); `racePair` and (I7-S) give the shift relation, (P2a) continuity and
monotony, and `shift_linear_line` the linear form.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `hQ1`: Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: Q3 (`AdditiveOuter`)
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the end of the
  event
* `hI1`, `hI2`, `hI3`, `hI4`: (I1a), (I2a), (I3a) and (I4b)
* `hI7`: (I7-S)
* `hP1`, `hP2`: (P1a) and (P2a)
* `hP8`: (P8-S)

The result is `∃ κ > 0` with `v = κ x` whenever `SMPPAt I P {x} v`. -/
theorem one_linear {C : GACObject ℝ} (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I) (hP1 : AxiomP1aSM I P)
    (hP2 : AxiomP2aSM I P) (hP8 : AxiomP8SSM P) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x v : ℝ, SMPPAt I P {x} v → v = κ * x := by
  have hF := smFirstTheoremGACEnd hQL hAO C h1 h2 h3 h4 h5
  have hmem := SMLeak.capv_mem_Icc_of_axioms h1 h2 h3 h4 h5
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hv⟩ :=
    logForm_filled hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7
  have hsr : ∀ (N : ℕ) (c : ℝ), ((Multiset.replicate N c).map φ).sum = N * φ c := by
    intro N c
    rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  -- the shift relation and the realisation of every real power
  have hboth : ∀ x : ℝ, ∀ k : ℕ, 1 ≤ k →
      SMPPAt I P {x} (onePF I P x) ∧
      onePF I P (x + lam * Real.logb 2 k) = onePF I P x + onePF I P (lam * Real.logb 2 k) := by
    intro x k hk
    have hy : (0 : ℝ) < (2 : ℝ) ^ (x / lam) := Real.rpow_pos_of_pos two_pos _
    obtain ⟨N, c, hN, hc0, hc1, hNc⟩ := exists_replicate hφc hφm hφ0 hy
    have hm : Fill (Multiset.replicate N c) := fill_replicate hN hc0 hc1.le
    obtain ⟨σ₁, σ₂, μ, κ, h, x₁, x₂, hP, hU₁, hU₂, hhum, r₁, r₂, q₁, q₂, q₃⟩ :=
      racePair I P hF hmem hm hk
    have e₁ : σ₁.ipv I h x₁ = x := by
      rw [hv _ _ r₁ hm, hsr, hNc, Real.logb_rpow two_pos (by norm_num)]
      field_simp
    have e₂ : σ₂.ipv I (μ h) x₂ = lam * Real.logb 2 k := by
      rw [hv _ _ r₂ (fill_replicate hk one_pos le_rfl), hsr, hφ1, mul_one]
    have e₃ : (σ₁.par σ₂ μ κ).ipv I h (x₁, x₂, .fresh) = x + lam * Real.logb 2 k := by
      rw [hI7 σ₁ σ₂ μ κ h x₁ x₂ hP (hhum ▸ List.mem_singleton_self h), e₁, e₂]
    rw [e₁] at q₁
    rw [e₂] at q₂
    rw [e₃] at q₃
    refine ⟨(onePF_eq hP1 q₁).symm ▸ q₁, ?_⟩
    rw [onePF_eq hP1 q₁, onePF_eq hP1 q₂, onePF_eq hP1 q₃]
    exact hP8 σ₁ σ₂ μ κ h x₁ x₂ hP hU₁ hU₂ hhum
  have hreal : ∀ x, SMPPAt I P {x} (onePF I P x) := fun x => (hboth x 1 le_rfl).1
  -- continuity ((P2a))
  have hcont : Continuous (onePF I P) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    obtain ⟨δ, hδ, hδv⟩ := hP2.2 _ _ (hreal x) ε hε
    refine ⟨δ, hδ, fun y hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    refine hδv _ _ (hreal y) ⟨[x], [y], rfl, rfl, ?_⟩
    exact List.Forall₂.cons (by rw [abs_sub_comm]; exact hxy) List.Forall₂.nil
  -- the shift lemma on the whole line
  obtain ⟨κ, hκ⟩ := shift_linear_line hcont hlam fun x k hk => (hboth x k hk).2
  have hκ0 : 0 < κ := by
    have q0 := hreal 0
    have q1 := hreal 1
    rw [← Multiset.cons_zero] at q0 q1
    have := hP2.1 0 0 1 _ _ q0 q1 one_pos
    rw [hκ 0, hκ 1] at this
    linarith
  refine ⟨κ, hκ0, fun x v hxv => ?_⟩
  rw [← onePF_eq hP1 hxv, hκ x]

end One

end SMIPC01

end SafeAgents
