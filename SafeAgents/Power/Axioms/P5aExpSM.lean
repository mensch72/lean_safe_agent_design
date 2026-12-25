import SafeAgents.Power.Axioms.LevelCSelectionForms
import SafeAgents.Power.Axioms.P5aExp
import SafeAgents.Power.Axioms.SMFirstIP
import SafeAgents.Power.Axioms.SMMultiGadget

/-!
# (P5a) with (A-P) on the SemiMarkov domain: `f` is `a e^(r x)`

(P5a) (`AxiomP5aSM`) compares two situations in which every capability of every counted human at
`x₁` is `γ` times that at `x₂`.  With formula (2) for the individual power, `I = λ ld ∑ C^ζ`, the
scaling shifts every `I_h` by `λζ ld γ`, and with the additive form (A-P), `P = F (∑ f(I_h))`
(`SMPPSumForm`), the axiom says that common shifts keep the order of the sums `∑ f(I_h)`.  Every
nonempty profile of individual powers and its shift by any `δ < 0` are realised in one situation
(`P5aExp.sm_pair`, with the gadget `SMMulti.realise_sit` for several counted humans and two roots).

* `P5aExp.sm_exp`: **`f x = a e^(r x)`**, for a capability of the form `SMGACForm` with values in
  `[0, 1]`; `P5aExp.sm_exp_of_pow`: the same for the power form `SMGACPowForm`;
  `P5aExp.sm_exp_of_axioms`: the same from the axioms of the level C.  The affine `f` with a slope
  and an additive constant are excluded, since (P5a) compares situations with different numbers of
  counted humans.
* `P5aExp.sm_affine_or_exp`: where (P5a) is asked only for situations with equally many counted
  humans, `f` is affine or exponential, with an additive constant.
* `P5aExp.smForm_of_pow`: the power form is a case of `SMGACForm`, with values in `[0, 1]`.

The claim `FindingP5aExpSM` (`Trial/Power/SemiMarkovReadings.lean`) follows from the first result;
its hypothesis that the realised profiles are closed under shifts is not needed.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace P5aExp

/-! ### The power form -/

/-- The mean discount of the hitting time lies in `[0, 1]`, in an admissible timed situation, for a
goal of a counted human.

* `a`: the discount factor per unit of time (implicit)
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `σ`: the timed situation (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state

The result is that the expectation of `a^τ` (0 where the goal is not hit) lies in `[0, 1]`. -/
theorem sm_disc_mem {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {σ : TimedSit ℝ} (hA : σ.Adm)
    {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g) (x : σ.X) :
    ((σ.hitTimeLaw h g x).expect fun o => match o with
      | some k => Real.rpow a k
      | none => 0) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, hσ⟩ := SemiMarkovSit.levelCEnd_goal hA.1 hg x
  have hP : (σ.hitTimeLaw h g x).IsProb :=
    (EventGameForm.pathLaw_isProb _ hA.1.1.gameWF _ hσ _ x).map _
  refine ⟨levelCEnd_expect_nonneg hP.1 fun o _ => ?_,
    (levelCEnd_expect_le_one hP fun o ho => ?_).1⟩
  · rcases o with _ | k
    · exact le_rfl
    · exact (Real.rpow_pos_of_pos ha0 k).le
  · rcases o with _ | k
    · exact zero_le_one
    · obtain ⟨hist, hc, hhist⟩ := FinDist.charges_map_iff.1 ho
      have hk : 0 ≤ k := levelCEnd_hitTime_nonneg σ.W
        (fun m hm hwp => (hA.2.time m hm).2 hwp) hA.2.events hσ (σ.target h g) x hc k hhist
      exact Real.rpow_le_one ha0.le ha1.le hk

/-- **The power form is a case of `SMGACForm`, with values in `[0, 1]`**: `f x = x^(1/s)`.

* `C`: the capability object (implicit)
* `hC`: `C` has the form `SMGACPowForm`

The result is `SMGACForm C`, and that the capabilities of the goals of the counted humans at the
start states of the admissible timed situations lie in `[0, 1]`. -/
theorem smForm_of_pow {C : GACObject ℝ} (hC : SMGACPowForm C) :
    SMGACForm C ∧ ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨s, a, hs, ha0, ha1, hform⟩ := hC
  refine ⟨⟨fun x => x ^ s⁻¹, a, (Real.continuous_rpow_const (inv_nonneg.2 hs.le)).continuousOn,
    fun x hx y _ hxy => Real.rpow_lt_rpow hx.1 hxy (inv_pos.2 hs),
    Real.zero_rpow (inv_ne_zero hs.ne'), Real.one_rpow _, ha0, ha1, fun σ h g x hA hg hx => ?_⟩,
    fun σ h g x hA hg hx => ?_⟩
  · show (σ.capv C h g x) ^ s⁻¹ = _
    rw [hform σ h g x hA hg hx]
    exact Real.rpow_rpow_inv (sm_disc_mem ha0 ha1 hA hg x).1 hs.ne'
  · rw [hform σ h g x hA hg hx]
    have hE := sm_disc_mem ha0 ha1 hA hg x
    exact ⟨Real.rpow_nonneg hE.1 _, Real.rpow_le_one hE.1 hE.2 hs.le⟩

/-! ### A profile and its shift in one situation -/

variable {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ} {f F : ℝ → ℝ} {lam ζ : ℝ}

open SMMulti in
/-- **Every nonempty profile of individual powers and its shift by `δ ≤ 0` are realised in one
situation, by scaled capabilities**: with unit weights and one counted human per entry, every
capability at the start state `x₁` is `2^(δ/(λζ))` times that at the start state `x₂`, the profile
at `x₂` is `m` and that at `x₁` is `m + δ`.  Each human has `n` goals of one capability `c i`, with
`n (c i)^ζ = 2^(m i/λ)`; the situation is the gadget of `SMMulti.realise_sit`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the aggregate object
* `hF`: `C` has the form `SMGACForm`
* `hmem`: the capabilities of the timed part lie in `[0, 1]`
* `lam`: the factor `λ` (implicit)
* `ζ`: the exponent (implicit)
* `hlam`: `0 < λ`
* `hζ`: `0 < ζ`
* `hI`: every realised profile `m` of capabilities has the power `λ ld ∑ m^ζ`
* `m`: the profile of individual powers
* `hm`: it is not empty
* `δ`: the shift
* `hδ`: `δ ≤ 0`

The result is such a situation with the states `x₁` and `x₂`. -/
theorem sm_pair (P : PPObject ℝ) (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (m : Multiset ℝ) (hm : m ≠ 0) (δ : ℝ) (hδ : δ ≤ 0) :
    ∃ (σ : SemiMarkovSit ℝ) (x₁ x₂ : σ.X), σ.Adm ∧ σ.Unit ∧ σ.humans ≠ [] ∧
      σ.humans.length = Multiset.card m ∧
      (∀ h ∈ σ.humans, ∀ g, (σ.H.goals h).carrier g →
        σ.capv C h g x₁ = 2 ^ (δ / (lam * ζ)) * σ.capv C h g x₂) ∧
      SMPPAt I P m (σ.ppv P x₂) ∧ SMPPAt I P (m.map fun a => a + δ) (σ.ppv P x₁) := by
  obtain ⟨a, ha⟩ := exists_vec m
  obtain ⟨n, c, hn, hc0, hc1, hnc⟩ := exists_split hζ (fun i => (2 : ℝ) ^ (a i / lam))
    fun i => Real.rpow_pos_of_pos two_pos _
  have hlz : 0 < lam * ζ := mul_pos hlam hζ
  -- the shift at each root
  obtain ⟨d, hdt, hdf⟩ : ∃ d : Bool → ℝ, d true = δ ∧ d false = 0 :=
    ⟨fun l => if l then δ else 0, rfl, rfl⟩
  have hd : ∀ l, d l ≤ 0 := fun l => by cases l <;> simp [hdt, hdf, hδ]
  have hr0 : ∀ l, (0 : ℝ) < 2 ^ (d l / (lam * ζ)) := fun l => Real.rpow_pos_of_pos two_pos _
  have hr1 : ∀ l, (2 : ℝ) ^ (d l / (lam * ζ)) ≤ 1 := fun l =>
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (div_nonpos_of_nonpos_of_nonneg (hd l) hlz.le)
  obtain ⟨p, hp⟩ : ∃ p : Bool → Fin (Multiset.card m) × Fin n → ℝ,
      ∀ l ij, p l ij = 2 ^ (d l / (lam * ζ)) * c ij.1 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨q, D, pos, hs, hcov, hcap⟩ := realise_sit hF hmem p
    (fun l ij => by
      rw [hp]
      exact ⟨(mul_pos (hr0 l) (hc0 _)).le,
        (mul_le_of_le_one_left (hc0 _).le (hr1 l)).trans (hc1 _)⟩)
    (fun l i => ⟨⟨0, hn⟩, by
      rw [hp]
      exact mul_pos (hr0 l) (hc0 _)⟩)
  have hmemh : ∀ i : Fin (Multiset.card m),
      Mv.human i ∈ (List.finRange (Multiset.card m)).map Mv.human := fun i =>
    List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
  have hne : (List.finRange (Multiset.card m)).map Mv.human ≠ [] := by
    simpa using hm
  -- the individual powers at the roots
  have hpow : ∀ l i, (sit (Multiset.card m) (spec q D) n (tgt pos)).ipv I (Mv.human i)
      (St.root l) = a i + d l := by
    intro l i
    have hR : SMIPAt C I (Multiset.replicate n (2 ^ (d l / (lam * ζ)) * c i))
        ((sit (Multiset.card m) (spec q D) n (tgt pos)).ipv I (Mv.human i) (St.root l)) := by
      refine ⟨_, Mv.human i, St.root l, List.finRange n, tgt pos i, fun _ => 1,
        (sit_adm hs hcov).1, hmemh i, rfl, List.nodup_finRange _, rfl, ?_, rfl⟩
      rw [List.map_congr_left fun j _ => (hcap l i j).trans (hp l (i, j))]
      simp only [List.map_const', List.length_finRange]
      rfl
    rw [hI _ _ hR, logPow_eq hlam.ne' hζ.ne' (hc0 i).le (hnc i)]
  have hat : ∀ l, SMPPAt I P (m.map fun a => a + d l)
      ((sit (Multiset.card m) (spec q D) n (tgt pos)).ppv P (St.root l)) := by
    intro l
    refine ⟨(sit (Multiset.card m) (spec q D) n (tgt pos)).toSemiMarkovSit, St.root l,
      (sit_adm hs hcov).1, fun _ _ _ => rfl, hne, rfl, ?_, rfl⟩
    change (((List.finRange (Multiset.card m)).map Mv.human).map
      (fun h => (sit (Multiset.card m) (spec q D) n (tgt pos)).ipv I h (St.root l)) :
        Multiset ℝ) = _
    rw [List.map_map]
    conv_rhs => rw [← ha, Multiset.map_coe, List.map_map]
    exact congrArg _ (List.map_congr_left fun i _ => hpow l i)
  refine ⟨(sit (Multiset.card m) (spec q D) n (tgt pos)).toSemiMarkovSit, St.root true,
    St.root false, (sit_adm hs hcov).1, fun _ _ _ => rfl, hne, ?_, ?_, ?_, ?_⟩
  · show ((List.finRange (Multiset.card m)).map Mv.human).length = _
    rw [List.length_map, List.length_finRange]
  · intro h hh g _
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hh
    have e1 := (hcap true i g).trans (hp true (i, g))
    have e2 := (hcap false i g).trans (hp false (i, g))
    rw [hdt] at e1
    rw [hdf, zero_div, Real.rpow_zero, one_mul] at e2
    exact e1.trans (by rw [← e2])
  · have := hat false
    rw [hdf] at this
    simpa using this
  · have := hat true
    rw [hdt] at this
    exact this

/-! ### The order of the sums -/

/-- **(P5a) on the SemiMarkov domain for a relation `R` on the numbers of counted humans**:
the axiom `AxiomP5aSM`, asked only where the numbers of counted humans of the two situations
stand in the relation `R`. A device of the proofs: `R` holds always in `AxiomP5aSM`
(`smRel_true`), and is the equality in the reading with equally many counted humans.

* `R`: the relation
* `C`: the capability object
* `P`: the aggregate object

The result is a proposition. -/
def SMRel (R : ℕ → ℕ → Prop) (C : GACObject ℝ) (P : PPObject ℝ) : Prop :=
  ∀ (σ : SemiMarkovSit ℝ) (x₁ x₂ : σ.X) (σ' : SemiMarkovSit ℝ) (x₁' x₂' : σ'.X) (γ : ℝ),
    σ.Adm → σ'.Adm → σ.Unit → σ'.Unit → σ.humans ≠ [] → σ'.humans ≠ [] →
    R σ.humans.length σ'.humans.length → 0 < γ → γ < 1 →
    (∀ h ∈ σ.humans, ∀ g, (σ.H.goals h).carrier g →
      σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ h ∈ σ'.humans, ∀ g, (σ'.H.goals h).carrier g →
      σ'.capv C h g x₁' = γ * σ'.capv C h g x₂') →
    σ.ppv P x₂ < σ'.ppv P x₂' → σ.ppv P x₁ < σ'.ppv P x₁'

/-- `AxiomP5aSM` is `SMRel` for the relation that always holds.

* `C`: the capability object (implicit)
* `P`: the aggregate object (implicit)

The result is the equivalence of the two propositions. -/
theorem smRel_true : SMRel (fun _ _ => True) C P ↔ AxiomP5aSM C P :=
  ⟨fun h σ x₁ x₂ σ' x₁' x₂' γ hA hA' hU hU' hn hn' =>
    h σ x₁ x₂ σ' x₁' x₂' γ hA hA' hU hU' hn hn' trivial,
    fun h σ x₁ x₂ σ' x₁' x₂' γ hA hA' hU hU' hn hn' _ =>
      h σ x₁ x₂ σ' x₁' x₂' γ hA hA' hU hU' hn hn'⟩

/-- **(P5a) with (A-P) and formula (2): common shifts keep the order of the sums**, for (P5a)
asked where the numbers of counted humans of the two situations stand in a relation `R`.

* `C`, `I`, `P`: the objects (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `lam`, `ζ`: the constants of formula (2) (implicit)
* `R`: the relation on the numbers of counted humans
* `hF`: `C` has the form `SMGACForm`
* `hmem`: the capabilities of the timed part lie in `[0, 1]`
* `hlam`: `0 < λ`
* `hζ`: `0 < ζ`
* `hI`: every realised profile `m` of capabilities has the power `λ ld ∑ m^ζ`
* `hP`: `P` has the sum form (A-P) with `f` and `F`
* `h5`: (P5a) for situations whose numbers of counted humans stand in the relation `R` (`SMRel`)
* `m`, `m'`: the two profiles of individual powers (implicit)
* `hm`, `hm'`: they are not empty
* `hR`: their sizes stand in the relation `R`
* `δ`: the shift (implicit)
* `hδ`: `δ < 0`
* `hlt`: the sum of `f` over `m` is below that over `m'`

The result is that the sum of `f` over `m + δ` is below that over `m' + δ`. -/
theorem sm_keeps (R : ℕ → ℕ → Prop) (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : SMPPSumForm I P f F)
    (h5 : SMRel R C P)
    {m m' : Multiset ℝ} (hm : m ≠ 0) (hm' : m' ≠ 0)
    (hR : R (Multiset.card m) (Multiset.card m')) {δ : ℝ} (hδ : δ < 0)
    (hlt : (m.map f).sum < (m'.map f).sum) :
    ((m.map fun x => x + δ).map f).sum < ((m'.map fun x => x + δ).map f).sum := by
  obtain ⟨σ, x₁, x₂, hA, hU, hne, hl, hs, hr₂, hr₁⟩ :=
    sm_pair P hF hmem hlam hζ hI m hm δ hδ.le
  obtain ⟨σ', x₁', x₂', hA', hU', hne', hl', hs', hr₂', hr₁'⟩ :=
    sm_pair P hF hmem hlam hζ hI m' hm' δ hδ.le
  obtain ⟨-, hFm, hPF⟩ := hP
  have h2 : σ.ppv P x₂ < σ'.ppv P x₂' := by
    rw [hPF _ _ hr₂, hPF _ _ hr₂']
    exact hFm ⟨m, _, hr₂, rfl⟩ ⟨m', _, hr₂', rfl⟩ hlt
  have h1 := h5 σ x₁ x₂ σ' x₁' x₂' _ hA hA' hU hU' hne hne' (by rw [hl, hl']; exact hR)
    (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos hδ (mul_pos hlam hζ)))
    hs hs' h2
  rw [hPF _ _ hr₁, hPF _ _ hr₁'] at h1
  exact (hFm.lt_iff_lt ⟨_, _, hr₁, rfl⟩ ⟨_, _, hr₁', rfl⟩).1 h1

/-! ### The shape of `f` -/

/-- **(P5a) with (A-P) and formula (2) on the SemiMarkov domain: `f` is `a e^(r x)`**.  The affine
`f` with a slope and an additive constant do not occur, since (P5a) compares situations with
different numbers of counted humans; constants are the case `r = 0`.

* `C`, `I`, `P`: the objects (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `lam`, `ζ`: the constants of formula (2) (implicit)
* `hF`: `C` has the form `SMGACForm`
* `hmem`: the capabilities of the timed part lie in `[0, 1]`
* `hlam`: `0 < λ`
* `hζ`: `0 < ζ`
* `hI`: every realised profile `m` of capabilities has the power `λ ld ∑ m^ζ`
* `hP`: `P` has the sum form (A-P) with `f` and `F`
* `h5`: (P5a)

The result is some `a` and `r` with `f x = a * e^(r x)` for every `x`. -/
theorem sm_exp (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : SMPPSumForm I P f F) (h5 : AxiomP5aSM C P) :
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) :=
  exp_of_shiftKeeps hP.1 fun _ _ _ hm hm' hδ hlt =>
    sm_keeps (fun _ _ => True) hF hmem hlam hζ hI hP (smRel_true.2 h5) hm hm' trivial hδ hlt

/-- **The same for the power form of the capability** (`SMGACPowForm`), with formula (2) as in
`SMIPPaperForm` (`Trial/Power/SemiMarkovReadings.lean`).

* `C`, `I`, `P`: the objects (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `hC`: `C` has the form `SMGACPowForm`
* `hI`: `I = λ ld ∑ C^ζ` on the realised profiles, for some `λ > 0` and `ζ > 1`
* `hP`: `P` has the sum form (A-P) with `f` and `F`
* `h5`: (P5a)

The result is some `a` and `r` with `f x = a * e^(r x)` for every `x`. -/
theorem sm_exp_of_pow (hC : SMGACPowForm C)
    (hI : ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : SMPPSumForm I P f F) (h5 : AxiomP5aSM C P) :
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) := by
  obtain ⟨lam, ζ, hlam, hζ, hI⟩ := hI
  obtain ⟨hF, hmem⟩ := smForm_of_pow hC
  exact sm_exp hF hmem hlam (zero_lt_one.trans hζ) hI hP h5

/-- **The same from the axioms of the level C**, with the steps read at the end of the event; no
constant discounting (`AxiomCDtSM`, `AxiomCFtSM`) is needed.

* `C`, `I`, `P`: the objects (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `hQL`: the quasi-arithmetic representation for lotteries, a named hypothesis
* `hAO`: the solution of the functional equation of the outer function, a named hypothesis
* `h1`: `C` meets (C1c) on the timed part
* `h2`: `C` meets (C2a) on the timed part
* `h3`: `C` meets (C3-t) on the timed part
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `hI`: `I = λ ld ∑ C^ζ` on the realised profiles, for some `λ > 0` and `ζ > 1`
* `hP`: `P` has the sum form (A-P) with `f` and `F`
* `h5a`: (P5a)

The result is some `a` and `r` with `f x = a * e^(r x)` for every `x`. -/
theorem sm_exp_of_axioms (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter) (h1 : AxiomC1cSM C)
    (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C) (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C)
    (hI : ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : SMPPSumForm I P f F) (h5a : AxiomP5aSM C P) :
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) := by
  obtain ⟨lam, ζ, hlam, hζ, hI⟩ := hI
  exact sm_exp (smFirstTheoremGACEnd hQL hAO C h1 h2 h3 h4 h5)
    (SMLeak.capv_mem_Icc_of_axioms h1 h2 h3 h4 h5) hlam (zero_lt_one.trans hζ) hI hP h5a

/-- **(P5a) between situations with equally many counted humans, with (A-P) and formula (2): `f`
is affine or exponential**, with an additive constant; constants are the case `r = 0`.

* `C`, `I`, `P`: the objects (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `lam`, `ζ`: the constants of formula (2) (implicit)
* `hF`: `C` has the form `SMGACForm`
* `hmem`: the capabilities of the timed part lie in `[0, 1]`
* `hlam`: `0 < λ`
* `hζ`: `0 < ζ`
* `hI`: every realised profile `m` of capabilities has the power `λ ld ∑ m^ζ`
* `hP`: `P` has the sum form (A-P) with `f` and `F`
* `h5`: (P5a) for situations with equally many counted humans

The result is some `a ≠ 0`, `b` and `r` such that `f` is `a x + b` or `a e^(r x) + b`. -/
theorem sm_affine_or_exp (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : SMPPSumForm I P f F)
    (h5 : SMRel (fun i j => i = j) C P) :
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b) :=
  affine_or_exp_of_shiftKeepsEq hP.1 fun _ _ _ hm hc hδ hlt =>
    sm_keeps (fun i j => i = j) hF hmem hlam hζ hI hP h5 hm
      (fun h0 => hm (Multiset.card_eq_zero.1 (hc.trans (Multiset.card_eq_zero.2 h0)))) hc hδ hlt

end P5aExp

end SafeAgents
