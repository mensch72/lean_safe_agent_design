import SafeAgents.Power.Axioms.LevelCEndPow
import SafeAgents.Power.Axioms.LevelCSelectionForms
import SafeAgents.Power.Axioms.P5aExp
import SafeAgents.Power.Axioms.P5aExpTickReal
import SafeAgents.Power.Axioms.TickFirstGAC

/-!
# (P5a) with (A-P) on the Tick domain: `f` is `a e^(r x)`

The Tick analogue of `SafeAgents/Power/Axioms/P5aExpSM.lean`: (P5a) (`AxiomP5aTick`) with formula
(2) for the individual power and the additive form (A-P) for the aggregate says that common shifts
of the individual powers keep the order of the sums `∑ f(I_h)`, since every nonempty profile of
individual powers and its shift by any `δ < 0` are realised in one situation of the Tick domain
(`P5aExp.tick_pair`, with the gadget `TickMulti.realise_sit`).

* `P5aExp.tick_exp`: **`f x = a e^(r x)`**, for a capability of the form `TickGACForm` with values
  in `[0, 1]`; `P5aExp.tick_exp_of_pow`: the same for the power form `TickGACPowForm`;
  `P5aExp.tick_exp_of_axioms`: the same from the axioms of the level C, which bound the capability
  (`P5aExp.tick_capv_mem_Icc_of_axioms`).
* `P5aExp.tick_affine_or_exp`: where (P5a) is asked only for situations with equally many counted
  humans, `f` is affine or exponential, with an additive constant.
* `P5aExp.tickForm_of_pow`: the power form is a case of `TickGACForm`, with values in `[0, 1]`.

The claim `FindingP5aExpWC` (`Trial/Power/TickReadings.lean`) follows from the first result; its
hypothesis that the realised profiles are closed under shifts is not needed.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace P5aExp

/-! ### The power form -/

/-- The mean discount of the hitting time lies in `[0, 1]`, in an admissible situation of the Tick
domain, for a goal of a counted human.

* `a`: the discount factor per tick (implicit)
* `ha0`: `0 < a`
* `ha1`: `a < 1`
* `σ`: the situation (implicit)
* `hA`: `σ` is admissible
* `h`: the human (implicit)
* `g`: the goal (implicit)
* `hg`: `g` is a goal of the counted human `h`
* `x`: the state

The result is that the expectation of `a^τ` (0 where the goal is not hit) lies in `[0, 1]`. -/
theorem tick_disc_mem {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {σ : TickSit ℝ} (hA : σ.Adm)
    {h : σ.S.M} {g : σ.Γ} (hg : σ.IsGoal h g) (x : σ.X) :
    ((σ.hitTimeLaw h g x).expect fun o => match o with
      | some k => a ^ k.toNat
      | none => 0) ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨-, -, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  have hP : (σ.hitTimeLaw h g x).IsProb :=
    (EventGameForm.pathLaw_isProb _ hA.1.gameWF _ hσ _ x).map _
  refine ⟨levelCEnd_expect_nonneg hP.1 fun o _ => ?_,
    (levelCEnd_expect_le_one hP fun o _ => ?_).1⟩
  · rcases o with _ | k
    · exact le_rfl
    · exact (pow_pos ha0 _).le
  · rcases o with _ | k
    · exact zero_le_one
    · exact pow_le_one₀ ha0.le ha1.le

/-- **The power form is a case of `TickGACForm`, with values in `[0, 1]`**: `f x = x^(1/s)`.

* `C`: the capability object (implicit)
* `hC`: `C` has the form `TickGACPowForm`

The result is `TickGACForm C`, and that the capabilities of the goals of the counted humans at the
start states of the admissible situations lie in `[0, 1]`. -/
theorem tickForm_of_pow {C : GACObject ℝ} (hC : TickGACPowForm C) :
    TickGACForm C ∧ ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨s, a, hs, ha0, ha1, hform⟩ := hC
  refine ⟨⟨fun x => x ^ s⁻¹, a, (Real.continuous_rpow_const (inv_nonneg.2 hs.le)).continuousOn,
    fun x hx y _ hxy => Real.rpow_lt_rpow hx.1 hxy (inv_pos.2 hs),
    Real.zero_rpow (inv_ne_zero hs.ne'), Real.one_rpow _, ha0, ha1, fun σ h g x hA hg hx => ?_⟩,
    fun σ h g x hA hg hx => ?_⟩
  · show (σ.capv C h g x) ^ s⁻¹ = _
    rw [hform σ h g x hA hg hx]
    exact Real.rpow_rpow_inv (tick_disc_mem ha0 ha1 hA hg x).1 hs.ne'
  · rw [hform σ h g x hA hg hx]
    have hE := tick_disc_mem ha0 ha1 hA hg x
    exact ⟨Real.rpow_nonneg hE.1 _, Real.rpow_le_one hE.1 hE.2 hs.le⟩

/-! ### The range of the capability, from the axioms of the level C -/

open TickFirstGAC TickGadget in
/-- **The axioms of the level C on the Tick domain bound the capability by 0 and 1**, with the
steps read at the end of the event (the analogue of `SMLeak.capv_mem_Icc_of_axioms`).  The proof
extends the inverse `e` of `q ↦ lawCap C (mixLaw q 0)` by 5 outside `[0, 1]`; by the decomposition
`TickFirstGAC.decomp` the value of `e` is a mean of values in `[0, 1]`.

* `C`: the capability object (implicit)
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `σ`: the situation
* `h`: the human
* `g`: the goal
* `x`: the state
* `hA`: `σ` is admissible
* `hg`: `g` is a goal of the counted human `h`
* `hx`: `x` is a start state

The result is `σ.capv C h g x ∈ [0, 1]`. -/
theorem tick_capv_mem_Icc_of_axioms {C : GACObject ℝ} (h1 : AxiomC1cTick C) (h2 : AxiomC2aTick C)
    (h3 : AxiomC3t C) (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C) (σ : TickSit ℝ) (h : σ.S.M)
    (g : σ.Γ) (x : σ.X) (hA : σ.Adm) (hg : σ.IsGoal h g) (hx : σ.start x = true) :
    σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have h0m : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨e, -, -, he0, -, hge, heg⟩ :=
    SMFirstGAC.exists_inv_Icc (g := fun q => lawCap C (mixLaw q 0))
      (lawCap_continuousOn h1 h2 h3 h5)
      (fun q hq q' hq' hlt => lawCap_lt h1 h2 h3 h5 0 hq hq' hlt)
      (lawCap_zero h1 h2 0) (lawCap_one_zero h1 h3)
  have hK : ∀ q (n : ℕ), q ∈ Set.Icc (0 : ℝ) 1 → lawCap C (mixLaw q n) ∈ Set.Icc (0 : ℝ) 1 :=
    fun q n hq => lawCap_mem_Icc h1 h2 h3 h5 hq n
  obtain ⟨e', he'⟩ : ∃ e' : ℝ → ℝ, ∀ y, e' y = if y ∈ Set.Icc (0 : ℝ) 1 then e y else 5 :=
    ⟨_, fun _ => rfl⟩
  have he'0 : e' 0 = 0 := by rw [he', ite_eq_left h0m, he0]
  have hge' : ∀ u ∈ Set.Icc (0 : ℝ) 1, e' u ∈ Set.Icc (0 : ℝ) 1 ∧
      lawCap C (mixLaw (e' u) 0) = u := by
    intro u hu
    rw [he', ite_eq_left hu]
    exact hge u hu
  have heg' : ∀ y ∈ Set.Icc (0 : ℝ) 1, e' (lawCap C (mixLaw y 0)) = y := by
    intro y hy
    rw [he', ite_eq_left (hK y 0 hy)]
    exact heg y hy
  obtain ⟨-, -, hσ⟩ := TickSit.levelCEnd_goal hA hg x
  have hP : Meas.IsProb (σ.hitTimeLaw h g x).toFinsupp :=
    ((EventGameForm.pathLaw_isProb _ hA.1.gameWF _ hσ _ x).map _).toFinsupp
  have ht : ∀ z : ℤ, some z ∈ (σ.hitTimeLaw h g x).toFinsupp.support → 0 ≤ z := fun z hz =>
    LevelCEndPow.tick_hitTime_nonneg hA hg x z (FinDist.charges_of_mem_support hz)
  have hd := decomp h1 h2 h4 he'0 hge' heg' hK hP ht
  rw [capv_eq_lawCap h1 hA hg hx rfl]
  by_contra hn
  rw [he', ite_eq_right hn] at hd
  have hle : ((σ.hitTimeLaw h g x).toFinsupp.sum fun o w =>
      w * o.elim 0 fun z => e' (lawCap C (mixLaw 1 z.toNat))) ≤ 1 := by
    refine le_trans ?_ hP.2.le
    rw [Meas.mass]
    refine Finset.sum_le_sum fun o _ => ?_
    have hw : 0 ≤ (σ.hitTimeLaw h g x).toFinsupp o := Finsupp.le_def.1 hP.1 o
    refine mul_le_of_le_one_right hw ?_
    cases o with
    | none => exact zero_le_one
    | some z => exact (hge' _ (hK 1 z.toNat h1m)).1.2
  linarith

/-! ### A profile and its shift in one situation -/

variable {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ} {f F : ℝ → ℝ} {lam ζ : ℝ}

open TickMulti in
open SMMulti (Mv) in
/-- **Every nonempty profile of individual powers and its shift by `δ ≤ 0` are realised in one
situation of the Tick domain, by scaled capabilities**: with one counted human per entry, every
capability at the start state `x₁` is `2^(δ/(λζ))` times that at the start state `x₂`, the profile
at `x₂` is `m` and that at `x₁` is `m + δ`.  Each human has `n` goals of one capability `c i`, with
`n (c i)^ζ = 2^(m i/λ)`; the situation is the gadget of `TickMulti.realise_sit`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the aggregate object
* `hF`: `C` has the form `TickGACForm`
* `hmem`: the capabilities of the Tick domain lie in `[0, 1]`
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
theorem tick_pair (P : PPObject ℝ) (hF : TickGACForm C)
    (hmem : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (m : Multiset ℝ) (hm : m ≠ 0) (δ : ℝ) (hδ : δ ≤ 0) :
    ∃ (σ : TickSit ℝ) (x₁ x₂ : σ.X), σ.Adm ∧ σ.humans ≠ [] ∧
      σ.humans.length = Multiset.card m ∧
      (∀ h ∈ σ.humans, ∀ g, (σ.H.goals h).carrier g →
        σ.capv C h g x₁ = 2 ^ (δ / (lam * ζ)) * σ.capv C h g x₂) ∧
      TickPPAt I P m (σ.ppv P x₂) ∧ TickPPAt I P (m.map fun a => a + δ) (σ.ppv P x₁) := by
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
  obtain ⟨q, K, pos, hs, hcov, hcap⟩ := realise_sit hF hmem p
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
  have hpow : ∀ l i, (sit (Multiset.card m) (spec q K) n (tgt pos)).ipv I (Mv.human i)
      (St.root l) = a i + d l := by
    intro l i
    have hR : TickIPAt C I (Multiset.replicate n (2 ^ (d l / (lam * ζ)) * c i))
        ((sit (Multiset.card m) (spec q K) n (tgt pos)).ipv I (Mv.human i) (St.root l)) := by
      refine ⟨_, Mv.human i, St.root l, List.finRange n, tgt pos i, fun _ => 1,
        sit_adm hs hcov, hmemh i, rfl, List.nodup_finRange _, rfl, ?_, rfl⟩
      rw [List.map_congr_left fun j _ => (hcap l i j).trans (hp l (i, j))]
      simp only [List.map_const', List.length_finRange]
      rfl
    rw [hI _ _ hR, logPow_eq hlam.ne' hζ.ne' (hc0 i).le (hnc i)]
  have hat : ∀ l, TickPPAt I P (m.map fun a => a + d l)
      ((sit (Multiset.card m) (spec q K) n (tgt pos)).ppv P (St.root l)) := by
    intro l
    refine ⟨sit (Multiset.card m) (spec q K) n (tgt pos), St.root l, sit_adm hs hcov, hne, rfl,
      ?_, rfl⟩
    change (((List.finRange (Multiset.card m)).map Mv.human).map
      (fun h => (sit (Multiset.card m) (spec q K) n (tgt pos)).ipv I h (St.root l)) :
        Multiset ℝ) = _
    rw [List.map_map]
    conv_rhs => rw [← ha, Multiset.map_coe, List.map_map]
    exact congrArg _ (List.map_congr_left fun i _ => hpow l i)
  refine ⟨sit (Multiset.card m) (spec q K) n (tgt pos), St.root true, St.root false,
    sit_adm hs hcov, hne, ?_, ?_, ?_, ?_⟩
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

/-- **(P5a) on the Tick domain for a relation `R` on the numbers of counted humans**: the axiom
`AxiomP5aTick`, asked only where the numbers of counted humans of the two situations stand in the
relation `R`, the analogue of `SMRel`.  A device of the proofs.

* `R`: the relation
* `C`: the capability object
* `P`: the aggregate object

The result is a proposition. -/
def TickRel (R : ℕ → ℕ → Prop) (C : GACObject ℝ) (P : PPObject ℝ) : Prop :=
  ∀ (σ : TickSit ℝ) (x₁ x₂ : σ.X) (σ' : TickSit ℝ) (x₁' x₂' : σ'.X) (γ : ℝ),
    σ.Adm → σ'.Adm → σ.humans ≠ [] → σ'.humans ≠ [] →
    R σ.humans.length σ'.humans.length → 0 < γ → γ < 1 →
    (∀ h ∈ σ.humans, ∀ g, (σ.H.goals h).carrier g →
      σ.capv C h g x₁ = γ * σ.capv C h g x₂) →
    (∀ h ∈ σ'.humans, ∀ g, (σ'.H.goals h).carrier g →
      σ'.capv C h g x₁' = γ * σ'.capv C h g x₂') →
    σ.ppv P x₂ < σ'.ppv P x₂' → σ.ppv P x₁ < σ'.ppv P x₁'

/-- `AxiomP5aTick` is `TickRel` for the relation that always holds.

* `C`: the capability object (implicit)
* `P`: the aggregate object (implicit)

The result is the equivalence of the two propositions. -/
theorem tickRel_true : TickRel (fun _ _ => True) C P ↔ AxiomP5aTick C P :=
  ⟨fun h σ x₁ x₂ σ' x₁' x₂' γ hA hA' hn hn' => h σ x₁ x₂ σ' x₁' x₂' γ hA hA' hn hn' trivial,
    fun h σ x₁ x₂ σ' x₁' x₂' γ hA hA' hn hn' _ => h σ x₁ x₂ σ' x₁' x₂' γ hA hA' hn hn'⟩

/-- **(P5a) with (A-P) and formula (2) on the Tick domain: common shifts keep the order of the
sums**, for (P5a) asked where the numbers of counted humans of the two situations stand in a
relation `R`.

* `C`, `I`, `P`: the objects (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `lam`, `ζ`: the constants of formula (2) (implicit)
* `R`: the relation on the numbers of counted humans
* `hF`: `C` has the form `TickGACForm`
* `hmem`: the capabilities of the Tick domain lie in `[0, 1]`
* `hlam`: `0 < λ`
* `hζ`: `0 < ζ`
* `hI`: every realised profile `m` of capabilities has the power `λ ld ∑ m^ζ`
* `hP`: `P` has the sum form (A-P) with `f` and `F`
* `h5`: (P5a) for situations whose numbers of counted humans stand in the relation `R` (`TickRel`)
* `m`, `m'`: the two profiles of individual powers (implicit)
* `hm`, `hm'`: they are not empty
* `hR`: their sizes stand in the relation `R`
* `δ`: the shift (implicit)
* `hδ`: `δ < 0`
* `hlt`: the sum of `f` over `m` is below that over `m'`

The result is that the sum of `f` over `m + δ` is below that over `m' + δ`. -/
theorem tick_keeps (R : ℕ → ℕ → Prop) (hF : TickGACForm C)
    (hmem : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : TickPPSumForm I P f F)
    (h5 : TickRel R C P)
    {m m' : Multiset ℝ} (hm : m ≠ 0) (hm' : m' ≠ 0)
    (hR : R (Multiset.card m) (Multiset.card m')) {δ : ℝ} (hδ : δ < 0)
    (hlt : (m.map f).sum < (m'.map f).sum) :
    ((m.map fun x => x + δ).map f).sum < ((m'.map fun x => x + δ).map f).sum := by
  obtain ⟨σ, x₁, x₂, hA, hne, hl, hs, hr₂, hr₁⟩ := tick_pair P hF hmem hlam hζ hI m hm δ hδ.le
  obtain ⟨σ', x₁', x₂', hA', hne', hl', hs', hr₂', hr₁'⟩ :=
    tick_pair P hF hmem hlam hζ hI m' hm' δ hδ.le
  obtain ⟨-, hFm, hPF⟩ := hP
  have h2 : σ.ppv P x₂ < σ'.ppv P x₂' := by
    rw [hPF _ _ hr₂, hPF _ _ hr₂']
    exact hFm ⟨m, _, hr₂, rfl⟩ ⟨m', _, hr₂', rfl⟩ hlt
  have h1 := h5 σ x₁ x₂ σ' x₁' x₂' _ hA hA' hne hne' (by rw [hl, hl']; exact hR)
    (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (div_neg_of_neg_of_pos hδ (mul_pos hlam hζ)))
    hs hs' h2
  rw [hPF _ _ hr₁, hPF _ _ hr₁'] at h1
  exact (hFm.lt_iff_lt ⟨_, _, hr₁, rfl⟩ ⟨_, _, hr₁', rfl⟩).1 h1

/-! ### The shape of `f` -/

/-- **(P5a) with (A-P) and formula (2) on the Tick domain: `f` is `a e^(r x)`**.  The affine `f`
with a slope and an additive constant do not occur, since (P5a) compares situations with different
numbers of counted humans; constants are the case `r = 0`.

* `C`, `I`, `P`: the objects (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `lam`, `ζ`: the constants of formula (2) (implicit)
* `hF`: `C` has the form `TickGACForm`
* `hmem`: the capabilities of the Tick domain lie in `[0, 1]`
* `hlam`: `0 < λ`
* `hζ`: `0 < ζ`
* `hI`: every realised profile `m` of capabilities has the power `λ ld ∑ m^ζ`
* `hP`: `P` has the sum form (A-P) with `f` and `F`
* `h5`: (P5a)

The result is some `a` and `r` with `f x = a * e^(r x)` for every `x`. -/
theorem tick_exp (hF : TickGACForm C)
    (hmem : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : TickPPSumForm I P f F) (h5 : AxiomP5aTick C P) :
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) :=
  exp_of_shiftKeeps hP.1 fun _ _ _ hm hm' hδ hlt =>
    tick_keeps (fun _ _ => True) hF hmem hlam hζ hI hP (tickRel_true.2 h5) hm hm' trivial hδ hlt

/-- **The same for the power form of the capability** (`TickGACPowForm`), with formula (2) as in
`TickIPPaperForm` (`Trial/Power/TickReadings.lean`).

* `C`, `I`, `P`: the objects (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `hC`: `C` has the form `TickGACPowForm`
* `hI`: `I = λ ld ∑ C^ζ` on the realised profiles, for some `λ > 0` and `ζ > 1`
* `hP`: `P` has the sum form (A-P) with `f` and `F`
* `h5`: (P5a)

The result is some `a` and `r` with `f x = a * e^(r x)` for every `x`. -/
theorem tick_exp_of_pow (hC : TickGACPowForm C)
    (hI : ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : TickPPSumForm I P f F) (h5 : AxiomP5aTick C P) :
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) := by
  obtain ⟨lam, ζ, hlam, hζ, hI⟩ := hI
  obtain ⟨hF, hmem⟩ := tickForm_of_pow hC
  exact tick_exp hF hmem hlam (zero_lt_one.trans hζ) hI hP h5

/-- **The same from the axioms of the level C**, with the steps read at the end of the event; no
constant discounting (`AxiomCDtTick`) is needed.

* `C`, `I`, `P`: the objects (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `hQL`: the quasi-arithmetic representation for lotteries, a named hypothesis
* `h1`: `C` meets (C1c) on the Tick domain
* `h2`: `C` meets (C2a) on the Tick domain
* `h3`: `C` meets (C3-t)
* `h4`: `C` meets (C4-t) on the steps read at the end of the event
* `h5`: `C` meets (C5a) on the steps read at the end of the event
* `hI`: `I = λ ld ∑ C^ζ` on the realised profiles, for some `λ > 0` and `ζ > 1`
* `hP`: `P` has the sum form (A-P) with `f` and `F`
* `h5a`: (P5a)

The result is some `a` and `r` with `f x = a * e^(r x)` for every `x`. -/
theorem tick_exp_of_axioms (hQL : QuasiArithRepLottery) (h1 : AxiomC1cTick C)
    (h2 : AxiomC2aTick C) (h3 : AxiomC3t C) (h4 : AxiomC4tEnd C) (h5 : AxiomC5aTickEnd C)
    (hI : ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : TickPPSumForm I P f F) (h5a : AxiomP5aTick C P) :
    ∃ a r : ℝ, ∀ x, f x = a * Real.exp (r * x) := by
  obtain ⟨lam, ζ, hlam, hζ, hI⟩ := hI
  exact tick_exp (tickFirstTheoremGACEnd hQL C h1 h2 h3 h4 h5)
    (tick_capv_mem_Icc_of_axioms h1 h2 h3 h4 h5) hlam (zero_lt_one.trans hζ) hI hP h5a

/-- **(P5a) between situations with equally many counted humans, with (A-P) and formula (2), on the
Tick domain: `f` is affine or exponential**, with an additive constant; constants are the case
`r = 0`.

* `C`, `I`, `P`: the objects (implicit)
* `f`, `F`: the functions of (A-P) (implicit)
* `lam`, `ζ`: the constants of formula (2) (implicit)
* `hF`: `C` has the form `TickGACForm`
* `hmem`: the capabilities of the Tick domain lie in `[0, 1]`
* `hlam`: `0 < λ`
* `hζ`: `0 < ζ`
* `hI`: every realised profile `m` of capabilities has the power `λ ld ∑ m^ζ`
* `hP`: `P` has the sum form (A-P) with `f` and `F`
* `h5`: (P5a) for situations with equally many counted humans

The result is some `a ≠ 0`, `b` and `r` such that `f` is `a x + b` or `a e^(r x) + b`. -/
theorem tick_affine_or_exp (hF : TickGACForm C)
    (hmem : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    (hlam : 0 < lam) (hζ : 0 < ζ)
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum)
    (hP : TickPPSumForm I P f F)
    (h5 : TickRel (fun i j => i = j) C P) :
    ∃ a b r : ℝ, a ≠ 0 ∧ ((∀ x, f x = a * x + b) ∨ ∀ x, f x = a * Real.exp (r * x) + b) :=
  affine_or_exp_of_shiftKeepsEq hP.1 fun _ _ _ hm hc hδ hlt =>
    tick_keeps (fun i j => i = j) hF hmem hlam hζ hI hP h5 hm
      (fun h0 => hm (Multiset.card_eq_zero.1 (hc.trans (Multiset.card_eq_zero.2 h0)))) hc hδ hlt

end P5aExp

end SafeAgents
