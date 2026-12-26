import Trial.GoalFree.WideFive

/-!
# Power without goals: wide prospects with a finite volume and bounded densities (trial, for review)

`WideFive.lean` asks for the five axioms on a class of wide prospects. Here is the class on which
they suffice (`WideIff.lean`): the volume of all outcomes together is finite, and no plan reaches a
set of outcomes with a chance above a fixed multiple of its volume.

* `WideProspect.Bounded`: this class.
* `WideProspect.Bounded.andThen`, `.lot`, `.choice`, `.coin`, `.noise`: every construction that the
  axioms speak of stays in it.
* `WideProspect.Bounded.of_andThen`, `.of_lot`, `.of_choice`, `.of_coin`: and these four are in it
  only if their parts are, which is used in `WideBeyond.lean`. (Noise can lead into it from
  outside.)
* `FiveOn.le_of_noise`, `FiveOn.le_of_map`: the two axioms on noise and on further plans in one
  step: a change of the outcome that nobody steers, after which some plans are left out or made
  worse, does not raise power.

**Status**: definitions for review; no `sorry`.
-/

namespace SafeAgents

open MeasureTheory Set ProbabilityTheory

open scoped ENNReal NNReal

namespace GoalFree

/-- **A wide prospect with a finite volume and bounded densities.** Every prospect with finitely
many outcomes is of this kind (`Prospect.Ok.wide_bounded`), and so are, for instance, all prospects
on a bounded part of a space in which every plan has a density below one common bound.

* `S`: the wide prospect

The result is the statement that the laws hold, that the volume is finite, and that there is such a
bound. -/
structure WideProspect.Bounded (S : WideProspect) : Prop extends S.Ok where
  /-- the volume of all outcomes together is finite

  * `S`: an element of `GoalFree.WideProspect`
  * `self`: `S.Bounded` -/
  finite : S.vol univ ≠ ∞
  /-- for one number `C`, no plan reaches a set with a chance above `C` times its volume -/
  dense : ∃ C : ℝ≥0, ∀ a B, MeasurableSet B → S.law a (B ×ˢ univ) ≤ C * S.vol B

namespace WideProspect

variable {S T : WideProspect}

/-- Something can be reached, so there is some volume.

* `hS`: `S.Ok`
* `S`: the wide prospect (implicit), with `hS`: its laws

The result is this fact. -/
theorem Ok.vol_ne (hS : S.Ok) : S.vol univ ≠ 0 := fun h => by
  obtain ⟨a, ha⟩ := hS.some
  refine ha (Measure.measure_univ_eq_zero.1 ?_)
  rw [← univ_prod_univ]
  exact hS.null a univ MeasurableSet.univ h

/-- Some plan has a positive chance to reach anything.

* `hS`: `S.Ok`
* `S`: the wide prospect (implicit), with `hS`: its laws

The result is such a plan. -/
theorem Ok.exists_pos (hS : S.Ok) : ∃ a, S.law a univ ≠ 0 := by
  obtain ⟨a, ha⟩ := hS.some
  exact ⟨a, fun h => ha (Measure.measure_univ_eq_zero.1 h)⟩

/-- The bound of the densities, for each plan as a measure.

* `hS`: `S.Bounded`
* `S`: the wide prospect (implicit), with `hS`: it is bounded

The result is such a bound. -/
theorem Bounded.disc_le (hS : S.Bounded) : ∃ C : ℝ≥0, ∀ a, S.disc 0 a ≤ C • S.vol := by
  obtain ⟨C, hC⟩ := hS.dense
  refine ⟨C, fun a => Measure.le_iff.2 fun B hB => ?_⟩
  exact (discLaw_zero (S.law a) hB).trans_le (hC a B hB)

/-- The bound of the densities also bounds the best plans.

* `hS`: `S.Bounded`
* `S`: the wide prospect (implicit), with `hS`: it is bounded

The result is such a bound. -/
theorem Bounded.top_le (hS : S.Bounded) : ∃ C : ℝ≥0, S.top 0 ≤ C • S.vol := by
  obtain ⟨C, hC⟩ := hS.disc_le
  exact ⟨C, iSup_le hC⟩

/-! ### One after the other -/

/-- **The law of two prospects, one after the other**, as one integral over the outcome and the time
of the first one.

* `hS`, `hT`, `hD`: `S.Ok`; `T.Ok`; `MeasurableSet D`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws
* `a`: the plan
* `D`: the set of outcomes and times (implicit), with `hD`: it is measurable

The result is the equation. -/
theorem Ok.law_andThen (hS : S.Ok) (hT : T.Ok) (a : (S.andThen T).Opt)
    {D : Set ((S.Out × T.Out) × ℝ)} (hD : MeasurableSet D) : (S.andThen T).law a D =
      ∫⁻ p, T.law (a.2.1 p.1) {q | ((p.1, q.1), p.2 + q.2) ∈ D} ∂S.law a.1 := by
  have hG : Measurable fun x : (S.Out × ℝ) × T.Out × ℝ => ((x.1.1, x.2.1), x.1.2 + x.2.2) := by
    fun_prop
  have := hS.finite a.1
  have := hT.finite_follow a
  change thenLaw (S.law a.1) (follow S T a) D = _
  unfold thenLaw
  rw [Measure.map_apply hG hD, Measure.compProd_apply (hG hD)]
  rfl

/-- Two bounded prospects one after the other are bounded.

* `hS`, `hT`: `S.Bounded`; `T.Bounded`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: they are bounded

The result is the conditions of a bounded prospect. -/
theorem Bounded.andThen (hS : S.Bounded) (hT : T.Bounded) : (S.andThen T).Bounded where
  toOk := hS.toOk.andThen hT.toOk
  finite := by
    have := hS.sigma
    have := hT.sigma
    change (S.vol.prod T.vol) univ ≠ ∞
    rw [← univ_prod_univ, Measure.prod_prod]
    exact ENNReal.mul_ne_top hS.finite hT.finite
  dense := by
    have := hS.sigma
    have := hT.sigma
    obtain ⟨C, hC⟩ := hS.disc_le
    obtain ⟨C', hC'⟩ := hT.dense
    refine ⟨C * C', fun a (B : Set (S.Out × T.Out)) hB => ?_⟩
    rw [hS.toOk.law_andThen hT.toOk a (hB.prod MeasurableSet.univ)]
    have hm : Measurable fun y => C' * T.vol (Prod.mk y ⁻¹' B) :=
      (measurable_measure_prodMk_left hB).const_mul _
    calc ∫⁻ p, T.law (a.2.1 p.1) {q | ((p.1, q.1), p.2 + q.2) ∈ B ×ˢ univ} ∂S.law a.1
        ≤ ∫⁻ p, C' * T.vol (Prod.mk p.1 ⁻¹' B) ∂S.law a.1 := lintegral_mono fun p => by
          refine le_trans (le_of_eq ?_) (hC' (a.2.1 p.1) _ (measurable_prodMk_left hB))
          congr 1
      _ = ∫⁻ y, C' * T.vol (Prod.mk y ⁻¹' B) ∂S.disc 0 a.1 := by
          refine Eq.trans ?_ (lintegral_discLaw 0 (S.law a.1) hm).symm
          simp
      _ ≤ ∫⁻ y, C' * T.vol (Prod.mk y ⁻¹' B) ∂(C • S.vol) := lintegral_mono' (hC a.1) le_rfl
      _ = ((C * C' : ℝ≥0) : ℝ≥0∞) * (S.andThen T).vol B := by
          change _ = _ * (S.vol.prod T.vol) B
          rw [Measure.prod_apply hB, lintegral_smul_measure,
            lintegral_const_mul _ (measurable_measure_prodMk_left hB), ENNReal.coe_mul, mul_assoc]
          rfl

/-- If two prospects one after the other are bounded, each of them is.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws
* `h`: the construction is bounded

The result is that both parts are bounded. -/
theorem Bounded.of_andThen (hS : S.Ok) (hT : T.Ok) (h : (S.andThen T).Bounded) :
    S.Bounded ∧ T.Bounded := by
  have := hS.sigma
  have := hT.sigma
  have h1 : S.vol univ * T.vol univ ≠ ∞ := by
    rw [← Measure.prod_prod, univ_prod_univ]
    exact h.finite
  have hv : S.vol univ ≠ ∞ := fun h0 => h1 (by rw [h0, ENNReal.top_mul hT.vol_ne])
  have hw : T.vol univ ≠ ∞ := fun h0 => h1 (by rw [h0, ENNReal.mul_top hS.vol_ne])
  obtain ⟨C, hC⟩ := h.dense
  have key : ∀ a b {B : Set S.Out} {E : Set T.Out}, MeasurableSet B → MeasurableSet E →
      S.law a (B ×ˢ univ) * T.law b (E ×ˢ univ) ≤ C * (S.vol B * T.vol E) := by
    intro a b B E hB hE
    have hBE : MeasurableSet (B ×ˢ E) := hB.prod hE
    have h2 := hC (a, ⟨fun _ => b, measurable_const⟩) (B ×ˢ E) hBE
    have h3 : (S.andThen T).vol (B ×ˢ E) = S.vol B * T.vol E := Measure.prod_prod B E
    rw [h3] at h2
    refine le_trans (le_of_eq ?_) ((hS.law_andThen hT (a, ⟨fun _ => b, measurable_const⟩)
      (hBE.prod MeasurableSet.univ)).symm.trans_le h2)
    have h4 : ∀ p : S.Out × ℝ, T.law b {q | ((p.1, q.1), p.2 + q.2) ∈ (B ×ˢ E) ×ˢ univ} =
        (B ×ˢ univ).indicator (fun _ => T.law b (E ×ˢ univ)) p := fun p => by
      by_cases hp : p.1 ∈ B
      · rw [indicator_of_mem (show p ∈ B ×ˢ univ from ⟨hp, mem_univ _⟩)]
        congr 1
        ext q
        simp [hp]
      · have h5 : {q : T.Out × ℝ | ((p.1, q.1), p.2 + q.2) ∈ (B ×ˢ E) ×ˢ univ} = ∅ := by
          ext q
          simp [hp]
        rw [indicator_of_notMem fun h' : p ∈ B ×ˢ univ => hp h'.1, h5, measure_empty]
    refine Eq.trans ?_ (lintegral_congr fun p => (h4 p).symm)
    rw [lintegral_indicator_const (hB.prod MeasurableSet.univ), mul_comm]
  have scale : ∀ {x y c d : ℝ≥0∞}, c ≠ 0 → c ≠ ∞ → d ≠ ∞ → x * c ≤ C * (y * d) →
      x ≤ ((C * (d * c⁻¹)).toNNReal : ℝ≥0) * y := by
    intro x y c d h0 h1 h2 h3
    rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.mul_ne_top h2 (ENNReal.inv_ne_top.2 h0)))]
    calc x = x * c * c⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel h0 h1, mul_one]
      _ ≤ C * (y * d) * c⁻¹ := by gcongr
      _ = C * (d * c⁻¹) * y := by ring
  obtain ⟨a, ha⟩ := hS.exists_pos
  obtain ⟨b, hb⟩ := hT.exists_pos
  refine ⟨⟨hS, hv, (C * (T.vol univ * (T.law b univ)⁻¹)).toNNReal, fun a' B hB => ?_⟩,
    ⟨hT, hw, (C * (S.vol univ * (S.law a univ)⁻¹)).toNNReal, fun b' E hE => ?_⟩⟩
  · refine scale hb ((hT.mass b).trans_lt ENNReal.one_lt_top).ne hw ?_
    have := key a' b hB MeasurableSet.univ
    rwa [univ_prod_univ] at this
  · refine scale ha ((hS.mass a).trans_lt ENNReal.one_lt_top).ne hv ?_
    have := key a b' MeasurableSet.univ hE
    rw [univ_prod_univ] at this
    rwa [mul_comm (S.law a univ), mul_comm (S.vol univ)] at this

/-! ### Choices and lots -/

/-- The law of a plan that takes the first prospect.

* `hB`, `hD`: `MeasurableSet B`; `MeasurableSet D`
* `S`, `T`: the wide prospects
* `a`: the plan
* `B`: the set of outcomes (implicit), with `hB`: it is measurable
* `D`: the set of times (implicit), with `hD`: it is measurable

The result is the equation. -/
theorem law_choice_inl (S T : WideProspect) (a : S.Opt) {B : Set (S.Out ⊕ T.Out)}
    (hB : MeasurableSet B) {D : Set ℝ} (hD : MeasurableSet D) :
    (S.choice T).law (Sum.inl a) (B ×ˢ D) = S.law a ((Sum.inl ⁻¹' B) ×ˢ D) := by
  have hG : Measurable fun p : S.Out × ℝ => ((Sum.inl p.1 : S.Out ⊕ T.Out), p.2) :=
    (measurable_inl.comp measurable_fst).prodMk measurable_snd
  exact Measure.map_apply hG (hB.prod hD)

/-- The law of a plan that takes the second prospect.

* `hB`, `hD`: `MeasurableSet B`; `MeasurableSet D`
* `S`, `T`: the wide prospects
* `b`: the plan
* `B`: the set of outcomes (implicit), with `hB`: it is measurable
* `D`: the set of times (implicit), with `hD`: it is measurable

The result is the equation. -/
theorem law_choice_inr (S T : WideProspect) (b : T.Opt) {B : Set (S.Out ⊕ T.Out)}
    (hB : MeasurableSet B) {D : Set ℝ} (hD : MeasurableSet D) :
    (S.choice T).law (Sum.inr b) (B ×ˢ D) = T.law b ((Sum.inr ⁻¹' B) ×ˢ D) := by
  have hG : Measurable fun p : T.Out × ℝ => ((Sum.inr p.1 : S.Out ⊕ T.Out), p.2) :=
    (measurable_inr.comp measurable_fst).prodMk measurable_snd
  exact Measure.map_apply hG (hB.prod hD)

/-- The law of a plan after a fair lot in the place of the choice.

* `hB`, `hD`: `MeasurableSet B`; `MeasurableSet D`
* `S`, `T`: the wide prospects
* `a`: a plan for each of the two prospects
* `B`: the set of outcomes (implicit), with `hB`: it is measurable
* `D`: the set of times (implicit), with `hD`: it is measurable

The result is the equation. -/
theorem law_coin (S T : WideProspect) (a : (S.coin T).Opt) {B : Set (S.Out ⊕ T.Out)}
    (hB : MeasurableSet B) {D : Set ℝ} (hD : MeasurableSet D) : (S.coin T).law a (B ×ˢ D) =
      ENNReal.ofReal (1 / 2) * S.law a.1 ((Sum.inl ⁻¹' B) ×ˢ D) +
        ENNReal.ofReal (1 / 2) * T.law a.2 ((Sum.inr ⁻¹' B) ×ˢ D) := by
  rw [← law_choice_inl S T a.1 hB hD, ← law_choice_inr S T a.2 hB hD]
  rfl

/-- The volume of a choice.

* `hB`: `MeasurableSet B`
* `S`, `T`: the wide prospects
* `B`: the set of outcomes (implicit), with `hB`: it is measurable

The result is the equation. -/
theorem vol_choice (S T : WideProspect) {B : Set (S.Out ⊕ T.Out)} (hB : MeasurableSet B) :
    (S.choice T).vol B = S.vol (Sum.inl ⁻¹' B) + T.vol (Sum.inr ⁻¹' B) := by
  change (S.vol.map (Sum.inl : _ → S.Out ⊕ T.Out) + T.vol.map (Sum.inr : _ → S.Out ⊕ T.Out)) B = _
  rw [_root_.add_apply, Measure.map_apply measurable_inl hB, Measure.map_apply measurable_inr hB]

/-- The outcomes that follow one result of a lot, as a part of all outcomes.

* `C`: what the lot can show (implicit)
* `U`: for each result of the lot what follows
* `c`: the result of the lot

The result is the map that adds the result of the lot to the outcome. -/
def part {C : Type} (U : C → WideProspect) (c : C) : (U c).Out → Σ c, (U c).Out := fun y => ⟨c, y⟩

/-- This part is embedded.

* `C`: what the lot can show (implicit)
* `[Fintype C]`: `C` is finite
* `U`: for each result of the lot what follows
* `c`: the result of the lot

The result is that the map is an embedding. -/
theorem embedding_part {C : Type} [Fintype C] (U : C → WideProspect) (c : C) :
    MeasurableEmbedding (part U c) :=
  embedding_sigma (Ψ := fun c => (U c).Out) c

/-- The law of a plan after a lot that is seen.

* `C`: what the lot can show (implicit)
* `[Fintype C]`: `C` is finite
* `hB`, `hD`: `MeasurableSet B`; `MeasurableSet D`
* `γ`: the chances of the lot
* `U`: for each result of the lot what follows
* `f`: for each result of the lot a plan
* `B`: the set of outcomes (implicit), with `hB`: it is measurable
* `D`: the set of times (implicit), with `hD`: it is measurable

The result is the equation. -/
theorem law_lot {C : Type} [Fintype C] (γ : C → ℝ) (U : C → WideProspect) (f : (lot γ U).Opt)
    {B : Set (Σ c, (U c).Out)} (hB : MeasurableSet B) {D : Set ℝ} (hD : MeasurableSet D) :
    (lot γ U).law f (B ×ˢ D) =
      ∑ c, ENNReal.ofReal (γ c) * (U c).law (f c) ((part U c ⁻¹' B) ×ˢ D) := by
  refine (_root_.sum_apply Finset.univ (fun c => ENNReal.ofReal (γ c) •
    ((U c).law (f c)).map fun p => ((⟨c, p.1⟩ : Σ c, (U c).Out), p.2)) _).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  have hG : Measurable fun p : (U c).Out × ℝ => ((⟨c, p.1⟩ : Σ c, (U c).Out), p.2) :=
    ((embedding_part U c).measurable.comp measurable_fst).prodMk
      measurable_snd
  exact congrArg (ENNReal.ofReal (γ c) * ·) (Measure.map_apply hG (hB.prod hD))

/-- The volume after a lot that is seen.

* `C`: what the lot can show (implicit)
* `[Fintype C]`: `C` is finite
* `hB`: `MeasurableSet B`
* `γ`: the chances of the lot
* `U`: for each result of the lot what follows
* `B`: the set of outcomes (implicit), with `hB`: it is measurable

The result is the equation. -/
theorem vol_lot {C : Type} [Fintype C] (γ : C → ℝ) (U : C → WideProspect)
    {B : Set (Σ c, (U c).Out)} (hB : MeasurableSet B) :
    (lot γ U).vol B = ∑ c, ENNReal.ofReal (γ c) * (U c).vol (part U c ⁻¹' B) := by
  refine (_root_.sum_apply Finset.univ (fun c => ENNReal.ofReal (γ c) •
    (U c).vol.map (Sigma.mk c : _ → Σ c, (U c).Out)) _).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  exact congrArg (ENNReal.ofReal (γ c) * ·)
    (Measure.map_apply (embedding_part U c).measurable hB)

/-- A choice between two bounded prospects is bounded.

* `hS`, `hT`: `S.Bounded`; `T.Bounded`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: they are bounded

The result is the conditions of a bounded prospect. -/
theorem Bounded.choice (hS : S.Bounded) (hT : T.Bounded) : (S.choice T).Bounded where
  toOk := hS.toOk.choice hT.toOk
  finite := by
    rw [show (univ : Set (S.choice T).Out) = (univ : Set (S.Out ⊕ T.Out)) from rfl,
      vol_choice S T MeasurableSet.univ]
    exact ENNReal.add_ne_top.2 ⟨hS.finite, hT.finite⟩
  dense := by
    obtain ⟨C, hC⟩ := hS.dense
    obtain ⟨C', hC'⟩ := hT.dense
    refine ⟨C + C', ?_⟩
    rintro (a | b) (B : Set (S.Out ⊕ T.Out)) hB
    · rw [vol_choice S T hB]
      refine (law_choice_inl S T a hB MeasurableSet.univ).trans_le
        ((hC a _ (measurable_inl hB)).trans ?_)
      gcongr
      · exact_mod_cast le_self_add
      · exact le_self_add
    · rw [vol_choice S T hB]
      refine (law_choice_inr S T b hB MeasurableSet.univ).trans_le
        ((hC' b _ (measurable_inr hB)).trans ?_)
      gcongr
      · exact_mod_cast le_add_self
      · exact le_add_self

/-- If a choice is bounded, each of its parts is.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws
* `h`: the construction is bounded

The result is that both parts are bounded. -/
theorem Bounded.of_choice (hS : S.Ok) (hT : T.Ok) (h : (S.choice T).Bounded) :
    S.Bounded ∧ T.Bounded := by
  have h1 : S.vol univ + T.vol univ ≠ ∞ := by
    have := h.finite
    rwa [show (univ : Set (S.choice T).Out) = (univ : Set (S.Out ⊕ T.Out)) from rfl,
      vol_choice S T MeasurableSet.univ] at this
  obtain ⟨C, hC⟩ := h.dense
  refine ⟨⟨hS, (ENNReal.add_ne_top.1 h1).1, C, fun a B hB => ?_⟩,
    ⟨hT, (ENNReal.add_ne_top.1 h1).2, C, fun b B hB => ?_⟩⟩
  · have hB' : MeasurableSet (Sum.inl '' B : Set (S.Out ⊕ T.Out)) :=
      embedding_inl.measurableSet_image.2 hB
    have h2 := (law_choice_inl S T a hB' MeasurableSet.univ).symm.trans_le (hC (Sum.inl a) _ hB')
    rw [vol_choice S T hB', preimage_image_eq _ Sum.inl_injective, preimage_inr_image_inl,
      measure_empty, add_zero] at h2
    exact h2
  · have hB' : MeasurableSet (Sum.inr '' B : Set (S.Out ⊕ T.Out)) :=
      embedding_inr.measurableSet_image.2 hB
    have h2 := (law_choice_inr S T b hB' MeasurableSet.univ).symm.trans_le (hC (Sum.inr b) _ hB')
    rw [vol_choice S T hB', preimage_image_eq _ Sum.inr_injective, preimage_inl_image_inr,
      measure_empty, zero_add] at h2
    exact h2

/-- A fair lot in the place of a choice between two bounded prospects is bounded.

* `hS`, `hT`: `S.Bounded`; `T.Bounded`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: they are bounded

The result is the conditions of a bounded prospect. -/
theorem Bounded.coin (hS : S.Bounded) (hT : T.Bounded) : (S.coin T).Bounded where
  toOk := hS.toOk.coin hT.toOk
  finite := (hS.choice hT).finite
  dense := by
    obtain ⟨C, hC⟩ := (hS.choice hT).dense
    refine ⟨C, fun a (B : Set (S.Out ⊕ T.Out)) hB => ?_⟩
    have h1 := (law_choice_inl S T a.1 hB MeasurableSet.univ).symm.trans_le (hC (Sum.inl a.1) B hB)
    have h2 := (law_choice_inr S T a.2 hB MeasurableSet.univ).symm.trans_le (hC (Sum.inr a.2) B hB)
    refine (law_coin S T a hB MeasurableSet.univ).trans_le ?_
    calc _ ≤ ENNReal.ofReal (1 / 2) * (C * (S.choice T).vol B) +
          ENNReal.ofReal (1 / 2) * (C * (S.choice T).vol B) := by gcongr
      _ = C * (S.choice T).vol B := by
          rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num

/-- If such a fair lot is bounded, each of its parts is.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the wide prospects (implicit), with `hS`, `hT`: their laws
* `h`: the construction is bounded

The result is that both parts are bounded. -/
theorem Bounded.of_coin (hS : S.Ok) (hT : T.Ok) (h : (S.coin T).Bounded) :
    S.Bounded ∧ T.Bounded := by
  refine Bounded.of_choice hS hT ⟨hS.choice hT, h.finite, ?_⟩
  obtain ⟨C, hC⟩ := h.dense
  have half : ∀ x : ℝ≥0∞, x = 2 * (ENNReal.ofReal (1 / 2) * x) := fun x => by
    rw [← mul_assoc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine ⟨2 * C, ?_⟩
  rintro (a | b) (B : Set (S.Out ⊕ T.Out)) hB
  · have b := Classical.arbitrary T.Opt
    have h1 := (law_coin S T (a, b) hB MeasurableSet.univ).symm.trans_le (hC (a, b) B hB)
    refine (law_choice_inl S T a hB MeasurableSet.univ).trans_le ?_
    rw [half (S.law a _), ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' (le_of_eq (by simp)) (le_self_add.trans h1)
  · have a := Classical.arbitrary S.Opt
    have h1 := (law_coin S T (a, b) hB MeasurableSet.univ).symm.trans_le (hC (a, b) B hB)
    refine (law_choice_inr S T b hB MeasurableSet.univ).trans_le ?_
    rw [half (T.law b _), ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul' (le_of_eq (by simp)) (le_add_self.trans h1)

/-- A lot that is seen, followed by bounded prospects, is bounded.

* `C`: what the lot can show (implicit)
* `[Fintype C]`: `C` is finite
* `hγ`, `h1`, `hU`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), (U c).Bounded`
* `γ`: the chances of the lot (implicit), with `hγ`: they are positive, and `h1`: they add up to 1
* `U`: for each result of the lot what follows (implicit), with `hU`: each is bounded

The result is the conditions of a bounded prospect. -/
theorem Bounded.lot {C : Type} [Fintype C] {γ : C → ℝ} (hγ : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1)
    {U : C → WideProspect} (hU : ∀ c, (U c).Bounded) : (lot γ U).Bounded where
  toOk := ok_lot hγ h1 fun c => (hU c).toOk
  finite := by
    rw [show (univ : Set (WideProspect.lot γ U).Out) = (univ : Set (Σ c, (U c).Out)) from rfl,
      vol_lot γ U MeasurableSet.univ]
    exact ENNReal.sum_ne_top.2 fun c _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hU c).finite
  dense := by
    choose K hK using fun c => (hU c).dense
    refine ⟨∑ c, K c, fun f (B : Set (Σ c, (U c).Out)) hB => ?_⟩
    rw [vol_lot γ U hB, Finset.mul_sum]
    refine (law_lot γ U f hB MeasurableSet.univ).trans_le (Finset.sum_le_sum fun c _ => ?_)
    calc _ ≤ ENNReal.ofReal (γ c) * (K c * (U c).vol (part U c ⁻¹' B)) := by
          gcongr
          exact hK c (f c) _ ((embedding_part U c).measurable hB)
      _ = K c * (ENNReal.ofReal (γ c) * (U c).vol (part U c ⁻¹' B)) := by ring
      _ ≤ _ := by
          gcongr
          exact_mod_cast Finset.single_le_sum (f := K) (fun _ _ => zero_le) (Finset.mem_univ c)

/-- If a lot that is seen is bounded, so is what follows each of its results.

* `C`: what the lot can show (implicit)
* `[Fintype C]`: `C` is finite
* `hγ`, `hU`: `∀ (c : C), 0 < γ c`; `∀ (c : C), (U c).Ok`
* `γ`: the chances of the lot (implicit), with `hγ`: they are positive
* `U`: for each result of the lot what follows (implicit), with `hU`: the laws of each
* `h`: the construction is bounded
* `c`: the result of the lot

The result is the conditions of a bounded prospect. -/
theorem Bounded.of_lot {C : Type} [Fintype C] {γ : C → ℝ} (hγ : ∀ c, 0 < γ c)
    {U : C → WideProspect} (hU : ∀ c, (U c).Ok) (h : (WideProspect.lot γ U).Bounded) (c : C) :
    (U c).Bounded := by
  classical
  have hc : ENNReal.ofReal (γ c) ≠ 0 := (ENNReal.ofReal_pos.2 (hγ c)).ne'
  have hv : ∀ {B : Set (U c).Out}, MeasurableSet B → ∀ g : ∀ c, Set (U c).Out → ℝ≥0∞,
      (∀ c, g c ∅ = 0) → ∑ c', ENNReal.ofReal (γ c') *
        g c' (part U c' ⁻¹' (part U c '' B)) =
          ENNReal.ofReal (γ c) * g c B := by
    intro B _ g hg
    rw [Finset.sum_eq_single c]
    · rw [preimage_image_eq _ (embedding_part U c).injective]
    · intro c' _ hne
      have e : (part U c' ⁻¹' (part U c '' B)) = ∅ := by
        ext y
        simp only [mem_preimage, mem_image, mem_empty_iff_false, iff_false, not_exists, not_and]
        intro x _ h'
        exact hne (congrArg Sigma.fst h').symm
      rw [e, hg, mul_zero]
    · exact fun h' => (h' (Finset.mem_univ c)).elim
  obtain ⟨K, hK⟩ := h.dense
  refine ⟨hU c, ?_, K, fun a B hB => ?_⟩
  · have h1 := h.finite
    rw [show (univ : Set (WideProspect.lot γ U).Out) = (univ : Set (Σ c, (U c).Out)) from rfl,
      vol_lot γ U MeasurableSet.univ, ENNReal.sum_ne_top] at h1
    intro h2
    refine h1 c (Finset.mem_univ c) ?_
    rw [preimage_univ, h2, ENNReal.mul_top hc]
  · let f : (WideProspect.lot γ U).Opt :=
      Function.update (fun c => Classical.arbitrary (U c).Opt) c a
    have hB' : MeasurableSet (part U c '' B) :=
      (embedding_part U c).measurableSet_image.2 hB
    have h1 := (law_lot γ U f hB' MeasurableSet.univ).symm.trans_le (hK f _ hB')
    rw [vol_lot γ U hB', hv hB (fun c B => (U c).vol B) (fun c => measure_empty),
      hv hB (fun c B => (U c).law (f c) (B ×ˢ univ)) (fun c => by simp)] at h1
    have h2 : f c = a := by simp [f]
    rw [h2, mul_left_comm] at h1
    exact (ENNReal.mul_le_mul_iff_right hc ENNReal.ofReal_ne_top).1 h1

/-! ### A change of the outcome that nobody steers -/

/-- **A change of the outcome that nobody steers keeps the bound.**

* `[MeasurableSpace Ω]`, `[ProbabilityTheory.IsMarkovKernel κ]`: the measurable sets of `Ω`; the
  laws are probabilities
* `hS`: `S.Bounded`
* `S`: the wide prospect (implicit), with `hS`: it is bounded
* `Ω`: the new outcomes (implicit)
* `κ`: for each old outcome the law of the new one

The result is the conditions of a bounded prospect. -/
theorem Bounded.noise (hS : S.Bounded) {Ω : Type} [MeasurableSpace Ω] (κ : Kernel S.Out Ω)
    [IsMarkovKernel κ] : (S.noise κ).Bounded := by
  have h1 : (S.vol.bind κ) univ = S.vol univ := by
    rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]
    simp
  have h2 : IsFiniteMeasure (S.vol.bind κ) := ⟨by rw [h1]; exact hS.finite.lt_top⟩
  refine ⟨hS.toOk.noise inferInstance, (congrArg (· ≠ ∞) h1).mpr hS.finite, ?_⟩
  obtain ⟨C, hC⟩ := hS.disc_le
  refine ⟨C, fun a (B : Set Ω) hB' => ?_⟩
  have hB : MeasurableSet B := hB'
  have hm : Measurable fun y => κ y B := κ.measurable_coe hB
  calc noiseLaw κ (S.law a) (B ×ˢ univ)
      = ∫⁻ p, κ p.1 B ∂S.law a := by
        rw [noiseLaw_prod hB MeasurableSet.univ, univ_prod_univ, Measure.restrict_univ]
    _ = ∫⁻ y, κ y B ∂S.disc 0 a := by
        refine Eq.trans ?_ (lintegral_discLaw 0 (S.law a) hm).symm
        simp
    _ ≤ ∫⁻ y, κ y B ∂(C • S.vol) := lintegral_mono' (hC a) le_rfl
    _ = C * S.vol.bind κ B := by
        rw [lintegral_smul_measure, Measure.bind_apply hB κ.measurable.aemeasurable]
        rfl

end WideProspect

open WideProspect in
/-- **Noise, with further plans left out or made worse, does not raise power.**

* `[ProbabilityTheory.IsMarkovKernel κ]`: the laws are probabilities
* `hY`, `hS`, `hT`: `GoalFree.FiveOn D Y`; `S.Bounded`; `T.Bounded`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `S`, `T`: the prospect before and after the change (implicit), with `hS`, `hT`: they are bounded
* `hD`: every bounded prospect belongs to the class
* `κ`: for each outcome of `S` the law of the outcome of `T`
* `hv`: the volume of `T` is what the change makes of the volume of `S`
* `hp`: for each plan of `T` there is a plan of `S` that does at least as well after the change

The result is the inequality. -/
theorem FiveOn.le_of_noise {D : WideProspect → Prop} {Y : WideProspect → EReal} (hY : FiveOn D Y)
    {S T : WideProspect} (hD : ∀ S, S.Bounded → D S) (hS : S.Bounded) (hT : T.Bounded)
    (κ : Kernel S.Out T.Out) [IsMarkovKernel κ] (hv : S.vol.bind κ = T.vol)
    (hp : ∀ b : T.Opt, ∃ a : S.Opt, ∀ E, MeasurableSet E → ∀ t,
      T.law b (E ×ˢ Iic t) ≤ noiseLaw κ (S.law a) (E ×ˢ Iic t)) : Y T ≤ Y S := by
  have hN := hS.noise κ
  refine le_trans ?_ (hY.unsteered S T.Out κ (hD S hS) (hD _ hN))
  have h1 : (⟨T.Out, S.Opt, fun a => noiseLaw κ (S.law a), T.vol⟩ : WideProspect) =
      S.noise κ := by
    unfold WideProspect.noise
    rw [hv]
  rw [← h1] at hN ⊢
  refine hY.morePlans T.Out T.vol T.Opt S.Opt T.law _ (hD _ hT) (hD _ hN) fun b => ?_
  obtain ⟨a, ha⟩ := hp b
  refine ⟨PMF.pure a, fun E hE t => (ha E hE t).trans (le_of_eq ?_)⟩
  rw [tsum_eq_single a fun a' ha' => by rw [PMF.pure_apply_of_ne _ _ ha', zero_mul],
    PMF.pure_apply_self, one_mul]

/-- **The same for a map**: outcomes are named anew or put together.

* `hY`, `hS`, `hT`, `hh`: `GoalFree.FiveOn D Y`; `S.Bounded`; `T.Bounded`; `Measurable h`
* `D`, `Y`: the class of wide prospects and the metric (implicit), with `hY`: the five axioms
* `S`, `T`: the prospect before and after the change (implicit), with `hS`, `hT`: they are bounded
* `hD`: every bounded prospect belongs to the class
* `h`: the new outcome for each old one (implicit), with `hh`: this map is measurable
* `hv`: the volume of `T` is what the map makes of the volume of `S`
* `hp`: for each plan of `T` there is a plan of `S` that does at least as well after the map

The result is the inequality. -/
theorem FiveOn.le_of_map {D : WideProspect → Prop} {Y : WideProspect → EReal} (hY : FiveOn D Y)
    {S T : WideProspect} (hD : ∀ S, S.Bounded → D S) (hS : S.Bounded) (hT : T.Bounded)
    {h : S.Out → T.Out} (hh : Measurable h) (hv : S.vol.map h = T.vol)
    (hp : ∀ b : T.Opt, ∃ a : S.Opt, ∀ E, MeasurableSet E → ∀ t,
      T.law b (E ×ˢ Iic t) ≤ S.law a ((h ⁻¹' E) ×ˢ Iic t)) : Y T ≤ Y S := by
  refine hY.le_of_noise hD hS hT (Kernel.deterministic h hh)
    ((Measure.deterministic_comp_eq_map hh).trans hv) fun b => ?_
  obtain ⟨a, ha⟩ := hp b
  refine ⟨a, fun E hE t => (ha E hE t).trans (le_of_eq ?_)⟩
  rw [noiseLaw_prod hE measurableSet_Iic]
  have h2 : ∀ p : S.Out × ℝ, Kernel.deterministic h hh p.1 E =
      ((h ⁻¹' E) ×ˢ univ).indicator (fun _ => 1) p := fun p => by
    rw [Kernel.deterministic_apply' hh _ hE]
    by_cases hp : h p.1 ∈ E <;> simp [indicator, hp]
  rw [lintegral_congr h2, lintegral_indicator_const ((hh hE).prod MeasurableSet.univ), one_mul,
    Measure.restrict_apply ((hh hE).prod MeasurableSet.univ), prod_inter_prod, inter_univ,
    univ_inter]

end GoalFree

end SafeAgents
