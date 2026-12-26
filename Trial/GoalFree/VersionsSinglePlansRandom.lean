import SafeAgents.GoalFree.ProspectsUnique
import Trial.GoalFree.ProspectsFamilyIff
import Trial.GoalFree.VersionsSampling

/-!
# One plan against one plan: random times and any number of plans

`Prospect.AxiomMorePlans` compares two sets of plans by lots: the second set is no worse if for each
plan of the first one can draw lots among plans of the second such that every outcome has come by
every time with at least the same chance. The version here looks at single plans of the second set
(`Prospect.AxiomSinglePlans`). It asks for less.

**Theorem** (`ProspectSingleShared.morePlans`). Together with the other three shared axioms the
version with single plans gives the version with lots, for any number of plans, any lots and any
random times. No formula for the metric is used. So the two lists of four axioms say the same
(`prospectShared_iff_single`), and each theorem that rests on them keeps its wording with single
plans: `prospectAxioms_single_iff` for the power of the published note,
`prospectOptionAxioms_single_iff` for the family that contains it.

**Proof.** The lot is drawn first, and its result is then forgotten. A lot has finitely many
results, while each plan of the first set may need a lot of its own. But an even lot among `n` plans
comes near to every lot (`VersionsSampling.lean`), and what is missing is made up for by a further
result, of a small chance `1 − θ`, after which each outcome comes at once with the same chance.
After the seen lot this further result hardly counts, and to carry out a plan with the chance `θ`
only costs little (`ProspectSingleShared.loss_near`).
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

variable {X : Prospect → ℝ}

/-- **More plans do not lower power, told with single plans.** Suppose that to each plan `a` of the
first prospect there is one plan of the second under which each outcome has come by each time with
at least the same chance. Then the first prospect has at most the power of the second. Nothing is
said of lots among plans.

* `X`: the metric

The axiom quantifies over the outcomes `Ω` with their volumes `v`, over the two sets of plans `A`
and `B` and their laws `P` and `Q`. The result is a proposition. -/
def Prospect.AxiomSinglePlans (X : Prospect → ℝ) : Prop := ∀ (Ω : Type) [Fintype Ω] (v : Ω → ℝ)
  (A B : Type) [Nonempty A] [Nonempty B] (P : A → Ω → Measure ℝ) (Q : B → Ω → Measure ℝ),
    (⟨Ω, A, P, v⟩ : Prospect).Ok → (⟨Ω, B, Q, v⟩ : Prospect).Ok →
      (∀ a, ∃ b, ∀ y t, P a y (Iic t) ≤ Q b y (Iic t)) →
        X ⟨Ω, A, P, v⟩ ≤ X ⟨Ω, B, Q, v⟩

/-- **The four shared axioms, with single plans.**

* `X`: the metric

The result is a proposition, the conjunction of the fields. -/
structure ProspectSingleShared (X : Prospect → ℝ) : Prop where
  /-- what nobody steers does not raise power -/
  unsteered : Prospect.AxiomUnsteered X
  /-- further plans do not lower power, told with single plans -/
  singlePlans : Prospect.AxiomSinglePlans X
  /-- the powers of two unrelated prospects, one after the other, add up -/
  oneAfterOther : Prospect.AxiomOneAfterOther X
  /-- after a seen lot power is a mean of the powers, on one scale -/
  seenLot : Prospect.AxiomSeenLot X

open Classical in
/-- **Merging, with single plans.** Let a map take the outcomes of the second prospect onto those of
the first, such that volumes add up, and let each plan of the first be no sooner and no surer than
what the map makes of a plan of the second. Then the first has at most the power of the second.

* `hX`, `hS`, `hT`, `hf`: `GoalFree.ProspectSingleShared X`; `S.Ok`; `T.Ok`; `Function.Surjective f`
* `X`: the metric (implicit), with `hX`: the axioms
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws
* `f`: the map of the outcomes, with `hf`: each outcome is hit, `hv`: volumes add up
* `h`: to each plan of the first a plan of the second

The result is the inequality. -/
theorem ProspectSingleShared.le_of_map (hX : ProspectSingleShared X) {S T : Prospect} (hS : S.Ok)
    (hT : T.Ok) (f : T.Out → S.Out) (hf : Function.Surjective f)
    (hv : ∀ y, (∑ z, if f z = y then T.vol z else 0) = S.vol y)
    (h : ∀ a, ∃ b, ∀ y t,
      S.law a y (Iic t) ≤ ∑ z, if f z = y then T.law b z (Iic t) else 0) : X S ≤ X T := by
  set κ : T.Out → S.Out → ℝ := fun z y => if f z = y then 1 else 0 with hκ
  have hc : IsChannel κ := ⟨fun z y => by simp only [hκ]; split_ifs <;> norm_num,
    fun z => by simp [hκ]⟩
  have hz : ∀ y, ∃ z, κ z y ≠ 0 := fun y => by
    obtain ⟨z, hz⟩ := hf y
    exact ⟨z, by simp [hκ, hz]⟩
  have ev : through κ T.vol = S.vol := funext fun y => by
    rw [← hv y]
    exact Finset.sum_congr rfl fun z _ => by simp [hκ]
  refine le_trans ?_ (hX.unsteered T S.Out κ hT hc hz)
  have key : ∀ v, v = S.vol → (⟨S.Out, T.Opt, (T.noise κ).law, v⟩ : Prospect).Ok →
      X S ≤ X ⟨S.Out, T.Opt, (T.noise κ).law, v⟩ := by
    rintro v rfl hO
    refine hX.singlePlans _ _ _ _ _ _ hS hO fun a => ?_
    obtain ⟨b, hb⟩ := h a
    refine ⟨b, fun y t => (hb y t).trans (le_of_eq ?_)⟩
    change _ = (∑ z, ENNReal.ofReal (κ z y) • T.law b z) (Iic t)
    rw [_root_.sum_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [_root_.smul_apply, smul_eq_mul]
    simp only [hκ]
    split_ifs <;> simp
  exact key _ ev (hT.noise hc hz)

/-- **Names do not count**, with single plans.

* `hX`, `hS`, `hT`, `hv`: `GoalFree.ProspectSingleShared X`; `S.Ok`; `T.Ok`; `∀ (y : S.Out), T.vol
  (e y) = S.vol y`
* `X`: the metric (implicit), with `hX`: the axioms
* `S`, `T`: the two prospects (implicit), with `hS`, `hT`: their laws
* `e`: a correspondence of the outcomes, with `hv`: the volumes agree
* `h`: to each plan of the first a plan of the second with the same laws

The result is the inequality. -/
theorem ProspectSingleShared.le_of_equiv (hX : ProspectSingleShared X) {S T : Prospect} (hS : S.Ok)
    (hT : T.Ok) (e : S.Out ≃ T.Out) (hv : ∀ y, T.vol (e y) = S.vol y)
    (h : ∀ a, ∃ b, ∀ y, S.law a y = T.law b (e y)) : X S ≤ X T := by
  classical
  have s : ∀ {M : Type} [AddCommMonoid M] (g : T.Out → M) (y : S.Out),
      (∑ z, if e.symm z = y then g z else 0) = g (e y) := fun {M} _ g y => by
    rw [Finset.sum_eq_single (e y) (fun z _ hz => ite_eq_right fun h' => hz (by rw [← h',
      Equiv.apply_symm_apply])) (fun h' => absurd (Finset.mem_univ _) h')]
    simp
  refine hX.le_of_map hS hT e.symm e.symm.surjective (fun y => (s _ y).trans (hv y)) fun a => ?_
  obtain ⟨b, hb⟩ := h a
  exact ⟨b, fun y t => by rw [hb y, s (fun z => T.law b z (Iic t)) y]⟩

/-! ### What a small chance of failure costs -/

open Prospect

/-- the power of a prospect all of whose plans may fail, with single plans.

* `hX`, `hS`, `hp`, `hp'`: `GoalFree.ProspectSingleShared X`; `S.Ok`; `0 < p`; `p ≤ 1`
* `X`: the metric (implicit), with `hX`: the axioms
* `S`: the prospect (implicit), with `hS`: its laws
* `p`: the chance that the plan is carried out (implicit), with `hp`, `hp'`: `0 < p ≤ 1`

The result is the equation. -/
theorem ProspectSingleShared.thin_eq (hX : ProspectSingleShared X) {S : Prospect} (hS : S.Ok)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) : X (S.thin p) = X S + X (point p 1 0) := by
  have h2 : (point p 1 0).Ok := ok_point hp hp' one_pos le_rfl
  rw [← hX.oneAfterOther _ _ hS h2]
  have k : ∀ a y, ENNReal.ofReal p • S.law a y =
      S.law a y ∗ (ENNReal.ofReal p • Measure.dirac 0) := fun a y => by
    have := hS.finite a y
    rw [Measure.conv_smul_right, Measure.conv_dirac_zero]
  let e : (S.thin p).Out ≃ (S.andThen (point p 1 0)).Out :=
    ⟨fun y => (y, ()), Prod.fst, fun _ => rfl, fun _ => rfl⟩
  exact le_antisymm
    (hX.le_of_equiv (hS.thin hp hp') (hS.andThen h2) e (fun y => mul_one _)
      fun a => ⟨(a, fun _ => ()), fun y => k a y⟩)
    (hX.le_of_equiv (hS.andThen h2) (hS.thin hp hp') e.symm (fun y => (mul_one _).symm)
      fun b => ⟨b.1, fun y => (k b.1 y.1).symm⟩)

/-- one outcome that may fail has at least the power of one that fails more often.

* `hX`, `hp`, `h`, `hp'`: `GoalFree.ProspectSingleShared X`; `0 < p`; `p ≤ p'`; `p' ≤ 1`
* `X`: the metric (implicit), with `hX`: the axioms
* `p`, `p'`: the two chances (implicit)

The result is the inequality. -/
theorem ProspectSingleShared.point_mono (hX : ProspectSingleShared X) {p p' : ℝ} (hp : 0 < p)
    (h : p ≤ p') (hp' : p' ≤ 1) : X (point p 1 0) ≤ X (point p' 1 0) :=
  hX.singlePlans _ _ _ _ _ _ (ok_point hp (h.trans hp') one_pos le_rfl)
    (ok_point (hp.trans_le h) hp' one_pos le_rfl) fun _ => ⟨(), fun _ t => by
      simp only [_root_.smul_apply, smul_eq_mul]
      gcongr⟩

/-- to be carried out `n` times in a row costs `n` times as much.

* `hX`, `hp`, `hp'`: `GoalFree.ProspectSingleShared X`; `0 < p`; `p ≤ 1`
* `X`: the metric (implicit), with `hX`: the axioms
* `p`: the chance that the plan is carried out (implicit)
* `n`: how often, less one

The result is the equation. -/
theorem ProspectSingleShared.loss_pow (hX : ProspectSingleShared X) {p : ℝ} (hp : 0 < p)
    (hp' : p ≤ 1) : ∀ n : ℕ, X (point (p ^ (n + 1)) 1 0) = (n + 1) * X (point p 1 0)
  | 0 => by simp
  | n + 1 => by
      have e := hX.thin_eq (ok_point (pow_pos hp (n + 1)) (pow_le_one₀ hp.le hp') one_pos le_rfl)
        hp hp'
      rw [thin_point hp.le, hX.loss_pow hp hp' n] at e
      rw [pow_succ', e]
      push_cast
      ring

/-- **A small chance of failure costs little**: if the plan is carried out with a chance near 1, the
loss is small.

* `hX`: `GoalFree.ProspectSingleShared X`
* `X`: the metric (implicit), with `hX`: the axioms
* `ε`: a bound (implicit), with `hε`: positive

The result: for all chances below 1 that are near enough to 1, the loss is at most `ε`. -/
theorem ProspectSingleShared.loss_near (hX : ProspectSingleShared X) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[<] (1 : ℝ), -ε ≤ X (point p 1 0) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (-X (point (1 / 2) 1 0) / ε)
  have hc : Tendsto (fun p : ℝ => p ^ (n + 1)) (𝓝[<] 1) (𝓝 1) := by
    have := (continuous_pow (M := ℝ) (n + 1)).tendsto 1
    rw [one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [hc.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with p hp h01
  have h1 := hX.point_mono (by norm_num) hp.le (pow_le_one₀ h01.1.le h01.2.le)
  rw [hX.loss_pow h01.1 h01.2.le] at h1
  rw [div_lt_iff₀ hε] at hn
  have h2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  by_contra h3
  rw [not_le] at h3
  nlinarith

/-! ### Single plans give lots -/

/-- **Single plans give lots, for random times and any number of plans.**

* `hX`: `GoalFree.ProspectSingleShared X`
* `X`: the metric (implicit), with `hX`: the four shared axioms, with single plans

The result is the axiom with lots. -/
theorem ProspectSingleShared.morePlans (hX : ProspectSingleShared X) :
    Prospect.AxiomMorePlans X := by
  classical
  intro Ω _ v A B _ _ P Q hP hQ h
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨φ, hφ, H⟩ := hX.seenLot
  have : Nonempty Ω := by
    obtain ⟨_, y, _⟩ := hP.some
    exact ⟨y⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (Fintype.card Ω : ℝ) := ⟨_, rfl⟩
  have N0 : 0 < N := hN ▸ Nat.cast_pos.2 Fintype.card_pos
  -- each outcome at once, with the same chance, whatever the plan
  set E : B → Ω → Measure ℝ := fun _ _ => ENNReal.ofReal (1 / N) • Measure.dirac 0 with hE
  have oE : (⟨Ω, B, E, v⟩ : Prospect).Ok := by
    refine ⟨fun b => ?_, fun b y => ?_, hP.vol, ⟨Classical.arbitrary B, Classical.arbitrary Ω,
      fun h0 => ?_⟩⟩
    · show ∑ _y : Ω, (ENNReal.ofReal (1 / N) • Measure.dirac 0 : Measure ℝ) univ ≤ 1
      simp only [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
        Finset.card_univ]
      rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, ← hN, mul_one_div_cancel N0.ne', ENNReal.ofReal_one]
    · show (ENNReal.ofReal (1 / N) • Measure.dirac 0 : Measure ℝ) (Iio 0) = 0
      rw [_root_.smul_apply, Measure.dirac_apply' _ measurableSet_Iio,
        indicator_of_notMem (by simp), smul_zero]
    · have h2 : (ENNReal.ofReal (1 / N) • Measure.dirac 0 : Measure ℝ) univ = 0 := by
        have h3 : (ENNReal.ofReal (1 / N) • Measure.dirac 0 : Measure ℝ) = 0 := h0
        rw [h3]; rfl
      rw [_root_.smul_apply, measure_univ, smul_eq_mul, mul_one, ENNReal.ofReal_eq_zero] at h2
      exact absurd (one_div_pos.2 N0) (not_lt.2 h2)
  -- a chance `θ` near 1
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  have near : ∀ᶠ θ in 𝓝[<] (1 : ℝ),
      (1 - θ) * φ (X ⟨Ω, B, E, v⟩) + θ * φ (X ⟨Ω, B, Q, v⟩) < φ m := by
    have hc : Continuous fun θ : ℝ =>
      (1 - θ) * φ (X ⟨Ω, B, E, v⟩) + θ * φ (X ⟨Ω, B, Q, v⟩) := by fun_prop
    have h1 := hc.tendsto 1
    simp only [sub_self, zero_mul, one_mul, zero_add] at h1
    exact (h1.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (hφ hm1))
  obtain ⟨θ, h1, h2, θ0, θ1⟩ := ((hX.loss_near (sub_pos.2 hm2)).and
    (near.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ)))).exists
  have θ1' : 0 < 1 - θ := sub_pos.2 θ1
  have hδ : 0 < (1 - θ) / (θ * N) := div_pos θ1' (mul_pos θ0 N0)
  obtain ⟨n, n0, hf⟩ := exists_even_lot (Q := Q) (fun b y => hQ.law_le b y)
    (fun b y => hQ.later b y) hδ
  have n0' : (0 : ℝ) < n := Nat.cast_pos.2 n0
  -- the lot: `n` results of the same chance, and one more
  set γ : Option (Fin n) → ℝ := fun c => c.elim (1 - θ) fun _ => θ / n with hγ
  set R : Option (Fin n) → B → Ω → Measure ℝ := fun c => c.elim E fun _ => Q with hR
  have g0 : ∀ c, 0 < γ c := by
    rintro (_ | i)
    exacts [θ1', div_pos θ0 n0']
  have g1 : ∑ c, γ c = 1 := by
    rw [Fintype.sum_option]
    show 1 - θ + ∑ _i : Fin n, θ / n = 1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have oR : ∀ c, (⟨Ω, B, R c, v⟩ : Prospect).Ok := by
    rintro (_ | i)
    exacts [oE, hQ]
  have oL := Prospect.ok_lot g0 g1 oR
  have e1 : φ (X (Prospect.lot γ fun c => ⟨Ω, B, R c, v⟩)) =
      (1 - θ) * φ (X ⟨Ω, B, E, v⟩) + θ * φ (X ⟨Ω, B, Q, v⟩) := by
    rw [H _ γ _ g0 g1 oR, Fintype.sum_option]
    show (1 - θ) * φ (X ⟨Ω, B, E, v⟩) + ∑ _i : Fin n, θ / n * φ (X ⟨Ω, B, Q, v⟩) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have sig : ∀ {M : Type} [AddCommMonoid M] (F : Option (Fin n) → Ω → M) (y : Ω),
      (∑ z : (Σ _ : Option (Fin n), Ω), if z.2 = y then F z.1 z.2 else 0) = ∑ c, F c y :=
    fun {M} _ F y => by
      rw [Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun c _ => by simp
  have le : X ((⟨Ω, A, P, v⟩ : Prospect).thin θ) ≤ X (Prospect.lot γ fun c => ⟨Ω, B, R c, v⟩) := by
    refine hX.le_of_map (hP.thin θ0 θ1.le) oL (fun z => z.2)
      (fun y => ⟨⟨none, y⟩, rfl⟩) (fun y => ?_) fun a => ?_
    · refine (sig (fun c y' => γ c * v y') y).trans ?_
      rw [← Finset.sum_mul, g1, one_mul]
      rfl
    · obtain ⟨q, hq⟩ := h a
      obtain ⟨f, hf⟩ := hf q
      refine ⟨fun c => c.elim (Classical.arbitrary B) f, fun y t => ?_⟩
      refine le_trans ?_ (sig (fun c y' => (ENNReal.ofReal (γ c) •
        R c (c.elim (Classical.arbitrary B) f) y') (Iic t)) y).ge
      rw [Fintype.sum_option]
      show (ENNReal.ofReal θ • P a y) (Iic t) ≤ (ENNReal.ofReal (1 - θ) • ENNReal.ofReal (1 / N) •
        Measure.dirac 0 : Measure ℝ) (Iic t) + ∑ i, (ENNReal.ofReal (θ / n) • Q (f i) y) (Iic t)
      simp only [_root_.smul_apply, smul_eq_mul]
      rcases lt_or_ge t 0 with ht | ht
      · have h0 : P a y (Iic t) = 0 :=
          measure_mono_null (fun x hx => mem_Iio.2 ((mem_Iic.1 hx).trans_lt ht)) (hP.later a y)
        rw [h0, mul_zero]
        exact zero_le
      · rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (mem_Iic.2 ht), Pi.one_apply,
          mul_one]
        refine (mul_le_mul_right ((hq y t).trans (hf y t)) _).trans (le_of_eq ?_)
        rw [mul_add, add_comm, Finset.mul_sum, ← ENNReal.ofReal_mul θ0.le,
          ← ENNReal.ofReal_mul θ1'.le]
        congr 1
        · congr 1
          field_simp
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul θ0.le, mul_one_div]
  have e2 := hX.thin_eq hP θ0 θ1.le
  have h3 : m ≤ X ((⟨Ω, A, P, v⟩ : Prospect).thin θ) := by linarith
  exact absurd ((hφ.monotone (h3.trans le)).trans e1.le) (not_le.2 h2)

/-- **The four shared axioms with lots and with single plans say the same.**

* `X`: the metric

The result is the equivalence. -/
theorem prospectShared_iff_single (X : Prospect → ℝ) : ProspectShared X ↔ ProspectSingleShared X :=
  ⟨fun h => ⟨h.unsteered, fun _ _ _ _ _ _ _ _ _ hP hQ hd => h.morePlans.pure hP hQ hd,
    h.oneAfterOther, h.seenLot⟩, fun h => ⟨h.unsteered, h.morePlans, h.oneAfterOther, h.seenLot⟩⟩

/-! ### The lists -/

/-- **The power of the published note, with single plans and random times**: the four shared axioms
with single plans, and "a fair lot instead of a choice costs one bit", hold exactly for
`prospectPower ζ r` with `ζ ≥ 1` and `r ≥ 0`.

* `X`: the metric

The result is the equivalence. -/
theorem prospectAxioms_single_iff (X : Prospect → ℝ) :
    (ProspectSingleShared X ∧ Prospect.AxiomLotForChoice X) ↔
      ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Prospect, S.Ok → X S = prospectPower ζ r S := by
  rw [← prospectAxioms_iff, ← prospectShared_iff_single]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.toProspectShared, h.lotForChoice⟩⟩

/-- **The family that contains it, with single plans and random times**: the four shared axioms with
single plans, that outcomes out of reach do not matter, and that over a choice the numbers of
options add up hold exactly for `prospectFamily β ζ r` with `0 < β ≤ 1`, `ζ ≥ 1` and `r ≥ 0`.

* `X`: the metric

The result is the equivalence. -/
theorem prospectOptionAxioms_single_iff (X : Prospect → ℝ) :
    (ProspectSingleShared X ∧ Prospect.AxiomOutOfReach X ∧ Prospect.AxiomOptionsAdd X) ↔
      ∃ β ζ r : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
        ∀ S : Prospect, S.Ok → X S = prospectFamily β ζ r S := by
  rw [← prospectOptionAxioms_iff, ← prospectShared_iff_single]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.toProspectShared, h.outOfReach, h.optionsAdd⟩⟩

end GoalFree

end SafeAgents
