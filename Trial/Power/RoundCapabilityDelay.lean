import Trial.Power.RoundCapabilityNeeded

/-!
# Capability in rounds without the axiom on consistent delay

By `roundCapability_iff_delays` the axioms (C2a), (C3), (C6a), (CF), (CR) and (CD) leave exactly the
EMPO paper's capability, the mean of `γ ^ τ`. This file says what is left without (CD), that is, if
the second round of delay may cost another factor than the first.

* `AxiomCN`: **never negative.** No capability lies below 0, the value of a goal that cannot be
  reached.
* `roundCapability_lag_iff`: **(C2a), (C3), (C6a), (CF), (CR) and (CN) hold if and only if for some
  `γ` and `β` with `0 < γ < 1` and `0 < β ≤ 1` the capability is 1 in the goal, 0 at an end outside
  it, and else `γ` times the chance that the next state is in the goal plus `β` times the mean of
  the next capability outside the goal** (`lagCap γ β`).
* `lagCap_eq`: outside the goal this is `γ / β` times the EMPO paper's capability with the factor
  `β`. For `γ ≤ β < 1` a weight of this form for a delay is called quasi-hyperbolic discounting in
  economics.
* `turned_lag`, `sign_needed`: (CN) is needed here. If one turns the sign of `lagCap γ β` outside
  the goal, all other axioms still hold, for all `γ` and `β`. With (CD) in the place of (CN) the
  sign follows (`RoundCap.gap_pos`).

The proof is that of `roundCapability_iff`, with one more step: `β` is at most 1, since otherwise a
long chain of sure rounds before the goal would have a capability above 1 at its start, against (C3)
(`lag_chain`, `lag_le_one`).
-/

namespace SafeAgents

/-- **Axiom (CN), never negative**: no capability lies below 0, the value of a goal that cannot be
reached.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`: the capability
* `𝒟`: the domain, a class of models in rounds

The result is that proposition. -/
def AxiomCN {K : Type} [Field K] [LinearOrder K] (C : RoundGACObject K) (𝒟 : RoundDomain K) :
    Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ K) (πr : St → FinDist K Ar)
    (h : Fin n) (g : Γ) (s : St), Adm 𝒟 M πr → g ∈ M.goals h → 0 ≤ C.val M πr h g s

/-- The same for a capability that belongs to a law of the next capability.

* `C`, `hN`: the capability; it is never negative
* `ℓ`, `c`, `hc`: a law of the next capability and the capability that belongs to it

The result is `0 ≤ c`. -/
theorem AxiomCN.step {C : RoundGACObject ℝ} (hN : AxiomCN C (roundDomain ℝ)) {ℓ : Meas ℝ ℝ}
    {c : ℝ} (hc : GACStep C (roundDomain ℝ) ℓ c) : 0 ≤ c := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, -, -, -, rfl⟩ := hc
  exact hN M π h g s hM hg

variable {C : RoundGACObject ℝ}

section Chain

/-- The number `v` is the capability at some state of some model in which the robot and each human
have only one action.

* `C`: the capability
* `v`: the number

The result is that proposition. -/
def CapOccurs (C : RoundGACObject ℝ) (v : ℝ) : Prop :=
  ∃ (n : ℕ) (St Γ : Type) (M : RoundModel n St Unit Unit Γ ℝ) (π : St → FinDist ℝ Unit)
    (h : Fin n) (g : Γ) (s : St), Adm (roundDomain ℝ) M π ∧ g ∈ M.goals h ∧ C.val M π h g s = v

/-- The number 1 occurs, since it is the capability in the goal.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)

The result is that proposition. -/
theorem capOccurs_one (H : RoundCap C) : CapOccurs C 1 := by
  have hP : Meas.IsProb (Finsupp.single (1 : ℝ) (1 : ℝ)) :=
    ⟨Finsupp.single_nonneg.2 zero_le_one, Meas.mass_single' 1 1⟩
  exact ⟨1, LawSt, Option Unit, lawModel (Finsupp.single 1 1) (gacInv C), unitPolicy, 0, some (),
    .win, lawModel_adm hP _, by simp [lawModel],
    gac_target H.goal (lawModel_adm hP _) (by simp [lawModel]) rfl⟩

/-- If a capability occurs, one can put a round before its state in which all is lost with the
chance `1 − p`.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `v`, `hv`: a capability that occurs
* `p`, `hp0`, `hp1`: the chance to get to its state

The result: some capability belongs to the law of this round, and it occurs, too. -/
theorem CapOccurs.risk (H : RoundCap C) {v : ℝ} (hv : CapOccurs C v) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) : ∃ c, GACStep C (roundDomain ℝ)
      (Finsupp.single v p + Finsupp.single 0 (1 - p)) c ∧ CapOccurs C c := by
  classical
  obtain ⟨n, St, Γ, M, π, h, g, s, hM, hg, rfl⟩ := hv
  have hpq : p + 0 ≤ 1 := by linarith
  have hM' := gadget_adm hM s hp0 le_rfl hpq () ()
  have hg' : (Sum.inl g : Γ ⊕ Fin 3) ∈ (M.gadget s p 0 () ()).goals h :=
    List.mem_append_left _ (List.mem_map_of_mem hg)
  refine ⟨_, ⟨n, _, _, _, _, M.gadget s p 0 () (), RoundModel.gadgetPolicy π (), h, .inl g, .inr 0,
    hM', hg', rfl, rfl, ?_, rfl⟩, ⟨n, _, _, M.gadget s p 0 () (), _, h, .inl g, .inr 0, hM', hg',
    rfl⟩⟩
  have e1 := GACSim.gadget H.reach H.goal H.fail.law hM s hp0 le_rfl hpq () () hg s
  have e2 : C.val (M.gadget s p 0 () ()) (RoundModel.gadgetPolicy π ()) h (.inl g) (.inr 2) = 0 :=
    gac_terminal H.reach hM' hg' rfl rfl
  ext a
  rw [valueLaw, FinDist.toFinsupp_apply, FinDist.weight_eq_expect, FinDist.expect_map,
    gadget_expect_stepLaw_zero]
  simp only [e1, e2, Finsupp.add_apply, Finsupp.single_apply]
  split_ifs <;> ring

/-- (CF) for a sure step: with the risk to lose all, the capability is `p` times what it is without.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `x`: the capability after the step (implicit)
* `v`, `hv`: the capability before the step without a risk
* `y`, `hy`: the capability before the step with the risk
* `p`, `hp0`, `hp1`: the chance that all is not lost

The result is the equation. -/
theorem GACStep.scaled (H : RoundCap C) {x v y p : ℝ} (hv : GACStep C (roundDomain ℝ)
      (Finsupp.single x 1) v) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hy : GACStep C (roundDomain ℝ) (Finsupp.single x p + Finsupp.single 0 (1 - p)) y) :
    y = p * v :=
  H.fail _ p _ _ hp0 hp1 hv (by rwa [Finsupp.smul_single, smul_eq_mul, mul_one])

/-- If a sure round before the capability `γ` multiplies it by `β ≥ 1`, one can go on: with `k` more
sure rounds the capability is `β ^ k γ`. The proof scales the capability down to `γ` by a risk,
which by (CR) may as well come later.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `hR`: `C` meets (CR)
* `hpos`: `γ`, the capability one sure round before the goal, is positive
* `β`, `hβ`: the factor of a sure round before the capability `γ`
* `h1`: the factor is at least 1
* `k`: the number of further rounds

The result: `β ^ k γ` occurs and is the capability one sure round before some capability that
occurs. -/
theorem lag_chain (H : RoundCap C) (hR : AxiomCR C (roundDomain ℝ)) (hpos : 0 < gacGap C) {β : ℝ}
    (hβ : lawVal C (Finsupp.single (gacGap C) 1) = β * gacGap C) (h1 : 1 ≤ β) : ∀ k : ℕ,
      ∃ x, CapOccurs C x ∧ GACStep C (roundDomain ℝ) (Finsupp.single x 1) (β ^ k * gacGap C) ∧
        CapOccurs C (β ^ k * gacGap C)
  | 0 => by
    obtain ⟨c, hc, ho⟩ := (capOccurs_one H).risk H zero_le_one le_rfl
    rw [sub_self, Finsupp.single_zero, add_zero] at hc
    have e : c = gacGap C := by
      rw [H.eq_lawVal (Fits.single one_mem_stepValues zero_le_one) (Meas.mass_single' 1 1) hc,
        H.lawVal_one]
    rw [pow_zero, one_mul, ← e]
    exact ⟨1, capOccurs_one H, hc, ho⟩
  | k + 1 => by
    obtain ⟨x, hox, hx, ho⟩ := lag_chain H hR hpos hβ h1 k
    have hk : 1 ≤ β ^ k := one_le_pow₀ h1
    have hk0 : 0 < β ^ k := one_pos.trans_le hk
    have hp0 : 0 ≤ 1 / β ^ k := by positivity
    have hp1 : 1 / β ^ k ≤ 1 := (div_le_one hk0).2 hk
    obtain ⟨z, hz, hoz⟩ := ho.risk H zero_le_one le_rfl
    obtain ⟨y, hy, hoy⟩ := hox.risk H hp0 hp1
    obtain ⟨c, hc, -⟩ := hoy.risk H zero_le_one le_rfl
    obtain ⟨c', hc', -⟩ := ho.risk H hp0 hp1
    rw [sub_self, Finsupp.single_zero, add_zero] at hz hc
    have ey : y = gacGap C := by
      rw [GACStep.scaled H hx hp0 hp1 hy]
      field_simp
    have e := hR x _ y _ c c' hp0 hp1 hy hc hx hc'
    rw [GACStep.scaled H hz hp0 hp1 hc', H.eq_lawVal (Fits.single (ey ▸ gap_mem_stepValues)
      zero_le_one) (Meas.mass_single' y 1) hc, ey, hβ] at e
    have ez : z = β ^ (k + 1) * gacGap C := by
      rw [pow_succ, mul_assoc, e]
      field_simp
    rw [← ez]
    exact ⟨_, ho, hz, hoz⟩

/-- So this factor is at most 1, because capabilities outside the goal are below 1.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `hR`: `C` meets (CR)
* `hpos`: `γ`, the capability one sure round before the goal, is positive
* `β`, `hβ`: the factor of a sure round before the capability `γ`

The result is the inequality. -/
theorem lag_le_one (H : RoundCap C) (hR : AxiomCR C (roundDomain ℝ)) (hpos : 0 < gacGap C) {β : ℝ}
    (hβ : lawVal C (Finsupp.single (gacGap C) 1) = β * gacGap C) : β ≤ 1 := by
  by_contra h
  rw [not_le] at h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / gacGap C) h
  obtain ⟨x, -, hx, -⟩ := lag_chain H hR hpos hβ h.le k
  have := GACStep.lt_one H.goal hx
  rw [div_lt_iff₀ hpos] at hk
  linarith

end Chain

/-- A mean of numbers between 0 and `b` lies between 0 and `b`.

* `ℓ`, `hℓ`: the law; its weights add up to 1
* `ψ`, `b`, `h`: the numbers and their bound

The result is the two inequalities. -/
theorem Meas.expect_between {ℓ : Meas ℝ ℝ} (hℓ : Meas.IsProb ℓ) {ψ : ℝ → ℝ} {b : ℝ}
    (h : ∀ v ∈ ℓ.support, 0 ≤ ψ v ∧ ψ v ≤ b) : 0 ≤ Meas.expect ℓ ψ ∧ Meas.expect ℓ ψ ≤ b := by
  have hw := (Meas.nonNeg_iff ℓ).1 hℓ.1
  refine ⟨Finset.sum_nonneg fun v hv => mul_nonneg (hw v) (h v hv).1, ?_⟩
  calc Meas.expect ℓ ψ = ∑ v ∈ ℓ.support, ℓ v * ψ v := rfl
    _ ≤ ∑ v ∈ ℓ.support, ℓ v * b :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (h v hv).2 (hw v)
    _ = b := by
        rw [← Finset.sum_mul, show ∑ v ∈ ℓ.support, ℓ v = 1 from hℓ.2, one_mul]

/-- If the capability before each sure step is `ψ` of the capability after it, the capability is the
one that the rule "mean of `ψ`" gives.

* `C`: the capability (implicit)
* `H`: `C` meets (C2a), (C3) and (CF)
* `h6`: `C` meets (C6a)
* `hpos`: `γ`, the capability one sure round before the goal, is positive
* `ψ`, `hs`: `ψ x` is the capability one sure step before a state with the capability `x`
* `hψ`: it lies between 0 and `γ`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the names of the goals
* `M`, `π`, `hM`: a model and a policy of the robot in the domain
* `h`, `g`, `hg`: a human and a goal of this human
* `s`: the state

The result: the two capabilities agree at `s`, and the value is one of those that the lemmas on laws
need (`stepValues`). -/
theorem RoundCap.eq_recCap (H : RoundCap C) (h6 : AxiomC6a C (roundDomain ℝ)) (hpos : 0 < gacGap C)
    {ψ : ℝ → ℝ} (hs : ∀ x ∈ stepValues C, lawVal C (Finsupp.single x 1) = ψ x)
    (hψ : ∀ x ∈ stepValues C, 0 ≤ ψ x ∧ ψ x ≤ gacGap C) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π)
    {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    C.val M π h g s = (recCap fun ℓ => Meas.expect ℓ ψ).val M π h g s ∧
      C.val M π h g s ∈ stepValues C := by
  suffices HH : ∀ k s, M.rank s = k →
      C.val M π h g s = (recCap fun ℓ => Meas.expect ℓ ψ).val M π h g s ∧
        C.val M π h g s ∈ stepValues C from HH _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk
  cases hta : M.target g s
  · cases hte : M.terminal s
    · have hnext : ∀ y, (M.stepLaw π (M.cond h g) s).Charges y →
          C.val M π h g y = (recCap fun ℓ => Meas.expect ℓ ψ).val M π h g y ∧
            C.val M π h g y ∈ stepValues C :=
        fun y hy => ih _ (hk ▸ RoundModel.stepLaw_rank_lt hM.1 hM.2 (hM.1.cond_joint h g hg) hte
          hy) y rfl
      set ℓ := valueLaw (M.stepLaw π (M.cond h g) s) (C.val M π h g) with hℓ
      have hℓP : Meas.IsProb ℓ := valueLaw_isProb hM hg hte _
      have hfit : Fits C ℓ := ⟨hℓP.1, fun v hv => by
        obtain ⟨y, hy, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
        exact (hnext y hy).2⟩
      have hval : C.val M π h g s = Meas.expect ℓ ψ := by
        rw [← H.mean h6 hpos hs hψ hfit hℓP.2]
        exact H.eq_lawVal hfit hℓP.2
          ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩
      have hb := Meas.expect_between hℓP fun v hv => hψ v (hfit.2 v hv)
      refine ⟨by rw [hval, recCap_step hM hg hta hte, hℓ, valueLaw_congr fun y hy =>
        (hnext y hy).1], ?_⟩
      rw [hval]
      exact Or.inr ⟨Meas.expect ℓ ψ / gacGap C, ⟨div_nonneg hb.1 hpos.le,
        (div_le_one hpos).2 hb.2⟩, (div_mul_cancel₀ _ hpos.ne').symm⟩
    · rw [gac_terminal H.reach hM hg hte hta, recCap_terminal hta hte]
      exact ⟨rfl, zero_mem_stepValues⟩
  · rw [gac_target H.goal hM hg hta, recCap_target hta]
    exact ⟨rfl, one_mem_stepValues⟩

/-- Whether a capability meets (CN) depends only on its values in the domain.

* `C`, `C'`: the two capabilities
* `H`: they agree on the domain
* `h`: `C'` meets (CN)

The result: `C` meets it. -/
theorem CapAgree.axiomCN {C C' : RoundGACObject ℝ} (H : CapAgree C C' (roundDomain ℝ))
    (h : AxiomCN C' (roundDomain ℝ)) : AxiomCN C (roundDomain ℝ) := fun M π i g s hM hg => by
  rw [H M π i g s hM hg]
  exact h M π i g s hM hg

/-- The capability with two factors is never negative.

* `γ`, `h0`, `h1`: what the round before the goal costs: a factor between 0 and 1
* `β`, `hb`, `hb1`: what each earlier round costs: a factor above 0 and at most 1

The result is the axiom. -/
theorem lagCap_axiomCN {γ β : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < β) (hb1 : β ≤ 1) :
    AxiomCN (lagCap γ β) (roundDomain ℝ) := fun _ _ _ _ s hM hg =>
  ((lagWorth_small h0 h1 hb hb1).linear.1.mem hM hg s).1.1

/-- **Outside the goal the capability with two factors is `γ / β` times the mean of `β ^ τ`**, where
`τ` is the number of rounds until the goal is reached.

* `γ`, `h0`, `h1`: what the round before the goal costs: a factor between 0 and 1
* `β`, `hb`, `hb1`: what each earlier round costs: a factor above 0 and at most 1
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the names of the goals
* `M`, `π`, `hM`: a model and a policy of the robot in the domain
* `h`, `g`, `hg`: a human and a goal of this human
* `s`, `hta`: a state outside the goal

The result is the equation. -/
theorem lagCap_eq {γ β : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hb : 0 < β) (hb1 : β ≤ 1) {n : ℕ}
    {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
    (hM : Adm (roundDomain ℝ) M π) {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) {s : St}
    (hta : M.target g s = false) :
    (lagCap γ β).val M π h g s = γ / β * (paperC β).val M π h g s := by
  suffices HH : ∀ k s, M.rank s = k → M.target g s = false →
      (lagCap γ β).val M π h g s = γ / β * (paperC β).val M π h g s from HH _ s rfl hta
  have h3 : AxiomC3 (lagCap γ β) (roundDomain ℝ) :=
    (lagWorth_small h0 h1 hb hb1).linear.1.axiomC3
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk hta
  cases hte : M.terminal s
  · have e : (lagCap γ β).val M π h g s = (M.stepLaw π (M.cond h g) s).expect fun y =>
        lagWorth γ β ((lagCap γ β).val M π h g y) := by
      refine (recCap_step hM hg hta hte).trans ?_
      rw [valueLaw, FinDist.toFinsupp_map, Meas.expect_map, FinDist.expect_toFinsupp]
      rfl
    rw [e, paperC_step hM hg hte hta, ← mul_assoc, ← FinDist.expect_const_mul]
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    have hy : (M.stepLaw π (M.cond h g) s).Charges p.1 := ⟨p.2, hp, hp0⟩
    rw [mul_assoc]
    cases htp : M.target g p.1
    · rw [lagWorth_of_ne _ _ ((h3 M π h g p.1 hM hg).2 htp).ne, ih _ (hk ▸
        RoundModel.stepLaw_rank_lt hM.1 hM.2 (hM.1.cond_joint h g hg) hte hy) p.1 rfl htp]
      ring
    · rw [(h3 M π h g p.1 hM hg).1 htp, lagWorth_one, paperC_target hM hg htp]
      field_simp
  · rw [paperC_terminal hte hta, mul_zero]
    exact recCap_terminal hta hte

/-- **Capability in rounds without consistent delay.** (C2a), (C3), (C6a), (CF), (CR) and (CN) hold
on all models in rounds if and only if the capability is the one with two factors for delay, `γ` for
the round before the goal and `β` for each earlier round.

* `C`: the capability

The result is the equivalence. -/
theorem roundCapability_lag_iff (C : RoundGACObject ℝ) :
    (AxiomC2a C (roundDomain ℝ) ∧ AxiomC3 C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧
      AxiomCF C (roundDomain ℝ) ∧ AxiomCR C (roundDomain ℝ) ∧ AxiomCN C (roundDomain ℝ)) ↔
    ∃ γ β : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < β ∧ β ≤ 1 ∧ CapAgree C (lagCap γ β) (roundDomain ℝ) := by
  constructor
  · rintro ⟨h2, h3, h6, hF, hR, hN⟩
    have H : RoundCap C := ⟨h2, h3, hF⟩
    have hst : ∀ {x : ℝ}, x ∈ stepValues C →
        GACStep C (roundDomain ℝ) (Finsupp.single x 1) (lawVal C (Finsupp.single x 1)) :=
      fun hx => H.step (Fits.single hx zero_le_one) (Meas.mass_single' _ 1)
    have hmix : ∀ {x p : ℝ}, x ∈ stepValues C → 0 ≤ p → p ≤ 1 →
        GACStep C (roundDomain ℝ) (Finsupp.single x p + Finsupp.single 0 (1 - p))
          (p * lawVal C (Finsupp.single x 1)) := fun hx hp0 hp1 => by
      rw [← H.scale_single hx hp0 hp1]
      exact H.step ((Fits.single hx hp0).add (Fits.single zero_mem_stepValues (sub_nonneg.2 hp1)))
        (by rw [Meas.mass_add', Meas.mass_single', Meas.mass_single']; ring)
    have s1 : GACStep C (roundDomain ℝ) (Finsupp.single 1 1) (gacGap C) := by
      have := hst (one_mem_stepValues (C := C))
      rwa [H.lawVal_one] at this
    have hpos : 0 < gacGap C := lt_of_le_of_ne (hN.step s1) H.gap_ne_zero.symm
    have hη0 : 0 < lawVal C (Finsupp.single (gacGap C) 1) := by
      refine lt_of_le_of_ne (hN.step (hst gap_mem_stepValues)) fun h => ?_
      exact H.gap_ne_zero ((H.lawVal_eq_zero_iff (Fits.single gap_mem_stepValues zero_le_one)
        (Meas.mass_single' _ 1)).1 h.symm _ (by simp))
    set β := lawVal C (Finsupp.single (gacGap C) 1) / gacGap C with hβd
    have hβ : lawVal C (Finsupp.single (gacGap C) 1) = β * gacGap C :=
      (div_mul_cancel₀ _ hpos.ne').symm
    have hβ0 : 0 < β := div_pos hη0 hpos
    have hβ1 : β ≤ 1 := lag_le_one H hR hpos hβ
    have hne : ∀ {q : ℝ}, 0 ≤ q → q ≤ 1 → q * gacGap C ≠ 1 := fun h0 h1 =>
      ((mul_le_of_le_one_left hpos.le h1).trans_lt H.gap_lt_one).ne
    have hs : ∀ x ∈ stepValues C, lawVal C (Finsupp.single x 1) = lagWorth (gacGap C) β x := by
      rintro x (rfl | ⟨q, hq, rfl⟩)
      · rw [H.lawVal_one, lagWorth_one]
      · have hy := hmix (one_mem_stepValues (C := C)) hq.1 hq.2
        rw [H.lawVal_one] at hy
        rw [hR 1 q _ _ _ _ hq.1 hq.2 hy (hst (Or.inr ⟨q, hq, rfl⟩)) s1
          (hmix gap_mem_stepValues hq.1 hq.2), hβ, lagWorth_of_ne _ _ (hne hq.1 hq.2)]
        ring
    have hψ : ∀ x ∈ stepValues C, 0 ≤ lagWorth (gacGap C) β x ∧
        lagWorth (gacGap C) β x ≤ gacGap C := by
      rintro x (rfl | ⟨q, hq, rfl⟩)
      · rw [lagWorth_one]
        exact ⟨hpos.le, le_rfl⟩
      · rw [lagWorth_of_ne _ _ (hne hq.1 hq.2)]
        have hq0 := mul_nonneg hq.1 hpos.le
        exact ⟨mul_nonneg hβ0.le hq0, (mul_le_of_le_one_left hq0 hβ1).trans
          (mul_le_of_le_one_left hpos.le hq.2)⟩
    exact ⟨gacGap C, β, hpos, H.gap_lt_one, hβ0, hβ1, fun M π h g s hM hg =>
      (H.eq_recCap h6 hpos hs hψ hM hg s).1⟩
  · rintro ⟨γ, β, h0, h1, hb, hb1, H⟩
    obtain ⟨hΦ, h6, hF⟩ := (lagWorth_small h0 h1 hb hb1).linear
    exact ⟨H.axiomC2a hΦ.axiomC2a, H.axiomC3 hΦ.axiomC3, H.axiomC6a h6, H.axiomCF hF,
      H.axiomCR (lagCap_axiomCR h0 h1 hb hb1), H.axiomCN (lagCap_axiomCN h0 h1 hb hb1)⟩

section Turn

/-- The number with the other sign, except that 1 stays 1.

* `x`: the number

The result is a number. -/
noncomputable def turnSign (x : ℝ) : ℝ := if x = 1 then 1 else -x

/-- The number 1 stays.

The result is the equation. -/
theorem turnSign_one : turnSign 1 = 1 := ite_eq_left rfl

/-- Each other number changes its sign.

* `x`, `hx`: the number; it is not 1

The result is the equation. -/
theorem turnSign_of_ne {x : ℝ} (hx : x ≠ 1) : turnSign x = -x := ite_eq_right hx

/-- The number 0 stays.

The result is the equation. -/
theorem turnSign_zero : turnSign 0 = 0 := by rw [turnSign_of_ne zero_ne_one, neg_zero]

/-- Applied twice, it gives the number back, if the number is not negative.

* `x`, `hx`: the number

The result is the equation. -/
theorem turnSign_twice {x : ℝ} (hx : 0 ≤ x) : turnSign (turnSign x) = x := by
  by_cases h : x = 1
  · rw [h, turnSign_one, turnSign_one]
  · rw [turnSign_of_ne h, turnSign_of_ne (by linarith), neg_neg]

/-- The capability with the other sign outside the goal.

* `C`: the capability

The result is a capability. -/
noncomputable def turnCap (C : RoundGACObject ℝ) : RoundGACObject ℝ :=
  ⟨fun M π h g s => turnSign (C.val M π h g s)⟩

/-- If a capability belongs to a law for `turnCap C`, the capability with the other sign belongs to
the turned law for `C`.

* `C`, `h3`, `hN`: the capability; it meets (C3) and (CN)
* `ℓ`, `c`, `hc`: a law of the next capability and the capability that belongs to it, for `turnCap
  C`

The result is that fact and `c ≤ 0`. -/
theorem turnCap_gacStep (h3 : AxiomC3 C (roundDomain ℝ)) (hN : AxiomCN C (roundDomain ℝ))
    {ℓ : Meas ℝ ℝ} {c : ℝ} (hc : GACStep (turnCap C) (roundDomain ℝ) ℓ c) :
    GACStep C (roundDomain ℝ) (Meas.map turnSign ℓ) (-c) ∧ c ≤ 0 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩ := hc
  have e : (turnCap C).val M π h g s = -C.val M π h g s :=
    turnSign_of_ne ((h3 M π h g s hM hg).2 hta).ne
  refine ⟨⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, ?_, by rw [e, neg_neg]⟩, ?_⟩
  · rw [valueLaw, valueLaw, FinDist.toFinsupp_map, FinDist.toFinsupp_map, Meas.map_map]
    exact congrArg (fun f => Meas.map f _) (funext fun y =>
      (turnSign_twice (hN M π h g y hM hg)).symm)
  · rw [e]
    exact neg_nonpos.2 (hN M π h g s hM hg)

/-- A risk to lose all stays the same risk if the signs are turned.

* `ℓ`: a law of the next capability
* `p`: the chance that all is not lost

The result is the equation of the two laws. -/
theorem map_turnSign_risk (ℓ : Meas ℝ ℝ) (p : ℝ) :
    Meas.map turnSign (p • ℓ + Finsupp.single 0 (1 - p)) =
      p • Meas.map turnSign ℓ + Finsupp.single 0 (1 - p) := by
  unfold Meas.map
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_single, turnSign_zero]

/-- **The formula with the other sign outside the goal** meets all axioms but (CN), for all factors.

* `γ`, `h0`, `h1`: the factor of the round that reaches the goal, between 0 and 1 (`γ` implicit)
* `β`, `hb0`, `hb1`: the factor of each round before it, positive and at most 1 (`β` implicit)

The result: the turned capability meets (C2a), (C3), (C6a), (CF) and (CR), but not (CN). -/
theorem turned_lag {γ β : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (hb0 : 0 < β) (hb1 : β ≤ 1) :
    AxiomC2a (turnCap (lagCap γ β)) (roundDomain ℝ) ∧
      AxiomC3 (turnCap (lagCap γ β)) (roundDomain ℝ) ∧
      AxiomC6a (turnCap (lagCap γ β)) (roundDomain ℝ) ∧
      AxiomCF (turnCap (lagCap γ β)) (roundDomain ℝ) ∧
      AxiomCR (turnCap (lagCap γ β)) (roundDomain ℝ) ∧
      ¬ AxiomCN (turnCap (lagCap γ β)) (roundDomain ℝ) := by
  obtain ⟨h2, h3, h6, hF, hR, hN⟩ := (roundCapability_lag_iff (lagCap γ β)).2
    ⟨γ, β, h0, h1, hb0, hb1, fun _ _ _ _ _ _ _ => rfl⟩
  set C := lagCap γ β
  have h3' : AxiomC3 (turnCap C) (roundDomain ℝ) := by
    intro n St Ar Ah Γ M π h g s hM hg
    refine ⟨fun hta => ?_, fun hta => ?_⟩
    · change turnSign (C.val M π h g s) = 1
      rw [(h3 M π h g s hM hg).1 hta, turnSign_one]
    · change turnSign (C.val M π h g s) < 1
      rw [turnSign_of_ne ((h3 M π h g s hM hg).2 hta).ne]
      linarith [hN M π h g s hM hg]
  have hadd : ∀ (μ : Meas ℝ ℝ) (x p : ℝ), Meas.map turnSign (μ + Finsupp.single x p) =
      Meas.map turnSign μ + Finsupp.single (turnSign x) p := fun μ x p => by
    unfold Meas.map
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  have hone : ∀ x p : ℝ, Meas.map turnSign (Finsupp.single x p) =
      Finsupp.single (turnSign x) p := fun x p => by
    unfold Meas.map
    rw [Finsupp.mapDomain_single]
  have h2' : AxiomC2a (turnCap C) (roundDomain ℝ) := by
    intro n St Ar Ah Γ M π h g s hM hg
    refine Iff.trans ?_ (h2 M π h g s hM hg)
    change turnSign (C.val M π h g s) = 0 ↔ _
    by_cases hv : C.val M π h g s = 1
    · rw [hv, turnSign_one]
    · rw [turnSign_of_ne hv, neg_eq_zero]
  have hF' : AxiomCF (turnCap C) (roundDomain ℝ) := by
    intro ℓ p c c' hp0 hp1 s s'
    have t := (turnCap_gacStep h3 hN s).1
    have t' := (turnCap_gacStep h3 hN s').1
    rw [map_turnSign_risk] at t'
    linarith [hF _ p _ _ hp0 hp1 t t']
  refine ⟨h2', h3', ?_, hF', ?_, fun hcon => ?_⟩
  · intro μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' hp s₁ s₂ s₁' s₂'
    have t₁ := (turnCap_gacStep h3 hN s₁).1
    have t₂ := (turnCap_gacStep h3 hN s₂).1
    have t₁' := (turnCap_gacStep h3 hN s₁').1
    have t₂' := (turnCap_gacStep h3 hN s₂').1
    rw [hadd] at t₁ t₂ t₁' t₂'
    have := h6 _ _ p _ _ _ _ _ _ hp t₂ t₁ t₂' t₁'
    rwa [neg_lt_neg_iff, neg_lt_neg_iff] at this
  · intro x p y z c c' hp0 hp1 hy hc hz hc'
    have ty := (turnCap_gacStep h3 hN hy).1
    have tc := (turnCap_gacStep h3 hN hc).1
    have tz := (turnCap_gacStep h3 hN hz).1
    have tc' := (turnCap_gacStep h3 hN hc').1
    rw [hadd, hone, turnSign_zero] at ty tc'
    rw [hone, turnSign_of_ne (GACStep.lt_one h3' hy).ne] at tc
    rw [hone] at tz
    rw [turnSign_of_ne (GACStep.lt_one h3' hz).ne] at tc'
    linarith [hR _ p _ _ _ _ hp0 hp1 ty tc tz tc']
  · have H : RoundCap (turnCap C) := ⟨h2', h3', hF'⟩
    have s := H.step (Fits.single one_mem_stepValues zero_le_one) (Meas.mass_single' 1 1)
    refine H.gap_ne_zero ?_
    rw [← H.lawVal_one]
    exact le_antisymm (turnCap_gacStep h3 hN s).2 (hcon.step s)

/-- **(CN) is needed**: if one turns the signs outside the goal, all axioms but (CN) still hold.

The result: there is a capability that meets (C2a), (C3), (C6a), (CF) and (CR), but not (CN). -/
theorem sign_needed : ∃ C : RoundGACObject ℝ, AxiomC2a C (roundDomain ℝ) ∧
    AxiomC3 C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧ AxiomCF C (roundDomain ℝ) ∧
    AxiomCR C (roundDomain ℝ) ∧ ¬ AxiomCN C (roundDomain ℝ) :=
  ⟨_, turned_lag (γ := 1 / 2) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)⟩

end Turn

end SafeAgents
