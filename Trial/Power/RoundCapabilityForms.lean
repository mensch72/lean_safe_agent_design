import Trial.Power.RoundCapabilityNeeded
import SafeAgents.Power.Axioms.LevelCEndPow
import SafeAgents.Power.Axioms.UncondQ1

/-!
# The first theorem on capability in both directions, and chances that multiply

`firstTheoremGAC_uncond` says that in rounds the axioms (C1a) to (C6a) leave only the form `C(s) = F
(E f(C(s′)))`. This file proves the other direction, too, and answers a question of
`notes/power-axiomatics.md`, Section 2: is it enough to ask, in place of failure scaling (CF), that
chances of success multiply within one step (CM)?

* `roundCapability_form_iff`: **in rounds the axioms (C1a) to (C6a) hold if and only if the
  capability has that form**, for some continuous and strictly growing `f` and `F` with `F (f 0) =
  0` and `F (f 1) < 1`.
* `powerCap κ σ`: the capability `(E κ ^ τ) ^ σ`, where `τ` is the number of rounds until the goal
  is reached.
* `roundCapability_factors_iff`: **(C1a) to (C6a) with (CM) and (CDs), a fixed factor for a sure
  step, hold if and only if the capability is `(E κ ^ τ) ^ σ`** for some `κ` between 0 and 1 and
  some `σ > 0`. `roundCapability_factors_iff_delays` has the timing of risk (CR) and consistent
  delay (CD) in place of (CDs).
* `AxiomCFs`: a risk of failure costs a factor that depends only on the risk. It says at least as
  much as (CM) (`AxiomCFs.axiomCM`), and these capabilities meet it. (CF) asks in addition that this
  factor is the chance itself, which leaves only `σ = 1` (`roundCapability_iff`).
* `powerCap_rpow`: the power `ζ` of such a capability is the power `σ ζ` of `E κ ^ τ`. So the
  exponent `σ` makes no difference for a metric of individual power that sums `C ^ ζ` over the goals
  and leaves `ζ` open.

For the other direction of the first theorem two things are needed. The law of the rest of the play
fixes the law of the next state and the laws of the rest after it (`restLaw_first`, `restLaw_goes`),
which gives (C1a) for any rule for one step (`recCap_axiomC1a`). And the mean of a continuous
growing function changes little if the law changes little in the sense of `NearLaw` (`mean_near`),
which gives the continuous part of (C5a).
-/

namespace SafeAgents

open Set

section Rest

variable {n : ℕ} {St Ar Ah Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar}
  {h : Fin n} {g : Γ}

/-- The mean of the function that is 1 at one point and 0 elsewhere is the weight of this point.

* `α`, `[DecidableEq α]`: the points, of which one can decide whether they are equal
* `ℓ`: the law
* `a`: the point

The result is the equation. -/
theorem Meas.expect_at {α : Type} [DecidableEq α] (ℓ : Meas ℝ α) (a : α) :
    Meas.expect ℓ (fun b => if b = a then (1 : ℝ) else 0) = ℓ a := by
  simp only [Meas.expect, Finsupp.sum, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · exact (Finsupp.notMem_support_iff.1 ha).symm

open Classical in
/-- The rest of the play is empty with the chance 1 at an end and with the chance 0 elsewhere.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `M`, `π`, `hM`: the model and the robot's policy, an admissible pair
* `h`, `g`, `hg`: the human and one of their goals
* `s`: the state

The result is the equation. -/
theorem restLaw_stops (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) (s : St) :
    (M.restLaw π (M.cond h g) s).toFinsupp [] = if M.terminal s then 1 else 0 := by
  cases ht : M.terminal s
  · rw [← Meas.expect_at, FinDist.expect_toFinsupp,
      RoundModel.expect_restLaw_step hM.1 hM.2 (hM.1.cond_joint h g hg) ht]
    simp [FinDist.expect]
  · have e : M.restLaw π (M.cond h g) s = FinDist.pure [] := by
      rw [RoundForm.restLaw]
      cases M.rank s <;> simp [RoundForm.restLawAux, ht]
    rw [e, ← Meas.expect_at, FinDist.expect_toFinsupp, FinDist.expect_pure]
    simp

open Classical in
/-- The chance that the play goes on with `y` and then `t` is the chance of `y` as the next state
times the chance of `t` after `y`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `M`, `π`, `hM`: the model and the robot's policy, an admissible pair
* `h`, `g`, `hg`: the human and one of their goals
* `s`, `ht`: the state, which is not an end
* `y`: the next state
* `t`: the states after it

The result is the equation. -/
theorem restLaw_goes (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) {s : St}
    (ht : M.terminal s = false) (y : St) (t : List St) :
    (M.restLaw π (M.cond h g) s).toFinsupp (y :: t) =
      (M.stepLaw π (M.cond h g) s).toFinsupp y *
        (M.restLaw π (M.cond h g) y).toFinsupp t := by
  rw [← Meas.expect_at, FinDist.expect_toFinsupp,
    RoundModel.expect_restLaw_step hM.1 hM.2 (hM.1.cond_joint h g hg) ht,
    ← Meas.expect_at (M.stepLaw π (M.cond h g) s).toFinsupp y, FinDist.expect_toFinsupp,
    ← FinDist.expect_mul_const]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  by_cases hp : p.1 = y
  · rw [ite_eq_left hp, one_mul, ← Meas.expect_at (M.restLaw π (M.cond h g) y).toFinsupp t,
      FinDist.expect_toFinsupp, hp]
    simp
  · rw [ite_eq_right hp, zero_mul]
    simp [hp, FinDist.expect]

open Classical in
/-- The chance that the rest of the play begins with `y` is the chance of `y` as the next state.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `M`, `π`, `hM`: the model and the robot's policy, an admissible pair
* `h`, `g`, `hg`: the human and one of their goals
* `s`, `ht`: the state, which is not an end
* `y`: the next state

The result is the equation. -/
theorem restLaw_first (hM : Adm (roundDomain ℝ) M π) (hg : g ∈ M.goals h) {s : St}
    (ht : M.terminal s = false) (y : St) :
    (M.restLaw π (M.cond h g) s).expect (fun l => if l.head? = some y then (1 : ℝ) else 0) =
      (M.stepLaw π (M.cond h g) s).toFinsupp y := by
  rw [RoundModel.expect_restLaw_step hM.1 hM.2 (hM.1.cond_joint h g hg) ht,
    ← Meas.expect_at (M.stepLaw π (M.cond h g) s).toFinsupp y, FinDist.expect_toFinsupp]
  refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
  simp only [List.head?_cons, Option.some.injEq]
  have hP := (RoundModel.restLaw_isProb hM.1 hM.2 (hM.1.cond_joint h g hg) p.1).toFinsupp
  calc _ = Meas.expect (M.restLaw π (M.cond h g) p.1).toFinsupp
        (fun _ => if p.1 = y then (1 : ℝ) else 0) := (FinDist.expect_toFinsupp _ _).symm
    _ = Meas.mass (M.restLaw π (M.cond h g) p.1).toFinsupp * (if p.1 = y then (1 : ℝ) else 0) :=
        (Finsupp.sum_mul _ _).symm
    _ = _ := by rw [hP.2, one_mul]

end Rest

/-- **A capability that is given by a rule for one step depends only on the law of the rest of the
play** and on which states are in the goal. The proof goes by induction over the number of rounds
that are left: the law of the rest fixes whether the state is an end, the law of the next state, and
the law of the rest after each next state that has a chance.

* `Φ`: the rule for one step

The result is `AxiomC1a`. -/
theorem recCap_axiomC1a (Φ : Meas ℝ ℝ → ℝ) : AxiomC1a (recCap Φ) (roundDomain ℝ) := by
  classical
  intro n₁ n₂ St Ar₁ Ah₁ Γ₁ Ar₂ Ah₂ Γ₂ M₁ π₁ h₁ g₁ M₂ π₂ h₂ g₂ s hM₁ hM₂ hg₁ hg₂ hta
  suffices H : ∀ k s, M₁.rank s = k →
      (M₁.restLaw π₁ (M₁.cond h₁ g₁) s).toFinsupp = (M₂.restLaw π₂ (M₂.cond h₂ g₂) s).toFinsupp →
      (recCap Φ).val M₁ π₁ h₁ g₁ s = (recCap Φ).val M₂ π₂ h₂ g₂ s from H _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk hl
  have hta' : M₁.target g₁ s = M₂.target g₂ s := congrFun hta s
  cases ha : M₁.target g₁ s
  · have ha₂ : M₂.target g₂ s = false := hta'.symm.trans ha
    have he := DFunLike.congr_fun hl []
    rw [restLaw_stops hM₁ hg₁, restLaw_stops hM₂ hg₂] at he
    cases ht : M₁.terminal s
    · have ht₂ : M₂.terminal s = false := by
        cases ht₂ : M₂.terminal s
        · rfl
        · simp [ht, ht₂] at he
      have hstep : (M₁.stepLaw π₁ (M₁.cond h₁ g₁) s).toFinsupp =
          (M₂.stepLaw π₂ (M₂.cond h₂ g₂) s).toFinsupp := by
        ext y
        rw [← restLaw_first hM₁ hg₁ ht, ← restLaw_first hM₂ hg₂ ht₂,
          ← FinDist.expect_toFinsupp, hl, FinDist.expect_toFinsupp]
      rw [recCap_step hM₁ hg₁ ha ht, recCap_step hM₂ hg₂ ha₂ ht₂, valueLaw, valueLaw,
        FinDist.toFinsupp_map, FinDist.toFinsupp_map, ← hstep]
      refine congrArg Φ (Finsupp.mapDomain_congr fun y hy => ?_)
      refine ih _ (hk ▸ RoundModel.stepLaw_rank_lt hM₁.1 hM₁.2 (hM₁.1.cond_joint h₁ g₁ hg₁) ht
        (FinDist.charges_of_mem_support hy)) y rfl ?_
      ext t
      have e := DFunLike.congr_fun hl (y :: t)
      rw [restLaw_goes hM₁ hg₁ ht, restLaw_goes hM₂ hg₂ ht₂, ← hstep] at e
      exact mul_left_cancel₀ (Finsupp.mem_support_iff.1 hy) e
    · have ht₂ : M₂.terminal s = true := by
        cases ht₂ : M₂.terminal s
        · simp [ht, ht₂] at he
        · rfl
      rw [recCap_terminal ha ht, recCap_terminal ha₂ ht₂]
  · rw [recCap_target ha, recCap_target (hta'.symm.trans ha)]

section Near

/-- The distribution function after a strictly growing change of the numbers.

* `ψ`, `hψ`: the change, a strictly growing function
* `ℓ`: the law
* `x`: the number

The result is the equation. -/
theorem cdf_map {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (ℓ : Meas ℝ ℝ) (x : ℝ) :
    cdf (Meas.map ψ ℓ) (ψ x) = cdf ℓ x := by
  rw [cdf, cdf, Meas.map, Finsupp.sum_mapDomain_index_inj hψ.injective]
  simp only [hψ.le_iff_le]

/-- Laws that are near each other stay so if the numbers are changed by a function that grows by at
most `ε` over the distance `δ`.

* `ψ`, `hψ`, `hs`: the change, a strictly growing function that takes every value
* `δ`, `ε`, `hδε`: the two distances
* `hu`: over the distance `δ` the function grows by at most `ε`
* `ℓ`, `ℓ'`, `hℓ`, `h`: the two laws, which are within `δ`

The result: the changed laws are within `ε`. -/
theorem nearLaw_map {ψ : ℝ → ℝ} (hψ : StrictMono ψ) (hs : Function.Surjective ψ) {δ ε : ℝ}
    (hδε : δ ≤ ε) (hu : ∀ x, ψ (x + δ) ≤ ψ x + ε) {ℓ ℓ' : Meas ℝ ℝ} (hℓ : Meas.IsProb ℓ)
    (h : NearLaw δ ℓ ℓ') : NearLaw ε (Meas.map ψ ℓ) (Meas.map ψ ℓ') := by
  intro t
  obtain ⟨x, rfl⟩ := hs t
  have hm := cdf_monotone (hℓ.map ψ).1
  obtain ⟨h1, h2⟩ := h x
  rw [cdf_map hψ]
  constructor
  · have : cdf (Meas.map ψ ℓ) (ψ x - ε) ≤ cdf (Meas.map ψ ℓ) (ψ (x - δ)) := hm (by
      have := hu (x - δ)
      rw [sub_add_cancel] at this
      linarith)
    rw [cdf_map hψ] at this
    linarith
  · have : cdf (Meas.map ψ ℓ) (ψ (x + δ)) ≤ cdf (Meas.map ψ ℓ) (ψ x + ε) := hm (hu x)
    rw [cdf_map hψ] at this
    linarith

/-- **The mean of a continuous growing function changes little if the law changes little.** The
function is brought to the values 0 and 1 at the ends of the interval and continued by straight
lines, and the law is moved along with it. For the mean of the number itself this is
`abs_expect_sub_le_of_nearLaw`.

* `f`, `hc`, `hm`: the function, continuous and strictly growing between 0 and 1
* `ε`, `hε`: how much the mean may change

The result: there is a `δ` such that for any two laws on the numbers between 0 and 1 that are within
`δ` the means differ by less than `ε`. -/
theorem mean_near {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) (hm : StrictMonoOn f (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ ℓ' : Meas ℝ ℝ, Meas.IsProb ℓ → Meas.IsProb ℓ' →
      (∀ v ∈ ℓ.support, 0 ≤ v ∧ v ≤ 1) → (∀ v ∈ ℓ'.support, 0 ≤ v ∧ v ≤ 1) → NearLaw δ ℓ ℓ' →
      |Meas.expect ℓ' f - Meas.expect ℓ f| < ε := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hd : 0 < f 1 - f 0 := sub_pos.2 (hm h0 h1 zero_lt_one)
  set D := f 1 - f 0 with hD
  let p : ℝ → ℝ := fun x => max 0 (min 1 x)
  have hp : ∀ x, p x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpm : Monotone p := fun x y h => max_le_max le_rfl (min_le_min le_rfl h)
  have hpc : Continuous p := continuous_const.max (continuous_const.min continuous_id)
  have hpr : Monotone fun x => x - p x := by
    intro x y hxy
    simp only [p]
    rcases le_total 1 x with hx | hx <;> rcases le_total 1 y with hy | hy <;>
      rcases le_total 0 x with hx' | hx' <;> rcases le_total 0 y with hy' | hy' <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hx, hy, hx', hy',
        zero_le_one] <;> linarith
  let ψ : ℝ → ℝ := fun x => (f (p x) - f 0) / D + (x - p x)
  have hψ1 : ∀ x ∈ Icc (0 : ℝ) 1, ψ x = (f x - f 0) / D := fun x hx => by
    have : p x = x := by simp only [p]; rw [min_eq_right hx.2, max_eq_right hx.1]
    simp only [ψ, this, sub_self, add_zero]
  have hfb : ∀ x, 0 ≤ (f (p x) - f 0) / D ∧ (f (p x) - f 0) / D ≤ 1 := fun x =>
    ⟨div_nonneg (sub_nonneg.2 (hm.monotoneOn h0 (hp x) (hp x).1)) hd.le,
      (div_le_one hd).2 (sub_le_sub_right (hm.monotoneOn (hp x) h1 (hp x).2) _)⟩
  have hψm : StrictMono ψ := by
    intro x y hxy
    rcases (hpm hxy.le).eq_or_lt with h | h
    · simp only [ψ, h]
      linarith
    · have a : (f (p x) - f 0) / D < (f (p y) - f 0) / D :=
        div_lt_div_of_pos_right (sub_lt_sub_right (hm (hp x) (hp y) h) _) hd
      have b : x - p x ≤ y - p y := hpr hxy.le
      simp only [ψ]
      linarith
  have hψc : Continuous ψ :=
    ((((hc.comp_continuous hpc hp).sub continuous_const).div_const _)).add
      (continuous_id.sub hpc)
  have hψs : Function.Surjective ψ := by
    refine hψc.surjective (Filter.tendsto_atTop_mono (f := fun x : ℝ => x - 1) (fun x => ?_)
      (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id))
      (Filter.tendsto_atBot_mono (f := fun x : ℝ => x + 1) (fun x => ?_)
      (Filter.tendsto_atBot_add_const_right _ _ Filter.tendsto_id))
    · have := (hfb x).1
      have := (hp x).2
      simp only [ψ]
      linarith
    · have := (hfb x).2
      have := (hp x).1
      simp only [ψ]
      linarith
  -- the steps of `ψ` are small
  set η := min (1 / 2) (ε / (8 * D)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨δ₀, hδ₀, hun⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (D * (η / 2)) (by positivity)
  refine ⟨min (η / 2) (δ₀ / 2), lt_min (by positivity) (by positivity),
    fun ℓ ℓ' hℓ hℓ' hs hs' hn => ?_⟩
  set δ := min (η / 2) (δ₀ / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hu : ∀ x, ψ (x + δ) ≤ ψ x + η := by
    intro x
    have hxy : x ≤ x + δ := by linarith
    have hpp : p (x + δ) - p x ≤ δ := by
      have := hpr hxy
      simp only at this
      linarith
    have hpq := hpm hxy
    have a : dist (f (p (x + δ))) (f (p x)) < D * (η / 2) :=
      hun _ (hp _) _ (hp _) (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hpq)]
        have := min_le_right (η / 2) (δ₀ / 2)
        linarith)
    rw [Real.dist_eq] at a
    have a' := (le_abs_self _).trans_lt a
    have b : (f (p (x + δ)) - f 0) / D ≤ (f (p x) - f 0) / D + η / 2 := by
      rw [← sub_le_iff_le_add', ← sub_div, div_le_iff₀ hd]
      linarith
    have c := min_le_left (η / 2) (δ₀ / 2)
    simp only [ψ]
    linarith
  have hnear := nearLaw_map hψm hψs ((min_le_left _ _).trans (by linarith)) hu hℓ hn
  have hsup : ∀ {μ : Meas ℝ ℝ}, (∀ v ∈ μ.support, 0 ≤ v ∧ v ≤ 1) →
      ∀ v ∈ (Meas.map ψ μ).support, 0 ≤ v ∧ v ≤ 1 := by
    classical
    intro μ hμ v hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hv)
    have hx' := hμ x hx
    rw [hψ1 x hx']
    have := hfb x
    rwa [show p x = x by simp only [p]; rw [min_eq_right hx'.2, max_eq_right hx'.1]] at this
  have key := abs_expect_sub_le_of_nearLaw (hℓ.map ψ) (hℓ'.map ψ) (hsup hs) (hsup hs') hη0.le
    (min_le_left _ _) hnear
  have hmean : ∀ {μ : Meas ℝ ℝ}, Meas.IsProb μ → (∀ v ∈ μ.support, 0 ≤ v ∧ v ≤ 1) →
      Meas.expect (Meas.map ψ μ) (fun x => x) = (Meas.expect μ f - f 0) / D := by
    intro μ hμ hμs
    rw [Meas.expect_map]
    have hmass : ∑ v ∈ μ.support, μ v = 1 := hμ.2
    calc μ.sum (fun v w => w * ψ v) = ∑ v ∈ μ.support, μ v * ((f v - f 0) / D) :=
          Finset.sum_congr rfl fun v hv => congrArg (μ v * ·) (hψ1 v (hμs v hv))
      _ = (∑ v ∈ μ.support, μ v * f v - (∑ v ∈ μ.support, μ v) * f 0) / D := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = (Meas.expect μ f - f 0) / D := by
          rw [hmass, one_mul]
          rfl
  rw [hmean hℓ hs, hmean hℓ' hs', ← sub_div, sub_sub_sub_cancel_right, abs_div,
    abs_of_pos hd, div_le_iff₀ hd] at key
  have hηε : η ≤ ε / (8 * D) := min_le_right _ _
  have : 4 * η * D ≤ ε / 2 := by
    calc 4 * η * D ≤ 4 * (ε / (8 * D)) * D := by gcongr
      _ = ε / 2 := by field_simp; norm_num
  linarith

end Near

section Form

/-- The rule `F (E f)` for one step.

* `f`: the inner function, whose mean is taken
* `F`: the outer function
* `ℓ`: the law of the next capability

The result is a number. -/
noncomputable def meanRule (f F : ℝ → ℝ) (ℓ : Meas ℝ ℝ) : ℝ := F (Meas.expect ℓ f)

/-- What the form of the first theorem asks of the two functions (`GACForm`).

* `f`: the inner function
* `F`: the outer function

The result is the conjunction of the six demands. -/
structure FormPair (f F : ℝ → ℝ) : Prop where
  /-- `f` is continuous between 0 and 1 -/
  fcont : ContinuousOn f (Icc 0 1)
  /-- `f` grows strictly there -/
  fmono : StrictMonoOn f (Icc 0 1)
  /-- `F` is continuous between `f 0` and `f 1` -/
  Fcont : ContinuousOn F (Icc (f 0) (f 1))
  /-- `F` grows strictly there -/
  Fmono : StrictMonoOn F (Icc (f 0) (f 1))
  /-- if the next capability is 0 for sure, so is the capability -/
  zero : F (f 0) = 0
  /-- if the next state is in the goal for sure, the capability is below 1 -/
  one : F (f 1) < 1

variable {f F : ℝ → ℝ}

/-- The mean of `f` lies between `f 0` and `f 1`, and it is `f 0` only if the number is 0 for sure.

* `f`, `F`, `H`: the two functions
* `ℓ`, `hℓ`, `hs`: a law on the numbers between 0 and 1

The result is the conjunction. -/
theorem FormPair.mean_mem (H : FormPair f F) {ℓ : Meas ℝ ℝ} (hℓ : Meas.IsProb ℓ)
    (hs : ∀ v ∈ ℓ.support, 0 ≤ v ∧ v ≤ 1) :
    Meas.expect ℓ f ∈ Icc (f 0) (f 1) ∧ (Meas.expect ℓ f = f 0 ↔ ∀ v ∈ ℓ.support, v = 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hw := (Meas.nonNeg_iff ℓ).1 hℓ.1
  have hmass : ∑ v ∈ ℓ.support, ℓ v = 1 := hℓ.2
  have e : ∀ c, Meas.expect ℓ f - c = ∑ v ∈ ℓ.support, ℓ v * (f v - c) := fun c => by
    calc Meas.expect ℓ f - c = ∑ v ∈ ℓ.support, ℓ v * f v - (∑ v ∈ ℓ.support, ℓ v) * c := by
          rw [hmass, one_mul]; rfl
      _ = _ := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun v _ => by ring
  have hn : ∀ v ∈ ℓ.support, 0 ≤ ℓ v * (f v - f 0) := fun v hv =>
    mul_nonneg (hw v) (sub_nonneg.2 (H.fmono.monotoneOn h0 (hs v hv) (hs v hv).1))
  refine ⟨⟨sub_nonneg.1 ((e _).symm ▸ Finset.sum_nonneg hn), sub_nonpos.1 ((e _).symm ▸
    Finset.sum_nonpos fun v hv => mul_nonpos_of_nonneg_of_nonpos (hw v)
      (sub_nonpos.2 (H.fmono.monotoneOn (hs v hv) h1 (hs v hv).2)))⟩, ?_⟩
  rw [← sub_eq_zero, e, Finset.sum_eq_zero_iff_of_nonneg hn]
  refine forall₂_congr fun v hv => ?_
  rw [mul_eq_zero_iff_left (Finsupp.mem_support_iff.1 hv), sub_eq_zero]
  exact H.fmono.injOn.eq_iff (hs v hv) h0

/-- Such a pair of functions gives a rule for one step.

* `f`, `F`, `H`: the two functions

The result is `StepRule`. -/
theorem FormPair.stepRule (H : FormPair f F) : StepRule (meanRule f F) := by
  intro ℓ hℓ hs
  obtain ⟨hm, h0⟩ := H.mean_mem hℓ hs
  have hl := left_mem_Icc.2 (hm.1.trans hm.2)
  have hr := right_mem_Icc.2 (hm.1.trans hm.2)
  refine ⟨H.zero ▸ H.Fmono.monotoneOn hl hm hm.1,
    (H.Fmono.monotoneOn hm hr hm.2).trans_lt H.one, ?_⟩
  have := H.Fmono.injOn.eq_iff hm hl
  rw [H.zero] at this
  exact this.trans h0

/-- A capability that is given by a rule for one step depends only on the law of the next
capability.

* `Φ`, `hΦ`: the rule for one step

The result is the axiom. -/
theorem StepRule.axiomC4a {Φ : Meas ℝ ℝ → ℝ} (hΦ : StepRule Φ) :
    AxiomC4a (recCap Φ) (roundDomain ℝ) :=
  fun _ _ _ hc hc' => (hΦ.gacStep hc).1.trans (hΦ.gacStep hc').1.symm

/-- The capability with the rule `F (E f)` rises if the chance of a better state grows at the cost
of a worse one, and it is continuous in the law.

* `f`, `F`, `H`: the two functions

The result is the axiom. -/
theorem FormPair.axiomC5a (H : FormPair f F) :
    AxiomC5a (recCap (meanRule f F)) (roundDomain ℝ) := by
  classical
  constructor
  · rintro ℓ ℓ' c c' hc hc' ⟨μ, p, x, y, hp, hxy, rfl, rfl⟩
    obtain ⟨rfl, hℓ, hs⟩ := H.stepRule.gacStep hc
    obtain ⟨rfl, hℓ', hs'⟩ := H.stepRule.gacStep hc'
    have hw := (Meas.nonNeg_iff _).1 hℓ.1
    have hw' := (Meas.nonNeg_iff _).1 hℓ'.1
    have hx : x ∈ Icc (0 : ℝ) 1 := hs x (Finsupp.mem_support_iff.2 (by
      have := hw' x
      simp only [Finsupp.add_apply, Finsupp.single_apply, hxy.ne', ite_false, add_zero] at this
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      linarith [this]))
    have hy : y ∈ Icc (0 : ℝ) 1 := hs' y (Finsupp.mem_support_iff.2 (by
      have := hw y
      simp only [Finsupp.add_apply, Finsupp.single_apply, hxy.ne, ite_false, add_zero] at this
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      linarith [this]))
    refine H.Fmono (H.mean_mem hℓ hs).1 (H.mean_mem hℓ' hs').1 ?_
    rw [Meas.expect_add, Meas.expect_add, Meas.expect_single', Meas.expect_single']
    exact add_lt_add_right (mul_lt_mul_of_pos_left (H.fmono hx hy hxy) hp) _
  · intro ℓ c hc ε hε
    obtain ⟨rfl, hℓ, hs⟩ := H.stepRule.gacStep hc
    obtain ⟨η, hη, hF⟩ := Metric.continuousOn_iff.1 H.Fcont _ (H.mean_mem hℓ hs).1 ε hε
    obtain ⟨δ, hδ, hf⟩ := mean_near H.fcont H.fmono hη
    refine ⟨δ, hδ, fun ℓ' c' hc' hn => ?_⟩
    obtain ⟨rfl, hℓ', hs'⟩ := H.stepRule.gacStep hc'
    exact hF _ (H.mean_mem hℓ' hs').1 (hf ℓ ℓ' hℓ hℓ' hs hs' hn)

/-- What two laws have in common does not matter for which one is better.

* `f`, `F`, `H`: the two functions

The result is the axiom. -/
theorem FormPair.axiomC6a (H : FormPair f F) :
    AxiomC6a (recCap (meanRule f F)) (roundDomain ℝ) := by
  intro μ₁ μ₂ p x x' c₁ c₂ c₁' c₂' _ h₁ h₂ h₁' h₂'
  obtain ⟨rfl, a₁, b₁⟩ := H.stepRule.gacStep h₁
  obtain ⟨rfl, a₂, b₂⟩ := H.stepRule.gacStep h₂
  obtain ⟨rfl, a₁', b₁'⟩ := H.stepRule.gacStep h₁'
  obtain ⟨rfl, a₂', b₂'⟩ := H.stepRule.gacStep h₂'
  simp only [meanRule]
  rw [H.Fmono.lt_iff_lt (H.mean_mem a₁ b₁).1 (H.mean_mem a₂ b₂).1,
    H.Fmono.lt_iff_lt (H.mean_mem a₁' b₁').1 (H.mean_mem a₂' b₂').1]
  simp only [Meas.expect_add, add_lt_add_iff_right]

/-- The mean over the law of a number is the mean over the points.

* `α`: the points (implicit)
* `d`: the law of the point
* `v`: the number for each point
* `φ`: the function of the number whose mean is taken
* `ψ`, `hφ`: the same function in terms of the points

The result is the equation. -/
theorem expect_valueLaw {α : Type} (d : FinDist ℝ α) (v ψ : α → ℝ) (φ : ℝ → ℝ)
    (hφ : ∀ a, d.Charges a → φ (v a) = ψ a) : Meas.expect (valueLaw d v) φ = d.expect ψ := by
  rw [valueLaw, FinDist.toFinsupp_map, Meas.expect_map, FinDist.expect_toFinsupp]
  exact FinDist.expect_congr _ _ _ fun p hp hp0 => hφ p.1 ⟨p.2, hp, hp0⟩

/-- **A capability that follows a rule for one step is the one that this rule gives.**

* `Φ`: the rule for one step (implicit)
* `C`: the capability (implicit)
* `H`: it is 1 in the goal, 0 at an end outside it, and follows the rule elsewhere

The result: the two agree on all models in rounds. -/
theorem agree_recCap {Φ : Meas ℝ ℝ → ℝ} {C : RoundGACObject ℝ}
    (H : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (π : St → FinDist ℝ Ar)
      (h : Fin n) (g : Γ) (s : St), Adm (roundDomain ℝ) M π → g ∈ M.goals h →
      C.val M π h g s = if M.target g s then 1 else if M.terminal s then 0 else
        Φ (valueLaw (M.stepLaw π (M.cond h g) s) (C.val M π h g))) :
    CapAgree C (recCap Φ) (roundDomain ℝ) := by
  intro n St Ar Ah Γ M π h g s hM hg
  suffices K : ∀ k s, M.rank s = k → C.val M π h g s = (recCap Φ).val M π h g s from K _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro s hk
  rw [H M π h g s hM hg]
  cases hta : M.target g s
  · cases hte : M.terminal s
    · rw [recCap_step hM hg hta hte]
      simp only [Bool.false_eq_true, ite_false]
      exact congrArg Φ (valueLaw_congr fun y hy => ih _ (hk ▸ RoundModel.stepLaw_rank_lt hM.1
        hM.2 (hM.1.cond_joint h g hg) hte hy) y rfl)
    · rw [recCap_terminal hta hte]
      simp
  · rw [recCap_target hta]
    simp

/-- A capability of the form of the first theorem is the one with the rule `F (E f)`.

* `C`, `H`: the capability, which has the form

The result: there are such functions. -/
theorem gacForm_agree {C : RoundGACObject ℝ} (H : GACForm C (roundDomain ℝ)) :
    ∃ f F : ℝ → ℝ, FormPair f F ∧ CapAgree C (recCap (meanRule f F)) (roundDomain ℝ) := by
  obtain ⟨f, F, h1, h2, h3, h4, h5, h6, H⟩ := H
  refine ⟨f, F, ⟨h1, h2, h3, h4, h5, h6⟩, agree_recCap fun M π h g s hM hg => ?_⟩
  rw [H M π h g s hM hg, meanRule, expect_valueLaw _ _ _ _ fun _ _ => rfl]

/-- **The first theorem on capability in both directions**: in rounds the axioms (C1a) to (C6a) hold
if and only if the capability is 1 in the goal, 0 at an end outside it, and `F (E f(C(s′)))`
elsewhere, for some continuous and strictly growing `f` and `F` with `F (f 0) = 0` and `F (f 1) <
1`. From left to right this is `firstTheoremGAC_uncond`.

* `C`: the capability

The result is the equivalence. -/
theorem roundCapability_form_iff (C : RoundGACObject ℝ) :
    (AxiomC1a C (roundDomain ℝ) ∧ AxiomC2a C (roundDomain ℝ) ∧ AxiomC3 C (roundDomain ℝ) ∧
      AxiomC4a C (roundDomain ℝ) ∧ AxiomC5a C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ)) ↔
    GACForm C (roundDomain ℝ) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact firstTheoremGAC_uncond C h1 h2 h3 h4 h5 h6
  · intro H
    obtain ⟨f, F, hp, ha⟩ := gacForm_agree H
    exact ⟨ha.axiomC1a (recCap_axiomC1a _), ha.axiomC2a hp.stepRule.axiomC2a,
      ha.axiomC3 hp.stepRule.axiomC3, ha.axiomC4a hp.stepRule.axiomC4a, ha.axiomC5a hp.axiomC5a,
      ha.axiomC6a hp.axiomC6a⟩

end Form

section Factors

variable {K : Type} [Field K] [LinearOrder K]

/-- **Axiom (CFs), a risk of failure costs a fixed factor**: if with the chance `1 − p` the next
state is one from which the goal is never reached, whatever happens else, the capability is
multiplied by a factor `χ(p)` that does not depend on what happens else. (CF) asks for `χ(p) = p`.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`: the capability
* `𝒟`: the domain, a class of models in rounds

The result is that proposition. -/
def AxiomCFs (C : RoundGACObject K) (𝒟 : RoundDomain K) : Prop :=
  ∃ χ : K → K, ∀ (ℓ : Meas K K) (p c c' : K), 0 ≤ p → p ≤ 1 → GACStep C 𝒟 ℓ c →
    GACStep C 𝒟 (p • ℓ + Finsupp.single 0 (1 - p)) c' → c' = χ p * c

/-- If a risk of failure costs a fixed factor, chances of success multiply within one step.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`: the capability (implicit)
* `𝒟`: the domain (implicit)
* `h`: `C` meets (CFs)

The result is the axiom (CM). -/
theorem AxiomCFs.axiomCM {C : RoundGACObject K} {𝒟 : RoundDomain K} (h : AxiomCFs C 𝒟) :
    AxiomCM C 𝒟 := by
  obtain ⟨χ, h⟩ := h
  intro p q a b c d hp0 hp1 _ _ ha hb hc hd
  have e1 : p • successLaw 1 + Finsupp.single 0 (1 - p) = (successLaw p : Meas K K) := by
    simp [successLaw]
  have e2 : p • successLaw q + Finsupp.single 0 (1 - p) = (successLaw (p * q) : Meas K K) := by
    rw [successLaw, successLaw, smul_add, Finsupp.smul_single, Finsupp.smul_single, add_assoc,
      ← Finsupp.single_add]
    congr 2
    simp only [smul_eq_mul]
    ring
  rw [h _ p d a hp0 hp1 hd (e1.symm ▸ ha), h _ p b c hp0 hp1 hb (e2.symm ▸ hc)]
  ring

/-- Whether a capability meets (CM) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (CM)

`C` meets (CM). -/
theorem CapAgree.axiomCM {C C' : RoundGACObject K} {𝒟 : RoundDomain K} (H : CapAgree C C' 𝒟)
    (h : AxiomCM C' 𝒟) : AxiomCM C 𝒟 :=
  fun p q a b c d h0 h1 h2 h3 ha hb hc hd => h p q a b c d h0 h1 h2 h3 (H.gacStep ha)
    (H.gacStep hb) (H.gacStep hc) (H.gacStep hd)

/-- Whether a capability meets (CFs) depends only on its values in the domain.

* `K`, `[Field K]`, `[LinearOrder K]`: the numbers, a field with a linear order
* `C`, `C'`: the two capabilities
* `𝒟`: the domain (implicit)
* `H`: they agree on the domain
* `h`: `C'` meets (CFs)

`C` meets (CFs). -/
theorem CapAgree.axiomCFs {C C' : RoundGACObject K} {𝒟 : RoundDomain K} (H : CapAgree C C' 𝒟)
    (h : AxiomCFs C' 𝒟) : AxiomCFs C 𝒟 := by
  obtain ⟨χ, h⟩ := h
  exact ⟨χ, fun ℓ p c c' h0 h1 hc hc' => h ℓ p c c' h0 h1 (H.gacStep hc) (H.gacStep hc')⟩

/-- **The capability `(E κ ^ τ) ^ σ`**, where `τ` is the number of rounds until the goal is reached.
For `σ = 1` it is the EMPO paper's capability with the factor `κ` per round.

* `κ`: the factor per round
* `σ`: the exponent

The result is a capability on the models in rounds. -/
noncomputable def powerCap (κ σ : ℝ) : RoundGACObject ℝ :=
  ⟨fun M π h g s => (paperC κ).val M π h g s ^ σ⟩

/-- The two functions `y ^ (1/σ)` and `(κ u) ^ σ` are as the form of the first theorem asks.

* `κ`, `h0`, `h1`: the factor per round, between 0 and 1
* `σ`, `hσ`: the exponent, a positive number

The result is `FormPair`. -/
theorem powerPair {κ σ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) (hσ : 0 < σ) :
    FormPair (fun y => y ^ (1 / σ)) fun u => (κ * u) ^ σ := by
  have hi : 0 < 1 / σ := by positivity
  have hm : ∀ {a : ℝ}, 0 < a → StrictMonoOn (fun y : ℝ => y ^ a) (Ici 0) := fun ha x hx y _ hxy =>
    Real.rpow_lt_rpow hx hxy ha
  refine ⟨(Real.continuous_rpow_const hi.le).continuousOn, (hm hi).mono Icc_subset_Ici_self,
    ((Real.continuous_rpow_const hσ.le).comp (continuous_const.mul continuous_id)).continuousOn,
    ?_, ?_, ?_⟩
  · simp only [Real.zero_rpow hi.ne']
    intro x hx y hy hxy
    exact hm hσ (mul_nonneg h0.le hx.1) (mul_nonneg h0.le hy.1) (mul_lt_mul_of_pos_left hxy h0)
  · simp only [Real.zero_rpow hi.ne', mul_zero, Real.zero_rpow hσ.ne']
  · simp only [Real.one_rpow, mul_one]
    exact Real.rpow_lt_one h0.le h1 hσ

/-- The capability `(E κ ^ τ) ^ σ` has the rule `(κ E C(s′) ^ (1/σ)) ^ σ` for one step.

* `κ`, `h0`: the factor per round, a positive number
* `σ`, `hσ`: the exponent, a positive number

The result: the two agree on all models in rounds. -/
theorem powerCap_agree {κ σ : ℝ} (h0 : 0 < κ) (hσ : 0 < σ) :
    CapAgree (powerCap κ σ) (recCap (meanRule (fun y => y ^ (1 / σ)) fun u => (κ * u) ^ σ))
      (roundDomain ℝ) := by
  refine agree_recCap fun M π h g s hM hg => ?_
  cases hta : M.target g s
  · cases hte : M.terminal s
    · simp only [Bool.false_eq_true, ite_false, meanRule]
      rw [expect_valueLaw _ _ ((paperC κ).val M π h g) _ fun a _ => ?_]
      · change (paperC κ).val M π h g s ^ σ = _
        rw [paperC_step hM hg hte hta]
      · change ((paperC κ).val M π h g a ^ σ) ^ (1 / σ) = _
        rw [← Real.rpow_mul (paperC_nonneg hM hg h0.le a), mul_one_div_cancel hσ.ne',
          Real.rpow_one]
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      change (paperC κ).val M π h g s ^ σ = _
      rw [paperC_terminal hte hta, Real.zero_rpow hσ.ne']
  · simp only [ite_true]
    change (paperC κ).val M π h g s ^ σ = _
    rw [paperC_target hM hg hta, Real.one_rpow]

/-- What a step of this capability looks like.

* `κ`, `h0`, `h1`: the factor per round, between 0 and 1
* `σ`, `hσ`: the exponent, a positive number
* `ℓ`, `c`, `hc`: the law of the next capability and the capability, in some model

The result is the formula, and that `ℓ` is a law on the numbers between 0 and 1. -/
theorem powerCap_gacStep {κ σ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) (hσ : 0 < σ) {ℓ : Meas ℝ ℝ} {c : ℝ}
    (hc : GACStep (powerCap κ σ) (roundDomain ℝ) ℓ c) :
    c = (κ * Meas.expect ℓ fun y => y ^ (1 / σ)) ^ σ ∧ Meas.IsProb ℓ ∧
      ∀ v ∈ ℓ.support, 0 ≤ v ∧ v ≤ 1 :=
  (powerPair h0 h1 hσ).stepRule.gacStep (CapAgree.gacStep (powerCap_agree h0 hσ) hc)

/-- With this capability a risk of failure costs the factor `p ^ σ`.

* `κ`, `h0`, `h1`: the factor per round, between 0 and 1
* `σ`, `hσ`: the exponent, a positive number

The result is the axiom. -/
theorem powerCap_axiomCFs {κ σ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) (hσ : 0 < σ) :
    AxiomCFs (powerCap κ σ) (roundDomain ℝ) := by
  refine ⟨fun p => p ^ σ, fun ℓ p c c' hp0 _ hc hc' => ?_⟩
  obtain ⟨rfl, hℓ, hs⟩ := powerCap_gacStep h0 h1 hσ hc
  obtain ⟨rfl, -, -⟩ := powerCap_gacStep h0 h1 hσ hc'
  have hn : 0 ≤ Meas.expect ℓ fun y => y ^ (1 / σ) :=
    Finset.sum_nonneg fun v hv => mul_nonneg ((Meas.nonNeg_iff ℓ).1 hℓ.1 v)
      (Real.rpow_nonneg (hs v hv).1 _)
  have e : Meas.expect (p • ℓ) (fun y => y ^ (1 / σ)) =
      p * Meas.expect ℓ fun y => y ^ (1 / σ) := by
    unfold Meas.expect
    simp only [smul_eq_mul]
    rw [Finsupp.sum_smul_index fun _ => zero_mul _, Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun v _ => mul_assoc _ _ _
  rw [Meas.expect_add, Meas.expect_single', Real.zero_rpow (one_div_pos.2 hσ).ne', mul_zero,
    add_zero, e, ← mul_assoc, mul_comm κ p, mul_assoc,
    Real.mul_rpow hp0 (mul_nonneg h0.le hn)]

/-- With this capability a sure step costs the factor `κ ^ σ`.

* `κ`, `h0`, `h1`: the factor per round, between 0 and 1
* `σ`, `hσ`: the exponent, a positive number

The result is the axiom. -/
theorem powerCap_axiomCDs {κ σ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) (hσ : 0 < σ) :
    AxiomCDs (powerCap κ σ) (roundDomain ℝ) := by
  refine ⟨κ ^ σ, fun x c hc => ?_⟩
  obtain ⟨rfl, -, hs⟩ := powerCap_gacStep h0 h1 hσ hc
  have hx := (hs x (Finsupp.mem_support_iff.2 (by simp))).1
  rw [Meas.expect_single', one_mul, Real.mul_rpow h0.le (Real.rpow_nonneg hx _),
    ← Real.rpow_mul hx, one_div_mul_cancel hσ.ne', Real.rpow_one]

/-- The mean of a function if the number is 1 with the chance `u` and else 0.

* `f`: the function
* `u`: the chance

The result is the equation. -/
theorem expect_successLaw (f : ℝ → ℝ) (u : ℝ) :
    Meas.expect (successLaw u) f = f 0 + u * (f 1 - f 0) := by
  rw [successLaw, Meas.expect_add, Meas.expect_single', Meas.expect_single']
  ring

/-- With (CM) the outer function is a power: if the mean of `f` lies at the share `u` of the way
from `f 0` to `f 1`, the capability is `γ u ^ σ`, where `γ` is the capability one sure step before
the goal.

* `C`, `hF`: the capability, which has the form of the first theorem
* `hM`: it meets (CM)

The result: there are such functions and such an exponent. -/
theorem roundFactors_curve {C : RoundGACObject ℝ} (hF : GACForm C (roundDomain ℝ))
    (hM : AxiomCM C (roundDomain ℝ)) : ∃ (f F : ℝ → ℝ) (σ : ℝ), FormPair f F ∧
      CapAgree C (recCap (meanRule f F)) (roundDomain ℝ) ∧ 0 < σ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, F (f 0 + u * (f 1 - f 0)) = gacGap C * u ^ σ := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := (roundCapability_form_iff C).2 hF
  obtain ⟨f, F, hP, hag⟩ := gacForm_agree hF
  obtain ⟨g0, gpos, -, gmono, gcont, -, gstep⟩ := LemmaV1 h2 h3 h5
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcurve : ∀ u ∈ Icc (0 : ℝ) 1, gacCurve C u = F (f 0 + u * (f 1 - f 0)) := fun u hu => by
    rw [(hP.stepRule.gacStep (CapAgree.gacStep hag (gstep u hu))).1, meanRule, expect_successLaw]
  obtain ⟨σ, hσ, hG⟩ := LevelCEndPow.pow_of_mul (G := fun u => gacCurve C u / gacGap C)
    (gcont.div_const _) (fun x hx y hy hxy => div_lt_div_of_pos_right (gmono hx hy hxy) gpos)
    (by simp [g0]) (div_self gpos.ne') (fun v hv u hu => by
      have := hM v u _ _ _ _ hv.1 hv.2 hu.1 hu.2 (gstep v hv) (gstep u hu)
        (gstep (v * u) ⟨mul_nonneg hv.1 hu.1, (mul_le_mul_of_nonneg_right hv.2 hu.1).trans
          (by rw [one_mul]; exact hu.2)⟩) (gstep 1 h1)
      change gacCurve C (v * u) / gacGap C = gacCurve C v / gacGap C * (gacCurve C u / gacGap C)
      rw [div_mul_div_comm, ← this, show gacCurve C 1 = gacGap C from rfl,
        mul_div_mul_right _ _ gpos.ne'])
  exact ⟨f, F, σ, hP, hag, hσ, fun u hu => by
    rw [← hcurve u hu, ← hG u hu, mul_div_cancel₀ _ gpos.ne']⟩

/-- The value `f x` lies at some share of the way from `f 0` to `f 1`.

* `f`, `F`, `H`: the two functions
* `x`, `hx`: a number between 0 and 1

The result: there is such a share. -/
theorem FormPair.share {f F : ℝ → ℝ} (H : FormPair f F) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ u ∈ Icc (0 : ℝ) 1, f x = f 0 + u * (f 1 - f 0) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hd : 0 < f 1 - f 0 := sub_pos.2 (H.fmono h0 h1 zero_lt_one)
  exact ⟨(f x - f 0) / (f 1 - f 0),
    ⟨div_nonneg (sub_nonneg.2 (H.fmono.monotoneOn h0 hx hx.1)) hd.le,
      (div_le_one hd).2 (sub_le_sub_right (H.fmono.monotoneOn hx h1 hx.2) _)⟩,
    by rw [div_mul_cancel₀ _ hd.ne']; ring⟩

/-- **With (CM), the timing of risk (CR) and consistent delay (CD) say that a sure step costs a
fixed factor.** A state with the capability `x` one risky step before the goal is compared with the
same risk before a sure step.

* `C`, `hF`: the capability, which has the form of the first theorem
* `hM`, `hR`, `hD`: it meets (CM), (CR) and (CD)

The result is the axiom (CDs). -/
theorem roundFactors_sureStep {C : RoundGACObject ℝ} (hF : GACForm C (roundDomain ℝ))
    (hM : AxiomCM C (roundDomain ℝ)) (hR : AxiomCR C (roundDomain ℝ))
    (hD : AxiomCD C (roundDomain ℝ)) : AxiomCDs C (roundDomain ℝ) := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := (roundCapability_form_iff C).2 hF
  obtain ⟨f, F, σ, hP, hag, hσ, hpow⟩ := roundFactors_curve hF hM
  obtain ⟨-, gpos, -, -, -, -, gstep⟩ := LemmaV1 h2 h3 h5
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hval : ∀ {ℓ : Meas ℝ ℝ} {c : ℝ}, GACStep C (roundDomain ℝ) ℓ c →
      c = F (Meas.expect ℓ f) ∧ Meas.IsProb ℓ ∧ ∀ v ∈ ℓ.support, 0 ≤ v ∧ v ≤ 1 := fun hc =>
    hP.stepRule.gacStep (CapAgree.gacStep hag hc)
  have e1 : (Finsupp.single 1 1 : Meas ℝ ℝ) = successLaw 1 := by simp [successLaw]
  have hγ : gacGap C ∈ gacValues C := Or.inl ⟨gpos.le, le_rfl⟩
  have hreal : ∀ {x p : ℝ}, x ∈ gacValues C → p ∈ Icc (0 : ℝ) 1 → ∃ c, GACStep C (roundDomain ℝ)
      (Finsupp.single x p + Finsupp.single 0 (1 - p)) c := fun {x p} hx hp =>
    LemmaV2 h2 h3 h4 h5 ⟨add_nonneg (Finsupp.single_nonneg.2 hp.1)
        (Finsupp.single_nonneg.2 (sub_nonneg.2 hp.2)), by
      rw [Meas.mass_add', Meas.mass_single', Meas.mass_single']; ring⟩ (fun v hv => by
      classical
      rcases Finset.mem_union.1 (Finsupp.support_add hv) with hv | hv
      · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hv)]
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hv)]
        exact zero_mem_gacValues h2 h3 h5)
  have hs : ∀ {x : ℝ}, (Finsupp.single x 1 + Finsupp.single 0 (1 - 1) : Meas ℝ ℝ) =
      Finsupp.single x 1 := fun {x} => by simp
  -- the state one step before the goal
  obtain ⟨w, hw, hfw⟩ := hP.share (gacValues_bounds h3 hγ)
  obtain ⟨b, hb⟩ := hreal hγ h1
  rw [hs] at hb
  have hww : w ^ σ = gacGap C := by
    have a := (hval hb).1
    rw [hD _ _ (e1 ▸ gstep 1 h1) hb, Meas.expect_single', one_mul, hfw, hpow w hw] at a
    exact (mul_left_cancel₀ gpos.ne' a).symm
  refine ⟨gacGap C, fun x c hc => ?_⟩
  have hx := (hval hc).2.2 x (Finsupp.mem_support_iff.2 (by simp))
  have hcf := (hval hc).1
  rw [Meas.expect_single', one_mul] at hcf
  obtain ⟨u, hu, hfu⟩ := hP.share hx
  rw [hcf, hfu, hpow u hu]
  -- which numbers occur as capabilities
  have hxv : x = 1 ∨ x ∈ Icc 0 (gacGap C) := by
    obtain ⟨n, St, Ar, Ah, Γ, M, π, h, g, s, hM, hg, hta, hte, hl, -⟩ := hc
    have hxs : x ∈ (valueLaw (M.stepLaw π (M.cond h g) s) (C.val M π h g)).support := by
      rw [hl]
      exact Finsupp.mem_support_iff.2 (by simp)
    obtain ⟨y, -, rfl⟩ := FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hxs)
    cases hya : M.target g y
    · cases hye : M.terminal y
      · obtain ⟨hc, hℓ, hs⟩ := hval ⟨_, _, _, _, _, M, π, h, g, y, hM, hg, hya, hye, rfl, rfl⟩
        obtain ⟨hm, -⟩ := hP.mean_mem hℓ hs
        refine Or.inr ⟨hx.1, ?_⟩
        have := hP.Fmono.monotoneOn hm (right_mem_Icc.2 (hm.1.trans hm.2)) hm.2
        have e := hpow 1 h1
        rw [one_mul, add_sub_cancel, Real.one_rpow, mul_one] at e
        rwa [hc, ← e]
      · rw [hag M π h g y hM hg, recCap_terminal hya hye]
        exact Or.inr ⟨le_rfl, gpos.le⟩
    · rw [hag M π h g y hM hg, recCap_target hya]
      exact Or.inl rfl
  refine congrArg _ ?_
  rcases hxv with rfl | hxv
  · have : u = 1 := by
      have hd : 0 < f 1 - f 0 := sub_pos.2 (hP.fmono h0 h1 zero_lt_one)
      have : u * (f 1 - f 0) = 1 * (f 1 - f 0) := by linarith
      exact mul_right_cancel₀ hd.ne' this
    rw [this, Real.one_rpow]
  · -- `x` is the value of a risk before the goal
    set p := (x / gacGap C) ^ (1 / σ) with hp
    have hxg0 : 0 ≤ x / gacGap C := div_nonneg hxv.1 gpos.le
    have hp01 : p ∈ Icc (0 : ℝ) 1 := ⟨Real.rpow_nonneg hxg0 _,
      Real.rpow_le_one hxg0 ((div_le_one gpos).2 hxv.2) (one_div_pos.2 hσ).le⟩
    have hpσ : p ^ σ = x / gacGap C := by
      rw [hp, ← Real.rpow_mul hxg0, one_div_mul_cancel hσ.ne', Real.rpow_one]
    have hy : GACStep C (roundDomain ℝ) (Finsupp.single 1 p + Finsupp.single 0 (1 - p)) x := by
      have a := gstep p hp01
      rw [(hval a).1, expect_successLaw, hpow p hp01, hpσ, mul_div_cancel₀ _ gpos.ne'] at a
      exact a
    obtain ⟨c', hc'⟩ := hreal hγ hp01
    have key := hR 1 p x (gacGap C) c c' hp01.1 hp01.2 hy hc (e1 ▸ gstep 1 h1) hc'
    have hpw : p * w ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hp01.1 hw.1,
      (mul_le_mul_of_nonneg_right hp01.2 hw.1).trans (by rw [one_mul]; exact hw.2)⟩
    have hmean : Meas.expect (Finsupp.single (gacGap C) p + Finsupp.single 0 (1 - p) : Meas ℝ ℝ) f
        = f 0 + p * w * (f 1 - f 0) := by
      rw [Meas.expect_add, Meas.expect_single', Meas.expect_single', hfw]
      ring
    rw [hcf, hfu, hpow u hu, (hval hc').1, hmean, hpow _ hpw,
      Real.mul_rpow hp01.1 hw.1, hpσ, hww, div_mul_cancel₀ _ gpos.ne'] at key
    exact mul_left_cancel₀ gpos.ne' key

/-- With (CM) and (CDs) the capability is `(E κ ^ τ) ^ σ`.

* `C`, `hF`: the capability, which has the form of the first theorem
* `hM`, `hS`: it meets (CM) and (CDs)

The result: there are such numbers `κ` and `σ`. -/
theorem roundFactors_power {C : RoundGACObject ℝ} (hF : GACForm C (roundDomain ℝ))
    (hM : AxiomCM C (roundDomain ℝ)) (hS : AxiomCDs C (roundDomain ℝ)) :
    ∃ κ σ : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < σ ∧ CapAgree C (powerCap κ σ) (roundDomain ℝ) := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := (roundCapability_form_iff C).2 hF
  obtain ⟨f, F, σ, hP, hag, hσ, hpow⟩ := roundFactors_curve hF hM
  obtain ⟨-, gpos, glt, -, -, -, gstep⟩ := LemmaV1 h2 h3 h5
  set γ := gacGap C with hγ
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hval : ∀ {ℓ : Meas ℝ ℝ} {c : ℝ}, GACStep C (roundDomain ℝ) ℓ c →
      c = F (Meas.expect ℓ f) ∧ Meas.IsProb ℓ ∧ ∀ v ∈ ℓ.support, 0 ≤ v ∧ v ≤ 1 := fun hc =>
    hP.stepRule.gacStep (CapAgree.gacStep hag hc)
  have hsure : ∀ x ∈ gacValues C, f x = f 0 + x ^ (1 / σ) * (f 1 - f 0) := by
    intro x hx
    have hx01 := gacValues_bounds h3 hx
    obtain ⟨φ, hφ⟩ := hS
    have e1 : (Finsupp.single 1 1 : Meas ℝ ℝ) = successLaw 1 := by simp [successLaw]
    have hγφ : γ = φ := by
      have := hφ 1 _ (e1 ▸ gstep 1 h1)
      rwa [mul_one] at this
    obtain ⟨c, hc⟩ := LemmaV2 h2 h3 h4 h5 (ℓ := Finsupp.single x 1)
      ⟨Finsupp.single_nonneg.2 zero_le_one, Meas.mass_single' x 1⟩ (fun v hv => by
        rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hv)])
    have hc1 := (hval hc).1
    rw [Meas.expect_single', one_mul, hφ x c hc, ← hγφ] at hc1
    obtain ⟨u, hu01, hfu⟩ := hP.share hx01
    rw [hfu, hpow u hu01] at hc1
    have hux : x = u ^ σ := mul_left_cancel₀ gpos.ne' hc1
    rw [hfu, hux, ← Real.rpow_mul hu01.1, mul_one_div_cancel hσ.ne', Real.rpow_one]
  have hκ0 : 0 < γ ^ (1 / σ) := Real.rpow_pos_of_pos gpos _
  have hκ1 : γ ^ (1 / σ) < 1 := Real.rpow_lt_one gpos.le glt (one_div_pos.2 hσ)
  have hκ : (γ ^ (1 / σ)) ^ σ = γ := by
    rw [← Real.rpow_mul gpos.le, one_div_mul_cancel hσ.ne', Real.rpow_one]
  have hpair := powerPair hκ0 hκ1 hσ
  refine ⟨γ ^ (1 / σ), σ, hκ0, hκ1, hσ, fun M π h g s hM hg => ?_⟩
  refine Eq.trans ?_ (powerCap_agree hκ0 hσ M π h g s hM hg).symm
  revert s
  refine fun s => agree_recCap (fun M π h g s hM hg => ?_) M π h g s hM hg
  have hmem : ∀ y, C.val M π h g y ∈ gacValues C := by
    intro y
    cases hta : M.target g y
    · cases hte : M.terminal y
      · obtain ⟨hc, hℓ, hs⟩ := hval ⟨_, _, _, _, _, M, π, h, g, y, hM, hg, hta, hte, rfl, rfl⟩
        have hm := (hP.mean_mem hℓ hs).1
        have hl := left_mem_Icc.2 (hm.1.trans hm.2)
        have hr := right_mem_Icc.2 (hm.1.trans hm.2)
        refine Or.inl ⟨?_, ?_⟩
        · rw [hc, ← hP.zero]
          exact hP.Fmono.monotoneOn hl hm hm.1
        · have := hP.Fmono.monotoneOn hm hr hm.2
          have e := hpow 1 h1
          rw [one_mul, add_sub_cancel, Real.one_rpow, mul_one] at e
          rwa [hc, ← hγ, ← e]
      · rw [hag M π h g y hM hg, recCap_terminal hta hte]
        exact zero_mem_gacValues h2 h3 h5
    · rw [hag M π h g y hM hg, recCap_target hta]
      exact one_mem_gacValues
  cases hta : M.target g s
  · cases hte : M.terminal s
    · obtain ⟨hc, hℓ, hs⟩ := hval ⟨_, _, _, _, _, M, π, h, g, s, hM, hg, hta, hte, rfl, rfl⟩
      simp only [Bool.false_eq_true, ite_false]
      set ℓ := valueLaw (M.stepLaw π (M.cond h g) s) (C.val M π h g) with hℓdef
      set u := Meas.expect ℓ fun y => y ^ (1 / σ) with hu
      have hu01 : u ∈ Icc (0 : ℝ) 1 := by
        have := (hpair.mean_mem hℓ hs).1
        simpa only [Real.zero_rpow (one_div_pos.2 hσ).ne', Real.one_rpow] using this
      have hmass : ∑ v ∈ ℓ.support, ℓ v = 1 := hℓ.2
      have hmean : Meas.expect ℓ f = f 0 + u * (f 1 - f 0) := by
        calc Meas.expect ℓ f = ∑ v ∈ ℓ.support, ℓ v * (f 0 + v ^ (1 / σ) * (f 1 - f 0)) :=
              Finset.sum_congr rfl fun v hv => by
                obtain ⟨y, -, rfl⟩ :=
                  FinDist.charges_map_iff.1 (FinDist.charges_of_mem_support hv)
                exact congrArg (ℓ _ * ·) (hsure _ (hmem y))
          _ = (∑ v ∈ ℓ.support, ℓ v) * f 0 + (∑ v ∈ ℓ.support, ℓ v * v ^ (1 / σ)) *
                (f 1 - f 0) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun v _ => by ring
          _ = f 0 + u * (f 1 - f 0) := by
              rw [hmass, one_mul]
              rfl
      rw [hc, hmean, hpow u hu01, meanRule, Real.mul_rpow hκ0.le hu01.1, hκ]
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      rw [hag M π h g s hM hg, recCap_terminal hta hte]
  · simp only [ite_true]
    rw [hag M π h g s hM hg, recCap_target hta]

/-- **Chances that multiply in place of failure scaling**: (C1a) to (C6a), (CM) and (CDs) hold if
and only if the capability is `(E κ ^ τ) ^ σ` for some `κ` between 0 and 1 and some `σ > 0`.

* `C`: the capability

The result is the equivalence. -/
theorem roundCapability_factors_iff (C : RoundGACObject ℝ) :
    (AxiomC1a C (roundDomain ℝ) ∧ AxiomC2a C (roundDomain ℝ) ∧ AxiomC3 C (roundDomain ℝ) ∧
      AxiomC4a C (roundDomain ℝ) ∧ AxiomC5a C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧
      AxiomCM C (roundDomain ℝ) ∧ AxiomCDs C (roundDomain ℝ)) ↔
    ∃ κ σ : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < σ ∧ CapAgree C (powerCap κ σ) (roundDomain ℝ) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, hM, hS⟩
    exact roundFactors_power (firstTheoremGAC_uncond C h1 h2 h3 h4 h5 h6) hM hS
  · rintro ⟨κ, σ, h0, h1, hσ, ha⟩
    have hp := powerPair h0 h1 hσ
    have hb : CapAgree (powerCap κ σ) _ (roundDomain ℝ) := powerCap_agree h0 hσ
    exact ⟨ha.axiomC1a (CapAgree.axiomC1a hb (recCap_axiomC1a _)),
      ha.axiomC2a (CapAgree.axiomC2a hb hp.stepRule.axiomC2a),
      ha.axiomC3 (CapAgree.axiomC3 hb hp.stepRule.axiomC3),
      ha.axiomC4a (CapAgree.axiomC4a hb hp.stepRule.axiomC4a),
      ha.axiomC5a (CapAgree.axiomC5a hb hp.axiomC5a),
      ha.axiomC6a (CapAgree.axiomC6a hb hp.axiomC6a),
      ha.axiomCM (powerCap_axiomCFs h0 h1 hσ).axiomCM,
      ha.axiomCDs (powerCap_axiomCDs h0 h1 hσ)⟩

/-- With this capability the second round of delay costs the same factor as the first.

* `κ`, `h0`, `h1`: the factor per round, between 0 and 1
* `σ`, `hσ`: the exponent, a positive number

The result is the axiom. -/
theorem powerCap_axiomCD {κ σ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) (hσ : 0 < σ) :
    AxiomCD (powerCap κ σ) (roundDomain ℝ) := by
  obtain ⟨φ, hφ⟩ := powerCap_axiomCDs h0 h1 hσ
  intro a b ha hb
  have e := hφ _ _ ha
  rw [mul_one] at e
  rw [hφ _ _ hb, ← e]

/-- With this capability it makes no difference whether a risk comes before or after a sure step.

* `κ`, `h0`, `h1`: the factor per round, between 0 and 1
* `σ`, `hσ`: the exponent, a positive number

The result is the axiom. -/
theorem powerCap_axiomCR {κ σ : ℝ} (h0 : 0 < κ) (h1 : κ < 1) (hσ : 0 < σ) :
    AxiomCR (powerCap κ σ) (roundDomain ℝ) := by
  obtain ⟨φ, hφ⟩ := powerCap_axiomCDs h0 h1 hσ
  intro x p y z c c' hp0 hp1 hy hc hz hc'
  have hz0 := (powerCap_gacStep h0 h1 hσ hz).2.2 x (Finsupp.mem_support_iff.2 (by simp))
  have hi : (0 : ℝ) ^ (1 / σ) = 0 := Real.zero_rpow (one_div_pos.2 hσ).ne'
  have mix : ∀ {v d : ℝ}, 0 ≤ v → GACStep (powerCap κ σ) (roundDomain ℝ)
      (Finsupp.single v p + Finsupp.single 0 (1 - p)) d → d = p ^ σ * (κ ^ σ * v) := by
    intro v d hv hd
    rw [(powerCap_gacStep h0 h1 hσ hd).1, Meas.expect_add, Meas.expect_single',
      Meas.expect_single', hi, mul_zero, add_zero, ← mul_assoc, mul_comm κ p, mul_assoc,
      Real.mul_rpow hp0 (mul_nonneg h0.le (Real.rpow_nonneg hv _)),
      Real.mul_rpow h0.le (Real.rpow_nonneg hv _), ← Real.rpow_mul hv,
      one_div_mul_cancel hσ.ne', Real.rpow_one]
  have sure : ∀ {v d : ℝ}, GACStep (powerCap κ σ) (roundDomain ℝ) (Finsupp.single v 1) d →
      d = κ ^ σ * v := by
    intro v d hd
    obtain ⟨rfl, -, hs⟩ := powerCap_gacStep h0 h1 hσ hd
    have hv := (hs v (Finsupp.mem_support_iff.2 (by simp))).1
    rw [Meas.expect_single', one_mul, Real.mul_rpow h0.le (Real.rpow_nonneg hv _),
      ← Real.rpow_mul hv, one_div_mul_cancel hσ.ne', Real.rpow_one]
  have hz1 := sure hz
  have hzn : 0 ≤ z := by
    rw [hz1]
    exact mul_nonneg (Real.rpow_nonneg h0.le _) hz0.1
  rw [sure hc, mix hz0.1 hy, mix hzn hc', hz1]
  ring

/-- **The same with the timing of risk (CR) and consistent delay (CD) in place of (CDs).**

* `C`: the capability

The result is the equivalence. -/
theorem roundCapability_factors_iff_delays (C : RoundGACObject ℝ) :
    (AxiomC1a C (roundDomain ℝ) ∧ AxiomC2a C (roundDomain ℝ) ∧ AxiomC3 C (roundDomain ℝ) ∧
      AxiomC4a C (roundDomain ℝ) ∧ AxiomC5a C (roundDomain ℝ) ∧ AxiomC6a C (roundDomain ℝ) ∧
      AxiomCM C (roundDomain ℝ) ∧ AxiomCR C (roundDomain ℝ) ∧ AxiomCD C (roundDomain ℝ)) ↔
    ∃ κ σ : ℝ, 0 < κ ∧ κ < 1 ∧ 0 < σ ∧ CapAgree C (powerCap κ σ) (roundDomain ℝ) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, hM, hR, hD⟩
    have hF := firstTheoremGAC_uncond C h1 h2 h3 h4 h5 h6
    exact roundFactors_power hF hM (roundFactors_sureStep hF hM hR hD)
  · intro H
    obtain ⟨h1, h2, h3, h4, h5, h6, hM, -⟩ := (roundCapability_factors_iff C).2 H
    obtain ⟨κ, σ, h0, hκ, hσ, ha⟩ := H
    exact ⟨h1, h2, h3, h4, h5, h6, hM, ha.axiomCR (powerCap_axiomCR h0 hκ hσ),
      ha.axiomCD (powerCap_axiomCD h0 hκ hσ)⟩

/-- **One level up the exponent makes no difference**: the power `ζ` of this capability is the power
`σ ζ` of the capability `E κ ^ τ`.

* `κ`, `h0`: the factor per round, a positive number
* `σ`: the exponent (implicit)
* `ζ`: the power that is taken
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions of the robot and of the
  humans, and the goals of the model
* `M`, `π`, `hM`: the model and the robot's policy, an admissible pair
* `h`, `g`, `hg`: the human and one of their goals
* `s`: the state

The result is the equation. -/
theorem powerCap_rpow {κ σ : ℝ} (h0 : 0 < κ) (ζ : ℝ) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} (hM : Adm (roundDomain ℝ) M π)
    {h : Fin n} {g : Γ} (hg : g ∈ M.goals h) (s : St) :
    (powerCap κ σ).val M π h g s ^ ζ = (paperC κ).val M π h g s ^ (σ * ζ) :=
  (Real.rpow_mul (paperC_nonneg hM hg h0.le s) σ ζ).symm

end Factors

end SafeAgents
