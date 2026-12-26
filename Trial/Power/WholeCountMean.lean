import Trial.Power.WholeCountExcept
import Trial.Power.WholeCountShape

/-!
# Trial: the rival count that averages over a random wait

The axioms (V4) of the note's count read a random wait through a capability: laws of the wait that
count alike may be exchanged (`AxiomV4Subst`). The rival axiom `AxiomV4Mean` reads it as a chance
event: given that the waypoint is reached, the count is averaged over the length of the wait.

* `meanRead ζ ω μ = q^(ζ−1) ∫ e^(−ζ ω d) dμ(d)`, with `q` the mass of `μ`, and `meanCount`, the
  count `V(s) = 1 + ∑ v^(1−ζ) meanRead ζ ω μ V(s′)`.
* `countAxiomsMean_iff`: the other eleven axioms with `AxiomV4Mean` in place of `AxiomV4Subst` hold
  exactly for the counts `meanCount ζ ω p₀` with `ζ > 0` and `ω ≥ 0`.
* `capRead_eq_meanRead_iff`: the two readings are the same function exactly if `ζ = 1` or `ω = 0`.
* `countAxioms_mean_iff`: the twelve axioms and `AxiomV4Mean` hold together exactly for the note's
  counts with `ζ = 1` or `ω_H = 0`.

On sure waits the two versions are the same; they differ only where a wait is random.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeCount

/-- **The mean over the wait** (for review): what a waypoint counts, if the count is averaged over
the length of the wait.

* `ζ`: the exponent
* `ω`: the discount rate
* `μ`: the law of the wait

The result is `q^(ζ−1) ∫ e^(−ζ ω d) dμ(d)`, with `q` the mass of `μ`, the probability of reaching
the waypoint. -/
noncomputable def meanRead (ζ ω : ℝ) (μ : Meas ℝ ℝ) : ℝ :=
  Meas.mass μ ^ (ζ - 1) * Meas.expect μ fun d => expFactor ω d ^ ζ

namespace WholeCount

/-- the law of a wait with mass 0 is 0.

* `μ`: the law (implicit)
* `h`: it is the law of a wait
* `h0`: its mass is 0

The result is `μ = 0`. -/
theorem eq_zero_of_mass {μ : Meas ℝ ℝ} (h : IsWaitLaw μ) (h0 : Meas.mass μ = 0) : μ = 0 := by
  have hn := (Meas.nonNeg_iff μ).1 h.sub.1
  ext d
  by_cases hd : d ∈ μ.support
  · exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hn x).1 h0 d hd
  · simpa using hd

/-- the mean over a sure wait.

* `ζ`, `ω`: as in `meanRead`
* `p`: the probability of reaching the waypoint
* `d`: the wait
* `hp`: `0 ≤ p`
* `hζ`: `0 < ζ`

The result is `p^ζ e^(−ω d)^ζ`, as for the capability. -/
theorem meanRead_sure {ζ : ℝ} (hζ : 0 < ζ) (ω : ℝ) {p : ℝ} (hp : 0 ≤ p) (d : ℝ) :
    meanRead ζ ω (p • Meas.pure d) = p ^ ζ * expFactor ω d ^ ζ := by
  rw [meanRead, mass_smul, Meas.mass_pure, mul_one, Meas.expect_smul, Meas.expect_pure,
    smul_eq_mul, ← mul_assoc]
  rcases hp.eq_or_lt with rfl | hp
  · rw [mul_zero, Real.zero_rpow hζ.ne']
  · rw [← Real.rpow_add_one hp.ne', sub_add_cancel]

/-- the mean reading is the mean of the readings of the sure waits.

* `ζ`, `ω`: as in `meanRead`
* `hζ`: `0 < ζ`
* `μ`: the law of a wait (implicit)
* `h`: it is one

The result is `q · meanRead ζ ω μ = ∑ d, μ(d) meanRead ζ ω (q • δ_d)`, with `q` the mass of `μ`. -/
theorem mass_mul_meanRead {ζ : ℝ} (hζ : 0 < ζ) (ω : ℝ) {μ : Meas ℝ ℝ} (h : IsWaitLaw μ) :
    Meas.mass μ * meanRead ζ ω μ =
      Meas.expect μ fun d => meanRead ζ ω (Meas.mass μ • Meas.pure d) := by
  have hq : 0 ≤ Meas.mass μ := Finset.sum_nonneg fun x _ => (Meas.nonNeg_iff μ).1 h.sub.1 x
  rw [Meas.expect_congr fun d _ => meanRead_sure hζ ω hq d, expect_mul_left, meanRead, ← mul_assoc]
  rcases hq.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul, Real.zero_rpow hζ.ne']
  · rw [mul_comm (Meas.mass μ), ← Real.rpow_add_one h0.ne', sub_add_cancel]

/-- the mean reading is no negative number.

* `ζ`, `ω`: the exponent and the discount rate

The result is that the member of the family with `f = g = id` and `B = meanRead ζ ω` is a count that
is at least 1. -/
theorem famBase_mean (ζ ω : ℝ) : FamBase id id (meanRead ζ ω) :=
  ⟨fun _ _ _ h => h, le_rfl, fun _ h => zero_lt_one.trans_le h, fun μ h => mul_nonneg
    (Real.rpow_nonneg (Finset.sum_nonneg fun x _ => (Meas.nonNeg_iff μ).1 h.sub.1 x) _)
    (Meas.expect_nonneg h.sub.1 fun _ _ => Real.rpow_nonneg (Real.exp_pos _).le _)⟩

/-- **The mean reading meets the conditions of the other axioms.**

* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hζ`, `hω`: `0 < ζ` and `0 ≤ ω`
* `a`: the axiom (implicit)
* `ha`: it is not `exchange`

The result is `FamCond` for `a`. -/
theorem famCond_mean {ζ ω : ℝ} (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : CountAxiom} (ha : a ≠ .exchange) :
    FamCond id id (1 - ζ) (1 - ζ) (meanRead ζ ω) a := by
  have hd0 : ∀ d, 0 < expFactor ω d := fun d => Real.exp_pos _
  have hm : ∀ μ, IsWaitLaw μ → 0 ≤ Meas.mass μ := fun μ h =>
    Finset.sum_nonneg fun x _ => (Meas.nonNeg_iff μ).1 h.sub.1 x
  have h1 : ∀ d, meanRead ζ ω (Meas.pure d) = expFactor ω d ^ ζ := fun d => by
    simpa using meanRead_sure hζ ω zero_le_one d
  refine famCond_reading (fun _ μ ν hμ hν => ?_) (fun _ p d d' hw hd => ?_)
    (fun _ => ⟨1, expFactor ω 1, one_pos, hd0 1, expFactor_le_one hω zero_le_one, ?_⟩)
    (fun h => absurd h ha) (fun _ p p' hp h => ?_) (fun _ => by rw [h1, expFactor_zero,
      Real.one_rpow]) fun _ μ r hμ hr => ?_
  · have e : ∀ d e : ℝ, expFactor ω (d + e) ^ ζ = expFactor ω d ^ ζ * expFactor ω e ^ ζ :=
      fun d e => by
      rw [expFactor_add, Real.mul_rpow (hd0 d).le (hd0 e).le]
    rw [meanRead, meanRead, meanRead, expect_waitConv e, Meas.mass_eq_expect,
      expect_waitConv (f := fun _ => 1) (fun _ _ => (one_mul _).symm), ← Meas.mass_eq_expect,
      ← Meas.mass_eq_expect, Real.mul_rpow (hm μ hμ) (hm ν hν)]
    ring
  · have hp := nonneg_of_isWaitLaw hw
    rw [meanRead_sure hζ ω hp, meanRead_sure hζ ω hp]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hd0 _).le ?_ hζ.le) (Real.rpow_nonneg hp _)
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd hω))
  · rw [meanRead_sure hζ ω (hd0 1).le, h1, expFactor_zero, Real.one_rpow, mul_one]
  · show meanRead ζ ω _ < meanRead ζ ω _
    rw [meanRead_sure hζ ω hp, meanRead_sure hζ ω (hp.trans h.le), expFactor_zero, Real.one_rpow,
      mul_one, mul_one]
    exact Real.rpow_lt_rpow hp h hζ
  · show meanRead ζ ω (r • μ) = r ^ (1 - (1 - ζ)) * meanRead ζ ω μ
    rw [meanRead, meanRead, mass_smul, Meas.expect_smul, smul_eq_mul,
      Real.mul_rpow hr.le (hm μ hμ), sub_sub_cancel]
    have e : r ^ ζ = r ^ (ζ - 1) * r := by rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    rw [e]
    ring

end WholeCount

variable {H A Ar : Type} {𝒟 : HierClass H A Ar} {p₀ : ℝ}

/-! ### The rival count and its characterisation -/

/-- **The count that averages over a random wait** (for review).

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `ζ`, `ω`: the exponent and the discount rate
* `p₀`: the yardstick

The result is the count on hierarchies with `V(s) = 1 + ∑ v^(1−ζ) meanRead ζ ω μ V(s′)`, the given
counts at the edge and the mean at a hand-over. -/
noncomputable def meanCount (ζ ω p₀ : ℝ) : HierCount ℝ ℝ H A Ar :=
  localCount p₀ (famCount id id (1 - ζ) (1 - ζ) (meanRead ζ ω))

/-- **`AxiomV4Mean` on the data.**

* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `r`, `h`: an action of the robot and a human
* `F`, `Φ`: a count and a function of the data (implicit)
* `hΦ`: the count is `Φ` of the data
* `hedge`: it has the given values at the edge
* `ψ`: the weights of the actions (implicit)
* `hψ`: they are positive
* `ha`: the axiom
* `k`, `μ`, `n`: a waypoint, the law of the wait until it, and other waypoints
* `hk`, `hn`: they fit the weights

The result is the axiom, read on `Φ`. -/
theorem AxiomV4Mean.onData (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (r : Ar) (h : H) {F : HierCount ℝ ℝ H A Ar}
    {Φ : Multiset WayDatum → ℝ} (hΦ : F.Reads p₀ 𝒟 Φ) (hedge : AxiomV0Edge F 𝒟) {ψ : A → ℝ}
    (hψ : ∀ a, 0 < ψ a) (ha : AxiomV4Mean F p₀ 𝒟) (k : WayDatum) (μ : Meas ℝ ℝ)
    (n : Multiset WayDatum) (hk : WayDatum.Fits ψ { k with law := μ })
    (hn : ∀ e ∈ n, e.Fits ψ) : Meas.mass μ * Φ ({ k with law := μ } ::ₘ n) =
      Meas.expect μ fun d => Φ ({ k with law := Meas.mass μ • Meas.pure d } ::ₘ n) := by
  classical
  have hw : IsWaitLaw μ := hk.wait
  have hq : 0 ≤ Meas.mass μ := Finset.sum_nonneg fun x _ => (Meas.nonNeg_iff μ).1 hw.sub.1 x
  obtain ⟨X, Hy, V, s, hV, hs, e⟩ := exists_shown h𝒟 hp r h hΦ hedge hψ
    (fun i : Option ℝ => i.elim ({ k with law := μ } ::ₘ n) fun d =>
      if d ∈ μ.support then { k with law := Meas.mass μ • Meas.pure d } ::ₘ n else 0)
    fun i a hi => by
      cases i with
      | none =>
        rcases Multiset.mem_cons.1 hi with rfl | hi
        exacts [hk, hn a hi]
      | some d =>
        by_cases hd : d ∈ μ.support
        · simp only [Option.elim, hd, ite_true] at hi
          rcases Multiset.mem_cons.1 hi with rfl | hi
          exacts [⟨hk.act, hk.vol_pos, isWaitLaw_sure (hw.nonneg d hd) hq hw.sub.2, hk.one_le⟩,
            hn a hi]
        · simp only [Option.elim, hd, ite_false] at hi
          exact absurd hi (Multiset.notMem_zero a)
  have h1 := ha _ _ Hy h V hV k μ n (s none) (fun d => s (some d)) (hs none) fun d hd => by
    have h2 := hs (some d)
    simp only [Option.elim, hd, ite_true] at h2
    exact h2
  rw [e none] at h1
  exact h1.trans (Meas.expect_congr fun d hd => (e (some d)).trans (by
    simp only [Option.elim, hd, ite_true]))

/-- the rival count averages over a random wait.

* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `ζ`: the exponent (implicit)
* `hζ`: `0 < ζ`
* `ω`: the discount rate

The result is `AxiomV4Mean`. -/
theorem meanCount_mean (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) {ζ : ℝ} (hζ : 0 < ζ) (ω : ℝ) :
    AxiomV4Mean (meanCount ζ ω p₀) p₀ 𝒟 := by
  intro ι St Hy h V hV k μ n s t hs ht
  have hr := localCount_reads h𝒟 p₀ (famCount id id (1 - ζ) (1 - ζ) (meanRead ζ ω)) _ _ Hy h V hV
  obtain ⟨Vbar, hD, _⟩ := hV
  have hμ : IsWaitLaw μ := (Hy.of_mem_wayData (h𝒟.sound hD) hp hs.settled hs.inside
    (by rw [hs.data]; exact Multiset.mem_cons_self _ _)).2.2.1
  have h1 : Meas.expect μ (fun d => V (t d)) = _ :=
    Meas.expect_congr fun d hd => hr (t d) _ (ht d hd)
  rw [hr s _ hs, h1]
  simp only [famCount, Multiset.map_cons, Multiset.sum_cons, id]
  generalize (n.map fun e => e.act ^ (1 - ζ) * e.vol ^ (1 - ζ) * meanRead ζ ω e.law *
    e.later).sum = R
  have e : ∀ d, 1 + (k.act ^ (1 - ζ) * k.vol ^ (1 - ζ) * meanRead ζ ω (Meas.mass μ • Meas.pure d) *
      k.later + R) = (1 + R) * 1 + k.act ^ (1 - ζ) * k.vol ^ (1 - ζ) * k.later *
        meanRead ζ ω (Meas.mass μ • Meas.pure d) := fun d => by ring
  rw [congrArg (Meas.expect μ) (funext e), Meas.expect_add_fun, expect_mul_left, expect_mul_left,
    ← Meas.mass_eq_expect, ← mass_mul_meanRead hζ ω hμ]
  ring

/-- the weight of an action counts as a volume, on data.

* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `r`, `h`: an action of the robot and a human
* `F`, `Φ`: a count and a function of the data (implicit)
* `hΦ`: the count is `Φ` of the data
* `hedge`, `h1`: the axioms (V0) at the edge and (V1)
* `ζ`: the exponent (implicit)
* `hζ`: it gives the gains of landings at once
* `α`: the weight of an action (implicit)
* `hα`: `0 < α`
* `hA`: it is 1, or the humans have an action

The result is `gain Φ ⟨α, 1, Meas.pure 0, 1⟩ = α ^ (1 - ζ)`. -/
theorem gain_act_of_sameData (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (r : Ar) (h : H)
    {F : HierCount ℝ ℝ H A Ar} {Φ : Multiset WayDatum → ℝ} (hΦ : F.Reads p₀ 𝒟 Φ)
    (hedge : AxiomV0Edge F 𝒟) (h1 : AxiomV1 F p₀ 𝒟) {ζ : ℝ}
    (hζ : ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x → gain Φ (nowDatum v c x) = termReal ζ v c * x)
    {α : ℝ} (hα : 0 < α) (hA : α = 1 ∨ Nonempty A) :
    gain Φ ⟨α, 1, Meas.pure 0, 1⟩ = α ^ (1 - ζ) := by
  have h2 := hζ α 1 1 hα zero_le_one le_rfl le_rfl
  rw [termReal, Real.one_rpow, mul_one, mul_one, nowDatum, one_smul] at h2
  rcases hA with rfl | ⟨⟨a⟩⟩
  · exact h2
  · have h3 := holds_onData (a := .sameData) h𝒟 hp r h hΦ hedge (ψ := fun _ => α) (fun _ => hα) h1
      {⟨α, 1, Meas.pure 0, 1⟩} fun e he => by
        rw [Multiset.mem_singleton.1 he]
        exact ⟨Or.inr ⟨a, rfl⟩, one_pos, isWaitLaw_pure le_rfl, le_rfl⟩
    rw [Multiset.map_singleton, WayDatum.joint, mul_one] at h3
    rw [gain, h3]
    exact h2

/-- **The axioms with the mean over a random wait characterise the rival count.** On a rich class
of hierarchies, with the yardstick `p₀ > 0`: a count meets the axioms (V0) to (V6) with
`AxiomV4Mean` in place of `AxiomV4Subst` exactly if it is `meanCount ζ ω p₀` for some exponent
`ζ > 0` and some discount rate `ω ≥ 0`.

* `H`, `A`, `Ar`: the humans, their actions and the robot's actions (implicit)
* `𝒟`: the class of hierarchies with counts at the edge (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `F`: the count on hierarchies

The result is the equivalence; the two counts are equal at every situation, for every human. -/
theorem countAxiomsMean_iff (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (F : HierCount ℝ ℝ H A Ar) :
    ((∀ a : CountAxiom, a ≠ .exchange → a.Holds F p₀ 𝒟) ∧ AxiomV4Mean F p₀ 𝒟) ↔
      ∃ ζ ω : ℝ, 0 < ζ ∧ 0 ≤ ω ∧
        ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ),
          𝒟 ι St Hy Vbar → F ι St Hy Vbar = meanCount ζ ω p₀ ι St Hy Vbar := by
  constructor
  · rintro ⟨hF, hmean⟩
    have hedge : AxiomV0Edge F 𝒟 := hF .edge (by simp)
    have hhand : AxiomV0Hand F 𝒟 := hF .handOver (by simp)
    have hdata : AxiomV1 F p₀ 𝒟 := hF .sameData (by simp)
    by_cases hE : IsEmpty H ∨ IsEmpty Ar
    · exact ⟨1, 0, one_pos, le_rfl, fun ι St Hy Vbar hD => eq_localCount_of_isEmpty h𝒟 hp
        (one_le_famCount (famBase_mean 1 0)) hedge hhand hE hD⟩
    obtain ⟨hH, hAr⟩ := not_or.1 hE
    obtain ⟨h₀⟩ := not_isEmpty_iff.1 hH
    obtain ⟨r⟩ := not_isEmpty_iff.1 hAr
    obtain ⟨Φ, ζ, hΦ, hb, hζ0, hζ, hV⟩ := exists_shape h𝒟 hp r h₀ hdata.apart
      fun a _ _ _ ha => hF a ha
    have hψ : ∀ a : A, (0 : ℝ) < (fun _ => 1) a := fun _ => one_pos
    have b := hb _ hψ
    have on := fun {a : CountAxiom} => holds_onData (a := a) h𝒟 hp r h₀ hΦ hedge hψ
    obtain ⟨ω, hω0, hω⟩ := reading_mean (B := lawGain Φ) hζ0 (BaseLaws.lawGain_now hζ)
      (b.lawGain_conv hζ) (BaseLaws.lawGain_longer (on (hF .longer (by simp))))
      (BaseLaws.lawGain_some hζ (on (hF .someWait (by simp)))) fun μ hμ => by
        have h := hmean.onData h𝒟 hp r h₀ hΦ hedge hψ ⟨1, 1, 0, 1⟩ μ 0 (lawDatum_fits hμ)
          forall_none
        have e : ∀ d, Φ {⟨1, 1, Meas.mass μ • Meas.pure d, 1⟩} =
            lawGain Φ (Meas.mass μ • Meas.pure d) + 1 * 1 := fun d => by
          rw [lawGain, gain]; ring
        have h' : Meas.mass μ * Φ {⟨1, 1, μ, 1⟩} =
            Meas.expect μ fun d => Φ {⟨1, 1, Meas.mass μ • Meas.pure d, 1⟩} := h
        rw [congrArg (Meas.expect μ) (funext e), Meas.expect_add_fun, expect_mul_left,
          ← Meas.mass_eq_expect] at h'
        rw [lawGain, gain, mul_sub, h']
        ring
    have hB : ∀ μ, IsWaitLaw μ → lawGain Φ μ = meanRead ζ ω μ := fun μ hμ => by
      have hq : 0 ≤ Meas.mass μ :=
        Finset.sum_nonneg fun x _ => (Meas.nonNeg_iff μ).1 hμ.sub.1 x
      rcases hq.eq_or_lt with h0 | h0
      · have h1 := BaseLaws.lawGain_now hζ 0 le_rfl zero_le_one
        rw [zero_smul, Real.zero_rpow hζ0.ne'] at h1
        rw [eq_zero_of_mass hμ h0.symm, h1, meanRead, Meas.expect_zero, mul_zero]
      · exact hω μ hμ h0
    refine ⟨ζ, ω, hζ0, hω0, fun ι St Hy Vbar hD =>
      eq_localCount h𝒟 hp (one_le_famCount (famBase_mean ζ ω)) hedge hhand ?_ hD⟩
    intro ι St Hy h V hV' s m hs hm
    obtain ⟨e, hA⟩ := hV ι St Hy h V hV' s m hs hm
    rw [e, famCount]
    refine congrArg (fun x => 1 + Multiset.sum x) (Multiset.map_congr rfl fun e he => ?_)
    rw [gain_act_of_sameData h𝒟 hp r h₀ hΦ hedge hdata hζ (hm e he).act_pos (hA e he),
      hB _ (hm e he).wait]
    rfl
  · rintro ⟨ζ, ω, hζ, hω, hF⟩
    refine ⟨fun a ha => (famCount_holds h𝒟 hp (famBase_mean ζ ω)
      (famCond_mean hζ hω ha)).congr fun ι St Hy Vbar hD => (hF ι St Hy Vbar hD).symm, ?_⟩
    rintro ι St Hy h _ ⟨Vbar, hD, rfl⟩
    rw [hF ι St Hy Vbar hD]
    exact meanCount_mean h𝒟 hp hζ ω ι St Hy h _ ⟨Vbar, hD, rfl⟩

/-! ### Where the two readings agree -/

namespace WholeCount

/-- the `ζ`-th power of a mean of two numbers is the mean of the powers only for `ζ = 1`, or if the
numbers are equal.

* `ζ`, `a`: the exponent and one of the numbers, the other is 1 (implicit)
* `hζ`, `ha`: they are positive
* `h`: the power of the mean is the mean of the powers

The result is `ζ = 1` or `a = 1`. -/
theorem one_or_one_of_half {ζ a : ℝ} (hζ : 0 < ζ) (ha : 0 < a)
    (h : ((1 + a) / 2) ^ ζ = (1 + a ^ ζ) / 2) : ζ = 1 ∨ a = 1 := by
  by_contra hne
  obtain ⟨h1, h2⟩ := not_or.1 hne
  have m1 : (1 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 zero_le_one
  have ma : a ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 ha.le
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have e : (1 : ℝ) / 2 * 1 + 1 / 2 * a = (1 + a) / 2 := by ring
  rcases lt_or_gt_of_ne h1 with hz | hz
  · have h3 := (Real.strictConcaveOn_rpow hζ hz).2 m1 ma (Ne.symm h2) hh hh (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow] at h3
    rw [e] at h3
    linarith
  · have h3 := (strictConvexOn_rpow hz).2 m1 ma (Ne.symm h2) hh hh (by norm_num)
    simp only [smul_eq_mul, Real.one_rpow] at h3
    rw [e] at h3
    linarith

/-- **An even chance** to wait not at all or for one unit of time.

The result is the law of that wait. -/
noncomputable def evenWait : Meas ℝ ℝ := (1 / 2 : ℝ) • Meas.pure 0 + (1 / 2 : ℝ) • Meas.pure 1

/-- the even chance is the law of a wait.

The result is `IsWaitLaw evenWait`. -/
theorem isWaitLaw_even : IsWaitLaw evenWait :=
  isWaitLaw_add (isWaitLaw_sure le_rfl (by norm_num) (by norm_num))
    (isWaitLaw_sure zero_le_one (by norm_num) (by norm_num)) (by
      rw [mass_smul, mass_smul, Meas.mass_pure, Meas.mass_pure]; norm_num)

/-- a mean over the even chance.

* `f`: the function

The result is `(f 0 + f 1) / 2`. -/
theorem expect_even (f : ℝ → ℝ) : Meas.expect evenWait f = (f 0 + f 1) / 2 := by
  rw [evenWait, Meas.expect_add, Meas.expect_smul, Meas.expect_smul, Meas.expect_pure,
    Meas.expect_pure, smul_eq_mul, smul_eq_mul]
  ring

/-- the even chance has mass 1.

The result is `Meas.mass evenWait = 1`. -/
theorem mass_even : Meas.mass evenWait = 1 := by
  rw [Meas.mass_eq_expect, expect_even]
  norm_num

/-- a rate with `e^(−ω) = 1` is 0.

* `ω`: the rate (implicit)
* `h`: `expFactor ω 1 = 1`

The result is `ω = 0`. -/
theorem rate_eq_zero {ω : ℝ} (h : expFactor ω 1 = 1) : ω = 0 := by
  rw [expFactor, mul_one, Real.exp_eq_one_iff] at h
  exact neg_eq_zero.1 h

/-- **The capability and the mean over the wait** are the same reading exactly if `ζ = 1` or there
is no discount.

* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hζ`: `0 < ζ`

The result is the equivalence. -/
theorem capRead_eq_meanRead_iff {ζ ω : ℝ} (hζ : 0 < ζ) :
    (∀ μ, IsWaitLaw μ → capRead ζ ω μ = meanRead ζ ω μ) ↔ ζ = 1 ∨ ω = 0 := by
  constructor
  · intro h
    have h1 := h _ isWaitLaw_even
    rw [capRead, meanRead, expect_even, expect_even, mass_even, expFactor_zero, Real.one_rpow,
      Real.one_rpow, one_mul] at h1
    exact (one_or_one_of_half hζ (Real.exp_pos _) h1).imp_right rate_eq_zero
  · rintro (rfl | rfl) μ hμ
    · rw [capRead, meanRead, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      exact Meas.expect_congr fun d _ => (Real.rpow_one _).symm
    · have e : ∀ d, expFactor 0 d = 1 := fun d => by simp [expFactor]
      have hq : 0 ≤ Meas.mass μ :=
        Finset.sum_nonneg fun x _ => (Meas.nonNeg_iff μ).1 hμ.sub.1 x
      rw [capRead, meanRead, congrArg (Meas.expect μ) (funext e), ← Meas.mass_eq_expect]
      simp only [e, Real.one_rpow]
      rw [← Meas.mass_eq_expect]
      rcases hq.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, Real.zero_rpow hζ.ne']
      · rw [← Real.rpow_add_one h0.ne', sub_add_cancel]

end WholeCount

/-- **The two readings of a random wait together** leave only the counts in which they agree: a
count meets the axioms (V0) to (V6) and `AxiomV4Mean` exactly if it is the note's count with
`ζ = 1` or `ω_H = 0`.

* `H`, `A`, `Ar`: the humans, their actions and the robot's actions (implicit)
* `𝒟`: the class of hierarchies with counts at the edge (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `F`: the count on hierarchies

The result is the equivalence. -/
theorem countAxioms_mean_iff (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (F : HierCount ℝ ℝ H A Ar) :
    CountAxioms F p₀ 𝒟 ∧ AxiomV4Mean F p₀ 𝒟 ↔
      ∃ m : MetricPar, 0 < m.ζ ∧ 0 ≤ m.ωH ∧ m.p₀ = p₀ ∧ (m.ζ = 1 ∨ m.ωH = 0) ∧
        ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ),
          𝒟 ι St Hy Vbar → F ι St Hy Vbar = Hy.metricV m Vbar := by
  constructor
  · rintro ⟨hF, hmean⟩
    by_cases hE : IsEmpty H ∨ IsEmpty Ar
    · refine ⟨⟨1, 1, 1, 1, p₀, 0, 1⟩, one_pos, le_rfl, rfl, .inl rfl, fun ι St Hy Vbar hD => ?_⟩
      rw [metricV_eq_localCount h𝒟 _ hp hD]
      exact eq_localCount_of_isEmpty h𝒟 hp (one_le_dataCount _ _) hF.edge hF.handOver hE hD
    obtain ⟨hH, hAr⟩ := not_or.1 hE
    obtain ⟨h₀⟩ := not_isEmpty_iff.1 hH
    obtain ⟨r⟩ := not_isEmpty_iff.1 hAr
    obtain ⟨m, hζ, hω, rfl, hV⟩ := (countAxioms_iff h𝒟 hp F).1 hF
    refine ⟨m, hζ, hω, rfl, ?_, hV⟩
    have hΦ : F.Reads m.p₀ 𝒟 (dataCount m.ζ m.ωH) := by
      rintro ι St Hy h _ ⟨Vbar, hD, rfl⟩ s D hs
      rw [hV ι St Hy Vbar hD, metricV_eq_localCount h𝒟 _ hp hD] at hs ⊢
      exact localCount_reads h𝒟 m.p₀ _ ι St Hy h _ ⟨Vbar, hD, rfl⟩ s D hs
    have h := hmean.onData h𝒟 hp r h₀ hΦ hF.edge (ψ := fun _ => 1) (fun _ => one_pos) ⟨1, 1, 0, 1⟩
      evenWait 0 (lawDatum_fits isWaitLaw_even) forall_none
    have hd0 : ∀ d, 0 < expFactor m.ωH d := fun d => Real.exp_pos _
    simp only [dataCount, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, mass_even, one_smul, Meas.expect_pure, termReal, one_mul, mul_one,
      Real.one_rpow, add_zero, expect_even, expFactor_zero] at h
    exact (one_or_one_of_half hζ (hd0 1) (by linarith)).imp_right rate_eq_zero
  · rintro ⟨m, hζ, hω, rfl, h1, hV⟩
    have hF : CountAxioms F m.p₀ 𝒟 := (countAxioms_iff h𝒟 hp F).2 ⟨m, hζ, hω, rfl, hV⟩
    refine ⟨hF, ((countAxiomsMean_iff h𝒟 hp F).2 ⟨m.ζ, m.ωH, hζ, hω, fun ι St Hy Vbar hD =>
      eq_localCount h𝒟 hp (one_le_famCount (famBase_mean m.ζ m.ωH)) hF.edge hF.handOver ?_ hD⟩).2⟩
    rintro ι St Hy h _ ⟨Vbar, hD, rfl⟩ s D hs hm
    rw [hV ι St Hy Vbar hD, metricV_eq_localCount h𝒟 _ hp hD] at hs ⊢
    rw [localCount_reads h𝒟 m.p₀ _ ι St Hy h _ ⟨Vbar, hD, rfl⟩ s D hs, dataCount_eq_famCount _ _ hm]
    refine congrArg (fun x => 1 + Multiset.sum x) (Multiset.map_congr rfl fun e he => ?_)
    rw [(capRead_eq_meanRead_iff hζ).2 h1 _ (hm e he).wait]

end SafeAgents
