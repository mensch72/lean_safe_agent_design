import Trial.Power.WholeCountFamily
import Trial.Power.WholeCountForm

/-!
# Trial: the axioms (V0) to (V6) characterise the note's count

**The characterisation of the count `V`** of the weighted metric, with state weights, action
weights, random waits and hand-overs together, on every rich class of hierarchies:

`countAxioms_iff`: a count on hierarchies meets the twelve axioms of `CountAxioms` exactly if it is
the note's count, `V(s) = 1 + ∑ v^(1−ζ) κ(μ)^ζ V(s′)` over the waypoints of `s`, for one exponent
`ζ > 0` and one discount rate `ω_H ≥ 0`, with `κ(μ) = ∫ e^(−ω_H d) dμ(d)` (`Hierarchy.metricV`).

* The two numbers are what the axioms leave free. The yardstick `p₀` is given: the axioms speak of
  volumes in units of `p₀`.
* The class may be that of all sound hierarchies (`countAxioms_iff_all`), or that of the hierarchies
  of one model (`oneModelClass`), so the axioms on single models determine the count there.
* No continuity is asked, and that the count increases with the counts after the waypoints is a
  consequence, not an axiom.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeCount

variable {A : Type} {Φ : Multiset WayDatum → ℝ} {ψ : A → ℝ} {ζ : ℝ}

/-- **What a wait counts**: the gain of a waypoint of volume 1 with the law `μ` of the wait, at
which the play ends.

* `Φ`: the function of the data
* `μ`: the law of the wait

The result is a real. -/
def lawGain (Φ : Multiset WayDatum → ℝ) (μ : Meas ℝ ℝ) : ℝ := gain Φ ⟨1, 1, μ, 1⟩

/-- a waypoint of volume 1 at which the play ends fits all weights.

* `A`, `ψ`: the humans' actions and their weights (implicit)
* `μ`: the law of the wait (implicit)
* `h`: it is the law of a wait

The result is `Fits`. -/
theorem lawDatum_fits {μ : Meas ℝ ℝ} (h : IsWaitLaw μ) : WayDatum.Fits ψ ⟨1, 1, μ, 1⟩ :=
  ⟨Or.inl rfl, one_pos, h, le_rfl⟩

/-- the law of a sure wait.

* `d`: the wait (implicit)
* `hd`: `0 ≤ d`

The result is `IsWaitLaw (Meas.pure d)`. -/
theorem isWaitLaw_pure {d : ℝ} (hd : 0 ≤ d) : IsWaitLaw (Meas.pure d) := by
  simpa using isWaitLaw_sure hd zero_le_one le_rfl

namespace BaseLaws

/-- a landing at once with the probability `p` counts `p^ζ`.

* `Φ`, `ζ`: the function of the data and the exponent (implicit)
* `hζ`: it gives the gains of landings at once
* `p`: the probability
* `hp`, `hp1`: `0 ≤ p ≤ 1`

The result is `lawGain Φ (p • Meas.pure 0) = p ^ ζ`. -/
theorem lawGain_now (hζ : ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x →
    gain Φ (nowDatum v c x) = termReal ζ v c * x) (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    lawGain Φ (p • Meas.pure 0) = p ^ ζ := by
  have h := hζ 1 p 1 one_pos hp hp1 le_rfl
  rw [termReal, Real.one_rpow, one_mul, mul_one] at h
  exact h

/-- one wait after the other multiplies what they count.

* `A`, `ψ`, `Φ`, `ζ`: as in `gain_after` (implicit)
* `hb`: the axioms on `Φ`
* `hζ`: the exponent gives the gains of landings at once
* `μ`, `ν`: the laws of the waits
* `hμ`, `hν`: they are laws of waits

The result is `lawGain Φ (waitConv μ ν) = lawGain Φ μ * lawGain Φ ν`. -/
theorem lawGain_conv (hb : BaseLaws Φ (WayDatum.Fits ψ))
    (hζ : ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x →
      gain Φ (nowDatum v c x) = termReal ζ v c * x) (μ ν : Meas ℝ ℝ) (hμ : IsWaitLaw μ)
    (hν : IsWaitLaw ν) : lawGain Φ (waitConv μ ν) = lawGain Φ μ * lawGain Φ ν := by
  have e : WayDatum.after ⟨1, 1, μ, 1⟩ ⟨1, 1, ν, 1⟩ = ⟨1, 1, waitConv μ ν, 1⟩ :=
    WayDatum.ext (one_mul _) (one_mul _) rfl rfl
  have h := hb.gain_after hζ (lawDatum_fits hμ) (lawDatum_fits hν)
    (by rw [e]; exact lawDatum_fits (isWaitLaw_conv hμ hν))
  rwa [e] at h

/-- **A longer sure wait does not count more**, for the gains.

* `A`, `ψ`, `Φ`: as in `gain_after` (implicit)
* `h`: the axiom on `Φ`
* `d`, `e`: the waits
* `hd`, `hde`: `0 ≤ d ≤ e`

The result is that inequality. -/
theorem lawGain_longer (h : CountAxiom.longer.OnData Φ (WayDatum.Fits ψ)) (d e : ℝ) (hd : 0 ≤ d)
    (hde : d ≤ e) : lawGain Φ (Meas.pure e) ≤ lawGain Φ (Meas.pure d) := by
  have h1 := h ⟨1, 1, 0, 1⟩ 1 d e 0 hde
  simp only [one_smul] at h1
  exact sub_le_sub_right (h1 (lawDatum_fits (isWaitLaw_pure hd))
    (lawDatum_fits (isWaitLaw_pure (hd.trans hde))) fun a ha =>
      absurd ha (Multiset.notMem_zero a)) 1

/-- **Some sure wait counts something**, for the gains.

* `A`, `ψ`, `Φ`, `ζ`: as in `gain_after` (implicit)
* `hζ`: the exponent gives the gains of landings at once
* `h`: the axiom on `Φ`

The result is a wait `d > 0` with a positive gain. -/
theorem lawGain_some (hζ : ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x →
    gain Φ (nowDatum v c x) = termReal ζ v c * x)
    (h : CountAxiom.someWait.OnData Φ (WayDatum.Fits ψ)) :
    ∃ d : ℝ, 0 < d ∧ 0 < lawGain Φ (Meas.pure d) := by
  obtain ⟨d, p, hd, hp0, hp1, h⟩ := h
  refine ⟨d, hd, (Real.rpow_pos_of_pos hp0 ζ).trans_le ?_⟩
  rw [← lawGain_now hζ p hp0.le hp1]
  exact sub_le_sub_right (h ⟨1, 1, 0, 1⟩ 0 (lawDatum_fits (isWaitLaw_pure hd.le))
    (lawDatum_fits (isWaitLaw_sure le_rfl hp0.le hp1)) fun a ha =>
      absurd ha (Multiset.notMem_zero a)) 1

/-- **The capability from the axioms (V4)**: a random wait counts its capability to the power `ζ`.

* `A`, `ψ`, `Φ`, `ζ`: as in `gain_after` (implicit)
* `hb`: the axioms on `Φ`
* `hζ0`: `0 < ζ`
* `hζ`: the exponent gives the gains of landings at once
* `h1`, `h2`, `h3`: the three axioms (V4) on `Φ`

The result is a rate `ω ≥ 0` with `lawGain Φ μ = capRead ζ ω μ` for every law of a wait. -/
theorem exists_capRead (hb : BaseLaws Φ (WayDatum.Fits ψ)) (hζ0 : 0 < ζ)
    (hζ : ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x →
      gain Φ (nowDatum v c x) = termReal ζ v c * x)
    (h1 : CountAxiom.longer.OnData Φ (WayDatum.Fits ψ))
    (h2 : CountAxiom.someWait.OnData Φ (WayDatum.Fits ψ))
    (h3 : CountAxiom.exchange.OnData Φ (WayDatum.Fits ψ)) :
    ∃ ω : ℝ, 0 ≤ ω ∧ ∀ μ, IsWaitLaw μ → lawGain Φ μ = capRead ζ ω μ := by
  refine reading_subst (B := lawGain Φ) hζ0 (lawGain_now hζ) (hb.lawGain_conv hζ)
    (lawGain_longer h1) (lawGain_some hζ h2) fun μ μ' ν hμ hμ' _ hs hs' e => ?_
  refine congrArg (· - 1) (h3 ⟨1, 1, 0, 1⟩ μ μ' ν 0 (lawDatum_fits hμ) (lawDatum_fits hμ')
    (lawDatum_fits hs) (lawDatum_fits hs') (fun a ha => absurd ha (Multiset.notMem_zero a)) ?_)
  exact sub_left_injective e

/-- **The gain of a waypoint with one volume**: `v^(1−ζ) B(μ) x`.

* `A`, `ψ`, `Φ`, `ζ`: as in `gain_after` (implicit)
* `hb`: the axioms on `Φ`
* `hζ`: the exponent gives the gains of landings at once
* `e`: the waypoint (implicit)
* `he`: its data are good

The result is that form for `e.joint`, with `B = lawGain Φ`. -/
theorem gain_joint (hb : BaseLaws Φ (WayDatum.Fits ψ))
    (hζ : ∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x →
      gain Φ (nowDatum v c x) = termReal ζ v c * x) {e : WayDatum} (he : e.Good) :
    gain Φ e.joint = (e.act * e.vol) ^ (1 - ζ) * lawGain Φ e.law * e.later := by
  have h1 : gain Φ ⟨1, 1, Meas.pure 0, 1⟩ = 1 := by
    simpa [lawGain] using lawGain_now hζ 1 zero_le_one le_rfl
  have h := hb.gain_form hζ (he.joint_fits ψ)
  show gain Φ ⟨1, e.act * e.vol, e.law, e.later⟩ = _
  rw [show gain Φ ⟨1, e.act * e.vol, e.law, e.later⟩ = gain Φ e.joint from rfl, h]
  show gain Φ ⟨1, 1, Meas.pure 0, 1⟩ * _ * _ * _ = _
  rw [h1, one_mul]
  rfl

end BaseLaws

end WholeCount

open WholeCount

variable {H A Ar : Type}

/-- **The axioms (V0) to (V6) characterise the note's count** (main theorem of the count). On a rich
class of hierarchies, with the yardstick `p₀ > 0`, a count meets the twelve axioms exactly if it is
the count `V` of the note, for some exponent `ζ > 0` and some discount rate `ω_H ≥ 0`: state
weights, action weights, random waits and hand-overs in one statement.

* `H`, `A`, `Ar`: the humans, their actions and the robot's actions (implicit)
* `𝒟`: the class of hierarchies with counts at the edge (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick, the weight of volume 1 (implicit)
* `hp`: `0 < p₀`
* `F`: the count on hierarchies

The result is the equivalence; the two counts are equal at every situation, for every human. -/
theorem countAxioms_iff {𝒟 : HierClass H A Ar} (h𝒟 : 𝒟.Rich) {p₀ : ℝ} (hp : 0 < p₀)
    (F : HierCount ℝ ℝ H A Ar) : CountAxioms F p₀ 𝒟 ↔
      ∃ m : MetricPar, 0 < m.ζ ∧ 0 ≤ m.ωH ∧ m.p₀ = p₀ ∧
        ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ),
          𝒟 ι St Hy Vbar → F ι St Hy Vbar = Hy.metricV m Vbar := by
  constructor
  · intro hF
    rcases isEmpty_or_nonempty H with hH | ⟨⟨h₀⟩⟩
    · exact ⟨⟨1, 1, 1, 1, p₀, 0, 1⟩, one_pos, le_rfl, rfl, fun _ _ _ _ _ =>
        funext fun h => (hH.false h).elim⟩
    rcases isEmpty_or_nonempty Ar with hAr | ⟨⟨r⟩⟩
    · -- with no action of the robot every situation is an edge or a hand-over
      refine ⟨⟨1, 1, 1, 1, p₀, 0, 1⟩, one_pos, le_rfl, rfl, fun ι St Hy Vbar hD => ?_⟩
      rw [metricV_eq_localCount h𝒟 _ hp hD]
      refine eq_localCount h𝒟 hp (one_le_dataCount _ _) hF.edge hF.handOver ?_ hD
      rintro _ _ Hy h _ ⟨Vbar, hD, rfl⟩ s m hs _
      cases s with
      | nil => exact absurd hs.inside (by simp [Hierarchy.atEdge])
      | cons ix up =>
        obtain ⟨a, _⟩ := ((h𝒟.sound hD).sound.model ix.1).menu_nonempty ix.2 hs.inside
        exact (hAr.false a).elim
    · obtain ⟨Φ, hΦ⟩ := exists_reads hF.sameData.apart
      have hψ : ∀ a : A, (0 : ℝ) < (fun _ => 1) a := fun _ => one_pos
      have on := fun {a : CountAxiom} => holds_onData (a := a) h𝒟 hp r h₀ hΦ hF.edge hψ
      have ax := countAxioms_iff_holds.1 hF
      have hb : BaseLaws Φ (WayDatum.Fits fun _ : A => 1) :=
        ⟨on (ax .theEnd), on (ax .separate), on (ax .flat), on (ax .likelier), on (ax .unit),
          on (ax .split)⟩
      obtain ⟨ζ, hζ0, hζ⟩ := hb.exists_exponent
      obtain ⟨ω, hω0, hω⟩ := hb.exists_capRead hζ0 hζ (on (ax .longer)) (on (ax .someWait))
        (on (ax .exchange))
      refine ⟨⟨ζ, 1, 1, 1, p₀, ω, 1⟩, hζ0, hω0, rfl, fun ι St Hy Vbar hD => ?_⟩
      rw [metricV_eq_localCount h𝒟 _ hp hD]
      refine eq_localCount h𝒟 hp (one_le_dataCount _ _) hF.edge hF.handOver ?_ hD
      intro _ _ Hy h V hV s m hs hm
      -- the same waypoints with one volume, in a small hierarchy
      have hj : ∀ e ∈ m.map WayDatum.joint, e.Fits fun _ : A => 1 := fun e he => by
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 he
        exact (hm b hb).joint_fits _
      obtain ⟨X, Hy', V', s', hV', hs', e⟩ := exists_shown h𝒟 hp r h₀ hΦ hF.edge hψ
        (fun _ : Unit => m.map WayDatum.joint) fun _ => hj
      have hjj : m.map WayDatum.joint = (m.map WayDatum.joint).map WayDatum.joint := by
        rw [Multiset.map_map]
        exact Multiset.map_congr rfl fun b _ => by simp [WayDatum.joint]
      rw [hF.sameData _ _ Hy h V hV _ _ Hy' h₀ V' hV' s (s' ()) m _ hs (hs' ()) hjj, e (),
        hb.sum hj, dataCount, Multiset.map_map]
      refine congrArg (fun x => 1 + Multiset.sum x) (Multiset.map_congr rfl fun b hb' => ?_)
      rw [Function.comp_apply, hb.gain_joint hζ (hm b hb'), hω _ (hm b hb').wait]
      rfl
  · rintro ⟨m, hζ, hω, rfl, hF⟩
    refine countAxioms_iff_holds.2 fun a => ?_
    have h := famCount_holds h𝒟 hp (famBase_note m.ζ m.ωH) (famCond_note hζ a fun _ => hω)
    refine h.congr fun ι St Hy Vbar hD => ?_
    rw [hF ι St Hy Vbar hD]
    refine (eq_localCount (F := fun _ _ Hy Vbar => Hy.metricV m Vbar) h𝒟 hp
      (one_le_famCount (famBase_note m.ζ m.ωH)) (fun _ _ Hy Vbar _ h s hs hi =>
        Hy.count_edge _ _ _ Vbar h hs hi) ?_ ?_ hD).symm
    · rintro _ _ Hy h _ ⟨Vbar, hD, rfl⟩ s μ hμ
      exact Hy.count_hand (h𝒟.sound hD).lawful.hand (h𝒟.sound hD).lawful.way _ _ _ Vbar h hμ
    · rintro _ _ Hy h _ ⟨Vbar, hD, rfl⟩ s D hs hgood
      rw [← dataCount_eq_famCount m.ζ m.ωH hgood, ← hs.data]
      exact Hierarchy.metricV_eq_dataCount (h𝒟.sound hD) m hp h hs.settled hs.inside

/-- **The characterisation on all sound hierarchies.**

* `H`, `A`, `Ar`: the humans, their actions and the robot's actions (implicit)
* `p₀`: the yardstick, the weight of volume 1 (implicit)
* `hp`: `0 < p₀`
* `F`: the count on hierarchies

The result is `countAxioms_iff` for the class of all sound hierarchies. -/
theorem countAxioms_iff_all {p₀ : ℝ} (hp : 0 < p₀) (F : HierCount ℝ ℝ H A Ar) :
    CountAxioms F p₀ CountClass ↔ ∃ m : MetricPar, 0 < m.ζ ∧ 0 ≤ m.ωH ∧ m.p₀ = p₀ ∧
      ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ),
        CountClass ι St Hy Vbar → F ι St Hy Vbar = Hy.metricV m Vbar :=
  countAxioms_iff countClass_rich hp F

/-- **The class of the hierarchies of one model**, in which every move lowers the rank.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)

The result is a class of hierarchies with counts at the edge. -/
def oneModelClass : HierClass H A Ar := fun ι St Hy Vbar =>
  CountClass ι St Hy Vbar ∧ Hy.FlowLaw ∧ ∀ i, i = Hy.root

/-- the class of the hierarchies of one model is rich, so that `countAxioms_iff` holds on it.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)

The result is `HierClass.Rich`. -/
theorem oneModelClass_rich : HierClass.Rich (oneModelClass (H := H) (A := A) (Ar := Ar)) :=
  ⟨fun h => h.1, fun hC _ hF _ => ⟨hC, hF, fun _ => rfl⟩⟩

end SafeAgents
