import Trial.Power.WholeCountLocal

/-!
# Trial: every function of the data gives a count on hierarchies

For a function `Φ` of finite multisets of waypoints, the count that is `Φ` of the waypoints at every
situation that is settled and not at the edge (`localCount`), by recursion on the rank.

* `localCount_edge`, `localCount_hand`, `localCount_reads`: it has the given values at the edge, it
  is the mean at a hand-over, and it is `Φ` of the data.
* `eq_localCount`: a count with these three properties is this one, at every situation.
* `metricV_eq_localCount`: the note's count is the one of `dataCount`.

So the versions of the count can be compared through their functions `Φ` alone.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeCount

variable {H A Ar : Type}

/-- one step of the count that is `Φ` of the data: the mean at a hand-over, the given value at the
edge, `Φ` of the waypoints elsewhere.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy
* `p₀`: the yardstick
* `Φ`: the function of the data
* `Vbar`: the count at the edge
* `h`: the human
* `s`: the situation
* `V`: the count at the situations of lower rank

The result is a real. -/
noncomputable def localStep {ι : Type} {St : ι → Type} (Hy : Hierarchy ℝ ℝ H A Ar ι St) (p₀ : ℝ)
    (Φ : Multiset WayDatum → ℝ) (Vbar : Sit ι St → ℝ) (h : H) (s : Sit ι St)
    (V : Sit ι St → ℝ) : ℝ :=
  match Hy.hand s with
  | some μ => Meas.expect μ V
  | none => if Hy.atEdge s then Vbar s else Φ (Hy.wayData p₀ V h s)

/-- **The count that is `Φ` of the data**, by recursion on the rank.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `p₀`: the yardstick
* `Φ`: the function of the data

The result is a count on hierarchies. -/
noncomputable def localCount (p₀ : ℝ) (Φ : Multiset WayDatum → ℝ) : HierCount ℝ ℝ H A Ar :=
  fun _ _ Hy Vbar h => rankFix Hy.rank (localStep Hy p₀ Φ (Vbar h) h) fun _ => 1

section Local

variable {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St}

/-- the count that is `Φ` of the data meets its equation, on lawful hierarchies.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `p₀`, `Φ`: as in `localCount`
* `Vbar`: the counts at the edge
* `h`: the human
* `s`: the situation

The result is that the count at `s` is `localStep` of the count. -/
theorem localCount_eq (hl : Hy.Lawful) (p₀ : ℝ) (Φ : Multiset WayDatum → ℝ)
    (Vbar : H → Sit ι St → ℝ) (h : H) (s : Sit ι St) : localCount p₀ Φ ι St Hy Vbar h s =
      localStep Hy p₀ Φ (Vbar h) h s (localCount p₀ Φ ι St Hy Vbar h) := by
  refine rankFix_eq (fun s v v' hv => ?_) _ s
  unfold localStep
  cases hμ : Hy.hand s with
  | some μ => exact Meas.expect_congr fun s' hs' => hv s' (hl.hand s μ hμ s' hs')
  | none =>
    cases hi : Hy.atEdge s with
    | true => rfl
    | false => simp [Hierarchy.wayData_congr hl p₀ h hμ hi fun s' _ hr => hv s' hr]

/-- the count that is `Φ` of the data has the given values at the edge.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `p₀`, `Φ`: as in `localCount`

The result is `AxiomV0Edge`. -/
theorem localCount_edge {𝒟 : HierClass H A Ar} (h𝒟 : 𝒟.Rich) (p₀ : ℝ)
    (Φ : Multiset WayDatum → ℝ) : AxiomV0Edge (localCount p₀ Φ) 𝒟 := by
  intro ι St Hy Vbar hD h s hs hi
  rw [localCount_eq (h𝒟.sound hD).lawful]
  simp [localStep, hs, hi]

/-- the count that is `Φ` of the data is the mean at a hand-over.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `p₀`, `Φ`: as in `localCount`

The result is `AxiomV0Hand`. -/
theorem localCount_hand {𝒟 : HierClass H A Ar} (h𝒟 : 𝒟.Rich) (p₀ : ℝ)
    (Φ : Multiset WayDatum → ℝ) : AxiomV0Hand (localCount p₀ Φ) 𝒟 := by
  rintro ι St Hy h _ ⟨Vbar, hD, rfl⟩ s μ hμ
  rw [localCount_eq (h𝒟.sound hD).lawful]
  simp [localStep, hμ]

/-- the count that is `Φ` of the data reads the data through `Φ`.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `p₀`, `Φ`: as in `localCount`

The result is `Reads`. -/
theorem localCount_reads {𝒟 : HierClass H A Ar} (h𝒟 : 𝒟.Rich) (p₀ : ℝ)
    (Φ : Multiset WayDatum → ℝ) : (localCount p₀ Φ).Reads p₀ 𝒟 Φ := by
  rintro ι St Hy h _ ⟨Vbar, hD, rfl⟩ s m hs
  rw [localCount_eq (h𝒟.sound hD).lawful]
  simp [localStep, hs.settled, hs.inside, hs.data]

/-- the count that is `Φ` of the data is at least 1, if `Φ` is, on good data.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `Vbar`: the hierarchy and the counts at the edge (implicit)
* `hC`: they are sound
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `Φ`: the function of the data (implicit)
* `hΦ`: it is at least 1 on good data
* `h`: the human
* `s`: the situation

The result is that inequality. -/
theorem one_le_localCount {Vbar : H → Sit ι St → ℝ} (hC : CountClass ι St Hy Vbar) {p₀ : ℝ}
    (hp : 0 < p₀) {Φ : Multiset WayDatum → ℝ}
    (hΦ : ∀ m : Multiset WayDatum, (∀ e ∈ m, e.Good) → 1 ≤ Φ m) (h : H) (s : Sit ι St) :
    1 ≤ localCount p₀ Φ ι St Hy Vbar h s := by
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    rw [localCount_eq hC.lawful]
    unfold localStep
    cases hμ : Hy.hand s with
    | some μ =>
      have hpr := hC.sound.hand_prob hμ
      refine (hpr.2.symm.trans (Meas.mass_eq_expect μ)).le.trans ?_
      exact Meas.expect_mono hpr.1 fun s' hs' => ih _ (hn ▸ hC.lawful.hand s μ hμ s' hs') s' rfl
    | none =>
      cases hi : Hy.atEdge s with
      | true => exact hC.one_le h s
      | false =>
        refine hΦ _ fun e he => ?_
        obtain ⟨h1, h2, h3, s', _, hr, h4⟩ := Hierarchy.of_mem_wayData hC hp hμ hi he
        exact ⟨h1, h2, h3, h4 ▸ ih _ (hn ▸ hr) s' rfl⟩

/-- **A count is determined by its function of the data.** A count with the given values at the
edge, which is the mean at a hand-over, and which agrees with `Φ` on good data is the count that is
`Φ` of the data, at every situation of the class.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`, `p₀`, `𝒟`: the count, the yardstick and the class (implicit)
* `h𝒟`: the class is rich
* `hp`: `0 < p₀`
* `Φ`: the function of the data (implicit)
* `hΦ`: it is at least 1 on good data
* `hedge`: the count has the given values at the edge
* `hhand`: it is the mean at a hand-over
* `hdata`: where a situation shows good data, the count is `Φ` of them
* `ι`, `St`, `Hy`, `Vbar`: a hierarchy with counts at the edge (implicit)
* `hD`: they are in the class

The result is that the two counts are equal on it. -/
theorem eq_localCount {F : HierCount ℝ ℝ H A Ar} {p₀ : ℝ} {𝒟 : HierClass H A Ar} (h𝒟 : 𝒟.Rich)
    (hp : 0 < p₀) {Φ : Multiset WayDatum → ℝ}
    (hΦ : ∀ m : Multiset WayDatum, (∀ e ∈ m, e.Good) → 1 ≤ Φ m) (hedge : AxiomV0Edge F 𝒟)
    (hhand : AxiomV0Hand F 𝒟) (hdata : ∀ (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ), F.On 𝒟 Hy h V →
        ∀ s m, Hy.Shows p₀ V h s m → (∀ e ∈ m, e.Good) → V s = Φ m)
    {Vbar : H → Sit ι St → ℝ} (hD : 𝒟 ι St Hy Vbar) :
    F ι St Hy Vbar = localCount p₀ Φ ι St Hy Vbar := by
  have hC := h𝒟.sound hD
  funext h s
  induction hn : Hy.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    have hV : F.On 𝒟 Hy h (F ι St Hy Vbar h) := ⟨Vbar, hD, rfl⟩
    cases hμ : Hy.hand s with
    | some μ =>
      rw [hhand _ _ Hy h _ hV s μ hμ,
        localCount_hand h𝒟 p₀ Φ _ _ Hy h _ ⟨Vbar, hD, rfl⟩ s μ hμ]
      exact Meas.expect_congr fun s' hs' => ih _ (hn ▸ hC.lawful.hand s μ hμ s' hs') s' rfl
    | none =>
      cases hi : Hy.atEdge s with
      | true =>
        rw [hedge _ _ Hy Vbar hD h s hμ hi, localCount_edge h𝒟 p₀ Φ _ _ Hy Vbar hD h s hμ hi]
      | false =>
        have e := Hierarchy.wayData_congr hC.lawful p₀ h hμ hi fun s' _ hr =>
          ih _ (hn ▸ hr) s' rfl
        have hs : Hy.Shows p₀ (localCount p₀ Φ ι St Hy Vbar h) h s
          (Hy.wayData p₀ (localCount p₀ Φ ι St Hy Vbar h) h s) := ⟨hμ, hi, rfl⟩
        rw [localCount_reads h𝒟 p₀ Φ _ _ Hy h _ ⟨Vbar, hD, rfl⟩ s _ hs]
        refine hdata _ _ Hy h _ hV s _ ⟨hμ, hi, e⟩ fun b hb => ?_
        obtain ⟨h1, h2, h3, s', _, _, h4⟩ := Hierarchy.of_mem_wayData hC hp hμ hi hb
        exact ⟨h1, h2, h3, h4 ▸ one_le_localCount hC hp hΦ h s'⟩

/-- the note's function of the data is at least 1 on good data.

* `ζ`, `ω`: the exponent and the discount rate
* `m`: the waypoints
* `hm`: their data are good

The result is `1 ≤ dataCount ζ ω m`. -/
theorem one_le_dataCount (ζ ω : ℝ) (m : Multiset WayDatum) (hm : ∀ e ∈ m, e.Good) :
    1 ≤ dataCount ζ ω m := by
  refine le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx => ?_)
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hx
  have g := hm e he
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_pos g.act_pos g.vol_pos).le _)
    (Real.rpow_nonneg (Meas.expect_nonneg g.wait.sub.1 fun d _ => (Real.exp_pos _).le) _))
    (zero_le_one.trans g.one_le)

/-- **The note's count is the count that is `dataCount` of the data.**

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `m`: the parameters of the metric
* `hp`: `0 < m.p₀`
* `Hy`, `Vbar`: a hierarchy with counts at the edge (implicit)
* `hD`: they are in the class

The result is that equality of functions. -/
theorem metricV_eq_localCount {𝒟 : HierClass H A Ar} (h𝒟 : 𝒟.Rich) (m : MetricPar)
    (hp : 0 < m.p₀) {Vbar : H → Sit ι St → ℝ} (hD : 𝒟 ι St Hy Vbar) :
    Hy.metricV m Vbar = localCount m.p₀ (dataCount m.ζ m.ωH) ι St Hy Vbar := by
  refine eq_localCount (F := compoundCount (termReal m.ζ) m.p₀ (expFactor m.ωH)) h𝒟 hp
    (one_le_dataCount m.ζ m.ωH) (fun _ _ Hy Vbar _ h s hs hi => Hy.count_edge _ _ _ Vbar h hs hi)
    ?_ ?_ hD
  · rintro _ _ Hy h _ ⟨Vbar, hD, rfl⟩ s μ hμ
    exact Hy.count_hand (h𝒟.sound hD).lawful.hand (h𝒟.sound hD).lawful.way _ _ _ Vbar h hμ
  · rintro _ _ Hy h _ ⟨Vbar, hD, rfl⟩ s D hs _
    rw [← hs.data]
    exact Hierarchy.metricV_eq_dataCount (h𝒟.sound hD) m hp h hs.settled hs.inside

end Local

end SafeAgents
