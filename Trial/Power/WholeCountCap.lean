import Trial.Power.WholeCountIff

/-!
# Trial: Four axioms on waits in the count replaced by one that names a capability

`countAxioms_iff_cap`: in the list (V0) to (V6) the four axioms `longer`, `someWait`, `exchange`
and `likelier` may be replaced by the one axiom `AxiomV4Cap`: the law of the wait until a waypoint
is read only through a capability `κ(μ)` that meets the axioms of level C (`IsCapability`), and a
larger capability counts more. The two lists hold for the same counts.

The difference is what is assumed: the four axioms speak only about counts, and the capability is a
result; `AxiomV4Cap` names it.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeCount

variable {H A Ar : Type} {𝒟 : HierClass H A Ar} {p₀ : ℝ} {F : HierCount ℝ ℝ H A Ar}

/-- the laws of the waits that a situation shows are laws of waits.

* `H`, `A`, `Ar`, `𝒟`, `p₀`, `F`: the class, the yardstick and the count (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `ι`, `St`, `Hy`, `h`, `V`: a hierarchy, a human and the count there (implicit)
* `hV`: it is that of `F`
* `s`, `m`: a situation and its data (implicit)
* `hs`: the situation shows them
* `e`: a waypoint (implicit)
* `he`: it is in `m`

The result is `IsWaitLaw e.law`. -/
theorem Hierarchy.Shows.isWaitLaw (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) {ι : Type} {St : ι → Type}
    {Hy : Hierarchy ℝ ℝ H A Ar ι St} {h : H} {V : Sit ι St → ℝ} (hV : F.On 𝒟 Hy h V)
    {s : Sit ι St} {m : Multiset WayDatum} (hs : Hy.Shows p₀ V h s m) {e : WayDatum}
    (he : e ∈ m) : IsWaitLaw e.law := by
  obtain ⟨_, hD, _⟩ := hV
  exact (Hy.of_mem_wayData (h𝒟.sound hD) hp hs.settled hs.inside (hs.data ▸ he)).2.2.1

/-- **The axiom with the capability gives the four axioms** (V4) and (V5) on the wait.

* `H`, `A`, `Ar`, `𝒟`, `p₀`, `F`: the class, the yardstick and the count (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `hF`: the axiom with the capability

The result is the conjunction of `AxiomV4Wait`, `AxiomV4Some`, `AxiomV4Subst`, `AxiomV5Prob`. -/
theorem AxiomV4Cap.parts (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (hF : AxiomV4Cap F p₀ 𝒟) :
    AxiomV4Wait F p₀ 𝒟 ∧ AxiomV4Some F p₀ 𝒟 ∧ AxiomV4Subst F p₀ 𝒟 ∧ AxiomV5Prob F p₀ 𝒟 := by
  obtain ⟨κ, hκ, hF⟩ := hF
  obtain ⟨ω, hω, hκ⟩ := (isCapability_iff κ).1 hκ
  have hd0 : ∀ d, 0 < expFactor ω d := fun d => Real.exp_pos _
  have sure : ∀ p d : ℝ, IsWaitLaw (p • Meas.pure d) → κ (p • Meas.pure d) = p * expFactor ω d :=
    fun p d h => by rw [hκ _ h, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
  refine ⟨?_, ⟨1, expFactor ω 1, one_pos, hd0 1, expFactor_le_one hω zero_le_one, ?_⟩, ?_, ?_⟩
  · intro ι St Hy h V hV k p d d' n s s' hd hs hs'
    have w := hs.isWaitLaw h𝒟 hp hV (Multiset.mem_cons_self _ _)
    have w' := hs'.isWaitLaw h𝒟 hp hV (Multiset.mem_cons_self _ _)
    obtain ⟨h1, h2⟩ := hF ι St Hy h V hV k _ _ n s' s hs' hs
    rw [sure _ _ w, sure _ _ w'] at h1 h2
    have hle : p * expFactor ω d' ≤ p * expFactor ω d := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd hω))) (nonneg_of_isWaitLaw w)
    exact hle.eq_or_lt.elim (fun e => (h1 e).le) fun e => (h2 e).le
  · intro ι St Hy h V hV k n s s' hs hs'
    have w := hs.isWaitLaw h𝒟 hp hV (Multiset.mem_cons_self _ _)
    have w' := hs'.isWaitLaw h𝒟 hp hV (Multiset.mem_cons_self _ _)
    refine ((hF ι St Hy h V hV k _ _ n s' s hs' hs).1 ?_).le
    rw [sure _ _ w', hκ _ w, Meas.expect_pure, expFactor_zero, mul_one]
  · intro ι St Hy h V hV k μ μ' ν n s s' t t' hs hs' e ht ht'
    have w := hs.isWaitLaw h𝒟 hp hV (Multiset.mem_cons_self _ _)
    have w' := hs'.isWaitLaw h𝒟 hp hV (Multiset.mem_cons_self _ _)
    have u := ht.isWaitLaw h𝒟 hp hV (Multiset.mem_cons_self _ _)
    have u' := ht'.isWaitLaw h𝒟 hp hV (Multiset.mem_cons_self _ _)
    have hk : κ μ = κ μ' := by
      rcases lt_trichotomy (κ μ) (κ μ') with h1 | h1 | h1
      · exact absurd e ((hF ι St Hy h V hV k _ _ n s s' hs hs').2 h1).ne
      · exact h1
      · exact absurd e.symm ((hF ι St Hy h V hV k _ _ n s' s hs' hs).2 h1).ne
    refine (hF ι St Hy h V hV k _ _ n t t' ht ht').1 ?_
    rw [hκ _ w, hκ _ w'] at hk
    rw [hκ _ u, hκ _ u', Meas.expect_add, Meas.expect_add, hk]
  · intro ι St Hy h V hV k p p' n s s' hpp hs hs'
    have w := hs.isWaitLaw h𝒟 hp hV (Multiset.mem_cons_self _ _)
    have w' := hs'.isWaitLaw h𝒟 hp hV (Multiset.mem_cons_self _ _)
    refine (hF ι St Hy h V hV k _ _ n s s' hs hs').2 ?_
    rwa [sure _ _ w, sure _ _ w', expFactor_zero, mul_one, mul_one]

/-- **The list with the capability in place of four axioms** (for review): a count meets the axioms
(V0) to (V6) exactly if it meets the eight that do not speak about the wait or the probability of
reaching a waypoint, and `AxiomV4Cap`.

* `H`, `A`, `Ar`: the humans, their actions and the robot's actions (implicit)
* `𝒟`: the class of hierarchies with counts at the edge (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `F`: the count on hierarchies

The result is the equivalence of the two lists. -/
theorem countAxioms_iff_cap (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (F : HierCount ℝ ℝ H A Ar) :
    CountAxioms F p₀ 𝒟 ↔ (∀ a : CountAxiom, a ≠ .longer → a ≠ .someWait → a ≠ .exchange →
      a ≠ .likelier → a.Holds F p₀ 𝒟) ∧ AxiomV4Cap F p₀ 𝒟 := by
  constructor
  · intro hF
    refine ⟨fun a _ _ _ _ => countAxioms_iff_holds.1 hF a, ?_⟩
    obtain ⟨m, hζ, hω, rfl, hV⟩ := (countAxioms_iff h𝒟 hp F).1 hF
    refine ⟨fun μ => Meas.expect μ (expFactor m.ωH),
      (isCapability_iff _).2 ⟨m.ωH, hω, fun _ _ => rfl⟩,
      fun ι St Hy h V hV' k μ μ' n s s' hs hs' => ?_⟩
    have w := hs.isWaitLaw h𝒟 hp hV' (Multiset.mem_cons_self _ _)
    obtain ⟨Vbar, hD, rfl⟩ := hV'
    have hC := h𝒟.sound hD
    have e : ∀ s D, Hy.Shows m.p₀ (F ι St Hy Vbar h) h s D →
        F ι St Hy Vbar h s = dataCount m.ζ m.ωH D := fun s D hs => by
      rw [hV ι St Hy Vbar hD] at hs ⊢
      rw [← hs.data]
      exact Hy.metricV_eq_dataCount hC m hp h hs.settled hs.inside
    obtain ⟨ha, hv, _, s₁, _, _, hl⟩ := Hy.of_mem_wayData hC hp hs.settled hs.inside
      (hs.data ▸ Multiset.mem_cons_self _ _)
    have h1 : (1 : ℝ) ≤ k.later := by
      have h2 := one_le_localCount hC hp (one_le_dataCount m.ζ m.ωH) h s₁
      rw [← metricV_eq_localCount h𝒟 m hp hD, ← hV ι St Hy Vbar hD] at h2
      exact h2.trans_eq hl.symm
    have hf : 0 < (k.act * k.vol) ^ (1 - m.ζ) := Real.rpow_pos_of_pos (mul_pos ha hv) _
    rw [e _ _ hs, e _ _ hs']
    simp only [dataCount, Multiset.map_cons, Multiset.sum_cons, termReal]
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    have h5 : Meas.expect μ (expFactor m.ωH) ^ m.ζ < Meas.expect μ' (expFactor m.ωH) ^ m.ζ :=
      Real.rpow_lt_rpow (capability_mem hω w).1 h hζ
    gcongr
  · rintro ⟨hF, hcap⟩
    obtain ⟨h1, h2, h3, h4⟩ := hcap.parts h𝒟 hp
    refine countAxioms_iff_holds.2 fun a => ?_
    cases a with
    | longer => exact h1
    | someWait => exact h2
    | exchange => exact h3
    | likelier => exact h4
    | _ => exact hF _ (by simp) (by simp) (by simp) (by simp)

end SafeAgents
