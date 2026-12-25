import Trial.Power.CompoundMetric
import Trial.Power.WholeAggForm
import Trial.Power.WholeLowReal

/-!
# Trial: the axioms on aggregate power characterise the note's level P, on hierarchies

For the axioms on profiles of `WholeAggRule.lean`.

* **An aggregate power on hierarchies** (`HierAgg`): for every finite type of players, every
  hierarchy and every level I (a power for each player at each situation), a value at each
  situation. The level I is an argument, so nothing about the levels below P is assumed.
* **(P0), local** (`WholeAgg.HasProfile`): the value at a situation is a function `Φ` of the profile
  there, the multiset of the pairs `(ω_h, I_h(s))`. The axioms (P1) to (P5) are axioms on `Φ`.
* **All profiles occur** (`exists_profile`), already at the edge of hierarchies with one node; there
  the note's own level I takes any values of at least 0, because the continuation counts are free
  (`exists_profile_metricI`). So an aggregate power determines `Φ` on profiles
  (`HasProfile.unique`), and the axioms are a property of the aggregate power.
* **`aggHierAxioms_iff`**: an aggregate power meets (P0) to (P5) if and only if, on every hierarchy
  with players and for every level I of at least 0, it is
  `P(s) = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h(s))` for one `ξ > 0`.
* **`AggHierAxioms.eq_metricP`**: at the note's level I it is the note's `metricP`.

What the theorem does not say: which `ξ`. It is a free parameter.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {D H A Ar ι : Type} {St : ι → Type}

/-- **An aggregate power on hierarchies**: for every finite type of players, every hierarchy (over
any tree and any states) and every level I, a value at each situation.

* `D`: the durations
* `A`, `Ar`: the humans' and the robot's actions

The result is the type of such functions; the arguments are the players, the tree, the states, the
hierarchy, the power of each player at each situation, and the situation. -/
def HierAgg (D A Ar : Type) : Type 1 :=
  ∀ (H : Type) [Fintype H] (ι : Type) (St : ι → Type), Hierarchy ℝ D H A Ar ι St →
    (H → Sit ι St → ℝ) → Sit ι St → ℝ

/-- **The profile of a situation**: the multiset of the pairs `(ω_h, I_h(s))` over all players.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `Hy`: the hierarchy, which has the numbers `ω_h = Hy.humans h`
* `I`: the power of each player at each situation
* `s`: the situation

The result is a multiset of pairs (weight, power). -/
def Hierarchy.profileAt [Fintype H] (Hy : Hierarchy ℝ D H A Ar ι St) (I : H → Sit ι St → ℝ)
    (s : Sit ι St) : Multiset (ℝ × ℝ) :=
  Finset.univ.val.map fun h => (Hy.humans h, I h s)

namespace WholeAgg

/-- the profile of a situation is a profile: there is a player, the weights are positive and the
powers are at least 0.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`, `[Nonempty H]`: finitely many players, and at least one
* `Hy`: the hierarchy (implicit)
* `hω`: every player stands for a positive number of humans
* `I`: the power of each player at each situation (implicit)
* `s`: the situation (implicit)
* `hI`: no power there is negative

The result is `IsProfile (Hy.profileAt I s)`. -/
theorem isProfile_profileAt [Fintype H] [Nonempty H] {Hy : Hierarchy ℝ D H A Ar ι St}
    (hω : ∀ h, 0 < Hy.humans h) {I : H → Sit ι St → ℝ} {s : Sit ι St} (hI : ∀ h, 0 ≤ I h s) :
    IsProfile (Hy.profileAt I s) where
  ne_zero e := by
    obtain ⟨h⟩ := ‹Nonempty H›
    have hm : (Hy.humans h, I h s) ∈ Hy.profileAt I s :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ_val h)
    rw [e] at hm
    exact Multiset.notMem_zero _ hm
  weight_pos q hq := by
    obtain ⟨h, _, rfl⟩ := Multiset.mem_map.1 hq
    exact hω h
  power_nonneg q hq := by
    obtain ⟨h, _, rfl⟩ := Multiset.mem_map.1 hq
    exact hI h

/-- the note's aggregate on the profile of a situation is `levelP`.

* `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Fintype H]`: finitely many players
* `ξ`: the exponent
* `Hy`: the hierarchy
* `I`: the power of each player at each situation
* `s`: the situation

The result is `aggOf ξ (Hy.profileAt I s) = levelP ξ Hy.humans fun h => I h s`. -/
theorem aggOf_profileAt [Fintype H] (ξ : ℝ) (Hy : Hierarchy ℝ D H A Ar ι St)
    (I : H → Sit ι St → ℝ) (s : Sit ι St) :
    aggOf ξ (Hy.profileAt I s) = levelP ξ Hy.humans fun h => I h s := by
  rw [aggOf, aggLow, Hierarchy.profileAt, Multiset.map_map]
  rfl

/-- **(P0), local: the aggregate power `P` is a function `Φ` of the profile.** Asked for hierarchies
with at least one player, positive numbers of humans and powers of at least 0.

* `D`, `A`, `Ar`: as in `HierAgg` (implicit)
* `P`: the aggregate power
* `Φ`: the function of the profile

The result is a proposition. -/
def HasProfile (P : HierAgg D A Ar) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
    (Hy : Hierarchy ℝ D H A Ar ι St), (∀ h, 0 < Hy.humans h) →
    ∀ I : H → Sit ι St → ℝ, (∀ h s, 0 ≤ I h s) → ∀ s, P H ι St Hy I s = Φ (Hy.profileAt I s)

/-- **The aggregate power of a function on profiles**: read the function at the profile of each
situation.

* `D`, `A`, `Ar`: as in `HierAgg` (implicit)
* `Φ`: the function of the profile

The result is an aggregate power (`hasProfile_profileAgg`). -/
def profileAgg (Φ : Multiset (ℝ × ℝ) → ℝ) : HierAgg D A Ar := fun _ _ _ _ Hy I s =>
  Φ (Hy.profileAt I s)

/-- **Every function on profiles belongs to an aggregate power.** So whatever is shown about
functions on profiles, the independence of the axioms for example, holds for aggregate powers on
hierarchies.

* `D`, `A`, `Ar`: as in `HierAgg` (implicit)
* `Φ`: the function of the profile

The result is `HasProfile (profileAgg Φ) Φ`. -/
theorem hasProfile_profileAgg (Φ : Multiset (ℝ × ℝ) → ℝ) :
    HasProfile (profileAgg Φ : HierAgg D A Ar) Φ := fun _ _ _ _ _ _ _ _ _ _ => rfl

/-- **The axioms on an aggregate power on hierarchies**: it is local, (P0), and its function of the
profile meets (P1) to (P5). (That function is unique on profiles, and every profile occurs:
`HasProfile.unique`, `exists_profile`.)

* `D`, `A`, `Ar`: as in `HierAgg` (implicit)
* `P`: the aggregate power

The result is a proposition. -/
def AggHierAxioms (P : HierAgg D A Ar) : Prop := ∃ Φ, HasProfile P Φ ∧ AggAxioms Φ

/-! ### All profiles occur -/

/-- **Every profile occurs**, at the edge of a timed hierarchy with one node.

* `D`, `A`, `Ar`: as in `Hierarchy`
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `h0`: the wait 0 is not negative
* `[Nonempty Ar]`: the robot has an action
* `m`: the profile
* `hm`: it is one

The result is the finite type of the players, the states, the hierarchy, the power of each player
(the same at all situations) and the situation. -/
theorem exists_profile (D A Ar : Type) [Zero D] [LE D] (h0 : (0 : D) ≤ 0) [Nonempty Ar]
    (m : Multiset (ℝ × ℝ)) (hm : IsProfile m) :
    ∃ (H : Type) (_ : Fintype H) (_ : Nonempty H) (St : Unit → Type)
      (Hy : Hierarchy ℝ D H A Ar Unit St) (I : H → ℝ) (s : Sit Unit St), Hy.Timed ∧
        Hy.IsEdge s ∧ (∀ h, 0 ≤ I h) ∧ Hy.profileAt (fun h _ => I h) s = m := by
  obtain ⟨l, rfl⟩ : ∃ l : List (ℝ × ℝ), (l : Multiset (ℝ × ℝ)) = m := Quot.exists_rep m
  obtain ⟨ar⟩ := ‹Nonempty Ar›
  have hlen : 0 < l.length := by
    refine List.length_pos_iff.2 fun e => hm.ne_zero ?_
    subst e
    rfl
  have hmem : ∀ i : Fin l.length, l.get i ∈ (l : Multiset (ℝ × ℝ)) := fun i =>
    Multiset.mem_coe.2 (List.get_mem l i)
  obtain ⟨lam, hlam⟩ : ∃ lam : Meas ℝ (D × ℝ), lam = Meas.pure (0, 0) := ⟨_, rfl⟩
  have hl : WholeLow.IsMoveLaw lam := by
    rw [hlam]
    exact WholeLow.isMoveLaw_pure h0 0
  have hs : ((0 : D), (0 : ℝ)) ∈ lam.support := by
    rw [hlam, Finsupp.mem_support_iff, Meas.pure, Finsupp.single_eq_same]
    exact one_ne_zero
  refine ⟨Fin l.length, inferInstance, ⟨⟨0, hlen⟩⟩, _,
    WholeLow.oneMoveHier (fun i => (l.get i).1) ar lam, fun i => (l.get i).2,
    [⟨(), some ⟨_, hs⟩⟩], WholeLow.oneMove_timed (fun i => hm.weight_pos _ (hmem i)) ar hl,
    ⟨rfl, rfl⟩, fun i => hm.power_nonneg _ (hmem i), ?_⟩
  show Finset.univ.val.map (fun i => ((l.get i).1, (l.get i).2)) = _
  rw [show (fun i => ((l.get i).1, (l.get i).2)) = l.get from rfl, Fin.univ_val_map,
    List.ofFn_get]

/-- **Every profile is one of the note's level I**, at the edge of a timed hierarchy with one node:
there the count is the continuation count, which is free.

* `A`, `Ar`: as in `Hierarchy`
* `[Nonempty Ar]`: the robot has an action
* `par`: the parameters of the note
* `hζ`: the exponent `ζ` is positive
* `m`: the profile
* `hm`: it is one

The result is the finite type of the players, the states, the hierarchy, continuation counts of at
least 1 and the situation. -/
theorem exists_profile_metricI (A Ar : Type) [Nonempty Ar] (par : MetricPar) (hζ : 0 < par.ζ)
    (m : Multiset (ℝ × ℝ)) (hm : IsProfile m) :
    ∃ (H : Type) (_ : Fintype H) (_ : Nonempty H) (St : Unit → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar Unit St) (Vbar : H → Sit Unit St → ℝ) (s : Sit Unit St),
        Hy.Timed ∧ (∀ h s, 1 ≤ Vbar h s) ∧ Hy.profileAt (Hy.metricI par Vbar) s = m := by
  obtain ⟨H, i1, i2, St, Hy, I, s, hT, hs, hI, e⟩ := exists_profile ℝ A Ar le_rfl m hm
  refine ⟨H, i1, i2, St, Hy, fun h _ => (2 : ℝ) ^ (par.ζ * I h), s, hT,
    fun h _ => Real.one_le_rpow one_le_two (mul_nonneg hζ.le (hI h)), ?_⟩
  rw [← e, Hierarchy.profileAt, Hierarchy.profileAt]
  refine Multiset.map_congr rfl fun h _ => ?_
  have e1 : Hy.metricI par (fun h _ => (2 : ℝ) ^ (par.ζ * I h)) h s = I h := by
    rw [Hierarchy.metricI, Hierarchy.metricV, Hy.count_edge _ _ _ _ _ hs.1 hs.2, levelI,
      Real.logb_rpow two_pos (by norm_num)]
    field_simp
  rw [e1]

/-- **The function of the profile is determined by the aggregate power.**

* `D`, `A`, `Ar`: as in `HierAgg` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `h0`: the wait 0 is not negative
* `[Nonempty Ar]`: the robot has an action
* `P`: the aggregate power (implicit)
* `Φ`, `Φ'`: two such functions (implicit)
* `h`, `h'`: both give `P`
* `m`: the profile
* `hm`: it is one

The result is `Φ m = Φ' m`. -/
theorem HasProfile.unique [Zero D] [LE D] (h0 : (0 : D) ≤ 0) [Nonempty Ar] {P : HierAgg D A Ar}
    {Φ Φ' : Multiset (ℝ × ℝ) → ℝ} (h : HasProfile P Φ) (h' : HasProfile P Φ')
    (m : Multiset (ℝ × ℝ)) (hm : IsProfile m) : Φ m = Φ' m := by
  obtain ⟨H, i1, i2, St, Hy, I, s, hT, _, hI, rfl⟩ := exists_profile D A Ar h0 m hm
  rw [← h H Unit St Hy hT.sound.humans_pos _ (fun h _ => hI h) s,
    ← h' H Unit St Hy hT.sound.humans_pos _ (fun h _ => hI h) s]

/-- **The axioms are a property of the aggregate power, not of the function picked for it**: they
hold if and only if there is a function of the profile and every such function meets them.

* `D`, `A`, `Ar`: as in `HierAgg` (implicit)
* `[Zero D]`, `[LE D]`: the durations, with 0 and an order
* `h0`: the wait 0 is not negative
* `[Nonempty Ar]`: the robot has an action
* `P`: the aggregate power

The result is the equivalence. -/
theorem aggHierAxioms_iff_all [Zero D] [LE D] (h0 : (0 : D) ≤ 0) [Nonempty Ar]
    (P : HierAgg D A Ar) :
    AggHierAxioms P ↔ (∃ Φ, HasProfile P Φ) ∧ ∀ Φ, HasProfile P Φ → AggAxioms Φ := by
  refine ⟨fun ⟨Φ, hΦ, h⟩ => ⟨⟨Φ, hΦ⟩, fun Φ' hΦ' => ?_⟩, fun ⟨⟨Φ, hΦ⟩, h⟩ => ⟨Φ, hΦ, h Φ hΦ⟩⟩
  obtain ⟨ξ, hξ, e⟩ := (aggAxioms_iff Φ).1 h
  exact (aggAxioms_iff Φ').2 ⟨ξ, hξ, fun m hm => (hΦ'.unique h0 hΦ m hm).trans (e m hm)⟩

/-! ### The characterisation -/

/-- **The axioms characterise the note's level P on hierarchies**: an aggregate power meets the
axioms if and only if there is one `ξ > 0` such that on every hierarchy with at least one player
and positive numbers of humans, for every level I of at least 0,
`P(s) = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h(s))`.

* `D`, `A`, `Ar`: as in `HierAgg` (implicit)
* `P`: the aggregate power

The result is the equivalence. -/
theorem aggHierAxioms_iff (P : HierAgg D A Ar) : AggHierAxioms P ↔ ∃ ξ : ℝ, 0 < ξ ∧
    ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ D H A Ar ι St), (∀ h, 0 < Hy.humans h) →
      ∀ I : H → Sit ι St → ℝ, (∀ h s, 0 ≤ I h s) →
        ∀ s, P H ι St Hy I s = levelP ξ Hy.humans fun h => I h s := by
  constructor
  · rintro ⟨Φ, hΦ, h⟩
    obtain ⟨ξ, hξ, e⟩ := (aggAxioms_iff Φ).1 h
    refine ⟨ξ, hξ, fun H _ _ ι St Hy hω I hI s => ?_⟩
    rw [hΦ H ι St Hy hω I hI s, e _ (isProfile_profileAt hω fun h => hI h s),
      aggOf_profileAt]
  · rintro ⟨ξ, hξ, e⟩
    exact ⟨aggOf ξ, fun H _ _ ι St Hy hω I hI s => by
      rw [e H ι St Hy hω I hI s, aggOf_profileAt],
      (aggAxioms_iff _).2 ⟨ξ, hξ, fun _ _ => rfl⟩⟩

/-- **The note's level P as an aggregate power on hierarchies.**

* `D`, `A`, `Ar`: as in `HierAgg` (implicit)
* `ξ`: the exponent

The result is the function `−(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h(s))`; at the note's level I it is
`metricP`. -/
noncomputable def noteAgg (ξ : ℝ) : HierAgg D A Ar := fun _ _ _ _ Hy I s =>
  levelP ξ Hy.humans fun h => I h s

/-- **The note's level P meets the axioms**, for every `ξ > 0`.

* `D`, `A`, `Ar`: as in `HierAgg` (implicit)
* `ξ`: the exponent (implicit)
* `hξ`: it is positive

The result is `AggHierAxioms (noteAgg ξ)`. -/
theorem noteAgg_axioms {ξ : ℝ} (hξ : 0 < ξ) : AggHierAxioms (noteAgg ξ : HierAgg D A Ar) :=
  (aggHierAxioms_iff _).2 ⟨ξ, hξ, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- **At the note's level I, an aggregate power that meets the axioms is the note's `metricP`**, on
every hierarchy with lawful ranks and sound data.

* `A`, `Ar`: as in `HierAgg` (implicit)
* `P`: the aggregate power (implicit)
* `h`: it meets the axioms

The result is a number `ξ > 0` such that, for all parameters of the note with this `ξ`, with
`ζ > 0` and with a yardstick `p₀` that is not negative, and for all continuation counts of at
least 1, `P` at the note's level I is `metricP`. -/
theorem AggHierAxioms.eq_metricP {P : HierAgg ℝ A Ar} (h : AggHierAxioms P) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ (H : Type) [Fintype H] [Nonempty H] (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St), Hy.Lawful → Hy.Sound → ∀ m : MetricPar, m.ξ = ξ →
        0 < m.ζ → 0 ≤ m.p₀ → ∀ Vbar : H → Sit ι St → ℝ, (∀ h s, 1 ≤ Vbar h s) →
          ∀ s, P H ι St Hy (Hy.metricI m Vbar) s = Hy.metricP m Vbar s := by
  obtain ⟨ξ, hξ, e⟩ := (aggHierAxioms_iff P).1 h
  refine ⟨ξ, hξ, fun H _ _ ι St Hy hl hs m hm hζ hp Vbar hV s => ?_⟩
  subst hm
  exact e H ι St Hy hs.humans_pos _
    (fun h s => Hierarchy.metricI_nonneg hl hs hp hζ hV h s) s

/-! ### The logarithm in level I is a unit -/

/-- **A common factor on the capabilities is a shift of level I**: with the factor `k` on `V^(1/ζ)`,
the level `I = (1/ζ) log₂ V` rises by `log₂ k`. This is how the ratio axiom (P3) reads in terms of
the counts.

* `ζ`: the exponent (implicit)
* `hζ`: it is not 0
* `k`: the factor (implicit)
* `hk`: it is positive
* `V`: the count (implicit)
* `hV`: it is positive

The result is `levelI ζ (k ^ ζ * V) = levelI ζ V + log₂ k`. -/
theorem levelI_factor {ζ : ℝ} (hζ : ζ ≠ 0) {k : ℝ} (hk : 0 < k) {V : ℝ} (hV : 0 < V) :
    levelI ζ (k ^ ζ * V) = levelI ζ V + Real.logb 2 k := by
  rw [levelI, levelI, Real.logb_mul (Real.rpow_pos_of_pos hk ζ).ne' hV.ne',
    Real.logb_rpow_eq_mul_logb_of_pos hk]
  field_simp
  ring

end WholeAgg

end SafeAgents
