import Trial.Steer.StrategicJointPrevSim
import Trial.Steer.StrategicRange

/-!
# Which lists of steerabilities a fleet can have (plan task 4.5, part (A))

Observation 1 of the steerability note transfers the characterisation of present aggregate power to
fleets by renaming, and says that its proof only uses that the aggregated quantities range over all
reals.  In `SafeAgents/Steer/StrategicFleetAxioms.lean` a fleet functional is therefore a function
`Φ` on lists of reals, and `D` is the set of the values that a robot's steerability can take.  This
file says which lists are the steerabilities of a fleet.

* **`S⁺_r` with `ζ′₊ > 1`**, the exponents that Observation 1 gives: every list of reals
  (`exists_fleet_attSteer`).  So for F⁺ the axioms on `D = ℝ` speak of fleets only, and
  `fleetSumForm_iff` and `fleet_iff` (`SafeAgents/Steer/StrategicFleetSuff.lean`) are the claim of
  the observation.
* **`S_r`, the standard steerability**: exactly the lists of numbers `≤ 0` (`fleet_steerR_iff`), for
  capabilities `> 0`.  So the sentence of the note does not cover F (`FleetSteerRAllReals`,
  `not_FleetSteerRAllReals`): there `D = (−∞, 0]`.

The fleets are product fleets, in which the overseer steers each robot by itself.
-/

namespace SafeAgents

namespace Steerability

open StratSetting

/-- every real number is the attainment functional of some capabilities, with any large number of
cells.

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `1 < ζ′₊`
* `v`: the value

The result is a number `k₀` such that for every `k ≥ k₀` there are `k` capabilities of a partition
with `steerAtt ζ′₊ p = v`. -/
theorem exists_attCaps_value (ζp : ℝ) (hζ : 1 < ζp) (v : ℝ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ p : List ℝ, p.length = k ∧ PartAttCaps p ∧ steerAtt ζp p = v := by
  obtain ⟨k₀, s, h1, h2, h3⟩ := attSteer_values_univ ζp hζ v
  have h4 := partAttCaps_of_wfSupp s h1.supp 0 (by rw [h2]; exact one_pos)
  rw [attSteer] at h3
  generalize (s.robots.getD 0 []).map s.attCap = p at h3 h4
  refine ⟨p.length, fun k hk => ⟨p ++ List.replicate (k - p.length) 0, ?_,
    ⟨fun x hx => ?_, ?_⟩, ?_⟩⟩
  · rw [List.length_append, List.length_replicate]
    omega
  · rcases List.mem_append.1 hx with h | h
    · exact h4.1 x h
    · rw [List.eq_of_mem_replicate h]
      exact ⟨le_rfl, zero_le_one⟩
  · simpa using h4.2
  · rw [← h3, steerAtt, steerAtt, List.map_append, List.sum_append, List.map_replicate,
      Real.zero_rpow (by linarith), List.sum_replicate, smul_zero, add_zero]

/-- one number of cells for all values of a list.

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `1 < ζ′₊`
* `v`: the list of the values

The result is `k₀` such that for every `k ≥ k₀` every member of `v` is the value of `k` capabilities
of a partition. -/
theorem exists_attCaps_values (ζp : ℝ) (hζ : 1 < ζp) (v : List ℝ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ v, ∃ p : List ℝ, p.length = k ∧ PartAttCaps p ∧
      steerAtt ζp p = x := by
  induction v with
  | nil => exact ⟨0, by simp⟩
  | cons a v ih =>
    obtain ⟨k₁, h1⟩ := ih
    obtain ⟨k₂, h2⟩ := exists_attCaps_value ζp hζ a
    refine ⟨max k₁ k₂, fun k hk x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | h
    · exact h2 k ((le_max_right _ _).trans hk)
    · exact h1 k ((le_max_left _ _).trans hk) x h

/-- a list of values, each of which is that of some object, is the list of the values of a list of
objects.

* `A`: the objects
* `P`: the property asked of them
* `f`: the value of an object
* `v`: the list of values
* `h`: the hypothesis that every member of `v` is the value of an object with `P`

The result is a list `l` of objects with `P` and `l.map f = v`. -/
theorem exists_list_map_eq {A : Type} (P : A → Prop) (f : A → ℝ) (v : List ℝ)
    (h : ∀ x ∈ v, ∃ a, P a ∧ f a = x) : ∃ l : List A, (∀ a ∈ l, P a) ∧ l.map f = v := by
  induction v with
  | nil => exact ⟨[], by simp⟩
  | cons x v ih =>
    obtain ⟨a, ha, rfl⟩ := h x (by simp)
    obtain ⟨l, h1, rfl⟩ := ih fun y hy => h y (by simp [hy])
    exact ⟨a :: l, fun b hb => (List.mem_cons.1 hb).elim (fun h => h ▸ ha) (h1 b), rfl⟩

/-- **for `ζ′₊ > 1` every list of reals is the list of the attainment steerabilities of a fleet.**

* `ζp`: the parameter `ζ′₊`
* `hζ`: the hypothesis `1 < ζ′₊`
* `v`: the values, one for each robot

The result is a product fleet with `S⁺_r = v_r` for every robot `r`; it satisfies its laws at the
outcomes that occur. -/
theorem exists_fleet_attSteer (ζp : ℝ) (hζ : 1 < ζp) (v : List ℝ) :
    ∃ (k : ℕ) (s : StratSetting ℝ (List (Fin k)) (List (Fin k))), s.WFSupp ∧
      (s.robots.map fun cells => steerAtt ζp (cells.map s.attCap)) = v := by
  obtain ⟨k, hk⟩ := exists_attCaps_values ζp hζ v
  have h1 : ∀ x ∈ v, ∃ s : StratSetting ℝ (Fin k) (Fin k), (s.WF ∧ s.robots.length = 1) ∧
      attSteer ζp s 0 = x := by
    intro x hx
    obtain ⟨p, rfl, hp, h2⟩ := hk k le_rfl x hx
    obtain ⟨s, h3, h4, h5⟩ := exists_setting_attCaps p hp
    exact ⟨s, ⟨h3, h4⟩, by rw [attSteer, h5, h2]⟩
  obtain ⟨ss, hss, rfl⟩ := exists_list_map_eq _ _ v h1
  refine ⟨k, StratSetting.prod ss, wfSupp_prod ss fun s hs => ⟨(hss s hs).1.supp, (hss s hs).2⟩, ?_⟩
  have h2 := attCaps_prod ss (fun s hs => (hss s hs).1.strats_ne)
    fun s hs σ hσ => ((hss s hs).1.law_prob σ hσ).2
  have h3 := congrArg (List.map (steerAtt ζp)) h2
  rw [List.map_map, List.map_map] at h3
  refine h3.trans (List.map_congr_left fun s _ => ?_)
  rw [attSteer, getD_zero_eq_headD]
  rfl

/-- **the lists of the standard steerabilities of fleets are exactly the lists of numbers `≤ 0`**,
for prevention capabilities `> 0`.

* `ζ'`: the parameter of the functional
* `hζ`: the hypothesis `0 < ζ′`
* `v`: the values, one for each robot

The result is: some fleet that satisfies its laws at the outcomes that occur and has prevention
capabilities `> 0` has `S_r = v_r` for every robot `r`, iff all `v_r ≤ 0`.  Robots with two
behaviours suffice. -/
theorem fleet_steerR_iff (ζ' : ℝ) (hζ : 0 < ζ') (v : List ℝ) :
    (∃ (Str Ω : Type) (s : StratSetting ℝ Str Ω), s.WFSupp ∧
        (∀ cells ∈ s.robots, ∀ c ∈ cells, 0 < s.prevCap c) ∧
        (s.robots.map fun cells => steer ζ' (cells.map s.prevCap)) = v)
      ↔ ∀ x ∈ v, x ≤ 0 := by
  constructor
  · rintro ⟨Str, Ω, s, hs, hq, rfl⟩ x hx
    obtain ⟨cells, hc, rfl⟩ := List.mem_map.1 hx
    refine (prop2a_real ζ' hζ _ fun y hy => ?_).1
    obtain ⟨c, hcc, rfl⟩ := List.mem_map.1 hy
    exact ⟨hq cells hc c hcc, (cap_mem_unit s hs _).2⟩
  · intro hv
    have h1 : ∀ x ∈ v, ∃ s : StratSetting ℝ (Fin 2) (Fin 2), (s.WF ∧ s.robots.length = 1 ∧
        ∀ c ∈ s.robots.getD 0 [], 0 < s.prevCap c) ∧ steerR ζ' s 0 = x := by
      intro x hx
      obtain ⟨s, h2, h3, h4, h5⟩ := (steerR_values ζ' hζ).2 x (hv x hx)
      exact ⟨s, ⟨h2, h3, h4⟩, h5⟩
    obtain ⟨ss, hss, rfl⟩ := exists_list_map_eq _ _ v h1
    have h2 := prevCaps_prod ss (fun s hs => (hss s hs).1.strats_ne)
      fun s hs σ hσ => ((hss s hs).1.law_prob σ hσ).2
    refine ⟨_, _, StratSetting.prod ss, wfSupp_prod ss fun s hs =>
      ⟨(hss s hs).1.supp, (hss s hs).2.1⟩, fun cells hc c hcc => ?_, ?_⟩
    · have h3 := List.mem_map_of_mem (f := fun cells => cells.map (StratSetting.prod ss).prevCap) hc
      rw [h2] at h3
      obtain ⟨s, hs, h4⟩ := List.mem_map.1 h3
      have h5 := List.mem_map_of_mem (f := (StratSetting.prod ss).prevCap) hcc
      rw [← h4] at h5
      obtain ⟨c', hc', h6⟩ := List.mem_map.1 h5
      rw [← h6]
      exact (hss s hs).2.2 c' (by rwa [getD_zero_eq_headD])
    · have h3 := congrArg (List.map (steer ζ')) h2
      rw [List.map_map, List.map_map] at h3
      refine h3.trans (List.map_congr_left fun s _ => ?_)
      rw [steerR, getD_zero_eq_headD]
      rfl

/-- **the range claim of Observation 1, read for the standard steerability**: the values that F
aggregates "range over all reals", that is, every list of reals is the list of the steerabilities
`S_r` of some fleet, for every `ζ′ > 0`.

The definition has no arguments.  The result is this closed statement, which is false
(`not_FleetSteerRAllReals`).  Its counterpart for `S⁺_r` is true (`exists_fleet_attSteer`). -/
def FleetSteerRAllReals : Prop :=
  ∀ ζ' : ℝ, 0 < ζ' → ∀ v : List ℝ, ∃ (Str Ω : Type) (s : StratSetting ℝ Str Ω), s.WFSupp ∧
    (∀ cells ∈ s.robots, ∀ c ∈ cells, 0 < s.prevCap c) ∧
    (s.robots.map fun cells => steer ζ' (cells.map s.prevCap)) = v

/-- **the standard steerabilities do not range over all reals**: no robot has `S_r = 1`.

The result is the negation of `FleetSteerRAllReals`; the theorem has no arguments. -/
theorem not_FleetSteerRAllReals : ¬ FleetSteerRAllReals := fun h => by
  have h1 := (fleet_steerR_iff 1 one_pos [1]).1 (h 1 one_pos [1]) 1 (by simp)
  norm_num at h1

end Steerability

end SafeAgents
