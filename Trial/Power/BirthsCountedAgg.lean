import Trial.Power.BirthsNumbersLists
import Trial.Rules.HierBirths

/-!
# Aggregate power with situation-dependent effective weights

The old profile in `WholeAggHier` uses the fixed numbers `Hy.humans h`. For
`OpenHier.countedLow`, the profile must instead use the effective numbers
`w s h u`, where `s` is the evaluation and `u` the situation whose power is
aggregated. This file states the (P0)--(P5) characterisation on that profile,
and the weaker characterisation with a divisor. A single profile function for
all `s` and `u` makes the exponent (and divisor function) common to all situations.
-/

namespace SafeAgents
namespace Counted

open WholeAgg WholeLow Births

variable {S : Type}

/-- The effective profile at `u`, seen from the evaluation `s`. -/
def profile {H : Type} [Fintype H] (w : S → H → S → ℝ) (I : H → S → ℝ)
    (s u : S) : Multiset (ℝ × ℝ) :=
  Finset.univ.val.map fun h => (w s h u, I h u)

/-- An aggregate power for every finite player type, with effective weights
that may depend on both the evaluation and the situation. -/
def Agg (S : Type) : Type 1 :=
  ∀ (H : Type) [Fintype H], (S → H → S → ℝ) → (H → S → ℝ) → S → S → ℝ

/-- **(P0) for effective profiles.** The same function `Φ` is used at every
evaluation and situation. Only nonempty profiles with positive effective
weights and nonnegative powers are in the domain of the old axioms. -/
def HasProfile (P : Agg S) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (H : Type) [Fintype H] [Nonempty H] (w : S → H → S → ℝ) (I : H → S → ℝ)
    (s u : S), (∀ h, 0 < w s h u) → (∀ h, 0 ≤ I h u) →
    P H w I s u = Φ (profile w I s u)

/-- **(P0)--(P5) for situation-dependent effective weights.** -/
def Axioms (P : Agg S) : Prop :=
  ∃ Φ, HasProfile P Φ ∧ AggAxioms Φ

/-- The weaker list leaving a divisor: (P1), (P3), (P4), and (P2) for equal numbers. -/
def NumbersAxioms (P : Agg S) : Prop :=
  ∃ Φ, HasProfile P Φ ∧ (EqualNumbers Φ ∧ AxiomNoComp Φ)

/-- The list singling out the total: the common divisor axioms, separability
for all groups, and the unit. -/
def TotalAxioms (P : Agg S) : Prop :=
  ∃ Φ, HasProfile P Φ ∧
    ((EqualNumbers Φ ∧ AxiomNoComp Φ) ∧ AxiomSeparable Φ ∧ AxiomUnit Φ)

/-- The list singling out the mean: the common divisor axioms and the value of
a group of equals. -/
def MeanAxioms (P : Agg S) : Prop :=
  ∃ Φ, HasProfile P Φ ∧ ((EqualNumbers Φ ∧ AxiomNoComp Φ) ∧ AxiomEquals Φ)

/-- The sum with situation-dependent effective weights. -/
noncomputable def sum (ξ : ℝ) : Agg S :=
  fun _ _ w I s u => levelP ξ (fun h => w s h u) (fun h => I h u)

/-- A sum divided by a function of the total effective number at `s` and `u`. -/
noncomputable def divided (ξ : ℝ) (d : ℝ → ℝ) : Agg S :=
  fun _ _ w I s u => dividedBy ξ d (profile w I s u)

/-- An effective profile with positive weights and nonnegative powers is a
profile in the sense of `WholeAgg`. -/
theorem isProfile_profile {H : Type} [Fintype H] [Nonempty H]
    {w : S → H → S → ℝ} {I : H → S → ℝ} {s u : S}
    (hw : ∀ h, 0 < w s h u) (hI : ∀ h, 0 ≤ I h u) :
    IsProfile (profile w I s u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e
    obtain ⟨h⟩ := ‹Nonempty H›
    have hm : (w s h u, I h u) ∈ profile w I s u :=
      Multiset.mem_map_of_mem _ (Finset.mem_univ_val h)
    rw [e] at hm
    exact Multiset.notMem_zero _ hm
  · intro q hq
    obtain ⟨h, _, rfl⟩ := Multiset.mem_map.1 hq
    exact hw h
  · intro q hq
    obtain ⟨h, _, rfl⟩ := Multiset.mem_map.1 hq
    exact hI h

/-- The profile formula is exactly `levelP` of the effective weights. -/
theorem aggOf_profile (ξ : ℝ) {H : Type} [Fintype H]
    (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) :
    aggOf ξ (profile w I s u) = levelP ξ (fun h => w s h u) (fun h => I h u) := by
  rw [aggOf, aggLow, profile, Multiset.map_map]
  rfl

/-- Every ordinary profile occurs as an effective profile at any prescribed
pair of situations. -/
theorem exists_profile (m : Multiset (ℝ × ℝ)) (hm : IsProfile m) (s u : S) :
    ∃ (H : Type) (_ : Fintype H) (_ : Nonempty H)
      (w : S → H → S → ℝ) (I : H → S → ℝ),
      (∀ h, 0 < w s h u) ∧ (∀ h, 0 ≤ I h u) ∧ profile w I s u = m := by
  obtain ⟨l, rfl⟩ : ∃ l : List (ℝ × ℝ), (l : Multiset (ℝ × ℝ)) = m := Quot.exists_rep m
  have hlen : 0 < l.length :=
    List.length_pos_iff.2 fun e => hm.ne_zero (by subst e; rfl)
  refine ⟨Fin l.length, inferInstance, ⟨⟨0, hlen⟩⟩,
    fun _ h _ => (l.get h).1, fun h _ => (l.get h).2, ?_, ?_, ?_⟩
  · intro h
    exact hm.weight_pos _ (Multiset.mem_coe.2 (List.get_mem l h))
  · intro h
    exact hm.power_nonneg _ (Multiset.mem_coe.2 (List.get_mem l h))
  · show Finset.univ.val.map (fun h : Fin l.length => ((l.get h).1, (l.get h).2)) = (l : Multiset (ℝ × ℝ))
    rw [show (fun h : Fin l.length => ((l.get h).1, (l.get h).2)) = l.get from rfl,
      Fin.univ_val_map, List.ofFn_get]

/-- On ordinary profiles, the profile function in (P0) is unique. -/
theorem HasProfile.unique {P : Agg S} {Φ Φ' : Multiset (ℝ × ℝ) → ℝ}
    (h : HasProfile P Φ) (h' : HasProfile P Φ') (m : Multiset (ℝ × ℝ))
    (hm : IsProfile m) (s u : S) : Φ m = Φ' m := by
  obtain ⟨H, _, _, w, I, hw, hI, e⟩ := exists_profile m hm s u
  rw [← e, ← h H w I s u hw hI, ← h' H w I s u hw hI]

/-- **The sum characterisation for situation-dependent effective weights.**
The common profile function in (P0) is essential: it makes one `ξ` serve at
every evaluation and situation. -/
theorem axioms_iff (P : Agg S) :
    Axioms P ↔ ∃ ξ : ℝ, 0 < ξ ∧
      ∀ (H : Type) [Fintype H] [Nonempty H] (w : S → H → S → ℝ) (I : H → S → ℝ)
        (s u : S), (∀ h, 0 < w s h u) → (∀ h, 0 ≤ I h u) →
        P H w I s u = sum ξ H w I s u := by
  constructor
  · rintro ⟨Φ, hΦ, hA⟩
    obtain ⟨ξ, hξ, e⟩ := (aggAxioms_iff Φ).1 hA
    refine ⟨ξ, hξ, fun H _ _ w I s u hw hI => ?_⟩
    rw [hΦ H w I s u hw hI, e _ (isProfile_profile hw hI), aggOf_profile]
    rfl
  · rintro ⟨ξ, hξ, e⟩
    refine ⟨aggOf ξ, ?_, (aggAxioms_iff _).2 ⟨ξ, hξ, fun _ _ => rfl⟩⟩
    intro H _ _ w I s u hw hI
    rw [e H w I s u hw hI]
    exact (aggOf_profile ξ w I s u).symm

/-- **The divisor characterisation for situation-dependent effective weights.**
Here the divisor at `s` and `u` is `d (∑ h, w s h u)`; an arbitrary additional
argument `n s u` is not covered by (P0) on the effective profile alone. -/
theorem numbersAxioms_iff (P : Agg S) :
    NumbersAxioms P ↔ ∃ (ξ : ℝ) (d : ℝ → ℝ), 0 < ξ ∧
      (∀ N, 0 < N → 0 < d N) ∧
      ∀ (H : Type) [Fintype H] [Nonempty H] (w : S → H → S → ℝ) (I : H → S → ℝ)
        (s u : S), (∀ h, 0 < w s h u) → (∀ h, 0 ≤ I h u) →
        P H w I s u = divided ξ d H w I s u := by
  constructor
  · rintro ⟨Φ, hΦ, hA⟩
    obtain ⟨ξ, d, hξ, hd, e⟩ := (numbers_iff Φ).1 hA
    refine ⟨ξ, d, hξ, hd, fun H _ _ w I s u hw hI => ?_⟩
    rw [hΦ H w I s u hw hI, e _ (isProfile_profile hw hI)]
    rfl
  · rintro ⟨ξ, d, hξ, hd, e⟩
    refine ⟨dividedBy ξ d, ?_, (numbers_iff _).2 ⟨ξ, d, hξ, hd, fun _ _ => rfl⟩⟩
    intro H _ _ w I s u hw hI
    rw [e H w I s u hw hI]
    rfl

/-- The exponent in the sum characterisation is unique as soon as one pair of
situations is available. -/
theorem sum_unique {P : Agg S} {ξ ξ' : ℝ}
    (h : ∀ (H : Type) [Fintype H] [Nonempty H] (w : S → H → S → ℝ) (I : H → S → ℝ)
      (s u : S), (∀ h, 0 < w s h u) → (∀ h, 0 ≤ I h u) →
      P H w I s u = sum ξ H w I s u)
    (h' : ∀ (H : Type) [Fintype H] [Nonempty H] (w : S → H → S → ℝ) (I : H → S → ℝ)
      (s u : S), (∀ h, 0 < w s h u) → (∀ h, 0 ≤ I h u) →
      P H w I s u = sum ξ' H w I s u)
    (s u : S) : ξ = ξ' := by
  apply aggOf_unique
  intro m hm
  obtain ⟨H, _, _, w, I, hw, hI, e⟩ := exists_profile m hm s u
  rw [← e]
  calc
    aggOf ξ (profile w I s u) = sum ξ H w I s u := aggOf_profile ξ w I s u
    _ = P H w I s u := (h H w I s u hw hI).symm
    _ = sum ξ' H w I s u := h' H w I s u hw hI
    _ = aggOf ξ' (profile w I s u) := (aggOf_profile ξ' w I s u).symm

/-! ### Bridge to `OpenHier.countedLow` -/

variable {H A Ar ι : Type} {St : ι → Type}

/-- The present power whose powerlessness is `countedLow` with divisor one. -/
noncomputable def openHierPower [Fintype H] (N : OpenHier H A Ar ι St)
    (w : Sit ι St → H → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St) : ℝ :=
  levelP N.par.ξ (fun h => w s h u) (fun h => levelI N.par.ζ (N.V p h u))

/-- The sum formula is the present power of `countedLow` with divisor one. -/
theorem openHierPower_eq_sum [Fintype H] (N : OpenHier H A Ar ι St)
    (w : Sit ι St → H → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St) :
    openHierPower N w p s u =
      sum N.par.ξ (H := H) w (fun h u => levelI N.par.ζ (N.V p h u)) s u :=
  rfl

/-- A positive effective weight of one player makes the sum positive when all
weights are nonnegative. -/
theorem openHierSum_pos [Fintype H] (N : OpenHier H A Ar ι St)
    (w : Sit ι St → H → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St) (h₀ : H) (hw₀ : 0 < w s h₀ u)
    (hw : ∀ h, 0 ≤ w s h u) :
    0 < ∑ h, w s h u * (2 : ℝ) ^ (-(N.par.ξ * levelI N.par.ζ (N.V p h u))) := by
  exact Finset.sum_pos'
    (fun h _ => mul_nonneg (hw h) (Real.rpow_nonneg two_pos.le _))
    ⟨h₀, Finset.mem_univ _,
      mul_pos hw₀ (Real.rpow_pos_of_pos two_pos _)⟩

/-- **Bridge to batch 122.** With divisor one and a positive weighted sum,
`countedLow` is `2 ^ (-η P)` for the effective-profile power above. -/
theorem countedLow_eq_lowOf_openHierPower [Fintype H] (N : OpenHier H A Ar ι St)
    (w : Sit ι St → H → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St)
    (hpos : 0 < ∑ h, w s h u * (2 : ℝ) ^ (-(N.par.ξ * levelI N.par.ζ (N.V p h u)))) :
    N.countedLow w (fun _ _ => 1) p s u = lowOf N.par.η (openHierPower N w p s u) := by
  have e : ∀ x : ℝ, 0 < x → (x / 1) ^ (N.par.η / N.par.ξ) =
      (2 : ℝ) ^ (-(N.par.η * (-(1 / N.par.ξ) * Real.logb 2 x))) := fun x hx => by
    rw [div_one, show -(N.par.η * (-(1 / N.par.ξ) * Real.logb 2 x)) =
      Real.logb 2 x * (N.par.η / N.par.ξ) by ring, Real.rpow_mul two_pos.le,
      Real.rpow_logb two_pos (by norm_num) hx]
  unfold OpenHier.countedLow openHierPower levelP lowOf
  exact e _ hpos

end Counted
end SafeAgents
