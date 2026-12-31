import Trial.Power.BirthsCountedAgg
import Trial.Power.BirthsCountedMean
import Trial.Power.BirthsFamilies

/-!
# Situation-dependent counting with a power-of-numbers divisor

This file proves two common-profile generalisations: the exact divided-value
form of the equal-numbers/no-compensation list with divisor `N ^ θ`, and the
five-axiom `Births.power_family` ranking characterisation. It transfers the
population-ethics verdicts of `Trial/Power/BirthsDemandsPower.lean` and extends
the `countedLow` bridge from divisor one to an arbitrary situation-dependent
divisor.
-/

namespace SafeAgents.Counted

open WholeAgg WholeLow Births

variable {S : Type}

/-- The total effective number in a profile is the sum of its weights. -/
theorem profile_size {H : Type} [Fintype H] (w : S → H → S → ℝ) (I : H → S → ℝ)
    (s u : S) : Births.size (profile w I s u) = ∑ h, w s h u := by
  rw [Births.size, profile, Multiset.map_map]
  rfl

/-- The powerlessness sum of an effective profile is the finite weighted sum (power form). -/
theorem aggLow_profile_pow (ξ : ℝ) {H : Type} [Fintype H]
    (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) :
    aggLow ξ (profile w I s u) =
      ∑ h, w s h u * (2 : ℝ) ^ (-(ξ * I h u)) := by
  rw [aggLow, profile, Multiset.map_map]
  rfl

/-- Converting a positive powerlessness sum at exponent `ξ` to powerlessness at
 exponent `η` raises it to `η / ξ`. -/
theorem lowOf_levelL_div {ξ η x : ℝ} (hx : 0 < x) :
    lowOf η (levelL ξ x) = x ^ (η / ξ) := by
  rw [lowOf, levelL,
    show -(η * (-(1 / ξ) * Real.logb 2 x)) = Real.logb 2 x * (η / ξ) by ring,
    Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hx]

/-- The divided aggregate has the divided profile value as its common profile
function, independently of the evaluation and the situation. -/
theorem divided_hasProfile (ξ : ℝ) (d : ℝ → ℝ) :
    HasProfile (divided (S := S) ξ d) (dividedBy ξ d) := by
  intro H _ _ w I s u _ _
  rfl

/-- The equal-numbers/no-compensation value list, with one common effective
profile and divisor `N ^ θ` at all evaluations and situations. -/
def PowerNumbersAxioms (P : Agg S) (θ : ℝ) : Prop :=
  ∃ Φ, HasProfile P Φ ∧ (EqualNumbers Φ ∧ AxiomNoComp Φ) ∧
    ∃ ξ : ℝ, 0 < ξ ∧ HasDivisor ξ (fun N => N ^ θ) Φ

/-- A divided profile value has the stated exponent and power-of-numbers divisor. -/
theorem hasDivisor_dividedBy_power (ξ θ : ℝ) (hξ : 0 < ξ) :
    HasDivisor ξ (fun N => N ^ θ) (dividedBy ξ (fun N => N ^ θ)) :=
  ⟨hξ, fun _ hN => Real.rpow_pos_of_pos hN _, fun _ _ => rfl⟩

/-- **Exact form of the power-of-numbers divisor list.** -/
theorem powerNumbersAxioms_iff (P : Agg S) (θ : ℝ) :
    PowerNumbersAxioms P θ ↔ ∃ ξ : ℝ, 0 < ξ ∧
      ∀ (H : Type) [Fintype H] [Nonempty H] (w : S → H → S → ℝ) (I : H → S → ℝ)
        (s u : S), (∀ h, 0 < w s h u) → (∀ h, 0 ≤ I h u) →
        P H w I s u = divided ξ (fun N => N ^ θ) H w I s u := by
  constructor
  · rintro ⟨Φ, hΦ, _hN, ξ, hξ, hd⟩
    refine ⟨ξ, hξ, fun H _ _ w I s u hw hI => ?_⟩
    rw [hΦ H w I s u hw hI, hd.form _ (isProfile_profile hw hI)]
    rfl
  · rintro ⟨ξ, hξ, e⟩
    refine ⟨dividedBy ξ (fun N => N ^ θ), ?_, ?_, ξ, hξ,
      hasDivisor_dividedBy_power ξ θ hξ⟩
    · intro H _ _ w I s u hw hI
      rw [e H w I s u hw hI]
      rfl
    · exact (numbers_iff _).2 ⟨ξ, fun N => N ^ θ, hξ,
        fun _ hN => Real.rpow_pos_of_pos hN _, fun _ _ => rfl⟩

/-- The numerical divided value realises the equal-numbers/no-compensation
list with divisor `N ^ θ`. -/
theorem divided_powerNumbersAxioms (ξ θ : ℝ) (hξ : 0 < ξ) :
    PowerNumbersAxioms (divided (S := S) ξ (fun N => N ^ θ)) θ := by
  apply (powerNumbersAxioms_iff _ _).2
  refine ⟨ξ, hξ, ?_⟩
  intro H _ _ w I s u _ _
  rfl

/-- The divided profile with divisor `N ^ θ` has the ranking used by the demand
verdicts. -/
theorem ranksPower_dividedBy_power (ξ θ : ℝ) (hξ : 0 < ξ) :
    RanksPower ξ θ (dividedBy ξ (fun N => N ^ θ)) :=
  HasDivisor.ranksPower (hasDivisor_dividedBy_power ξ θ hξ) (fun _ _ => rfl)

/-- **The five axioms of `Births.power_family`**, asked of one common effective
profile function at every evaluation and situation. -/
def PowerFamilyAxioms (P : Agg S) : Prop :=
  ∃ Φ, HasProfile P Φ ∧
    (RankEqual Φ ∧ AxiomNoCompRank Φ ∧ AxiomShiftAll Φ ∧ AxiomCopies Φ ∧ AxiomFewMore Φ)

/-- The explicit power-of-numbers ranking between any two effective profiles.
The player types and the evaluation/situation pairs may differ. -/
def HasPowerRanking (P : Agg S) (ξ θ : ℝ) : Prop :=
  ∀ (H H' : Type) [Fintype H] [Fintype H'] [Nonempty H] [Nonempty H']
    (w : S → H → S → ℝ) (I : H → S → ℝ)
    (w' : S → H' → S → ℝ) (I' : H' → S → ℝ) (s u s' u' : S),
    (∀ h, 0 < w s h u) → (∀ h, 0 ≤ I h u) →
    (∀ h, 0 < w' s' h u') → (∀ h, 0 ≤ I' h u') →
    (P H w I s u ≤ P H' w' I' s' u' ↔
      aggLow ξ (profile w' I' s' u') * (Births.size (profile w I s u)) ^ θ ≤
        aggLow ξ (profile w I s u) * (Births.size (profile w' I' s' u')) ^ θ)

/-- **Situation-dependent form of `Births.power_family`.** The five axioms hold
exactly when there are a common profile function and one positive exponent `ξ`
and one `θ` giving the explicit cross-situation ranking. The fixed `s₀`, `u₀`
realise arbitrary ordinary profiles in the reverse direction. -/
theorem powerFamilyAxioms_iff (P : Agg S) (s₀ u₀ : S) :
    PowerFamilyAxioms P ↔ ∃ (Φ : Multiset (ℝ × ℝ) → ℝ) (ξ θ : ℝ),
      HasProfile P Φ ∧ 0 < ξ ∧ HasPowerRanking P ξ θ := by
  constructor
  · rintro ⟨Φ, hΦ, hA⟩
    obtain ⟨ξ, θ, hξ, hR⟩ := (power_family Φ).1 hA
    refine ⟨Φ, ξ, θ, hΦ, hξ, ?_⟩
    intro H H' _ _ _ _ w I w' I' s u s' u' hw hI hw' hI'
    rw [hΦ H w I s u hw hI, hΦ H' w' I' s' u' hw' hI']
    exact hR _ _ (isProfile_profile hw hI) (isProfile_profile hw' hI')
  · rintro ⟨Φ, ξ, θ, hΦ, hξ, hP⟩
    refine ⟨Φ, hΦ, (power_family Φ).2 ⟨ξ, θ, hξ, ?_⟩⟩
    intro m m' hm hm'
    obtain ⟨H, _, _, w, I, hw, hI, e⟩ := exists_profile m hm s₀ u₀
    obtain ⟨H', _, _, w', I', hw', hI', e'⟩ := exists_profile m' hm' s₀ u₀
    rw [← e, ← e', ← hΦ H w I s₀ u₀ hw hI, ← hΦ H' w' I' s₀ u₀ hw' hI']
    exact hP H H' w I w' I' s₀ u₀ s₀ u₀ hw hI hw' hI'

/-- The divided value with divisor `N ^ θ` satisfies all five power-family
axioms for situation-dependent effective weights. -/
theorem divided_powerFamilyAxioms (ξ θ : ℝ) (hξ : 0 < ξ) :
    PowerFamilyAxioms (divided (S := S) ξ (fun N => N ^ θ)) := by
  refine ⟨dividedBy ξ (fun N => N ^ θ), divided_hasProfile ξ _,
    (power_family _).2 ⟨ξ, θ, hξ, ?_⟩⟩
  exact ranksPower_dividedBy_power ξ θ hξ

/-- **The first demand list for the situation-dependent power family.** The
exponent and `θ` are those supplied by `power_family`. -/
theorem powerFamilyAxioms_demands {P : Agg S} {b : ℝ} (hP : PowerFamilyAxioms P) :
    ∃ (Φ : Multiset (ℝ × ℝ) → ℝ) (ξ θ : ℝ),
      HasProfile P Φ ∧ 0 < ξ ∧ RanksPower ξ θ Φ ∧
      (0 ≤ θ → θ ≤ 1 → 0 ≤ b →
        (AxiomNoRepugnant b (fun _ => Φ) ∧
          (AxiomNoRepugnantBeside b Φ ↔ θ < lowOf ξ b) ∧
          (AxiomNoVeryRepugnant b Φ ↔ θ < lowOf ξ b) ∧
          (AxiomNoStrongSadistic b Φ ↔ θ = 1) ∧ ¬ AxiomAdditionFrom b Φ)) := by
  rcases hP with ⟨Φ, hΦ, hA⟩
  obtain ⟨ξ, θ, hξ, hR⟩ := (power_family Φ).1 hA
  refine ⟨Φ, ξ, θ, hΦ, hξ, hR, fun hθ0 hθ1 hb => ?_⟩
  exact RanksPower.demands hξ hθ0 hθ1 hR hb

/-- **The weak demand list for the situation-dependent power family.** -/
theorem powerFamilyAxioms_weakDemands {P : Agg S} {b c : ℝ}
    (hP : PowerFamilyAxioms P) :
    ∃ (Φ : Multiset (ℝ × ℝ) → ℝ) (ξ θ : ℝ),
      HasProfile P Φ ∧ 0 < ξ ∧ RanksPower ξ θ Φ ∧
      (0 ≤ θ → θ ≤ 1 → 0 < b →
        (¬ AxiomNoSadistic b (fun _ => Φ) ∧ AxiomWeakQuality b c Φ ∧
          ¬ AxiomWeakNonSadism b Φ)) := by
  rcases hP with ⟨Φ, hΦ, hA⟩
  obtain ⟨ξ, θ, hξ, hR⟩ := (power_family Φ).1 hA
  refine ⟨Φ, ξ, θ, hΦ, hξ, hR, fun hθ0 hθ1 hb => ?_⟩
  exact RanksPower.weakDemands hξ hθ0 hθ1 hR hb c

/-! ### Bridge to `OpenHier.countedLow` -/

variable {H A Ar ι : Type} {St : ι → Type}

/-- The divided effective-profile power associated with a hierarchy policy. -/
noncomputable def openHierDividedPower [Fintype H] (N : OpenHier H A Ar ι St)
    (w : Sit ι St → H → Sit ι St → ℝ) (d : ℝ → ℝ) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St) : ℝ :=
  divided N.par.ξ d (H := H) w (fun h u => levelI N.par.ζ (N.V p h u)) s u

/-- **General divisor bridge.** If the divisor used by `countedLow` is `d` of
the total effective weight and both the weighted sum and divisor are positive,
then `countedLow` is `lowOf η` of the divided effective-profile power. -/
theorem countedLow_eq_lowOf_openHierDividedPower [Fintype H]
    (N : OpenHier H A Ar ι St) (w : Sit ι St → H → Sit ι St → ℝ)
    (n : Sit ι St → Sit ι St → ℝ) (d : ℝ → ℝ) (p : Sit ι St → Ar → ℝ)
    (s u : Sit ι St)
    (hpos : 0 < ∑ h, w s h u *
      (2 : ℝ) ^ (-(N.par.ξ * levelI N.par.ζ (N.V p h u))))
    (hnpos : 0 < n s u) (hn : n s u = d (∑ h, w s h u)) :
    N.countedLow w n p s u = lowOf N.par.η (openHierDividedPower N w d p s u) := by
  let I : H → Sit ι St → ℝ := fun h u => levelI N.par.ζ (N.V p h u)
  have hsum := aggLow_profile_pow N.par.ξ w I s u
  have hsize := profile_size w I s u
  have hquot : 0 < aggLow N.par.ξ (profile w I s u) /
      d (Births.size (profile w I s u)) := by
    rw [hsum, hsize, ← hn]
    exact div_pos hpos hnpos
  unfold OpenHier.countedLow openHierDividedPower divided dividedBy
  rw [lowOf_levelL_div hquot, hsum, hsize, ← hn]

/-- **Power-of-total-weight divisor.** For `n s u = (∑ h, w s h u) ^ θ`,
`countedLow` is exactly `lowOf η` of the corresponding divided profile power. -/
theorem countedLow_eq_lowOf_openHierPowerDivisor [Fintype H]
    (N : OpenHier H A Ar ι St) (w : Sit ι St → H → Sit ι St → ℝ) (θ : ℝ)
    (p : Sit ι St → Ar → ℝ) (s u : Sit ι St)
    (hpos : 0 < ∑ h, w s h u *
      (2 : ℝ) ^ (-(N.par.ξ * levelI N.par.ζ (N.V p h u))))
    (hweight : 0 < ∑ h, w s h u) :
    N.countedLow w (fun s' u' => (∑ h, w s' h u') ^ θ) p s u =
      lowOf N.par.η (openHierDividedPower N w (fun M => M ^ θ) p s u) := by
  exact countedLow_eq_lowOf_openHierDividedPower N w
    (fun s' u' => (∑ h, w s' h u') ^ θ) (fun M => M ^ θ) p s u hpos
    (Real.rpow_pos_of_pos hweight θ) rfl

end Counted
end SafeAgents
