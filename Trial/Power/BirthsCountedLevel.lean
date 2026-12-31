import Trial.Power.BirthsCountedAgg
import Trial.Power.BirthsLevelLists

/-!
# Critical levels with situation-dependent effective weights

This file generalises the list in `Births.level_counts_iff`, specialised to
`w = Births.everybody`: `Births.LevelList` (equal-number ranking, no
compensation, a critical level, and copies preserving over-time comparisons)
together with `Births.CountsOnly`.  A loss on ordinary profiles is lifted to
losses with kinds by forgetting the kinds (`plainLoss`).  Thus the copies
axiom remains the original over-time axiom; it is not weakened to preservation
of one-moment comparisons.

For situation-dependent counting, `LevelAxioms` asks for one common ordinary
profile loss `Φ` for every evaluation `s` and situation `u`, exactly as
`Counted.HasProfile` does for aggregate power.  The characterisation
`levelAxioms_iff` gives one shared exponent `ξ`, signed-power exponent `r`,
positive scale `A`, surplus weight `b`, and offset `B₀`.  The final bridge
identifies the present loss in `OpenHier.countingLevel` with this form.
-/

namespace SafeAgents
namespace Counted

open WholeAgg WholeLow Births

variable {S : Type}

/-- An ordinary profile loss, read as a loss of groups with kinds by forgetting
the kinds.  In particular, everybody counts as a player of the reference kind. -/
def plainLoss (Φ : Multiset (ℝ × ℝ) → ℝ) : SeenLoss :=
  fun g => Φ (g.map fun q => q.2)

/-- Forgetting the kinds after putting everybody in the reference kind changes
nothing. -/
theorem plainLoss_ofKind (Φ : Multiset (ℝ × ℝ) → ℝ) (m : Multiset (ℝ × ℝ)) :
    plainLoss Φ (ofKind (true, true) m) = Φ m := by
  simp [plainLoss, ofKind, Multiset.map_map]

/-- The one-moment loss associated with `plainLoss` is the original ordinary
profile loss. -/
theorem atOnce_plainLoss (Φ : Multiset (ℝ × ℝ) → ℝ) (m : Multiset (ℝ × ℝ)) :
    atOnce (true, true) (plainLoss Φ) m = Φ m :=
  plainLoss_ofKind Φ m

/-- With `everybody`, the counted ordinary profile is just the profile obtained
by forgetting kinds. -/
theorem plainLoss_eq_countedOf (Φ : Multiset (ℝ × ℝ) → ℝ)
    (g : Multiset (SeenKind × ℝ × ℝ)) :
    plainLoss Φ g = Φ (countedOf everybody g) := by
  simp [plainLoss, countedOf, everybody]

/-- The signed-power form of an ordinary profile loss at a critical level `c`. -/
noncomputable def levelValue (c ξ r A b B₀ : ℝ) (m : Multiset (ℝ × ℝ)) : ℝ :=
  B₀ + A * signedPow r b (loss ξ (lowOf ξ c) m)

/-- The form left by the level list on an ordinary profile loss. -/
def ProfileLevelForm (c : ℝ) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∃ ξ r A b B₀ : ℝ, 0 < ξ ∧ 0 < r ∧ 0 < A ∧ 0 < b ∧
    ∀ m, IsProfile m → Φ m = levelValue c ξ r A b B₀ m

/-- **The level list on an ordinary profile loss.**  This is `LevelList` plus
`CountsOnly everybody`, after lifting the ordinary loss to groups with kinds. -/
def ProfileLevelAxioms (c : ℝ) (p : LongPar) (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  LevelList c p (plainLoss Φ) ∧ CountsOnly (true, true) everybody (plainLoss Φ)

/-- **The ordinary-profile level characterisation.**  The four parts of
`LevelList`, with everybody counted, hold exactly for an offset plus a positive
multiple of a signed power of the loss below the critical level. -/
theorem profileLevelAxioms_iff (p : LongPar) {c : ℝ} (hc : 0 ≤ c)
    (Φ : Multiset (ℝ × ℝ) → ℝ) :
    ProfileLevelAxioms c p Φ ↔ ProfileLevelForm c Φ := by
  constructor
  · rintro ⟨hL, hC⟩
    obtain ⟨ξ, r, A, b, B₀, hξ, hr, hA, hb, h⟩ :=
      (level_counts_iff (B := plainLoss Φ) (c := c) p (w := everybody) rfl hc).1 ⟨hL, hC⟩
    refine ⟨ξ, r, A, b, B₀, hξ, hr, hA, hb, fun m hm => ?_⟩
    have e := h (ofKind (true, true) m) (isKindGroup_ofKind (true, true) hm)
    rw [countedOf_ofKind rfl, plainLoss_ofKind] at e
    simpa only [levelValue] using e
  · rintro ⟨ξ, r, A, b, B₀, hξ, hr, hA, hb, h⟩
    apply (level_counts_iff (B := plainLoss Φ) (c := c) p (w := everybody) rfl hc).2
    refine ⟨ξ, r, A, b, B₀, hξ, hr, hA, hb, fun g hg => ?_⟩
    rw [plainLoss_eq_countedOf]
    simpa only [levelValue] using h _ (isProfile_countedOf rfl hg)

/-- **The level list for situation-dependent effective weights.**  One common
profile loss is used at every evaluation and situation. -/
def LevelAxioms (P : Agg S) (c : ℝ) (p : LongPar) : Prop :=
  ∃ Φ, HasProfile P Φ ∧ ProfileLevelAxioms c p Φ

/-- The signed-power level form for situation-dependent effective weights.  The
parameters are common to all finite player types and all pairs `s`, `u`. -/
def LevelForm (P : Agg S) (c : ℝ) : Prop :=
  ∃ ξ r A b B₀ : ℝ, 0 < ξ ∧ 0 < r ∧ 0 < A ∧ 0 < b ∧
    ∀ (H : Type) [Fintype H] [Nonempty H] (w : S → H → S → ℝ) (I : H → S → ℝ)
      (s u : S), (∀ h, 0 < w s h u) → (∀ h, 0 ≤ I h u) →
      P H w I s u = levelValue c ξ r A b B₀ (profile w I s u)

/-- **The level characterisation for situation-dependent effective weights.**
This generalises `Births.level_counts_iff` with `w = everybody`: the common
profile function in `HasProfile` is what makes one set of parameters serve at
every evaluation and situation. -/
theorem levelAxioms_iff (P : Agg S) (p : LongPar) {c : ℝ} (hc : 0 ≤ c) :
    LevelAxioms P c p ↔ LevelForm P c := by
  constructor
  · rintro ⟨Φ, hΦ, hA⟩
    obtain ⟨ξ, r, A, b, B₀, hξ, hr, hA', hb, hform⟩ :=
      (profileLevelAxioms_iff p hc Φ).1 hA
    refine ⟨ξ, r, A, b, B₀, hξ, hr, hA', hb,
      fun H _ _ w I s u hw hI => ?_⟩
    rw [hΦ H w I s u hw hI]
    exact hform _ (isProfile_profile hw hI)
  · rintro ⟨ξ, r, A, b, B₀, hξ, hr, hA, hb, e⟩
    let Φ : Multiset (ℝ × ℝ) → ℝ := fun m => levelValue c ξ r A b B₀ m
    have hform : ProfileLevelForm c Φ :=
      ⟨ξ, r, A, b, B₀, hξ, hr, hA, hb, fun _ _ => rfl⟩
    refine ⟨Φ, ?_, (profileLevelAxioms_iff p hc Φ).2 hform⟩
    intro H _ _ w I s u hw hI
    rw [e H w I s u hw hI]

/-- The loss of an effective profile is the finite sum of the individual losses. -/
theorem loss_profile {H : Type} [Fintype H] (ξ c : ℝ)
    (w : S → H → S → ℝ) (I : H → S → ℝ) (s u : S) :
    loss ξ (lowOf ξ c) (profile w I s u) =
      ∑ h, w s h u * (lowOf ξ (I h u) - lowOf ξ c) := by
  rw [loss, profile, Multiset.map_map]
  rfl

/-! ### Bridge to `OpenHier.countingLevel` -/

variable {H A Ar ι : Type} {St : ι → Type}

/-- The present loss of `OpenHier.countingLevel` is the signed-power level form
on the effective profile, with `r = η / ξ`, scale one, and offset zero. -/
theorem countingLevel_low_eq_levelValue [Fintype H] (N : OpenHier H A Ar ι St)
    (hN : N.Ok) (c b : ℝ) (w : Sit ι St → H → Sit ι St → ℝ)
    (edge : Sit ι St → Sit ι St → ℝ) (p : Sit ι St → Ar → ℝ) (s u : Sit ι St) :
    (N.countingLevel hN c b w edge).low p s u =
      levelValue c N.par.ξ (N.par.η / N.par.ξ) 1 b 0
        (profile w (fun h u => levelI N.par.ζ (N.V p h u)) s u) := by
  rw [levelValue, loss_profile]
  simp [OpenHier.countingLevel, lowOf]

end Counted
end SafeAgents
