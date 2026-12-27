import SafeAgents.Power.WholeAggForm
import Trial.Power.UncertainMean

/-!
# Power when it is uncertain which of several models holds: the models or the persons first

Finitely many models describe the world, and `p` says how probable each of them is. In the model `m`
the person `h` has the power `I(m, h)`. How much power do all have together? If one knows the model,
it is `P(I) = −(1/ξ) log₂ ∑_h w_h 2^(−ξ I_h)` (`levelP`). Three demands on a number `U(p, I)` for
the uncertain case:

* `AxiomKnown`: if the powers are the same in all models, it is `P`;
* `AxiomEachModel`: what gives at least as much power in each model gives at least as much;
* `AxiomEachPerson`: only the prospects of each person, taken alone, count: with which probability
  the person has which power. It does not matter who has much power in the same models as whom.

Two families of versions: `modelsLast lam`, first over the persons in each model, then a mean of the
order `lam` over the models; and `personsLast lam`, first a mean for each person, then over the
persons.

Results, for at least two persons:

* `eachModel_eachPerson_iff`: the three demands hold exactly for `modelsLast ξ`, which is
  `personsLast ξ` as well (`personsLast_self`): lack of power is added up over the models with the
  exponent that is used for the persons. No continuity is asked.
* `modelsLast_eachPerson_iff`: `modelsLast lam` meets `AxiomEachPerson` exactly for `lam = ξ`.
* `personsLast_eachModel_iff`: `personsLast lam` meets `AxiomEachModel` exactly for `lam = ξ`.

The belief is that of whoever computes the number. What the persons know belongs to each model: it
says how well they do there.

The powers may be restricted to an interval `J`, for example to the numbers from 0 on.

Definitions: `PowerUnderBelief`, `AxiomKnown`, `AxiomEachModel`, `AxiomEachPerson`, `modelsLast`,
`personsLast`.
-/

namespace SafeAgents

open Finset WholeLow WholeAgg

namespace Uncertain

/-! ### Power under a belief over models: demands and versions -/

/-- the type of the versions of everybody's power when it is uncertain which model holds: they read
finitely many models, their probabilities and the power of each person in each model.

* `H`: the persons

The result is a type. -/
abbrev PowerUnderBelief (H : Type) : Type 1 :=
  ∀ (M : Type) [Fintype M], (M → ℝ) → (M → H → ℝ) → ℝ

variable {H : Type} [Fintype H]

/-- **if the powers are known, the metric is the known one**: if each person has the same power in
all models, the number is `levelP`.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `J`: the powers that a person can have
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `U`: the version

The result is a proposition. -/
def AxiomKnown (J : Set ℝ) (ξ : ℝ) (w : H → ℝ) (U : PowerUnderBelief H) : Prop :=
  ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ x : H → ℝ, (∀ h, x h ∈ J) →
    U M p (fun _ => x) = levelP ξ w x

/-- **what is at least as good in each model is at least as good**: if everybody's power is at least
as great in each model, the number is at least as great.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `J`: the powers that a person can have
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `U`: the version

The result is a proposition. -/
def AxiomEachModel (J : Set ℝ) (ξ : ℝ) (w : H → ℝ) (U : PowerUnderBelief H) : Prop :=
  ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ I I' : M → H → ℝ, (∀ m h, I m h ∈ J) →
    (∀ m h, I' m h ∈ J) → (∀ m, levelP ξ w (I m) ≤ levelP ξ w (I' m)) → U M p I ≤ U M p I'

omit [Fintype H] in
/-- **only the prospects of each person count, taken alone**: if each person has each power with the
same probability in two cases, the number is the same.

* `H`: the persons (implicit)
* `J`: the powers that a person can have
* `U`: the version

The result is a proposition. -/
def AxiomEachPerson (J : Set ℝ) (U : PowerUnderBelief H) : Prop :=
  ∀ (M M' : Type) [Fintype M] [Fintype M'] (p : M → ℝ) (p' : M' → ℝ), IsLaw p → IsLaw p' →
    ∀ (I : M → H → ℝ) (I' : M' → H → ℝ), (∀ m h, I m h ∈ J) → (∀ m h, I' m h ∈ J) →
    (∀ h, SameLaw p (fun m => I m h) p' (fun m => I' m h)) → U M p I = U M' p' I'

/-- **first over the persons, then over the models**: everybody's power in each model, and of these
numbers the mean of the order `lam`, `−(1/lam) log₂ ∑_m p(m) 2^(−lam P(m))`.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `lam`: the order of the mean over the models
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person

The result is the version. -/
noncomputable def modelsLast (lam ξ : ℝ) (w : H → ℝ) : PowerUnderBelief H := fun _ _ p I =>
  levelP lam p fun m => levelP ξ w (I m)

/-- **first over the models, then over the persons**: for each person the mean of the order `lam` of
the own powers, and of these numbers everybody's power.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `lam`: the order of the mean over the models
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person

The result is the version. -/
noncomputable def personsLast (lam ξ : ℝ) (w : H → ℝ) : PowerUnderBelief H := fun _ _ p I =>
  levelP ξ w fun h => levelP lam p fun m => I m h

/-! ### Sums of powerlessness -/

/-- everybody's power as the power that belongs to the summed lack of power.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `x`: the power of each person

The result is the equation. -/
theorem levelP_eq (ξ : ℝ) (w x : H → ℝ) : levelP ξ w x = levelL ξ (∑ h, w h * lowOf ξ (x h)) := rfl

/-- the summed lack of power is positive.

* `hw`, `h1`: `∀ (h : H), 0 ≤ w h`; `0 < ∑ h, w h`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `ξ`: the exponent over the persons (implicit)
* `w`: the number of humans of each person (implicit), with `hw`: not negative; `h1`: not all are 0
* `x`: the power of each person

The result is the inequality. -/
theorem sum_low_pos {ξ : ℝ} {w : H → ℝ} (hw : ∀ h, 0 ≤ w h) (h1 : 0 < ∑ h, w h) (x : H → ℝ) :
    0 < ∑ h, w h * lowOf ξ (x h) := by
  obtain ⟨h, -, hh⟩ := exists_lt_of_sum_lt (s := (univ : Finset H)) (f := fun _ => (0 : ℝ))
    (g := w) (by simpa using h1)
  exact sum_pos' (fun h _ => mul_nonneg (hw h) (lowOf_pos _ _).le)
    ⟨h, mem_univ _, mul_pos hh (lowOf_pos _ _)⟩

/-- the lack of power of all is the sum of those of the persons.

* `hξ`, `hw`, `h1`: `ξ ≠ 0`; `∀ (h : H), 0 ≤ w h`; `0 < ∑ h, w h`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `ξ`: the exponent over the persons (implicit), with `hξ`: not 0
* `w`: the number of humans of each person (implicit), with `hw`: not negative; `h1`: not all are 0
* `x`: the power of each person

The result is the equation. -/
theorem lowOf_levelP {ξ : ℝ} (hξ : ξ ≠ 0) {w : H → ℝ} (hw : ∀ h, 0 ≤ w h) (h1 : 0 < ∑ h, w h)
    (x : H → ℝ) : lowOf ξ (levelP ξ w x) = ∑ h, w h * lowOf ξ (x h) := by
  rw [levelP_eq, lowOf_levelL hξ (sum_low_pos hw h1 x)]

/-- everybody's power if all have the same power `a`.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `ξ`: the exponent over the persons (implicit)
* `w`: the number of humans of each person
* `a`: the power of each person

The result is the equation. -/
theorem levelP_same {ξ : ℝ} (w : H → ℝ) (a : ℝ) :
    levelP ξ w (fun _ => a) = levelL ξ ((∑ h, w h) * lowOf ξ a) := by
  rw [levelP_eq, sum_mul]

/-- the lack of power of `modelsLast lam` is the mean of those in the models.

* `hl`, `hp`: `lam ≠ 0`; `IsLaw p`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `lam`: the order of the mean over the models (implicit), with `hl`: not 0
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model (implicit), with `hp`: a law
* `I`: the power of each person in each model

The result is the equation. -/
theorem lowOf_modelsLast {lam : ℝ} (hl : lam ≠ 0) (ξ : ℝ) (w : H → ℝ) {M : Type} [Fintype M]
    {p : M → ℝ} (hp : IsLaw p) (I : M → H → ℝ) :
    lowOf lam (modelsLast lam ξ w M p I) = ∑ m, p m * lowOf lam (levelP ξ w (I m)) :=
  lowOf_levelP hl hp.1 (by rw [hp.2]; exact one_pos) _

/-- with one exponent, the lack of power is the double sum over models and persons.

* `hξ`, `hw`, `h1`, `hp`: `ξ ≠ 0`; `∀ (h : H), 0 ≤ w h`; `0 < ∑ h, w h`; `IsLaw p`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `ξ`: the exponent for both (implicit), with `hξ`: not 0
* `w`: the number of humans of each person (implicit), with `hw`: not negative; `h1`: not all are 0
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model (implicit), with `hp`: a law
* `I`: the power of each person in each model

The result is the equation. -/
theorem lowOf_modelsLast_self {ξ : ℝ} (hξ : ξ ≠ 0) {w : H → ℝ} (hw : ∀ h, 0 ≤ w h)
    (h1 : 0 < ∑ h, w h) {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p) (I : M → H → ℝ) :
    lowOf ξ (modelsLast ξ ξ w M p I) = ∑ m, p m * ∑ h, w h * lowOf ξ (I m h) := by
  rw [lowOf_modelsLast hξ ξ w hp]
  exact sum_congr rfl fun m _ => by rw [lowOf_levelP hξ hw h1]

/-- with one exponent, the lack of power is the double sum over persons and models.

* `hξ`, `hw`, `h1`, `hp`: `ξ ≠ 0`; `∀ (h : H), 0 ≤ w h`; `0 < ∑ h, w h`; `IsLaw p`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `ξ`: the exponent for both (implicit), with `hξ`: not 0
* `w`: the number of humans of each person (implicit), with `hw`: not negative; `h1`: not all are 0
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model (implicit), with `hp`: a law
* `I`: the power of each person in each model

The result is the equation. -/
theorem lowOf_personsLast_self {ξ : ℝ} (hξ : ξ ≠ 0) {w : H → ℝ} (hw : ∀ h, 0 ≤ w h)
    (h1 : 0 < ∑ h, w h) {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p) (I : M → H → ℝ) :
    lowOf ξ (personsLast ξ ξ w M p I) = ∑ h, w h * ∑ m, p m * lowOf ξ (I m h) := by
  unfold personsLast
  rw [lowOf_levelP hξ hw h1]
  exact sum_congr rfl fun h _ => by
    rw [lowOf_levelP hξ hp.1 (by rw [hp.2]; exact one_pos)]

/-- **with one exponent for both, the order of the two steps does not matter.**

* `hξ`, `hw`, `h1`, `hp`: `ξ ≠ 0`; `∀ (h : H), 0 ≤ w h`; `0 < ∑ h, w h`; `IsLaw p`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `ξ`: the exponent for both (implicit), with `hξ`: not 0
* `w`: the number of humans of each person (implicit), with `hw`: not negative; `h1`: not all are 0
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model (implicit), with `hp`: a law
* `I`: the power of each person in each model

The result is the equation of the two versions. -/
theorem personsLast_self {ξ : ℝ} (hξ : ξ ≠ 0) {w : H → ℝ} (hw : ∀ h, 0 ≤ w h)
    (h1 : 0 < ∑ h, w h) {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p) (I : M → H → ℝ) :
    personsLast ξ ξ w M p I = modelsLast ξ ξ w M p I := by
  refine lowOf_inj hξ ?_
  rw [lowOf_personsLast_self hξ hw h1 hp, lowOf_modelsLast_self hξ hw h1 hp]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun h _ => by ring

/-! ### Which demands the versions meet -/

/-- `modelsLast` gives the known metric if the powers are known.

* `hl`: `lam ≠ 0`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `lam`: the order of the mean over the models (implicit), with `hl`: not 0
* `J`: the powers that a person can have
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person

The result is the property. -/
theorem modelsLast_known {lam : ℝ} (hl : lam ≠ 0) (J : Set ℝ) (ξ : ℝ) (w : H → ℝ) :
    AxiomKnown J ξ w (modelsLast lam ξ w) := by
  intro M _ p hp x _
  refine lowOf_inj hl ?_
  rw [lowOf_modelsLast hl ξ w hp, ← sum_mul, hp.2, one_mul]

/-- `modelsLast` is at least as great if everybody's power is at least as great in each model.

* `hl`: `0 < lam`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `lam`: the order of the mean over the models (implicit), with `hl`: positive
* `J`: the powers that a person can have
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person

The result is the property. -/
theorem modelsLast_eachModel {lam : ℝ} (hl : 0 < lam) (J : Set ℝ) (ξ : ℝ) (w : H → ℝ) :
    AxiomEachModel J ξ w (modelsLast lam ξ w) := by
  intro M _ p hp I I' _ _ h
  rw [← not_lt, ← lowOf_lt_iff hl, not_lt, lowOf_modelsLast hl.ne' ξ w hp,
    lowOf_modelsLast hl.ne' ξ w hp]
  refine sum_le_sum fun m _ => mul_le_mul_of_nonneg_left ?_ (hp.1 m)
  rw [← not_lt, lowOf_lt_iff hl, not_lt]
  exact h m

/-- `personsLast` gives the known metric if the powers are known.

* `hl`: `lam ≠ 0`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `lam`: the order of the mean over the models (implicit), with `hl`: not 0
* `J`: the powers that a person can have
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person

The result is the property. -/
theorem personsLast_known {lam : ℝ} (hl : lam ≠ 0) (J : Set ℝ) (ξ : ℝ) (w : H → ℝ) :
    AxiomKnown J ξ w (personsLast lam ξ w) := by
  intro M _ p hp x _
  unfold personsLast
  congr 1
  funext h
  refine lowOf_inj hl ?_
  rw [lowOf_levelP hl hp.1 (by rw [hp.2]; exact one_pos), ← sum_mul, hp.2, one_mul]

/-- `personsLast` reads only the prospects of each person, taken alone.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `J`: the powers that a person can have
* `lam`: the order of the mean over the models
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person

The result is the property. -/
theorem personsLast_eachPerson (J : Set ℝ) (lam ξ : ℝ) (w : H → ℝ) :
    AxiomEachPerson J (personsLast lam ξ w) := by
  intro M M' _ _ p p' _ _ I I' _ _ h
  unfold personsLast
  congr 1
  funext k
  rw [levelP_eq, levelP_eq, h k (lowOf lam)]

/-- with one exponent for both, `modelsLast` reads only the prospects of each person, taken alone.

* `hξ`, `hw`, `h1`: `ξ ≠ 0`; `∀ (h : H), 0 ≤ w h`; `0 < ∑ h, w h`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `ξ`: the exponent for both (implicit), with `hξ`: not 0
* `J`: the powers that a person can have
* `w`: the number of humans of each person (implicit), with `hw`: not negative; `h1`: not all are 0

The result is the property. -/
theorem modelsLast_self_eachPerson {ξ : ℝ} (hξ : ξ ≠ 0) (J : Set ℝ) {w : H → ℝ}
    (hw : ∀ h, 0 ≤ w h) (h1 : 0 < ∑ h, w h) : AxiomEachPerson J (modelsLast ξ ξ w) := by
  intro M M' _ _ p p' hp hp' I I' hI hI' h
  rw [← personsLast_self hξ hw h1 hp, ← personsLast_self hξ hw h1 hp']
  exact personsLast_eachPerson J ξ ξ w M M' p p' hp hp' I I' hI hI' h

/-! ### Each model and each person: one version is left -/

/-- **each model and each person: exactly one version is left.** For at least two persons a number
for the uncertain case meets the three demands if and only if it adds up lack of power over the
models with the exponent that is used for the persons.

* `hJ`, `hξ`, `hw`: `J.OrdConnected`; `0 < ξ`; `∀ (h : H), 0 < w h`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `[Nontrivial H]`: there are at least two persons
* `J`: the powers that a person can have (implicit), with `hJ`: with two of them all between them
* `ξ`: the exponent over the persons (implicit), with `hξ`: positive
* `w`: the number of humans of each person (implicit), with `hw`: positive
* `U`: the version

The result is the equivalence. -/
theorem eachModel_eachPerson_iff [Nontrivial H] {J : Set ℝ} (hJ : J.OrdConnected) {ξ : ℝ}
    (hξ : 0 < ξ) {w : H → ℝ} (hw : ∀ h, 0 < w h) (U : PowerUnderBelief H) :
    (AxiomKnown J ξ w U ∧ AxiomEachModel J ξ w U ∧ AxiomEachPerson J U) ↔
      ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ I : M → H → ℝ, (∀ m h, I m h ∈ J) →
        U M p I = modelsLast ξ ξ w M p I := by
  have W0 : 0 < ∑ h, w h := sum_pos (fun h _ => hw h) univ_nonempty
  have hw0 : ∀ h, 0 ≤ w h := fun h => (hw h).le
  constructor
  · rintro ⟨hK, hM, hP⟩
    obtain ⟨W, hW⟩ : ∃ W, W = ∑ h, w h := ⟨_, rfl⟩
    rw [← hW] at W0
    obtain ⟨T, hT⟩ : ∃ T : Set ℝ, T = {x | 0 < x ∧ levelL ξ x ∈ J} := ⟨_, rfl⟩
    have memT : ∀ x, x ∈ T ↔ 0 < x ∧ levelL ξ x ∈ J := fun x => by rw [hT]; rfl
    have hTc : T.OrdConnected := by
      refine ⟨fun x hx y hy z hz => ?_⟩
      rw [memT] at hx hy ⊢
      have z0 : 0 < z := hx.1.trans_le hz.1
      exact ⟨z0, hJ.out hy.2 hx.2 ⟨(levelL_le_iff hξ hy.1 z0).2 hz.2,
        (levelL_le_iff hξ z0 hx.1).2 hz.1⟩⟩
    have hsame : ∀ x, 0 < x → levelP ξ w (fun _ => levelL ξ x) = levelL ξ (W * x) := fun x hx => by
      rw [levelP_same, lowOf_levelL hξ.ne' hx, hW]
    obtain ⟨h1, h2, h12⟩ := exists_pair_ne H
    have hβ0 : 0 < w h2 / W := div_pos (hw h2) W0
    have hβ1 : w h2 / W < 1 := by
      rw [div_lt_one W0, hW]
      exact single_lt_sum h12 (mem_univ _) (mem_univ _) (hw h1) fun k _ _ => (hw k).le
    have hex : Exchange T (w h2 / W)
        (fun M _ p X => lowOf ξ (U M p fun m _ => levelL ξ (X m)) / W) := by
      refine ⟨?_, ?_, ?_⟩
      · intro M _ p hp a ha
        rw [memT] at ha
        have := hK M p hp (fun _ => levelL ξ a) fun _ => ha.2
        dsimp only
        rw [this, hsame a ha.1, lowOf_levelL hξ.ne' (mul_pos W0 ha.1)]
        field_simp
      · intro M _ p hp X Y hX hY h
        have := hM M p hp (fun m _ => levelL ξ (Y m)) (fun m _ => levelL ξ (X m))
          (fun m _ => ((memT _).1 (hY m)).2) (fun m _ => ((memT _).1 (hX m)).2) fun m => by
            rw [hsame _ ((memT _).1 (hY m)).1, hsame _ ((memT _).1 (hX m)).1,
              levelL_le_iff hξ (mul_pos W0 ((memT _).1 (hY m)).1)
                (mul_pos W0 ((memT _).1 (hX m)).1)]
            exact mul_le_mul_of_nonneg_left (h m) W0.le
        refine div_le_div_of_nonneg_right ?_ W0.le
        rw [← not_lt, lowOf_lt_iff hξ, not_lt]
        exact this
      · classical
        have key : ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ X Y : M → ℝ,
            (∀ m, X m ∈ T) → (∀ m, Y m ∈ T) →
            U M p (fun m _ => levelL ξ ((1 - w h2 / W) * X m + w h2 / W * Y m)) =
              U M p (fun m h => if h = h2 then levelL ξ (Y m) else levelL ξ (X m)) := by
          intro M _ p hp X Y hX hY
          have hZ : ∀ m, (1 - w h2 / W) * X m + w h2 / W * Y m ∈ T := by
            intro m
            have := sub_pos.2 hβ1
            rcases le_total (X m) (Y m) with hl | hl
            · exact hTc.out (hX m) (hY m) ⟨by nlinarith, by nlinarith⟩
            · exact hTc.out (hY m) (hX m) ⟨by nlinarith, by nlinarith⟩
          have e1 : ∀ m, levelP ξ w (fun h => if h = h2 then levelL ξ (Y m) else levelL ξ (X m)) =
              levelP ξ w (fun _ => levelL ξ ((1 - w h2 / W) * X m + w h2 / W * Y m)) := by
            intro m
            rw [hsame _ ((memT _).1 (hZ m)).1, levelP_eq]
            congr 1
            have e2 : ∀ h, w h * lowOf ξ (if h = h2 then levelL ξ (Y m) else levelL ξ (X m)) =
                w h * X m + if h = h2 then w h * (Y m - X m) else 0 := by
              intro h
              split_ifs
              · rw [lowOf_levelL hξ.ne' ((memT _).1 (hY m)).1]; ring
              · rw [lowOf_levelL hξ.ne' ((memT _).1 (hX m)).1]; ring
            rw [sum_congr rfl fun h _ => e2 h, sum_add_distrib, ← sum_mul, ← hW, sum_ite_eq']
            simp only [mem_univ, ite_true]
            field_simp
            ring
          have m1 : ∀ (m : M) (h : H), (if h = h2 then levelL ξ (Y m) else levelL ξ (X m)) ∈ J := by
            intro m h
            split_ifs
            · exact ((memT _).1 (hY m)).2
            · exact ((memT _).1 (hX m)).2
          have m2 : ∀ (m : M) (_ : H), levelL ξ ((1 - w h2 / W) * X m + w h2 / W * Y m) ∈ J :=
            fun m _ => ((memT _).1 (hZ m)).2
          exact le_antisymm (hM M p hp _ _ m2 m1 fun m => (e1 m).ge)
            (hM M p hp _ _ m1 m2 fun m => (e1 m).le)
        intro M M' _ _ p p' hp hp' X Y X' Y' hX hY hX' hY' s1 s2
        dsimp only
        rw [key M p hp X Y hX hY, key M' p' hp' X' Y' hX' hY']
        congr 2
        refine hP M M' p p' hp hp' _ _ (fun m h => ?_) (fun m h => ?_) fun h => ?_
        · split_ifs
          · exact ((memT _).1 (hY m)).2
          · exact ((memT _).1 (hX m)).2
        · split_ifs
          · exact ((memT _).1 (hY' m)).2
          · exact ((memT _).1 (hX' m)).2
        · by_cases hh : h = h2
          · simp only [hh, ite_true]
            exact fun f => s2 fun x => f (levelL ξ x)
          · simp only [hh, ite_false]
            exact fun f => s1 fun x => f (levelL ξ x)
    intro M _ p hp I hI
    obtain ⟨X, hX⟩ : ∃ X : M → ℝ, X = fun m => (∑ h, w h * lowOf ξ (I m h)) / W := ⟨_, rfl⟩
    have hWX : ∀ m, W * X m = ∑ h, w h * lowOf ξ (I m h) := fun m => by
      rw [hX]; field_simp
    have hlT : ∀ m h, lowOf ξ (I m h) ∈ T := fun m h =>
      (memT _).2 ⟨lowOf_pos _ _, by rw [levelL_lowOf hξ.ne']; exact hI m h⟩
    have hXT : ∀ m, X m ∈ T := by
      intro m
      obtain ⟨a, ha⟩ := Finite.exists_min fun h => lowOf ξ (I m h)
      obtain ⟨b, hb⟩ := Finite.exists_max fun h => lowOf ξ (I m h)
      refine hTc.out (hlT m a) (hlT m b) ⟨?_, ?_⟩
      · refine le_of_mul_le_mul_left ?_ W0
        rw [hWX, hW, sum_mul]
        exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (ha h) (hw0 h)
      · refine le_of_mul_le_mul_left ?_ W0
        rw [hWX, hW, sum_mul]
        exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (hb h) (hw0 h)
    have e1 : ∀ m, levelP ξ w (I m) = levelP ξ w (fun _ => levelL ξ (X m)) := fun m => by
      rw [hsame _ ((memT _).1 (hXT m)).1, hWX, levelP_eq]
    have e2 : U M p I = U M p fun m _ => levelL ξ (X m) :=
      le_antisymm (hM M p hp _ _ hI (fun m _ => ((memT _).1 (hXT m)).2) fun m => (e1 m).le)
        (hM M p hp _ _ (fun m _ => ((memT _).1 (hXT m)).2) hI fun m => (e1 m).ge)
    have e3 := hex.eq_mean hTc hβ0 hβ1 hp hXT
    rw [div_eq_iff W0.ne'] at e3
    refine lowOf_inj hξ.ne' ?_
    rw [e2, e3, lowOf_modelsLast_self hξ.ne' hw0 (by rw [← hW]; exact W0) hp, sum_mul]
    exact sum_congr rfl fun m _ => by rw [← hWX]; ring
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro M _ p hp x hx
      rw [h M p hp _ fun _ => hx]
      exact modelsLast_known hξ.ne' J ξ w M p hp x hx
    · intro M _ p hp I I' hI hI' hh
      rw [h M p hp I hI, h M p hp I' hI']
      exact modelsLast_eachModel hξ J ξ w M p hp I I' hI hI' hh
    · intro M M' _ _ p p' hp hp' I I' hI hI' hh
      rw [h M p hp I hI, h M' p' hp' I' hI']
      exact modelsLast_self_eachPerson hξ.ne' J hw0 W0 M M' p p' hp hp' I I' hI hI' hh

/-! ### The order of the mean over the models -/

/-- two models with even chances are a law.

The result is the property. -/
theorem half_law : IsLaw (fun _ : Bool => (1 / 2 : ℝ)) := by
  refine ⟨fun _ => by norm_num, ?_⟩
  rw [Fintype.sum_bool]
  norm_num

/-- for two different powers with even chances, a mean of a greater order is less.

* `h0`, `h`, `hab`: `0 < lam`; `lam < xi`; `a ≠ b`
* `lam`: the smaller order (implicit), with `h0`: positive
* `xi`: the greater order (implicit), with `h`: above `lam`
* `a`, `b`: the two powers (implicit), with `hab`: different

The result is the strict inequality. -/
theorem levelP_order {lam xi : ℝ} (h0 : 0 < lam) (h : lam < xi) {a b : ℝ} (hab : a ≠ b) :
    levelP xi (fun _ : Bool => (1 / 2 : ℝ)) (fun k => if k then a else b) <
      levelP lam (fun _ : Bool => (1 / 2 : ℝ)) (fun k => if k then a else b) := by
  have x0 : 0 < xi := h0.trans h
  have r1 : 1 < xi / lam := (one_lt_div h0).2 h
  have hp : ∀ x, lowOf xi x = lowOf lam x ^ (xi / lam) := by
    intro x
    unfold lowOf
    rw [← Real.rpow_mul zero_le_two]
    congr 1
    field_simp
  have hne : lowOf lam a ≠ lowOf lam b := fun e => hab (lowOf_inj h0.ne' e)
  have hs := (strictConvexOn_rpow r1).2 (Set.mem_Ici.2 (lowOf_pos lam a).le)
    (Set.mem_Ici.2 (lowOf_pos lam b).le) hne (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, ← hp] at hs
  rw [levelP_eq, levelP_eq, Fintype.sum_bool, Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have A0 : 0 < 1 / 2 * lowOf lam a + 1 / 2 * lowOf lam b := by
    have := lowOf_pos lam a
    have := lowOf_pos lam b
    positivity
  have e : levelL lam (1 / 2 * lowOf lam a + 1 / 2 * lowOf lam b) =
      levelL xi ((1 / 2 * lowOf lam a + 1 / 2 * lowOf lam b) ^ (xi / lam)) := by
    unfold levelL
    rw [Real.logb_rpow_eq_mul_logb_of_pos A0]
    field_simp
  rw [e]
  refine lt_of_le_of_ne ((levelL_le_iff x0 ((Real.rpow_pos_of_pos A0 _).trans hs)
    (Real.rpow_pos_of_pos A0 _)).2 hs.le) fun e' => hs.ne ?_
  have := congrArg (lowOf xi) e'
  rwa [lowOf_levelL x0.ne' ((Real.rpow_pos_of_pos A0 _).trans hs),
    lowOf_levelL x0.ne' (Real.rpow_pos_of_pos A0 _), eq_comm] at this

/-- for two different powers with even chances, the mean determines its order.

* `h0`, `h1`, `hab`, `h`: `0 < lam`; `0 < xi`; `a ≠ b`; the two means are the same
* `lam`: the one order (implicit), with `h0`: positive
* `xi`: the other order (implicit), with `h1`: positive
* `a`, `b`: the two powers (implicit), with `hab`: different

The result is `lam = xi`. -/
theorem levelP_order_inj {lam xi : ℝ} (h0 : 0 < lam) (h1 : 0 < xi) {a b : ℝ} (hab : a ≠ b)
    (h : levelP lam (fun _ : Bool => (1 / 2 : ℝ)) (fun k => if k then a else b) =
      levelP xi (fun _ : Bool => (1 / 2 : ℝ)) (fun k => if k then a else b)) : lam = xi := by
  rcases lt_trichotomy lam xi with hl | hl | hl
  · exact absurd h (levelP_order h0 hl hab).ne'
  · exact hl
  · exact absurd h (levelP_order h1 hl hab).ne

/-- if all have the same power, everybody's power is this number, shifted by a constant.

* `hξ`, `h1`: `ξ ≠ 0`; `0 < ∑ h, w h`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `ξ`: the exponent over the persons (implicit), with `hξ`: not 0
* `w`: the number of humans of each person (implicit), with `h1`: their sum is positive
* `a`: the power of each person

The result is the equation. -/
theorem levelP_alike {ξ : ℝ} (hξ : ξ ≠ 0) {w : H → ℝ} (h1 : 0 < ∑ h, w h) (a : ℝ) :
    levelP ξ w (fun _ => a) = a + levelL ξ (∑ h, w h) := by
  rw [levelP_same, levelL_mul ξ h1 (lowOf_pos _ _), levelL_lowOf hξ, add_comm]

/-- a mean over the models moves with a constant that is added in all models.

* `hl`, `hp`: `lam ≠ 0`; `IsLaw p`
* `lam`: the order of the mean (implicit), with `hl`: not 0
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model (implicit), with `hp`: a law
* `x`: the number in each model
* `c`: the constant

The result is the equation. -/
theorem levelP_shift {lam : ℝ} (hl : lam ≠ 0) {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p)
    (x : M → ℝ) (c : ℝ) : levelP lam p (fun m => x m + c) = levelP lam p x + c := by
  have h1 : 0 < ∑ m, p m := by rw [hp.2]; exact one_pos
  refine lowOf_inj hl ?_
  rw [lowOf_levelP hl hp.1 h1, lowOf_add, lowOf_levelP hl hp.1 h1, sum_mul]
  exact sum_congr rfl fun m _ => by rw [lowOf_add]; ring

/-- **`modelsLast lam` reads only the prospects of each person, taken alone, exactly if `lam = ξ`.**

* `hJ`, `hJ2`, `hl`, `hξ`, `hw`: `J.OrdConnected`; `J.Nontrivial`; `0 < lam`; `0 < ξ`; `∀ (h : H), 0
  < w h`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `[Nontrivial H]`: there are at least two persons
* `J`: the powers that a person can have (implicit), with `hJ`: with two of them all between them;
  `hJ2`: at least two powers
* `lam`: the order of the mean over the models (implicit), with `hl`: positive
* `ξ`: the exponent over the persons (implicit), with `hξ`: positive
* `w`: the number of humans of each person (implicit), with `hw`: positive

The result is the equivalence. -/
theorem modelsLast_eachPerson_iff [Nontrivial H] {J : Set ℝ} (hJ : J.OrdConnected)
    (hJ2 : J.Nontrivial) {lam ξ : ℝ} (hl : 0 < lam) (hξ : 0 < ξ) {w : H → ℝ}
    (hw : ∀ h, 0 < w h) : AxiomEachPerson J (modelsLast lam ξ w) ↔ lam = ξ := by
  have W0 : 0 < ∑ h, w h := sum_pos (fun h _ => hw h) univ_nonempty
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := hJ2
    have e := (eachModel_eachPerson_iff hJ hξ hw (modelsLast lam ξ w)).1
      ⟨modelsLast_known hl.ne' J ξ w, modelsLast_eachModel hl J ξ w, h⟩ Bool _ half_law
      (fun k _ => if k then a else b) (fun k _ => by split_ifs <;> assumption)
    unfold modelsLast at e
    simp only [levelP_alike hξ.ne' W0] at e
    rw [levelP_shift hl.ne' half_law, levelP_shift hξ.ne' half_law] at e
    exact levelP_order_inj hl hξ hab (add_right_cancel e)
  · rintro rfl
    exact modelsLast_self_eachPerson hl.ne' J (fun h => (hw h).le) W0

/-- **`personsLast lam` is at least as great whenever everybody's power is so in each model, exactly
if `lam = ξ`.**

* `hJ`, `hJ2`, `hl`, `hξ`, `hw`: `J.OrdConnected`; `J.Nontrivial`; `0 < lam`; `0 < ξ`; `∀ (h : H), 0
  < w h`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `[Nontrivial H]`: there are at least two persons
* `J`: the powers that a person can have (implicit), with `hJ`: with two of them all between them;
  `hJ2`: at least two powers
* `lam`: the order of the mean over the models (implicit), with `hl`: positive
* `ξ`: the exponent over the persons (implicit), with `hξ`: positive
* `w`: the number of humans of each person (implicit), with `hw`: positive

The result is the equivalence. -/
theorem personsLast_eachModel_iff [Nontrivial H] {J : Set ℝ} (hJ : J.OrdConnected)
    (hJ2 : J.Nontrivial) {lam ξ : ℝ} (hl : 0 < lam) (hξ : 0 < ξ) {w : H → ℝ}
    (hw : ∀ h, 0 < w h) : AxiomEachModel J ξ w (personsLast lam ξ w) ↔ lam = ξ := by
  have W0 : 0 < ∑ h, w h := sum_pos (fun h _ => hw h) univ_nonempty
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := hJ2
    have e := (eachModel_eachPerson_iff hJ hξ hw (personsLast lam ξ w)).1
      ⟨personsLast_known hl.ne' J ξ w, h, personsLast_eachPerson J lam ξ w⟩ Bool _ half_law
      (fun k _ => if k then a else b) (fun k _ => by split_ifs <;> assumption)
    unfold modelsLast personsLast at e
    simp only [levelP_alike hξ.ne' W0] at e
    rw [levelP_shift hξ.ne' half_law] at e
    exact levelP_order_inj hl hξ hab (add_right_cancel e)
  · rintro rfl
    intro M _ p hp I I' hI hI' h
    rw [personsLast_self hl.ne' (fun h => (hw h).le) W0 hp,
      personsLast_self hl.ne' (fun h => (hw h).le) W0 hp]
    exact modelsLast_eachModel hl J lam w M p hp I I' hI hI' h

end Uncertain

end SafeAgents
