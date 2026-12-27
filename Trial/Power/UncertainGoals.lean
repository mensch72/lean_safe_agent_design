import Trial.Power.UncertainModels
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Power when it is uncertain which of several models holds: the chances of the goals first

Finitely many models, a probability `p(m)` for each of them, and in each model the chance `c(m, h,
g)` that the person `h` reaches the goal `g` when aiming at it. If one knows the model, the power of
`h` is `I_h = (1/ζ) log₂ (1 + ∑_g v_g^(1 − ζ) c_g^ζ)`, where the 1 stands for the goal to stay where
one is, and everybody's power is `P = −(1/ξ) log₂ ∑_h w_h 2^(−ξ I_h)` (`chancePower`). In the main
theorem a goal is a path of waypoints, and its chance is the product of the chances on the way.

The version `chancesFirst`: average the chance of each goal over the models, then compute the power
as if this were one model. `onlyChances_iff`: this is the only version that gives the known metric
if the chances are known, and reads nothing but the averaged chances (`AxiomOnlyChances`).

Other demands for the uncertain case, here on versions that read the chances:

* `AxiomSameInEach`: if everybody's power is `x` whichever model holds, it is `x`;
* `AxiomEachPersonPower`: only the prospects of each person, taken alone, count: with which
  probability the person has which power.

`UncertainClash.lean` says which of the demands go together; the lemma `exponent_one_of_mid` here is
the first half of the proof: one person who has one goal in one model and another goal in the other.

Definitions: `chanceCount`, `chancePower`, `ChanceUnderBelief`, `AreChances`, `meanChance`,
`chancesFirst`, `AxiomKnownChances`, `AxiomSameInEach`, `AxiomEachPersonPower`, `AxiomOnlyChances`.
-/

namespace SafeAgents

open Finset WholeLow WholeAgg

namespace Uncertain

variable {H G : Type} [Fintype H] [Fintype G]

/-! ### Power from the chances of goals -/

/-- **the count of the goals of one person**: `1 + ∑_g v_g^(1 − ζ) c_g^ζ`. The 1 stands for the goal
to stay where one is.

* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count
* `v`: the volume of each goal
* `c`: the chance of each goal

The result is a number. -/
noncomputable def chanceCount (ζ : ℝ) (v c : G → ℝ) : ℝ := 1 + ∑ g, v g ^ (1 - ζ) * c g ^ ζ

/-- **everybody's power in one model, from the chances of the goals.**

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `v`: the volume of each goal for each person
* `c`: the chance of each goal for each person

The result is a number, in bits. -/
noncomputable def chancePower (ζ ξ : ℝ) (w : H → ℝ) (v c : H → G → ℝ) : ℝ :=
  levelP ξ w fun h => levelI ζ (chanceCount ζ (v h) (c h))

/-- the type of the versions of everybody's power that read, for finitely many models, their
probabilities and the chance of each goal for each person in each model.

* `H`: the persons
* `G`: the goals

The result is a type. -/
abbrev ChanceUnderBelief (H G : Type) : Type 1 :=
  ∀ (M : Type) [Fintype M], (M → ℝ) → (M → H → G → ℝ) → ℝ

omit [Fintype H] [Fintype G] in
/-- the numbers are chances: between 0 and 1.

* `H`: the persons (implicit)
* `G`: the goals (implicit)
* `c`: a number for each person and goal

The result is a proposition. -/
def AreChances (c : H → G → ℝ) : Prop := ∀ h g, 0 ≤ c h g ∧ c h g ≤ 1

omit [Fintype H] [Fintype G] in
/-- the chance of each goal, averaged over the models.

* `H`: the persons (implicit)
* `G`: the goals (implicit)
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model
* `c`: the chances in each model

The result: for each person and goal a number. -/
noncomputable def meanChance {M : Type} [Fintype M] (p : M → ℝ) (c : M → H → G → ℝ) :
    H → G → ℝ := fun h g => ∑ m, p m * c m h g

/-- **the version "chances first"**: the chance of each goal is averaged over the models, and the
power is computed as if this were one model.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `v`: the volume of each goal for each person

The result is the version. -/
noncomputable def chancesFirst (ζ ξ : ℝ) (w : H → ℝ) (v : H → G → ℝ) : ChanceUnderBelief H G :=
  fun _ _ p c => chancePower ζ ξ w v (meanChance p c)

/-! ### The demands -/

/-- **if the chances are known, the metric is the known one**: if they are the same in all models,
the number is `chancePower`.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `v`: the volume of each goal for each person
* `U`: the version

The result is a proposition. -/
def AxiomKnownChances (ζ ξ : ℝ) (w : H → ℝ) (v : H → G → ℝ) (U : ChanceUnderBelief H G) : Prop :=
  ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ c : H → G → ℝ, AreChances c →
    U M p (fun _ => c) = chancePower ζ ξ w v c

/-- **if everybody's power is `x` whichever model holds, then it is `x`.**

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `v`: the volume of each goal for each person
* `U`: the version

The result is a proposition. -/
def AxiomSameInEach (ζ ξ : ℝ) (w : H → ℝ) (v : H → G → ℝ) (U : ChanceUnderBelief H G) : Prop :=
  ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ c : M → H → G → ℝ, (∀ m, AreChances (c m)) →
    ∀ x : ℝ, (∀ m, chancePower ζ ξ w v (c m) = x) → U M p c = x

omit [Fintype H] in
/-- **only the prospects of each person count, taken alone**: if each person has each power with the
same probability in two cases, the number is the same.

* `H`: the persons (implicit)
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count
* `v`: the volume of each goal for each person
* `U`: the version

The result is a proposition. -/
def AxiomEachPersonPower (ζ : ℝ) (v : H → G → ℝ) (U : ChanceUnderBelief H G) : Prop :=
  ∀ (M M' : Type) [Fintype M] [Fintype M'] (p : M → ℝ) (p' : M' → ℝ), IsLaw p → IsLaw p' →
    ∀ (c : M → H → G → ℝ) (c' : M' → H → G → ℝ), (∀ m, AreChances (c m)) →
    (∀ m, AreChances (c' m)) →
    (∀ h, SameLaw p (fun m => levelI ζ (chanceCount ζ (v h) (c m h))) p'
      (fun m => levelI ζ (chanceCount ζ (v h) (c' m h)))) → U M p c = U M' p' c'

omit [Fintype H] [Fintype G] in
/-- **only the chances of the goals count**: if each goal of each person has the same chance,
averaged over the models, in two cases, the number is the same.

* `H`: the persons (implicit)
* `G`: the goals (implicit)
* `U`: the version

The result is a proposition. -/
def AxiomOnlyChances (U : ChanceUnderBelief H G) : Prop :=
  ∀ (M M' : Type) [Fintype M] [Fintype M'] (p : M → ℝ) (p' : M' → ℝ), IsLaw p → IsLaw p' →
    ∀ (c : M → H → G → ℝ) (c' : M' → H → G → ℝ), (∀ m, AreChances (c m)) →
    (∀ m, AreChances (c' m)) → meanChance p c = meanChance p' c' → U M p c = U M' p' c'

/-! ### Chances first: the version that only the chances leave -/

omit [Fintype H] [Fintype G] in
/-- averaged chances are chances.

* `hp`, `hc`: `IsLaw p`; `∀ (m : M), AreChances (c m)`
* `H`: the persons (implicit)
* `G`: the goals (implicit)
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model (implicit), with `hp`: a law
* `c`: the chances in each model (implicit), with `hc`: between 0 and 1

The result is the property. -/
theorem meanChance_ok {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p) {c : M → H → G → ℝ}
    (hc : ∀ m, AreChances (c m)) : AreChances (meanChance p c) := by
  intro h g
  refine ⟨sum_nonneg fun m _ => mul_nonneg (hp.1 m) (hc m h g).1, ?_⟩
  calc meanChance p c h g ≤ ∑ m, p m * 1 :=
        sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hc m h g).2 (hp.1 m)
    _ = 1 := by simp [hp.2]

omit [Fintype H] [Fintype G] in
/-- chances that are the same in all models stay as they are.

* `hp`: `IsLaw p`
* `H`: the persons (implicit)
* `G`: the goals (implicit)
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probability of each model (implicit), with `hp`: a law
* `c`: the chances, the same in all models

The result is the equation. -/
theorem meanChance_const {M : Type} [Fintype M] {p : M → ℝ} (hp : IsLaw p) (c : H → G → ℝ) :
    meanChance p (fun _ => c) = c := by
  funext h g
  unfold meanChance
  rw [← sum_mul, hp.2, one_mul]

/-- a single model with the probability 1 is a law.

The result is the property. -/
theorem unit_law : IsLaw (fun _ : Unit => (1 : ℝ)) := ⟨fun _ => zero_le_one, by simp⟩

/-- **"chances first" is the only version that reads nothing but the averaged chances and gives the
known metric if the chances are known.**

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `v`: the volume of each goal for each person
* `U`: the version

The result is the equivalence. -/
theorem onlyChances_iff (ζ ξ : ℝ) (w : H → ℝ) (v : H → G → ℝ) (U : ChanceUnderBelief H G) :
    (AxiomKnownChances ζ ξ w v U ∧ AxiomOnlyChances U) ↔
      ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ c : M → H → G → ℝ,
        (∀ m, AreChances (c m)) → U M p c = chancesFirst ζ ξ w v M p c := by
  constructor
  · rintro ⟨hK, hC⟩ M _ p hp c hc
    have h := hC M Unit p _ hp unit_law c (fun _ => meanChance p c) hc
      (fun _ => meanChance_ok hp hc) (meanChance_const unit_law _).symm
    rw [h, hK Unit _ unit_law _ (meanChance_ok hp hc)]
    rfl
  · intro h
    refine ⟨fun M _ p hp c hc => ?_, fun M M' _ _ p p' hp hp' c c' hc hc' e => ?_⟩
    · rw [h M p hp _ fun _ => hc]
      unfold chancesFirst
      rw [meanChance_const hp]
    · rw [h M p hp c hc, h M' p' hp' c' hc']
      unfold chancesFirst
      rw [e]

/-- "the same in each model" contains "known chances give the known metric".

* `h`: `AxiomSameInEach ζ ξ w v U`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`, `ξ`: the exponents of the count and over the persons (implicit)
* `w`: the number of humans of each person (implicit)
* `v`: the volume of each goal for each person (implicit)
* `U`: the version (implicit), with `h`: it has the property

The result is the property. -/
theorem AxiomSameInEach.known {ζ ξ : ℝ} {w : H → ℝ} {v : H → G → ℝ} {U : ChanceUnderBelief H G}
    (h : AxiomSameInEach ζ ξ w v U) : AxiomKnownChances ζ ξ w v U :=
  fun M _ p hp _ hc => h M p hp _ (fun _ => hc) _ fun _ => rfl

/-! ### Counts and powers -/

/-- the count is positive.

* `hv`, `hc`: `∀ (g : G), 0 < v g`; `∀ (g : G), 0 ≤ c g`
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count (implicit)
* `v`: the volume of each goal (implicit), with `hv`: positive
* `c`: the chance of each goal (implicit), with `hc`: not negative

The result is the inequality. -/
theorem chanceCount_pos {ζ : ℝ} {v c : G → ℝ} (hv : ∀ g, 0 < v g) (hc : ∀ g, 0 ≤ c g) :
    0 < chanceCount ζ v c :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun g _ =>
    mul_nonneg (Real.rpow_nonneg (hv g).le _) (Real.rpow_nonneg (hc g) _))

/-- the lack of power of all, from the counts of the persons: `∑_h w_h V_h^(−ξ/ζ)`.

* `hξ`, `hw`, `h1`: `ξ ≠ 0`; `∀ (h : H), 0 ≤ w h`; `0 < ∑ h, w h`
* `hv`, `hc`: `∀ (h : H) (g : G), 0 < v h g`; `∀ (h : H) (g : G), 0 ≤ c h g`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count (implicit)
* `ξ`: the exponent over the persons (implicit), with `hξ`: not 0
* `w`: the number of humans of each person (implicit), with `hw`: not negative; `h1`: not all are 0
* `v`: the volume of each goal for each person (implicit), with `hv`: positive
* `c`: the chance of each goal for each person (implicit), with `hc`: not negative

The result is the equation. -/
theorem lowOf_chancePower {ζ ξ : ℝ} (hξ : ξ ≠ 0) {w : H → ℝ} (hw : ∀ h, 0 ≤ w h)
    (h1 : 0 < ∑ h, w h) {v c : H → G → ℝ} (hv : ∀ h g, 0 < v h g) (hc : ∀ h g, 0 ≤ c h g) :
    lowOf ξ (chancePower ζ ξ w v c) =
      ∑ h, w h * chanceCount ζ (v h) (c h) ^ (-(ξ / ζ)) := by
  unfold chancePower
  rw [lowOf_levelP hξ hw h1]
  exact sum_congr rfl fun h _ => by
    unfold lowOf
    rw [two_rpow_neg_levelI (chanceCount_pos (hv h) (hc h))]

open Classical in
/-- the count of a person who can reach at most two goals.

* `hζ`, `hg`: `ζ ≠ 0`; `g₁ ≠ g₂`
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count (implicit), with `hζ`: not 0
* `v`: the volume of each goal
* `g₁`, `g₂`: the two goals (implicit), with `hg`: different
* `a`, `b`: their chances

The result is the equation. -/
theorem chanceCount_two {ζ : ℝ} (hζ : ζ ≠ 0) (v : G → ℝ) {g₁ g₂ : G} (hg : g₁ ≠ g₂) (a b : ℝ) :
    chanceCount ζ v (fun g => if g = g₁ then a else if g = g₂ then b else 0) =
      1 + (v g₁ ^ (1 - ζ) * a ^ ζ + v g₂ ^ (1 - ζ) * b ^ ζ) := by
  unfold chanceCount
  congr 1
  have e : ∀ g, v g ^ (1 - ζ) * (if g = g₁ then a else if g = g₂ then b else 0) ^ ζ =
      (if g = g₁ then v g₁ ^ (1 - ζ) * a ^ ζ else 0) +
        if g = g₂ then v g₂ ^ (1 - ζ) * b ^ ζ else 0 := by
    intro g
    by_cases h1 : g = g₁
    · subst h1
      simp [hg]
    · by_cases h2 : g = g₂
      · subst h2
        simp [h1]
      · simp [h1, h2, Real.zero_rpow hζ]
  rw [sum_congr rfl fun g _ => e g, sum_add_distrib]
  simp

/-! ### Which demands go together -/

/-- two models with even chances: what the version is that reads only the chances.

* `hK`, `hC`, `h1`, `h2`: `AxiomKnownChances ζ ξ w v U`; `AxiomOnlyChances U`; `AreChances c`;
  `AreChances c'`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `ζ`, `ξ`: the exponents of the count and over the persons (implicit)
* `w`: the number of humans of each person (implicit)
* `v`: the volume of each goal for each person (implicit)
* `U`: the version (implicit), with `hK`, `hC`: it has the two properties
* `c`: the chances in the one model (implicit), with `h1`: between 0 and 1
* `c'`: the chances in the other model (implicit), with `h2`: between 0 and 1

The result: it is everybody's power for the middle of the two chances. -/
theorem mid_of_demands {ζ ξ : ℝ} {w : H → ℝ} {v : H → G → ℝ} {U : ChanceUnderBelief H G}
    (hK : AxiomKnownChances ζ ξ w v U) (hC : AxiomOnlyChances U) {c c' : H → G → ℝ}
    (h1 : AreChances c) (h2 : AreChances c') :
    U Bool (fun _ => 1 / 2) (fun k => if k then c else c') =
      chancePower ζ ξ w v fun h g => (c h g + c' h g) / 2 := by
  have h3 : ∀ k : Bool, AreChances (if k then c else c') := by
    intro k
    cases k
    · exact h2
    · exact h1
  have e := (onlyChances_iff ζ ξ w v U).1 ⟨hK, hC⟩ Bool _ half_law (fun k => if k then c else c') h3
  rw [e]
  unfold chancesFirst
  congr 1
  funext h g
  unfold meanChance
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  ring

open Classical in
/-- **one person with two goals: only `ζ = 1` is left**, if everybody's power stays the same in the
middle of two cases in which each person has the same count. In the one case the person has the one
goal, in the other case the other goal.

* `hζ`, `hξ`, `hw`, `hv`: `0 < ζ`; `0 < ξ`; `∀ (h : H), 0 < w h`; `∀ (h : H) (g : G), 0 < v h g`
* `h`: the property of the middle
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `G`: the goals (implicit)
* `[Fintype G]`: finitely many goals
* `[Nontrivial G]`: there are at least two goals
* `[Nonempty H]`: there is a person
* `ζ`: the exponent of the count (implicit), with `hζ`: positive
* `ξ`: the exponent over the persons (implicit), with `hξ`: positive
* `w`: the number of humans of each person (implicit), with `hw`: positive
* `v`: the volume of each goal for each person (implicit), with `hv`: positive

The result is `ζ = 1`. -/
theorem exponent_one_of_mid [Nontrivial G] [Nonempty H] {ζ ξ : ℝ} (hζ : 0 < ζ) (hξ : 0 < ξ)
    {w : H → ℝ} (hw : ∀ h, 0 < w h) {v : H → G → ℝ} (hv : ∀ h g, 0 < v h g)
    (h : ∀ c c' : H → G → ℝ, AreChances c → AreChances c' →
      (∀ h, chanceCount ζ (v h) (c h) = chanceCount ζ (v h) (c' h)) →
      chancePower ζ ξ w v (fun h g => (c h g + c' h g) / 2) = chancePower ζ ξ w v c) : ζ = 1 := by
  obtain ⟨h₀⟩ := ‹Nonempty H›
  obtain ⟨g₁, g₂, hg⟩ := exists_pair_ne G
  have W0 : 0 < ∑ h, w h := sum_pos (fun h _ => hw h) ⟨h₀, mem_univ _⟩
  have hw0 : ∀ h, 0 ≤ w h := fun h => (hw h).le
  have k1 : 0 < v h₀ g₁ ^ (1 - ζ) := Real.rpow_pos_of_pos (hv _ _) _
  have k2 : 0 < v h₀ g₂ ^ (1 - ζ) := Real.rpow_pos_of_pos (hv _ _) _
  obtain ⟨u, hu⟩ : ∃ u, u = min (v h₀ g₁ ^ (1 - ζ)) (v h₀ g₂ ^ (1 - ζ)) := ⟨_, rfl⟩
  have u0 : 0 < u := by rw [hu]; exact lt_min k1 k2
  have root : ∀ k, 0 < k → u ≤ k → ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ k * a ^ ζ = u := by
    intro k hk huk
    refine ⟨(u / k) ^ (1 / ζ), by positivity,
      Real.rpow_le_one (by positivity) ((div_le_one hk).2 huk) (by positivity), ?_⟩
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hζ.ne', Real.rpow_one]
    field_simp
  obtain ⟨a, a0, a1, ha⟩ := root _ k1 (by rw [hu]; exact min_le_left _ _)
  obtain ⟨b, b0, b1, hb⟩ := root _ k2 (by rw [hu]; exact min_le_right _ _)
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → H → G → ℝ, F = fun x y h g =>
      if h = h₀ then (if g = g₁ then x else if g = g₂ then y else 0) else 0 := ⟨_, rfl⟩
  have F0 : ∀ x y, F x y h₀ = fun g => if g = g₁ then x else if g = g₂ then y else 0 := by
    intro x y; rw [hF]; simp
  have F1 : ∀ x y h, h ≠ h₀ → F x y h = fun _ => 0 := by
    intro x y h hh; rw [hF]; simp [hh]
  have ok : ∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → AreChances (F x y) := by
    intro x y hx hx' hy hy' h g
    rw [hF]
    dsimp only
    split_ifs <;> constructor <;> first | assumption | norm_num
  have cnt : ∀ x y, chanceCount ζ (v h₀) (F x y h₀) =
      1 + (v h₀ g₁ ^ (1 - ζ) * x ^ ζ + v h₀ g₂ ^ (1 - ζ) * y ^ ζ) := by
    intro x y; rw [F0]; exact chanceCount_two hζ.ne' _ hg x y
  have hmid : (fun h g => (F a 0 h g + F 0 b h g) / 2) = F (a / 2) (b / 2) := by
    funext h g
    rw [hF]
    dsimp only
    split_ifs <;> ring
  have e := h (F a 0) (F 0 b) (ok a 0 a0 a1 le_rfl zero_le_one) (ok 0 b le_rfl zero_le_one b0 b1)
    fun h => by
      by_cases hh : h = h₀
      · rw [hh, cnt, cnt, Real.zero_rpow hζ.ne', ha, hb]; ring
      · rw [F1 _ _ h hh, F1 _ _ h hh]
  rw [hmid] at e
  have e2 := congrArg (lowOf ξ) e
  rw [lowOf_chancePower hξ.ne' hw0 W0 hv fun h g =>
      (ok (a / 2) (b / 2) (by linarith) (by linarith) (by linarith) (by linarith) h g).1,
    lowOf_chancePower hξ.ne' hw0 W0 hv fun h g => (ok a 0 a0 a1 le_rfl zero_le_one h g).1,
    ← add_sum_erase _ _ (mem_univ h₀), ← add_sum_erase _ _ (mem_univ h₀),
    sum_congr rfl fun h hh => by rw [F1 (a / 2) (b / 2) h (ne_of_mem_erase hh),
      ← F1 a 0 h (ne_of_mem_erase hh)]] at e2
  have e3 := mul_left_cancel₀ (hw h₀).ne' (add_right_cancel e2)
  have hpos : ∀ x y, 0 ≤ x → 0 ≤ y → 0 < chanceCount ζ (v h₀) (F x y h₀) := by
    intro x y hx hy
    rw [cnt]
    positivity
  have e4 := (Real.rpow_left_inj (hpos _ _ (by linarith) (by linarith)).le (hpos a 0 a0 le_rfl).le
    (neg_ne_zero.2 (div_pos hξ hζ).ne')).1 e3
  rw [cnt, cnt, Real.zero_rpow hζ.ne', Real.div_rpow a0 zero_le_two, Real.div_rpow b0 zero_le_two,
    ha, mul_div_assoc', mul_div_assoc', ha, hb] at e4
  have e5 : (2 : ℝ) ^ ζ = 2 ^ (1 : ℝ) := by
    have h2 : 0 < (2 : ℝ) ^ ζ := by positivity
    field_simp at e4
    rw [Real.rpow_one]
    nlinarith
  exact (Real.rpow_right_inj two_pos (by norm_num)).1 e5

end Uncertain

end SafeAgents
