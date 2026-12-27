import Trial.Power.UncertainLearning

/-!
# A look that changes nothing for the persons

It is uncertain which of finitely many models holds; `p` is the belief about it. A *look* only tells
something about the model: the chances of the persons in each model stay as they are, and after the
observation `o` the belief is `beliefAfter p l o` (`UncertainLearning.lean`). What does the metric
do at a look?

Let `f` be a known metric of whatever a model contains (for example everybody's power, from the
power of each person), and `U` a version of it for uncertain models. Two demands:

* `AxiomCertain`: if one model is certain, the number is `f` of this model;
* `AxiomLook`: `2^(−η U)` before a look is the mean of its values after it.

`look_iff`: for `η ≠ 0` exactly one version meets both, `U = −(1/η) log₂ ∑_m p(m) 2^(−η f(m))`. If
`f` is everybody's power computed from the powers of the persons, this is the version with the
models last and the exponent `η` over the models (`modelsLast_look_iff`). The version with the
chances first never meets `AxiomLook` (`chancesFirst_not_look`).

What this means for a robot that may not lower the number:

* with the models last a look never makes up for a loss. If an act leaves everybody at most as much
  power as before in each model, then `2^(−λ P)` is on average not smaller after the act and any
  look (`look_never_pays`), and greater if the act takes something away in a model that is possible
  (`look_never_pays_strict`);
* with the chances first a look can make up for a loss if `ζ > 1`: there are models such that an act
  that shows which one holds, and leaves only the chance `δ` of the one goal there, does not lower
  the count (`look_pays`). If `ζ < 1`, a look that takes nothing away can lower the count
  (`look_costs`).

Definitions: `UnderBelief`, `AxiomCertain`, `AxiomLook`.
-/

namespace SafeAgents
namespace Uncertain

open Finset WholeLow WholeAgg

/-- the type of the versions of a metric for uncertain models: from the probabilities of finitely
many models and the contents of each model they compute a number.

* `X`: what a model contains

The result is a type. -/
abbrev UnderBelief (X : Type) : Type 1 := ∀ (M : Type) [Fintype M], (M → ℝ) → (M → X) → ℝ

/-- **if one model is certain, the number is the known metric of this model.**

* `X`: what a model contains (implicit)
* `f`: the known metric
* `U`: the version

The result is a proposition. -/
def AxiomCertain {X : Type} (f : X → ℝ) (U : UnderBelief X) : Prop :=
  ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ (x : M → X) (m : M), p m = 1 →
    U M p x = f (x m)

/-- **a look changes nothing on average**: `2^(−η U)` before an observation that only tells
something about the model is the mean of its values after the observation.

* `X`: what a model contains (implicit)
* `η`: the exponent with which the number enters the mean
* `U`: the version

The result is a proposition. -/
def AxiomLook {X : Type} (η : ℝ) (U : UnderBelief X) : Prop :=
  ∀ (M O : Type) [Fintype M] [Fintype O] (p : M → ℝ) (l : M → O → ℝ), IsLaw p →
    (∀ m, IsLaw (l m)) → ∀ x : M → X,
      lowOf η (U M p x) = ∑ o, seenChance p l o * lowOf η (U M (beliefAfter p l o) x)

variable {M O : Type} [Fintype M]

/-- if one model has the probability 1, every other model has the probability 0.

* `hp`, `h`, `hn`: `IsLaw p`; `p m = 1`; `n ≠ m`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `p`: the probabilities of the models (implicit), with `hp`: a law
* `m`: the certain model (implicit), with `h`: its probability is 1
* `n`: a model (implicit), with `hn`: another one

The result is the equation. -/
theorem others_zero {p : M → ℝ} (hp : IsLaw p) {m : M} (h : p m = 1) {n : M} (hn : n ≠ m) :
    p n = 0 := by
  classical
  have h2 := hp.2
  rw [← add_sum_erase univ p (mem_univ m), h] at h2
  have h3 : ∑ i ∈ univ.erase m, p i = 0 := by linarith
  exact (sum_eq_zero_iff_of_nonneg fun i _ => hp.1 i).1 h3 n (mem_erase.2 ⟨hn, mem_univ n⟩)

/-- if one model is certain, the mean over the models is the number of this model.

* `hη`, `hp`, `h`: `η ≠ 0`; `IsLaw p`; `p m = 1`
* `M`: the models (implicit)
* `[Fintype M]`: finitely many models
* `η`: the exponent (implicit), with `hη`: not 0
* `p`: the probabilities of the models (implicit), with `hp`: a law
* `y`: the number of each model
* `m`: the certain model (implicit), with `h`: its probability is 1

The result is the equation. -/
theorem levelP_certain {η : ℝ} (hη : η ≠ 0) {p : M → ℝ} (hp : IsLaw p) (y : M → ℝ) {m : M}
    (h : p m = 1) : levelP η p y = y m := by
  classical
  refine lowOf_inj hη ?_
  rw [lowOf_levelP hη hp.1 (by rw [hp.2]; exact one_pos), sum_eq_single m]
  · rw [h, one_mul]
  · intro n _ hn
    rw [others_zero hp h hn, zero_mul]
  · intro hm
    exact absurd (mem_univ m) hm

/-- **exactly one version for uncertain models gives the known metric for a certain model and is
changed by no look on average**: `U = −(1/η) log₂ ∑_m p(m) 2^(−η f(m))`.

* `hη`: `η ≠ 0`
* `X`: what a model contains (implicit)
* `η`: the exponent (implicit), with `hη`: not 0
* `f`: the known metric
* `U`: the version

The result is the equivalence. -/
theorem look_iff {X : Type} {η : ℝ} (hη : η ≠ 0) (f : X → ℝ) (U : UnderBelief X) :
    (AxiomCertain f U ∧ AxiomLook η U) ↔
      ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ x : M → X,
        U M p x = levelP η p fun m => f (x m) := by
  classical
  constructor
  · rintro ⟨hC, hL⟩ M _ p hp x
    refine lowOf_inj hη ?_
    have hl : ∀ m : M, IsLaw (fun o : M => if o = m then (1 : ℝ) else 0) := fun m =>
      ⟨fun o => by show (0 : ℝ) ≤ if o = m then 1 else 0; split_ifs <;> norm_num, by simp⟩
    have hs : ∀ o : M, seenChance p (fun m o => if o = m then (1 : ℝ) else 0) o = p o := by
      intro o
      simp [seenChance]
    rw [hL M M p (fun m o => if o = m then 1 else 0) hp hl x,
      lowOf_levelP hη hp.1 (by rw [hp.2]; exact one_pos)]
    refine sum_congr rfl fun o _ => ?_
    rw [hs o]
    rcases eq_or_ne (p o) 0 with h0 | h0
    · rw [h0, zero_mul, zero_mul]
    · have hb : IsLaw (beliefAfter p (fun m o => if o = m then (1 : ℝ) else 0) o) :=
        beliefAfter_law hp.1 (fun m o => (hl m).1 o) (by rw [hs o]; exact h0)
      have h1 : beliefAfter p (fun m o => if o = m then (1 : ℝ) else 0) o o = 1 := by
        rw [beliefAfter, hs o]
        simp [h0]
      rw [hC M _ hb x o h1]
  · intro h
    refine ⟨fun M _ p hp x m hm => ?_, fun M O _ _ p l hp hl x => ?_⟩
    · rw [h M p hp x, levelP_certain hη hp _ hm]
    · rw [h M p hp x, lowOf_levelP hη hp.1 (by rw [hp.2]; exact one_pos),
        ← sum_after hp hl fun m => lowOf η (f (x m))]
      refine sum_congr rfl fun o _ => ?_
      rcases eq_or_ne (seenChance p l o) 0 with h0 | h0
      · rw [h0, zero_mul, zero_mul]
      · have hb := beliefAfter_law hp.1 (fun m o => (hl m).1 o) h0
        rw [h M _ hb x, lowOf_levelP hη hb.1 (by rw [hb.2]; exact one_pos)]

variable {H G : Type} [Fintype H] [Fintype G]

/-- **everybody's power, computed from the power of each person: exactly the version with the models
last is changed by no look on average.** The exponent over the models is the one of the demand.

* `hη`: `η ≠ 0`
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `η`: the exponent (implicit), with `hη`: not 0
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `U`: the version

The result is the equivalence. -/
theorem modelsLast_look_iff {η : ℝ} (hη : η ≠ 0) (ξ : ℝ) (w : H → ℝ) (U : PowerUnderBelief H) :
    (AxiomCertain (levelP ξ w) U ∧ AxiomLook η U) ↔
      ∀ (M : Type) [Fintype M] (p : M → ℝ), IsLaw p → ∀ I : M → H → ℝ,
        U M p I = modelsLast η ξ w M p I :=
  look_iff hη (levelP ξ w) U

/-- the version with the chances first gives the known power if one model is certain.

* `H`: the persons (implicit)
* `G`: the goals (implicit)
* `[Fintype H]`: finitely many persons
* `[Fintype G]`: finitely many goals
* `ζ`: the exponent of the count
* `ξ`: the exponent over the persons
* `w`: the number of humans of each person
* `v`: the volume of each goal for each person

The result is the demand `AxiomCertain`. -/
theorem chancesFirst_certain (ζ ξ : ℝ) (w : H → ℝ) (v : H → G → ℝ) :
    AxiomCertain (chancePower ζ ξ w v) (chancesFirst ζ ξ w v) := by
  classical
  intro M _ p hp c m hm
  have : meanChance p c = c m := by
    funext h g
    simp only [meanChance]
    rw [sum_eq_single m]
    · rw [hm, one_mul]
    · intro n _ hn
      rw [others_zero hp hm hn, zero_mul]
    · intro h'
      exact absurd (mem_univ m) h'
  simp only [chancesFirst, this]

/-- **with the chances first a look can change the number**, whatever the exponent of the demand is.

* `hζ`, `hξ`, `hη`, `hw`, `hv`: `0 < ζ`; `0 < ξ`; `0 < η`; `∀ (h : H), 0 < w h`; `∀ (h : H) (g : G),
  0 < v h g`
* `H`: the persons (implicit)
* `G`: the goals (implicit)
* `[Fintype H]`: finitely many persons
* `[Fintype G]`: finitely many goals
* `[Nonempty H]`: there is a person
* `[Nontrivial G]`: there are at least two goals
* `ζ`: the exponent of the count (implicit), with `hζ`: positive
* `ξ`: the exponent over the persons (implicit), with `hξ`: positive
* `η`: the exponent of the demand (implicit), with `hη`: positive
* `w`: the number of humans of each person (implicit), with `hw`: positive
* `v`: the volume of each goal for each person (implicit), with `hv`: positive

The result: `AxiomLook` fails. -/
theorem chancesFirst_not_look [Nonempty H] [Nontrivial G] {ζ ξ η : ℝ} (hζ : 0 < ζ) (hξ : 0 < ξ)
    (hη : 0 < η) {w : H → ℝ} (hw : ∀ h, 0 < w h) {v : H → G → ℝ} (hv : ∀ h g, 0 < v h g) :
    ¬ AxiomLook η (chancesFirst ζ ξ w v) := by
  classical
  intro hL
  have key := (look_iff hη.ne' (chancePower ζ ξ w v) (chancesFirst ζ ξ w v)).1
    ⟨chancesFirst_certain ζ ξ w v, hL⟩
  have hS : AxiomSameInEach ζ ξ w v (chancesFirst ζ ξ w v) := by
    intro M _ p hp c _ x hx
    rw [key M p hp c]
    simp only [hx]
    refine lowOf_inj hη.ne' ?_
    rw [lowOf_levelP hη.ne' hp.1 (by rw [hp.2]; exact one_pos), ← sum_mul, hp.2, one_mul]
  obtain ⟨hs, h1⟩ := (sameInEach_onlyChances_iff hζ hξ hw hv).1
    ⟨chancesFirst ζ ξ w v, hS, (chancesFirst_known ζ ξ w v).2⟩
  subst h1
  obtain ⟨h₀⟩ := ‹Nonempty H›
  obtain ⟨g₀⟩ := (inferInstance : Nonempty G)
  have hu : (univ : Finset H) = {h₀} := by
    ext h
    simp [Subsingleton.elim h h₀]
  obtain ⟨C, hval⟩ : ∃ C : ℝ, ∀ x : ℝ,
      chancePower 1 ξ w v (fun _ g => if g = g₀ then x else 0) = Real.logb 2 (1 + x) + C := by
    refine ⟨levelL ξ (∑ h, w h), fun x => ?_⟩
    have : ∀ h : H, levelI 1 (chanceCount 1 (v h) fun g => if g = g₀ then x else 0) =
        Real.logb 2 (1 + x) := by
      intro h
      rw [chanceCount_one, levelI, div_one, one_mul]
      simp
    simp only [chancePower, this]
    exact levelP_alike hξ.ne' (sum_pos (fun h _ => hw h) univ_nonempty) _
  have hl : IsLaw (fun _ : Bool => (1 / 2 : ℝ)) := ⟨fun _ => by norm_num, by norm_num⟩
  have h2 := key Bool (fun _ => 1 / 2) hl
    (fun k _ g => if g = g₀ then (if k then 1 else 0) else 0)
  have h3 : meanChance (H := H) (fun _ : Bool => (1 / 2 : ℝ))
      (fun k _ g => if g = g₀ then (if k then (1 : ℝ) else 0) else 0) =
      fun _ g => if g = g₀ then 1 / 2 else 0 := by
    funext h g
    simp only [meanChance, Fintype.sum_bool]
    split_ifs <;> simp_all
  rw [chancesFirst, h3, hval] at h2
  simp only [hval] at h2
  rw [levelP_shift hη.ne' hl, add_left_inj] at h2
  have hpow : ∀ y : ℝ, 0 < y → lowOf η (Real.logb 2 y) = y ^ (-η) := by
    intro y hy
    rw [lowOf, show -(η * Real.logb 2 y) = Real.logb 2 y * (-η) by ring,
      Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num) hy]
  have h4 := congrArg (lowOf η) h2
  rw [lowOf_levelP hη.ne' hl.1 (by rw [hl.2]; exact one_pos), hpow _ (by norm_num),
    Fintype.sum_bool, hpow _ (by norm_num), hpow _ (by norm_num)] at h4
  have h5 := half_step hη one_pos
  norm_num at h4 h5
  linarith

/-- `2^(−η x)` does not grow with `x`.

* `hη`, `h`: `0 < η`; `x ≤ y`
* `η`: the exponent (implicit), with `hη`: positive
* `x`: the smaller number (implicit)
* `y`: the greater number (implicit), with `h`: not below `x`

The result is the inequality. -/
theorem low_of_le {η : ℝ} (hη : 0 < η) {x y : ℝ} (h : x ≤ y) : lowOf η y ≤ lowOf η x :=
  not_lt.1 fun hh => not_lt.2 h ((lowOf_lt_iff hη).1 hh)

/-- **with the models last a look does not make up for a loss**: if an act leaves everybody at most
as much power as before in each model, then `2^(−λ P)` is on average not smaller after the act and
the look.

* `hlam`, `hp`, `hl`, `h`: `0 < lam`; `IsLaw p`; `∀ (m : M), IsLaw (l m)`; `∀ (m : M), levelP ξ w
  (I' m) ≤ levelP ξ w (I m)`
* `M`: the models (implicit)
* `O`: the observations (implicit)
* `[Fintype M]`: finitely many models
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `[Fintype O]`: finitely many observations
* `lam`: the exponent over the models (implicit), with `hlam`: positive
* `ξ`: the exponent over the persons (implicit)
* `w`: the number of humans of each person (implicit)
* `p`: the probabilities of the models (implicit), with `hp`: a law
* `l`: the chance of each observation in each model (implicit), with `hl`: a law in each model
* `I`: the power of each person in each model before the act (implicit)
* `I'`: the power of each person in each model after the act (implicit), with `h`: everybody's power
  is at most the one before

The result is the inequality. -/
theorem look_never_pays [Fintype O] {lam ξ : ℝ} (hlam : 0 < lam) {w : H → ℝ} {p : M → ℝ}
    (hp : IsLaw p) {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m)) {I I' : M → H → ℝ}
    (h : ∀ m, levelP ξ w (I' m) ≤ levelP ξ w (I m)) :
    lowOf lam (modelsLast lam ξ w M p I) ≤
      ∑ o, seenChance p l o * lowOf lam (modelsLast lam ξ w M (beliefAfter p l o) I') := by
  rw [← modelsLast_learn hlam.ne' ξ w hp hl I', lowOf_modelsLast hlam.ne' ξ w hp,
    lowOf_modelsLast hlam.ne' ξ w hp]
  exact sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
    (low_of_le hlam (h m)) (hp.1 m)

/-- **with the models last a look does not make up for a loss, not even in part**: if the act takes
something away in a model that is possible, then `2^(−λ P)` is on average greater after the act and
the look.

* `hlam`, `hp`, `hl`, `h`, `hm`, `h'`: `0 < lam`; `IsLaw p`; `∀ (m : M), IsLaw (l m)`; `∀ (m : M),
  levelP ξ w (I' m) ≤ levelP ξ w (I m)`; `0 < p m`; `levelP ξ w (I' m) < levelP ξ w (I m)`
* `M`: the models (implicit)
* `O`: the observations (implicit)
* `[Fintype M]`: finitely many models
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many persons
* `[Fintype O]`: finitely many observations
* `lam`: the exponent over the models (implicit), with `hlam`: positive
* `ξ`: the exponent over the persons (implicit)
* `w`: the number of humans of each person (implicit)
* `p`: the probabilities of the models (implicit), with `hp`: a law
* `l`: the chance of each observation in each model (implicit), with `hl`: a law in each model
* `I`: the power of each person in each model before the act (implicit)
* `I'`: the power of each person in each model after the act (implicit), with `h`: everybody's power
  is at most the one before
* `m`: a model (implicit), with `hm`: it is possible, and `h'`: there the act takes something away

The result is the strict inequality. -/
theorem look_never_pays_strict [Fintype O] {lam ξ : ℝ} (hlam : 0 < lam) {w : H → ℝ} {p : M → ℝ}
    (hp : IsLaw p) {l : M → O → ℝ} (hl : ∀ m, IsLaw (l m)) {I I' : M → H → ℝ}
    (h : ∀ m, levelP ξ w (I' m) ≤ levelP ξ w (I m)) {m : M} (hm : 0 < p m)
    (h' : levelP ξ w (I' m) < levelP ξ w (I m)) :
    lowOf lam (modelsLast lam ξ w M p I) <
      ∑ o, seenChance p l o * lowOf lam (modelsLast lam ξ w M (beliefAfter p l o) I') := by
  rw [← modelsLast_learn hlam.ne' ξ w hp hl I', lowOf_modelsLast hlam.ne' ξ w hp,
    lowOf_modelsLast hlam.ne' ξ w hp]
  exact sum_lt_sum (fun m _ => mul_le_mul_of_nonneg_left (low_of_le hlam (h m)) (hp.1 m))
    ⟨m, mem_univ m, mul_lt_mul_of_pos_left ((lowOf_lt_iff hlam).2 h') hm⟩

/-- **with the chances first a look can make up for a loss, if `ζ > 1`**: for each chance `δ > 0`
there is a number of equally likely models, each with one goal of its own that is reached for sure,
such that an act that shows which model holds, and leaves only the chance `δ` of its goal, does not
lower the count.

* `hζ`, `hδ`: `1 < ζ`; `0 < δ`
* `ζ`: the exponent of the count (implicit), with `hζ`: greater than 1
* `δ`: the chance that is left (implicit), with `hδ`: positive

The result: a number `k` of models for which the inequality holds, whichever model it is. -/
theorem look_pays {ζ δ : ℝ} (hζ : 1 < ζ) (hδ : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ ∀ m : Fin k,
      chanceCount ζ (fun _ => 1)
          (fun g : Fin k => ∑ n : Fin k, 1 / (k : ℝ) * if g = n then 1 else 0) ≤
        chanceCount ζ (fun _ => 1) (fun g : Fin k => if g = m then δ else 0) := by
  have hlim : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ (1 - ζ)) Filter.atTop (nhds 0) := by
    have := (tendsto_rpow_neg_atTop (show (0 : ℝ) < ζ - 1 by linarith)).comp
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, neg_sub] using this
  have hd : 0 < δ ^ ζ := Real.rpow_pos_of_pos hδ ζ
  obtain ⟨k, hk, hk0⟩ :=
    ((hlim.eventually (gt_mem_nhds hd)).and (Filter.eventually_gt_atTop 0)).exists
  refine ⟨k, hk0, fun m => ?_⟩
  rw [(own_goals hk0 (by linarith)).2, chanceCount]
  have : ∑ g : Fin k, (1 : ℝ) ^ (1 - ζ) * (if g = m then δ else 0) ^ ζ = δ ^ ζ := by
    rw [sum_eq_single m]
    · simp
    · intro g _ hg
      rw [ite_eq_right hg, Real.zero_rpow (by linarith), mul_zero]
    · intro h
      exact absurd (mem_univ m) h
  rw [this]
  linarith

/-- **with the chances first a look alone can lower the count, if `ζ < 1`**: of `k` equally likely
models each has one goal of its own that is reached for sure; once one knows which model holds, the
count is lower than before.

* `h0`, `hζ`, `hk`: `0 < ζ`; `ζ < 1`; `1 < k`
* `ζ`: the exponent of the count (implicit), with `h0`, `hζ`: between 0 and 1
* `k`: the number of models (implicit), with `hk`: at least two
* `m`: the model that holds

The result is the strict inequality. -/
theorem look_costs {ζ : ℝ} (h0 : 0 < ζ) (hζ : ζ < 1) {k : ℕ} (hk : 1 < k) (m : Fin k) :
    chanceCount ζ (fun _ => 1) (fun g : Fin k => if g = m then 1 else 0) <
      chanceCount ζ (fun _ => 1)
        (fun g : Fin k => ∑ n : Fin k, 1 / (k : ℝ) * if g = n then 1 else 0) := by
  obtain ⟨h1, h2⟩ := own_goals (k := k) (by omega) h0.ne'
  rw [h1 m, h2]
  have : (1 : ℝ) < (k : ℝ) ^ (1 - ζ) :=
    Real.one_lt_rpow (by exact_mod_cast hk) (by linarith)
  linarith

end Uncertain
end SafeAgents
