import SafeAgents.Power.Axioms.SMLevelsT
import Trial.Power.CertEquivConsistent
import Trial.Power.WholeLowSat

/-!
# Trial: Long-term power with durations: which forms need only the value at a cut, not the play

The SemiMarkov domain has two levels where the note has one: trajectory-specific power T, a
number for each play, and long-term power L, a function of the law of T. The library states the
forms (`SafeAgents/Power/Axioms/SMLevelsT.lean`): for T the third form
`T = −λ_T log₂ Σ_k γ^(t_k − t_0) [d_k] 2^(−η P_k)` (`SMTPThirdFormEv`), for L the first form
`λ E T`, the second `λ log₂ E 2^(−ρ T)` with `ρ < 0` and the third `−λ log₂ E 2^(−ρ T)` with
`ρ > 0` (`SMLPFirstFormEv`, `SMLPSecondFormEv`, `SMLPThirdFormEv`).

This file asks which of them meet the axiom that the characterisation of level L starts from, (L0)
of `WholeLowHier.lean`: *the metric's own value at a cut is all that is needed*. On laws of plays
(`CutPlays`): if two laws of what comes after a cut have the same value of L, then they still have
the same value when one and the same first stretch is put before all their plays.

* `cutPlays_iff`: for the third form of T and any multiple of the certainty equivalent with the
  parameter `ρ`, this holds if and only if `ρ λ_T = 1`.
* **`not_cutPlays_first`**, **`not_cutPlays_second`**: it fails for the first and for the second
  form of L, for all parameters.
* **`cutPlays_third_iff`**: for the third form it holds if and only if `ρ λ_T = 1`. Then L is
  `−λ log₂` of the expected discounted sum of powerlessness, the note's level L up to a factor.

So the exponent of chance and that of time are one number, as in `WholeLowCore.lean`; there it
follows from the axioms on rules for one move, here it is read on the existing forms.

[open] The same statement for the objects of the SemiMarkov domain themselves (`SMLPAtEv`), which
needs game forms that realise a common first stretch before any two laws.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeLow

/-- **The third form of trajectory-specific power**, on a list of pairs (power, duration):
`−λ_T log₂ Σ_k γ^(t_k − t_0) [d_k] 2^(−η P_k)`. It is the function in `SMTPThirdFormEv`.

* `lamT`: the factor `λ_T`
* `γ`: the discount factor
* `η`: the exponent on the powers
* `ps`: the pairs (power, duration) of a play

The result is the value of T at the play. -/
noncomputable def thirdT (lamT γ η : ℝ) (ps : List (ℝ × ℝ)) : ℝ :=
  -(lamT * Real.logb 2 (evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2))))

/-- **A law of plays**: a probability on lists of pairs (power, duration) that are not empty, with
positive durations.

* `M`: the law

The result is a proposition, the conjunction of the fields. -/
structure IsPlayLaw (M : Meas ℝ (List (ℝ × ℝ))) : Prop where
  /-- the law is a probability -/
  prob : Meas.IsProb M
  /-- every play has a pair -/
  ne_nil : ∀ ps ∈ M.support, ps ≠ []
  /-- every duration is positive -/
  dur_pos : ∀ ps ∈ M.support, ∀ q ∈ ps, 0 < q.2

/-- **The value at a cut is all that is needed, on laws of plays**: if two laws of plays have the
same value `Ψ` of the law of `Φ`, they have the same value after one and the same first pair
`(p, d)`, `d > 0`, is put before all their plays.

* `Φ`: the value of a play (level T)
* `Ψ`: the value of a law of such values (level L)

The result is a proposition. -/
def CutPlays (Φ : List (ℝ × ℝ) → ℝ) (Ψ : Meas ℝ ℝ → ℝ) : Prop :=
  ∀ (p d : ℝ) (M M' : Meas ℝ (List (ℝ × ℝ))), 0 < d → IsPlayLaw M → IsPlayLaw M' →
    Ψ (Meas.map Φ M) = Ψ (Meas.map Φ M') →
      Ψ (Meas.map (fun ps => Φ ((p, d) :: ps)) M) = Ψ (Meas.map (fun ps => Φ ((p, d) :: ps)) M')

/-! ### One pair before a play -/

/-- the discounted length of a positive duration is positive.

* `γ`: the discount factor (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `d`: the duration (implicit)
* `hd`: it is positive

The result is `0 < (1 - γ ^ d) / (1 - γ)`. -/
theorem discLength_pos {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {d : ℝ} (hd : 0 < d) :
    0 < (1 - γ ^ d) / (1 - γ) :=
  div_pos (sub_pos.2 (Real.rpow_lt_one h0.le h1 hd)) (sub_pos.2 h1)

/-- the discounted sum of positive values over positive durations is positive.

* `γ`: the discount factor (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `f`: the positive value of each power (implicit)
* `hf`: it is positive
* `ps`: the pairs (implicit)
* `hne`: there is a pair
* `hd`: the durations are positive

The result is `0 < evDiscSum γ (ps.map fun p => (f p.1, p.2))`. -/
theorem evDiscSum_map_pos {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {f : ℝ → ℝ} (hf : ∀ x, 0 < f x)
    {ps : List (ℝ × ℝ)} (hne : ps ≠ []) (hd : ∀ q ∈ ps, 0 < q.2) :
    0 < evDiscSum γ (ps.map fun p => (f p.1, p.2)) := by
  induction ps with
  | nil => exact absurd rfl hne
  | cons q qs ih =>
    have hq : 0 < (1 - γ ^ q.2) / (1 - γ) * f q.1 :=
      mul_pos (discLength_pos h0 h1 (hd q List.mem_cons_self)) (hf _)
    rw [List.map_cons, evDiscSum]
    rcases eq_or_ne qs [] with rfl | hne'
    · simpa [evDiscSum] using hq
    · exact add_pos hq (mul_pos (Real.rpow_pos_of_pos h0 _)
        (ih hne' fun r hr => hd r (List.mem_cons_of_mem _ hr)))

/-- **One pair before a play is one step of the metric with the exponent `1/λ_T`**: the third form
of T at `(p, d) :: ps` from its value at `ps`.

* `lamT`: the factor `λ_T` (implicit)
* `hl`: it is not 0
* `γ`: the discount factor (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `η`: the exponent on the powers
* `p`, `d`: the pair before
* `ps`: the play (implicit)
* `hne`: it has a pair
* `hd`: its durations are positive

The result is `stepL (1/λ_T) (γ^d) ([d] 2^(−η p))` of the value at `ps`. -/
theorem thirdT_cons {lamT : ℝ} (hl : lamT ≠ 0) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (η p d : ℝ)
    {ps : List (ℝ × ℝ)} (hne : ps ≠ []) (hd : ∀ q ∈ ps, 0 < q.2) :
    thirdT lamT γ η ((p, d) :: ps) = stepL (1 / lamT) (γ ^ d)
      ((1 - γ ^ d) / (1 - γ) * (2 : ℝ) ^ (-(η * p))) (thirdT lamT γ η ps) := by
  have hS := evDiscSum_map_pos h0 h1 (f := fun x => (2 : ℝ) ^ (-(η * x)))
    (fun x => Real.rpow_pos_of_pos two_pos _) hne hd
  have e : (2 : ℝ) ^ (-(1 / lamT * thirdT lamT γ η ps)) =
      evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2)) := by
    rw [thirdT, show -(1 / lamT * -(lamT * Real.logb 2
      (evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2))))) = Real.logb 2
        (evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2))) by field_simp,
      Real.rpow_logb two_pos (by norm_num) hS]
  rw [stepL, e, thirdT, List.map_cons, evDiscSum, one_div_one_div, neg_mul]

/-! ### The three forms of level L -/

/-- **The value at a cut, for a multiple of a certainty equivalent**: with the third form of T, a
function of laws that is `c` times the certainty equivalent with the parameter `ρ`, `c ≠ 0`,
keeps the value at a cut if and only if `ρ λ_T = 1`.

* `lamT`: the factor `λ_T` (implicit)
* `hl`: it is not 0
* `γ`: the discount factor (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `η`: the exponent on the powers (implicit)
* `hη`: it is not 0
* `c`: the factor (implicit)
* `hc`: it is not 0
* `ρ`: the parameter of the certainty equivalent (implicit)
* `Ψ`: the function of laws (implicit)
* `hΨ`: on probabilities it is `c` times that certainty equivalent

The result is `CutPlays (thirdT lamT γ η) Ψ ↔ ρ * lamT = 1`. -/
theorem cutPlays_iff {lamT : ℝ} (hl : lamT ≠ 0) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {η : ℝ}
    (hη : η ≠ 0) {c : ℝ} (hc : c ≠ 0) {ρ : ℝ} {Ψ : Meas ℝ ℝ → ℝ}
    (hΨ : ∀ ℓ : Meas ℝ ℝ, ℓ.IsProb → Ψ ℓ = c * certEquiv ρ ℓ) :
    CutPlays (thirdT lamT γ η) Ψ ↔ ρ * lamT = 1 := by
  have hκ : (1 / lamT : ℝ) ≠ 0 := one_div_ne_zero hl
  have hiff : ρ * lamT = 1 ↔ ρ = 1 / lamT := (eq_div_iff hl).symm
  have hcons : ∀ (p d : ℝ) (M : Meas ℝ (List (ℝ × ℝ))), IsPlayLaw M →
      Meas.map (fun ps => thirdT lamT γ η ((p, d) :: ps)) M =
        Meas.map (stepL (1 / lamT) (γ ^ d) ((1 - γ ^ d) / (1 - γ) * (2 : ℝ) ^ (-(η * p))))
          (Meas.map (thirdT lamT γ η) M) := fun p d M hM => by
    rw [Meas.map_map]
    exact map_congr fun ps hps =>
      thirdT_cons hl h0 h1 η p d (hM.ne_nil ps hps) (hM.dur_pos ps hps)
  rw [hiff]
  constructor
  · intro h
    refine (axiomM6_iff hκ h0 one_pos ρ).1 fun ℓ hℓ => ?_
    -- a play with one pair of duration 1 has any given value of T
    obtain ⟨play, hplay⟩ : ∃ play : ℝ → List (ℝ × ℝ), ∀ x, play x = [(x / (lamT * η), 1)] :=
      ⟨_, fun _ => rfl⟩
    have hval : ∀ x, thirdT lamT γ η (play x) = x := fun x => by
      have h2 : (1 - γ ^ (1 : ℝ)) / (1 - γ) = 1 := by
        rw [Real.rpow_one, div_self (sub_pos.2 h1).ne']
      rw [hplay, thirdT, List.map_cons, List.map_nil, evDiscSum, evDiscSum, h2, one_mul, mul_zero,
        add_zero, Real.logb_rpow two_pos (by norm_num)]
      field_simp
    have hlaw : ∀ ν : Meas ℝ ℝ, ν.IsProb → IsPlayLaw (Meas.map play ν) := fun ν hν =>
      ⟨hν.map _, fun ps hps => by
        obtain ⟨x, _, rfl⟩ := exists_of_mem_support_map hps
        rw [hplay]
        exact List.cons_ne_nil _ _, fun ps hps q hq => by
        obtain ⟨x, _, rfl⟩ := exists_of_mem_support_map hps
        rw [hplay, List.mem_singleton] at hq
        rw [hq]
        exact one_pos⟩
    have hback : ∀ ν : Meas ℝ ℝ, Meas.map (thirdT lamT γ η) (Meas.map play ν) = ν := fun ν => by
      rw [Meas.map_map]
      exact (map_congr (g := id) fun x _ => hval x).trans Finsupp.mapDomain_id
    have hs : ∀ x, certEquiv ρ (Meas.pure x) = x := (certEquiv_isCertEquiv ρ).sure
    have hp : Meas.IsProb (Meas.pure (certEquiv ρ ℓ) : Meas ℝ ℝ) := Meas.isProb_pure _
    have e := h 0 1 _ _ one_pos (hlaw ℓ hℓ) (hlaw _ hp) (by
      rw [hback, hback, hΨ ℓ hℓ, hΨ _ hp, hs])
    rw [hcons 0 1 _ (hlaw ℓ hℓ), hcons 0 1 _ (hlaw _ hp), hback, hback, hΨ _ (hℓ.map _),
      hΨ _ (hp.map _), map_pure, hs] at e
    have h3 : (1 - γ ^ (1 : ℝ)) / (1 - γ) * (2 : ℝ) ^ (-(η * 0)) = 1 := by
      rw [Real.rpow_one, div_self (sub_pos.2 h1).ne', mul_zero, neg_zero, Real.rpow_zero, one_mul]
    rw [h3, Real.rpow_one] at e
    exact mul_left_cancel₀ hc e
  · rintro rfl p d M M' hd hM hM' e
    have hu : 0 < (1 - γ ^ d) / (1 - γ) * (2 : ℝ) ^ (-(η * p)) :=
      mul_pos (discLength_pos h0 h1 hd) (Real.rpow_pos_of_pos two_pos _)
    have h6 := (axiomM6_iff hκ (Real.rpow_pos_of_pos h0 d) hu (1 / lamT)).2 rfl
    have hp := hM.prob.map (thirdT lamT γ η)
    have hp' := hM'.prob.map (thirdT lamT γ η)
    rw [hΨ _ hp, hΨ _ hp'] at e
    rw [hcons p d M hM, hcons p d M' hM', hΨ _ (hp.map _), hΨ _ (hp'.map _), h6 _ hp, h6 _ hp',
      mul_left_cancel₀ hc e]

/-- **The first form of long-term power does not keep the value at a cut**: `λ E T`, for all
`λ ≠ 0`, with the third form of T.

* `lamT`: the factor `λ_T` (implicit)
* `hl`: it is not 0
* `γ`: the discount factor (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `η`: the exponent on the powers (implicit)
* `hη`: it is not 0
* `lam`: the factor `λ` of level L (implicit)
* `hlam`: it is not 0

The result is `¬ CutPlays` for the function in `SMLPFirstFormEv`. -/
theorem not_cutPlays_first {lamT : ℝ} (hl : lamT ≠ 0) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {η : ℝ}
    (hη : η ≠ 0) {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ CutPlays (thirdT lamT γ η) fun ℓ => lam * ℓ.sum fun x w => w * x := by
  rw [cutPlays_iff hl h0 h1 hη hlam (ρ := 0) fun ℓ _ => by
    rw [certEquiv, ite_eq_left rfl]
    rfl, zero_mul]
  exact zero_ne_one

/-- the second and the third form of long-term power as multiples of a certainty equivalent.

* `lam`: the factor `λ` of level L
* `ρ`: the exponent (implicit)
* `hρ`: it is not 0
* `ℓ`: the law of T

The result is `−λ log₂ E 2^(−ρ T) = (λ ρ)` times the certainty equivalent with the parameter `ρ`. -/
theorem neg_logb_eq_certEquiv (lam : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (ℓ : Meas ℝ ℝ) :
    -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x)))) =
      lam * ρ * certEquiv ρ ℓ := by
  rw [certEquiv, ite_eq_right hρ]
  show -(lam * Real.logb 2 (ℓ.expect fun x => (2 : ℝ) ^ (-(ρ * x)))) = _
  field_simp

/-- **The second form of long-term power does not keep the value at a cut**: `λ log₂ E 2^(−ρ T)`
with `ρ < 0`, for all `λ ≠ 0`, with the third form of T.

* `lamT`: the factor `λ_T` (implicit)
* `hl`: it is positive
* `γ`: the discount factor (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `η`: the exponent on the powers (implicit)
* `hη`: it is not 0
* `lam`: the factor `λ` of level L (implicit)
* `hlam`: it is not 0
* `ρ`: the exponent of level L (implicit)
* `hρ`: it is negative

The result is `¬ CutPlays` for the function in `SMLPSecondFormEv`. -/
theorem not_cutPlays_second {lamT : ℝ} (hl : 0 < lamT) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {η : ℝ}
    (hη : η ≠ 0) {lam : ℝ} (hlam : lam ≠ 0) {ρ : ℝ} (hρ : ρ < 0) :
    ¬ CutPlays (thirdT lamT γ η) fun ℓ =>
      lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))) := by
  rw [cutPlays_iff hl.ne' h0 h1 hη (c := -(lam * ρ)) (neg_ne_zero.2 (mul_ne_zero hlam hρ.ne))
    (ρ := ρ) fun ℓ _ => by
      rw [neg_mul, ← neg_logb_eq_certEquiv lam hρ.ne, neg_neg]]
  intro e
  linarith [mul_neg_of_neg_of_pos hρ hl]

/-- **The third form of long-term power keeps the value at a cut exactly for `ρ λ_T = 1`**:
`−λ log₂ E 2^(−ρ T)` with `ρ > 0`, for all `λ ≠ 0`, with the third form of T.

* `lamT`: the factor `λ_T` (implicit)
* `hl`: it is not 0
* `γ`: the discount factor (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `η`: the exponent on the powers (implicit)
* `hη`: it is not 0
* `lam`: the factor `λ` of level L (implicit)
* `hlam`: it is not 0
* `ρ`: the exponent of level L (implicit)
* `hρ`: it is positive

The result is the equivalence, for the function in `SMLPThirdFormEv`. -/
theorem cutPlays_third_iff {lamT : ℝ} (hl : lamT ≠ 0) {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) {η : ℝ}
    (hη : η ≠ 0) {lam : ℝ} (hlam : lam ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    (CutPlays (thirdT lamT γ η) fun ℓ =>
      -(lam * Real.logb 2 (ℓ.sum fun x w => w * (2 : ℝ) ^ (-(ρ * x))))) ↔ ρ * lamT = 1 :=
  cutPlays_iff hl h0 h1 hη (mul_ne_zero hlam hρ.ne') fun ℓ _ => neg_logb_eq_certEquiv lam hρ.ne' ℓ

/-- **The third form at `ρ λ_T = 1`**: long-term power is `−λ log₂` of the expected discounted sum
of powerlessness, so T no longer appears.

* `lamT`: the factor `λ_T` (implicit)
* `γ`: the discount factor (implicit)
* `h0`, `h1`: it lies between 0 and 1
* `η`: the exponent on the powers
* `lam`: the factor `λ` of level L
* `ρ`: the exponent of level L (implicit)
* `h`: `ρ λ_T = 1`
* `M`: the law of the plays (implicit)
* `hM`: it is one

The result is that equation. -/
theorem third_at_one {lamT : ℝ} {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) (η lam : ℝ) {ρ : ℝ}
    (h : ρ * lamT = 1) {M : Meas ℝ (List (ℝ × ℝ))} (hM : IsPlayLaw M) :
    -(lam * Real.logb 2 ((Meas.map (thirdT lamT γ η) M).sum fun x w =>
      w * (2 : ℝ) ^ (-(ρ * x)))) = -(lam * Real.logb 2 (Meas.expect M fun ps =>
        evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2)))) := by
  show -(lam * Real.logb 2 ((Meas.map (thirdT lamT γ η) M).expect fun x =>
    (2 : ℝ) ^ (-(ρ * x)))) = _
  rw [Meas.expect_map]
  refine congrArg (fun y => -(lam * Real.logb 2 y)) (Meas.expect_congr fun ps hps => ?_)
  have hS := evDiscSum_map_pos h0 h1 (f := fun x => (2 : ℝ) ^ (-(η * x)))
    (fun x => Real.rpow_pos_of_pos two_pos _) (hM.ne_nil ps hps) (hM.dur_pos ps hps)
  rw [thirdT, show -(ρ * -(lamT * Real.logb 2
    (evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2))))) = ρ * lamT * Real.logb 2
      (evDiscSum γ (ps.map fun p => ((2 : ℝ) ^ (-(η * p.1)), p.2))) by ring, h, one_mul,
    Real.rpow_logb two_pos (by norm_num) hS]

end WholeLow

end SafeAgents
