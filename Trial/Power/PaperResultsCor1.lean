import SafeAgents.Power.Axioms.FirstPRoundSum
import SafeAgents.Power.PaperResultsLoss

/-!
# Trial: A loss of one person's power is not made up by gains of a few others, at any initial level

Plan task 3.7 (a) with ruling 72 (`notes/phase-b-paper-results.md`).  The corollary protects a
person's last bit of power: if `k ≤ 2^ξ − 1`, then reducing one human's power from 1 to 0 cannot
be made up by raising the powers of `k` others, each at 1, to any values.  Here the initial level
is any `x`, and the new level of the first human any `x₀ < x`.

* **The notion.** `LossNotMadeUp R x x₀ zs`, for a relation `R` between profiles of individual
  powers and aggregates (`PPAt` on the Round domain, `SMPPAt` and `TickPPAt` on the others).
* **The claims.** `PaperCorollary1` (log-sum form, the paper's) and `PaperCorollary1Mean`
  (log-mean form), on the forms of the library: the bound is `k ≤ 2^(ξ x) − 1`.  Both hold.
* **The bound is exact.** `PaperCorollary1Sharp`: under the axioms of the first theorem of the
  level P (`FirstTheoremPRoundSum`) there is `ξ > 0` such that a loss from `x` to `x₀ ≥ 0` is
  not made up by `k` others at the level `x` if and only if `k ≤ 2^(ξ (x − x₀)) − 1`.  For more
  others it can be made up, since the Round domain realises every profile of powers `≥ 0`.
* **Any levels of the others.** `LossForm.notMadeUp_iff`: for others at the levels `zs` the exact
  condition is `∑_{z ∈ zs} 2^(−ξ z) ≤ 2^(−ξ x₀) − 2^(−ξ x)`.
* **The two cases of ruling 72.** `paperCorollary1_one` (`x = 1`: `k ≤ 2^ξ − 1`, the paper's
  wording) and `paperCorollary1_binary` (`x = 1/ζ`, a binary choice on the rescaled scale:
  `k ≤ 2^(ξ/ζ) − 1`).

What the proof uses of the level P is `LossForm` alone: for a given number of humans the aggregate
is a strictly decreasing function of `∑ 2^(−ξ I_h)`.  The outer logarithm, and with it (P8), plays
no role in the corollary.

**Status**: every statement is proved, with the standard axioms only; `PaperCorollary1Sharp` names
the classical theorems `QuasiArithRepSeq` and `AdditiveOuter` as its hypotheses, as the first
theorem does.
-/

namespace SafeAgents

/-! ### The notions -/

/-- **The loss of one human is not made up by the gains of others.**  One human falls from the
level `x` of individual power to `x₀`; others, at the levels `zs`, rise to any levels `ys`, each at
least the old one; the levels `rest` of the remaining humans do not change.  Whenever both profiles
are realised, the aggregate after the change is strictly less than before.

* `R`: the relation between a profile of individual powers and the aggregate of present power,
  such as `PPAt I P 𝒟` on a Round domain or `SMPPAt I P` on the SemiMarkov domain
* `x`: the first human's level before the change
* `x₀`: the first human's level after the change
* `zs`: the levels of the others who may rise, before the change

The result is that proposition. -/
def LossNotMadeUp (R : Multiset ℝ → ℝ → Prop) (x x₀ : ℝ) (zs : Multiset ℝ) : Prop :=
  ∀ (ys rest : Multiset ℝ) (v v₀ : ℝ), Multiset.Rel (· ≤ ·) zs ys →
    R (x ::ₘ (zs + rest)) v → R (x₀ ::ₘ (ys + rest)) v₀ → v₀ < v

/-- **What the corollary needs of the level P**: for each number `n ≥ 1` of humans the aggregate
is a strictly decreasing function `H n` of the sum of losses `∑_{x ∈ m} 2^(−ξ x)`.  The log-sum
form (`H n S = −κ ld S`) and the log-mean form (`H n S = −κ ld (S/n)`) are instances.

* `R`: the relation between a profile of individual powers and the aggregate
* `ξ`: the parameter of inequality aversion

The result is that proposition. -/
def LossForm (R : Multiset ℝ → ℝ → Prop) (ξ : ℝ) : Prop :=
  ∃ H : ℕ → ℝ → ℝ, (∀ n, 0 < n → StrictAntiOn (H n) (Set.Ioi 0)) ∧
    ∀ (m : Multiset ℝ) (v : ℝ), R m v → v = H (Multiset.card m) (lossSum ξ m)

/-! ### The claims -/

/-- **Corollary 1 of the EMPO paper for any initial level `x`** (ruling 72), on the log-sum form:
if `k ≤ 2^(ξ x) − 1`, reducing one human's power from `x > 0` to 0 is not made up by raising the
powers of `k` others, each at `x`, to any values.  The paper's wording is the case `x = 1`.
Proved: `paperCorollary1`.

The definition has no parameters; it is a closed proposition about every object `I` of individual
power, every aggregate `P` and every domain `𝒟` on which `P = −κ ld ∑_h 2^(−ξ I_h)`. -/
def PaperCorollary1 : Prop :=
  ∀ (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (𝒟 : RoundDomain ℝ) (κ ξ : ℝ), 0 < κ → 0 < ξ →
    (∀ (m : Multiset ℝ) (v : ℝ), PPAt I P 𝒟 m v →
      v = -κ * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum) →
    ∀ (k : ℕ) (x : ℝ), 0 < x → (k : ℝ) ≤ 2 ^ (ξ * x) - 1 →
      LossNotMadeUp (PPAt I P 𝒟) x 0 (Multiset.replicate k x)

/-- **The same on the log-mean form**: the bound is the same, since the number of humans does not
change.  Proved: `paperCorollary1Mean`.

The definition has no parameters; it is a closed proposition about every `I`, `P` and `𝒟` with
`P = −κ ld ((1/n) ∑_h 2^(−ξ I_h))` for `n` counted humans. -/
def PaperCorollary1Mean : Prop :=
  ∀ (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (𝒟 : RoundDomain ℝ) (κ ξ : ℝ), 0 < κ → 0 < ξ →
    (∀ (m : Multiset ℝ) (v : ℝ), PPAt I P 𝒟 m v →
      v = -κ * Real.logb 2 ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m)) →
    ∀ (k : ℕ) (x : ℝ), 0 < x → (k : ℝ) ≤ 2 ^ (ξ * x) - 1 →
      LossNotMadeUp (PPAt I P 𝒟) x 0 (Multiset.replicate k x)

/-- **The corollary from the axioms, with an exact bound**: under the hypotheses of the first
theorem of the level P on the Round domain (`FirstTheoremPRoundSum`) there is `ξ > 0` such that,
for all levels `0 ≤ x₀ < x` and every number `k`, reducing one human's power from `x` to `x₀` is
not made up by raising the powers of `k` others, each at `x`, if and only if
`k ≤ 2^(ξ (x − x₀)) − 1`.  Proved: `paperCorollary1Sharp`.

The definition has no parameters; it is a closed proposition, with the classical theorems
`QuasiArithRepSeq` and `AdditiveOuter` as named hypotheses. -/
def PaperCorollary1Sharp : Prop :=
  QuasiArithRepSeq → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    AxiomP1a I P (roundDomain ℝ) → AxiomP2a I P (roundDomain ℝ) →
    AxiomP8S P (roundDomain ℝ) → AxiomP3a I P (roundDomain ℝ) →
    AxiomP4a I P (roundDomain ℝ) → AxiomP5SC P (roundDomain ℝ) →
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ (k : ℕ) (x x₀ : ℝ), 0 ≤ x₀ → x₀ < x →
      (LossNotMadeUp (PPAt I P (roundDomain ℝ)) x x₀ (Multiset.replicate k x) ↔
        (k : ℝ) ≤ 2 ^ (ξ * (x - x₀)) - 1)

/-! ### Proofs -/

section General

variable {R : Multiset ℝ → ℝ → Prop} {κ ξ x x₀ : ℝ} {zs : Multiset ℝ}

/-- the log-sum form is an instance of `LossForm`.

* `R`: the relation between a profile and the aggregate (implicit)
* `κ`, `ξ`: the factor and the parameter of the form (implicit)
* `hκ`: `0 < κ`
* `h`: the log-sum form with `κ` and `ξ` on the pairs of `R`

The result is `LossForm R ξ`. -/
theorem lossForm_of_logSum (hκ : 0 < κ) (h : ∀ (m : Multiset ℝ) (v : ℝ), R m v →
    v = -κ * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum) : LossForm R ξ := by
  refine ⟨fun _ S => -κ * Real.logb 2 S, fun _ _ a ha b _ hab => ?_, h⟩
  exact mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two ha hab) (neg_lt_zero.2 hκ)

/-- the log-mean form is an instance of `LossForm`.

* `R`: the relation between a profile and the aggregate (implicit)
* `κ`, `ξ`: the factor and the parameter of the form (implicit)
* `hκ`: `0 < κ`
* `h`: the log-mean form with `κ` and `ξ` on the pairs of `R`

The result is `LossForm R ξ`. -/
theorem lossForm_of_logMean (hκ : 0 < κ) (h : ∀ (m : Multiset ℝ) (v : ℝ), R m v →
    v = -κ * Real.logb 2 ((m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum / Multiset.card m)) :
    LossForm R ξ := by
  refine ⟨fun n S => -κ * Real.logb 2 (S / n), fun n hn a ha b _ hab => ?_, h⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two (div_pos ha hn')
    (div_lt_div_of_pos_right hab hn')) (neg_lt_zero.2 hκ)

/-- in the form `LossForm`, of two realised profiles of the same size the one with the larger sum
of losses has the smaller aggregate.

* `R`, `ξ`: the relation and the parameter (implicit)
* `hR`: `LossForm R ξ`
* `m`, `m'`, `v`, `v'`: the two profiles and their aggregates (implicit)
* `hm`: `m` is not empty
* `hc`: the profiles have the same number of members
* `h`, `h'`: `R m v` and `R m' v'`
* `hlt`: `lossSum ξ m < lossSum ξ m'`

The result is `v' < v`. -/
theorem LossForm.lt_of_lossSum_lt (hR : LossForm R ξ) {m m' : Multiset ℝ} {v v' : ℝ}
    (hm : m ≠ 0) (hc : Multiset.card m = Multiset.card m') (h : R m v) (h' : R m' v')
    (hlt : lossSum ξ m < lossSum ξ m') : v' < v := by
  obtain ⟨H, hH, hv⟩ := hR
  have hpos := lossSum_pos ξ hm
  rw [hv m v h, hv m' v' h', hc]
  exact hH _ (by rw [← hc]; exact Multiset.card_pos.2 hm) (Set.mem_Ioi.2 hpos)
    (Set.mem_Ioi.2 (hpos.trans hlt)) hlt

/-- **The loss is not made up** under the condition on the levels of the others.

* `R`, `ξ`: the relation and the parameter (implicit)
* `x`, `x₀`: the first human's old and new level (implicit)
* `zs`: the levels of the others (implicit)
* `hR`: `LossForm R ξ`
* `hξ`, `hx`: `0 < ξ` and `x₀ < x`
* `h`: `∑_{z ∈ zs} 2^(−ξ z) ≤ 2^(−ξ x₀) − 2^(−ξ x)`

The result is `LossNotMadeUp R x x₀ zs`. -/
theorem LossForm.notMadeUp (hR : LossForm R ξ) (hξ : 0 < ξ) (hx : x₀ < x)
    (h : lossSum ξ zs ≤ 2 ^ (-(ξ * x₀)) - 2 ^ (-(ξ * x))) : LossNotMadeUp R x x₀ zs := by
  intro ys rest v v₀ hr h1 h2
  have hc := Multiset.card_eq_card_of_rel hr
  exact hR.lt_of_lossSum_lt Multiset.cons_ne_zero (by simp [hc]) h1 h2
    (lossSum_lt_of_le hξ hx rest hc h)

/-- **The condition is exact** where every profile of powers `≥ 0` is realised.

* `R`, `ξ`: the relation and the parameter (implicit)
* `x`, `x₀`: the first human's old and new level (implicit)
* `zs`: the levels of the others (implicit)
* `hR`: `LossForm R ξ`
* `hξ`: `0 < ξ`
* `hx₀`, `hx`: `0 ≤ x₀ < x`
* `hzs`: the levels `zs` are at least 0
* `hreal`: every non-empty profile of levels `≥ 0` has an aggregate under `R`

The result is `LossNotMadeUp R x x₀ zs ↔ ∑_{z ∈ zs} 2^(−ξ z) ≤ 2^(−ξ x₀) − 2^(−ξ x)`. -/
theorem LossForm.notMadeUp_iff (hR : LossForm R ξ) (hξ : 0 < ξ) (hx₀ : 0 ≤ x₀) (hx : x₀ < x)
    (hzs : ∀ z ∈ zs, 0 ≤ z)
    (hreal : ∀ m : Multiset ℝ, m ≠ 0 → (∀ y ∈ m, 0 ≤ y) → ∃ v, R m v) :
    LossNotMadeUp R x x₀ zs ↔ lossSum ξ zs ≤ 2 ^ (-(ξ * x₀)) - 2 ^ (-(ξ * x)) := by
  refine ⟨fun h => ?_, hR.notMadeUp hξ hx⟩
  by_contra hcon
  obtain ⟨y, hy0, hy, hlt⟩ := exists_lossSum_lt hξ (not_le.1 hcon)
  obtain ⟨v, hv⟩ := hreal (x ::ₘ (zs + 0)) Multiset.cons_ne_zero (by
    intro z hz
    rcases Multiset.mem_cons.1 hz with rfl | hz
    · exact hx₀.trans hx.le
    · exact hzs z (by simpa using hz))
  obtain ⟨v₀, hv₀⟩ := hreal (x₀ ::ₘ (Multiset.replicate (Multiset.card zs) y + 0))
    Multiset.cons_ne_zero (by
      intro z hz
      rcases Multiset.mem_cons.1 hz with rfl | hz
      · exact hx₀
      · rw [add_zero] at hz
        rw [Multiset.eq_of_mem_replicate hz]
        exact hy0)
  have h1 := h _ 0 v v₀ (Multiset.rel_replicate_right.2 ⟨rfl, hy⟩) hv hv₀
  have h2 := hR.lt_of_lossSum_lt Multiset.cons_ne_zero (by simp) hv₀ hv (hlt 0)
  exact absurd h1 (not_lt.2 h2.le)

/-- **The corollary for `k` others at the level of the first human.**

* `R`, `ξ`: the relation and the parameter (implicit)
* `x`, `x₀`: the old and the new level (implicit)
* `hR`: `LossForm R ξ`
* `hξ`, `hx`: `0 < ξ` and `x₀ < x`
* `k`: the number of the others (implicit)
* `h`: `k ≤ 2^(ξ (x − x₀)) − 1`

The result is `LossNotMadeUp R x x₀ (replicate k x)`. -/
theorem LossForm.notMadeUp_replicate (hR : LossForm R ξ) (hξ : 0 < ξ) (hx : x₀ < x) {k : ℕ}
    (h : (k : ℝ) ≤ 2 ^ (ξ * (x - x₀)) - 1) :
    LossNotMadeUp R x x₀ (Multiset.replicate k x) :=
  hR.notMadeUp hξ hx ((lossSum_replicate_le_iff ξ x x₀ k).2 h)

end General

/-- **Corollary 1 of the EMPO paper holds for any initial level** on the log-sum form.

The theorem has no parameters; the result is the claim `PaperCorollary1`. -/
theorem paperCorollary1 : PaperCorollary1 := by
  intro I P 𝒟 κ ξ hκ hξ hv k x hx hk
  exact (lossForm_of_logSum hκ hv).notMadeUp_replicate hξ hx (by rwa [sub_zero])

/-- **It holds on the log-mean form as well**, with the same bound.

The theorem has no parameters; the result is the claim `PaperCorollary1Mean`. -/
theorem paperCorollary1Mean : PaperCorollary1Mean := by
  intro I P 𝒟 κ ξ hκ hξ hv k x hx hk
  exact (lossForm_of_logMean hκ hv).notMadeUp_replicate hξ hx (by rwa [sub_zero])

/-- **The corollary follows from the axioms, and its bound is exact.**

The theorem has no parameters; the result is the claim `PaperCorollary1Sharp`. -/
theorem paperCorollary1Sharp : PaperCorollary1Sharp := by
  intro hQ1 hAO C I P h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 hP1 hP2 hP8 hP3 hP4 hP5
  obtain ⟨κ, ξ, hκ, hξ, hv⟩ := firstTheoremPRoundSum hQ1 hAO C I P h1 h2 h3 h4 h5 h6 i1 i2 i3 i4
    i7 hP1 hP2 hP8 hP3 hP4 hP5
  obtain ⟨⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hsum⟩, -⟩ :=
    firstTheoremIPRound hQ1 hAO C I h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7
  refine ⟨ξ, hξ, fun k x x₀ hx₀ hx => ?_⟩
  rw [← lossSum_replicate_le_iff]
  refine (lossForm_of_logSum hκ hv).notMadeUp_iff hξ hx₀ hx (fun z hz => ?_) fun m hm hp =>
    profileN_ppAt h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum P hm hp
  rw [Multiset.eq_of_mem_replicate hz]
  exact hx₀.trans hx.le

/-! ### The two cases named in ruling 72 -/

section Cases

variable {I : RoundIPObject ℝ} {P : RoundPPObject ℝ} {𝒟 : RoundDomain ℝ} {κ ξ : ℝ}

/-- **The paper's wording**, `x = 1`: one unit of individual power.

* `I`, `P`, `𝒟`: the object of individual power, the aggregate, the domain (implicit)
* `κ`, `ξ`: the factor and the parameter of the form (implicit)
* `hκ`, `hξ`: `κ` and `ξ` are positive
* `hv`: the log-sum form with `κ` and `ξ`
* `k`: the number of the others (implicit)
* `hk`: `k ≤ 2^ξ − 1`

The result is that a loss from 1 to 0 is not made up by `k` others at 1. -/
theorem paperCorollary1_one (hκ : 0 < κ) (hξ : 0 < ξ)
    (hv : ∀ (m : Multiset ℝ) (v : ℝ), PPAt I P 𝒟 m v →
      v = -κ * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    {k : ℕ} (hk : (k : ℝ) ≤ 2 ^ ξ - 1) :
    LossNotMadeUp (PPAt I P 𝒟) 1 0 (Multiset.replicate k 1) :=
  paperCorollary1 I P 𝒟 κ ξ hκ hξ hv k 1 one_pos (by rwa [mul_one])

/-- **A binary choice on the rescaled scale**, `x = 1/ζ`: two certain goals instead of one raise
`(1/ζ) ld ∑_g C_g^ζ` by `1/ζ`.

* `I`, `P`, `𝒟`: the object of individual power, the aggregate, the domain (implicit)
* `κ`, `ξ`: the factor and the parameter of the form (implicit)
* `hκ`, `hξ`: `κ` and `ξ` are positive
* `hv`: the log-sum form with `κ` and `ξ`
* `ζ`: the exponent of the capability (implicit)
* `hζ`: `0 < ζ`
* `k`: the number of the others (implicit)
* `hk`: `k ≤ 2^(ξ/ζ) − 1`

The result is that a loss from `1/ζ` to 0 is not made up by `k` others at `1/ζ`. -/
theorem paperCorollary1_binary (hκ : 0 < κ) (hξ : 0 < ξ)
    (hv : ∀ (m : Multiset ℝ) (v : ℝ), PPAt I P 𝒟 m v →
      v = -κ * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum)
    {ζ : ℝ} (hζ : 0 < ζ) {k : ℕ} (hk : (k : ℝ) ≤ 2 ^ (ξ / ζ) - 1) :
    LossNotMadeUp (PPAt I P 𝒟) (1 / ζ) 0 (Multiset.replicate k (1 / ζ)) :=
  paperCorollary1 I P 𝒟 κ ξ hκ hξ hv k (1 / ζ) (one_div_pos.2 hζ) (by rwa [mul_one_div])

end Cases

end SafeAgents
