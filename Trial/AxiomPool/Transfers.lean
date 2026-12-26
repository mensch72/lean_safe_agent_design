import Trial.AxiomPool.OwnTrade
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Transfers of power between humans (trial, for review)

Power is taken from some humans and given to others who have less. Is this better for the metric?
Numbers of humans enter so that **as much is given as is taken**: from each of `a` humans `δa` bits
are taken, each of `b` humans gets `δb` bits, and `a δa = b δb`. Those who give do not end below
those who get.

* `AxiomTransferMoment`: the transfer happens in one situation.
* `AxiomWeakerFirst g`: a gain of at least `g` bits for humans with less power in one situation
  outweighs every loss of equally many with more power, as long as the first do not end above the
  second. For `g = 0` this is the axiom known as Hammond equity: *any* gain of the weaker outweighs
  *any* loss of the stronger.

**Verdicts** (`note`: the metric of the published note, which is `humansTimeChance` with `θ = η`):

| | `note`, `humansTimeChance` | `timeHumansChance` | `timeChanceHumans` |
|---|---|---|---|
| `AxiomTransferMoment` | holds | iff `ξ = η` | iff `ξ = η = θ` |
| `AxiomWeakerFirst g` | iff `g ≥ 1/ξ` | iff `ξ = η`, `g ≥ 1/ξ` | iff `ξ = η = θ`, `g ≥ 1/ξ` |

So `AxiomWeakerFirst 0` fails for all of them, and `1/ξ` bits are the smallest gain of the weaker
that outweighs every loss of the stronger.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: the two axioms. `TransfersLives.lean` has the same questions for a human's own long-term
power.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births

namespace Pool

variable {S : Type}

/-! ### A transfer in one situation -/

/-- **A transfer in one situation from humans with more to humans with less power there raises the
metric.**

* `L`: the metric

The result is a proposition: for every prospect, every situation `s₀` in which some time is spent
with positive chance, groups of `a` and `b` humans with the lives `x` and `y`, and amounts `δa`,
`δb` with `a δa = b δb`: if only the powers in `s₀` change, from `x s₀` to `x s₀ − δa` and from `y
s₀` to `y s₀ + δb`, and the first is not below the second afterwards, the value rises. -/
def AxiomTransferMoment (L : LongMetric) : Prop :=
  ∀ (S : Type) (μ : Prospect S) (s₀ : S) (a b δa δb : ℝ) (x x' y y' : S → ℝ)
    (m : Population (S → ℝ)), μ.Ok → μ.Meets s₀ → 0 < a → 0 < b → 0 < δa → 0 < δb →
    a * δa = b * δb → PosNumbers m → (∀ s, s ≠ s₀ → x' s = x s ∧ y' s = y s) →
    x' s₀ = x s₀ - δa → y' s₀ = y s₀ + δb → y s₀ + δb ≤ x s₀ - δa →
      L S μ ((a, x) ::ₘ (b, y) ::ₘ m) < L S μ ((a, x') ::ₘ (b, y') ::ₘ m)

/-- a change of two lives in one situation: first over the humans, the value rises if the sum of the
two terms falls there.

* `S`: the situations (implicit)
* `hμ`, `hs`, `ha`, `hb`: `μ.Ok`; `μ.Meets s₀`; `0 < a`; `0 < b`
* `hm`: `Lives.PosNumbers m`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `s₀`: the situation (implicit), `hs`: it is met
* `a`, `b`: the numbers of humans (implicit), `ha`, `hb`: positive
* `x`, `x'`, `y`, `y'`: the two lives before and after (implicit)
* `m`: the others (implicit), `hm`: positive numbers
* `h`: nothing changes in other situations
* `h1`: the sum of the two terms is smaller afterwards in `s₀`

The result is the strict inequality of the values. -/
theorem htc_lt_of_moment (p : Exps) {μ : Prospect S} (hμ : μ.Ok) {s₀ : S} (hs : μ.Meets s₀)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {x x' y y' : S → ℝ} {m : Population (S → ℝ)}
    (hm : PosNumbers m) (h : ∀ s, s ≠ s₀ → x' s = x s ∧ y' s = y s)
    (h1 : a * lowOf p.ξ (x' s₀) + b * lowOf p.ξ (y' s₀) <
      a * lowOf p.ξ (x s₀) + b * lowOf p.ξ (y s₀)) :
    humansTimeChance p S μ ((a, x) ::ₘ (b, y) ::ₘ m) <
      humansTimeChance p S μ ((a, x') ::ₘ (b, y') ::ₘ m) := by
  have h2 : aggLow p.ξ (profile ((a, x') ::ₘ (b, y') ::ₘ m) s₀) <
      aggLow p.ξ (profile ((a, x) ::ₘ (b, y) ::ₘ m) s₀) := by
    rw [aggLow_pair, aggLow_pair]
    linarith
  refine htc_lt p hμ (peopled_cons ha x (peopled_cons hb y hm).pos)
    (peopled_cons ha x' (peopled_cons hb y' hm).pos) (fun s => ?_) hs h2
  by_cases e : s = s₀
  · rw [e]; exact h2.le
  · rw [aggLow_pair, aggLow_pair, (h s e).1, (h s e).2]

/-- **First over the humans, a transfer in one situation raises the metric**, for all numbers of the
family.

* `p`: the numbers

The result is `AxiomTransferMoment`. -/
theorem htc_transferMoment (p : Exps) : AxiomTransferMoment (humansTimeChance p) :=
  fun S μ s₀ a b δa δb x x' y y' m hμ hs ha hb hδa hδb e hm h hx hy hxy =>
    htc_lt_of_moment p hμ hs ha hb hm h (by
      rw [hx, hy]; exact transfer_lt p.ξ_pos ha hb hδa hδb e hxy)

/-- a metric that agrees with one that has `AxiomTransferMoment` has it.

* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`
* `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomTransferMoment.same {L L' : LongMetric} (h : AxiomTransferMoment L)
    (hs : Same L' L) : AxiomTransferMoment L' :=
  fun S μ s₀ a b δa δb x x' y y' m hμ h0 ha hb hδa hδb e hm h1 hx hy hxy => by
    rw [hs S μ _ hμ (peopled_cons ha x (peopled_cons hb y hm).pos),
      hs S μ _ hμ (peopled_cons ha x' (peopled_cons hb y' hm).pos)]
    exact h S μ s₀ a b δa δb x x' y y' m hμ h0 ha hb hδa hδb e hm h1 hx hy hxy

/-- **Gains and losses of a power function.** If, far enough out, a step `h` always adds less to
`s^e` than a step `h'` adds to `t^e`, whatever `s` and `t` are, then `e = 1`.

* `e`, `h`, `h'`, `c`: the exponent, the two steps, and where "far enough out" begins (implicit)
* `he`, `hh`, `hh'`, `hc`: they are positive
* `key`: the comparison of the two increments, for all `s` and `t` from `c` on

The result is `e = 1`. -/
theorem eq_one_of_steps {e h h' c : ℝ} (he : 0 < e) (hh : 0 < h) (hh' : 0 < h') (hc : 0 < c)
    (key : ∀ s t : ℝ, c ≤ s → c ≤ t → (s + h) ^ e - s ^ e < (t + h') ^ e - t ^ e) : e = 1 := by
  have e0 : ∀ s u : ℝ, 0 < s → 0 < u → s ^ e * (1 + u / s) ^ e = (s + u) ^ e := fun s u hs hu => by
    rw [← Real.mul_rpow hs.le (add_pos one_pos (div_pos hu hs)).le, mul_add, mul_one,
      mul_div_cancel₀ _ hs.ne']
  have e1 : ∀ s u : ℝ, 0 < s → s ^ e * (1 + e * (u / s)) = s ^ e + e * u * s ^ (e - 1) :=
    fun s u hs => by
      rw [Real.rpow_sub_one hs.ne']
      ring
  rcases lt_trichotomy e 1 with h1 | h1 | h1
  · have hD : 0 < (c + h) ^ e - c ^ e :=
      sub_pos.2 (Real.rpow_lt_rpow hc.le (lt_add_of_pos_right c hh) he)
    have hT := (tendsto_rpow_neg_atTop (sub_pos.2 h1)).const_mul (e * h')
    rw [mul_zero] at hT
    obtain ⟨t, ht, ht'⟩ :=
      ((hT.eventually_lt_const hD).and (Filter.eventually_ge_atTop c)).exists
    have h0 := hc.trans_le ht'
    have h2 := key c t le_rfl ht'
    have h3 := mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self
      (by linarith [div_pos hh' h0] : -1 ≤ h' / t) he.le h1.le) (Real.rpow_pos_of_pos h0 e).le
    rw [e0 t h' h0 hh', e1 t h' h0] at h3
    rw [neg_sub] at ht
    linarith
  · exact h1
  · obtain ⟨s, hs, hs'⟩ := (((tendsto_rpow_atTop (sub_pos.2 h1)).eventually_ge_atTop
      (((c + h') ^ e - c ^ e) / (e * h))).and (Filter.eventually_ge_atTop c)).exists
    have h0 := hc.trans_le hs'
    have h2 := key s c hs' le_rfl
    have h3 := mul_le_mul_of_nonneg_left (one_add_mul_self_le_rpow_one_add
      (by linarith [div_pos hh h0] : -1 ≤ h / s) h1.le) (Real.rpow_pos_of_pos h0 e).le
    rw [e0 s h h0 hh, e1 s h h0] at h3
    have h4 := (div_le_iff₀' (mul_pos he hh)).1 hs
    linarith

/-- **By lives, a gain of one human and a loss of another in one situation**: if a fixed gain always
outweighs a fixed loss, whatever the two humans have in the other situation, the exponents agree.
For, the same gain counts more or less, depending on how the life is otherwise.

* `hu`, `hv`: `u' < u`; `v < v'`
* `L`, `ξ`, `ζ`, `μ`: the metric, the exponents and the world (implicit)
* `hL`: the metric is by lives there
* `hξ`, `hζ`: the exponents are positive
* `u`, `u'`: the power of the first human in `true` before and after (implicit), `hu`: a loss
* `v`, `v'`: that of the second (implicit), `hv`: a gain
* `h`: the value rises for all powers `P`, `Q` that the two have in `false`

The result is `ξ = ζ`. -/
theorem ByLives.eq_of_gain {L : LongMetric} {ξ ζ : ℝ} {μ : Prospect Bool} (hL : ByLives L ξ ζ μ)
    (hξ : 0 < ξ) (hζ : 0 < ζ) {u u' v v' : ℝ} (hu : u' < u) (hv : v < v')
    (h : ∀ P Q : ℝ, L Bool μ ((1, two P u) ::ₘ (1, two Q v) ::ₘ 0) <
      L Bool μ ((1, two P u') ::ₘ (1, two Q v') ::ₘ 0)) : ξ = ζ := by
  obtain ⟨k, hk, hL⟩ := hL
  have hu1 := lowOf_pos ζ u
  have hv1 := lowOf_pos ζ v'
  refine (div_eq_one_iff_eq hζ.ne').1 (eq_one_of_steps (div_pos hξ hζ)
    (half_pos (sub_pos.2 ((lowOf_lt_iff hζ).2 hu))) (half_pos (sub_pos.2 ((lowOf_lt_iff hζ).2 hv)))
    (add_pos hu1 hv1) fun s t hs ht => ?_)
  have hs1 : 0 < 2 * s - lowOf ζ u := by linarith
  have ht1 : 0 < 2 * t - lowOf ζ v' := by linarith
  have h1 := (lowOf_lt_iff hξ).2
    (h (levelL ζ (2 * s - lowOf ζ u)) (levelL ζ (2 * t - lowOf ζ v')))
  rw [byLives_pair hL, byLives_pair hL, mul_lt_mul_iff_right₀ hk] at h1
  simp only [two_false, two_true, lowOf_levelL hζ.ne' hs1, lowOf_levelL hζ.ne' ht1] at h1
  rw [show (2 * s - lowOf ζ u) / 2 + lowOf ζ u' / 2 = s + (lowOf ζ u' - lowOf ζ u) / 2 by ring,
    show (2 * t - lowOf ζ v') / 2 + lowOf ζ v' / 2 = t by ring,
    show (2 * s - lowOf ζ u) / 2 + lowOf ζ u / 2 = s by ring,
    show (2 * t - lowOf ζ v') / 2 + lowOf ζ v / 2 = t + (lowOf ζ v - lowOf ζ v') / 2 by ring] at h1
  linarith

/-- with a fair coin, some time is spent in the situation `true`. The result is `Prospect.Meets`. -/
theorem coin_meets : Prospect.Meets coin true :=
  ⟨.stay true, Finsupp.mem_support_iff.2 (by simp [coin, Meas.pure]), rfl⟩

/-- by lives, `AxiomTransferMoment` needs that the exponents agree.

* `L`, `ξ`, `ζ`, `μ`: the metric, the exponents and the world (implicit)
* `h`: the axiom
* `hL`: the metric is by lives in this world
* `hμ`, `hm`: the world is a probability law without negative times, and `true` is met
* `hξ`, `hζ`: the exponents are positive

The result is `ξ = ζ`. -/
theorem AxiomTransferMoment.eq_of_byLives {L : LongMetric} {ξ ζ : ℝ} {μ : Prospect Bool}
    (h : AxiomTransferMoment L) (hL : ByLives L ξ ζ μ) (hμ : μ.Ok) (hm : μ.Meets true)
    (hξ : 0 < ξ) (hζ : 0 < ζ) : ξ = ζ :=
  hL.eq_of_gain hξ hζ (by norm_num : (1 : ℝ) - 1 / 2 < 1) (by norm_num : (0 : ℝ) < 0 + 1 / 2)
    fun P Q => h Bool μ true 1 1 (1 / 2) (1 / 2) _ _ _ _ 0 hμ hm one_pos one_pos one_half_pos
      one_half_pos rfl posNumbers_zero
      (fun s hs => by cases s; exacts [⟨rfl, rfl⟩, absurd rfl hs]) rfl rfl (by
        show (0 : ℝ) + 1 / 2 ≤ 1 - 1 / 2
        norm_num)

/-- **First over time, then over the humans: `AxiomTransferMoment` holds exactly for `ξ = η`.**

* `p`: the numbers

The result is the equivalence. -/
theorem thc_transferMoment_iff (p : Exps) :
    AxiomTransferMoment (timeHumansChance p) ↔ p.ξ = p.η :=
  ⟨fun h => h.eq_of_byLives (thc_livesSure p).clock (pure_ok (clock_ok p.r_pos))
    (meets_pure (Or.inr rfl)) p.ξ_pos p.η_pos,
    fun h => (htc_transferMoment p).same (thc_same_htc h)⟩

/-- **First over time, then over chance: `AxiomTransferMoment` holds exactly for `ξ = η = θ`.**

* `p`: the numbers

The result is the equivalence. -/
theorem tch_transferMoment_iff (p : Exps) :
    AxiomTransferMoment (timeChanceHumans p) ↔ p.ξ = p.η ∧ p.ξ = p.θ :=
  ⟨fun h => ⟨h.eq_of_byLives (tch_livesSure p).clock (pure_ok (clock_ok p.r_pos))
    (meets_pure (Or.inr rfl)) p.ξ_pos p.η_pos,
      h.eq_of_byLives (tch_coin p) coin_ok coin_meets p.ξ_pos p.θ_pos⟩,
    fun h => (htc_transferMoment p).same (tch_same_htc h.1 h.2)⟩

/-! ### A gain of the weaker against a loss of the stronger -/

/-- **A gain of at least `g` bits for humans with less power outweighs every loss of equally many
with more power**, in one situation, if the first do not end above the second. For `g = 0` every
gain is enough: this is the axiom known as Hammond equity.

* `g`: the size from which on a gain outweighs every loss, in bits
* `L`: the metric

The result is a proposition: for every prospect, every situation `s₀` in which some time is spent
with positive chance, and two groups of `ω` humans with the lives `x` and `y`: if only the powers
in `s₀` change, and there `y s₀ < y' s₀ ≤ x' s₀ < x s₀` and `y s₀ + g ≤ y' s₀`, the value rises. -/
def AxiomWeakerFirst (g : ℝ) (L : LongMetric) : Prop :=
  ∀ (S : Type) (μ : Prospect S) (s₀ : S) (ω : ℝ) (x x' y y' : S → ℝ) (m : Population (S → ℝ)),
    μ.Ok → μ.Meets s₀ → 0 < ω → PosNumbers m → (∀ s, s ≠ s₀ → x' s = x s ∧ y' s = y s) →
    y s₀ < y' s₀ → y s₀ + g ≤ y' s₀ → y' s₀ ≤ x' s₀ → x' s₀ < x s₀ →
      L S μ ((ω, x) ::ₘ (ω, y) ::ₘ m) < L S μ ((ω, x') ::ₘ (ω, y') ::ₘ m)

/-- a metric that agrees with one that has `AxiomWeakerFirst g` has it.

* `g`: the size of the gain (implicit)
* `L`, `L'`: the metrics (implicit)
* `h`: the axiom for `L`
* `hs`: `L'` agrees with `L`

The result is the axiom for `L'`. -/
theorem AxiomWeakerFirst.same {g : ℝ} {L L' : LongMetric} (h : AxiomWeakerFirst g L)
    (hs : Same L' L) : AxiomWeakerFirst g L' :=
  fun S μ s₀ ω x x' y y' m hμ h0 hω hm h1 h2 h3 h4 h5 => by
    rw [hs S μ _ hμ (peopled_cons hω x (peopled_cons hω y hm).pos),
      hs S μ _ hμ (peopled_cons hω x' (peopled_cons hω y' hm).pos)]
    exact h S μ s₀ ω x x' y y' m hμ h0 hω hm h1 h2 h3 h4 h5

/-- a gain of `1/ξ` bits halves powerlessness, and so outweighs every loss.

* `hξ`, `hg`, `hω`: `0 < ξ`; `1 ≤ ξ * g`; `0 < ω`
* `ξ`, `g`: the exponent and the gain (implicit), `hξ`: positive, `hg`: at least `1/ξ`
* `ω`: the number of humans in each group (implicit), `hω`: positive
* `x`, `x'`, `y`, `y'`: the powers before and after (implicit)
* `h1`: the second group gains at least `g`
* `h2`: it does not end above the first

The result: `∑ ω 2^(−ξ x)` is smaller afterwards. -/
theorem weaker_first_lt {ξ g ω x x' y y' : ℝ} (hξ : 0 < ξ) (hg : 1 ≤ ξ * g) (hω : 0 < ω)
    (h1 : y + g ≤ y') (h2 : y' ≤ x') :
    ω * lowOf ξ x' + ω * lowOf ξ y' < ω * lowOf ξ x + ω * lowOf ξ y := by
  have h3 : lowOf ξ g ≤ 1 / 2 := by
    rw [lowOf, ← Real.rpow_neg_one 2 |>.trans (one_div 2).symm]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg hg)
  have h4 : lowOf ξ y' ≤ lowOf ξ y * lowOf ξ g := by
    rw [← lowOf_add]
    exact (lowOf_le hξ).2 h1
  have h5 := (lowOf_le hξ).2 h2
  have h6 := mul_le_mul_of_nonneg_left h3 (lowOf_pos ξ y).le
  have h7 := mul_pos hω (lowOf_pos ξ x)
  have h8 := mul_le_mul_of_nonneg_left (by linarith : lowOf ξ x' + lowOf ξ y' ≤ lowOf ξ y) hω.le
  linarith

/-- if one situation lasts for ever, all three orders are the step over the humans, up to a
constant.

* `S`: the situations (implicit)
* `hm`: `Pool.Peopled m`
* `p`: the numbers
* `s`, `m`: the situation and the population (implicit), `hm`: somebody is there

The result is the value of the three orders. -/
theorem orders_stay (p : Exps) (s : S) {m : Population (S → ℝ)} (hm : Peopled m) :
    humansTimeChance p S (Meas.pure (.stay s)) m =
        overHumans p.ξ (profile m s) + levelL p.η p.κ ∧
      timeHumansChance p S (Meas.pure (.stay s)) m =
        overHumans p.ξ (profile m s) + levelL p.η p.κ ∧
      timeChanceHumans p S (Meas.pure (.stay s)) m =
        overHumans p.ξ (profile m s) + levelL p.η p.κ := by
  have h : overHumans p.ξ (m.map fun q => (q.1, overTime p.η p.r p.κ q.2 (.stay s))) =
      overHumans p.ξ (profile m s) + levelL p.η p.κ := by
    simp only [overTime_stay]
    exact overHumans_shift p.ξ_pos.ne' hm (fun x : S → ℝ => x s) _
  have h0 : (Course.stay s).Ok := trivial
  refine ⟨?_, (thc_livesSure p S _ m h0 hm).trans h, (tch_livesSure p S _ m h0 hm).trans h⟩
  rw [humansTimeChance, overChance_pure p.θ_pos.ne', overTime_stay]

/-- **A smaller gain than `1/ξ` bits does not outweigh every loss.**

* `hξ`: `0 < ξ`
* `ξ`: the exponent (implicit), `hξ`: positive
* `g`: the size of the gain (implicit)
* `h`: whenever `y` rises by at least `g` to `y'`, and `x` falls to `x'`, not below `y'`, the sum of
  the two terms `2^(−ξ ·)` falls

The result is `1 ≤ ξ g`, that is, `g` is at least `1/ξ`. -/
theorem one_le_of_gain {ξ g : ℝ} (hξ : 0 < ξ) (h : ∀ x x' y y' : ℝ, y < y' → y + g ≤ y' → y' ≤ x' →
    x' < x → lowOf ξ x' + lowOf ξ y' < lowOf ξ x + lowOf ξ y) : 1 ≤ ξ * g := by
  by_contra hlt
  rw [not_le] at hlt
  -- a gain `g'` that is positive, at least `g`, and below `1/ξ`
  obtain ⟨g', h0, h1, h2⟩ : ∃ g', 0 < g' ∧ g ≤ g' ∧ ξ * g' < 1 := by
    refine ⟨max g (1 / (2 * ξ)), lt_max_of_lt_right (by positivity), le_max_left _ _, ?_⟩
    rw [mul_max_of_nonneg _ _ hξ.le]
    refine max_lt hlt ?_
    field_simp
    norm_num
  have hq : 1 / 2 < lowOf ξ g' := by
    rw [lowOf, ← Real.rpow_neg_one 2 |>.trans (one_div 2).symm]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg h2)
  have hq' : 0 < lowOf ξ g' - 1 / 2 := sub_pos.2 hq
  have h3 := h (levelL ξ (lowOf ξ g' - 1 / 2)) g' 0 g' h0 (by rw [zero_add]; exact h1) le_rfl
    ((lowOf_lt_iff hξ).1 (by rw [lowOf_levelL hξ.ne' hq']; linarith))
  rw [lowOf_levelL hξ.ne' hq', lowOf_zero] at h3
  linarith

/-- in any of the three orders `AxiomWeakerFirst g` needs a gain of at least `1/ξ` bits.

* `hξ`: `0 < ξ`
* `ξ`, `C`: the exponent over the humans and a constant (implicit), `hξ`: positive
* `L`: the metric (implicit)
* `hL`: in the world with one situation it is the step over the humans plus `C`
* `g`: the size of the gain (implicit)
* `h`: the axiom for `g`

The result is `1 ≤ ξ g`. -/
theorem AxiomWeakerFirst.one_le {ξ C : ℝ} (hξ : 0 < ξ) {L : LongMetric}
    (hL : ∀ m : Population (Unit → ℝ), Peopled m →
      L Unit (Meas.pure (.stay ())) m = overHumans ξ (profile m ()) + C)
    {g : ℝ} (h : AxiomWeakerFirst g L) : 1 ≤ ξ * g := by
  have hc : (Course.stay ()).Ok := trivial
  have hs : (Course.stay ()).Spends () := rfl
  have hP := fun x y : Unit → ℝ => peopled_cons (one_pos : (0 : ℝ) < 1) x
    (peopled_cons (one_pos : (0 : ℝ) < 1) y posNumbers_zero).pos
  refine one_le_of_gain hξ fun x x' y y' h1 h2 h3 h4 => ?_
  have h5 := h Unit _ () 1 (fun _ => x) (fun _ => x') (fun _ => y) (fun _ => y') 0 (pure_ok hc)
    (meets_pure hs) one_pos posNumbers_zero (fun s hs => absurd rfl hs) h1 h2 h3 h4
  rwa [hL _ (hP _ _), hL _ (hP _ _), add_lt_add_iff_right,
    overHumans_lt hξ ((hP _ _).at ()) ((hP _ _).at ()), aggLow_two, aggLow_two] at h5

/-- **First over the humans, a gain of the weaker outweighs every loss of the stronger exactly from
`1/ξ` bits on.** In particular `AxiomWeakerFirst 0`, Hammond equity, fails for all numbers.

* `p`: the numbers
* `g`: the size of the gain

The result is the equivalence. -/
theorem htc_weakerFirst_iff (p : Exps) (g : ℝ) :
    AxiomWeakerFirst g (humansTimeChance p) ↔ 1 ≤ p.ξ * g :=
  ⟨fun h => h.one_le p.ξ_pos fun _ hm => (orders_stay p () hm).1,
    fun hg _ _ _ _ _ _ _ _ _ hμ hs hω hm h _ h2 h3 _ =>
      htc_lt_of_moment p hμ hs hω hω hm h (weaker_first_lt p.ξ_pos hg hω h2 h3)⟩

/-- by lives, `AxiomWeakerFirst g` needs that the exponents agree, however large `g` is.

* `g`: the size of the gain (implicit)
* `L`, `ξ`, `ζ`, `μ`: the metric, the exponents and the world (implicit)
* `h`: the axiom
* `hL`: the metric is by lives in this world
* `hμ`, `hm`: the world is a probability law without negative times, and `true` is met
* `hξ`, `hζ`: the exponents are positive

The result is `ξ = ζ`. -/
theorem AxiomWeakerFirst.eq_of_byLives {g : ℝ} {L : LongMetric} {ξ ζ : ℝ} {μ : Prospect Bool}
    (h : AxiomWeakerFirst g L) (hL : ByLives L ξ ζ μ) (hμ : μ.Ok) (hm : μ.Meets true)
    (hξ : 0 < ξ) (hζ : 0 < ζ) : ξ = ζ :=
  have hg : 0 < max g 1 := lt_max_of_lt_right one_pos
  hL.eq_of_gain hξ hζ (lt_add_one (max g 1)) hg
    fun P Q => h Bool μ true 1 (two P (max g 1 + 1)) (two P (max g 1)) (two Q 0) (two Q (max g 1))
      0 hμ hm one_pos posNumbers_zero
      (fun s hs => by cases s; exacts [⟨rfl, rfl⟩, absurd rfl hs]) hg
      ((zero_add g).le.trans (le_max_left _ _)) le_rfl (lt_add_one _)

/-- **First over time, then over the humans: a gain of the weaker in one situation outweighs every
loss of the stronger exactly for `ξ = η` and from `1/ξ` bits on.**

* `p`: the numbers
* `g`: the size of the gain

The result is the equivalence. -/
theorem thc_weakerFirst_iff (p : Exps) (g : ℝ) :
    AxiomWeakerFirst g (timeHumansChance p) ↔ p.ξ = p.η ∧ 1 ≤ p.ξ * g :=
  ⟨fun h => ⟨h.eq_of_byLives (thc_livesSure p).clock (pure_ok (clock_ok p.r_pos))
    (meets_pure (Or.inr rfl)) p.ξ_pos p.η_pos,
      h.one_le p.ξ_pos fun _ hm => (orders_stay p () hm).2.1⟩,
    fun h => ((htc_weakerFirst_iff p g).2 h.2).same (thc_same_htc h.1)⟩

/-- **First over time, then over chance: a gain of the weaker in one situation outweighs every loss
of the stronger exactly for `ξ = η = θ` and from `1/ξ` bits on.**

* `p`: the numbers
* `g`: the size of the gain

The result is the equivalence. -/
theorem tch_weakerFirst_iff (p : Exps) (g : ℝ) :
    AxiomWeakerFirst g (timeChanceHumans p) ↔ p.ξ = p.η ∧ p.ξ = p.θ ∧ 1 ≤ p.ξ * g :=
  ⟨fun h => ⟨h.eq_of_byLives (tch_livesSure p).clock (pure_ok (clock_ok p.r_pos))
    (meets_pure (Or.inr rfl)) p.ξ_pos p.η_pos,
      h.eq_of_byLives (tch_coin p) coin_ok coin_meets p.ξ_pos p.θ_pos,
      h.one_le p.ξ_pos fun _ hm => (orders_stay p () hm).2.2⟩,
    fun h => ((htc_weakerFirst_iff p g).2 h.2.2).same (tch_same_htc h.1 h.2.1)⟩

end Pool

end SafeAgents
