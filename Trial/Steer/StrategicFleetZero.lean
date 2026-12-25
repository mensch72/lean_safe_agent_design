import Trial.Steer.StrategicFleetSuff

/-!
# Trial: the fleet axioms for values at most 0 (plan task 4.5, part (A); questions C14, E14)

The standard steerability S_r takes only values `≤ 0` (`prop2a_real`).  The steerability note says
that the axioms (sP0) to (sP8) give the aggregate F for it too (Observation 1), and that the
derivation of F gives F⁰ if (sP4) is replaced by (sP4′), "adding a robot of steerability 0 does not
change the aggregate" (after Proposition 7).  Here the functionals are those on lists of reals with
values in `(−∞, 0]`.

* **The axioms do not fix F** (`not_fleetNonposClaim`): on `(−∞, 0]` the mean form `fleetMean ξ`
  satisfies all of (sP1b), (sP2a), (sP3a), (sP4b), (sP5e), (sP6a), (sP7a), (sP8) and is no multiple
  of any `fleet ξ′`; F⁰ satisfies the six axioms of `fleetSumForm_iff` there and is none either
  (`fleet0_sixAxioms_not_sumForm`).  The reason is that (sP4b) says nothing on `(−∞, 0]`
  (`axiomSP4b_Iic_zero`), so that no axiom compares fleets of different sizes.
* **The form of F⁰** (`FleetZeroForm`) satisfies (sP1a), (sP2a), (sP3a), (sP4′), (sP5n), (sP6a) and
  (sP8) (`axioms_of_fleetZeroForm`); so does its limit for `ξ → 0`, the sum of the values
  (`FleetAddForm`, `axioms_of_fleetAddForm`), but for (sP6a) (`not_sP6a_of_fleetAddForm`).
* **Delay invariance and the neutral robot**: (sP4′) contradicts the reading (sP5e) of (sP5),
  which compares fleets of different sizes (`not_sP5e_of_sP4'`): a robot of steerability 0 is
  neutral, and after a common discount it is no longer.  So F⁰ satisfies (sP5) only for fleets of
  one size, (sP5n).

That the axioms with (sP4′) give the two forms is in `StrategicFleetZeroNec.lean`.
-/

namespace SafeAgents

namespace Steerability

open Set

variable {D : Set ℝ} {Φ : List ℝ → ℝ}

/-! ### The forms -/

/-- **The form of F⁰**: the functional is the note's aggregate (17), `fleet0 ξ`, up to a positive
factor.  In a formula: there are `κ, ξ > 0` with `Φ l = κ · fleet0 ξ l` for every non-empty `l`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def FleetZeroForm (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∃ κ ξ : ℝ, 0 < κ ∧ 0 < ξ ∧ ∀ l : List ℝ, l ≠ [] → ValuesIn D l → Φ l = κ * fleet0 ξ l

/-- **The plain sum**: the functional is the sum of the robots' steerabilities, up to a positive
factor; it is the limit of the form of F⁰ for `ξ → 0`.  In a formula: there is `κ > 0` with
`Φ l = κ ∑_r v_r` for every non-empty `l`.

* `D`: the set of values that a robot's steerability can take
* `Φ`: the fleet functional

The result is that proposition. -/
def FleetAddForm (D : Set ℝ) (Φ : List ℝ → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ l : List ℝ, l ≠ [] → ValuesIn D l → Φ l = κ * l.sum

/-! ### Sums of the terms `2^(−ξ v) − 1` -/

/-- the ones taken off the terms add up to the number of robots.

* `f`: the terms
* `l`: the list

The result is `∑ (f v − 1) = ∑ f v − n` for the `n` values `v` of `l`. -/
theorem sum_map_sub_one_eq (f : ℝ → ℝ) (l : List ℝ) :
    (l.map fun v => f v - 1).sum = (l.map f).sum - l.length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
    push_cast
    ring

/-- the sum of the negatives.

* `l`: the list

The result is `∑ (−v) = −∑ v` over the values `v` of `l`. -/
theorem sum_map_neg_eq (l : List ℝ) : (l.map fun v => -v).sum = -l.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- the terms of F⁰ are not negative on values `≤ 0`.

* `ξ`: the rate (implicit)
* `hξ`: `0 ≤ ξ`
* `l`: the list (implicit)
* `hl`: its values are at most 0

The result is `0 ≤ ∑_r (2^(−ξ v_r) − 1)`. -/
theorem fleet0_sum_nonneg {ξ : ℝ} (hξ : 0 ≤ ξ) {l : List ℝ} (hl : ValuesIn (Iic 0) l) :
    0 ≤ (l.map fun v => (2 : ℝ) ^ (-ξ * v) - 1).sum := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
  exact sub_nonneg.2 (Real.one_le_rpow one_le_two
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hξ) (mem_Iic.1 (hl v hv))))

/-- for fleets of one size with values `≤ 0`, the order of F⁰ is the reverse order of the sums
`∑_r 2^(−ξ v_r)`.

* `ξ`: the rate (implicit)
* `hξ`: `0 < ξ`
* `l`, `l'`: the two lists (implicit)
* `hl`, `hl'`: their values are at most 0
* `hlen`: they have the same length

The result is: `fleet0 ξ l < fleet0 ξ l'` iff the sum for `l'` is less than that for `l`. -/
theorem fleet0_lt_iff {ξ : ℝ} (hξ : 0 < ξ) {l l' : List ℝ} (hl : ValuesIn (Iic 0) l)
    (hl' : ValuesIn (Iic 0) l') (hlen : l.length = l'.length) :
    fleet0 ξ l < fleet0 ξ l' ↔ (l'.map fun v => (2 : ℝ) ^ (-ξ * v)).sum
      < (l.map fun v => (2 : ℝ) ^ (-ξ * v)).sum := by
  have h := fleet0_sum_nonneg hξ.le hl
  have h' := fleet0_sum_nonneg hξ.le hl'
  rw [fleet0, fleet0, mul_lt_mul_left_of_neg (neg_neg_of_pos (one_div_pos.2 hξ)),
    Real.logb_lt_logb_iff one_lt_two (by linarith) (by linarith), sum_map_sub_one_eq,
    sum_map_sub_one_eq, hlen]
  constructor <;> intro h <;> linarith

/-- F⁰ of a single robot is its value.

* `ξ`: the rate (implicit)
* `hξ`: `ξ ≠ 0`
* `x`: the value

The result is `fleet0 ξ [x] = x`. -/
theorem fleet0_singleton {ξ : ℝ} (hξ : ξ ≠ 0) (x : ℝ) : fleet0 ξ [x] = x := by
  rw [fleet0, List.map_singleton, List.sum_singleton, add_sub_cancel,
    Real.logb_rpow two_pos (by norm_num)]
  field_simp

/-- a robot of steerability 0 is neutral for F⁰, at the end of the list.

* `ξ`: the rate
* `l`: the list

The result is `fleet0 ξ (l ++ [0]) = fleet0 ξ l`. -/
theorem fleet0_append_zero (ξ : ℝ) (l : List ℝ) : fleet0 ξ (l ++ [0]) = fleet0 ξ l := by
  simp [fleet0]

/-! ### The forms satisfy the axioms -/

/-- **F⁰ satisfies the axioms with (sP4′)** (sufficiency in the sense of decision 15): on a set `D`
of values `≤ 0`, a positive multiple of `fleet0 ξ`, `ξ > 0`, satisfies (sP1a), (sP2a), (sP3a),
(sP4′), (sP5n), (sP6a) and (sP8).

* `D`: the set of values that a robot's steerability can take (implicit)
* `Φ`: the fleet functional (implicit)
* `hD`: the values in `D` are at most 0
* `h`: `Φ` has the form of F⁰ on `D`

The result is the conjunction of these axioms. -/
theorem axioms_of_fleetZeroForm (hD : D ⊆ Iic 0) (h : FleetZeroForm D Φ) :
    AxiomSP1a D Φ ∧ AxiomSP2a D Φ ∧ AxiomSP3a D Φ ∧ AxiomSP4' D Φ ∧ AxiomSP5n D Φ ∧
      AxiomSP6a D Φ ∧ AxiomSP8 D Φ := by
  obtain ⟨κ, ξ, hκ, hξ, h⟩ := h
  have hsep : SepForm D Φ (fun _ t => κ * (-(1 / ξ) * Real.logb 2 (1 + t)))
      (fun _ v => (2 : ℝ) ^ (-ξ * v) - 1) := fun l hne hl => by
    rw [h l hne hl, mapIdx_const, fleet0]
  have hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l →
      (l.mapIdx fun _ v => (2 : ℝ) ^ (-ξ * v) - 1).sum ∈ Ici (0 : ℝ) := fun l _ hl => by
    rw [mapIdx_const]; exact fleet0_sum_nonneg hξ.le (hl.mono hD)
  have hG : ∀ n : ℕ, 0 < n →
      StrictAntiOn (fun t => κ * (-(1 / ξ) * Real.logb 2 (1 + t))) (Ici (0 : ℝ)) := by
    intro n _ s hs t _ hst
    have := mul_lt_mul_of_neg_left (Real.logb_lt_logb one_lt_two
      (by linarith [mem_Ici.1 hs]) (add_lt_add_right hst 1)) (neg_neg_of_pos (one_div_pos.2 hξ))
    exact mul_lt_mul_of_pos_left this hκ
  have h1 : ∀ x ∈ D, Φ [x] = κ * x := fun x hx => by
    rw [h _ (List.cons_ne_nil _ _) fun z hz => by rw [List.mem_singleton.1 hz]; exact hx,
      fleet0_singleton hξ.ne']
  refine ⟨hsep.sP1a, ⟨hsep.increasing hS (fun _ x _ y _ hxy => ?_) hG,
      hsep.continuous hS (fun _ => ?_) fun _ _ => ?_⟩, hsep.sP3a hS hG, fun h0 l hne hl => ?_,
    fun l l' d hd hlen hl hl' hld hld' hlt => ?_, fun l l' hl hl' ht => ?_, fun x hx y hy hxy => ?_⟩
  · exact sub_lt_sub_right (Real.rpow_lt_rpow_of_exponent_lt one_lt_two
      (mul_lt_mul_of_neg_left hxy (neg_neg_of_pos hξ))) 1
  · exact (((Real.continuous_const_rpow two_ne_zero).comp
      (continuous_const.mul continuous_id)).sub continuous_const).continuousOn
  · exact continuousOn_const.mul (continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).logb fun t ht =>
        (by linarith [mem_Ici.1 ht, show id t = t from rfl] : (0 : ℝ) < 1 + id t).ne'))
  · have hl0 : ValuesIn D (l ++ [0]) := by
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hl z hz
      · rw [List.mem_singleton.1 hz]; exact h0
    rw [h _ (by simp) hl0, h l hne hl, fleet0_append_zero]
  · rcases eq_or_ne l [] with rfl | hne
    · rw [List.length_nil] at hlen
      rw [List.length_eq_zero_iff.1 hlen.symm] at hlt
      exact absurd hlt (lt_irrefl _)
    have hne' : l' ≠ [] := fun e => hne (List.length_eq_zero_iff.1 (by rw [hlen, e]; rfl))
    rw [h l hne hl, h l' hne' hl'] at hlt
    rw [h _ (by simpa using hne) hld, h _ (by simpa using hne') hld']
    refine mul_lt_mul_of_pos_left ?_ hκ
    have e := (fleet0_lt_iff hξ (hl.mono hD) (hl'.mono hD) hlen).1 (lt_of_mul_lt_mul_left hlt hκ.le)
    refine (fleet0_lt_iff hξ (hld.mono hD) (hld'.mono hD) (by simpa using hlen)).2 ?_
    have s := sum_exp_shift ξ d l
    have s' := sum_exp_shift ξ d l'
    simp only [← neg_mul] at s s'
    rw [s, s']
    exact mul_lt_mul_of_pos_left e (Real.rpow_pos_of_pos two_pos _)
  · have hl0 : l ≠ [] ∧ l' ≠ [] := by
      obtain ⟨i, j, δ, hi, hj, hδ, hle, rfl⟩ := ht
      have hl : l ≠ [] := by rintro rfl; simp at hi
      exact ⟨hl, by simpa using hl⟩
    rw [h l hl0.1 hl, h l' hl0.2 hl']
    exact mul_lt_mul_of_pos_left
      (prop7c_sP6 ξ hξ l l' (fun v hv => mem_Iic.1 (hD (hl v hv))) ht) hκ
  · rw [h1 _ hxy, h1 _ hx, h1 _ hy, mul_add]

/-- **The plain sum satisfies the same axioms but for (sP6a)**, for any set `D` of values.

* `D`: the set of values that a robot's steerability can take (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: `Φ` is a positive multiple of the sum on `D`

The result is the conjunction of (sP1a), (sP2a), (sP3a), (sP4′), (sP5n) and (sP8). -/
theorem axioms_of_fleetAddForm (h : FleetAddForm D Φ) :
    AxiomSP1a D Φ ∧ AxiomSP2a D Φ ∧ AxiomSP3a D Φ ∧ AxiomSP4' D Φ ∧ AxiomSP5n D Φ ∧
      AxiomSP8 D Φ := by
  obtain ⟨κ, hκ, h⟩ := h
  have hsep : SepForm D Φ (fun _ t => -(κ * t)) (fun _ v => -v) := fun l hne hl => by
    rw [h l hne hl, mapIdx_const, sum_map_neg_eq]
    ring
  have hS : ∀ l : List ℝ, l ≠ [] → ValuesIn D l → (l.mapIdx fun _ v => -v).sum ∈ (univ : Set ℝ) :=
    fun _ _ _ => mem_univ _
  have hG : ∀ n : ℕ, 0 < n → StrictAntiOn (fun t => -(κ * t)) (univ : Set ℝ) :=
    fun _ _ s _ t _ hst => neg_lt_neg (mul_lt_mul_of_pos_left hst hκ)
  have h1 : ∀ x ∈ D, Φ [x] = κ * x := fun x hx => by
    rw [h _ (List.cons_ne_nil _ _) fun z hz => by rw [List.mem_singleton.1 hz]; exact hx,
      List.sum_singleton]
  have hshift : ∀ (l : List ℝ) (d : ℝ), (l.map (· + d)).sum = l.sum + l.length * d := by
    intro l d
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih, List.length_cons]
      push_cast
      ring
  refine ⟨hsep.sP1a, ⟨hsep.increasing hS (fun _ x _ y _ hxy => neg_lt_neg hxy) hG,
      hsep.continuous hS (fun _ => continuous_neg.continuousOn) fun _ _ =>
        (continuous_const.mul continuous_id).neg.continuousOn⟩, hsep.sP3a hS hG,
    fun h0 l hne hl => ?_, fun l l' d hd hlen hl hl' hld hld' hlt => ?_, fun x hx y hy hxy => ?_⟩
  · have hl0 : ValuesIn D (l ++ [0]) := by
      intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact hl z hz
      · rw [List.mem_singleton.1 hz]; exact h0
    rw [h _ (by simp) hl0, h l hne hl, List.sum_append, List.sum_singleton, add_zero]
  · rcases eq_or_ne l [] with rfl | hne
    · rw [List.length_nil] at hlen
      rw [List.length_eq_zero_iff.1 hlen.symm] at hlt
      exact absurd hlt (lt_irrefl _)
    have hne' : l' ≠ [] := fun e => hne (List.length_eq_zero_iff.1 (by rw [hlen, e]; rfl))
    rw [h l hne hl, h l' hne' hl'] at hlt
    rw [h _ (by simpa using hne) hld, h _ (by simpa using hne') hld', hshift, hshift, hlen,
      mul_add, mul_add]
    exact add_lt_add_left hlt _
  · rw [h1 _ hxy, h1 _ hx, h1 _ hy, mul_add]

/-- **The plain sum violates (sP6a)** if `D` has three equally spaced values: a transfer leaves the
sum unchanged.

* `D`: the set of values that a robot's steerability can take (implicit)
* `Φ`: the fleet functional (implicit)
* `h`: `Φ` is a positive multiple of the sum on `D`
* `x`, `δ`: a value and the amount moved (implicit)
* `hδ`: `0 < δ`
* `h₀`, `h₁`, `h₂`: the values `x`, `x + δ`, `x + 2δ` lie in `D`

The result is `¬ AxiomSP6a D Φ`. -/
theorem not_sP6a_of_fleetAddForm (h : FleetAddForm D Φ) {x δ : ℝ} (hδ : 0 < δ) (h₀ : x ∈ D)
    (h₁ : x + δ ∈ D) (h₂ : x + 2 * δ ∈ D) : ¬ AxiomSP6a D Φ := by
  obtain ⟨κ, -, h⟩ := h
  intro h6
  have hl : ValuesIn D [x, x + 2 * δ] := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> assumption
  have hl' : ValuesIn D [x + δ, x + δ] := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hz
    rw [hz]; exact h₁
  have := h6 _ _ hl hl' ⟨0, 1, δ, by simp, by simp, hδ, by simp; linarith, by
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.set_cons_zero, List.set_cons_succ]
    rw [show x + 2 * δ - δ = x + δ by ring]⟩
  rw [h _ (List.cons_ne_nil _ _) hl, h _ (List.cons_ne_nil _ _) hl'] at this
  simp only [List.sum_cons, List.sum_nil] at this
  exact absurd (show κ * (x + (x + 2 * δ + 0)) = κ * (x + δ + (x + δ + 0)) by ring) this.ne

/-! ### The neutral robot and delay invariance -/

/-- **(sP4′) contradicts (sP5e)** on `(−∞, 0]`: a fleet functional that is strictly increasing and
continuous there, for which a robot of steerability 0 is neutral, does not keep the order of fleets
of different sizes under a common discount factor.  With `x = −1`: the fleets `(x)` and `(x, 0)` are
equal, and after a loss of 1 for every robot the second is worse, so also worse than `(x − 1 − ε)`
for a small `ε`, while `(x − ε)` was worse than `(x, 0)`.

* `Φ`: the fleet functional (implicit)
* `h2`: (sP2a) on `(−∞, 0]`
* `h4`: (sP4′) on `(−∞, 0]`

The result is `¬ AxiomSP5e (Iic 0) Φ`. -/
theorem not_sP5e_of_sP4' (h2 : AxiomSP2a (Iic 0) Φ) (h4 : AxiomSP4' (Iic 0) Φ) :
    ¬ AxiomSP5e (Iic 0) Φ := by
  intro h5
  have v1 : ∀ x : ℝ, x ≤ 0 → ValuesIn (Iic 0) [x] := fun x hx z hz => by
    rw [List.mem_singleton.1 hz]; exact mem_Iic.2 hx
  have v2 : ∀ x y : ℝ, x ≤ 0 → y ≤ 0 → ValuesIn (Iic 0) [x, y] := fun x y hx hy z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact mem_Iic.2 hx
    · exact mem_Iic.2 hy
  have e1 : Φ [-1, 0] = Φ [-1] := h4 (mem_Iic.2 le_rfl) [-1] (List.cons_ne_nil _ _)
    (v1 _ (by norm_num))
  have e2 : Φ [-2, 0] = Φ [-2] := h4 (mem_Iic.2 le_rfl) [-2] (List.cons_ne_nil _ _)
    (v1 _ (by norm_num))
  have hlt : Φ [-2, -1] < Φ [-2, 0] := h2.1 [-2] [] (-1) 0 (v1 _ (by norm_num))
    (fun z hz => absurd hz List.not_mem_nil) (mem_Iic.2 (by norm_num)) (mem_Iic.2 le_rfl)
    (by norm_num)
  rw [e2] at hlt
  obtain ⟨δ, hδ, H⟩ := h2.2 [-2] (v1 _ (by norm_num)) (Φ [-2] - Φ [-2, -1]) (sub_pos.2 hlt)
  have hc := H [-2 - δ / 2] (v1 _ (by linarith)) (List.Forall₂.cons (by
    rw [show (-2 : ℝ) - (-2 - δ / 2) = δ / 2 by ring, abs_of_pos (by linarith)]
    linarith) List.Forall₂.nil)
  have hs : Φ [-1 - δ / 2] < Φ [-1, 0] := by
    rw [e1]
    exact h2.1 [] [] _ _ (fun z hz => absurd hz List.not_mem_nil)
      (fun z hz => absurd hz List.not_mem_nil) (mem_Iic.2 (by linarith)) (mem_Iic.2 (by norm_num))
      (by linarith)
  have h := h5 [-1 - δ / 2] [-1, 0] (-1) (by norm_num) (List.cons_ne_nil _ _)
    (List.cons_ne_nil _ _) (v1 _ (by linarith)) (v2 _ _ (by norm_num) le_rfl)
    (v1 _ (by linarith)) (v2 _ _ (by norm_num) (by norm_num)) hs
  simp only [List.map_cons, List.map_nil, zero_add] at h
  rw [show -1 - δ / 2 + (-1 : ℝ) = -2 - δ / 2 by ring, show (-1 : ℝ) + -1 = -2 by norm_num] at h
  have := (abs_lt.1 hc).1
  linarith

/-! ### The axioms of the note do not fix F on the values `≤ 0` -/

/-- **The note's claim for the standard steerability, read literally** (Observation 1): on the
values `≤ 0`, the axioms (sP1) to (sP8) give the fleet aggregate F up to a positive factor.  Each
axiom is taken in its strongest reading here.  Status [disproved, `not_fleetNonposClaim`].

The result is that proposition, for all functionals on lists of reals. -/
def FleetNonposClaim : Prop :=
  ∀ Φ : List ℝ → ℝ, AxiomSP1a (Iic 0) Φ → AxiomSP2a (Iic 0) Φ → AxiomSP3a (Iic 0) Φ →
    AxiomSP4b (Iic 0) Φ → AxiomSP5e (Iic 0) Φ → AxiomSP6a (Iic 0) Φ → AxiomSP7a (Iic 0) Φ →
    AxiomSP8 (Iic 0) Φ → FleetSumForm (Iic 0) Φ

/-- two robots of steerability 0 show that a functional is not of the sum form: F gives a negative
value there.

* `Φ`: the fleet functional (implicit)
* `h`: `Φ [0, 0] = 0`

The result is `¬ FleetSumForm (Iic 0) Φ`. -/
theorem not_fleetSumForm_of_zero_zero (h : Φ [0, 0] = 0) : ¬ FleetSumForm (Iic 0) Φ := by
  rintro ⟨κ, ξ, hκ, hξ, H⟩
  have := H [0, 0] (List.cons_ne_nil _ _) fun z hz => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hz
    rw [hz]; exact mem_Iic.2 le_rfl
  rw [h, fleet_zero_zero] at this
  have := mul_pos hκ (one_div_pos.2 hξ)
  linarith

/-- **The axioms (sP1) to (sP8) do not give F on the values `≤ 0`**: the mean form `fleetMean 1`
satisfies all of them there, and `fleetMean 1 [0, 0] = 0`, while every positive multiple of
`fleet ξ` is negative at `[0, 0]`.

The result is `¬ FleetNonposClaim`. -/
theorem not_fleetNonposClaim : ¬ FleetNonposClaim := by
  intro H
  obtain ⟨h1, h2, h3, h5, h6, h8⟩ := axioms_of_fleetMeanForm (D := Iic 0) (Φ := fleetMean 1)
    ⟨1, 1, one_pos, one_pos, fun l _ _ => (one_mul _).symm⟩
  refine not_fleetSumForm_of_zero_zero ?_
    (H _ h1.sP1a h2 h3 (axiomSP4b_Iic_zero _) h5 h6 (axiomSP7a_Iic_zero _) h8)
  simp [fleetMean]

/-- **F⁰ is a second aggregate that the six axioms of `fleetSumForm_iff` allow on the values
`≤ 0`**.

* `ξ`: the rate (implicit)
* `hξ`: `0 < ξ`

The result: `fleet0 ξ` satisfies (sP1a), monotonicity, (sP3a), (sP4b), (sP5n) and (sP8) on
`(−∞, 0]`, and also continuity, (sP6a) and (sP7a), but it is not of the sum form there. -/
theorem fleet0_sixAxioms_not_sumForm {ξ : ℝ} (hξ : 0 < ξ) :
    (AxiomSP1a (Iic 0) (fleet0 ξ) ∧ AxiomSP2a (Iic 0) (fleet0 ξ) ∧
      AxiomSP3a (Iic 0) (fleet0 ξ) ∧ AxiomSP4b (Iic 0) (fleet0 ξ) ∧
      AxiomSP5n (Iic 0) (fleet0 ξ) ∧ AxiomSP6a (Iic 0) (fleet0 ξ) ∧
      AxiomSP7a (Iic 0) (fleet0 ξ) ∧ AxiomSP8 (Iic 0) (fleet0 ξ)) ∧
    ¬ FleetSumForm (Iic 0) (fleet0 ξ) := by
  obtain ⟨h1, h2, h3, -, h5, h6, h8⟩ := axioms_of_fleetZeroForm (D := Iic 0) (Φ := fleet0 ξ)
    Subset.rfl ⟨1, ξ, one_pos, hξ, fun l _ _ => (one_mul _).symm⟩
  exact ⟨⟨h1, h2, h3, axiomSP4b_Iic_zero _, h5, h6, axiomSP7a_Iic_zero _, h8⟩,
    not_fleetSumForm_of_zero_zero (by simp [fleet0])⟩

end Steerability

end SafeAgents
