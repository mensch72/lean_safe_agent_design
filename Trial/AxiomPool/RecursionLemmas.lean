import Trial.AxiomPool.ChanceFates

/-!
# The pool of axioms: tools for the axioms on courses of events with chance (trial)

Lemmas for `Recursion.lean`; no axiom is stated here.

* `courses_congr`, `sits_reach`: the prospect of a situation reads the model only from there on.
* `longLow_cut`: the recursion of long-term powerlessness can be cut.
* `shift_mean_ne`: for an exponent `q ≠ 1`, adding the same amount to two outcomes does not add it
  to their mean of order `q`.
* `coinFlow`: the model of the counterexamples: a first stay, then a situation that lasts for ever
  or a fair coin.

**Status**: every theorem is proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Births Relation

namespace Pool

variable {S H : Type}

/-- **A metric on courses of events with chance**: for every model, every population of lives and
every situation a number in bits; more is better. -/
abbrev FlowMetric : Type 1 := ∀ S : Type, Flow S → Population (S → ℝ) → S → ℝ

/-- the metric on courses of events with chance that a metric on prospects gives.

* `L`: the metric on prospects

The result: in every situation the value of its prospect. -/
noncomputable def onFlow (L : LongMetric) : FlowMetric := fun S F m s => L S (F.courses s) m

/-! ### The prospect of a situation reads the model from there on -/

/-- the situations of the courses from `s` can be reached from `s`.

* `S`: the situations (implicit)
* `s`: a situation
* `u`: a situation (implicit)
* `hc`, `hu`: `c ∈ (F.courses s).support`; `u ∈ c.sits`
* `F`: the model; `s`: the situation
* `c`: a charged course (implicit), `hc`; `u`: one of its situations (implicit), `hu`

The result is `F.Reach s u`. -/
theorem sits_reach (F : Flow S) (s : S) {c : Course S} (hc : c ∈ (F.courses s).support) {u : S}
    (hu : u ∈ c.sits) : F.Reach s u := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s c with
  | _ n ih =>
    by_cases hs : F.edge s
    · rw [courses_edge hs] at hc
      rw [eq_of_mem_support_pure hc] at hu
      rw [List.mem_singleton.1 hu]
      exact ReflTransGen.refl
    · rw [courses_step hs] at hc
      obtain ⟨a, ha, hc'⟩ := exists_of_mem_support_bind hc
      obtain ⟨c', hc'', rfl⟩ := exists_of_mem_support_map hc'
      rcases List.mem_cons.1 hu with rfl | hu
      · exact ReflTransGen.refl
      · exact ReflTransGen.head ⟨hs, a.1, ha⟩ (ih _ (hn ▸ F.lower s hs a ha) a.2 hc'' hu rfl)

/-- two models that agree from `s` on have the same prospect of `s`.

* `S`: the situations (implicit)
* `s`: a situation
* `F`, `F'`: the models (implicit); `s`: the situation
* `h`: they agree wherever `s` can lead

The result is the equality of the prospects. -/
theorem courses_congr {F F' : Flow S} (s : S)
    (h : ∀ u, F.Reach s u → (F.edge u ↔ F'.edge u) ∧ F.next u = F'.next u) :
    F.courses s = F'.courses s := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    obtain ⟨h1, h2⟩ := h s ReflTransGen.refl
    by_cases hs : F.edge s
    · rw [courses_edge hs, courses_edge (h1.1 hs)]
    · rw [courses_step hs, courses_step fun h => hs (h1.2 h), ← h2]
      refine Meas.expect_congr fun a ha => ?_
      rw [ih _ (hn ▸ F.lower s hs a ha) a.2
        (fun u hu => h u (ReflTransGen.head ⟨hs, a.1, ha⟩ hu)) rfl]

/-- **The recursion can be cut.** Two models that agree in a set `A` of situations, and have the
same values in the situations into which `A` is left, have the same values in `A`.

* `S`: the situations (implicit)
* `A`: a property of situations (implicit)
* `hC`: `∀ (s : S), A s → ¬F.edge s → ∀ a ∈ (F.next s).support, ¬A a.2 → Births.longLow F p y a.2 =
  Births.longLow F' p y' a.2`
* `F`, `F'`, `y`, `y'`: the models and the present powerlessness in them (implicit)
* `p`: the numbers over time; `A`: the set (implicit)
* `hA`: they agree in `A`; `hC`: the values agree where `A` is left
* `s`, `hs`: a situation in `A`

The result is the equality of the values. -/
theorem longLow_cut {F F' : Flow S} (p : LongPar) {y y' : S → ℝ} {A : S → Prop}
    (hA : ∀ s, A s → (F.edge s ↔ F'.edge s) ∧ F.next s = F'.next s ∧ y s = y' s)
    (hC : ∀ s, A s → ¬ F.edge s → ∀ a ∈ (F.next s).support, ¬ A a.2 →
      longLow F p y a.2 = longLow F' p y' a.2) (s : S) (hs : A s) :
    longLow F p y s = longLow F' p y' s := by
  induction hn : F.rank s using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    obtain ⟨h1, h2, h3⟩ := hA s hs
    by_cases he : F.edge s
    · rw [longLow_edge he, longLow_edge (h1.1 he), h3]
    · rw [longLow_step he, longLow_step fun h => he (h1.2 h), ← h2, h3]
      refine Meas.expect_congr fun a ha => ?_
      have e : longLow F p y a.2 = longLow F' p y' a.2 := by
        by_cases hb : A a.2
        · exact ih _ (hn ▸ F.lower s he a ha) a.2 hb rfl
        · exact hC s hs he a ha hb
      rw [e]

/-! ### The numbers without `θ` -/

/-- the numbers of a metric without the exponent over chance.

* `p`: the numbers

The result is the parameters over time. -/
def Exps.long (p : Exps) : LongPar := ⟨p.ξ, p.η, p.κ, p.r, p.ξ_pos, p.η_pos, p.κ_pos, p.r_pos⟩

/-- for `θ = η` the order humans, time, chance is the metric of the published note.

* `h`: `p.θ = p.η`
* `p`: the numbers (implicit), `h`: `θ = η`

The result is the equality of the metrics. -/
theorem htc_eq_note {p : Exps} (h : p.θ = p.η) : humansTimeChance p = noteLong p.long := by
  have e : p = noteExps p.long := by
    cases p
    simp only at h
    subst h
    rfl
  exact congrArg humansTimeChance e

/-- one human's own long-term power by the recursion, for `θ = η`.

* `S`: the situations (implicit)
* `h`: `p.θ = p.η`
* `p`: the numbers (implicit), `h`: `θ = η`
* `F`, `x`, `s`: the model, the life and the situation

The result is `2^(−η own) = longLow`. -/
theorem low_own_flow {p : Exps} (h : p.θ = p.η) (F : Flow S) (x : S → ℝ) (s : S) :
    lowOf p.η (ownPower p (F.courses s) x) = longLow F p.long (fun u => lowOf p.η (x u)) s := by
  rw [longLow_eq_expect]
  refine Eq.trans ?_ (lowOf_chance_time h (courses_ok F s) x)
  rw [ownPower, h]

/-- one human's own long-term power without the logarithm.

* `S`: the situations (implicit)
* `hμ`: `μ.Ok`
* `p`: the numbers
* `μ`: the prospect (implicit), `hμ`: a probability law without negative times
* `x`: the life

The result is `2^(−θ own) = E (total 2^(−η x))^(θ/η)`. -/
theorem low_own (p : Exps) {μ : Prospect S} (hμ : μ.Ok) (x : S → ℝ) : lowOf p.θ (ownPower p μ x) =
    Meas.expect μ fun c => (c.total p.r p.κ fun s => lowOf p.η (x s)) ^ (p.θ / p.η) := by
  rw [ownPower, lowOf_overChance p.θ_pos.ne' hμ.prob]
  exact Meas.expect_congr fun c hc => lowOf_levelL_rpow _ _ (time_pos p x (hμ.timed c hc))

/-! ### A mean of order `q` and a common amount -/

/-- **A common amount does not pass through a mean of order `q ≠ 1`.**

* `h0`, `hq`, `hA`, `hB`: `0 < q`; `q ≠ 1`; `0 < A`; `0 < B`
* `hne`: `A ≠ B`
* `q`: the order (implicit), `h0`, `hq`: `0 < q`, `q ≠ 1`
* `A`, `B`: two outcomes (implicit), `hA`, `hB`, `hne`: positive and different

The result: for some `c > 0` the mean of order `q` of `c + A` and `c + B` is not `c` plus that of
`A` and `B`. -/
theorem shift_mean_ne {q A B : ℝ} (h0 : 0 < q) (hq : q ≠ 1) (hA : 0 < A) (hB : 0 < B)
    (hne : A ≠ B) : ∃ c, 0 < c ∧
      (c + A) ^ q + (c + B) ^ q ≠ 2 * (c + ((A ^ q + B ^ q) / 2) ^ (1 / q)) ^ q := by
  by_contra hcon
  push Not at hcon
  have hm : 0 < (A ^ q + B ^ q) / 2 := by positivity
  set t := ((A ^ q + B ^ q) / 2) ^ (1 / q) with ht
  have t0 : 0 < t := Real.rpow_pos_of_pos hm _
  have key : ∀ z ∈ Set.Ici (0 : ℝ),
      (1 + z * A) ^ q + (1 + z * B) ^ q - 2 * (1 + z * t) ^ q = 0 := by
    intro z hz
    rcases (show (0 : ℝ) ≤ z from hz).eq_or_lt with rfl | hz
    · simp only [zero_mul, add_zero, Real.one_rpow]
      norm_num
    · have e : ∀ a : ℝ, 0 < a → (1 + z * a) ^ q = z ^ q * (z⁻¹ + a) ^ q := fun a ha => by
        rw [← Real.mul_rpow hz.le (by positivity), mul_add, mul_inv_cancel₀ hz.ne']
      rw [e A hA, e B hB, e t t0, ← mul_add, hcon z⁻¹ (inv_pos.2 hz)]
      ring
  have d : ∀ a : ℝ, HasDerivAt (fun z : ℝ => (1 + z * a) ^ q) (a * q) 0 := fun a => by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1).rpow_const (p := q)
      (Or.inl (by simp))
    simpa using this
  have d1 := (((d A).add (d B)).sub ((d t).const_mul 2)).hasDerivWithinAt (s := Set.Ici 0)
  have d2 : HasDerivWithinAt (fun _ : ℝ => (0 : ℝ)) 0 (Set.Ici 0) 0 := hasDerivWithinAt_const _ _ _
  have d3 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (d1.congr_of_mem
    (fun z hz => (key z hz).symm) Set.self_mem_Ici) d2
  have et : t = (A + B) / 2 := by
    have : q * (A + B - 2 * t) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h <;> linarith
  refine pow_mean_ne h0 hq hA hB hne ?_
  rw [← et, ht, ← Real.rpow_mul hm.le, one_div_mul_cancel h0.ne', Real.rpow_one]
  ring

/-! ### The model of the counterexamples -/

/-- the situations of `coinFlow`. -/
inductive Spot : Type
  /-- the first situation -/
  | start
  /-- the second one -/
  | mid
  /-- the one after the coin has fallen

  * `b`: one of two cases -/
  | fin (b : Bool)

/-- **The model of the counterexamples**: the first situation lasts for the time `d`; the second one
lasts for ever, or a fair coin is thrown at once and what follows lasts for ever.

* `hd`: `0 ≤ d`
* `d`: the time, `hd`: not negative
* `split`: is there a coin?

The result is a course of events with chance. -/
noncomputable def coinFlow (d : ℝ) (hd : 0 ≤ d) (split : Bool) : Flow Spot where
  next
    | .start => Meas.pure (d, .mid)
    | .mid => mixLaw (1 / 2) (Meas.pure (0, .fin true)) (Meas.pure (0, .fin false))
    | .fin _ => 0
  edge
    | .start => False
    | .mid => split = false
    | .fin _ => True
  rank
    | .start => 2
    | .mid => 1
    | .fin _ => 0
  prob
    | .start, _ => Meas.isProb_pure (K := ℝ) _
    | .mid, _ => isProb_mix (Meas.isProb_pure (K := ℝ) _) (Meas.isProb_pure (K := ℝ) _)
        (by norm_num) (by norm_num)
    | .fin _, h => absurd trivial h
  wait_nonneg
    | .start, _, a, ha => by rw [eq_of_mem_support_pure ha]; exact hd
    | .mid, _, a, ha => by
      classical
      rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h <;>
        rw [eq_of_mem_support_pure (Finsupp.support_smul h)]
    | .fin _, h, _, _ => absurd trivial h
  lower
    | .start, _, a, ha => by rw [eq_of_mem_support_pure ha]; exact Nat.one_lt_two
    | .mid, _, a, ha => by
      classical
      rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h <;>
        rw [eq_of_mem_support_pure (Finsupp.support_smul h)] <;> exact Nat.zero_lt_one
    | .fin _, h, _, _ => absurd trivial h

variable {d : ℝ} (hd : 0 ≤ d)

/-- the prospect of the first situation of `coinFlow`.

* `σ`: one of two cases
* `d`, `hd`: the time (implicit), not negative; `σ`: is there a coin?

The result: the first stay, and then the prospect of the second situation. -/
theorem coin_start (σ : Bool) : (coinFlow d hd σ).courses .start =
    Meas.map (Course.move d .start) ((coinFlow d hd σ).courses .mid) := by
  rw [courses_step (show ¬ (coinFlow d hd σ).edge .start from fun h => h)]
  exact Meas.pure_bind _ _

/-- the prospect of the second situation without a coin.

* `d`, `hd`: the time (implicit), not negative

The result: it lasts for ever. -/
theorem coin_mid_sure : (coinFlow d hd false).courses .mid = Meas.pure (.stay .mid) :=
  courses_edge (F := coinFlow d hd false) rfl

/-- the image of a sure outcome.

* `Ω`, `Y`: the outcomes, finitely many; the waypoints, finitely many (implicit)
* `f`, `a`: the function and the outcome

The result is the sure image. -/
theorem map_sure {Ω Y : Type} (f : Ω → Y) (a : Ω) :
    Meas.map f (Meas.pure a : Meas ℝ Ω) = Meas.pure (f a) := Finsupp.mapDomain_single

/-- the prospect of the second situation with a coin.

* `d`, `hd`: the time (implicit), not negative

The result: no time there, and then one of the two last situations for ever. -/
theorem coin_mid : (coinFlow d hd true).courses .mid = mixLaw (1 / 2)
    (Meas.pure (.move 0 .mid (.stay (.fin true))))
    (Meas.pure (.move 0 .mid (.stay (.fin false)))) := by
  have e : (coinFlow d hd true).next .mid = mixLaw (1 / 2) (Meas.pure ((0 : ℝ), Spot.fin true))
      (Meas.pure ((0 : ℝ), Spot.fin false)) := rfl
  have k : ∀ b, (coinFlow d hd true).courses (.fin b) = Meas.pure (.stay (.fin b)) := fun b =>
    courses_edge (F := coinFlow d hd true) (u := .fin b) trivial
  rw [courses_step (show ¬ (coinFlow d hd true).edge .mid from fun h => Bool.noConfusion h), e,
    Meas.bind_eq_expect, mixLaw, Meas.expect_add, Meas.expect_smul, Meas.expect_smul,
    Meas.expect_pure, Meas.expect_pure, k, k, map_sure, map_sure, mixLaw]

/-- totals in `coinFlow`, for a first stay with the weight one half.

* `d`: a number (implicit)
* `b`: one of two cases
* `e`: `expFactor r d = 1 / 2`
* `r`, `κ`: the rate and the unit (implicit); `d`: the time (implicit), `e`: its discount factor
* `y`: a number for each situation; `b`: how the coin fell

The result is the four totals. -/
theorem coin_totals {r κ : ℝ} (e : expFactor r d = 1 / 2) (y : Spot → ℝ) (b : Bool) :
    (Course.move d .start (.stay .mid)).total r κ y = κ / 2 * (y .start + y .mid) ∧
    (Course.move d .start (.move 0 .mid (.stay (.fin b)))).total r κ y =
      κ / 2 * (y .start + y (.fin b)) ∧
    (Course.stay Spot.mid).total r κ y = κ * y .mid ∧
    (Course.move 0 .mid (.stay (.fin b))).total r κ y = κ * y (.fin b) := by
  have e0 : expFactor r 0 = 1 := by rw [expFactor, mul_zero, neg_zero, Real.exp_zero]
  exact ⟨by simp only [Course.total, e]; ring, by simp only [Course.total, e, e0]; ring, rfl,
    by simp only [Course.total, e0]; ring⟩

end Pool

end SafeAgents
