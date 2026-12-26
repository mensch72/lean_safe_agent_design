import Trial.GoalFree.VersionsBetterOneSure

/-!
# The better of two situations: what one plan is worth

A metric takes a seen lot as the mean, in bits. Then each plan has a worth, `lawValue`: `b` times
the relative entropy of its law to the volumes, less `ρ` times its mean delay. The two numbers are
those that say what one sure outcome is worth (`SureValues`).

* `SureValues.lawValue_le`: A situation is worth at least what any of its plans is worth. This needs
  no axiom on choices.
* `SureValues.one_plan`: With one plan only, it is worth just this, if a choice between two
  situations is worth as much as the better one.
-/

namespace SafeAgents.GoalFree

open Pool

variable {X : Situation → ℝ} {b ρ : ℝ} {Ω : Type} [Fintype Ω]

/-! ### The outcomes that a plan reaches -/

/-- **the worth of a law**: how far it stands out against the volumes, less the price of its delay.

* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (implicit)
* `b`, `ρ`: what a volume and a delay cost
* `p`: the law
* `v`, `d`: the volumes and the delays

The result is `b ∑ p log₂ (p / v) - ρ ∑ p d`. -/
noncomputable def lawValue (b ρ : ℝ) (p v d : Ω → ℝ) : ℝ :=
  b * relEnt p v - ρ * ∑ y, p y * d y

open Classical in
/-- **only the outcomes that a law reaches**, with this one plan.

* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (implicit)
* `p`: the law
* `v`, `d`: the volumes and the delays

The result is a situation. -/
noncomputable def reachedPart (p v d : Ω → ℝ) : Situation where
  Out := {y // 0 < p y}
  menu := Menu.single fun y => p y.1
  vol := fun y => v y.1
  delay := fun y => d y.1

open Classical in
/-- sums over the outcomes that a law reaches.

* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (implicit)
* `p`: the law (implicit)
* `hp`: it is not negative
* `f`: the terms
* `hf`: they are 0 where the law is 0

The result is that the sum over these outcomes is the whole sum. -/
theorem sum_reached {p : Ω → ℝ} (hp : ∀ y, 0 ≤ p y) (f : Ω → ℝ) (hf : ∀ y, p y = 0 → f y = 0) :
    ∑ y : {y // 0 < p y}, f y.1 = ∑ y, f y := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun y => 0 < p y) f]
  refine (add_eq_left.2 (Finset.sum_eq_zero fun y _ => hf _ ?_)).symm
  exact le_antisymm (not_lt.1 y.2) (hp _)

/-- its laws hold.

* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (implicit)
* `p`, `v`, `d`: the law, the volumes and the delays (implicit)
* `hp`, `hv`, `hd`: the chances are a law, the volumes are positive, no delay is negative

The result is `Situation.Ok`. -/
theorem ok_reachedPart {p v d : Ω → ℝ} (hp : IsLaw p) (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y) :
    (reachedPart p v d).Ok := by
  classical
  refine ⟨Menu.ok_single (fun y => hp.1 _) ?_, fun y => hv _, fun y => hd _⟩
  exact (sum_reached hp.1 p fun _ h => h).trans hp.2

/-- **one plan that reaches every outcome is a seen lot of sure outcomes.**

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (implicit)
* `p`, `v`, `d`: the law, the volumes and the delays (implicit)
* `hp`, `hv`, `hd`: the chances are a law, the volumes are positive, no delay is negative

The result is the worth of the part that the plan reaches. -/
theorem SureValues.reachedPart_eq (h : SureValues X b ρ) {p v d : Ω → ℝ} (hp : IsLaw p)
    (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y) : X (reachedPart p v d) = lawValue b ρ p v d := by
  classical
  have ok : ∀ y : {y // 0 < p y}, (GoalFree.sure (v y.1 / p y.1) (d y.1)).Ok := fun y =>
    ok_sure (div_pos (hv _) y.2) (hd _)
  have s1 : ∑ y : {y // 0 < p y}, p y.1 = 1 := (sum_reached hp.1 p fun _ h => h).trans hp.2
  have e : X (reachedPart p v d) = X (lot (fun y : {y // 0 < p y} => p y.1)
      fun y => GoalFree.sure (v y.1 / p y.1) (d y.1)) :=
    eq_of_relabel h.shared (ok_lot (fun y => y.2) s1 ok) (ok_reachedPart hp hv hd)
      (Equiv.sigmaUnique {y // 0 < p y} fun _ => Unit)
      (fun y => (mul_div_cancel₀ _ y.1.2.ne').symm) (fun _ => rfl)
      (fun _ => ⟨fun _ => (), fun y => (mul_one (p y.1.1)).symm⟩)
      fun _ => ⟨(), fun y => mul_one (p y.1.1)⟩
  rw [e, h.bits _ _ _ (fun y => y.2) s1 ok]
  have t : ∀ y : {y // 0 < p y}, p y.1 * X (GoalFree.sure (v y.1 / p y.1) (d y.1))
      = b * (p y.1 * Real.logb 2 (p y.1 / v y.1)) - ρ * (p y.1 * d y.1) := fun y => by
    rw [h.sure (div_pos (hv _) y.2) (hd _), Real.logb_div (hv _).ne' y.2.ne',
      Real.logb_div y.2.ne' (hv _).ne']
    ring
  rw [Finset.sum_congr rfl fun y _ => t y, sum_reached hp.1
    (fun y => b * (p y * Real.logb 2 (p y / v y)) - ρ * (p y * d y)) fun y hy => by rw [hy]; ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rfl

/-! ### One plan -/

/-- an upper bound that holds up to a rare case holds.

* `a`, `c`, `m`: the number, its bound and the value in the rare case (implicit)
* `h`: the bound, for every chance `ε` of the rare case

The result is the bound. -/
theorem le_of_mixes {a c m : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε < 1 → a ≤ (1 - ε) * c + ε * m) :
    a ≤ c := by
  have h1 : Continuous fun ε : ℝ => (1 - ε) * c + ε * m := by fun_prop
  have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h2
  exact ge_of_tendsto h2 (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
    fun ε hε => h ε hε.1 hε.2)

/-- a lower bound that holds up to a rare case holds, also if the value in the rare case falls like
the logarithm of its chance.

* `a`, `c`, `m`, `k`: the number, its bound, and two numbers for the rare case (implicit)
* `h`: the bound, for every chance `ε` of the rare case

The result is the bound. -/
theorem ge_of_mixes {a c m k : ℝ} (h : ∀ ε : ℝ, 0 < ε → ε < 1 →
    (1 - ε) * c + ε * m + k * (ε * Real.log ε) ≤ a) : c ≤ a := by
  have h1 : Continuous fun ε : ℝ => (1 - ε) * c + ε * m + k * (ε * Real.log ε) := by
    have := Real.continuous_mul_log
    fun_prop
  have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [sub_zero, one_mul, zero_mul, add_zero, mul_zero] at h2
  exact le_of_tendsto h2 (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one)
    fun ε hε => h ε hε.1 hε.2)

open Classical in
/-- what the outcomes that a law reaches bring to one outcome.

* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (implicit)
* `p`: the law (implicit)
* `g`: what each outcome brings
* `z`: an outcome

The result is `g z` if the law reaches `z`, and 0 otherwise. -/
theorem sum_reached_at {p : Ω → ℝ} (g : Ω → ℝ) (z : Ω) :
    ∑ y : {y // 0 < p y}, g y.1 * mergeBy (fun y : {y // 0 < p y} => y.1) y z
      = if 0 < p z then g z else 0 := by
  split_ifs with hz
  · rw [Finset.sum_eq_single (⟨z, hz⟩ : {y // 0 < p y})]
    · simp [mergeBy]
    · intro y _ hy
      have : y.1 ≠ z := fun e => hy (Subtype.ext e)
      simp [mergeBy, this]
    · simp
  · refine Finset.sum_eq_zero fun y _ => ?_
    have : y.1 ≠ z := fun e => hz (e ▸ y.2)
    simp [mergeBy, this]

/-- **one plan is worth at most the worth of its law**, also if there are outcomes that it does not
reach.

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `hb`: the better of two situations counts
* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (implicit)
* `p`, `v`, `d`: the law, the volumes and the delays (implicit)
* `hp`, `hv`, `hd`: the chances are a law, the volumes are positive, no delay is negative

The result is the inequality. -/
theorem SureValues.one_plan_le (h : SureValues X b ρ) (hb : AxiomBetterOne X) {p v d : Ω → ℝ}
    (hp : IsLaw p) (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y) :
    X ⟨Ω, Menu.single p, v, d⟩ ≤ lawValue b ρ p v d := by
  classical
  refine le_of_mixes (m := ∑ y, |b * Real.logb 2 (v y)|) fun ε e0 e1 => ?_
  obtain ⟨u, hu⟩ : ∃ u : Ω → ℝ, ∀ y, u y = if 0 < p y then v y else v y / ε := ⟨_, fun _ => rfl⟩
  have u1 : ∀ y, v y ≤ u y := fun y => by
    rw [hu]
    split_ifs
    exacts [le_rfl, (le_div_iff₀ e0).2 (mul_le_of_le_one_right (hv y).le e1.le)]
  have u0 : ∀ y, 0 < u y := fun y => (hv y).trans_le (u1 y)
  have okM := Menu.ok_single hp.1 hp.2
  have okE : (⟨Ω, Menu.single p, u, d⟩ : Situation).Ok := ⟨okM, u0, hd⟩
  have okR := ok_reachedPart hp hv hd
  have c0 : 0 < 1 - ε := sub_pos.2 e1
  have c1 : 1 - ε < 1 := sub_lt_self 1 e0
  have two : ∀ (g g' : Ω → ℝ) z, ∑ x : {y // 0 < p y} ⊕ Ω, Sum.elim (fun y => g y.1) g' x
      * mergeBy (Sum.elim (fun y : {y // 0 < p y} => y.1) id) x z
        = (if 0 < p z then g z else 0) + g' z := fun g g' z =>
    (Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (sum_reached_at g z)
      (sum_mergeBy (Equiv.refl Ω) g' z))
  have le1 : X ⟨Ω, Menu.single p, v, d⟩
      ≤ X ((reachedPart p v d).either (1 - ε) ⟨Ω, Menu.single p, u, d⟩) := by
    refine le_of_merge h.shared (ok_either okR okE c0 c1) ⟨okM, hv, hd⟩
      (Sum.elim (fun y : {y // 0 < p y} => y.1) id) (fun z => ?_)
      (by rintro (y | y) <;> exact le_rfl) fun _ => ⟨((), ()), fun z => ?_⟩
    · refine Eq.trans ?_ (two (fun y => (1 - ε) * v y) (fun y => (1 - (1 - ε)) * u y) z).symm
      show v z = _
      rw [hu, sub_sub_cancel]
      split_ifs
      · ring
      · rw [mul_div_cancel₀ _ e0.ne', zero_add]
    · refine Eq.trans ?_ (two (fun y => (1 - ε) * p y) (fun y => (1 - (1 - ε)) * p y) z).symm
      show p z = _
      split_ifs with hz
      · ring
      · rw [le_antisymm (not_lt.1 hz) (hp.1 z)]
        ring
  rw [h.either_eq okR okE c0 c1, sub_sub_cancel, h.reachedPart_eq hp hv hd] at le1
  refine le1.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ e0.le) _)
  refine le_of_outcomes h.shared hb okE fun y => ?_
  show X (GoalFree.sure (u y) (d y)) ≤ _
  rw [h.sure (u0 y) (hd y)]
  have l1 := mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two (hv y) (u1 y)) h.vol
  have l2 := neg_abs_le (b * Real.logb 2 (v y))
  have l3 := Finset.single_le_sum (f := fun y => |b * Real.logb 2 (v y)|)
    (fun y _ => abs_nonneg _) (Finset.mem_univ y)
  have l4 := mul_nonneg h.rate (hd y)
  linarith

/-- **a situation is worth at least what any of its plans is worth.** This needs no axiom on
choices.

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `S`: the situation (implicit)
* `hS`: its laws hold
* `i`: a plan

The result is the inequality. -/
theorem SureValues.lawValue_le (h : SureValues X b ρ) {S : Situation} (hS : S.Ok)
    (i : S.menu.Opt) : lawValue b ρ (S.menu.law i) S.vol S.delay ≤ X S := by
  classical
  have := nonempty_out hS.menu
  obtain ⟨p, hpe⟩ : ∃ p, S.menu.law i = p := ⟨_, rfl⟩
  have hp : IsLaw p := hpe ▸ hS.menu i
  rw [hpe]
  have V0 : 0 < ∑ y, S.vol y := Finset.sum_pos (fun y _ => hS.vol y) Finset.univ_nonempty
  have D0 : 0 ≤ ∑ y, S.delay y := Finset.sum_nonneg fun y _ => hS.delay y
  refine ge_of_mixes (m := -(b * Real.logb 2 (∑ y, S.vol y)) - ρ * ∑ y, S.delay y)
    (k := b / Real.log 2) fun ε e0 e1 => ?_
  have c0 : 0 < 1 - ε := sub_pos.2 e1
  have c1 : 1 - ε < 1 := sub_lt_self 1 e0
  obtain ⟨w, hw⟩ : ∃ w : S.Out → ℝ, ∀ y, w y = if 0 < p y then ε else 1 := ⟨_, fun _ => rfl⟩
  have w0 : ∀ y, 0 < w y := fun y => by
    rw [hw]
    split_ifs
    exacts [e0, one_pos]
  have w1 : ∀ y, w y ≤ 1 := fun y => by
    rw [hw]
    split_ifs
    exacts [e1.le, le_rfl]
  have R0 : 0 < ∑ y, S.vol y * w y :=
    Finset.sum_pos (fun y _ => mul_pos (hS.vol y) (w0 y)) Finset.univ_nonempty
  have R1 : ∑ y, S.vol y * w y ≤ ∑ y, S.vol y := Finset.sum_le_sum fun y _ =>
    mul_le_of_le_one_right (hS.vol y).le (w1 y)
  have a0 : 0 < (∑ y, S.vol y * w y) / ε := div_pos R0 e0
  have okR := ok_reachedPart hp hS.vol hS.delay
  have okA := ok_sure a0 D0
  have at1 : ∀ (g : S.Out → ℝ) (z : {y // 0 < p y}),
      ∑ y, g y * (if y = z.1 then 1 - ε else 0) = (1 - ε) * g z.1 := fun g z => by
    simp [mul_comm]
  have le1 : X ((reachedPart p S.vol S.delay).either (1 - ε)
      (GoalFree.sure ((∑ y, S.vol y * w y) / ε) (∑ y, S.delay y))) ≤ X S := by
    refine le_of_simulated h.shared hS (ok_either okR okA c0 c1)
      (fun y => Sum.elim (fun z : {y // 0 < p y} => if y = z.1 then 1 - ε else 0) fun _ => w y)
      ⟨fun y z => ?_, fun y => ?_⟩ (fun z => ?_) (fun y z hz => ?_) fun _ => ⟨i, fun z => ?_⟩
    · rcases z with z | _
      · show 0 ≤ if y = z.1 then 1 - ε else 0
        split_ifs
        exacts [c0.le, le_rfl]
      · exact (w0 y).le
    · refine (Fintype.sum_sum_type _).trans ?_
      show ∑ z : {y // 0 < p y}, (if y = z.1 then 1 - ε else 0) + ∑ _ : Unit, w y = 1
      have e : ∑ z : {y // 0 < p y}, (if y = z.1 then 1 - ε else 0)
          = if 0 < p y then 1 - ε else 0 := by
        refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_)
          (sum_reached_at (p := p) (fun _ => 1 - ε) y)
        by_cases hz : z.1 = y
        · simp [mergeBy, hz]
        · simp [mergeBy, hz, Ne.symm hz]
      rw [e, Fintype.sum_unique, hw]
      split_ifs <;> ring
    · rcases z with z | _
      · exact (at1 S.vol z).symm
      · show (1 - (1 - ε)) * ((∑ y, S.vol y * w y) / ε) = ∑ y, S.vol y * w y
        rw [sub_sub_cancel, mul_div_cancel₀ _ e0.ne']
    · rcases z with z | _
      · have hz' : (if y = z.1 then 1 - ε else 0) ≠ 0 := hz
        have : y = z.1 := by
          by_contra hc
          exact hz' (ite_eq_right hc)
        exact this ▸ le_rfl
      · exact Finset.single_le_sum (fun y _ => hS.delay y) (Finset.mem_univ y)
    · rw [hpe]
      rcases z with z | _
      · exact (at1 p z).symm
      · show (1 - (1 - ε)) * 1 = ∑ y, p y * w y
        have e : ∀ y, p y * w y = p y * ε := fun y => by
          rw [hw]
          split_ifs with hy
          · rfl
          · rw [le_antisymm (not_lt.1 hy) (hp.1 y), zero_mul, zero_mul]
        rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.sum_mul, hp.2]
        ring
  rw [h.either_eq okR okA c0 c1, sub_sub_cancel, h.reachedPart_eq hp hS.vol hS.delay,
    h.sure a0 D0, Real.logb_div R0.ne' e0.ne'] at le1
  refine le_trans ?_ le1
  have l1 := mul_le_mul_of_nonneg_left (Real.logb_le_logb_of_le one_lt_two R0 R1) h.vol
  have l2 := mul_le_mul_of_nonneg_left l1 e0.le
  have l3 : b / Real.log 2 * (ε * Real.log ε) = ε * (b * Real.logb 2 ε) := by
    rw [Real.logb]
    ring
  rw [l3]
  linarith

/-- **with one plan only, a situation is worth what the law of the plan is worth.**

* `X`, `b`, `ρ`: the metric and its numbers (implicit)
* `h`: `SureValues` holds for them
* `hb`: the better of two situations counts
* `Ω`, `[Fintype Ω]`: the outcomes, finitely many (implicit)
* `p`, `v`, `d`: the law, the volumes and the delays (implicit)
* `hp`, `hv`, `hd`: the chances are a law, the volumes are positive, no delay is negative

The result is the equation. -/
theorem SureValues.one_plan (h : SureValues X b ρ) (hb : AxiomBetterOne X) {p v d : Ω → ℝ}
    (hp : IsLaw p) (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y) :
    X ⟨Ω, Menu.single p, v, d⟩ = lawValue b ρ p v d :=
  le_antisymm (h.one_plan_le hb hp hv hd)
    (h.lawValue_le (S := ⟨Ω, Menu.single p, v, d⟩) ⟨Menu.ok_single hp.1 hp.2, hv, hd⟩ ())

end SafeAgents.GoalFree
