import Trial.Power.WholeCountIff

/-!
# Trial: for each axiom of the count, a count that meets all the others

The examples for the independence of the twelve axioms of `CountAxioms`; the theorem is
`countAxioms_independent` in `Trial/Power/WholeCountIndep.lean`.

`exceptCount p₀ a` is a count on hierarchies that meets every axiom of the list except `a`:

| Axiom left out | The count |
|---|---|
| `edge` | the note's count with 1 for every given count at the edge |
| `theEnd` | `V = 2 + ∑ κ V(s′)`: another unit |
| `handOver` | the note's count where no hand-over is due, 0 at a hand-over |
| `sameData` | the note's count with `ζ = 1 + ω_h`: the exponent reads the weight of the human |
| `separate` | `1 + (V − 1)²` for the note's count `V` with `ζ = 1` |
| `flat` | `V = 1 + ∑ κ √V(s′)` |
| `longer` | the note's count with a negative discount rate: a longer wait counts more |
| `someWait` | `V = 1 + ∑ μ({0}) V(s′)`: only what comes at once counts |
| `exchange` | `V = 1 + ∑ v^(−1) q ∫ e^(−d) dμ V(s′)`, `q` the mass of `μ`: the mean over the wait |
| `likelier` | `V = 1 + ∑ v V(s′)`: how likely a goal is does not matter |
| `unit` | `V = 1 + ∑ κ (V(s′) + 1)`, which is `1 + 2 (V − 1)` for the note's count `V` |
| `split` | `V = 1 + ∑ v κ V(s′)` with `ζ = 1`: how much a volume matters is free |

(`κ = ∫ e^(−ω d) dμ`, with `ω = 0` unless a rate is named; the volume does not count for `ζ = 1`.)

In each of them a waypoint of volume 1 that is reached at once with the probability `c`, with the
count `x` after it, adds `c^ζ g(x)` with `ζ ≥ 0` and `g` strictly increasing (`exceptData_gate`, in
the same file as the theorem). So the examples can be combined with axioms that speak of such a
gate.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeCount

variable {H A Ar : Type}

/-- **The function of the data of the count that meets every axiom except `a`.**

* `w`: the weight of the human, read only in the example for `sameData`
* the argument after it: the axiom `a`

The result is a function of the waypoints. -/
noncomputable def exceptData (w : ℝ) : CountAxiom → Multiset WayDatum → ℝ
  | .edge => famCount id id 0 0 (capRead 1 0)
  | .theEnd => famCount (fun y => y + 1) id 0 0 (capRead 1 0)
  | .handOver => famCount id id 0 0 (capRead 1 0)
  | .sameData => famCount id id (-w) (-w) (capRead (1 + w) 0)
  | .separate => famCount (fun y => 1 + (y - 1) ^ 2) (fun x => 1 + √(x - 1)) 0 0 (capRead 1 0)
  | .flat => famCount id Real.sqrt 0 0 (capRead 1 0)
  | .longer => famCount id id 0 0 (capRead 1 (-1))
  | .someWait => famCount id id 0 0 fun μ => μ 0
  | .exchange => famCount id id (-1) (-1) fun μ => Meas.mass μ * Meas.expect μ (expFactor 1)
  | .likelier => famCount id id 1 1 fun _ => 1
  | .unit => famCount id (fun x => x + 1) 0 0 (capRead 1 0)
  | .split => famCount id id 1 1 (capRead 1 0)

/-- **The count that meets every axiom except `a`.**

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `p₀`: the yardstick
* `a`: the axiom

The result is a count on hierarchies: `exceptData` of the waypoints; for `edge` with 1 in place of
the given counts at the edge, for `handOver` with 0 where a hand-over is due. -/
noncomputable def exceptCount (p₀ : ℝ) (a : CountAxiom) : HierCount ℝ ℝ H A Ar :=
  match a with
  | .edge => fun ι St Hy _ => localCount p₀ (exceptData 1 .edge) ι St Hy fun _ _ => 1
  | .handOver => fun ι St Hy Vbar h s =>
      if (Hy.hand s).isSome then 0 else localCount p₀ (exceptData 1 .handOver) ι St Hy Vbar h s
  | a => fun ι St Hy Vbar h => localCount p₀ (exceptData (Hy.humans h) a) ι St Hy Vbar h

/-- **An example in the family**: a member that is a count, meets the conditions of all axioms but
`a`, and fails `a` on the data.

* `A`: the humans' actions
* `a`: the axiom
* `f`, `g`, `β`, `α`, `B`: as in `famCount`

The result is a proposition, the conjunction of the fields. -/
structure FamExcept (A : Type) (a : CountAxiom) (f g : ℝ → ℝ) (β α : ℝ) (B : Meas ℝ ℝ → ℝ) :
    Prop where
  /-- the member is a count that is at least 1 -/
  base : FamBase f g B
  /-- the conditions of the other axioms hold -/
  cond : ∀ b, b ≠ a → FamCond f g β α B b
  /-- the axiom fails, on data that every weight of the actions admits -/
  fails : ¬ a.OnData (famCount f g β α B) (WayDatum.Fits fun _ : A => 1)

namespace WholeCount

/-- the note's reading of the laws with `ζ = 1` and no discount meets every condition.

* `b`: the axiom

The result is `FamCond` for `b`. -/
theorem famCond_plain (b : CountAxiom) : FamCond id id 0 0 (capRead 1 0) b := by
  have h := famCond_note (ζ := 1) (ω := 0) one_pos b fun _ => le_rfl
  rwa [sub_self] at h

/-- **Another scale**: the conditions of the axioms for the reading `capRead 1 0`, with other
functions `f` and `g`.

* `f`, `g`: as in `famCount` (implicit)
* `b`: the axiom (implicit)
* `h1`, `h2`, `h3`, `h4`: the conditions on `f` and `g`, each for the axiom that needs it

The result is `FamCond` for `b`. -/
theorem famCond_scale {f g : ℝ → ℝ} {b : CountAxiom} (h1 : b = .theEnd → f 1 = 1)
    (h2 : b = .separate → ∃ c, ∀ y, f y = y + c)
    (h3 : b = .flat → ∀ y, 1 ≤ y → g (f y) = g (f 1) + (y - 1))
    (h4 : b = .unit → f (1 + g (f 1)) = 2 * f 1) : FamCond f g 0 0 (capRead 1 0) b := by
  have h := famCond_plain b
  cases b with
  | theEnd => exact h1 rfl
  | separate => exact h2 rfl
  | flat => exact ⟨h3 rfl, h.2⟩
  | unit => exact ⟨h.1, h4 rfl⟩
  | _ => exact h

/-- **Another reading of the laws**: the conditions of the axioms with `f = g = id`.

* `h6`: `b = CountAxiom.unit → B (Meas.pure 0) = 1`
* `h1`: `b = CountAxiom.flat → ∀ (μ ν : Meas ℝ ℝ), IsWaitLaw μ → IsWaitLaw ν → B (waitConv μ ν) = B
  μ * B ν`
* `h2`: `b = CountAxiom.longer → WholeCount.FamCond id id α α B CountAxiom.longer`
* `h3`: `b = CountAxiom.someWait → WholeCount.FamCond id id α α B CountAxiom.someWait`
* `h4`: `b = CountAxiom.exchange → WholeCount.FamCond id id α α B CountAxiom.exchange`
* `h5`: `b = CountAxiom.likelier → WholeCount.FamCond id id α α B CountAxiom.likelier`
* `h7`: `b = CountAxiom.split → WholeCount.FamCond id id α α B CountAxiom.split`
* `α`, `B`: as in `famCount` (implicit)
* `b`: the axiom (implicit)
* `h1` to `h7`: the conditions on `B`, each for the axiom that needs it

The result is `FamCond` for `b`. -/
theorem famCond_reading {α : ℝ} {B : Meas ℝ ℝ → ℝ} {b : CountAxiom}
    (h1 : b = .flat → ∀ μ ν, IsWaitLaw μ → IsWaitLaw ν → B (waitConv μ ν) = B μ * B ν)
    (h2 : b = .longer → FamCond id id α α B .longer)
    (h3 : b = .someWait → FamCond id id α α B .someWait)
    (h4 : b = .exchange → FamCond id id α α B .exchange)
    (h5 : b = .likelier → FamCond id id α α B .likelier)
    (h6 : b = .unit → B (Meas.pure 0) = 1) (h7 : b = .split → FamCond id id α α B .split) :
    FamCond id id α α B b := by
  cases b with
  | edge => trivial
  | handOver => trivial
  | theEnd => rfl
  | sameData => rfl
  | separate => exact ⟨0, fun y => (add_zero y).symm⟩
  | flat => exact ⟨fun y _ => (add_sub_cancel (1 : ℝ) y).symm, h1 rfl⟩
  | longer => exact h2 rfl
  | someWait => exact h3 rfl
  | exchange => exact h4 rfl
  | likelier => exact h5 rfl
  | unit => exact ⟨h6 rfl, by show (1 : ℝ) + 1 = 2 * 1; norm_num⟩
  | split => exact h7 rfl

/-- the note's reading of a landing at once, for `ζ = 1` and no discount.

* `c`: the probability

The result is `capRead 1 0 (c • Meas.pure 0) = c`. -/
theorem capRead_one_now (c : ℝ) : capRead 1 0 (c • Meas.pure 0) = c := by
  rw [capRead_sure, expFactor_zero, mul_one, Real.rpow_one]

/-- the empty list has no waypoint.

* `e`: data about a waypoint
* `P`: a property (implicit)

The result is that every waypoint of the empty list has it. -/
theorem forall_none {P : WayDatum → Prop} : ∀ e ∈ (0 : Multiset WayDatum), P e :=
  fun e he => absurd he (Multiset.notMem_zero e)

/-- a waypoint of volume 1 that is reached at once for sure, at which the play ends.

* `A`: the humans' actions

The result is that it fits the weights 1. -/
theorem now_one_fits (A : Type) : (nowDatum 1 1 1).Fits fun _ : A => 1 :=
  nowDatum_fits one_pos zero_le_one le_rfl le_rfl

/-! ### The examples in the family -/

/-- `theEnd`: `V = 2 + ∑ κ V(s′)`.

* `A`: the humans' actions

The result is `FamExcept`. -/
theorem except_theEnd (A : Type) :
    FamExcept A .theEnd (fun y => y + 1) id 0 0 (capRead 1 0) := by
  refine ⟨⟨fun x y _ h => by simpa using h, by norm_num, (famBase_note 1 0).g_pos,
    (famBase_note 1 0).B_nonneg⟩, fun b hb => famCond_scale (fun h => absurd h hb)
      (fun _ => ⟨1, fun _ => rfl⟩) (fun _ y _ => by simp only [id]; ring)
      fun _ => by simp only [id]; norm_num, fun h => ?_⟩
  have h' : famCount (fun y => y + 1) id 0 0 (capRead 1 0) 0 = 1 := h
  simp [famCount] at h'

/-- `separate`: `1 + (V − 1)²` for the note's count `V`.

* `A`: the humans' actions

The result is `FamExcept`. -/
theorem except_separate (A : Type) : FamExcept A .separate (fun y => 1 + (y - 1) ^ 2)
    (fun x => 1 + √(x - 1)) 0 0 (capRead 1 0) := by
  have hg : ∀ y : ℝ, 1 ≤ y → 1 + √(1 + (y - 1) ^ 2 - 1) = y := fun y hy => by
    rw [add_sub_cancel_left, Real.sqrt_sq (by linarith), add_sub_cancel]
  refine ⟨⟨fun x y hx h => by
      show 1 + (x - 1) ^ 2 < 1 + (y - 1) ^ 2
      nlinarith, by norm_num, fun x _ => by
        show 0 < 1 + √(x - 1)
        positivity, (famBase_note 1 0).B_nonneg⟩, fun b hb =>
      famCond_scale (fun _ => by norm_num) (fun h => absurd h hb)
        (fun _ y hy => by simp only [hg y hy, hg 1 le_rfl]; ring) fun _ => by
          simp only [hg 1 le_rfl]; norm_num, fun h => ?_⟩
  have hu := now_one_fits A
  have h' := h (nowDatum 1 1 1) {nowDatum 1 1 1} 0 hu (by simpa using hu) forall_none
  simp only [famCount, nowDatum, Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero, capRead_one_now,
    Real.one_rpow, sub_self, Real.sqrt_zero] at h'
  norm_num at h'

/-- `flat`: `V = 1 + ∑ κ √V(s′)`.

* `A`: the humans' actions

The result is `FamExcept`. -/
theorem except_flat (A : Type) : FamExcept A .flat id Real.sqrt 0 0 (capRead 1 0) := by
  refine ⟨⟨fun _ _ _ h => h, le_rfl, fun x hx => Real.sqrt_pos.2 (by linarith),
    (famBase_note 1 0).B_nonneg⟩, fun b hb => famCond_scale (fun _ => rfl)
      (fun _ => ⟨0, fun y => (add_zero y).symm⟩) (fun h => absurd h hb)
      fun _ => by simp only [id, Real.sqrt_one]; norm_num, fun h => ?_⟩
  have hu := now_one_fits A
  have e0 : famCount id Real.sqrt 0 0 (capRead 1 0) 0 = 1 := by simp [famCount]
  have e1 : famCount id Real.sqrt 0 0 (capRead 1 0) {nowDatum 1 1 1} = 2 := by
    simp only [famCount, nowDatum, Multiset.map_singleton, Multiset.sum_singleton, capRead_one_now,
      Real.one_rpow, id, Real.sqrt_one]
    norm_num
  have ha : (nowDatum 1 1 1).after (nowDatum 1 1 1) = nowDatum 1 1 1 := by
    rw [nowDatum_after]
    simp [nowDatum]
  have h' := h (nowDatum 1 1 1) {nowDatum 1 1 1} 0
    (by rw [e1]; exact nowDatum_fits one_pos zero_le_one le_rfl one_le_two)
    (by rw [e0]; exact hu) (by simpa using hu) (by simpa [ha] using hu) forall_none
  rw [e0, e1, Multiset.map_singleton, ha] at h'
  simp only [famCount, nowDatum, Multiset.map_cons, Multiset.map_singleton, Multiset.map_zero,
    Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero, capRead_one_now,
    Real.one_rpow, id, Real.sqrt_one, one_mul, add_zero] at h'
  have h2 : √2 = 2 := by linarith
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  rw [h2] at h3
  norm_num at h3

/-- `longer`: the note's count with the discount rate `−1`.

* `A`: the humans' actions

The result is `FamExcept`. -/
theorem except_longer (A : Type) : FamExcept A .longer id id 0 0 (capRead 1 (-1)) := by
  refine ⟨famBase_note 1 (-1), fun b hb => ?_, fun h => ?_⟩
  · have h := famCond_note (ζ := 1) (ω := -1) one_pos b fun h => absurd h hb
    rwa [sub_self] at h
  · have h' := h ⟨1, 1, 0, 1⟩ 1 0 1 0 zero_le_one
      (lawDatum_fits (isWaitLaw_sure le_rfl zero_le_one le_rfl))
      (lawDatum_fits (isWaitLaw_sure zero_le_one zero_le_one le_rfl)) forall_none
    simp only [famCount, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, capRead_sure, expFactor_zero, Real.one_rpow, Real.rpow_one, id, one_mul,
      mul_one, add_zero] at h'
    have h2 : (1 : ℝ) < expFactor (-1) 1 := by
      rw [expFactor]
      exact Real.one_lt_exp_iff.2 (by norm_num)
    linarith

/-- `someWait`: `V = 1 + ∑ μ({0}) V(s′)`.

* `A`: the humans' actions

The result is `FamExcept`. -/
theorem except_someWait (A : Type) : FamExcept A .someWait id id 0 0 fun μ => μ 0 := by
  have hp : ∀ p d : ℝ, (p • Meas.pure d : Meas ℝ ℝ) 0 = if d = 0 then p else 0 := fun p d => by
    rw [smul_pure, Finsupp.single_apply]
  have h1 : (Meas.pure 0 : Meas ℝ ℝ) 0 = 1 := by simpa using hp 1 0
  refine ⟨⟨fun _ _ _ h => h, le_rfl, (famBase_note 1 0).g_pos, fun μ h =>
    (Meas.nonNeg_iff _).1 h.sub.1 0⟩, fun b hb => famCond_reading
      (fun _ => capability_atZero.1.2.1) (fun _ p d d' hw hd => ?_) (fun h => absurd h hb)
      (fun _ μ μ' ν _ _ _ _ e => ?_) (fun _ p p' _ h => ?_) (fun _ => h1) fun _ μ r _ _ => ?_,
    fun h => ?_⟩
  · show (p • Meas.pure d' : Meas ℝ ℝ) 0 ≤ (p • Meas.pure d : Meas ℝ ℝ) 0
    have hp0 := nonneg_of_isWaitLaw hw
    rw [hp, hp]
    split_ifs with h1 h2
    · exact le_rfl
    · rcases hp0.eq_or_lt with h0 | h0
      · exact h0.symm.le
      · have hd0 := hw.nonneg d (Finsupp.mem_support_iff.2 (by
          rw [smul_pure, Finsupp.single_eq_same]; exact h0.ne'))
        exact absurd (le_antisymm (hd.trans h1.le) hd0) h2
    · exact hp0
    · exact le_rfl
  · show (μ + ν) 0 = (μ' + ν) 0
    rw [Finsupp.add_apply, Finsupp.add_apply]
    exact congrArg (· + ν 0) e
  · show (p • Meas.pure 0 : Meas ℝ ℝ) 0 < (p' • Meas.pure 0 : Meas ℝ ℝ) 0
    simpa [hp] using h
  · show (r • μ) 0 = r ^ (1 - (0 : ℝ)) * μ 0
    rw [sub_zero, Real.rpow_one, Finsupp.smul_apply, smul_eq_mul]
  · obtain ⟨d, p, hd, hp0, hp1, h⟩ := h
    have h' := h ⟨1, 1, 0, 1⟩ 0 (lawDatum_fits (isWaitLaw_pure hd.le))
      (lawDatum_fits (isWaitLaw_sure le_rfl hp0.le hp1)) forall_none
    have h2 : (Meas.pure d : Meas ℝ ℝ) 0 = 0 := by simpa [hd.ne'] using hp 1 d
    simp only [famCount, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, hp, h2, ite_true, Real.one_rpow, id, one_mul, mul_one, add_zero] at h'
    linarith

/-- `exchange`: `V = 1 + ∑ v^(−1) q ∫ e^(−d) dμ V(s′)`, with `q` the mass of `μ`.

* `A`: the humans' actions

The result is `FamExcept`. -/
theorem except_exchange (A : Type) : FamExcept A .exchange id id (-1) (-1)
    fun μ => Meas.mass μ * Meas.expect μ (expFactor 1) := by
  have hs : ∀ p d : ℝ, Meas.mass (p • Meas.pure d : Meas ℝ ℝ) *
      Meas.expect (p • Meas.pure d) (expFactor 1) = p * (p * expFactor 1 d) := fun p d => by
    rw [mass_smul, Meas.mass_pure, mul_one, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]
  have hd0 : ∀ d, 0 < expFactor 1 d := fun d => Real.exp_pos _
  have hs1 : ∀ d : ℝ, Meas.mass (Meas.pure d : Meas ℝ ℝ) *
      Meas.expect (Meas.pure d : Meas ℝ ℝ) (expFactor 1) = expFactor 1 d := fun d => by
    simpa using hs 1 d
  refine ⟨⟨fun _ _ _ h => h, le_rfl, (famBase_note 1 0).g_pos, fun μ h => mul_nonneg
    ((capability_mem zero_le_one h).1.trans (capability_mem zero_le_one h).2)
    (capability_mem zero_le_one h).1⟩, fun b hb => famCond_reading (fun _ μ ν _ _ => ?_)
      (fun _ p d d' hw hd => ?_) (fun _ => ⟨1, expFactor 1 1, one_pos, hd0 1,
        expFactor_le_one zero_le_one zero_le_one, ?_⟩) (fun h => absurd h hb)
      (fun _ p p' hp h => ?_) (fun _ => by rw [hs1, expFactor_zero]) fun _ μ r _ hr => ?_,
    fun h => ?_⟩
  · rw [Meas.mass_eq_expect, Meas.mass_eq_expect, Meas.mass_eq_expect,
      expect_waitConv (f := fun _ => 1) (fun _ _ => (one_mul _).symm),
      expect_waitConv (expFactor_add 1)]
    ring
  · have hp0 := nonneg_of_isWaitLaw hw
    simp only [hs]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hp0) hp0
    exact Real.exp_le_exp.2 (by linarith)
  · show Meas.mass _ * _ ≤ Meas.mass _ * _
    rw [hs, hs1, expFactor_zero, mul_one]
    exact mul_le_of_le_one_right (hd0 1).le (expFactor_le_one zero_le_one zero_le_one)
  · show Meas.mass _ * _ < Meas.mass _ * _
    rw [hs, hs, expFactor_zero, mul_one, mul_one]
    nlinarith
  · show Meas.mass (r • μ) * _ = r ^ (1 - (-1 : ℝ)) * (Meas.mass μ * _)
    rw [mass_smul, Meas.expect_smul, smul_eq_mul, show 1 - (-1 : ℝ) = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
    ring
  · -- `δ_{log 4}/2` and `δ₀/4` count alike, but not together with `δ₀/2`
    have h4 : expFactor 1 (Real.log 4) = 1 / 4 := by
      rw [expFactor, one_mul, Real.exp_neg, Real.exp_log (by norm_num)]
      norm_num
    have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have w1 := isWaitLaw_sure hl (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have w2 := isWaitLaw_sure (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    have w3 := isWaitLaw_sure (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h' := h ⟨1, 1, 0, 1⟩ _ _ ((1 / 2 : ℝ) • Meas.pure 0) 0 (lawDatum_fits w1)
      (lawDatum_fits w2)
      (lawDatum_fits (isWaitLaw_add w1 w3 (by
        rw [mass_smul, mass_smul, Meas.mass_pure, Meas.mass_pure]; norm_num)))
      (lawDatum_fits (isWaitLaw_add w2 w3 (by
        rw [mass_smul, mass_smul, Meas.mass_pure]; norm_num))) forall_none
      (by
        simp only [famCount, Multiset.map_cons, Multiset.map_zero, hs, h4, expFactor_zero]
        norm_num)
    simp only [famCount, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, mass_add, mass_smul, Meas.mass_pure, Meas.expect_add, Meas.expect_smul,
      Meas.expect_pure, h4, expFactor_zero, Real.one_rpow, id, smul_eq_mul] at h'
    norm_num at h'

/-- `likelier`: `V = 1 + ∑ v V(s′)`.

* `A`: the humans' actions

The result is `FamExcept`. -/
theorem except_likelier (A : Type) : FamExcept A .likelier id id 1 1 fun _ => 1 := by
  refine ⟨⟨fun _ _ _ h => h, le_rfl, (famBase_note 1 0).g_pos, fun _ _ => zero_le_one⟩,
    fun b hb => famCond_reading (fun _ _ _ _ _ => (one_mul _).symm) (fun _ _ _ _ _ _ => le_rfl)
      (fun _ => ⟨1, 1, one_pos, one_pos, le_rfl, le_rfl⟩) (fun _ _ _ _ _ _ _ _ _ => rfl)
      (fun h => absurd h hb) (fun _ => rfl) fun _ μ r _ _ => by simp, fun h => ?_⟩
  have h' := h ⟨1, 1, 0, 1⟩ 0 1 0 zero_lt_one
    (lawDatum_fits (isWaitLaw_sure le_rfl le_rfl zero_le_one))
    (lawDatum_fits (isWaitLaw_sure le_rfl zero_le_one le_rfl)) forall_none
  simp [famCount] at h'

/-- `unit`: `V = 1 + ∑ κ (V(s′) + 1)`.

* `A`: the humans' actions

The result is `FamExcept`. -/
theorem except_unit (A : Type) : FamExcept A .unit id (fun x => x + 1) 0 0 (capRead 1 0) := by
  refine ⟨⟨fun _ _ _ h => h, le_rfl, fun x hx => by linarith, (famBase_note 1 0).B_nonneg⟩,
    fun b hb => famCond_scale (fun _ => rfl) (fun _ => ⟨0, fun y => (add_zero y).symm⟩)
      (fun _ y _ => by simp only [id]; ring) fun h => absurd h hb, fun h => ?_⟩
  have e0 : famCount id (fun x => x + 1) 0 0 (capRead 1 0) 0 = 1 := by simp [famCount]
  have h' : _ → famCount id (fun x => x + 1) 0 0 (capRead 1 0)
    {⟨1, 1, Meas.pure 0, famCount id (fun x => x + 1) 0 0 (capRead 1 0) 0⟩} =
      2 * famCount id (fun x => x + 1) 0 0 (capRead 1 0) 0 := h
  rw [e0] at h'
  have h'' := h' (lawDatum_fits (isWaitLaw_pure le_rfl))
  have e1 : capRead 1 0 (Meas.pure 0) = 1 := by simpa using capRead_one_now 1
  simp only [famCount, Multiset.map_singleton, Multiset.sum_singleton, e1, Real.one_rpow,
    id] at h''
  norm_num at h''

/-- `split`: `V = 1 + ∑ v κ V(s′)`, with `ζ = 1`.

* `A`: the humans' actions

The result is `FamExcept`. -/
theorem except_split (A : Type) : FamExcept A .split id id 1 1 (capRead 1 0) := by
  refine ⟨famBase_note 1 0, fun b hb => famCond_reading (fun _ => (famCond_plain .flat).2)
    (fun _ => famCond_plain .longer) (fun _ => famCond_plain .someWait)
    (fun _ => famCond_plain .exchange) (fun _ => famCond_plain .likelier)
    (fun _ => (famCond_plain .unit).1) fun h => absurd h hb, fun h => ?_⟩
  have hf : ∀ v c : ℝ, 0 < v → 0 ≤ c → c ≤ 1 → (nowDatum v c 1).Fits fun _ : A => 1 :=
    fun v c hv hc hc1 => nowDatum_fits hv hc hc1 le_rfl
  have hh : ((1 : ℝ) / (1 + 1)) • (1 : ℝ) • (Meas.pure 0 : Meas ℝ ℝ) =
      ((1 : ℝ) / 2) • Meas.pure 0 := by rw [one_smul]; norm_num
  have hhalf : WayDatum.Fits (fun _ : A => 1)
      ⟨1, 1, ((1 : ℝ) / (1 + 1)) • (1 : ℝ) • Meas.pure 0, 1⟩ := by
    rw [hh]; exact hf 1 (1 / 2) one_pos (by norm_num) (by norm_num)
  have h' := h (nowDatum 2 1 1) 1 1 0 (hf (1 + 1) 1 (by norm_num) zero_le_one le_rfl) hhalf hhalf
    forall_none
  simp only [famCount, nowDatum, hh, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
    Multiset.sum_zero, capRead_one_now, Real.rpow_one, id] at h'
  norm_num at h'

end WholeCount

end SafeAgents
