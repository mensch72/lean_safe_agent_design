import Trial.Power.WholeCountSolve

/-!
# Trial: a family of counts, and which axioms each member meets

One family of functions of the data contains the note's count and every version that is compared
with it: `f (1 + ∑ α_y^β v_y^α B(μ_y) g(x_y))` over the waypoints `y`, with the weight `α_y` of the
action, the volume `v_y` of the state, the law `μ_y` of the wait and the count `x_y` after it
(`famCount`).

`FamCond` lists, for each axiom, a condition on `(f, g, β, α, B)`; `famCount_onData`: under this
condition the member meets the axiom. So the converse of the characterisation and the examples of
independence and the rivals need only the check of these conditions
(`Trial/Power/WholeCountIff.lean`, `WholeCountExcept.lean`, `WholeCountMean.lean`,
`WholeCountCopies.lean`).

`dataCount_eq_famCount`: the note's count is the member with `f = g = id`, `α = β = 1 − ζ` and
`B(μ) = (∫ e^(−ω d) dμ(d))^ζ`; `famCond_note`: it meets all the conditions.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace WholeCount

/-- **The family of counts**, as functions of the data.

* `f`: the scale of the count
* `g`: how the count after a waypoint is read
* `β`: the exponent of the weight of the action
* `α`: the exponent of the volume of the state
* `B`: how the law of the wait is read
* `m`: the waypoints

The result is `f (1 + ∑ act^β vol^α B(law) g(later))`. -/
noncomputable def famCount (f g : ℝ → ℝ) (β α : ℝ) (B : Meas ℝ ℝ → ℝ) (m : Multiset WayDatum) : ℝ :=
  f (1 + (m.map fun e => e.act ^ β * e.vol ^ α * B e.law * g e.later).sum)

/-- **The conditions under which the members of the family are counts that are at least 1.**

* `f`, `g`, `B`: as in `famCount`

The result is a proposition, the conjunction of the fields. -/
structure FamBase (f g : ℝ → ℝ) (B : Meas ℝ ℝ → ℝ) : Prop where
  /-- the scale is strictly increasing on `[1, ∞)` -/
  f_lt : ∀ x y, 1 ≤ x → x < y → f x < f y
  /-- it starts at 1 or above -/
  one_le : 1 ≤ f 1
  /-- the count after a waypoint is read as a positive number -/
  g_pos : ∀ x, 1 ≤ x → 0 < g x
  /-- the law of a wait is read as a number that is not negative -/
  B_nonneg : ∀ μ, IsWaitLaw μ → 0 ≤ B μ

/-- **The condition for each axiom.**

* `f`, `g`, `β`, `α`, `B`: as in `famCount`
* the last argument: the name of the axiom

The result is a proposition. -/
def FamCond (f g : ℝ → ℝ) (β α : ℝ) (B : Meas ℝ ℝ → ℝ) : CountAxiom → Prop
  | .edge => True
  | .handOver => True
  | .theEnd => f 1 = 1
  | .sameData => β = α
  | .separate => ∃ c, ∀ y, f y = y + c
  | .flat => (∀ y, 1 ≤ y → g (f y) = g (f 1) + (y - 1)) ∧
      ∀ μ ν, IsWaitLaw μ → IsWaitLaw ν → B (waitConv μ ν) = B μ * B ν
  | .longer => ∀ p d d' : ℝ, IsWaitLaw (p • Meas.pure d) → d ≤ d' →
      B (p • Meas.pure d') ≤ B (p • Meas.pure d)
  | .someWait => ∃ d p : ℝ, 0 < d ∧ 0 < p ∧ p ≤ 1 ∧ B (p • Meas.pure 0) ≤ B (Meas.pure d)
  | .exchange => ∀ μ μ' ν, IsWaitLaw μ → IsWaitLaw μ' → IsWaitLaw (μ + ν) → IsWaitLaw (μ' + ν) →
      B μ = B μ' → B (μ + ν) = B (μ' + ν)
  | .likelier => ∀ p p' : ℝ, 0 ≤ p → p < p' → B (p • Meas.pure 0) < B (p' • Meas.pure 0)
  | .unit => B (Meas.pure 0) = 1 ∧ f (1 + g (f 1)) = 2 * f 1
  | .split => ∀ μ (r : ℝ), IsWaitLaw μ → 0 < r → B (r • μ) = r ^ (1 - α) * B μ

/-- the probability of a sure wait is not negative.

* `p`, `d`: the probability and the wait (implicit)
* `h`: `p δ_d` is the law of a wait

The result is `0 ≤ p`. -/
theorem nonneg_of_isWaitLaw {p d : ℝ} (h : IsWaitLaw (p • Meas.pure d)) : 0 ≤ p := by
  have e := (Meas.nonNeg_iff _).1 h.sub.1 d
  rwa [smul_pure, Finsupp.single_eq_same] at e

section Family

variable {f g : ℝ → ℝ} {β α : ℝ} {B : Meas ℝ ℝ → ℝ}

/-- the sum in a member of the family is not negative on good data.

* `f`, `g`, `β`, `α`, `B`: as in `famCount` (implicit)
* `hF`: the member is a count that is at least 1
* `m`: the waypoints (implicit)
* `hm`: their data are good

The result is that inequality. -/
theorem famSum_nonneg (hF : FamBase f g B) {m : Multiset WayDatum} (hm : ∀ e ∈ m, e.Good) :
    0 ≤ (m.map fun e => e.act ^ β * e.vol ^ α * B e.law * g e.later).sum := by
  refine Multiset.sum_nonneg fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hx
  have h := hm e he
  exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h.act_pos.le _)
    (Real.rpow_nonneg h.vol_pos.le _)) (hF.B_nonneg _ h.wait)) (hF.g_pos _ h.one_le).le

/-- a member of the family is at least 1 on good data.

* `f`, `g`, `β`, `α`, `B`: as in `famCount` (implicit)
* `hF`: the conditions for that
* `m`: the waypoints
* `hm`: their data are good

The result is `1 ≤ famCount f g β α B m`. -/
theorem one_le_famCount (hF : FamBase f g B) (m : Multiset WayDatum) (hm : ∀ e ∈ m, e.Good) :
    1 ≤ famCount f g β α B m := by
  have h := famSum_nonneg (β := β) (α := α) hF hm
  rcases h.eq_or_lt with h | h
  · rw [famCount, ← h, add_zero]; exact hF.one_le
  · exact hF.one_le.trans (hF.f_lt _ _ le_rfl (by linarith)).le

/-- **Each axiom follows from its condition**, for the members of the family.

* `f`, `g`, `β`, `α`, `B`: as in `famCount` (implicit)
* `hF`: the member is a count that is at least 1
* `a`: the axiom
* `ha`: its condition

The result is the axiom, read on the function of the data, for good data. -/
theorem famCount_onData (hF : FamBase f g B) (a : CountAxiom) (ha : FamCond f g β α B a) :
    a.OnData (famCount f g β α B) WayDatum.Good := by
  have cons : ∀ (e : WayDatum) (m : Multiset WayDatum), famCount f g β α B (e ::ₘ m) =
      f (1 + (e.act ^ β * e.vol ^ α * B e.law * g e.later +
        (m.map fun e => e.act ^ β * e.vol ^ α * B e.law * g e.later).sum)) := fun e m => by
    rw [famCount, Multiset.map_cons, Multiset.sum_cons]
  have zero : famCount f g β α B 0 = f 1 := by simp [famCount]
  have mono : ∀ x y, 1 ≤ x → x ≤ y → f x ≤ f y := fun x y hx hxy => by
    rcases hxy.eq_or_lt with h | h
    · rw [h]
    · exact (hF.f_lt x y hx h).le
  have inj : ∀ x y, 1 ≤ x → 1 ≤ y → f x = f y → x = y := fun x y hx hy h => by
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · exact absurd h (hF.f_lt x y hx hxy).ne
    · exact hxy
    · exact absurd h (hF.f_lt y x hy hxy).ne'
  have term : ∀ {e : WayDatum}, e.Good → 0 ≤ e.act ^ β * e.vol ^ α * B e.law * g e.later :=
    fun {e} h => mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg h.act_pos.le _)
      (Real.rpow_nonneg h.vol_pos.le _)) (hF.B_nonneg _ h.wait)) (hF.g_pos _ h.one_le).le
  have pos : ∀ {e : WayDatum}, e.Good → 0 < e.act ^ β * e.vol ^ α := fun h =>
    mul_pos (Real.rpow_pos_of_pos h.act_pos _) (Real.rpow_pos_of_pos h.vol_pos _)
  cases a with
  | edge => trivial
  | handOver => trivial
  | theEnd => exact zero.trans ha
  | sameData =>
    intro m hm
    obtain rfl : β = α := ha
    rw [famCount, famCount, Multiset.map_map]
    refine congrArg (fun x => f (1 + Multiset.sum x)) (Multiset.map_congr rfl fun e he => ?_)
    have h := hm e he
    simp only [Function.comp_apply, WayDatum.joint, Real.one_rpow, one_mul,
      Real.mul_rpow h.act_pos.le h.vol_pos.le]
  | separate =>
    intro e m n _ _ _
    obtain ⟨c, hc⟩ := ha
    rw [cons, cons, famCount, famCount, hc, hc, hc, hc]
    ring
  | flat =>
    intro k m n hk _ hm _ _
    have hS := famSum_nonneg (β := β) (α := α) hF hm
    have hafter : ((m.map k.after).map fun e => e.act ^ β * e.vol ^ α * B e.law * g e.later).sum =
        k.act ^ β * k.vol ^ α * B k.law *
          (m.map fun e => e.act ^ β * e.vol ^ α * B e.law * g e.later).sum := by
      rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun e he => ?_)
      have h := hm e he
      have hka : 0 < k.act := hk.act_pos
      have hkv : 0 < k.vol := hk.vol_pos
      show (k.act * e.act) ^ β * (k.vol * e.vol) ^ α * B (waitConv k.law e.law) * g e.later = _
      rw [ha.2 _ _ hk.wait h.wait, Real.mul_rpow hka.le h.act_pos.le,
        Real.mul_rpow hkv.le h.vol_pos.le]
      ring
    rw [cons, cons, Multiset.map_add, Multiset.sum_add, hafter, zero]
    refine congrArg (fun x => f (1 + x)) ?_
    show k.act ^ β * k.vol ^ α * B k.law * g (famCount f g β α B m) + _ =
      k.act ^ β * k.vol ^ α * B k.law * g (f 1) + _
    rw [famCount, ha.1 _ (by linarith)]
    ring
  | longer =>
    intro k p d d' n hd h1 h2 hn
    rw [cons, cons]
    have hS := famSum_nonneg (β := β) (α := α) hF hn
    refine mono _ _ (by linarith [term h2]) ?_
    have hB := ha p d d' h1.wait hd
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (pos h1).le)
      (hF.g_pos _ h1.one_le).le
    show 1 + (k.act ^ β * k.vol ^ α * B (p • Meas.pure d') * g k.later + _) ≤
      1 + (k.act ^ β * k.vol ^ α * B (p • Meas.pure d) * g k.later + _)
    linarith
  | someWait =>
    obtain ⟨d, p, hd, hp0, hp1, hB⟩ := ha
    refine ⟨d, p, hd, hp0, hp1, fun k n h1 h2 hn => ?_⟩
    rw [cons, cons]
    have hS := famSum_nonneg (β := β) (α := α) hF hn
    refine mono _ _ (by linarith [term h2]) ?_
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB (pos h1).le)
      (hF.g_pos _ h1.one_le).le
    show 1 + (k.act ^ β * k.vol ^ α * B (p • Meas.pure 0) * g k.later + _) ≤
      1 + (k.act ^ β * k.vol ^ α * B (Meas.pure d) * g k.later + _)
    linarith
  | exchange =>
    intro k μ μ' ν n h1 h2 h3 h4 hn e
    rw [cons, cons] at e
    have hS := famSum_nonneg (β := β) (α := α) hF hn
    have e1 := inj _ _ (by linarith [term h1]) (by linarith [term h2]) e
    have e2 : k.act ^ β * k.vol ^ α * B μ * g k.later =
        k.act ^ β * k.vol ^ α * B μ' * g k.later := by linarith
    have e3 := mul_left_cancel₀ (pos h1).ne' (mul_right_cancel₀ (hF.g_pos _ h1.one_le).ne' e2)
    rw [cons, cons]
    show f (1 + (k.act ^ β * k.vol ^ α * B (μ + ν) * g k.later + _)) =
      f (1 + (k.act ^ β * k.vol ^ α * B (μ' + ν) * g k.later + _))
    rw [ha μ μ' ν h1.wait h2.wait h3.wait h4.wait e3]
  | likelier =>
    intro k p p' n hp h1 h2 hn
    rw [cons, cons]
    have hS := famSum_nonneg (β := β) (α := α) hF hn
    refine hF.f_lt _ _ (by linarith [term h1]) ?_
    have hB := ha p p' (nonneg_of_isWaitLaw h1.wait) hp
    have := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hB (pos h1)) (hF.g_pos _ h1.one_le)
    show 1 + (k.act ^ β * k.vol ^ α * B (p • Meas.pure 0) * g k.later + _) <
      1 + (k.act ^ β * k.vol ^ α * B (p' • Meas.pure 0) * g k.later + _)
    linarith
  | unit =>
    intro _
    have e : famCount f g β α B {⟨1, 1, Meas.pure 0, famCount f g β α B 0⟩} =
        f (1 + g (f 1)) := by
      rw [← Multiset.cons_zero, cons, zero]
      simp [ha.1]
    rw [e, zero, ha.2]
  | split =>
    intro k v v' n h1 h2 h3 _
    have hv : 0 < v := h2.vol_pos
    have hv' : 0 < v' := h3.vol_pos
    have hs : 0 < v + v' := h1.vol_pos
    have part : ∀ u, 0 < u → u ^ α * B ((u / (v + v')) • k.law) =
        (v + v') ^ α * (u / (v + v')) * B k.law := fun u hu => by
      have hr : 0 < u / (v + v') := div_pos hu hs
      rw [ha k.law _ h1.wait hr, ← mul_assoc]
      congr 1
      conv_lhs => rw [show u = (v + v') * (u / (v + v')) from (mul_div_cancel₀ u hs.ne').symm]
      rw [mul_div_cancel_left₀ _ hs.ne', Real.mul_rpow hs.le hr.le, mul_assoc,
        ← Real.rpow_add hr, add_sub_cancel, Real.rpow_one]
    rw [cons, cons, Multiset.map_cons, Multiset.sum_cons]
    refine congrArg (fun x => f (1 + x)) ?_
    show k.act ^ β * (v + v') ^ α * B k.law * g k.later + _ =
      k.act ^ β * v ^ α * B ((v / (v + v')) • k.law) * g k.later +
        (k.act ^ β * v' ^ α * B ((v' / (v + v')) • k.law) * g k.later + _)
    rw [mul_assoc (k.act ^ β) (v ^ α), part v hv, mul_assoc (k.act ^ β) (v' ^ α), part v' hv']
    field_simp
    ring

end Family

/-! ### The member of the note -/

/-- **How the note reads a law**: the capability to the power `ζ`.

* `ζ`: the exponent
* `ω`: the discount rate of the humans
* `μ`: the law of the wait

The result is `(∫ e^(−ω d) dμ(d))^ζ`. -/
noncomputable def capRead (ζ ω : ℝ) (μ : Meas ℝ ℝ) : ℝ := Meas.expect μ (discExp ω) ^ ζ

/-- the note's function of the data is a member of the family.

* `ζ`, `ω`: the exponent and the discount rate
* `m`: the waypoints (implicit)
* `hm`: their data are good

The result is that equality. -/
theorem dataCount_eq_famCount (ζ ω : ℝ) {m : Multiset WayDatum} (hm : ∀ e ∈ m, e.Good) :
    dataCount ζ ω m = famCount id id (1 - ζ) (1 - ζ) (capRead ζ ω) m := by
  refine congrArg (fun x => 1 + Multiset.sum x) (Multiset.map_congr rfl fun e he => ?_)
  have h := hm e he
  show _ = e.act ^ (1 - ζ) * e.vol ^ (1 - ζ) * capRead ζ ω e.law * e.later
  rw [termReal, Real.mul_rpow h.act_pos.le h.vol_pos.le, capRead]

/-- the capability of a sure wait that is reached with the probability `p`.

* `ζ`, `ω`: the exponent and the discount rate
* `p`, `d`: the probability and the wait

The result is `capRead ζ ω (p • Meas.pure d) = (p * discExp ω d) ^ ζ`. -/
theorem capRead_sure (ζ ω p d : ℝ) : capRead ζ ω (p • Meas.pure d) = (p * discExp ω d) ^ ζ := by
  rw [capRead, Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

/-- there is no discount for no wait.

* `ω`: the discount rate

The result is `discExp ω 0 = 1`. -/
theorem discExp_zero (ω : ℝ) : discExp ω 0 = 1 := by simp [discExp]

/-- the note's count is at least 1.

* `ζ`, `ω`: the exponent and the discount rate

The result is `FamBase` for the member of the note. -/
theorem famBase_note (ζ ω : ℝ) : FamBase id id (capRead ζ ω) :=
  ⟨fun _ _ _ h => h, le_rfl, fun _ h => zero_lt_one.trans_le h, fun _ h =>
    Real.rpow_nonneg (Meas.expect_nonneg h.sub.1 fun _ _ => (Real.exp_pos _).le) _⟩

/-- **The note's count meets the condition of every axiom**, for `ζ > 0` and `ω ≥ 0`.

* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hζ`: `0 < ζ`
* `a`: the axiom
* `hω`: `0 ≤ ω`, needed only for the axiom that a longer wait does not count more

The result is `FamCond` for the member of the note. -/
theorem famCond_note {ζ ω : ℝ} (hζ : 0 < ζ) (a : CountAxiom) (hω : a = .longer → 0 ≤ ω) :
    FamCond id id (1 - ζ) (1 - ζ) (capRead ζ ω) a := by
  have hd0 : ∀ d, 0 < discExp ω d := fun d => Real.exp_pos _
  have hcap : ∀ μ, IsWaitLaw μ → 0 ≤ Meas.expect μ (discExp ω) := fun μ h =>
    Meas.expect_nonneg h.sub.1 fun d _ => (hd0 d).le
  cases a with
  | edge => trivial
  | handOver => trivial
  | theEnd => rfl
  | sameData => rfl
  | separate => exact ⟨0, fun y => (add_zero y).symm⟩
  | flat =>
    refine ⟨fun y _ => (add_sub_cancel (1 : ℝ) y).symm, fun μ ν hμ hν => ?_⟩
    rw [capRead, expect_waitConv (discExp_add ω), Real.mul_rpow (hcap μ hμ) (hcap ν hν)]
    rfl
  | longer =>
    intro p d d' hw hd
    have hp := nonneg_of_isWaitLaw hw
    rw [capRead_sure, capRead_sure]
    refine Real.rpow_le_rpow (mul_nonneg hp (hd0 d').le) (mul_le_mul_of_nonneg_left ?_ hp) hζ.le
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hd (hω rfl)))
  | someWait =>
    refine ⟨1, min 1 (discExp ω 1), one_pos, lt_min one_pos (hd0 1), min_le_left _ _, ?_⟩
    rw [capRead_sure, discExp_zero, mul_one, capRead, Meas.expect_pure]
    exact Real.rpow_le_rpow (le_min zero_le_one (hd0 1).le) (min_le_right _ _) hζ.le
  | exchange =>
    intro μ μ' ν h1 h2 _ _ e
    have e' := (Real.rpow_left_inj (hcap μ h1) (hcap μ' h2) hζ.ne').1 e
    rw [capRead, capRead, Meas.expect_add, Meas.expect_add, e']
  | likelier =>
    intro p p' hp hpp
    rw [capRead_sure, capRead_sure, discExp_zero, mul_one, mul_one]
    exact Real.rpow_lt_rpow hp hpp hζ
  | unit =>
    refine ⟨by rw [capRead, Meas.expect_pure, discExp_zero, Real.one_rpow], ?_⟩
    show (1 : ℝ) + 1 = 2 * 1
    norm_num
  | split =>
    intro μ r hμ hr
    rw [capRead, Meas.expect_smul, smul_eq_mul, Real.mul_rpow hr.le (hcap μ hμ), sub_sub_cancel]
    rfl

end WholeCount

open WholeCount

/-- **The member of the family is a count on hierarchies that meets every axiom whose condition
holds.**

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `f`, `g`, `β`, `α`, `B`: as in `famCount` (implicit)
* `hF`: the member is a count that is at least 1
* `a`: the axiom (implicit)
* `ha`: its condition

The result is `a.Holds` for the count that is `famCount f g β α B` of the data. -/
theorem famCount_holds {H A Ar : Type} {𝒟 : HierClass H A Ar} (h𝒟 : 𝒟.Rich) {p₀ : ℝ} (hp : 0 < p₀)
    {f g : ℝ → ℝ} {β α : ℝ} {B : Meas ℝ ℝ → ℝ} (hF : FamBase f g B) {a : CountAxiom}
    (ha : FamCond f g β α B a) : a.Holds (localCount p₀ (famCount f g β α B)) p₀ 𝒟 :=
  onData_holds h𝒟 hp (localCount_reads h𝒟 p₀ _) (fun _ _ _ h _ ⟨_, hD, e⟩ s _ =>
      e ▸ one_le_localCount (h𝒟.sound hD) hp (one_le_famCount hF) h s)
    (fun _ => localCount_edge h𝒟 p₀ _) (fun _ => localCount_hand h𝒟 p₀ _) (famCount_onData hF a ha)

end SafeAgents
