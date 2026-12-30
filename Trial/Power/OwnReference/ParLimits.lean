import Trial.Power.OwnReference.ParHomotopy
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Limits of the constrained family `Par`

This file continues `Trial/Power/OwnReference/ParHomotopy.lean` with the asymptotic
behaviour of the constrained policy in its reference and strength parameters.
-/

open Filter Topology
open SafeAgents.Constrained

namespace SafeAgents.Constrained.ParHomotopy

variable {A : Type}

/-! ### Finite Boltzmann laws with an affine strength -/

/-- Terms with a predicate written as an `ite` sum to the sum over the filtered list. -/
theorem sum_map_ite_eq_sum_filter (l : List A) (p : A → Prop) [DecidablePred p]
    (f : A → ℝ) :
    (l.map fun b => if p b then f b else 0).sum =
      ((l.filter fun b => decide (p b)).map f).sum := by
  rw [List.sum_map_ite p f (fun _ => 0) l]
  simp

/-- A filter of a nodup list is the singleton of `a` when `a` is the only member
satisfying the predicate. -/
theorem filter_eq_singleton_of_unique {l : List A} (hn : l.Nodup) (p : A → Bool) {a : A}
    (ha : a ∈ l) (hpa : p a = true) (honly : ∀ b ∈ l, p b = true → b = a) :
    l.filter p = [a] := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
      rw [List.nodup_cons] at hn
      obtain ⟨hxnot, hxn⟩ := hn
      rcases List.mem_cons.1 ha with rfl | hmem
      · have hnil : xs.filter p = [] := by
          apply List.filter_eq_nil_iff.2
          intro b hb hpb
          have hba := honly b (List.mem_cons_of_mem a hb) hpb
          exact hxnot (hba ▸ hb)
        rw [List.filter_cons_of_pos hpa, hnil]
      · have hxa : x ≠ a := fun h => hxnot (h ▸ hmem)
        have hpx : ¬ p x = true := fun hpx => hxa (honly x List.mem_cons_self hpx)
        rw [List.filter_cons_of_neg hpx]
        exact ih hxn hmem (fun b hb hpb => honly b (List.mem_cons_of_mem x hb) hpb)

/-- **Limit of a finite Boltzmann law with an affine strength.**  If `a₀` maximises
`α` on the menu `l`, then as `t → ∞` the Boltzmann law of the scores
`t * α b + d b` converges, action by action, to the Boltzmann law of the residual
scores `d` restricted to the maximisers of `α` (ties are broken by `d`). -/
theorem tendsto_boltz_affine_atTop {l : List A} (hn : l.Nodup) (α d : A → ℝ)
    {a₀ : A} (ha₀ : a₀ ∈ l) (hmax : ∀ b ∈ l, α b ≤ α a₀) (a : A) :
    Tendsto (fun t : ℝ => (boltz l (fun b => t * α b + d b)).toFinsupp a) atTop
      (nhds ((boltz (l.filter fun b => α b = α a₀) d).toFinsupp a)) := by
  classical
  by_cases ha : a ∈ l
  · by_cases hαeq : α a = α a₀
    · -- `a` lies in the set of maximisers
      have haM : a ∈ l.filter fun b => α b = α a₀ := by simp [ha, hαeq]
      have hMnd : (l.filter fun b => α b = α a₀).Nodup := hn.filter _
      have hp : ∀ t : ℝ, (boltz l (fun b => t * α b + d b)).toFinsupp a =
          1 / (l.map fun b => Real.exp (t * (α b - α a) + (d b - d a))).sum := by
        intro t
        rw [boltz_toFinsupp_eq_one_div hn _ ha]
        congr 1
        rw [List.map_congr_left]
        intro b hb
        congr 1
        ring
      have hterm : ∀ b ∈ l,
          Tendsto (fun t : ℝ => Real.exp (t * (α b - α a) + (d b - d a))) atTop
            (nhds (if α b = α a₀ then Real.exp (d b - d a) else 0)) := by
        intro b hb
        by_cases hbα : α b = α a₀
        · rw [if_pos hbα]
          have hbαa : α b = α a := hbα.trans hαeq.symm
          have hfun : (fun t : ℝ => Real.exp (t * (α b - α a) + (d b - d a))) =
              fun _ => Real.exp (d b - d a) := by
            funext t
            rw [hbαa, sub_self, mul_zero, zero_add]
          rw [hfun]
          exact tendsto_const_nhds
        · rw [if_neg hbα]
          have hlt : α b - α a < 0 := by
            have hle : α b ≤ α a := by
              show α b ≤ α a
              rw [hαeq]
              exact hmax b hb
            have hlt' : α b < α a := lt_of_le_of_ne hle (by
              intro h; exact hbα (h.trans hαeq))
            linarith
          have hlin : Tendsto (fun t : ℝ => t * (α b - α a) + (d b - d a)) atTop atBot :=
            (Tendsto.atTop_mul_const_of_neg hlt tendsto_id).atBot_add tendsto_const_nhds
          exact Real.tendsto_exp_atBot.comp hlin
      have hsum := tendsto_list_sum l hterm
      have hsumeq : (l.map fun b => if α b = α a₀ then Real.exp (d b - d a) else 0).sum =
          ((l.filter fun b => α b = α a₀).map fun b => Real.exp (d b - d a)).sum := by
        rw [sum_map_ite_eq_sum_filter l (fun b => α b = α a₀) (fun b => Real.exp (d b - d a))]
      rw [hsumeq] at hsum
      have hZpos : 0 < ((l.filter fun b => α b = α a₀).map fun b => Real.exp (d b - d a)).sum :=
        sum_exp_pos (List.ne_nil_of_mem haM) _
      have hrecip : Tendsto (fun t : ℝ =>
          1 / (l.map fun b => Real.exp (t * (α b - α a) + (d b - d a))).sum) atTop
          (nhds (1 / ((l.filter fun b => α b = α a₀).map fun b => Real.exp (d b - d a)).sum)) :=
        tendsto_const_nhds.div hsum hZpos.ne'
      rw [show (fun t : ℝ => (boltz l (fun b => t * α b + d b)).toFinsupp a) =
          fun t => 1 / (l.map fun b => Real.exp (t * (α b - α a) + (d b - d a))).sum from
        funext hp]
      rw [show (boltz (l.filter fun b => α b = α a₀) d).toFinsupp a =
          1 / ((l.filter fun b => α b = α a₀).map fun b => Real.exp (d b - d a)).sum from
        boltz_toFinsupp_eq_one_div hMnd d haM]
      exact hrecip
    · -- `a` is in the menu but is not a maximiser
      have hαlt : α a < α a₀ := lt_of_le_of_ne (hmax a ha) hαeq
      have hbound : ∀ t : ℝ, (boltz l (fun b => t * α b + d b)).toFinsupp a ≤
          Real.exp (t * (α a - α a₀) + (d a - d a₀)) := by
        intro t
        rw [boltz_apply hn _ ha]
        have hden : Real.exp (t * α a₀ + d a₀) ≤
            (l.map fun b => Real.exp (t * α b + d b)).sum := by
          refine List.single_le_sum ?_ _ (List.mem_map.2 ⟨a₀, ha₀, rfl⟩)
          intro x hx
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
          exact (Real.exp_pos _).le
        have hdiv := div_le_div_of_nonneg_left (Real.exp_pos (t * α a + d a)).le
          (Real.exp_pos (t * α a₀ + d a₀)) hden
        refine hdiv.trans_eq ?_
        rw [← Real.exp_sub]
        congr 1
        ring
      have hlt : α a - α a₀ < 0 := by linarith
      have hlin : Tendsto (fun t : ℝ => t * (α a - α a₀) + (d a - d a₀)) atTop atBot :=
        (Tendsto.atTop_mul_const_of_neg hlt tendsto_id).atBot_add tendsto_const_nhds
      have hexp : Tendsto (fun t : ℝ => Real.exp (t * (α a - α a₀) + (d a - d a₀))) atTop
          (nhds 0) := Real.tendsto_exp_atBot.comp hlin
      have hzero : Tendsto (fun t : ℝ => (boltz l (fun b => t * α b + d b)).toFinsupp a) atTop
          (nhds 0) := by
        refine squeeze_zero (fun t => ?_) (fun t => hbound t) hexp
        rw [boltz_apply hn _ ha]
        exact div_nonneg (Real.exp_pos _).le (sum_exp_pos (List.ne_nil_of_mem ha) _).le
      have haMnot : a ∉ l.filter fun b => α b = α a₀ := by simp [hαeq]
      have htarget : (boltz (l.filter fun b => α b = α a₀) d).toFinsupp a = 0 :=
        boltz_apply_out d haMnot
      rw [htarget]
      exact hzero
  · -- `a` is outside the menu
    have hout : ∀ t : ℝ, (boltz l (fun b => t * α b + d b)).toFinsupp a = 0 :=
      fun t => boltz_apply_out _ ha
    have haMnot : a ∉ l.filter fun b => α b = α a₀ := fun h => ha (List.mem_filter.1 h).1
    have htarget : (boltz (l.filter fun b => α b = α a₀) d).toFinsupp a = 0 :=
      boltz_apply_out d haMnot
    rw [show (fun t : ℝ => (boltz l (fun b => t * α b + d b)).toFinsupp a) = fun _ => 0 from
      funext hout, htarget]
    exact tendsto_const_nhds

/-- **Unique maximiser**: with a strict maximiser `a`, the affine Boltzmann law puts
probability tending to one on `a`. -/
theorem tendsto_boltz_affine_atTop_of_strict {l : List A} (hn : l.Nodup) (α d : A → ℝ)
    {a : A} (ha : a ∈ l) (hstrict : ∀ b ∈ l, b ≠ a → α b < α a) :
    Tendsto (fun t : ℝ => (boltz l (fun b => t * α b + d b)).toFinsupp a) atTop
      (nhds 1) := by
  have hmax : ∀ b ∈ l, α b ≤ α a := by
    intro b hb
    by_cases hba : b = a
    · rw [hba]
    · exact (hstrict b hb hba).le
  have haff := tendsto_boltz_affine_atTop hn α d ha hmax a
  have hM : l.filter (fun b => α b = α a) = [a] := by
    apply filter_eq_singleton_of_unique hn (fun b => decide (α b = α a)) ha (by simp)
    intro b hb hpb
    by_contra hne
    have hlt := hstrict b hb hne
    have heq : α b = α a := by simpa using hpb
    linarith
  have htarget : (boltz (l.filter fun b => α b = α a) d).toFinsupp a = 1 := by
    rw [hM, boltz_toFinsupp_eq_one_div (by simp) d (by simp)]
    simp
  rwa [htarget] at haff

/-! ### Positive and unit weight, zero weight -/

/-- The weight of assistance is positive above `crit`. -/
theorem weight_pos (P : Par) (hP : P.Ok) {r : ℝ} (hr : P.crit < r) : 0 < P.weight r := by
  rw [Par.weight]
  have hpos : 0 < (r - P.crit) / P.band := div_pos (by linarith) hP.band_pos
  have hmax : 0 < max 0 ((r - P.crit) / P.band) :=
    lt_of_lt_of_le hpos (le_max_right _ _)
  exact lt_min (by norm_num) hmax

/-- The weight of assistance is one from `crit + band` on. -/
theorem weight_eq_one (P : Par) (hP : P.Ok) {r : ℝ} (hr : P.crit + P.band ≤ r) :
    P.weight r = 1 := by
  rw [Par.weight]
  have h1 : 1 ≤ (r - P.crit) / P.band := by
    rw [le_div_iff₀ hP.band_pos]
    linarith
  have h0 : 0 ≤ (r - P.crit) / P.band := le_trans (by norm_num) h1
  rw [max_eq_right h0, min_eq_left h1]

/-- The weight of assistance is zero at and below `crit`. -/
theorem weight_eq_zero (P : Par) (hP : P.Ok) {r : ℝ} (hr : r ≤ P.crit) :
    P.weight r = 0 := by
  rw [Par.weight]
  have h : (r - P.crit) / P.band ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hP.band_pos.le
  rw [max_eq_left h, min_eq_right (by norm_num)]

/-- The weight of assistance is strictly below one below `crit + band`. -/
theorem weight_lt_one (P : Par) (hP : P.Ok) {r : ℝ} (hr : r < P.crit + P.band) :
    P.weight r < 1 := by
  rw [Par.weight]
  have hx : (r - P.crit) / P.band < 1 := by
    rw [div_lt_one hP.band_pos]
    linarith
  exact lt_of_le_of_lt (min_le_right 1 _) (max_lt (by norm_num) hx)

/-- Above `crit + band`, the penalty has the closed form `β_L m₀ / (r - crit)`. -/
theorem penalty_eq_of_ge (P : Par) {r : ℝ} (hr : P.crit + P.floor ≤ r) :
    P.penalty r = P.betaL * P.scale / (r - P.crit) := by
  rw [Par.penalty, max_eq_left (by linarith)]

/-! ### The law with a varying assistance strength -/

/-- The law of the family with `β_A = t`, as a Boltzmann law of an affine score. -/
theorem law_withBetaA_eq_boltz (P : Par) (hbeta : 0 < P.beta) (c : ChoicePoint A)
    (r t : ℝ) :
    ({ P with betaA := t }).law c r =
      fun a => (boltz c.menu (fun b => t * (P.weight r * c.assist b) +
        (-P.penalty r * max 0 (r - c.after b) +
          (1 - P.weight r) * P.betaP * c.after b))).toFinsupp a := by
  funext a
  have h := congrFun (law_eq_boltz (P := { P with betaA := t }) hbeta c r) a
  rw [h]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a) ?_
  funext b
  rw [Par.net_eq]
  simp only [Par.weight, Par.penalty]
  ring

/-- **As `β_A → ∞`**, at a reference above `crit`, the family concentrates on the
maximisers of the assistance value `q`, with ties broken by the residual score
`−B(r) max(0, r − ℓ) + (1 − w(r)) β_P ℓ`. -/
theorem tendsto_law_betaA_atTop {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (hc : c.menu.Nodup) (r : ℝ) (hr : P.crit < r)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu) (hmax : ∀ b ∈ c.menu, c.assist b ≤ c.assist a₀) (a : A) :
    Tendsto (fun t : ℝ => ({ P with betaA := t }).law c r a) atTop
      (nhds ((boltz (c.menu.filter fun b => c.assist b = c.assist a₀)
        (fun b => -P.penalty r * max 0 (r - c.after b) +
          (1 - P.weight r) * P.betaP * c.after b)).toFinsupp a)) := by
  have hw : 0 < P.weight r := weight_pos P hP hr
  set d : A → ℝ := fun b => -P.penalty r * max 0 (r - c.after b) +
      (1 - P.weight r) * P.betaP * c.after b with hddef
  have haff := tendsto_boltz_affine_atTop (l := c.menu) hc c.assist d ha₀ hmax a
  have hcomp := haff.comp (Tendsto.atTop_mul_const hw tendsto_id)
  refine hcomp.congr fun t => ?_
  have hlaw := congrFun (law_withBetaA_eq_boltz P hP.beta_pos c r t) a
  rw [hlaw]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a) ?_
  funext b
  rw [hddef]
  simp only [id_eq]
  ring_nf

/-- **Unique maximiser of assistance**: if `q a₀` is strictly larger than `q b` for all
other actions of the menu, then as `β_A → ∞` the probability of `a₀` tends to one
when `r > crit`. -/
theorem tendsto_law_betaA_atTop_of_strict {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (hc : c.menu.Nodup) (r : ℝ) (hr : P.crit < r)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ → c.assist b < c.assist a₀) :
    Tendsto (fun t : ℝ => ({ P with betaA := t }).law c r a₀) atTop (nhds 1) := by
  have hw : 0 < P.weight r := weight_pos P hP hr
  set d : A → ℝ := fun b => -P.penalty r * max 0 (r - c.after b) +
      (1 - P.weight r) * P.betaP * c.after b with hddef
  have haff := tendsto_boltz_affine_atTop_of_strict (l := c.menu) hc c.assist d ha₀ hstrict
  have hcomp := haff.comp (Tendsto.atTop_mul_const hw tendsto_id)
  refine hcomp.congr fun t => ?_
  have hlaw := congrFun (law_withBetaA_eq_boltz P hP.beta_pos c r t) a₀
  rw [hlaw]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a₀) ?_
  funext b
  rw [hddef]
  simp only [id_eq]
  ring_nf

/-- **All assistance values equal**: the `β_A` term is a common summand of the scores
and has no effect on the law; the law is already the one with the `β_A` term dropped. -/
theorem law_withBetaA_eq_of_assist_const {P : Par} (hbeta : 0 < P.beta)
    (c : ChoicePoint A) (r : ℝ) {q₀ : ℝ} (hq : ∀ b ∈ c.menu, c.assist b = q₀) (t : ℝ) :
    ({ P with betaA := t }).law c r =
      fun a => (boltz c.menu (fun b => -P.penalty r * max 0 (r - c.after b) +
        (1 - P.weight r) * P.betaP * c.after b)).toFinsupp a := by
  funext a
  have h := congrFun (law_eq_boltz (P := { P with betaA := t }) hbeta c r) a
  rw [h]
  rw [boltz_shift (P.weight r * t * q₀) ?_]
  intro b hb
  rw [Par.net_eq, hq b hb]
  simp only [Par.weight, Par.penalty]
  ring

/-- Below or at `crit` the weight is zero, so the law does not depend on `β_A`. -/
theorem law_withBetaA_eq_of_le_crit {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (r : ℝ) (hr : r ≤ P.crit) (t : ℝ) :
    ({ P with betaA := t }).law c r =
      fun a => (boltz c.menu (fun b => -P.penalty r * max 0 (r - c.after b) +
        P.betaP * c.after b)).toFinsupp a := by
  funext a
  have h := congrFun (law_eq_boltz (P := { P with betaA := t }) hP.beta_pos c r) a
  rw [h]
  have hw0 : ({ P with betaA := t }).weight r = 0 := weight_eq_zero P hP hr
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a) ?_
  funext b
  rw [Par.net_eq, hw0]
  simp only [Par.penalty]
  ring

/-! ### The law with a varying long-term-power strength -/

/-- The law of the family with `β_P = t`, as a Boltzmann law of an affine score. -/
theorem law_withBetaP_eq_boltz (P : Par) (hbeta : 0 < P.beta) (c : ChoicePoint A)
    (r t : ℝ) :
    ({ P with betaP := t }).law c r =
      fun a => (boltz c.menu (fun b => t * ((1 - P.weight r) * c.after b) +
        (P.weight r * P.betaA * c.assist b -
          P.penalty r * max 0 (r - c.after b)))).toFinsupp a := by
  funext a
  have h := congrFun (law_eq_boltz (P := { P with betaP := t }) hbeta c r) a
  rw [h]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a) ?_
  funext b
  rw [Par.net_eq]
  simp only [Par.weight, Par.penalty]
  ring

/-- **As `β_P → ∞`**, below `crit + band` the family concentrates on the maximisers
of the long-term power `ℓ`, with ties broken by the residual score
`w(r) β_A q − B(r) max(0, r − ℓ)`. -/
theorem tendsto_law_betaP_atTop {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (hc : c.menu.Nodup) (r : ℝ) (hr : r < P.crit + P.band)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu) (hmax : ∀ b ∈ c.menu, c.after b ≤ c.after a₀) (a : A) :
    Tendsto (fun t : ℝ => ({ P with betaP := t }).law c r a) atTop
      (nhds ((boltz (c.menu.filter fun b => c.after b = c.after a₀)
        (fun b => P.weight r * P.betaA * c.assist b -
          P.penalty r * max 0 (r - c.after b))).toFinsupp a)) := by
  have hw : 0 < 1 - P.weight r := by
    have := weight_lt_one P hP hr
    linarith
  set d : A → ℝ := fun b => P.weight r * P.betaA * c.assist b -
      P.penalty r * max 0 (r - c.after b) with hddef
  have haff := tendsto_boltz_affine_atTop (l := c.menu) hc c.after d ha₀ hmax a
  have hcomp := haff.comp (Tendsto.atTop_mul_const hw tendsto_id)
  refine hcomp.congr fun t => ?_
  have hlaw := congrFun (law_withBetaP_eq_boltz P hP.beta_pos c r t) a
  rw [hlaw]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a) ?_
  funext b
  rw [hddef]
  simp only [id_eq]
  ring_nf

/-- **Unique maximiser of long-term power**: if `ℓ a₀` is strictly larger than `ℓ b`
for all other actions of the menu, then as `β_P → ∞` the probability of `a₀` tends
to one when `r < crit + band`. -/
theorem tendsto_law_betaP_atTop_of_strict {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (hc : c.menu.Nodup) (r : ℝ) (hr : r < P.crit + P.band)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu)
    (hstrict : ∀ b ∈ c.menu, b ≠ a₀ → c.after b < c.after a₀) :
    Tendsto (fun t : ℝ => ({ P with betaP := t }).law c r a₀) atTop (nhds 1) := by
  have hw : 0 < 1 - P.weight r := by
    have := weight_lt_one P hP hr
    linarith
  set d : A → ℝ := fun b => P.weight r * P.betaA * c.assist b -
      P.penalty r * max 0 (r - c.after b) with hddef
  have haff := tendsto_boltz_affine_atTop_of_strict (l := c.menu) hc c.after d ha₀ hstrict
  have hcomp := haff.comp (Tendsto.atTop_mul_const hw tendsto_id)
  refine hcomp.congr fun t => ?_
  have hlaw := congrFun (law_withBetaP_eq_boltz P hP.beta_pos c r t) a₀
  rw [hlaw]
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a₀) ?_
  funext b
  rw [hddef]
  simp only [id_eq]
  ring_nf

/-- Above the band the weight is one, so the law does not depend on `β_P`. -/
theorem law_withBetaP_eq_of_ge {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (r : ℝ) (hr : P.crit + P.band ≤ r) (t : ℝ) :
    ({ P with betaP := t }).law c r =
      fun a => (boltz c.menu (fun b => P.betaA * c.assist b -
        P.penalty r * max 0 (r - c.after b))).toFinsupp a := by
  funext a
  have h := congrFun (law_eq_boltz (P := { P with betaP := t }) hP.beta_pos c r) a
  rw [h]
  have hw1 : ({ P with betaP := t }).weight r = 1 := weight_eq_one P hP hr
  refine congrArg (fun s : A → ℝ => (boltz c.menu s).toFinsupp a) ?_
  funext b
  rw [Par.net_eq, hw1]
  simp only [Par.penalty]
  ring


/-! ### The reference tending to infinity -/

/-- The penalty tends to zero as the reference tends to `+∞`. -/
theorem penalty_tendsto_zero (P : Par) :
    Tendsto (fun r : ℝ => P.penalty r) atTop (nhds 0) := by
  have hlin : Tendsto (fun r : ℝ => r - P.crit) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-P.crit) tendsto_id
  have hden : Tendsto (fun r : ℝ => max (r - P.crit) P.floor) atTop atTop :=
    tendsto_atTop_mono (fun r : ℝ => le_max_left (r - P.crit) P.floor) hlin
  have h := hden.const_div_atTop (P.betaL * P.scale)
  simpa [Par.penalty] using h

/-- The weight of assistance tends to one as the reference tends to `+∞`. -/
theorem weight_tendsto_one (P : Par) (hP : P.Ok) :
    Tendsto (fun r : ℝ => P.weight r) atTop (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (P.crit + P.band)] with r hr
  exact (weight_eq_one P hP hr).symm

/-- **The reference to `+∞`**: the weight tends to one and the penalty to zero, so
the constrained law tends to the pure assistance law `∝ exp (β_A q a)`. -/
theorem tendsto_law_atTop {P : Par} (hP : P.Ok) {c : ChoicePoint A} (hc : c.menu.Nodup)
    (a : A) :
    Tendsto (fun r : ℝ => P.law c r a) atTop
      (nhds ((boltz c.menu (fun b => P.betaA * c.assist b)).toFinsupp a)) := by
  by_cases ha : a ∈ c.menu
  · have hl : c.menu ≠ [] := List.ne_nil_of_mem ha
    let S : ℝ := (c.menu.map fun b => |c.after b|).sum
    have hS : ∀ b ∈ c.menu, c.after b ≤ S := by
      intro b hb
      have hmem : |c.after b| ∈ c.menu.map fun b => |c.after b| :=
        List.mem_map.2 ⟨b, hb, rfl⟩
      have hle : |c.after b| ≤ S :=
        List.single_le_sum (l := c.menu.map fun b => |c.after b|)
          (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            exact abs_nonneg _) _ hmem
      exact (le_abs_self _).trans hle
    let R : ℝ := max (P.crit + P.band) (max S (P.crit + P.floor))
    have hRw : ∀ r : ℝ, R ≤ r → P.weight r = 1 := fun r hr =>
      weight_eq_one P hP (le_trans (le_max_left _ _) hr)
    have hRS : ∀ r : ℝ, R ≤ r → ∀ b ∈ c.menu, c.after b ≤ r := by
      intro r hr b hb
      have h1 : S ≤ max S (P.crit + P.floor) := le_max_left _ _
      have h2 : max S (P.crit + P.floor) ≤ R := le_max_right _ _
      exact (hS b hb).trans (h1.trans (h2.trans hr))
    have hnet : ∀ r : ℝ, R ≤ r → ∀ b ∈ c.menu,
        Real.exp (P.net c r b - P.net c r a) =
          Real.exp (P.betaA * c.assist b - P.betaA * c.assist a +
            P.penalty r * (c.after b - c.after a)) := by
      intro r hr b hb
      congr 1
      rw [Par.net_eq, Par.net_eq, hRw r hr]
      have hshort_b : max (0 : ℝ) (r - c.after b) = r - c.after b :=
        max_eq_right (by linarith [hRS r hr b hb])
      have hshort_a : max (0 : ℝ) (r - c.after a) = r - c.after a :=
        max_eq_right (by linarith [hRS r hr a ha])
      rw [hshort_b, hshort_a]
      ring
    have hterm : ∀ b ∈ c.menu,
        Tendsto (fun r : ℝ => Real.exp (P.net c r b - P.net c r a)) atTop
          (nhds (Real.exp (P.betaA * c.assist b - P.betaA * c.assist a))) := by
      intro b hb
      have hpen : Tendsto (fun r : ℝ => P.penalty r * (c.after b - c.after a)) atTop
          (nhds 0) := by
        have h := (penalty_tendsto_zero P).mul_const (c.after b - c.after a)
        simpa using h
      have hbase : Tendsto (fun r : ℝ => P.betaA * c.assist b - P.betaA * c.assist a +
          P.penalty r * (c.after b - c.after a)) atTop
          (nhds (P.betaA * c.assist b - P.betaA * c.assist a)) := by
        have h := (tendsto_const_nhds (x := P.betaA * c.assist b - P.betaA * c.assist a)).add hpen
        simpa using h
      have hexp : Tendsto (fun r : ℝ => Real.exp (P.betaA * c.assist b - P.betaA * c.assist a +
          P.penalty r * (c.after b - c.after a))) atTop
          (nhds (Real.exp (P.betaA * c.assist b - P.betaA * c.assist a))) :=
        (Real.continuous_exp.tendsto _).comp hbase
      refine hexp.congr' ?_
      filter_upwards [eventually_ge_atTop R] with r hr
      exact (hnet r hr b hb).symm
    have hsum := tendsto_list_sum c.menu hterm
    have hZpos : 0 < (c.menu.map fun b =>
        Real.exp (P.betaA * c.assist b - P.betaA * c.assist a)).sum :=
      sum_exp_pos hl _
    have hrec := (tendsto_const_nhds (x := (1 : ℝ))).div hsum hZpos.ne'
    have hlawfun : ∀ r : ℝ, P.law c r a =
        1 / (c.menu.map fun b => Real.exp (P.net c r b - P.net c r a)).sum :=
      fun r => law_eq_one_div hP.beta_pos hc r ha
    rw [show (fun r : ℝ => P.law c r a) =
        fun r => 1 / (c.menu.map fun b => Real.exp (P.net c r b - P.net c r a)).sum from
      funext hlawfun]
    rw [show (boltz c.menu (fun b => P.betaA * c.assist b)).toFinsupp a =
        1 / (c.menu.map fun b =>
          Real.exp (P.betaA * c.assist b - P.betaA * c.assist a)).sum from
      boltz_toFinsupp_eq_one_div hc (fun b => P.betaA * c.assist b) ha]
    exact hrec
  · have hzero : ∀ r : ℝ, P.law c r a = 0 := fun r => law_out P c r ha
    have htarget : (boltz c.menu (fun b => P.betaA * c.assist b)).toFinsupp a = 0 :=
      boltz_apply_out _ ha
    rw [show (fun r : ℝ => P.law c r a) = fun _ => 0 from funext hzero, htarget]
    exact tendsto_const_nhds

/-- **The reference to `−∞` (explicit range)**: at and below `crit`, with the reference
at most every long-term power, the score is exactly `β_P ℓ`, so the law is the pure
long-term-power law `∝ exp (β_P ℓ a)`. -/
theorem law_eq_power_of_le {P : Par} (hP : P.Ok) (c : ChoicePoint A) (r : ℝ)
    (hrc : r ≤ P.crit) (hrl : ∀ b ∈ c.menu, r ≤ c.after b) :
    P.law c r = fun a => (boltz c.menu fun b => P.betaP * c.after b).toFinsupp a := by
  funext a
  by_cases ha : a ∈ c.menu
  · have h := congrFun (law_eq_boltz hP.beta_pos c r) a
    rw [h]
    have hshift : boltz c.menu (fun b => P.net c r b) =
        boltz c.menu (fun b => P.betaP * c.after b) := by
      refine boltz_shift 0 ?_
      intro b hb
      rw [Par.net_eq, weight_eq_zero P hP hrc]
      have hshort : max (0 : ℝ) (r - c.after b) = 0 :=
        max_eq_left (by linarith [hrl b hb])
      rw [hshort]
      ring
    rw [hshift]
  · rw [law_out P c r ha, boltz_apply_out _ ha]

/-- **The reference to `−∞`**: the constrained law tends to the pure long-term-power
law `∝ exp (β_P ℓ a)`. -/
theorem tendsto_law_atBot {P : Par} (hP : P.Ok) (c : ChoicePoint A) (a : A) :
    Tendsto (fun r : ℝ => P.law c r a) atBot
      (nhds ((boltz c.menu fun b => P.betaP * c.after b).toFinsupp a)) := by
  let S : ℝ := (c.menu.map fun b => |c.after b|).sum
  have hS : ∀ b ∈ c.menu, -S ≤ c.after b := by
    intro b hb
    have hmem : |c.after b| ∈ c.menu.map fun b => |c.after b| :=
      List.mem_map.2 ⟨b, hb, rfl⟩
    have hle : |c.after b| ≤ S :=
      List.single_le_sum (l := c.menu.map fun b => |c.after b|)
        (fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
          exact abs_nonneg _) _ hmem
    have h1 : -|c.after b| ≤ c.after b := neg_abs_le _
    linarith
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_le_atBot (min P.crit (-S))] with r hr
  have hr1 : r ≤ P.crit := hr.trans (min_le_left _ _)
  have hr2 : r ≤ -S := hr.trans (min_le_right _ _)
  have hreq : P.law c r a = (boltz c.menu fun b => P.betaP * c.after b).toFinsupp a :=
    congrFun (law_eq_power_of_le hP c r hr1 (fun b hb => hr2.trans (hS b hb))) a
  exact hreq.symm


/-! ### Soft maximum and uniform ties -/

/-- **The soft maximum tends to the hard maximum** as its sharpness tends to `+∞`. -/
theorem tendsto_softMax_atTop {l : List A} (hl : l ≠ []) (ℓ : A → ℝ)
    {a₀ : A} (ha₀ : a₀ ∈ l) (hmax : ∀ b ∈ l, ℓ b ≤ ℓ a₀) :
    Tendsto (fun β : ℝ => softMax β l ℓ) atTop (nhds (ℓ a₀)) := by
  have hlen : (0 : ℝ) < (l.length : ℝ) := by
    exact_mod_cast (List.length_pos_iff.2 hl)
  have hzero : Tendsto (fun β : ℝ => Real.log (l.length : ℝ) / β) atTop (nhds 0) := by
    have hid : Tendsto (fun β : ℝ => β) atTop atTop := tendsto_id
    simpa using hid.const_div_atTop (Real.log (l.length : ℝ))
  have hgap : Tendsto (fun β : ℝ => softMax β l ℓ - ℓ a₀) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hzero
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have h := le_softMax (l := l) (ℓ := ℓ) hβ ha₀
      linarith
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      have hsum_le : (l.map fun b => Real.exp (β * ℓ b)).sum ≤
          (l.length : ℝ) * Real.exp (β * ℓ a₀) := by
        calc (l.map fun b => Real.exp (β * ℓ b)).sum
            ≤ (l.map fun _ : A => Real.exp (β * ℓ a₀)).sum :=
              List.sum_le_sum (fun b hb => Real.exp_le_exp.2
                (mul_le_mul_of_nonneg_left (hmax b hb) hβ.le))
          _ = (l.length : ℝ) * Real.exp (β * ℓ a₀) := by
              simp [List.map_const', List.sum_replicate, nsmul_eq_mul]
      have hpos : 0 < (l.map fun b => Real.exp (β * ℓ b)).sum := sum_exp_pos hl _
      have hlog_le : Real.log ((l.map fun b => Real.exp (β * ℓ b)).sum) ≤
          Real.log (l.length : ℝ) + β * ℓ a₀ := by
        have h := Real.log_le_log hpos hsum_le
        rw [Real.log_mul (Nat.cast_ne_zero.2 (Nat.ne_of_gt (List.length_pos_iff.2 hl)))
          (Real.exp_ne_zero _)] at h
        simpa only [Real.log_exp] using h
      rw [softMax]
      have hmul : (1 / β) * Real.log ((l.map fun b => Real.exp (β * ℓ b)).sum) ≤
          (1 / β) * (Real.log (l.length : ℝ) + β * ℓ a₀) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have heq : (1 / β) * (Real.log (l.length : ℝ) + β * ℓ a₀) =
          Real.log (l.length : ℝ) / β + ℓ a₀ := by
        field_simp [hβ.ne']
      linarith
  have h := hgap.add_const (ℓ a₀)
  -- `(softMax - ℓ a₀) + ℓ a₀ = softMax`
  have hfun : (fun β : ℝ => (softMax β l ℓ - ℓ a₀) + ℓ a₀) = fun β => softMax β l ℓ := by
    funext β
    ring
  rw [hfun] at h
  simpa using h

/-- A constant-score Boltzmann law is uniform on a nodup menu. -/
theorem boltz_const_eq_inv_length {l : List A} (hn : l.Nodup) (c : ℝ) {a : A}
    (ha : a ∈ l) :
    (boltz l (fun _ => c)).toFinsupp a = 1 / (l.length : ℝ) := by
  rw [boltz_apply hn _ ha]
  have hsum : (l.map fun _ : A => Real.exp c).sum = (l.length : ℝ) * Real.exp c := by
    simp [List.map_const', List.sum_replicate, nsmul_eq_mul]
  rw [hsum]
  have he : Real.exp c ≠ 0 := Real.exp_ne_zero c
  have hlen : (l.length : ℝ) ≠ 0 := by
    exact Nat.cast_ne_zero.2 (Nat.ne_of_gt (List.length_pos_iff.2 (List.ne_nil_of_mem ha)))
  field_simp [he, hlen]

/-- **Ties in the `β_P → ∞` limit are uniform when the residual score is constant on
the maximisers** (for instance when the assistance values also agree there). -/
theorem tendsto_law_betaP_atTop_tie_uniform {P : Par} (hP : P.Ok) (c : ChoicePoint A)
    (hc : c.menu.Nodup) (r : ℝ) (hr : r < P.crit + P.band)
    {a₀ : A} (ha₀ : a₀ ∈ c.menu) (hmax : ∀ b ∈ c.menu, c.after b ≤ c.after a₀)
    (hconst : ∀ b ∈ c.menu, c.after b = c.after a₀ → c.assist b = c.assist a₀) [DecidableEq A] (a : A) :
    Tendsto (fun t : ℝ => ({ P with betaP := t }).law c r a) atTop
      (nhds (if a ∈ c.menu.filter fun b => c.after b = c.after a₀ then
        1 / ((c.menu.filter fun b => c.after b = c.after a₀).length : ℝ) else 0)) := by
  classical
  have hgen := tendsto_law_betaP_atTop hP c hc r hr ha₀ hmax a
  set M : List A := c.menu.filter fun b => c.after b = c.after a₀ with hMdef
  set d : A → ℝ := fun b => P.weight r * P.betaA * c.assist b -
      P.penalty r * max 0 (r - c.after b) with hddef
  have hMnd : M.Nodup := hc.filter _
  have hdconst : ∀ b ∈ M, d b = d a₀ := by
    intro b hb
    obtain ⟨hbmenu, hbeq⟩ := List.mem_filter.1 hb
    have hbeq' : c.after b = c.after a₀ := of_decide_eq_true hbeq
    have hq := hconst b hbmenu hbeq'
    simp only [hddef, hq, hbeq']
  have hboltz_eq : boltz M d = boltz M (fun _ => d a₀) := by
    refine boltz_shift 0 ?_
    intro b hb
    rw [hdconst b hb, add_zero]
  have htarget : (boltz M d).toFinsupp a =
      if a ∈ M then 1 / (M.length : ℝ) else 0 := by
    by_cases haM : a ∈ M
    · rw [if_pos haM, hboltz_eq]
      exact boltz_const_eq_inv_length hMnd (d a₀) haM
    · rw [if_neg haM]
      exact boltz_apply_out d haM
  rw [htarget] at hgen
  exact hgen

end SafeAgents.Constrained.ParHomotopy
