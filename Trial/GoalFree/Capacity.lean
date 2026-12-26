import Trial.GoalFree.SituationsOk

/-!
# Power without goals: Klyubin's empowerment and the five axioms (trial, for review)

`klyubin` is the capacity, in bits, of the channel from the plans to the outcomes: Klyubin's
empowerment, written `E` here. Its value for each construction of `Situations.lean`:

| Construction | The value `E` |
|---|---|
| a menu with one law only | is 0 (`klyubin_const`, `klyubin_sure`) |
| a change that nobody steers, `noise` | does not rise (`klyubin_garble_le`) |
| a menu within another | is at most that of the other (`klyubin_within_le`) |
| further outcomes out of reach, `idle` | stays (`klyubin_idle`) |
| two situations one after the other, `andThen` | is the sum (`klyubin_andThen`) |
| a lot that is seen, `lot` | is the mean (`klyubin_lot`) |
| to be told which of two cases occurred | rises by at most one bit (`klyubin_told_le`) |
| the choice between two situations, `choice` | is `log₂ (2^E(S) + 2^E(T))` (`klyubin_choice`) |
| a fair lot in the place of this choice, `coin` | is `(E(S) + E(T))/2` (`klyubin_coin`) |
| the free choice among `n` sure outcomes | is `log₂ n` (`klyubin_freeChoice`) |

**Verdicts:**

* `klyubin_shared`: the first four axioms hold, the fourth on the scale of bits itself.
  `klyubin_outOfReach`, `klyubin_sureWorld`, `klyubin_oneBitTold`: the three further axioms hold
  too.
* `klyubin_coin_le`, `klyubin_coin_eq_iff`: a fair lot in the place of a choice costs at least one
  bit, and exactly one bit if and only if `E` is the same for both situations. So the fifth axiom
  fails (`not_lotForChoice_klyubin`).
* `lotLoss_forces`: the unit does not matter. If for a function `Φ` of `E` the lot in the place of
  the choice always costs the same, whatever amount that is (`AxiomLotLoss`), then
  `Φ 2 = Φ (log₂ 5)`. So no function that is injective on `[0, ∞)` meets even this weaker axiom
  (`not_lotLoss_of_injOn`), and no metric that orders the situations as `E` does
  (`not_lotLoss_of_order`). The two lots behind it are in `klyubin_two_lots`; the same statements
  for the fifth axiom itself are corollaries.

**Method.** Upper bounds compare all plans with one law, composed of the centres of the parts
(`exists_center`, `klyubin_le`). Lower bounds take the centre of the whole apart: against any finite
measure some plan of a part stands out by the value `E` of the part (`exists_part`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `freeChoice`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {Ω Ω' : Type} [Fintype Ω] [Fintype Ω']

/-! ### Relative entropy with shares -/

/-- a law has the relative entropy 0 with respect to itself.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `p`: the law

The result is the equation. -/
theorem relEnt_self (p : Ω → ℝ) : relEnt p p = 0 := Finset.sum_eq_zero fun y _ => by
  by_cases h : p y = 0
  · rw [h, zero_mul]
  · rw [div_self h, Real.logb_one, mul_zero]

/-- **relative entropy of a share of a law with respect to a share of another.**

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hp`, `hc`, `h0`: `∑ y, p y = 1`; `a ≠ 0 → GoalFree.Covers q p`; `c = 0 → a = 0`
* `p`: the law, with `hp`: its sum is 1
* `q`: the reference, with `hc`: it covers `p`, unless the share of `p` is 0
* `a`, `c`: the shares of the two, with `h0`: if that of the reference is 0, so is the other

The result is the equation `D(a p ‖ c q) = a (log₂ (a/c) + D(p ‖ q))`. -/
theorem relEnt_scale {p q : Ω → ℝ} (hp : ∑ y, p y = 1) {a c : ℝ} (hc : a ≠ 0 → Covers q p)
    (h0 : c = 0 → a = 0) : relEnt (fun y => a * p y) (fun y => c * q y)
      = a * (Real.logb 2 (a / c) + relEnt p q) := by
  have e : ∀ y, a * p y * Real.logb 2 (a * p y / (c * q y))
      = a * (p y * Real.logb 2 (a / c) + p y * Real.logb 2 (p y / q y)) := fun y => by
    by_cases ha : a = 0
    · rw [ha]; ring
    by_cases hy : p y = 0
    · rw [hy]; ring
    rw [mul_div_mul_comm, Real.logb_mul (div_ne_zero ha fun h => ha (h0 h))
      (div_ne_zero hy fun h => hy (hc ha y h))]
    ring
  unfold relEnt
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, hp, one_mul]

/-- the case of `relEnt_scale` in which the law itself is compared with a share of another.

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hp`, `hc`, `h0`: `∑ y, p y = 1`; `GoalFree.Covers q p`; `c ≠ 0`
* `p`: the law, with `hp`: its sum is 1
* `q`: the reference, with `hc`: it covers `p`
* `c`: its share, with `h0`: not 0

The result is the equation. -/
theorem relEnt_share {p q : Ω → ℝ} (hp : ∑ y, p y = 1) (hc : Covers q p) {c : ℝ} (h0 : c ≠ 0) :
    relEnt p (fun y => c * q y) = relEnt p q - Real.logb 2 c := by
  have h := relEnt_scale hp (a := 1) (c := c) (fun _ => hc) fun h => absurd h h0
  rw [one_mul, one_div, Real.logb_inv,
    show (fun y => 1 * p y) = p from funext fun y => one_mul _] at h
  linarith

/-- a finite measure that covers all plans is not zero.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h0`, `hc`: `M.Ok`; `∀ (y : Ω), 0 ≤ q y`; `∀ (i : M.Opt), GoalFree.Covers q (M.law i)`
* `M`: the menu, with `hM`: its laws are probability laws
* `q`: the measure, with `h0`: not negative, `hc`: it covers every plan

The result: its mass is positive. -/
theorem mass_pos {M : Menu Ω} (hM : M.Ok) {q : Ω → ℝ} (h0 : ∀ y, 0 ≤ q y)
    (hc : ∀ i, Covers q (M.law i)) : 0 < ∑ y, q y := by
  refine (Finset.sum_nonneg fun y _ => h0 y).lt_of_ne fun h => ?_
  obtain ⟨i⟩ := M.ne
  have h1 : ∀ y, M.law i y = 0 := fun y => hc i y
    ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => h0 y).1 h.symm y (Finset.mem_univ y))
  have h2 := (hM i).2
  simp only [h1, Finset.sum_const_zero] at h2
  exact zero_ne_one h2

/-- **whatever law one compares with, some plan stands out by Klyubin's empowerment.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hq`, `hc`: `M.Ok`; `GoalFree.IsLaw q`; `∀ (i : M.Opt), GoalFree.Covers q (M.law i)`
* `M`: the menu, with `hM`: its laws are probability laws
* `q`: the law to compare with, with `hq`: a probability law, `hc`: it covers every plan

The result is such a plan with the inequality. -/
theorem exists_le_relEnt {M : Menu Ω} (hM : M.Ok) {q : Ω → ℝ} (hq : IsLaw q)
    (hc : ∀ i, Covers q (M.law i)) : ∃ i, klyubinEmpowerment M ≤ relEnt (M.law i) q := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => relEnt (M.law i) q
  exact ⟨i, klyubin_le hM hq hc hi⟩

/-- **the same for any finite measure and for a share of the plan**: one plan does for all shares.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h0`: `M.Ok`; `∀ (y : Ω), 0 ≤ q y`
* `M`: the menu, with `hM`: its laws are probability laws
* `q`: the measure, with `h0`: not negative

The result is such a plan: for each share `a ≥ 0` of it the relative entropy is at least
`a (log₂ (a/m) + E)`, with `m` the mass of `q`, if `a = 0` or `q` covers every plan. -/
theorem exists_part {M : Menu Ω} (hM : M.Ok) {q : Ω → ℝ} (h0 : ∀ y, 0 ≤ q y) :
    ∃ i, ∀ a, 0 ≤ a → (a ≠ 0 → ∀ i, Covers q (M.law i)) →
      a * (Real.logb 2 (a / ∑ y, q y) + klyubinEmpowerment M)
        ≤ relEnt (fun y => a * M.law i y) q := by
  by_cases hc : ∀ i, Covers q (M.law i)
  · have hm := mass_pos hM h0 hc
    have hc' : ∀ i, Covers (fun y => q y / ∑ y, q y) (M.law i) := fun i y hy =>
      hc i y ((div_eq_zero_iff.1 hy).resolve_right hm.ne')
    obtain ⟨i, hi⟩ := exists_le_relEnt hM (q := fun y => q y / ∑ y, q y)
      ⟨fun y => div_nonneg (h0 y) hm.le, by rw [← Finset.sum_div, div_self hm.ne']⟩ hc'
    refine ⟨i, fun a ha _ => ?_⟩
    have h := relEnt_scale (hM i).2 (a := a) (c := ∑ y, q y) (fun _ => hc' i)
      fun h => absurd h hm.ne'
    rw [show (fun y => (∑ y, q y) * (q y / ∑ y, q y)) = q from
      funext fun y => mul_div_cancel₀ _ hm.ne'] at h
    rw [h]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hi) ha
  · obtain ⟨i⟩ := M.ne
    refine ⟨i, fun a _ h => ?_⟩
    have ha : a = 0 := by_contra fun h' => hc (h h')
    rw [ha, zero_mul]
    exact (Finset.sum_eq_zero fun y _ => by simp only [zero_mul]).ge

/-- **a bound of the relative entropies to a finite measure bounds Klyubin's empowerment.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h0`, `hc`, `h`: `M.Ok`; `∀ (y : Ω), 0 ≤ q y`; `∀ (i : M.Opt), GoalFree.Covers q (M.law i)`;
  `∀ (i : M.Opt), GoalFree.relEnt (M.law i) q ≤ c`
* `M`: the menu, with `hM`: its laws are probability laws
* `q`: the measure, with `h0`: not negative, `hc`: it covers every plan
* `c`: the bound, with `h`: it holds for every plan

The result is the inequality `2^E ≤ 2^c m`, with `E` Klyubin's empowerment and `m` the mass of
`q`. -/
theorem two_rpow_klyubin_le {M : Menu Ω} (hM : M.Ok) {q : Ω → ℝ} (h0 : ∀ y, 0 ≤ q y)
    (hc : ∀ i, Covers q (M.law i)) {c : ℝ} (h : ∀ i, relEnt (M.law i) q ≤ c) :
    (2 : ℝ) ^ klyubinEmpowerment M ≤ 2 ^ c * ∑ y, q y := by
  have hm := mass_pos hM h0 hc
  obtain ⟨i, hi⟩ := exists_part hM h0
  have h1 := hi 1 zero_le_one fun _ => hc
  rw [one_mul, show (fun y => 1 * M.law i y) = M.law i from funext fun y => one_mul _, one_div,
    Real.logb_inv] at h1
  have h2 : klyubinEmpowerment M ≤ c + Real.logb 2 (∑ y, q y) := by linarith [h i]
  calc (2 : ℝ) ^ klyubinEmpowerment M ≤ 2 ^ (c + Real.logb 2 (∑ y, q y)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two h2
    _ = 2 ^ c * ∑ y, q y := by rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hm]

/-! ### One law, noise, more plans, outcomes out of reach -/

/-- **without a choice Klyubin's empowerment is 0.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `h`: `M.Ok`; `∀ (i j : M.Opt), M.law i = M.law j`
* `M`: the menu, with `hM`: its laws are probability laws, `h`: all its plans have the same law

The result is the equation. -/
theorem klyubin_const {M : Menu Ω} (hM : M.Ok) (h : ∀ i j, M.law i = M.law j) :
    klyubinEmpowerment M = 0 := by
  obtain ⟨i⟩ := M.ne
  refine le_antisymm (klyubin_le hM (q := M.law i) (hM i) (fun j y hy => ?_) fun j => ?_)
    (klyubin_nonneg hM)
  · rw [h j i]
    exact hy
  · rw [h j i, relEnt_self]

/-- Klyubin's empowerment of one sure outcome is 0, whatever its volume and its delay.

* `a`, `δ`: the volume and the delay

The result is the equation. -/
theorem klyubin_sure (a δ : ℝ) : klyubin (sure a δ) = 0 :=
  klyubin_const (M := (sure a δ).menu) (ok_sure one_pos le_rfl : (sure 1 0).Ok).menu fun _ _ => rfl

/-- **a change of the outcome that nobody steers does not raise Klyubin's empowerment.**

* `Ω`, `Ω'`: the outcomes, the new outcomes (implicit)
* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hM`, `hκ`: `M.Ok`; `Pool.IsChannel κ`
* `M`: the menu, with `hM`: its laws are probability laws
* `κ`: the chance of each new outcome after each old one, with `hκ`: probability laws

The result is the inequality. -/
theorem klyubin_garble_le {M : Menu Ω} (hM : M.Ok) {κ : Ω → Ω' → ℝ} (hκ : IsChannel κ) :
    klyubinEmpowerment (M.garble κ) ≤ klyubinEmpowerment M := by
  obtain ⟨q, hq, hc, hb⟩ := exists_center hM
  refine klyubin_le (hM.garble hκ.1 hκ.2) (q := fun z => ∑ y, q y * κ y z)
    ((Menu.ok_single hq.1 hq.2).garble hκ.1 hκ.2 ()) (fun i z hz => ?_)
    fun i => (relEnt_garble (hM i).1 hq.1 (hc i) hκ.1 hκ.2).trans (hb i)
  refine Finset.sum_eq_zero fun y _ => ?_
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_nonneg (hq.1 y) (hκ.1 y z)).1 hz y
    (Finset.mem_univ y)
  rcases mul_eq_zero.1 h with h | h
  · rw [hc i y h, zero_mul]
  · rw [h, mul_zero]

/-- **if each plan of a menu is a mixture of plans of another, Klyubin's empowerment of the first is
at most that of the other.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`, `hL`, `h`: `M.Ok`; `L.Ok`; `M.Within L`
* `M`, `L`: the menus, with `hM`, `hL`: their laws are probability laws, `h`: each plan of `M` is a
  mixture of plans of `L`

The result is the inequality. -/
theorem klyubin_within_le {M L : Menu Ω} (hM : M.Ok) (hL : L.Ok) (h : M.Within L) :
    klyubinEmpowerment M ≤ klyubinEmpowerment L := by
  obtain ⟨q, hq, hc, hb⟩ := exists_center hL
  have key : ∀ i, Covers q (M.law i) ∧ relEnt (M.law i) q ≤ klyubinEmpowerment L := fun i => by
    obtain ⟨s, hs, hs1, hl⟩ := h i
    rw [show M.law i = play L s from funext hl]
    refine ⟨fun y hy => Finset.sum_eq_zero fun j _ => by rw [hc j y hy, mul_zero], ?_⟩
    have h1 := compensation hL hs (q := q) fun j _ => hc j
    have h2 := info_nonneg hL ⟨hs, hs1⟩
    have h3 : ∑ j, s j * relEnt (L.law j) q ≤ ∑ j, s j * klyubinEmpowerment L :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hb j) (hs j)
    rw [← Finset.sum_mul, hs1, one_mul] at h3
    linarith
  exact klyubin_le hM hq (fun i => (key i).1) fun i => (key i).2

/-- **outcomes that no plan can bring about do not change Klyubin's empowerment.**

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `S`: the situation
* `v`, `d`: the volumes and delays of the further outcomes

The result is the equation. -/
theorem klyubin_idle (S : Situation) (v d : Ω → ℝ) : klyubin (S.idle v d) = klyubin S := by
  have h : ∀ p : S.menu.Opt → ℝ, info (S.idle v d).menu p = info S.menu p := fun p =>
    Finset.sum_congr rfl fun (i : S.menu.Opt) _ => congrArg (p i * ·) (by
      have e : relEnt ((S.idle v d).menu.law i) (play (S.idle v d).menu p)
          = relEnt (S.menu.law i) (play S.menu p)
            + ∑ z : Ω, 0 * Real.logb 2 (0 / play (S.idle v d).menu p (Sum.inr z)) :=
        Fintype.sum_sum_type _
      rw [e]
      simp only [zero_mul, Finset.sum_const_zero, add_zero])
  exact iSup_congr fun p : {p : S.menu.Opt → ℝ // IsLaw p} => h p.1

/-! ### Two situations one after the other, and a lot that is seen -/

/-- **Klyubin's empowerment of two situations, one after the other, is the sum**, also where the
plan for the second depends on the outcome of the first.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the situations, with `hS`, `hT`: their laws

The result is the equation. -/
theorem klyubin_andThen {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    klyubin (S.andThen T) = klyubin S + klyubin T := by
  have hL := (hS.andThen hT).menu
  have split : ∀ (i : S.menu.Opt) (f : S.Out → T.menu.Opt) (Q : S.Out × T.Out → ℝ),
      relEnt ((S.andThen T).menu.law (i, f)) Q
        = ∑ y, relEnt (fun z => S.menu.law i y * T.menu.law (f y) z) fun z => Q (y, z) :=
    fun i f Q => Fintype.sum_prod_type _
  apply le_antisymm
  · obtain ⟨q, hq, hc, hb⟩ := exists_center hS.menu
    obtain ⟨q', hq', hc', hb'⟩ := exists_center hT.menu
    refine klyubin_le hL (q := fun z => q z.1 * q' z.2)
      ⟨fun z => mul_nonneg (hq.1 _) (hq'.1 _), ?_⟩ ?_ ?_
    · refine (Fintype.sum_prod_type _).trans ?_
      simp only [← Finset.mul_sum, hq'.2, mul_one, hq.2]
    · rintro ⟨i, f⟩ ⟨y, z⟩ h
      show S.menu.law i y * T.menu.law (f y) z = 0
      rcases mul_eq_zero.1 h with h | h
      · rw [hc i y h, zero_mul]
      · rw [hc' (f y) z h, mul_zero]
    · rintro ⟨i, f⟩
      refine (split i f _).le.trans ?_
      have h1 : ∀ y, relEnt (fun z => S.menu.law i y * T.menu.law (f y) z) (fun z => q y * q' z)
          ≤ S.menu.law i y * Real.logb 2 (S.menu.law i y / q y)
            + S.menu.law i y * klyubin T := fun y => by
        rw [relEnt_scale (hT.menu (f y)).2 (fun _ => hc' (f y)) (hc i y), mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hb' (f y)) ((hS.menu i).1 y))
      refine (Finset.sum_le_sum fun y _ => h1 y).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, (hS.menu i).2, one_mul]
      exact add_le_add (hb i) le_rfl
  · obtain ⟨Q, hQ, hc, hb⟩ := exists_center hL
    choose f hf using fun y => exists_part hT.menu (q := fun z => Q (y, z)) fun z => hQ.1 _
    have cT : ∀ i y, S.menu.law i y ≠ 0 → ∀ j, Covers (fun z => Q (y, z)) (T.menu.law j) :=
      fun i y hy j z hz =>
        (mul_eq_zero.1 (show S.menu.law i y * T.menu.law j z = 0 from
          hc (i, fun _ => j) (y, z) hz)).resolve_left hy
    have cS : ∀ i, Covers (fun y => ∑ z, Q (y, z)) (S.menu.law i) := fun i y hy =>
      by_contra fun h => (mass_pos hT.menu (fun z => hQ.1 _) (cT i y h)).ne' hy
    obtain ⟨i, hi⟩ := exists_le_relEnt hS.menu (q := fun y => ∑ z, Q (y, z))
      ⟨fun y => Finset.sum_nonneg fun z _ => hQ.1 _, (Fintype.sum_prod_type Q).symm.trans hQ.2⟩ cS
    have h1 : ∑ y, relEnt (fun z => S.menu.law i y * T.menu.law (f y) z) (fun z => Q (y, z))
        ≤ klyubin (S.andThen T) := (split i f Q).symm.le.trans (hb (i, f))
    have h2 : ∑ y, S.menu.law i y * (Real.logb 2 (S.menu.law i y / ∑ z, Q (y, z)) + klyubin T)
        ≤ ∑ y, relEnt (fun z => S.menu.law i y * T.menu.law (f y) z) fun z => Q (y, z) :=
      Finset.sum_le_sum fun y _ => hf y _ ((hS.menu i).1 y) (cT i y)
    have h3 : klyubin S ≤ ∑ y, S.menu.law i y * Real.logb 2 (S.menu.law i y / ∑ z, Q (y, z)) := hi
    simp only [mul_add, Finset.sum_add_distrib] at h2
    rw [← Finset.sum_mul, (hS.menu i).2, one_mul] at h2
    linarith

/-- **after a lot that is seen Klyubin's empowerment is the mean of its values, in bits.**

* `[Fintype C]`: `C` is finite
* `h0`, `h1`, `hS`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), (S c).Ok`
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chance of each result, with `h0`: positive, `h1`: their sum is 1
* `S`: the situation after each result, with `hS`: their laws

The result is the equation. -/
theorem klyubin_lot {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation} (h0 : ∀ c, 0 < γ c)
    (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) :
    klyubin (lot γ S) = ∑ c, γ c * klyubin (S c) := by
  classical
  have hL := (ok_lot h0 h1 hS).menu
  have split : ∀ (f : ∀ c, (S c).menu.Opt) (Q : (Σ c, (S c).Out) → ℝ),
      relEnt ((lot γ S).menu.law f) Q
        = ∑ c, relEnt (fun y => γ c * (S c).menu.law (f c) y) fun y => Q ⟨c, y⟩ :=
    fun f Q => Fintype.sum_sigma _
  apply le_antisymm
  · choose q hq hc hb using fun c => exists_center (hS c).menu
    refine klyubin_le hL (q := fun z => γ z.1 * q z.1 z.2)
      ⟨fun z => mul_nonneg (h0 z.1).le ((hq z.1).1 z.2), ?_⟩ ?_ fun (f : ∀ c, (S c).menu.Opt) => ?_
    · refine (Fintype.sum_sigma _).trans ?_
      simp only [← Finset.mul_sum, (hq _).2, mul_one, h1]
    · rintro f ⟨c, y⟩ h
      show γ c * (S c).menu.law (f c) y = 0
      rw [hc c (f c) y ((mul_eq_zero.1 h).resolve_left (h0 c).ne'), mul_zero]
    · refine (split f _).le.trans (Finset.sum_le_sum fun c _ => ?_)
      show relEnt (fun y => γ c * (S c).menu.law (f c) y) (fun y => γ c * q c y)
        ≤ γ c * klyubin (S c)
      rw [relEnt_scale ((hS c).menu (f c)).2 (fun _ => hc c (f c)) fun h => h,
        div_self (h0 c).ne', Real.logb_one, zero_add]
      exact mul_le_mul_of_nonneg_left (hb c (f c)) (h0 c).le
  · obtain ⟨Q, hQ, hc, hb⟩ := exists_center hL
    have cS : ∀ c i, Covers (fun y => Q ⟨c, y⟩) ((S c).menu.law i) := fun c i y hy => by
      obtain ⟨f, hf⟩ : ∃ f : ∀ c, (S c).menu.Opt, f c = i :=
        ⟨Function.update (fun c => Classical.choice (S c).menu.ne) c i,
          Function.update_self (β := fun c => (S c).menu.Opt) c i _⟩
      have h : γ c * (S c).menu.law (f c) y = 0 := hc f ⟨c, y⟩ hy
      rw [hf] at h
      exact (mul_eq_zero.1 h).resolve_left (h0 c).ne'
    choose f hf using fun c =>
      exists_part (hS c).menu (q := fun y => Q ⟨c, y⟩) fun y => hQ.1 _
    have h2 : ∑ c, relEnt (fun y => γ c * (S c).menu.law (f c) y) (fun y => Q ⟨c, y⟩)
        ≤ klyubin (lot γ S) := (split f Q).symm.le.trans (hb f)
    have h3 : ∑ c, γ c * (Real.logb 2 (γ c / ∑ y, Q ⟨c, y⟩) + klyubin (S c))
        ≤ ∑ c, relEnt (fun y => γ c * (S c).menu.law (f c) y) fun y => Q ⟨c, y⟩ :=
      Finset.sum_le_sum fun c _ => hf c (γ c) (h0 c).le fun _ => cS c
    have h4 : 0 ≤ ∑ c, γ c * Real.logb 2 (γ c / ∑ y, Q ⟨c, y⟩) :=
      relEnt_nonneg (p := γ) (q := fun c => ∑ y, Q ⟨c, y⟩) ⟨fun c => (h0 c).le, h1⟩
        ⟨fun c => Finset.sum_nonneg fun y _ => hQ.1 _, (Fintype.sum_sigma Q).symm.trans hQ.2⟩
        fun c h => absurd h (mass_pos (hS c).menu (fun y => hQ.1 _) (cS c)).ne'
    simp only [mul_add, Finset.sum_add_distrib] at h3
    linarith

/-! ### To be told which of two cases occurred -/

/-- **to be told in addition which of two cases occurred raises Klyubin's empowerment by at most one
bit.**

* `Ω`: the outcomes, finitely many (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `M`: the menu on the outcomes together with the case, with `hM`: its laws are probability laws

The result is the inequality. -/
theorem klyubin_told_le {M : Menu (Ω × Bool)} (hM : M.Ok) :
    klyubinEmpowerment M ≤ klyubinEmpowerment (forget M) + 1 := by
  obtain ⟨q, hq, hc, hb⟩ := exists_center (ok_forget hM)
  have le : ∀ i y b, M.law i (y, b) ≤ (forget M).law i y := fun i y b =>
    Finset.single_le_sum (f := fun b => M.law i (y, b)) (fun b _ => (hM i).1 (y, b))
      (Finset.mem_univ b)
  have cov : ∀ i y b, q y = 0 → M.law i (y, b) = 0 := fun i y b h =>
    le_antisymm ((le i y b).trans (hc i y h).le) ((hM i).1 _)
  have half : (0 : ℝ) < 1 / 2 := one_half_pos
  refine klyubin_le hM (q := fun z => 1 / 2 * q z.1)
    ⟨fun z => mul_nonneg half.le (hq.1 z.1), ?_⟩
    (fun i z h => cov i z.1 z.2 ((mul_eq_zero.1 h).resolve_left half.ne')) fun i => ?_
  · rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Finset.sum_add_distrib, ← Finset.mul_sum, hq.2]
    norm_num
  · have term : ∀ y b, M.law i (y, b) * Real.logb 2 (M.law i (y, b) / (1 / 2 * q y))
        ≤ M.law i (y, b) * (Real.logb 2 ((forget M).law i y / q y) + 1) := fun y b => by
      rcases ((hM i).1 (y, b)).eq_or_lt with h | h
      · rw [← h, zero_mul, zero_mul]
      · have h1 : 0 < q y := (hq.1 y).lt_of_ne fun h' => h.ne' (cov i y b h'.symm)
        have h2 : 0 < (forget M).law i y := h.trans_le (le i y b)
        have e1 : Real.logb 2 ((forget M).law i y / q y) + 1
            = Real.logb 2 ((forget M).law i y / q y * 2) := by
          rw [Real.logb_mul (div_pos h2 h1).ne' two_ne_zero, Real.logb_self_eq_one one_lt_two]
        have e2 : M.law i (y, b) / (1 / 2 * q y) = M.law i (y, b) / q y * 2 := by field_simp
        rw [e1, e2]
        refine mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two
          (mul_pos (div_pos h h1) two_pos) (mul_pos (div_pos h2 h1) two_pos)).2 ?_) h.le
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le i y b) h1.le) zero_le_two
    have e : relEnt (M.law i) (fun z => 1 / 2 * q z.1)
        = ∑ y, ∑ b, M.law i (y, b) * Real.logb 2 (M.law i (y, b) / (1 / 2 * q y)) :=
      Fintype.sum_prod_type _
    have e2 : ∑ y, ∑ b, M.law i (y, b) * (Real.logb 2 ((forget M).law i y / q y) + 1)
        = relEnt ((forget M).law i) q + 1 := by
      have h1 : ∑ y, ∑ b, M.law i (y, b) = 1 := (Fintype.sum_prod_type _).symm.trans (hM i).2
      simp only [← Finset.sum_mul, mul_add, mul_one, Finset.sum_add_distrib, h1]
      rfl
    rw [e]
    refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun b _ => term y b).trans ?_
    rw [e2]
    exact add_le_add (hb i) le_rfl

/-- **to be told in addition which of two cases occurred adds at most one bit** to Klyubin's
empowerment.

The result is the axiom for this metric. -/
theorem klyubin_oneBitTold : AxiomOneBitTold klyubin := fun _ _ _ _ _ _ _ hM => klyubin_told_le hM

/-- **Klyubin's empowerment meets the four shared axioms**; the scale of the fourth is that of bits.

The result is the list of the four axioms for this metric. -/
theorem klyubin_shared : AxiomsShared klyubin where
  unsteered := fun _ _ _ _ _ hS hκ _ _ => klyubin_garble_le hS.menu hκ
  morePlans := fun _ _ _ _ _ _ _ _ hM hL h => klyubin_within_le hM hL h
  oneAfterOther := fun _ _ hS hT => klyubin_andThen hS hT
  seenLot := ⟨id, strictMono_id, fun _ _ _ _ h0 h1 hS => klyubin_lot h0 h1 hS⟩

/-- **what no plan can bring about does not matter** for Klyubin's empowerment.

The result is the axiom for this metric. -/
theorem klyubin_outOfReach : AxiomOutOfReach klyubin := fun S _ _ v d _ _ _ => klyubin_idle S v d

/-- **Klyubin's empowerment of one sure outcome of volume 1 that comes at once is 0.**

The result is the axiom for this metric. -/
theorem klyubin_sureWorld : AxiomSureWorld klyubin := klyubin_sure 1 0

/-! ### A choice, and a fair lot in its place -/

/-- **Klyubin's empowerment of the choice between two separate situations is
`log₂ (2^E(S) + 2^E(T))`**, with `E(S)` and `E(T)` its values for the two.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the situations, with `hS`, `hT`: their laws

The result is the equation. -/
theorem klyubin_choice {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    klyubin (S.choice T) = Real.logb 2 (2 ^ klyubin S + 2 ^ klyubin T) := by
  have hL := (hS.choice hT).menu
  have splitS : ∀ (i : S.menu.Opt) (Q : S.Out ⊕ T.Out → ℝ),
      relEnt ((S.choice T).menu.law (Sum.inl i)) Q
        = relEnt (S.menu.law i) fun y => Q (Sum.inl y) := fun i Q => by
    have e : relEnt ((S.choice T).menu.law (Sum.inl i)) Q
        = relEnt (S.menu.law i) (fun y => Q (Sum.inl y))
          + ∑ z : T.Out, 0 * Real.logb 2 (0 / Q (Sum.inr z)) := Fintype.sum_sum_type _
    rw [e]
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
  have splitT : ∀ (j : T.menu.Opt) (Q : S.Out ⊕ T.Out → ℝ),
      relEnt ((S.choice T).menu.law (Sum.inr j)) Q
        = relEnt (T.menu.law j) fun z => Q (Sum.inr z) := fun j Q => by
    have e : relEnt ((S.choice T).menu.law (Sum.inr j)) Q
        = ∑ y : S.Out, 0 * Real.logb 2 (0 / Q (Sum.inl y))
          + relEnt (T.menu.law j) (fun z => Q (Sum.inr z)) := Fintype.sum_sum_type _
    rw [e]
    simp only [zero_mul, Finset.sum_const_zero, zero_add]
  have pS : (0 : ℝ) < 2 ^ klyubin S := Real.rpow_pos_of_pos two_pos _
  have pT : (0 : ℝ) < 2 ^ klyubin T := Real.rpow_pos_of_pos two_pos _
  have pN := add_pos pS pT
  apply le_antisymm
  · obtain ⟨q, hq, hc, hb⟩ := exists_center hS.menu
    obtain ⟨q', hq', hc', hb'⟩ := exists_center hT.menu
    have wS := div_pos pS pN
    have wT := div_pos pT pN
    refine klyubin_le hL
      (q := Sum.elim (fun y => 2 ^ klyubin S / (2 ^ klyubin S + 2 ^ klyubin T) * q y)
        fun z => 2 ^ klyubin T / (2 ^ klyubin S + 2 ^ klyubin T) * q' z) ⟨?_, ?_⟩ ?_ ?_
    · rintro (y | z)
      exacts [mul_nonneg wS.le (hq.1 y), mul_nonneg wT.le (hq'.1 z)]
    · refine (Fintype.sum_sum_type _).trans ?_
      simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hq.2, hq'.2, mul_one]
      rw [← add_div, div_self pN.ne']
    · rintro (i | j) (y | z) h
      · exact hc i y ((mul_eq_zero.1 h).resolve_left wS.ne')
      · rfl
      · rfl
      · exact hc' j z ((mul_eq_zero.1 h).resolve_left wT.ne')
    · rintro (i | j)
      · rw [splitS]
        have h1 : relEnt (S.menu.law i) q ≤ klyubin S := hb i
        refine (relEnt_share (hS.menu i).2 (hc i) wS.ne').le.trans ?_
        rw [Real.logb_div pS.ne' pN.ne', Real.logb_rpow two_pos (by norm_num)]
        linarith
      · rw [splitT]
        have h1 : relEnt (T.menu.law j) q' ≤ klyubin T := hb' j
        refine (relEnt_share (hT.menu j).2 (hc' j) wT.ne').le.trans ?_
        rw [Real.logb_div pT.ne' pN.ne', Real.logb_rpow two_pos (by norm_num)]
        linarith
  · obtain ⟨Q, hQ, hc, hb⟩ := exists_center hL
    have h1 : (2 : ℝ) ^ klyubin S ≤ 2 ^ klyubin (S.choice T) * ∑ y, Q (Sum.inl y) :=
      two_rpow_klyubin_le hS.menu (fun y => hQ.1 _) (fun i y h => hc (Sum.inl i) (Sum.inl y) h)
        fun i => (splitS i Q).symm.le.trans (hb (Sum.inl i))
    have h2 : (2 : ℝ) ^ klyubin T ≤ 2 ^ klyubin (S.choice T) * ∑ z, Q (Sum.inr z) :=
      two_rpow_klyubin_le hT.menu (fun z => hQ.1 _) (fun j z h => hc (Sum.inr j) (Sum.inr z) h)
        fun j => (splitT j Q).symm.le.trans (hb (Sum.inr j))
    have h3 : ∑ y, Q (Sum.inl y) + ∑ z, Q (Sum.inr z) = 1 :=
      (Fintype.sum_sum_type Q).symm.trans hQ.2
    rw [Real.logb_le_iff_le_rpow one_lt_two pN]
    calc _ ≤ 2 ^ klyubin (S.choice T) * ∑ y, Q (Sum.inl y)
          + 2 ^ klyubin (S.choice T) * ∑ z, Q (Sum.inr z) := add_le_add h1 h2
      _ = _ := by rw [← mul_add, h3, mul_one]

/-- Gibbs' inequality for a fair lot between two cases.

* `h`, `h'`, `h1`: `0 < m`; `0 < m'`; `m + m' = 1`
* `m`, `m'`: the chances of the two cases in the law to compare with, with `h`, `h'`: positive,
  `h1`: their sum is 1

The result is the inequality. -/
theorem fair_gibbs {m m' : ℝ} (h : 0 < m) (h' : 0 < m') (h1 : m + m' = 1) :
    0 ≤ 1 / 2 * Real.logb 2 (1 / 2 / m) + 1 / 2 * Real.logb 2 (1 / 2 / m') := by
  have h2 := relEnt_nonneg (p := fun _ : Bool => (1 / 2 : ℝ)) (q := fun b => cond b m m')
    ⟨fun _ => one_half_pos.le, by norm_num⟩
    ⟨fun b => by cases b; exacts [h'.le, h.le], by rw [Fintype.sum_bool]; exact h1⟩
    fun b hb => by cases b; exacts [absurd hb h'.ne', absurd hb h.ne']
  rw [relEnt, Fintype.sum_bool] at h2
  exact h2

/-- **with a fair lot in the place of the choice Klyubin's empowerment is the mean of the two.**

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the situations, with `hS`, `hT`: their laws

The result is the equation. -/
theorem klyubin_coin {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    klyubin (S.coin T) = (klyubin S + klyubin T) / 2 := by
  have hL := (hS.coin hT).menu
  have split : ∀ (i : S.menu.Opt) (j : T.menu.Opt) (Q : S.Out ⊕ T.Out → ℝ),
      relEnt ((S.coin T).menu.law (i, j)) Q
        = relEnt (fun y => 1 / 2 * S.menu.law i y) (fun y => Q (Sum.inl y))
          + relEnt (fun z => 1 / 2 * T.menu.law j z) fun z => Q (Sum.inr z) := fun i j Q => by
    simp only [one_div_mul_eq_div]
    exact Fintype.sum_sum_type _
  have half : (0 : ℝ) < 1 / 2 := one_half_pos
  apply le_antisymm
  · obtain ⟨q, hq, hc, hb⟩ := exists_center hS.menu
    obtain ⟨q', hq', hc', hb'⟩ := exists_center hT.menu
    refine klyubin_le hL (q := Sum.elim (fun y => 1 / 2 * q y) fun z => 1 / 2 * q' z)
      ⟨?_, ?_⟩ ?_ ?_
    · rintro (y | z)
      exacts [mul_nonneg half.le (hq.1 y), mul_nonneg half.le (hq'.1 z)]
    · refine (Fintype.sum_sum_type _).trans ?_
      simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, hq.2, hq'.2]
      norm_num
    · rintro ⟨i, j⟩ (y | z) h
      · show S.menu.law i y / 2 = 0
        rw [hc i y ((mul_eq_zero.1 h).resolve_left half.ne'), zero_div]
      · show T.menu.law j z / 2 = 0
        rw [hc' j z ((mul_eq_zero.1 h).resolve_left half.ne'), zero_div]
    · rintro ⟨i, j⟩
      refine (split i j _).le.trans ?_
      show relEnt (fun y => 1 / 2 * S.menu.law i y) (fun y => 1 / 2 * q y)
        + relEnt (fun z => 1 / 2 * T.menu.law j z) (fun z => 1 / 2 * q' z) ≤ _
      rw [relEnt_scale (hS.menu i).2 (fun _ => hc i) fun h => h,
        relEnt_scale (hT.menu j).2 (fun _ => hc' j) fun h => h, div_self half.ne',
        Real.logb_one, zero_add, zero_add]
      have h1 : relEnt (S.menu.law i) q ≤ klyubin S := hb i
      have h2 : relEnt (T.menu.law j) q' ≤ klyubin T := hb' j
      linarith
  · obtain ⟨Q, hQ, hc, hb⟩ := exists_center hL
    obtain ⟨i, hi⟩ := exists_part hS.menu (q := fun y => Q (Sum.inl y)) fun y => hQ.1 _
    obtain ⟨j, hj⟩ := exists_part hT.menu (q := fun z => Q (Sum.inr z)) fun z => hQ.1 _
    have cS : ∀ i, Covers (fun y => Q (Sum.inl y)) (S.menu.law i) := fun i y h => by
      have h1 : S.menu.law i y / 2 = 0 := hc (i, j) (Sum.inl y) h
      linarith
    have cT : ∀ j, Covers (fun z => Q (Sum.inr z)) (T.menu.law j) := fun j z h => by
      have h1 : T.menu.law j z / 2 = 0 := hc (i, j) (Sum.inr z) h
      linarith
    have h1 : relEnt (fun y => 1 / 2 * S.menu.law i y) (fun y => Q (Sum.inl y))
        + relEnt (fun z => 1 / 2 * T.menu.law j z) (fun z => Q (Sum.inr z))
          ≤ klyubin (S.coin T) := (split i j Q).symm.le.trans (hb (i, j))
    have h2 : 1 / 2 * (Real.logb 2 (1 / 2 / ∑ y, Q (Sum.inl y)) + klyubin S)
      ≤ relEnt (fun y => 1 / 2 * S.menu.law i y) fun y => Q (Sum.inl y) := hi _ half.le fun _ => cS
    have h3 : 1 / 2 * (Real.logb 2 (1 / 2 / ∑ z, Q (Sum.inr z)) + klyubin T)
      ≤ relEnt (fun z => 1 / 2 * T.menu.law j z) fun z => Q (Sum.inr z) := hj _ half.le fun _ => cT
    have h4 := fair_gibbs (mass_pos hS.menu (fun y => hQ.1 _) cS)
      (mass_pos hT.menu (fun z => hQ.1 _) cT) ((Fintype.sum_sum_type Q).symm.trans hQ.2)
    linarith

/-- the mean of two numbers and the logarithm of the mean of their powers of 2.

* `a`, `b`: the numbers

The result: the first is at most the second, and they are equal exactly if `a = b`. -/
theorem mid_le_logb (a b : ℝ) : (a + b) / 2 ≤ Real.logb 2 (2 ^ a + 2 ^ b) - 1 ∧
    ((a + b) / 2 = Real.logb 2 (2 ^ a + 2 ^ b) - 1 ↔ a = b) := by
  have pa : (0 : ℝ) < 2 ^ a := Real.rpow_pos_of_pos two_pos _
  have pb : (0 : ℝ) < 2 ^ b := Real.rpow_pos_of_pos two_pos _
  have la : Real.logb 2 ((2 : ℝ) ^ a) = a := Real.logb_rpow two_pos (by norm_num)
  have lb : Real.logb 2 ((2 : ℝ) ^ b) = b := Real.logb_rpow two_pos (by norm_num)
  have e : Real.logb 2 ((2 : ℝ) ^ a + 2 ^ b) - 1 = Real.logb 2 (((2 : ℝ) ^ a + 2 ^ b) / 2) := by
    rw [Real.logb_div (add_pos pa pb).ne' two_ne_zero, Real.logb_self_eq_one one_lt_two]
  rw [e]
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have e1 : (2 : ℝ) ^ ((a + b) / 2) = 2 ^ (a / 2) * 2 ^ (b / 2) := by
      rw [← Real.rpow_add two_pos, add_div]
    have e2 : ∀ x : ℝ, (2 : ℝ) ^ x = 2 ^ (x / 2) * 2 ^ (x / 2) := fun x => by
      rw [← Real.rpow_add two_pos, add_halves]
    rw [Real.le_logb_iff_rpow_le one_lt_two (half_pos (add_pos pa pb)), e1, e2 a, e2 b]
    nlinarith [sq_nonneg ((2 : ℝ) ^ (a / 2) - 2 ^ (b / 2))]
  · have h1 := eq_of_log_mid pa pb (by rw [la, lb]; exact h.symm)
    rw [← la, ← lb, h1]
  · subst h
    rw [add_self_div_two, add_self_div_two, la]

/-- **a fair lot in the place of a choice costs at least one bit of Klyubin's empowerment.**

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the situations, with `hS`, `hT`: their laws

The result is the inequality. -/
theorem klyubin_coin_le {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    klyubin (S.coin T) ≤ klyubin (S.choice T) - 1 := by
  rw [klyubin_coin hS hT, klyubin_choice hS hT]
  exact (mid_le_logb _ _).1

/-- **it costs exactly one bit if and only if Klyubin's empowerment is the same for both
situations.**

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the situations, with `hS`, `hT`: their laws

The result is the equivalence. -/
theorem klyubin_coin_eq_iff {S T : Situation} (hS : S.Ok) (hT : T.Ok) :
    klyubin (S.coin T) = klyubin (S.choice T) - 1 ↔ klyubin S = klyubin T := by
  rw [klyubin_coin hS hT, klyubin_choice hS hT]
  exact (mid_le_logb _ _).2

/-! ### The free choice among sure outcomes, and what the fifth axiom forces -/

/-- **Klyubin's empowerment of the free choice among sure outcomes is `log₂` of their number.**

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `B`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem klyubin_pickOne (B : Type) [Fintype B] [Nonempty B] :
    klyubinEmpowerment (pickOne B) = Real.logb 2 (Fintype.card B) := by
  classical
  have hB := (pickOne_ok B).1
  have n0 : (0 : ℝ) < Fintype.card B := Nat.cast_pos.2 Fintype.card_pos
  have law : ∀ (b : B) (q : B → ℝ), relEnt ((pickOne B).law b) q = Real.logb 2 (1 / q b) :=
    fun b q => by
      show ∑ y, (if y = b then (1 : ℝ) else 0)
        * Real.logb 2 ((if y = b then (1 : ℝ) else 0) / q y) = _
      rw [Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
      simp
  apply le_antisymm
  · refine klyubin_le hB (q := fun _ => 1 / (Fintype.card B : ℝ))
      ⟨fun _ => (one_div_pos.2 n0).le, ?_⟩ (fun _ _ h => absurd h (one_div_pos.2 n0).ne')
      fun (b : B) => ?_
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div_cancel n0.ne']
    · rw [law, one_div_one_div]
  · obtain ⟨q, hq, hc, hb⟩ := exists_center hB
    rw [Real.logb_le_iff_le_rpow one_lt_two n0]
    have h : ∀ b, 1 ≤ 2 ^ klyubinEmpowerment (pickOne B) * q b := fun b => by
      have h1 : 0 < q b := (hq.1 b).lt_of_ne fun h => by
        have h2 : (if b = b then (1 : ℝ) else 0) = 0 := hc b b h.symm
        simp at h2
      have h2 := hb b
      rwa [law, Real.logb_le_iff_le_rpow one_lt_two (one_div_pos.2 h1), div_le_iff₀ h1] at h2
    calc (Fintype.card B : ℝ) = ∑ _b : B, (1 : ℝ) := by simp
      _ ≤ ∑ b, 2 ^ klyubinEmpowerment (pickOne B) * q b := Finset.sum_le_sum fun b _ => h b
      _ = _ := by rw [← Finset.mul_sum, hq.2, mul_one]

/-- **The free choice among sure outcomes**, each of volume 1 and at once.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `B`: the outcomes, finitely many and at least one; there is one plan for each

The result is a situation. -/
noncomputable def freeChoice (B : Type) [Fintype B] [Nonempty B] : Situation :=
  ⟨B, pickOne B, fun _ => 1, fun _ => 0⟩

/-- the free choice among sure outcomes is a situation.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `B`: the outcomes

The result is the conjunction of its laws. -/
theorem ok_freeChoice (B : Type) [Fintype B] [Nonempty B] : (freeChoice B).Ok :=
  ⟨(pickOne_ok B).1, fun _ => one_pos, fun _ => le_rfl⟩

/-- Klyubin's empowerment of the free choice among sure outcomes is `log₂` of their number, for
the situation `freeChoice`.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `B`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem klyubin_freeChoice (B : Type) [Fintype B] [Nonempty B] :
    klyubin (freeChoice B) = Real.logb 2 (Fintype.card B) := klyubin_pickOne B

/-- **two fair lots for which Klyubin's empowerment is the same, and whose choices differ.**
Between two pairs of sure outcomes the lot gives one bit, and the choice, among four sure outcomes,
two bits. Between one sure outcome and a choice among four, the lot gives one bit too, and the
choice, among five, `log₂ 5`.

The result is the conjunction of the four equations. -/
theorem klyubin_two_lots :
    klyubin ((freeChoice Bool).coin (freeChoice Bool)) = 1 ∧
      klyubin ((freeChoice Bool).choice (freeChoice Bool)) = 2 ∧
        klyubin ((sure 1 0).coin (freeChoice (Fin 4))) = 1 ∧
          klyubin ((sure 1 0).choice (freeChoice (Fin 4))) = Real.logb 2 5 := by
  have o1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  have o2 := ok_freeChoice Bool
  have o4 := ok_freeChoice (Fin 4)
  have l4 : Real.logb 2 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)]
  have e2 : klyubin (freeChoice Bool) = 1 := by
    rw [klyubin_freeChoice, Fintype.card_bool]
    exact Real.logb_self_eq_one one_lt_two
  have e4 : klyubin (freeChoice (Fin 4)) = 2 := by
    rw [klyubin_freeChoice, Fintype.card_fin]
    exact l4
  rw [klyubin_coin o2 o2, klyubin_choice o2 o2, klyubin_coin o1 o4, klyubin_choice o1 o4, e2, e4,
    klyubin_sure]
  refine ⟨by norm_num, ?_, by norm_num, by norm_num⟩
  rw [Real.rpow_one, show (2 : ℝ) + 2 = 4 by norm_num, l4]

/-- `log₂ 5` is not 2.

The result is the inequality. -/
theorem two_ne_logb_five : (2 : ℝ) ≠ Real.logb 2 5 := fun h => by
  have h1 := congrArg (fun x : ℝ => (2 : ℝ) ^ x) h
  simp only [Real.rpow_logb two_pos (by norm_num : (2 : ℝ) ≠ 1) (by norm_num : (0 : ℝ) < 5)] at h1
  norm_num at h1

/-- **the fifth axiom gives the weaker one that leaves the unit open**: a loss of one bit is a loss
of the same amount for all pairs of situations.

* `h`: `GoalFree.AxiomLotForChoice X`
* `X`: the metric (implicit), with `h`: it meets the fifth axiom

The result is the weaker axiom. -/
theorem AxiomLotForChoice.lotLoss {X : Situation → ℝ} (h : AxiomLotForChoice X) : AxiomLotLoss X :=
  ⟨1, one_pos, h⟩

/-- **what a fixed loss forces on a function of Klyubin's empowerment**: if a fair lot in the place
of a choice always costs the same, the values 2 and `log₂ 5` give the same power. (That the loss is
positive is not needed for this.)

* `Φ`: the function (implicit)
* `H`: for the metric `Φ ∘ klyubin` the loss is the same for all pairs of situations

The result is the equation. -/
theorem lotLoss_forces {Φ : ℝ → ℝ} (H : AxiomLotLoss fun S => Φ (klyubin S)) :
    Φ 2 = Φ (Real.logb 2 5) := by
  obtain ⟨k, -, H⟩ := H
  obtain ⟨a, b, c, d⟩ := klyubin_two_lots
  have h1 := H (freeChoice Bool) (freeChoice Bool) (ok_freeChoice _) (ok_freeChoice _)
  have h2 := H (sure 1 0) (freeChoice (Fin 4)) (ok_sure one_pos le_rfl) (ok_freeChoice _)
  simp only [a, b, c, d] at h1 h2
  linarith

/-- **the same for the fifth axiom itself**, where the loss is one bit.

* `Φ`: the function (implicit)
* `H`: the metric `Φ ∘ klyubin` meets the fifth axiom

The result is the equation. -/
theorem lotForChoice_forces {Φ : ℝ → ℝ} (H : AxiomLotForChoice fun S => Φ (klyubin S)) :
    Φ 2 = Φ (Real.logb 2 5) := lotLoss_forces H.lotLoss

/-- **for no function of Klyubin's empowerment that is injective on `[0, ∞)` does the lot in the
place of the choice always cost the same.**

* `h`: `Set.InjOn Φ (Set.Ici 0)`
* `Φ`: the function (implicit), with `h`: injective there

The result is the negation of the axiom. -/
theorem not_lotLoss_of_injOn {Φ : ℝ → ℝ} (h : Set.InjOn Φ (Set.Ici 0)) :
    ¬ AxiomLotLoss fun S => Φ (klyubin S) := fun H =>
  two_ne_logb_five (h (Set.mem_Ici.2 zero_le_two)
    (Set.mem_Ici.2 (Real.logb_nonneg one_lt_two (by norm_num))) (lotLoss_forces H))

/-- **no function of Klyubin's empowerment that is injective on `[0, ∞)` meets the fifth axiom.**

* `h`: `Set.InjOn Φ (Set.Ici 0)`
* `Φ`: the function (implicit), with `h`: injective there

The result is the negation of the axiom. -/
theorem not_lotForChoice_of_injOn {Φ : ℝ → ℝ} (h : Set.InjOn Φ (Set.Ici 0)) :
    ¬ AxiomLotForChoice fun S => Φ (klyubin S) := fun H => not_lotLoss_of_injOn h H.lotLoss

/-- **for no strictly increasing function of Klyubin's empowerment does the lot in the place of the
choice always cost the same.**

* `h`: `StrictMonoOn Φ (Set.Ici 0)`
* `Φ`: the function (implicit), with `h`: strictly increasing on `[0, ∞)`

The result is the negation of the axiom. -/
theorem not_lotLoss_of_strictMonoOn {Φ : ℝ → ℝ} (h : StrictMonoOn Φ (Set.Ici 0)) :
    ¬ AxiomLotLoss fun S => Φ (klyubin S) := not_lotLoss_of_injOn h.injOn

/-- **no strictly increasing function of Klyubin's empowerment meets the fifth axiom.**

* `h`: `StrictMonoOn Φ (Set.Ici 0)`
* `Φ`: the function (implicit), with `h`: strictly increasing on `[0, ∞)`

The result is the negation of the axiom. -/
theorem not_lotForChoice_of_strictMonoOn {Φ : ℝ → ℝ} (h : StrictMonoOn Φ (Set.Ici 0)) :
    ¬ AxiomLotForChoice fun S => Φ (klyubin S) := not_lotForChoice_of_injOn h.injOn

/-- **for no metric that orders the situations as Klyubin's empowerment does does the lot in the
place of the choice always cost the same.**

* `h`: `∀ (S T : GoalFree.Situation), S.Ok → T.Ok → (X S ≤ X T ↔ GoalFree.klyubin S ≤
  GoalFree.klyubin T)`
* `X`: the metric (implicit), with `h`: it ranks two situations as Klyubin's empowerment does

The result is the negation of the axiom. -/
theorem not_lotLoss_of_order {X : Situation → ℝ}
    (h : ∀ S T : Situation, S.Ok → T.Ok → (X S ≤ X T ↔ klyubin S ≤ klyubin T)) :
    ¬ AxiomLotLoss X := by
  rintro ⟨k, -, H⟩
  have o1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
  have o2 := ok_freeChoice Bool
  have o4 := ok_freeChoice (Fin 4)
  obtain ⟨a, b, c, d⟩ := klyubin_two_lots
  have e : X ((freeChoice Bool).coin (freeChoice Bool))
      = X ((sure 1 0).coin (freeChoice (Fin 4))) :=
    le_antisymm ((h _ _ (o2.coin o2) (o1.coin o4)).2 (a.trans c.symm).le)
      ((h _ _ (o1.coin o4) (o2.coin o2)).2 (c.trans a.symm).le)
  rw [H _ _ o2 o2, H _ _ o1 o4] at e
  have e' := sub_left_injective e
  refine two_ne_logb_five (b.symm.trans (Eq.trans ?_ d))
  exact le_antisymm ((h _ _ (o2.choice o2) (o1.choice o4)).1 e'.le)
    ((h _ _ (o1.choice o4) (o2.choice o2)).1 e'.ge)

/-- **no metric that orders the situations as Klyubin's empowerment does meets the fifth axiom.**

* `h`: `∀ (S T : GoalFree.Situation), S.Ok → T.Ok → (X S ≤ X T ↔ GoalFree.klyubin S ≤
  GoalFree.klyubin T)`
* `X`: the metric (implicit), with `h`: it ranks two situations as Klyubin's empowerment does

The result is the negation of the axiom. -/
theorem not_lotForChoice_of_order {X : Situation → ℝ}
    (h : ∀ S T : Situation, S.Ok → T.Ok → (X S ≤ X T ↔ klyubin S ≤ klyubin T)) :
    ¬ AxiomLotForChoice X := fun H => not_lotLoss_of_order h H.lotLoss

/-- **For Klyubin's empowerment the lot in the place of the choice does not always cost the same.**

The result is the negation of the axiom. -/
theorem not_lotLoss_klyubin : ¬ AxiomLotLoss klyubin :=
  not_lotLoss_of_injOn (Φ := id) (Set.injOn_id _)

/-- **Klyubin's empowerment fails the fifth axiom.**

The result is the negation of the axiom. -/
theorem not_lotForChoice_klyubin : ¬ AxiomLotForChoice klyubin :=
  fun H => not_lotLoss_klyubin H.lotLoss

end GoalFree

end SafeAgents
