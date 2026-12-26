import SafeAgents.GoalFree.Bits
import SafeAgents.GoalFree.Family

/-!
# One plan against one plan: sure times

`AxiomMorePlans` compares two sets of plans by lots: the second set is no worse if each plan of the
first has the law of some way to draw lots among plans of the second. The version here looks at
single plans only (`AxiomSinglePlans`): the second set is no worse if each plan of the first has the
law of one plan of the second. It asks for less, and by itself it is strictly weaker
(`singlePlans_weaker`: the metric that is 1 if some plan is uncertain meets it, but not the version
with lots).

**Theorem** (`AxiomSinglePlans.morePlans`). Together with "what nobody steers adds no power" and
with some mean after a seen lot, the version with single plans gives the version with lots. For the
lot can be drawn first, seen, and its result then be forgotten. The plans of the first set need
different lots; one lot that decides for all of them at once serves every one.

So in each of the four lists of axioms for sure times the version with single plans leaves exactly
the same metrics: `goalFree_single_iff` for the power of the published note, `klyubin_single_iff`
for Klyubin's empowerment, `regAxioms_single_iff` for its regularised version,
`family_single_iff` for the family between them. Random times are in
`VersionsSinglePlansRandom.lean`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

/-- **More plans do not lower power, told with single plans**: if each plan of the first menu has
the law of one plan of the second, the first gives at most the power of the second. Nothing is said
of lots among plans.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, their volumes `v` and delays `d`, and the two menus `M`
and `L`. The result is a proposition. -/
def AxiomSinglePlans (X : Situation → ℝ) : Prop := ∀ (Ω : Type) [Fintype Ω] (v d : Ω → ℝ)
  (M L : Menu Ω), (∀ y, 0 < v y) → (∀ y, 0 ≤ d y) → M.Ok → L.Ok → M.Sub L →
    X ⟨Ω, M, v, d⟩ ≤ X ⟨Ω, L, v, d⟩

/-- the version with lots asks for more.

* `h`: `GoalFree.AxiomMorePlans X`
* `X`: the metric (implicit), with `h`: the axiom with lots

The result is the axiom with single plans. -/
theorem AxiomMorePlans.single (h : AxiomMorePlans X) : AxiomSinglePlans X :=
  fun Ω _ v d M L hv hd hM hL hs => h Ω v d M L hv hd hM hL hs.within

/-! ### One lot for all plans -/

open Classical in
/-- **One lot decides for finitely many things at once**: if for each `i` the choice `f i` is drawn
by the law `r i`, all independently, then what is read off at `i₀` has the mean of the law `r i₀`.

* `[Fintype I]`, `[Fintype J]`: `I` is finite; `J` is finite
* `I`, `J`: the things for which a choice is drawn, and the possible choices (implicit)
* `r`: for each `i` the chances of the choices (implicit), with `h1`: they add up to 1
* `i₀`: the thing looked at
* `g`: a number for each choice

The result is the equation. -/
theorem sum_prod_marginal {I J : Type} [Fintype I] [Fintype J] {r : I → J → ℝ}
    (h1 : ∀ i, ∑ j, r i j = 1) (i₀ : I) (g : J → ℝ) :
    ∑ f : I → J, (∏ i, r i (f i)) * g (f i₀) = ∑ j, r i₀ j * g j := by
  have e : ∀ f : I → J, (∏ i, r i (f i)) * g (f i₀) =
      ∏ i, r i (f i) * (if i = i₀ then g (f i) else 1) := fun f => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i₀ fun i => g (f i),
      ite_eq_left (Finset.mem_univ i₀)]
  rw [Finset.sum_congr rfl fun f _ => e f,
    ← Fintype.prod_sum fun (i : I) (j : J) => r i j * (if i = i₀ then g j else 1),
    Finset.prod_eq_single i₀ (fun i _ hi => by simp [hi, h1]) fun h =>
      absurd (Finset.mem_univ i₀) h]
  simp

/-- **Single plans give lots.** The lot is drawn first and its result is seen (so the power is a
mean of equal powers), and then the result is forgotten (which adds no power).

* `h`, `hu`, `hl`: `GoalFree.AxiomSinglePlans X`; `GoalFree.AxiomUnsteered X`;
  `GoalFree.AxiomSeenLot X`
* `X`: the metric (implicit), with `h`: the axiom with single plans, `hu`: what nobody steers adds
  no power, `hl`: after a seen lot power is a mean on some scale

The result is the axiom with lots. -/
theorem AxiomSinglePlans.morePlans (h : AxiomSinglePlans X) (hu : AxiomUnsteered X)
    (hl : AxiomSeenLot X) : AxiomMorePlans X := by
  classical
  intro Ω _ v d M L hv hd hM hL hw
  choose r r0 r1 r2 using hw
  obtain ⟨φ, hφ, H⟩ := hl
  -- the results of the lot: a plan of the second menu for each plan of the first
  set C := {f : M.Opt → L.Opt // 0 < ∏ i, r i (f i)} with hC
  set γ : C → ℝ := fun c => ∏ i, r i (c.1 i) with hγ
  have sub : ∀ F : (M.Opt → L.Opt) → ℝ,
      ∑ c : C, γ c * F c.1 = ∑ f : M.Opt → L.Opt, (∏ i, r i (f i)) * F f := fun F => by
    rw [← Finset.sum_filter_of_ne (p := fun f : M.Opt → L.Opt => 0 < ∏ i, r i (f i))
      fun f _ hf => lt_of_le_of_ne (Finset.prod_nonneg fun i _ => r0 i _)
        fun h' => hf (by rw [← h', zero_mul])]
    exact (Finset.sum_subtype _ (fun f => by simp)
      fun f : M.Opt → L.Opt => (∏ i, r i (f i)) * F f).symm
  have g0 : ∀ c, 0 < γ c := fun c => c.2
  have g1 : ∑ c, γ c = 1 := by
    have e := sub fun _ => 1
    simp only [mul_one] at e
    rw [e, ← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => r1 i
  set S : Situation := ⟨Ω, L, v, d⟩ with hS
  have oS : S.Ok := ⟨hL, hv, hd⟩
  have oL : (lot γ fun _ : C => S).Ok := ok_lot g0 g1 fun _ => oS
  have eL : X (lot γ fun _ : C => S) = X S := by
    refine hφ.injective ?_
    rw [H C γ (fun _ => S) g0 g1 fun _ => oS, ← Finset.sum_mul, g1, one_mul]
  -- the result of the lot is forgotten
  set κ : (Σ _ : C, Ω) → Ω → ℝ := fun z y => if z.2 = y then 1 else 0 with hκ
  have hc : IsChannel κ := ⟨fun z y => by simp only [hκ]; split_ifs <;> norm_num,
    fun z => by simp [hκ]⟩
  have hz : ∀ y, ∃ z, κ z y ≠ 0 := fun y => by
    obtain ⟨c⟩ : Nonempty C := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      rw [Finset.univ_eq_empty, Finset.sum_empty] at g1
      exact zero_ne_one g1
    exact ⟨⟨c, y⟩, by simp [hκ]⟩
  have hdz : ∀ (z : Σ _ : C, Ω) (y : Ω), κ z y ≠ 0 → d z.2 ≤ d y := fun z y hy => by
    by_cases e : z.2 = y
    · rw [e]
    · exact absurd (by simp [hκ, e]) hy
  have hN := hu (lot γ fun _ : C => S) Ω κ d oL hc hz hdz
  have oN := oL.noise hc hz hdz
  have ev : through κ (lot γ fun _ : C => S).vol = v := funext fun y => by
    show ∑ z : (Σ _ : C, Ω), γ z.1 * v z.2 * κ z y = v y
    rw [Fintype.sum_sigma]
    have e : ∀ c : C, ∑ y', γ c * v y' * κ ⟨c, y'⟩ y = γ c * v y := fun c => by simp [hκ]
    rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.sum_mul, g1, one_mul]
  have key : ∀ w, w = v → (⟨Ω, (lot γ fun _ : C => S).menu.garble κ, w, d⟩ : Situation).Ok →
      X ⟨Ω, M, v, d⟩ ≤ X ⟨Ω, (lot γ fun _ : C => S).menu.garble κ, w, d⟩ := by
    rintro w rfl hO
    refine h Ω w d M _ hv hd hM hO.menu fun i => ⟨fun c => c.1 i, funext fun y => ?_⟩
    show ∑ z : (Σ _ : C, Ω), γ z.1 * L.law (z.1.1 i) z.2 * κ z y = M.law i y
    rw [Fintype.sum_sigma]
    have e : ∀ c : C, ∑ y', γ c * L.law (c.1 i) y' * κ ⟨c, y'⟩ y = γ c * L.law (c.1 i) y :=
      fun c => by simp [hκ]
    rw [Finset.sum_congr rfl fun c _ => e c, sub fun f => L.law (f i) y,
      sum_prod_marginal r1 i fun j => L.law j y, r2 i y]
  exact ((key _ ev oN).trans hN).trans eL.le

/-- **With the other axioms the two versions say the same.**

* `hu`, `hl`: `GoalFree.AxiomUnsteered X`; `GoalFree.AxiomSeenLot X`
* `X`: the metric (implicit), with `hu`: what nobody steers adds no power, `hl`: after a seen lot
  power is a mean on some scale

The result is the equivalence. -/
theorem singlePlans_iff (hu : AxiomUnsteered X) (hl : AxiomSeenLot X) :
    AxiomSinglePlans X ↔ AxiomMorePlans X :=
  ⟨fun h => h.morePlans hu hl, fun h => h.single⟩

/-! ### The four lists -/

/-- **The power of the published note, with single plans**: the five axioms with `AxiomSinglePlans`
in the place of `AxiomMorePlans` hold exactly for `power ζ r` with `ζ ≥ 1` and `r ≥ 0`.

* `X`: the metric

The result is the equivalence. -/
theorem goalFree_single_iff (X : Situation → ℝ) :
    (AxiomUnsteered X ∧ AxiomSinglePlans X ∧ AxiomOneAfterOther X ∧ AxiomSeenLot X ∧
      AxiomLotForChoice X) ↔
    ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Situation, S.Ok → X S = power ζ r S := by
  rw [← goalFree_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨h1, h2.morePlans h1 h4, h3, h4⟩, h5⟩,
    fun h => ⟨h.unsteered, h.morePlans.single, h.oneAfterOther, h.seenLot, h.lotForChoice⟩⟩

/-- the plain mean after a seen lot is a mean on a scale.

* `h`: `GoalFree.AxiomSeenLotBits X`
* `X`: the metric (implicit), with `h`: the plain mean

The result is the axiom with some scale. -/
theorem AxiomSeenLotBits.onScale (h : AxiomSeenLotBits X) : AxiomSeenLot X :=
  ⟨id, strictMono_id, h⟩

/-- **Klyubin's empowerment, with single plans**: the six axioms with `AxiomSinglePlans` in the
place of `AxiomMorePlans` hold exactly for it.

* `X`: the metric

The result is the equivalence. -/
theorem klyubin_single_iff (X : Situation → ℝ) :
    (AxiomUnsteered X ∧ AxiomSinglePlans X ∧ AxiomOneAfterOther X ∧ AxiomSeenLotBits X ∧
      AxiomMenuOnly X ∧ AxiomOneBit X) ↔ ∀ S : Situation, S.Ok → X S = klyubin S := by
  rw [← klyubin_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2.morePlans h1 h4.onScale, h3, h4, h5, h6⟩,
    fun h => ⟨h.unsteered, h.morePlans.single, h.oneAfterOther, h.seenLotBits, h.menuOnly,
      h.oneBit⟩⟩

/-- **The version with a price on uncertainty, with single plans**: the five axioms with
`AxiomSinglePlans` in the place of `AxiomMorePlans` hold exactly for `regKlyubin ζ r` with `ζ ≥ 1`
and `r ≥ 0`.

* `X`: the metric

The result is the equivalence. -/
theorem regAxioms_single_iff (X : Situation → ℝ) :
    (AxiomUnsteered X ∧ AxiomSinglePlans X ∧ AxiomOneAfterOther X ∧ AxiomSeenLotBits X ∧
      AxiomOptionsAdd X) ↔
    ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Situation, S.Ok → X S = regKlyubin ζ r S := by
  rw [← regAxioms_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2.morePlans h1 h4.onScale, h3, h4, h5⟩,
    fun h => ⟨h.unsteered, h.morePlans.single, h.oneAfterOther, h.seenLotBits, h.optionsAdd⟩⟩

/-- **The family between them, with single plans**: the seven axioms with `AxiomSinglePlans` in the
place of `AxiomMorePlans` hold exactly for `familyPower β ζ r` with `0 ≤ β ≤ 1`, `ζ ≥ 1` and
`r ≥ 0`.

* `X`: the metric

The result is the equivalence. -/
theorem family_single_iff (X : Situation → ℝ) :
    (AxiomUnsteered X ∧ AxiomSinglePlans X ∧ AxiomOutOfReach X ∧ AxiomOneAfterOther X ∧
      AxiomOptionsAdd X ∧ AxiomSeenLot X ∧ AxiomLotNoGain X) ↔
    ∃ β ζ r : ℝ, 0 ≤ β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
      ∀ S : Situation, S.Ok → X S = familyPower β ζ r S := by
  rw [← family_iff]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ⟨⟨h1, h2.morePlans h1 h6, h3, h4, h5⟩, h6, h7⟩,
    fun ⟨h, h6, h7⟩ => ⟨h.unsteered, h.morePlans.single, h.outOfReach, h.oneAfterOther,
      h.optionsAdd, h6, h7⟩⟩

/-! ### By itself the version with single plans is weaker -/

open Classical in
/-- **Is some plan uncertain?** 1 if under some plan some outcome comes with a chance strictly
between 0 and 1, and 0 otherwise. (An example.)

* `S`: the situation

The result is 0 or 1. -/
noncomputable def someUncertain (S : Situation) : ℝ :=
  if ∃ i y, 0 < S.menu.law i y ∧ S.menu.law i y < 1 then 1 else 0

/-- **By itself the version with single plans is strictly weaker**: `someUncertain` meets it, but
not the version with lots. For a fair lot between two doors is an uncertain plan, and the two doors
alone offer none.

The result is the conjunction of the axiom and the negation. -/
theorem singlePlans_weaker : AxiomSinglePlans someUncertain ∧ ¬ AxiomMorePlans someUncertain := by
  classical
  constructor
  · intro Ω _ v d M L _ _ _ _ hs
    unfold someUncertain
    by_cases h : ∃ i y, 0 < M.law i y ∧ M.law i y < 1
    · obtain ⟨i, y, hy⟩ := h
      obtain ⟨j, hj⟩ := hs i
      rw [ite_eq_left ⟨i, y, hy⟩, ite_eq_left ⟨j, y, by rw [hj]; exact hy⟩]
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  · intro h
    have o1 : ∀ _ : Bool, (0 : ℝ) < 1 := fun _ => one_pos
    have hM : (Menu.single fun _ : Bool => (1 / 2 : ℝ)).Ok := fun _ => ⟨fun _ => by
      show (0 : ℝ) ≤ 1 / 2
      norm_num, by
      show ∑ _y : Bool, (1 / 2 : ℝ) = 1
      rw [Fintype.sum_bool]; norm_num⟩
    have hL : (⟨Bool, fun i y => if i = y then 1 else 0⟩ : Menu Bool).Ok := fun i => ⟨fun y => by
      show (0 : ℝ) ≤ if i = y then 1 else 0
      split_ifs <;> norm_num, by
      show ∑ y : Bool, (if i = y then (1 : ℝ) else 0) = 1
      simp⟩
    have h1 := h Bool (fun _ => 1) (fun _ => 0) _ _ o1 (fun _ => le_rfl) hM hL fun _ =>
      ⟨fun _ => 1 / 2, fun _ => by norm_num, by
        show ∑ _j : Bool, (1 / 2 : ℝ) = 1
        rw [Fintype.sum_bool]; norm_num, fun y => by
        show (1 / 2 : ℝ) = ∑ j : Bool, 1 / 2 * (if j = y then 1 else 0)
        simp⟩
    unfold someUncertain at h1
    rw [ite_eq_left ⟨(), true, by
      show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
      norm_num⟩, ite_eq_right fun ⟨i, y, hy⟩ => by
      have h2 : (0 : ℝ) < (if i = y then 1 else 0) ∧ (if i = y then (1 : ℝ) else 0) < 1 := hy
      split_ifs at h2 <;> norm_num at h2] at h1
    norm_num at h1

end GoalFree

end SafeAgents
