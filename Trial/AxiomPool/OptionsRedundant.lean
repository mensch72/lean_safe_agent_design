import Trial.AxiomPool.Options

/-!
# The pool of axioms: options that make each other redundant (trial, for review)

Axioms on how the options of a menu work together. The first one is known from the theory of the
preference for flexibility.

| Axiom | the note's metric | a metric that fails |
|---|---|---|
| `AxiomNoHelp` | holds | the chance of the outcome that is hardest to reach (`hardest`) |
| `AxiomCloseMenus` | holds | the number of different options |
| `AxiomChanceInclusion` | holds | the number of outcomes that can be made sure (`surely`) |
| `AxiomOverlap` | holds | the chance of the outcome that is hardest to reach |
| `AxiomAttributes` | holds | the number of options, without the logarithm |

Each verdict holds for every exponent `ζ > 0`, all volumes, and all goals that contain to stay, so
in several rounds too (`Tree.power_eq_goalPower`).

* `AxiomNoHelp`: **options that do not help a menu do not help a larger one either.**
* `AxiomCloseMenus`: **menus that are close have close power**, with the distance of Hausdorff.
* `AxiomChanceInclusion`: **if a larger menu gives more power than a part of it, then it still does
  after the same move of chance**; and if it gives equal power, that stays so too.
* `AxiomOverlap`: **the power of the options of two menus together, and that of options that both
  have, is at most the sum of the two powers.** `goals_overlap_count` is the same for the count, and
  `goals_overlap_scale` for `2^X`, there for `ζ ≥ 1`.
* `AxiomAttributes`: **where nothing depends on chance, power counts attributes**, each with its
  weight, that some option has. In the note the attributes are its goals.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `hardest`, `surely`, `Menu.Near`, `sureMenu`, the axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω : Type}

/-! ### Two other metrics, close menus, and menus of sure options -/

/-- **the chance of the outcome that is hardest to reach**, for two outcomes: a metric for a human
who needs both to be within reach.

* `M`: the menu

The result is a probability. -/
noncomputable def hardest (M : Menu Bool) : ℝ := min (M.reach true) (M.reach false)

open Classical in
/-- **the number of outcomes that the human can make sure**: a goal below the chance 1 does not
count at all.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `M`: the menu

The result is a real number. -/
noncomputable def surely [Fintype Ω] (M : Menu Ω) : ℝ := ∑ y, if M.reach y = 1 then 1 else 0

/-- **each option of the first menu has an option of the second near it**: the probabilities of the
outcomes differ by at most `d` in all.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `d`: the distance
* `M`, `L`: the menus

The result is a proposition. Both ways round it says that the menus have at most the distance `d`
of Hausdorff. -/
def Menu.Near [Fintype Ω] (d : ℝ) (M L : Menu Ω) : Prop :=
  ∀ i, ∃ j, ∑ ω, |M.law i ω - L.law j ω| ≤ d

/-- **a menu of sure options**: the human picks one of the outcomes of a set, and it comes.

* `hS`: `S.Nonempty`
* `Ω`: the outcomes (implicit)
* `S`: the outcomes to pick from, with `hS`: there is at least one

The result is a menu. -/
noncomputable def sureMenu (S : Finset Ω) (hS : S.Nonempty) : Menu Ω :=
  haveI : Nonempty S := hS.to_subtype
  { Opt := S, law := fun y => sureOf y.1 }

open Classical in
/-- a menu of sure options reaches its outcomes for sure and no others.

* `Ω`: the outcomes (implicit)
* `hS`: `S.Nonempty`
* `S`: the outcomes to pick from, with `hS`: there is at least one
* `y`: the outcome

The result is the equation. -/
theorem reach_sureMenu (S : Finset Ω) (hS : S.Nonempty) (y : Ω) :
    (sureMenu S hS).reach y = if y ∈ S then 1 else 0 := by
  have h01 : ∀ z : Ω, 0 ≤ sureOf z y ∧ sureOf z y ≤ 1 := fun z => by
    unfold sureOf
    split_ifs <;> norm_num
  obtain ⟨z, hz⟩ := hS
  split_ifs with h
  · exact le_antisymm (Menu.reach_le fun i => (h01 _).2)
      ((sureOf_self y).ge.trans ((sureMenu S ⟨z, hz⟩).le_reach y (⟨y, h⟩ : S)))
  · exact le_antisymm (Menu.reach_le fun (i : S) =>
      (sureOf_ne (y := i.1) (z := y) fun e => h (by rw [e]; exact i.2)).le)
      ((h01 z).1.trans ((sureMenu S ⟨z, hz⟩).le_reach y (⟨z, hz⟩ : S)))

variable [Fintype Ω]

/-- the options of a menu of sure options are probability laws.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hS`: `S.Nonempty`
* `S`: the outcomes to pick from, with `hS`: there is at least one

The result is the property. -/
theorem ok_sureMenu (S : Finset Ω) (hS : S.Nonempty) : (sureMenu S hS).Ok :=
  fun (i : S) => ok_sureOf i.1 ()

/-! ### The axioms -/

/-- **options that do not help a menu do not help a larger one either.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menu `M`, the options `L` that do not help it, and the options `K`
that come in addition. The result is a proposition. -/
def AxiomNoHelp (X : Menu Ω → ℝ) : Prop := ∀ M L K : Menu Ω, M.Ok → L.Ok → K.Ok →
  X (M.or L) = X M → X ((M.or L).or K) = X (M.or K)

/-- **menus that are close have close power.**

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menu `M`, the bound `ε` for the power, the bound `δ` for the distance,
and the other menu `L`. The result is a proposition. -/
def AxiomCloseMenus (X : Menu Ω → ℝ) : Prop := ∀ M : Menu Ω, M.Ok → ∀ ε > 0, ∃ δ > 0,
  ∀ L : Menu Ω, L.Ok → M.Near δ L → L.Near δ M → |X L - X M| < ε

/-- **a move of chance before the choice does not change whether a larger menu gives more power
than a part of it.** Chance decides whether the menu in question or a third one comes, and the
human sees it.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menu `L`, the smaller menu `M` whose options are mixtures of options
of `L`, the third menu `K` and the probability `c` that `K` does not come. The result is a
proposition. -/
def AxiomChanceInclusion (X : Menu Ω → ℝ) : Prop := ∀ (M L K : Menu Ω) (c : ℝ), M.Ok → L.Ok →
  K.Ok → 0 < c → c ≤ 1 → M.Within L →
    (X M < X L → X (Menu.mix c M K) < X (Menu.mix c L K)) ∧
      (X M = X L → X (Menu.mix c M K) = X (Menu.mix c L K))

/-- **options can overlap**: the power of two menus together, and that of options that both have, is
at most the sum of the two powers.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom quantifies over the menus `A` and `B` and a menu `C` whose options are in both. The result
is a proposition. -/
def AxiomOverlap (X : Menu Ω → ℝ) : Prop := ∀ A B C : Menu Ω, A.Ok → B.Ok → C.Ok → C.Sub A →
  C.Sub B → X (A.or B) + X C ≤ X A + X B

open Classical in
/-- **where nothing depends on chance, power counts attributes.** On the scale `2^(κ X)`, in some
unit of power `1/κ`, the power of a menu of sure options is the sum of the weights of the attributes
that at least one of its outcomes has.

* `Ω`: the outcomes (implicit), finitely many
* `X`: the metric of menus

The axiom asks for a number `κ > 0`, finitely many attributes `Q` with weights `l ≥ 0`, and a
relation `has` that says which outcome has which attribute; it quantifies over the sets `S` of
outcomes to pick from. The result is a proposition. -/
def AxiomAttributes (X : Menu Ω → ℝ) : Prop := ∃ (κ : ℝ) (Q : Type) (_ : Fintype Q) (l : Q → ℝ)
  (has : Q → Ω → Prop), 0 < κ ∧ (∀ q, 0 ≤ l q) ∧ ∀ (S : Finset Ω) (hS : S.Nonempty),
    (2 : ℝ) ^ (κ * X (sureMenu S hS)) = ∑ q, if ∃ y ∈ S, has q y then l q else 0

/-! ### Power as a count of goals meets them -/

/-- **options that do not help a menu do not help a larger one**, for power as a count of goals:
where an option raises no capability of the small menu, it raises none of the large one.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`: `0 < ζ`; `G.Ok`; `G.HasSure`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the goals, with `hG`, `hS`: a proper family that contains to stay

The result is the axiom. -/
theorem goals_noHelp {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.HasSure) :
    AxiomNoHelp (goalPower ζ G) := fun M L K hM hL hK h => by
  have h1 := (options_eq_goalwise hζ hG hS hM (hM.or hL) fun g => by
    rw [Menu.best_or]; exact le_max_left _ _).1 h.symm
  refine (options_eq_iff hζ hG hS ((hM.or hL).or hK) (hM.or hK)).2
    (Finset.sum_congr rfl fun g _ => ?_)
  rw [Menu.best_or, ← h1 g, Menu.best_or]

/-- a menu near another has nearly its capability for each goal.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `h`, `hu`: `Pool.Menu.Near d M L`; `∀ (ω : Ω), 0 ≤ u ω ∧ u ω ≤ 1`
* `M`, `L`: the menus
* `d`: the distance, with `h`: each option of `M` has one of `L` within it
* `u`: the goal, with `hu`: its degrees lie in [0, 1]

The result is the inequality. -/
theorem near_best {M L : Menu Ω} {d : ℝ} (h : M.Near d L) {u : Ω → ℝ}
    (hu : ∀ ω, 0 ≤ u ω ∧ u ω ≤ 1) : M.best u ≤ L.best u + d := Menu.best_le fun i => by
  obtain ⟨j, hj⟩ := h i
  have h1 : ∑ ω, M.law i ω * u ω ≤ ∑ ω, (L.law j ω * u ω + |M.law i ω - L.law j ω|) :=
    Finset.sum_le_sum fun ω _ => by
      have h2 : (M.law i ω - L.law j ω) * u ω ≤ |M.law i ω - L.law j ω| * 1 :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (hu ω).1).trans
          (mul_le_mul_of_nonneg_left (hu ω).2 (abs_nonneg _))
      linarith
  rw [Finset.sum_add_distrib] at h1
  exact h1.trans (add_le_add (L.le_best u j) hj)

/-- **menus that are close have close power**, for power as a count of goals.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`: `0 < ζ`; `G.Ok`; `G.HasSure`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the goals, with `hG`, `hS`: a proper family that contains to stay

The result is the axiom. -/
theorem goals_closeMenus {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.HasSure) :
    AxiomCloseMenus (goalPower ζ G) := fun M hM ε hε => by
  let F : (G.Goal → ℝ) → ℝ := fun c => 1 / ζ * Real.logb 2 (∑ g, G.vol g ^ (1 - ζ) * c g ^ ζ)
  have hs : Continuous fun c : G.Goal → ℝ => ∑ g, G.vol g ^ (1 - ζ) * c g ^ ζ :=
    continuous_finsetSum _ fun g _ => continuous_const.mul
      ((continuous_apply g).rpow_const fun _ => Or.inr hζ.le)
  have hF : ContinuousAt F fun g => M.best (G.util g) :=
    continuousAt_const.mul (ContinuousAt.comp (g := Real.logb 2)
      (f := fun c : G.Goal → ℝ => ∑ g, G.vol g ^ (1 - ζ) * c g ^ ζ)
      (Real.continuousAt_logb (options_count_pos ζ hG hS hM).ne') hs.continuousAt)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hF ε hε
  refine ⟨δ / 2, half_pos hδ, fun L _ h1 h2 => ?_⟩
  have h3 := @h (fun g => L.best (G.util g)) ((dist_pi_lt_iff hδ).2 fun g => by
    have h4 := near_best h1 (hG.2 g)
    have h5 := near_best h2 (hG.2 g)
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith)
  rwa [Real.dist_eq] at h3

/-- **a move of chance before the choice keeps the comparison of nested menus**, for power as a
count of goals.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`: `0 < ζ`; `G.Ok`; `G.HasSure`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the goals, with `hG`, `hS`: a proper family that contains to stay

The result is the axiom. -/
theorem goals_chanceInclusion {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.HasSure) :
    AxiomChanceInclusion (goalPower ζ G) := fun M L K c hM hL hK h0 h1 h => by
  have hA : (Menu.mix c M K).Ok := hM.mix h0.le h1 hK
  have hB : (Menu.mix c L K).Ok := hL.mix h0.le h1 hK
  have hb : ∀ g, (Menu.mix c M K).best (G.util g) ≤ (Menu.mix c L K).best (G.util g) := fun g => by
    rw [Menu.best_mix h0.le h1, Menu.best_mix h0.le h1]
    have := mul_le_mul_of_nonneg_left (h.best_le (G.util g)) h0.le
    linarith
  have key : goalPower ζ G (Menu.mix c M K) = goalPower ζ G (Menu.mix c L K)
      ↔ goalPower ζ G M = goalPower ζ G L := by
    rw [options_eq_goalwise hζ hG hS hA hB hb,
      options_eq_goalwise hζ hG hS hM hL fun g => h.best_le _]
    refine forall_congr' fun g => ?_
    rw [Menu.best_mix h0.le h1, Menu.best_mix h0.le h1, add_left_inj, mul_right_inj' h0.ne']
  refine ⟨fun hl => lt_of_le_of_ne ((options_le_iff hζ hG hS hA hB).2
    (goalCount_mono hζ.le hG hA hb)) fun e => hl.ne (key.1 e), key.2⟩

/-- **options can overlap, on the scale of the count**: the count is submodular.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hC`, `h1`: `0 < ζ`; `G.Ok`; `C.Ok`; `C.Within A`
* `h2`: `C.Within B`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the goals, with `hG`: positive volumes, degrees in [0, 1]
* `A`, `B`, `C`: the menus, with `hC`: the options of `C` are probability laws, and `h1`, `h2`: each
  of them is a mixture of options of `A`, and also one of options of `B`

The result is the inequality. -/
theorem goals_overlap_count {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) {A B C : Menu Ω}
    (hC : C.Ok) (h1 : C.Within A) (h2 : C.Within B) :
    goalCount ζ G (A.or B) + goalCount ζ G C ≤ goalCount ζ G A + goalCount ζ G B := by
  unfold goalCount
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun g _ => ?_
  have h0 : ∀ {M : Menu Ω}, M.Ok → 0 ≤ M.best (G.util g) := fun hM =>
    Menu.best_nonneg hM fun ω => (hG.2 g ω).1
  rw [Menu.best_or, ← mul_add, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hG.1 g).le _)
  rcases le_total (A.best (G.util g)) (B.best (G.util g)) with h | h
  · rw [max_eq_right h, add_comm]
    exact add_le_add (Real.rpow_le_rpow (h0 hC) (h1.best_le _) hζ.le) le_rfl
  · rw [max_eq_left h]
    exact add_le_add le_rfl (Real.rpow_le_rpow (h0 hC) (h2.best_le _) hζ.le)

/-- **options can overlap**, for power as a count of goals, in bits.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`: `0 < ζ`; `G.Ok`; `G.HasSure`
* `ζ`: the exponent, with `hζ`: positive
* `G`: the goals, with `hG`, `hS`: a proper family that contains to stay

The result is the axiom. -/
theorem goals_overlap {ζ : ℝ} (hζ : 0 < ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.HasSure) :
    AxiomOverlap (goalPower ζ G) := fun A B C hA hB hC h1 h2 => by
  have hs := goals_overlap_count hζ hG hC h1.within h2.within
  have hca := goalCount_mono hζ.le hG hC fun g => h1.within.best_le (L := A) (G.util g)
  have hcb := goalCount_mono hζ.le hG hC fun g => h2.within.best_le (L := B) (G.util g)
  have pA := options_count_pos ζ hG hS hA
  have pB := options_count_pos ζ hG hS hB
  have pC := options_count_pos ζ hG hS hC
  have pU := options_count_pos ζ hG hS (hA.or hB)
  unfold goalPower
  rw [← mul_add, ← mul_add, ← Real.logb_mul pU.ne' pC.ne', ← Real.logb_mul pA.ne' pB.ne']
  refine mul_le_mul_of_nonneg_left ((Real.logb_le_logb one_lt_two (mul_pos pU pC)
    (mul_pos pA pB)).2 ?_) (one_div_pos.2 hζ).le
  nlinarith [mul_nonneg (sub_nonneg.2 hca) (sub_nonneg.2 hcb),
    mul_le_mul_of_nonneg_right hs pC.le]

/-- a power with an exponent of at most 1 is concave: if one sum is at most another one whose two
terms lie closer together, then the same holds for the sums of the powers.

* `hu`, `hc`, `hca`, `hcb`: `0 ≤ u`; `0 ≤ c`; `c ≤ a`; `c ≤ b`
* `hs`, `h0`, `h1`: `u + c ≤ a + b`; `0 < p`; `p ≤ 1`
* `u`, `c`: the terms of the first sum, with `hu`, `hc`: not negative
* `a`, `b`: the terms of the second sum, with `hca`, `hcb`: at least `c`, and `hs`: the sum is at
  least that of `u` and `c`
* `p`: the exponent, with `h0`, `h1`: positive and at most 1

The result is the inequality. -/
theorem rpow_add_rpow_le {a b c u p : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b)
    (hs : u + c ≤ a + b) (h0 : 0 < p) (h1 : p ≤ 1) : u ^ p + c ^ p ≤ a ^ p + b ^ p := by
  rcases hca.eq_or_lt with rfl | hlt
  · rw [add_comm]
    exact add_le_add le_rfl (Real.rpow_le_rpow hu (by linarith) h0.le)
  have hS : 0 < a + b - c - c := by linarith
  have hd : u ^ p ≤ (a + b - c) ^ p := Real.rpow_le_rpow hu (by linarith) h0.le
  have hl : 0 ≤ (b - c) / (a + b - c - c) := div_nonneg (by linarith) hS.le
  have hl' : 0 ≤ (a - c) / (a + b - c - c) := div_nonneg (by linarith) hS.le
  have he : (b - c) / (a + b - c - c) + (a - c) / (a + b - c - c) = 1 := by
    rw [← add_div, div_eq_one_iff_eq hS.ne']
    ring
  have e1 : (b - c) / (a + b - c - c) * c + (a - c) / (a + b - c - c) * (a + b - c) = a := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hS.ne']
    ring
  have e2 : (a - c) / (a + b - c - c) * c + (b - c) / (a + b - c - c) * (a + b - c) = b := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hS.ne']
    ring
  have hd0 : 0 ≤ a + b - c := by linarith
  have k1 := (Real.concaveOn_rpow h0.le h1).2 (Set.mem_Ici.2 hc) (Set.mem_Ici.2 hd0) hl hl' he
  have k2 := (Real.concaveOn_rpow h0.le h1).2 (Set.mem_Ici.2 hc) (Set.mem_Ici.2 hd0) hl' hl
    ((add_comm _ _).trans he)
  simp only [smul_eq_mul] at k1 k2
  rw [e1] at k1
  rw [e2] at k2
  have k3 := add_le_add k1 k2
  have k4 : (b - c) / (a + b - c - c) * c ^ p + (a - c) / (a + b - c - c) * (a + b - c) ^ p
      + ((a - c) / (a + b - c - c) * c ^ p + (b - c) / (a + b - c - c) * (a + b - c) ^ p)
      = ((b - c) / (a + b - c - c) + (a - c) / (a + b - c - c)) * (c ^ p + (a + b - c) ^ p) := by
    ring
  rw [k4, he, one_mul] at k3
  linarith

/-- **options can overlap, on the scale `2^X`**, for power as a count of goals with an exponent of
at least 1: there `2^X` is the count to the power `1/ζ`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hG`, `hS`: `1 ≤ ζ`; `G.Ok`; `G.HasSure`
* `ζ`: the exponent, with `hζ`: at least 1
* `G`: the goals, with `hG`, `hS`: a proper family that contains to stay

The result is the axiom for this scale. -/
theorem goals_overlap_scale {ζ : ℝ} (hζ : 1 ≤ ζ) {G : Goals Ω} (hG : G.Ok) (hS : G.HasSure) :
    AxiomOverlap fun M => (2 : ℝ) ^ goalPower ζ G M := fun A B C hA hB hC h1 h2 => by
  have h0 : 0 < ζ := one_pos.trans_le hζ
  have e : ∀ {M : Menu Ω}, M.Ok → (2 : ℝ) ^ goalPower ζ G M = goalCount ζ G M ^ (1 / ζ) :=
    fun hM => by
      rw [goalPower, mul_comm, Real.rpow_mul two_pos.le, Real.rpow_logb two_pos (by norm_num)
        (options_count_pos ζ hG hS hM)]
  beta_reduce
  rw [e (hA.or hB), e hA, e hB, e hC]
  exact rpow_add_rpow_le (options_count_pos ζ hG hS (hA.or hB)).le
    (options_count_pos ζ hG hS hC).le
    (goalCount_mono h0.le hG hC fun g => h1.within.best_le (L := A) (G.util g))
    (goalCount_mono h0.le hG hC fun g => h2.within.best_le (L := B) (G.util g))
    (goals_overlap_count h0 hG hC h1.within h2.within) (one_div_pos.2 h0)
    ((div_le_one h0).2 hζ)

/-- **the note's metric meets the four axioms.**

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: between 0 and 1

The result is their conjunction. -/
theorem note_redundant {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) :
    AxiomNoHelp (noteMenu ζ w t) ∧ AxiomCloseMenus (noteMenu ζ w t) ∧
      AxiomChanceInclusion (noteMenu ζ w t) ∧ AxiomOverlap (noteMenu ζ w t) :=
  have hG := stepGoals_ok hw ht
  have hS := options_stays_step w t
  ⟨goals_noHelp hζ hG hS, goals_closeMenus hζ hG hS, goals_chanceInclusion hζ hG hS,
    goals_overlap hζ hG hS⟩

/-- **where nothing depends on chance, the note's metric counts attributes**: they are its goals. To
stay has the weight 1 and is shared by all outcomes; to reach the waypoint `y` has the weight
`w_y^(1−ζ) t_y^ζ` and is an attribute of `y` alone. The unit is `1/ζ`.

* `Ω`: the outcomes (implicit)
* `[Fintype Ω]`: `Ω` is finite
* `hζ`, `hw`, `ht`: `0 < ζ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y ∧ t y ≤ 1`
* `ζ`: the exponent, with `hζ`: positive
* `w`: the volumes, with `hw`: positive
* `t`: the discount factors, with `ht`: between 0 and 1

The result is the axiom. -/
theorem note_attributes {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} (hw : ∀ y, 0 < w y)
    (ht : ∀ y, 0 ≤ t y ∧ t y ≤ 1) : AxiomAttributes (noteMenu ζ w t) := by
  classical
  refine ⟨ζ, Option Ω, inferInstance, fun q => q.elim 1 fun y => w y ^ (1 - ζ) * t y ^ ζ,
    fun q z => ∀ y, q = some y → z = y, hζ, fun q => ?_, fun S hS => ?_⟩
  · cases q with
    | none => exact zero_le_one
    | some y => exact mul_nonneg (Real.rpow_nonneg (hw y).le _) (Real.rpow_nonneg (ht y).1 _)
  · have hM := ok_sureMenu S hS
    have h1 : (2 : ℝ) ^ (ζ * noteMenu ζ w t (sureMenu S hS)) = _ :=
      two_rpow_goalPower hζ.ne' (options_count_pos ζ (stepGoals_ok hw ht)
        (options_stays_step w t) hM)
    rw [h1, goalCount_step ζ w (fun y => (ht y).1) hM, Fintype.sum_option]
    congr 1
    · obtain ⟨y, hy⟩ := hS
      exact (ite_eq_left ⟨y, hy, fun z hz => by simp at hz⟩).symm
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [reach_sureMenu]
      by_cases h : y ∈ S
      · rw [ite_eq_left h, mul_one]
        exact (ite_eq_left ⟨y, h, fun z hz => Option.some.inj hz⟩).symm
      · rw [ite_eq_right h, mul_zero, Real.zero_rpow hζ.ne', mul_zero]
        exact (ite_eq_right fun ⟨z, hz, h2⟩ => h (h2 y rfl ▸ hz)).symm

/-! ### Metrics that fail -/

/-- **the chance of the outcome that is hardest to reach fails two axioms**: for two outcomes that
are both needed, two options can help together where neither helps alone.

The result is the conjunction of the two negations. -/
theorem hardest_fails : ¬ AxiomNoHelp hardest ∧ ¬ AxiomOverlap hardest := by
  have hE : (Menu.single fun _ : Bool => (1 / 2 : ℝ)).Ok :=
    Menu.ok_single (fun _ => by norm_num) (by norm_num)
  have hT := ok_sureOf true
  have hF := ok_sureOf false
  have a1 : sureOf true true = 1 := sureOf_self true
  have a2 : sureOf true false = 0 := sureOf_ne (by simp)
  have a3 : sureOf false true = 0 := sureOf_ne (by simp)
  have a4 : sureOf false false = 1 := sureOf_self false
  constructor
  · intro H
    have h := H _ _ _ hE hT hF (by
      simp only [hardest, reach_or, reach_single, a1, a2]
      norm_num)
    simp only [hardest, reach_or, reach_single, a1, a2, a3, a4] at h
    norm_num at h
  · intro H
    have h := H _ _ _ (hE.or hT) (hE.or hF) hE (fun i => ⟨Sum.inl i, rfl⟩)
      fun i => ⟨Sum.inl i, rfl⟩
    simp only [hardest, reach_or, reach_single, a1, a2, a3, a4] at h
    norm_num at h

/-- **the number of different options jumps**: a second option as near as one likes to the first
counts fully.

The result is the negation. -/
theorem lawCount_jumps : ¬ AxiomCloseMenus (lawCount (Ω := Bool)) := fun H => by
  obtain ⟨δ, hδ, h⟩ := H _ (ok_sureOf true) 1 one_pos
  set x := min 1 (δ / 2) with hx
  have h0 : 0 < x := lt_min one_pos (half_pos hδ)
  have h1 : x ≤ 1 := min_le_left _ _
  have h2 : 2 * x ≤ δ := by linarith [min_le_right 1 (δ / 2)]
  have hp := ok_between (ok_sureOf false) (ok_sureOf true) h0.le h1
  have a1 : sureOf true true = 1 := sureOf_self true
  have a2 : sureOf true false = 0 := sureOf_ne (by simp)
  have a3 : sureOf false true = 0 := sureOf_ne (by simp)
  have a4 : sureOf false false = 1 := sureOf_self false
  have h0' : ∑ ω, |sureOf true ω - sureOf true ω| ≤ δ := by simpa using hδ.le
  have h4 : ∑ ω, |(x * sureOf false ω + (1 - x) * sureOf true ω) - sureOf true ω| = 2 * x := by
    rw [Fintype.sum_bool, a1, a2, a3, a4, show x * 0 + (1 - x) * 1 - 1 = -x by ring,
      show x * 1 + (1 - x) * 0 - 0 = x by ring, abs_neg, abs_of_pos h0]
    ring
  have h3 := h ((Menu.single (sureOf true)).add
      fun ω => x * sureOf false ω + (1 - x) * sureOf true ω)
    ((ok_sureOf true).add (hp ()).1 (hp ()).2) (fun _ => ⟨some (), h0'⟩)
    fun (i : Option Unit) => ⟨(), by
      cases i with
      | none => exact h4.le.trans h2
      | some i => exact h0'⟩
  have hr : (Set.range (Menu.single (sureOf true)).law).ncard = 1 := by
    have : Set.range (Menu.single (sureOf true)).law = {sureOf true} := Set.range_const (ι := Unit)
    rw [this, Set.ncard_singleton]
  rw [lawCount_add fun i e => ?_, lawCount, hr, Nat.cast_one, Real.logb_one, sub_zero,
    one_add_one_eq_two, Real.logb_self_eq_one one_lt_two, abs_one] at h3
  · exact lt_irrefl _ h3
  · have h5 : sureOf true true = x * sureOf false true + (1 - x) * sureOf true true :=
      congrFun e true
    rw [a1, a3] at h5
    linarith

/-- **the number of outcomes that can be made sure does not survive a move of chance**: after it
nothing may be sure any more.

The result is the negation. -/
theorem surely_fails : ¬ AxiomChanceInclusion (surely (Ω := Bool)) := fun H => by
  have hE : (Menu.single fun _ : Bool => (1 / 2 : ℝ)).Ok :=
    Menu.ok_single (fun _ => by norm_num) (by norm_num)
  have hA := (ok_sureOf true).add (ok_sureOf false ()).1 (ok_sureOf false ()).2
  have a1 : sureOf true true = 1 := sureOf_self true
  have a2 : sureOf true false = 0 := sureOf_ne (by simp)
  have a3 : sureOf false true = 0 := sureOf_ne (by simp)
  have a4 : sureOf false false = 1 := sureOf_self false
  have h := (H (Menu.single (sureOf true)) ((Menu.single (sureOf true)).add (sureOf false)) _
    (1 / 2) (ok_sureOf true) hA hE (by norm_num) (by norm_num)
    (Menu.Sub.within fun _ => ⟨some (), rfl⟩)).1 (by
      simp only [surely, Fintype.sum_bool, reach_add, reach_single, a1, a2, a3, a4]
      norm_num)
  have hm : ∀ (M L : Menu Bool) (y : Bool), (Menu.mix (1 / 2) M L).reach y
      = 1 / 2 * M.reach y + (1 - 1 / 2) * L.reach y := reach_mix (by norm_num) (by norm_num)
  simp only [surely, Fintype.sum_bool, hm, reach_add, reach_single, a1, a2, a3, a4] at h
  norm_num at h

/-- **the number of options, without the logarithm, counts no attributes** if there are three
outcomes: each new option would add more than the last one, in every unit.

The result is the negation. -/
theorem options_not_attributes :
    ¬ AxiomAttributes fun M : Menu (Fin 3) => (Fintype.card M.Opt : ℝ) := by
  classical
  rintro ⟨κ, Q, hQ, l, has, hκ, hl, h⟩
  have hc : ∀ (S : Finset (Fin 3)) (hS : S.Nonempty), Fintype.card (sureMenu S hS).Opt = S.card :=
    fun S hS => (Fintype.card_congr (Equiv.refl S)).trans (Fintype.card_coe S)
  have h1 := h {0} (by simp)
  have h2 := h {0, 1} (by simp)
  have h3 := h {0, 2} (by simp)
  have h4 := h {0, 1, 2} (by simp)
  simp only [hc] at h1 h2 h3 h4
  have key : (2 : ℝ) ^ (κ * (({0, 1, 2} : Finset (Fin 3)).card : ℝ))
      + (2 : ℝ) ^ (κ * (({0} : Finset (Fin 3)).card : ℝ))
      ≤ (2 : ℝ) ^ (κ * (({0, 1} : Finset (Fin 3)).card : ℝ))
        + (2 : ℝ) ^ (κ * (({0, 2} : Finset (Fin 3)).card : ℝ)) := by
    rw [h1, h2, h3, h4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have := hl q
    by_cases b0 : has q 0 <;> by_cases b1 : has q 1 <;> by_cases b2 : has q 2 <;>
      simp [b0, b1, b2, this]
  have c1 : ({0} : Finset (Fin 3)).card = 1 := by decide
  have c2 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  have c3 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have c4 : ({0, 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [c1, c2, c3, c4] at key
  have hx : 1 < (2 : ℝ) ^ κ := Real.one_lt_rpow one_lt_two hκ
  have hp : ∀ n : ℕ, (2 : ℝ) ^ (κ * (n : ℝ)) = ((2 : ℝ) ^ κ) ^ n := fun n => by
    rw [Real.rpow_mul zero_le_two, Real.rpow_natCast]
  rw [hp, hp, hp] at key
  nlinarith [mul_pos (zero_lt_one.trans hx) (mul_pos (sub_pos.2 hx) (sub_pos.2 hx))]

end Pool

end SafeAgents
