import Trial.AxiomPool.ChannelsMixtures
import Trial.AxiomPool.GeneralRounds

/-!
# The pool of axioms without goals: a small change of the chances of a game (trial, for review)

`ChannelsMixtures.lean` states for a choice in one round that a small change of the chances changes
power by little. Here the chances of all rounds of a game change.

| Axiom | the note's metric, for `ζ > 0` and every `r` | another version |
|---|---|---|
| `AxiomProportionRounds` | holds exactly for `ζ ≥ 1` | fails for the note's formula with `ζ < 1` |

* `AxiomProportionRounds`: **a change of the chances by at most `ε` changes power by at most a
  constant times `ε`.** The chances may change in every round, by at most `ε` in total for each
  option. The constant may depend on the form of the game (`GameForm`: rounds, options, landings,
  volumes and times), so also on the number of rounds, but not on the chances.

Every game has a form (`GameForm.exists_form`), and the axiom implies the one for one round
(`AxiomProportionRounds.oneRound`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `GameForm`, `GameForm.Chances`, `GameForm.tree`, `GameForm.Near`, the axiom.
-/

namespace SafeAgents

namespace Pool

/-- **a game without its chances**: the options and the landings of each round, the volumes and the
waiting times of the landings, and the form of the game after each landing. -/
inductive GameForm : Type 1
  /-- the end: nothing comes any more -/
  | stop : GameForm
  /-- one round.

  * `[Fintype B]`, `[Nonempty B]`, `[Fintype Y]`: `B` is finite; `B` is not empty; `Y` is finite
  * `B`: the options, finite and not empty
  * `Y`: the landings, finitely many
  * `w`: the volumes
  * `d`: the waiting times
  * `next`: the form of the game after each landing -/
  | round (B Y : Type) [Fintype B] [Nonempty B] [Fintype Y] (w d : Y → ℝ)
      (next : Y → GameForm) : GameForm

namespace GameForm

/-- **the chances of a form**: for each round a law of the landing for each option.

The argument is the form; the result is a type. It does not ask that the laws are probability
laws. -/
def Chances : GameForm → Type
  | .stop => Unit
  | @round B Y _ _ _ _ _ next => (B → Y → ℝ) × ∀ y, (next y).Chances

/-- **the game with a given form and given chances.**

The arguments are the form and the chances; the result is a game.

* `F`: the form -/
def tree : (F : GameForm) → F.Chances → Tree
  | .stop, _ => .stop
  | @round _ Y _ _ _ w d next, κ => .round Y (acts κ.1) w d fun y => (next y).tree (κ.2 y)

/-- **two games of the same form have chances that differ by little**: in every round and for every
option the probabilities differ by at most `ε` in total.

* `F`: the form
* `ε`: the bound
* the other arguments are the form and the chances of the two games

The result is a proposition. -/
def Near (ε : ℝ) : (F : GameForm) → F.Chances → F.Chances → Prop
  | .stop, _, _ => True
  | @round _ _ _ _ _ _ _ next, κ, κ' => (∀ b, ∑ y, |κ.1 b y - κ'.1 b y| ≤ ε) ∧
      ∀ y, (next y).Near ε (κ.2 y) (κ'.2 y)

/-- the relation is symmetric.

* `h`: `Pool.GameForm.Near ε F κ κ'`
* `ε`: the bound (implicit)
* `F`: the form
* `κ`, `κ'`: the chances (implicit), with `h`: they differ by little

The result is the relation the other way round. -/
theorem near_symm {ε : ℝ} (F : GameForm) {κ κ' : F.Chances} (h : F.Near ε κ κ') :
    F.Near ε κ' κ := by
  induction F with
  | stop => trivial
  | round B Y w d next ih =>
    exact ⟨fun b => by simpa only [abs_sub_comm] using h.1 b, fun y => ih y (h.2 y)⟩

/-- **every game has a form.**

* `T`: the game

The result: a form and chances that give this game. -/
theorem exists_form (T : Tree) : ∃ (F : GameForm) (κ : F.Chances), F.tree κ = T := by
  induction T with
  | stop => exact ⟨.stop, (), rfl⟩
  | round Y M w d next ih =>
    choose F κ h using ih
    exact ⟨.round M.Opt Y w d F, (M.law, κ), congrArg (Tree.round Y M w d) (funext h)⟩

/-- **the count of a game changes at most in proportion to its chances**, for `ζ ≥ 1`.

* `hζ`: `1 ≤ ζ`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the discount rate
* `F`: the form

The result: numbers `U` and `K`, not negative, such that for all chances the count is at most `U`,
and at most the count for other chances plus `K ε`, if the chances differ by at most `ε`. -/
theorem count_near {ζ : ℝ} (hζ : 1 ≤ ζ) (r : ℝ) (F : GameForm) : ∃ U K : ℝ, 0 ≤ U ∧ 0 ≤ K ∧
    ∀ κ, (F.tree κ).Ok → (F.tree κ).count ζ r ≤ U ∧ ∀ κ' ε, 0 ≤ ε → (F.tree κ').Ok →
      F.Near ε κ κ' → (F.tree κ).count ζ r ≤ (F.tree κ').count ζ r + K * ε := by
  have hz : 0 ≤ ζ := zero_le_one.trans hζ
  induction F with
  | stop =>
    exact ⟨1, 0, zero_le_one, le_rfl, fun _ _ => ⟨le_rfl, fun _ ε _ _ _ => by
      rw [zero_mul, add_zero]
      exact le_rfl⟩⟩
  | round B Y w d next ih =>
    choose U K hU hK h using ih
    have ha : ∀ y, 0 ≤ |w y ^ (1 - ζ) * expFactor r (d y) ^ ζ| := fun y => abs_nonneg _
    refine ⟨1 + ∑ y, |w y ^ (1 - ζ) * expFactor r (d y) ^ ζ| * U y,
      ∑ y, |w y ^ (1 - ζ) * expFactor r (d y) ^ ζ| * (K y + ζ * U y),
      add_nonneg zero_le_one (Finset.sum_nonneg fun y _ => mul_nonneg (ha y) (hU y)),
      Finset.sum_nonneg fun y _ => mul_nonneg (ha y) (add_nonneg (hK y) (mul_nonneg hz (hU y))),
      fun κ hκ => ?_⟩
    have f : ∀ κ : (round B Y w d next).Chances, ((round B Y w d next).tree κ).Ok → ∀ y,
        Tree.factor ζ r (acts κ.1) w d y
          = |w y ^ (1 - ζ) * expFactor r (d y) ^ ζ| * (acts κ.1).reach y ^ ζ := fun κ hκ y => by
      have p : 0 ≤ expFactor r (d y) := (Real.exp_pos _).le
      rw [Tree.factor, Real.mul_rpow p (Menu.reach_nonneg hκ.1 y), ← mul_assoc,
        abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (hκ.2.1 y).le _) (Real.rpow_nonneg p _))]
    have v0 := fun y => (Tree.count_pos ζ r (hκ.2.2.2 y)).le
    constructor
    · refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => ?_)
      show Tree.factor ζ r (acts κ.1) w d y * _ ≤ _
      rw [f κ hκ y, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (v0 y) (Real.rpow_le_one
        (Menu.reach_nonneg hκ.1 y) (Menu.reach_le_one hκ.1 y) hz)).trans
          (h y (κ.2 y) (hκ.2.2.2 y)).1) (ha y)
    · intro κ' ε hε hκ' hn
      show 1 + ∑ y, Tree.factor ζ r (acts κ.1) w d y * _
        ≤ 1 + ∑ y, Tree.factor ζ r (acts κ'.1) w d y * _ + _ * ε
      rw [Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
      refine add_le_add le_rfl (Finset.sum_le_sum fun y _ => ?_)
      rw [f κ hκ y, f κ' hκ' y]
      have hr : (acts κ.1).reach y ≤ (acts κ'.1).reach y + ε := Menu.reach_le fun b => by
        have a1 : κ'.1 b y ≤ (acts κ'.1).reach y := (acts κ'.1).le_reach y b
        have a2 := (Finset.single_le_sum (f := fun y => |κ.1 b y - κ'.1 b y|)
          (fun y _ => abs_nonneg _) (Finset.mem_univ y)).trans (hn.1 b)
        have a3 := le_abs_self (κ.1 b y - κ'.1 b y)
        show κ.1 b y ≤ _
        linarith
      have p := Menu.reach_nonneg hκ'.1 y
      have s1 := mul_le_mul_of_nonneg_right (pow_rate hζ (Menu.reach_nonneg hκ.1 y)
        (Menu.reach_le_one hκ.1 y) p hε hr) (v0 y)
      have s2 := mul_le_mul_of_nonneg_left ((h y _ (hκ.2.2.2 y)).2 (κ'.2 y) ε hε (hκ'.2.2.2 y)
        (hn.2 y)) (Real.rpow_nonneg p ζ)
      have s3 := mul_le_of_le_one_left (mul_nonneg (hK y) hε)
        (Real.rpow_le_one p (Menu.reach_le_one hκ'.1 y) hz)
      have s4 := mul_le_mul_of_nonneg_left (h y _ (hκ.2.2.2 y)).1 (mul_nonneg hz hε)
      rw [mul_assoc, mul_assoc, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) (ha y)

end GameForm

/-- **a change of the chances of a game by at most `ε` changes power by at most a constant times
`ε`.** For each form of a game there is one constant; the probabilities may change for every option
of every round, by at most `ε` in total for each.

* `X`: the metric

The axiom quantifies over the form `F`, the chances `κ`, `κ'` of two games in order of this form,
and the bound `ε`. The result is a proposition. -/
def AxiomProportionRounds (X : Tree → ℝ) : Prop := ∀ F : GameForm, ∃ L : ℝ, ∀ (κ κ' : F.Chances)
  (ε : ℝ), 0 ≤ ε → (F.tree κ).Ok → (F.tree κ').Ok → F.Near ε κ κ' →
    |X (F.tree κ) - X (F.tree κ')| ≤ L * ε

/-- **the axiom for games implies the one for one round.**

* `H`, `hr`: `Pool.AxiomProportionRounds X`; `0 ≤ r`
* `X`: the metric on games (implicit), with `H`: it meets the axiom
* `r`: the discount rate (implicit), with `hr`: not negative

The result: the metric, read on one round, meets the axiom for one round. -/
theorem AxiomProportionRounds.oneRound {X : Tree → ℝ} (H : AxiomProportionRounds X) {r : ℝ}
    (hr : 0 ≤ r) : AxiomProportion (onOneRound r X) := fun B Ω _ _ _ w t hw ht => by
  obtain ⟨L, hL⟩ := H (.round B Ω w (fun y => timeFor r (t y)) fun _ => .stop)
  exact ⟨L, fun κ κ' ε hκ hκ' he => hL (κ, fun _ => ()) (κ', fun _ => ()) ε
    ((Finset.sum_nonneg fun y _ => abs_nonneg _).trans (he (Classical.arbitrary B)))
    (ok_oneRound hr hw ht hκ) (ok_oneRound hr hw ht hκ') ⟨he, fun _ => trivial⟩⟩

/-- **the note's metric changes in proportion to the chances of a game exactly for `ζ ≥ 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate

The result is the equivalence. -/
theorem proportionRounds_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomProportionRounds (Tree.power ζ r) ↔ 1 ≤ ζ := by
  constructor
  · intro H
    by_contra hc
    refine hc ((proportion_iff hζ).1 fun B Ω _ _ _ w t hw ht => ?_)
    have h1 : 1 - ζ ≠ 0 := by linarith [not_le.1 hc]
    obtain ⟨L, hL⟩ := H (.round B Ω (fun y => w y * t y ^ (ζ / (1 - ζ))) (fun _ => 0)
      fun _ => .stop)
    have hw' : ∀ y, 0 < w y * t y ^ (ζ / (1 - ζ)) := fun y =>
      mul_pos (hw y) (Real.rpow_pos_of_pos (ht y).1 _)
    have e : ∀ κ : B → Ω → ℝ, (acts κ).Ok → noteMetric ζ Ω w t (acts κ)
        = (Tree.oneRound (acts κ) (fun y => w y * t y ^ (ζ / (1 - ζ))) fun _ => 0).power ζ r :=
        fun κ hκ => by
      rw [power_now ζ r hκ]
      show 1 / ζ * Real.logb 2 _ = 1 / ζ * Real.logb 2 _
      rw [goalCount_step ζ w (fun y => (ht y).1.le) hκ, goalCount_step ζ _
        (fun _ => zero_le_one) hκ]
      congr 3
      refine Finset.sum_congr rfl fun y _ => ?_
      have p := Menu.reach_nonneg hκ y
      rw [Real.mul_rpow (hw y).le (Real.rpow_nonneg (ht y).1.le _), ← Real.rpow_mul (ht y).1.le,
        div_mul_cancel₀ _ h1, one_mul, Real.mul_rpow (ht y).1.le p, mul_assoc]
    refine ⟨L, fun κ κ' ε hκ hκ' he => ?_⟩
    rw [e κ hκ, e κ' hκ']
    exact hL (κ, fun _ => ()) (κ', fun _ => ()) ε
      ((Finset.sum_nonneg fun y _ => abs_nonneg _).trans (he (Classical.arbitrary B)))
      ⟨hκ, hw', fun _ => le_rfl, fun _ => trivial⟩ ⟨hκ', hw', fun _ => le_rfl, fun _ => trivial⟩
      ⟨he, fun _ => trivial⟩
  · intro h F
    obtain ⟨U, K, -, hK, H⟩ := F.count_near h r
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have key : ∀ (κ κ' : F.Chances) (ε : ℝ), 0 ≤ ε → (F.tree κ).Ok → (F.tree κ').Ok →
        F.Near ε κ κ' → (F.tree κ).power ζ r - (F.tree κ').power ζ r
          ≤ 1 / ζ * (K / Real.log 2) * ε := fun κ κ' ε hε hκ hκ' hn => by
      have hV := Tree.one_le_count ζ r hκ
      have hV' := Tree.one_le_count ζ r hκ'
      have k := (H κ hκ).2 κ' ε hε hκ' hn
      have hKε := mul_nonneg hK hε
      rw [Tree.power, Tree.power, ← mul_sub, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.2 hζ).le
      rw [← Real.logb_div (by linarith) (by linarith), Real.logb, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hl.le
      refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
      nlinarith
    refine ⟨1 / ζ * (K / Real.log 2), fun κ κ' ε hε hκ hκ' hn => abs_le.2 ⟨?_, ?_⟩⟩
    · linarith [key κ' κ ε hε hκ' hκ (F.near_symm hn)]
    · exact key κ κ' ε hε hκ hκ' hn

end Pool

end SafeAgents
