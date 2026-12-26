import Trial.AxiomPool.ChannelsLoss
import Trial.AxiomPool.Rewriting

/-!
# The pool of axioms without goals: does only the end count? (trial, for review)

| Axiom | the note's metric, for `ζ > 0` | another reading |
|---|---|---|
| `AxiomEndsOnly` | fails | `AxiomRewrite` (`Rewriting.lean`) holds |

* `AxiomEndsOnly`: **power depends only on what the person can bring about at the end.** The case of
  two rounds without waiting: the person goes to a stop-over, and from there to an end. If the plans
  bring about the same laws of the end in two such situations, the powers are equal.
* The note's metric fails it, for every positive `ζ` and every discount rate: each stop-over is a
  goal of its own, so two ways to the same end count for more than one (`count_viaTree`).
* The reading in which "what the person can bring about" is the whole course of events, with its
  stop-overs, is `AxiomRewrite`; the note's metric meets it (`power_rewrite`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `viaTree`, `endsMenu`, `AxiomEndsOnly`.
-/

namespace SafeAgents

namespace Pool

variable {Y E : Type} [Fintype Y] [Fintype E]

/-- **two rounds without waiting**: to a stop-over, and from there to an end.

* `E`: the outcomes (implicit)
* `[Fintype Y]`, `[Fintype E]`: `Y` is finite; `E` is finite
* `Y`: the stop-overs, `E`: the ends, finitely many (implicit)
* `M`: the menu of the first round, on the stop-overs
* `w`: the volumes of the stop-overs
* `N`: the menu of the second round, for each stop-over
* `v`: the volumes of the ends

The result is a tree. -/
noncomputable def viaTree (M : Menu Y) (w : Y → ℝ) (N : Y → Menu E) (v : E → ℝ) : Tree :=
  .round Y M w (fun _ => 0) fun y => Tree.oneRound (N y) v fun _ => 0

open Classical in
/-- **what the plans of two rounds bring about at the end.** A plan is an option of the first round,
and an option of the second round for each stop-over.

* `E`: the outcomes (implicit)
* `[Fintype Y]`: `Y` is finite
* `Y`: the stop-overs, `E`: the ends, finitely many (implicit)
* `M`: the menu of the first round, on the stop-overs
* `N`: the menu of the second round, for each stop-over

The result is a menu on the ends. -/
noncomputable def endsMenu (M : Menu Y) (N : Y → Menu E) : Menu E where
  Opt := M.Opt × ∀ y, (N y).Opt
  law := fun s e => ∑ y, M.law s.1 y * (N y).law (s.2 y) e

/-- **power depends only on what the person can bring about at the end**: if the plans of two
situations bring about the same laws of the end (up to lotteries among plans), the powers are equal.

* `X`: the metric

The axiom quantifies over the stop-overs `Y`, `Y'` and the ends `E`, the menus `M`, `M'` of the
first round, the volumes `w`, `w'` of the stop-overs, the menus `N`, `N'` of the second round, and
the volumes `v` of the ends, which are the same in both. The result is a proposition. -/
def AxiomEndsOnly (X : Tree → ℝ) : Prop := ∀ (Y Y' E : Type) [Fintype Y] [Fintype Y'] [Fintype E]
  (M : Menu Y) (w : Y → ℝ) (N : Y → Menu E) (M' : Menu Y') (w' : Y' → ℝ) (N' : Y' → Menu E)
  (v : E → ℝ), (viaTree M w N v).Ok → (viaTree M' w' N' v).Ok →
    (endsMenu M N).Within (endsMenu M' N') → (endsMenu M' N').Within (endsMenu M N) →
      X (viaTree M w N v) = X (viaTree M' w' N' v)

/-- **the count of a choice among sure stop-overs on the way to the only end**: 1 for staying, and 2
for each stop-over, to go there and stay, and to go on to the end. All volumes are 1.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `ζ`: the exponent
* `r`: the discount rate
* `B`: the stop-overs, finite and not empty

The result is the pair: the tree is in order, and its count is `1 + 2 |B|`. -/
theorem count_viaTree (ζ r : ℝ) (B : Type) [Fintype B] [Nonempty B] :
    (viaTree (pickOne B) (fun _ => 1) (fun _ => sureUnit) fun _ => 1).Ok ∧
      (viaTree (pickOne B) (fun _ => 1) (fun _ => sureUnit) fun _ => 1).count ζ r
        = 1 + 2 * Fintype.card B := by
  have hd : expFactor r 0 = 1 := by simp [expFactor]
  have hu : ∀ e, sureUnit.reach e = 1 := fun _ => reach_eq_one sureUnit_ok ⟨(), rfl⟩
  refine ⟨⟨(pickOne_ok B).1, fun _ => one_pos, fun _ => le_rfl, fun _ => ⟨sureUnit_ok,
    fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩⟩, ?_⟩
  show 1 + ∑ y : B, (1 : ℝ) ^ (1 - ζ) * (expFactor r 0 * (pickOne B).reach y) ^ ζ
    * (1 + ∑ e : Unit, (1 : ℝ) ^ (1 - ζ) * (expFactor r 0 * sureUnit.reach e) ^ ζ * 1) = _
  simp only [hd, hu, (pickOne_ok B).2, mul_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
    Fintype.card_unit, nsmul_eq_mul]
  push_cast
  ring

/-- **the note's metric does not depend on the end alone**, for every positive `ζ` and every
discount rate: with two stop-overs on the way to the only end the count is 5, with one it is 3.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive
* `r`: the discount rate

The result is the negation of the axiom. -/
theorem not_power_endsOnly {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : ¬ AxiomEndsOnly (Tree.power ζ r) := by
  intro H
  have hl : ∀ (B : Type) [Fintype B] [Nonempty B] (s),
      (endsMenu (pickOne B) fun _ => sureUnit).law s = fun _ => 1 := fun B _ _ s => by
    funext e
    show ∑ y, (pickOne B).law s.1 y * 1 = 1
    rw [← Finset.sum_mul, ((pickOne_ok B).1 s.1).2, one_mul]
  have hw : ∀ (B B' : Type) [Fintype B] [Nonempty B] [Fintype B'] [Nonempty B'],
      (endsMenu (pickOne B) fun _ => sureUnit).Within (endsMenu (pickOne B') fun _ => sureUnit) :=
    fun B B' _ _ _ _ => Menu.Sub.within fun s =>
      ⟨Classical.arbitrary _, (hl B' _).trans (hl B s).symm⟩
  obtain ⟨o2, c2⟩ := count_viaTree ζ r Bool
  obtain ⟨o1, c1⟩ := count_viaTree ζ r Unit
  have h := (Tree.power_eq_iff hζ r o2 o1).1 (H Bool Unit Unit _ _ _ _ _ _ _ o2 o1 (hw Bool Unit)
    (hw Unit Bool))
  rw [c2, c1, Fintype.card_bool, Fintype.card_unit] at h
  norm_num at h

end Pool

end SafeAgents
