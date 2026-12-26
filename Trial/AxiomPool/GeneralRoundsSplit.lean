import Trial.AxiomPool.ChannelsNumbers
import Trial.AxiomPool.GeneralRounds

/-!
# The pool of axioms without goals: split and separate landings in a game (trial, for review)

`ChannelsSplit.lean` and `ChannelsNumbers.lean` state three axioms for a choice in one round. Here
they are stated for a game of several rounds, with any games after the landings.

| Axiom | the note's metric, for `ζ > 0` and every `r` | another version |
|---|---|---|
| `AxiomReliableRounds` | holds exactly for `ζ > 1` | fails for the number of landings in reach |
| `AxiomUnreachableRounds` | holds | fails if all sets of landings are goals |
| `AxiomApartRounds` | holds | fails for the highest probability of a landing |

* `AxiomReliableRounds`: **two sure landings give more power than two lotteries.** A landing that
  can be reached, at any place of the game, is split by a lot that nobody influences. Each part
  keeps the volume and the time of the landing and the game after it, and comes less surely. This
  lowers power.
* `AxiomUnreachableRounds`: **landings that the person can never reach change nothing**, at any
  places of the game, and whatever would come after them.
* `AxiomApartRounds`: **the powers of two separate sets of options add up** on one fixed scale. The
  person makes one move, and with it chooses between the options of two games; the landings of the
  two games are different, and any games come after them. For the note's metric the scale is
  `2^(ζ X) − 1`.

Each axiom implies the one for one round (`splitRounds_oneRound`).

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Tree.SplitUp`, `Tree.Added`, the axioms.
-/

namespace SafeAgents

namespace Pool

namespace Tree

/-- **a landing of the next round that can be reached is split by a lot that nobody influences.**
Every part keeps the volume, the waiting time and the game that comes after the landing.

The result is a relation between two games. -/
inductive SplitUp : Tree → Tree → Prop
  /-- the change of the next round.

  * `Y'`: the copies (implicit)
  * `[Fintype Y]`, `[Fintype Y']`: `Y` is finite; `Y'` is finite
  * `channel`, `parts`, `pos`, `h0`: `Pool.IsChannel κ`; `∀ (y : Y) (z : Y'), κ y z ≠ 0 → f z = y`;
    `0 < M.reach (f z)`; `0 < κ (f z) z`
  * `h1`: `κ (f z) z < 1`
  * `Y`: the landings, `Y'`: their parts, finitely many (implicit)
  * `κ`: the lot, with `channel`: its rows are probability laws
  * `f`: the landing to which each part belongs, with `parts`: a landing shows itself only as one of
    its own parts
  * `M`: the menu of the round
  * `w`: the volumes
  * `d`: the waiting times
  * `next`: the game after each landing
  * `z`: a part, with `pos`: its landing can be reached, and `h0`, `h1`: after this landing the lot
    gives the part a probability that is positive and below 1 -/
  | round {Y Y' : Type} [Fintype Y] [Fintype Y'] (κ : Y → Y' → ℝ) (f : Y' → Y) (M : Menu Y)
      (w d : Y → ℝ) (next : Y → Tree) (z : Y') (channel : IsChannel κ)
      (parts : ∀ y z, κ y z ≠ 0 → f z = y) (pos : 0 < M.reach (f z)) (h0 : 0 < κ (f z) z)
      (h1 : κ (f z) z < 1) :
      SplitUp (.round Y M w d next) (.round Y' (M.garble κ) (fun z => w (f z)) (fun z => d (f z))
        fun z => next (f z))

/-- **landings that no option can reach are added to the next round**, with any volumes, any waiting
times and any games after them.

The result is a relation between two games. -/
inductive Added : Tree → Tree → Prop
  /-- the change of the next round.

  * `Y'`: the copies (implicit)
  * `[Fintype Y]`, `[Fintype Y']`: `Y` is finite; `Y'` is finite
  * `inj`, `ok`: `Function.Injective f`; `∀ (z : Y'), 0 < w z ∧ 0 ≤ d z ∧ (next z).Ok`
  * `Y`: the old landings, `Y'`: the old and the added ones, finitely many (implicit)
  * `f`: the place of the old landings among all, with `inj`: different ones stay different
  * `M`: the menu of the round
  * `w`: the volumes
  * `d`: the waiting times
  * `next`: the game after each landing, with `ok`: volumes are positive, times are not negative,
    and the games are in order -/
  | round {Y Y' : Type} [Fintype Y] [Fintype Y'] (f : Y → Y') (M : Menu Y) (w d : Y' → ℝ)
      (next : Y' → Tree) (inj : Function.Injective f)
      (ok : ∀ z, 0 < w z ∧ 0 ≤ d z ∧ (next z).Ok) :
      Added (.round Y M (fun y => w (f y)) (fun y => d (f y)) fun y => next (f y))
        (.round Y' (M.garble (mergeBy f)) w d next)

end Tree

/-! ### The axioms -/

/-- **two sure landings give more power than two lotteries, in any round of a game**: if a lot that
nobody influences splits a landing that can be reached, and each part keeps the volume and the time
of the landing and the game after it, power is lower.

* `X`: the metric

The axiom quantifies over the game `T`, in order, and the game `T'` that comes from it by one such
split at a place that can be reached. The result is a proposition. -/
def AxiomReliableRounds (X : Tree → ℝ) : Prop :=
  ∀ T T' : Tree, T.Ok → Tree.WithinReach Tree.SplitUp T T' → X T' < X T

/-- **landings that the person can never reach change nothing, in any round of a game**, whatever
their volumes, their times and the games after them.

* `X`: the metric

The axiom quantifies over the game `T`, in order, and the game `T'` that comes from it by adding
such landings at any number of places. The result is a proposition. -/
def AxiomUnreachableRounds (X : Tree → ℝ) : Prop :=
  ∀ T T' : Tree, T.Ok → Tree.Somewhere Tree.Added T T' → X T' = X T

/-- **the powers of two separate sets of options add up on one fixed scale**, with any games after
the landings: the person makes one move, and with it chooses between the options of two games whose
landings are different.

* `X`: the metric

The axiom asks for a strictly increasing scale `φ`. It quantifies over the landings `Y`, `Y'` of the
next round of the two games, their menus `M`, `M'`, volumes `w`, `w'` and waiting times `d`, `d'`,
and the games `next`, `next'` after them. The result is a proposition. -/
def AxiomApartRounds (X : Tree → ℝ) : Prop := ∃ φ : ℝ → ℝ, StrictMono φ ∧
  ∀ (Y Y' : Type) [Fintype Y] [Fintype Y'] (M : Menu Y) (M' : Menu Y') (w d : Y → ℝ)
    (w' d' : Y' → ℝ) (next : Y → Tree) (next' : Y' → Tree), (Tree.round Y M w d next).Ok →
      (Tree.round Y' M' w' d' next').Ok →
        φ (X (.round (Y ⊕ Y') (M.apart M') (Sum.elim w w') (Sum.elim d d') (Sum.elim next next')))
          = φ (X (.round Y M w d next)) + φ (X (.round Y' M' w' d' next'))

/-! ### The general axioms imply those for one round -/

/-- **the three axioms for games imply those for one round.**

* `hr`: `0 ≤ r`
* `X`: the metric on games
* `r`: the discount rate (implicit), with `hr`: not negative

The result: three implications; if the metric meets the axiom for games, then, read on one round, it
meets the axiom for one round. -/
theorem splitRounds_oneRound (X : Tree → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (AxiomReliableRounds X → AxiomReliable (onOneRound r X)) ∧
      (AxiomUnreachableRounds X → AxiomUnreachable (onOneRound r X)) ∧
        (AxiomApartRounds X → AxiomApart (onOneRound r X)) := by
  refine ⟨fun H _ _ _ _ κ f w _ M z hκ hf hw ht hM pos h0 h1 => H _ _ (ok_oneRound hr hw ht hM)
      (.here (.round κ f M w _ (fun _ => .stop) z hκ hf pos h0 h1)),
    fun H _ _ _ _ f w t M hf hw ht hM => H _ _
      (ok_oneRound hr (fun y => hw (f y)) (fun y => ht (f y)) hM)
      (.here (.round f M w (fun z => timeFor r (t z)) (fun _ => .stop) hf
        fun z => ⟨hw z, timeFor_nonneg hr (ht z), trivial⟩)), fun ⟨φ, hφ, H⟩ =>
    ⟨φ, hφ, fun Ω Ω' _ _ w t w' t' M L hw ht hw' ht' hM hL => ?_⟩⟩
  have k := H Ω Ω' M L w (fun y => timeFor r (t y)) w' (fun y => timeFor r (t' y))
    (fun _ => .stop) (fun _ => .stop) (ok_oneRound hr hw ht hM) (ok_oneRound hr hw' ht' hL)
  have e1 : (Sum.elim (fun y => timeFor r (t y)) fun y => timeFor r (t' y))
      = fun z => timeFor r (Sum.elim t t' z) := funext fun z => by cases z <;> rfl
  have e2 : (Sum.elim (fun _ : Ω => Tree.stop) fun _ : Ω' => .stop) = fun _ => .stop :=
    funext fun z => by cases z <;> rfl
  rw [e1, e2] at k
  exact k

/-! ### Verdicts for the metric of the note -/

/-- **for the note's metric sure landings give more power than lotteries, in any round, exactly for
`ζ > 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate

The result is the equivalence. -/
theorem reliableRounds_iff {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomReliableRounds (Tree.power ζ r) ↔ 1 < ζ := by
  constructor
  · intro H
    have k := H (.oneRound sureUnit (fun _ => 1) fun _ => 0) _
      ⟨sureUnit_ok, fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩
      (.here (.round (fun _ _ => 1 / 2) (fun _ : Bool => ()) sureUnit (fun _ => 1) (fun _ => 0)
        (fun _ => .stop) true half_channel (fun _ _ _ => rfl)
        (zero_lt_one.trans_le (sureUnit.le_reach () ())) (by norm_num) (by norm_num)))
    have e : sureUnit.garble (fun _ (_ : Bool) => 1 / 2) = coinMenu := single_forget (by simp) _
    rw [e] at k
    have h := ((power_now ζ r coinMenu_ok _).symm.trans_lt k).trans_eq
      (power_now ζ r sureUnit_ok _)
    have e : noteMenu ζ (fun _ => 1) (fun _ => 1) sureUnit
        = noteMenu ζ (fun _ => 1) (fun _ => 1) sureTrue := by
      show 1 / ζ * Real.logb 2 _ = 1 / ζ * Real.logb 2 _
      rw [(count_luck hζ).1, count_even ζ sureUnit_ok (x := 1) fun _ =>
        reach_eq_one sureUnit_ok ⟨(), rfl⟩]
      norm_num
    exact not_le.1 fun h2 => h.not_ge (e.le.trans ((coin_sure_iff hζ).2.2 h2))
  · intro h T T' hT k
    have key := k.count_lt (ζ := ζ) (r := r) (fun T T' hT k => ?_) hT
    · exact (Tree.power_lt_iff hζ r key.1 hT).2 key.2
    obtain ⟨κ, f, M, w, d, next, z, hκ, hf, pos, h0, h1⟩ := k
    have hT' : (Tree.round _ (M.garble κ) (fun z => w (f z)) (fun z => d (f z))
        fun z => next (f z)).Ok := ⟨hT.1.garble hκ.1 hκ.2, fun z => hT.2.1 (f z),
      fun z => hT.2.2.1 (f z), fun z => hT.2.2.2 (f z)⟩
    obtain ⟨c, hc, ht⟩ := exists_worth ζ r d hT.2.2.2
    refine ⟨hT', not_le.1 fun hle => ?_⟩
    exact ((reliable_iff hζ).2 h _ _ κ f w (worth ζ r c d next) M z hκ hf hT.2.1 ht hT.1 pos h0
      h1).not_ge ((worth_le_iff hζ r hc hT hT').2 hle)

/-- **for the note's metric landings that can never be reached change nothing in any round**, for
every positive `ζ`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate

The result is the axiom. -/
theorem note_unreachableRounds {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomUnreachableRounds (Tree.power ζ r) := by
  intro T T' hT k
  refine congrArg (fun V => 1 / ζ * Real.logb 2 V) (k.count_eq (fun T T' hT k => ?_) hT)
  obtain ⟨f, M, w, d, next, inj, ok⟩ := k
  have hc := mergeBy_channel f
  have hT' : (Tree.round _ (M.garble (mergeBy f)) w d next).Ok :=
    ⟨hT.1.garble hc.1 hc.2, fun z => (ok z).1, fun z => (ok z).2.1, fun z => (ok z).2.2⟩
  obtain ⟨c, hc, ht⟩ := exists_worth ζ r d fun z => (ok z).2.2
  have e := (note_unreachable hζ).1 _ _ f w (worth ζ r c d next) M inj (fun z => (ok z).1) ht hT.1
  exact le_antisymm ((worth_le_iff hζ r hc hT' hT).1 e.le) ((worth_le_iff hζ r hc hT hT').1 e.ge)

/-- **for the note's metric two separate sets of options add up on one scale**, with any games after
them, for every positive `ζ`. The statement says that a scale exists; in the proof it is
`2^(ζ X) − 1`.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate

The result is the axiom. -/
theorem note_apartRounds {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) : AxiomApartRounds (Tree.power ζ r) := by
  refine ⟨fun x => 2 ^ (ζ * x) - 1, fun a b h => sub_lt_sub_right (scale_strict hζ h) 1, ?_⟩
  intro Y Y' _ _ M M' w d w' d' next next' hT hT'
  obtain ⟨ho, h1, h2⟩ := apart_ok hT.1 hT'.1
  have hA : (Tree.round (Y ⊕ Y') (M.apart M') (Sum.elim w w') (Sum.elim d d')
      (Sum.elim next next')).Ok := ⟨ho, fun z => by cases z; exacts [hT.2.1 _, hT'.2.1 _],
    fun z => by cases z; exacts [hT.2.2.1 _, hT'.2.2.1 _],
    fun z => by cases z; exacts [hT.2.2.2 _, hT'.2.2.2 _]⟩
  have e : ∀ T : Tree, T.Ok → (2 : ℝ) ^ (ζ * T.power ζ r) = T.count ζ r := fun T hT => by
    rw [Tree.power, ← mul_assoc, mul_one_div_cancel hζ.ne', one_mul,
      Real.rpow_logb two_pos (by norm_num) (Tree.count_pos ζ r hT)]
  show (2 : ℝ) ^ (ζ * _) - 1 = 2 ^ (ζ * _) - 1 + (2 ^ (ζ * _) - 1)
  rw [e _ hA, e _ hT, e _ hT', Tree.count_round, Tree.count_round, Tree.count_round,
    Fintype.sum_sum_type]
  simp only [Tree.factor, Sum.elim_inl, Sum.elim_inr, h1, h2]
  ring

/-! ### Metrics that fail -/

/-- **three metrics that look at the next round only and fail the axioms**: the number of landings
within reach, the count of all sets of landings, and the highest probability of a landing.

* `hζ`: `0 < ζ`
* `ζ`: the exponent of the second metric (implicit), with `hζ`: positive

The result is the triple of negations. -/
theorem not_nextRound_split {ζ : ℝ} (hζ : 0 < ζ) :
    ¬ AxiomReliableRounds (nextRound reachMetric) ∧
      ¬ AxiomUnreachableRounds (nextRound (setMetric ζ)) ∧
        ¬ AxiomApartRounds (nextRound surestMetric) :=
  have k := fun X => splitRounds_oneRound (nextRound X) (r := 0) le_rfl
  ⟨fun H => not_reach_split.2 ((k _).1 H), fun H => not_set_unreachable hζ ((k _).2.1 H),
    fun H => (apart_verdicts hζ).2 ((k _).2.2 H)⟩

end Pool

end SafeAgents
