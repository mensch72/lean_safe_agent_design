import Trial.AxiomPool.ChannelsLoss
import Trial.AxiomPool.GeneralRounds

/-!
# The pool of axioms without goals: channels in a game of several rounds (trial, for review)

`Channels.lean` and `ChannelsLoss.lean` say for a game of one round what happens to power when the
outcome passes a channel that nobody steers. Here the same is said for a game of several rounds: the
channel acts on the landings of any round, of the last one for example, and at any number of places.

| Axiom | the note's metric, for `ζ > 0` and `r ≥ 0` | another version |
|---|---|---|
| `AxiomChannelRounds` | holds exactly for `ζ ≥ 1` | fails for the number of landings in reach |
| `AxiomCoarserRounds` | holds exactly for `ζ ≥ 1` | fails for the note's formula with `ζ < 1` |
| `AxiomLossRounds` | holds exactly for `ζ ≥ 1` | fails for the number of landings in reach |
| `AxiomNoiseRounds` | holds exactly for `ζ ≥ 1` | fails for the number of landings in reach |

* `AxiomChannelRounds`: **no power is gained behind a channel.** In some rounds of the game the
  landing passes a channel that nobody steers. The volumes go through the channel, and no new
  landing comes earlier than a landing that can lead to it, as in one round. Two landings can
  lead to the same new landing only if the same game comes after them.
* `AxiomCoarserRounds`: **no power is gained by a coarser description of the landings.** Landings
  after which the same game comes are no longer told apart.
* `AxiomLossRounds`: **a chance that the landing is lost does not raise power.** After the loss
  nothing comes any more, and the loss comes no earlier than any landing.
* `AxiomNoiseRounds`: **noise from a fixed source in the last round does not raise power.** The
  noise spreads in proportion to the volumes, and all landings of the round come after the same
  time. The same is asked for an earlier round, if the same game comes after all its landings.

Each axiom implies the one for one round (`channelRounds_oneRound`; for `onOneRound` and `nextRound`
see `GeneralRounds.lean`), and the first implies the second and the fourth
(`AxiomChannelRounds.others`). To be lost is a landing of its own with a game of its own, the one
that is over; so the third is stated apart.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `Tree.Garbled`, `Tree.Merged`, `Tree.Lossy`, `Tree.Noisy`, the axioms.
-/

namespace SafeAgents

namespace Pool

/-- **a channel does not raise the count of a round with games after it**, for `ζ ≥ 1`, if no new
landing comes earlier, or is followed by more, than a landing that can lead to it.

* `[Fintype Y]`, `[Fintype Y']`: `Y` is finite; `Y'` is finite
* `hζ`, `hr`, `hκ`, `hM`: `1 ≤ ζ`; `0 ≤ r`; `Pool.IsChannel κ`; `M.Ok`
* `hw`, `hd`, `hn`, `hn'`: `∀ (y : Y), 0 < w y`; `∀ (y : Y) (z : Y'), κ y z ≠ 0 → d y ≤ d' z`; `∀ (y
  : Y), 1 ≤ Pool.Tree.count ζ r (next y)`; `∀ (z : Y'), 1 ≤ Pool.Tree.count ζ r (next' z)`
* `h`: `∀ (y : Y) (z : Y'), κ y z ≠ 0 → Pool.Tree.count ζ r (next' z) ≤ Pool.Tree.count ζ r (next
  y)`
* `ζ`: the exponent (implicit), with `hζ`: at least 1
* `r`: the discount rate (implicit), with `hr`: not negative
* `Y`, `Y'`: the old and the new landings, finitely many (implicit)
* `κ`: the channel (implicit), with `hκ`: its rows are probability laws
* `M`: the menu (implicit), with `hM`: its options are probability laws
* `w`: the volumes (implicit), with `hw`: positive
* `d`, `d'`: the old and the new waiting times (implicit), with `hd`: no new landing comes earlier
  than a landing that can lead to it
* `next`, `next'`: the games after the old and after the new landings (implicit), with `hn`, `hn'`:
  their counts are at least 1, and `h`: after no new landing the count is higher than after a
  landing that can lead to it

The result is the pair: the new count is at least 1, and at most the old one. -/
theorem channel_round_le {ζ : ℝ} (hζ : 1 ≤ ζ) {r : ℝ} (hr : 0 ≤ r) {Y Y' : Type} [Fintype Y]
    [Fintype Y'] {κ : Y → Y' → ℝ} (hκ : IsChannel κ) {M : Menu Y} (hM : M.Ok) {w d : Y → ℝ}
    (hw : ∀ y, 0 < w y) {d' : Y' → ℝ} (hd : ∀ y z, κ y z ≠ 0 → d y ≤ d' z) {next : Y → Tree}
    {next' : Y' → Tree} (hn : ∀ y, 1 ≤ (next y).count ζ r) (hn' : ∀ z, 1 ≤ (next' z).count ζ r)
    (h : ∀ y z, κ y z ≠ 0 → (next' z).count ζ r ≤ (next y).count ζ r) :
    1 ≤ (Tree.round Y' (M.garble κ) (through κ w) d' next').count ζ r ∧
      (Tree.round Y' (M.garble κ) (through κ w) d' next').count ζ r
        ≤ (Tree.round Y M w d next).count ζ r := by
  have h0 : 0 < ζ := zero_lt_one.trans_le hζ
  have hg := hM.garble hκ.1 hκ.2
  have p : ∀ y, 0 ≤ (next y).count ζ r := fun y => zero_le_one.trans (hn y)
  have p' : ∀ z, 0 ≤ (next' z).count ζ r := fun z => zero_le_one.trans (hn' z)
  have e := count_worth h0 r zero_le_one hM w d p
  have e' := count_worth h0 r zero_le_one hg (through κ w) d' p'
  rw [Real.one_rpow, one_mul, add_sub_cancel] at e e'
  rw [← e, ← e']
  refine ⟨one_le_count_of_nonneg ζ (through_nonneg hκ.1 hw) (worth_nonneg ζ r zero_le_one d' p') hg,
    count_channel hζ hκ.1 hκ.2 hw (worth_nonneg ζ r zero_le_one d p)
      (worth_nonneg ζ r zero_le_one d' p') (fun y z hz => ?_) hM⟩
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (Real.rpow_le_rpow (p' z) (h y z hz)
    (one_div_pos.2 h0).le) (Real.rpow_nonneg (p' z) _) (Real.exp_pos _).le) zero_le_one
  exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (hd y z hz) hr))

namespace Tree

/-! ### The four kinds of change -/

/-- **the landing of the next round passes a channel that nobody steers.** Volumes and times go
through the channel. Landings can lead to the same new landing only if the same game comes after
them, and this game comes after the new landing. A new landing to which no old one leads has volume
0 and is never reached.

The result is a relation between two games. -/
inductive Garbled : Tree → Tree → Prop
  /-- the change of the next round.

  * `[Fintype Y]`, `[Fintype Y']`: `Y` is finite; `Y'` is finite
  * `channel`, `times`, `after`, `ok`: `Pool.IsChannel κ`; `∀ (y : Y) (z : Y'), κ y z ≠ 0 → d y ≤ d'
    z`; `∀ (y : Y) (z : Y'), κ y z ≠ 0 → next' z = next y`; `∀ (z : Y'), (next' z).Ok`
  * `Y`, `Y'`: the old and the new landings, finitely many (implicit)
  * `κ`: the channel, with `channel`: its rows are probability laws
  * `M`: the menu of the round
  * `w`: the volumes
  * `d`, `d'`: the old and the new waiting times, with `times`: no new landing comes earlier than a
    landing that can lead to it
  * `next`, `next'`: the games after the old and after the new landings, with `after`: after a new
    landing the same game comes as after each landing that can lead to it, and `ok`: the new ones
    are in order -/
  | round {Y Y' : Type} [Fintype Y] [Fintype Y'] (κ : Y → Y' → ℝ) (M : Menu Y) (w d : Y → ℝ)
      (d' : Y' → ℝ) (next : Y → Tree) (next' : Y' → Tree) (channel : IsChannel κ)
      (times : ∀ y z, κ y z ≠ 0 → d y ≤ d' z) (after : ∀ y z, κ y z ≠ 0 → next' z = next y)
      (ok : ∀ z, (next' z).Ok) :
      Garbled (.round Y M w d next) (.round Y' (M.garble κ) (through κ w) d' next')

/-- **landings of the next round are no longer told apart.** The volume of a new landing is the sum
of the old volumes. Only landings after which the same game comes are merged.

The result is a relation between two games. -/
inductive Merged : Tree → Tree → Prop
  /-- the change of the next round.

  * `[Fintype Y]`, `[Fintype Y']`: `Y` is finite; `Y'` is finite
  * `times`, `ok`: `∀ (y : Y), d y ≤ d' (f y)`; `∀ (z : Y'), (next z).Ok`
  * `Y`, `Y'`: the old and the new landings, finitely many (implicit)
  * `f`: the new landing for each old one
  * `M`: the menu of the round
  * `w`: the volumes
  * `d`, `d'`: the old and the new waiting times, with `times`: no new landing comes earlier than an
    old one that belongs to it
  * `next`: the game after each new landing, and after the old ones that belong to it, with `ok`:
    these games are in order -/
  | round {Y Y' : Type} [Fintype Y] [Fintype Y'] (f : Y → Y') (M : Menu Y) (w d : Y → ℝ)
      (d' : Y' → ℝ) (next : Y' → Tree) (times : ∀ y, d y ≤ d' (f y)) (ok : ∀ z, (next z).Ok) :
      Merged (.round Y M w d fun y => next (f y))
        (.round Y' (M.garble (mergeBy f)) (through (mergeBy f) w) d' next)

/-- **with a fixed probability the landing of the next round is lost.** To be lost is a new landing;
its volume is `ε` times the sum of the volumes, and after it nothing comes any more.

The result is a relation between two games. -/
inductive Lossy : Tree → Tree → Prop
  /-- the change of the next round.

  * `[Fintype Y]`: `Y` is finite
  * `times`, `h0`, `h1`: `∀ (y : Y), d y ≤ d₀`; `0 < ε`; `ε < 1`
  * `Y`: the landings, finitely many (implicit)
  * `M`: the menu of the round
  * `w`: the volumes
  * `d`: the waiting times
  * `d₀`: the waiting time of the loss, with `times`: it is at least that of every landing
  * `ε`: the probability of the loss, with `h0`, `h1`: positive and below 1
  * `next`: the game after each landing -/
  | round {Y : Type} [Fintype Y] (M : Menu Y) (w d : Y → ℝ) (d₀ ε : ℝ) (next : Y → Tree)
      (times : ∀ y, d y ≤ d₀) (h0 : 0 < ε) (h1 : ε < 1) :
      Lossy (.round Y M w d next) (.round (Option Y) (M.garble (lossChannel ε))
        (through (lossChannel ε) w) (fun z => z.elim d₀ d) fun z => z.elim .stop next)

/-- **with a fixed probability the landing of the next round is replaced by noise.** The noise
spreads over the landings in proportion to their volumes; so the volumes stay as they are. All
landings come after the same time, and the same game comes after all of them. In the last round this
is the game that is over.

The result is a relation between two games. -/
inductive Noisy : Tree → Tree → Prop
  /-- the change of the next round.

  * `[Fintype Y]`: `Y` is finite
  * `h0`, `h1`: `0 ≤ ε`; `ε ≤ 1`
  * `Y`: the landings, finitely many (implicit)
  * `M`: the menu of the round
  * `w`: the volumes
  * `a`: the waiting time of all landings
  * `ε`: the probability of the noise, with `h0`, `h1`: not negative and at most 1
  * `T`: the game after all landings -/
  | round {Y : Type} [Fintype Y] (M : Menu Y) (w : Y → ℝ) (a ε : ℝ) (T : Tree) (h0 : 0 ≤ ε)
      (h1 : ε ≤ 1) :
      Noisy (.round Y M w (fun _ => a) fun _ => T)
        (.round Y (M.garble (noiseChannel ε fun z => w z / ∑ y, w y)) w (fun _ => a) fun _ => T)

/-- to merge landings is a case of a channel.

* `h`: `T.Merged T'`
* `T`, `T'`: the games (implicit), with `h`: the second comes from the first by merging landings

The result: it comes from the first by a channel. -/
theorem Merged.garbled {T T' : Tree} (h : Merged T T') : Garbled T T' := by
  obtain ⟨f, M, w, d, d', next, times, ok⟩ := h
  have e : ∀ y z, mergeBy f y z ≠ 0 → f y = z := fun y z hz => by
    by_contra hc
    exact hz (by simp [mergeBy, hc])
  exact .round _ M w d d' _ next (mergeBy_channel f) (fun y z hz => e y z hz ▸ times y)
    (fun y z hz => by rw [e y z hz]) ok

/-- noise in proportion to the volumes is a case of a channel.

* `hT`, `h`: `T.Ok`; `T.Noisy T'`
* `T`, `T'`: the games (implicit), with `hT`: the first is in order, and `h`: the second comes from
  the first by noise

The result: it comes from the first by a channel. -/
theorem Noisy.garbled {T T' : Tree} (hT : T.Ok) (h : Noisy T T') : Garbled T T' := by
  classical
  obtain ⟨M, w, a, ε, T, h0, h1⟩ := h
  obtain ⟨i⟩ := M.ne
  obtain ⟨y₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (by rw [(hT.1 i).2]; exact one_ne_zero : ∑ y, M.law i y ≠ 0)
  have hW : 0 < ∑ y, w y := Finset.sum_pos (fun y _ => hT.2.1 y) ⟨y₀, Finset.mem_univ _⟩
  have e : through (noiseChannel ε fun z => w z / ∑ y, w y) w = w := by
    funext z
    show ∑ y, w y * ((1 - ε) * (if z = y then 1 else 0) + ε * (w z / ∑ y, w y)) = w z
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, Finset.sum_eq_single z (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
    simp only [ite_true, mul_one]
    field_simp
    ring
  have k := Garbled.round (noiseChannel ε fun z => w z / ∑ y, w y) M w (fun _ => a) (fun _ => a)
    (fun _ => T) (fun _ => T) (noise_channel h0 h1 (fun y => (div_pos (hT.2.1 y) hW).le)
      (by rw [← Finset.sum_div, div_self hW.ne'])) (fun _ _ _ => le_rfl) (fun _ _ _ => rfl)
    fun _ => hT.2.2.2 y₀
  rwa [e] at k

end Tree

/-! ### The axioms -/

/-- **no power is gained behind a channel, in any round of a game**: if in some rounds the landing
passes a channel that nobody steers, the power is not higher. Volumes and times go through the
channel, and landings can lead to the same new landing only if the same game comes after them.

* `X`: the metric

The axiom quantifies over the game `T`, in order, and the game `T'` that comes from it by channels
at any number of places. The result is a proposition. -/
def AxiomChannelRounds (X : Tree → ℝ) : Prop :=
  ∀ T T' : Tree, T.Ok → Tree.Somewhere Tree.Garbled T T' → X T' ≤ X T

/-- **no power is gained by a coarser description of the landings, in any round of a game**:
landings after which the same game comes are no longer told apart, and their volumes are added.

* `X`: the metric

The axiom quantifies over the game `T`, in order, and the game `T'` that comes from it by merging
landings at any number of places. The result is a proposition. -/
def AxiomCoarserRounds (X : Tree → ℝ) : Prop :=
  ∀ T T' : Tree, T.Ok → Tree.Somewhere Tree.Merged T T' → X T' ≤ X T

/-- **a chance that the landing is lost does not raise power, in any round of a game.** After the
loss nothing comes any more, and the loss comes no earlier than any landing (`Tree.Lossy`).

* `X`: the metric

The axiom quantifies over the game `T`, in order, and the game `T'` that comes from it by such
losses at any number of places. The result is a proposition. -/
def AxiomLossRounds (X : Tree → ℝ) : Prop :=
  ∀ T T' : Tree, T.Ok → Tree.Somewhere Tree.Lossy T T' → X T' ≤ X T

/-- **noise from a fixed source in the last round of a game does not raise power**, nor does it in
an earlier round, if the same game comes after all its landings. The noise spreads in proportion to
the volumes, and all landings of the round come after the same time (`Tree.Noisy`).

* `X`: the metric

The axiom quantifies over the game `T`, in order, and the game `T'` that comes from it by such noise
at any number of places. The result is a proposition. -/
def AxiomNoiseRounds (X : Tree → ℝ) : Prop :=
  ∀ T T' : Tree, T.Ok → Tree.Somewhere Tree.Noisy T T' → X T' ≤ X T

/-- **the axiom on channels implies the axioms on merged landings and on noise**, for every metric.

* `H`: `Pool.AxiomChannelRounds X`
* `X`: the metric (implicit), with `H`: it meets the axiom on channels

The result is the pair of the two other axioms. -/
theorem AxiomChannelRounds.others {X : Tree → ℝ} (H : AxiomChannelRounds X) :
    AxiomCoarserRounds X ∧ AxiomNoiseRounds X :=
  ⟨fun T T' hT h => H T T' hT (h.mono (fun _ _ _ k => k.garbled) hT),
    fun T T' hT h => H T T' hT (h.mono (fun _ _ hT k => k.garbled hT) hT)⟩

/-! ### The general axioms imply those for one round -/

/-- **the four axioms for games imply those for one round.**

* `hr`: `0 ≤ r`
* `X`: the metric on games
* `r`: the discount rate (implicit), with `hr`: not negative

The result: four implications; if the metric meets the axiom for games, then, read on one round, it
meets the axiom for one round. -/
theorem channelRounds_oneRound (X : Tree → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (AxiomChannelRounds X → AxiomChannel (onOneRound r X)) ∧
      (AxiomCoarserRounds X → AxiomCoarser (onOneRound r X)) ∧
        (AxiomLossRounds X → AxiomLoss (onOneRound r X)) ∧
          (AxiomNoiseRounds X → AxiomNoise (onOneRound r X)) := by
  refine ⟨fun H _ _ _ _ κ w _ _ M hκ hw ht ht' hl hM => H _ _ (ok_oneRound hr hw ht hM)
      (.here (.round κ M w _ _ _ _ hκ (fun y z hz => timeFor_anti hr (ht' z).1 (hl y z hz))
        (fun _ _ _ => rfl) fun _ => trivial)),
    fun H _ _ _ _ f w _ _ M hw ht ht' hl hM => H _ _ (ok_oneRound hr hw ht hM)
      (.here (.round f M w _ _ (fun _ => .stop) (fun y => timeFor_anti hr (ht' _).1 (hl y))
        fun _ => trivial)), fun H Ω _ w t t₀ ε M hw ht h0 h1 he0 he1 hM => ?_,
    fun H _ _ w _ ε M hw h0 h1 he0 he1 hM => H _ _ (ok_oneRound hr hw (fun _ => ⟨h0, h1⟩) hM)
      (.here (.round M w _ ε .stop he0 he1))⟩
  have k := H _ _ (ok_oneRound hr hw ht hM) (.here (.round M w _ (timeFor r t₀) ε _
    (fun y => timeFor_anti hr h0 (h1 y)) he0 he1))
  have e1 : (fun z : Option Ω => z.elim (timeFor r t₀) fun y => timeFor r (t y))
      = fun z => timeFor r (z.elim t₀ t) := funext fun z => by cases z <;> rfl
  have e2 : (fun z : Option Ω => z.elim Tree.stop fun _ => Tree.stop) = fun _ => .stop :=
    funext fun z => by cases z <;> rfl
  rw [e1, e2] at k
  exact k

/-! ### Verdicts for the metric of the note -/

/-- **a channel does not raise the note's metric in a game of several rounds exactly for `ζ ≥ 1`**;
the same holds for merged landings and for noise.

* `hζ`, `hr`: `0 < ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate (implicit), with `hr`: not negative

The result is the triple of equivalences. -/
theorem channelRounds_iff {ζ : ℝ} (hζ : 0 < ζ) {r : ℝ} (hr : 0 ≤ r) :
    (AxiomChannelRounds (Tree.power ζ r) ↔ 1 ≤ ζ) ∧
      (AxiomCoarserRounds (Tree.power ζ r) ↔ 1 ≤ ζ) ∧
        (AxiomNoiseRounds (Tree.power ζ r) ↔ 1 ≤ ζ) := by
  have ok : (Tree.oneRound sureTrue (fun _ => 1) fun _ => 0).Ok :=
    ⟨sureTrue_ok, fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩
  have hm : IsChannel merge := ⟨fun _ _ => zero_le_one, fun _ => by simp [merge]⟩
  have key : 1 ≤ ζ → AxiomChannelRounds (Tree.power ζ r) := fun h T T' hT k => by
    refine power_le_of_count hζ (k.count_le (fun T T' hT k => ?_) hT)
    obtain ⟨κ, M, w, d, d', next, next', hκ, times, after, ok⟩ := k
    exact channel_round_le h hr hκ hT.1 hT.2.1 times (fun y => Tree.one_le_count ζ r (hT.2.2.2 y))
      (fun z => Tree.one_le_count ζ r (ok z)) fun y z hz => (congrArg _ (after y z hz)).le
  have low : AxiomCoarserRounds (Tree.power ζ r) → 1 ≤ ζ := fun H => by
    by_contra h
    have e : merge = mergeBy fun _ => () := by
      funext y z
      simp [merge, mergeBy]
    have k := H _ _ ok (.here (.round (fun _ : Bool => ()) sureTrue (fun _ => 1) (fun _ => 0)
      (fun _ => 0) (fun _ => .stop) (fun _ => le_rfl) fun _ => trivial))
    rw [← e] at k
    exact absurd (((power_now ζ r (sureTrue_ok.garble hm.1 hm.2) _).symm.trans_le k).trans_eq
      (power_now ζ r sureTrue_ok _)) (not_power_channel hζ (not_le.1 h)).not_ge
  refine ⟨⟨fun H => low H.others.1, key⟩, ⟨low, fun h => (key h).others.1⟩, ⟨fun H => ?_, fun h =>
    (key h).others.2⟩⟩
  have k := H _ _ ok (.here (.round sureTrue (fun _ => 1) 0 1 .stop zero_le_one le_rfl))
  have e : sureTrue.garble (noiseChannel 1 fun _ : Bool => (1 : ℝ) / ∑ _ : Bool, 1)
      = coinMenu := by
    rw [noise_one, sureTrue, single_forget (by simp), coinMenu]
    simp
  rw [e] at k
  exact (coin_sure_iff hζ).1.1 (((power_now ζ r coinMenu_ok _).symm.trans_le k).trans_eq
    (power_now ζ r sureTrue_ok _))

/-- **a chance of a loss does not raise the note's metric in a game of several rounds exactly for
`ζ ≥ 1`.**

* `hζ`, `hr`: `0 < ζ`; `0 ≤ r`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate (implicit), with `hr`: not negative

The result is the equivalence. -/
theorem lossRounds_iff {ζ : ℝ} (hζ : 0 < ζ) {r : ℝ} (hr : 0 ≤ r) :
    AxiomLossRounds (Tree.power ζ r) ↔ 1 ≤ ζ := by
  constructor
  · intro H
    have k := H (.oneRound sureTrue (fun _ => 1) fun _ => 0) _
      ⟨sureTrue_ok, fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩
      (.here (.round sureTrue (fun _ => 1) (fun _ => 0) 0 (1 / 2) (fun _ => .stop)
        (fun _ => le_rfl) (by norm_num) (by norm_num)))
    have e1 : (fun z : Option Bool => z.elim (0 : ℝ) fun _ => 0) = fun _ => 0 :=
      funext fun z => by cases z <;> rfl
    have e2 : (fun z : Option Bool => z.elim Tree.stop fun _ => .stop) = fun _ => .stop :=
      funext fun z => by cases z <;> rfl
    have e3 : (fun z : Option Bool => z.elim (1 : ℝ) fun _ => 1) = fun _ => 1 :=
      funext fun z => by cases z <;> rfl
    have hc := loss_channel (Ω := Bool) (ε := 1 / 2) (by norm_num) (by norm_num)
    have h1 : ∀ _ : Bool, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
    have e := count_loss_mean hζ (ε := 1 / 2) (by norm_num) (by norm_num) h1 h1 zero_le_one
      sureTrue_ok
    rw [e1, e2] at k
    have h := ((power_now ζ r (sureTrue_ok.garble hc.1 hc.2) _).symm.trans_le k).trans_eq
      (power_now ζ r sureTrue_ok _)
    rw [channels_le_iff hζ (through_nonneg hc.1 fun _ => one_pos) (fun _ => zero_le_one) h1 h1
      (sureTrue_ok.garble hc.1 hc.2) sureTrue_ok, ← e3, e, (count_luck hζ).1,
      goalCount_step ζ _ (fun _ => zero_le_one) sureUnit_ok] at h
    simp only [Finset.univ_unique, Finset.sum_singleton] at h
    rw [show sureUnit.reach default = 1 from reach_eq_one sureUnit_ok ⟨(), rfl⟩] at h
    have h2 : (2 : ℝ) ^ (1 - ζ) ≤ 1 := by
      simp at h
      norm_num at h
      linarith
    by_contra hc'
    exact absurd h2 (not_le.2 (Real.one_lt_rpow one_lt_two (by linarith [not_le.1 hc'])))
  · intro h T T' hT k
    refine power_le_of_count hζ (k.count_le (fun T T' hT k => ?_) hT)
    obtain @⟨Y, _, M, w, d, d₀, ε, next, times, h0, h1⟩ := k
    have n := fun y => Tree.one_le_count ζ r (hT.2.2.2 y)
    have s : ∀ y x : Y, lossChannel ε y (some x) ≠ 0 → x = y := fun y x hz => by
      by_contra hc
      exact hz (by simp [lossChannel, hc])
    refine channel_round_le h hr (loss_channel h0.le h1.le) hT.1 hT.2.1 (fun y z hz => ?_) n
      (fun z => ?_) fun y z hz => ?_
    · cases z with
      | none => exact times y
      | some x => exact (congrArg d (s y x hz)).ge
    · cases z with
      | none => exact le_rfl
      | some y => exact n y
    · cases z with
      | none => exact n y
      | some x => exact (congrArg (fun y => (next y).count ζ r) (s y x hz)).le

/-- **the number of landings within reach in the next round fails the axioms on channels, on losses
and on noise.**

The result is the triple of negations. -/
theorem not_reach_channelRounds : ¬ AxiomChannelRounds (nextRound reachMetric) ∧
    ¬ AxiomLossRounds (nextRound reachMetric) ∧ ¬ AxiomNoiseRounds (nextRound reachMetric) :=
  have k := channelRounds_oneRound (nextRound reachMetric) (r := 0) le_rfl
  ⟨fun H => not_reach_channel.1 (k.1 H), fun H => not_reach_loss.1 (k.2.2.1 H),
    fun H => not_reach_noise (k.2.2.2 H)⟩

end Pool

end SafeAgents
