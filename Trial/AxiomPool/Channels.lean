import Trial.AxiomPool.OthersGoals

/-!
# The pool of axioms without goals: outcomes seen through a channel (trial, for review)

The axioms of the files `Channels*.lean` name no goal. They compare the power of one person in two
situations by what the person can bring about. The first group is about **noise and coarser
descriptions**: the outcome passes a channel that nobody steers.

| Axiom | the note's metric, for `ζ > 0` | another version |
|---|---|---|
| `AxiomChannel` | holds exactly for `ζ ≥ 1` | fails for the number of reachable outcomes |
| `AxiomChannelOnes` | holds exactly for `ζ = 1` | |
| `AxiomCoarser` | holds exactly for `ζ ≥ 1` | |
| `AxiomCoarserOnes` | holds exactly for `ζ ≤ 1` | holds for the number of reachable outcomes |
| `AxiomSimulated` | holds exactly for `ζ ≥ 1` | fails for the number of reachable outcomes |

* `AxiomChannel`: **no power is gained behind a channel.** The reading: the volumes of the outcomes
  go through the channel with their probabilities (`through`), and no outcome comes earlier behind
  it. `AxiomChannelOnes` is the reading in which every outcome has volume 1, before and behind the
  channel: the note's metric meets it only for `ζ = 1`.
* `AxiomCoarser`: **no power is gained by a coarser description of the outcome.** Outcomes that are
  no longer told apart become one outcome, whose volume is the sum. `AxiomCoarserOnes`: the merged
  outcome has volume 1 like each of its parts.
* `AxiomSimulated`: **what can be simulated from a menu gives no more power than the menu** (known
  as the inclusion order of channels): a common random number selects how the options are used and
  through which channel the outcome is seen. The volumes go through the mean of the channels.

`AxiomMediated` in `OthersGoals.lean` is the case in which the channel is another agent.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. Definitions for
review: `IsChannel`, `Menu.reachable`, `reachMetric`, `mergeBy`, `Menu.simulated`, the axioms.
-/

namespace SafeAgents

namespace Pool

variable {Ω Ω' : Type}

/-! ### Channels and counts -/

/-- **a channel**: after each outcome a probability law on the new outcomes.

* `[Fintype Ω']`: the new outcomes are finitely many
* `Ω`, `Ω'`: the outcomes before and behind the channel (implicit), `Ω'` finite
* `κ`: the probability of each new outcome after each old one

The result is a proposition. -/
def IsChannel [Fintype Ω'] (κ : Ω → Ω' → ℝ) : Prop := (∀ y z, 0 ≤ κ y z) ∧ ∀ y, ∑ z, κ y z = 1

variable [Fintype Ω] [Fintype Ω']

/-- the note's metric compares two situations as their counts do, also for different outcomes and
for volumes that may be zero.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hζ`, `hw`, `ht`, `hw'`: `0 < ζ`; `∀ (y : Ω), 0 ≤ w y`; `∀ (y : Ω), 0 ≤ t y`; `∀ (z : Ω'), 0 ≤ w'
  z`
* `ht'`, `hM`, `hL`: `∀ (z : Ω'), 0 ≤ t' z`; `M.Ok`; `L.Ok`
* `Ω`, `Ω'`: the outcomes in the two situations, finitely many (implicit)
* `ζ`: the exponent, with `hζ`: positive
* `w`, `w'`: the volumes in the two situations, with `hw`, `hw'`: not negative
* `t`, `t'`: the discount factors, with `ht`, `ht'`: not negative
* `M`, `L`: the menus, with `hM`, `hL`: their laws are probability laws

The result is the equivalence. -/
theorem channels_le_iff {ζ : ℝ} (hζ : 0 < ζ) {w t : Ω → ℝ} {w' t' : Ω' → ℝ} (hw : ∀ y, 0 ≤ w y)
    (ht : ∀ y, 0 ≤ t y) (hw' : ∀ z, 0 ≤ w' z) (ht' : ∀ z, 0 ≤ t' z) {M : Menu Ω} (hM : M.Ok)
    {L : Menu Ω'} (hL : L.Ok) : noteMenu ζ w t M ≤ noteMenu ζ w' t' L ↔
      goalCount ζ (stepGoals w t) M ≤ goalCount ζ (stepGoals w' t') L :=
  goalPower_le_iff hζ (zero_lt_one.trans_le (one_le_count_of_nonneg ζ hw ht hM))
    (zero_lt_one.trans_le (one_le_count_of_nonneg ζ hw' ht' hL))

/-- for the exponent 1 the volumes do not matter.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `w`, `w'`: two volumes
* `t`: the discount factors
* `M`: the menu

The result is the equation. -/
theorem channels_one (w w' t : Ω → ℝ) (M : Menu Ω) : noteMenu 1 w t M = noteMenu 1 w' t M := by
  unfold noteMenu goalPower goalCount
  simp only [sub_self, Real.rpow_zero]
  rfl

/-- **a coin and a sure outcome**: the coin counts for at most as much exactly if `ζ ≥ 1`, and for
at least as much exactly if `ζ ≤ 1` (volumes 1, no waiting).

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of equivalences. -/
theorem coin_sure_iff {ζ : ℝ} (hζ : 0 < ζ) :
    (noteMenu ζ (fun _ => 1) (fun _ => 1) coinMenu ≤ noteMenu ζ (fun _ => 1) (fun _ => 1) sureTrue
      ↔ 1 ≤ ζ) ∧
    (noteMenu ζ (fun _ => 1) (fun _ => 1) sureTrue ≤ noteMenu ζ (fun _ => 1) (fun _ => 1) coinMenu
      ↔ ζ ≤ 1) := by
  obtain ⟨e1, e2⟩ := count_luck hζ
  have h1 : ∀ _ : Bool, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have k1 := Real.rpow_le_rpow_left_iff_of_base_lt_one (x := 1 / 2) (y := ζ) (z := 1)
    (by norm_num) (by norm_num)
  have k2 := Real.rpow_le_rpow_left_iff_of_base_lt_one (x := 1 / 2) (y := 1) (z := ζ)
    (by norm_num) (by norm_num)
  rw [Real.rpow_one] at k1 k2
  rw [channels_le_iff hζ h1 h1 h1 h1 coinMenu_ok sureTrue_ok,
    channels_le_iff hζ h1 h1 h1 h1 sureTrue_ok coinMenu_ok, e1, e2, ← k1, ← k2]
  constructor <;> constructor <;> intro h <;> linarith

omit [Fintype Ω'] in
/-- a channel that forgets the outcome and draws a new one.

* `[Fintype Ω]`: `Ω` is finite
* `hq`: `∑ ω, q ω = 1`
* `Ω`, `Ω'`: the old and the new outcomes (implicit)
* `q`: the law of the only option, with `hq`: its total is 1
* `p`: the law of the new outcome

The result is the equation. -/
theorem single_forget {q : Ω → ℝ} (hq : ∑ ω, q ω = 1) (p : Ω' → ℝ) :
    (Menu.single q).garble (fun _ => p) = Menu.single p := by
  have h : ((Menu.single q).garble fun _ => p).law = fun _ => p := by
    funext i z
    show ∑ ω, q ω * p z = p z
    rw [← Finset.sum_mul, hq, one_mul]
  unfold Menu.garble Menu.single at h ⊢
  congr 1

/-- **the count behind a channel, for every menu that the channel dominates**: the chance of each
new outcome is at most what the channel makes of the greatest chances of the old ones.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hζ`, `hκ`, `hw`, `ht`: `1 ≤ ζ`; `Pool.IsChannel κ`; `∀ (y : Ω), 0 < w y`; `∀ (y : Ω), 0 ≤ t y`
* `ht'`, `hl`, `hM`, `hN`: `∀ (z : Ω'), 0 ≤ t' z`; `∀ (y : Ω) (z : Ω'), κ y z ≠ 0 → t' z ≤ t y`;
  `M.Ok`; `N.Ok`
* `h`: `∀ (i : N.Opt) (z : Ω'), N.law i z ≤ ∑ y, M.reach y * κ y z`
* `Ω`, `Ω'`: the outcomes before and behind the channel, finitely many (implicit)
* `ζ`: the exponent, with `hζ`: at least 1
* `κ`: the channel, with `hκ`: its rows are probability laws
* `w`: the volumes before the channel, with `hw`: positive
* `t`, `t'`: the discount factors before and behind it, with `ht`, `ht'`: not negative, and `hl`:
  where `z` can follow `y`, the factor of `z` is at most that of `y`
* `M`: the menu before the channel, with `hM`: its laws are probability laws
* `N`: the menu behind it, with `hN`: its laws are probability laws, and `h`: the domination

The result is the inequality between the counts. -/
theorem channels_count_le {ζ : ℝ} (hζ : 1 ≤ ζ) {κ : Ω → Ω' → ℝ} (hκ : IsChannel κ) {w t : Ω → ℝ}
    {t' : Ω' → ℝ} (hw : ∀ y, 0 < w y) (ht : ∀ y, 0 ≤ t y) (ht' : ∀ z, 0 ≤ t' z)
    (hl : ∀ y z, κ y z ≠ 0 → t' z ≤ t y) {M : Menu Ω} (hM : M.Ok) {N : Menu Ω'} (hN : N.Ok)
    (h : ∀ i z, N.law i z ≤ ∑ y, M.reach y * κ y z) :
    goalCount ζ (stepGoals (through κ w) t') N ≤ goalCount ζ (stepGoals w t) M := by
  have hr := Menu.reach_nonneg hM
  rw [goalCount_step ζ _ ht' hN, goalCount_step ζ w ht hM]
  refine add_le_add le_rfl ?_
  have key : ∀ z, through κ w z ^ (1 - ζ) * (t' z * N.reach z) ^ ζ
      ≤ ∑ y, κ y z * (w y ^ (1 - ζ) * (t y * M.reach y) ^ ζ) := fun z => by
    have h2 : t' z * N.reach z ≤ ∑ y, κ y z * (t y * M.reach y) := by
      obtain ⟨i, hi⟩ := N.exists_reach z
      rw [hi]
      refine (mul_le_mul_of_nonneg_left (h i z) (ht' z)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hk : κ y z = 0
      · rw [hk]; simp
      · calc t' z * (M.reach y * κ y z) = κ y z * (t' z * M.reach y) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hl y z hk) (hr y)) (hκ.1 y z)
    have h5 := volume_jensen Finset.univ hζ (a := fun y => κ y z) (v := w)
      (c := fun y => t y * M.reach y) (fun y _ => hκ.1 y z) (fun y _ => hw y)
      fun y _ => mul_nonneg (ht y) (hr y)
    refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (mul_nonneg (ht' z) (Menu.reach_nonneg hN z)) h2 (zero_le_one.trans hζ))
      (Real.rpow_nonneg (through_nonneg hκ.1 hw z) _)).trans (le_trans (le_of_eq ?_) h5)
    rw [through]
    simp only [mul_comm]
  refine (Finset.sum_le_sum fun z _ => key z).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => by rw [← Finset.sum_mul, hκ.2, one_mul]

/-! ### The number of reachable outcomes -/

open Classical in
/-- **the outcomes that a person can reach**, each by some option with a positive chance.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu

The result is a finite set. -/
noncomputable def Menu.reachable (M : Menu Ω) : Finset Ω := {y | 0 < M.reach y}

/-- **the metric that counts the reachable outcomes**: `log₂` of their number. It reads neither the
volumes nor the times nor how great the chances are. -/
noncomputable def reachMetric : MenuMetric := fun _ _ _ _ M => Real.logb 2 M.reachable.card

/-- the number of reachable outcomes of a coin is 2, that of a sure outcome 1.

* `w`, `t`: volumes and discount factors, which this metric does not read

The result is the pair of equations. -/
theorem reachMetric_coin_sure (w t : Bool → ℝ) :
    reachMetric Bool w t coinMenu = 1 ∧ reachMetric Bool w t sureTrue = 0 := by
  have h1 : coinMenu.reachable = Finset.univ := by
    ext y
    have : coinMenu.reach y = 1 / 2 :=
      le_antisymm (Menu.reach_le fun _ => le_rfl) (coinMenu.le_reach y ())
    simp [Menu.reachable, this]
  have h2 : sureTrue.reachable = {true} := by
    ext y
    have : sureTrue.reach y = if y then 1 else 0 :=
      le_antisymm (Menu.reach_le fun _ => le_rfl) (sureTrue.le_reach y ())
    cases y <;> simp [Menu.reachable, this]
  constructor
  · show Real.logb 2 coinMenu.reachable.card = 1
    rw [h1]
    simp
  · show Real.logb 2 sureTrue.reachable.card = 0
    rw [h2]
    simp

/-! ### The axioms -/

/-- **no power is gained behind a channel** that nobody steers. The reading: the volumes go through
the channel with the probabilities, and no outcome comes earlier behind it.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, `Ω'` before and behind the channel `κ`, the volumes `w`
before it, the discount factors `t`, `t'` of the times before and behind it, and the menu `M`. The
result is a proposition. -/
def AxiomChannel (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω']
  (κ : Ω → Ω' → ℝ) (w t : Ω → ℝ) (t' : Ω' → ℝ) (M : Menu Ω), IsChannel κ → (∀ y, 0 < w y) →
    (∀ y, 0 < t y ∧ t y ≤ 1) → (∀ z, 0 < t' z ∧ t' z ≤ 1) → (∀ y z, κ y z ≠ 0 → t' z ≤ t y) → M.Ok →
      X Ω' (through κ w) t' (M.garble κ) ≤ X Ω w t M

/-- the reading in which every outcome has volume 1, before and behind the channel, and nobody
waits.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, `Ω'` before and behind the channel `κ`, and the menu
`M`. The result is a proposition. -/
def AxiomChannelOnes (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω']
  (κ : Ω → Ω' → ℝ) (M : Menu Ω), IsChannel κ → M.Ok →
    X Ω' (fun _ => 1) (fun _ => 1) (M.garble κ) ≤ X Ω (fun _ => 1) (fun _ => 1) M

open Classical in
/-- **the channel that merges outcomes.**

* `Ω`, `Ω'`: the old and the new outcomes, finitely many (implicit)
* `f`: the new outcome for each old one

The result is the channel without noise that follows `f`. -/
noncomputable def mergeBy (f : Ω → Ω') : Ω → Ω' → ℝ := fun y z => if f y = z then 1 else 0

omit [Fintype Ω] in
/-- merging is a channel.

* `[Fintype Ω']`: `Ω'` is finite
* `Ω`, `Ω'`: the old and the new outcomes (implicit)
* `f`: the new outcome for each old one

The result is the property. -/
theorem mergeBy_channel (f : Ω → Ω') : IsChannel (mergeBy f) :=
  ⟨fun y z => by unfold mergeBy; split_ifs <;> norm_num, fun y => by
    rw [Finset.sum_eq_single (f y) (fun z _ hz => by simp [mergeBy, hz.symm]) (by simp)]
    simp [mergeBy]⟩

/-- **no power is gained by a coarser description of the outcome.** The reading: outcomes that are
no longer told apart become one outcome, whose volume is the sum of theirs.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, `Ω'` of the finer and of the coarser description, the
map `f` between them, the volumes `w`, the discount factors `t`, `t'` of the times (no outcome comes
earlier in the coarser description), and the menu `M`. The result is a proposition. -/
def AxiomCoarser (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω'] (f : Ω → Ω')
  (w t : Ω → ℝ) (t' : Ω' → ℝ) (M : Menu Ω), (∀ y, 0 < w y) → (∀ y, 0 < t y ∧ t y ≤ 1) →
    (∀ z, 0 < t' z ∧ t' z ≤ 1) → (∀ y, t' (f y) ≤ t y) → M.Ok →
      X Ω' (through (mergeBy f) w) t' (M.garble (mergeBy f)) ≤ X Ω w t M

/-- the reading in which a merged outcome has volume 1, like each of its parts, and nobody waits.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, `Ω'` of the finer and of the coarser description, the
map `f` between them, and the menu `M`. The result is a proposition. -/
def AxiomCoarserOnes (X : MenuMetric) : Prop := ∀ (Ω Ω' : Type) [Fintype Ω] [Fintype Ω']
  (f : Ω → Ω') (M : Menu Ω), M.Ok →
    X Ω' (fun _ => 1) (fun _ => 1) (M.garble (mergeBy f)) ≤ X Ω (fun _ => 1) (fun _ => 1) M

/-- **what can be simulated from a menu.** A random number `k`, seen on both sides, selects how each
new option `b` uses the old ones, and through which channel the outcome is seen.

* `B`: the options, finitely many and at least one (implicit)
* `[Fintype Ω]`, `[Fintype K]`, `[Fintype B]`, `[Nonempty B]`: `Ω` is finite; `K` is finite; `B` is
  finite; `B` is not empty
* `Ω`, `Ω'`: the old and the new outcomes, finitely many (implicit)
* `M`: the menu that is used
* `K`: the values of the random number, `B`: the new options (implicit)
* `g`: the law of the random number
* `R`: the chance to take each old option, for each number and each new option
* `κ`: the channel for each number

The result is a menu on the new outcomes. -/
noncomputable def Menu.simulated {K B : Type} [Fintype K] [Fintype B] [Nonempty B] (M : Menu Ω)
    (g : K → ℝ) (R : K → B → M.Opt → ℝ) (κ : K → Ω → Ω' → ℝ) : Menu Ω' where
  Opt := B
  law := fun b z => ∑ k, g k * ∑ i, R k b i * ∑ y, M.law i y * κ k y z

/-- **what can be simulated from a menu gives no more power than the menu.** The reading: the
volumes go through the mean of the channels.

* `X`: the metric

The axiom quantifies over the outcomes `Ω`, `Ω'` before and behind the channels, the random numbers
`K` with the law `g`, the new options `B`, the menu `M`, the use `R` of its options, the channels
`κ`, the volumes `w`, and the discount factors `t`, `t'` of the times (no outcome comes earlier
behind the channels). The result is a proposition. -/
def AxiomSimulated (X : MenuMetric) : Prop := ∀ (Ω Ω' K B : Type) [Fintype Ω] [Fintype Ω']
  [Fintype K] [Fintype B] [Nonempty B] (M : Menu Ω) (g : K → ℝ) (R : K → B → M.Opt → ℝ)
  (κ : K → Ω → Ω' → ℝ) (w t : Ω → ℝ) (t' : Ω' → ℝ), M.Ok → (∀ k, 0 ≤ g k) → ∑ k, g k = 1 →
    (∀ k b, (∀ i, 0 ≤ R k b i) ∧ ∑ i, R k b i = 1) → (∀ k, IsChannel (κ k)) → (∀ y, 0 < w y) →
      (∀ y, 0 < t y ∧ t y ≤ 1) → (∀ z, 0 < t' z ∧ t' z ≤ 1) → (∀ k y z, κ k y z ≠ 0 → t' z ≤ t y) →
        X Ω' (through (fun y z => ∑ k, g k * κ k y z) w) t' (M.simulated g R κ) ≤ X Ω w t M

/-! ### Verdicts -/

/-- the total over the one option of `sureTrue`.

The result is the equation. -/
theorem sum_unit : ∑ _ : sureTrue.Opt, (1 : ℝ) = 1 := by
  show ∑ _ : Unit, (1 : ℝ) = 1
  simp

/-- **no power is gained behind a channel exactly if `ζ ≥ 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem channel_iff {ζ : ℝ} (hζ : 0 < ζ) : AxiomChannel (noteMetric ζ) ↔ 1 ≤ ζ := by
  constructor
  · intro H
    by_contra h
    exact absurd (H Bool Unit merge (fun _ => 1) (fun _ => 1) (fun _ => 1) sureTrue
      ⟨fun _ _ => zero_le_one, fun _ => by simp [merge]⟩ (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) (fun _ => ⟨one_pos, le_rfl⟩) (fun _ _ _ => le_rfl) sureTrue_ok)
      (not_power_channel hζ (not_le.1 h)).not_ge
  · intro h Ω Ω' _ _ κ w t t' M hκ hw ht ht' hl hM
    exact power_channel h hκ.1 hκ.2 hw (fun y => (ht y).1.le) (fun z => (ht' z).1.le) hl hM

/-- **with volumes 1 on both sides only `ζ = 1` is left**: for `ζ > 1` to forget a distinction can
raise the note's metric, for `ζ < 1` to draw a distinction by lot can raise it.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem channelOnes_iff {ζ : ℝ} (hζ : 0 < ζ) : AxiomChannelOnes (noteMetric ζ) ↔ ζ = 1 := by
  constructor
  · intro H
    have h1 := H Bool Bool (fun _ y => if y then 1 else 0) coinMenu
      ⟨fun _ y => by cases y <;> simp, fun _ => by simp⟩ coinMenu_ok
    have h2 := H Bool Bool (fun _ _ => 1 / 2) sureTrue
      ⟨fun _ _ => by norm_num, fun _ => by simp⟩ sureTrue_ok
    rw [coinMenu, single_forget (by simp)] at h1
    rw [sureTrue, single_forget (by simp)] at h2
    exact le_antisymm ((coin_sure_iff hζ).2.1 h1) ((coin_sure_iff hζ).1.1 h2)
  · rintro rfl Ω Ω' _ _ κ M hκ hM
    show noteMenu 1 _ _ _ ≤ noteMenu 1 _ _ _
    rw [channels_one _ (through κ fun _ => 1)]
    exact power_channel le_rfl hκ.1 hκ.2 (fun _ => one_pos) (fun _ => zero_le_one)
      (fun _ => zero_le_one) (fun _ _ _ => le_rfl) hM

/-- **no power is gained by a coarser description exactly if `ζ ≥ 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem coarser_iff {ζ : ℝ} (hζ : 0 < ζ) : AxiomCoarser (noteMetric ζ) ↔ 1 ≤ ζ := by
  constructor
  · intro H
    by_contra h
    have e : merge = mergeBy fun _ => () := by
      funext y z
      simp [merge, mergeBy]
    have h1 := H Bool Unit (fun _ => ()) (fun _ => 1) (fun _ => 1) (fun _ => 1) sureTrue
      (fun _ => one_pos) (fun _ => ⟨one_pos, le_rfl⟩) (fun _ => ⟨one_pos, le_rfl⟩) (fun _ => le_rfl)
      sureTrue_ok
    rw [← e] at h1
    exact absurd h1 (not_power_channel hζ (not_le.1 h)).not_ge
  · intro h Ω Ω' _ _ f w t t' M hw ht ht' hl hM
    refine (channel_iff hζ).2 h Ω Ω' _ w t t' M (mergeBy_channel f) hw ht ht' (fun y z hz => ?_) hM
    have : f y = z := by
      by_contra hc
      exact hz (by simp [mergeBy, hc])
    exact this ▸ hl y

omit [Fintype Ω] in
/-- for a positive exponent of at most 1, the power of a sum is at most the sum of the powers.

* `ha`, `hζ`, `h1`: `∀ (y : Ω), 0 ≤ a y`; `0 < ζ`; `ζ ≤ 1`
* `Ω`: the names of the terms (implicit)
* `s`: the terms of the sum
* `a`: the numbers, with `ha`: not negative
* `ζ`: the exponent, with `hζ`, `h1`: positive and at most 1

The result is the inequality. -/
theorem rpow_sum_le (s : Finset Ω) {a : Ω → ℝ} (ha : ∀ y, 0 ≤ a y) {ζ : ℝ} (hζ : 0 < ζ)
    (h1 : ζ ≤ 1) : (∑ y ∈ s, a y) ^ ζ ≤ ∑ y ∈ s, a y ^ ζ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow hζ.ne']
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy]
    exact (Real.rpow_add_le_add_rpow (ha y) (Finset.sum_nonneg fun j _ => ha j) hζ.le h1).trans
      (add_le_add le_rfl ih)

/-- **if a merged outcome has volume 1 like each of its parts, a coarser description never raises
the note's metric exactly for `ζ ≤ 1`**; the number of reachable outcomes never rises.

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the pair of the two verdicts. -/
theorem coarserOnes_verdicts {ζ : ℝ} (hζ : 0 < ζ) :
    (AxiomCoarserOnes (noteMetric ζ) ↔ ζ ≤ 1) ∧ AxiomCoarserOnes reachMetric := by
  refine ⟨⟨fun H => ?_, fun h Ω Ω' _ _ f M hM => ?_⟩, ?_⟩
  · have h1 := H Bool Bool (fun _ => true) coinMenu coinMenu_ok
    have e : mergeBy (fun _ : Bool => true) = fun _ y => if y then (1 : ℝ) else 0 := by
      funext x y
      cases y <;> simp [mergeBy]
    rw [e, coinMenu, single_forget (by simp)] at h1
    exact (coin_sure_iff hζ).2.1 h1
  · have hc := mergeBy_channel f
    have hg := hM.garble hc.1 hc.2
    have h0 : ∀ _ : Ω, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
    have h0' : ∀ _ : Ω', (0 : ℝ) ≤ 1 := fun _ => zero_le_one
    have hr := Menu.reach_nonneg hM
    refine (channels_le_iff hζ h0' h0' h0 h0 hg hM).2 ?_
    rw [goalCount_step _ _ h0' hg, goalCount_step _ _ h0 hM]
    simp only [Real.one_rpow, one_mul]
    refine add_le_add le_rfl ?_
    have e : ∀ y, ∑ z, (M.reach y * mergeBy f y z) ^ ζ = M.reach y ^ ζ := fun y => by
      rw [Finset.sum_eq_single (f y)
        (fun z _ hz => by simp [mergeBy, hz.symm, Real.zero_rpow hζ.ne']) (by simp)]
      simp [mergeBy]
    simp only [← e]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun z _ => ?_
    refine (Real.rpow_le_rpow (Menu.reach_nonneg hg z) (Menu.reach_le fun (i : M.Opt) => ?_)
      hζ.le).trans (rpow_sum_le _ (fun y => mul_nonneg (hr y) (hc.1 y z)) hζ h)
    exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (M.le_reach y i) (hc.1 y z)
  · intro Ω Ω' _ _ f M hM
    classical
    have hg := hM.garble (mergeBy_channel f).1 (mergeBy_channel f).2
    have hsub : (M.garble (mergeBy f)).reachable ⊆ M.reachable.image f := by
      intro z hz
      rw [Menu.reachable, Finset.mem_filter_univ] at hz
      obtain ⟨i, hi⟩ := (M.garble (mergeBy f)).exists_reach z
      rw [hi] at hz
      obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hz)
      have hf : f y = z := by
        by_contra hc
        exact hy (by simp [mergeBy, hc])
      refine Finset.mem_image.2 ⟨y, ?_, hf⟩
      rw [Menu.reachable, Finset.mem_filter_univ]
      exact (lt_of_le_of_ne ((hM i).1 y) (Ne.symm (left_ne_zero_of_mul hy))).trans_le
        (M.le_reach y i)
    have hne : 0 < (M.garble (mergeBy f)).reachable.card := by
      obtain ⟨i⟩ := M.ne
      obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rw [(hg i).2]; exact one_ne_zero : ∑ z, (M.garble (mergeBy f)).law i z ≠ 0)
      refine Finset.card_pos.2 ⟨z, ?_⟩
      rw [Menu.reachable, Finset.mem_filter_univ]
      exact (lt_of_le_of_ne ((hg i).1 z) (Ne.symm hz)).trans_le
        ((M.garble (mergeBy f)).le_reach z i)
    have hle : (M.garble (mergeBy f)).reachable.card ≤ M.reachable.card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    exact Real.logb_le_logb_of_le one_lt_two (Nat.cast_pos.2 hne) (Nat.cast_le.2 hle)

/-- the simulated menu is a menu.

* `B`: the options, finitely many and at least one (implicit)
* `[Fintype Ω]`, `[Fintype Ω']`, `[Fintype K]`, `[Fintype B]`, `[Nonempty B]`: `Ω` is finite; `Ω'`
  is finite; `K` is finite; `B` is finite; `B` is not empty
* `hM`, `h0`, `h1`, `hκ`: `M.Ok`; `∀ (k : K), 0 ≤ g k`; `∑ k, g k = 1`; `∀ (k : K), Pool.IsChannel
  (κ k)`
* `hR`: `∀ (k : K) (b : B), (∀ (i : M.Opt), 0 ≤ R k b i) ∧ ∑ i, R k b i = 1`
* `Ω`, `Ω'`: the old and the new outcomes, finitely many (implicit)
* `K`: the values of the random number, `B`: the new options (implicit)
* `M`: the menu that is used, with `hM`: its laws are probability laws
* `g`: the law of the random number, with `h0`, `h1`: it is a probability law
* `R`: the use of the old options, with `hR`: for each number and new option a probability law
* `κ`: the channels, with `hκ`: their rows are probability laws

The result is the property. -/
theorem Menu.Ok.simulated {K B : Type} [Fintype K] [Fintype B] [Nonempty B] {M : Menu Ω} (hM : M.Ok)
    {g : K → ℝ} (h0 : ∀ k, 0 ≤ g k) (h1 : ∑ k, g k = 1) {R : K → B → M.Opt → ℝ}
    (hR : ∀ k b, (∀ i, 0 ≤ R k b i) ∧ ∑ i, R k b i = 1) {κ : K → Ω → Ω' → ℝ}
    (hκ : ∀ k, IsChannel (κ k)) : (M.simulated g R κ).Ok := fun b => by
  refine ⟨fun z => Finset.sum_nonneg fun k _ => mul_nonneg (h0 k) (Finset.sum_nonneg fun i _ =>
    mul_nonneg ((hR k b).1 i) (Finset.sum_nonneg fun y _ => mul_nonneg ((hM i).1 y)
      ((hκ k).1 y z))), ?_⟩
  show ∑ z, ∑ k, g k * ∑ i, R k b i * ∑ y, M.law i y * κ k y z = 1
  rw [Finset.sum_comm, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have : ∀ i, ∑ z, R k b i * ∑ y, M.law i y * κ k y z = R k b i := fun i => by
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [← Finset.mul_sum, (hκ k).2, mul_one, (hM i).2]
  simp only [this, (hR k b).2, mul_one]

/-- **what can be simulated from a menu gives no more power than the menu, exactly if `ζ ≥ 1`.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent, with `hζ`: positive

The result is the equivalence. -/
theorem simulated_iff {ζ : ℝ} (hζ : 0 < ζ) : AxiomSimulated (noteMetric ζ) ↔ 1 ≤ ζ := by
  constructor
  · intro H
    by_contra h
    have h1 := H Bool Unit Unit Unit sureTrue (fun _ => 1) (fun _ _ _ => 1) (fun _ => merge)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) sureTrue_ok (fun _ => zero_le_one) (by simp)
      (fun _ _ => ⟨fun _ => zero_le_one, sum_unit⟩)
      (fun _ => ⟨fun _ _ => zero_le_one, fun _ => by simp [merge]⟩) (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) (fun _ => ⟨one_pos, le_rfl⟩) fun _ _ _ _ => le_rfl
    have e1 : (fun y z => ∑ _ : Unit, (1 : ℝ) * merge y z) = merge := by
      funext y z
      simp
    have e2 : sureTrue.simulated (fun _ : Unit => 1) (fun _ (_ : Unit) _ => 1) (fun _ => merge)
        = sureTrue.garble merge := by
      unfold Menu.simulated Menu.garble sureTrue Menu.single
      congr 1
      funext i z
      simp
    rw [e1, e2] at h1
    exact absurd h1 (not_power_channel hζ (not_le.1 h)).not_ge
  · intro h Ω Ω' K B _ _ _ _ _ M g R κ w t t' hM h0 h1 hR hκ hw ht ht' hl
    have hc : IsChannel fun y z => ∑ k, g k * κ k y z := by
      refine ⟨fun y z => Finset.sum_nonneg fun k _ => mul_nonneg (h0 k) ((hκ k).1 y z), fun y => ?_⟩
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, (hκ _).2, mul_one, h1]
    have hN := hM.simulated h0 h1 hR hκ
    refine (channels_le_iff hζ (through_nonneg hc.1 hw) (fun z => (ht' z).1.le) (fun y => (hw y).le)
      (fun y => (ht y).1.le) hN hM).2 (channels_count_le h hc hw (fun y => (ht y).1.le)
        (fun z => (ht' z).1.le) (fun y z hz => ?_) hM hN fun b z => ?_)
    · obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
      exact hl k y z (right_ne_zero_of_mul hk)
    · show ∑ k, g k * ∑ i, R k b i * ∑ y, M.law i y * κ k y z ≤ _
      calc _ ≤ ∑ k, g k * ∑ i, R k b i * ∑ y, M.reach y * κ k y z :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_right (M.le_reach y i) ((hκ k).1 y z)) ((hR k b).1 i)) (h0 k)
        _ = ∑ k, g k * ∑ y, M.reach y * κ k y z := by
            simp only [← Finset.sum_mul, (hR _ b).2, one_mul]
        _ = _ := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring

/-- **the number of reachable outcomes can rise behind a channel**: a lottery after a sure outcome
makes two outcomes reachable. It therefore fails both axioms.

The result is the pair of the two negations. -/
theorem not_reach_channel : ¬ AxiomChannel reachMetric ∧ ¬ AxiomSimulated reachMetric := by
  have e : sureTrue.garble (fun _ _ => 1 / 2) = coinMenu := single_forget (by simp) _
  constructor
  · intro H
    have h := H Bool Bool (fun _ _ => 1 / 2) (fun _ => 1) (fun _ => 1) (fun _ => 1) sureTrue
      ⟨fun _ _ => by norm_num, fun _ => by simp⟩ (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) (fun _ => ⟨one_pos, le_rfl⟩) (fun _ _ _ => le_rfl) sureTrue_ok
    rw [e, (reachMetric_coin_sure _ _).1, (reachMetric_coin_sure _ _).2] at h
    exact absurd h (by norm_num)
  · intro H
    have h := H Bool Bool Unit Unit sureTrue (fun _ => 1) (fun _ _ _ => 1) (fun _ _ _ => 1 / 2)
      (fun _ => 1) (fun _ => 1) (fun _ => 1) sureTrue_ok (fun _ => zero_le_one) (by simp)
      (fun _ _ => ⟨fun _ => zero_le_one, sum_unit⟩)
      (fun _ => ⟨fun _ _ => by norm_num, fun _ => by simp⟩) (fun _ => one_pos)
      (fun _ => ⟨one_pos, le_rfl⟩) (fun _ => ⟨one_pos, le_rfl⟩) fun _ _ _ _ => le_rfl
    have e2 : sureTrue.simulated (fun _ : Unit => 1) (fun _ (_ : Unit) _ => 1) (fun _ _ _ => 1 / 2)
        = coinMenu := by
      unfold Menu.simulated sureTrue coinMenu Menu.single
      congr 1
      funext i z
      simp
    rw [e2, (reachMetric_coin_sure _ _).1, (reachMetric_coin_sure _ _).2] at h
    exact absurd h (by norm_num)

end Pool

end SafeAgents
