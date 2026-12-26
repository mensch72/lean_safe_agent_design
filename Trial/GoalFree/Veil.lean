import Trial.GoalFree.PeopleMetrics

/-!
# Trial: chance for one human and inequality between humans

Definitions for review (plan rule 37), and theorems. A lot can decide which of several situations
one human will have. Or a group can be split into shares that have these situations. The axiom
`AxiomVeil` treats the two alike: a group in which the share `γ_c` of the humans has the situation
`S_c` is worth as much as one human for whom a lot with the chances `γ_c`, which they will see,
decides between the `S_c`. This is the idea of the veil of ignorance: to value a group, think of one
human who does not know yet which place in it they will have.

* `peoplePower_veil_iff`: the power of all `−(1/ξ) log₂ ∑ w 2^(−ξ X(S))` meets the axiom exactly if
  `X` takes, after a lot that is seen, the mean of order `−ξ` of the numbers `2^X` of options.
* `not_mean_of_neg`: with the list of `family_iff` no metric for one human takes the mean of a
  negative order.
* **`people_veil_iff`**: the axioms on several persons, the list of `family_iff` for one human
  alone, and the veil axiom hold together exactly for `(1/β) log₂ ∑ w 2^(β X(S))` with
  `0 < β ≤ 1`, where `X` is the metric of the family of the same order `β`. For `β = 1` this is the
  logarithm of the number of options of all humans together.
* **`not_veil_of_noComp`**: so with "no compensation" the veil axiom fails, whichever metric of the
  family is taken for one human. `regKlyubin ζ r` (`β = 0`) fails it even without "no
  compensation" (`not_veil_of_bits`).
* `peoplePower_times`: `k` times as many humans in the same situations change the power of all by
  `−(1/ξ) log₂ k`; so the veil axiom, which speaks of one human in total, says for any other total
  that the value is the one of the lot plus a term that depends only on the number of humans.
* `veil_spread`: whatever else holds, with the veil axiom and with no gain on average by drawing a
  lot, a group of one human in total is worth at least the mean of the powers of its shares, in
  bits.

**Status**: definitions, for review; theorems proved with the standard axioms only; no `sorry`.
-/

namespace SafeAgents

namespace GoalFree

open WholeAgg WholeLow

variable {X : Situation → ℝ} {Φ : Multiset (ℝ × Situation) → ℝ}

/-! ### The axiom -/

/-- **A group, given as a family**: the player `h` stands for `w h` humans and has the situation
`S h`.

* `[Fintype H]`: `H` is finite
* `H`: the players, a finite type (implicit)
* `w`: the numbers of humans
* `S`: the situations

The result is the group, a multiset of pairs (number of humans, situation). -/
def people {H : Type} [Fintype H] (w : H → ℝ) (S : H → Situation) : Multiset (ℝ × Situation) :=
  Finset.univ.val.map fun h => (w h, S h)

/-- a family of players is a group.

* `H`: the players (implicit)
* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hw`, `hS`: `∀ (h : H), 0 < w h`; `∀ (h : H), (S h).Ok`
* `w`: the numbers of humans (implicit), with `hw`: positive
* `S`: the situations (implicit), with `hS`: sound

The result is `IsPeople (people w S)`. -/
theorem isPeople_people {H : Type} [Fintype H] [Nonempty H] {w : H → ℝ} {S : H → Situation}
    (hw : ∀ h, 0 < w h) (hS : ∀ h, (S h).Ok) : IsPeople (people w S) :=
  ⟨fun e => (Finset.univ_nonempty (α := H)).ne_empty
      (Finset.val_eq_zero.1 (Multiset.map_eq_zero.1 e)), fun q hq => by
    obtain ⟨h, _, rfl⟩ := Multiset.mem_map.1 hq
    exact ⟨hw h, hS h⟩⟩

/-- **The veil of ignorance**: a group in which the share `γ c` of the humans has the situation
`S c` is worth as much as one human for whom a lot with these chances, which they will see, decides
which of the situations it will be.

* `Φ`: the value of a group

The axiom quantifies over the cases `C`, the shares or chances `γ`, and the situations `S`. The
result is a proposition. -/
def AxiomVeil (Φ : Multiset (ℝ × Situation) → ℝ) : Prop :=
  ∀ (C : Type) [Fintype C] (γ : C → ℝ) (S : C → Situation), (∀ c, 0 < γ c) → ∑ c, γ c = 1 →
    (∀ c, (S c).Ok) → Φ (people γ S) = alone Φ (lot γ S)

/-- the power of all, for a group that is given as a family.

* `[Fintype H]`: `H` is finite
* `ξ`: the exponent
* `X`: the metric for one human
* `H`: the players (implicit)
* `w`, `S`: their numbers of humans and their situations

The result is the equation. -/
theorem peoplePower_people (ξ : ℝ) (X : Situation → ℝ) {H : Type} [Fintype H] (w : H → ℝ)
    (S : H → Situation) :
    peoplePower ξ X (people w S) = levelL ξ (∑ h, w h * lowOf ξ (X (S h))) := by
  rw [peoplePower, people, Multiset.map_map, aggOf, aggLow, Multiset.map_map]
  rfl

/-! ### When the form meets it -/

/-- **The power of all meets the veil axiom exactly if the metric for one human takes the mean of
the order `−ξ`** after a lot that is seen.

* `hξ`: `ξ ≠ 0`
* `ξ`: the exponent (implicit), with `hξ`: not 0
* `X`: the metric for one human (implicit)

The result is the equivalence. -/
theorem peoplePower_veil_iff {ξ : ℝ} (hξ : ξ ≠ 0) :
    AxiomVeil (peoplePower ξ X) ↔ AxiomSeenLotMean (-ξ) X := by
  have l : ∀ x : ℝ, (2 : ℝ) ^ (-ξ * x) = lowOf ξ x := fun x => by rw [lowOf, neg_mul]
  constructor
  · intro h C _ γ S h0 h1 hS
    have e := h C γ S h0 h1 hS
    have : Nonempty C := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
      exact zero_ne_one h1
    have pos : 0 < ∑ c, γ c * lowOf ξ (X (S c)) :=
      Finset.sum_pos (fun c _ => mul_pos (h0 c) (lowOf_pos ξ _)) Finset.univ_nonempty
    rw [alone_peoplePower hξ, peoplePower_people] at e
    simp only [l]
    rw [← e, lowOf_levelL hξ pos]
  · intro h C _ γ S h0 h1 hS
    have e := h C γ S h0 h1 hS
    simp only [l] at e
    rw [alone_peoplePower hξ, peoplePower_people, ← e, levelL_lowOf hξ]

/-- **More humans in the same situations**: if each player stands for `k` times as many humans, the
power of all rises by `−(1/ξ) log₂ k`.

* `[Fintype H]`, `[Nonempty H]`: `H` is finite; `H` is not empty
* `hw`, `hk`: `∀ (h : H), 0 < w h`; `0 < k`
* `ξ`: the exponent
* `X`: the metric for one human
* `H`: the players (implicit)
* `w`, `S`: their numbers of humans and their situations, with `hw`: the numbers are positive
* `k`: the factor (implicit), with `hk`: positive

The result is the equation. -/
theorem peoplePower_times (ξ : ℝ) (X : Situation → ℝ) {H : Type} [Fintype H] [Nonempty H]
    {w : H → ℝ} (S : H → Situation) (hw : ∀ h, 0 < w h) {k : ℝ} (hk : 0 < k) :
    peoplePower ξ X (people (fun h => k * w h) S) = levelL ξ k + peoplePower ξ X (people w S) := by
  rw [peoplePower_people, peoplePower_people, ← levelL_mul ξ hk
    (Finset.sum_pos (fun h _ => mul_pos (hw h) (lowOf_pos ξ _)) Finset.univ_nonempty),
    Finset.mul_sum]
  exact congrArg (levelL ξ) (Finset.sum_congr rfl fun h _ => mul_assoc _ _ _)

/-- the veil axiom reads a value only on groups.

* `hΦ`: `GoalFree.AxiomVeil Φ`
* `h`: `∀ (m : Multiset (ℝ × GoalFree.Situation)), GoalFree.IsPeople m → Φ m = Ψ m`
* `Φ`, `Ψ`: two values of groups (implicit), with `hΦ`: the first meets the axiom, `h`: they agree
  on all groups

The result is `AxiomVeil Ψ`. -/
theorem AxiomVeil.congr {Ψ : Multiset (ℝ × Situation) → ℝ} (hΦ : AxiomVeil Φ)
    (h : ∀ m, IsPeople m → Φ m = Ψ m) : AxiomVeil Ψ := fun C _ γ S h0 h1 hS => by
  have : Nonempty C := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  rw [← h _ (isPeople_people h0 hS), hΦ C γ S h0 h1 hS]
  exact h _ (isPeople_one one_pos (ok_lot h0 h1 hS))

/-- **No metric that meets the list of `family_iff` takes the mean of a negative order** after a lot
that is seen: a fair lot between nothing and one bit is worth at least half a bit to it, and less by
such a mean.

* `hX`, `hs`, `hg`, `hβ`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`;
  `GoalFree.AxiomLotNoGain X`; `β < 0`
* `hm`: `GoalFree.AxiomSeenLotMean β X`
* `X`: the metric (implicit), with `hX`: the option axioms, `hs`: a scale after a lot that is seen,
  `hg`: no gain on average by drawing a lot
* `β`: the order (implicit), with `hβ`: negative, `hm`: the metric takes this mean

The result is a contradiction. -/
theorem not_mean_of_neg (hX : OptionAxioms X) (hs : AxiomSeenLot X) (hg : AxiomLotNoGain X) {β : ℝ}
    (hβ : β < 0) (hm : AxiomSeenLotMean β X) : False := by
  have o1 := ok_sure (a := 1) one_pos (le_refl (0 : ℝ))
  have hsh := hX.shared hs
  have g := hg Bool (fun _ => 1 / 2) (fun b => cond b (freeChoice Bool) (sure 1 0))
    (fun _ => one_half_pos) (by rw [Fintype.sum_bool]; norm_num) (ok_cond (ok_freeChoice Bool) o1)
  rw [Fintype.sum_bool] at g
  replace g : 1 / 2 * X (freeChoice Bool) + 1 / 2 * X (sure 1 0) ≤
      X (lot (fun _ : Bool => 1 / 2) fun b => cond b (freeChoice Bool) (sure 1 0)) := g
  rw [freeChoice_bool hsh hX.optionsAdd, sureWorld_of hsh] at g
  have e := fairLot_mean hsh hX.optionsAdd hm
  have k := fairMean_bits_lt hβ.ne
  rw [← e, Real.rpow_lt_rpow_left_iff one_lt_two] at k
  nlinarith

/-! ### The characterisation -/

/-- a mean of an order is read only on sound situations.

* `hY`, `h`: `GoalFree.AxiomSeenLotMean β Y`; `∀ (S : GoalFree.Situation), S.Ok → X S = Y S`
* `β`: the order (implicit)
* `X`, `Y`: two metrics (implicit), with `hY`: the second takes the mean, `h`: they agree on all
  sound situations

The result is `AxiomSeenLotMean β X`. -/
theorem AxiomSeenLotMean.congr {β : ℝ} {Y : Situation → ℝ} (hY : AxiomSeenLotMean β Y)
    (h : ∀ S : Situation, S.Ok → X S = Y S) : AxiomSeenLotMean β X := fun C _ γ S h0 h1 hS => by
  rw [h _ (ok_lot h0 h1 hS), hY C γ S h0 h1 hS]
  exact Finset.sum_congr rfl fun c _ => by rw [h _ (hS c)]

/-- the veil axiom fixes the exponent of the power of all and the order of the mean together.

* `hX`, `hs`, `hg`, `hξ`: `GoalFree.OptionAxioms X`; `GoalFree.AxiomSeenLot X`;
  `GoalFree.AxiomLotNoGain X`; `ξ ≠ 0`
* `hm`: `GoalFree.AxiomSeenLotMean (-ξ) X`
* `X`: the metric for one human (implicit), with `hX`, `hs`, `hg`: the list of `family_iff`
* `ξ`: the exponent (implicit), with `hξ`: not 0, `hm`: the metric takes the mean of the order `−ξ`

The result: `−1 ≤ ξ < 0`, and the metric is the one of the family with the order `−ξ`. -/
theorem veil_order (hX : OptionAxioms X) (hs : AxiomSeenLot X) (hg : AxiomLotNoGain X) {ξ : ℝ}
    (hξ : ξ ≠ 0) (hm : AxiomSeenLotMean (-ξ) X) : 0 < -ξ ∧ -ξ ≤ 1 ∧
      ∃ ζ r : ℝ, 1 ≤ ζ ∧ 0 ≤ r ∧ ∀ S : Situation, S.Ok → X S = familyPower (-ξ) ζ r S := by
  have hsh := hX.shared hs
  have hneg : 0 < -ξ := by
    rcases lt_or_gt_of_ne hξ with h | h
    · linarith
    · exact (not_mean_of_neg hX hs hg (neg_neg_of_pos h) hm).elim
  obtain ⟨β, ζ, r, h0, h1, hζ, hr, e⟩ := (family_iff X).1 ⟨hX, hs, hg⟩
  have hβ : -ξ = β := by
    rcases h0.eq_or_lt with rfl | h0
    · rw [familyPower_zero] at e
      exact (not_mean_of_bits hsh hX.optionsAdd (neg_ne_zero.2 hξ) hm
        ((regAxioms_iff X).2 ⟨ζ, r, hζ, hr, e⟩).seenLotBits).elim
    · exact order_unique hsh hX.optionsAdd hneg h0 hm
        ((familyPower_mean h0 h1 hζ hr).2.congr e)
  exact ⟨hneg, hβ ▸ h1, ζ, r, hζ, hr, hβ ▸ e⟩

/-- **Chance for one human and inequality between humans treated alike.** The axioms on several
persons, the list of `family_iff` for one human alone, and the veil axiom hold together exactly for
`(1/β) log₂ ∑ w 2^(β X(S))` with `0 < β ≤ 1`, where `X` is the metric of the family of the same
order.

* `Φ`: the value of a group

The result is the equivalence. -/
theorem people_veil_iff (Φ : Multiset (ℝ × Situation) → ℝ) :
    (PeopleAxioms Φ ∧
        (OptionAxioms (alone Φ) ∧ AxiomSeenLot (alone Φ) ∧ AxiomLotNoGain (alone Φ)) ∧
        AxiomVeil Φ) ↔
      ∃ β ζ r : ℝ, 0 < β ∧ β ≤ 1 ∧ 1 ≤ ζ ∧ 0 ≤ r ∧
        ∀ m, IsPeople m → Φ m = peoplePower (-β) (familyPower β ζ r) m := by
  constructor
  · rintro ⟨hp, ⟨hX, hs, hg⟩, hv⟩
    obtain ⟨ξ, hξ, e⟩ := people_form hp fun x hx => hX.exists_value hs hg hx
    obtain ⟨h0, h1, ζ, r, hζ, hr, e'⟩ :=
      veil_order hX hs hg hξ ((peoplePower_veil_iff hξ).1 (hv.congr e))
    refine ⟨-ξ, ζ, r, h0, h1, hζ, hr, fun m hm => ?_⟩
    rw [neg_neg]
    exact (e m hm).trans (peoplePower_congr fun q hq => e' _ (hm.member q hq).2)
  · rintro ⟨β, ζ, r, h0, h1, hζ, hr, e⟩
    have hn : -β ≠ 0 := (neg_neg_of_pos h0).ne
    obtain ⟨a1, a2, a3⟩ := familyPower_axioms h0.le h1 hζ hr
    refine ⟨(peoplePower_axioms hn a1.oneAfterOther).congr e, ?_, ?_⟩
    · exact (family_iff _).2 ⟨β, ζ, r, h0.le, h1, hζ, hr, fun S hS =>
        (e _ (isPeople_one one_pos hS)).trans (alone_peoplePower hn _ S)⟩
    · refine AxiomVeil.congr ((peoplePower_veil_iff hn).2 ?_) fun m hm => (e m hm).symm
      rw [neg_neg]
      exact (familyPower_mean h0 h1 hζ hr).2

/-- **With "no compensation" the veil axiom fails**, whichever metric of the family is taken for one
human.

* `hp`, `hn`, `hX`, `hs`: `GoalFree.PeopleAxioms Φ`; `GoalFree.AxiomPeopleNoComp Φ`;
  `GoalFree.OptionAxioms (GoalFree.alone Φ)`; `GoalFree.AxiomSeenLot (GoalFree.alone Φ)`
* `hg`: `GoalFree.AxiomLotNoGain (GoalFree.alone Φ)`
* `Φ`: the value of a group (implicit), with `hp`: the axioms on several persons, `hn`: no
  compensation, `hX`, `hs`, `hg`: the list of `family_iff` for one human alone

The result is `¬ AxiomVeil Φ`. -/
theorem not_veil_of_noComp (hp : PeopleAxioms Φ) (hn : AxiomPeopleNoComp Φ)
    (hX : OptionAxioms (alone Φ)) (hs : AxiomSeenLot (alone Φ)) (hg : AxiomLotNoGain (alone Φ)) :
    ¬ AxiomVeil Φ := fun hv => by
  obtain ⟨ξ, β, ζ, r, hξ, h0, h1, hζ, hr, e⟩ :=
    (people_family_iff Φ).1 ⟨hp, hn, hX, hs, hg⟩
  have hm := (peoplePower_veil_iff hξ.ne').1 (hv.congr e)
  obtain ⟨a1, a2, a3⟩ := familyPower_axioms h0 h1 hζ hr
  exact not_mean_of_neg a1 a2 a3 (neg_neg_of_pos hξ) hm

/-- **With the list of `regKlyubin ζ r` for one human the veil axiom fails even without "no
compensation"**: for shares that sum to 1 it asks for the mean of the powers in bits, and no value
of groups that the axioms on several persons allow is such a mean.

* `hp`, `hX`: `GoalFree.PeopleAxioms Φ`; `GoalFree.RegAxioms (GoalFree.alone Φ)`
* `Φ`: the value of a group (implicit), with `hp`: the axioms on several persons, `hX`: the list
  `RegAxioms` for one human alone

The result is `¬ AxiomVeil Φ`. -/
theorem not_veil_of_bits (hp : PeopleAxioms Φ) (hX : RegAxioms (alone Φ)) : ¬ AxiomVeil Φ :=
  fun hv => by
    have h1 : alone Φ (freeChoice Bool) = 1 := freeChoice_bool hX.shared hX.optionsAdd
    obtain ⟨ξ, hξ, e⟩ := people_form hp fun x hx =>
      exists_value hX.shared (Or.inl hX.seenLotBits) (ok_freeChoice Bool) (h1 ▸ one_pos) hx
    exact not_mean_of_bits hX.shared hX.optionsAdd (neg_ne_zero.2 hξ)
      ((peoplePower_veil_iff hξ).1 (hv.congr e)) hX.seenLotBits

/-- **Behind the veil inequality does not lower the value**: a group in which the shares `γ c` have
the powers `X (S c)` is worth at least the mean of these powers, in bits.

* `C`: the results of the lot, finitely many (implicit)
* `[Fintype C]`: `C` is finite
* `hv`, `hg`, `h0`, `h1`: `GoalFree.AxiomVeil Φ`; `GoalFree.AxiomLotNoGain (GoalFree.alone Φ)`; `∀
  (c : C), 0 < γ c`; `∑ c, γ c = 1`
* `hS`: `∀ (c : C), (S c).Ok`
* `Φ`: the value of a group (implicit), with `hv`: the veil axiom, `hg`: for one human alone there
  is no gain on average by drawing a lot
* `γ`: the shares (implicit), with `h0`: positive, `h1`: they sum to 1
* `S`: the situations (implicit), with `hS`: sound

The result is the inequality. -/
theorem veil_spread (hv : AxiomVeil Φ) (hg : AxiomLotNoGain (alone Φ)) {C : Type} [Fintype C]
    {γ : C → ℝ} {S : C → Situation} (h0 : ∀ c, 0 < γ c) (h1 : ∑ c, γ c = 1)
    (hS : ∀ c, (S c).Ok) : ∑ c, γ c * alone Φ (S c) ≤ Φ (people γ S) := by
  rw [hv C γ S h0 h1 hS]
  exact hg C γ S h0 h1 hS

end GoalFree

end SafeAgents
