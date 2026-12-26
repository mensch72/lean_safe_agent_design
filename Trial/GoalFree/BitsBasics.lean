import Trial.GoalFree.Differences
import Trial.GoalFree.UniqueTold

/-!
# Power without goals, in bits: six axioms, and menus alone (trial, for review)

`BitsAxioms` is a list of six axioms on metrics of power, none of which names a goal. `Bits.lean`
proves that they hold exactly for Klyubin's empowerment, `klyubin`. This file states the list and
draws the first consequences.

| Axiom | In words |
|---|---|
| `AxiomUnsteered` | A change of the outcome that nobody steers does not raise power. |
| `AxiomMorePlans` | A further plan does not lower power, and mixtures of plans add nothing. |
| `AxiomOneAfterOther` | Of two unrelated situations, one after the other, the powers add up. |
| `AxiomSeenLotBits` | After a lot that is seen, power is the mean of the powers, in bits. |
| `AxiomMenuOnly` | Volumes and delays do not matter. |
| `AxiomOneBit` | The free choice between two sure outcomes gives one bit. |

The first three stand on the list `GoalFreeAxioms` too. The fourth gives `AxiomSeenLot`, with the
metric itself as the scale. The last one is the unit.

**Consequences.** Since volumes and delays do not matter, a metric on the list is a function of the
menu (`bare M` is the menu `M` with all volumes 1 and all delays 0). For it:

* `bare_merge`: merging outcomes does not raise power. `bare_nonneg`: power is not negative.
* `bare_eitherLot`: after a seen lot between two menus power is the mean.
* `bare_partly`: a menu that yields the menu `L` with the chance `c`, and else tells that it failed,
  has at least `c` times the power of `L`. Both halves of the main proof use this step.

**Status**: proved with the standard axioms only; no `sorry`. Definitions for review: `AxiomOneBit`,
`BitsAxioms`. Devices of the proof: `bare`, `eitherLot`, `eitherEquiv`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

/-! ### The list -/

/-- **The unit: the free choice between two sure outcomes gives one bit of power.**

* `X`: the metric

The result is a proposition. -/
def AxiomOneBit (X : Situation → ℝ) : Prop := X (freeChoice Bool) = 1

/-- **The list that singles out Klyubin's empowerment.**

* `X`: the metric

The result is a proposition, the conjunction of the fields. -/
structure BitsAxioms (X : Situation → ℝ) : Prop where
  /-- a change of the outcome that nobody steers does not raise power -/
  unsteered : AxiomUnsteered X
  /-- a further plan does not lower power, and mixtures add nothing -/
  morePlans : AxiomMorePlans X
  /-- of two unrelated situations, one after the other, the powers add up -/
  oneAfterOther : AxiomOneAfterOther X
  /-- after a lot that is seen, power is the mean of the powers, in bits -/
  seenLotBits : AxiomSeenLotBits X
  /-- volumes and delays do not matter -/
  menuOnly : AxiomMenuOnly X
  /-- the free choice between two sure outcomes gives one bit -/
  oneBit : AxiomOneBit X

/-- the list gives the four shared axioms; the scale of the fourth is the metric itself.

* `hX`: `GoalFree.BitsAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result is the property. -/
theorem BitsAxioms.shared (hX : BitsAxioms X) : AxiomsShared X where
  unsteered := hX.unsteered
  morePlans := hX.morePlans
  oneAfterOther := hX.oneAfterOther
  seenLot := ⟨id, strictMono_id, fun C _ γ S h0 h1 hS => hX.seenLotBits C γ S h0 h1 hS⟩

/-! ### Menus alone -/

/-- **a menu as a situation**: every outcome has the volume 1 and comes at once.

* `[Fintype Ω]`: `Ω` is finite
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu

The result is a situation. -/
abbrev bare {Ω : Type} [Fintype Ω] (M : Menu Ω) : Situation := ⟨Ω, M, fun _ => 1, fun _ => 0⟩

/-- it is a situation with its laws.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws

The result is the property. -/
theorem ok_bare {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) : (bare M).Ok :=
  ⟨hM, fun _ => one_pos, fun _ => le_rfl⟩

/-- power is that of the menu alone.

* `hX`, `hS`: `GoalFree.BitsAxioms X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`: the situation (implicit), with `hS`: its laws

The result is the equation. -/
theorem BitsAxioms.eq_bare (hX : BitsAxioms X) {S : Situation} (hS : S.Ok) :
    X S = X (bare S.menu) :=
  hX.menuOnly S.Out S.menu S.vol S.delay _ _ hS.menu hS.vol hS.delay (fun _ => one_pos)
    fun _ => le_rfl

/-- a menu within another gives at most its power.

* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hM`, `hL`, `h`: `GoalFree.BitsAxioms X`; `M.Ok`; `L.Ok`; `M.Within L`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `M`, `L`: the menus (implicit), with `hM`, `hL`: probability laws, `h`: each plan of `M` is a
  mixture of plans of `L`

The result is the inequality. -/
theorem bare_within (hX : BitsAxioms X) {Ω : Type} [Fintype Ω] {M L : Menu Ω} (hM : M.Ok)
    (hL : L.Ok) (h : M.Within L) : X (bare M) ≤ X (bare L) :=
  hX.morePlans Ω _ _ M L (fun _ => one_pos) (fun _ => le_rfl) hM hL h

/-- **merging outcomes does not raise power.**

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hX`, `hM`, `hL`, `hf`: `GoalFree.BitsAxioms X`; `M.Ok`; `L.Ok`; `Function.Surjective f`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`, `Ω'`: the old and the new outcomes, finitely many (implicit)
* `M`, `L`: the menus on them (implicit), with `hM`, `hL`: probability laws
* `f`: the new outcome for each old one, with `hf`: every new outcome comes from an old one
* `h`: for each plan of `L` there is a plan of `M` whose law becomes its law

The result is the inequality. -/
theorem bare_merge (hX : BitsAxioms X) {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {M : Menu Ω}
    {L : Menu Ω'} (hM : M.Ok) (hL : L.Ok) (f : Ω → Ω') (hf : Function.Surjective f)
    (h : ∀ i, ∃ j, ∀ z, L.law i z = ∑ y, M.law j y * mergeBy f y z) :
    X (bare L) ≤ X (bare M) := by
  have hκ : IsChannel (mergeBy f) := mergeBy_channel f
  have hr : ∀ z, ∃ y, mergeBy f y z ≠ 0 := fun z => by
    obtain ⟨y, rfl⟩ := hf z
    exact ⟨y, by simp [mergeBy]⟩
  have hd : ∀ y z, mergeBy f y z ≠ 0 → (bare M).delay y ≤ (0 : ℝ) := fun _ _ _ => le_rfl
  have h1 := hX.unsteered (bare M) Ω' (mergeBy f) (fun _ => 0) (ok_bare hM) hκ hr hd
  have ok : ((bare M).noise (mergeBy f) fun _ => 0).Ok := (ok_bare hM).noise hκ hr hd
  rw [hX.eq_bare ok] at h1
  refine le_trans (bare_within hX hL ok.menu (Menu.Sub.within fun i => ?_)) h1
  obtain ⟨j, hj⟩ := h i
  exact ⟨j, funext fun z => (hj z).symm⟩

/-- a menu has at least one outcome.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws

The result is the property. -/
theorem nonempty_out {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) : Nonempty Ω := by
  obtain ⟨i⟩ := M.ne
  by_contra hc
  rw [not_nonempty_iff] at hc
  have h := (hM i).2
  rw [Finset.univ_eq_empty, Finset.sum_empty] at h
  exact zero_ne_one h

/-- **power is not negative**: all outcomes can be merged into one.

* `[Fintype Ω]`: `Ω` is finite
* `hX`, `hM`: `GoalFree.BitsAxioms X`; `M.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu (implicit), with `hM`: probability laws

The result is the inequality. -/
theorem bare_nonneg (hX : BitsAxioms X) {Ω : Type} [Fintype Ω] {M : Menu Ω} (hM : M.Ok) :
    0 ≤ X (bare M) := by
  obtain ⟨i⟩ := M.ne
  obtain ⟨y⟩ := nonempty_out hM
  have h0 : X (bare (sure 1 0).menu) = 0 := sureWorld_of hX.shared
  rw [← h0]
  refine bare_merge hX hM (ok_sure one_pos le_rfl : (sure 1 0).Ok).menu (fun _ => ())
    (fun _ => ⟨y, rfl⟩) fun _ => ⟨i, fun z => ?_⟩
  exact ((sum_mergeBy_unit (M.law i) z).trans (hM i).2).symm

/-! ### A seen lot between two menus -/

/-- **a seen lot between two menus**: with the chance `c` the first one comes, else the second.

* `Ω`, `Ω'`: the outcomes of the two (implicit)
* `c`: the chance of the first
* `M`, `L`: the menus

The result is a menu on the outcomes of both; a plan is one for each case. -/
noncomputable def eitherLot {Ω Ω' : Type} (c : ℝ) (M : Menu Ω) (L : Menu Ω') : Menu (Ω ⊕ Ω') :=
  ⟨M.Opt × L.Opt, fun i => Sum.elim (fun y => c * M.law i.1 y) fun z => (1 - c) * L.law i.2 z⟩

/-- its plans are probability laws.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hM`, `hL`, `c0`, `c1`: `M.Ok`; `L.Ok`; `0 ≤ c`; `c ≤ 1`
* `Ω`, `Ω'`: the outcomes, finitely many (implicit)
* `M`, `L`: the menus (implicit), with `hM`, `hL`: probability laws
* `c`: the chance of the first (implicit), with `c0`, `c1`: between 0 and 1

The result is the property. -/
theorem ok_eitherLot {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {M : Menu Ω} {L : Menu Ω'}
    (hM : M.Ok) (hL : L.Ok) {c : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) : (eitherLot c M L).Ok :=
  fun (i : M.Opt × L.Opt) =>
    ⟨Sum.rec (fun y => mul_nonneg c0 ((hM i.1).1 y)) fun z =>
      mul_nonneg (sub_nonneg.2 c1) ((hL i.2).1 z), by
      show ∑ w : Ω ⊕ Ω', Sum.elim (fun y => c * M.law i.1 y) (fun z => (1 - c) * L.law i.2 z) w = 1
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, (hM _).2, (hL _).2]
      ring⟩

/-- the outcomes of the seen lot of `Situations.lean`, under the names used here.

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `Ω`, `Ω'`: the outcomes, finitely many (implicit)
* `M`, `L`: the menus

The result is the renaming. -/
def eitherEquiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (M : Menu Ω) (L : Menu Ω') :
    (Σ b : Bool, (cond b (bare M) (bare L)).Out) ≃ Ω ⊕ Ω' where
  toFun z := match z with
    | ⟨true, y⟩ => Sum.inl y
    | ⟨false, y⟩ => Sum.inr y
  invFun := Sum.elim (fun y => ⟨true, y⟩) fun y => ⟨false, y⟩
  left_inv := by rintro ⟨_ | _, y⟩ <;> rfl
  right_inv := by rintro (y | y) <;> rfl

/-- **after a seen lot between two menus power is the mean of the two powers.**

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hX`, `hM`, `hL`, `c0`: `GoalFree.BitsAxioms X`; `M.Ok`; `L.Ok`; `0 < c`
* `c1`: `c < 1`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`, `Ω'`: the outcomes, finitely many (implicit)
* `M`, `L`: the menus (implicit), with `hM`, `hL`: probability laws
* `c`: the chance of the first (implicit), with `c0`, `c1`: strictly between 0 and 1

The result is the equation. -/
theorem bare_eitherLot (hX : BitsAxioms X) {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {M : Menu Ω}
    {L : Menu Ω'} (hM : M.Ok) (hL : L.Ok) {c : ℝ} (c0 : 0 < c) (c1 : c < 1) :
    X (bare (eitherLot c M L)) = c * X (bare M) + (1 - c) * X (bare L) := by
  have okC := ok_cond (ok_bare hM) (ok_bare hL)
  have g0 : ∀ b : Bool, 0 < cond b c (1 - c) := by
    rintro (_ | _)
    exacts [sub_pos.2 c1, c0]
  have g1 : ∑ b : Bool, cond b c (1 - c) = 1 := by
    rw [Fintype.sum_bool]
    show c + (1 - c) = 1
    ring
  have okS := ok_lot g0 g1 okC
  have e := hX.seenLotBits Bool _ _ g0 g1 okC
  rw [Fintype.sum_bool] at e
  refine Eq.trans ?_ e
  rw [hX.eq_bare okS]
  refine eq_of_relabel hX.shared (ok_bare okS.menu) (ok_bare (ok_eitherLot hM hL c0.le c1.le))
    (eitherEquiv M L) (fun _ => rfl) (fun _ => rfl) (fun i => ?_) fun j => ?_
  · refine ⟨fun b => match b with
      | true => i.1
      | false => i.2, ?_⟩
    rintro ⟨_ | _, y⟩ <;> rfl
  · refine ⟨(j true, j false), ?_⟩
    rintro ⟨_ | _, y⟩ <;> rfl

/-- **what yields a menu with the chance `c`, and else tells that it failed, has at least `c` times
the power of this menu.**

* `[Fintype Ω]`, `[Fintype Ω']`: `Ω` is finite; `Ω'` is finite
* `hX`, `hM`, `hL`, `c0`: `GoalFree.BitsAxioms X`; `M.Ok`; `L.Ok`; `0 < c`
* `c1`, `hf`: `c < 1`; `Function.Surjective f`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `Ω`, `Ω'`: the outcomes of the two menus, finitely many (implicit)
* `M`: the menu that is used (implicit), with `hM`: probability laws
* `L`: the menu that is yielded (implicit), with `hL`: probability laws
* `c`: the chance (implicit), with `c0`, `c1`: strictly between 0 and 1
* `f`: what each outcome of `M` stands for: an outcome of `L`, or a failure, with `hf`: every
  outcome of `L` and a failure can occur
* `h`: for each plan of `L` there is a plan of `M` which yields it with the chance `c`

The result is the inequality. -/
theorem bare_partly (hX : BitsAxioms X) {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] {M : Menu Ω}
    {L : Menu Ω'} (hM : M.Ok) (hL : L.Ok) {c : ℝ} (c0 : 0 < c) (c1 : c < 1) (f : Ω → Ω' ⊕ Unit)
    (hf : Function.Surjective f)
    (h : ∀ i, ∃ j, ∀ z, ∑ y, M.law j y * mergeBy f y (Sum.inl z) = c * L.law i z) :
    c * X (bare L) ≤ X (bare M) := by
  have hU : (sure 1 0).menu.Ok := (ok_sure one_pos le_rfl : (sure 1 0).Ok).menu
  have h0 : X (bare (sure 1 0).menu) = 0 := sureWorld_of hX.shared
  have e := bare_eitherLot hX hL hU c0 c1
  rw [h0, mul_zero, add_zero] at e
  rw [← e]
  refine bare_merge hX hM (ok_eitherLot hL hU c0.le c1.le) f hf fun i => ?_
  obtain ⟨j, hj⟩ := h i.1
  refine ⟨j, ?_⟩
  have tot : ∑ z, ∑ y, M.law j y * mergeBy f y z = 1 := by
    rw [Finset.sum_comm, ← (hM j).2]
    exact Finset.sum_congr rfl fun y _ => by
      rw [← Finset.mul_sum, (mergeBy_channel f).2 y, mul_one]
  rw [Fintype.sum_sum_type] at tot
  rintro (z | z)
  · exact (hj z).symm
  · have e1 : ∑ z, ∑ y, M.law j y * mergeBy f y (Sum.inl z) = c := by
      rw [Finset.sum_congr rfl fun z _ => hj z, ← Finset.mul_sum, (hL i.1).2, mul_one]
    have e2 : ∑ u : Unit, ∑ y, M.law j y * mergeBy f y (Sum.inr u)
        = ∑ y, M.law j y * mergeBy f y (Sum.inr z) := Fintype.sum_unique _
    rw [e1, e2] at tot
    exact (mul_one (1 - c)).trans (eq_sub_of_add_eq' tot).symm

end GoalFree

end SafeAgents
