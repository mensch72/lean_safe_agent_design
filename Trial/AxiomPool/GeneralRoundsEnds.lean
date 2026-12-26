import Trial.AxiomPool.GeneralRoundsNumbers

/-!
# The pool of axioms without goals: a metric that counts complete plays (trial, for review)

`GeneralRoundsNumbers.lean` compares power with numbers of things in a game. If only the complete
plays and the plans are counted, the note's metric fails three axioms (`not_power_ends`). This file
shows that these three can be met: by the version of the note's formula that counts complete plays
only, together with to stay. It is the note's formula for one round, used on the choice of a plan
(`Tree.atOnce`); its count is `1 + B`, where `B` is the count of complete plays (`Tree.endCount`).

| Axiom | what is counted | the version with complete plays, for `ζ > 0` |
|---|---|---|
| `AxiomSureNumberRounds` | the ends (`Tree.ends`) | holds |
| `AxiomReachCeilingRounds` | the ends | holds for `r ≥ 0` |
| `AxiomOptionCeilingRounds` | the plans | for `r ≥ 0` holds exactly for `ζ ≥ 1` |

* `playsPower_eq`: this version is the note's metric for one round, on the menu of plans with the
  complete plays as outcomes.
* `playsPower_numbers`: the three verdicts.
* `not_playsPower_ways`: it fails the first axiom if every landing counts with the way to it
  (`Tree.ways`), which the note's metric meets (`note_ways`).
* `no_common_number`: whatever is counted in a game, not both versions meet the first axiom.

**Status**: every theorem is proved with the standard axioms only; no `sorry`. No new definition.
-/

namespace SafeAgents

namespace Pool

/-- **the version that counts complete plays, as one choice of a plan.**

* `hT`: `T.Ok`
* `ζ`, `r`: the exponent and the discount rate
* `T`: the game (implicit), with `hT`: in order

The result: its power is the note's metric for one round, on the menu of plans, where the outcomes
are the complete plays with their volumes and discount factors. -/
theorem playsPower_eq (ζ r : ℝ) {T : Tree} (hT : T.Ok) : T.atOnce.power ζ r =
    noteMetric ζ T.Play T.playVol (fun x => expFactor r (T.playTime x)) T.menu :=
  Tree.power_oneRound ζ r (Tree.ok_menu hT) T.playVol T.playTime

/-- **if nothing is random in a game, nothing is random in the choice of a plan**: each plan leads
to one complete play for sure.

* `hs`: `T.Sure`
* `T`: the game (implicit), with `hs`: nothing is random

The result is the property of the menu of plans. -/
theorem menu_certain {T : Tree} (hs : T.Sure) : T.menu.Certain := by
  induction T with
  | stop => exact fun _ => ⟨(), rfl⟩
  | round Y M w d next ih =>
    intro (p : M.Opt × ∀ y, (next y).Plan)
    obtain ⟨y, hy⟩ := hs.1 p.1
    obtain ⟨x, hx⟩ := ih y (hs.2 y) (p.2 y)
    refine ⟨⟨y, x⟩, ?_⟩
    show M.law p.1 y * (next y).playLaw (p.2 y) x = 1
    rw [hy, one_mul]
    exact hx

/-- if every landing has a volume with a property that 1 has and products keep, so has every
complete play.

* `h1`, `hm`, `hv`: `P 1`; `∀ (a b : ℝ), P a → P b → P (a * b)`; `Pool.Tree.Every (fun v x ↦ P v) T`
* `P`: the property (implicit), with `h1`: 1 has it, `hm`: products keep it
* `T`: the game (implicit), with `hv`: every landing has it
* `x`: the complete play

The result is the property for the volume of the play. -/
theorem playVol_every {P : ℝ → Prop} (h1 : P 1) (hm : ∀ a b, P a → P b → P (a * b)) {T : Tree}
    (hv : T.Every fun v _ => P v) (x : T.Play) : P (T.playVol x) := by
  induction T with
  | stop => exact h1
  | round Y M w d next ih => exact hm _ _ (hv.1 x.1) (ih x.1 (hv.2 x.1) x.2)

/-- a free choice among sure landings has the same power as the choice among as many sure outcomes.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `ζ`: the exponent
* `r`: the discount rate
* `B`: the landings, finite and not empty

The result is the equation. -/
theorem playsPower_hall (ζ r : ℝ) (B : Type) [Fintype B] [Nonempty B] :
    (Tree.hall B 0).atOnce.power ζ r = noteMetric ζ B (fun _ => 1) (fun _ => 1) (pickOne B) := by
  have hB := pickOne_ok B
  have e : (Tree.hall B 0).endCount ζ r = Fintype.card B := by
    have h := Tree.count_hall ζ r B 0
    have h2 : (Tree.hall B 0).count ζ r = 1 + (Tree.hall B 0).endCount ζ r := rfl
    rw [h2, expFactor_zero, Real.one_rpow, mul_one] at h
    exact add_left_cancel h
  rw [Tree.power, (Tree.count_atOnce ζ r (Tree.ok_hall B le_rfl)).1, e]
  show _ = 1 / ζ * Real.logb 2 _
  rw [goalCount_step ζ _ (fun _ => zero_le_one) hB.1]
  simp [hB.2]

/-- **the version that counts complete plays meets the axioms on numbers of ends and of plans.**

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate

The result: it tells the number of ends if nothing is random; for `r ≥ 0` it is at most the power of
a choice among as many sure landings as there are ends within reach; and for `r ≥ 0` it is at most
that of a choice among as many sure landings as there are plans exactly for `ζ ≥ 1`. -/
theorem playsPower_numbers {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    AxiomSureNumberRounds Tree.ends (fun T => T.atOnce.power ζ r) ∧
      (0 ≤ r → AxiomReachCeilingRounds Tree.ends fun T => T.atOnce.power ζ r) ∧
        (0 ≤ r → (AxiomOptionCeilingRounds (fun T => Fintype.card T.Plan)
          (fun T => T.atOnce.power ζ r) ↔ 1 ≤ ζ)) := by
  obtain ⟨⟨φ, hφ, H⟩, C⟩ := note_sureNumber hζ
  have ht : 0 ≤ r → ∀ {T : Tree}, T.Ok → ∀ x, 0 < expFactor r (T.playTime x) ∧
      expFactor r (T.playTime x) ≤ 1 := fun hr {T} hT x =>
    ⟨Real.exp_pos _, expFactor_le_one hr (Tree.playTime_nonneg hT x)⟩
  refine ⟨⟨φ, hφ, fun T hT hv hs => ?_⟩, fun hr T B _ _ hT hv hB => ?_, fun hr => ⟨fun K => ?_,
    fun h T B _ _ hT hv hB => ?_⟩⟩
  · beta_reduce
    rw [playsPower_eq ζ r hT, show T.playVol = fun _ => 1 from funext fun x => (play_every hv x).1,
      show (fun x => expFactor r (T.playTime x)) = fun _ => 1 from
        funext fun x => by rw [(play_every hv x).2, expFactor_zero]]
    exact H T.Play T.menu (Tree.ok_menu hT) (menu_certain hs)
  · beta_reduce
    rw [playsPower_eq ζ r hT, playsPower_hall, show T.playVol = fun _ => 1 from
      funext fun x => playVol_every (P := fun v => v = 1) rfl
        (fun a b ha hb => by rw [ha, hb, one_mul]) hv x]
    exact C T.Play B _ T.menu (ht hr hT) (Tree.ok_menu hT) hB
  · have k := K (.oneRound coinMenu (fun _ => 1) fun _ => 0) Unit
      ⟨coinMenu_ok, fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩
      ⟨fun _ => le_rfl, fun _ => trivial⟩ (Fintype.card_le_one_iff_subsingleton.2
        (inferInstanceAs (Subsingleton (Unit × (Bool → Unit)))))
    beta_reduce at k
    have o : (Tree.oneRound coinMenu (fun _ => 1) fun _ => 0).Ok :=
      ⟨coinMenu_ok, fun _ => one_pos, fun _ => le_rfl, fun _ => trivial⟩
    have e : ∀ {T : Tree}, T.Ok → T.count ζ r = 1 + T.endCount ζ r →
        T.atOnce.power ζ r = T.power ζ r := fun hT h => by
      rw [Tree.power, Tree.power, (Tree.count_atOnce ζ r hT).1, h]
    rw [e o rfl, e (Tree.ok_hall Unit le_rfl) rfl] at k
    refine (coin_sure_iff hζ).1.1 (((power_now ζ r coinMenu_ok _).symm.trans_le k).trans_eq ?_)
    rw [Tree.power, Tree.count_hall, expFactor_zero]
    show _ = 1 / ζ * Real.logb 2 _
    rw [(count_luck hζ).1, Fintype.card_unit, Real.one_rpow]
    norm_num
  · beta_reduce
    rw [playsPower_eq ζ r hT, playsPower_hall]
    exact (optionCeiling_iff hζ).2 h T.Play B _ _ T.menu
      (fun x => playVol_every (P := fun v => 1 ≤ v) le_rfl
        (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) hv x)
      (ht hr hT) (Tree.ok_menu hT) hB

/-- **no number suits both versions.** The note's metric counts what is reached on the way, the
other version complete plays only. Whatever is counted in a game, they cannot both tell this number:
two landings that come one after the other for sure are worth more than one for the first version,
and the same for the second.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate
* `N`: what is counted in a game, any function of the game

The result: not both versions meet the axiom for `N`. -/
theorem no_common_number {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) (N : Tree → ℕ) :
    ¬ (AxiomSureNumberRounds N (Tree.power ζ r) ∧
      AxiomSureNumberRounds N (fun T => T.atOnce.power ζ r)) := by
  rintro ⟨⟨φ, _, H⟩, ψ, hψ, K⟩
  have s : only.Certain := fun _ => ⟨(), rfl⟩
  have o1 : (Tree.stop.pass 1 0).Ok := Tree.Ok.pass (T := .stop) trivial one_pos le_rfl
  have o2 : ((Tree.stop.pass 1 0).pass 1 0).Ok := o1.pass one_pos le_rfl
  have v1 : (Tree.stop.pass 1 0).Every fun v a => v = 1 ∧ a = 0 :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ => trivial⟩
  have v2 : ((Tree.stop.pass 1 0).pass 1 0).Every fun v a => v = 1 ∧ a = 0 :=
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ => v1⟩
  have s1 : (Tree.stop.pass 1 0).Sure := ⟨s, fun _ => trivial⟩
  have s2 : ((Tree.stop.pass 1 0).pass 1 0).Sure := ⟨s, fun _ => s1⟩
  have hr : ∀ y, only.reach y = 1 := fun y =>
    le_antisymm (Menu.reach_le fun _ => le_rfl) (only.le_reach y ())
  have c1 : (Tree.stop.pass 1 0).count ζ r = 2 := by
    rw [Tree.count_pass, Tree.count, expFactor_zero]
    norm_num
  have c2 : ((Tree.stop.pass 1 0).pass 1 0).count ζ r = 3 := by
    rw [Tree.count_pass, c1, expFactor_zero]
    norm_num
  have e : (Tree.stop.pass 1 0).atOnce.power ζ r =
      ((Tree.stop.pass 1 0).pass 1 0).atOnce.power ζ r := by
    rw [Tree.power, Tree.power, (Tree.count_atOnce ζ r o1).1, (Tree.count_atOnce ζ r o2).1]
    simp [Tree.pass, Tree.endCount, hr, expFactor_zero]
  have n : N (Tree.stop.pass 1 0) = N ((Tree.stop.pass 1 0).pass 1 0) :=
    hψ.injective ((K _ o1 v1 s1).symm.trans (e.trans (K _ o2 v2 s2)))
  have h := (H _ o1 v1 s1).trans ((congrArg φ n).trans (H _ o2 v2 s2).symm)
  rw [Tree.power_eq_iff hζ r o1 o2, c1, c2] at h
  norm_num at h

/-- **the version that counts complete plays does not tell the number of landings within reach**,
each counted with the way to it.

* `hζ`: `0 < ζ`
* `ζ`: the exponent (implicit), with `hζ`: positive
* `r`: the discount rate

The result is the negation of the axiom for `Tree.ways`. -/
theorem not_playsPower_ways {ζ : ℝ} (hζ : 0 < ζ) (r : ℝ) :
    ¬ AxiomSureNumberRounds Tree.ways (fun T => T.atOnce.power ζ r) := fun H =>
  no_common_number hζ r Tree.ways ⟨(note_ways hζ r).1, H⟩

end Pool

end SafeAgents
