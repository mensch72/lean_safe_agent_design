import Trial.Rules.EndlessRuleThree
import Trial.Rules.VersionsEndlessExists

/-!
# Several behaviours may fit the proposed rule with fixed levels, where situations recur

In the proposed rule the reference for the long-term power of the humans may be a fixed level. Where
every play ends, exactly one policy then follows the rule (`HierProposal.obeys_exactly_one`). Where
situations recur, some policy fits (`HierProposal.fits_exists`), but there may be several.

* **`fits_iff_steady`**: if only the limit on long-term power counts, with a constant strength, and
  its fixed level is so high that no action reaches it, then the rule is the rule of the published
  note, in which an action gets a probability in proportion to `2^(β Q)`.
* **`three_fit`**: so the example with three consistent policies for the note's rule
  (`Trial/Rules/EndlessRuleThree.lean`) has three policies that fit the proposed rule with fixed
  levels. All conditions of `fits_exists` are met in it.

Definitions: `HierProposal.powerOnly`, `HierProposal.rooms`.
-/

namespace SafeAgents

open Hierarchy Constrained
open OpenHier.EndlessThree

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

/-! ### A high fixed level -/

/-- **The strengths of a rule that heeds long-term power only**, with a constant strength.

* `β`: how decided the note's rule is

The result is a collection of strengths: `b_L = β ln 2`, and 0 for the others. -/
noncomputable def powerOnly (β : ℝ) : Strengths := ⟨0, 0, fun _ => β * Real.log 2, 0, 0⟩

/-- **A limit that no action reaches gives the rule in proportion to `2^(β Q)`.**

* `Ar`: the actions (implicit)
* `t`: the menu (implicit)
* `β`: the strength, in units of `ln 2` (implicit)
* `R`: the level (implicit)
* `Q`, `h`: the value of each action, at most the level on the menu (the first implicit)
* `f`, `hf`: the score, which is the penalty for falling short of the level (the first implicit)
* `a`: the action

The result is an equation. -/
theorem expLaw_short {t : Finset Ar} {β R : ℝ} {Q f : Ar → ℝ} (h : ∀ a ∈ t, Q a ≤ R)
    (hf : ∀ a ∈ t, f a = -(β * Real.log 2 * max 0 (R - Q a))) (a : Ar) :
    expLaw t f a = softRule t β Q a := by
  have key : ∀ c ∈ t, Real.exp (f c) = (2 : ℝ) ^ (β * Q c) * Real.exp (-(β * Real.log 2 * R)) :=
    fun c hc => by
      rw [hf c hc, max_eq_right (sub_nonneg.2 (h c hc)), Real.rpow_def_of_pos two_pos,
        ← Real.exp_add]
      congr 1
      ring
  unfold softRule
  by_cases ha : a ∈ t
  · rw [expLaw_of ha, ite_eq_left ha, key a ha, Finset.sum_congr rfl key, ← Finset.sum_mul,
      mul_div_mul_right _ _ (Real.exp_pos _).ne']
  · rw [ite_eq_right ha]
    exact ite_eq_right ha

variable {D : HierProposal H A Ar B Γ Θ ι St} {F : Finset (Sit ι St)}

/-- **With a high fixed level of long-term power and nothing else in the score, the proposed rule is
the note's rule.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set of situations (implicit)
* `[Fintype H]`: finitely many humans
* `harm`, `m`, `κ`, `ε`: the contribution to harm, the cap, the exponent and the floor in what the
  overseer cannot prevent; they do not count here
* `R`: the fixed level in each situation (implicit)
* `p`: a policy (implicit)
* `V`, `W`, `U`, `G`: the values as in `FitsOn` (implicit)
* `h`: no action reaches the level

The result is an equivalence: the policy fits the proposed rule if and only if it is consistent with
the note's rule, and the utility and the chances of the goals are those that belong to it. -/
theorem fits_iff_steady [Fintype H] (harm : Sit ι St → Ar → ℝ) (m : Sit ι St → ℝ → ℝ) (κ : ℕ)
    (ε : ℝ) {R : Sit ι St → ℝ} {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ}
    {U : Θ → Sit ι St → ℝ} {G : Γ → Sit ι St → ℝ}
    (h : ∀ s ∈ F, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s,
      levelL D.hier.par.η (D.hier.after W s a) ≤ R s) :
    D.FitsOn F (powerOnly D.hier.par.β) harm (fun s _ => R s) m κ ε p V W U G ↔
      D.hier.Steady F p V W ∧ (∀ θ ∈ D.types, ∀ s ∈ F, U θ s = D.utilityStep θ p (U θ) s) ∧
        ∀ γ, ∀ s ∈ F, G γ s = D.attainStep γ p (G γ) s := by
  have e : ∀ s ∈ F, D.hier.Moves s → ∀ a, expLaw (D.hier.base.menuAt s)
      (D.scoreOn (powerOnly D.hier.par.β) harm (fun s _ => R s) m U G W (D.holdLack F κ ε p) s) a =
        D.hier.ruleOf W s a := fun s hs hm a =>
    expLaw_short (h s hs hm) (fun c _ => by
      show 0 * _ - 0 * _ - 0 * _ - _ - 0 * _ = _
      rw [zero_mul, zero_mul, zero_mul, zero_mul, sub_zero, sub_zero, sub_zero, zero_sub]
      rfl) a
  constructor
  · intro hp
    exact ⟨⟨hp.counts, hp.lows, fun s hs hm a =>
      (congrFun (hp.rule s hs hm) a).trans (e s hs hm a)⟩, hp.util, hp.att⟩
  · rintro ⟨hp, hU, hG⟩
    exact ⟨hp.counts, hp.lows, hU, hG, fun s hs hm => funext fun a =>
      (hp.rule s hs hm a).trans (e s hs hm a).symm⟩

/-! ### Three behaviours -/

/-- **The room of the example, as data of the proposed rule**: one human, no type, no goal that can
be attained, no order of an overseer and no cell.

* `m`: the numbers of the metric
* `d`: the time that each move takes
* `v`: the value of `V_L` outside the room

The result is a collection of data. -/
noncomputable def rooms (m : MetricPar) (d v : ℝ) :
    HierProposal Unit Unit Bool Unit Unit Unit Unit OpenHier.EndlessRoom.Room where
  hier := OpenHier.EndlessRoom.roomData m d ∅ (fun _ => 0) 1 v
  types := ∅
  belief := fun _ _ => 0
  given := fun _ _ _ _ => 0
  gain := fun _ _ => 0
  rate := 1
  edgeGain := fun _ _ => 0
  principal := ()
  goal := fun _ => ()
  aim := fun _ _ x _ => (none, x)
  met := fun _ _ => false
  enough := fun _ => 0
  orders := fun _ _ => []
  ordered := fun _ _ _ _ => 0
  cells := []
  harmful := fun _ => false

open OpenHier.EndlessRoom in
/-- **The example meets the conditions of the existence theorem.**

* `m`: the numbers of the metric (implicit)
* `d`, `hd`: the time that each move takes, positive (the first implicit)
* `v`: the value of `V_L` outside the room (implicit)
* `hS`: the signs of the data

The result is `Recurs` for the two situations of the example. -/
theorem rooms_recurs {m : MetricPar} {d v : ℝ}
    (hS : (roomData m d ∅ (fun _ => 0) 1 v).Sound) (hd : 0 < d) :
    (rooms m d v).Recurs places where
  hand := handLaw
  sound := hS
  stays :=
    { hier := staysIn
      given := fun _ hθ => absurd hθ (Finset.notMem_empty _)
      aim := fun _ ix up hs hm => by
        have h : ix :: up = home := eq_home hs hm
        cases h
        exact home_mem
      ordered := fun _ _ _ _ _ _ _ hb => absurd hb List.not_mem_nil }
  time := timeRuns hd
  fades :=
    { rate := one_pos
      prob := fun _ hθ => absurd hθ (Finset.notMem_empty _)
      dur := fun _ hθ => absurd hθ (Finset.notMem_empty _)
      runs := fun _ hθ => absurd hθ (Finset.notMem_empty _)
      way := fun _ _ _ _ _ _ _ => Or.inl one_pos }
  orders := fun _ _ _ _ _ _ _ hb => absurd hb List.not_mem_nil
  menus := fun _ hs hm => menu hs hm
  counts := fun p hp => countsOn_exists hS le_rfl (fun _ h => absurd h (Finset.notMem_empty _)) p hp

open OpenHier.EndlessRoom in
/-- **Several behaviours may fit the proposed rule, although the levels are fixed.** For all numbers
of the metric with `β > η` there is such an example.

* `m`: the numbers of the metric (implicit)
* `hp`, `hz`, `hx`, `hη`, `hr`: the unit is not negative, `ζ > 0`, `ξ ≠ 0`, `η > 0`, and the robot's
  rate is positive
* `hβ`: `β` is greater than `η`
* `harm`, `κ`, `ε`: the contribution to harm, the exponent and the floor in what the overseer cannot
  prevent

The result is a time `d` of the moves, a value `v` of `V_L` outside the room and a fixed level `R`
of long-term power, such that the data meet the conditions of `fits_exists`, and three policies that
fit the rule with this level and the fixed cap 0, with different chances of staying in the room. -/
theorem three_fit {m : MetricPar} (hp : 0 ≤ m.p₀) (hz : 0 < m.ζ) (hx : m.ξ ≠ 0) (hη : 0 < m.η)
    (hr : 0 < m.ωr) (hβ : m.η < m.β) (harm : Sit Unit Room → Bool → ℝ) (κ : ℕ) (ε : ℝ) :
    ∃ d v R : ℝ, (rooms m d v).Recurs places ∧ ∃ p₁ p₂ p₃ V W₁ W₂ W₃ U G,
      (rooms m d v).FitsOn places (powerOnly m.β) harm (fun _ _ => R) (fun _ _ => 0) κ ε
          p₁ V W₁ U G ∧
        (rooms m d v).FitsOn places (powerOnly m.β) harm (fun _ _ => R) (fun _ _ => 0) κ ε
          p₂ V W₂ U G ∧
        (rooms m d v).FitsOn places (powerOnly m.β) harm (fun _ _ => R) (fun _ _ => 0) κ ε
          p₃ V W₃ U G ∧ p₁ home true < p₂ home true ∧ p₂ home true < p₃ home true := by
  obtain ⟨d, v, hS, hT, -, p₁, p₂, p₃, V, W₁, W₂, W₃, s₁, s₂, s₃, h₁, h₂⟩ :=
    three_of_lt hp hz hx hη hr hβ
  -- a level that no action reaches
  let l : (Sit Unit Room → ℝ) → Bool → ℝ := fun W a =>
    levelL m.η ((roomData m d ∅ (fun _ => 0) 1 v).after W home a)
  obtain ⟨R, hR⟩ := Finite.exists_le fun a : Bool => max (l W₁ a) (max (l W₂ a) (l W₃ a))
  -- no goal can be attained
  have hG : ∀ p, ∀ γ : Unit, ∀ s ∈ places,
      (0 : ℝ) = (rooms m d v).attainStep γ p (fun _ => 0) s := fun p γ s hs => by
    have h0 : (rooms m d v).hier.base.hand s = none := no_hand hs
    unfold attainStep
    rw [h0]
    show (0 : ℝ) = if (rooms m d v).hier.base.atEdge s = true then 0 else _
    split_ifs
    · rfl
    · refine (Finset.sum_eq_zero fun a _ => ?_).symm
      match s with
      | [] => exact mul_zero _
      | _ :: _ => exact (congrArg _ (mul_zero _)).trans (mul_zero _)
  have fit : ∀ {p W}, (∀ a, l W a ≤ R) → (roomData m d ∅ (fun _ => 0) 1 v).Steady places p V W →
      (rooms m d v).FitsOn places (powerOnly m.β) harm (fun _ _ => R) (fun _ _ => 0) κ ε p V W
        (fun _ _ => 0) fun _ _ => 0 := fun {p W} h hs =>
    (fits_iff_steady (D := rooms m d v) harm (fun _ _ => 0) κ ε (R := fun _ => R)
      fun s hs' hm a _ => by
        have e : s = home := eq_home hs' hm
        rw [e]
        exact h a).2 ⟨hs, fun _ hθ => absurd hθ (Finset.notMem_empty _), hG p⟩
  have hd : 0 < d := by
    obtain ⟨d', hd', h⟩ := hT (⟨(), true⟩ : Σ i, Room i) [] home_mem moves_home
    have := h true (Finset.mem_univ _) (d, true) (by simp [roomData, oneModel, room, Meas.pure])
    exact hd'.trans_eq this.symm
  exact ⟨d, v, R, rooms_recurs hS hd, p₁, p₂, p₃, V, W₁, W₂, W₃, _, _,
    fit (fun a => (le_max_left _ _).trans (hR a)) s₁,
    fit (fun a => ((le_max_left _ _).trans (le_max_right _ _)).trans (hR a)) s₂,
    fit (fun a => ((le_max_right _ _).trans (le_max_right _ _)).trans (hR a)) s₃, h₁, h₂⟩

end HierProposal

end SafeAgents
