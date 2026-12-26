import Trial.Rules.VersionsEndlessRule
import Trial.Rules.VersionsEndlessSolve

/-!
# Where situations recur, some behaviour fits the proposed rule

The proposed rule on a hierarchy of models gives every action a probability in proportion to `exp`
of a score, and the score is computed from the policy itself (`HierProposal.FitsOn`,
`Trial/Rules/VersionsEndlessRule.lean`). Where a play may come back to a situation it has been in,
this is an equation that leads in circles.

* **`fits_exists`**: some policy solves it, on a finite set of situations that a play does not
  leave, if time goes on in the moves, in the forecasts and on the principal's way to their goal
  (`HierProposal.Recurs`).

The proof uses Brouwer's fixed point theorem, for which the values have to depend continuously on
the policy. The chance that the overseer keeps out of a cell has no discount, and it is continuous
only while every action keeps a chance (`Trial/Rules/VersionsStayJump.lean`). The rule itself gives
every action a fixed least chance, since the scores are bounded (`soft_fits`).

Definitions: `HierProposal.Recurs`, `HierProposal.spread`.
-/

namespace SafeAgents

open Hierarchy Constrained

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

/-- **The conditions of the theorem below.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `[Fintype H]`: finitely many humans
* `D`: the data
* `F`: the finite set of situations

The result is a proposition. -/
structure Recurs [Fintype H] (D : HierProposal H A Ar B Γ Θ ι St) (F : Finset (Sit ι St)) :
    Prop where
  /-- hand-overs lower the rank -/
  hand : D.hier.base.HandLaw
  /-- the signs of the data of the metric -/
  sound : D.hier.Sound
  /-- a play does not leave the set -/
  stays : D.Remains F
  /-- time goes on in the moves -/
  time : D.hier.TimeRuns F
  /-- time goes on in the forecasts and on the way to the present goal -/
  fades : D.Fades F
  /-- the moves under an order of the overseer are probabilities -/
  orders : D.OrdersLaw F
  /-- the robot has some action wherever it chooses

  * `s`: a situation of the set -/
  menus : ∀ s ∈ F, D.hier.Moves s → (D.hier.base.menuAt s).Nonempty
  /-- for every policy of the robot the weighted numbers of goals are finite

  * `p`: a policy that gives laws on the menus -/
  counts : ∀ p, D.hier.LawsIn F p → ∃ V, D.hier.CountsOn F p V

/-- **A family of laws, one for each situation of the set where the robot chooses, as a policy.**

* `Ar`, `S`: the robot's actions and the situations (implicit)
* `P`: the situations at which there is a law
* `x`: the laws
* `s`, `a`: the situation and the action

The result is a number, 0 at the other situations. -/
noncomputable def spread {S : Type} {P : S → Prop} (x : {s // P s} → Ar → ℝ) (s : S) (a : Ar) : ℝ :=
  by classical exact if h : P s then x ⟨s, h⟩ a else 0

/-- At its situations the policy is the given family.

* `Ar`, `S`, `P`, `x`: as in `spread` (implicit)
* `s`, `h`: a situation at which there is a law (the first implicit)

The result is an equation of functions of the action. -/
theorem spread_of {S : Type} {P : S → Prop} {x : {s // P s} → Ar → ℝ} {s : S} (h : P s) :
    spread x s = x ⟨s, h⟩ := funext fun _ => dite_eq_left h

variable {D : HierProposal H A Ar B Γ Θ ι St} {F : Finset (Sit ι St)}

/-- **The values that belong to a family of policies**, continuous in the parameter of the family.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `[Fintype H]`: finitely many humans
* `h`: the conditions
* `X`, `[TopologicalSpace X]`: the parameters and their topology (implicit)
* `q`, `hq`, `hc`: a policy for each parameter, with laws on the menus, continuous in the parameter
  (the first implicit)

The result is the numbers of goals, the values of `V_L`, the utilities and the chances of the goals
for each parameter; all but the first are continuous on the set. -/
theorem values_exist [Fintype H] (h : D.Recurs F) {X : Type} [TopologicalSpace X]
    {q : X → Sit ι St → Ar → ℝ} (hq : ∀ x, D.hier.LawsIn F (q x))
    (hc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a) :
    ∃ (V : X → H → Sit ι St → ℝ) (W : X → Sit ι St → ℝ) (U : X → Θ → Sit ι St → ℝ)
      (G : X → Γ → Sit ι St → ℝ), (∀ x, D.hier.CountsOn F (q x) (V x)) ∧
        (∀ x, D.hier.LowsOn F (q x) (V x) (W x)) ∧
        (∀ x, ∀ θ ∈ D.types, ∀ s ∈ F, U x θ s = D.utilityStep θ (q x) (U x θ) s) ∧
        (∀ x γ, ∀ s ∈ F, G x γ s = D.attainStep γ (q x) (G x γ) s) ∧
        (∀ s ∈ F, Continuous fun x => W x s) ∧
        (∀ θ ∈ D.types, ∀ s ∈ F, Continuous fun x => U x θ s) ∧
          ∀ γ, ∀ s ∈ F, Continuous fun x => G x γ s := by
  classical
  obtain ⟨hH, hS, hF, hT, hD, -, -, hV⟩ := h
  choose V hVx using fun x => hV (q x) (hq x)
  choose W hWx using fun x => OpenHier.lowsOn_exists hH hS hF.hier hT (hq x) (V x)
  have hU' : ∀ x θ, ∃ U : Sit ι St → ℝ, θ ∈ D.types → ∀ s ∈ F,
      U s = D.utilityStep θ (q x) U s := fun x θ => by
    by_cases hθ : θ ∈ D.types
    · obtain ⟨U, hU⟩ := utility_exists hH hS hF hD hθ (hq x)
      exact ⟨U, fun _ => hU⟩
    · exact ⟨0, fun h => (hθ h).elim⟩
  choose U hUx using hU'
  choose G hGx using fun x γ => attain_exists hH hS hF hD γ (hq x)
  exact ⟨V, W, U, G, hVx, hWx, hUx, hGx,
    OpenHier.lows_continuous hH hS hF.hier hT hq hc hVx hWx,
    fun θ hθ => utility_continuous hH hS hF hD hθ hq hc fun x => hUx x θ hθ,
    fun γ => attain_continuous hH hS hF hD γ hq hc fun x => hGx x γ⟩

/-- **Families of laws as policies**: a policy for each choice of laws at some situations,
continuous in the laws.

* `Ar`, `S`: the robot's actions and the situations (implicit)
* `P`: the situations at which there is a law (implicit)
* `menu`: the menu of each of them

The result is a map to policies with these two properties. -/
theorem spread_exists {S : Type} {P : S → Prop} (menu : {s // P s} → Finset Ar) :
    ∃ q : ↥(plansFrom menu 0) → S → Ar → ℝ,
      (∀ x, ∀ i : {s // P s}, q x i.1 = x.1 i) ∧ ∀ s a, Continuous fun x => q x s a := by
  classical
  refine ⟨fun x => spread x.1, fun x i => spread_of i.2, fun s a => ?_⟩
  by_cases h : P s
  · have e : (fun x : ↥(plansFrom menu 0) => spread x.1 s a) = fun x => x.1 ⟨s, h⟩ a :=
      funext fun x => congrFun (spread_of (P := P) h) a
    rw [e]
    exact (continuous_apply a).comp ((continuous_apply _).comp continuous_subtype_val)
  · have e : (fun x : ↥(plansFrom menu 0) => spread x.1 s a) = fun _ => 0 :=
      funext fun x => dite_eq_right h
    rw [e]
    exact continuous_const

/-- **What the overseer cannot prevent, as a point of a compact set**, for the policies made of
laws.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`, `hF`, `hO`: the signs of the data of the metric; a play does not leave the set; the moves
  under an order are probabilities
* `κ`, `ε`, `hε`, `h1`: the exponent, and the floor, positive and at most 1 (`ε` implicit)
* `menu`, `hmenu`: the menus of the situations of the set where the robot chooses (the first
  implicit)
* `q`, `hqd`, `hqc`, `hq`: a policy for each family of laws, equal to it, continuous in it, and with
  laws on the menus (the first implicit)

The result is a point `u x` for each family `x`, which depends continuously on it as long as every
action keeps a fixed least probability, and a map `M` that reads the numbers off. -/
theorem lack_exists (hS : D.hier.Sound) (hF : D.Remains F) (hO : D.OrdersLaw F) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (h1 : ε ≤ 1) {menu : {s // s ∈ F ∧ D.hier.Moves s} → Finset Ar}
    (hmenu : ∀ i, menu i = D.hier.base.menuAt i.1)
    {q : ↥(plansFrom menu 0) → Sit ι St → Ar → ℝ}
    (hqd : ∀ x, ∀ i : {s // s ∈ F ∧ D.hier.Moves s}, q x i.1 = x.1 i)
    (hqc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a) (hq : ∀ x, D.hier.LawsIn F (q x)) :
    ∃ (u : ↥(plansFrom menu 0) → {s // s ∈ F} → Set.Icc (0 : ℝ) (D.cells.length * ε⁻¹ ^ κ))
      (M : ({s // s ∈ F} → Set.Icc (0 : ℝ) (D.cells.length * ε⁻¹ ^ κ)) → Sit ι St → ℝ),
      (∀ x, ∀ s ∈ F, M (u x) s = D.holdLack F κ ε (q x) s) ∧
        (∀ s ∈ F, Continuous fun y => M y s) ∧
          ∀ δ, ∀ h : 0 < δ, Continuous fun x : ↥(plansFrom menu δ) =>
            u ⟨x.1, plansFrom_mono menu h.le x.2⟩ := by
  classical
  obtain ⟨u, hud⟩ : ∃ u : ↥(plansFrom menu 0) → {s // s ∈ F} →
      Set.Icc (0 : ℝ) (D.cells.length * ε⁻¹ ^ κ),
      ∀ x s, (u x s : ℝ) = D.holdLack F κ ε (q x) s.1 :=
    ⟨fun x s => ⟨D.holdLack F κ ε (q x) s.1, holdLack_range hS hF hO κ hε h1 (hq x) s.1 s.2⟩,
      fun _ _ => rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M : ({s // s ∈ F} → Set.Icc (0 : ℝ) (D.cells.length * ε⁻¹ ^ κ)) →
      Sit ι St → ℝ, ∀ y, ∀ s : {s // s ∈ F}, M y s.1 = y s :=
    ⟨fun y s => if h : s ∈ F then (y ⟨s, h⟩ : ℝ) else 0, fun y s => dite_eq_left s.2⟩
  refine ⟨u, M, fun x s hs => (hMd (u x) ⟨s, hs⟩).trans (hud x ⟨s, hs⟩), fun s hs => ?_,
    fun δ h => ?_⟩
  · rw [show (fun y => M y s) = fun y => (y ⟨s, hs⟩ : ℝ) from funext fun y => hMd y ⟨s, hs⟩]
    exact continuous_subtype_val.comp (continuous_apply _)
  · obtain ⟨into, hin, hinto⟩ : ∃ into : ↥(plansFrom menu δ) → ↥(plansFrom menu 0),
        (∀ x, into x = ⟨x.1, plansFrom_mono menu h.le x.2⟩) ∧ Continuous into :=
      ⟨fun x => ⟨x.1, plansFrom_mono menu h.le x.2⟩, fun _ => rfl,
        continuous_subtype_val.subtype_mk _⟩
    simp only [← hin]
    refine continuous_pi fun s => Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
    have h2 := holdLack_continuous hS hF hO κ hε (q := fun x => q (into x)) (fun x => hq _)
      (fun s hs a => (hqc s hs a).comp hinto) (fun x s hs hm a ha => by
        rw [hqd (into x) ⟨s, hs, hm⟩, hin]
        exact h.trans_le ((mem_lawsFrom.1 (x.2 ⟨s, hs, hm⟩ (Set.mem_univ _))).2 a
          (Finset.mem_toList.2 (by rw [hmenu]; exact ha)))) s.1 s.2
    exact h2.congr fun x => (hud (into x) s).symm

/-- **Where situations recur, some policy fits the proposed rule.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `[Fintype H]`, `[Finite Ar]`: finitely many humans and actions of the robot
* `h`: the conditions
* `b`, `hb`: the strengths; that of long-term power is continuous in the reference (the first
  implicit)
* `harm`: the contribution to harm
* `r`, `hr`: the reference, continuous in the present value of `V_L` where that is positive (the
  first implicit)
* `m`, `hm`: the cap, continuous in the present value (the first implicit)
* `κ`, `ε`, `hε`, `h1`: the exponent, and the floor, positive and at most 1 (`ε` implicit)

The result is a policy with the values that belong to it, such that the rule computed from these
values is the policy. Every action of a menu has a positive probability in it. -/
theorem fits_exists [Fintype H] [Finite Ar] (h : D.Recurs F) {b : Strengths}
    (hb : Continuous b.power) (harm : Sit ι St → Ar → ℝ) {r m : Sit ι St → ℝ → ℝ}
    (hr : ∀ s, ContinuousOn (r s) (Set.Ioi 0)) (hm : ∀ s, Continuous (m s)) (κ : ℕ) {ε : ℝ}
    (hε : 0 < ε) (h1 : ε ≤ 1) :
    ∃ p V W U G, D.hier.LawsIn F p ∧
      (∀ s ∈ F, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 < p s a) ∧
        D.FitsOn F b harm r m κ ε p V W U G := by
  classical
  have hS := h.sound
  have hF := h.stays
  cases nonempty_fintype Ar
  have : Finite {s // s ∈ F ∧ D.hier.Moves s} :=
    (F.finite_toSet.subset (t := {s | s ∈ F ∧ D.hier.Moves s}) fun _ h => h.1).to_subtype
  cases nonempty_fintype {s // s ∈ F ∧ D.hier.Moves s}
  obtain ⟨menu, hmenu⟩ : ∃ menu : {s // s ∈ F ∧ D.hier.Moves s} → Finset Ar,
      ∀ i, menu i = D.hier.base.menuAt i.1 := ⟨fun i => D.hier.base.menuAt i.1, fun _ => rfl⟩
  -- a family of laws as a policy, and the numbers that belong to it
  obtain ⟨q, hqd, hqc'⟩ := spread_exists menu
  have hqc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a := fun s _ => hqc' s
  have hq : ∀ x, D.hier.LawsIn F (q x) := fun x s hs hm => by
    rw [hqd x ⟨s, hs, hm⟩, ← hmenu ⟨s, hs, hm⟩]
    exact (mem_lawsFrom.1 (x.2 ⟨s, hs, hm⟩ (Set.mem_univ _))).1
  obtain ⟨V, W, U, G, hVx, hWx, hUx, hGx, hWc, hUc, hGc⟩ :=
    values_exist h hq hqc
  obtain ⟨u, M, huM, hMc, hu⟩ := lack_exists hS hF h.orders κ hε h1 hmenu hqd hqc hq
  have hsc : ∀ i, ∀ a ∈ menu i, Continuous fun z : ↥(plansFrom menu 0) ×
      ({s // s ∈ F} → Set.Icc (0 : ℝ) (D.cells.length * ε⁻¹ ^ κ)) =>
        D.scoreOn b harm r m (U z.1) (G z.1) (W z.1) (M z.2) i.1 a := fun i a ha =>
    scoreOn_continuous hS hF hb harm hr hm
      (fun θ hθ s hs => (hUc θ hθ s hs).comp continuous_fst)
      (fun γ s hs => (hGc γ s hs).comp continuous_fst)
      (fun s hs => (hWc s hs).comp continuous_fst) (fun z => (hWx z.1).pos)
      (fun s hs => (hMc s hs).comp continuous_snd) i.2.1 i.2.2 (hmenu i ▸ ha)
  obtain ⟨x, hx0, hx⟩ := soft_fits (fun i => (hmenu i).symm ▸ h.menus i.1 i.2.1 i.2.2)
    (score := fun x y i a => D.scoreOn b harm r m (U x) (G x) (W x) (M y) i.1 a) hsc hu
  refine ⟨q x, V x, W x, U x, G x, hq x, fun s hs hm a ha => ?_, hVx x, hWx x, hUx x, hGx x,
    fun s hs hm => ?_⟩
  · rw [hqd x ⟨s, hs, hm⟩]
    exact hx0 ⟨s, hs, hm⟩ a (by rw [hmenu]; exact ha)
  · rw [hqd x ⟨s, hs, hm⟩]
    funext a
    refine (hx ⟨s, hs, hm⟩ a).trans ?_
    rw [hmenu]
    exact expLaw_congr (fun c hc => scoreOn_congr hF b harm r m _ _ _ (huM x) hs hm hc) a

end HierProposal

end SafeAgents
