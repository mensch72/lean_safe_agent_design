import Trial.Rules.VersionsEndless
import Trial.Rules.VersionsStayCont

/-!
# What the overseer can prevent, where situations recur

In the proposed rule on a hierarchy of models (`SafeAgents/Rules/HierProposal.lean`) the overseer's
capability to prevent a cell is the greatest chance, over their strategies, that the play does not
end in the cell, while the robot goes on with its policy (`HierProposal.canPrevent`). Where a
situation may come back, plays may go on for ever. Such a play does not end in the cell.

* **`HierProposal.canHold`**: the greatest chance that the play never ends in the cell: the limit of
  the chances that it has not done so after `k` steps.
* **`holdGame_ok`**: the play behind it obeys the laws of `StayGame.Ok`, for every family of
  policies that depends continuously on a parameter. **`holdGame_reach`**: as long as every action
  of a menu keeps a positive probability, the policy does not change what is possible in this play.

What follows from this for the capability is in `Trial/Rules/VersionsEndlessPrevent.lean`.

Definitions: `StayGame.pull`, `HierProposal.holdGame` (with `holdEnds`, `holdMenu`, `holdNext`),
`HierProposal.canHold`, `HierProposal.holdStep`, `HierProposal.OrdersLaw`.
-/

namespace SafeAgents

open Hierarchy Constrained
open Responsibility (lmax)

/-! ### Devices -/

namespace Constrained.StayGame

variable {S B X Y : Type}

/-- **The same play with another parameter**, from which the old one is computed.

* `S`, `B`, `X`, `Y`: the situations, the choices, the old and the new parameters (implicit)
* `G`: the play
* `φ`: the old parameter for each new one

The result is a play. -/
def pull (G : StayGame S B X) (φ : Y → X) : StayGame S B Y :=
  { on := G.on, ends := G.ends, good := G.good, menu := G.menu, next := fun y => G.next (φ y) }

/-- The chances are those for the old parameter.

* `S`, `B`, `X`, `Y`: the situations, the choices, the old and the new parameters (implicit)
* `G`, `φ`, `y`: the play, the map of the parameters, and a new parameter

The result is an equation of functions of the situation. -/
theorem pull_stay (G : StayGame S B X) (φ : Y → X) (y : Y) : (G.pull φ).stay y = G.stay (φ y) := by
  have h : ∀ k, (G.pull φ).within y k = G.within (φ y) k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      show (G.pull φ).step y ((G.pull φ).within y k) = _
      rw [ih]
      rfl
  funext s
  exact iInf_congr fun k => congrFun (h k) s

end Constrained.StayGame

/-- The greatest value over the image of a list.

* `C`, `C'`: the points (implicit)
* `g`, `f`, `l`: the map, the function, and the list

The result is an equation. -/
theorem lmax_map {C C' : Type} (g : C → C') (f : C' → ℝ) (l : List C) :
    lmax f (l.map g) = lmax (fun c => f (g c)) l := by
  cases l with
  | nil => rfl
  | cons c l =>
    show (l.map g).foldr (fun b m => max (f b) m) (f (g c)) = _
    rw [List.foldr_map]
    rfl

/-- If the mean of a function that is not negative is 0, the function is 0 wherever something may
happen.

* `Z`: the points (implicit)
* `μ`, `hμ`: a measure that is not negative (the first implicit)
* `f`, `h0`, `h`: the function, not negative there, with the mean 0 (the first implicit)
* `z`: a point that may come up

The result is an equation at every point of the support. -/
theorem zero_of_expect {Z : Type} {μ : Meas ℝ Z} (hμ : Meas.NonNeg μ) {f : Z → ℝ}
    (h0 : ∀ z ∈ μ.support, 0 ≤ f z) (h : Meas.expect μ f = 0) : ∀ z ∈ μ.support, f z = 0 :=
  fun z hz => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun z hz => mul_nonneg (hμ z) (h0 z hz)).1 h z hz
    exact (mul_eq_zero.1 h1).resolve_left (Finsupp.mem_support_iff.1 hz)

/-- The mean of a function that is 0 wherever something may happen is 0.

* `Z`: the points (implicit)
* `μ`, `f`, `h`: a measure, and a function that is 0 on its support (the first two implicit)

The result is an equation. -/
theorem expect_of_zero {Z : Type} {μ : Meas ℝ Z} {f : Z → ℝ} (h : ∀ z ∈ μ.support, f z = 0) :
    Meas.expect μ f = 0 :=
  Finset.sum_eq_zero fun z hz => by
    show μ z * f z = 0
    rw [h z hz, mul_zero]

/-- The mean grows with the function.

* `Z`: the points (implicit)
* `μ`, `hμ`: a measure that is not negative (the first implicit)
* `f`, `g`, `h`: two functions, the first at most the second on the support (the first two implicit)

The result is an inequality. -/
theorem expect_mono_on {Z : Type} {μ : Meas ℝ Z} (hμ : Meas.NonNeg μ) {f g : Z → ℝ}
    (h : ∀ z ∈ μ.support, f z ≤ g z) : Meas.expect μ f ≤ Meas.expect μ g :=
  Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h z hz) (hμ z)

variable {H A Ar B Γ Θ ι : Type} {St : ι → Type}

namespace HierProposal

variable (D : HierProposal H A Ar B Γ Θ ι St) (F : Finset (Sit ι St))

/-- **Where the play of the overseer counts as ended**: at the edge, and where the robot chooses and
the overseer has no order to give.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `s`: the situation

The result is a truth value. -/
noncomputable def holdEnds (s : Sit ι St) : Bool :=
  match D.hier.base.hand s with
  | some _ => false
  | none => D.hier.base.atEdge s || (D.ordersAt s).isEmpty

/-- **What can be chosen in the play of the overseer**: at a hand-over nothing (`none`), else an
order.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `s`: the situation

The result is a list. -/
noncomputable def holdMenu (s : Sit ι St) : List (Option B) :=
  match D.hier.base.hand s with
  | some _ => [none]
  | none => (D.ordersAt s).map some

/-- **The mean at the next situation in the play of the overseer.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `p`: the robot's policy
* `b`: the overseer's order, or `none`
* `f`: a function on the situations
* `s`: the situation

The result is a number: at a hand-over the mean of `f`, else its mean over the robot's action and
the move under the order. -/
noncomputable def holdNext (p : Sit ι St → Ar → ℝ) (b : Option B) (f : Sit ι St → ℝ)
    (s : Sit ι St) : ℝ :=
  match D.hier.base.hand s with
  | some μ => Meas.expect μ f
  | none => match b with
    | none => 0
    | some x => meanAct (D.hier.base.menuAt s) (p s) fun a =>
        OpenHier.mean (fun i y => D.ordered i y a x) (fun _ => f) s

/-- **The play in which the overseer tries to keep out of a cell**, for each policy of the robot.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `F`: the set
* `c`: the cell, a set of situations at the edge

The result is a play whose parameter is the policy. It ends well at the edge outside the cell. -/
noncomputable def holdGame (c : Sit ι St → Bool) :
    StayGame (Sit ι St) (Option B) (Sit ι St → Ar → ℝ) where
  on := F
  ends := D.holdEnds
  good := fun s => D.hier.base.atEdge s && !c s
  menu := D.holdMenu
  next := D.holdNext

/-- **The overseer's capability to prevent a cell, where situations recur**: the greatest chance
that the play never ends in the cell, while the robot follows its policy.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `F`: the set
* `c`: the cell
* `p`: the policy
* `s`: the situation

The result is a number. -/
noncomputable def canHold (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) : ℝ :=
  (D.holdGame F c).stay p s

/-- **One step of the recursion for this capability**, as in `HierProposal.canPrevent`.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `c`, `p`: the cell and the policy
* `u`: the values at the next situations
* `s`: the situation

The result is a number: at a hand-over the mean; at the edge 0 in the cell, else 1; where the robot
chooses the greatest mean over the overseer's orders, and 0 if there is none. -/
noncomputable def holdStep (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ) (u : Sit ι St → ℝ)
    (s : Sit ι St) : ℝ :=
  match D.hier.base.hand s with
  | some μ => Meas.expect μ u
  | none => if D.hier.base.atEdge s = true then (if c s = true then 0 else 1) else
      lmax (fun x => meanAct (D.hier.base.menuAt s) (p s) fun a =>
        OpenHier.mean (fun i y => D.ordered i y a x) (fun _ => u) s) (D.ordersAt s)

/-- **The moves under an order are probabilities.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data
* `F`: the set

The result is a proposition on the situations of the set where the robot chooses. -/
def OrdersLaw : Prop :=
  ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → D.hier.Moves (ix :: up) →
    ∀ a ∈ D.hier.base.menuAt (ix :: up), ∀ b ∈ D.orders ix.1 ix.2,
      Meas.IsProb (D.ordered ix.1 ix.2 a b)

variable {D F}

/-- The step of the play is the step of the recursion.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `c`, `p`, `u`, `s`: the cell, the policy, the values at the next situations, the situation

The result is an equation. -/
theorem holdGame_step (c : Sit ι St → Bool) (p : Sit ι St → Ar → ℝ) (u : Sit ι St → ℝ)
    (s : Sit ι St) : (D.holdGame F c).step p u s = D.holdStep c p u s := by
  show (if D.holdEnds s = true then
      (if (D.hier.base.atEdge s && !c s) = true then (1 : ℝ) else 0) else
      lmax (fun b => D.holdNext p b u s) (D.holdMenu s)) = _
  unfold holdStep holdEnds holdMenu holdNext
  cases D.hier.base.hand s with
  | some μ => rfl
  | none =>
    cases D.hier.base.atEdge s with
    | true => cases c s <;> rfl
    | false =>
      cases D.ordersAt s with
      | nil => rfl
      | cons x l => exact lmax_map some _ (x :: l)

/-- **What a situation looks like where the play goes on**: a hand-over, or a choice of the robot
under an order.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`: the data (implicit)
* `s`, `he`: a situation where the play has not ended (the first implicit)
* `b`, `hb`: something that can be chosen there (the first implicit)

The result is one of two cases, each with a formula for the mean at the next situation. -/
theorem holdNext_cases {s : Sit ι St} (he : D.holdEnds s = false) {b : Option B}
    (hb : b ∈ D.holdMenu s) :
    (∃ μ, D.hier.base.hand s = some μ ∧ ∀ p f, D.holdNext p b f s = Meas.expect μ f) ∨
      ∃ (ix : Σ i, St i) (up : Sit ι St) (x : B), s = ix :: up ∧ D.hier.Moves (ix :: up) ∧
        x ∈ D.orders ix.1 ix.2 ∧ ∀ p f, D.holdNext p b f s =
          ∑ a ∈ D.hier.base.menuAt (ix :: up), p (ix :: up) a *
            Meas.expect (D.ordered ix.1 ix.2 a x) fun m =>
              f ((⟨ix.1, m.2⟩ : Σ i, St i) :: up) := by
  unfold holdEnds at he
  unfold holdMenu at hb
  unfold holdNext
  cases hh : D.hier.base.hand s with
  | some μ => exact Or.inl ⟨μ, rfl, fun _ _ => rfl⟩
  | none =>
    rw [hh] at he hb
    obtain ⟨h1, -⟩ := Bool.or_eq_false_iff.1 he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    match s, hh, h1, hx with
    | [], _, h1, _ => exact absurd h1 (by simp [atEdge])
    | ix :: up, hh, h1, hx => exact Or.inr ⟨ix, up, x, rfl, ⟨hh, h1⟩, hx, fun _ _ => rfl⟩

section

variable (hS : D.hier.Sound) (hF : D.Remains F) (hO : D.OrdersLaw F)

include hS hF hO

/-- **The play obeys its laws**, for any family of policies that depends continuously on a
parameter.

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`, `hF`, `hO`: the signs of the data of the metric; a play does not leave the set; the moves
  under an order are probabilities
* `X`, `[TopologicalSpace X]`: the parameters and their topology (implicit)
* `q`, `hq`, `hc`: a policy for each parameter, with laws on the menus, continuous in the parameter
  (the first implicit)
* `c`: the cell

The result is `StayGame.Ok`. -/
theorem holdGame_ok {X : Type} [TopologicalSpace X] {q : X → Sit ι St → Ar → ℝ}
    (hq : ∀ x, D.hier.LawsIn F (q x)) (hc : ∀ s ∈ F, ∀ a, Continuous fun x => q x s a)
    (c : Sit ι St → Bool) : ((D.holdGame F c).pull q).Ok where
  menu_ne := fun s _ he => by
    change D.holdEnds s = false at he
    show D.holdMenu s ≠ []
    unfold holdEnds at he
    unfold holdMenu
    cases hh : D.hier.base.hand s with
    | some μ => exact List.cons_ne_nil _ _
    | none =>
      rw [hh] at he
      intro h
      rw [List.map_eq_nil_iff.1 h] at he
      simp at he
  lin := fun x s _ he b hb k f g => by
    show D.holdNext (q x) b (fun s => k * f s + g s) s =
      k * D.holdNext (q x) b f s + D.holdNext (q x) b g s
    rcases holdNext_cases he hb with ⟨μ, -, h⟩ | ⟨ix, up, y, rfl, -, -, h⟩
    · rw [h, h, h, OpenHier.expect_add' μ (fun s => k * f s) g, OpenHier.expect_mul']
    · rw [h, h, h, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [OpenHier.expect_add' (D.ordered ix.1 ix.2 a y)
        (fun m => k * f ((⟨ix.1, m.2⟩ : Σ i, St i) :: up))
        (fun m => g ((⟨ix.1, m.2⟩ : Σ i, St i) :: up)), OpenHier.expect_mul']
      ring
  one := fun x s hs he b hb => by
    show D.holdNext (q x) b (fun _ => 1) s = 1
    have one : ∀ {Z : Type} {μ : Meas ℝ Z}, Meas.IsProb μ →
        (Meas.expect μ fun _ => (1 : ℝ)) = 1 :=
      fun {Z μ} hμ => by
        show ∑ z ∈ μ.support, μ z * 1 = 1
        simp only [mul_one]
        exact hμ.2
    rcases holdNext_cases he hb with ⟨μ, hμ, h⟩ | ⟨ix, up, y, rfl, hm, hy, h⟩
    · rw [h, one (hS.handed s μ hμ)]
    · rw [h, Finset.sum_congr rfl fun a ha => by rw [one (hO ix up hs hm a ha y hy), mul_one],
        ← Finset.sum_map_toList]
      exact (hq x _ hs hm).2.2
  mono := fun x s hs he b hb f g hfg => by
    show D.holdNext (q x) b f s ≤ D.holdNext (q x) b g s
    rcases holdNext_cases he hb with ⟨μ, hμ, h⟩ | ⟨ix, up, y, rfl, hm, hy, h⟩
    · rw [h, h]
      exact expect_mono_on (hS.handed s μ hμ).1 fun s' hs' =>
        hfg s' (hF.hier.hand s hs μ hμ s' hs')
    · rw [h, h]
      exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left
        (expect_mono_on (hO ix up hs hm a ha y hy).1 fun m hm' =>
          hfg _ (hF.ordered ix up hs hm a ha y hy m hm')) ((hq x _ hs hm).1 a)
  cont := fun s hs he b hb f hf => by
    show Continuous fun x => D.holdNext (q x) b (f x) s
    rcases holdNext_cases he hb with ⟨μ, hμ, h⟩ | ⟨ix, up, y, rfl, hm, hy, h⟩
    · simp only [h]
      exact OpenHier.expect_continuous fun s' hs' => hf s' (hF.hier.hand s hs μ hμ s' hs')
    · simp only [h]
      exact continuous_finsetSum _ fun a ha => (hc _ hs a).mul
        (OpenHier.expect_continuous fun m hm' => hf _ (hF.ordered ix up hs hm a ha y hy m hm'))

/-- **If every action keeps a chance, the policy does not change what is possible.**

* `H`, `A`, `Ar`, `B`, `Γ`, `Θ`, `ι`, `St`: the players, the players' actions, the robot's actions,
  what the overseer can do, the goals that the principal may have at present, the types that the
  principal may have, the names of the models, the states of each model (implicit)
* `D`, `F`: the data and the set (implicit)
* `hS`, `hF`, `hO`: the signs of the data of the metric; a play does not leave the set; the moves
  under an order are probabilities
* `X`: the parameters (implicit)
* `q`, `h0`: a policy for each parameter; every action of a menu has a positive probability (the
  first implicit)
* `c`: the cell

The result is `StayGame.SameReach`. -/
theorem holdGame_reach {X : Type} {q : X → Sit ι St → Ar → ℝ}
    (h0 : ∀ x, ∀ s ∈ F, D.hier.Moves s → ∀ a ∈ D.hier.base.menuAt s, 0 < q x s a)
    (c : Sit ι St → Bool) : ((D.holdGame F c).pull q).SameReach := by
  intro x y s hs he b hb f g hf hfg h1
  change D.holdNext (q x) b f s = 0 at h1
  show D.holdNext (q y) b g s = 0
  rcases holdNext_cases he hb with ⟨μ, hμ, h⟩ | ⟨ix, up, z, rfl, hm, hz, h⟩
  · rw [h] at h1 ⊢
    have hin : ∀ s' ∈ μ.support, s' ∈ F := hF.hier.hand s hs μ hμ
    exact expect_of_zero fun s' hs' => hfg s' (hin s' hs')
      (zero_of_expect (hS.handed s μ hμ).1 (fun s' hs' => hf s' (hin s' hs')) h1 s' hs')
  · rw [h] at h1 ⊢
    have hin : ∀ a ∈ D.hier.base.menuAt (ix :: up), ∀ m ∈ (D.ordered ix.1 ix.2 a z).support,
        (⟨ix.1, m.2⟩ : Σ i, St i) :: up ∈ F := fun a ha => hF.ordered ix up hs hm a ha z hz
    have hp : ∀ a ∈ D.hier.base.menuAt (ix :: up), Meas.IsProb (D.ordered ix.1 ix.2 a z) :=
      fun a ha => hO ix up hs hm a ha z hz
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha => mul_nonneg
      (h0 x _ hs hm a ha).le (Finset.sum_nonneg fun m hm' =>
        mul_nonneg ((hp a ha).1 m) (hf _ (hin a ha m hm')))).1 h1
    refine Finset.sum_eq_zero fun a ha => ?_
    have h3 := (mul_eq_zero.1 (h2 a ha)).resolve_left (h0 x _ hs hm a ha).ne'
    rw [expect_of_zero fun m hm' => hfg _ (hin a ha m hm') (zero_of_expect (hp a ha).1
      (fun m hm' => hf _ (hin a ha m hm')) h3 m hm'), mul_zero]

end

end HierProposal

end SafeAgents
