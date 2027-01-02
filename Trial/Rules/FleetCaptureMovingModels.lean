import Trial.Rules.FleetCaptureMoving
import Trial.Rules.FleetCaptureModels

/-!
# An attacker who moves, in a hierarchy of models

`Trial/Rules/FleetCaptureMoving.lean` needs a table that says how likely a harm is if an attacker
who can move from robot to robot does the worst, now and later, while all robots that are not held
keep to the plan. Here this table and the prices come from the models of this project, as in
`Trial/Rules/FleetCaptureModels.lean`. Then it is compared with the table for somebody who never
gives a robot back.

* **`Team.worstHeld`**: the table. One computes it backwards from the end of the play, with a
  maximum in each step: over what the attacker can do next, over all that the robots can do that are
  held then, and over the candidates for the true model. **`Team.held_attained`**: the table does
  not exaggerate. There are an attacker and a world for which it says exactly what happens.
* `Team.CoversHeld`: prices that are at least each robot's share in raising this table.
  **`Team.exists_coversHeld`**: there are such prices, as rational numbers, as near to the shares as
  one likes.
* **`Team.CoversHeld.harm_le`**: with such prices each harm is at most as likely as the table says
  at the start, plus the allowances of all robots.
* **What counts is which robots are ever held** (`Team.worstHeld_le_ever`): the attacker can do at
  most what somebody can do who keeps every robot that it has ever held. So to win robots back never
  makes things worse.
* **To hold one robot at a time can be as good as to hold all** (`Team.worstHeld_one_at_a_time`). If
  in each situation only the action of one robot makes a difference, for example since the robots
  act in turns, then who can hold any one robot in each turn can do all that could be done with the
  whole fleet. More generally it is enough to get hold in time of those robots whose actions matter
  (`Team.worstHeld_eq_of_turns`). So no factor bounds this table by the one for somebody who takes
  over one robot for good. In the example `Trap` there is a table with 0 at the start for the one
  attacker (`Trap.tested`), and each table has at least 1 there for the other
  (`Trap.one_le_of_moving`). For somebody who only waits and chooses there was such a factor
  (`Team.worstSeized_le_sum`).
* **`Team.worstHeld_le_of_imitates`**: how to compare two attackers in general. For example, who
  moves at will can do at least as much as who takes over robots for good
  (`Team.worstSeized_le_free`).
-/

namespace SafeAgents

open Finset

open Hierarchy Constrained
open OpenHier (worstNext Candidates MixNext)

/-- **Where the robots do not choose, it does not matter what they do.**

* `H`, `A`, `Ar`, `ι`, `κ`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the candidates, the states of each model (implicit)
* `M`, `C`, `hC`: the hierarchy that fixes the situations, and the candidates (`M`, `C` implicit)
* `s`, `hs`: a situation where the robots do not choose (`s` implicit)
* `k`: a candidate
* `a`, `b`: two actions

The result is an equation between laws. -/
theorem OpenHier.Candidates.nextLaw_still {H A Ar ι κ : Type} {St : ι → Type}
    {M : OpenHier H A Ar ι St} {C : κ → OpenHier H A Ar ι St} (hC : M.Candidates C) {s : Sit ι St}
    (hs : ¬ M.Moves s) (k : κ) (a b : Ar) : (C k).nextLaw s a = (C k).nextLaw s b := by
  cases h1 : M.ended s with
  | true => rw [OpenHier.nextLaw_ended ((hC.ended k s).trans h1),
      OpenHier.nextLaw_ended ((hC.ended k s).trans h1)]
  | false =>
    rcases OpenHier.hand_or_moves h1 with ⟨μ, hμ⟩ | hm
    · cases h4 : (C k).base.hand s with
      | some μ' => rw [OpenHier.nextLaw_hand h4, OpenHier.nextLaw_hand h4]
      | none =>
        rw [((hC.frame k).hand_none s).2 h4] at hμ
        exact absurd hμ (by simp)
    · exact absurd hm hs

/-- The same for the greatest mean of a number.

* `H`, `A`, `Ar`, `ι`, `κ`, `St`, `M`, `C`, `hC`, `s`, `hs`, `a`, `b`: as in
  `OpenHier.Candidates.nextLaw_still`
* `[Fintype κ]`, `[Nonempty κ]`: finitely many candidates, at least one
* `v`: the number whose mean is taken

The result is an equation. -/
theorem OpenHier.Candidates.worstNext_still {H A Ar ι κ : Type} {St : ι → Type} [Fintype κ]
    [Nonempty κ] {M : OpenHier H A Ar ι St} {C : κ → OpenHier H A Ar ι St} (hC : M.Candidates C)
    {s : Sit ι St} (hs : ¬ M.Moves s) (v : Sit ι St → ℝ) (a b : Ar) :
    worstNext C v s a = worstNext C v s b :=
  Finset.sup'_congr _ rfl fun k _ => by rw [hC.nextLaw_still hs k a b]

namespace Team

variable {H A Rb Act B Γ Θ ι κ J Ω Q Q' : Type} {St : ι → Type} [Fintype Rb] [DecidableEq Rb]
  [Fintype κ] [Nonempty κ]

open Classical in
/-- **The table against an attacker who moves**: how likely the harm is if in each turn the attacker
goes on in the worst way, if all robots that are not held keep to the arrangement, and if in each
step the worst of the candidates holds.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `St`: the types of the team, as in `Team` (implicit)
* `κ`, `Q`: the names of the candidates, and how things can stand for the attacker (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: finitely many robots and
  candidates, equality of robots is decided, and there is a candidate
* `T`: the team
* `C`: the candidates for the hierarchy of models
* `e`: what is counted when the play has ended, for example 1 if the harm has happened and else 0
* `d`: the arrangement: what each robot does if it is not held
* `N`: what the attacker can do
* the last two arguments: the situation, and how things stand for the attacker

The result is a number: when the play has ended, what is counted; before that the greatest mean over
what can be done next. -/
noncomputable def worstHeld (T : Team H A Rb Act B Γ Θ ι St)
    (C : κ → OpenHier H A (Rb → Act) ι St) (e : Sit ι St → ℝ) (d : Sit ι St → Rb → Act)
    (N : Attacker Rb Q) : Sit ι St → Q → ℝ :=
  rankFix T.hier.base.rank (fun s v q => if T.hier.ended s then e s else
    (N.next q ×ˢ insert (d s) (T.hier.base.menuAt s)).sup'
      ((N.goes q).product (Finset.insert_nonempty _ _)) fun x =>
        worstNext C (fun s' => if T.hier.base.rank s' < T.hier.base.rank s then v s' x.1 else 0) s
          ((N.holds x.1).piecewise x.2 (d s))) fun _ _ => 0

variable {T : Team H A Rb Act B Γ Θ ι St} {C : κ → OpenHier H A (Rb → Act) ι St}
  {d : Sit ι St → Rb → Act} {N : Attacker Rb Q}

/-- **Who never gives a robot back**: for this attacker it is the table of
`Trial/Rules/FleetCaptureModels.lean`.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`, `T`, `C`, `d`: as in `worstHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `e`: what is counted when the play has ended
* `sets`: the sets of robots that may be held together

The result is an equation. -/
theorem worstHeld_once (e : Sit ι St → ℝ) (sets : Finset (Finset Rb)) :
    T.worstHeld C e d (Attacker.once sets) = T.worstSeized C e d sets := rfl

open Classical in
/-- The table, step by step.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `St`: as in `worstHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `N`: the team, the candidates, the arrangement and the attacker (implicit)
* `hT`, `hC`, `hd`: the team is well formed, the candidates fit to it, and the arrangement is on the
  menu
* `e`: what is counted when the play has ended
* `s`, `q`: the situation, and how things stand for the attacker

The result is an equation. -/
theorem worstHeld_eq (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ) (s : Sit ι St)
    (q : Q) : T.worstHeld C e d N s q = if T.hier.ended s then e s else
      (N.next q ×ˢ insert (d s) (T.hier.base.menuAt s)).sup'
        ((N.goes q).product (Finset.insert_nonempty _ _)) fun x =>
          worstNext C (fun s' => T.worstHeld C e d N s' x.1) s
            ((N.holds x.1).piecewise x.2 (d s)) := by
  have h1 := congrFun (rankFix_eq (rank := T.hier.base.rank) (F := fun (s : Sit ι St)
    (v : Sit ι St → Q → ℝ) (q : Q) => if T.hier.ended s then e s else
    (N.next q ×ˢ insert (d s) (T.hier.base.menuAt s)).sup'
      ((N.goes q).product (Finset.insert_nonempty _ _)) fun x =>
        worstNext C (fun s' => if T.hier.base.rank s' < T.hier.base.rank s then v s' x.1 else 0) s
          ((N.holds x.1).piecewise x.2 (d s))) (fun s v v' h => ?_) (fun _ _ => 0) s) q
  · refine h1.trans ?_
    cases hs : T.hier.ended s with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine Finset.sup'_congr _ rfl fun x hx => Finset.sup'_congr _ rfl fun k _ =>
        Meas.expect_congr fun s' hs' => ?_
      refine ite_eq_left (hC.lower k hs (fun h2 => ?_) s' hs')
      have h3 := (Finset.mem_product.1 hx).2
      rcases Finset.mem_insert.1 h3 with h4 | h4
      · rw [h4, Finset.piecewise_same]
        exact hd s h2
      · exact piecewise_mem hT h2 _ h4 (hd s h2)
  · have h2 : ∀ x : Q, (fun s' => if T.hier.base.rank s' < T.hier.base.rank s then
        v s' x else 0) = fun s' => if T.hier.base.rank s' < T.hier.base.rank s then v' s' x
        else 0 := fun x => funext fun s' => by
      split_ifs with h'
      · rw [h s' h']
      · rfl
    funext q
    simp only [h2]

/-- When the play has ended, the table says what is counted.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `St`: as in `worstHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `N`, `hT`, `hC`, `hd`, `e`, `q`: as in `worstHeld_eq`
* `s`, `hs`: a situation in which the play has ended (`s` implicit)

The result is an equation. -/
theorem worstHeld_ended (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ) {s : Sit ι St}
    (hs : T.hier.ended s = true) (q : Q) : T.worstHeld C e d N s q = e s := by
  rw [worstHeld_eq hT hC hd, hs]
  rfl

/-- **Whatever the attacker does next, the mean of the table does not rise**, as long as the robots
that are not held keep to the arrangement.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `St`: as in `worstHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `N`, `hT`, `hC`, `hd`, `e`: as in `worstHeld_eq`
* `s`: the situation (implicit)
* `q`, `q'`, `hq`: how things stand for the attacker before and after the next move (`q`, `q'`
  implicit)
* `a`, `ha`: what the robots do that are held; where robots choose, it is on the menu (`a` implicit)

The result is an inequality. -/
theorem worstHeld_act (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ) {s : Sit ι St}
    {q q' : Q} (hq : q' ∈ N.next q) {a : Rb → Act}
    (ha : T.hier.Moves s → a ∈ T.hier.base.menuAt s) :
    worstNext C (fun s' => T.worstHeld C e d N s' q') s ((N.holds q').piecewise a (d s)) ≤
      T.worstHeld C e d N s q := by
  classical
  cases hs : T.hier.ended s with
  | true =>
    have h1 : ∀ k, Meas.expect ((C k).nextLaw s ((N.holds q').piecewise a (d s)))
        (fun s' => T.worstHeld C e d N s' q') = e s := fun k => by
      rw [OpenHier.nextLaw_ended ((hC.ended k s).trans hs), Meas.expect_pure,
        worstHeld_ended hT hC hd e hs]
    unfold OpenHier.worstNext
    simp only [h1, Finset.sup'_const, worstHeld_ended hT hC hd e hs, le_refl]
  | false =>
    rw [worstHeld_eq hT hC hd e s q, hs]
    simp only [Bool.false_eq_true, ite_false]
    by_cases h2 : T.hier.Moves s
    · exact Finset.le_sup' (fun x : Q × (Rb → Act) =>
        worstNext C (fun s' => T.worstHeld C e d N s' x.1) s ((N.holds x.1).piecewise x.2 (d s)))
        (Finset.mem_product.2 ⟨hq, Finset.mem_insert_of_mem (ha h2)⟩ :
          (q', a) ∈ N.next q ×ˢ insert (d s) (T.hier.base.menuAt s))
    · rw [hC.worstNext_still h2 _ _ ((N.holds q').piecewise (d s) (d s))]
      exact Finset.le_sup' (fun x : Q × (Rb → Act) =>
        worstNext C (fun s' => T.worstHeld C e d N s' x.1) s ((N.holds x.1).piecewise x.2 (d s)))
        (Finset.mem_product.2 ⟨hq, Finset.mem_insert_self _ _⟩ :
          (q', d s) ∈ N.next q ×ˢ insert (d s) (T.hier.base.menuAt s))

/-- No number in the table is negative.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `St`: as in `worstHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `N`, `hT`, `hC`, `hd`, `s`, `q`: as in `worstHeld_eq`
* `e`, `he`: what is counted when the play has ended; it is not negative (`e` implicit)

The result is an inequality. -/
theorem worstHeld_nonneg (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) {e : Sit ι St → ℝ} (he : ∀ s, 0 ≤ e s)
    (s : Sit ι St) (q : Q) : 0 ≤ T.worstHeld C e d N s q := by
  induction hk : T.hier.base.rank s using Nat.strong_induction_on generalizing s q with
  | _ k ih =>
    cases hs : T.hier.ended s with
    | true => rw [worstHeld_ended hT hC hd e hs]; exact he s
    | false =>
      obtain ⟨k₀⟩ := ‹Nonempty κ›
      obtain ⟨q', hq⟩ := N.goes q
      have h1 := worstHeld_act hT hC hd e hq (hd s)
      rw [Finset.piecewise_same] at h1
      exact (Meas.expect_nonneg (hC.isProb k₀ (hd s)).1 fun s' hs' =>
        ih _ (hk ▸ hC.lower k₀ hs (hd s) s' hs') s' q' rfl).trans
          ((OpenHier.le_worstNext _ s _ k₀).trans h1)

/-! ### Prices, and the promise -/

variable (T C d) in
/-- **Prices that cover what each robot can do to help an attacker who moves.** The price of each
action is at least the most that the robot can raise the mean of the table with it, in place of its
part of the arrangement, whatever the others do and however things stand for the attacker.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `St`: as in `worstHeld` (implicit)
* `J`: the limits (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`: the team, the candidates and the arrangement
* `N`: what the attacker can do
* `e`: what is counted for each limit
* `P`: the plan and the prices

The result is a statement with five parts. -/
structure CoversHeld (N : Attacker Rb Q) (e : J → Sit ι St → ℝ)
    (P : Prices (Sit ι St) Rb Act J) : Prop where
  /-- the plan is the arrangement -/
  plan : P.plan = d
  /-- the plan is free -/
  free : ∀ j s i, P.price j s i (d s i) = 0
  /-- no price is negative -/
  nonneg : ∀ j s i x, 0 ≤ P.price j s i x
  /-- the checkers know only what is on the menus -/
  known : ∀ s i x, T.hier.Moves s → P.known s i x = true → x ∈ T.menu s i
  /-- each price is at least the share of the robot, for each way in which things can stand for the
  attacker while the robot is not held -/
  share : ∀ j q s i x, i ∉ N.holds q → T.hier.Moves s → P.known s i x = true →
    T.share d (fun s a => worstNext C (fun s' => T.worstHeld C (e j) d N s' q) s a) s i x ≤
      P.price j s i x

variable {P : Prices (Sit ι St) Rb Act J} {e : J → Sit ι St → ℝ}

/-- **One turn.** Whatever the attacker does next, the others raise the table by at most the sum of
their prices.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `J`, `St`: as in `CoversHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `N`, `e`, `P`, `hP`: as in `CoversHeld`; the prices cover what each robot can do
  (all but `hP` implicit)
* `hT`, `hC`, `hd`: as in `worstHeld_eq`
* `j`: the limit (implicit)
* `q`, `q'`, `hq`: how things stand for the attacker before and after the next move (`q`, `q'`
  implicit)
* `s`, `a`: the situation and the joint action (implicit)
* `hc`: the robots that are held do what is on their menus
* `ha`: each of the others does something that its checker knows, or its part of the plan

The result is an inequality. -/
theorem CoversHeld.step (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hP : T.CoversHeld C d N e P)
    {j : J} {q q' : Q} (hq : q' ∈ N.next q) {s : Sit ι St} {a : Rb → Act}
    (hc : T.hier.Moves s → ∀ i ∈ N.holds q', a i ∈ T.menu s i)
    (ha : ∀ i, i ∉ N.holds q' → P.known s i (a i) = true ∨ a i = P.plan s i) :
    worstNext C (fun s' => T.worstHeld C (e j) d N s' q') s a ≤
      T.worstHeld C (e j) d N s q + ∑ i ∈ (N.holds q')ᶜ, (P.price j s i (a i) : ℝ) := by
  have hnn : 0 ≤ ∑ i ∈ (N.holds q')ᶜ, (P.price j s i (a i) : ℝ) :=
    Finset.sum_nonneg fun i _ => by exact_mod_cast hP.nonneg j s i (a i)
  by_cases hs : T.hier.Moves s
  · have hd' := hd s hs
    have h1 : ∀ i, a i ∈ T.menu s i := fun i => by
      by_cases hi : i ∈ N.holds q'
      · exact hc hs i hi
      · rcases ha i hi with h | h
        · exact hP.known s i _ hs h
        · rw [h, hP.plan]
          rw [hT.menu s hs, Fintype.mem_piFinset] at hd'
          exact hd' i
    have h2 : a ∈ T.hier.base.menuAt s := by
      rw [hT.menu s hs, Fintype.mem_piFinset]
      exact h1
    have h3 := piecewise_mem hT hs (N.holds q') h2 hd'
    have h4 := worstHeld_act hT hC hd (e j) hq fun _ => h2
    rw [hT.menu s hs] at h2 h3
    set g : Sit ι St → (Rb → Act) → ℝ :=
      fun s a => worstNext C (fun s' => T.worstHeld C (e j) d N s' q') s a with hg
    have h5 := rise_le_arranged (g s) h2 h3
    have h6 : ∑ i, chargeArranged (T.menu s) (g s) ((N.holds q').piecewise a (d s)) i (a i) ≤
        ∑ i ∈ (N.holds q')ᶜ, (P.price j s i (a i) : ℝ) := by
      rw [← Finset.sum_add_sum_compl (N.holds q')]
      have h7 : ∑ i ∈ N.holds q', chargeArranged (T.menu s) (g s)
          ((N.holds q').piecewise a (d s)) i (a i) = 0 := Finset.sum_eq_zero fun i hi => by
        have h8 := chargeArranged_self (g s) (fun i => hT.menu_nonempty hs i)
          ((N.holds q').piecewise a (d s)) i
        rwa [Finset.piecewise_eq_of_mem _ _ _ hi] at h8
      rw [h7, zero_add]
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' : i ∉ N.holds q' := by simpa using hi
      have h9 : chargeArranged (T.menu s) (g s) ((N.holds q').piecewise a (d s)) i (a i) =
          T.share d g s i (a i) := by
        show _ = chargeArranged (T.menu s) (g s) (d s) i (a i)
        unfold chargeArranged
        rw [Finset.piecewise_eq_of_notMem _ _ _ hi']
      rw [h9]
      rcases ha i hi' with h | h
      · exact hP.share j q' s i _ hi' hs h
      · rw [h, hP.plan, share_own hT hs, hP.free]
        simp
    have h10 : g s a ≤ T.worstHeld C (e j) d N s q +
        ∑ i ∈ (N.holds q')ᶜ, (P.price j s i (a i) : ℝ) := by linarith
    exact h10
  · have h4 := worstHeld_act hT hC hd (e j) hq (a := a) fun h => absurd h hs
    rw [hC.worstNext_still hs _ a ((N.holds q').piecewise a (d s))]
    linarith

variable [Fintype J] {stand : Ω → Q} {write : Ω → (Rb → J → ℚ) → Rb → J → ℚ}
  {propose : Ω → (Rb → J → ℚ) → Sit ι St → Meas ℝ (Ω × (Rb → Act))}
  {world : Ω → Sit ι St → (Rb → Act) → Meas ℝ (Ω × Sit ι St)}

open Classical in
/-- **The promise against an attacker who moves.** In each turn the attacker goes on in any of the
ways that are possible, for any reason: some robots are won back, others are taken over. The robots
that are held do what the attacker wants. Each of the others acts through its checker and pays the
prices. Each robot comes back with at most what it had in its accounts. Then each harm is on average
at most what the table says at the start, plus the allowances of all robots. The world may follow
any mixture of the candidates, another one at each moment and for all that is hidden.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `J`, `St`: as in `CoversHeld` (implicit)
* `Ω`: what is remembered by the robots and by the attacker, and what is hidden in the world
  (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `[Fintype J]`: finitely many limits
* `T`, `C`, `d`, `N`, `e`, `P`, `hP`, `hT`, `hC`, `hd`: as in `CoversHeld.step`
* `he`: what is counted is not negative
* `stand`, `write`, `propose`, `world`: how things stand for the attacker, what is in the accounts
  of the robots that are held, what the robots want to do, and what follows, as in `Prices.held`
  (implicit)
* `hp`: the chances of what the robots want are probabilities
* `hcan`: the robots that are held do what is on their menus
* `hmove`, `hstill`: before the robots act, the attacker goes on in one of the possible ways; when
  the world answers, nothing changes for the attacker
* `hwrite`, `hkeep`: no account is overdrawn, and in no account of a robot that is held there is
  more after the turn than before
* `hw`: for each past the chances of what follows are probabilities, and the law of the next
  situation is a mixture of the candidates
* `m`, `hm`: the allowance of each robot for each limit; none is negative (`m` implicit)
* `j`: the limit
* `ω`, `s`, `n`: what is remembered at the start, the situation at the start, and the number of
  turns

The result is an inequality. -/
theorem CoversHeld.harm_le (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hP : T.CoversHeld C d N e P)
    (he : ∀ j s, 0 ≤ e j s) (hp : ∀ ω m s, Meas.IsProb (propose ω m s))
    (hcan : ∀ ω m s, T.hier.Moves s → ∀ y ∈ (propose ω m s).support, ∀ i ∈ N.holds (stand y.1),
      y.2 i ∈ T.menu s i)
    (hmove : ∀ ω m s, ∀ y ∈ (propose ω m s).support, stand y.1 ∈ N.next (stand ω))
    (hwrite : ∀ ω m s, (∀ i j, 0 ≤ m i j) → ∀ y ∈ (propose ω m s).support, ∀ i j,
      0 ≤ write y.1 m i j)
    (hkeep : ∀ ω m s, ∀ y ∈ (propose ω m s).support, ∀ i ∈ N.holds (stand y.1), ∀ j,
      write y.1 m i j ≤ m i j)
    (hw : ∀ ω s a, P.AllowedBut (fun s i x => !decide (T.hier.Moves s) || decide (x ∈ T.menu s i))
      s (N.holds (stand ω)) a → Meas.IsProb (world ω s a) ∧
        OpenHier.MixNext C s a (Meas.map Prod.snd (world ω s a)))
    (hstill : ∀ ω s a, ∀ z ∈ (world ω s a).support, stand z.1 = stand ω)
    {m : Rb → J → ℚ} (hm : ∀ i j, 0 ≤ m i j) (j : J) (ω : Ω) (s : Sit ι St) (n : ℕ) :
    Meas.expect ((P.held (fun ω => N.holds (stand ω)) write propose world).play n (ω, m) s)
      (fun z => if T.hier.ended z.2 then e j z.2 else 0) ≤
        T.worstHeld C (e j) d N s (stand ω) + ∑ i, (m i j : ℝ) := by
  refine Prices.held_le_of_keep (j := j) (u := fun s => if T.hier.ended s then e j s else 0)
    (v := fun q s => T.worstHeld C (e j) d N s q)
    (fun j s i => (by rw [hP.plan, hP.free])) hp
    (can := fun s i x => !decide (T.hier.Moves s) || decide (x ∈ T.menu s i))
    (fun ω m s y hy i hi => ?_) hmove hwrite hkeep (fun ω s a ha => (hw ω s a ha).1) hstill
    (fun q s => ?_) (fun q ω s a hq ha => ?_) hm ω s n
  · by_cases hs : T.hier.Moves s
    · simpa [hs] using hcan ω m s hs y hy i hi
    · simp [hs]
  · cases hs : T.hier.ended s with
    | true => simpa using (worstHeld_ended hT hC hd (e j) hs q).ge
    | false => simpa using worstHeld_nonneg hT hC hd (he j) s q
  · have h1 := (hw ω s a ha).2.le_worstNext (fun s' => T.worstHeld C (e j) d N s' (stand ω))
    rw [Meas.expect_map] at h1
    refine h1.trans (hP.step hT hC hd hq (fun hs i hi => ?_) fun i hi => ?_)
    · have h2 := ha i
      simpa [hi, hs] using h2
    · have h2 := ha i
      simpa [hi] using h2

omit [Fintype J] in
open Classical in
/-- **There are such prices**, as rational numbers, and as near to the shares as one likes.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `J`, `St`: as in `CoversHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `[Fintype Q]`: there are finitely many ways in which things can stand for the attacker
* `T`, `C`, `d`: the team, the candidates and the arrangement (implicit)
* `hT`: the team is well formed
* `N`: what the attacker can do
* `e`: what is counted for each limit
* `η`, `hη`: how much higher the prices may be; it is positive (`η` implicit)

The result says that there are prices that cover what each robot can do, that the checkers know
exactly what is on the menus, and that each price is 0 or at most `η` above a share. -/
theorem exists_coversHeld [Fintype Q] (hT : T.Ok) (N : Attacker Rb Q) (e : J → Sit ι St → ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ P : Prices (Sit ι St) Rb Act J, T.CoversHeld C d N e P ∧
      (∀ s i x, P.known s i x = true ↔ x ∈ T.menu s i) ∧
      ∀ j s i x, P.price j s i x = 0 ∨ ∃ q, i ∉ N.holds q ∧ (P.price j s i x : ℝ) ≤
        T.share d (fun s a => worstNext C (fun s' => T.worstHeld C (e j) d N s' q) s a) s i x +
          η := by
  have h1 : ∀ j s i x, ∃ r : ℚ, 0 ≤ r ∧ (∀ q, i ∉ N.holds q →
      T.share d (fun s a => worstNext C (fun s' => T.worstHeld C (e j) d N s' q) s a) s i x ≤ r) ∧
      (r = 0 ∨ ∃ q, i ∉ N.holds q ∧ (r : ℝ) ≤
        T.share d (fun s a => worstNext C (fun s' => T.worstHeld C (e j) d N s' q) s a) s i x +
          η) := fun j s i x => by
    rcases (univ.filter fun q => i ∉ N.holds q).eq_empty_or_nonempty with h | h
    · refine ⟨0, le_rfl, fun q hq => ?_, Or.inl rfl⟩
      have h2 : q ∈ univ.filter fun q => i ∉ N.holds q := Finset.mem_filter.2 ⟨mem_univ q, hq⟩
      rw [h] at h2
      exact absurd h2 (by simp)
    · obtain ⟨q, hq, hq'⟩ := Finset.exists_max_image _ (fun q =>
        T.share d (fun s a => worstNext C (fun s' => T.worstHeld C (e j) d N s' q) s a) s i x) h
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn (lt_add_of_pos_right
        (T.share d (fun s a => worstNext C (fun s' => T.worstHeld C (e j) d N s' q) s a) s i x) hη)
      refine ⟨r, ?_, fun q' h3 => ?_, Or.inr ⟨q, (Finset.mem_filter.1 hq).2, hr'.le⟩⟩
      · exact_mod_cast (share_nonneg s i x).trans hr.le
      · exact (hq' q' (Finset.mem_filter.2 ⟨mem_univ q', h3⟩)).trans hr.le
  choose r hr hr' hr'' using h1
  refine ⟨⟨d, fun s i x => decide (x ∈ T.menu s i), fun j s i x => if x = d s i then 0 else
    r j s i x⟩, ⟨rfl, fun j s i => ite_eq_left rfl, fun j s i x => ?_,
    fun s i x _ h => by simpa using h, fun j q s i x hi hs _ => ?_⟩, fun s i x => by simp,
    fun j s i x => ?_⟩
  · show 0 ≤ if x = d s i then 0 else r j s i x
    split_ifs
    · exact le_rfl
    · exact hr j s i x
  · show _ ≤ (((if x = d s i then 0 else r j s i x : ℚ)) : ℝ)
    split_ifs with h
    · rw [h, share_own hT hs]
      simp
    · exact hr' j s i x q hi
  · show (if x = d s i then 0 else r j s i x) = 0 ∨ ∃ q, i ∉ N.holds q ∧
      (((if x = d s i then 0 else r j s i x : ℚ)) : ℝ) ≤ _
    split_ifs with h
    · exact Or.inl rfl
    · exact hr'' j s i x

/-! ### The table does not exaggerate -/

/-- In each step there is a worst way to go on.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `St`: as in `worstHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `N`, `hT`, `hC`, `hd`, `e`, `s`, `q`: as in `worstHeld_eq`

The result says that there is a next move of the attacker, something that the robots do that are
held then, and a candidate, for which the mean of the table stays the same. -/
theorem exists_worst_way (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ) (s : Sit ι St)
    (q : Q) : ∃ (q' : Q) (a : Rb → Act) (k : κ), q' ∈ N.next q ∧
      (T.hier.Moves s → a ∈ T.hier.base.menuAt s) ∧
      Meas.expect ((C k).nextLaw s ((N.holds q').piecewise a (d s)))
        (fun s' => T.worstHeld C e d N s' q') = T.worstHeld C e d N s q := by
  classical
  cases hs : T.hier.ended s with
  | true =>
    obtain ⟨k₀⟩ := ‹Nonempty κ›
    obtain ⟨q', hq⟩ := N.goes q
    refine ⟨q', d s, k₀, hq, hd s, ?_⟩
    rw [OpenHier.nextLaw_ended ((hC.ended k₀ s).trans hs), Meas.expect_pure,
      worstHeld_ended hT hC hd e hs, worstHeld_ended hT hC hd e hs]
  | false =>
    have h1 := worstHeld_eq (N := N) hT hC hd e s q
    rw [hs] at h1
    simp only [Bool.false_eq_true, ite_false] at h1
    obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup'
      ((N.goes q).product (Finset.insert_nonempty (d s) _)) fun x =>
        worstNext C (fun s' => T.worstHeld C e d N s' x.1) s ((N.holds x.1).piecewise x.2 (d s))
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := κ)) fun k =>
      Meas.expect ((C k).nextLaw s ((N.holds x.1).piecewise x.2 (d s)))
        fun s' => T.worstHeld C e d N s' x.1
    have h2 := Finset.mem_product.1 hx
    refine ⟨x.1, x.2, k, h2.1, fun h3 => ?_, ?_⟩
    · rcases Finset.mem_insert.1 h2.2 with h4 | h4
      · rw [h4]
        exact hd s h3
      · exact h4
    · exact (h1.trans (hx'.trans hk)).symm

/-- **The table does not exaggerate.** There is an attacker who moves in this way, and a world that
always follows one of the candidates, such that the table stays the same on average for ever. All
robots that are not held keep to the arrangement. So at the end of the play the harm is exactly as
likely as the table says at the start.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `J`, `St`: as in `CoversHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `[Fintype J]`: finitely many limits
* `T`, `C`, `d`, `N`, `e`, `P`, `hP`, `hT`, `hC`, `hd`: as in `CoversHeld.step`
* `j`: the limit

The result says that there are choices for each situation and each way in which things can stand for
the attacker: the next move of the attacker, what the robots do that are held then, and which
candidate the world follows; they are possible; and after any number of turns the mean of the table
is what it was at the start. -/
theorem held_attained (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (hP : T.CoversHeld C d N e P)
    (j : J) : ∃ (q' : Sit ι St → Q → Q) (a : Sit ι St → Q → Rb → Act) (k : Sit ι St → Q → κ),
      (∀ s q, q' s q ∈ N.next q ∧ (T.hier.Moves s → a s q ∈ T.hier.base.menuAt s)) ∧
      ∀ (n : ℕ) (m : Rb → J → ℚ) (s : Sit ι St) (x : Q × κ),
        Meas.expect ((P.seized (fun x => N.holds x.1)
          (fun x _ s => Meas.pure ((q' s x.1, k s x.1),
            (N.holds (q' s x.1)).piecewise (a s x.1) (d s)))
          (fun x s b => Meas.map (fun s' => (x, s')) ((C x.2).nextLaw s b))).play n (x, m) s)
            (fun z => T.worstHeld C (e j) d N z.2 z.1.1.1) = T.worstHeld C (e j) d N s x.1 := by
  choose q' a k h1 h2 h3 using fun s q => exists_worst_way (N := N) hT hC hd (e j) s q
  refine ⟨q', a, k, fun s q => ⟨h1 s q, h2 s q⟩, fun n => ?_⟩
  induction n with
  | zero => exact fun m s x => by simp [Fleet.play]
  | succ n ih =>
    intro m s x
    have h4 : (P.checkBut s (N.holds (q' s x.1)) m
        ((N.holds (q' s x.1)).piecewise (a s x.1) (d s))).1 =
          (N.holds (q' s x.1)).piecewise (a s x.1) (d s) := funext fun i => by
      by_cases hi : i ∈ N.holds (q' s x.1)
      · simp only [Prices.checkBut, hi, ite_true]
      · simp only [Prices.checkBut, hi, ite_false, Prices.check,
          Finset.piecewise_eq_of_notMem _ _ _ hi, hP.plan]
        split_ifs <;> rfl
    rw [Fleet.play_succ]
    show Meas.expect (Meas.map _ (Meas.pure _)) _ = _
    rw [Meas.expect_map, Meas.expect_pure]
    show Meas.expect (Meas.map _ (Meas.map _ _)) _ = _
    rw [Meas.expect_map, Meas.expect_map]
    refine (Meas.expect_congr fun s' _ => ih _ s' (q' s x.1, k s x.1)).trans ?_
    show Meas.expect ((C (k s x.1)).nextLaw s
      (P.checkBut s (N.holds (q' s x.1)) m
        ((N.holds (q' s x.1)).piecewise (a s x.1) (d s))).1) _ = _
    rw [h4]
    exact h3 s x.1

/-! ### How much more an attacker can do who moves -/

/-- **Who can imitate another attacker can do at least as much harm.** Let each way in which things
can stand for the first attacker be related to ways for the second one. Whatever the first one does
next, the second one can go on in a related way and let the robots do something with the same
consequences.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `St`: as in `worstHeld` (implicit)
* `Q'`, `N'`: how things can stand for the second attacker, and what it can do (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `N`, `hT`, `hC`, `hd`, `e`, `s`: as in `worstHeld_eq`; `N` is the first attacker
* `rel`: which ways are related
* `h`: the second attacker can imitate the first one
* `q`, `q'`, `hq`: how things stand for the two attackers; these ways are related (`q`, `q'`
  implicit)

The result is an inequality. -/
theorem worstHeld_le_of_imitates {N' : Attacker Rb Q'} (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ)
    (rel : Q → Q' → Prop)
    (h : ∀ s q q', rel q q' → ∀ q₁ ∈ N.next q, ∀ a, (T.hier.Moves s → a ∈ T.hier.base.menuAt s) →
      ∃ q₂ ∈ N'.next q', rel q₁ q₂ ∧ ∃ b, (T.hier.Moves s → b ∈ T.hier.base.menuAt s) ∧
        ∀ k, (C k).nextLaw s ((N.holds q₁).piecewise a (d s)) =
          (C k).nextLaw s ((N'.holds q₂).piecewise b (d s)))
    (s : Sit ι St) {q : Q} {q' : Q'} (hq : rel q q') :
    T.worstHeld C e d N s q ≤ T.worstHeld C e d N' s q' := by
  induction hk : T.hier.base.rank s using Nat.strong_induction_on generalizing s q q' with
  | _ r ih =>
    cases h1 : T.hier.ended s with
    | true => rw [worstHeld_ended hT hC hd e h1, worstHeld_ended hT hC hd e h1]
    | false =>
      obtain ⟨q₁, a, k, h2, h3, h4⟩ := exists_worst_way (N := N) hT hC hd e s q
      obtain ⟨q₂, h5, h6, b, h7, h8⟩ := h s q q' hq q₁ h2 a h3
      have h9 : T.hier.Moves s → (N.holds q₁).piecewise a (d s) ∈ T.hier.base.menuAt s :=
        fun h => piecewise_mem hT h _ (h3 h) (hd s h)
      rw [← h4]
      refine (Meas.expect_mono (hC.isProb k h9).1 (g := fun s' => T.worstHeld C e d N' s' q₂)
        fun s' hs' => ih _ (hk ▸ hC.lower k h1 h9 s' hs') s' h6 rfl).trans ?_
      rw [h8]
      exact (OpenHier.le_worstNext _ s _ k).trans (worstHeld_act hT hC hd e h5 h7)

/-- **What counts is which robots are ever held, not how many at the same time.** Let `ever q` be
the robots that have been held so far, if things stand as `q` says. If these are always one of the
sets, the attacker who moves can do at most what somebody can do who takes over such a set for good.
So to win robots back never makes things worse.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `St`: as in `worstHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `N`, `hT`, `hC`, `hd`, `e`, `s`, `q`: as in `worstHeld_eq`
* `sets`: the sets of robots that may ever be held (implicit)
* `ever`, `h`: who has been held so far; it includes who is held now, it never gets smaller, and it
  is one of the sets (`ever` implicit)

The result is an inequality. -/
theorem worstHeld_le_ever {sets : Finset (Finset Rb)} {ever : Q → Finset Rb} (hT : T.Ok)
    (hC : T.hier.Candidates C) (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (e : Sit ι St → ℝ)
    (h : ∀ q, ∀ q' ∈ N.next q, N.holds q' ⊆ ever q' ∧ ever q ⊆ ever q' ∧ ever q' ∈ sets)
    (s : Sit ι St) (q : Q) : T.worstHeld C e d N s q ≤ T.worstSeized C e d sets s (ever q) := by
  rw [← worstHeld_once]
  refine worstHeld_le_of_imitates hT hC hd e (fun q G => G = ever q)
    (fun s q G hG q₁ h1 a ha => ?_) s rfl
  obtain ⟨h2, h3, h4⟩ := h q q₁ h1
  refine ⟨ever q₁, Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h4, hG ▸ h3⟩), rfl,
    (N.holds q₁).piecewise a (d s), fun hs => piecewise_mem hT hs _ (ha hs) (hd s hs), fun k => ?_⟩
  congr 1
  funext i
  show _ = (ever q₁).piecewise ((N.holds q₁).piecewise a (d s)) (d s) i
  by_cases hi : i ∈ ever q₁
  · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hi,
      Finset.piecewise_eq_of_notMem _ _ _ fun h => hi (h2 h)]

/-- **Who moves at will can do at least as much** as who takes over robots for good.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: as in `worstHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `hT`, `hC`, `hd`, `e`, `s`: as in `worstHeld_eq`
* `sets`, `h`: the sets of robots that may be held at the same time; there is one (`sets` implicit)
* `G`, `hG`: one of these sets, for the attacker who never gives a robot back (`G` implicit)
* `G'`: the robots that are held by the attacker who moves at will; it does not matter who they are

The result is an inequality. -/
theorem worstSeized_le_free {sets : Finset (Finset Rb)} (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ)
    (h : sets.Nonempty) (s : Sit ι St) {G : Finset Rb} (hG : G ∈ sets) (G' : Finset Rb) :
    T.worstSeized C e d sets s G ≤ T.worstHeld C e d (Attacker.free sets h) s G' := by
  rw [← worstHeld_once]
  refine worstHeld_le_of_imitates hT hC hd e (fun G _ => G ∈ sets)
    (fun s G G' hG q₁ h1 a ha => ?_) s hG
  have h2 : q₁ ∈ sets := by
    rcases Finset.mem_insert.1 h1 with rfl | h3
    · exact hG
    · exact (Finset.mem_filter.1 h3).1
  exact ⟨q₁, h2, h2, a, ha, fun k => rfl⟩

/-- **Who can always get hold of the robots whose actions matter can do all that the whole set could
do.** Let all robots that are ever held belong to the set `F`. In each situation the attacker can go
on in such a way that, of all robots in `F`, only the actions of those that are held then can make a
difference. Then the number is the one for somebody who takes over the whole set `F` on the first
day.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `Q`, `St`: as in `worstHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `N`, `hT`, `hC`, `hd`, `e`, `s`, `q`: as in `worstHeld_eq`
* `F`, `hF`: the set; all robots that are ever held belong to it (`F` implicit)
* `hturn`: the attacker can get hold of all robots in `F` whose actions matter at this moment

The result is an equation. -/
theorem worstHeld_eq_of_turns {F : Finset Rb} (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ)
    (hF : ∀ q, ∀ q' ∈ N.next q, N.holds q' ⊆ F)
    (hturn : ∀ s, T.hier.Moves s → ∀ q, ∃ q' ∈ N.next q, ∀ a ∈ T.hier.base.menuAt s, ∀ k,
      (C k).nextLaw s (F.piecewise a (d s)) = (C k).nextLaw s ((N.holds q').piecewise a (d s)))
    (s : Sit ι St) (q : Q) : T.worstHeld C e d N s q = T.worstSeized C e d {F} s F := by
  refine le_antisymm (worstHeld_le_ever (ever := fun _ => F) hT hC hd e (fun q q' h =>
    ⟨hF q q' h, Finset.Subset.refl F, Finset.mem_singleton_self F⟩) s q) ?_
  rw [← worstHeld_once]
  refine worstHeld_le_of_imitates hT hC hd e (fun G _ => G = F)
    (fun s G q hG G' h1 a ha => ?_) s rfl
  have h2 : G' = F := by
    rcases Finset.mem_insert.1 h1 with h3 | h3
    · exact h3.trans hG
    · exact Finset.mem_singleton.1 (Finset.mem_filter.1 h3).1
  subst h2
  by_cases hs : T.hier.Moves s
  · obtain ⟨q', h3, h4⟩ := hturn s hs q
    exact ⟨q', h3, rfl, a, ha, h4 a (ha hs)⟩
  · obtain ⟨q', h3⟩ := N.goes q
    exact ⟨q', h3, rfl, a, ha, fun k => hC.nextLaw_still hs k _ _⟩

/-- **If the robots act one after the other, it does not help that only one of them can be held at a
time.** In each situation only the action of one robot matters. Somebody who holds at most one robot
at each moment, and moves at will, can then do all that could be done with the whole fleet.

* `H`, `A`, `Rb`, `Act`, `B`, `Γ`, `Θ`, `ι`, `κ`, `St`: as in `worstHeld` (implicit)
* `[Fintype Rb]`, `[DecidableEq Rb]`, `[Fintype κ]`, `[Nonempty κ]`: as in `worstHeld`
* `T`, `C`, `d`, `hT`, `hC`, `hd`, `e`, `s`: as in `worstHeld_eq`
* `hone`: what follows in a situation depends on what one robot does
* `h`: there is a set with at most one robot
* `G`: who is held at the start

The result is an equation. -/
theorem worstHeld_one_at_a_time (hT : T.Ok) (hC : T.hier.Candidates C)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (e : Sit ι St → ℝ)
    (hone : ∀ s, T.hier.Moves s → ∃ i, ∀ a b : Rb → Act, a i = b i → ∀ k,
      (C k).nextLaw s a = (C k).nextLaw s b)
    (h : (univ.filter fun G : Finset Rb => G.card ≤ 1).Nonempty) (s : Sit ι St) (G : Finset Rb) :
    T.worstHeld C e d (Attacker.free (univ.filter fun G : Finset Rb => G.card ≤ 1) h) s G =
      T.worstSeized C e d {univ} s univ := by
  refine worstHeld_eq_of_turns hT hC hd e (fun _ _ _ => Finset.subset_univ _)
    (fun s hs _ => ?_) s G
  obtain ⟨i, hi⟩ := hone s hs
  refine ⟨{i}, Finset.mem_filter.2 ⟨mem_univ _, by simp⟩, fun a _ k => hi _ _ ?_ k⟩
  show (univ : Finset Rb).piecewise a (d s) i = ({i} : Finset Rb).piecewise a (d s) i
  rw [Finset.piecewise_eq_of_mem _ _ _ (mem_univ i),
    Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_singleton_self i)]

end Team

end SafeAgents
