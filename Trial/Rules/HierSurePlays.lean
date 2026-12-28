import Trial.Rules.HierAccountDegree
import Trial.Rules.HierLottery

/-!
# Accounts of lotteries: promises for every single play

An account of lotteries that charges the mean of what the actions cost promises something on
average. Here the account charges the dearest action that can come out. Then what is promised holds
in every single play.

* `OpenHier.dearest`: the cost of the dearest action that can come out of a lottery.
  `dearest_costs`: such costs are sound, so that a robot can plan them (`OpenHier.exists_plans`).
* `OpenHier.beyond`: by how much an action costs more than the one of the default plan.
* **`KeepsLot.sum_le`**: in every single play the costs of the actions that are taken add up to at
  most the costs of the plan's actions in the same situations, plus what was in the account.
* **`KeepsLot.degree_le`**: so the robot's degree of responsibility (four readings of the
  `Responsibility` library) is in every single play at most the one that is due to the plan, plus
  what was in the account, whatever people do.
* `exists_safe_plan`: there is always a plan to which nothing is due by the reading for the worst
  case.
* `KeepsLot.play_le_plan`: with an account for the worst people, the chance of the outcome is at
  most the one under the plan with the worst people, plus what was in the account, whatever people
  do.
-/

namespace SafeAgents

open Hierarchy Constrained Finset Responsibility

open HierProposal (meanAct)

variable {H A Ar C ι J M : Type} {St : ι → Type}

namespace Constrained

variable {t : Finset A} {y p : A → ℝ}

open Classical in
/-- The cost of the dearest action that a lottery on a menu can choose, and 0 if none costs
anything.

* `A`: the actions (implicit)
* `t`: the menu
* `y`: what each action costs
* `p`: the lottery

The result is a number. -/
noncomputable def dearestIn (t : Finset A) (y p : A → ℝ) : ℝ :=
  max 0 (lmax (fun a => if p a = 0 then 0 else y a) t.toList)

/-- An action that can come out costs at most as much as the dearest one, on any menu.

* `A`, `t`, `y`, `p`: as in `dearestIn` (implicit)
* `a`, `ha`, `hp`: an action of the menu that can come out

The result is an inequality. -/
theorem le_dearestIn {a : A} (ha : a ∈ t) (hp : p a ≠ 0) : y a ≤ dearestIn t y p := by
  classical
  have h1 := le_lmax (fun a => if p a = 0 then 0 else y a) (Finset.mem_toList.2 ha)
  rw [ite_eq_right hp] at h1
  exact h1.trans (le_max_right _ _)

/-- On any menu the dearest action costs at most `c` if and only if this holds for each action that
can come out.

* `A`, `t`, `y`, `p`: as in `dearestIn` (implicit)
* `hne`: the menu is not empty
* `c`, `hc`: a bound that is not negative

The result is an equivalence. -/
theorem dearestIn_le_iff (hne : t.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    dearestIn t y p ≤ c ↔ ∀ a ∈ t, p a ≠ 0 → y a ≤ c := by
  classical
  refine ⟨fun h a ha hp => (le_dearestIn ha hp).trans h, fun h => max_le hc
    (lmax_le _ hne.toList_ne_nil fun a ha => ?_)⟩
  show (if p a = 0 then 0 else y a) ≤ c
  split_ifs with h1
  · exact hc
  · exact h a (Finset.mem_toList.1 ha) h1

/-- On any menu the lotteries whose dearest action costs at most `c` form a closed set.

* `A`, `t`, `y`: as in `dearestIn` (implicit)
* `hne`: the menu is not empty
* `c`, `hc`: a bound that is not negative

The result is that the set is closed. -/
theorem dearestIn_closed (hne : t.Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    IsClosed {p | p ∈ lawsOn t.toList ∧ dearestIn t y p ≤ c} := by
  have e : {p | p ∈ lawsOn t.toList ∧ dearestIn t y p ≤ c} =
      lawsOn t.toList ∩ ⋂ a ∈ {a | a ∈ t ∧ ¬ y a ≤ c}, {p : A → ℝ | p a = 0} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, dearestIn_le_iff hne hc,
      and_imp]
    exact and_congr_right fun _ => ⟨fun h a ha h1 => by_contra fun h2 => h1 (h a ha h2),
      fun h a ha h1 => by_contra fun h2 => h1 (h a ha h2)⟩
  rw [e]
  exact (isCompact_lawsOn _).isClosed.inter (isClosed_biInter fun a _ =>
    isClosed_eq (continuous_apply a) continuous_const)

end Constrained

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-- **The cost of the dearest action that can come out of a lottery**, and 0 if none costs anything.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data
* `y`: what an action costs in a situation
* `s`: the situation
* `p`: the lottery

The result is a number. -/
noncomputable def dearest (y : Sit ι St → Ar → ℝ) (s : Sit ι St) (p : Ar → ℝ) : ℝ :=
  dearestIn (N.base.menuAt s) (y s) p

/-- **By how much an action costs more than the one of the default plan.**

* `Ar`: the robot's actions (implicit)
* `ι`: the names of the models (implicit)
* `St`: the states of each model (implicit)
* `y`: what an action costs in a situation
* `d`: the default plan
* `s`: the situation
* `a`: the action

The result is a number. -/
noncomputable def beyond (y : Sit ι St → Ar → ℝ) (d : Sit ι St → Ar) (s : Sit ι St) (a : Ar) : ℝ :=
  max 0 (y s a - y s (d s))

variable {N} {y : Sit ι St → Ar → ℝ} {d : Sit ι St → Ar} {s : Sit ι St} {p : Ar → ℝ}

/-- An action that can come out costs at most as much as the dearest one.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `y`, `s`, `p`: as in `dearest`
* `a`, `ha`, `hp`: an action of the menu that can come out

The result is an inequality. -/
theorem le_dearest {a : Ar} (ha : a ∈ N.base.menuAt s) (hp : p a ≠ 0) : y s a ≤ N.dearest y s p :=
  le_dearestIn ha hp

/-- The dearest action costs at most `c` if and only if this holds for each action that can come
out.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `y`, `s`, `p`: as in `dearest`
* `hne`: the menu is not empty
* `c`, `hc`: a bound that is not negative

The result is an equivalence. -/
theorem dearest_le_iff (hne : (N.base.menuAt s).Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    N.dearest y s p ≤ c ↔ ∀ a ∈ N.base.menuAt s, p a ≠ 0 → y s a ≤ c :=
  dearestIn_le_iff hne hc

/-- The lotteries whose dearest action costs at most `c` form a closed set.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data (implicit)
* `y`: what an action costs in a situation (implicit)
* `s`: the situation (implicit)
* `hne`: the menu is not empty
* `c`, `hc`: a bound that is not negative

The result is that the set is closed. -/
theorem dearest_closed (hne : (N.base.menuAt s).Nonempty) {c : ℝ} (hc : 0 ≤ c) :
    IsClosed {p | p ∈ lawsOn (N.base.menuAt s).toList ∧ N.dearest y s p ≤ c} :=
  dearestIn_closed hne hc

/-- A lottery that takes the action of the plan for sure costs nothing if that action does.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `y`, `s`, `hne`: as in `dearest_closed`
* `d`: the default plan (implicit)
* `h`: the action of the plan costs nothing

The result is an equation. -/
theorem dearest_plan (hne : (N.base.menuAt s).Nonempty) (h : y s (d s) ≤ 0) :
    N.dearest y s (keepTo d s) = 0 := by
  classical
  refine le_antisymm ((dearest_le_iff hne le_rfl).2 fun a _ ha => ?_) (le_max_left _ _)
  have h1 : a = d s := by
    by_contra h2
    exact ha (by simp [keepTo, h2])
  rw [h1]
  exact h

/-- **Such costs are sound.**

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data (implicit)
* `d`: the default plan (implicit)
* `hN`: the hierarchy is lawful
* `y`, `hy`: what an action costs in each account; the action of the plan costs nothing

The result says that the costs are sound. -/
theorem dearest_costs (hN : N.Ok) {y : J → Sit ι St → Ar → ℝ}
    (hy : ∀ j s, N.Moves s → y j s (d s) ≤ 0) : N.LotCosts d fun j => N.dearest (y j) where
  closed _ s hs _ hc := dearest_closed (hN.menu s hs.1 hs.2) hc
  nonneg _ _ _ _ _ := le_max_left _ _
  plan j s hs := dearest_plan (hN.menu s hs.1 hs.2) (hy j s hs)

/-- The action of the plan costs nothing beyond the plan.

* `Ar`, `ι`, `St`, `d`, `y`, `s`: as in `beyond`

The result is an inequality. -/
theorem beyond_plan (y : Sit ι St → Ar → ℝ) (s : Sit ι St) : beyond y d s (d s) ≤ 0 :=
  max_le le_rfl (sub_self _).le

/-- The mean of what the actions of a lottery cost is at most the cost of the dearest one.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `y`, `s`, `p`: as in `dearest`
* `hp`: a lottery on the menu

The result is an inequality. -/
theorem mean_le_dearest (hp : p ∈ lawsOn (N.base.menuAt s).toList) :
    meanAct (N.base.menuAt s) p (y s) ≤ N.dearest y s p := by
  have h1 : meanAct (N.base.menuAt s) p (y s) ≤ meanAct (N.base.menuAt s) p fun _ =>
    N.dearest y s p :=
    Finset.sum_le_sum fun a ha => by
      by_cases h : p a = 0
      · rw [h, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (le_dearest ha h) (hp.1 a)
  rwa [meanAct_const hp] at h1

/-! ### What is promised for every single play -/

variable {up : M → Sit ι St → M} {q : M → Sit ι St → Ar → ℝ} {I : M → Prop} {left : M → ℝ}

/-- **The robot can choose these actions in these situations**, one after the other, if its memory
is `m` at the start.

* `Ar`, `ι`, `M`, `St`: the robot's actions, the names of the models, what the memory can hold, the
  states of each model (implicit)
* `up`: how the memory changes after a situation
* `q`: the robot's behaviour, for each content of its memory

The result is a proposition. -/
def CanDraw (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) : M → List (Sit ι St × Ar) → Prop
  | _, [] => True
  | m, c :: l => q m c.1 c.2 ≠ 0 ∧ CanDraw up q (up m c.1) l

/-- **In every single play the costs add up to at most what the plan's actions cost there plus what
was in the account.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `y`: what an action costs in a situation (implicit)
* `d`: the default plan (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `I`: which contents of the memory are admissible (implicit)
* `left`, `h`: what is left in the account; it charges the dearest action that can come out, beyond
  the plan
* `l`: the choices of a play, one after the other: the situation and the action
* `m`: the memory

The result is a bound that does not contain the number of choices. -/
theorem KeepsLot.sum_le (h : N.KeepsLot up q I (N.dearest (beyond y d)) left) :
    ∀ (l : List (Sit ι St × Ar)) (m : M), I m → (∀ c ∈ l, N.Moves c.1 ∧ c.2 ∈ N.base.menuAt c.1) →
      CanDraw up q m l → (l.map fun c => y c.1 c.2).sum ≤ (l.map fun c => y c.1 (d c.1)).sum +
          left m
  | [], m, hm, _, _ => by
    simpa using h.nonneg m hm
  | c :: l, m, hm, hl, hc => by
    have h1 := hl c List.mem_cons_self
    have h2 : beyond y d c.1 c.2 ≤ N.dearest (beyond y d) c.1 (q m c.1) := le_dearest h1.2 hc.1
    have h3 : y c.1 c.2 - y c.1 (d c.1) ≤ beyond y d c.1 c.2 := le_max_right _ _
    have h4 := h.pays m c.1 hm h1.1
    have h5 := h.sum_le l _ (h.stays m c.1 hm h1.1)
        (fun c' h' => hl c' (List.mem_cons_of_mem _ h')) hc.2
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    linarith

/-- **With an account for the worst people**, the chance of the outcome is at most the one under the
plan with the worst people, plus what was in the account, whatever people do.

* `H`, `A`, `Ar`, `C`, `ι`, `M`, `St`: the players, their actions, the robot's actions, what people
  can do in one move, the names of the models, what the memory can hold, the states of each model
  (implicit)
* `N`: the data (implicit)
* `d`: the default plan (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `I`: which contents of the memory are admissible (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `ν`, `hν`: what people really do, for all that has happened; it is among what they may do
* `e`: the outcome, a number at the end of the play (implicit)
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `hR`: the laws of what people may do are probabilities, and lead on
* `h`: the account charges the mean of what the worst people could make of each action
* `m`, `hm`: the memory; it is admissible
* `s`: the situation

The result is a bound that does not contain the number of choices. -/
theorem KeepsLot.play_le_plan {R : Reactions ι St Ar C} {ν : HierPeople ι St Ar C}
    {e : Sit ι St → ℝ}
    (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν)
    (h : N.KeepsLot up q I (fun s p => meanAct (N.base.menuAt s) p (N.planRise R e d s)) left)
    (m : M) (hm : I m) (s : Sit ι St) :
    N.playPast R ν (fun past => q (memory (fun m s _ => up m s) m past)) e s [] ≤
      N.planWorst R e d s + left m :=
  h.keepsAccount.play_le_plan hN hS hR hν m hm s

/-- **There is always a plan that never raises what the worst people can bring about.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, their actions, the robot's actions, what people can
  do in one move, the names of the models, the states of each model (implicit)
* `N`: the data (implicit)
* `[Nonempty Ar]`: the robot has an action
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `hN`: the hierarchy is lawful
* `hR`: the laws of what people may do are probabilities, and lead on
* `e`: the outcome, a number at the end of the play

The result is the existence of such a plan. -/
theorem exists_safe_plan [Nonempty Ar] {R : Reactions ι St Ar C} (hN : N.Ok) (hR : R.Ok N)
    (e : Sit ι St → ℝ) : ∃ d : Sit ι St → Ar, (∀ s, N.Moves s → d s ∈ N.base.menuAt s) ∧
      ∀ s, N.Moves s → N.worstRise R e s (d s) = 0 := by
  have h : ∀ s, ∃ a, N.Moves s → a ∈ N.base.menuAt s ∧ N.worstRise R e s a = 0 := fun s => by
    by_cases hs : N.Moves s
    · obtain ⟨a, ha, h⟩ := (worstRise_nonneg (e := e) hN hR hs).2
      exact ⟨a, fun _ => ⟨ha, h⟩⟩
    · exact ⟨Classical.arbitrary Ar, fun h => absurd h hs⟩
  choose d hd using h
  exact ⟨d, fun s hs => (hd s hs).1, fun s hs => (hd s hs).2⟩

variable [DecidableEq (Sit ι St)] {L : Type} [DecidableEq L] {F : Finset (Sit ι St)}
  {harmful : Sit ι St → Bool} {R : Reactions ι St Ar C}
  {ag : OwnerMap ((N.rounds R F harmful).peopleSig fun x => N.roundMay R.may x.1) L}
  {G : Responsibility.Group L} {IM : InfoModel L
    ((N.rounds R F harmful).peopleSig fun x => N.roundMay R.may x.1) {s // s ∈ F} ℝ}

/-- **The robot's degree of responsibility in every single play** is at most the sum of what is due
to the plan's actions in the situations of the play, plus what was in the account, whatever people
do. For the four readings of the `Responsibility` library, one after the other. If the plan never
raises the risk, the first part is 0.

* `H`, `A`, `Ar`, `C`, `ι`, `M`, `St`: the players, their actions, the robot's actions, what people
  can do in one move, the names of the models, what the memory can hold, the states of each model
  (implicit)
* `N`: the data (implicit)
* `y`: what an action costs (implicit)
* `d`: the default plan (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `I`: which contents of the memory are admissible (implicit)
* `left`: what is left in the account, for each content of the memory (implicit)
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `L`, `ag`: the names of those who act, and who takes which choice (implicit)
* `[DecidableEq L]`: two of those who act can be told apart
* `F`, `hF`: finitely many situations that contain all that can follow
* `harmful`: the outcome, a set of situations at the end (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `G`, `hG`, `hP`: the group whose degree is measured: the robot belongs to it, the people do not
* `IM`, `hIM`: what those who act know; they can tell the situations apart
* `h`: the account charges the dearest action that can come out, beyond the plan
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `hR`: the laws of what people may do are probabilities, and lead on
* `n`, `hn`: a bound on the number of steps to come
* `x`: the situation at the start (implicit)
* `p`: a play to its end
* `m`, `hm`: the memory; it is admissible
* `hc`: the robot can choose the actions of this play

The result is four bounds, one for each reading. -/
theorem KeepsLot.degree_le (h : N.KeepsLot up q I (N.dearest (beyond y d)) left) (hN : N.Ok)
    (hS : N.Sound) (hR : R.Ok N) (hF : N.Closed R F) (hG : ∀ x, ag (.inl x) ∈ G)
    (hP : ∀ x, ag (.inr x) ∉ G) (hIM : KeepsLabels IM) {n : ℕ} {x : {s // s ∈ F}}
    (hn : N.base.rank x.1 ≤ n) (p : Path (N.playTree R F harmful n x)) {m : M} (hm : I m)
    (hc : CanDraw up q m (N.choicesTo R F harmful p)) :
    (y = N.helpRise R (atHarm harmful) →
      Rb_lbods ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p ≤
        ((N.choicesTo R F harmful p).map fun c => y c.1 (d c.1)).sum + left m) ∧
    (y = N.worstRise R (atHarm harmful) →
      Rb_quwods IM ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p ≤
        ((N.choicesTo R F harmful p).map fun c => y c.1 (d c.1)).sum + left m) ∧
    (y = N.riskRise R (atHarm harmful) →
      Rb_odquws IM ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p ≤
        ((N.choicesTo R F harmful p).map fun c => y c.1 (d c.1)).sum + left m) ∧
    (y = N.excessRise R (atHarm harmful) →
      Rb_odquwns IM ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p ≤
        ((N.choicesTo R F harmful p).map fun c => y c.1 (d c.1)).sum + left m) := by
  have h1 := h.sum_le _ m hm (fun c hc => choices_ok (c := c) hN hS hR hF hn p hc) hc
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
    refine le_trans (le_of_eq ?_) h1 <;> rw [e]
  · exact helped_degree hN hS hR hF hG hP hn p
  · exact worst_degree hN hS hR hF hG hP hIM hn p
  · exact risk_degree hN hS hR hF hG hP hIM hn p
  · exact negligence_degree hN hS hR hF hG hP hIM hn p

end OpenHier

end SafeAgents
