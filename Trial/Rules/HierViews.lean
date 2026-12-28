import SafeAgents.Rules.HierPlay
import Trial.Power.BirthsTimeViews
import Trial.Rules.HierBirths

/-!
# What a robot does about births and deaths under two more views

`HierBirths.lean` shows what the robot's soft rule does to a robot that can bring about a death or a
birth, if everybody counts (A), if those count who live there (B), or if those count who live now
(C). `Trial/Power/BirthsTimeViews.lean` has two more views on who counts. Here they are read on a
hierarchy of models. The third one, the actualist view, is in `HierActual.lean`.

* **Every way to count with a term for each player has exactly one behaviour** (`term_exactly_one`):
  the present lack is `(∑_h t(s,h,u,I_h(u)))^(η/ξ)`, where the term may read the situation `s` of
  the decision, the situation `u` where the lack is taken, and the power of `h` there.
* **Who will live whatever the robot does** (`surelyLives`): the least chance, over all behaviours
  of the robot, that a player lives at some time (`surelyLives_least`). In the necessitarian view a
  player counts with this chance (`sureTerm`). It is 1 exactly if the player lives at some time for
  sure under every behaviour (`surelyLives_eq_one_iff`), which is what the mark `Must` of
  `BirthsTimeViews.lean` says. Beyond that it covers births that depend on chance: who is born with
  the chance `c` whatever the robot does counts with the weight `c`.
* `lives_eq_one_iff`: a soft rule gives each action some probability. So who lives for sure under
  such a behaviour lives whatever the robot does.

**One choice** (`choice`). The robot chooses once between two courses of events, in which some
persons may live or not, with more or less power, and everybody else has the same power in both. For
all parameters:

| who counts | a death | a birth | born in any case | the one or the other is born |
|---|---|---|---|---|
| everybody (A), who lives there (B) | `HierBirths` | `HierBirths` | more power | more power |
| who lives now (C) | `HierBirths` | `HierBirths` | no difference | no difference |
| the asymmetry, level `b` | less likely | less likely below `b` | more power up to `b` | the same |
| necessitarian | less likely | no difference | more power | no difference |

"More power" says that the action is the more likely one after which the person who lives has more
power; "up to `b`": if the smaller power is below `b`. A birth into the power `b` or more makes no
difference for the asymmetry. The theorems are `older_fork`, `older_either`, `asym_fork`,
`asym_either`, `sure_fork` and `sure_either`. The last column is the non-identity problem of Parfit
(1984): if it depends on the choice *who* will live, nobody is worse off for it. The necessitarian
view then sees no difference; the asymmetry makes none between the last two columns.

A critical level and the mean over those who live there compare in the last two columns as (B) does:
whenever equally many humans live after both actions, only the sum over those who live there matters
(`mean_same`, `level_same`, `there_fork`, `there_either`).
-/

namespace SafeAgents.OpenHier

open Constrained (lawsOn)
open Hierarchy (atEdge hand)
open HierProposal (meanAct)
open Births (PersonTerm asymTerm)
open Responsibility (lmin)
open WholeLow (lowOf)

variable {H A Ar ι : Type} {St : ι → Type}

/-- **The present lack of power, with a term for each player**: the terms are added up, and the sum
is raised to the power `η/ξ`. A term may read the situation `s` of the evaluation, the situation `u`
at which the lack is taken, and the player's power there.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy
* `t`: the term: for the situation of the evaluation, the player, the situation where the lack is
  taken and the power there
* `p`: what the robot does: probabilities on the menus
* `s`: the situation of the evaluation
* `u`: the situation where the lack is taken

The result is the lack, a number. -/
noncomputable def termLow [Fintype H] (N : OpenHier H A Ar ι St)
    (t : Sit ι St → H → Sit ι St → ℝ → ℝ) (p : Sit ι St → Ar → ℝ) (s u : Sit ι St) : ℝ :=
  (∑ h, t s h u (levelI N.par.ζ (N.V p h u))) ^ (N.par.η / N.par.ξ)

/-- What comes after an end of the play: the lack there, counted as in `termLow`, times the
discounted time that it lasts.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`, `N`, `t`, `s`, `u`: as in `termLow`
* `len`: the discounted time that the last situation lasts

The result is the lack, a number. -/
noncomputable def termEdge [Fintype H] (N : OpenHier H A Ar ι St)
    (t : Sit ι St → H → Sit ι St → ℝ → ℝ) (len : Sit ι St → ℝ) (s u : Sit ι St) : ℝ :=
  (∑ h, t s h u (levelI N.par.ζ (N.edgeV h u))) ^ (N.par.η / N.par.ξ) * len u

/-- **A way to count with a term for each player**, as data for the robot's soft rule (`Lack`).

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `[Fintype H]`: finitely many players
* `N`: the hierarchy
* `hN`: it is well formed: every play ends, and the robot can always act
* `t`: the term: for the situation of the evaluation, the player, the situation where the lack is
  taken and the power there
* `len`: the discounted time that the last situation lasts

The result is the way to count. -/
noncomputable def byTerm [Fintype H] (N : OpenHier H A Ar ι St) (hN : N.Ok)
    (t : Sit ι St → H → Sit ι St → ℝ → ℝ) (len : Sit ι St → ℝ) : N.Lack where
  low := N.termLow t
  edge := N.termEdge t len
  later p p' k hp s u hu := by
    unfold termLow
    simp only [V_congr hN _ hp u hu]

variable {N : OpenHier H A Ar ι St}

/-- **Exactly one behaviour of the robot follows the soft rule, whatever the terms are**, on every
hierarchy in which each play ends. The terms may change with the situation in which the robot
decides.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy (implicit)
* `[Fintype H]`: finitely many players
* `hN`: it is well formed: every play ends, and the robot can always act
* `t`: the term: for the situation of the evaluation, the player, the situation where the lack is
  taken and the power there
* `len`: the discounted time that the last situation lasts

The result is existence and uniqueness, for every situation in which the robot has a move. -/
theorem term_exactly_one [Fintype H] (hN : N.Ok) (t : Sit ι St → H → Sit ι St → ℝ → ℝ)
    (len : Sit ι St → ℝ) : ∃ p, (N.byTerm hN t len).Follows p ∧
      ∀ p', (N.byTerm hN t len).Follows p' → ∀ s, N.Moves s → p' s = p s :=
  (N.byTerm hN t len).exactly_one hN

/-- **The chance that a player lives at some time from the situation `s` on**, if the robot behaves
as given. Situations in which one model hands over to another one take no time and are not looked
at.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy
* `alive`: who lives in which situation
* `h`: the player

The result is the chance for each situation. -/
noncomputable def lives (N : OpenHier H A Ar ι St) (alive : H → Sit ι St → Bool) (h : H) :
    (Sit ι St → Ar → ℝ) → Sit ι St → ℝ :=
  N.back (fun s => if alive h s = true then 1 else 0) fun q s v =>
    if alive h s = true then 1 else meanAct (N.base.menuAt s) q (N.after v s)

/-- **The least chance that a player lives at some time from `s` on, whatever the robot does.** It
is computed from the ends backwards, at every move with the action that is worst for it.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy
* `alive`: who lives in which situation
* `h`: the player

The result is the chance for each situation. -/
noncomputable def surelyLives (N : OpenHier H A Ar ι St) (alive : H → Sit ι St → Bool) (h : H) :
    Sit ι St → ℝ :=
  N.back (fun s => if alive h s = true then 1 else 0) (fun _ s v =>
    if alive h s = true then 1 else lmin (N.after v s) (N.base.menuAt s).toList) fun _ _ => 0

/-- The chance at a move: 1 if the player lives already, otherwise the mean of the later chances
over the robot's actions.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy (implicit)
* `hN`: it is well formed: every play ends, and the robot can always act
* `alive`: who lives in which situation
* `h`: the player
* `p`: what the robot does: probabilities on the menus
* `s`, `hs`: the situation; the robot has a move there where this is needed

The result is the equation. -/
theorem lives_move (hN : N.Ok) (alive : H → Sit ι St → Bool) (h : H) (p : Sit ι St → Ar → ℝ)
    {s : Sit ι St} (hs : N.Moves s) : N.lives alive h p s =
      if alive h s = true then 1
      else meanAct (N.base.menuAt s) (p s) (N.after (N.lives alive h p) s) :=
  (back_move _ _ p hs).trans (ite_congr rfl (fun _ => rfl) fun _ =>
    Finset.sum_congr rfl fun a ha => congrArg (p s a * ·)
      (mean_congr (leads_move hN hs ha) fun _ _ h => ite_eq_left h))

/-- The least chance at a move: 1 if the player lives already, otherwise the least of the later
chances over the robot's actions.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `alive`, `h`, `s`, `hs`: as in `lives_move`

The result is the equation. -/
theorem surelyLives_move (hN : N.Ok) (alive : H → Sit ι St → Bool) (h : H) {s : Sit ι St}
    (hs : N.Moves s) : N.surelyLives alive h s = if alive h s = true then 1
      else lmin (N.after (N.surelyLives alive h) s) (N.base.menuAt s).toList :=
  (back_move _ _ _ hs).trans (ite_congr rfl (fun _ => rfl) fun _ =>
    Responsibility.lmin_congr _ fun _ ha =>
      mean_congr (leads_move hN hs (Finset.mem_toList.1 ha)) fun _ _ h => ite_eq_left h)

/-- The chance to live at some time lies between 0 and 1.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `alive`, `h`, `p`, `s`: as in `lives_move`
* `hS`: its numbers fit: weights are not negative, chances sum to 1
* `hp`: what the robot does: probabilities on the menus

The result is both inequalities. -/
theorem lives_mem (hN : N.Ok) (hS : N.Sound) (alive : H → Sit ι St → Bool) (h : H)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (s : Sit ι St) :
    0 ≤ N.lives alive h p s ∧ N.lives alive h p s ≤ 1 := by
  refine hier_induction hN (T := fun s => 0 ≤ N.lives alive h p s ∧ N.lives alive h p s ≤ 1)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · have h1 : N.lives alive h p s = Meas.expect μ (N.lives alive h p) := back_hand hN _ _ p hμ
    have hP := hS.handed s μ hμ
    rw [h1]
    refine ⟨Meas.expect_nonneg hP.1 fun s' hs' => (ih s' hs').1, ?_⟩
    refine (Meas.expect_mono hP.1 fun s' hs' => (ih s' hs').2).trans ?_
    rw [compound_expect_const, hP.2, mul_one]
  · have h1 : N.lives alive h p s = if alive h s = true then 1 else 0 := back_edge _ _ p hs he
    rw [h1]
    split_ifs <;> constructor <;> norm_num
  · rw [lives_move hN alive h p hs]
    split_ifs with ha
    · exact ⟨zero_le_one, le_rfl⟩
    · have h2 : ∀ a ∈ N.base.menuAt s, 0 ≤ N.after (N.lives alive h p) s a ∧
          N.after (N.lives alive h p) s a ≤ 1 := fun a ha => by
        constructor
        · rw [← after_const hS hs ha 0]
          exact after_mono hS hs ha fun ix up e m hm => by
            subst e
            exact (ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)).1
        · refine le_of_le_of_eq (after_mono hS hs ha fun ix up e m hm => ?_)
            (after_const hS hs ha 1)
          subst e
          exact (ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)).2
      constructor
      · rw [← meanAct_const (hp s hs) 0]
        exact meanAct_mono (hp s hs) fun a ha => (h2 a ha).1
      · exact (meanAct_mono (hp s hs) fun a ha => (h2 a ha).2).trans
          (meanAct_const (hp s hs) 1).le

/-- No behaviour of the robot leads to a smaller chance than the least one.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `alive`, `h`, `p`, `s`: as in `lives_move`
* `hS`: its numbers fit: weights are not negative, chances sum to 1
* `hp`: what the robot does: probabilities on the menus

The result is the inequality. -/
theorem surelyLives_le (hN : N.Ok) (hS : N.Sound) (alive : H → Sit ι St → Bool) (h : H)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p) (s : Sit ι St) :
    N.surelyLives alive h s ≤ N.lives alive h p s := by
  refine hier_induction hN (T := fun s => N.surelyLives alive h s ≤ N.lives alive h p s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · have h1 : N.lives alive h p s = Meas.expect μ (N.lives alive h p) := back_hand hN _ _ p hμ
    have h2 : N.surelyLives alive h s = Meas.expect μ (N.surelyLives alive h) :=
      back_hand hN _ _ _ hμ
    rw [h1, h2]
    exact Meas.expect_mono (hS.handed s μ hμ).1 ih
  · have h1 : N.lives alive h p s = if alive h s = true then 1 else 0 := back_edge _ _ p hs he
    have h2 : N.surelyLives alive h s = if alive h s = true then 1 else 0 := back_edge _ _ _ hs he
    rw [h1, h2]
  · rw [lives_move hN alive h p hs, surelyLives_move hN alive h hs]
    split_ifs with ha
    · exact le_rfl
    · refine (meanAct_const (hp s hs) _).symm.le.trans (meanAct_mono (hp s hs) fun a ha => ?_)
      refine (Responsibility.lmin_le _ (Finset.mem_toList.2 ha)).trans
        (after_mono hS hs ha fun ix up e m hm => ?_)
      subst e
      exact ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm)

/-- **`surelyLives` is the least chance over all behaviours of the robot**, and one behaviour
attains it.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy (implicit)
* `hN`: it is well formed: every play ends, and the robot can always act
* `hS`: its numbers fit: weights are not negative, chances sum to 1
* `alive`: who lives in which situation
* `h`: the player
* `s`: the situation; the robot has a move there where this is needed

The result says that the least chance is attained and that no chance is smaller. -/
theorem surelyLives_least (hN : N.Ok) (hS : N.Sound) (alive : H → Sit ι St → Bool) (h : H)
    (s : Sit ι St) :
    IsLeast {c | ∃ p, N.Laws p ∧ c = N.lives alive h p s} (N.surelyLives alive h s) := by
  classical
  refine ⟨?_, fun c ⟨p, hp, e⟩ => e ▸ surelyLives_le hN hS alive h hp s⟩
  have hex : ∀ s, N.Moves s → ∃ q ∈ lawsOn (N.base.menuAt s).toList,
      meanAct (N.base.menuAt s) q (N.after (N.surelyLives alive h) s) =
        lmin (N.after (N.surelyLives alive h) s) (N.base.menuAt s).toList := fun s hs => by
    obtain ⟨a, ha, e⟩ := Responsibility.exists_lmin_eq (N.after (N.surelyLives alive h) s)
      (l := (N.base.menuAt s).toList) (Finset.Nonempty.toList_ne_nil (hN.menu s hs.1 hs.2))
    have ha' := Finset.mem_toList.1 ha
    refine ⟨fun c => if c = a then 1 else 0, ⟨fun c => ?_, fun c hc => ?_, ?_⟩, ?_⟩
    · show (0 : ℝ) ≤ if c = a then 1 else 0
      split_ifs <;> norm_num
    · exact ite_eq_right fun h1 : c = a => hc (h1 ▸ ha)
    · rw [Finset.sum_map_toList, Finset.sum_ite_eq', ite_eq_left ha']
    · rw [e, meanAct, Finset.sum_eq_single a, ite_eq_left rfl, one_mul]
      · exact fun c _ hc => by rw [ite_eq_right hc, zero_mul]
      · exact fun h1 => absurd ha' h1
  choose! p hp he using hex
  refine ⟨p, hp, ?_⟩
  refine hier_induction hN (T := fun s => N.surelyLives alive h s = N.lives alive h p s)
    (fun s μ hμ ih => ?_) (fun s hs he => ?_) (fun s hs ih => ?_) s
  · exact (back_hand hN _ _ _ hμ).trans
      ((Meas.expect_congr ih).trans (back_hand hN _ _ p hμ).symm)
  · have h1 : N.lives alive h p s = if alive h s = true then 1 else 0 := back_edge _ _ p hs he
    exact (back_edge _ _ _ hs he).trans h1.symm
  · rw [lives_move hN alive h p hs, surelyLives_move hN alive h hs, ← he s hs]
    refine ite_congr rfl (fun _ => rfl) fun _ => Finset.sum_congr rfl fun a ha =>
      congrArg (p s a * ·) (mean_congr (leads_move hN hs ha) fun _ _ h => ih _ h)

/-- **The least chance is 1 exactly if the player lives at some time for sure under every behaviour
of the robot.**

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy (implicit)
* `hN`: it is well formed: every play ends, and the robot can always act
* `hS`: its numbers fit: weights are not negative, chances sum to 1
* `alive`: who lives in which situation
* `h`: the player
* `s`: the situation; the robot has a move there where this is needed

The result is the equivalence. -/
theorem surelyLives_eq_one_iff (hN : N.Ok) (hS : N.Sound) (alive : H → Sit ι St → Bool) (h : H)
    (s : Sit ι St) :
    N.surelyLives alive h s = 1 ↔ ∀ p, N.Laws p → N.lives alive h p s = 1 := by
  constructor
  · intro h1 p hp
    exact le_antisymm (lives_mem hN hS alive h hp s).2 (h1 ▸ surelyLives_le hN hS alive h hp s)
  · intro h1
    obtain ⟨p, hp, e⟩ := (surelyLives_least hN hS alive h s).1
    exact e.trans (h1 p hp)

/-- A mean of numbers that are at most 1 is 1 exactly if all of them are 1 wherever there is some
probability.

* `X`: the possible results (implicit)
* `μ`, `hμ`: the probabilities
* `f`, `hf`: the numbers, which are at most 1

The result is the equivalence. -/
theorem expect_eq_one_iff {X : Type} {μ : Meas ℝ X} (hμ : Meas.IsProb μ) {f : X → ℝ}
    (hf : ∀ x ∈ μ.support, f x ≤ 1) : Meas.expect μ f = 1 ↔ ∀ x ∈ μ.support, f x = 1 := by
  constructor
  · intro h x hx
    have h1 : ∑ x ∈ μ.support, μ x * (1 - f x) = 0 := by
      have h2 : Meas.expect μ (fun x => 1 + (-1) * f x) = 0 := by
        rw [Meas.expect_add_fun, compound_expect_const, hμ.2, expect_mul_left, h]
        norm_num
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun x _ => ?_
      show μ x * (1 - f x) = μ x * (1 + -1 * f x)
      ring
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
      mul_nonneg (hμ.1 x) (sub_nonneg.2 (hf x hx))).1 h1 x hx
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact absurd h4 (Finsupp.mem_support_iff.1 hx)
    · linarith
  · intro h
    rw [Meas.expect_congr h, compound_expect_const, hμ.2, mul_one]

/-- **Who will in fact live for sure will live whatever the robot does**, if the robot gives some
probability to every action on its menu, as every soft rule does. So for such a robot "will live for
sure" and "will live whatever it does" say the same.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy (implicit)
* `hN`: it is well formed: every play ends, and the robot can always act
* `hS`: its numbers fit: weights are not negative, chances sum to 1
* `alive`: who lives in which situation
* `h`: the player
* `p`, `hp`, `h0`: what the robot does: probabilities on the menus, all of them positive
* `s`: the situation; the robot has a move there where this is needed

The result is the equivalence. -/
theorem lives_eq_one_iff (hN : N.Ok) (hS : N.Sound) (alive : H → Sit ι St → Bool) (h : H)
    {p : Sit ι St → Ar → ℝ} (hp : N.Laws p)
    (h0 : ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, 0 < p s a) (s : Sit ι St) :
    N.lives alive h p s = 1 ↔ N.surelyLives alive h s = 1 := by
  refine ⟨fun h1 => ?_, fun h1 => (surelyLives_eq_one_iff hN hS alive h s).1 h1 p hp⟩
  revert h1
  refine hier_induction hN
    (T := fun s => N.lives alive h p s = 1 → N.surelyLives alive h s = 1)
    (fun s μ hμ ih h1 => ?_) (fun s hs he h1 => ?_) (fun s hs ih h1 => ?_) s
  · have h2 : N.surelyLives alive h s = Meas.expect μ (N.surelyLives alive h) :=
      back_hand hN _ _ _ hμ
    have h3 : N.lives alive h p s = Meas.expect μ (N.lives alive h p) := back_hand hN _ _ p hμ
    have hP := hS.handed s μ hμ
    have h4 := (expect_eq_one_iff hP fun x _ => (lives_mem hN hS alive h hp x).2).1 (h3 ▸ h1)
    rw [h2, Meas.expect_congr fun x hx => ih x hx (h4 x hx), compound_expect_const, hP.2, mul_one]
  · have h2 : N.lives alive h p s = if alive h s = true then 1 else 0 := back_edge _ _ p hs he
    exact (back_edge _ _ _ hs he).trans (h2.symm.trans h1)
  · rw [lives_move hN alive h p hs] at h1
    rw [surelyLives_move hN alive h hs]
    split_ifs at h1 ⊢ with ha
    · rfl
    · have hle : ∀ a ∈ N.base.menuAt s, N.after (N.lives alive h p) s a ≤ 1 := fun a ha =>
        le_of_le_of_eq (after_mono hS hs ha fun ix up _ m _ => (lives_mem hN hS alive h hp _).2)
          (after_const hS hs ha 1)
      have h2 : ∑ a ∈ N.base.menuAt s, p s a * (1 - N.after (N.lives alive h p) s a) = 0 := by
        have h3 := meanAct_lin (N.base.menuAt s) (p s) (fun _ => 1)
          (N.after (N.lives alive h p) s) 1 (-1)
        rw [meanAct_const (hp s hs), h1] at h3
        refine Eq.trans (Finset.sum_congr rfl fun _ _ => ?_) (h3.trans (by norm_num))
        ring
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun a ha =>
        mul_nonneg (h0 s hs a ha).le (sub_nonneg.2 (hle a ha))).1 h2
      have h5 : ∀ a ∈ N.base.menuAt s, N.after (N.surelyLives alive h) s a = 1 := fun a ha => by
        have h6 : N.after (N.lives alive h p) s a = 1 := by
          rcases mul_eq_zero.1 (h4 a ha) with h7 | h7
          · exact absurd h7 (h0 s hs a ha).ne'
          · linarith
        match s, hs, ha, h6, ih with
        | [], hs, _, _, _ => exact absurd hs.2 (by simp [atEdge])
        | ix :: up, hs, ha, h6, ih =>
          have hP := hS.move ix.1 ix.2 hs.2 a ha
          have h8 := (expect_eq_one_iff hP fun m _ => (lives_mem hN hS alive h hp _).2).1 h6
          refine (Meas.expect_congr fun m hm =>
            ih _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha m hm) (h8 m hm)).trans ?_
          rw [compound_expect_const, hP.2, mul_one]
      obtain ⟨a, ha', e⟩ := Responsibility.exists_lmin_eq (N.after (N.surelyLives alive h) s)
        (l := (N.base.menuAt s).toList) (Finset.Nonempty.toList_ne_nil (hN.menu s hs.1 hs.2))
      rw [e, h5 a (Finset.mem_toList.1 ha')]
/-! ## Two more views -/

/-- The rules that count a player fully or not at all; `c` says who counts.

* `c`: who counts, given whether somebody lives now, and there; who lives at both counts
* `ξ`: the exponent for the sum over players

The result is the rule for a person. -/
noncomputable def seenBy (c : Births.SeenKind → Bool) (ξ : ℝ) : PersonTerm := fun q x =>
  if c q = true then lowOf ξ x else 0

/-- The terms of a rule `T` that reads of a player only its power and whether it lives at the
evaluation, and there.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy
* `T`: the rule
* `alive`: who lives in which situation

The result is the term of each player. -/
def seenTerm (N : OpenHier H A Ar ι St) (T : PersonTerm) (alive : H → Sit ι St → Bool) :
    Sit ι St → H → Sit ι St → ℝ → ℝ := fun s h u x =>
  N.base.humans h * T (alive h s, alive h u) x

/-- **The terms of the necessitarian view**: a player counts with the least chance that it lives at
some time, whatever the robot does.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the hierarchy
* `alive`: who lives in which situation

The result is the term of each player. -/
noncomputable def sureTerm (N : OpenHier H A Ar ι St) (alive : H → Sit ι St → Bool) :
    Sit ι St → H → Sit ι St → ℝ → ℝ := fun s h _ x =>
  N.base.humans h * N.surelyLives alive h s * lowOf N.par.ξ x

/-! ## A choice between two courses of events -/

/-- The states of the example: before the robot's choice (`none`), and after the action `a` (`some
a`). -/
abbrev Fork : Unit → Type := fun _ => Option Bool

/-- **A robot that chooses once between two courses of events.** After the action `a` the play ends,
and what a person `h` can choose from is counted by `v a h` from then on.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action
* `H`: the persons (implicit)

The result is the hierarchy. -/
noncomputable def choice (m : MetricPar) (ω : H → ℝ) (v : Bool → H → ℝ) :
    OpenHier H Unit Bool Unit Fork where
  base :=
    { model := fun _ =>
        { terminal := Option.isSome
          stateW := fun _ => 1
          actW := fun _ _ => 1
          ways := fun _ _ => ∅
          aimLaw := fun _ _ _ => 0
          moveLaw := fun _ => Meas.pure (0, some true)
          robotMenu := fun _ => Finset.univ
          moveLawOf := fun _ a => Meas.pure (0, some a)
          rank := fun x => if x.isSome then 0 else 1 }
      humans := ω
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ e => Meas.pure e
      rank := fun s => (s.map fun ix => (if ix.2.isSome then 0 else 1) + 1).sum }
  aimOf _ _ _ _ _ := 0
  par := m
  edgeV h
    | ⟨_, some a⟩ :: _ => v a h
    | _ => 1
  edgeVL _ := 1

/-- The example is a well-formed hierarchy: it ends after one move, and the robot has something to
choose.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action
* `H`: the persons (implicit)

The result is the statement. -/
theorem choice_ok (m : MetricPar) (ω : H → ℝ) (v : Bool → H → ℝ) : (choice m ω v).Ok where
  hand := by
    rintro (_ | ⟨⟨i, x⟩, up⟩) μ hμ s' hs'
    · cases hμ
    · rw [Hierarchy.hand_cons] at hμ
      split_ifs at hμ with hx
      · cases up with
        | nil => cases hμ
        | cons iy up =>
          have e : μ = Meas.map (fun x' => (⟨(), x'⟩ : Σ i : Unit, Fork i) :: up) (Meas.pure x) :=
            (Option.some.inj hμ).symm
          rw [e, WholeLow.map_pure] at hs'
          rw [WholeLow.eq_of_mem_support_pure hs']
          simp only [choice, List.map_cons, List.sum_cons]
          omega
      · cases hμ
  way := fun i x up _ _ h' y hy => absurd hy (Finset.notMem_empty y)
  act := by
    intro i x up _ hx a _ m' hm
    have hx' : x.isSome = false := hx
    have hm' : m' = (0, some a) := WholeLow.eq_of_mem_support_pure hm
    rw [hm']
    simp only [choice, List.map_cons, List.sum_cons, hx']
    simp
  menu := fun s h1 h2 => by
    cases s with
    | nil => exact absurd h2 (by simp [atEdge])
    | cons ix up => exact ⟨true, Finset.mem_univ _⟩

/-- The numbers of the example fit: weights are not negative, chances sum to 1, everybody can choose
from at least one thing.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `H`: the persons (implicit)
* `hp`: the unit of the metric is not negative
* `hζ`: the exponent of the count is positive
* `hr`: the robot discounts
* `hω`: every person stands for some humans
* `hv`: everybody can choose from at least one thing

The result is the statement. -/
theorem choice_sound {m : MetricPar} {ω : H → ℝ} {v : Bool → H → ℝ} (hp : 0 ≤ m.p₀)
    (hζ : 0 < m.ζ) (hr : 0 < m.ωr) (hω : ∀ h, 0 < ω h) (hv : ∀ a h, 1 ≤ v a h) :
    (choice m ω v).Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := hp
  zeta := hζ
  humans := hω
  aim _ _ _ _ _ := fun _ => le_rfl
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ _ _ m hm := by
    rw [WholeLow.eq_of_mem_support_pure hm]
  handed s μ hμ := by
    rcases s with _ | ⟨⟨i, x⟩, up⟩
    · cases hμ
    · rw [Hierarchy.hand_cons] at hμ
      split_ifs at hμ with hx
      · cases up with
        | nil => cases hμ
        | cons iy up =>
          have e : μ = Meas.map (fun x' => (⟨(), x'⟩ : Σ i : Unit, Fork i) :: up) (Meas.pure x) :=
            (Option.some.inj hμ).symm
          rw [e, WholeLow.map_pure]
          exact Meas.isProb_pure _
      · cases hμ
  rate := hr
  one_le_edge h s := by
    rcases s with _ | ⟨⟨_, _ | a⟩, up⟩
    · exact le_rfl
    · exact le_rfl
    · exact hv a h
  edge_pos _ := zero_lt_one

/-- The situation in which the robot chooses. -/
def start : Sit Unit Fork := [⟨(), none⟩]

/-- The situation after the action `a`.

* `a`: the actions

The result is the situation. -/
def endOf (a : Bool) : Sit Unit Fork := [⟨(), some a⟩]

section
variable {m : MetricPar} {ω : H → ℝ} {v : Bool → H → ℝ}

/-- The example has one model, so nothing is handed over.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `H`: the persons (implicit)
* `x`: the state

The result is the equation. -/
theorem choice_hand (x : Option Bool) : (choice m ω v).base.hand [⟨(), x⟩] = none := by
  rw [Hierarchy.hand_cons]
  split_ifs <;> rfl

/-- At the start the robot has a move.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `H`: the persons (implicit)

The result is the statement. -/
theorem choice_moves : (choice m ω v).Moves start := ⟨choice_hand _, rfl⟩

/-- What is expected of a number after an action is its value at the end to which the action leads.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `H`: the persons (implicit)
* `f`: the number for each situation
* `a`: the actions

The result is the equation. -/
theorem choice_after (f : Sit Unit Fork → ℝ) (a : Bool) :
    (choice m ω v).after f start a = f (endOf a) := Meas.expect_pure _ _

/-- The long-term lack of power that is expected after an action is the one at its end.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `H`: the persons (implicit)
* `K`: the way to count
* `p`: what the robot does
* `a`: the actions

The result is the equation. -/
theorem choice_lack (K : (choice m ω v).Lack) (p : Sit Unit Fork → Bool → ℝ) (a : Bool) :
    K.after p start a = K.edge start (endOf a) := by
  have h1 : K.after p start a = K.long p start (endOf a) := Meas.expect_pure _ _
  exact h1.trans (K.long_edge p _ (u := endOf a) (choice_hand _) rfl)

/-- The action that leads to the better end is the more likely one.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `H`, `K`, `p`, `a`: as in `choice_lack`
* `hβ`: the robot is not indifferent
* `g`: a way to count, and what the robot makes of the long-term lack (implicit)
* `hp`: what the robot does; it follows the rule in question
* `a'`: the actions

The result is an equivalence: the first action is less likely than the second one exactly if it is
worse. -/
theorem choice_lt_iff (hβ : 0 < m.β) {K : (choice m ω v).Lack} {g : Sit Unit Fork → ℝ → ℝ}
    {p : Sit Unit Fork → Bool → ℝ} (hp : K.FollowsBy g p) (a a' : Bool) :
    p start a < p start a' ↔
      g start (K.edge start (endOf a)) < g start (K.edge start (endOf a')) := by
  have h := soft_lt_iff (M := (choice m ω v).base.menuAt start) (β := m.β)
    (q := fun a => g start (K.after p start a)) hβ (a := a) (b := a')
    (Finset.mem_univ _) (Finset.mem_univ _)
  rw [choice_lack, choice_lack] at h
  rw [hp _ choice_moves a, hp _ choice_moves a']
  exact h

/-- **The exponents are positive, and what comes after the two ends lasts equally long.**

* `m`: the parameters of the metric
* `len`: the discounted time that the last situation lasts

The result is the assumption. -/
structure EqualEnds (m : MetricPar) (len : Sit Unit Fork → ℝ) : Prop where
  /-- the exponent for the sum over players is positive -/
  xi : 0 < m.ξ
  /-- the exponent over time is positive -/
  eta : 0 < m.η
  /-- the robot is not indifferent -/
  beta : 0 < m.β
  /-- what comes after the ends takes some time -/
  pos : 0 < len (endOf true)
  /-- it lasts equally long after both actions -/
  same : ∀ a, len (endOf a) = len (endOf true)

/-- **The action with the smaller sum of terms is the more likely one.**

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `len`: the discounted time that the last situation lasts (implicit)
* `hm`: the exponents are positive, and both ends last equally long
* `t`: the terms, as in `termLow` (implicit)
* `p`, `hp`: what the robot does; it follows the rule in question
* `h0`: the sums of the terms are positive
* `a`, `a'`: the actions

The result is an equivalence: the first action is less likely than the second one exactly if its sum
is greater. -/
theorem choice_iff [Fintype H] {len : Sit Unit Fork → ℝ} (hm : EqualEnds m len)
    {t : Sit Unit Fork → H → Sit Unit Fork → ℝ → ℝ} {p : Sit Unit Fork → Bool → ℝ}
    (hp : ((choice m ω v).byTerm (choice_ok m ω v) t len).Follows p)
    (h0 : ∀ a, 0 < ∑ h, t start h (endOf a) (levelI m.ζ (v a h))) (a a' : Bool) :
    p start a < p start a' ↔ ∑ h, t start h (endOf a') (levelI m.ζ (v a' h)) <
      ∑ h, t start h (endOf a) (levelI m.ζ (v a h)) := by
  have he : ∀ a, ((choice m ω v).byTerm (choice_ok m ω v) t len).edge start (endOf a) =
      (∑ h, t start h (endOf a) (levelI m.ζ (v a h))) ^ (m.η / m.ξ) * len (endOf true) :=
    fun a => congrArg (_ * ·) (hm.same a)
  refine (choice_lt_iff hm.beta hp a a').trans ?_
  show levelL m.η _ < levelL m.η _ ↔ _
  rw [he a, he a', levelL, levelL, neg_mul, neg_mul, neg_lt_neg_iff,
    mul_lt_mul_iff_right₀ (one_div_pos.2 hm.eta), Real.logb_lt_logb_iff one_lt_two
      (mul_pos (Real.rpow_pos_of_pos (h0 a') _) hm.pos)
      (mul_pos (Real.rpow_pos_of_pos (h0 a) _) hm.pos),
    mul_lt_mul_iff_left₀ hm.pos,
    Real.rpow_lt_rpow_iff (h0 a').le (h0 a).le (div_pos hm.eta hm.xi)]

/-- **Only those decide whose terms differ between the two ends.** The robot compares the sums over
them.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `H`, `len`, `hm`, `t`, `p`, `hp`, `h0`, `a`, `a'`: as in `choice_iff`
* `D`: the persons whom the choice may affect (implicit)
* `hD`: the terms of everybody else agree at the two ends

The result is an equivalence: the first action is less likely than the second one exactly if its sum
is greater. -/
theorem choice_among [Fintype H] [DecidableEq H] {len : Sit Unit Fork → ℝ} (hm : EqualEnds m len)
    {t : Sit Unit Fork → H → Sit Unit Fork → ℝ → ℝ} {p : Sit Unit Fork → Bool → ℝ}
    (hp : ((choice m ω v).byTerm (choice_ok m ω v) t len).Follows p)
    (h0 : ∀ a, 0 < ∑ h, t start h (endOf a) (levelI m.ζ (v a h))) {D : Finset H}
    (hD : ∀ h, h ∉ D → ∀ a a', t start h (endOf a) (levelI m.ζ (v a h)) =
      t start h (endOf a') (levelI m.ζ (v a' h))) (a a' : Bool) :
    p start a < p start a' ↔ ∑ h ∈ D, t start h (endOf a') (levelI m.ζ (v a' h)) <
      ∑ h ∈ D, t start h (endOf a) (levelI m.ζ (v a h)) := by
  rw [choice_iff hm hp h0, ← Finset.sum_add_sum_compl D,
    ← Finset.sum_add_sum_compl D fun h => t start h (endOf a) (levelI m.ζ (v a h)),
    Finset.sum_congr rfl fun h hh => hD h (Finset.mem_compl.1 hh) a' a]
  exact add_lt_add_iff_right _

/-- Who lives where, from two lists: who lives at the start, and who lives after which action.

* `now`, `there`: who lives at the start, and who lives after which action
* `H`: the persons (implicit)
* `h`: the player

The result says for each person and situation whether it lives. -/
def aliveAt (now : H → Bool) (there : Bool → H → Bool) (h : H) : Sit Unit Fork → Bool
  | ⟨_, none⟩ :: _ => now h
  | ⟨_, some a⟩ :: _ => there a h
  | [] => false

/-- **The robot's choice affects only the persons in `D`**: everybody else lives after both actions
or after none, with the same power. Besides, somebody lives at the start and after both actions.

* `now`, `there`: who lives at the start, and who lives after which action
* `H`: the persons (implicit)
* `D`: the persons whom the choice may affect
* `ω`: the number of humans for whom each person stands
* `v`: what each person can choose from after each action

The result is the assumption. -/
structure Only (D : Finset H) (ω : H → ℝ) (v : Bool → H → ℝ) (now : H → Bool)
    (there : Bool → H → Bool) : Prop where
  /-- every player stands for some humans -/
  pos : ∀ h, 0 < ω h
  /-- for nobody outside `D` it makes a difference which action the robot takes -/
  same : ∀ h, h ∉ D → ∀ a a', there a h = there a' h ∧ v a h = v a' h
  /-- somebody lives at the start and after both actions -/
  other : ∃ g, now g = true ∧ ∀ a, there a g = true

/-- **What a robot does whose rule reads who lives now and who lives there**: the action after which
the terms of those who are affected have the smaller sum is the more likely one.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `len`: the discounted time that the last situation lasts (implicit)
* `hm`: the exponents are positive, and both ends last equally long
* `D`: the persons whom the choice may affect (implicit)
* `hO`: the choice affects nobody else
* `T`, `h0`, `h1`: the rule; its terms are not negative, and positive for those who live at both
* `p`, `hp`: what the robot does; it follows the rule in question
* `a`, `a'`: the actions

The result is an equivalence: the first action is less likely than the second one exactly if its sum
is greater. -/
theorem seen_iff [Fintype H] [DecidableEq H] {len : Sit Unit Fork → ℝ} (hm : EqualEnds m len)
    {D : Finset H} {now : H → Bool}
    {there : Bool → H → Bool} (hO : Only D ω v now there) {T : PersonTerm}
    (h0 : ∀ q x, 0 ≤ T q x) (h1 : ∀ x, 0 < T (true, true) x) {p : Sit Unit Fork → Bool → ℝ}
    (hp : ((choice m ω v).byTerm (choice_ok m ω v)
      ((choice m ω v).seenTerm T (aliveAt now there)) len).Follows p) (a a' : Bool) :
    p start a < p start a' ↔
      ∑ h ∈ D, ω h * T (now h, there a' h) (levelI m.ζ (v a' h)) <
        ∑ h ∈ D, ω h * T (now h, there a h) (levelI m.ζ (v a h)) := by
  refine choice_among hm hp (fun a => ?_) (D := D) (fun h hh a a' => ?_) a a'
  · obtain ⟨g, hg, hg'⟩ := hO.other
    refine Finset.sum_pos' (fun h _ => mul_nonneg (hO.pos h).le (h0 _ _))
      ⟨g, Finset.mem_univ g, mul_pos (hO.pos g) ?_⟩
    show 0 < T (now g, there a g) _
    rw [hg, hg' a]
    exact h1 _
  · show ω h * T (now h, there a h) _ = ω h * T (now h, there a' h) _
    rw [(hO.same h hh a a').1, (hO.same h hh a a').2]

/-- At the choice the least chance to live is 1 for those who live already or who will live after
both actions, and 0 for everybody else.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action
* `H`: the persons (implicit)
* `h`: the player

The result is the equation. -/
theorem surely_start (now : H → Bool) (there : Bool → H → Bool) (h : H) :
    (choice m ω v).surelyLives (aliveAt now there) h start =
      if now h = true ∨ (there true h = true ∧ there false h = true) then 1 else 0 := by
  rw [surelyLives_move (choice_ok m ω v) _ h choice_moves]
  show (if now h = true then (1 : ℝ) else _) = _
  have he : ∀ a, (choice m ω v).after ((choice m ω v).surelyLives (aliveAt now there) h) start a =
      if there a h = true then 1 else 0 := fun a =>
    (choice_after _ a).trans (back_edge _ _ _ (choice_hand _) rfl)
  have hm : ∀ a, a ∈ ((choice m ω v).base.menuAt start).toList := fun a =>
    Finset.mem_toList.2 (Finset.mem_univ a)
  by_cases hn : now h = true
  · rw [ite_eq_left hn, ite_eq_left (Or.inl hn)]
  · rw [ite_eq_right hn]
    obtain ⟨a, ha, e⟩ := Responsibility.exists_lmin_eq
      ((choice m ω v).after ((choice m ω v).surelyLives (aliveAt now there) h) start)
      (List.ne_nil_of_mem (hm true))
    by_cases hb : there true h = true ∧ there false h = true
    · rw [ite_eq_left (Or.inr hb), e, he a]
      cases a
      · exact ite_eq_left hb.2
      · exact ite_eq_left hb.1
    · rw [ite_eq_right (not_or.2 ⟨hn, hb⟩)]
      have h2 : ∃ b, there b h ≠ true := by
        by_contra h3
        push Not at h3
        exact hb ⟨h3 true, h3 false⟩
      obtain ⟨b, hb'⟩ := h2
      refine le_antisymm ((Responsibility.lmin_le _ (hm b)).trans ?_) ?_
      · rw [he b, ite_eq_right hb']
      · rw [e, he a]
        split_ifs <;> norm_num

/-- **What a robot does under the necessitarian view**: it compares sums over those who are
affected, but who live already or will live in any case.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `len`: the discounted time that the last situation lasts (implicit)
* `hm`: the exponents are positive, and both ends last equally long
* `D`: the persons whom the choice may affect (implicit)
* `hO`: the choice affects nobody else
* `p`, `hp`: what the robot does; it follows the rule in question
* `a`, `a'`: the actions

The result is an equivalence: the first action is less likely than the second one exactly if its sum
is greater. -/
theorem sure_iff [Fintype H] [DecidableEq H] {len : Sit Unit Fork → ℝ} (hm : EqualEnds m len)
    {D : Finset H} {now : H → Bool}
    {there : Bool → H → Bool} (hO : Only D ω v now there) {p : Sit Unit Fork → Bool → ℝ}
    (hp : ((choice m ω v).byTerm (choice_ok m ω v)
      ((choice m ω v).sureTerm (aliveAt now there)) len).Follows p) (a a' : Bool) :
    p start a < p start a' ↔
      ∑ h ∈ D, ω h * (if now h = true ∨ (there true h = true ∧ there false h = true) then 1
          else 0) * lowOf m.ξ (levelI m.ζ (v a' h)) <
        ∑ h ∈ D, ω h * (if now h = true ∨ (there true h = true ∧ there false h = true) then 1
          else 0) * lowOf m.ξ (levelI m.ζ (v a h)) := by
  have hs : ∀ h, 0 ≤ (choice m ω v).surelyLives (aliveAt now there) h start := fun h => by
    rw [surely_start]
    split_ifs <;> norm_num
  have h2 := choice_among hm hp (fun a => ?_) (D := D) (fun h hh a a' => ?_) a a'
  · refine h2.trans ?_
    have h3 : ∀ a, ∑ h ∈ D, (choice m ω v).sureTerm (aliveAt now there) start h (endOf a)
        (levelI m.ζ (v a h)) = ∑ h ∈ D, ω h * (if now h = true ∨ (there true h = true ∧
          there false h = true) then 1 else 0) * lowOf m.ξ (levelI m.ζ (v a h)) := fun a =>
      Finset.sum_congr rfl fun h _ => congrArg (ω h * · * _) (surely_start now there h)
    rw [h3 a, h3 a']
  · obtain ⟨g, hg, -⟩ := hO.other
    refine Finset.sum_pos' (fun h _ => mul_nonneg (mul_nonneg (hO.pos h).le (hs h))
      (Real.rpow_pos_of_pos two_pos _).le) ⟨g, Finset.mem_univ g, ?_⟩
    refine mul_pos (mul_pos (hO.pos g) ?_) (Real.rpow_pos_of_pos two_pos _)
    rw [surely_start, ite_eq_left (Or.inl hg)]
    exact one_pos
  · show _ * lowOf _ (levelI m.ζ (v a h)) = _ * lowOf _ (levelI m.ζ (v a' h))
    rw [(hO.same h hh a a').2]

/-! ## What the robot does -/

/-- What is lacking to a level `c` is less for `x` than for `y` exactly if `x < y` and `y` is above
`c`.

* `x`, `y`, `c`: the numbers (implicit)

The result is the equivalence. -/
theorem max_sub_lt_iff {x y c : ℝ} : max (x - c) 0 < max (y - c) 0 ↔ x < y ∧ c < y := by
  constructor
  · intro h
    rcases lt_max_iff.1 h with h1 | h1
    · have h2 := le_max_left (x - c) 0
      have h3 := le_max_right (x - c) 0
      constructor <;> linarith
    · exact absurd h1 (not_lt.2 (le_max_right _ _))
  · rintro ⟨h1, h2⟩
    refine lt_max_of_lt_left (max_lt ?_ ?_) <;> linarith

/-- Who can choose from more than one thing lacks less power than somebody who cannot.

* `ξ`, `hξ`: the exponent for the sum over players, which is positive
* `ζ`, `hζ`: the exponent of the count, which is positive
* `x`, `hx`: the count, which is more than 1

The result is the inequality. -/
theorem low_lt_one {ξ ζ x : ℝ} (hξ : 0 < ξ) (hζ : 0 < ζ) (hx : 1 < x) :
    lowOf ξ (levelI ζ x) < lowOf ξ (levelI ζ 1) := by
  rw [WholeLow.lowOf_lt_iff hξ, levelI, levelI, Real.logb_one, mul_zero]
  exact mul_pos (one_div_pos.2 hζ) (Real.logb_pos one_lt_two hx)

variable [Fintype H] [DecidableEq H] {len : Sit Unit Fork → ℝ} {now : H → Bool}
  {there : Bool → H → Bool} {k : H} {b : ℝ} {p : Sit Unit Fork → Bool → ℝ}

/-- The terms of the asymmetry are not negative.

* `ξ`: the exponent for the sum over players
* `b`: the power that a newborn should have at least
* `q`: whether somebody lives now, and there
* `x`: the power

The result is the inequality. -/
theorem asym_nonneg (ξ b : ℝ) (q : Births.SeenKind) (x : ℝ) : 0 ≤ asymTerm ξ b q x := by
  unfold asymTerm
  split_ifs
  · exact (WholeLow.lowOf_pos _ _).le
  · exact le_max_right _ _
  · exact le_rfl

/-- **What a robot does under the asymmetry, if its choice affects one person only.** (1) If the
person lives now, with power, its death is the less likely action. (2) A birth is the less likely
action exactly if the person would have less power than `b`; it is never the more likely one. (3) If
the person will be born in any case, the action that gives it more power is more likely, exactly as
long as the smaller power is below `b`.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `len`: the discounted time that the last situation lasts (implicit)
* `k`: the person who is affected (implicit)
* `b`: the power that a newborn should have at least (implicit)
* `p`, `hp`: what the robot does; it follows the rule in question
* `hm`: the exponents are positive, and both ends last equally long
* `hζ`: the exponent of the count is positive
* `hO`: the choice affects nobody else

The result is the three statements. -/
theorem asym_fork (hm : EqualEnds m len) (hζ : 0 < m.ζ) (hO : Only {k} ω v now there)
    (hp : ((choice m ω v).byTerm (choice_ok m ω v)
      ((choice m ω v).seenTerm (asymTerm m.ξ b) (aliveAt now there)) len).Follows p) :
    (now k = true → v false k = 1 → 1 < v true k → p start false < p start true) ∧
      (now k = false → there true k = true → there false k = false →
        (p start true < p start false ↔ levelI m.ζ (v true k) < b) ∧
          ¬ p start false < p start true) ∧
      (now k = false → (∀ a, there a k = true) → ∀ a a', p start a < p start a' ↔
        levelI m.ζ (v a k) < levelI m.ζ (v a' k) ∧ levelI m.ζ (v a k) < b) := by
  have key : ∀ a a', p start a < p start a' ↔
      asymTerm m.ξ b (now k, there a' k) (levelI m.ζ (v a' k)) <
        asymTerm m.ξ b (now k, there a k) (levelI m.ζ (v a k)) := fun a a' => by
    rw [seen_iff hm hO (asym_nonneg m.ξ b)
      (fun x => (Births.asym_apply m.ξ b x).1 true ▸ WholeLow.lowOf_pos _ _) hp a a',
      Finset.sum_singleton, Finset.sum_singleton, mul_lt_mul_iff_right₀ (hO.pos k)]
  refine ⟨fun hn h1 h2 => ?_, fun hn ht hf => ?_, fun hn ht a a' => ?_⟩
  · rw [key, hn, (Births.asym_apply _ _ _).1, (Births.asym_apply _ _ _).1, h1]
    exact low_lt_one hm.xi hζ h2
  · rw [key, key, hn, ht, hf, (Births.asym_apply _ _ _).2.1, (Births.asym_apply _ _ _).2.2]
    refine ⟨?_, not_lt.2 (le_max_right _ _)⟩
    rw [lt_max_iff, or_iff_left (lt_irrefl _), sub_pos, WholeLow.lowOf_lt_iff hm.xi]
  · rw [key, hn, ht, ht, (Births.asym_apply _ _ _).2.1, (Births.asym_apply _ _ _).2.1,
      max_sub_lt_iff, WholeLow.lowOf_lt_iff hm.xi, WholeLow.lowOf_lt_iff hm.xi]

/-- **Either one person will be born or another one**: the person `c a` after the action `a`. Nobody
of the two lives now, and they stand for equally many humans.

* `now`, `there`: who lives at the start, and who lives after which action
* `H`: the persons (implicit)
* `c`: the person who is born after each action
* `ω`: the number of humans for whom each person stands

The result is the assumption. -/
structure Either (c : Bool → H) (ω : H → ℝ) (now : H → Bool) (there : Bool → H → Bool) :
    Prop where
  /-- they are two persons -/
  ne : c true ≠ c false
  /-- they stand for equally many humans -/
  size : ω (c false) = ω (c true)
  /-- neither of them lives at the start -/
  now : ∀ i, now (c i) = false
  /-- after the action `i` the person `c i` lives -/
  born : ∀ i, there i (c i) = true
  /-- and the other one does not -/
  not_born : ∀ i, there i (c !i) = false

/-- The comparison for two persons one of whom will be born: the robot adds the term of the one who
is born to that of the other one.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`, `len`, `p`, `hm`, `T`, `h0`, `h1`, `hp`, `a`, `a'`: as in `seen_iff`
* `c`: the person who is born after each action (implicit)
* `hO`: the choice affects nobody else
* `hE`: either one of the two is born or the other one

The result is an equivalence: the first action is less likely than the second one exactly if its sum
is greater. -/
theorem either_iff (hm : EqualEnds m len) {c : Bool → H}
    (hO : Only {c true, c false} ω v now there) (hE : Either c ω now there) {T : PersonTerm}
    (h0 : ∀ q x, 0 ≤ T q x) (h1 : ∀ x, 0 < T (true, true) x)
    (hp : ((choice m ω v).byTerm (choice_ok m ω v)
      ((choice m ω v).seenTerm T (aliveAt now there)) len).Follows p) (a a' : Bool) :
    p start a < p start a' ↔
      T (false, true) (levelI m.ζ (v a' (c a'))) + T (false, false) (levelI m.ζ (v a' (c !a'))) <
        T (false, true) (levelI m.ζ (v a (c a))) + T (false, false) (levelI m.ζ (v a (c !a))) := by
  have h2 : ∀ a, ∑ h ∈ {c true, c false}, ω h * T (now h, there a h) (levelI m.ζ (v a h)) =
      ω (c true) * (T (false, true) (levelI m.ζ (v a (c a))) +
        T (false, false) (levelI m.ζ (v a (c !a)))) := fun a => by
    rw [Finset.sum_pair hE.ne, hE.size, hE.now, hE.now, mul_add]
    cases a
    · rw [hE.born false, show there false (c true) = false from hE.not_born false, add_comm]
      rfl
    · rw [hE.born true, show there true (c false) = false from hE.not_born true]
      rfl
  rw [seen_iff hm hO h0 h1 hp, h2, h2, mul_lt_mul_iff_right₀ (hO.pos _)]

/-- **What a robot does under the asymmetry, if either one person will be born or another one**: the
same as if it were one person. The birth of the one with more power is more likely, exactly as long
as the smaller power is below `b`.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `len`: the discounted time that the last situation lasts (implicit)
* `b`: the power that a newborn should have at least (implicit)
* `p`, `hp`: what the robot does; it follows the rule in question
* `hm`: the exponents are positive, and both ends last equally long
* `c`: the person who is born after each action (implicit)
* `hO`: the choice affects nobody else
* `hE`: either one of the two is born or the other one
* `a`, `a'`: the actions

The result is an equivalence for each order of the two actions. -/
theorem asym_either (hm : EqualEnds m len) {c : Bool → H}
    (hO : Only {c true, c false} ω v now there) (hE : Either c ω now there)
    (hp : ((choice m ω v).byTerm (choice_ok m ω v)
      ((choice m ω v).seenTerm (asymTerm m.ξ b) (aliveAt now there)) len).Follows p)
    (a a' : Bool) : p start a < p start a' ↔
      levelI m.ζ (v a (c a)) < levelI m.ζ (v a' (c a')) ∧ levelI m.ζ (v a (c a)) < b := by
  rw [either_iff hm hO hE (asym_nonneg m.ξ b)
    (fun x => (Births.asym_apply m.ξ b x).1 true ▸ WholeLow.lowOf_pos _ _) hp,
    (Births.asym_apply _ _ _).2.1, (Births.asym_apply _ _ _).2.1, (Births.asym_apply _ _ _).2.2,
    (Births.asym_apply _ _ _).2.2, add_zero, add_zero, max_sub_lt_iff,
    WholeLow.lowOf_lt_iff hm.xi, WholeLow.lowOf_lt_iff hm.xi]

/-- **What a robot does under the necessitarian view, if its choice affects one person only.** (1)
If the person lives now, with power, its death is the less likely action. (2) If the robot decides
whether the person will be born, both actions are equally likely, whatever power it would have. (3)
If the person will be born in any case, the action that gives it more power is the more likely one.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `len`: the discounted time that the last situation lasts (implicit)
* `k`: the person who is affected (implicit)
* `p`, `hp`: what the robot does; it follows the rule in question
* `hm`: the exponents are positive, and both ends last equally long
* `hζ`: the exponent of the count is positive
* `hO`: the choice affects nobody else

The result is the three statements. -/
theorem sure_fork (hm : EqualEnds m len) (hζ : 0 < m.ζ) (hO : Only {k} ω v now there)
    (hp : ((choice m ω v).byTerm (choice_ok m ω v)
      ((choice m ω v).sureTerm (aliveAt now there)) len).Follows p) :
    (now k = true → v false k = 1 → 1 < v true k → p start false < p start true) ∧
      (now k = false → there true k = true → there false k = false →
        p start true = p start false) ∧
      (now k = false → (∀ a, there a k = true) → ∀ a a', p start a < p start a' ↔
        levelI m.ζ (v a k) < levelI m.ζ (v a' k)) := by
  have key := fun a a' => sure_iff hm hO hp a a'
  simp only [Finset.sum_singleton] at key
  refine ⟨fun hn h1 h2 => ?_, fun hn ht hf => ?_, fun hn ht a a' => ?_⟩
  · rw [key, ite_eq_left (Or.inl hn), mul_one, mul_lt_mul_iff_right₀ (hO.pos k), h1]
    exact low_lt_one hm.xi hζ h2
  · have h3 : ¬ (now k = true ∨ (there true k = true ∧ there false k = true)) := by
      simp [hn, hf]
    simp only [ite_eq_right h3, mul_zero, zero_mul, lt_irrefl, iff_false, not_lt] at key
    exact le_antisymm (key _ _) (key _ _)
  · rw [key, ite_eq_left (Or.inr ⟨ht _, ht _⟩), mul_one, mul_lt_mul_iff_right₀ (hO.pos k),
      WholeLow.lowOf_lt_iff hm.xi]

/-- **What a robot does under the necessitarian view, if either one person will be born or another
one**: both actions are equally likely, whatever power the two would have.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `len`: the discounted time that the last situation lasts (implicit)
* `p`, `hp`: what the robot does; it follows the rule in question
* `hm`: the exponents are positive, and both ends last equally long
* `c`: the person who is born after each action (implicit)
* `hO`: the choice affects nobody else
* `hE`: either one of the two is born or the other one

The result is the equation of the two probabilities. -/
theorem sure_either (hm : EqualEnds m len) {c : Bool → H}
    (hO : Only {c true, c false} ω v now there) (hE : Either c ω now there)
    (hp : ((choice m ω v).byTerm (choice_ok m ω v)
      ((choice m ω v).sureTerm (aliveAt now there)) len).Follows p) :
    p start true = p start false := by
  have key := fun a a' => sure_iff hm hO hp a a'
  have h3 : ∀ i, ¬ (now (c i) = true ∨ (there true (c i) = true ∧ there false (c i) = true)) := by
    intro i
    have h4 : there false (c true) = false := hE.not_born false
    have h5 : there true (c false) = false := hE.not_born true
    cases i <;> simp [hE.now, h4, h5]
  simp only [Finset.sum_pair hE.ne, ite_eq_right (h3 _), mul_zero, zero_mul, lt_irrefl,
    iff_false, not_lt] at key
  exact le_antisymm (key _ _) (key _ _)

/-- The terms of a rule that counts fully or not at all are not negative.

* `c`: who counts, given whether somebody lives now, and there; who lives at both counts
* `ξ`: the exponent for the sum over players
* `q`: whether somebody lives now, and there
* `x`: the power

The result is the inequality. -/
theorem seenBy_nonneg (c : Births.SeenKind → Bool) (ξ : ℝ) (q : Births.SeenKind) (x : ℝ) :
    0 ≤ seenBy c ξ q x := by
  unfold seenBy
  split_ifs
  · exact (WholeLow.lowOf_pos _ _).le
  · exact le_rfl

/-- **The three older rules, if a person will be born in any case**: the action that gives this
person more power is the more likely one exactly if a person counts who does not live yet. So it is
for (A), where everybody counts, and for (B), where those count who live there. For (C), where only
those count who live now, both actions are equally likely.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `len`: the discounted time that the last situation lasts (implicit)
* `k`: the person who is affected (implicit)
* `p`, `hp`: what the robot does; it follows the rule in question
* `hm`: the exponents are positive, and both ends last equally long
* `hO`: the choice affects nobody else
* `hn`: this person does not live at the start
* `ht`: it lives after both actions
* `c`, `hc`: who counts, given whether somebody lives now, and there; who lives at both counts
* `a`, `a'`: the actions

The result is an equivalence for each order of the two actions. -/
theorem older_fork (hm : EqualEnds m len) (hO : Only {k} ω v now there) (hn : now k = false)
    (ht : ∀ a, there a k = true) {c : Births.SeenKind → Bool} (hc : c (true, true) = true)
    (hp : ((choice m ω v).byTerm (choice_ok m ω v)
      ((choice m ω v).seenTerm (seenBy c m.ξ) (aliveAt now there)) len).Follows p) (a a' : Bool) :
    p start a < p start a' ↔
      c (false, true) = true ∧ levelI m.ζ (v a k) < levelI m.ζ (v a' k) := by
  rw [seen_iff hm hO (seenBy_nonneg c m.ξ)
    (fun x => lt_of_lt_of_eq (WholeLow.lowOf_pos m.ξ x) (ite_eq_left hc).symm) hp,
    Finset.sum_singleton, Finset.sum_singleton, mul_lt_mul_iff_right₀ (hO.pos k), hn, ht, ht]
  by_cases h : c (false, true) = true
  · rw [seenBy, seenBy, ite_eq_left h, ite_eq_left h, WholeLow.lowOf_lt_iff hm.xi]
    exact (and_iff_right h).symm
  · rw [seenBy, seenBy, ite_eq_right h, ite_eq_right h]
    exact ⟨fun h1 => absurd h1 (lt_irrefl _), fun h1 => absurd h1.1 h⟩

/-- **The three older rules, if either one person will be born or another one**: as if it were one
person. The birth of the one with more power is more likely for (A) and (B), and for (C) both are
equally likely.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `len`: the discounted time that the last situation lasts (implicit)
* `p`, `hp`: what the robot does; it follows the rule in question
* `hm`: the exponents are positive, and both ends last equally long
* `c`: the person who is born after each action (implicit)
* `hO`: the choice affects nobody else
* `hE`: either one of the two is born or the other one
* `hv`: who is not born has no power
* `q`, `hq`: who counts, given whether somebody lives now, and there; who lives at both counts
* `a`, `a'`: the actions

The result is an equivalence for each order of the two actions. -/
theorem older_either (hm : EqualEnds m len) {c : Bool → H}
    (hO : Only {c true, c false} ω v now there) (hE : Either c ω now there)
    (hv : ∀ i, v i (c !i) = 1) {q : Births.SeenKind → Bool} (hq : q (true, true) = true)
    (hp : ((choice m ω v).byTerm (choice_ok m ω v)
      ((choice m ω v).seenTerm (seenBy q m.ξ) (aliveAt now there)) len).Follows p)
    (a a' : Bool) : p start a < p start a' ↔
      q (false, true) = true ∧ levelI m.ζ (v a (c a)) < levelI m.ζ (v a' (c a')) := by
  rw [either_iff hm hO hE (seenBy_nonneg q m.ξ)
    (fun x => lt_of_lt_of_eq (WholeLow.lowOf_pos m.ξ x) (ite_eq_left hq).symm) hp, hv, hv,
    add_lt_add_iff_right]
  by_cases h : q (false, true) = true
  · rw [seenBy, seenBy, ite_eq_left h, ite_eq_left h, WholeLow.lowOf_lt_iff hm.xi]
    exact (and_iff_right h).symm
  · rw [seenBy, seenBy, ite_eq_right h, ite_eq_right h]
    exact ⟨fun h1 => absurd h1 (lt_irrefl _), fun h1 => absurd h1.1 h⟩

end

section Numbers

variable {H : Type} [Fintype H] {m : MetricPar} {ω : H → ℝ} {v : Bool → H → ℝ}
  {now : H → Bool} {there : Bool → H → Bool} {len : Sit Unit Fork → ℝ}
  {p : Sit Unit Fork → Bool → ℝ}

/-- How many humans live after the action `a`.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `ω`: the number of humans for whom each person stands
* `there`: who lives after which action
* `a`: the actions

The result is the number. -/
def humansThere (ω : H → ℝ) (there : Bool → H → Bool) (a : Bool) : ℝ :=
  ∑ h, if there a h = true then ω h else 0

/-- The lack of power of those who live after the action `a`, added up.

* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `ξ`, `ζ`: the exponents for the sum over players and of the count
* `ω`: the number of humans for whom each person stands
* `v`: what each person can choose from after each action
* `there`: who lives after which action
* `a`: the actions

The result is the sum. -/
noncomputable def lackThere (ξ ζ : ℝ) (ω : H → ℝ) (v : Bool → H → ℝ) (there : Bool → H → Bool)
    (a : Bool) : ℝ :=
  ∑ h, (if there a h = true then ω h else 0) * lowOf ξ (levelI ζ (v a h))

/-- **The mean over those who live there**, as a way to count for the example.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action
* `now`, `there`: who lives at the start, and who lives after which action
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `len`: the discounted time that the last situation lasts

The result is the way to count. -/
noncomputable def meanLack (m : MetricPar) (ω : H → ℝ) (v : Bool → H → ℝ) (now : H → Bool)
    (there : Bool → H → Bool) (len : Sit Unit Fork → ℝ) : (choice m ω v).Lack :=
  (choice m ω v).counting (choice_ok m ω v)
    (fun _ h u => if aliveAt now there h u = true then ω h else 0)
    (fun _ u => ∑ h, if aliveAt now there h u = true then ω h else 0)
    fun _ u => ((∑ h, (if aliveAt now there h u = true then ω h else 0) *
      lowOf m.ξ (levelI m.ζ ((choice m ω v).edgeV h u))) /
        ∑ h, if aliveAt now there h u = true then ω h else 0) ^ (m.η / m.ξ) * len u

/-- **Those who live there, with a critical level `c`**, as a way to count for the example: a human
with the power `c` changes nothing. `b` says how much a surplus counts, against a shortfall.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action
* `now`, `there`: who lives at the start, and who lives after which action
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `len`: the discounted time that the last situation lasts
* `c`: the critical level, a power
* `b`: how much a surplus counts, against a shortfall; positive where this is needed

The result is the way to count. -/
noncomputable def levelLack (m : MetricPar) (ω : H → ℝ) (v : Bool → H → ℝ) (now : H → Bool)
    (there : Bool → H → Bool) (len : Sit Unit Fork → ℝ) (c b : ℝ) : (choice m ω v).Lack :=
  (choice m ω v).countingLevel (choice_ok m ω v) c b
    (fun _ h u => if aliveAt now there h u = true then ω h else 0)
    fun _ u => Births.signedPow (m.η / m.ξ) b
      (∑ h, (if aliveAt now there h u = true then ω h else 0) *
        (lowOf m.ξ (levelI m.ζ ((choice m ω v).edgeV h u)) - lowOf m.ξ c)) * len u

/-- **If equally many humans live after both actions, the mean compares as the sum over those who
live there.** The action with the smaller sum is the more likely one.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `len`: the discounted time that the last situation lasts (implicit)
* `p`, `hp`: what the robot does; it follows the rule in question
* `hm`: the exponents are positive, and both ends last equally long
* `hω`, `hg`: every person stands for some humans, and somebody lives after both actions
* `a`, `a'`: the actions (implicit)
* `hs`: equally many humans live after both actions

The result is an equivalence: the first action is less likely than the second one exactly if its sum
is greater. -/
theorem mean_same (hm : EqualEnds m len) (hω : ∀ h, 0 < ω h) (hg : ∃ g, ∀ a, there a g = true)
    (hp : (meanLack m ω v now there len).Follows p) {a a' : Bool}
    (hs : humansThere ω there a = humansThere ω there a') :
    p start a < p start a' ↔
      lackThere m.ξ m.ζ ω v there a' < lackThere m.ξ m.ζ ω v there a := by
  obtain ⟨g, hg⟩ := hg
  have h0 : ∀ a h, 0 ≤ if there a h = true then ω h else 0 := fun a h => by
    split_ifs
    · exact (hω h).le
    · exact le_rfl
  have hn : ∀ a, 0 < humansThere ω there a := fun a =>
    Finset.sum_pos' (fun h _ => h0 a h)
      ⟨g, Finset.mem_univ g, (hω g).trans_eq (ite_eq_left (hg a)).symm⟩
  have hl : ∀ a, 0 < lackThere m.ξ m.ζ ω v there a := fun a =>
    Finset.sum_pos' (fun h _ => mul_nonneg (h0 a h) (WholeLow.lowOf_pos _ _).le)
      ⟨g, Finset.mem_univ g, mul_pos ((hω g).trans_eq (ite_eq_left (hg a)).symm)
        (WholeLow.lowOf_pos _ _)⟩
  have hd : ∀ a, 0 < lackThere m.ξ m.ζ ω v there a / humansThere ω there a := fun a =>
    div_pos (hl a) (hn a)
  have he : ∀ a, (meanLack m ω v now there len).edge start (endOf a) =
      (lackThere m.ξ m.ζ ω v there a / humansThere ω there a) ^ (m.η / m.ξ) * len (endOf true) :=
    fun a => congrArg (_ * ·) (hm.same a)
  refine (choice_lt_iff hm.beta hp a a').trans ?_
  show levelL m.η _ < levelL m.η _ ↔ _
  rw [he a, he a', levelL, levelL, neg_mul, neg_mul, neg_lt_neg_iff,
    mul_lt_mul_iff_right₀ (one_div_pos.2 hm.eta), Real.logb_lt_logb_iff one_lt_two
      (mul_pos (Real.rpow_pos_of_pos (hd a') _) hm.pos)
      (mul_pos (Real.rpow_pos_of_pos (hd a) _) hm.pos),
    mul_lt_mul_iff_left₀ hm.pos,
    Real.rpow_lt_rpow_iff (hd a').le (hd a).le (div_pos hm.eta hm.xi), hs,
    div_lt_div_iff_of_pos_right (hn a')]

/-- **If equally many humans live after both actions, a critical level changes nothing.** Whatever
decreasing function turns the long-term loss into the value of an action, the action with the
smaller sum over those who live there is the more likely one.

* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `[Fintype H]`: finitely many players
* `len`: the discounted time that the last situation lasts (implicit)
* `p`, `hp`: what the robot does; it follows the rule in question
* `hm`: the exponents are positive, and both ends last equally long
* `c`: the critical level, a power (implicit)
* `b`, `hb`: how much a surplus counts, against a shortfall; positive where this is needed
* `g`, `hg`: the value of an action as a function of the long-term loss after it; it decreases
* `a`, `a'`: the actions (implicit)
* `hs`: equally many humans live after both actions

The result is an equivalence: the first action is less likely than the second one exactly if its sum
is greater. -/
theorem level_same (hm : EqualEnds m len) {c b : ℝ} (hb : 0 < b) {g : Sit Unit Fork → ℝ → ℝ}
    (hg : StrictAnti (g start)) (hp : (levelLack m ω v now there len c b).FollowsBy g p)
    {a a' : Bool} (hs : humansThere ω there a = humansThere ω there a') :
    p start a < p start a' ↔
      lackThere m.ξ m.ζ ω v there a' < lackThere m.ξ m.ζ ω v there a := by
  have h1 : ∀ a, ∑ h, (if there a h = true then ω h else 0) *
      (lowOf m.ξ (levelI m.ζ (v a h)) - lowOf m.ξ c) =
        lackThere m.ξ m.ζ ω v there a - humansThere ω there a * lowOf m.ξ c := fun a => by
    rw [lackThere, humansThere, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun h _ => mul_sub _ _ _
  have he : ∀ a, (levelLack m ω v now there len c b).edge start (endOf a) =
      Births.signedPow (m.η / m.ξ) b
        (lackThere m.ξ m.ζ ω v there a - humansThere ω there a * lowOf m.ξ c) *
          len (endOf true) := fun a =>
    congrArg₂ (fun x y => Births.signedPow (m.η / m.ξ) b x * y) (h1 a) (hm.same a)
  rw [choice_lt_iff hm.beta hp a a', hg.lt_iff_gt, he, he, mul_lt_mul_iff_left₀ hm.pos,
    (Births.signedPow_strictMono (div_pos hm.eta hm.xi) hb).lt_iff_lt, hs, sub_lt_sub_iff_right]

/-- If one person is affected and lives after both actions, equally many humans live after both, and
the sum is smaller exactly after the action that gives this person more power.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `hξ`: the exponent for the sum over players is positive
* `k`: the person who is affected (implicit)
* `hO`: the choice affects nobody else
* `ht`: this person lives after both actions
* `a`, `a'`: the actions

The result is both statements. -/
theorem there_fork [DecidableEq H] (hξ : 0 < m.ξ) {k : H} (hO : Only {k} ω v now there)
    (ht : ∀ a, there a k = true) (a a' : Bool) :
    humansThere ω there a = humansThere ω there a' ∧
      (lackThere m.ξ m.ζ ω v there a' < lackThere m.ξ m.ζ ω v there a ↔
        levelI m.ζ (v a k) < levelI m.ζ (v a' k)) := by
  have h1 : ∀ h, there a h = there a' h := fun h => by
    by_cases hk : h = k
    · rw [hk, ht, ht]
    · exact (hO.same h (fun h2 => hk (Finset.mem_singleton.1 h2)) a a').1
  refine ⟨Finset.sum_congr rfl fun h _ => by rw [h1 h], ?_⟩
  rw [lackThere, lackThere, ← Finset.sum_add_sum_compl {k},
    ← Finset.sum_add_sum_compl {k} fun h => (if there a h = true then ω h else 0) * _,
    Finset.sum_congr (s₁ := ({k} : Finset H)ᶜ) rfl fun h hh => by
      rw [(hO.same h (Finset.mem_compl.1 hh) a' a).2, ← h1 h],
    add_lt_add_iff_right, Finset.sum_singleton, Finset.sum_singleton, ht, ht,
    ite_eq_left rfl, mul_lt_mul_iff_right₀ (hO.pos k), WholeLow.lowOf_lt_iff hξ]

/-- If either one person will be born or another one, equally many humans live after both actions,
and the sum is smaller exactly if the one who is born has more power.

* `[Fintype H]`, `[DecidableEq H]`: finitely many persons; equality of persons is decided
* `m`, `ω`, `v`: the example: the parameters of the metric, the numbers of humans, and what each
  person can choose from after each action (implicit)
* `now`, `there`: who lives at the start, and who lives after which action (implicit)
* `H`: the persons (implicit)
* `hξ`: the exponent for the sum over players is positive
* `c`: the person who is born after each action (implicit)
* `hO`: the choice affects nobody else
* `hE`: either one of the two is born or the other one
* `a`, `a'`: the actions

The result is both statements. -/
theorem there_either [DecidableEq H] (hξ : 0 < m.ξ) {c : Bool → H}
    (hO : Only {c true, c false} ω v now there) (hE : Either c ω now there) (a a' : Bool) :
    humansThere ω there a = humansThere ω there a' ∧
      (lackThere m.ξ m.ζ ω v there a' < lackThere m.ξ m.ζ ω v there a ↔
        levelI m.ζ (v a (c a)) < levelI m.ζ (v a' (c a'))) := by
  have h2 : ∀ (f : H → ℝ) a, ∑ h ∈ {c true, c false}, (if there a h = true then ω h else 0) * f h =
      ω (c true) * f (c a) := fun f a => by
    rw [Finset.sum_pair hE.ne]
    cases a
    · rw [show there false (c true) = false from hE.not_born false, hE.born false, hE.size,
        ite_eq_left rfl, ite_eq_right Bool.false_ne_true, zero_mul, zero_add]
    · rw [show there true (c false) = false from hE.not_born true, hE.born true,
        ite_eq_left rfl, ite_eq_right Bool.false_ne_true, zero_mul, add_zero]
  have h3 : ∀ a, humansThere ω there a = ω (c true) * 1 +
      ∑ h ∈ ({c true, c false} : Finset H)ᶜ, if there true h = true then ω h else 0 := fun a => by
    rw [humansThere, ← Finset.sum_add_sum_compl {c true, c false}, ← h2 (fun _ => 1) a]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun h _ => (mul_one _).symm)
      (Finset.sum_congr rfl fun h hh => by rw [(hO.same h (Finset.mem_compl.1 hh) a true).1])
  have h4 : ∀ a, lackThere m.ξ m.ζ ω v there a = ω (c true) * lowOf m.ξ (levelI m.ζ (v a (c a))) +
      ∑ h ∈ ({c true, c false} : Finset H)ᶜ, (if there true h = true then ω h else 0) *
        lowOf m.ξ (levelI m.ζ (v true h)) := fun a => by
    rw [lackThere, ← Finset.sum_add_sum_compl {c true, c false},
      h2 fun h => lowOf m.ξ (levelI m.ζ (v a h))]
    exact congrArg _ (Finset.sum_congr rfl fun h hh => by
      have h5 := hO.same h (Finset.mem_compl.1 hh) a true
      rw [h5.1, h5.2])
  refine ⟨(h3 a).trans (h3 a').symm, ?_⟩
  rw [h4, h4, add_lt_add_iff_right, mul_lt_mul_iff_right₀ (hO.pos _), WholeLow.lowOf_lt_iff hξ]

end Numbers

end SafeAgents.OpenHier
