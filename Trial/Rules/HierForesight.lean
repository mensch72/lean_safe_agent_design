import Trial.Rules.HierAccountDegree

/-!
# A robot with a memory that foresees what it will do

A robot keeps accounts, or some other memory, and what it does later depends on what the memory will
hold then (`Trial/Rules/HierMemory.lean`). If its score reads what it will really do later, the
behaviour has to fit its own forecast, for every content of the memory.

* `OpenHier.valueMem`: a number computed backwards for a robot with a memory; at a move it reads the
  values after each of the robot's own actions, with the memory that belongs to this action.
  `valueMem_plain`: for a robot that does not read the memory it is the number of
  `SafeAgents/Rules/HierBack.lean`.
* **`foresees_exactly_one`**: suppose that what the memory holds after a choice depends on the
  action that the robot really takes, and not on the probabilities with which it chose. Then exactly
  one behaviour fits its own forecast, however the score reads the later choices.
* **`foresees_covered`**: this is so for hard limits. The robot never takes an action that costs
  more than what is left in an account, and it pays for the action that it takes.

If the robot pays the mean over its own lottery, as in `OpenHier.pay`, what is left depends on the
probabilities of the present choice. Then the forecast can confirm itself: a robot that expects to
use up its account now has no reason to save it.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

variable {H A Ar ι M J : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-! ### Numbers that are computed backwards, for a robot with a memory -/

/-- **A number computed backwards for a robot with a memory**: `edge` where the play ends, the mean
at a hand-over, and at a move the mean over the robot's lottery of what `g` makes of the values
after the action, with the memory that this action leaves. `wrap` can overrule this mean, for
example where a goal is met already.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data
* `up`: how the memory changes after a situation and an action
* `edge`: the value at the end
* `wrap`: what is made of the mean over the robot's action in a situation
* `g`: the value after an action, from the later values
* `q`: the robot's behaviour, for each content of its memory

The result is a number. -/
noncomputable def valueMem (up : M → Sit ι St → Ar → M) (edge : Sit ι St → ℝ)
    (wrap : Sit ι St → ℝ → ℝ) (g : Sit ι St → Ar → (Sit ι St → ℝ) → ℝ)
    (q : M → Sit ι St → Ar → ℝ) : Sit ι St → M → ℝ :=
  rankFix N.base.rank (fun s v m => match N.base.hand s with
    | some μ => Meas.expect μ fun s' => if N.base.rank s' < N.base.rank s then v s' m else 0
    | none => if N.base.atEdge s then edge s else wrap s (meanAct (N.base.menuAt s) (q m s) fun a =>
        g s a fun s' => if N.base.rank s' < N.base.rank s then v s' (up m s a) else 0))
    fun _ _ => 0

/-- `g` reads the values after a move only: at situations of a lower rank.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data
* `g`: the value after an action, from the later values

The result is a proposition. -/
def ReadsAfter (g : Sit ι St → Ar → (Sit ι St → ℝ) → ℝ) : Prop :=
  ∀ s, N.Moves s → ∀ a ∈ N.base.menuAt s, ∀ v v' : Sit ι St → ℝ,
    (∀ s', N.base.rank s' < N.base.rank s → v s' = v' s') → g s a v = g s a v'

variable {N} {up : M → Sit ι St → Ar → M} {edge : Sit ι St → ℝ} {wrap : Sit ι St → ℝ → ℝ}
  {g : Sit ι St → Ar → (Sit ι St → ℝ) → ℝ} {q q' : M → Sit ι St → Ar → ℝ}

/-- The equation that defines the number.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `edge`, `wrap`, `g`, `q`: as in `valueMem`
* `s`: the situation
* `m`: the memory

The result is an equation. -/
theorem valueMem_eq (s : Sit ι St) (m : M) :
    N.valueMem up edge wrap g q s m = match N.base.hand s with
      | some μ => Meas.expect μ fun s' =>
          if N.base.rank s' < N.base.rank s then N.valueMem up edge wrap g q s' m else 0
      | none => if N.base.atEdge s then edge s else
          wrap s (meanAct (N.base.menuAt s) (q m s) fun a => g s a fun s' =>
            if N.base.rank s' < N.base.rank s then N.valueMem up edge wrap g q s' (up m s a)
              else 0) := by
  refine congrFun (rankFix_eq (fun s v v' h => funext fun m => ?_) _ s) m
  have h1 : ∀ m', (fun s' => if N.base.rank s' < N.base.rank s then v s' m' else 0) =
      fun s' => if N.base.rank s' < N.base.rank s then v' s' m' else 0 :=
    fun m' => funext fun s' => by
    split_ifs with hs'
    · rw [h s' hs']
    · rfl
  simp only [h1]

/-- The number where the play ends.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `edge`, `wrap`, `g`, `q`: as in `valueMem`
* `s`, `hs`, `he`: a situation at the end of the play
* `m`: the memory

The result is an equation. -/
theorem valueMem_edge {s : Sit ι St} (hs : N.base.hand s = none) (he : N.base.atEdge s = true)
    (m : M) : N.valueMem up edge wrap g q s m = edge s := by
  rw [valueMem_eq, hs]
  simp only [he, ite_true]

/-- The number at a hand-over.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `edge`, `wrap`, `g`, `q`: as in `valueMem`
* `hN`: the hierarchy is lawful
* `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law
* `m`: the memory

The result is an equation. -/
theorem valueMem_hand (hN : N.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) (m : M) : N.valueMem up edge wrap g q s m =
      Meas.expect μ fun s' => N.valueMem up edge wrap g q s' m := by
  rw [valueMem_eq, hμ]
  exact Meas.expect_congr fun s' hs' => ite_eq_left (hN.hand s μ hμ s' hs')

/-- The number at a move.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `edge`, `wrap`, `g`, `q`: as in `valueMem`
* `hg`: the value after an action reads later situations only
* `s`, `hs`: a situation where the robot chooses
* `m`: the memory

The result is an equation. -/
theorem valueMem_move (hg : N.ReadsAfter g) {s : Sit ι St} (hs : N.Moves s) (m : M) :
    N.valueMem up edge wrap g q s m = wrap s (meanAct (N.base.menuAt s) (q m s) fun a =>
      g s a fun s' => N.valueMem up edge wrap g q s' (up m s a)) := by
  rw [valueMem_eq, hs.1]
  simp only [hs.2, Bool.false_eq_true, ite_false]
  exact congrArg _ (Finset.sum_congr rfl fun a ha => congrArg (q m s a * ·)
    (hg s hs a ha _ _ fun s' h => ite_eq_left h))

/-- **For a robot that does not read the memory** it is the number that is computed backwards
without one.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `edge`, `wrap`, `g`: as in `valueMem`
* `hN`: the hierarchy is lawful
* `hg`: the value after an action reads later situations only
* `p`: a behaviour that does not read the memory
* `s`: the situation
* `m`: the memory

The result is an equation. -/
theorem valueMem_plain (hN : N.Ok) (hg : N.ReadsAfter g) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    ∀ m : M, N.valueMem up edge wrap g (fun _ => p) s m =
      N.back edge (fun q s v => wrap s (meanAct (N.base.menuAt s) q fun a => g s a v)) p s := by
  refine hier_induction hN (T := fun s => ∀ m : M, N.valueMem up edge wrap g (fun _ => p) s m =
      N.back edge (fun q s v => wrap s (meanAct (N.base.menuAt s) q fun a => g s a v)) p s)
    (fun s μ hμ ih m => ?_) (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · rw [valueMem_hand hN hμ m, back_hand hN _ _ p hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs' m
  · rw [valueMem_edge hs he m, back_edge _ _ p hs he]
  · rw [valueMem_move hg hs m, back_move _ _ p hs]
    exact congrArg _ (Finset.sum_congr rfl fun a ha => congrArg (p s a * ·)
      (hg s hs a ha _ _ fun s' h => (ih s' h _).trans (ite_eq_left h).symm))

/-- **The number reads only what the robot does with the contents that the memory can have.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `up`: how the memory changes after a choice, given the situation and the action (implicit)
* `edge`, `wrap`, `g`: as in `valueMem`
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `q'`: another behaviour (implicit)
* `hN`: the hierarchy is lawful
* `hg`: the value after an action reads later situations only
* `I`, `hI`: which contents of the memory are admissible; the memory stays admissible after each
  action that can come out
* `n`, `hq`: the two behaviours agree in situations of a rank below `n`, for admissible contents
* `s`: the situation

The result is an equation. -/
theorem valueMem_congr (hN : N.Ok) (hg : N.ReadsAfter g) {I : M → Prop} {n : ℕ}
    (hq : ∀ m s, I m → N.Moves s → N.base.rank s < n → q m s = q' m s)
    (hI : ∀ m s, I m → N.Moves s → N.base.rank s < n → ∀ a ∈ N.base.menuAt s, q m s a ≠ 0 →
      I (up m s a)) (s : Sit ι St) : N.base.rank s < n → ∀ m, I m →
        N.valueMem up edge wrap g q s m = N.valueMem up edge wrap g q' s m := by
  refine hier_induction hN (T := fun s => N.base.rank s < n → ∀ m, I m →
      N.valueMem up edge wrap g q s m = N.valueMem up edge wrap g q' s m)
    (fun s μ hμ ih hn m hm => ?_) (fun s hs he _ m _ => ?_) (fun s hs ih hn m hm => ?_) s
  · rw [valueMem_hand hN hμ m, valueMem_hand hN hμ m]
    exact Meas.expect_congr fun s' hs' => ih s' hs' ((hN.hand s μ hμ s' hs').trans hn) m hm
  · rw [valueMem_edge hs he m, valueMem_edge hs he m]
  · rw [valueMem_move hg hs m, valueMem_move hg hs m]
    refine congrArg _ (Finset.sum_congr rfl fun a ha => ?_)
    by_cases h0 : q m s a = 0
    · rw [← hq m s hm hs hn, h0, zero_mul, zero_mul]
    · rw [← hq m s hm hs hn]
      exact congrArg (q m s a * ·) (hg s hs a ha _ _ fun s' h =>
        ih s' h (h.trans hn) _ (hI m s hm hs hn a ha h0))

/-! ### Exactly one behaviour fits its own forecast -/

variable (N) in
/-- **The robot chooses softly by a score that reads its own behaviour**, among the actions that the
memory allows.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data
* `I`: which contents of the memory are admissible
* `menu`: what the robot can take, for a content of the memory and a situation
* `score`: the score of an action; it may read the whole behaviour, the content of the memory and
  the situation
* `q`: the robot's behaviour, for each content of its memory

The result is a proposition. -/
def Foresees (I : M → Prop) (menu : M → Sit ι St → Finset Ar)
    (score : (M → Sit ι St → Ar → ℝ) → M → Sit ι St → Ar → ℝ) (q : M → Sit ι St → Ar → ℝ) : Prop :=
  ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (menu m s).toList ∧ ∀ a ∈ menu m s,
    q m s a = Real.exp (score q m s a) / ∑ c ∈ menu m s, Real.exp (score q m s c)

variable (N) in
/-- **The score reads later choices only**, those that can come after an admissible content of the
memory.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data
* `I`, `menu`, `score`: as in `Foresees`

The result is a proposition. -/
def Later (I : M → Prop) (menu : M → Sit ι St → Finset Ar)
    (score : (M → Sit ι St → Ar → ℝ) → M → Sit ι St → Ar → ℝ) : Prop :=
  ∀ q q' : M → Sit ι St → Ar → ℝ, (∀ m s, I m → N.Moves s → q m s ∈ lawsOn (menu m s).toList) →
    ∀ m s, I m → N.Moves s → (∀ m' s', I m' → N.Moves s' → N.base.rank s' < N.base.rank s →
      q m' s' = q' m' s') → ∀ a ∈ menu m s, score q m s a = score q' m s a

/-- **Exactly one behaviour fits its own forecast**, if the memory after a choice does not depend on
the probabilities of the choice: the score then reads later choices only.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `I`: which contents of the memory are admissible (implicit)
* `menu`, `score`: as in `Foresees`
* `hm`: the robot can always take something
* `hs`: the score reads later choices only

The result is exactly one behaviour. -/
theorem foresees_exactly_one {I : M → Prop} {menu : M → Sit ι St → Finset Ar}
    {score : (M → Sit ι St → Ar → ℝ) → M → Sit ι St → Ar → ℝ}
    (hm : ∀ m s, I m → N.Moves s → (menu m s).Nonempty) (hs : N.Later I menu score) :
    ∃ q, N.Foresees I menu score q ∧
      ∀ q', N.Foresees I menu score q' → ∀ m s, I m → N.Moves s → q' m s = q m s := by
  let R : StepRule (M × Sit ι St) Ar :=
    { rank := fun x => N.base.rank x.2
      moves := fun x => I x.1 ∧ N.Moves x.2
      menu := fun x => (menu x.1 x.2).toList
      score := fun p x a => score (fun m s => p (m, s)) x.1 x.2 a }
  have key : ∀ q : M → Sit ι St → Ar → ℝ,
      N.Foresees I menu score q ↔ R.Follows fun x => q x.1 x.2 := fun q => by
    refine ⟨fun h x hx => ?_, fun h m s hm hs => ?_⟩
    · obtain ⟨h1, h2⟩ := h x.1 x.2 hx.1 hx.2
      exact ⟨h1, fun a ha => (h2 a (Finset.mem_toList.1 ha)).trans
        (congrArg _ (Finset.sum_map_toList _ _).symm)⟩
    · obtain ⟨h1, h2⟩ := h (m, s) ⟨hm, hs⟩
      exact ⟨h1, fun a ha => (h2 a (Finset.mem_toList.2 ha)).trans
        (congrArg _ (Finset.sum_map_toList _ _))⟩
  obtain ⟨p, hp, hu⟩ := StepRule.exactly_one (R := R)
    (fun x hx h => absurd (Finset.toList_eq_nil.1 h)
      (Finset.nonempty_iff_ne_empty.1 (hm x.1 x.2 hx.1 hx.2)))
    (fun x _ => Finset.nodup_toList _)
    (fun p p' hp _ x hx h a ha => hs (fun m s => p (m, s)) (fun m s => p' (m, s))
      (fun m s h1 h2 => hp (m, s) ⟨h1, h2⟩) x.1 x.2 hx.1 hx.2
        (fun m' s' h1 h2 h3 => h (m', s') ⟨h1, h2⟩ h3) a (Finset.mem_toList.1 ha))
  exact ⟨fun m s => p (m, s), (key _).2 hp, fun q' hq' m s h1 h2 =>
    hu _ ((key q').1 hq') (m, s) ⟨h1, h2⟩⟩

/-! ### Hard limits -/

/-- **What is left after an action**: the robot pays for the action that it takes.

* `Ar`, `ι`, `J`, `St`: the robot's actions, the names of the models, the names of the limits, the
  states of each model (implicit)
* `y`: what each action costs in each account
* `m`: what is left in each account
* `s`: the situation
* `a`: the action

The result is what is left in each account. -/
def spend (y : J → Sit ι St → Ar → ℝ) (m : J → ℝ) (s : Sit ι St) (a : Ar) : J → ℝ :=
  fun j => m j - y j s a

variable (N) in
open Classical in
/-- **The actions that the robot can afford**: none costs more than what is left.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data
* `y`: what each action costs in each account
* `m`: what is left in each account
* `s`: the situation

The result is a finite set of actions. -/
noncomputable def affordable (y : J → Sit ι St → Ar → ℝ) (m : J → ℝ) (s : Sit ι St) : Finset Ar :=
  (N.base.menuAt s).filter fun a => ∀ j, y j s a ≤ m j

/-- Some action is affordable if some action costs nothing.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`, `y`, `s`, `m`: as in `affordable`
* `hy`: some action costs nothing
* `hm`: no account is overdrawn

The result says that the robot can afford some action. -/
theorem affordable_nonempty {y : J → Sit ι St → Ar → ℝ} {s : Sit ι St}
    (hy : ∃ a ∈ N.base.menuAt s, ∀ j, y j s a ≤ 0) {m : J → ℝ} (hm : ∀ j, 0 ≤ m j) :
    (N.affordable y m s).Nonempty := by
  classical
  obtain ⟨a, ha, h⟩ := hy
  exact ⟨a, Finset.mem_filter.2 ⟨ha, fun j => (h j).trans (hm j)⟩⟩

/-- Probabilities on the affordable actions are probabilities on the menu, and leave no account
below zero.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`, `y`, `m`, `s`: as in `affordable`
* `p`, `hp`: a lottery over the actions that the robot can afford

The result says that it is a lottery on the menu whose actions are all paid for. -/
theorem laws_affordable {y : J → Sit ι St → Ar → ℝ} {m : J → ℝ} {s : Sit ι St} {p : Ar → ℝ}
    (hp : p ∈ lawsOn (N.affordable y m s).toList) : p ∈ lawsOn (N.base.menuAt s).toList ∧
      ∀ a ∈ N.base.menuAt s, p a ≠ 0 → ∀ j, y j s a ≤ m j := by
  classical
  have h0 : ∀ a, a ∉ N.affordable y m s → p a = 0 := fun a h =>
    hp.2.1 a fun h' => h (Finset.mem_toList.1 h')
  refine ⟨⟨hp.1, fun a h => h0 a fun h' =>
    h (Finset.mem_toList.2 (Finset.mem_filter.1 h').1), ?_⟩, fun a _ h => ?_⟩
  · have h3 := hp.2.2
    rw [Finset.sum_map_toList] at h3 ⊢
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun a _ h => h0 a h).symm.trans h3
  · by_contra h'
    exact h (h0 a fun h2 => h' (Finset.mem_filter.1 h2).2)

/-- A robot that chooses among the affordable actions keeps to what it has left.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data (implicit)
* `y`: what each action costs in each account (implicit)
* `score`: the score; it may read the whole behaviour, what is left, and the situation (implicit)
* `q`, `h`: a behaviour that fits its own forecast

The result says that no action that can come out overdraws an account. -/
theorem Foresees.covered {y : J → Sit ι St → Ar → ℝ}
    {score : ((J → ℝ) → Sit ι St → Ar → ℝ) → (J → ℝ) → Sit ι St → Ar → ℝ}
    {q : (J → ℝ) → Sit ι St → Ar → ℝ}
    (h : N.Foresees (fun m => ∀ j, 0 ≤ m j) (N.affordable y) score q) : N.Covered y q :=
  fun m s hm hs => laws_affordable (h m s hm hs).1

/-- **With hard limits exactly one behaviour fits its own forecast**, if some action costs nothing
in every situation, and it never takes from an account more than what is left.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the accounts, the states of each model (implicit)
* `N`: the data (implicit)
* `y`: what each action costs in each account (implicit)
* `hy`: in each situation some action costs nothing in any account
* `score`: the score; it may read the whole behaviour, what is left, and the situation (implicit)
* `hs`: the score reads later choices only

The result is exactly one behaviour. -/
theorem foresees_covered {y : J → Sit ι St → Ar → ℝ}
    (hy : ∀ s, N.Moves s → ∃ a ∈ N.base.menuAt s, ∀ j, y j s a ≤ 0)
    {score : ((J → ℝ) → Sit ι St → Ar → ℝ) → (J → ℝ) → Sit ι St → Ar → ℝ}
    (hs : N.Later (fun m => ∀ j, 0 ≤ m j) (N.affordable y) score) :
    ∃ q, (N.Foresees (fun m => ∀ j, 0 ≤ m j) (N.affordable y) score q ∧ N.Covered y q) ∧
      ∀ q', N.Foresees (fun m => ∀ j, 0 ≤ m j) (N.affordable y) score q' →
        ∀ m s, (∀ j, 0 ≤ m j) → N.Moves s → q' m s = q m s := by
  obtain ⟨q, h1, h2⟩ := foresees_exactly_one (I := fun m : J → ℝ => ∀ j, 0 ≤ m j)
    (menu := N.affordable y) (fun m s hm h => affordable_nonempty (hy s h) hm) hs
  exact ⟨q, ⟨h1, h1.covered⟩, h2⟩

end OpenHier

end SafeAgents
