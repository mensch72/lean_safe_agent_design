import SafeAgents.Rules.LinearOn
import SafeAgents.Rules.ProposalCont

/-!
# The best chance that a play never ends in a given set, where situations recur

One player makes choices on a finite set of situations in which situations may come back. The play
may end in some of them. The player wants that it does not end in a bad one. A play that goes on for
ever does not end in a bad situation. What happens depends on a parameter `x`, for example on the
policy of another player.

* **`StayGame.within`**: the best chance that the play has not ended badly after `k` steps.
* **`StayGame.stay`**: the limit for later and later `k`: the best chance that the play never ends
  badly.
* **`stay_step`**, **`le_stay`**: it solves the recursion "the greatest mean at the next situation,
  over the choices", and it is the greatest solution with values at most 1. The recursion alone may
  have several: a situation that leads back to itself for sure allows every value.

No time is counted here, so the chance need not depend continuously on the parameter
(`Trial/Rules/VersionsStayJump.lean`). It does if the parameter does not change what is possible at
all (`Trial/Rules/VersionsStayCont.lean`).

Definitions: `StayGame`, `StayGame.Ok`, `StayGame.step`, `StayGame.within`, `StayGame.stay`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax le_lmax lmax_le lmax_mono lmax_nonneg)

variable {S B X : Type}

/-- **A play on finitely many situations, in which one player chooses.**

* `S`: the situations
* `B`: what the player can choose
* `X`: the values of the parameter

The result is the type of such plays. -/
structure StayGame (S B X : Type) where
  /-- the situations that matter -/
  on : Finset S
  /-- the play ends here -/
  ends : S → Bool
  /-- if the play ends here, it does not end badly -/
  good : S → Bool
  /-- what the player can choose in a situation -/
  menu : S → List B
  /-- the mean of a function at the next situation, for a parameter and a choice -/
  next : X → B → (S → ℝ) → S → ℝ

namespace StayGame

/-- **The laws of such a play.**

* `S`, `B`, `X`: the situations, the choices, the parameters (implicit)
* `[TopologicalSpace X]`: the topology of the parameters
* `G`: the play

The result is a proposition on the situations that matter and where the play does not end. -/
structure Ok [TopologicalSpace X] (G : StayGame S B X) : Prop where
  /-- something can be chosen

  * `s`: the situation -/
  menu_ne : ∀ s ∈ G.on, G.ends s = false → G.menu s ≠ []
  /-- the mean is linear

  * `x`, `s`, `b`: the parameter, the situation and the choice
  * `c`, `f`, `g`: a number and two functions -/
  lin : ∀ x, ∀ s ∈ G.on, G.ends s = false → ∀ b ∈ G.menu s, ∀ (c : ℝ) (f g : S → ℝ),
    G.next x b (fun s => c * f s + g s) s = c * G.next x b f s + G.next x b g s
  /-- the mean of 1 is 1

  * `x`, `s`, `b`: the parameter, the situation and the choice -/
  one : ∀ x, ∀ s ∈ G.on, G.ends s = false → ∀ b ∈ G.menu s, G.next x b (fun _ => 1) s = 1
  /-- the mean grows with the function, and only the situations that matter are read

  * `x`, `s`, `b`: the parameter, the situation and the choice
  * `f`, `g`: two functions -/
  mono : ∀ x, ∀ s ∈ G.on, G.ends s = false → ∀ b ∈ G.menu s, ∀ f g : S → ℝ,
    (∀ s' ∈ G.on, f s' ≤ g s') → G.next x b f s ≤ G.next x b g s
  /-- the mean depends continuously on the parameter

  * `s`, `b`: the situation and the choice
  * `f`: a function for each parameter, continuous in the parameter -/
  cont : ∀ s ∈ G.on, G.ends s = false → ∀ b ∈ G.menu s, ∀ f : X → S → ℝ,
    (∀ s' ∈ G.on, Continuous fun x => f x s') → Continuous fun x => G.next x b (f x) s

variable (G : StayGame S B X)

/-- **One step of the recursion.**

* `S`, `B`, `X`: the situations, the choices, the parameters (implicit)
* `G`: the play
* `x`: the parameter
* `u`: the values at the next situations
* `s`: the situation

The result is a number: where the play ends, 1 or 0; else the greatest mean over the choices. -/
noncomputable def step (x : X) (u : S → ℝ) (s : S) : ℝ :=
  if G.ends s then (if G.good s then 1 else 0) else lmax (fun b => G.next x b u s) (G.menu s)

/-- **The best chance that the play has not ended badly after some steps.**

* `S`, `B`, `X`: the situations, the choices, the parameters (implicit)
* `G`: the play
* `x`: the parameter
* the number: how many steps are looked at
* the last argument: the situation

The result is a number between 0 and 1. -/
noncomputable def within (x : X) : ℕ → S → ℝ
  | 0 => fun _ => 1
  | k + 1 => G.step x (within x k)

/-- **The best chance that the play never ends badly**: the limit for later and later steps.

* `S`, `B`, `X`: the situations, the choices, the parameters (implicit)
* `G`: the play
* `x`: the parameter
* `s`: the situation

The result is a number between 0 and 1. -/
noncomputable def stay (x : X) (s : S) : ℝ := ⨅ k, G.within x k s

variable {G} [TopologicalSpace X]

/-! ### One step -/

/-- The mean of 0 is 0.

* `S`, `B`, `X`, `[TopologicalSpace X]`: as in `Ok` (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `x`, `s`, `hs`, `he`, `b`, `hb`: the parameter, a situation and a choice (`s`, `b` implicit)

The result is an equation. -/
theorem Ok.zero (h : G.Ok) (x : X) {s : S} (hs : s ∈ G.on) (he : G.ends s = false) {b : B}
    (hb : b ∈ G.menu s) : G.next x b (fun _ => 0) s = 0 := by
  have := h.lin x s hs he b hb 1 (fun _ => 0) fun _ => 0
  simp only [mul_zero, add_zero, one_mul] at this
  linarith

/-- One step grows with the values.

* `S`, `B`, `X`, `[TopologicalSpace X]`: as in `Ok` (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `x`: the parameter
* `u`, `v`, `huv`: two functions, the first at most the second (the first two implicit)
* `s`, `hs`: a situation that matters (the first implicit)

The result is an inequality. -/
theorem step_mono (h : G.Ok) (x : X) {u v : S → ℝ} (huv : ∀ s ∈ G.on, u s ≤ v s) {s : S}
    (hs : s ∈ G.on) : G.step x u s ≤ G.step x v s := by
  unfold step
  cases he : G.ends s with
  | true => exact le_rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact lmax_mono _ (h.menu_ne s hs he) fun b hb => h.mono x s hs he b hb u v huv

/-- One step adds at most what is added to the values.

* `S`, `B`, `X`, `[TopologicalSpace X]`: as in `Ok` (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `x`, `u`: the parameter and the values
* `c`, `hc`: what is added, not negative (the first implicit)
* `s`, `hs`: a situation that matters (the first implicit)

The result is an inequality. -/
theorem step_add (h : G.Ok) (x : X) (u : S → ℝ) {c : ℝ} (hc : 0 ≤ c) {s : S} (hs : s ∈ G.on) :
    G.step x (fun s => u s + c) s ≤ G.step x u s + c := by
  unfold step
  cases he : G.ends s with
  | true => exact le_add_of_nonneg_right hc
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine lmax_le _ (h.menu_ne s hs he) fun b hb => ?_
    have e := h.lin x s hs he b hb c (fun _ => 1) u
    rw [h.one x s hs he b hb, mul_one] at e
    have e' : (fun s => c + u s) = fun s => u s + c := funext fun s => add_comm _ _
    rw [e'] at e
    rw [e, add_comm]
    exact add_le_add (le_lmax (fun b => G.next x b u s) hb) le_rfl

/-- One step keeps the values between 0 and 1.

* `S`, `B`, `X`, `[TopologicalSpace X]`: as in `Ok` (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `x`: the parameter
* `u`, `hu`: values between 0 and 1 (the first implicit)
* `s`, `hs`: a situation that matters (the first implicit)

The result is a conjunction. -/
theorem step_range (h : G.Ok) (x : X) {u : S → ℝ} (hu : ∀ s ∈ G.on, 0 ≤ u s ∧ u s ≤ 1) {s : S}
    (hs : s ∈ G.on) : 0 ≤ G.step x u s ∧ G.step x u s ≤ 1 := by
  unfold step
  cases he : G.ends s with
  | true => cases G.good s <;> simp
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨lmax_nonneg _ (h.menu_ne s hs he) fun b hb => ?_,
      lmax_le _ (h.menu_ne s hs he) fun b hb => ?_⟩
    · rw [← h.zero x hs he hb]
      exact h.mono x s hs he b hb _ _ fun s' hs' => (hu s' hs').1
    · rw [← h.one x s hs he b hb]
      exact h.mono x s hs he b hb _ _ fun s' hs' => (hu s' hs').2

/-! ### After `k` steps, and never -/

/-- These chances lie between 0 and 1.

* `S`, `B`, `X`, `[TopologicalSpace X]`: as in `Ok` (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `x`, `k`: the parameter and the number of steps
* `s`: a situation that matters

The result is a conjunction for every situation that matters. -/
theorem within_range (h : G.Ok) (x : X) (k : ℕ) :
    ∀ s ∈ G.on, 0 ≤ G.within x k s ∧ G.within x k s ≤ 1 := by
  induction k with
  | zero => exact fun _ _ => ⟨zero_le_one, le_rfl⟩
  | succ k ih => exact fun s hs => step_range h x ih hs

/-- They fall with the number of steps.

* `S`, `B`, `X`, `[TopologicalSpace X]`: as in `Ok` (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `x`: the parameter
* `s`, `hs`: a situation that matters (the first implicit)

The result is that the sequence is antitone. -/
theorem within_antitone (h : G.Ok) (x : X) {s : S} (hs : s ∈ G.on) :
    Antitone fun k => G.within x k s := by
  have key : ∀ k, ∀ s ∈ G.on, G.within x (k + 1) s ≤ G.within x k s := fun k => by
    induction k with
    | zero => exact fun s hs => (within_range h x 1 s hs).2
    | succ k ih => exact fun s hs => step_mono h x ih hs
  exact antitone_nat_of_succ_le fun k => key k s hs

/-- The limit is at most each of them.

* `S`, `B`, `X`, `[TopologicalSpace X]`: as in `Ok` (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `x`, `k`: the parameter and the number of steps
* `s`, `hs`: a situation that matters (the first implicit)

The result is an inequality. -/
theorem stay_le_within (h : G.Ok) (x : X) (k : ℕ) {s : S} (hs : s ∈ G.on) :
    G.stay x s ≤ G.within x k s :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact (within_range h x k s hs).1⟩ k

/-- **What one step does not lower is at most the limit.** So the limit is the greatest solution of
the recursion with values at most 1.

* `S`, `B`, `X`, `[TopologicalSpace X]`: as in `Ok` (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `x`: the parameter
* `v`, `h1`, `h2`: values at most 1 that one step does not lower (the first implicit)
* `s`: a situation that matters

The result is an inequality for every situation that matters. -/
theorem le_stay (h : G.Ok) (x : X) {v : S → ℝ} (h1 : ∀ s ∈ G.on, v s ≤ 1)
    (h2 : ∀ s ∈ G.on, v s ≤ G.step x v s) : ∀ s ∈ G.on, v s ≤ G.stay x s := by
  have key : ∀ k, ∀ s ∈ G.on, v s ≤ G.within x k s := fun k => by
    induction k with
    | zero => exact h1
    | succ k ih => exact fun s hs => (h2 s hs).trans (step_mono h x ih hs)
  exact fun s hs => le_ciInf fun k => key k s hs

/-- The limit lies between 0 and 1.

* `S`, `B`, `X`, `[TopologicalSpace X]`: as in `Ok` (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `x`: the parameter
* `s`: a situation that matters

The result is a conjunction for every situation that matters. -/
theorem stay_range (h : G.Ok) (x : X) : ∀ s ∈ G.on, 0 ≤ G.stay x s ∧ G.stay x s ≤ 1 :=
  fun _ hs => ⟨le_ciInf fun k => (within_range h x k _ hs).1, stay_le_within h x 0 hs⟩

/-- **The limit solves the recursion.**

* `S`, `B`, `X`, `[TopologicalSpace X]`: as in `Ok` (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `x`: the parameter
* `s`: a situation that matters

The result is an equation for every situation that matters. -/
theorem stay_step (h : G.Ok) (x : X) : ∀ s ∈ G.on, G.stay x s = G.step x (G.stay x) s := by
  intro s hs
  refine le_antisymm (le_of_forall_pos_le_add fun c hc => ?_)
    (le_ciInf fun k => ?_)
  · -- after enough steps the chance is near its limit everywhere
    have h1 : ∀ᶠ k in Filter.atTop, ∀ s' ∈ G.on, G.within x k s' < G.stay x s' + c :=
      (Filter.eventually_all_finset G.on).2 fun s' hs' =>
        (tendsto_atTop_ciInf (within_antitone h x hs')
          ⟨0, by rintro _ ⟨k, rfl⟩; exact (within_range h x k s' hs').1⟩).eventually
            (gt_mem_nhds (lt_add_of_pos_right _ hc))
    obtain ⟨k, hk⟩ := h1.exists
    exact (stay_le_within h x (k + 1) hs).trans
      ((step_mono h x (fun s' hs' => (hk s' hs').le) hs).trans (step_add h x _ hc.le hs))
  · cases k with
    | zero => exact (step_range h x (stay_range h x) hs).2
    | succ k => exact step_mono h x (fun s' hs' => stay_le_within h x k hs') hs

end StayGame

end SafeAgents.Constrained
