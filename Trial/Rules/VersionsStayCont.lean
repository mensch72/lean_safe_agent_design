import Trial.Rules.VersionsStay

/-!
# The best chance that a play never ends badly depends continuously on what stays possible

`Trial/Rules/VersionsStay.lean` defines the best chance `G.stay x s` that a play never ends in a bad
situation, where situations recur. This file proves that it depends continuously on the parameter
`x`, if the parameter changes only how likely things are and not what is possible at all
(`StayGame.SameReach`, `stay_continuous`). An example of such a parameter is a policy of another
player that gives every action at least some fixed positive probability.

**Why.** The chance is a limit of continuous functions that fall, so it cannot jump up from below
(it is upper semicontinuous). For the other direction look at one parameter `x₀` and at the choices
that are best there. If the player keeps to these choices for every `x`, the chance is continuous
(`only_continuous`): let `Z` be the situations where it is 1. From them the play cannot end badly,
whatever the parameter is. From every other situation it can, so the play does not stay outside `Z`
for ever, and the chance outside `Z` is the only solution of a linear system. The best chance is at
least this one, with equality at `x₀`.
-/

namespace SafeAgents.Constrained

open Responsibility (lmax le_lmax lmax_le exists_lmax_eq)

variable {S B X : Type} [TopologicalSpace X] {G : StayGame S B X}

namespace StayGame

/-- **What is possible does not depend on the parameter**: if a function that is not negative has
the mean 0 after a choice, then it is 0 wherever the play may go next, for every parameter.

* `S`, `B`, `X`: the situations, the choices, the parameters (implicit)
* `G`: the play

The result is a proposition. In it `f` is the function, and `g` any other one that is 0 where `f` is
0; its mean is then 0 for every parameter `y`. -/
def SameReach {X : Type} (G : StayGame S B X) : Prop :=
  ∀ x y, ∀ s ∈ G.on, G.ends s = false → ∀ b ∈ G.menu s, ∀ f g : S → ℝ,
    (∀ s' ∈ G.on, 0 ≤ f s') → (∀ s' ∈ G.on, f s' = 0 → g s' = 0) → G.next x b f s = 0 →
      G.next y b g s = 0

/-- **The mean of the indicator of a set that carries everything is 1.** If `u` has values at most 1
and its mean is 1, then the play goes on where `u` is 1, for every parameter.

* `S`, `B`, `X`, `[TopologicalSpace X]`: the situations, the choices, the parameters and their
  topology (implicit)
* `G`, `h`, `hR`: the play, its laws, and that the parameter does not change what is possible (the
  first implicit)
* `x`, `y`: two parameters
* `s`, `hs`, `he`, `b`, `hb`: a situation that matters, before the end, and a choice (`s`, `b`
  implicit)
* `u`, `hu`, `h1`: values at most 1 whose mean is 1 for the first parameter (`u` implicit)
* `v`, `hv`: a function that is 1 wherever `u` is 1 (`v` implicit)

The result: the mean of `v` is 1 for the second parameter. -/
theorem Ok.sure (h : G.Ok) (hR : G.SameReach) (x y : X) {s : S} (hs : s ∈ G.on)
    (he : G.ends s = false) {b : B} (hb : b ∈ G.menu s) {u : S → ℝ}
    (hu : ∀ s' ∈ G.on, u s' ≤ 1) (h1 : G.next x b u s = 1)
    {v : S → ℝ} (hv : ∀ s' ∈ G.on, u s' = 1 → v s' = 1) : G.next y b v s = 1 := by
  have key : ∀ (z : X) (f : S → ℝ), G.next z b (fun s' => 1 - f s') s = 1 - G.next z b f s :=
    fun z f => by
      have e := h.lin z s hs he b hb (-1) f fun _ => 1
      rw [h.one z s hs he b hb] at e
      have e' : (fun s => -1 * f s + 1) = fun s => 1 - f s := funext fun s => by ring
      rw [e'] at e
      rw [e]
      ring
  have h2 := hR x y s hs he b hb (fun s' => 1 - u s') (fun s' => 1 - v s')
    (fun s' hs' => sub_nonneg.2 (hu s' hs')) (fun s' hs' h0 => by
      rw [hv s' hs' (sub_eq_zero.1 h0).symm, sub_self]) (by rw [key, h1, sub_self])
  rw [key] at h2
  linarith

/-- The chances after `k` steps depend continuously on the parameter.

* `S`, `B`, `X`, `[TopologicalSpace X]`: the situations, the choices, the parameters and their
  topology (implicit)
* `G`, `h`: the play and its laws (the first implicit)
* `k`: the number of steps
* `s`: a situation that matters

The result is continuity at every situation that matters. -/
theorem within_continuous (h : G.Ok) (k : ℕ) :
    ∀ s ∈ G.on, Continuous fun x => G.within x k s := by
  induction k with
  | zero => exact fun _ _ => continuous_const
  | succ k ih =>
    intro s hs
    show Continuous fun x => G.step x (G.within x k) s
    unfold step
    cases he : G.ends s with
    | true => exact continuous_const
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact (continuous_lminmax fun b hb => h.cont s hs he b hb _ ih).2

/-! ### One choice in each situation -/

section Only

variable (h : G.Ok) (hR : G.SameReach) (h1 : ∀ s ∈ G.on, G.ends s = false → ∃ b, G.menu s = [b])

omit [TopologicalSpace X] in
include h1 in
/-- With one choice in each situation the step is the mean.

* `S`, `B`, `X`: the situations, the choices, the parameters (implicit)
* `G`: the play (implicit)
* `h1`: there is one choice in each situation before the end
* `x`, `u`: the parameter and the values
* `s`, `hs`, `he`: a situation that matters, before the end (`s` implicit)

The result is that choice, with the step for all parameters and values. -/
theorem step_only {s : S} (hs : s ∈ G.on) (he : G.ends s = false) :
    ∃ b ∈ G.menu s, ∀ (x : X) (u : S → ℝ), G.step x u s = G.next x b u s := by
  obtain ⟨b, hb⟩ := h1 s hs he
  refine ⟨b, by rw [hb]; exact List.mem_singleton.2 rfl, fun x u => ?_⟩
  unfold step
  rw [he, hb]
  rfl

include h hR h1 in
/-- **Where the chance is 1 for one parameter, it is 1 for all.**

* `S`, `B`, `X`, `[TopologicalSpace X]`: the situations, the choices, the parameters and their
  topology (implicit)
* `G`, `h`, `hR`, `h1`: the play, its laws, that the parameter does not change what is possible, and
  that there is one choice in each situation (the first implicit)
* `x₀`, `x`: two parameters
* `s`, `hs`, `hz`: a situation where the chance is 1 for the first (`s` implicit)

The result is an equation. -/
theorem stay_sure (x₀ x : X) {s : S} (hs : s ∈ G.on) (hz : G.stay x₀ s = 1) : G.stay x s = 1 := by
  classical
  refine le_antisymm (stay_range h x s hs).2 ?_
  have key := le_stay h x (v := fun s => if G.stay x₀ s = 1 then 1 else 0)
    (fun s _ => by split_ifs <;> norm_num) fun s hs => ?_
  · have := key s hs
    simp only [hz, ite_true] at this
    exact this
  · by_cases hz' : G.stay x₀ s = 1
    · simp only [hz', ite_true]
      have e := stay_step h x₀ s hs
      rw [hz'] at e
      cases he : G.ends s with
      | true =>
        unfold step at e ⊢
        rw [he] at e ⊢
        exact e.le
      | false =>
        obtain ⟨b, hb, hstep⟩ := step_only h1 hs he
        rw [hstep] at e ⊢
        exact (h.sure hR x₀ x hs he hb (fun s' hs' => (stay_range h x₀ s' hs').2) e.symm
          fun s' _ hu => ite_eq_left hu).ge
    · simp only [hz', ite_false]
      refine (step_range h x (fun s _ => ?_) hs).1
      split_ifs <;> norm_num

include h hR h1 in
/-- **Outside the situations with the chance 1 the play does not stay for ever**: if a function is
its own mean there, counted as 0 on the others and at the end, then it is 0.

* `S`, `B`, `X`, `[TopologicalSpace X]`: the situations, the choices, the parameters and their
  topology (implicit)
* `G`, `h`, `hR`, `h1`: the play, its laws, that the parameter does not change what is possible, and
  that there is one choice in each situation (the first implicit)
* `x₀`, `x`: the parameter for which the situations with the chance 1 are read, and another one
* `f`, `h0`, `h2`: the function; it is 0 where the chance is 1 and where the play ends, and
  elsewhere it is its own mean (`f` implicit)
* `s`: a situation that matters

The result: the function is 0 at every situation that matters. -/
theorem only_zero (x₀ x : X) {f : S → ℝ}
    (h0 : ∀ s ∈ G.on, G.stay x₀ s = 1 ∨ G.ends s = true → f s = 0)
    (h2 : ∀ s ∈ G.on, G.stay x₀ s ≠ 1 → G.ends s = false → f s = G.step x f s) :
    ∀ s ∈ G.on, f s = 0 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨s₀, hs₀, hf⟩ := hne
  obtain ⟨s₁, hs₁, hmax⟩ := Finset.exists_max_image G.on (fun s => |f s|) ⟨s₀, hs₀⟩
  set M := |f s₁| with hM
  have hM0 : 0 < M := (abs_pos.2 hf).trans_le (hmax s₀ hs₀)
  -- the situations where the function is greatest are not left
  have key : ∀ s ∈ G.on, |f s| = M → G.stay x₀ s ≠ 1 ∧ ∃ b ∈ G.menu s, G.ends s = false ∧
      (∀ y u, G.step y u s = G.next y b u s) ∧
        G.next x₀ b (fun s' => if |f s'| = M then 1 else 0) s = 1 := fun s hs hsM => by
    have hz : ¬(G.stay x₀ s = 1 ∨ G.ends s = true) := fun hz => by
      rw [h0 s hs hz, abs_zero] at hsM
      exact hM0.ne hsM
    push Not at hz
    have he : G.ends s = false := by simpa using hz.2
    obtain ⟨b, hb, hstep⟩ := step_only h1 hs he
    refine ⟨hz.1, b, hb, he, hstep, ?_⟩
    have e := h2 s hs hz.1 he
    rw [hstep] at e
    have hlin : ∀ c : ℝ, G.next x b (fun s' => c * f s') s = c * G.next x b f s := fun c => by
      have := h.lin x s hs he b hb c f fun _ => 0
      simp only [add_zero, h.zero x hs he hb] at this
      exact this
    -- the mean of `|f| / M` is 1
    have h3 : G.next x b (fun s' => |f s'| / M) s = 1 := by
      refine le_antisymm ?_ ?_
      · rw [← h.one x s hs he b hb]
        exact h.mono x s hs he b hb _ _ fun s' hs' => (div_le_one hM0).2 (hmax s' hs')
      · rcases abs_choice (f s) with h4 | h4
        · have h5 : G.next x b (fun s' => M⁻¹ * f s') s = 1 := by
            rw [hlin, ← e, ← h4, hsM, inv_mul_cancel₀ hM0.ne']
          rw [← h5]
          refine h.mono x s hs he b hb _ _ fun s' _ => ?_
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (inv_nonneg.2 hM0.le)
        · have h5 : G.next x b (fun s' => -M⁻¹ * f s') s = 1 := by
            rw [hlin, ← e, neg_mul, ← mul_neg, ← h4, hsM, inv_mul_cancel₀ hM0.ne']
          rw [← h5]
          refine h.mono x s hs he b hb _ _ fun s' _ => ?_
          rw [div_eq_inv_mul, neg_mul, ← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_le_abs _) (inv_nonneg.2 hM0.le)
    exact h.sure hR x x₀ hs he hb (fun s' hs' => (div_le_one hM0).2 (hmax s' hs')) h3
      fun s' _ hu => ite_eq_left ((div_eq_one_iff_eq hM0.ne').1 hu)
  -- so the chance is 1 there
  have h3 := le_stay h x₀ (v := fun s => if |f s| = M then 1 else 0)
    (fun s _ => by split_ifs <;> norm_num) (fun s hs => by
      by_cases hsM : |f s| = M
      · obtain ⟨_, b, _, _, hstep, hb1⟩ := key s hs hsM
        rw [hstep, hb1]
        simp [hsM]
      · simp only [hsM, ite_false]
        refine (step_range h x₀ (fun s _ => ?_) hs).1
        split_ifs <;> norm_num) s₁ hs₁
  simp only [← hM, ite_true] at h3
  exact (key s₁ hs₁ rfl).1 (le_antisymm (stay_range h x₀ s₁ hs₁).2 h3)

include h hR h1 in
/-- **With one choice in each situation the chance is continuous.**

* `S`, `B`, `X`, `[TopologicalSpace X]`: the situations, the choices, the parameters and their
  topology (implicit)
* `G`, `h`, `hR`, `h1`: the play, its laws, that the parameter does not change what is possible, and
  that there is one choice in each situation (the first implicit)
* `s`: a situation that matters

The result is continuity in the parameter at every situation that matters. -/
theorem only_continuous : ∀ s ∈ G.on, Continuous fun x => G.stay x s := by
  classical
  intro s hs
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact continuous_of_const fun x => (hX.false x).elim
  -- the situations with the chance 1, and the linear system on the others
  let z : S → Prop := fun s => G.stay x₀ s = 1
  let cut : (S → ℝ) → S → ℝ := fun f s => if z s then 0 else f s
  let T : X → (S → ℝ) → S → ℝ := fun x f s =>
    if z s ∨ G.ends s = true then 0 else G.step x (cut f) s
  let r : X → S → ℝ := fun x s =>
    if z s then 1 else if G.ends s = true then 0 else G.step x (fun s => if z s then 1 else 0) s
  have hT : ∀ x, OpenHier.LinearOn G.on (T x) := fun x => {
    lin := fun c f g s hs => by
      by_cases hz : z s ∨ G.ends s = true
      · simp only [T, hz, ite_true, mul_zero, add_zero]
      · have he : G.ends s = false := by
          push Not at hz
          simpa using hz.2
        obtain ⟨b, hb, hstep⟩ := step_only h1 hs he
        simp only [T, hz, ite_false, hstep]
        rw [← h.lin x s hs he b hb]
        refine congrArg (fun u => G.next x b u s) (funext fun s' => ?_)
        simp only [cut]
        split_ifs <;> ring
    loc := fun f g hfg s hs => by
      by_cases hz : z s ∨ G.ends s = true
      · simp only [T, hz, ite_true]
      · simp only [T, hz, ite_false]
        have e : ∀ s' ∈ G.on, cut f s' = cut g s' := fun s' hs' => by
          simp only [cut, hfg s' hs']
        exact le_antisymm (step_mono h x (fun s' hs' => (e s' hs').le) hs)
          (step_mono h x (fun s' hs' => (e s' hs').ge) hs)
    zero := fun f hf => by
      have hz0 : ∀ s ∈ G.on, z s ∨ G.ends s = true → f s = 0 := fun s hs hz => by
        rw [hf s hs]
        simp only [T, hz, ite_true]
      refine only_zero h hR h1 x₀ x hz0 fun s hs hz he => ?_
      have hz' : ¬(z s ∨ G.ends s = true) := by
        rintro (hz' | he')
        · exact hz hz'
        · rw [he] at he'
          exact Bool.noConfusion he'
      have e : ∀ s' ∈ G.on, cut f s' = f s' := fun s' hs' => by
        by_cases hs'z : z s'
        · simp only [cut, hs'z, ite_true, hz0 s' hs' (Or.inl hs'z)]
        · simp only [cut, hs'z, ite_false]
      have e2 := hf s hs
      simp only [T, hz', ite_false] at e2
      rw [e2]
      exact le_antisymm (step_mono h x (fun s' hs' => (e s' hs').le) hs)
        (step_mono h x (fun s' hs' => (e s' hs').ge) hs) }
  have hTc : ∀ f, ∀ s ∈ G.on, Continuous fun x => T x f s := fun f s hs => by
    by_cases hz : z s ∨ G.ends s = true
    · simp only [T, hz, ite_true]
      exact continuous_const
    · have he : G.ends s = false := by
        push Not at hz
        simpa using hz.2
      obtain ⟨b, hb, hstep⟩ := step_only h1 hs he
      simp only [T, hz, ite_false, hstep]
      exact h.cont s hs he b hb (fun _ => cut f) fun _ _ => continuous_const
  have hrc : ∀ s ∈ G.on, Continuous fun x => r x s := fun s hs => by
    by_cases hz : z s
    · simp only [r, hz, ite_true]
      exact continuous_const
    · cases he : G.ends s with
      | true =>
        simp only [r, hz, he, ite_true, ite_false]
        exact continuous_const
      | false =>
        obtain ⟨b, hb, hstep⟩ := step_only h1 hs he
        simp only [r, hz, he, Bool.false_eq_true, ite_false, hstep]
        exact h.cont s hs he b hb (fun _ s => if z s then 1 else 0) fun _ _ => continuous_const
  refine OpenHier.solution_continuous hT hTc hrc (v := fun x s => G.stay x s)
    (fun x s hs => ?_) s hs
  -- the chance solves the system
  by_cases hz : z s
  · have e := stay_sure h hR h1 x₀ x hs hz
    simp only [r, T, hz, true_or, ite_true, add_zero, e]
  · have e := stay_step h x s hs
    cases he : G.ends s with
    | true =>
      have e0 := stay_step h x₀ s hs
      unfold step at e e0
      rw [he] at e e0
      simp only [ite_true] at e e0
      cases hg : G.good s with
      | true =>
        rw [hg] at e0
        exact absurd e0 hz
      | false =>
        rw [hg] at e
        simp only [r, T, hz, he, or_true, ite_true, ite_false, add_zero]
        exact e
    | false =>
      obtain ⟨b, hb, hstep⟩ := step_only h1 hs he
      simp only [r, T, hz, he, Bool.false_eq_true, or_self, ite_false, hstep]
      rw [hstep] at e
      refine e.trans ?_
      have e2 := h.lin x s hs he b hb 1 (fun s => if z s then 1 else 0) (cut fun s => G.stay x s)
      rw [one_mul] at e2
      rw [← e2]
      have e3 : ∀ s' ∈ G.on, G.stay x s' = 1 * (if z s' then 1 else 0) +
          cut (fun s => G.stay x s) s' := fun s' hs' => by
        by_cases hz' : z s'
        · simp only [cut, hz', ite_true, stay_sure h hR h1 x₀ x hs' hz']
          norm_num
        · simp only [cut, hz', ite_false]
          ring
      exact le_antisymm (h.mono x s hs he b hb _ _ fun s' hs' => (e3 s' hs').le)
        (h.mono x s hs he b hb _ _ fun s' hs' => (e3 s' hs').ge)

end Only

/-! ### Any number of choices -/

/-- **The best chance that the play never ends badly depends continuously on the parameter**, if the
parameter does not change what is possible at all.

* `S`, `B`, `X`, `[TopologicalSpace X]`: the situations, the choices, the parameters and their
  topology (implicit)
* `G`, `h`, `hR`: the play, its laws, and that the parameter does not change what is possible (the
  first implicit)
* `s`: a situation that matters

The result is continuity in the parameter at every situation that matters. -/
theorem stay_continuous (h : G.Ok) (hR : G.SameReach) :
    ∀ s ∈ G.on, Continuous fun x => G.stay x s := by
  intro s₀ hs₀
  refine continuous_iff_lower_upperSemicontinuous.2 ⟨fun x₀ y hy => ?_,
    upperSemicontinuous_ciInf (fun x => ⟨0, by
      rintro _ ⟨k, rfl⟩
      exact (within_range h x k s₀ hs₀).1⟩) fun k =>
        (within_continuous h k s₀ hs₀).upperSemicontinuous⟩
  -- the choices that are best at `x₀`
  have hm : ∀ s, ∃ l : List B, s ∈ G.on → G.ends s = false →
      ∃ b ∈ G.menu s, l = [b] ∧ G.stay x₀ s = G.next x₀ b (G.stay x₀) s := fun s => by
    by_cases hs : s ∈ G.on ∧ G.ends s = false
    · obtain ⟨b, hb, e⟩ := exists_lmax_eq (fun b => G.next x₀ b (G.stay x₀) s)
        (h.menu_ne s hs.1 hs.2)
      refine ⟨[b], fun _ _ => ⟨b, hb, rfl, ?_⟩⟩
      rw [← e, stay_step h x₀ s hs.1]
      unfold step
      rw [hs.2]
      rfl
    · exact ⟨[], fun h1 h2 => (hs ⟨h1, h2⟩).elim⟩
  choose m hm using hm
  let K : StayGame S B X := { G with menu := m }
  have mem : ∀ s ∈ G.on, G.ends s = false → ∀ b ∈ m s, b ∈ G.menu s := fun s hs he b hb => by
    obtain ⟨c, hc, e, _⟩ := hm s hs he
    rw [e] at hb
    obtain rfl := List.mem_singleton.1 hb
    exact hc
  have hK : K.Ok := {
    menu_ne := fun s hs he => by
      obtain ⟨c, _, e, _⟩ := hm s hs he
      show m s ≠ []
      rw [e]
      exact List.cons_ne_nil _ _
    lin := fun x s hs he b hb => h.lin x s hs he b (mem s hs he b hb)
    one := fun x s hs he b hb => h.one x s hs he b (mem s hs he b hb)
    mono := fun x s hs he b hb => h.mono x s hs he b (mem s hs he b hb)
    cont := fun s hs he b hb => h.cont s hs he b (mem s hs he b hb) }
  have hKR : K.SameReach := fun x y s hs he b hb => hR x y s hs he b (mem s hs he b hb)
  have h1 : ∀ s ∈ K.on, K.ends s = false → ∃ b, K.menu s = [b] := fun s hs he => by
    obtain ⟨c, _, e, _⟩ := hm s hs he
    exact ⟨c, e⟩
  -- keeping to these choices is at most as good, for every parameter
  have below : ∀ x, K.stay x s₀ ≤ G.stay x s₀ := fun x =>
    le_stay h x (fun s hs => (stay_range hK x s hs).2) (fun s hs => by
      rw [stay_step hK x s hs]
      cases he : G.ends s with
      | true =>
        unfold step
        rw [he]
        exact le_rfl
      | false =>
        unfold step
        rw [he]
        exact lmax_le _ (hK.menu_ne s hs he) fun b hb =>
          le_lmax (fun b => G.next x b (K.stay x) s) (mem s hs he b hb)) s₀ hs₀
  -- and as good at `x₀`
  have same : G.stay x₀ s₀ ≤ K.stay x₀ s₀ :=
    le_stay hK x₀ (fun s hs => (stay_range h x₀ s hs).2) (fun s hs => by
      cases he : G.ends s with
      | true =>
        rw [stay_step h x₀ s hs]
        unfold step
        rw [he]
        exact le_rfl
      | false =>
        obtain ⟨b, _, e, e2⟩ := hm s hs he
        obtain ⟨b', hb', hstep⟩ := step_only h1 hs he
        have : b' = b := by
          have h3 : b' ∈ m s := hb'
          rw [e] at h3
          exact List.mem_singleton.1 h3
        rw [hstep, this]
        exact e2.le) s₀ hs₀
  exact (((only_continuous hK hKR h1 s₀ hs₀).tendsto x₀).eventually
    (lt_mem_nhds (hy.trans_le same))).mono fun x hx => lt_of_lt_of_le hx (below x)

end StayGame

end SafeAgents.Constrained
