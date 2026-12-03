import RevealingGoals.Bridge

/-!
# Further claims of Section 3

* Equation capability-def reduces to the recursion (Equation capability-recursion) for the
  state-set goal "reach `S_g` before the terminal set".
* The closed-loop empowerment dominates the open-loop and endpoint-state forms.
* The Markov-chain counterexample of Appendix A, inside the interaction model.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {S Ah : Type*} [Fintype S] [Fintype Ah] {T : ℕ}

/-- The point mass at `a` (a deterministic choice). -/
def pointMass {α : Type*} [Fintype α] (a : α) : FinProb α where
  p := fun x => if x = a then 1 else 0
  nonneg := fun x => by split_ifs <;> norm_num
  sum_one := by simp

/-! ### The capability recursion -/

/-- The current state as read off the masked state history at step `t`. -/
def curState (s₀ : S) (mx : Fin T → Option S) (t : Fin T) : S :=
  if h : t.val = 0 then s₀ else (mx ⟨t.val - 1, by omega⟩).getD s₀

/-- A Markov policy `π(· | s)`, as a history-dependent policy that reads only the current state. -/
def markovPolicy (s₀ : S) (π : S → FinProb Ah) : Policy S Ah T :=
  fun t _ mx => π (curState s₀ mx t)

/-- The truncated Bellman recursion (Equation capability-recursion) with `k` steps of the
window left: `C(s) = 1(s ∈ S_g) + 1(s ∉ S_g ∪ S⊤) γ E[C(s')]`, and `C(s) = 1(s ∈ S_g)` when
no step is left. -/
def capRec (κ : S → Ah → FinProb S) (π : S → FinProb Ah) (Sg stop : Finset S) (γ : ℝ) :
    ℕ → S → ℝ
  | 0, s => if s ∈ Sg then 1 else 0
  | k + 1, s =>
    (if s ∈ Sg then 1 else 0) +
      (if s ∉ Sg ∧ s ∉ stop then 1 else 0) * γ *
        ∑ a, (π s).p a * ∑ s', (κ s a).p s' * capRec κ π Sg stop γ k s'

/-- The trajectory goal "reach `Sg` before `stop`" (a first-outcome goal with one target). -/
def reachSat (Sg stop : Finset S) : Finset (Fin (T + 1) → S) :=
  firstOutcomeSat (𝒢 := Unit) (fun _ => Sg) stop ()

namespace Extras

/-! #### Discounted certificates of the goal "reach `Sg` before `stop`" -/

theorem discCert_eq_zero_of_not_mem {γ : ℝ} {Ξg : Finset (Fin (T + 1) → S)}
    {ξ : Fin (T + 1) → S} (h : ξ ∉ Ξg) : discCert γ Ξg ξ = 0 := by
  unfold discCert
  rw [ite_eq_right h, mul_zero]

/-- Membership in `reachSat`: the trajectory enters `Sg` at some time, and is outside `stop`
at every earlier time. -/
theorem mem_reachSat_iff (Sg stop : Finset S) (ξ : Fin (T + 1) → S) :
    ξ ∈ reachSat Sg stop ↔
      ∃ t : Fin (T + 1), ξ t ∈ Sg ∧ ∀ t' : Fin (T + 1), t' < t → ξ t' ∉ stop := by
  simp only [reachSat, firstOutcomeSat, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, fun t' h' => (h t' h').1⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ht, fun t' h' => ⟨h t' h', fun g' hg' => (hg' (Subsingleton.elim _ _)).elim⟩⟩

/-- A trajectory that starts in `Sg` is certified at time `0`. -/
theorem discCert_reach_of_head_mem (γ : ℝ) (Sg stop : Finset S) {ξ : Fin (T + 1) → S}
    (h : ξ 0 ∈ Sg) : discCert γ (reachSat Sg stop) ξ = 1 := by
  have hmem : ξ ∈ reachSat Sg stop :=
    (mem_reachSat_iff Sg stop ξ).2 ⟨0, h, fun t' ht' => absurd ht' (Fin.not_lt_zero t')⟩
  have hl : IsLeast {t : ℕ | ∃ h : t < T + 1, ξ ⟨t, h⟩ ∈ (fun _ : Unit => Sg) ()} 0 :=
    ⟨⟨Nat.succ_pos T, h⟩, fun n _ => Nat.zero_le n⟩
  rw [reachSat, discCert_firstOutcomeSat (fun _ : Unit => Sg) stop () γ hmem hl, pow_zero]

/-- A trajectory that starts in `stop \ Sg` fails the goal. -/
theorem discCert_reach_of_head_stop (γ : ℝ) (Sg stop : Finset S) {ξ : Fin (T + 1) → S}
    (h1 : ξ 0 ∉ Sg) (h2 : ξ 0 ∈ stop) : discCert γ (reachSat Sg stop) ξ = 0 := by
  apply discCert_eq_zero_of_not_mem
  rw [mem_reachSat_iff]
  rintro ⟨t, ht, hpre⟩
  have ht0 : t ≠ 0 := fun h => h1 (h ▸ ht)
  exact hpre 0 (Fin.pos_iff_ne_zero.2 ht0) h2

/-- With no step left, a trajectory that starts outside `Sg` fails the goal. -/
theorem discCert_reach_zero (γ : ℝ) (Sg stop : Finset S) {ξ : Fin (0 + 1) → S}
    (h1 : ξ 0 ∉ Sg) : discCert γ (reachSat Sg stop) ξ = 0 := by
  apply discCert_eq_zero_of_not_mem
  rw [mem_reachSat_iff]
  rintro ⟨t, ht, _⟩
  have : t = 0 := Fin.ext (by have := t.isLt; rw [Fin.val_zero]; omega)
  exact h1 (this ▸ ht)

/-- The shift: a trajectory that starts outside `Sg ∪ stop` has the discounted certificate
of its tail, discounted once more. -/
theorem discCert_reach_shift (γ : ℝ) (Sg stop : Finset S) {ξ : Fin (T + 1 + 1) → S}
    (h1 : ξ 0 ∉ Sg) (h2 : ξ 0 ∉ stop) :
    discCert γ (reachSat Sg stop) ξ = γ * discCert γ (reachSat Sg stop) (Fin.tail ξ) := by
  have hiff : ξ ∈ reachSat Sg stop ↔ Fin.tail ξ ∈ reachSat Sg stop := by
    rw [mem_reachSat_iff, mem_reachSat_iff]
    constructor
    · rintro ⟨t, ht, hpre⟩
      obtain ⟨u, rfl⟩ := Fin.exists_succ_eq.2 (fun h : t = 0 => h1 (h ▸ ht))
      exact ⟨u, ht, fun u' hu' => hpre u'.succ (Fin.succ_lt_succ_iff.2 hu')⟩
    · rintro ⟨u, hu, hpre⟩
      refine ⟨u.succ, hu, fun t' ht' => ?_⟩
      cases t' using Fin.cases with
      | zero => exact h2
      | succ u' => exact hpre u' (Fin.succ_lt_succ_iff.1 ht')
  by_cases hm : Fin.tail ξ ∈ reachSat Sg stop
  · have hex : ∃ n, ∃ h : n < T + 1, Fin.tail ξ ⟨n, h⟩ ∈ Sg := by
      obtain ⟨u, hu, _⟩ := (mem_reachSat_iff _ _ _).1 hm
      exact ⟨u.val, u.isLt, hu⟩
    have hl : IsLeast {t : ℕ | ∃ h : t < T + 1, Fin.tail ξ ⟨t, h⟩ ∈ (fun _ : Unit => Sg) ()}
        (Nat.find hex) :=
      ⟨Nat.find_spec hex, fun k hk => Nat.find_min' hex hk⟩
    have hl' : IsLeast {t : ℕ | ∃ h : t < T + 1 + 1, ξ ⟨t, h⟩ ∈ (fun _ : Unit => Sg) ()}
        (Nat.find hex + 1) := by
      obtain ⟨⟨hlt, hmem⟩, hmin⟩ := hl
      refine ⟨⟨by omega, hmem⟩, ?_⟩
      rintro k ⟨hk, hkS⟩
      rcases k with _ | k
      · exact absurd hkS h1
      · have := hmin ⟨by omega, hkS⟩
        omega
    rw [reachSat, discCert_firstOutcomeSat _ _ _ γ (hiff.2 hm) hl', reachSat,
      discCert_firstOutcomeSat _ _ _ γ hm hl, pow_succ, mul_comm]
  · rw [discCert_eq_zero_of_not_mem hm, discCert_eq_zero_of_not_mem (fun h => hm (hiff.1 h)),
      mul_zero]

/-! #### The Markov rollout weight and its first-step decomposition -/

/-- The rollout weight of a Markov policy from `s`. -/
def markovW (κ : S → Ah → FinProb S) (π : S → FinProb Ah) (s : S)
    (ax : (Fin T → Ah) × (Fin T → S)) : ℝ :=
  ∏ t, (π (prevState s ax.2 t)).p (ax.1 t) * (κ (prevState s ax.2 t) (ax.1 t)).p (ax.2 t)

/-- Read off the masked history, the current state is the state the action is chosen in. -/
theorem curState_mask (s₀ : S) (x : Fin T → S) (t : Fin T) :
    curState s₀ (mask t.val x) t = prevState s₀ x t := by
  unfold curState prevState
  split_ifs with h
  · rfl
  · have ht : t.val - 1 < t.val := by omega
    simp [mask, ht]

theorem rollW_markov (κ : S → Ah → FinProb S) (s₀ : S) (π : S → FinProb Ah)
    (ax : (Fin T → Ah) × (Fin T → S)) :
    rollW κ s₀ (markovPolicy s₀ π) ax = markovW κ π s₀ ax := by
  unfold rollW markovW
  refine Finset.prod_congr rfl fun t _ => ?_
  show (π (curState s₀ (mask t.val ax.2) t)).p (ax.1 t) * _ = _
  rw [curState_mask]

theorem markovW_sum_one (κ : S → Ah → FinProb S) (π : S → FinProb Ah) (s : S) :
    ∑ ax : (Fin T → Ah) × (Fin T → S), markovW κ π s ax = 1 := by
  rw [← rollW_sum_one κ s (markovPolicy (T := T) s π)]
  exact Finset.sum_congr rfl fun ax _ => (rollW_markov κ s π ax).symm

theorem prevState_zero' (s₀ : S) (x : Fin (T + 1) → S) : prevState s₀ x 0 = s₀ := by
  unfold prevState
  simp

theorem prevState_succ' (s₀ : S) (x : Fin (T + 1) → S) (t : Fin T) :
    prevState s₀ x t.succ = prevState (x 0) (Fin.tail x) t := by
  unfold prevState
  rw [dite_eq_right (by simp)]
  split_ifs with h
  · congr 1
    ext
    simp [h]
  · simp only [Fin.tail]
    congr 1
    ext
    simp
    omega

/-- First-step decomposition of the Markov rollout weight. -/
theorem markovW_succ (κ : S → Ah → FinProb S) (π : S → FinProb Ah) (s : S)
    (a : Fin (T + 1) → Ah) (x : Fin (T + 1) → S) :
    markovW κ π s (a, x) =
      (π s).p (a 0) * (κ s (a 0)).p (x 0) * markovW κ π (x 0) (Fin.tail a, Fin.tail x) := by
  unfold markovW
  rw [Fin.prod_univ_succ]
  simp only [prevState_zero', prevState_succ']
  rfl

/-- Summing over a tuple of length `n + 1` by its head and tail. -/
theorem sum_fun_fin_succ {β : Type*} [Fintype β] {n : ℕ} (f : (Fin (n + 1) → β) → ℝ) :
    ∑ a, f a = ∑ b : β, ∑ a' : Fin n → β, f (Fin.cons b a') := by
  calc ∑ a, f a = ∑ p : β × (Fin n → β), f (Fin.cons p.1 p.2) :=
        (Fintype.sum_equiv (Fin.consEquiv fun _ => β) _ _ fun p => rfl).symm
    _ = _ := Fintype.sum_prod_type (fun p : β × (Fin n → β) => f (Fin.cons p.1 p.2))

/-- Summing over a pair of tuples of length `n + 1` by their heads and tails. -/
theorem sum_pair_fin_succ {α β : Type*} [Fintype α] [Fintype β] {n : ℕ}
    (F : (Fin (n + 1) → α) × (Fin (n + 1) → β) → ℝ) :
    ∑ ax, F ax = ∑ a0 : α, ∑ x0 : β, ∑ ax' : (Fin n → α) × (Fin n → β),
      F (Fin.cons a0 ax'.1, Fin.cons x0 ax'.2) := by
  rw [Fintype.sum_prod_type, sum_fun_fin_succ]
  refine Finset.sum_congr rfl fun a0 _ => ?_
  have h1 : ∀ x0 : β, ∑ ax' : (Fin n → α) × (Fin n → β),
      F (Fin.cons a0 ax'.1, Fin.cons x0 ax'.2) =
        ∑ a' : Fin n → α, ∑ x' : Fin n → β, F (Fin.cons a0 a', Fin.cons x0 x') :=
    fun x0 => Fintype.sum_prod_type _
  simp only [h1]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  exact sum_fun_fin_succ (fun x => F (Fin.cons a0 a', x))

/-- The expected discounted certificate of "reach `Sg` before `stop`" from `s`, under the
Markov policy, over a window of `T` steps. -/
def Vfun (κ : S → Ah → FinProb S) (π : S → FinProb Ah) (Sg stop : Finset S) (γ : ℝ)
    (T : ℕ) (s : S) : ℝ :=
  ∑ ax : (Fin T → Ah) × (Fin T → S),
    markovW κ π s ax * discCert γ (reachSat Sg stop) (Game.trajOf s ax.2)

theorem Vfun_of_const (κ : S → Ah → FinProb S) (π : S → FinProb Ah) (Sg stop : Finset S)
    (γ : ℝ) (T : ℕ) (s : S) (c : ℝ)
    (h : ∀ x : Fin T → S, discCert γ (reachSat Sg stop) (Game.trajOf s x) = c) :
    Vfun κ π Sg stop γ T s = c := by
  unfold Vfun
  simp only [h]
  rw [← Finset.sum_mul, markovW_sum_one, one_mul]

theorem trajOf_zero (s : S) (x : Fin T → S) : Game.trajOf s x 0 = s := by
  simp [Game.trajOf]

/-- The expected discounted certificate satisfies the truncated Bellman recursion. -/
theorem Vfun_eq_capRec (κ : S → Ah → FinProb S) (π : S → FinProb Ah) (Sg stop : Finset S)
    (γ : ℝ) : ∀ (T : ℕ) (s : S), Vfun κ π Sg stop γ T s = capRec κ π Sg stop γ T s := by
  intro T
  induction T with
  | zero =>
    intro s
    by_cases hs : s ∈ Sg
    · rw [Vfun_of_const κ π Sg stop γ 0 s 1
        (fun x => discCert_reach_of_head_mem γ Sg stop (by rw [trajOf_zero]; exact hs))]
      simp [capRec, hs]
    · rw [Vfun_of_const κ π Sg stop γ 0 s 0
        (fun x => discCert_reach_zero γ Sg stop (by rw [trajOf_zero]; exact hs))]
      simp [capRec, hs]
  | succ T ih =>
    intro s
    by_cases hs : s ∈ Sg
    · rw [Vfun_of_const κ π Sg stop γ (T + 1) s 1
        (fun x => discCert_reach_of_head_mem γ Sg stop (by rw [trajOf_zero]; exact hs))]
      simp [capRec, hs]
    by_cases hst : s ∈ stop
    · rw [Vfun_of_const κ π Sg stop γ (T + 1) s 0
        (fun x => discCert_reach_of_head_stop γ Sg stop (by rw [trajOf_zero]; exact hs)
          (by rw [trajOf_zero]; exact hst))]
      simp [capRec, hs, hst]
    have hcap : capRec κ π Sg stop γ (T + 1) s =
        γ * ∑ a, (π s).p a * ∑ s', (κ s a).p s' * Vfun κ π Sg stop γ T s' := by
      simp only [capRec, ite_eq_right hs, ite_eq_left (And.intro hs hst), zero_add, one_mul, ih]
    have hterm : ∀ (a0 : Ah) (x0 : S) (ax' : (Fin T → Ah) × (Fin T → S)),
        markovW κ π s (Fin.cons a0 ax'.1, Fin.cons x0 ax'.2) *
            discCert γ (reachSat Sg stop) (Game.trajOf s (Fin.cons x0 ax'.2)) =
          γ * ((π s).p a0 * ((κ s a0).p x0 *
            (markovW κ π x0 ax' * discCert γ (reachSat Sg stop) (Game.trajOf x0 ax'.2)))) := by
      intro a0 x0 ax'
      rw [markovW_succ, discCert_reach_shift γ Sg stop (by rw [trajOf_zero]; exact hs)
        (by rw [trajOf_zero]; exact hst)]
      simp only [Fin.cons_zero, Fin.tail_cons, Game.trajOf, Prod.mk.eta]
      ring
    rw [hcap]
    conv_lhs => rw [Vfun]
    rw [sum_pair_fin_succ]
    simp only [hterm]
    simp only [← Finset.mul_sum]
    rfl

end Extras

/-- **Equation capability-def reduces to Equation capability-recursion.** For the state-set
goal "reach `Sg` before `stop`" under a Markov policy, the expected discounted certificate
equals the value of the recursion at the initial state with the whole window left. -/
theorem capability_eq_capRec (κ : S → Ah → FinProb S) (s₀ : S) (π : S → FinProb Ah)
    (Sg stop : Finset S) (γ : ℝ) :
    ∑ ξ, ((roll κ s₀ (markovPolicy (T := T) s₀ π)).map (fun ax => Game.trajOf s₀ ax.2)).p ξ *
        discCert γ (reachSat Sg stop) ξ =
      capRec κ π Sg stop γ T s₀ := by
  have h := FinProb.sum_law_mul (roll κ s₀ (markovPolicy (T := T) s₀ π))
    (fun ax => Game.trajOf s₀ ax.2) (discCert γ (reachSat Sg stop))
  refine h.trans ?_
  rw [← Extras.Vfun_eq_capRec κ π Sg stop γ T s₀, Extras.Vfun]
  refine Finset.sum_congr rfl fun ax _ => ?_
  show rollW κ s₀ (markovPolicy s₀ π) ax * _ = _
  rw [Extras.rollW_markov]

/-! ### Closed loop dominates open loop and endpoint forms -/

/-- An open-loop input: an action sequence is drawn from `pA` before the window and played
regardless of the states. Modelled as a game whose "goal" is the action sequence. -/
def openLoopGame (κ : S → Ah → FinProb S) (s₀ : S) (pA : FinProb (Fin T → Ah)) :
    Game S Ah (Fin T → Ah) T where
  κ := κ
  s₀ := s₀
  prior := pA
  πh := fun g t _ _ => pointMass (g t)

/-- Under an open-loop input the action sequence played is the one drawn. -/
theorem openLoop_acts_eq (κ : S → Ah → FinProb S) (s₀ : S) (pA : FinProb (Fin T → Ah))
    (ω : (Fin T → Ah) × ((Fin T → Ah) × (Fin T → S)))
    (hω : 0 < (openLoopGame κ s₀ pA).μ.p ω) : Game.actsRV ω = Game.goalRV ω := by
  obtain ⟨g, a, x⟩ := ω
  funext t
  have h : 0 < (pointMass (g t)).p (a t) :=
    MasseyAux.policy_pos (openLoopGame κ s₀ pA) g a x hω t
  show a t = g t
  by_contra hne
  simp [pointMass, hne] at h

/-- The mutual information between an open-loop action sequence and the trajectory is at
most the closed-loop empowerment. -/
theorem openLoop_MI_le_empow (κ : S → Ah → FinProb S) (s₀ : S) (pA : FinProb (Fin T → Ah)) :
    (openLoopGame κ s₀ pA).μ.MI Game.actsRV Game.stsRV ≤ empow κ s₀ T := by
  have hae : ∀ ω, 0 < (openLoopGame κ s₀ pA).μ.p ω → Game.actsRV ω = Game.goalRV ω :=
    fun ω h => openLoop_acts_eq κ s₀ pA ω h
  have h1 : (openLoopGame κ s₀ pA).μ.law Game.actsRV =
      (openLoopGame κ s₀ pA).μ.law Game.goalRV :=
    MasseyAux.law_congr_ae _ _ _ hae
  have h2 : (openLoopGame κ s₀ pA).μ.law (pair Game.actsRV Game.stsRV) =
      (openLoopGame κ s₀ pA).μ.law (pair Game.goalRV Game.stsRV) :=
    MasseyAux.law_congr_ae _ _ _ fun ω h => by simp only [pair, hae ω h]
  have hMI : (openLoopGame κ s₀ pA).μ.MI Game.actsRV Game.stsRV =
      (openLoopGame κ s₀ pA).μ.MI Game.goalRV Game.stsRV := by
    unfold FinProb.MI FinProb.H
    rw [h1, h2]
  rw [hMI, ← Game.rev_eq_MI_sts]
  exact le_trans (openLoopGame κ s₀ pA).upper_chain.1 (openLoopGame κ s₀ pA).upper_chain.2

/-- The endpoint-state form (Klyubin's `n`-step empowerment objective, for any open-loop
input): the mutual information between the action sequence and the final state is at most
the closed-loop empowerment. -/
theorem openLoop_endpoint_MI_le_empow (κ : S → Ah → FinProb S) (s₀ : S)
    (pA : FinProb (Fin T → Ah)) (tlast : Fin T) :
    (openLoopGame κ s₀ pA).μ.MI Game.actsRV (fun ω => Game.stsRV ω tlast) ≤ empow κ s₀ T := by
  have h := (openLoopGame κ s₀ pA).μ.condH_le_condH_comp Game.actsRV Game.stsRV
    (fun x => x tlast)
  have h' : (openLoopGame κ s₀ pA).μ.MI Game.actsRV (fun ω => Game.stsRV ω tlast) ≤
      (openLoopGame κ s₀ pA).μ.MI Game.actsRV Game.stsRV := by
    rw [FinProb.MI_eq_H_sub_condH, FinProb.MI_eq_H_sub_condH]
    have e : (fun ω => Game.stsRV ω tlast) = (fun x : Fin T → S => x tlast) ∘
        (Game.stsRV : (Fin T → Ah) × ((Fin T → Ah) × (Fin T → S)) → Fin T → S) := rfl
    rw [e]
    linarith
  exact h'.trans (openLoop_MI_le_empow κ s₀ pA)

/-! ### The Markov-chain counterexample inside the interaction model

Two steps, binary states, actions and goals. The dynamics are pure noise. The human's
second action reports whether the first realised state matches the goal. -/

/-- The counterexample game. -/
def counterexampleGame : Game Bool Bool Bool 2 where
  κ := fun _ _ => uniform Bool
  s₀ := false
  prior := uniform Bool
  πh := fun g t _ mx =>
    if t.val = 0 then pointMass false else pointMass (decide ((mx 0).getD false = g))

namespace Extras

/-! #### Generic facts about conditional mutual information -/

section Generic

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- `I(X; Y | Z) = I(Y; X | Z)`. -/
theorem condMI_symm (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    μ.condMI X Y Z = μ.condMI Y X Z := by
  unfold FinProb.condMI
  rw [MasseyAux.H_eq_of_iff μ (pair X (pair Y Z)) (pair Y (pair X Z))
    (fun ω ω' => by simp only [pair, Prod.mk.injEq]; tauto)]
  ring

/-- Replacing the conditioning variable by one that determines it and is determined by it
almost surely does not change the conditional mutual information. -/
theorem condMI_congr_ae_right (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (Z' : Ω → δ) (h : ∀ ω ω', 0 < μ.p ω → 0 < μ.p ω' → (Z ω = Z ω' ↔ Z' ω = Z' ω')) :
    μ.condMI X Y Z = μ.condMI X Y Z' := by
  unfold FinProb.condMI
  rw [MasseyAux.H_eq_of_ae μ (pair X Z) (pair X Z')
      (fun ω ω' h1 h2 => by simp only [pair, Prod.mk.injEq, h ω ω' h1 h2]),
    MasseyAux.H_eq_of_ae μ (pair Y Z) (pair Y Z')
      (fun ω ω' h1 h2 => by simp only [pair, Prod.mk.injEq, h ω ω' h1 h2]),
    MasseyAux.H_eq_of_ae μ (pair X (pair Y Z)) (pair X (pair Y Z'))
      (fun ω ω' h1 h2 => by simp only [pair, Prod.mk.injEq, h ω ω' h1 h2]),
    MasseyAux.H_eq_of_ae μ Z Z' h]

end Generic

theorem eq_of_pointMass_pos {α : Type*} [Fintype α] {a b : α} (h : 0 < (pointMass b).p a) :
    a = b := by
  by_contra hne
  simp [pointMass, hne] at h

/-! #### Computations in the counterexample -/

/-- On the support of the counterexample the first action is `false` and the second reports
whether the first realised state matches the goal. -/
theorem cex_support {g : Bool} {a x : Fin 2 → Bool}
    (h : 0 < counterexampleGame.μ.p (g, (a, x))) : a 0 = false ∧ a 1 = decide (x 0 = g) := by
  have h0 : 0 < (pointMass false).p (a 0) := MasseyAux.policy_pos counterexampleGame g a x h 0
  have h1 : 0 < (pointMass (decide (x 0 = g))).p (a 1) :=
    MasseyAux.policy_pos counterexampleGame g a x h 1
  exact ⟨eq_of_pointMass_pos h0, eq_of_pointMass_pos h1⟩

/-- Whatever the goal, every state sequence has probability `1/4`. -/
theorem cex_sum_acts (g : Bool) (x : Fin 2 → Bool) :
    ∑ a : Fin 2 → Bool,
      rollW counterexampleGame.κ counterexampleGame.s₀ (counterexampleGame.πh g) (a, x) = 1 / 4 := by
  have hfac : ∀ a : Fin 2 → Bool,
      rollW counterexampleGame.κ counterexampleGame.s₀ (counterexampleGame.πh g) (a, x) =
        ∏ t, (counterexampleGame.πh g t (fun _ => none) (mask t.val x)).p (a t) *
          (uniform Bool).p (x t) :=
    fun a => rfl
  rw [Finset.sum_congr rfl fun a _ => hfac a]
  rw [← Fintype.prod_sum (fun t b => (counterexampleGame.πh g t (fun _ => none) (mask t.val x)).p b *
    (uniform Bool).p (x t))]
  simp only [← Finset.sum_mul, FinProb.sum_one, one_mul]
  norm_num [uniform, Finset.prod_const]

/-- The law of a function of the state sequence, under pursuit of any goal. -/
theorem cex_law_sts {β : Type*} [Fintype β] (g : Bool) (X : (Fin 2 → Bool) → β) (y : β) :
    (roll counterexampleGame.κ counterexampleGame.s₀ (counterexampleGame.πh g)).law
        (fun ax => X ax.2) y =
      ∑ x, if X x = y then (1 / 4 : ℝ) else 0 := by
  unfold FinProb.law
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : X x = y
  · simp [hx]
    exact (cex_sum_acts g x).trans (by norm_num)
  · simp [hx]

/-- `I(G; ξ) = 0`: the trajectory law does not depend on the goal. -/
theorem cex_MI_zero : counterexampleGame.μ.MI Game.goalRV Game.stsRV = 0 := by
  have hconst : ∀ g g', (counterexampleGame.trajLaw g).p = (counterexampleGame.trajLaw g').p := by
    intro g g'
    funext ξ
    exact (cex_law_sts g (Game.trajOf counterexampleGame.s₀) ξ).trans
      (cex_law_sts g' (Game.trajOf counterexampleGame.s₀) ξ).symm
  rw [← Game.rev_eq_MI_sts]
  exact Rev_eq_zero_of_const _ _ hconst

/-- The goal and the first realised state are independent fair bits. -/
theorem cex_law_goal_x0 (y : Bool × Bool) :
    counterexampleGame.μ.law (fun ω => (Game.goalRV ω, Game.stsRV ω 0)) y =
      (uniform (Bool × Bool)).p y := by
  obtain ⟨g, b⟩ := y
  have e : counterexampleGame.μ.law (fun ω => (Game.goalRV ω, Game.stsRV ω 0)) (g, b) =
      counterexampleGame.prior.p g *
        (roll counterexampleGame.κ counterexampleGame.s₀ (counterexampleGame.πh g)).law
          (fun ax => ax.2 0) b :=
    MasseyAux.law_goal_pair counterexampleGame _ (fun ax => ax.2 0) (fun _ => rfl) g b
  rw [e, cex_law_sts g (fun x => x 0) b, sum_fun_fin_succ]
  show (uniform Bool).p g * _ = _
  simp [uniform]

theorem cex_condMI_pos :
    0 < counterexampleGame.μ.condMI Game.goalRV Game.stsRV Game.actsRV := by
  have hD : ∀ ω ω', 0 < counterexampleGame.μ.p ω → 0 < counterexampleGame.μ.p ω' →
      (Game.actsRV ω = Game.actsRV ω' ↔
        decide (Game.stsRV ω 0 = Game.goalRV ω) = decide (Game.stsRV ω' 0 = Game.goalRV ω')) := by
    rintro ⟨g, a, x⟩ ⟨g', a', x'⟩ hp hp'
    obtain ⟨ha0, ha1⟩ := cex_support hp
    obtain ⟨ha0', ha1'⟩ := cex_support hp'
    show a = a' ↔ decide (x 0 = g) = decide (x' 0 = g')
    rw [← ha1, ← ha1']
    constructor
    · intro h
      rw [h]
    · intro h
      funext t
      exact (Fin.forall_fin_two (p := fun i => a i = a' i)).2 ⟨by rw [ha0, ha0'], h⟩ t
  have hfun : (fun y : Bool × Bool => decide (y.2 = y.1)) = matchAction := by
    funext y
    rcases y with ⟨_ | _, _ | _⟩ <;> rfl
  have step1 : counterexampleGame.μ.condMI Game.goalRV (fun ω => Game.stsRV ω 0) Game.actsRV ≤
      counterexampleGame.μ.condMI Game.goalRV Game.stsRV Game.actsRV := by
    rw [condMI_symm counterexampleGame.μ Game.goalRV (fun ω => Game.stsRV ω 0),
      condMI_symm counterexampleGame.μ Game.goalRV Game.stsRV]
    exact Feasibility.condMI_comp_le counterexampleGame.μ Game.stsRV Game.goalRV Game.actsRV
      (fun x => x 0)
  have step2 := condMI_congr_ae_right counterexampleGame.μ Game.goalRV
    (fun ω => Game.stsRV ω 0) Game.actsRV (fun ω => decide (Game.stsRV ω 0 = Game.goalRV ω)) hD
  have step3 : counterexampleGame.μ.condMI Game.goalRV (fun ω => Game.stsRV ω 0)
      (fun ω => decide (Game.stsRV ω 0 = Game.goalRV ω)) = 1 := by
    have h := Feasibility.condMI_transfer counterexampleGame.μ (uniform (Bool × Bool))
      (fun ω => (Game.goalRV ω, Game.stsRV ω 0)) cex_law_goal_x0 Prod.fst Prod.snd
      (fun y : Bool × Bool => decide (y.2 = y.1))
    have h2 : (uniform (Bool × Bool)).condMI Prod.fst Prod.snd
        (fun y : Bool × Bool => decide (y.2 = y.1)) = 1 := by
      rw [hfun]
      exact markov_counterexample_condMI
    exact h.trans h2
  linarith

end Extras

/-- The trajectory carries nothing about the goal, yet given the actions the goal and the
trajectory are dependent: `G → A_h → ξ` is not a Markov chain. -/
theorem counterexampleGame_not_markov :
    counterexampleGame.μ.MI Game.goalRV Game.stsRV = 0 ∧
      0 < counterexampleGame.μ.condMI Game.goalRV Game.stsRV Game.actsRV :=
  ⟨Extras.cex_MI_zero, Extras.cex_condMI_pos⟩

end RevealingGoals
