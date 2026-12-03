import RevealingGoals.Game
import RevealingGoals.InfoBasic
import RevealingGoals.InfoKL

/-!
# Theorem 1, upper inequality (feasibility), and the bound `𝔈 ≤ T log₂ |A_h|`

Proof outline.
* `dirInfo_le_log_card`: each Massey term `I(A_{≤t}; X_t | X_{<t})` is at most
  `I(A; X_t | X_{<t})` (data processing in the left argument, from the chain rule), these
  telescope to `I(A; X)` (`Feasibility.sum_condMI_eq_MI`), and `I(A; X) ≤ H(A) ≤ T log₂ |A_h|`.
* `Game.exists_marginal_policy`: the goal-averaged partial policy weights
  `W_k = ∑_g prior(g) ∏_{t<k} π_{g,t}` are read off masked tuples (`Feasibility.WM`), the
  mixture policy plays `W_{t+1}/W_t` (`Feasibility.mixPolicy`), and its product telescopes to
  `W_T` (`Feasibility.mixPolicy_prod`), including at histories where some `W_t` vanishes.
* `Game.dirInfo_le_empow`: directed information is a function of the law of
  `(actions, states)` (`Feasibility.condMI_transfer`), so the game's value equals the value of
  the mixture policy, which is at most the supremum.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

variable {S Ah 𝒢 : Type*} [Fintype S] [Fintype Ah] [Fintype 𝒢] {T : ℕ}

namespace Feasibility

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- A finite probability space is nonempty. -/
theorem nonempty_of_finProb (μ : FinProb Ω) : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have := μ.sum_one
  simp at this

/-- Two random variables that are functions of each other have the same entropy. -/
theorem H_eq_of_comp (μ : FinProb Ω) (U : Ω → α) (V : Ω → β) (f : α → β) (g : β → α)
    (hf : V = f ∘ U) (hg : U = g ∘ V) : μ.H U = μ.H V := by
  apply le_antisymm
  · calc μ.H U = μ.H (g ∘ V) := by rw [← hg]
      _ ≤ μ.H V := μ.H_comp_le V g
  · calc μ.H V = μ.H (f ∘ U) := by rw [← hf]
      _ ≤ μ.H U := μ.H_comp_le U f

theorem H_pair_left_eq (μ : FinProb Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) (f : α → β)
    (g : β → α) (hf : V = f ∘ U) (hg : U = g ∘ V) : μ.H (pair U W) = μ.H (pair V W) := by
  refine H_eq_of_comp μ _ _ (Prod.map f id) (Prod.map g id) ?_ ?_
  · funext ω; simp [pair, hf]
  · funext ω; simp [pair, hg]

theorem H_pair_right_eq (μ : FinProb Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) (f : α → β)
    (g : β → α) (hf : V = f ∘ U) (hg : U = g ∘ V) : μ.H (pair W U) = μ.H (pair W V) := by
  refine H_eq_of_comp μ _ _ (Prod.map id f) (Prod.map id g) ?_ ?_
  · funext ω; simp [pair, hf]
  · funext ω; simp [pair, hg]

/-- Conditional mutual information sees its left argument only up to mutual functions. -/
theorem condMI_left_eq (μ : FinProb Ω) (U : Ω → α) (V : Ω → δ) (Y : Ω → β) (Z : Ω → γ)
    (f : α → δ) (g : δ → α) (hf : V = f ∘ U) (hg : U = g ∘ V) :
    μ.condMI U Y Z = μ.condMI V Y Z := by
  unfold FinProb.condMI
  rw [H_pair_left_eq μ U V Z f g hf hg, H_pair_left_eq μ U V (pair Y Z) f g hf hg]

/-- Data processing in the left argument: `I(f(A); Y | Z) ≤ I(A; Y | Z)`. -/
theorem condMI_comp_le (μ : FinProb Ω) (A : Ω → α) (Y : Ω → β) (Z : Ω → γ) (f : α → δ) :
    μ.condMI (f ∘ A) Y Z ≤ μ.condMI A Y Z := by
  have hchain := μ.condMI_chain (f ∘ A) A Y Z
  have heq : μ.condMI (pair (f ∘ A) A) Y Z = μ.condMI A Y Z :=
    condMI_left_eq μ (pair (f ∘ A) A) A Y Z Prod.snd (fun a => (f a, a)) rfl rfl
  have hnn := μ.condMI_nonneg A Y (pair (f ∘ A) Z)
  linarith

/-- A constant random variable has zero entropy. -/
theorem H_const (μ : FinProb Ω) (c : α) : μ.H (fun _ => c) = 0 := by
  apply le_antisymm _ (μ.H_nonneg _)
  calc μ.H (fun _ => c) = μ.H ((fun _ : Unit => c) ∘ (fun _ : Ω => ())) := rfl
    _ ≤ μ.H (fun _ : Ω => ()) := μ.H_comp_le _ _
    _ ≤ log2 (Fintype.card Unit) := μ.H_le_log_card _
    _ = 0 := by simp

/-- `I(X; Y) ≤ H(X)`. -/
theorem MI_le_H (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) : μ.MI X Y ≤ μ.H X := by
  have h := μ.condH_nonneg X Y
  unfold FinProb.condH at h
  unfold FinProb.MI
  have := μ.H_pair_comm X Y
  linarith

/-- Hiding the entries at positions `≥ t` of a masked tuple. -/
def remask {α : Type*} {T : ℕ} (t : ℕ) (m : Fin T → Option α) : Fin T → Option α :=
  fun i => if i.val < t then m i else none

theorem remask_mask {α : Type*} {T : ℕ} {s k : ℕ} (h : s ≤ k) (v : Fin T → α) :
    remask s (mask k v) = mask s v := by
  funext i
  unfold remask mask
  by_cases hi : i.val < s
  · simp [hi, show i.val < k by omega]
  · simp [hi]

theorem mask_zero {α : Type*} {T : ℕ} (v : Fin T → α) : mask 0 v = fun _ => none := by
  funext i; simp [mask]

theorem mask_injective {α : Type*} {T : ℕ} : Function.Injective (mask (α := α) (T := T) T) := by
  intro v w h
  funext i
  have := congrFun h i
  simpa [mask, i.isLt] using this

/-- Extending a masked prefix by one entry. -/
theorem mask_succ_eq_update {α : Type*} {T : ℕ} (v : Fin T → α) (t : Fin T) :
    mask (t.val + 1) v = Function.update (mask t.val v) t (some (v t)) := by
  funext i
  by_cases hi : i = t
  · subst hi; simp [mask]
  · rw [Function.update_of_ne hi]
    have : i.val ≠ t.val := fun h => hi (Fin.ext h)
    unfold mask
    by_cases h1 : i.val < t.val
    · simp [h1, show i.val < t.val + 1 by omega]
    · simp [h1, show ¬ i.val < t.val + 1 by omega]


/-- Peeling the last factor off a product over the first `t + 1` indices. -/
theorem prod_lt_succ {T : ℕ} (t : Fin T) (f : Fin T → ℝ) :
    (∏ s : Fin T, if s.val < t.val + 1 then f s else 1) =
      (∏ s : Fin T, if s.val < t.val then f s else 1) * f t := by
  have h : ∀ s : Fin T, (if s.val < t.val + 1 then f s else 1) =
      (if s.val < t.val then f s else 1) * (if s = t then f s else 1) := by
    intro s
    by_cases hs : s = t
    · subst hs; simp
    · have : s.val ≠ t.val := fun h => hs (Fin.ext h)
      by_cases h1 : s.val < t.val
      · simp [h1, hs, show s.val < t.val + 1 by omega]
      · simp [h1, hs, show ¬ s.val < t.val + 1 by omega]
  rw [Finset.prod_congr rfl fun s _ => h s, Finset.prod_mul_distrib]
  simp

theorem remask_update {α : Type*} {T : ℕ} {s : ℕ} (t : Fin T) (hs : s ≤ t.val)
    (m : Fin T → Option α) (v : Option α) :
    remask s (Function.update m t v) = remask s m := by
  funext i
  unfold remask
  by_cases hi : i.val < s
  · have : i ≠ t := fun h => by subst h; omega
    simp [hi, Function.update_of_ne this]
  · simp [hi]

/-- Change of measure for entropy: if `Y` has law `ν` under `μ`, then `H_μ(f(Y)) = H_ν(f)`. -/
theorem H_transfer {Ω Ω' α : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] (μ : FinProb Ω)
    (ν : FinProb Ω') (Y : Ω → Ω') (hY : ∀ y, μ.law Y y = ν.p y) (f : Ω' → α) :
    μ.H (f ∘ Y) = ν.H f := by
  apply μ.H_congr ν
  funext b
  rw [μ.law_comp Y f b]
  show _ = ∑ ω', if f ω' = b then ν.p ω' else 0
  simp_rw [hY]

/-- Change of measure for conditional mutual information. -/
theorem condMI_transfer {Ω Ω' α β γ : Type*} [Fintype Ω] [Fintype Ω'] [Fintype α] [Fintype β]
    [Fintype γ] (μ : FinProb Ω) (ν : FinProb Ω') (Y : Ω → Ω') (hY : ∀ y, μ.law Y y = ν.p y)
    (f1 : Ω' → α) (f2 : Ω' → β) (f3 : Ω' → γ) :
    μ.condMI (f1 ∘ Y) (f2 ∘ Y) (f3 ∘ Y) = ν.condMI f1 f2 f3 := by
  unfold FinProb.condMI
  rw [show pair (f1 ∘ Y) (f3 ∘ Y) = pair f1 f3 ∘ Y from rfl,
    show pair (f2 ∘ Y) (f3 ∘ Y) = pair f2 f3 ∘ Y from rfl,
    show pair (f1 ∘ Y) (pair f2 f3 ∘ Y) = pair f1 (pair f2 f3) ∘ Y from rfl,
    H_transfer μ ν Y hY, H_transfer μ ν Y hY, H_transfer μ ν Y hY, H_transfer μ ν Y hY]

/-- The chain rule for mutual information along time:
`∑_t I(A; X_t | X_{<t}) = I(A; X)`. -/
theorem sum_condMI_eq_MI {Ω : Type*} [Fintype Ω] (μ : FinProb Ω)
    (A : Ω → α) (X : Ω → Fin T → S) :
    ∑ t : Fin T, μ.condMI A (fun ω => X ω t) (fun ω => mask t.val (X ω)) = μ.MI A X := by
  set hS : ℕ → ℝ := fun k => μ.H (fun ω => mask k (X ω)) with hhS
  set hAS : ℕ → ℝ := fun k => μ.H (pair A (fun ω => mask k (X ω))) with hhAS
  have hterm : ∀ t : Fin T, μ.condMI A (fun ω => X ω t) (fun ω => mask t.val (X ω)) =
      (hS (t.val + 1) - hAS (t.val + 1)) - (hS t.val - hAS t.val) := by
    intro t
    obtain ⟨ω₀⟩ := nonempty_of_finProb μ
    have hf : (fun ω => mask (t.val + 1) (X ω)) =
        (fun p : S × (Fin T → Option S) => Function.update p.2 t (some p.1)) ∘
          pair (fun ω => X ω t) (fun ω => mask t.val (X ω)) := by
      funext ω; simp only [Function.comp, pair]; exact mask_succ_eq_update (X ω) t
    have hg : pair (fun ω => X ω t) (fun ω => mask t.val (X ω)) =
        (fun m : Fin T → Option S => ((m t).getD (X ω₀ t), remask t.val m)) ∘
          (fun ω => mask (t.val + 1) (X ω)) := by
      funext ω
      simp only [Function.comp, pair]
      rw [remask_mask (Nat.le_succ _)]
      simp [mask]
    unfold FinProb.condMI
    rw [H_eq_of_comp μ _ _ _ _ hf hg,
      H_pair_right_eq μ _ _ A _ _ hf hg]
    simp only [hhS, hhAS]
    ring
  rw [Finset.sum_congr rfl fun t _ => hterm t]
  rw [Fin.sum_univ_eq_sum_range (fun k => (hS (k + 1) - hAS (k + 1)) - (hS k - hAS k)) T,
    Finset.sum_range_sub (fun k => hS k - hAS k) T]
  have h0 : hS 0 = 0 := by
    simp only [hhS, mask_zero]
    exact H_const μ _
  have h0' : hAS 0 = μ.H A := by
    simp only [hhAS, mask_zero]
    exact (H_eq_of_comp μ A _ (fun a => (a, fun _ => none)) Prod.fst rfl rfl).symm
  have hT : hS T = μ.H X := μ.H_comp_of_injective X (mask T) mask_injective
  have hT' : hAS T = μ.H (pair A X) :=
    μ.H_comp_of_injective (pair A X) (Prod.map id (mask T))
      (Function.injective_id.prodMap mask_injective)
  rw [h0, h0', hT, hT']
  unfold FinProb.MI
  ring

theorem dirInfo_le_MI {Ω : Type*} [Fintype Ω] (μ : FinProb Ω)
    (A : Ω → Fin T → Ah) (X : Ω → Fin T → S) : dirInfo μ A X ≤ μ.MI A X := by
  rw [← sum_condMI_eq_MI μ A X]
  exact Finset.sum_le_sum fun t _ => condMI_comp_le μ A _ _ (mask (t.val + 1))

/-! ### The goal-marginalised policy -/

section Marginal

variable (G : Game S Ah 𝒢 T)

/-- The goal-`g` policy weight of the first `k` steps, read off masked tuples
(`∏_{t<k} π_{g,t}(a_t | a_{<t}, x_{<t})`). -/
def pwM (g : 𝒢) (k : ℕ) (ma : Fin T → Option Ah) (mx : Fin T → Option S) : ℝ :=
  ∏ s : Fin T, if s.val < k then
    (ma s).elim 0 (fun a => (G.πh g s (remask s.val ma) (remask s.val mx)).p a) else 1

/-- The goal-`g` policy weight of the first `k` steps of a full tuple. -/
def pwA (g : 𝒢) (k : ℕ) (a : Fin T → Ah) (x : Fin T → S) : ℝ :=
  ∏ s : Fin T, if s.val < k then (G.πh g s (mask s.val a) (mask s.val x)).p (a s) else 1

/-- The goal-averaged partial policy weight `W_k = ∑_g prior(g) ∏_{t<k} π_{g,t}`,
on masked tuples. -/
def WM (k : ℕ) (ma : Fin T → Option Ah) (mx : Fin T → Option S) : ℝ :=
  ∑ g, G.prior.p g * pwM G g k ma mx

/-- The goal-averaged partial policy weight on a full tuple. -/
def WA (k : ℕ) (a : Fin T → Ah) (x : Fin T → S) : ℝ :=
  ∑ g, G.prior.p g * pwA G g k a x

theorem pwM_nonneg (g : 𝒢) (k : ℕ) (ma : Fin T → Option Ah) (mx : Fin T → Option S) :
    0 ≤ pwM G g k ma mx := by
  refine Finset.prod_nonneg fun s _ => ?_
  split_ifs
  · cases ma s <;> simp [FinProb.nonneg]
  · exact zero_le_one

theorem pwA_nonneg (g : 𝒢) (k : ℕ) (a : Fin T → Ah) (x : Fin T → S) : 0 ≤ pwA G g k a x := by
  refine Finset.prod_nonneg fun s _ => ?_
  split_ifs
  · exact FinProb.nonneg _ _
  · exact zero_le_one

theorem WM_nonneg (k : ℕ) (ma : Fin T → Option Ah) (mx : Fin T → Option S) :
    0 ≤ WM G k ma mx :=
  Finset.sum_nonneg fun g _ => mul_nonneg (G.prior.nonneg g) (pwM_nonneg G g k ma mx)

theorem pwM_succ_update (g : 𝒢) (t : Fin T) (ma : Fin T → Option Ah) (mx : Fin T → Option S)
    (a' : Ah) :
    pwM G g (t.val + 1) (Function.update ma t (some a')) mx =
      pwM G g t.val ma mx * (G.πh g t (remask t.val ma) (remask t.val mx)).p a' := by
  unfold pwM
  rw [prod_lt_succ]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    by_cases hs : s.val < t.val
    · have hne : s ≠ t := fun h => by subst h; omega
      rw [ite_eq_left hs, ite_eq_left hs, Function.update_of_ne hne, remask_update t hs.le]
    · rw [ite_eq_right hs, ite_eq_right hs]
  · rw [Function.update_self, remask_update t le_rfl]
    rfl

theorem pwM_mask (g : 𝒢) (k : ℕ) (a : Fin T → Ah) (x : Fin T → S) :
    pwM G g k (mask k a) (mask k x) = pwA G g k a x := by
  unfold pwM pwA
  refine Finset.prod_congr rfl fun s _ => ?_
  by_cases hs : s.val < k
  · have hm : mask k a s = some (a s) := by simp [mask, hs]
    rw [ite_eq_left hs, ite_eq_left hs, hm, remask_mask hs.le, remask_mask hs.le]
    rfl
  · rw [ite_eq_right hs, ite_eq_right hs]

theorem pwA_succ (g : 𝒢) (t : Fin T) (a : Fin T → Ah) (x : Fin T → S) :
    pwA G g (t.val + 1) a x =
      pwA G g t.val a x * (G.πh g t (mask t.val a) (mask t.val x)).p (a t) := by
  unfold pwA
  rw [prod_lt_succ]

theorem WA_zero (a : Fin T → Ah) (x : Fin T → S) : WA G 0 a x = 1 := by
  simp [WA, pwA, G.prior.sum_one]

theorem WM_mask (k : ℕ) (a : Fin T → Ah) (x : Fin T → S) :
    WM G k (mask k a) (mask k x) = WA G k a x := by
  unfold WM WA
  simp_rw [pwM_mask]

/-- Summing the next action out of `W_{t+1}` gives `W_t`. -/
theorem WM_succ_sum (t : Fin T) (ma : Fin T → Option Ah) (mx : Fin T → Option S) :
    ∑ a', WM G (t.val + 1) (Function.update ma t (some a')) mx = WM G t.val ma mx := by
  unfold WM
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp_rw [pwM_succ_update]
  rw [← Finset.mul_sum, ← Finset.mul_sum, FinProb.sum_one, mul_one]

theorem WM_succ_mask (t : Fin T) (a : Fin T → Ah) (x : Fin T → S) :
    WM G (t.val + 1) (Function.update (mask t.val a) t (some (a t))) (mask t.val x) =
      WA G (t.val + 1) a x := by
  unfold WM WA
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [pwM_succ_update, pwM_mask, remask_mask le_rfl, remask_mask le_rfl, pwA_succ]

/-- The goal-marginalised policy of Equation realised-input-law: at a history with positive
weight it plays `W_{t+1}/W_t`, the posterior-weighted mixture of the goal policies; at a
history of weight zero it plays the policy of a fixed goal `g₀` (any choice works). -/
def mixPolicy (g₀ : 𝒢) : Policy S Ah T := fun t ma mx =>
  if h : WM G t.val ma mx = 0 then G.πh g₀ t ma mx else
  { p := fun a' => WM G (t.val + 1) (Function.update ma t (some a')) mx / WM G t.val ma mx
    nonneg := fun _ => div_nonneg (WM_nonneg G _ _ _) (WM_nonneg G _ _ _)
    sum_one := by rw [← Finset.sum_div, WM_succ_sum G, div_self h] }

theorem mixPolicy_step (g₀ : 𝒢) (a : Fin T → Ah) (x : Fin T → S) (t : Fin T)
    (ih : (∏ s : Fin T, if s.val < t.val then
      (mixPolicy G g₀ s (mask s.val a) (mask s.val x)).p (a s) else 1) = WA G t.val a x) :
    (∏ s : Fin T, if s.val < t.val + 1 then
      (mixPolicy G g₀ s (mask s.val a) (mask s.val x)).p (a s) else 1) =
      WA G (t.val + 1) a x := by
  rw [prod_lt_succ, ih]
  by_cases h0 : WA G t.val a x = 0
  · rw [h0, zero_mul]
    have hterm : ∀ g, G.prior.p g * pwA G g t.val a x = 0 := fun g =>
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun g _ => mul_nonneg (G.prior.nonneg g) (pwA_nonneg G g t.val a x))).mp h0 g
        (Finset.mem_univ g)
    unfold WA
    refine (Finset.sum_eq_zero fun g _ => ?_).symm
    rw [pwA_succ G g t, ← mul_assoc, hterm g, zero_mul]
  · have hW : WM G t.val (mask t.val a) (mask t.val x) ≠ 0 := by rw [WM_mask]; exact h0
    rw [mixPolicy, dite_eq_right hW]
    show WA G t.val a x *
      (WM G (t.val + 1) (Function.update (mask t.val a) t (some (a t))) (mask t.val x) /
        WM G t.val (mask t.val a) (mask t.val x)) = _
    rw [WM_succ_mask, WM_mask]
    field_simp

theorem mixPolicy_prod (g₀ : 𝒢) (a : Fin T → Ah) (x : Fin T → S) :
    ∀ k, k ≤ T → (∏ s : Fin T, if s.val < k then
      (mixPolicy G g₀ s (mask s.val a) (mask s.val x)).p (a s) else 1) = WA G k a x := by
  intro k
  induction k with
  | zero => intro _; simp [WA_zero G]
  | succ k ih =>
    intro hk
    exact mixPolicy_step G g₀ a x ⟨k, by omega⟩ (ih (by omega))

/-- The law of `(actions, states)` under the game: the goal averaged out. -/
theorem law_snd_eq (ax : (Fin T → Ah) × (Fin T → S)) :
    G.μ.law (fun ω => ω.2) ax = ∑ g, G.prior.p g * rollW G.κ G.s₀ (G.πh g) ax := by
  unfold FinProb.law
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single ax (fun y _ hy => by simp [hy])
    (fun h => absurd (Finset.mem_univ ax) h)]
  simp only [ite_true]
  rfl

end Marginal

end Feasibility

open Feasibility

/-- Directed information is at most the entropy of the action sequence, for any joint law
(Massey: `I(A → ξ) ≤ I(A; ξ) ≤ H(A)`). -/
theorem dirInfo_le_log_card {Ω : Type*} [Fintype Ω] [Nonempty Ah] (μ : FinProb Ω)
    (A : Ω → Fin T → Ah) (X : Ω → Fin T → S) :
    dirInfo μ A X ≤ T * log2 (Fintype.card Ah) := by
  calc dirInfo μ A X ≤ μ.MI A X := dirInfo_le_MI μ A X
    _ ≤ μ.H A := MI_le_H μ A X
    _ ≤ log2 (Fintype.card (Fin T → Ah)) := μ.H_le_log_card A
    _ = T * log2 (Fintype.card Ah) := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      exact Real.logb_pow 2 _ T

theorem dirInfo_nonneg {Ω : Type*} [Fintype Ω] (μ : FinProb Ω) (A : Ω → Fin T → Ah)
    (X : Ω → Fin T → S) : 0 ≤ dirInfo μ A X :=
  Finset.sum_nonneg fun _ _ => μ.condMI_nonneg _ _ _

/-- The set of achievable directed informations is bounded, so the supremum is well defined. -/
theorem dirInfo_roll_bddAbove (κ : S → Ah → FinProb S) (s₀ : S) :
    BddAbove (Set.range fun q : Policy S Ah T => dirInfo (roll κ s₀ q) Prod.fst Prod.snd) := by
  by_cases hA : Nonempty Ah
  · exact ⟨T * log2 (Fintype.card Ah), by rintro _ ⟨q, rfl⟩; exact dirInfo_le_log_card _ _ _⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨q, rfl⟩
    rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [dirInfo]
    · exfalso
      rw [not_nonempty_iff] at hA
      have := (q ⟨0, hT⟩ (fun _ => none) (fun _ => none)).sum_one
      simp at this

/-- Every causally conditioned input achieves at most the empowerment. -/
theorem dirInfo_roll_le_empow (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) :
    dirInfo (roll κ s₀ q) Prod.fst Prod.snd ≤ empow κ s₀ T :=
  le_ciSup (dirInfo_roll_bddAbove κ s₀) q

/-- Equation empowerment, last line: `𝔈 ≤ T log₂ |A_h|`. -/
theorem empow_le_log_card [Nonempty Ah] (κ : S → Ah → FinProb S) (s₀ : S) :
    empow κ s₀ T ≤ T * log2 (Fintype.card Ah) := by
  have : Nonempty (Policy S Ah T) := ⟨fun _ _ _ => uniform Ah⟩
  exact ciSup_le fun q => dirInfo_le_log_card _ _ _

namespace Game

variable (G : Game S Ah 𝒢 T)

/-- Equation realised-input-law: the human's behaviour with the goal marginalised out is
itself a causally conditioned input distribution against the same channel. -/
theorem exists_marginal_policy :
    ∃ q : Policy S Ah T, ∀ ax, G.μ.law (fun ω => ω.2) ax = (roll G.κ G.s₀ q).p ax := by
  obtain ⟨g₀⟩ : Nonempty 𝒢 := nonempty_of_finProb G.prior
  refine ⟨mixPolicy G g₀, fun ax => ?_⟩
  obtain ⟨a, x⟩ := ax
  rw [law_snd_eq G]
  show _ = rollW G.κ G.s₀ (mixPolicy G g₀) (a, x)
  have hmix := mixPolicy_prod G g₀ a x T le_rfl
  simp only [Fin.is_lt, ite_true] at hmix
  unfold rollW
  simp only [Finset.prod_mul_distrib]
  rw [hmix]
  unfold WA pwA
  simp only [Fin.is_lt, ite_true]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  ring

/-- **Theorem 1, upper inequality (feasibility).** -/
theorem dirInfo_le_empow : G.dirInfo ≤ G.empow := by
  obtain ⟨q, hq⟩ := G.exists_marginal_policy
  have h : G.dirInfo = RevealingGoals.dirInfo (roll G.κ G.s₀ q) Prod.fst Prod.snd := by
    unfold Game.dirInfo RevealingGoals.dirInfo
    refine Finset.sum_congr rfl fun t _ => ?_
    exact condMI_transfer G.μ (roll G.κ G.s₀ q) (fun ω => ω.2) hq
      (fun ω => mask (t.val + 1) ω.1) (fun ω => ω.2 t) (fun ω => mask t.val ω.2)
  rw [h]
  exact dirInfo_roll_le_empow G.κ G.s₀ q

end Game

end RevealingGoals
