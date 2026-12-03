import RevealingGoals.Game
import RevealingGoals.InfoBasic
import RevealingGoals.InfoKL

/-!
# Theorem 1, middle inequality: Massey's converse, the identity (Equation massey-identity),
and Remark 1 (deterministic pursuit)
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

/-! ### Auxiliary facts

Kept in their own namespace so that they cannot clash with helpers of other files. -/

namespace MasseyAux

section Generic

variable {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

/-- The sample space of a probability mass function is nonempty. -/
theorem nonempty_of_finProb (μ : FinProb Ω) : Nonempty Ω := by
  by_contra hc
  rw [not_nonempty_iff] at hc
  have h := μ.sum_one
  simp at h

/-- Changing a random variable on a null set does not change its law. -/
theorem law_congr_ae (μ : FinProb Ω) (X Y : Ω → α) (h : ∀ ω, 0 < μ.p ω → X ω = Y ω) :
    μ.law X = μ.law Y := by
  funext x
  unfold FinProb.law
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases (μ.nonneg ω).lt_or_eq with hp | hp
  · rw [h ω hp]
  · rw [← hp]; simp

/-- If `X` determines `Y` almost surely, then `H(Y) ≤ H(X)`. -/
theorem H_le_of_ae (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', 0 < μ.p ω → 0 < μ.p ω' → X ω = X ω' → Y ω = Y ω') : μ.H Y ≤ μ.H X := by
  obtain ⟨ω₀⟩ := nonempty_of_finProb μ
  let f : α → β := fun x =>
    if hx : ∃ ω, 0 < μ.p ω ∧ X ω = x then Y (Classical.choose hx) else Y ω₀
  have hY : μ.law Y = μ.law (f ∘ X) := by
    apply law_congr_ae
    intro ω hω
    have hx : ∃ ω', 0 < μ.p ω' ∧ X ω' = X ω := ⟨ω, hω, rfl⟩
    have hs := Classical.choose_spec hx
    simp only [Function.comp, f, dite_eq_left hx]
    exact (h _ _ hs.1 hω hs.2).symm
  calc μ.H Y = μ.H (f ∘ X) := by unfold FinProb.H; rw [hY]
    _ ≤ μ.H X := μ.H_comp_le X f

/-- Two random variables that determine each other almost surely have equal entropy. -/
theorem H_eq_of_ae (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', 0 < μ.p ω → 0 < μ.p ω' → (X ω = X ω' ↔ Y ω = Y ω')) : μ.H X = μ.H Y :=
  le_antisymm (H_le_of_ae μ Y X fun ω ω' h1 h2 => (h ω ω' h1 h2).2)
    (H_le_of_ae μ X Y fun ω ω' h1 h2 => (h ω ω' h1 h2).1)

/-- Two random variables that determine each other have equal entropy. -/
theorem H_eq_of_iff (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β)
    (h : ∀ ω ω', X ω = X ω' ↔ Y ω = Y ω') : μ.H X = μ.H Y :=
  H_eq_of_ae μ X Y fun ω ω' _ _ => h ω ω'

/-- A constant random variable has zero entropy. -/
theorem H_const (μ : FinProb Ω) (X : Ω → α) (h : ∀ ω ω', X ω = X ω') : μ.H X = 0 := by
  have h1 : μ.H X = μ.H (fun _ : Ω => ()) := H_eq_of_iff μ _ _ fun ω ω' => by simp [h ω ω']
  have h2 : μ.H (fun _ : Ω => ()) ≤ log2 (Fintype.card Unit) := μ.H_le_log_card _
  have h3 := μ.H_nonneg (fun _ : Ω => ())
  simp [log2] at h2
  linarith

/-- Conditional mutual information is invariant under relabelling the first and the
conditioning variable by variables that determine them and are determined by them. -/
theorem condMI_congr {α' γ' : Type*} [Fintype α'] [Fintype γ'] (μ : FinProb Ω) (X : Ω → α)
    (X' : Ω → α') (Y : Ω → β) (Z : Ω → γ) (Z' : Ω → γ')
    (hX : ∀ ω ω', X ω = X ω' ↔ X' ω = X' ω') (hZ : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    μ.condMI X Y Z = μ.condMI X' Y Z' := by
  unfold FinProb.condMI
  rw [H_eq_of_iff μ (pair X Z) (pair X' Z')
      (fun ω ω' => by simp only [pair, Prod.mk.injEq, hX, hZ]),
    H_eq_of_iff μ (pair Y Z) (pair Y Z') (fun ω ω' => by simp only [pair, Prod.mk.injEq, hZ]),
    H_eq_of_iff μ (pair X (pair Y Z)) (pair X' (pair Y Z'))
      (fun ω ω' => by simp only [pair, Prod.mk.injEq, hX, hZ]),
    H_eq_of_iff μ Z Z' hZ]

/-- If `X` is almost surely determined by `Z`, then `I(X; Y | Z) = 0`. -/
theorem condMI_eq_zero_of_ae_det (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
    (h : ∀ ω ω', 0 < μ.p ω → 0 < μ.p ω' → Z ω = Z ω' → X ω = X ω') :
    μ.condMI X Y Z = 0 := by
  unfold FinProb.condMI
  rw [H_eq_of_ae μ (pair X Z) Z (fun ω ω' h1 h2 => by
        simp only [pair, Prod.mk.injEq]
        exact ⟨fun h' => h'.2, fun h' => ⟨h ω ω' h1 h2 h', h'⟩⟩),
    H_eq_of_ae μ (pair X (pair Y Z)) (pair Y Z) (fun ω ω' h1 h2 => by
        simp only [pair, Prod.mk.injEq]
        exact ⟨fun h' => h'.2, fun h' => ⟨h ω ω' h1 h2 h'.2, h'⟩⟩)]
  ring

/-- Pushing a law forward: if `ν` is the law of `W` then the law of `Z` under `ν` is the law
of `Z ∘ W`. -/
theorem law_map_comp (μ : FinProb Ω) (W : Ω → α) (ν : FinProb α) (hν : ν.p = μ.law W)
    (Z : α → β) : ν.law Z = μ.law (Z ∘ W) := by
  funext z
  rw [FinProb.law_comp, ← hν]
  rfl

/-- Entropy of a variable under a pushforward law. -/
theorem H_map_comp (μ : FinProb Ω) (W : Ω → α) (ν : FinProb α) (hν : ν.p = μ.law W)
    (Z : α → β) : ν.H Z = μ.H (Z ∘ W) := by
  unfold FinProb.H
  rw [law_map_comp μ W ν hν Z]

/-- A probability mass function with an atom of mass one charges no other point. -/
theorem eq_of_pos_of_eq_one (q : FinProb α) (a₀ a : α) (h1 : q.p a₀ = 1) (hpos : 0 < q.p a) :
    a = a₀ := by
  by_contra hne
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, a₀} : Finset α))
    (fun x _ _ => q.nonneg x)
  rw [Finset.sum_pair hne, q.sum_one, h1] at this
  linarith

end Generic

section Masks

variable {δ : Type*} {T : ℕ}

/-- Two tuples have the same `mask k` iff they agree before `k`. -/
theorem mask_eq_iff (k : ℕ) (x y : Fin T → δ) :
    mask k x = mask k y ↔ ∀ i : Fin T, i.val < k → x i = y i := by
  constructor
  · intro h i hi
    have := congrFun h i
    simp only [mask, ite_eq_left hi, Option.some.injEq] at this
    exact this
  · intro h
    funext i
    simp only [mask]
    split_ifs with hi
    · rw [h i hi]
    · rfl

/-- `ξ_{<t+1}` carries the same information as `(S_t, ξ_{<t})`. -/
theorem mask_succ_iff (t : Fin T) (x y : Fin T → δ) :
    (x t = y t ∧ mask t.val x = mask t.val y) ↔ mask (t.val + 1) x = mask (t.val + 1) y := by
  rw [mask_eq_iff, mask_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · exact h2 i h
    · have : i = t := Fin.ext h
      subst this
      exact h1
  · intro h
    exact ⟨h t (Nat.lt_succ_self _), fun i hi => h i (by omega)⟩

/-- `mask 0` hides everything. -/
theorem mask_zero_eq (x y : Fin T → δ) : mask 0 x = mask 0 y :=
  (mask_eq_iff 0 x y).2 fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- `mask T` hides nothing. -/
theorem mask_top_iff (x y : Fin T → δ) : mask T x = mask T y ↔ x = y := by
  rw [mask_eq_iff, funext_iff]
  exact ⟨fun h i => h i i.isLt, fun h i _ => h i⟩

end Masks

end MasseyAux

variable {S Ah 𝒢 : Type*} [Fintype S] [Fintype Ah] [Fintype 𝒢] {T : ℕ}

namespace MasseyAux

/-- The `i`-th factor of the rollout weight. -/
def stepW (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T)
    (ax : (Fin T → Ah) × (Fin T → S)) (i : Fin T) : ℝ :=
  (q i (mask i.val ax.1) (mask i.val ax.2)).p (ax.1 i) *
    (κ (prevState s₀ ax.2 i) (ax.1 i)).p (ax.2 i)

/-- The weight of the first `t` steps times the policy factor of step `t`: everything in
`rollWk … (t+1)` except the kernel factor of step `t`. -/
def preW (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (t : Fin T)
    (ax : (Fin T → Ah) × (Fin T → S)) : ℝ :=
  ∏ i : Fin T, if i.val < t.val then stepW κ s₀ q ax i
    else if i.val = t.val then (q i (mask i.val ax.1) (mask i.val ax.2)).p (ax.1 i) else 1

/-- `prevState` at step `i` only reads the states before `i`. -/
theorem prevState_congr (s₀ : S) (x y : Fin T → S) (i : Fin T)
    (h : ∀ j : Fin T, j.val < i.val → x j = y j) : prevState s₀ x i = prevState s₀ y i := by
  unfold prevState
  split_ifs with hi
  · rfl
  · exact h _ (by simp; omega)

/-- The weight of the first `t+1` steps splits into a factor that reads only the actions up
to `t` and the states before `t`, times the kernel factor of step `t`. -/
theorem rollWk_succ_split (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T) (t : Fin T)
    (ax₀ ax₁ : (Fin T → Ah) × (Fin T → S))
    (h1 : ∀ i : Fin T, i.val ≤ t.val → ax₁.1 i = ax₀.1 i)
    (h2 : ∀ i : Fin T, i.val < t.val → ax₁.2 i = ax₀.2 i) :
    rollWk κ s₀ q (t.val + 1) ax₁ =
      preW κ s₀ q t ax₀ * (κ (prevState s₀ ax₀.2 t) (ax₀.1 t)).p (ax₁.2 t) := by
  have hk : (κ (prevState s₀ ax₀.2 t) (ax₀.1 t)).p (ax₁.2 t) =
      ∏ i : Fin T, if i = t then (κ (prevState s₀ ax₀.2 t) (ax₀.1 t)).p (ax₁.2 t) else 1 := by
    simp
  unfold rollWk preW
  rw [hk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hm1 : ∀ k, k ≤ t.val + 1 → mask k ax₁.1 = mask k ax₀.1 := fun k hk =>
    (mask_eq_iff _ _ _).2 fun j hj => h1 j (by omega)
  have hm2 : ∀ k, k ≤ t.val → mask k ax₁.2 = mask k ax₀.2 := fun k hk =>
    (mask_eq_iff _ _ _).2 fun j hj => h2 j (by omega)
  have hp : i.val ≤ t.val → prevState s₀ ax₁.2 i = prevState s₀ ax₀.2 i := fun hi =>
    prevState_congr s₀ _ _ i fun j hj => h2 j (by omega)
  by_cases hlt : i.val < t.val
  · have hit : i ≠ t := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    rw [ite_eq_left (show i.val < t.val + 1 by omega), ite_eq_left hlt, ite_eq_right hit,
      mul_one]
    unfold stepW
    rw [hm1 i.val (by omega), hm2 i.val hlt.le, h1 i hlt.le, h2 i hlt, hp hlt.le]
  · by_cases heq : i.val = t.val
    · have hit : i = t := Fin.ext heq
      subst hit
      rw [ite_eq_left (show i.val < i.val + 1 by omega), ite_eq_right hlt,
        ite_eq_left (rfl : i.val = i.val), ite_eq_left (rfl : i = i)]
      rw [hm1 i.val (by omega), hm2 i.val le_rfl, h1 i le_rfl, hp le_rfl]
    · have hit : i ≠ t := fun h => heq (by rw [h])
      rw [ite_eq_right (show ¬ i.val < t.val + 1 by omega), ite_eq_right hlt, ite_eq_right heq,
        ite_eq_right hit, one_mul]

/-- The law under `G.μ` of a variable of the form `(goal, φ(actions, states))`. -/
theorem law_goal_pair {β : Type*} [Fintype β] (G : Game S Ah 𝒢 T)
    (W : 𝒢 × ((Fin T → Ah) × (Fin T → S)) → 𝒢 × β) (φ : (Fin T → Ah) × (Fin T → S) → β)
    (hW : ∀ ω, W ω = (ω.1, φ ω.2)) (g : 𝒢) (y : β) :
    G.μ.law W (g, y) =
      G.prior.p g * ∑ ax, if φ ax = y then rollW G.κ G.s₀ (G.πh g) ax else 0 := by
  unfold FinProb.law
  rw [Fintype.sum_prod_type, Finset.sum_eq_single g]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ax _ => ?_
    rw [hW]
    simp only [Prod.mk.injEq, true_and]
    split_ifs
    · rfl
    · rw [mul_zero]
  · intro g' _ hg'
    refine Finset.sum_eq_zero fun ax _ => ?_
    simp [hW, hg']
  · intro h
    exact absurd (Finset.mem_univ g) h

/-- A pair `(a_{≤t}, x_{<t})` of masked tuples that some rollout realises. -/
abbrev validPrefix (t : Fin T) (z : (Fin T → Option Ah) × (Fin T → Option S)) : Prop :=
  ∃ ax : (Fin T → Ah) × (Fin T → S), mask (t.val + 1) ax.1 = z.1 ∧ mask t.val ax.2 = z.2

/-- A positive-probability outcome has a positive policy factor at every step. -/
theorem policy_pos (G : Game S Ah 𝒢 T) (g : 𝒢) (a : Fin T → Ah) (x : Fin T → S)
    (h : 0 < G.μ.p (g, (a, x))) (i : Fin T) :
    0 < (G.πh g i (mask i.val a) (mask i.val x)).p (a i) := by
  have h' : G.μ.p (g, (a, x)) = G.prior.p g * rollW G.κ G.s₀ (G.πh g) (a, x) := rfl
  have hr : rollW G.κ G.s₀ (G.πh g) (a, x) ≠ 0 := by
    intro h0
    rw [h', h0, mul_zero] at h
    exact lt_irrefl _ h
  unfold rollW at hr
  have hi := (Finset.prod_ne_zero_iff.1 hr) i (Finset.mem_univ _)
  exact lt_of_le_of_ne ((G.πh g i _ _).nonneg _) (Ne.symm (left_ne_zero_of_mul hi))

/-- Under deterministic pursuit, on a positive-probability outcome each action is the one the
policy selects. -/
theorem act_eq_of_pos (G : Game S Ah 𝒢 T)
    (hdet : ∀ g t ma mx, ∃ a, (G.πh g t ma mx).p a = 1)
    (g : 𝒢) (a : Fin T → Ah) (x : Fin T → S) (h : 0 < G.μ.p (g, (a, x))) (i : Fin T) :
    a i = Classical.choose (hdet g i (mask i.val a) (mask i.val x)) :=
  eq_of_pos_of_eq_one _ _ _ (Classical.choose_spec (hdet g i (mask i.val a) (mask i.val x)))
    (policy_pos G g a x h i)

end MasseyAux

namespace Game

variable (G : Game S Ah 𝒢 T)

/-- Equation message-independent-kernel: the kernel does not read the goal, so given the
actions so far and the earlier states, the next state is independent of the goal. -/
theorem kernel_indep (t : Fin T) :
    G.μ.condMI goalRV (fun ω => stsRV ω t)
      (fun ω => (mask (t.val + 1) (actsRV ω), mask t.val (stsRV ω))) = 0 := by
  refine FinProb.condMI_eq_zero_of_factor _ _ _ _
    (fun g z => if h : MasseyAux.validPrefix t z then
      G.prior.p g * MasseyAux.preW G.κ G.s₀ (G.πh g) t (Classical.choose h) else 0)
    (fun s' z => if h : MasseyAux.validPrefix t z then
      (G.κ (prevState G.s₀ (Classical.choose h).2 t) ((Classical.choose h).1 t)).p s' else 0) ?_
  rintro g s' ⟨ma, mx⟩
  rw [MasseyAux.law_goal_pair G
    (pair goalRV (pair (fun ω => stsRV ω t)
      (fun ω => (mask (t.val + 1) (actsRV ω), mask t.val (stsRV ω)))))
    (fun ax => (ax.2 t, (mask (t.val + 1) ax.1, mask t.val ax.2))) (fun _ => rfl)]
  by_cases hP : MasseyAux.validPrefix t (ma, mx)
  · rw [dite_eq_left hP, dite_eq_left hP]
    have hs := Classical.choose_spec hP
    set ax₀ := Classical.choose hP
    have hs1 : mask (t.val + 1) ax₀.1 = ma := hs.1
    have hs2 : mask t.val ax₀.2 = mx := hs.2
    let ax₁ : (Fin T → Ah) × (Fin T → S) := (ax₀.1, Function.update ax₀.2 t s')
    have h1 : ∀ i : Fin T, i.val ≤ t.val → ax₁.1 i = ax₀.1 i := fun _ _ => rfl
    have h2 : ∀ i : Fin T, i.val < t.val → ax₁.2 i = ax₀.2 i := fun i hi =>
      Function.update_of_ne (Fin.ne_of_val_ne (Nat.ne_of_lt hi)) _ _
    have h3 : ax₁.2 t = s' := Function.update_self _ _ _
    have hsplit := MasseyAux.rollWk_succ_split G.κ G.s₀ (G.πh g) t ax₀ ax₁ h1 h2
    rw [h3] at hsplit
    have hsum := rollW_sum_prefix G.κ G.s₀ (G.πh g) (t.val + 1) ax₁
    rw [mul_assoc, ← hsplit, ← hsum]
    congr 1
    refine Finset.sum_congr rfl fun ax _ => ?_
    have hiff : (ax.2 t, (mask (t.val + 1) ax.1, mask t.val ax.2)) = (s', (ma, mx)) ↔
        (mask (t.val + 1) ax.1 = mask (t.val + 1) ax₁.1 ∧
          mask (t.val + 1) ax.2 = mask (t.val + 1) ax₁.2) := by
      rw [← hs1, ← hs2]
      simp only [Prod.mk.injEq]
      rw [← MasseyAux.mask_succ_iff t ax.2 ax₁.2]
      have hm : mask t.val ax₁.2 = mask t.val ax₀.2 := (MasseyAux.mask_eq_iff _ _ _).2 h2
      rw [h3, hm]
      exact ⟨fun ⟨a, b, c⟩ => ⟨b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, b, c⟩⟩
    by_cases hc : (ax.2 t, (mask (t.val + 1) ax.1, mask t.val ax.2)) = (s', (ma, mx))
    · rw [ite_eq_left hc, ite_eq_left (hiff.1 hc)]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hiff.2 h))]
  · rw [dite_eq_right hP, dite_eq_right hP, zero_mul, Finset.sum_eq_zero, mul_zero]
    intro ax _
    refine ite_eq_right fun hc => ?_
    simp only [Prod.mk.injEq] at hc
    exact hP ⟨ax, hc.2.1, hc.2.2⟩

/-- The revelation of the game, defined through the trajectory in `S^{T+1}`, is the mutual
information between the goal and the state sequence (the initial state is fixed). -/
theorem rev_eq_MI_sts : G.rev = G.μ.MI goalRV stsRV := by
  have hJ : (joint G.prior G.trajLaw).p = G.μ.law (fun ω => (ω.1, trajOf G.s₀ ω.2.2)) := by
    funext gξ
    obtain ⟨g, ξ⟩ := gξ
    rw [MasseyAux.law_goal_pair G (fun ω => (ω.1, trajOf G.s₀ ω.2.2))
      (fun ax => trajOf G.s₀ ax.2) (fun _ => rfl)]
    rfl
  have inj : Function.Injective (trajOf G.s₀ : (Fin T → S) → Fin (T + 1) → S) :=
    fun x y h => Fin.cons_right_injective (α := fun _ => S) G.s₀ h
  unfold RevealingGoals.Game.rev Rev FinProb.MI
  rw [MasseyAux.H_map_comp G.μ _ _ hJ, MasseyAux.H_map_comp G.μ _ _ hJ,
    MasseyAux.H_map_comp G.μ _ _ hJ]
  rw [MasseyAux.H_eq_of_iff G.μ (Prod.snd ∘ fun ω => (ω.1, trajOf G.s₀ ω.2.2)) stsRV
      (fun ω ω' => inj.eq_iff),
    MasseyAux.H_eq_of_iff G.μ (pair Prod.fst Prod.snd ∘ fun ω => (ω.1, trajOf G.s₀ ω.2.2))
      (pair goalRV stsRV) (fun ω ω' => by simp [pair, inj.eq_iff, goalRV, stsRV])]
  rfl

/-- Chain rule over the window: `∑_t I(G; S_t | ξ_{<t}) = I(G; ξ)`. -/
theorem sum_condMI_goal :
    ∑ t : Fin T, G.μ.condMI goalRV (fun ω => stsRV ω t) (fun ω => mask t.val (stsRV ω)) =
      G.μ.MI goalRV stsRV := by
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, c = fun k => G.μ.H (pair goalRV (fun ω => mask k (stsRV ω))) -
      G.μ.H (fun ω => mask k (stsRV ω)) := ⟨_, rfl⟩
  have hstep : ∀ t : Fin T, G.μ.condMI goalRV (fun ω => stsRV ω t)
      (fun ω => mask t.val (stsRV ω)) = c t.val - c (t.val + 1) := by
    intro t
    have e1 : G.μ.H (pair (fun ω => stsRV ω t) (fun ω => mask t.val (stsRV ω))) =
        G.μ.H (fun ω => mask (t.val + 1) (stsRV ω)) :=
      MasseyAux.H_eq_of_iff _ _ _ fun ω ω' => by
        simp only [pair, Prod.mk.injEq]; exact MasseyAux.mask_succ_iff t _ _
    have e2 : G.μ.H (pair goalRV (pair (fun ω => stsRV ω t) (fun ω => mask t.val (stsRV ω)))) =
        G.μ.H (pair goalRV (fun ω => mask (t.val + 1) (stsRV ω))) :=
      MasseyAux.H_eq_of_iff _ _ _ fun ω ω' => by
        simp only [pair, Prod.mk.injEq]; exact and_congr Iff.rfl (MasseyAux.mask_succ_iff t _ _)
    unfold FinProb.condMI
    rw [e1, e2]
    simp only [hc]
    ring
  rw [Finset.sum_congr rfl fun t _ => hstep t,
    Fin.sum_univ_eq_sum_range (fun k => c k - c (k + 1)) T, Finset.sum_range_sub']
  have h0 : c 0 = G.μ.H goalRV := by
    simp only [hc]
    rw [MasseyAux.H_const G.μ (fun ω => mask 0 (stsRV ω)) (fun _ _ => MasseyAux.mask_zero_eq _ _),
      MasseyAux.H_eq_of_iff G.μ (pair goalRV (fun ω => mask 0 (stsRV ω))) goalRV
        (fun ω ω' => by
          simp only [pair, Prod.mk.injEq]
          exact ⟨fun h => h.1, fun h => ⟨h, MasseyAux.mask_zero_eq _ _⟩⟩)]
    ring
  have hT : c T = G.μ.H (pair goalRV stsRV) - G.μ.H stsRV := by
    simp only [hc]
    rw [MasseyAux.H_eq_of_iff G.μ (fun ω => mask T (stsRV ω)) stsRV
        (fun ω ω' => MasseyAux.mask_top_iff _ _),
      MasseyAux.H_eq_of_iff G.μ (pair goalRV (fun ω => mask T (stsRV ω))) (pair goalRV stsRV)
        (fun ω ω' => by simp only [pair, Prod.mk.injEq, MasseyAux.mask_top_iff])]
  rw [h0, hT]
  unfold FinProb.MI
  ring

/-- **Equation massey-identity.** `I(A_h → ξ) = Rev + I(A_h → ξ | G)`. -/
theorem massey_identity : G.dirInfo = G.rev + G.dirInfoGivenGoal := by
  have key : ∀ t : Fin T,
      G.μ.condMI (fun ω => mask (t.val + 1) (actsRV ω)) (fun ω => stsRV ω t)
          (fun ω => mask t.val (stsRV ω)) =
        G.μ.condMI goalRV (fun ω => stsRV ω t) (fun ω => mask t.val (stsRV ω)) +
        G.μ.condMI (fun ω => mask (t.val + 1) (actsRV ω)) (fun ω => stsRV ω t)
          (fun ω => (mask t.val (stsRV ω), goalRV ω)) := by
    intro t
    -- `I(A_{≤t}, G; S_t | ξ_{<t})` expanded in the two orders
    have h1 := G.μ.condMI_chain (fun ω => mask (t.val + 1) (actsRV ω)) goalRV
      (fun ω => stsRV ω t) (fun ω => mask t.val (stsRV ω))
    have h2 := G.μ.condMI_chain goalRV (fun ω => mask (t.val + 1) (actsRV ω))
      (fun ω => stsRV ω t) (fun ω => mask t.val (stsRV ω))
    -- the kernel does not read the goal
    have h3 : G.μ.condMI goalRV (fun ω => stsRV ω t)
        (pair (fun ω => mask (t.val + 1) (actsRV ω)) (fun ω => mask t.val (stsRV ω))) = 0 :=
      G.kernel_indep t
    -- reordering the pairs
    have h4 : G.μ.condMI (pair (fun ω => mask (t.val + 1) (actsRV ω)) goalRV)
          (fun ω => stsRV ω t) (fun ω => mask t.val (stsRV ω)) =
        G.μ.condMI (pair goalRV (fun ω => mask (t.val + 1) (actsRV ω)))
          (fun ω => stsRV ω t) (fun ω => mask t.val (stsRV ω)) :=
      MasseyAux.condMI_congr _ _ _ _ _ _
        (fun ω ω' => by simp only [pair, Prod.mk.injEq]; exact and_comm) (fun _ _ => Iff.rfl)
    have h5 : G.μ.condMI (fun ω => mask (t.val + 1) (actsRV ω)) (fun ω => stsRV ω t)
          (pair goalRV (fun ω => mask t.val (stsRV ω))) =
        G.μ.condMI (fun ω => mask (t.val + 1) (actsRV ω)) (fun ω => stsRV ω t)
          (fun ω => (mask t.val (stsRV ω), goalRV ω)) :=
      MasseyAux.condMI_congr _ _ _ _ _ _ (fun _ _ => Iff.rfl)
        (fun ω ω' => by simp only [pair, Prod.mk.injEq]; exact and_comm)
    linarith
  unfold RevealingGoals.Game.dirInfo RevealingGoals.dirInfo RevealingGoals.Game.dirInfoGivenGoal
    RevealingGoals.dirInfoGiven
  rw [G.rev_eq_MI_sts, ← G.sum_condMI_goal, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ => key t

theorem dirInfoGivenGoal_nonneg : 0 ≤ G.dirInfoGivenGoal := by
  unfold RevealingGoals.Game.dirInfoGivenGoal RevealingGoals.dirInfoGiven
  exact Finset.sum_nonneg fun t _ => FinProb.condMI_nonneg _ _ _ _

/-- **Theorem 1, middle inequality (Massey's converse).** -/
theorem rev_le_dirInfo : G.rev ≤ G.dirInfo := by
  rw [G.massey_identity]
  linarith [G.dirInfoGivenGoal_nonneg]

/-- **Remark 1 (deterministic pursuit).** If every goal-conditioned policy is deterministic,
the goal-blind influence vanishes and revelation equals the realised influence-information. -/
theorem deterministic_pursuit
    (hdet : ∀ g t ma mx, ∃ a, (G.πh g t ma mx).p a = 1) :
    G.dirInfoGivenGoal = 0 ∧ G.rev = G.dirInfo := by
  have hzero : G.dirInfoGivenGoal = 0 := by
    unfold RevealingGoals.Game.dirInfoGivenGoal RevealingGoals.dirInfoGiven
    refine Finset.sum_eq_zero fun t _ => ?_
    apply MasseyAux.condMI_eq_zero_of_ae_det
    rintro ⟨g, a, x⟩ ⟨g', a', x'⟩ hω hω' hz
    simp only [stsRV, goalRV, Prod.mk.injEq] at hz
    obtain ⟨hx, rfl⟩ := hz
    show mask (t.val + 1) a = mask (t.val + 1) a'
    have hpa := MasseyAux.act_eq_of_pos G hdet g a x hω
    have hpa' := MasseyAux.act_eq_of_pos G hdet g a' x' hω'
    -- induction on time: the actions up to `t` are a function of the goal and `ξ_{<t}`
    have key : ∀ n : ℕ, ∀ i : Fin T, i.val = n → n < t.val + 1 → a i = a' i := by
      intro n
      refine Nat.strong_induction_on n fun n ih => ?_
      intro i hi hn
      have hma : mask i.val a = mask i.val a' :=
        (MasseyAux.mask_eq_iff _ _ _).2 fun j hj => ih j.val (by omega) j rfl (by omega)
      have hmx : mask i.val x = mask i.val x' :=
        (MasseyAux.mask_eq_iff _ _ _).2 fun j hj =>
          (MasseyAux.mask_eq_iff _ _ _).1 hx j (by omega)
      rw [hpa i, hpa' i, hma, hmx]
    exact (MasseyAux.mask_eq_iff _ _ _).2 fun i hi => key i.val i rfl hi
  exact ⟨hzero, by rw [G.massey_identity, hzero, add_zero]⟩

end Game

end RevealingGoals
