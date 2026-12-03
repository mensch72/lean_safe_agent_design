import RevealingGoals.Game
import RevealingGoals.InfoBasic
import RevealingGoals.InfoKL
import RevealingGoals.Analytic
import RevealingGoals.Scramble
import RevealingGoals.Massey
import RevealingGoals.Feasibility
import RevealingGoals.Capability

/-!
# Proposition 2 (capacity without revelation): the construction

`N = n + 2` goals, a board of `m` binary toggles, horizon `T`. States are pairs
(location, board) with location the hub (`none`) or a room (`some j`). The human's
actions are `go j`, `flip i`, `wait`. Under the robot policy `tog` the toggles respond and
the `go` actions are inert; under `ass` the `go` actions respond from the hub, rooms are
absorbing and the toggles are inert. Each robot policy is a constant deterministic one, so
the induced channel is the corresponding deterministic step function.
-/

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace RevealingGoals

/-- The point mass at `a`. -/
def dirac {α : Type*} [Fintype α] (a : α) : FinProb α where
  p := fun x => if x = a then 1 else 0
  nonneg := fun x => by split_ifs <;> norm_num
  sum_one := by simp

namespace CapSep

/-! ### General helper lemmas

They are kept in the namespace `CapSep` so that they cannot clash with helper lemmas other
files add to `FinProb`. -/

section General

variable {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]

/-- Laws agree when the variables agree almost surely. -/
theorem law_congr_ae (μ : FinProb Ω) {X X' : Ω → α} (h : ∀ ω, μ.p ω ≠ 0 → X ω = X' ω) :
    μ.law X = μ.law X' := by
  funext x
  unfold FinProb.law
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : μ.p ω = 0
  · simp [hω]
  · rw [h ω hω]

theorem H_congr_ae (μ : FinProb Ω) {X X' : Ω → α} (h : ∀ ω, μ.p ω ≠ 0 → X ω = X' ω) :
    μ.H X = μ.H X' := by
  unfold FinProb.H
  rw [law_congr_ae μ h]

/-- Variables that are functions of each other have the same entropy. -/
theorem H_eq_of_fun (μ : FinProb Ω) (X : Ω → α) (Y : Ω → β) (f : α → β) (g : β → α)
    (hf : ∀ ω, Y ω = f (X ω)) (hg : ∀ ω, X ω = g (Y ω)) : μ.H X = μ.H Y := by
  have h1 : Y = f ∘ X := funext hf
  have h2 : X = g ∘ Y := funext hg
  apply le_antisymm
  · calc μ.H X = μ.H (g ∘ Y) := congrArg μ.H h2
      _ ≤ μ.H Y := μ.H_comp_le Y g
  · calc μ.H Y = μ.H (f ∘ X) := congrArg μ.H h1
      _ ≤ μ.H X := μ.H_comp_le X f

/-- A constant has zero entropy. -/
theorem H_const (μ : FinProb Ω) (c : α) : μ.H (fun _ => c) = 0 := by
  apply le_antisymm _ (μ.H_nonneg _)
  have h1 : (fun _ : Ω => c) = (fun _ : Unit => c) ∘ (fun _ : Ω => ()) := rfl
  rw [h1]
  calc μ.H ((fun _ : Unit => c) ∘ (fun _ : Ω => ())) ≤ μ.H (fun _ : Ω => ()) :=
        μ.H_comp_le _ _
    _ ≤ log2 (Fintype.card Unit) := μ.H_le_log_card _
    _ = 0 := by simp

/-- Entropy is at most the log of the size of any set carrying the law. -/
theorem H_le_log_of_support (μ : FinProb Ω) (X : Ω → α) (R : Finset α)
    (hR : ∀ x, x ∉ R → μ.law X x = 0) {K : ℕ} (hK : R.card ≤ K) : μ.H X ≤ log2 K := by
  have hsum : ∑ x ∈ R, μ.law X x = 1 := by
    rw [← μ.law_sum_one X]
    exact Finset.sum_subset (Finset.subset_univ R) (fun x _ hx => hR x hx)
  have hne : R.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hsum
    norm_num at hsum
  have : Nonempty R := hne.to_subtype
  let ν : FinProb R :=
    { p := fun r => μ.law X r.1
      nonneg := fun r => μ.law_nonneg X r.1
      sum_one := by rw [Finset.sum_coe_sort R (fun x => μ.law X x)]; exact hsum }
  have hlaw : μ.law X = ν.law Subtype.val := by
    funext x
    show μ.law X x = ∑ r : R, if r.1 = x then μ.law X r.1 else 0
    by_cases hx : x ∈ R
    · rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro r _ hr
        have : r.1 ≠ x := fun h => hr (Subtype.ext h)
        simp [this]
      · simp
    · rw [hR x hx]
      refine (Finset.sum_eq_zero fun r _ => ?_).symm
      have : r.1 ≠ x := fun h => hx (h ▸ r.2)
      simp [this]
  have hpos : (0 : ℝ) < R.card := by exact_mod_cast hne.card_pos
  calc μ.H X = ν.H Subtype.val := μ.H_congr ν X Subtype.val hlaw
    _ = ν.H (Subtype.val ∘ id) := rfl
    _ = ν.H id := ν.H_comp_of_injective id Subtype.val Subtype.val_injective
    _ ≤ log2 (Fintype.card R) := ν.H_le_log_card id
    _ = log2 R.card := by rw [Fintype.card_coe]
    _ ≤ log2 K := Real.logb_le_logb_of_le (by norm_num) hpos (by exact_mod_cast hK)

/-- The entropy of a law taking only the values `0` and `c`. -/
theorem entropy_of_two_valued (L : α → ℝ) (c : ℝ) (hL : ∀ x, L x = 0 ∨ L x = c)
    (hsum : ∑ x, L x = 1) : entropy L = -log2 c := by
  unfold entropy
  have h : ∀ x, -(L x * log2 (L x)) = -(log2 c) * L x := by
    intro x
    rcases hL x with h | h <;> rw [h] <;> ring
  simp_rw [h]
  rw [← Finset.mul_sum, hsum, mul_one]

/-- A sum of indicator weights along an injective map takes the value `0` or `c`. -/
theorem sum_ite_injective_eq [DecidableEq α] (f : β → α) (hf : Function.Injective f) (y : α)
    (c : ℝ) :
    (∑ u, if y = f u then c else 0) = 0 ∨ (∑ u, if y = f u then c else 0) = c := by
  by_cases h : ∃ u, f u = y
  · obtain ⟨u, hu⟩ := h
    right
    rw [Finset.sum_eq_single u]
    · simp [hu]
    · intro u' _ hu'
      have : y ≠ f u' := fun h' => hu' (hf (h'.symm.trans hu.symm))
      simp [this]
    · simp
  · left
    refine Finset.sum_eq_zero fun u _ => ?_
    have : y ≠ f u := fun h' => h ⟨u, h'.symm⟩
    simp [this]

/-- A product of factors each equal to `0` or `c` is `0` or `c ^ card`. -/
theorem prod_two_valued {ι : Type*} [Fintype ι] (F : ι → ℝ) (c : ℝ)
    (hF : ∀ i, F i = 0 ∨ F i = c) :
    (∏ i, F i) = 0 ∨ (∏ i, F i) = c ^ Fintype.card ι := by
  by_cases h : ∃ i, F i = 0
  · obtain ⟨i, hi⟩ := h
    left
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  · right
    push Not at h
    rw [Finset.prod_congr rfl (fun i _ => (hF i).resolve_left (h i)), Finset.prod_const,
      Finset.card_univ]

end General

section Rollouts

variable {S Ah : Type*} [Fintype S] [Fintype Ah] {T : ℕ}

theorem prevState_of_eq_zero (s₀ : S) (x : Fin T → S) (t : Fin T) (h : t.val = 0) :
    prevState s₀ x t = s₀ := by
  unfold prevState
  simp [h]

theorem prevState_of_ne_zero (s₀ : S) (x : Fin T → S) (t : Fin T) (h : t.val ≠ 0) :
    prevState s₀ x t = x ⟨t.val - 1, by omega⟩ := by
  unfold prevState
  simp [h]

theorem prevState_congr (s₀ : S) (x y : Fin T → S) (t : Fin T)
    (h : ∀ t' : Fin T, t'.val < t.val → x t' = y t') :
    prevState s₀ x t = prevState s₀ y t := by
  unfold prevState
  split_ifs with h0
  · rfl
  · exact h _ (by simp only; omega)

/-- A state sequence that follows a step rule from `s₀` is unique. -/
theorem eq_of_recursion (s₀ : S) (G : Fin T → S → S) (x y : Fin T → S)
    (hx : ∀ t, x t = G t (prevState s₀ x t)) (hy : ∀ t, y t = G t (prevState s₀ y t)) :
    x = y := by
  have key : ∀ i : ℕ, ∀ h : i < T, x ⟨i, h⟩ = y ⟨i, h⟩ := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro h
      rw [hx ⟨i, h⟩, hy ⟨i, h⟩,
        prevState_congr s₀ x y ⟨i, h⟩ (fun t' ht' => ih t'.val ht' t'.isLt)]
  funext t
  exact key t.val t.isLt

/-- The law of the state sequence under a rollout. -/
theorem roll_law_snd (κ : S → Ah → FinProb S) (s₀ : S) (q : Policy S Ah T)
    (x : Fin T → S) :
    (roll κ s₀ q).law Prod.snd x = ∑ a, rollW κ s₀ q (a, x) := by
  unfold FinProb.law
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [roll]
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp

/-- On the support of a rollout through a deterministic channel, every state is the step of
the previous one under the chosen action. -/
theorem rollW_ne_zero_det (step : S → Ah → S) (κ : S → Ah → FinProb S)
    (hκ : ∀ s a s', (κ s a).p s' ≠ 0 → s' = step s a) (s₀ : S) (q : Policy S Ah T)
    (a : Fin T → Ah) (x : Fin T → S) (h : rollW κ s₀ q (a, x) ≠ 0) (t : Fin T) :
    x t = step (prevState s₀ x t) (a t) := by
  unfold rollW at h
  rw [Finset.prod_ne_zero_iff] at h
  exact hκ _ _ _ (right_ne_zero_of_mul (h t (Finset.mem_univ t)))

/-- A state sequence of positive probability follows the step rule for some actions. -/
theorem law_snd_ne_zero_det (step : S → Ah → S) (κ : S → Ah → FinProb S)
    (hκ : ∀ s a s', (κ s a).p s' ≠ 0 → s' = step s a) (s₀ : S) (q : Policy S Ah T)
    (x : Fin T → S) (hx : (roll κ s₀ q).law Prod.snd x ≠ 0) :
    ∃ a : Fin T → Ah, ∀ t, x t = step (prevState s₀ x t) (a t) := by
  rw [roll_law_snd] at hx
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact ⟨a, rollW_ne_zero_det step κ hκ s₀ q a x ha⟩

/-- The previous state read off a masked prefix. -/
def prevM (s₀ : S) (mx : Fin T → Option S) (t : Fin T) : S :=
  if h : t.val = 0 then s₀ else (mx ⟨t.val - 1, by omega⟩).getD s₀

theorem prevM_mask (s₀ : S) (x : Fin T → S) (t : Fin T) :
    prevM s₀ (mask t.val x) t = prevState s₀ x t := by
  unfold prevM prevState
  split_ifs with h
  · rfl
  · simp only [mask]
    rw [ite_eq_left (show t.val - 1 < t.val by omega)]
    rfl

/-- Through a deterministic channel, directed information is the entropy of the state
sequence, whatever the policy. -/
theorem dirInfo_roll_det (step : S → Ah → S) (κ : S → Ah → FinProb S)
    (hκ : ∀ s a s', (κ s a).p s' ≠ 0 → s' = step s a) (s₀ : S) (q : Policy S Ah T) :
    dirInfo (roll κ s₀ q) Prod.fst Prod.snd = (roll κ s₀ q).H Prod.snd := by
  set μ := roll κ s₀ q with hμ
  have hstep : ∀ t : Fin T,
      μ.condMI (fun ω => mask (t.val + 1) ω.1) (fun ω => ω.2 t) (fun ω => mask t.val ω.2) =
        μ.H (fun ω => mask (t.val + 1) ω.2) - μ.H (fun ω => mask t.val ω.2) := by
    intro t
    -- the next state is almost surely a function of the actions so far and the past states
    let f : (Fin T → Option Ah) × (Fin T → Option S) → S := fun p =>
      match p.1 t with
      | some a => step (prevM s₀ p.2 t) a
      | none => s₀
    let g : (Fin T → Option Ah) × (Fin T → Option S) →
        (Fin T → Option Ah) × (S × (Fin T → Option S)) := fun p => (p.1, (f p, p.2))
    have hg : Function.Injective g := by
      intro p p' h
      simp only [g, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2.2
    have e1 : μ.H (pair (fun ω => mask (t.val + 1) ω.1)
          (pair (fun ω => ω.2 t) (fun ω => mask t.val ω.2))) =
        μ.H (pair (fun ω => mask (t.val + 1) ω.1) (fun ω => mask t.val ω.2)) := by
      rw [H_congr_ae μ (X' := g ∘ pair (fun ω => mask (t.val + 1) ω.1)
          (fun ω => mask t.val ω.2))]
      · exact μ.H_comp_of_injective _ g hg
      · intro ω hω
        have hx := rollW_ne_zero_det step κ hκ s₀ q ω.1 ω.2 hω t
        have hm : mask (t.val + 1) ω.1 t = some (ω.1 t) := by
          simp [mask]
        simp only [pair, Function.comp, g, f, hm, prevM_mask]
        rw [← hx]
    have e2 : μ.H (pair (fun ω => ω.2 t) (fun ω => mask t.val ω.2)) =
        μ.H (fun ω => mask (t.val + 1) ω.2) := by
      refine H_eq_of_fun μ _ _
        (fun p i => if i.val < t.val then p.2 i else if i.val = t.val then some p.1 else none)
        (fun mm => ((mm t).getD s₀, fun i => if i.val < t.val then mm i else none)) ?_ ?_
      · intro ω
        funext i
        simp only [pair, mask]
        by_cases h1 : i.val < t.val
        · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_left h1]
        · rw [ite_eq_right h1]
          by_cases h2 : i.val = t.val
          · rw [ite_eq_left (by omega), ite_eq_left h2, Fin.ext h2]
          · rw [ite_eq_right (by omega), ite_eq_right h2]
      · intro ω
        refine Prod.ext ?_ ?_
        · simp [pair, mask]
        · funext i
          show mask t.val ω.2 i = if i.val < t.val then mask (t.val + 1) ω.2 i else none
          simp only [mask]
          by_cases h1 : i.val < t.val
          · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (by omega)]
          · rw [ite_eq_right h1, ite_eq_right h1]
    unfold FinProb.condMI
    rw [e1, e2]
    unfold FinProb.H
    ring
  unfold dirInfo
  rw [Finset.sum_congr rfl (fun t _ => hstep t)]
  rw [Fin.sum_univ_eq_sum_range (fun i => μ.H (fun ω => mask (i + 1) ω.2) -
    μ.H (fun ω => mask i ω.2)) T]
  rw [Finset.sum_range_sub (fun i => μ.H (fun ω => mask i ω.2))]
  have h0 : (fun ω : (Fin T → Ah) × (Fin T → S) => mask 0 ω.2) = fun _ => (fun _ => none) := by
    funext ω i
    simp [mask]
  have hT : μ.H (fun ω => mask T ω.2) = μ.H Prod.snd := by
    have : (fun ω : (Fin T → Ah) × (Fin T → S) => mask T ω.2) = (mask T) ∘ Prod.snd := rfl
    rw [this]
    apply μ.H_comp_of_injective
    intro v w hvw
    funext i
    have := congrFun hvw i
    simpa [mask, i.isLt] using this
  rw [h0, H_const, hT, sub_zero]

/-- Through a deterministic channel, every state sequence of positive probability lies in
`R`, so empowerment is at most `log₂ K` when `R` has at most `K` elements. -/
theorem empow_le_of_support [Nonempty Ah] (step : S → Ah → S) (κ : S → Ah → FinProb S)
    (hκ : ∀ s a s', (κ s a).p s' ≠ 0 → s' = step s a) (s₀ : S) (R : Finset (Fin T → S))
    (hR : ∀ x : Fin T → S, (∃ a : Fin T → Ah, ∀ t, x t = step (prevState s₀ x t) (a t)) →
      x ∈ R)
    {K : ℕ} (hK : R.card ≤ K) : empow κ s₀ T ≤ log2 K := by
  have : Nonempty (Policy S Ah T) := ⟨fun _ _ _ => dirac (Classical.arbitrary Ah)⟩
  unfold empow
  refine ciSup_le fun q => ?_
  rw [dirInfo_roll_det step κ hκ s₀ q]
  refine H_le_log_of_support _ _ R (fun x hx => ?_) hK
  by_contra h
  exact hx (hR x (law_snd_ne_zero_det step κ hκ s₀ q x h))

/-- A policy that ignores the history: the law of the state sequence factorises over time. -/
theorem roll_law_snd_open (κ : S → Ah → FinProb S) (s₀ : S) (d : Fin T → FinProb Ah)
    (x : Fin T → S) :
    (roll κ s₀ (fun t _ _ => d t)).law Prod.snd x =
      ∏ t, ∑ a', (d t).p a' * (κ (prevState s₀ x t) a').p (x t) := by
  rw [roll_law_snd, Fintype.prod_sum]
  rfl

theorem prevState_succ (s₀ : S) (x : Fin T → S) (i : ℕ) (h : i + 1 < T) :
    prevState s₀ x ⟨i + 1, h⟩ = x ⟨i, by omega⟩ := by
  rw [prevState_of_ne_zero s₀ x _ (by simp)]
  rfl

/-- A mass function concentrated on one point, stated without decidability instances. -/
def IsPt {α : Type*} [Fintype α] (P : FinProb α) (x₀ : α) : Prop :=
  P.p x₀ = 1 ∧ ∀ x, x ≠ x₀ → P.p x = 0

theorem isPt_dirac {α : Type*} [Fintype α] (a : α) : IsPt (dirac a) a :=
  ⟨by simp [dirac], fun x hx => by simp [dirac, hx]⟩

/-- Deterministic channel and a constant deterministic policy: the rollout is a point mass
on the constant action sequence and the run `r` it produces. -/
theorem roll_isPt (step : S → Ah → S) (κ : S → Ah → FinProb S)
    (hκ : ∀ s a, IsPt (κ s a) (step s a)) (s₀ : S) (aStar : Ah)
    (q : Policy S Ah T) (hq : ∀ t ma mx, IsPt (q t ma mx) aStar)
    (r : Fin T → S) (hr : ∀ t, r t = step (prevState s₀ r t) aStar) :
    IsPt (roll κ s₀ q) ((fun _ => aStar), r) := by
  refine ⟨?_, fun ax hax => ?_⟩
  · show rollW κ s₀ q ((fun _ => aStar), r) = 1
    unfold rollW
    refine Finset.prod_eq_one fun t _ => ?_
    simp only
    rw [(hq _ _ _).1]
    conv_lhs => rw [hr t]
    rw [(hκ _ _).1, mul_one]
  · obtain ⟨a, x⟩ := ax
    show rollW κ s₀ q (a, x) = 0
    by_contra hne
    apply hax
    have hne' := Finset.prod_ne_zero_iff.1 hne
    have ha : ∀ t, a t = aStar := fun t => by
      have := left_ne_zero_of_mul (hne' t (Finset.mem_univ t))
      by_contra h'
      exact this ((hq _ _ _).2 _ h')
    have hx : ∀ t, x t = step (prevState s₀ x t) aStar := fun t => by
      have := right_ne_zero_of_mul (hne' t (Finset.mem_univ t))
      by_contra h'
      simp only [ha t] at this
      exact this ((hκ _ _).2 _ h')
    rw [eq_of_recursion s₀ (fun _ s => step s aStar) x r hx hr]
    simp only [Prod.mk.injEq, and_true]
    funext t
    exact ha t

end Rollouts

/-- The image of a point mass is a point mass. -/
theorem isPt_law {Ω α : Type*} [Fintype Ω] [Fintype α] (μ : FinProb Ω) (ω₀ : Ω)
    (hμ : IsPt μ ω₀) (X : Ω → α) : IsPt (μ.map X) (X ω₀) := by
  refine ⟨?_, fun x hx => ?_⟩
  · show μ.law X (X ω₀) = 1
    unfold FinProb.law
    rw [Finset.sum_eq_single ω₀]
    · simp [hμ.1]
    · intro ω _ hω
      simp [hμ.2 ω hω]
    · simp
  · show μ.law X x = 0
    unfold FinProb.law
    refine Finset.sum_eq_zero fun ω _ => ?_
    by_cases hω : ω = ω₀
    · subst hω
      simp [Ne.symm hx]
    · simp [hμ.2 ω hω]

/-- Two point masses at the same point have the same mass function. -/
theorem isPt_p_eq {α : Type*} [Fintype α] {P Q : FinProb α} {x₀ : α} (hP : IsPt P x₀)
    (hQ : IsPt Q x₀) : P.p = Q.p := by
  funext x
  by_cases hx : x = x₀
  · rw [hx, hP.1, hQ.1]
  · rw [hP.2 x hx, hQ.2 x hx]

/-- The probability of an event under a point mass. -/
theorem isPt_prob {α : Type*} [Fintype α] {P : FinProb α} {x₀ : α} (hP : IsPt P x₀)
    (E : α → Prop) : P.prob E = if E x₀ then 1 else 0 := by
  unfold FinProb.prob
  rw [Finset.sum_eq_single x₀]
  · simp [hP.1]
  · intro x _ hx
    simp [hP.2 x hx]
  · simp

/-- The telescoping product `∏_{i<k} R(i+1)/R(i) = R(k)/R(0)` for a nonvanishing `R`. -/
theorem prod_range_ratio (R : ℕ → ℝ) (hR : ∀ i, R i ≠ 0) (k : ℕ) :
    ∏ i ∈ Finset.range k, R (i + 1) / R i = R k / R 0 := by
  induction k with
  | zero => simp [hR 0]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [hR k, hR 0]

variable (n m T : ℕ)

/-- States: location (`none` = hub, `some j` = room `j`) and board configuration. -/
abbrev St : Type := Option (Fin (n + 2)) × (Fin m → Bool)

/-- Human actions: `Sum.inl j` is `go j`, `Sum.inr (Sum.inl i)` is `flip i`,
`Sum.inr (Sum.inr ())` is `wait`. -/
abbrev Act : Type := Fin (n + 2) ⊕ (Fin m ⊕ Unit)

/-- Dynamics under `tog`: `flip i` toggles bit `i`; every other action is inert. -/
def stepTog : St n m → Act n m → St n m
  | (x, b), Sum.inr (Sum.inl i) => (x, Function.update b i (!b i))
  | s, _ => s

/-- Dynamics under `ass`: `go j` moves from the hub to room `j`; rooms are absorbing;
every other action is inert. -/
def stepAss : St n m → Act n m → St n m
  | (none, b), Sum.inl j => (some j, b)
  | s, _ => s

/-- The induced channel under `tog`. -/
def κTog (s : St n m) (a : Act n m) : FinProb (St n m) := dirac (stepTog n m s a)

/-- The induced channel under `ass`. -/
def κAss (s : St n m) (a : Act n m) : FinProb (St n m) := dirac (stepAss n m s a)

/-- The initial state: the hub, all toggles off. -/
def s₀ : St n m := (none, fun _ => false)

/-- Pursuit: with goal `j` the human plays `go j` at every step. -/
def pursuit : Fin (n + 2) → Policy (St n m) (Act n m) T := fun g _ _ _ => dirac (Sum.inl g)

/-- The target set of goal `j`: the states located in room `j`. -/
def target (g : Fin (n + 2)) : Finset (St n m) := Finset.univ.filter fun s => s.1 = some g

/-- The first-outcome goals of the rooms (no terminal set). -/
def sat (g : Fin (n + 2)) : Finset (Fin (T + 1) → St n m) :=
  firstOutcomeSat (target n m) ∅ g

/-- The interaction under `tog`, uniform prior, pursuit. -/
def gameTog : Game (St n m) (Act n m) (Fin (n + 2)) T where
  κ := κTog n m
  s₀ := s₀ n m
  prior := uniform (Fin (n + 2))
  πh := pursuit n m T

/-- The interaction under `ass`, uniform prior, pursuit. -/
def gameAss : Game (St n m) (Act n m) (Fin (n + 2)) T where
  κ := κAss n m
  s₀ := s₀ n m
  prior := uniform (Fin (n + 2))
  πh := pursuit n m T

/-! ### Elementary facts about the construction -/

theorem dirac_p_ne_zero {α : Type*} [Fintype α] (a x : α) (h : (dirac a).p x ≠ 0) : x = a := by
  by_contra h'
  exact h (by simp [dirac, h'])

theorem κTog_det : ∀ s a s', (κTog n m s a).p s' ≠ 0 → s' = stepTog n m s a :=
  fun _ _ _ h => dirac_p_ne_zero _ _ h

theorem κAss_det : ∀ s a s', (κAss n m s a).p s' ≠ 0 → s' = stepAss n m s a :=
  fun _ _ _ h => dirac_p_ne_zero _ _ h

theorem stepTog_inl (s : St n m) (j : Fin (n + 2)) : stepTog n m s (Sum.inl j) = s := by
  obtain ⟨x, b⟩ := s
  rfl

theorem stepTog_wait (s : St n m) (u : Unit) : stepTog n m s (Sum.inr (Sum.inr u)) = s := by
  obtain ⟨x, b⟩ := s
  rfl

theorem stepAss_snd (s : St n m) (a : Act n m) : (stepAss n m s a).2 = s.2 := by
  obtain ⟨x, b⟩ := s
  rcases x with _ | j <;> rcases a with j' | i | u <;> rfl

theorem stepAss_room (j : Fin (n + 2)) (b : Fin m → Bool) (a : Act n m) :
    stepAss n m (some j, b) a = (some j, b) := by
  rcases a with j' | i | u <;> rfl

/-- The trajectory that stays at the initial state. -/
theorem trajOf_const_s₀ :
    Game.trajOf (s₀ n m) (fun _ : Fin T => s₀ n m) = fun _ => s₀ n m := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [Game.trajOf]

/-- The trajectory that never leaves the hub satisfies no goal. -/
theorem const_not_mem_sat (g : Fin (n + 2)) : (fun _ => s₀ n m) ∉ sat n m T g := by
  simp [sat, firstOutcomeSat, target, s₀]

/-- Under `tog`, pursuit of any goal leaves the state at `s₀`. -/
theorem trajLaw_tog (g : Fin (n + 2)) :
    IsPt ((gameTog n m T).trajLaw g) (Game.trajOf (s₀ n m) (fun _ : Fin T => s₀ n m)) :=
  isPt_law _ _ (roll_isPt (stepTog n m) (κTog n m) (fun _ _ => isPt_dirac _) (s₀ n m)
    (Sum.inl g) _ (fun _ _ _ => isPt_dirac _) (fun _ => s₀ n m)
    (fun t => by rw [stepTog_inl]; unfold prevState; split_ifs <;> rfl)) _

/-- The run of pursuit of `g` under `ass`: room `g` from the first step on. -/
def runAss (g : Fin (n + 2)) : Fin T → St n m := fun _ => (some g, fun _ => false)

/-- Under `ass`, pursuit of `g` enters room `g` at the first step and stays. -/
theorem trajLaw_ass (g : Fin (n + 2)) :
    IsPt ((gameAss n m T).trajLaw g) (Game.trajOf (s₀ n m) (runAss n m T g)) :=
  isPt_law _ _ (roll_isPt (stepAss n m) (κAss n m) (fun _ _ => isPt_dirac _) (s₀ n m)
    (Sum.inl g) _ (fun _ _ _ => isPt_dirac _) (runAss n m T g)
    (fun t => by unfold prevState runAss; split_ifs <;> rfl)) _

theorem trajOf_runAss_one (hT : 1 ≤ T) (g : Fin (n + 2)) :
    Game.trajOf (s₀ n m) (runAss n m T g) (Fin.succ ⟨0, hT⟩) = (some g, fun _ => false) := by
  unfold Game.trajOf
  rw [Fin.cons_succ]
  rfl

theorem runAss_mem_sat (hT : 1 ≤ T) (g : Fin (n + 2)) :
    Game.trajOf (s₀ n m) (runAss n m T g) ∈ sat n m T g := by
  simp only [sat, firstOutcomeSat, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨Fin.succ ⟨0, hT⟩, ?_, ?_⟩
  · rw [trajOf_runAss_one]
    simp [target]
  · intro t' ht'
    have h0 : t' = 0 := by
      ext
      have := Fin.lt_def.1 ht'
      simp at this ⊢
      omega
    subst h0
    simp [Game.trajOf, target, s₀]

/-! ### Capacity under `tog` -/

/-- The successor of a state under one toggle code (`none` = no change). -/
def togF (s : St n m) : Option (Fin m) → St n m
  | none => s
  | some i => stepTog n m s (Sum.inr (Sum.inl i))

/-- The toggle code of a state sequence at step `t`: which bit, if any, was flipped. -/
def togCode (x : Fin T → St n m) (t : Fin T) : Option (Fin m) :=
  if h : ∃ i, x t = stepTog n m (prevState (s₀ n m) x t) (Sum.inr (Sum.inl i)) then
    some (Classical.choose h) else none

theorem tog_follow (x : Fin T → St n m) (a : Fin T → Act n m)
    (ha : ∀ t, x t = stepTog n m (prevState (s₀ n m) x t) (a t)) (t : Fin T) :
    x t = togF n m (prevState (s₀ n m) x t) (togCode n m T x t) := by
  unfold togCode
  split_ifs with h
  · exact Classical.choose_spec h
  · show x t = prevState (s₀ n m) x t
    rw [ha t]
    rcases hat : a t with j | i | u
    · exact stepTog_inl n m _ j
    · exact absurd ⟨i, by rw [ha t, hat]⟩ h
    · exact stepTog_wait n m _ u

/-- Under `tog` at most `(m+1)^T` state sequences are reachable. -/
theorem tog_support_card :
    (Finset.univ.filter fun x : Fin T → St n m => ∃ a : Fin T → Act n m,
      ∀ t, x t = stepTog n m (prevState (s₀ n m) x t) (a t)).card ≤ (m + 1) ^ T := by
  have hinj : Set.InjOn (togCode n m T) ↑(Finset.univ.filter fun x : Fin T → St n m =>
      ∃ a : Fin T → Act n m, ∀ t, x t = stepTog n m (prevState (s₀ n m) x t) (a t)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_filter] at hx hy
    obtain ⟨a, ha⟩ := hx.2
    obtain ⟨b, hb⟩ := hy.2
    exact eq_of_recursion (s₀ n m) (fun t s => togF n m s (togCode n m T x t)) x y
      (tog_follow n m T x a ha) (fun t => by rw [hxy]; exact tog_follow n m T y b hb t)
  calc _ ≤ (Finset.univ : Finset (Fin T → Option (Fin m))).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => by simp) hinj
    _ = (m + 1) ^ T := by simp

theorem tog_upper : empow (κTog n m) (s₀ n m) T ≤ T * log2 ((m : ℝ) + 1) := by
  have h := empow_le_of_support (stepTog n m) (κTog n m) (κTog_det n m) (s₀ n m)
    (Finset.univ.filter fun x : Fin T → St n m => ∃ a : Fin T → Act n m,
      ∀ t, x t = stepTog n m (prevState (s₀ n m) x t) (a t))
    (fun x hx => by simpa using hx) (tog_support_card n m T)
  calc _ ≤ _ := h
    _ = T * log2 ((m : ℝ) + 1) := by
      push_cast
      simp only [log2]
      rw [Real.logb_pow]

/-- The flips and `wait` lead from any state to `m + 1` distinct states. -/
theorem stepTog_inr_injective (s : St n m) :
    Function.Injective (fun u : Fin m ⊕ Unit => stepTog n m s (Sum.inr u)) := by
  obtain ⟨x, b⟩ := s
  intro u v huv
  rcases u with i | u <;> rcases v with j | v
  · simp only [stepTog, Prod.mk.injEq, true_and] at huv
    by_contra hij
    have hij' : i ≠ j := fun h => hij (congrArg Sum.inl h)
    have := congrFun huv i
    simp [Function.update_of_ne hij'] at this
  · simp only [stepTog, Prod.mk.injEq, true_and] at huv
    have := congrFun huv i
    simp at this
  · simp only [stepTog, Prod.mk.injEq, true_and] at huv
    have := congrFun huv j
    simp at this
  · rfl

/-- The open-loop input that is uniform over the flips and `wait`. -/
def dTog : FinProb (Act n m) where
  p := fun a => match a with
    | Sum.inl _ => 0
    | Sum.inr _ => 1 / ((m : ℝ) + 1)
  nonneg := fun a => by
    rcases a with _ | _
    · exact le_refl 0
    · positivity
  sum_one := by
    rw [Fintype.sum_sum_type]
    simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul]
    push_cast
    field_simp

theorem tog_factor (s y : St n m) :
    (∑ a', (dTog n m).p a' * (κTog n m s a').p y) = 0 ∨
      (∑ a', (dTog n m).p a' * (κTog n m s a').p y) = 1 / ((m : ℝ) + 1) := by
  have h : (∑ a', (dTog n m).p a' * (κTog n m s a').p y) =
      ∑ u : Fin m ⊕ Unit, if y = stepTog n m s (Sum.inr u) then 1 / ((m : ℝ) + 1) else 0 := by
    rw [Fintype.sum_sum_type]
    simp only [dTog, zero_mul, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [κTog, dirac]
    split_ifs <;> simp
  rw [h]
  exact sum_ite_injective_eq _ (stepTog_inr_injective n m s) y _

theorem tog_lower : (T : ℝ) * log2 ((m : ℝ) + 1) ≤ empow (κTog n m) (s₀ n m) T := by
  have hdi := dirInfo_roll_le_empow (κTog n m) (s₀ n m) (fun (_ : Fin T) _ _ => dTog n m)
  rw [dirInfo_roll_det (stepTog n m) (κTog n m) (κTog_det n m)] at hdi
  refine le_trans (le_of_eq ?_) hdi
  unfold FinProb.H
  rw [entropy_of_two_valued _ ((1 / ((m : ℝ) + 1)) ^ T)]
  · simp only [log2]
    rw [one_div, inv_pow, Real.logb_inv, Real.logb_pow, neg_neg]
  · intro x
    rw [roll_law_snd_open (κTog n m) (s₀ n m) (fun _ => dTog n m)]
    have := prod_two_valued _ (1 / ((m : ℝ) + 1))
      (fun t => tog_factor n m (prevState (s₀ n m) x t) (x t))
    rw [Fintype.card_fin] at this
    exact this
  · exact FinProb.law_sum_one _ _

/-! ### Capacity under `ass` -/

/-- The state sequences reachable under `ass`: all hub (`none`), or hub for `k` steps and
room `j` from step `k` on (`some (j, k)`). The board never changes. -/
def eAss : Option (Fin (n + 2) × Fin T) → Fin T → St n m
  | none => fun _ => (none, fun _ => false)
  | some (j, k) => fun t =>
      if t.val < k.val then (none, fun _ => false) else (some j, fun _ => false)

theorem stepAss_fst_of_room (s : St n m) (a : Act n m) (j : Fin (n + 2)) (h : s.1 = some j) :
    (stepAss n m s a).1 = some j := by
  obtain ⟨x, b⟩ := s
  simp only at h
  subst h
  rw [stepAss_room]

/-- Every state sequence that follows the `ass` dynamics from `s₀` is one of the `eAss o`. -/
theorem ass_consistent (x : Fin T → St n m) (a : Fin T → Act n m)
    (ha : ∀ t, x t = stepAss n m (prevState (s₀ n m) x t) (a t)) : ∃ o, eAss n m T o = x := by
  have hboard : ∀ i (h : i < T), (x ⟨i, h⟩).2 = fun _ => false := by
    intro i
    induction i with
    | zero =>
      intro h
      rw [ha, stepAss_snd, prevState_of_eq_zero _ _ _ rfl]
      rfl
    | succ i ih =>
      intro h
      rw [ha, stepAss_snd, prevState_succ]
      exact ih _
  by_cases hP : ∃ k, ∃ h : k < T, (x ⟨k, h⟩).1 ≠ none
  · obtain ⟨hk, hne⟩ := Nat.find_spec hP
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 hne
    have hmin : ∀ i (h : i < T), i < Nat.find hP → (x ⟨i, h⟩).1 = none := by
      intro i h hi
      have := Nat.find_min hP hi
      push Not at this
      exact this h
    have hpers : ∀ d (h : Nat.find hP + d < T), (x ⟨Nat.find hP + d, h⟩).1 = some j := by
      intro d
      induction d with
      | zero => intro h; exact hj
      | succ d ih =>
        intro h
        rw [ha]
        have e : (⟨Nat.find hP + (d + 1), h⟩ : Fin T) = ⟨(Nat.find hP + d) + 1, h⟩ := rfl
        rw [e, prevState_succ]
        exact stepAss_fst_of_room n m _ _ j (ih _)
    refine ⟨some (j, ⟨Nat.find hP, hk⟩), ?_⟩
    funext t
    simp only [eAss]
    split_ifs with ht
    · exact (Prod.ext (hmin t.val t.isLt ht) (hboard t.val t.isLt)).symm
    · have h1 := hpers (t.val - Nat.find hP) (by omega)
      have ht' : (⟨Nat.find hP + (t.val - Nat.find hP), by omega⟩ : Fin T) = t :=
        Fin.ext (by simp only; omega)
      rw [ht'] at h1
      exact (Prod.ext h1 (hboard t.val t.isLt)).symm
  · refine ⟨none, ?_⟩
    funext t
    push Not at hP
    exact (Prod.ext (hP t.val t.isLt) (hboard t.val t.isLt)).symm

theorem ass_upper : empow (κAss n m) (s₀ n m) T ≤ log2 (((n : ℝ) + 2) * T + 1) := by
  have h := empow_le_of_support (stepAss n m) (κAss n m) (κAss_det n m) (s₀ n m)
    (Finset.univ.image (eAss n m T))
    (fun x ⟨a, ha⟩ => by
      obtain ⟨o, ho⟩ := ass_consistent n m T x a ha
      exact Finset.mem_image.2 ⟨o, Finset.mem_univ _, ho⟩)
    (K := (n + 2) * T + 1) (by
      calc _ ≤ (Finset.univ : Finset (Option (Fin (n + 2) × Fin T))).card :=
            Finset.card_image_le
        _ = (n + 2) * T + 1 := by simp)
  calc _ ≤ _ := h
    _ = _ := by push_cast; rfl

/-- `R k = N (T - k) + 1`, the number of reachable continuations after `k` hub steps. -/
def Rk (k : ℕ) : ℝ := ((n : ℝ) + 2) * ((T - k : ℕ) : ℝ) + 1

theorem Rk_pos (k : ℕ) : 0 < Rk n T k := by
  unfold Rk
  positivity

theorem Rk_succ (k : ℕ) (hk : k < T) : Rk n T k = ((n : ℝ) + 2) + Rk n T (k + 1) := by
  unfold Rk
  have : T - k = (T - (k + 1)) + 1 := by omega
  rw [this]
  push_cast
  ring

theorem Rk_T : Rk n T T = 1 := by simp [Rk]

theorem Rk_zero : Rk n T 0 = ((n : ℝ) + 2) * T + 1 := by simp [Rk]

/-- The open-loop input achieving `log₂ (N T + 1)`: at step `t` each `go j` has probability
`1 / R t`, `wait` has probability `R (t+1) / R t`, and the flips are never used. -/
def dAss (t : Fin T) : FinProb (Act n m) where
  p := fun a => match a with
    | Sum.inl _ => 1 / Rk n T t.val
    | Sum.inr (Sum.inl _) => 0
    | Sum.inr (Sum.inr _) => Rk n T (t.val + 1) / Rk n T t.val
  nonneg := fun a => by
    have h1 := Rk_pos n T t.val
    have h2 := Rk_pos n T (t.val + 1)
    rcases a with _ | _ | _
    · exact div_nonneg zero_le_one h1.le
    · exact le_refl 0
    · exact div_nonneg h2.le h1.le
  sum_one := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 := Rk_pos n T t.val
    have hs := Rk_succ n T t.val t.isLt
    simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_unit, nsmul_eq_mul]
    field_simp
    push_cast
    linarith

theorem ass_factor_room (t : Fin T) (j : Fin (n + 2)) (b : Fin m → Bool) :
    (∑ a', (dAss n m T t).p a' * (κAss n m (some j, b) a').p (some j, b)) = 1 := by
  have h : ∀ a', (κAss n m (some j, b) a').p (some j, b) = 1 := fun a' => by
    simp [κAss, stepAss_room, dirac]
  simp only [h, mul_one]
  exact (dAss n m T t).sum_one

theorem ass_factor_hub_hub (t : Fin T) (b : Fin m → Bool) :
    (∑ a', (dAss n m T t).p a' * (κAss n m (none, b) a').p (none, b)) =
      Rk n T (t.val + 1) / Rk n T t.val := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [dAss, κAss, dirac, stepAss]

theorem ass_factor_hub_room (t : Fin T) (j : Fin (n + 2)) (b : Fin m → Bool) :
    (∑ a', (dAss n m T t).p a' * (κAss n m (none, b) a').p (some j, b)) = 1 / Rk n T t.val := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [dAss, κAss, dirac, stepAss]

theorem ass_prev_e_some (j : Fin (n + 2)) (k : Fin T) (t : Fin T) :
    prevState (s₀ n m) (eAss n m T (some (j, k))) t =
      if t.val ≤ k.val then (none, fun _ => false) else (some j, fun _ => false) := by
  unfold prevState
  split_ifs with h0 h1 h1
  · rfl
  · omega
  · simp only [eAss]
    split_ifs with h2
    · rfl
    · omega
  · simp only [eAss]
    split_ifs with h2
    · omega
    · rfl

/-- The factor profile of `eAss (some (j, k))`. -/
def psiAss (k i : ℕ) : ℝ :=
  if i < k then Rk n T (i + 1) / Rk n T i else if i = k then 1 / Rk n T k else 1

theorem ass_law_e_some (j : Fin (n + 2)) (k : Fin T) :
    (roll (κAss n m) (s₀ n m) (fun t _ _ => dAss n m T t)).law Prod.snd
      (eAss n m T (some (j, k))) = 1 / Rk n T 0 := by
  rw [roll_law_snd_open]
  have hfac : ∀ t : Fin T, (∑ a', (dAss n m T t).p a' *
      (κAss n m (prevState (s₀ n m) (eAss n m T (some (j, k))) t) a').p
        (eAss n m T (some (j, k)) t)) = psiAss n T k.val t.val := by
    intro t
    unfold psiAss
    rw [ass_prev_e_some]
    simp only [eAss]
    by_cases h1 : t.val < k.val
    · rw [ite_eq_left (show t.val ≤ k.val by omega), ite_eq_left h1, ite_eq_left h1]
      exact ass_factor_hub_hub n m T t _
    · by_cases h2 : t.val = k.val
      · rw [ite_eq_left (show t.val ≤ k.val by omega), ite_eq_right h1, ite_eq_right h1,
          ite_eq_left h2, ← h2]
        exact ass_factor_hub_room n m T t j _
      · rw [ite_eq_right (show ¬ t.val ≤ k.val by omega), ite_eq_right h1, ite_eq_right h1,
          ite_eq_right h2]
        exact ass_factor_room n m T t j _
  rw [Finset.prod_congr rfl (fun t _ => hfac t)]
  rw [Fin.prod_univ_eq_prod_range (psiAss n T k.val) T]
  rw [← Finset.prod_range_mul_prod_Ico _ (show k.val + 1 ≤ T by omega)]
  rw [Finset.prod_eq_one (s := Finset.Ico (k.val + 1) T) (fun i hi => by
    rw [Finset.mem_Ico] at hi
    unfold psiAss
    rw [ite_eq_right (by omega), ite_eq_right (by omega)])]
  rw [Finset.prod_range_succ]
  rw [Finset.prod_congr rfl (fun i hi => by
    unfold psiAss
    exact ite_eq_left (Finset.mem_range.1 hi))]
  rw [prod_range_ratio (Rk n T) (fun i => (Rk_pos n T i).ne') k.val]
  unfold psiAss
  rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl]
  have := (Rk_pos n T k.val).ne'
  field_simp

theorem ass_law_e_none :
    (roll (κAss n m) (s₀ n m) (fun t _ _ => dAss n m T t)).law Prod.snd
      (eAss n m T none) = 1 / Rk n T 0 := by
  rw [roll_law_snd_open]
  have hfac : ∀ t : Fin T, (∑ a', (dAss n m T t).p a' *
      (κAss n m (prevState (s₀ n m) (eAss n m T none) t) a').p (eAss n m T none t)) =
        Rk n T (t.val + 1) / Rk n T t.val := by
    intro t
    have hp : prevState (s₀ n m) (eAss n m T none) t = (none, fun _ => false) := by
      unfold prevState
      split_ifs <;> rfl
    rw [hp]
    exact ass_factor_hub_hub n m T t _
  rw [Finset.prod_congr rfl (fun t _ => hfac t)]
  rw [Fin.prod_univ_eq_prod_range (fun i => Rk n T (i + 1) / Rk n T i) T]
  rw [prod_range_ratio _ (fun i => (Rk_pos n T i).ne') T, Rk_T]

theorem ass_lower : log2 (((n : ℝ) + 2) * T + 1) ≤ empow (κAss n m) (s₀ n m) T := by
  have hdi := dirInfo_roll_le_empow (κAss n m) (s₀ n m) (fun t _ _ => dAss n m T t)
  rw [dirInfo_roll_det (stepAss n m) (κAss n m) (κAss_det n m)] at hdi
  refine le_trans (le_of_eq ?_) hdi
  unfold FinProb.H
  rw [entropy_of_two_valued _ (1 / Rk n T 0)]
  · rw [Rk_zero]
    simp only [log2]
    rw [one_div, Real.logb_inv, neg_neg]
  · intro x
    by_cases hx : (roll (κAss n m) (s₀ n m) (fun t _ _ => dAss n m T t)).law Prod.snd x = 0
    · exact Or.inl hx
    · right
      obtain ⟨a, ha⟩ := law_snd_ne_zero_det (stepAss n m) (κAss n m) (κAss_det n m) (s₀ n m)
        _ x hx
      obtain ⟨o, rfl⟩ := ass_consistent n m T x a ha
      rcases o with _ | ⟨j, k⟩
      · exact ass_law_e_none n m T
      · exact ass_law_e_some n m T j k
  · exact FinProb.law_sum_one _ _

/-- The goal family satisfies Assumption 2: the satisfaction sets are pairwise disjoint. -/
theorem sat_disjoint :
    ∀ g g', g ≠ g' → Disjoint (sat n m T g) (sat n m T g') := by
  refine firstOutcomeSat_disjoint (target n m) ∅ fun g g' hgg' => ?_
  refine Finset.disjoint_filter.2 fun s _ h1 h2 => hgg' ?_
  exact Option.some_injective _ (h1.symm.trans h2)

/-- The goal family satisfies Assumption 2: no goal is certified at time zero from the
initial state. -/
theorem not_certified_zero (g : Fin (n + 2)) (ξ : Fin (T + 1) → St n m) (h0 : ξ 0 = s₀ n m) :
    ¬ certified (sat n m T g) ξ 0 := by
  intro hc
  refine const_not_mem_sat n m T g (hc _ fun i hi => ?_)
  have : i = 0 := Fin.ext (by simpa using hi)
  rw [this, h0]

/-- **Proposition 2 (1), capacity.** Under `tog`, `𝔈 = T log₂ (m + 1)`. -/
theorem tog_empow : empow (κTog n m) (s₀ n m) T = T * log2 ((m : ℝ) + 1) :=
  le_antisymm (tog_upper n m T) (tog_lower n m T)

/-- **Proposition 2 (1), revelation.** Under `tog` with pursuit, `Rev = 0`. -/
theorem tog_rev : (gameTog n m T).rev = 0 := by
  unfold Game.rev
  refine Rev_eq_zero_of_const _ _ fun g g' => ?_
  exact isPt_p_eq (trajLaw_tog n m T g) (trajLaw_tog n m T g')

/-- **Proposition 2 (1), capability.** Under `tog` with pursuit, every capability is `0`. -/
theorem tog_capability (g : Fin (n + 2)) : (gameTog n m T).capability (sat n m T) 1 g = 0 := by
  rw [Game.capability_one]
  unfold satProb
  rw [isPt_prob (trajLaw_tog n m T g), trajOf_const_s₀]
  simp [const_not_mem_sat n m T g]

/-- **Proposition 2 (2), capacity.** Under `ass`, `𝔈 = log₂ (N T + 1)`. -/
theorem ass_empow : empow (κAss n m) (s₀ n m) T = log2 (((n : ℝ) + 2) * T + 1) :=
  le_antisymm (ass_upper n m T) (ass_lower n m T)

/-- **Proposition 2 (2), revelation.** Under `ass` with pursuit, `Rev = log₂ N`, its ceiling. -/
theorem ass_rev (hT : 1 ≤ T) : (gameAss n m T).rev = log2 ((n : ℝ) + 2) := by
  show Rev (uniform (Fin (n + 2))) (gameAss n m T).trajLaw = _
  rw [Rev_eq_log_card_of_disjoint _ (fun g => {Game.trajOf (s₀ n m) (runAss n m T g)})]
  · simp
  · intro g g' hgg'
    rw [Finset.disjoint_singleton]
    intro h
    have := congrFun h (Fin.succ ⟨0, hT⟩)
    rw [trajOf_runAss_one, trajOf_runAss_one] at this
    exact hgg' (by simpa using this)
  · intro g
    rw [isPt_prob (trajLaw_ass n m T g)]
    simp

/-- **Proposition 2 (2), capability.** Under `ass` with pursuit, every capability is `1`. -/
theorem ass_capability (hT : 1 ≤ T) (g : Fin (n + 2)) :
    (gameAss n m T).capability (sat n m T) 1 g = 1 := by
  rw [Game.capability_one]
  unfold satProb
  rw [isPt_prob (trajLaw_ass n m T g)]
  simp [runAss_mem_sat n m T hT g]

/-- **Proposition 2, the reversal.** For `m ≥ N + 1` and `T ≥ 1` the capacity score strictly
prefers `tog`, under which revelation and every capability are zero, to `ass`, under which
revelation is at its ceiling and every capability is one. -/
theorem capacity_without_revelation (hm : n + 2 + 1 ≤ m) (hT : 1 ≤ T) :
    empow (κAss n m) (s₀ n m) T < empow (κTog n m) (s₀ n m) T ∧
      (gameTog n m T).rev = 0 ∧ (gameAss n m T).rev = log2 ((n : ℝ) + 2) ∧
      (∀ g, (gameTog n m T).capability (sat n m T) 1 g = 0) ∧
      (∀ g, (gameAss n m T).capability (sat n m T) 1 g = 1) := by
  refine ⟨?_, tog_rev n m T, ass_rev n m T hT, tog_capability n m T, ass_capability n m T hT⟩
  rw [tog_empow, ass_empow]
  have := capacity_threshold (N := n + 2) (m := m) (T := T) hm hT
  push_cast at this
  exact this

end CapSep

end RevealingGoals
