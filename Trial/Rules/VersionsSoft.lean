import SafeAgents.Rules.LinearOn
import SafeAgents.Rules.ProposalBrouwer

/-!
# Soft rules whose scores read numbers that are continuous only while every action keeps a chance

A robot chooses in finitely many situations. It takes each action with a probability proportional to
`exp` of a score. The score reads the whole behaviour, so this is an equation for the behaviour.
The score also reads some numbers `u` that depend on the behaviour continuously only as long as
every action keeps a fixed least probability. An example is the chance of an event in a play that
may go on for ever (`Trial/Rules/VersionsStayCont.lean`).

* **`soft_fits`**: some behaviour solves the equation, if the numbers `u` lie in a compact set. For
  then the scores are bounded, whatever the behaviour is, and so the rule itself gives every action
  a fixed least probability. On the behaviours that do so Brouwer's fixed point theorem applies.
* **`linearOn_of_rank`**: a linear recursion on finitely many situations has exactly one solution,
  if one step strictly lowers a common bound of the values wherever it has been lowered at the
  situations of lower rank. This is a tool for numbers with a discount.

Definitions: `expLaw`, `lawsFrom`.
-/

namespace SafeAgents.Constrained

variable {A S : Type}

/-! ### The rule on one menu -/

/-- **The probabilities in proportion to `exp` of a score.**

* `A`: the actions (implicit)
* `t`: the menu
* `f`: the score
* `a`: the action

The result is a number; it is 0 for an action that is not on the menu. -/
noncomputable def expLaw (t : Finset A) (f : A → ℝ) (a : A) : ℝ := by
  classical exact if a ∈ t then Real.exp (f a) / ∑ c ∈ t, Real.exp (f c) else 0

/-- On the menu this is the formula.

* `A`: the actions (implicit)
* `t`, `f`, `a`, `ha`: the menu, the score, and an action of the menu (all but the last implicit)

The result is an equation. -/
theorem expLaw_of {t : Finset A} {f : A → ℝ} {a : A} (ha : a ∈ t) :
    expLaw t f a = Real.exp (f a) / ∑ c ∈ t, Real.exp (f c) := ite_eq_left ha

/-- The rule reads the scores of the menu only.

* `A`: the actions (implicit)
* `t`, `f`, `g`, `h`: the menu, and two scores that agree on it (all but the last implicit)
* `a`: the action

The result is an equation. -/
theorem expLaw_congr {t : Finset A} {f g : A → ℝ} (h : ∀ a ∈ t, f a = g a) (a : A) :
    expLaw t f a = expLaw t g a := by
  unfold expLaw
  split_ifs with ha
  · rw [h a ha, Finset.sum_congr rfl fun c hc => by rw [h c hc]]
  · rfl

/-- **The laws on a menu that give every action at least a given probability.**

* `A`: the actions (implicit)
* `δ`: the least probability
* `l`: the menu

The result is a set of functions. -/
def lawsFrom (δ : ℝ) (l : List A) : Set (A → ℝ) := lawsOn l ∩ ⋂ a ∈ l, {q | δ ≤ q a}

/-- Membership, written out.

* `A`: the actions (implicit)
* `δ`, `l`, `q`: the least probability, the menu and the law (implicit)

The result is an equivalence. -/
theorem mem_lawsFrom {δ : ℝ} {l : List A} {q : A → ℝ} :
    q ∈ lawsFrom δ l ↔ q ∈ lawsOn l ∧ ∀ a ∈ l, δ ≤ q a := by
  simp only [lawsFrom, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- These laws form a convex set.

* `A`: the actions (implicit)
* `δ`, `l`: the least probability and the menu

The result is convexity. -/
theorem convex_lawsFrom (δ : ℝ) (l : List A) : Convex ℝ (lawsFrom δ l) := by
  refine (convex_lawsOn l).inter (convex_iInter fun a => convex_iInter fun _ => ?_)
  intro p hp q hq x y hx hy hxy
  show δ ≤ x * p a + y * q a
  have h1 := mul_le_mul_of_nonneg_left (show δ ≤ p a from hp) hx
  have h2 := mul_le_mul_of_nonneg_left (show δ ≤ q a from hq) hy
  calc δ = x * δ + y * δ := by rw [← add_mul, hxy, one_mul]
    _ ≤ x * p a + y * q a := add_le_add h1 h2

/-- These laws form a compact set.

* `A`: the actions (implicit)
* `δ`, `l`: the least probability and the menu

The result is compactness. -/
theorem isCompact_lawsFrom (δ : ℝ) (l : List A) : IsCompact (lawsFrom δ l) :=
  (isCompact_lawsOn l).inter_right (isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_apply a))

/-- **With scores between `−B` and `B` the rule gives every action a fixed least probability.**

* `A`: the actions (implicit)
* `t`, `ht`: the menu, not empty (the first implicit)
* `f`, `B`, `hB`: the score and its bound (the first two implicit)
* `n`, `hn`: a bound on the number of actions (the first implicit)

The result is that the rule is in `lawsFrom` for the least probability `e^{−B}/((n+1) e^B)`. -/
theorem expLaw_mem {t : Finset A} (ht : t.Nonempty) {f : A → ℝ} {B : ℝ}
    (hB : ∀ a ∈ t, |f a| ≤ B) {n : ℕ} (hn : t.card ≤ n) :
    expLaw t f ∈ lawsFrom (Real.exp (-B) / ((n + 1) * Real.exp B)) t.toList := by
  have hs : 0 < ∑ c ∈ t, Real.exp (f c) := Finset.sum_pos (fun c _ => Real.exp_pos _) ht
  refine mem_lawsFrom.2 ⟨⟨fun a => ?_, fun a ha => ?_, ?_⟩, fun a ha => ?_⟩
  · unfold expLaw
    split_ifs
    · positivity
    · exact le_rfl
  · exact ite_eq_right fun h => ha (Finset.mem_toList.2 h)
  · rw [Finset.sum_map_toList]
    rw [Finset.sum_congr rfl fun a ha => expLaw_of ha, ← Finset.sum_div, div_self hs.ne']
  · have ha' := Finset.mem_toList.1 ha
    rw [expLaw_of ha']
    have h1 : ∑ c ∈ t, Real.exp (f c) ≤ (n + 1) * Real.exp B := by
      have h2 : ∑ c ∈ t, Real.exp (f c) ≤ t.card • Real.exp B :=
        Finset.sum_le_card_nsmul _ _ _ fun c hc => Real.exp_le_exp.2 (abs_le.1 (hB c hc)).2
      rw [nsmul_eq_mul] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      have : (t.card : ℝ) ≤ n := Nat.cast_le.2 hn
      linarith
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (abs_le.1 (hB a ha')).1) hs h1

/-! ### Many situations -/

variable {I Y : Type}

/-- **The behaviours that give every action at least a given probability in every situation.**

* `A`, `I`: the actions and the situations (implicit)
* `menu`: the menu of each situation
* `δ`: the least probability

The result is a set of functions of the situation and the action. -/
noncomputable def plansFrom (menu : I → Finset A) (δ : ℝ) : Set (I → A → ℝ) :=
  Set.pi Set.univ fun i => lawsFrom δ (menu i).toList

/-- A smaller least probability allows more.

* `A`, `I`, `menu`: as in `plansFrom` (the first two implicit)
* `δ`, `δ'`, `h`: the two least probabilities (the first two implicit)

The result is an inclusion. -/
theorem plansFrom_mono (menu : I → Finset A) {δ δ' : ℝ} (h : δ ≤ δ') :
    plansFrom menu δ' ⊆ plansFrom menu δ := fun _ hp i hi =>
  have h1 := mem_lawsFrom.1 (hp i hi)
  mem_lawsFrom.2 ⟨h1.1, fun a ha => h.trans (h1.2 a ha)⟩

/-- **Some behaviour fits a soft rule whose score reads numbers that are continuous only while every
action keeps a chance.**

* `A`, `I`, `Y`: the actions, the situations, and the numbers that the score reads besides the
  behaviour (implicit)
* `[Fintype I]`: finitely many situations
* `[TopologicalSpace Y]`, `[CompactSpace Y]`: the numbers lie in a compact space
* `menu`, `hm`: the menus, not empty (the first implicit)
* `score`, `hs`: the score of each action in each situation, for a behaviour and for numbers `y`; it
  is continuous in both together (the first implicit)
* `u`, `hu`: the numbers that belong to a behaviour; for every `δ > 0` they are continuous on the
  behaviours that give every action at least the probability `δ` (the first implicit)

The result is a behaviour that the rule gives back, in which every action of a menu has a positive
probability. -/
theorem soft_fits [Fintype I] [TopologicalSpace Y] [CompactSpace Y]
    {menu : I → Finset A} (hm : ∀ i, (menu i).Nonempty)
    {score : ↥(plansFrom menu 0) → Y → I → A → ℝ}
    (hs : ∀ i, ∀ a ∈ menu i, Continuous fun z : ↥(plansFrom menu 0) × Y => score z.1 z.2 i a)
    {u : ↥(plansFrom menu 0) → Y}
    (hu : ∀ δ, ∀ h : 0 < δ, Continuous fun p : ↥(plansFrom menu δ) =>
      u ⟨p.1, plansFrom_mono menu h.le p.2⟩) :
    ∃ p : ↥(plansFrom menu 0), (∀ i, ∀ a ∈ menu i, 0 < p.1 i a) ∧
      ∀ i a, p.1 i a = expLaw (menu i) (score p (u p) i) a := by
  classical
  have : CompactSpace ↥(plansFrom menu 0) :=
    isCompact_iff_compactSpace.1 (isCompact_univ_pi fun _ => isCompact_lawsFrom _ _)
  -- one bound for all scores
  have h1 : ∀ x : Σ i, {a // a ∈ menu i}, ∃ B : ℝ, ∀ p y, |score p y x.1 x.2.1| ≤ B := fun x => by
    obtain ⟨B, hB⟩ :=
      isCompact_univ.exists_bound_of_continuousOn (hs x.1 x.2.1 x.2.2).continuousOn
    exact ⟨B, fun p y => hB (p, y) (Set.mem_univ _)⟩
  choose B' hB' using h1
  obtain ⟨B, hB⟩ := Finite.exists_le B'
  have hbound : ∀ p y i, ∀ a ∈ menu i, |score p y i a| ≤ B := fun p y i a ha =>
    (hB' ⟨i, a, ha⟩ p y).trans (hB ⟨i, a, ha⟩)
  -- so the rule gives every action a fixed least probability
  set δ : ℝ := Real.exp (-B) / (((∑ i, (menu i).card : ℕ) + 1) * Real.exp B) with hδ
  have hδ0 : 0 < δ := div_pos (Real.exp_pos _) (mul_pos (by positivity) (Real.exp_pos _))
  have hmem : ∀ p y, (fun i => expLaw (menu i) (score p y i)) ∈ plansFrom menu δ :=
    fun p y i _ => expLaw_mem (hm i) (hbound p y i)
      (Finset.single_le_sum (f := fun i => (menu i).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  let into : ↥(plansFrom menu δ) → ↥(plansFrom menu 0) := fun p =>
    ⟨p.1, plansFrom_mono menu hδ0.le p.2⟩
  have hinto : Continuous into := continuous_subtype_val.subtype_mk _
  let R : ↥(plansFrom menu δ) → I → A → ℝ := fun p i =>
    expLaw (menu i) (score (into p) (u (into p)) i)
  have hRc : Continuous R := continuous_pi fun i => continuous_pi fun a => by
    by_cases ha : a ∈ menu i
    · have hQ : ∀ c ∈ menu i, Continuous fun p : ↥(plansFrom menu δ) =>
          Real.exp (score (into p) (u (into p)) i c) := fun c hc =>
        Real.continuous_exp.comp ((hs i c hc).comp (hinto.prodMk (hu δ hδ0)))
      exact ((hQ a ha).div (continuous_finsetSum _ hQ) fun x =>
        (Finset.sum_pos (fun c _ => Real.exp_pos _) ⟨a, ha⟩).ne').congr fun x => (expLaw_of ha).symm
    · exact continuous_const.congr fun x => (ite_eq_right ha).symm
  have hne : (plansFrom menu δ).Nonempty := by
    have h0 : (fun i => expLaw (menu i) fun _ => (0 : ℝ)) ∈ plansFrom menu 0 := fun i _ =>
      mem_lawsFrom.2 (by
        have := mem_lawsFrom.1 (expLaw_mem (f := fun _ => (0 : ℝ)) (B := 0) (hm i)
          (fun _ _ => by simp) le_rfl)
        exact ⟨this.1, fun a ha => (by positivity : (0 : ℝ) ≤ _).trans (this.2 a ha)⟩)
    exact ⟨_, hmem ⟨_, h0⟩ (u ⟨_, h0⟩)⟩
  obtain ⟨p, hp⟩ := fixed_behaviour (convex_pi fun i _ => convex_lawsFrom _ _)
    (isCompact_univ_pi fun _ => isCompact_lawsFrom _ _) hne (l := fun i => (menu i).toList)
    (fun p hp i a ha => (mem_lawsFrom.1 (hp i (Set.mem_univ _))).1.2.1 a ha)
    ⟨fun p => ⟨R p, hmem _ _⟩, hRc.subtype_mk _⟩
  have hp' : R p = p.1 := congrArg Subtype.val hp
  exact ⟨into p, fun i a ha => hδ0.trans_le
    ((mem_lawsFrom.1 (p.2 i (Set.mem_univ _))).2 a (Finset.mem_toList.2 ha)),
    fun i a => (congrFun (congrFun hp' i) a).symm⟩

/-! ### Linear recursions -/

/-- **A linear recursion with a discount has only one solution**, on finitely many situations.

* `S`: the situations (implicit)
* `F`: the finite set (implicit)
* `rank`: a number for each situation; a step may lead to a situation of lower rank without discount
* `T`: the step (implicit)
* `lin`, `loc`: it is linear and reads the values on the set only
* `h`: if the values are at most `c` and below `c` at the situations of lower rank, one step gives
  less than `c`

The result is that only the function 0 is given back by the step. -/
theorem linearOn_of_rank {F : Finset S} (rank : S → ℕ) {T : (S → ℝ) → S → ℝ}
    (lin : ∀ (c : ℝ) (f g : S → ℝ), ∀ s ∈ F, T (fun s => c * f s + g s) s = c * T f s + T g s)
    (loc : ∀ f g : S → ℝ, (∀ s ∈ F, f s = g s) → ∀ s ∈ F, T f s = T g s)
    (h : ∀ s ∈ F, ∀ c, 0 < c → ∀ f : S → ℝ, (∀ s' ∈ F, f s' ≤ c) →
      (∀ s' ∈ F, rank s' < rank s → f s' < c) → T f s < c) : OpenHier.LinearOn F T := by
  classical
  have key : ∀ f : S → ℝ, (∀ s ∈ F, f s = T f s) → ∀ s ∈ F, f s ≤ 0 := fun f hf => by
    by_contra hne
    push Not at hne
    obtain ⟨s₀, hs₀, h₀⟩ := hne
    obtain ⟨s₁, hs₁, hmax⟩ := Finset.exists_max_image F f ⟨s₀, hs₀⟩
    obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image (F.filter fun s => f s = f s₁) rank
      ⟨s₁, Finset.mem_filter.2 ⟨hs₁, rfl⟩⟩
    obtain ⟨hsF, hse⟩ := Finset.mem_filter.1 hs
    have h1 := h s hsF (f s₁) (h₀.trans_le (hmax s₀ hs₀)) f hmax fun s' hs' hr =>
      lt_of_le_of_ne (hmax s' hs') fun e =>
        absurd (hmin s' (Finset.mem_filter.2 ⟨hs', e⟩)) (not_le.2 hr)
    rw [← hf s hsF, hse] at h1
    exact lt_irrefl _ h1
  have h0 : ∀ s ∈ F, T (fun _ => 0) s = 0 := fun s hs => by
    have := lin 1 (fun _ => 0) (fun _ => 0) s hs
    simp only [mul_zero, add_zero, one_mul] at this
    linarith
  refine ⟨lin, loc, fun f hf s hs => le_antisymm (key f hf s hs) ?_⟩
  have h2 := key (fun s => -1 * f s + 0) (fun s hs => by
    rw [lin (-1) f (fun _ => 0) s hs, h0 s hs, ← hf s hs]) s hs
  linarith

end SafeAgents.Constrained
