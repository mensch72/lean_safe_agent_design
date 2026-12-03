import SafeAgents.Core.Dist.Meas

/-!
# The recursion on the rank and the linear solution operator: reference layer (choice L5)

* `rankRec F bot n` iterates a one-step operator `F : X → (X → β) → β` with fuel `n`.
* `rankFix rank F bot x := rankRec F bot (rank x + 1) x`.  If `F x v` reads `v` only at states of
  smaller rank (`RankLocal`), `rankFix` is the unique solution of `v x = F x v` (`rankFix_eq`,
  `rankFix_unique`).  `β` is arbitrary: scalars, vectors, sets of vectors, measures.
* `rankFix_rel` carries a relation through two recursions without any rank law; monotonicity,
  homogeneity and transfer of every instance follow from it.
* The linear solver `linSolve rank c k` is the instance `F x v = c x + Meas.expect (k x) v`, for a
  kernel `k : Kern K X X` of finitely supported functions, with values in a module over a
  semiring (C12, F10).  No subtraction and no order are used.  It is the reference; examples are
  evaluated by the table evaluator of `SafeAgents/Core/Eval.lean`.
* Exact lumping (`linSolve_lump`) and elimination (`elimination`, `elimKernel_trans`) are
  equations between solutions and between kernels.
-/

namespace SafeAgents

variable {X Y β : Type}

/-! ### The generic recursion on the rank (C28) -/

/-- iterate the one-step operator `F` with fuel `n`, starting from `bot` -/
def rankRec (F : X → (X → β) → β) (bot : X → β) : ℕ → X → β
  | 0, x => bot x
  | n + 1, x => F x (rankRec F bot n)

/-- `F x v` depends on `v` only at states of rank below the rank of `x` -/
def RankLocal (rank : X → ℕ) (F : X → (X → β) → β) : Prop :=
  ∀ x v v', (∀ y, rank y < rank x → v y = v' y) → F x v = F x v'

/-- the solution by backward induction on the rank -/
def rankFix (rank : X → ℕ) (F : X → (X → β) → β) (bot : X → β) (x : X) : β :=
  rankRec F bot (rank x + 1) x

theorem rankRec_stable {rank : X → ℕ} {F : X → (X → β) → β} (h : RankLocal rank F)
    (bot : X → β) :
    ∀ n m x, rank x < n → rank x < m → rankRec F bot n x = rankRec F bot m x := by
  intro n
  induction n with
  | zero => intro m x hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
    intro m x hn hm
    cases m with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ m =>
      show F x (rankRec F bot n) = F x (rankRec F bot m)
      apply h
      intro y hy
      exact ih m y (by omega) (by omega)

/-- **Defining equation** of the recursion on the rank. -/
theorem rankFix_eq {rank : X → ℕ} {F : X → (X → β) → β} (h : RankLocal rank F) (bot : X → β)
    (x : X) : rankFix rank F bot x = F x (rankFix rank F bot) := by
  show F x (rankRec F bot (rank x)) = _
  apply h
  intro y hy
  exact rankRec_stable h bot _ _ y hy (Nat.lt_succ_self _)

/-- **Uniqueness**: every solution of `v x = F x v` is the one computed by the recursion. -/
theorem rankFix_unique {rank : X → ℕ} {F : X → (X → β) → β} (h : RankLocal rank F)
    (bot : X → β) (v : X → β) (hv : ∀ x, v x = F x v) : v = rankFix rank F bot := by
  funext x
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [hv x, rankFix_eq h bot x]
    apply h
    intro y hy
    exact ih (rank y) (hn ▸ hy) y rfl

/-- **Relational induction**: a relation that the two one-step operators preserve holds between
the two solutions.  No rank law is needed. -/
theorem rankFix_rel {γ : Type} (R : β → γ → Prop) (rank : X → ℕ) {F : X → (X → β) → β}
    {F' : X → (X → γ) → γ} {bot : X → β} {bot' : X → γ} (hbot : ∀ x, R (bot x) (bot' x))
    (hF : ∀ x v v', (∀ y, R (v y) (v' y)) → R (F x v) (F' x v')) (x : X) :
    R (rankFix rank F bot x) (rankFix rank F' bot' x) := by
  have key : ∀ n x, R (rankRec F bot n x) (rankRec F' bot' n x) := by
    intro n
    induction n with
    | zero => exact hbot
    | succ n ih => intro x; exact hF x _ _ ih
  exact key _ x

/-! ### The linear system `V = c + K V` -/

section Linear

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- one step of the linear system: `c x + ∑ y, k x y • v y` -/
def linStep (c : X → V) (k : Kern K X X) (x : X) (v : X → V) : V := c x + Meas.expect (k x) v

/-- the rank law of a kernel: every transition of non-zero weight lowers the rank (C9) -/
def RankDecreasing (rank : X → ℕ) (k : Kern K X X) : Prop :=
  ∀ x, ∀ y ∈ (k x).support, rank y < rank x

theorem linStep_local {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k) (c : X → V) :
    RankLocal rank (linStep c k) := fun x _ _ hvv =>
  congrArg (c x + ·) (Meas.expect_congr fun y hy => hvv y (h x y hy))

/-- **The linear solution operator**: the solution of `V = c + K V` by backward induction on the
rank, with values in a module. -/
def linSolve (rank : X → ℕ) (c : X → V) (k : Kern K X X) : X → V :=
  rankFix rank (linStep c k) 0

/-- **Defining equation**: `V x = c x + ∑ y, k x y • V y`. -/
theorem linSolve_eq {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k) (c : X → V)
    (x : X) : linSolve rank c k x = c x + Meas.expect (k x) (linSolve rank c k) :=
  rankFix_eq (linStep_local h c) 0 x

/-- **Uniqueness** of the solution of `V = c + K V`. -/
theorem linSolve_unique {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k)
    (c : X → V) (v : X → V) (hv : ∀ x, v x = c x + Meas.expect (k x) v) :
    v = linSolve rank c k :=
  rankFix_unique (linStep_local h c) 0 v hv

/-- the solution does not depend on the rank function -/
theorem linSolve_rank_irrel {rank rank' : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k)
    (h' : RankDecreasing rank' k) (c : X → V) : linSolve rank c k = linSolve rank' c k :=
  linSolve_unique h' c _ (linSolve_eq h c)

/-- at a state without outgoing weight the value is the constant (no rank law needed) -/
theorem linSolve_of_zero {rank : X → ℕ} {k : Kern K X X} (c : X → V) (x : X) (hx : k x = 0) :
    linSolve rank c k x = c x := by
  show c x + Meas.expect (k x) _ = c x
  rw [hx, Meas.expect_zero, add_zero]

/-- the solution is additive in the constant -/
theorem linSolve_add {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k) (c c' : X → V) :
    linSolve rank (fun x => c x + c' x) k
      = fun x => linSolve rank c k x + linSolve rank c' k x := by
  symm
  apply linSolve_unique h
  intro x
  rw [linSolve_eq h c x, linSolve_eq h c' x, Meas.expect_add_fun]
  abel

/-- the solution is homogeneous in the constant (no rank law needed) -/
theorem linSolve_smul {S : Type} [Monoid S] [DistribMulAction S V] [SMulCommClass S K V] (s : S)
    (rank : X → ℕ) (c : X → V) (k : Kern K X X) (x : X) :
    linSolve rank (fun x => s • c x) k x = s • linSolve rank c k x :=
  rankFix_rel (fun w v => w = s • v) rank (fun _ => (smul_zero s).symm)
    (fun x v v' hv => by rw [linStep, linStep, funext hv, Meas.expect_smul_fun, smul_add]) x

/-- **Exact lumping.**  If `p` pushes the kernel `k` forward to `k'` (an equation between
kernels) and `c = c' ∘ p`, the solution of the fine system is the solution of the coarse system
composed with `p`. -/
theorem linSolve_lump (p : X → Y) {rank : X → ℕ} {rank' : Y → ℕ} {k : Kern K X X}
    {k' : Kern K Y Y} (hk : RankDecreasing rank k) (hk' : RankDecreasing rank' k') (c' : Y → V)
    (hp : ∀ x, Meas.map p (k x) = k' (p x)) :
    linSolve rank (c' ∘ p) k = linSolve rank' c' k' ∘ p := by
  refine (linSolve_unique hk _ _ fun x => ?_).symm
  rw [Function.comp_apply, linSolve_eq hk' c' (p x), ← hp x, Meas.expect_map]
  rfl

end Linear

/-! ### Monotonicity (the only place where an order is needed) -/

/-- the solution is monotone in the constant when the kernel has non-negative weights; values in
an ordered module; no rank law needed -/
theorem linSolve_mono {K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [PartialOrder V] [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] (rank : X → ℕ)
    (k : Kern K X X) (hk : ∀ x, Meas.NonNeg (k x)) (c c' : X → V) (hc : ∀ x, c x ≤ c' x) (x : X) :
    linSolve rank c k x ≤ linSolve rank c' k x :=
  rankFix_rel (· ≤ ·) rank (fun _ => le_rfl)
    (fun x _ _ hv => add_le_add (hc x) (Meas.expect_mono (hk x) fun a _ => hv a)) x

/-- non-negative constants and kernel weights give a non-negative solution -/
theorem linSolve_nonneg {K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [PartialOrder V] [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] (rank : X → ℕ)
    (k : Kern K X X) (hk : ∀ x, Meas.NonNeg (k x)) (c : X → V) (hc : ∀ x, 0 ≤ c x) (x : X) :
    0 ≤ linSolve rank c k x :=
  rankFix_rel (fun (v _ : V) => 0 ≤ v) rank (F' := linStep c k) (bot' := 0) (fun _ => le_rfl)
    (fun x _ _ hv => add_nonneg (hc x) (Meas.expect_nonneg (hk x) fun a _ => hv a)) x

/-- with non-negative constants, the solution is monotone in the kernel (pointwise order of
weights); no rank law needed -/
theorem linSolve_mono_kernel {K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [PartialOrder V] [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] [SMulPosMono K V]
    (rank : X → ℕ) (k k' : Kern K X X) (hk : ∀ x, Meas.NonNeg (k x)) (hkk : ∀ x, k x ≤ k' x)
    (c : X → V) (hc : ∀ x, 0 ≤ c x) (x : X) :
    linSolve rank c k x ≤ linSolve rank c k' x :=
  (rankFix_rel (fun (v v' : V) => 0 ≤ v ∧ v ≤ v') rank (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun x _ _ hv =>
      ⟨add_nonneg (hc x) (Meas.expect_nonneg (hk x) fun a _ => (hv a).1),
        add_le_add le_rfl ((Meas.expect_mono (hk x) fun a _ => (hv a).2).trans
          (Meas.expect_mono_measure (hkk x) fun a => (hv a).1.trans (hv a).2))⟩) x).2

/-! ### Aggregation with weights (task 1.6)

Cells are the fibres of `p : X → Y`, with weights `μ s` (a measure, usually supported on the cell
`s` with mass one).  The kernel is *unresolvable* if from every state the mass landing in a cell is
spread over the cell by its weights.  Then the weighted cell averages of the solution solve the
aggregated system of cell averages (the trajectory-power note's Lemma 14), and an aggregated
system built from a smaller unresolvable kernel bounds the averages from below (the step of its
Proposition 20 that does not depend on the form of the kernel). -/

section Aggregation

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- the kernel spreads the mass that lands in a cell over the cell by the cell's weights -/
def Unresolvable (p : X → Y) (μ : Y → Meas K X) (k : Kern K X X) : Prop :=
  ∀ x, k x = Meas.bind (Meas.map p (k x)) μ

/-- the aggregated constant: the weighted cell averages -/
def aggConst (μ : Y → Meas K X) (c : X → V) (s : Y) : V := Meas.expect (μ s) c

/-- the aggregated kernel: the weighted cell averages of the mass sent to each cell -/
noncomputable def aggKernel (p : X → Y) (μ : Y → Meas K X) (k : Kern K X X) : Kern K Y Y :=
  fun s => Meas.bind (μ s) fun x => Meas.map p (k x)

/-- **the cell averages solve the aggregated system** (no rank law on cells needed) -/
theorem aggregation_step (p : X → Y) (μ : Y → Meas K X) {k : Kern K X X}
    (hU : Unresolvable p μ k) {rank : X → ℕ} (hk : RankDecreasing rank k) (c : X → V) (s : Y) :
    Meas.expect (μ s) (linSolve rank c k)
      = aggConst μ c s
        + Meas.expect (aggKernel p μ k s) fun s' => Meas.expect (μ s') (linSolve rank c k) := by
  conv_lhs => rw [show linSolve rank c k = fun x => c x + Meas.expect (k x) (linSolve rank c k)
    from funext (linSolve_eq hk c)]
  rw [Meas.expect_add_fun, aggConst, aggKernel, Meas.expect_bind]
  congr 1
  refine Meas.expect_congr fun x _ => ?_
  rw [Meas.expect_map]
  conv_lhs => rw [hU x]
  rw [Meas.expect_bind, Meas.expect_map]

/-- **Aggregation** (Lemma 14 of the trajectory-power note): where the aggregated kernel obeys a
rank law on cells, the cell averages of the solution are the solution of the aggregated system -/
theorem aggregation (p : X → Y) (μ : Y → Meas K X) {k : Kern K X X} (hU : Unresolvable p μ k)
    {rank : X → ℕ} (hk : RankDecreasing rank k) {rank' : Y → ℕ}
    (hagg : RankDecreasing rank' (aggKernel p μ k)) (c : X → V) :
    (fun s => Meas.expect (μ s) (linSolve rank c k))
      = linSolve rank' (aggConst μ c) (aggKernel p μ k) :=
  linSolve_unique hagg _ _ (aggregation_step p μ hU hk c)

/-- **one-sided bound of aggregation**: if a smaller kernel `kl ≤ k` is unresolvable, its
aggregated system bounds the cell averages of the solution of `k` from below (non-negative
constants and weights) -/
theorem aggregation_le {K V : Type} [Semiring K] [PartialOrder K] [AddCommMonoid V]
    [PartialOrder V] [IsOrderedAddMonoid V] [Module K V] [PosSMulMono K V] [SMulPosMono K V]
    (p : X → Y) (μ : Y → Meas K X) (hμ : ∀ s, Meas.NonNeg (μ s)) {k kl : Kern K X X}
    {rank : X → ℕ} (hkl : RankDecreasing rank kl) (hn : ∀ x, Meas.NonNeg (kl x))
    (hle : ∀ x, kl x ≤ k x) (hU : Unresolvable p μ kl) {rank' : Y → ℕ}
    (hagg : RankDecreasing rank' (aggKernel p μ kl)) (c : X → V) (hc : ∀ x, 0 ≤ c x) (s : Y) :
    linSolve rank' (aggConst μ c) (aggKernel p μ kl) s ≤ Meas.expect (μ s) (linSolve rank c k) := by
  rw [← aggregation p μ hU hkl hagg c]
  exact Meas.expect_mono (hμ s) fun x _ => linSolve_mono_kernel rank kl k hn hle c hc x

end Aggregation

/-! ### Transfer along a homomorphism of scalars -/

section Transfer

variable {K L V W : Type} [Semiring K] [Semiring L] [AddCommMonoid V] [Module K V]
  [AddCommMonoid W] [Module L W]

/-- **Transfer lemma for the linear solver.**  The solution commutes with a ring homomorphism
`φ : K →+* L` of the scalars and a `φ`-semilinear map `ψ` of the values (no rank law needed).
With `φ` strictly monotone (for example `Rat.castHom`), the laws transfer as well
(`Meas.isProb_mapK_iff`), so a value computed over `ℚ` holds over every ordered field. -/
theorem linSolve_mapK (φ : K →+* L) (ψ : V →ₛₗ[φ] W) (rank : X → ℕ) (c : X → V)
    (k : Kern K X X) (x : X) :
    linSolve rank (fun x => ψ (c x)) (fun x => Meas.mapK φ (k x)) x = ψ (linSolve rank c k x) :=
  rankFix_rel (fun w v => w = ψ v) rank (fun _ => (map_zero ψ).symm)
    (fun x v v' hv => by
      rw [linStep, linStep, funext hv, Meas.expect_mapK, map_add]) x

/-- the scalar case -/
theorem linSolve_mapK_scalar {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (rank : X → ℕ) (c : X → K) (k : Kern K X X) (x : X) :
    linSolve rank (fun x => φ (c x)) (fun x => Meas.mapK φ (k x)) x = φ (linSolve rank c k x) :=
  linSolve_mapK φ φ.toSemilinearMap rank c k x

/-- the rank law is preserved and reflected by an injective change of scalars -/
theorem rankDecreasing_mapK_iff {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (hφ : Function.Injective φ) (rank : X → ℕ) (k : Kern K X X) :
    RankDecreasing rank (fun x => Meas.mapK φ (k x)) ↔ RankDecreasing rank k := by
  have h0 : ∀ x y, y ∈ (Meas.mapK φ (k x)).support ↔ y ∈ (k x).support := fun x y => by
    simp only [Finsupp.mem_support_iff, Meas.mapK_apply, ne_eq, ← map_zero φ, hφ.eq_iff]
  exact forall_congr' fun x => forall_congr' fun y => by rw [h0]

end Transfer

/-! ### Elimination (Schur complement without subtraction)

`Z` is the set of eliminated states.  `elimConst` and `elimKernel` are the first-arrival constant
and kernel.  Because measures are extensional, the one-step equation of `elimKernel` is an
instance of `rankFix_eq`, exactness is an equation between solutions, and transitivity is an
equation between kernels. -/

section Elimination

variable {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- the kernel restricted to transitions into `Z` -/
noncomputable def restrictTo (k : Kern K X X) (Z : Set X) [DecidablePred (· ∈ Z)] : Kern K X X :=
  fun x => (k x).filter (· ∈ Z)

/-- `c̃ = c + K_{·Z} (I − K_ZZ)⁻¹ c_Z`: the constant accumulated before the first retained state -/
noncomputable def elimConst (rank : X → ℕ) (c : X → V) (k : Kern K X X) (Z : Set X)
    [DecidablePred (· ∈ Z)] : X → V :=
  linSolve rank c (restrictTo k Z)

/-- one step of the first-arrival kernel: go to `y`; continue if it is eliminated, else stop -/
noncomputable def elimStep (k : Kern K X X) (Z : Set X) [DecidablePred (· ∈ Z)] (x : X)
    (kt : Kern K X X) : Meas K X :=
  Meas.bind (k x) fun y => if y ∈ Z then kt y else Meas.pure y

/-- `K̃ = K_{·Y} + K_{·Z} (I − K_ZZ)⁻¹ K_ZY`: the kernel of first arrival at a retained state -/
noncomputable def elimKernel (rank : X → ℕ) (k : Kern K X X) (Z : Set X)
    [DecidablePred (· ∈ Z)] : Kern K X X :=
  rankFix rank (elimStep k Z) fun _ => 0

variable {rank : X → ℕ} {k : Kern K X X} (Z : Set X) [DecidablePred (· ∈ Z)]

theorem restrictTo_rankDecreasing (h : RankDecreasing rank k) :
    RankDecreasing rank (restrictTo k Z) := fun x y hy => by
  rw [restrictTo, Finsupp.support_filter, Finset.mem_filter] at hy
  exact h x y hy.1

theorem expect_restrictTo (x : X) (f : X → V) :
    Meas.expect (restrictTo k Z x) f = Meas.expect (k x) fun y => if y ∈ Z then f y else 0 := by
  unfold restrictTo Meas.expect
  rw [Finsupp.sum_filter_index, Finsupp.support_filter, Finset.sum_filter, Finsupp.sum]
  exact Finset.sum_congr rfl fun y _ => by by_cases hz : y ∈ Z <;> simp [hz]

/-- the one-step equation of the first-arrival kernel, **as an equation between measures** -/
theorem elimKernel_eq (h : RankDecreasing rank k) (x : X) :
    elimKernel rank k Z x
      = Meas.bind (k x) fun y => if y ∈ Z then elimKernel rank k Z y else Meas.pure y := by
  refine rankFix_eq (F := elimStep k Z) (fun x v v' hvv => ?_) _ x
  exact Meas.expect_congr fun y hy => by rw [hvv y (h x y hy)]

/-- exactness, one-step form: the full solution satisfies the eliminated system -/
theorem elimination_step (h : RankDecreasing rank k) (c : X → V) (x : X) :
    linSolve rank c k x
      = elimConst rank c k Z x + Meas.expect (elimKernel rank k Z x) (linSolve rank c k) := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    conv_lhs => rw [linSolve_eq h c x]
    rw [elimKernel_eq Z h, Meas.expect_bind, elimConst,
      linSolve_eq (restrictTo_rankDecreasing Z h) c x, expect_restrictTo, add_assoc,
      ← Meas.expect_add_fun]
    congr 1
    refine Meas.expect_congr fun y hy => ?_
    have hlt : rank y < n := hn ▸ h x y hy
    by_cases hz : y ∈ Z
    · simp only [hz, ↓reduceIte]
      exact ih (rank y) hlt y rfl
    · simp [hz]

/-- the eliminated kernel reaches retained states only, and obeys the rank law -/
theorem elimKernel_support (h : RankDecreasing rank k) (x y : X)
    (hy : y ∈ (elimKernel rank k Z x).support) : y ∉ Z ∧ rank y < rank x := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [elimKernel_eq Z h, Finsupp.mem_support_iff, Meas.bind_apply, Meas.expect, Finsupp.sum] at hy
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    have hlt : rank a < n := hn ▸ h x a ha
    have hne' : (if a ∈ Z then elimKernel rank k Z a else Meas.pure a) y ≠ 0 :=
      fun h0 => hne (by rw [h0, smul_zero])
    by_cases hz : a ∈ Z
    · simp only [hz, ↓reduceIte] at hne'
      obtain ⟨h1, h2⟩ := ih (rank a) hlt a (Finsupp.mem_support_iff.2 hne') rfl
      exact ⟨h1, lt_trans h2 hlt⟩
    · simp only [hz, ↓reduceIte, Meas.pure] at hne'
      classical
      have hay : a = y := by
        by_contra hay
        exact hne' (by simp [hay])
      exact hay ▸ ⟨hz, hlt⟩

theorem elimKernel_rankDecreasing (h : RankDecreasing rank k) :
    RankDecreasing rank (elimKernel rank k Z) := fun x y hy => (elimKernel_support Z h x y hy).2

/-- **Elimination is exact**, as an equation: the solution of the eliminated system `(c̃, K̃)` is
the solution of the full system (on all states, hence on the retained ones). -/
theorem elimination (h : RankDecreasing rank k) (c : X → V) :
    linSolve rank (elimConst rank c k Z) (elimKernel rank k Z) = linSolve rank c k :=
  (linSolve_unique (elimKernel_rankDecreasing Z h) _ _ (elimination_step Z h c)).symm

/-- exactness on the subtype of retained states: the eliminated system, restricted to the
retained states, has the restriction of the full solution as its solution -/
theorem elimination_subtype (h : RankDecreasing rank k) (c : X → V) :
    linSolve (fun x : {x // x ∉ Z} => rank x.1) (fun x => elimConst rank c k Z x.1)
        (fun x => (elimKernel rank k Z x.1).subtypeDomain (· ∉ Z))
      = fun x => linSolve rank c k x.1 := by
  have hr : RankDecreasing (fun x : {x // x ∉ Z} => rank x.1)
      (fun x => (elimKernel rank k Z x.1).subtypeDomain (· ∉ Z)) := fun x y hy =>
    elimKernel_rankDecreasing Z h x.1 y.1 (by simpa using hy)
  refine (linSolve_unique hr _ _ fun x => ?_).symm
  rw [elimination_step Z h c x.1]
  congr 1
  exact (Finsupp.sum_subtypeDomain_index (h := fun a w => w • linSolve rank c k a)
    fun y hy => (elimKernel_support Z h x.1 y hy).1).symm

/-- **Elimination is transitive**, as an equation between kernels: eliminating `Z₁` and then
`Z₂ ⊇ Z₁` gives the kernel of eliminating `Z₂` at once. -/
theorem elimKernel_trans (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] (h₁₂ : Z₁ ⊆ Z₂) :
    elimKernel rank (elimKernel rank k Z₁) Z₂ = elimKernel rank k Z₂ := by
  have h1 := elimKernel_rankDecreasing Z₁ h
  funext x
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [elimKernel_eq Z₂ h1 x, elimKernel_eq Z₁ h x, Meas.bind_assoc, elimKernel_eq Z₂ h x]
    refine Meas.expect_congr fun y hy => ?_
    have hlt : rank y < n := hn ▸ h x y hy
    by_cases hz1 : y ∈ Z₁
    · simp only [hz1, h₁₂ hz1, ↓reduceIte]
      rw [← elimKernel_eq Z₂ h1 y]
      exact ih (rank y) hlt y rfl
    · simp only [hz1, ↓reduceIte, Meas.pure_bind]
      by_cases hz2 : y ∈ Z₂
      · simp only [hz2, ↓reduceIte]
        exact ih (rank y) hlt y rfl
      · simp only [hz2, ↓reduceIte]

theorem restrictTo_restrictTo (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)] [DecidablePred (· ∈ Z₂)]
    (h₁₂ : Z₁ ⊆ Z₂) : restrictTo (restrictTo k Z₂) Z₁ = restrictTo k Z₁ := by
  funext x
  ext b
  simp only [restrictTo, Finsupp.filter_apply]
  by_cases hb : b ∈ Z₁
  · simp [hb, h₁₂ hb]
  · simp [hb]

/-- restricting to `Z₂` commutes with eliminating `Z₁ ⊆ Z₂`: first arrival outside `Z₁` along
paths inside `Z₂` is first arrival outside `Z₁`, cut to `Z₂` -/
theorem elimKernel_restrictTo (h : RankDecreasing rank k) (Z₁ Z₂ : Set X)
    [DecidablePred (· ∈ Z₁)] [DecidablePred (· ∈ Z₂)] (h₁₂ : Z₁ ⊆ Z₂) :
    elimKernel rank (restrictTo k Z₂) Z₁ = restrictTo (elimKernel rank k Z₁) Z₂ := by
  funext x
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    ext b
    rw [elimKernel_eq Z₁ (restrictTo_rankDecreasing Z₂ h) x, Meas.bind_apply, expect_restrictTo,
      restrictTo, Finsupp.filter_apply, elimKernel_eq Z₁ h x, Meas.bind_apply]
    by_cases hb : b ∈ Z₂
    · simp only [hb, ↓reduceIte]
      refine Meas.expect_congr fun y hy => ?_
      have hlt : rank y < n := hn ▸ h x y hy
      by_cases hz1 : y ∈ Z₁
      · simp only [h₁₂ hz1, hz1, ↓reduceIte, ih (rank y) hlt y rfl, restrictTo,
          Finsupp.filter_apply, hb]
      · by_cases hz2 : y ∈ Z₂
        · simp [hz1, hz2]
        · have hyb : y ≠ b := fun e => hz2 (e ▸ hb)
          simp [hz1, hz2, Meas.pure, hyb]
    · simp only [hb, ↓reduceIte]
      refine (Meas.expect_congr (g := fun _ => (0 : K)) fun y hy => ?_).trans
        (by simp [Meas.expect])
      have hlt : rank y < n := hn ▸ h x y hy
      by_cases hz2 : y ∈ Z₂
      · by_cases hz1 : y ∈ Z₁
        · simp [hz1, hz2, ih (rank y) hlt y rfl, restrictTo, hb]
        · have hyb : y ≠ b := fun e => hb (e ▸ hz2)
          simp [hz1, hz2, Meas.pure, hyb]
      · simp [hz2]

/-- **Elimination is transitive** for the constant: eliminating `Z₁` and then `Z₂ ⊇ Z₁` gives the
constant of eliminating `Z₂` at once (with `elimKernel_trans`, the whole system agrees) -/
theorem elimConst_trans (h : RankDecreasing rank k) (Z₁ Z₂ : Set X) [DecidablePred (· ∈ Z₁)]
    [DecidablePred (· ∈ Z₂)] (h₁₂ : Z₁ ⊆ Z₂) (c : X → V) :
    elimConst rank (elimConst rank c k Z₁) (elimKernel rank k Z₁) Z₂ = elimConst rank c k Z₂ := by
  have e := elimination Z₁ (restrictTo_rankDecreasing Z₂ h) c
  rw [elimKernel_restrictTo h Z₁ Z₂ h₁₂, elimConst, restrictTo_restrictTo Z₁ Z₂ h₁₂] at e
  exact e

/-! #### Truncation as elimination

A cut eliminates a set `Z` of states that the kernel never leaves (the future beyond the cut).
The first-arrival kernel is then the kernel cut to the retained states, and the first-arrival
constant adds the continuation values: the solution at the states where the future is entered. -/

section Truncation

variable {Z} (hZ : ∀ x ∈ Z, ∀ y ∈ (k x).support, y ∈ Z)
include hZ

theorem expect_restrictTo_of_closed {x : X} (hx : x ∈ Z) (f : X → V) :
    Meas.expect (restrictTo k Z x) f = Meas.expect (k x) f := by
  rw [expect_restrictTo]
  exact Meas.expect_congr fun y hy => by simp [hZ x hx y hy]

theorem elimKernel_closed_zero (h : RankDecreasing rank k) {x : X} (hx : x ∈ Z) :
    elimKernel rank k Z x = 0 := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [elimKernel_eq Z h, Meas.bind_eq_expect, Meas.expect_congr (g := fun _ => 0) fun y hy => ?_]
    · simp [Meas.expect]
    · have hy' := hZ x hx y hy
      simp only [hy', ↓reduceIte]
      exact ih (rank y) (hn ▸ h x y hy) hy' rfl

/-- truncation, kernel: eliminating a closed future cuts the kernel to the retained states -/
theorem elimKernel_of_closed (h : RankDecreasing rank k) :
    elimKernel rank k Z = restrictTo k Zᶜ := by
  funext x
  rw [elimKernel_eq Z h, ← Meas.bind_pure (restrictTo k Zᶜ x), Meas.bind_eq_expect,
    Meas.bind_eq_expect, expect_restrictTo]
  refine Meas.expect_congr fun y _ => ?_
  by_cases hy : y ∈ Z
  · simp [hy, elimKernel_closed_zero hZ h hy]
  · simp [hy]

theorem linSolve_restrictTo_closed (h : RankDecreasing rank k) (c : X → V) {x : X} (hx : x ∈ Z) :
    linSolve rank c (restrictTo k Z) x = linSolve rank c k x := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [linSolve_eq (restrictTo_rankDecreasing Z h), linSolve_eq h,
      expect_restrictTo_of_closed hZ hx]
    congr 1
    exact Meas.expect_congr fun y hy => ih (rank y) (hn ▸ h x y hy) (hZ x hx y hy) rfl

/-- truncation, constant: on the future it is the solution itself; before the cut it is the
constant plus the continuation values at the states where the future is entered -/
theorem elimConst_of_closed (h : RankDecreasing rank k) (c : X → V) (x : X) :
    elimConst rank c k Z x = if x ∈ Z then linSolve rank c k x
      else c x + Meas.expect (restrictTo k Z x) (linSolve rank c k) := by
  unfold elimConst
  split_ifs with hx
  · exact linSolve_restrictTo_closed hZ h c hx
  · rw [linSolve_eq (restrictTo_rankDecreasing Z h)]
    congr 1
    refine Meas.expect_congr fun y hy => ?_
    rw [restrictTo, Finsupp.support_filter, Finset.mem_filter] at hy
    exact linSolve_restrictTo_closed hZ h c hy.2

/-- **Truncation is elimination**: the model cut at a closed future, with the continuation values
added to the constant, has the same solution as the full model -/
theorem truncation (h : RankDecreasing rank k) (c : X → V) :
    linSolve rank (fun x => if x ∈ Z then linSolve rank c k x
        else c x + Meas.expect (restrictTo k Z x) (linSolve rank c k)) (restrictTo k Zᶜ)
      = linSolve rank c k := by
  rw [← elimKernel_of_closed hZ h, ← funext (elimConst_of_closed hZ h c)]
  exact elimination Z h c

end Truncation

end Elimination

end SafeAgents
