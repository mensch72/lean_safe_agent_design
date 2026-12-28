import SafeAgents.Power.CompoundSound
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The count with a value for each stay

Tool for `Trial/Power/RefineTime.lean`: what does the count of a hierarchy become if events happen
on the way that the models do not record? In the count each settled situation off the edge brings
the number 1, for the empty goal: to be there. Here this number is a value `u` of the stay, which
may depend on the state.

* `linSolve_eq_expect`: the solution of a linear recursion is a finite weighted sum of its constant;
  the weights do not depend on the constant. So a mean over random constants and a limit of
  constants pass through (`integral_linSolve`, `tendsto_linSolve`).
* `Hierarchy.stayCount`: the count with the value `u` for a stay. With `u = 1` it is the count
  (`stayCount_one`).
* `stayCount_hand`, `stayCount_edge`, `stayCount_move`: its equations. `stayCount_add`,
  `stayCount_smul`: it is linear in the values of the stays and of the edge.
* `integral_stayCount`: for random values of the stays the mean count is the count with the mean
  values. `tendsto_stayCount`: limits pass through, almost surely.
-/

open MeasureTheory Filter Topology

namespace SafeAgents

/-! ### The solution of a linear recursion as a finite sum -/

/-- **The solution of a linear recursion is a finite weighted sum of the constant.** The weights are
the solution with the point masses as constant; they do not depend on `c`.

* `X`, `K`, `V`: the states, the scalars and the values (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`, `k`: the rank and the kernel (implicit)
* `h`: `k` lowers the rank
* `c`: the constant
* `x`: the state

The result is an equality. -/
theorem linSolve_eq_expect {X K V : Type} [Semiring K] [AddCommMonoid V] [Module K V] {rank : X → ℕ}
    {k : Kern K X X} (h : RankDecreasing rank k) (c : X → V) (x : X) :
    linSolve rank c k x = Meas.expect (linSolve rank (fun y => Meas.pure y) k x : Meas K X) c := by
  refine (congrFun (linSolve_unique h c
    (fun x => Meas.expect (linSolve rank (fun y => Meas.pure y) k x : Meas K X) c)
    fun x => ?_) x).symm
  show Meas.expect (linSolve rank (fun y => Meas.pure y) k x : Meas K X) c = _
  rw [linSolve_eq h (fun y => (Meas.pure y : Meas K X)) x, Meas.expect_add, Meas.expect_pure]
  congr 1
  exact Meas.expect_bind _ _ _

/-- **The solution of a linear recursion is a finite weighted sum of the constant**, with weights
that are the same for all constants.

* `X`, `K`, `V`: the states, the scalars and the values (implicit)
* `[Semiring K]`, `[AddCommMonoid V]`, `[Module K V]`: `V` is a module over the semiring `K`
* `rank`, `k`: the rank and the kernel (implicit)
* `h`: `k` lowers the rank
* `x`: the state

The result says that there are such weights. -/
theorem exists_linSolve_eq_expect {X K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    {rank : X → ℕ} {k : Kern K X X} (h : RankDecreasing rank k) (x : X) :
    ∃ g : Meas K X, ∀ c : X → V, linSolve rank c k x = Meas.expect g c :=
  ⟨_, fun c => linSolve_eq_expect h c x⟩

/-- **A mean over random constants passes through a linear recursion.**

* `X`: the states (implicit)
* `rank`, `k`: the rank and the kernel (implicit)
* `h`: `k` lowers the rank
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its measure (implicit)
* `c`: the random constant (implicit)
* `hc`: it has a mean at every state
* `x`: the state

The result has two parts: the solution has a mean, and this is the solution for the mean of the
constant. -/
theorem integral_linSolve {X : Type} {rank : X → ℕ} {k : Kern ℝ X X} (h : RankDecreasing rank k)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {c : Ω → X → ℝ}
    (hc : ∀ x, Integrable (fun ω => c ω x) μ) (x : X) :
    Integrable (fun ω => linSolve rank (c ω) k x) μ ∧
      ∫ ω, linSolve rank (c ω) k x ∂μ = linSolve rank (fun x => ∫ ω, c ω x ∂μ) k x := by
  obtain ⟨g, hg⟩ := exists_linSolve_eq_expect (V := ℝ) h x
  have e : (fun ω => linSolve rank (c ω) k x) = fun ω => ∑ y ∈ g.support, g y * c ω y :=
    funext fun ω => hg (c ω)
  have hI : ∀ y ∈ g.support, Integrable (fun ω => g y * c ω y) μ := fun y _ => (hc y).const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ hI, ?_⟩
  rw [integral_finsetSum _ hI, hg]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_const_mul]
  rfl

/-- **A limit of constants passes through a linear recursion.** If the constant tends to `c'` at
every state, almost surely, so does the solution.

* `X`: the states (implicit)
* `rank`, `k`: the rank and the kernel (implicit)
* `h`: `k` lowers the rank
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its measure (implicit)
* `I`, `l`: the indices and the filter along which the limit is taken (implicit)
* `c`, `c'`: the random constants and their limit (implicit)
* `hc`: the convergence of the constants
* `x`: the state

The result is the convergence of the solution at `x`, almost surely. -/
theorem tendsto_linSolve {X : Type} {rank : X → ℕ} {k : Kern ℝ X X} (h : RankDecreasing rank k)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type*} {l : Filter I} {c : I → Ω → X → ℝ}
    {c' : X → ℝ} (hc : ∀ x, ∀ᵐ ω ∂μ, Tendsto (fun n => c n ω x) l (𝓝 (c' x))) (x : X) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => linSolve rank (c n ω) k x) l (𝓝 (linSolve rank c' k x)) := by
  obtain ⟨g, hg⟩ := exists_linSolve_eq_expect (V := ℝ) h x
  have h1 : ∀ᵐ ω ∂μ, ∀ y ∈ g.support, Tendsto (fun n => c n ω y) l (𝓝 (c' y)) :=
    (eventually_all_finset _).2 fun y _ => hc y
  filter_upwards [h1] with ω k1
  refine Tendsto.congr (fun n => (hg (c n ω)).symm) ?_
  rw [hg]
  exact tendsto_finsetSum _ fun y hy => (k1 y hy).const_smul _

namespace Hierarchy

/-! ### The count with a value for each stay -/

section Field

variable {K D H A Ar ι : Type} {St : ι → Type} [Field K]

/-- **The constant of the count with a value for each stay**: 0 at a situation that is not settled,
the given count at the edge, and `u i x` at every other settled situation whose finest model `i` is
in the state `x`. `countConst` is this with 1 for `u`.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `u`: the value of a stay in each state of each model
* `Vbar`: the count at the edge
* `s`: the situation

The result is a scalar. -/
noncomputable def stayConst (Hy : Hierarchy K D H A Ar ι St) (u : (i : ι) → St i → K)
    (Vbar : Sit ι St → K) (s : Sit ι St) : K :=
  if (Hy.hand s).isSome then 0 else if Hy.atEdge s then Vbar s else
    match s with
    | [] => 0
    | ix :: _ => u ix.1 ix.2

/-- **The count with a value for each stay**: the solution of
`V(s) = u(s) + ∑_y term(Ψ_h(y)/p₀, q_h(y | s)) V(s_y)`, with the given count at the edge and the
mean at a hand-over. The count of the note has the value 1 for every stay.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `[Field K]`: the scalars form a field
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `u`: the value of a stay in each state of each model
* `Vbar`: the counts at the edge
* `h`: the human

The result is a function from the situations to the scalars. -/
noncomputable def stayCount (Hy : Hierarchy K D H A Ar ι St) (term : K → K → K) (p₀ : K)
    (disc : D → K) (u : (i : ι) → St i → K) (Vbar : H → Sit ι St → K) (h : H) : Sit ι St → K :=
  linSolve Hy.rank (Hy.stayConst u (Vbar h)) (Hy.countKern term p₀ disc h)

variable {Hy : Hierarchy K D H A Ar ι St}

/-- **With the value 1 for each stay it is the count.**

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `stayCount` (implicit)
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`, `Vbar`, `h`: as in `stayCount`

The result is an equality of functions. -/
theorem stayCount_one (Hy : Hierarchy K D H A Ar ι St) (term : K → K → K) (p₀ : K) (disc : D → K)
    (Vbar : H → Sit ι St → K) (h : H) :
    Hy.stayCount term p₀ disc (fun _ _ => 1) Vbar h = Hy.count term p₀ disc Vbar h := by
  have e : Hy.stayConst (fun _ _ => 1) (Vbar h) = Hy.countConst (Vbar h) := by
    funext s
    cases s <;> rfl
  unfold stayCount count
  rw [e]

/-- The equation of the count with a value for each stay.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `term`, `p₀`, `disc`, `u`, `Vbar`, `h`: as in `stayCount`
* `s`: the situation

The result is an equality. -/
theorem stayCount_eq (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (u : (i : ι) → St i → K) (Vbar : H → Sit ι St → K) (h : H) (s : Sit ι St) :
    Hy.stayCount term p₀ disc u Vbar h s = Hy.stayConst u (Vbar h) s +
      Meas.expect (Hy.countKern term p₀ disc h s) (Hy.stayCount term p₀ disc u Vbar h) :=
  linSolve_eq (Hy.countKern_rankDecreasing hl.hand hl.way term p₀ disc h) _ s

/-- **It is the only solution of its equations.**

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `term`, `p₀`, `disc`, `u`, `Vbar`, `h`: as in `stayCount`
* `v`: a function on the situations
* `hv`: it meets the equations

The result is `v = Hy.stayCount term p₀ disc u Vbar h`. -/
theorem stayCount_unique (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (u : (i : ι) → St i → K) (Vbar : H → Sit ι St → K) (h : H) (v : Sit ι St → K)
    (hv : ∀ s, v s = Hy.stayConst u (Vbar h) s + Meas.expect (Hy.countKern term p₀ disc h s) v) :
    v = Hy.stayCount term p₀ disc u Vbar h :=
  linSolve_unique (Hy.countKern_rankDecreasing hl.hand hl.way term p₀ disc h) _ v hv

/-- The right side of the equation at a hand-over, for any function on the situations.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `stayCount` (implicit)
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`, `u`, `h`: as in `stayCount`
* `Vb`: the counts at the edge
* `v`: the function
* `s`, `μ`, `hμ`: at the situation `s` there is a hand-over with the law `μ`

The result is an equality. -/
theorem stayConst_add_expect_hand (Hy : Hierarchy K D H A Ar ι St) (term : K → K → K) (p₀ : K)
    (disc : D → K) (u : (i : ι) → St i → K) (Vb : Sit ι St → K) (h : H) (v : Sit ι St → K)
    {s : Sit ι St} {μ : Meas K (Sit ι St)} (hμ : Hy.hand s = some μ) :
    Hy.stayConst u Vb s + Meas.expect (Hy.countKern term p₀ disc h s) v = Meas.expect μ v := by
  have e : Hy.stayConst u Vb s = 0 := by simp [stayConst, hμ]
  have e' : Hy.countKern term p₀ disc h s = μ := by simp [countKern, hμ]
  rw [e, e', zero_add]

/-- The right side of the equation at the edge, for any function on the situations.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `stayCount` (implicit)
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`, `u`, `h`: as in `stayCount`
* `Vb`: the counts at the edge
* `v`: the function
* `s`: the situation (implicit)
* `hs`, `he`: it is settled, and at the edge

The result is an equality. -/
theorem stayConst_add_expect_edge (Hy : Hierarchy K D H A Ar ι St) (term : K → K → K) (p₀ : K)
    (disc : D → K) (u : (i : ι) → St i → K) (Vb : Sit ι St → K) (h : H) (v : Sit ι St → K)
    {s : Sit ι St} (hs : Hy.hand s = none) (he : Hy.atEdge s = true) :
    Hy.stayConst u Vb s + Meas.expect (Hy.countKern term p₀ disc h s) v = Vb s := by
  have e : Hy.stayConst u Vb s = Vb s := by simp [stayConst, hs, he]
  have e' : Hy.countKern term p₀ disc h s = 0 := by
    cases s with
    | nil => simp [countKern, hs, moveKern]
    | cons ix up =>
      have ht : (Hy.model ix.1).terminal ix.2 = true := he
      simp [countKern, hs, moveKern, ht]
  rw [e, e', Meas.expect_zero, add_zero]

/-- The right side of the equation at every other situation, for any function on the situations.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `stayCount` (implicit)
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`, `u`, `h`: as in `stayCount`
* `Vb`: the counts at the edge
* `v`: the function
* `ix`, `up`: the situation (implicit)
* `hs`, `ht`: it is settled, and not at the edge

The result is an equality. -/
theorem stayConst_add_expect_move (Hy : Hierarchy K D H A Ar ι St) (term : K → K → K) (p₀ : K)
    (disc : D → K) (u : (i : ι) → St i → K) (Vb : Sit ι St → K) (h : H) (v : Sit ι St → K)
    {ix : Σ i, St i} {up : Sit ι St} (hs : Hy.hand (ix :: up) = none)
    (ht : (Hy.model ix.1).terminal ix.2 = false) :
    Hy.stayConst u Vb (ix :: up) + Meas.expect (Hy.countKern term p₀ disc h (ix :: up)) v =
      u ix.1 ix.2 + ∑ y ∈ (Hy.model ix.1).ways h ix.2,
        (Hy.model ix.1).wayTerm term p₀ disc h ix.2 y * v ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
  have he : Hy.atEdge (ix :: up) = false := ht
  have e : Hy.stayConst u Vb (ix :: up) = u ix.1 ix.2 := by simp [stayConst, hs, he]
  have e' : Hy.countKern term p₀ disc h (ix :: up) = ∑ y ∈ (Hy.model ix.1).ways h ix.2,
      (Hy.model ix.1).wayTerm term p₀ disc h ix.2 y •
        Meas.pure ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) := by
    simp [countKern, hs, moveKern, ht]
  rw [e, e', compound_expect_sum]
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul]

/-- At a hand-over it is the mean over the next situation.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `term`, `p₀`, `disc`, `u`, `Vbar`, `h`: as in `stayCount`
* `s`, `μ`, `hμ`: at the situation `s` there is a hand-over with the law `μ`

The result is an equality. -/
theorem stayCount_hand (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (u : (i : ι) → St i → K) (Vbar : H → Sit ι St → K) (h : H) {s : Sit ι St}
    {μ : Meas K (Sit ι St)} (hμ : Hy.hand s = some μ) :
    Hy.stayCount term p₀ disc u Vbar h s =
      Meas.expect μ (Hy.stayCount term p₀ disc u Vbar h) :=
  (stayCount_eq hl term p₀ disc u Vbar h s).trans
    (Hy.stayConst_add_expect_hand term p₀ disc u (Vbar h) h _ hμ)

/-- At the edge it is the given count.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `term`, `p₀`, `disc`, `u`, `Vbar`, `h`: as in `stayCount`
* `s`: the situation (implicit)
* `hs`, `he`: it is settled, and at the edge

The result is an equality. -/
theorem stayCount_edge (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (u : (i : ι) → St i → K) (Vbar : H → Sit ι St → K) (h : H) {s : Sit ι St}
    (hs : Hy.hand s = none) (he : Hy.atEdge s = true) :
    Hy.stayCount term p₀ disc u Vbar h s = Vbar h s :=
  (stayCount_eq hl term p₀ disc u Vbar h s).trans
    (Hy.stayConst_add_expect_edge term p₀ disc u (Vbar h) h _ hs he)

/-- **At every other settled situation** it is the value of the stay plus the sum over the
waypoints.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `term`, `p₀`, `disc`, `u`, `Vbar`, `h`: as in `stayCount`
* `ix`, `up`: the situation (implicit)
* `hs`, `ht`: it is settled, and not at the edge

The result is an equality. -/
theorem stayCount_move (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (u : (i : ι) → St i → K) (Vbar : H → Sit ι St → K) (h : H) {ix : Σ i, St i} {up : Sit ι St}
    (hs : Hy.hand (ix :: up) = none) (ht : (Hy.model ix.1).terminal ix.2 = false) :
    Hy.stayCount term p₀ disc u Vbar h (ix :: up) = u ix.1 ix.2 +
      ∑ y ∈ (Hy.model ix.1).ways h ix.2, (Hy.model ix.1).wayTerm term p₀ disc h ix.2 y *
        Hy.stayCount term p₀ disc u Vbar h ((⟨ix.1, y.2⟩ : Σ i, St i) :: up) :=
  (stayCount_eq hl term p₀ disc u Vbar h (ix :: up)).trans
    (Hy.stayConst_add_expect_move term p₀ disc u (Vbar h) h _ hs ht)

/-- It is additive in the values of the stays and of the edge.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `term`, `p₀`, `disc`, `h`: as in `stayCount`
* `u`, `u'`, `Vbar`, `Vbar'`: two families of values

The result is an equality of functions. -/
theorem stayCount_add (hl : Hy.Lawful) (term : K → K → K) (p₀ : K) (disc : D → K)
    (u u' : (i : ι) → St i → K) (Vbar Vbar' : H → Sit ι St → K) (h : H) :
    Hy.stayCount term p₀ disc (fun i x => u i x + u' i x) (fun h s => Vbar h s + Vbar' h s) h =
      fun s => Hy.stayCount term p₀ disc u Vbar h s + Hy.stayCount term p₀ disc u' Vbar' h s := by
  have e : Hy.stayConst (fun i x => u i x + u' i x) (fun s => Vbar h s + Vbar' h s) =
      fun s => Hy.stayConst u (Vbar h) s + Hy.stayConst u' (Vbar' h) s := by
    funext s
    unfold stayConst
    split_ifs
    · rw [add_zero]
    · rfl
    · cases s with
      | nil => exact (add_zero 0).symm
      | cons ix up => rfl
  exact (congrArg (fun c => linSolve Hy.rank c (Hy.countKern term p₀ disc h)) e).trans
    (linSolve_add (Hy.countKern_rankDecreasing hl.hand hl.way term p₀ disc h) _ _)

/-- It is homogeneous in the values of the stays and of the edge.

* `K`, `D`, `H`, `A`, `Ar`, `ι`, `St`, `[Field K]`: as in `stayCount` (implicit)
* `Hy`: the hierarchy
* `term`, `p₀`, `disc`, `u`, `Vbar`, `h`: as in `stayCount`
* `c`: the factor
* `s`: the situation

The result is an equality. -/
theorem stayCount_smul (Hy : Hierarchy K D H A Ar ι St) (term : K → K → K) (p₀ : K) (disc : D → K)
    (u : (i : ι) → St i → K) (Vbar : H → Sit ι St → K) (h : H) (c : K) (s : Sit ι St) :
    Hy.stayCount term p₀ disc (fun i x => c * u i x) (fun h s => c * Vbar h s) h s =
      c * Hy.stayCount term p₀ disc u Vbar h s := by
  have e : Hy.stayConst (fun i x => c * u i x) (fun s => c * Vbar h s) =
      fun s => c • Hy.stayConst u (Vbar h) s := by
    funext s
    unfold stayConst
    split_ifs
    · exact (smul_zero c).symm
    · rfl
    · cases s with
      | nil => exact (smul_zero c).symm
      | cons ix up => rfl
  exact (congrArg (fun c => linSolve Hy.rank c (Hy.countKern term p₀ disc h) s) e).trans
    (linSolve_smul c Hy.rank _ _ s)

end Field

/-! ### Random values of the stays -/

section Real

variable {D H A Ar ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ D H A Ar ι St}

/-- **The mean of the count over random values of the stays is the count with their means.** The
values of different stays may depend on each other in any way.

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `term`, `p₀`, `disc`, `Vbar`, `h`: as in `stayCount`
* `Ω`, `[MeasurableSpace Ω]`, `μ`, `[IsProbabilityMeasure μ]`: the space of the draws and its law
  (implicit)
* `u`: the random values of the stays (implicit)
* `hu`: they have means
* `s`: the situation

The result has two parts: the count has a mean, and this is the count with the mean values. -/
theorem integral_stayCount (hl : Hy.Lawful) (term : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : D → ℝ)
    (Vbar : H → Sit ι St → ℝ) (h : H) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {u : Ω → (i : ι) → St i → ℝ}
    (hu : ∀ i x, Integrable (fun ω => u ω i x) μ) (s : Sit ι St) :
    Integrable (fun ω => Hy.stayCount term p₀ disc (u ω) Vbar h s) μ ∧
      ∫ ω, Hy.stayCount term p₀ disc (u ω) Vbar h s ∂μ =
        Hy.stayCount term p₀ disc (fun i x => ∫ ω, u ω i x ∂μ) Vbar h s := by
  have key : ∀ s, Integrable (fun ω => Hy.stayConst (u ω) (Vbar h) s) μ ∧
      ∫ ω, Hy.stayConst (u ω) (Vbar h) s ∂μ =
        Hy.stayConst (fun i x => ∫ ω, u ω i x ∂μ) (Vbar h) s := fun s => by
    unfold stayConst
    split_ifs
    · exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    · exact ⟨integrable_const _, by simp⟩
    · cases s with
      | nil => exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
      | cons ix up => exact ⟨hu _ _, rfl⟩
  obtain ⟨h1, h2⟩ := integral_linSolve
    (Hy.countKern_rankDecreasing hl.hand hl.way term p₀ disc h) (fun s => (key s).1) s
  refine ⟨h1, h2.trans ?_⟩
  exact congrArg (fun c => linSolve Hy.rank c (Hy.countKern term p₀ disc h) s)
    (funext fun s => (key s).2)

/-- **If the values of the stays and of the edge converge almost surely, so does the count.**

* `D`, `H`, `A`, `Ar`, `ι`, `St`, `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `term`, `p₀`, `disc`, `h`: as in `stayCount`
* `Ω`, `[MeasurableSpace Ω]`, `μ`: the space of the draws and its measure (implicit)
* `I`, `l`: the indices and the filter along which the limit is taken (implicit)
* `u`, `u'`: the random values of the stays and their limits (implicit)
* `V`, `V'`: the counts at the edge and their limits (implicit)
* `hu`, `hV`: the convergence of the two
* `s`: the situation

The result is the convergence of the count at `s`, almost surely. -/
theorem tendsto_stayCount (hl : Hy.Lawful) (term : ℝ → ℝ → ℝ) (p₀ : ℝ) (disc : D → ℝ) (h : H)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type*} {l : Filter I}
    {u : I → Ω → (i : ι) → St i → ℝ} {u' : (i : ι) → St i → ℝ} {V : I → H → Sit ι St → ℝ}
    {V' : H → Sit ι St → ℝ} (hu : ∀ i x, ∀ᵐ ω ∂μ, Tendsto (fun n => u n ω i x) l (𝓝 (u' i x)))
    (hV : ∀ s, Tendsto (fun n => V n h s) l (𝓝 (V' h s))) (s : Sit ι St) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => Hy.stayCount term p₀ disc (u n ω) (V n) h s) l
      (𝓝 (Hy.stayCount term p₀ disc u' V' h s)) := by
  refine tendsto_linSolve (Hy.countKern_rankDecreasing hl.hand hl.way term p₀ disc h)
    (fun s => ?_) s
  unfold stayConst
  split_ifs
  · exact Eventually.of_forall fun _ => tendsto_const_nhds
  · exact Eventually.of_forall fun _ => hV s
  · cases s with
    | nil => exact Eventually.of_forall fun _ => tendsto_const_nhds
    | cons ix up => exact hu _ _

end Real

end Hierarchy

end SafeAgents
