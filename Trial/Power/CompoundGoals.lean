import Trial.Power.CompoundSingle
import Trial.Power.CompoundSound
import Trial.Power.CompoundSplit

/-!
# Trial: goals as itineraries, and the count of one model as a sum over goals

For the candidate metric of the public note "A candidate power metric for a hierarchy of models",
sections "Goals", "Level C" and "Level I", on one model (`WayModel`).

* **A goal** is a finite list of waypoints `y = (a, x′)`, each one a waypoint of the human at the
  state where the last one landed (`IsGoal`; `goals` is the finite set of all of them, `mem_goals`).
* Its **volume** is `μ(g) = ∏ Ψ_h(y_k)/p₀` (`goalVol`), its **capability**
  `C^g_h(x) = ∏ q_h(y_k | x_(k−1))` (`goalCap`), the human aiming at one waypoint at a time.
* **The count is the sum over the goals** (`count_eq_sum_goals`):
  `V_h(x) = ∑_g μ(g)^(1−ζ) C^g_h(x)^ζ`, where a goal that ends at a terminal state counts with the
  continuation count `V̄_h` there. This is what makes the solution of the linear system a count of
  goals. The models are acyclic, so the sum is finite; for a model in which states recur the sum is
  infinite as soon as the kernel is not summable, and then the linear system does not give it.
* `passage`: the same sum over the goals that end at a terminal state only, each times a weight of
  that state (`passage_eq_sum_goals`); with it the consistency of a refined stretch is stated in
  `Trial/Power/CompoundAxioms.lean`.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-- **A multiplicative term**: 1 for the empty goal, and the term of a product of volumes and of
capabilities is the product of the terms (arguments that are not negative). With it the term of a
goal is a function of its volume and its capability.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[LE K]`: their arithmetic and order
* `term`: the term of a waypoint

The result is a proposition. -/
def TermMul {K : Type} [Semiring K] [LE K] (term : K → K → K) : Prop :=
  term 1 1 = 1 ∧ ∀ w w' q q' : K, 0 ≤ w → 0 ≤ w' → 0 ≤ q → 0 ≤ q' →
    term (w * w') (q * q') = term w q * term w' q'

/-- the term `w^(1−ζ) q^ζ` is multiplicative.

* `ζ`: the exponent

The result is `TermMul (termReal ζ)`. -/
theorem termReal_termMul (ζ : ℝ) : TermMul (termReal ζ) := by
  refine ⟨by simp [termReal], fun w w' q q' hw hw' hq hq' => ?_⟩
  unfold termReal
  rw [Real.mul_rpow hw hw', Real.mul_rpow hq hq']
  ring

/-- the term `w (q/w)^n` of the exact layer is multiplicative.

* `K`: the scalars (implicit)
* `[Field K]`, `[LE K]`: a field with an order relation
* `n`: the exponent

The result is `TermMul (goalContribution n)`. -/
theorem goalContribution_termMul {K : Type} [Field K] [LE K] (n : ℕ) :
    TermMul (goalContribution (K := K) n) :=
  ⟨goalContribution_one_one n, fun w w' q q' _ _ _ _ => goalContribution_mul n w w' q q'⟩

namespace WayModel

variable {K D H A Ar X : Type}

/-- the state at which an itinerary ends.

* `A`, `X`: the actions and the states (implicit)
* the first argument: the state from which it starts
* the second argument: the itinerary, a list of waypoints

The result is the landing of the last waypoint, or the start for the empty itinerary. -/
def goalEnd : X → List (Option A × X) → X
  | x, [] => x
  | _, y :: g => goalEnd y.2 g

/-- **The goals of a human**: the itineraries in which each waypoint is one that a move from the
landing of the previous one can end at; none goes on beyond a terminal state.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Zero K]`: the weight 0
* `M`: the model
* `h`: the human
* the last two arguments: the state from which the goal starts, and the itinerary

The result is a proposition. -/
def IsGoal [Zero K] (M : WayModel K D H A Ar X) (h : H) : X → List (Option A × X) → Prop
  | _, [] => True
  | x, y :: g => M.terminal x = false ∧ y ∈ M.ways h x ∧ M.IsGoal h y.2 g

/-- **The volume of a goal**: `μ(g) = ∏_k Ψ_h(y_k)/p₀`, 1 for the empty goal.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `p₀`: the yardstick
* `h`: the human
* the last argument: the goal

The result is a scalar. -/
def goalVol [Field K] (M : WayModel K D H A Ar X) (p₀ : K) (h : H) : List (Option A × X) → K
  | [] => 1
  | y :: g => M.wayW h y / p₀ * M.goalVol p₀ h g

/-- **The capability of a goal** (level C): `C^g_h(x) = ∏_k q_h(y_k | x_(k−1))`, the discounted
probability of passing through its waypoints in order when the human aims at one at a time.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Semiring K]`: the arithmetic of the weights
* `M`: the model
* `disc`: the discount of a duration
* `h`: the human
* the last two arguments: the state from which the goal starts, and the goal

The result is a scalar. -/
noncomputable def goalCap [Semiring K] (M : WayModel K D H A Ar X) (disc : D → K) (h : H) :
    X → List (Option A × X) → K
  | _, [] => 1
  | x, y :: g => M.aimQ disc h x y * M.goalCap disc h y.2 g

/-- the product of the terms of the waypoints of a goal.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human
* the last two arguments: the state from which the goal starts, and the goal

The result is a scalar. -/
noncomputable def goalTerm [Field K] (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (h : H) : X → List (Option A × X) → K
  | _, [] => 1
  | x, y :: g => M.wayTerm term p₀ disc h x y * M.goalTerm term p₀ disc h y.2 g

open Classical in
/-- one step of the recursion of `goals`: the empty goal, and off the terminal states each
waypoint followed by a goal from its landing.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Zero K]`: the weight 0
* `M`: the model
* `h`: the human
* `x`: the state
* `v`: the goals from the next states

The result is a finite set of itineraries. -/
noncomputable def goalStep [Zero K] (M : WayModel K D H A Ar X) (h : H) (x : X)
    (v : X → Finset (List (Option A × X))) : Finset (List (Option A × X)) :=
  if M.terminal x then {[]}
  else insert [] ((M.ways h x).biUnion fun y => (v y.2).image (List.cons y))

/-- **The finite set of the goals of a human from a state**, by the recursion on the rank
(`mem_goals`: its members are the goals `IsGoal`).

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Zero K]`: the weight 0
* `M`: the model
* `h`: the human

The result is a finite set of itineraries for each state. -/
noncomputable def goals [Zero K] (M : WayModel K D H A Ar X) (h : H) :
    X → Finset (List (Option A × X)) :=
  rankFix M.rank (M.goalStep h) fun _ => {[]}

open Classical in
/-- the equation of the set of goals.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Zero K]`: the weight 0
* `M`: the model (implicit)
* `hM`: the rank law
* `h`: the human
* `x`: the state

The result is `M.goals h x = M.goalStep h x (M.goals h)`. -/
theorem goals_eq [Zero K] {M : WayModel K D H A Ar X} (hM : M.RankLaw) (h : H) (x : X) :
    M.goals h x = M.goalStep h x (M.goals h) := by
  refine rankFix_eq (fun x v v' hv => ?_) (fun _ => {[]}) x
  unfold goalStep
  split_ifs with hx
  · rfl
  · refine congrArg (insert []) (Finset.biUnion_congr rfl fun y hy => ?_)
    rw [hv y.2 (hM x (by simpa using hx) h y hy)]

/-- **The members of the set of goals are the goals.**

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Zero K]`: the weight 0
* `M`: the model (implicit)
* `hM`: the rank law
* `h`: the human
* `g`: the itinerary
* `x`: the state from which it starts

The result is `g ∈ M.goals h x ↔ M.IsGoal h x g`. -/
theorem mem_goals [Zero K] {M : WayModel K D H A Ar X} (hM : M.RankLaw) (h : H)
    (g : List (Option A × X)) (x : X) : g ∈ M.goals h x ↔ M.IsGoal h x g := by
  induction g generalizing x with
  | nil =>
    rw [goals_eq hM, goalStep]
    split_ifs <;> simp [IsGoal]
  | cons y g ih =>
    rw [goals_eq hM, goalStep]
    split_ifs with hx
    · simp [IsGoal, hx]
    · simp only [Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_biUnion, Finset.mem_image,
        List.cons.injEq, IsGoal]
      constructor
      · rintro ⟨y', hy', g', hg', rfl, rfl⟩
        exact ⟨by simpa using hx, hy', (ih _).1 hg'⟩
      · rintro ⟨-, hy, hg⟩
        exact ⟨y, hy, g, (ih _).2 hg, rfl, rfl⟩

/-- a sum over the goals from a state that is not terminal, by the first waypoint.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Zero K]`: the weight 0
* `V`: the values (implicit)
* `[AddCommMonoid V]`: the values can be added
* `M`: the model (implicit)
* `hM`: the rank law
* `h`: the human
* `x`: the state (implicit)
* `hx`: `x` is not terminal
* `f`: the summand

The result is `∑ g ∈ M.goals h x, f g = f [] + ∑ y ∈ M.ways h x, ∑ g ∈ M.goals h y.2, f (y :: g)`.
-/
theorem sum_goals [Zero K] {V : Type} [AddCommMonoid V] {M : WayModel K D H A Ar X}
    (hM : M.RankLaw) (h : H) {x : X} (hx : M.terminal x = false)
    (f : List (Option A × X) → V) :
    ∑ g ∈ M.goals h x, f g = f [] + ∑ y ∈ M.ways h x, ∑ g ∈ M.goals h y.2, f (y :: g) := by
  classical
  have e : M.goals h x =
      insert [] ((M.ways h x).biUnion fun y => (M.goals h y.2).image (List.cons y)) := by
    rw [goals_eq hM, goalStep]
    simp only [hx, Bool.false_eq_true, ite_false]
  have hn : ([] : List (Option A × X)) ∉
      (M.ways h x).biUnion fun y => (M.goals h y.2).image (List.cons y) := by
    simp
  rw [e, Finset.sum_insert hn, Finset.sum_biUnion]
  · refine congrArg (f [] + ·) (Finset.sum_congr rfl fun y _ => ?_)
    exact Finset.sum_image fun g _ g' _ hgg => List.cons_injective hgg
  · intro y _ y' _ hyy
    refine Finset.disjoint_left.2 fun g hg hg' => hyy ?_
    obtain ⟨g₁, -, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨g₂, -, h2⟩ := Finset.mem_image.1 hg'
    exact ((List.cons.injEq _ _ _ _ ▸ h2).1).symm

/-- the weight of the state at which a goal ends: `b` at a terminal state, `u` elsewhere.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Zero K]`: the weight 0
* `M`: the model
* `b`: the weights of the terminal states
* `u`: the weight of the other states
* `x`: the state

The result is a scalar. -/
def endVal [Zero K] (M : WayModel K D H A Ar X) (b : X → K) (u : K) (x : X) : K :=
  if M.terminal x then b x else u

/-- **The solution of the linear system is the sum over the goals**, for any weights of the ends.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model (implicit)
* `hM`: the rank law
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `h`: the human
* `b`, `u`: the weights of the ends, as in `endVal`
* `x`: the state

The result is `linSolve M.rank (M.endVal b u) (M.countKern …) x =
∑ g ∈ M.goals h x, M.goalTerm … x g * M.endVal b u (goalEnd x g)`. -/
theorem solve_eq_sum_goals [Field K] {M : WayModel K D H A Ar X} (hM : M.RankLaw)
    (term : K → K → K) (p₀ : K) (disc : D → K) (h : H) (b : X → K) (u : K) (x : X) :
    linSolve M.rank (M.endVal b u) (M.countKern term p₀ disc h) x =
      ∑ g ∈ M.goals h x, M.goalTerm term p₀ disc h x g * M.endVal b u (goalEnd x g) := by
  induction hn : M.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    cases hx : M.terminal x with
    | true =>
      have hk : M.countKern term p₀ disc h x = 0 := by simp [countKern, hx]
      rw [linSolve_of_zero _ x hk, goals_eq hM, goalStep]
      simp [hx, goalTerm, goalEnd]
    | false =>
      have hk : M.countKern term p₀ disc h x = ∑ y ∈ M.ways h x,
          M.wayTerm term p₀ disc h x y • Meas.pure y.2 := by simp [countKern, hx]
      rw [linSolve_eq (countKern_rankDecreasing hM term p₀ disc h), hk, compound_expect_sum,
        sum_goals hM h hx]
      refine congrArg₂ (· + ·) (by simp [goalTerm, goalEnd]) (Finset.sum_congr rfl fun y hy => ?_)
      rw [Meas.expect_smul, Meas.expect_pure, smul_eq_mul, ih _ (hn ▸ hM x hx h y hy) y.2 rfl,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => (mul_assoc _ _ _).symm

/-- the product of the terms of a goal is the term of its volume and its capability, for a
multiplicative term and data that are not negative.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `M`: the model (implicit)
* `hs`: the data of `M` are sound
* `term`: the term (implicit)
* `ht`: `term` is multiplicative
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is not negative
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `h`: the human
* `g`: the itinerary
* `x`: the state from which it starts

The result is the equation with `0 ≤ volume` and `0 ≤ capability` beside it. -/
theorem goalTerm_eq [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : WayModel K D H A Ar X} (hs : M.Sound) {term : K → K → K} (ht : TermMul term) {p₀ : K}
    (hp : 0 ≤ p₀) {disc : D → K} (hd : ∀ d, 0 ≤ disc d) (h : H) (g : List (Option A × X)) (x : X) :
    M.goalTerm term p₀ disc h x g = term (M.goalVol p₀ h g) (M.goalCap disc h x g) ∧
      0 ≤ M.goalVol p₀ h g ∧ 0 ≤ M.goalCap disc h x g := by
  induction g generalizing x with
  | nil => exact ⟨ht.1.symm, zero_le_one, zero_le_one⟩
  | cons y g ih =>
    obtain ⟨e, hv, hc⟩ := ih y.2
    have hw : 0 ≤ M.wayW h y / p₀ := by
      refine div_nonneg (mul_nonneg ?_ (hs.stateW_pos y.2).le) hp
      cases y.1 with
      | none => exact zero_le_one
      | some a => exact (hs.actW_pos h a).le
    have hq : 0 ≤ M.aimQ disc h x y := Meas.expect_nonneg (hs.aim_sub h x y).1 fun d _ => hd d
    refine ⟨?_, mul_nonneg hw hv, mul_nonneg hq hc⟩
    rw [goalTerm, e, wayTerm, goalVol, goalCap, ht.2 _ _ _ _ hw hv hq hc]

/-- **The count is the sum over the goals**, for a multiplicative term: each goal `g` contributes
`term(μ(g), C^g_h(x))`, times the continuation count if it ends at a terminal state.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `hs`: the data of `M` are sound
* `term`: the term (implicit)
* `ht`: `term` is multiplicative
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is not negative
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `Vbar`: the continuation counts
* `h`: the human
* `x`: the state

The result is `M.count … x = ∑ g ∈ M.goals h x, term (volume) (capability) * end`. -/
theorem count_eq_sum_goals_term [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : WayModel K D H A Ar X} (hM : M.RankLaw) (hs : M.Sound) {term : K → K → K}
    (ht : TermMul term) {p₀ : K} (hp : 0 ≤ p₀) {disc : D → K} (hd : ∀ d, 0 ≤ disc d)
    (Vbar : H → X → K) (h : H) (x : X) :
    M.count term p₀ disc Vbar h x = ∑ g ∈ M.goals h x,
      term (M.goalVol p₀ h g) (M.goalCap disc h x g) * M.endVal (Vbar h) 1 (goalEnd x g) :=
  (solve_eq_sum_goals hM term p₀ disc h (Vbar h) 1 x).trans
    (Finset.sum_congr rfl fun g _ => by rw [(goalTerm_eq hs ht hp hd h g x).1])

/-- **The count of the note is the sum over the goals**:
`V_h(x) = ∑_g μ(g)^(1−ζ) C^g_h(x)^ζ`, a goal that ends at a terminal state counting with the
continuation count there.

* `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `M`: the model (implicit)
* `hM`: the rank law of `M`
* `hs`: the data of `M` are sound
* `ζ`: the exponent
* `p₀`: the yardstick (implicit)
* `hp`: `p₀` is not negative
* `disc`: the discount (implicit)
* `hd`: `disc` is not negative
* `Vbar`: the continuation counts
* `h`: the human
* `x`: the state

The result is that equation. -/
theorem count_eq_sum_goals {M : WayModel ℝ D H A Ar X} (hM : M.RankLaw) (hs : M.Sound) (ζ : ℝ)
    {p₀ : ℝ} (hp : 0 ≤ p₀) {disc : D → ℝ} (hd : ∀ d, 0 ≤ disc d) (Vbar : H → X → ℝ) (h : H)
    (x : X) :
    M.count (termReal ζ) p₀ disc Vbar h x = ∑ g ∈ M.goals h x,
      M.goalVol p₀ h g ^ (1 - ζ) * M.goalCap disc h x g ^ ζ *
        M.endVal (Vbar h) 1 (goalEnd x g) :=
  count_eq_sum_goals_term hM hs (termReal_termMul ζ) hp hd Vbar h x

/-- **The sum over the itineraries through a model**: over the goals that end at a terminal state,
each with the product of its terms and the weight `g` of its end; the solution of the linear
system with `g` at the terminal states and 0 elsewhere. With the term `w` it is the total volume,
with the term `q` the total capability of these itineraries.

* `K`, `D`, `H`, `A`, `Ar`, `X`: as in `WayModel` (implicit)
* `[Field K]`: the scalars form a field
* `M`: the model
* `term`, `p₀`, `disc`: as in `WayModel.wayTerm`
* `g`: the weights of the terminal states
* `h`: the human

The result is a function on the states. -/
noncomputable def passage [Field K] (M : WayModel K D H A Ar X) (term : K → K → K) (p₀ : K)
    (disc : D → K) (g : X → K) (h : H) : X → K :=
  linSolve M.rank (M.endVal g 0) (M.countKern term p₀ disc h)

end WayModel

end SafeAgents
