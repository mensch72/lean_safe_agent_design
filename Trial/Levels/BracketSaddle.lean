import Trial.Levels.BracketRead

/-!
# Trial: the state-wise optimum as the value of a game of state policies (task 6.4, question D11)

`EventGameForm.optValue` takes its minima and maxima state by state.  Here it is read as an optimum
over policies.  A state policy chooses at `(e, y)`; if every draw is made from one state
(`EventGameForm.OneSource`), the mover then knows the state.  This is the form in which the coarse
model has *perfect information*.

* `optValue_saddle`: some state policy `ρ` holds the value from both sides: if the minimisers follow
  `ρ`, no policy of the maximisers gives more, and if the maximisers follow `ρ`, no policy of the
  minimisers gives less.  So the value is the minimum over the policies of the minimisers of the
  maximum over those of the maximisers, and in the other order too.
* `isLeast_optValue`: without maximisers it is the least value over the policies.

What the hypotheses exclude: a mover that observes less than the state.  Its policies are fewer, so
`optValue` with a minimum is then only a lower bound for its optimum (`optValue_le_policy`).
-/

namespace SafeAgents

open EventGameForm (Staged)

variable {S : GameSig} {X K D : Type}

/-- needed to compile: the fold of `min` lies below its start and below every listed value, the fold
of `max` above them.

* `K`: the scalars (implicit)
* `[LinearOrder K]`, `α`: the order of the values and the listed points
* `q`, `l`, `i`: the function, the list and the start

The result is the conjunction of the four statements. -/
theorem foldl_min_max_bounds [LinearOrder K] {α : Type} (q : α → K) : ∀ (l : List α) (i : K),
    (l.foldl (fun acc b => min acc (q b)) i ≤ i
        ∧ ∀ b ∈ l, l.foldl (fun acc b => min acc (q b)) i ≤ q b)
      ∧ i ≤ l.foldl (fun acc b => max acc (q b)) i
        ∧ ∀ b ∈ l, q b ≤ l.foldl (fun acc b => max acc (q b)) i
  | [], _ => ⟨⟨le_rfl, fun _ hb => by simp at hb⟩, le_rfl, fun _ hb => by simp at hb⟩
  | c :: l, i => by
    obtain ⟨⟨h1, h2⟩, -⟩ := foldl_min_max_bounds q l (min i (q c))
    obtain ⟨-, h3, h4⟩ := foldl_min_max_bounds q l (max i (q c))
    refine ⟨⟨h1.trans (min_le_left _ _), fun b hb => ?_⟩, (le_max_left _ _).trans h3,
      fun b hb => ?_⟩ <;> rcases List.mem_cons.1 hb with rfl | hb
    · exact h1.trans (min_le_right _ _)
    · exact h2 b hb
    · exact (le_max_right _ _).trans h3
    · exact h4 b hb

/-- needed to compile: a fold of an operation that returns one of its arguments is attained in the
list.

* `K`: the scalars (implicit)
* `op`, `hop`: the operation and the hypothesis
* `α`, `q`, `l`, `a`: the points, the function, the list and its first member

The result is a member `b` of `a :: l` with `q b` the fold. -/
theorem foldl_op_attained {α : Type} (op : K → K → K) (hop : ∀ a b, op a b = a ∨ op a b = b)
    (q : α → K) : ∀ (l : List α) (a : α),
      ∃ b ∈ a :: l, q b = l.foldl (fun acc b => op acc (q b)) (q a)
  | [], a => ⟨a, by simp, rfl⟩
  | c :: l, a => by
    rcases hop (q a) (q c) with h | h
    · obtain ⟨b, hb, h'⟩ := foldl_op_attained op hop q l a
      refine ⟨b, ?_, by rw [h', List.foldl_cons, h]⟩
      rcases List.mem_cons.1 hb with rfl | hb <;> simp [*]
    · obtain ⟨b, hb, h'⟩ := foldl_op_attained op hop q l c
      exact ⟨b, List.mem_cons_of_mem _ hb, by rw [h', List.foldl_cons, h]⟩

/-- needed to compile: the mean under a probability on a list lies between the folds of `min` and of
`max` over the list.

* `K`: the scalars (implicit)
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`: the scalars, an ordered semiring
* `α`, `d`, `hd`: the points and a probability
* `a`, `l`, `hon`: the list `a :: l`, which holds every charged point
* `q`: the function averaged

The result is the conjunction of the two inequalities. -/
theorem expect_between [Semiring K] [LinearOrder K] [IsOrderedRing K] {α : Type}
    {d : FinDist K α} (hd : d.IsProb) {a : α} {l : List α} (hon : ∀ b, d.Charges b → b ∈ a :: l)
    (q : α → K) : l.foldl (fun acc b => min acc (q b)) (q a) ≤ d.expect q
      ∧ d.expect q ≤ l.foldl (fun acc b => max acc (q b)) (q a) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := foldl_min_max_bounds q l (q a)
  have hc : ∀ c : K, d.expect (fun _ => c) = c := fun c => by
    have h : d.expect (fun _ => c) = d.mass * c := by
      simp only [FinDist.expect, FinDist.mass, smul_eq_mul, List.sum_map_mul_right]
    rw [h, hd.2, one_mul]
  constructor
  · rw [← hc (l.foldl _ _)]
    refine expect_le_of_charged hd.1 fun b hb => ?_
    rcases List.mem_cons.1 (hon b hb) with rfl | hb
    exacts [h1, h2 b hb]
  · rw [← hc (l.foldl (fun acc b => max acc (q b)) (q a))]
    refine expect_le_of_charged hd.1 fun b hb => ?_
    rcases List.mem_cons.1 (hon b hb) with rfl | hb
    exacts [h3, h4 b hb]

section Saddle

variable [Semiring K] [LinearOrder K] [IsOrderedRing K] [WaitWF D] {G : EventGameForm S X K D}
  {σ : StatePolicy S X K} (bd : X → K) (lows highs : S.M → Bool) {R : StepReading S X K}

/-- needed to compile: a policy against the optimum, one step.

* `S`, `X`, `K`, `D`, `G`, `bd`, `lows`, `highs`, `R`: as in `EventGameForm.optValue`
* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`, `hG`: an ordered semiring;
  `G` is well formed
* `σ`, `τ`: the policy of the movers that do not optimise in `optValue`, and a policy of all
  movers
* `x`, `v`: the state and the continuation values
* `r`, `hr`: `≤` or `≥`, as the disjunction `hr` says
* `h`: at each draw the mean of `τ` is `r`-related to the action stage of the optimum

The result is the same relation for one step of the two recursions. -/
private theorem step_of_act (hG : G.WF) (τ : StatePolicy S X K) (x : X) (v : X → K)
    (r : K → K → Prop) (hr : r = (· ≤ ·) ∨ r = fun a b => b ≤ a)
    (h : ∀ p, (G.pre x).Charges p → r ((τ p.1 p.2).expect fun a => R x p.1 p.2 a v)
      ((G.optStaged σ bd lows highs R).act x p.1 p.2 fun a => R x p.1 p.2 a v)) :
    r ((G.optStaged τ bd (fun _ => false) (fun _ => false) R).step x v)
      ((G.optStaged σ bd lows highs R).step x v) := by
  rcases hr with rfl | rfl
  · exact add_le_add le_rfl (expect_le_of_charged (hG.pre_nonneg x) h)
  · exact add_le_add le_rfl (expect_le_of_charged (hG.pre_nonneg x) h)

/-- **a policy against the optimum**: if at every draw the mean of the policy is on one side of the
action stage of the optimum, at the optimal values, then so is its value.

* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: `K` is a semiring; `K` is
  linearly ordered; sums and products in `K` respect the order; the laws of waits of `D`
* `S`, `X`, `K`, `D`, `G`, `σ`, `bd`, `lows`, `highs`, `R`: as in `EventGameForm.optValue`
* `hG`, `hσ`: `G` is well formed and `σ` charges menu actions only
* `hm`, `hR`: `R` is monotone and reads states of lower rank only
* `τ`, `hτ`: a policy at the draws of `G`, with which nobody optimises
* `r`, `hr`: `≤` or `≥`
* `h`: at every draw of the model and at the optimal values, the mean of `τ` is `r`-related to the
  action stage of the optimum
* `x`: the state

The result is that the value of `τ` is `r`-related to `optValue σ bd lows highs R` at `x`. -/
theorem optValue_policy_rel (hG : G.WF) (hσ : σ.OnMenu G) (hm : G.ReadsLE R R)
    (hR : G.StepsReadBelow R) {τ : StatePolicy S X K} (hτ : τ.IsPolicyAtDraws G)
    (r : K → K → Prop) (hr : r = (· ≤ ·) ∨ r = fun a b => b ≤ a)
    (h : ∀ x p, (G.pre x).Charges p →
      r ((τ p.1 p.2).expect fun a => R x p.1 p.2 a (G.optValue σ bd lows highs R))
        ((G.optStaged σ bd lows highs R).act x p.1 p.2 fun a =>
          R x p.1 p.2 a (G.optValue σ bd lows highs R))) (x : X) :
    r (G.optValue τ bd (fun _ => false) (fun _ => false) R x)
      (G.optValue σ bd lows highs R x) := by
  have hloc := EventGameForm.optStep_local (bd := bd) (fun _ => false) (fun _ => false)
    hτ.onMenu hR
  have hstep : ∀ x, r ((G.optStaged τ bd (fun _ => false) (fun _ => false) R).step x
      (G.optValue σ bd lows highs R)) (G.optValue σ bd lows highs R x) := fun x => by
    have h1 := step_of_act bd lows highs hG τ x (G.optValue σ bd lows highs R) r hr (h x)
    rwa [← EventGameForm.optValue_eq lows highs hσ hR x] at h1
  rcases hr with rfl | rfl
  · exact rankFix_rel_of_step (· ≤ ·) (fun _ => le_rfl) (fun _ _ _ => le_trans) hloc
      (fun x v v' hv => EventGameForm.optStep_mono _ _ hG hτ (fun _ _ => le_rfl) x v v'
        fun e y a hs => hm x e y a hs v v' hv) 0 _ hstep x
  · exact rankFix_rel_of_step (fun a b => b ≤ a) (fun _ => le_rfl)
      (fun _ _ _ h1 h2 => le_trans h2 h1) hloc
      (fun x v v' hv => EventGameForm.optStep_mono _ _ hG hτ (fun _ _ => le_rfl) x v' v
        fun e y a hs => hm x e y a hs v' v hv) 0 _ hstep x

/-- **the state-wise optimum is the value of the game** between minimisers and maximisers, in state
policies, where every draw is made from one state.

* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: `K` is a semiring; `K` is
  linearly ordered; sums and products in `K` respect the order; the laws of waits of `D`
* `S`, `X`, `K`, `D`, `G`, `bd`, `lows`, `highs`, `R`, `hG`, `hm`, `hR`: as in
  `optValue_policy_rel`
* `hone`: every draw is made from one state (`EventGameForm.OneSource`)
* `σ`, `hσ`: the policy of all other movers, a policy at the draws of `G`

The result is a state policy `ρ`, a point mass at every draw with a menu, with which `σ` is a policy
at the draws, such that: if the minimisers follow `ρ` and the maximisers any `τ`, the value is at
most `optValue σ bd lows highs R`; if the maximisers follow `ρ` and the minimisers any `τ`, it is at
least that.  With `τ = ρ` it is equal to it. -/
theorem optValue_saddle (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G)
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) :
    ∃ ρ : StatePolicy S X K, (∀ e y, G.menuAt e y ≠ [] → ∃ a, ρ e y = FinDist.pure a)
      ∧ ((σ.updateGroup lows ρ).updateGroup highs ρ).IsPolicyAtDraws G
      ∧ (∀ τ, ((σ.updateGroup lows ρ).updateGroup highs τ).IsPolicyAtDraws G → ∀ x,
          G.optValue ((σ.updateGroup lows ρ).updateGroup highs τ) bd (fun _ => false)
            (fun _ => false) R x ≤ G.optValue σ bd lows highs R x)
      ∧ (∀ τ, ((σ.updateGroup lows τ).updateGroup highs ρ).IsPolicyAtDraws G → ∀ x,
          G.optValue σ bd lows highs R x ≤ G.optValue ((σ.updateGroup lows τ).updateGroup highs ρ)
            bd (fun _ => false) (fun _ => false) R x) := by
  classical
  set V := G.optValue σ bd lows highs R with hV
  -- an optimal action at every draw with a menu, on the menu
  have hex : ∀ e y, ∃ d : FinDist K S.A, (G.menuAt e y = [] → d = FinDist.zero) ∧
      (∀ a l, G.menuAt e y = a :: l → ∃ b ∈ a :: l, d = FinDist.pure b ∧
        ∀ x, (G.pre x).Charges (e, y) →
        (highs (S.owner e) = true ∨ lows (S.owner e) = true) →
        R x e y b V = (G.optStaged σ bd lows highs R).act x e y fun a => R x e y a V) := by
    intro e y
    cases hm' : G.menuAt e y with
    | nil => exact ⟨FinDist.zero, fun _ => rfl, fun a l h => by simp at h⟩
    | cons a l =>
      by_cases hx : ∃ x, (G.pre x).Charges (e, y)
      · obtain ⟨x, hx⟩ := hx
        cases hh : highs (S.owner e)
        · obtain ⟨b, hb, hbq⟩ := foldl_op_attained min min_choice (fun a => R x e y a V) l a
          refine ⟨FinDist.pure b, fun h => by simp at h, fun a' l' h => ?_⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          refine ⟨b, hb, rfl, fun x' hx' ho => ?_⟩
          obtain rfl := hone x x' _ hx hx'
          have hl : lows (S.owner e) = true := by simpa using ho
          rw [EventGameForm.optStaged_act_low _ _ _ _ _ _ _ _ hh hl hm']
          exact hbq
        · obtain ⟨b, hb, hbq⟩ := foldl_op_attained max max_choice (fun a => R x e y a V) l a
          refine ⟨FinDist.pure b, fun h => by simp at h, fun a' l' h => ?_⟩
          obtain ⟨rfl, rfl⟩ := List.cons.inj h
          refine ⟨b, hb, rfl, fun x' hx' _ => ?_⟩
          obtain rfl := hone x x' _ hx hx'
          rw [EventGameForm.optStaged_act_high _ _ _ _ _ _ _ _ hh hm']
          exact hbq
      · refine ⟨FinDist.pure a, fun h => by simp at h, fun a' l' h => ?_⟩
        obtain ⟨rfl, rfl⟩ := List.cons.inj h
        exact ⟨a, by simp, rfl, fun x hx' => absurd ⟨x, hx'⟩ hx⟩
  choose ρ hρ using hex
  -- the policy at a draw, by the role of its owner
  have hu : ∀ (α β : StatePolicy S X K) (e : S.E) (y : X),
      ((σ.updateGroup lows α).updateGroup highs β) e y
        = if highs (S.owner e) then β e y else if lows (S.owner e) then α e y else σ e y := by
    intro α β e y
    simp only [StatePolicy.updateGroup]
    split_ifs <;> rfl
  have hρ' : ∀ x p, (G.pre x).Charges p →
      (highs (S.owner p.1) = true ∨ lows (S.owner p.1) = true) →
      (ρ p.1 p.2).expect (fun a => R x p.1 p.2 a V)
        = (G.optStaged σ bd lows highs R).act x p.1 p.2 fun a => R x p.1 p.2 a V := by
    intro x p hp ho
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (hG.menu_ok x p hp).1
    obtain ⟨b, -, h, h'⟩ := (hρ p.1 p.2).2 a l hal
    rw [h, FinDist.expect_pure]
    exact h' x hp ho
  refine ⟨ρ, fun e y hne => ?_, ⟨fun e y b hb => ?_, fun x p hp hne => ?_⟩, fun τ hτ => ?_,
    fun τ hτ => ?_⟩
  · obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨b, -, h, -⟩ := (hρ e y).2 a l hal
    exact ⟨b, h⟩
  · have hb' : highs (S.owner e) = true ∨ lows (S.owner e) = true → (ρ e y).Charges b →
        b ∈ G.menuAt e y := fun _ hb => by
      rcases hal : G.menuAt e y with _ | ⟨a, l⟩
      · rw [(hρ e y).1 hal] at hb
        obtain ⟨w, hw, -⟩ := hb
        simp [FinDist.zero] at hw
      · obtain ⟨c, hc, h, -⟩ := (hρ e y).2 a l hal
        rw [h] at hb
        exact FinDist.Charges.of_pure hb ▸ hc
    rw [hu] at hb
    split_ifs at hb with h1 h2
    exacts [hb' (Or.inl h1) hb, hb' (Or.inr h2) hb, hσ.onMenu e y b hb]
  · obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨b, -, h, -⟩ := (hρ p.1 p.2).2 a l hal
    rw [hu, h]
    split_ifs
    exacts [FinDist.isProb_pure _, FinDist.isProb_pure _, hσ.prob x p hp hne]
  · refine optValue_policy_rel bd lows highs hG hσ.onMenu hm hR hτ (· ≤ ·) (Or.inl rfl)
      fun x p hp => ?_
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (hG.menu_ok x p hp).1
    cases hh : highs (S.owner p.1)
    · refine le_of_eq ?_
      cases hl : lows (S.owner p.1)
      · rw [hu, EventGameForm.optStaged_act_fixed _ _ _ _ _ _ _ _ _ hh hl]
        simp only [hh, hl, Bool.false_eq_true, ↓reduceIte]
      · rw [hu, ← hρ' x p hp (Or.inr hl)]
        simp only [hh, hl, Bool.false_eq_true, ↓reduceIte]
        rfl
    · rw [EventGameForm.optStaged_act_high _ _ _ _ _ _ _ _ hh hal]
      exact (expect_between (hτ.prob x p hp (by simp [hal]))
        (fun b hb => hal ▸ hτ.onMenu _ _ b hb) _).2
  · refine optValue_policy_rel bd lows highs hG hσ.onMenu hm hR hτ (fun a b => b ≤ a) (Or.inr rfl)
      fun x p hp => ?_
    obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (hG.menu_ok x p hp).1
    cases hh : highs (S.owner p.1)
    · cases hl : lows (S.owner p.1)
      · refine le_of_eq (Eq.symm ?_)
        rw [hu, EventGameForm.optStaged_act_fixed _ _ _ _ _ _ _ _ _ hh hl]
        simp only [hh, hl, Bool.false_eq_true, ↓reduceIte]
      · rw [EventGameForm.optStaged_act_low _ _ _ _ _ _ _ _ hh hl hal]
        exact (expect_between (hτ.prob x p hp (by simp [hal]))
          (fun b hb => hal ▸ hτ.onMenu _ _ b hb) _).1
    · refine le_of_eq (Eq.symm ?_)
      rw [hu, ← hρ' x p hp (Or.inl hh)]
      simp only [hh, ↓reduceIte]
      rfl

/-- **without the hypothesis on the draws the state-wise minimum is still a lower bound**: no policy
of the minimisers gives less.

* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: `K` is a semiring; `K` is
  linearly ordered; sums and products in `K` respect the order; the laws of waits of `D`
* `S`, `X`, `K`, `D`, `G`, `bd`, `lows`, `R`, `hG`, `hm`, `hR`: as in `optValue_policy_rel`
* `σ`, `hσ`: the policy of all other movers, which charges menu actions only
* `τ`, `hτ`: a policy of the minimisers, with which `σ` is a policy at the draws of `G`
* `x`: the state

The result is `optValue σ bd lows none R x ≤ optValue (σ with τ for lows) bd none none R x`. -/
theorem optValue_le_policy (hG : G.WF) (hσ : σ.OnMenu G) (hm : G.ReadsLE R R)
    (hR : G.StepsReadBelow R) (τ : StatePolicy S X K)
    (hτ : (σ.updateGroup lows τ).IsPolicyAtDraws G) (x : X) :
    G.optValue σ bd lows (fun _ => false) R x
      ≤ G.optValue (σ.updateGroup lows τ) bd (fun _ => false) (fun _ => false) R x := by
  refine optValue_policy_rel bd lows (fun _ => false) hG hσ hm hR hτ (fun a b => b ≤ a)
    (Or.inr rfl) (fun x p hp => ?_) x
  obtain ⟨a, l, hal⟩ := List.exists_cons_of_ne_nil (hG.menu_ok x p hp).1
  cases hl : lows (S.owner p.1)
  · refine le_of_eq (Eq.symm ?_)
    rw [EventGameForm.optStaged_act_fixed _ _ _ _ _ _ _ _ _ rfl hl]
    simp only [StatePolicy.updateGroup, hl, Bool.false_eq_true, ↓reduceIte]
  · rw [EventGameForm.optStaged_act_low _ _ _ _ _ _ _ _ rfl hl hal]
    exact (expect_between (hτ.prob x p hp (by simp [hal]))
      (fun b hb => hal ▸ hτ.onMenu _ _ b hb) _).1

/-- **the state-wise minimum is the least value over the policies of the minimisers**, where every
draw is made from one state.

* `[Semiring K]`, `[LinearOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: `K` is a semiring; `K` is
  linearly ordered; sums and products in `K` respect the order; the laws of waits of `D`
* `S`, `X`, `K`, `D`, `G`, `bd`, `lows`, `R`, `hG`, `hone`, `σ`, `hσ`, `hm`, `hR`: as in
  `optValue_saddle`, without maximisers
* `x`: the state

The result is that `optValue σ bd lows none R x` is the least element of the set of the values
under `σ` with a policy `τ` for the minimisers, `τ` over all that give a policy at the draws. -/
theorem isLeast_optValue (hG : G.WF) (hone : G.OneSource) (hσ : σ.IsPolicyAtDraws G)
    (hm : G.ReadsLE R R) (hR : G.StepsReadBelow R) (x : X) :
    IsLeast {c : K | ∃ τ : StatePolicy S X K, (σ.updateGroup lows τ).IsPolicyAtDraws G
        ∧ c = G.optValue (σ.updateGroup lows τ) bd (fun _ => false) (fun _ => false) R x}
      (G.optValue σ bd lows (fun _ => false) R x) := by
  obtain ⟨ρ, -, h1, h2, -⟩ := optValue_saddle bd lows (fun _ => false) hG hone hσ hm hR
  have he : (σ.updateGroup lows ρ).updateGroup (fun _ => false) ρ = σ.updateGroup lows ρ := by
    funext e
    simp only [StatePolicy.updateGroup, Bool.false_eq_true, ↓reduceIte]
  have h3 := h2 ρ h1 x
  rw [he] at h1 h3
  refine ⟨⟨ρ, h1, le_antisymm (optValue_le_policy bd lows hG hσ.onMenu hm hR ρ h1 x) h3⟩, ?_⟩
  rintro _ ⟨τ, hτ, rfl⟩
  exact optValue_le_policy bd lows hG hσ.onMenu hm hR τ hτ x

end Saddle

end SafeAgents
