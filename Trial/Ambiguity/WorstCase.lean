import SafeAgents.Power.Axioms.ParPathLaw
import Trial.Groups.Pooling

/-!
# Ambiguity: the worst case is computed state by state (trial; plan task 4.6)

Some movers, for example the ambiguity agent, choose among probability distributions without any
probabilities over them.  A **resolution** is what they choose.  For a quantity that is linear in
the path law, with the policies of all other movers fixed, this file compares the least value over
all resolutions with the backward recursion that takes a minimum at each of their moves.

* `worstValue`: the recursion with the minimum over the menu at the moves of the movers in `who`.
* `histValue`: the value under a policy that may depend on the whole history.
* `expect_pathTotal`: the value under a state policy is the mean, under its path law, of a total of
  the history; this is the sense in which the quantity is linear in the path law.
* `isLeast_worstValue_hist`: **the recursion gives the least value over all resolutions that may
  depend on the history**, at every start state.
* `exists_worst_resolution`, `isLeast_worstValue`: **one resolution that is a sure choice at every
  state attains the least value at all states at once**, if the contribution and the factor of a
  move of these movers do not depend on the state from which its draw came.  So resolutions that
  depend on the history do no better.
* `exists_worst_profile`: if these movers observe the state (`AmbiguityObservesState`), this
  resolution is a policy of theirs in the sense of the model, a part of a profile.

What fails if the quantity depends on the history is shown in `Trial/Resp/UnfoldPerState.lean`
(`not_PerDrawAttains`).  The greatest value: apply the theorems to the negated contributions.

**Status**: definitions and theorems for review (plan rule 37); note: `notes/ambiguity.md`.  No
`sorry`.
-/

namespace SafeAgents.Ambiguity

variable {S : GameSig} {X K D : Type}

/-! ### The minimum over a menu -/

/-- the least value over a list that is not empty, by the fold of the library
(`EventGameForm.Staged.withChoice`), is attained and is a lower bound.

* `K`: the values
* `A`: the elements of the list
* `[LinearOrder K]`: the order of the values
* `q`: the function of the elements
* `l`: the rest of the list
* `a`: the first element

The result: the fold is at most every value on the list `a :: l`, and it is one of them. -/
theorem foldl_min_spec {K A : Type} [LinearOrder K] (q : A → K) (l : List A) (a : A) :
    (∀ b ∈ a :: l, l.foldl (fun acc b => min acc (q b)) (q a) ≤ q b) ∧
      ∃ b ∈ a :: l, l.foldl (fun acc b => min acc (q b)) (q a) = q b := by
  -- the statement for a general start value `m`
  have key : ∀ (l : List A) (m : K),
      l.foldl (fun acc b => min acc (q b)) m ≤ m ∧
        (∀ b ∈ l, l.foldl (fun acc b => min acc (q b)) m ≤ q b) ∧
          (l.foldl (fun acc b => min acc (q b)) m = m ∨
            ∃ b ∈ l, l.foldl (fun acc b => min acc (q b)) m = q b) := by
    intro l
    induction l with
    | nil => exact fun m => ⟨le_rfl, by simp, .inl rfl⟩
    | cons c l ih =>
      intro m
      obtain ⟨h1, h2, h3⟩ := ih (min m (q c))
      simp only [List.foldl_cons]
      refine ⟨h1.trans (min_le_left _ _), fun b hb => ?_, ?_⟩
      · rcases List.mem_cons.1 hb with rfl | hb
        · exact h1.trans (min_le_right _ _)
        · exact h2 b hb
      · rcases h3 with h3 | ⟨b, hb, h3⟩
        · rcases min_choice m (q c) with h4 | h4
          · exact .inl (h3.trans h4)
          · exact .inr ⟨c, List.mem_cons_self, h3.trans h4⟩
        · exact .inr ⟨b, List.mem_cons_of_mem _ hb, h3⟩
  obtain ⟨h1, h2, h3⟩ := key l (q a)
  refine ⟨fun b hb => ?_, ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · exact h2 b hb
  · rcases h3 with h3 | ⟨b, hb, h3⟩
    · exact ⟨a, List.mem_cons_self, h3⟩
    · exact ⟨b, List.mem_cons_of_mem _ hb, h3⟩

/-- **The minimum over a menu**, by the fold of the library.

* `K`: the values
* `A`: the actions
* `[LinearOrder K]`: the order of the values
* `q`: the values of the actions
* `d`: the value at an empty menu

Applied to the menu (the unnamed argument), the result is the least value on it. -/
def menuMin {K A : Type} [LinearOrder K] (q : A → K) (d : K) : List A → K
  | [] => d
  | a :: l => l.foldl (fun acc b => min acc (q b)) (q a)

/-- the minimum over a menu is a lower bound of the values on the menu, and one of them.

* `K`: the values
* `A`: the actions
* `[LinearOrder K]`: the order of the values
* `q`: the values of the actions
* `d`: the value at an empty menu (not read)
* `l`: the menu
* `h`: the hypothesis that the menu is not empty

The result is the conjunction of the two statements. -/
theorem menuMin_spec {K A : Type} [LinearOrder K] (q : A → K) (d : K) {l : List A} (h : l ≠ []) :
    (∀ b ∈ l, menuMin q d l ≤ q b) ∧ ∃ b ∈ l, menuMin q d l = q b := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact foldl_min_spec q l a

/-! ### Means over weighted lists -/

section Means

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the mean under weights that are not negative is monotone.

* `K`: the scalars, an ordered field
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `A`: the points
* `d`: the weighted list
* `hd`: the hypothesis that no weight is negative
* `f`, `g`: the two functions
* `h`: the hypothesis `f a ≤ g a` at every point `a` with a non-zero weight

The result is the inequality of the means. -/
theorem expect_mono {A : Type} (d : FinDist K A) (hd : ∀ p ∈ d.entries, 0 ≤ p.2) {f g : A → K}
    (h : ∀ a, d.Charges a → f a ≤ g a) : d.expect f ≤ d.expect g := by
  unfold FinDist.expect
  refine List.sum_le_sum fun p hp => ?_
  rw [smul_eq_mul, smul_eq_mul]
  by_cases h0 : p.2 = 0
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h p.1 ⟨p.2, hp, h0⟩) (hd p hp)

/-- a constant is at most the mean under a probability of a function that is at least this constant.

* `K`: the scalars, an ordered field
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `A`: the points
* `d`: the weighted list
* `hd`: the hypothesis that `d` is a probability
* `c`: the constant
* `f`: the function
* `h`: the hypothesis `c ≤ f a` at every point `a` with a non-zero weight

The result is `c ≤ d.expect f`. -/
theorem le_expect {A : Type} {d : FinDist K A} (hd : d.IsProb) {c : K} {f : A → K}
    (h : ∀ a, d.Charges a → c ≤ f a) : c ≤ d.expect f := by
  have h1 : d.expect (fun _ => c) = c := by
    have : d.expect (fun _ => c) = d.mass * c := by
      simp only [FinDist.expect, FinDist.mass, smul_eq_mul, List.sum_map_mul_right]
    rw [this, hd.2, one_mul]
  calc c = d.expect fun _ => c := h1.symm
    _ ≤ d.expect f := expect_mono d hd.1 h

end Means

/-! ### The recursion with a minimum -/

section Values

variable [Field K]

/-- **The value of an action at a pending move**: the mean, over the landing states, of the
contribution of the move plus its factor times the value of the landing state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`: sums and products of the scalars
* `G`: the game form
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `v`: the values of the landing states
* `x`: the state from which the draw came
* `e`: the event type
* `y`: the pre-event state
* `a`: the action

The result is a scalar. -/
def actValue (G : EventGameForm S X K D) (cm κ : Move S X → K) (v : X → K) (x : X) (e : S.E)
    (y : X) (a : S.A) : K :=
  (G.land e y a).expect fun x' => cm ⟨x, e, y, a, x'⟩ + κ ⟨x, e, y, a, x'⟩ * v x'

/-- **The value under a policy that may depend on the history**: each move contributes `cm` and
passes on the value of its landing state with the factor `κ`; terminal states contribute `cont`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`: sums and products of the scalars
* `G`: the game form
* `τ`: the policy: for every history so far a state policy
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states

Applied to a bound on the number of moves, the history so far and the present state (the unnamed
arguments), the result is a scalar. -/
def histValue (G : EventGameForm S X K D) (τ : List (Move S X) → StatePolicy S X K)
    (cm κ : Move S X → K) (cont : X → K) : ℕ → List (Move S X) → X → K
  | 0, _, _ => 0
  | n + 1, h, x => (if G.isTerminal x then cont x else 0) + (G.pre x).expect fun p =>
      (τ h p.1 p.2).expect fun a => (G.land p.1 p.2 a).expect fun x' =>
        cm ⟨x, p.1, p.2, a, x'⟩ + κ ⟨x, p.1, p.2, a, x'⟩ *
          histValue G τ cm κ cont n (h ++ [⟨x, p.1, p.2, a, x'⟩]) x'

variable [LinearOrder K]

/-- **The worst case, computed state by state**: the backward recursion of a linear quantity with
the minimum over the menu at the moves of the movers in `who`, and the mean under `σ` at all other
moves.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `who`: the movers over whose choices the minimum is taken, for example the ambiguity agent
* `σ`: the state policy of the other movers (its part at the moves of `who` is not used)
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states

The result is a function of the state. -/
def worstValue (G : EventGameForm S X K D) (who : S.M → Bool) (σ : StatePolicy S X K)
    (cm κ : Move S X → K) (cont : X → K) : X → K :=
  ((EventGameForm.Staged.linear G σ cm κ cont).withChoice who min).value 0

/-- the defining equation of the worst case.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `hG`: the hypothesis that every move lowers the rank
* `who`: the movers over whose choices the minimum is taken
* `σ`: the state policy of the other movers
* `hσ`: the hypothesis that it takes actions of the menu only
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `x`: the state

The result is the equation at `x`. -/
theorem worstValue_eq {G : EventGameForm S X K D} (hG : G.RankLaw) (who : S.M → Bool)
    {σ : StatePolicy S X K} (hσ : σ.OnMenu G) (cm κ : Move S X → K) (cont : X → K) (x : X) :
    worstValue G who σ cm κ cont x = (if G.isTerminal x then cont x else 0) +
      (G.pre x).expect fun p => if who (S.owner p.1) then
        menuMin (actValue G cm κ (worstValue G who σ cm κ cont) x p.1 p.2)
          ((σ p.1 p.2).expect (actValue G cm κ (worstValue G who σ cm κ cont) x p.1 p.2))
            (G.menuAt p.1 p.2)
      else (σ p.1 p.2).expect (actValue G cm κ (worstValue G who σ cm κ cont) x p.1 p.2) := by
  refine (EventGameForm.Staged.value_eq hG (EventGameForm.Staged.withChoice_local
    (EventGameForm.Staged.linear_local G σ hσ cm κ cont) who min) 0 x).trans ?_
  show (if G.isTerminal x then cont x else 0) + (G.pre x).expect _ = _
  congr 2
  funext p
  have hm : ∀ (l : List S.A) (d : K) (q : S.A → K), (match l with
      | [] => d
      | a :: l => l.foldl (fun acc b => min acc (q b)) (q a)) = menuMin q d l :=
    fun l d q => by cases l <;> rfl
  by_cases hw : who (S.owner p.1) = true
  · rw [ite_eq_left hw]
    exact (ite_eq_left hw).trans (hm _ _ _)
  · rw [ite_eq_right hw]
    exact ite_eq_right hw

end Values

/-! ### The recursion gives the least value -/

section Theorems

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
  {G : EventGameForm S X K D} {who : S.M → Bool} {σ : StatePolicy S X K} {cm κ : Move S X → K}
  {cont : X → K}

/-- **No resolution goes below the recursion**, whether it depends on the history or not.

* `n`: the fuel
* `x`: the state
* `h`: an element of `List (Move S X)`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `G`: the game form
* `who`: the movers over whose choices the minimum is taken
* `σ`: the state policy of the other movers
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `σ` is a policy at the draws
* `hκ`: the hypothesis that no factor is negative
* `τ`: the policy that may depend on the history
* `hτ`: the hypothesis that it is a policy at the draws after every history
* `hoff`: the hypothesis that the movers outside `who` follow `σ` after every history

For a bound `n` above the rank of the state `x` and a history `h` (the unnamed arguments), the
result is that the worst case at `x` is at most the value under `τ`. -/
theorem worstValue_le_histValue (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hκ : ∀ m, 0 ≤ κ m)
    {τ : List (Move S X) → StatePolicy S X K} (hτ : ∀ h, (τ h).IsPolicyAtDraws G)
    (hoff : ∀ h e, who (S.owner e) = false → τ h e = σ e) :
    ∀ (n : ℕ) (x : X) (h : List (Move S X)), G.rank x < n →
      worstValue G who σ cm κ cont x ≤ histValue G τ cm κ cont n h x
  | 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, x, h, hn => by
    rw [worstValue_eq hG.rank_lt who hσ.onMenu]
    unfold histValue
    refine add_le_add le_rfl (expect_mono _ (hG.pre_nonneg x) fun p hp => ?_)
    have hne := (hG.menu_ok x p hp).1
    -- every action's value in the recursion is at most its value under `τ`
    have hact : ∀ a ∈ G.menuAt p.1 p.2,
        actValue G cm κ (worstValue G who σ cm κ cont) x p.1 p.2 a ≤
          (G.land p.1 p.2 a).expect fun x' => cm ⟨x, p.1, p.2, a, x'⟩ + κ ⟨x, p.1, p.2, a, x'⟩ *
            histValue G τ cm κ cont n (h ++ [⟨x, p.1, p.2, a, x'⟩]) x' := by
      intro a ha
      refine expect_mono _ (hG.land_prob x p hp a ha).1 fun x' hx' => add_le_add le_rfl ?_
      refine mul_le_mul_of_nonneg_left (worstValue_le_histValue hG hσ hκ hτ hoff n x' _ ?_) (hκ _)
      have := hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha, hx'⟩
      exact lt_of_lt_of_le this (Nat.lt_succ_iff.1 hn)
    by_cases hw : who (S.owner p.1) = true
    · rw [ite_eq_left hw]
      refine le_expect ((hτ h).prob x p hp hne) fun a ha => ?_
      have hm := (hτ h).onMenu p.1 p.2 a ha
      exact ((menuMin_spec _ _ hne).1 a hm).trans (hact a hm)
    · rw [ite_eq_right hw, hoff h p.1 ((Bool.not_eq_true _).mp hw)]
      exact expect_mono _ (hσ.prob x p hp hne).1 fun a ha => hact a (hσ.onMenu p.1 p.2 a ha)

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- the backward equation of the value under a state policy, in the notation of this file.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`: sums and products of the scalars
* `G`: the game form
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hG`: the hypothesis that every move lowers the rank
* `σ'`: the state policy
* `hσ'`: the hypothesis that it takes actions of the menu only
* `x`: the state

The result is the equation at `x`. -/
theorem linValue_step (hG : G.RankLaw) {σ' : StatePolicy S X K} (hσ' : σ'.OnMenu G) (x : X) :
    G.linValue (fun _ => 1) σ' cm κ cont x = (if G.isTerminal x then cont x else 0) +
      (G.pre x).expect fun p => (σ' p.1 p.2).expect
        (actValue G cm κ (G.linValue (fun _ => 1) σ' cm κ cont) x p.1 p.2) := by
  rw [← EventGameForm.Staged.linear_value, EventGameForm.Staged.value_eq hG
    (EventGameForm.Staged.linear_local G σ' hσ' _ _ cont)]
  simp only [EventGameForm.Staged.step, EventGameForm.Staged.linear, one_mul, smul_eq_mul]
  rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D] in
/-- the value under a state policy is the value under the policy that ignores the history.

* `n`: the fuel
* `x`: the state
* `h`: an element of `List (Move S X)`
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`: sums and products of the scalars
* `G`: the game form
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hG`: the hypothesis that every move lowers the rank
* `σ'`: the state policy
* `hσ'`: the hypothesis that it takes actions of the menu only

For a bound `n` above the rank of the state `x` and a history `h` (the unnamed arguments), the
result is the equation of the two values. -/
theorem histValue_const (hG : G.RankLaw) {σ' : StatePolicy S X K} (hσ' : σ'.OnMenu G) :
    ∀ (n : ℕ) (x : X) (h : List (Move S X)), G.rank x < n →
      histValue G (fun _ => σ') cm κ cont n h x = G.linValue (fun _ => 1) σ' cm κ cont x
  | 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, x, h, hn => by
    rw [linValue_step hG hσ']
    unfold histValue
    congr 1
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => FinDist.expect_congr _ _ _ fun a ha ha0 =>
      FinDist.expect_congr _ _ _ fun x' hx' hx0 => ?_
    have hr := hG ⟨x, p.1.1, p.1.2, a.1, x'.1⟩
      ⟨⟨p.2, hp, hp0⟩, hσ' _ _ _ ⟨a.2, ha, ha0⟩, ⟨x'.2, hx', hx0⟩⟩
    rw [histValue_const hG hσ' n x'.1 _ (lt_of_lt_of_le hr (Nat.lt_succ_iff.1 hn))]

/-- **The total of a history**: each move contributes `cm` and multiplies what comes after it by
`κ`; if the history ends at a terminal state, this state contributes `cont`.  In a formula: for the
history `m₁, m₂, …` the total is `cm m₁ + κ m₁ (cm m₂ + κ m₂ (…))`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`: sums and products of the scalars
* `G`: the game form
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states

Applied to the start state and the history (the unnamed arguments), the result is a scalar. -/
def pathTotal {S : GameSig} {X K D : Type} [Field K] (G : EventGameForm S X K D)
    (cm κ : Move S X → K) (cont : X → K) : X → List (Move S X) → K
  | x, [] => if G.isTerminal x then cont x else 0
  | _, m :: h => cm m + κ m * pathTotal G cm κ cont m.dst h

/-- **The value is the mean total of the histories**, so it is linear in the path law.

* `n`: the fuel
* `x`: the state
* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `G`: the game form
* `σ`: the state policy
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `σ` is a policy at the draws

For a fuel `n` of at least the rank of the state `x` (the unnamed arguments), the result is the
equation of the mean total under the path law with the value of the library. -/
theorem expect_pathTotal (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) :
    ∀ (n : ℕ) (x : X), G.rank x ≤ n → (G.pathLaw σ n x).expect (pathTotal G cm κ cont x) =
      G.linValue (fun _ => 1) σ cm κ cont x := by
  have hterm : ∀ x, G.isTerminal x = true → G.linValue (fun _ => 1) σ cm κ cont x = cont x := by
    intro x hx
    rw [G.linValue_eq hG.rank_lt _ σ hσ.onMenu, ite_eq_left hx]
    have : (G.pre x).entries = [] := by simpa [EventGameForm.isTerminal] using hx
    simp [EventGameForm.moveLawAt, EventGameForm.moveLaw, FinDist.expect, FinDist.bind,
      FinDist.reweight, this]
  intro n
  induction n with
  | zero =>
    intro x hx
    -- a state of rank 0 is terminal
    have ht : G.isTerminal x = true := by
      by_contra hnt
      have hmass := (hG.pre_mass x).resolve_left hnt
      obtain ⟨p, hp⟩ := parSG_exists_charges hmass
      obtain ⟨a, x', hm⟩ := parSG_move_of_draw G hG hσ hp
      obtain ⟨h1, h2, -⟩ := G.moveLaw_charges hσ.onMenu hm
      have := hG.rank_lt _ h2
      rw [h1] at this
      omega
    rw [hterm x ht]
    simp only [EventGameForm.pathLaw, FinDist.expect_pure, pathTotal, ht, ↓reduceIte]
  | succ n ih =>
    intro x hx
    by_cases ht : G.isTerminal x = true
    · rw [hterm x ht]
      simp only [EventGameForm.pathLaw, ht, ↓reduceIte, FinDist.expect_pure, pathTotal]
    · rw [G.linValue_eq hG.rank_lt _ σ hσ.onMenu, ite_eq_right ht, zero_add]
      simp only [EventGameForm.pathLaw, (Bool.not_eq_true _).mp ht, Bool.false_eq_true, ↓reduceIte,
        FinDist.expect_bind, FinDist.expect_map, EventGameForm.moveLawAt, FinDist.expect_reweight,
        smul_eq_mul]
      refine FinDist.expect_congr _ _ _ fun m hm hm0 => ?_
      obtain ⟨h1, h2, -⟩ := G.moveLaw_charges hσ.onMenu ⟨m.2, hm, hm0⟩
      have hr := hG.rank_lt _ h2
      rw [h1] at hr
      rw [← ih m.1.dst (Nat.lt_succ_iff.1 (lt_of_lt_of_le hr hx))]
      have hP := (G.pathLaw_isProb hG σ hσ n m.1.dst).2
      have h3 : (G.pathLaw σ n m.1.dst).expect (fun _ => cm m.1) = cm m.1 := by
        simp only [FinDist.expect, smul_eq_mul, List.sum_map_mul_right, FinDist.mass] at hP ⊢
        rw [hP, one_mul]
      have h4 : (G.pathLaw σ n m.1.dst).expect
          (fun h => κ m.1 * pathTotal G cm κ cont m.1.dst h) =
            κ m.1 * (G.pathLaw σ n m.1.dst).expect (pathTotal G cm κ cont m.1.dst) := by
        simp only [FinDist.expect, smul_eq_mul, ← List.sum_map_mul_left]
        exact congrArg _ (List.map_congr_left fun q _ => by ring)
      simp only [pathTotal]
      rw [FinDist.expect_add_fun, h3, h4, one_mul]

open Classical in
/-- **A best choice for the worst case**: an action of the menu with the least value; the first
action of the menu if there is none (at an empty menu).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `q`: the values of the actions
* `e`: the event type
* `y`: the pre-event state

The result is a law of actions, a sure choice at a menu that is not empty. -/
noncomputable def leastAction (G : EventGameForm S X K D) (q : S.A → K) (e : S.E) (y : X) :
    FinDist K S.A :=
  if h : ∃ a ∈ G.menuAt e y, ∀ b ∈ G.menuAt e y, q a ≤ q b then FinDist.pure h.choose
  else Groups.firstOf (G.menuAt e y)

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- the best choice for the worst case is a sure choice of an action with the least value.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `q`: the values of the actions
* `e`: the event type
* `y`: the pre-event state
* `h`: the hypothesis that the menu is not empty

The result: `leastAction G q e y` is the point mass at an action of the menu whose value is at most
every other value on the menu. -/
theorem leastAction_spec (q : S.A → K) {e : S.E} {y : X} (h : G.menuAt e y ≠ []) :
    ∃ a ∈ G.menuAt e y, leastAction G q e y = FinDist.pure a ∧ ∀ b ∈ G.menuAt e y, q a ≤ q b := by
  classical
  obtain ⟨h1, b, hb, h2⟩ := menuMin_spec q 0 h
  have hex : ∃ a ∈ G.menuAt e y, ∀ b ∈ G.menuAt e y, q a ≤ q b :=
    ⟨b, hb, fun c hc => h2 ▸ h1 c hc⟩
  exact ⟨hex.choose, hex.choose_spec.1, dite_eq_left hex, hex.choose_spec.2⟩

omit [IsStrictOrderedRing K] [WaitWF D] in
/-- at a menu that is not empty the minimum over the menu is the value of the best choice.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`: the scalars, a field with a linear order
* `G`: the game form
* `q`: the values of the actions
* `d`: the value at an empty menu (not read)
* `e`: the event type
* `y`: the pre-event state
* `h`: the hypothesis that the menu is not empty

The result is the equation. -/
theorem menuMin_eq_expect_leastAction (q : S.A → K) (d : K) {e : S.E} {y : X}
    (h : G.menuAt e y ≠ []) :
    menuMin q d (G.menuAt e y) = (leastAction G q e y).expect q := by
  obtain ⟨a, ha, h1, h2⟩ := leastAction_spec (G := G) q h
  obtain ⟨h3, b, hb, h4⟩ := menuMin_spec q d h
  rw [h1, FinDist.expect_pure]
  exact le_antisymm (h3 a ha) (h4 ▸ h2 b hb)

/-- **The recursion gives the least value over all resolutions that may depend on the history.**

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `G`: the game form
* `who`: the movers over whose choices the minimum is taken
* `σ`: the state policy of the other movers
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `σ` is a policy at the draws
* `hκ`: the hypothesis that no factor is negative
* `x₀`: the start state

The result: `worstValue G who σ cm κ cont x₀` is the least element of the set of the values at `x₀`
under the policies that may depend on the history, that are policies at the draws after every
history, and in which the movers outside `who` follow `σ`. -/
theorem isLeast_worstValue_hist (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hκ : ∀ m, 0 ≤ κ m)
    (x₀ : X) :
    IsLeast {v | ∃ τ : List (Move S X) → StatePolicy S X K, (∀ h, (τ h).IsPolicyAtDraws G) ∧
        (∀ h e, who (S.owner e) = false → τ h e = σ e) ∧
          v = histValue G τ cm κ cont (G.rank x₀ + 1) [] x₀}
      (worstValue G who σ cm κ cont x₀) := by
  constructor
  · -- the resolution that takes a best choice at the state reached by the history
    obtain ⟨τ, hτdef⟩ : ∃ τ : List (Move S X) → StatePolicy S X K, τ = fun h e y =>
        if who (S.owner e) then
          leastAction G (actValue G cm κ (worstValue G who σ cm κ cont)
            (EventGameForm.endState x₀ h) e y) e y
        else σ e y := ⟨_, rfl⟩
    have hoff : ∀ h e, who (S.owner e) = false → τ h e = σ e := by
      intro h e he
      funext y
      simp only [hτdef, he, Bool.false_eq_true, ↓reduceIte]
    refine ⟨τ, fun h => ⟨fun e y a ha => ?_, fun x p hp hne => ?_⟩, hoff, ?_⟩
    · by_cases he : who (S.owner e) = true
      · simp only [hτdef, he, ↓reduceIte] at ha
        by_cases hne : G.menuAt e y = []
        · unfold leastAction at ha
          rw [dite_eq_right (by simp [hne])] at ha
          exact Groups.mem_of_firstOf_charges ha
        · obtain ⟨b, hb, h1, -⟩ := leastAction_spec (G := G) (actValue G cm κ
            (worstValue G who σ cm κ cont) (EventGameForm.endState x₀ h) e y) hne
          rw [h1] at ha
          rw [FinDist.Charges.of_pure ha]
          exact hb
      · rw [hoff h e ((Bool.not_eq_true _).mp he)] at ha
        exact hσ.onMenu e y a ha
    · by_cases he : who (S.owner p.1) = true
      · simp only [hτdef, he, ↓reduceIte]
        obtain ⟨b, -, h1, -⟩ := leastAction_spec (G := G) (actValue G cm κ
          (worstValue G who σ cm κ cont) (EventGameForm.endState x₀ h) p.1 p.2) hne
        rw [h1]
        exact FinDist.isProb_pure _
      · rw [hoff h p.1 ((Bool.not_eq_true _).mp he)]
        exact hσ.prob x p hp hne
    · -- the value under this resolution is that of the recursion, along every history
      have key : ∀ (n : ℕ) (x : X) (h : List (Move S X)), G.rank x < n →
          EventGameForm.endState x₀ h = x →
            worstValue G who σ cm κ cont x = histValue G τ cm κ cont n h x := by
        intro n
        induction n with
        | zero => exact fun _ _ hn => absurd hn (Nat.not_lt_zero _)
        | succ n ih =>
          intro x h hn hx
          rw [worstValue_eq hG.rank_lt who hσ.onMenu]
          unfold histValue
          congr 1
          refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
          have hp' : (G.pre x).Charges p.1 := ⟨p.2, hp, hp0⟩
          have hne := (hG.menu_ok x p.1 hp').1
          have hact : ∀ a ∈ G.menuAt p.1.1 p.1.2,
              actValue G cm κ (worstValue G who σ cm κ cont) x p.1.1 p.1.2 a =
                (G.land p.1.1 p.1.2 a).expect fun x' => cm ⟨x, p.1.1, p.1.2, a, x'⟩ +
                  κ ⟨x, p.1.1, p.1.2, a, x'⟩ *
                    histValue G τ cm κ cont n (h ++ [⟨x, p.1.1, p.1.2, a, x'⟩]) x' := by
            intro a ha
            refine FinDist.expect_congr _ _ _ fun x' hx' hx0 => ?_
            have hr := hG.rank_lt ⟨x, p.1.1, p.1.2, a, x'.1⟩ ⟨hp', ha, ⟨x'.2, hx', hx0⟩⟩
            rw [ih x'.1 (h ++ [⟨x, p.1.1, p.1.2, a, x'.1⟩])
              (lt_of_lt_of_le hr (Nat.lt_succ_iff.1 hn)) (by simp [EventGameForm.endState])]
          by_cases hw : who (S.owner p.1.1) = true
          · rw [ite_eq_left hw, menuMin_eq_expect_leastAction _ _ hne]
            have hτ1 : τ h p.1.1 p.1.2 = leastAction G (actValue G cm κ
                (worstValue G who σ cm κ cont) x p.1.1 p.1.2) p.1.1 p.1.2 := by
              simp only [hτdef, hw, ↓reduceIte, hx]
            rw [hτ1]
            obtain ⟨b, hb, h1, -⟩ := leastAction_spec (G := G) (actValue G cm κ
              (worstValue G who σ cm κ cont) x p.1.1 p.1.2) hne
            rw [h1, FinDist.expect_pure, FinDist.expect_pure]
            exact hact b hb
          · rw [ite_eq_right hw, hoff h p.1.1 ((Bool.not_eq_true _).mp hw)]
            exact FinDist.expect_congr _ _ _ fun a ha ha0 =>
              hact a.1 (hσ.onMenu _ _ _ ⟨a.2, ha, ha0⟩)
      exact key _ x₀ [] (Nat.lt_succ_self _) rfl
  · rintro v ⟨τ, h1, h2, rfl⟩
    exact worstValue_le_histValue hG hσ hκ h1 h2 _ _ _ (Nat.lt_succ_self _)

/-- **One resolution attains the worst case at all states at once.**  If the contribution and the
factor of a move of the movers in `who` do not depend on the state from which its draw came, there
is a state policy in which these movers make a sure choice at every pre-event state, the others
follow `σ`, and whose value is the worst case at every state.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `G`: the game form
* `who`: the movers over whose choices the minimum is taken
* `σ`: the state policy of the other movers
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `σ` is a policy at the draws
* `hsrc`: the hypothesis that, if one draw `(e, y)` of a mover in `who` can come from two states
  `x₁` and `x₂`, the move has the same contribution and the same factor from both

The result: such a state policy `σ'`. -/
theorem exists_worst_resolution (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hsrc : ∀ e, who (S.owner e) = true → ∀ x₁ x₂ y, (G.pre x₁).Charges (e, y) →
      (G.pre x₂).Charges (e, y) → ∀ a x', cm ⟨x₁, e, y, a, x'⟩ = cm ⟨x₂, e, y, a, x'⟩ ∧
        κ ⟨x₁, e, y, a, x'⟩ = κ ⟨x₂, e, y, a, x'⟩) :
    ∃ σ' : StatePolicy S X K, σ'.IsPolicyAtDraws G ∧
      (∀ e, who (S.owner e) = false → σ' e = σ e) ∧
        (∀ e y, who (S.owner e) = true → G.menuAt e y ≠ [] →
          ∃ a ∈ G.menuAt e y, σ' e y = FinDist.pure a) ∧
            ∀ x, G.linValue (fun _ => 1) σ' cm κ cont x = worstValue G who σ cm κ cont x := by
  classical
  -- a state from which the draw `(e, y)` comes, if there is one
  obtain ⟨src, hsrc'⟩ : ∃ src : S.E → X → X, ∀ e y x, (G.pre x).Charges (e, y) →
      (G.pre (src e y)).Charges (e, y) :=
    ⟨fun e y => if h : ∃ x, (G.pre x).Charges (e, y) then h.choose else y, fun e y x hx => by
      have h : ∃ x, (G.pre x).Charges (e, y) := ⟨x, hx⟩
      simp only [dite_eq_left h]
      exact h.choose_spec⟩
  obtain ⟨σ', hσ'def⟩ : ∃ σ' : StatePolicy S X K, σ' = fun e y =>
      if who (S.owner e) then
        leastAction G (actValue G cm κ (worstValue G who σ cm κ cont) (src e y) e y) e y
      else σ e y := ⟨_, rfl⟩
  have hoff : ∀ e, who (S.owner e) = false → σ' e = σ e := by
    intro e he
    funext y
    simp only [hσ'def, he, Bool.false_eq_true, ↓reduceIte]
  have hon : ∀ e y, who (S.owner e) = true → σ' e y =
      leastAction G (actValue G cm κ (worstValue G who σ cm κ cont) (src e y) e y) e y := by
    intro e y he
    simp only [hσ'def, he, ↓reduceIte]
  have hsure : ∀ e y, who (S.owner e) = true → G.menuAt e y ≠ [] →
      ∃ a ∈ G.menuAt e y, σ' e y = FinDist.pure a := by
    intro e y he hne
    obtain ⟨a, ha, h1, -⟩ := leastAction_spec (G := G)
      (actValue G cm κ (worstValue G who σ cm κ cont) (src e y) e y) hne
    exact ⟨a, ha, (hon e y he).trans h1⟩
  have hpol : σ'.IsPolicyAtDraws G := by
    refine ⟨fun e y a ha => ?_, fun x p hp hne => ?_⟩
    · by_cases he : who (S.owner e) = true
      · by_cases hne : G.menuAt e y = []
        · rw [hon e y he] at ha
          unfold leastAction at ha
          rw [dite_eq_right (by simp [hne])] at ha
          exact Groups.mem_of_firstOf_charges ha
        · obtain ⟨b, hb, h1⟩ := hsure e y he hne
          rw [h1] at ha
          rw [FinDist.Charges.of_pure ha]
          exact hb
      · rw [hoff e ((Bool.not_eq_true _).mp he)] at ha
        exact hσ.onMenu e y a ha
    · by_cases he : who (S.owner p.1) = true
      · obtain ⟨b, -, h1⟩ := hsure p.1 p.2 he hne
        rw [h1]
        exact FinDist.isProb_pure _
      · rw [hoff p.1 ((Bool.not_eq_true _).mp he)]
        exact hσ.prob x p hp hne
  refine ⟨σ', hpol, hoff, hsure, fun x => ?_⟩
  -- induction on the rank
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  rw [worstValue_eq hG.rank_lt who hσ.onMenu, linValue_step hG.rank_lt hpol.onMenu]
  congr 1
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  have hp' : (G.pre x).Charges p.1 := ⟨p.2, hp, hp0⟩
  have hne := (hG.menu_ok x p.1 hp').1
  have hact : ∀ a ∈ G.menuAt p.1.1 p.1.2,
      actValue G cm κ (G.linValue (fun _ => 1) σ' cm κ cont) x p.1.1 p.1.2 a =
        actValue G cm κ (worstValue G who σ cm κ cont) x p.1.1 p.1.2 a := by
    intro a ha
    refine FinDist.expect_congr _ _ _ fun x' hx' hx0 => ?_
    have hr := hG.rank_lt ⟨x, p.1.1, p.1.2, a, x'.1⟩ ⟨hp', ha, ⟨x'.2, hx', hx0⟩⟩
    rw [ih _ (hn ▸ hr) x'.1 rfl]
  by_cases hw : who (S.owner p.1.1) = true
  · have hq : actValue G cm κ (worstValue G who σ cm κ cont) (src p.1.1 p.1.2) p.1.1 p.1.2 =
        actValue G cm κ (worstValue G who σ cm κ cont) x p.1.1 p.1.2 := by
      funext a
      refine congrArg _ (funext fun x' => ?_)
      obtain ⟨h1, h2⟩ := hsrc p.1.1 hw _ _ p.1.2 (hsrc' _ _ x hp') hp' a x'
      rw [h1, h2]
    rw [ite_eq_left hw, menuMin_eq_expect_leastAction _ _ hne, hon _ _ hw, hq]
    obtain ⟨b, hb, h1, -⟩ := leastAction_spec (G := G) (actValue G cm κ
      (worstValue G who σ cm κ cont) x p.1.1 p.1.2) hne
    rw [h1, FinDist.expect_pure, FinDist.expect_pure]
    exact hact b hb
  · rw [ite_eq_right hw, hoff p.1.1 ((Bool.not_eq_true _).mp hw)]
    exact FinDist.expect_congr _ _ _ fun a ha ha0 => hact a.1 (hσ.onMenu _ _ _ ⟨a.2, ha, ha0⟩)

/-- **The recursion gives the least value over all resolutions that read the state.**  Under the
hypothesis of `exists_worst_resolution` this is the same number as the least value over the
resolutions that may depend on the history (`isLeast_worstValue_hist`).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `G`: the game form
* `who`: the movers over whose choices the minimum is taken
* `σ`: the state policy of the other movers
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `σ` is a policy at the draws
* `hκ`: the hypothesis that no factor is negative
* `hsrc`: the hypothesis that the contribution and the factor of a move of a mover in `who` do not
  depend on the state from which its draw came
* `x`: the state

The result: `worstValue G who σ cm κ cont x` is the least element of the set of the values at `x`
under the state policies that are policies at the draws and in which the movers outside `who` follow
`σ`. -/
theorem isLeast_worstValue (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (hκ : ∀ m, 0 ≤ κ m)
    (hsrc : ∀ e, who (S.owner e) = true → ∀ x₁ x₂ y, (G.pre x₁).Charges (e, y) →
      (G.pre x₂).Charges (e, y) → ∀ a x', cm ⟨x₁, e, y, a, x'⟩ = cm ⟨x₂, e, y, a, x'⟩ ∧
        κ ⟨x₁, e, y, a, x'⟩ = κ ⟨x₂, e, y, a, x'⟩) (x : X) :
    IsLeast {v | ∃ σ' : StatePolicy S X K, σ'.IsPolicyAtDraws G ∧
        (∀ e, who (S.owner e) = false → σ' e = σ e) ∧
          v = G.linValue (fun _ => 1) σ' cm κ cont x}
      (worstValue G who σ cm κ cont x) := by
  constructor
  · obtain ⟨σ', h1, h2, -, h4⟩ := exists_worst_resolution (cont := cont) hG hσ hsrc
    exact ⟨σ', h1, h2, (h4 x).symm⟩
  · rintro v ⟨σ', h1, h2, rfl⟩
    rw [← histValue_const hG.rank_lt h1.onMenu (G.rank x + 1) x [] (Nat.lt_succ_self _)]
    exact worstValue_le_histValue hG hσ hκ (fun _ => h1) (fun _ => h2) _ _ _ (Nat.lt_succ_self _)

/-- **If the movers in `who` observe the state, the worst resolution is a policy of theirs**: a part
of a profile, which reads the information states of its owner.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[WaitWF D]`: what a well-formed law of waiting times is
* `G`: the game form
* `who`: the movers over whose choices the minimum is taken
* `σ`: the state policy of the other movers
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `σ` is a policy at the draws
* `hobs`: the hypothesis that the information map of every mover in `who` tells all states apart;
  for the ambiguity agent this is `EventGameForm.AmbiguityObservesState`
* `hsrc`: the hypothesis that the contribution and the factor of a move of a mover in `who` do not
  depend on the state from which its draw came

The result: a profile `π` such that the state policy that follows `π` at the moves of `who` and `σ`
at all others is a policy at the draws and has the worst case as its value at every state. -/
theorem exists_worst_profile (hG : G.WF) (hσ : σ.IsPolicyAtDraws G)
    (hobs : ∀ i, who i = true → Function.Injective (G.info i))
    (hsrc : ∀ e, who (S.owner e) = true → ∀ x₁ x₂ y, (G.pre x₁).Charges (e, y) →
      (G.pre x₂).Charges (e, y) → ∀ a x', cm ⟨x₁, e, y, a, x'⟩ = cm ⟨x₂, e, y, a, x'⟩ ∧
        κ ⟨x₁, e, y, a, x'⟩ = κ ⟨x₂, e, y, a, x'⟩) :
    ∃ π : Profile S K, (σ.updateGroup who (G.lift π)).IsPolicyAtDraws G ∧
      ∀ x, G.linValue (fun _ => 1) (σ.updateGroup who (G.lift π)) cm κ cont x =
        worstValue G who σ cm κ cont x := by
  obtain ⟨σ', h1, h2, -, h4⟩ := exists_worst_resolution (cont := cont) hG hσ hsrc
  have hr : Groups.ReadsOwn G who σ' := fun e he y y' h => by rw [hobs _ he h]
  obtain ⟨π, hπ⟩ := (Groups.readsOwn_iff G who σ').1 hr
  have heq : σ.updateGroup who (G.lift π) = σ' := by
    funext e
    unfold StatePolicy.updateGroup
    by_cases he : who (S.owner e) = true
    · rw [ite_eq_left he, hπ e he]
    · rw [ite_eq_right he, h2 e ((Bool.not_eq_true _).mp he)]
  exact ⟨π, heq ▸ h1, fun x => heq ▸ h4 x⟩

end Theorems

end SafeAgents.Ambiguity
