import Trial.Aspiration.RuleGuarantee
import Trial.Aspiration.RulePropagates

/-!
# Trial: the value of a state policy, and pure state policies (plan task 9.2)

The first half of the proof of Lemma 1 (`Trial/Aspiration/SetValuedLemma1.lean`): from a
randomised state policy to pure ones.  `SetSpec.freeValue P contV τ x` is the linear value at `x`
when the free movers play the state policy `τ` and the others `P.σ`.

* **Expectations of vectors.**  `expect_smul_vec`, `expect_const_vec`, `expect_comm_vec`.
* **The defining equation and what it reads.**  `freeValue_eq`; `freeValue_congr` (at a state of
  rank below `n` only the laws at the pending moves of such states are read); `exists_reads` (only
  finitely many pending moves are read).
* **One law at a time.**  `setLaw` changes the law at one pending move.  `freeValue_setLaw`: the
  value is affine in the law at one pending move, because the rank law and `SourceDetermined` let
  a history pass it at most once.
* **Pure policies.**  `freeValue_mem_hull_list`, `freeValue_mem_hull_pure`: the value of a state
  policy lies in the convex hull of the values of the pure ones.
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V : Type}

/-! ### Expectations of vectors -/

section Expect

variable [Field K] [AddCommGroup V] [Module K V] {α β : Type}

/-- a constant factor leaves the expectation.

* `K`, `V`: the weights and the vector space
* `α`: the points of the weighted list
* `[Field K]`, `[AddCommGroup V]`, `[Module K V]`: the field of the weights and the vector space
* `d`: the weighted list
* `c`: the factor
* `f`: the integrand

The result is `d.expect (fun a => c • f a) = c • d.expect f`. -/
theorem expect_smul_vec (d : FinDist K α) (c : K) (f : α → V) :
    (d.expect fun a => c • f a) = c • d.expect f := by
  obtain ⟨l⟩ := d
  simp only [FinDist.expect]
  induction l with
  | nil => simp
  | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, smul_add, smul_comm c p.2]

/-- the expectation of a constant under a law of mass one.

* `K`, `V`: the weights and the vector space
* `α`: the points of the weighted list
* `[Field K]`, `[AddCommGroup V]`, `[Module K V]`: the field of the weights and the vector space
* `d`: the weighted list
* `hd`: the hypothesis that its mass is 1
* `v`: the constant

The result is `d.expect (fun _ => v) = v`. -/
theorem expect_const_vec (d : FinDist K α) (hd : d.mass = 1) (v : V) :
    (d.expect fun _ => v) = v := by
  have h : (d.expect fun _ => v) = d.mass • v := by
    obtain ⟨l⟩ := d
    simp only [FinDist.expect, FinDist.mass]
    clear hd
    induction l with
    | nil => simp
    | cons p l ih => simp only [List.map_cons, List.sum_cons, ih, add_smul]
  rw [h, hd, one_smul]

/-- two expectations commute.

* `K`, `V`: the weights and the vector space
* `α`, `β`: the points of the two weighted lists
* `[Field K]`, `[AddCommGroup V]`, `[Module K V]`: the field of the weights and the vector space
* `d`, `e`: the two weighted lists
* `f`: the integrand

The result is the equality of the two iterated expectations of `f`. -/
theorem expect_comm_vec (d : FinDist K α) (e : FinDist K β) (f : α → β → V) :
    (d.expect fun a => e.expect (f a)) = e.expect fun b => d.expect fun a => f a b := by
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [FinDist.expect]
  | cons p l ih =>
    have h1 : ∀ g : α → V, (⟨p :: l⟩ : FinDist K α).expect g
        = p.2 • g p.1 + (⟨l⟩ : FinDist K α).expect g := fun g => by simp [FinDist.expect]
    simp only [h1]
    rw [FinDist.expect_add_fun, ih, expect_smul_vec]

end Expect

/-! ### The value of a state policy of the free movers -/

namespace SetSpec

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] {G : EventGameForm S X K D}
  (P : SetSpec G V)

/-- **the value of a state policy of the free movers**: the linear value when the free movers play
`τ` and the other movers `P.σ`.  The policy reads the pending move only: it has no memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion
* `contV`: the continuation value at terminal states
* `τ`: the state policy, read at the free movers' moves

The result is the function `(P.lin (P.σ.updateGroup P.free τ) contV).value 0` of the state. -/
def freeValue (contV : X → V) (τ : StatePolicy S X K) : X → V :=
  (P.lin (P.σ.updateGroup P.free τ) contV).value 0

/-- the defining equation of the value of a state policy, with the kernels of the form.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `τ`: the state policy of the free movers
* `hτ`: the hypothesis that `τ` is on the menus of `G`
* `x`: the state

The result is the equation: the value at `x` is the continuation value (at a terminal state; `0`
elsewhere) plus the expectation, over the draws, the actions (under `τ` at a free mover's move and
`P.σ` elsewhere) and the landing states, of `cm m + κ m • value x'`. -/
theorem freeValue_eq (contV : X → V) (hG : G.RankLaw) (hσ : P.σ.OnMenu G)
    (τ : StatePolicy S X K) (hτ : τ.OnMenu G) (x : X) :
    P.freeValue contV τ x = (if G.isTerminal x then contV x else 0)
      + (G.pre x).expect fun p =>
          (if P.free (S.owner p.1) then τ p.1 p.2 else P.σ p.1 p.2).expect fun a =>
            (G.land p.1 p.2 a).expect fun x' =>
              P.cm ⟨x, p.1, p.2, a, x'⟩ + P.κ ⟨x, p.1, p.2, a, x'⟩ • P.freeValue contV τ x' := by
  have h : P.freeValue contV τ x
      = (Staged.linear G (P.σ.updateGroup P.free τ) P.cm P.κ contV).step x (P.freeValue contV τ) :=
    Staged.value_eq hG
      (Staged.linear_local G _ (updateGroup_onMenu P.free hσ hτ) P.cm P.κ contV) 0 x
  rw [h]
  generalize P.freeValue contV τ = v
  simp only [Staged.step, Staged.linear, StatePolicy.updateGroup, ite_apply]

/-- **the value below a rank reads the laws below that rank**: two state policies that agree at the
pending moves drawn by the states of rank below `n` have the same value at these states.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `τ`, `τ'`: the two state policies
* `hτ`, `hτ'`: the hypotheses that they are on the menus of `G`
* `n`: the bound on the rank
* `h`: the hypothesis that they agree at every charged draw of a state of rank below `n`

The result is the equality of the two values at every state of rank below `n`. -/
theorem freeValue_congr (contV : X → V) (hG : G.RankLaw) (hσ : P.σ.OnMenu G)
    {τ τ' : StatePolicy S X K} (hτ : τ.OnMenu G) (hτ' : τ'.OnMenu G) (n : ℕ)
    (h : ∀ z p, G.rank z < n → (G.pre z).Charges p → τ p.1 p.2 = τ' p.1 p.2) :
    ∀ x, G.rank x < n → P.freeValue contV τ x = P.freeValue contV τ' x := by
  intro x
  induction hr : G.rank x using Nat.strong_induction_on generalizing x with
  | _ r ih =>
    intro hx
    rw [P.freeValue_eq contV hG hσ τ hτ x, P.freeValue_eq contV hG hσ τ' hτ' x]
    congr 1
    refine expect_congr_of_charges _ _ _ fun p hp => ?_
    rw [h x p (hr ▸ hx) hp]
    refine expect_congr_of_charges _ _ _ fun a ha => expect_congr_of_charges _ _ _ fun x' hx' => ?_
    have ha' : a ∈ G.menuAt p.1 p.2 := by
      split_ifs at ha
      · exact hτ' _ _ a ha
      · exact hσ _ _ a ha
    have hlt : G.rank x' < G.rank x := hG ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha', hx'⟩
    rw [ih (G.rank x') (hr ▸ hlt) x' rfl (hlt.trans (hr ▸ hx))]

/-- **the value at a state reads the policy at finitely many pending moves**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`: the ordered field of the
  weights and the vector space of the values
* `G`: the event game form
* `P`: the data of the recursion
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` satisfies the rank law
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`

The result is, for every state `x`, a list `Q` of pending moves such that two state policies on
the menus that agree on `Q` have the same value at `x`. -/
theorem exists_reads (contV : X → V) (hG : G.RankLaw) (hσ : P.σ.OnMenu G) :
    ∀ x, ∃ Q : List (S.E × X), ∀ τ τ' : StatePolicy S X K, τ.OnMenu G → τ'.OnMenu G →
      (∀ p ∈ Q, τ p.1 p.2 = τ' p.1 p.2) → P.freeValue contV τ x = P.freeValue contV τ' x := by
  classical
  intro x
  induction hr : G.rank x using Nat.strong_induction_on generalizing x with
  | _ r ih =>
    have hex : ∀ x' : X, ∃ Q : List (S.E × X), G.rank x' < r →
        ∀ τ τ' : StatePolicy S X K, τ.OnMenu G → τ'.OnMenu G →
          (∀ p ∈ Q, τ p.1 p.2 = τ' p.1 p.2) → P.freeValue contV τ x' = P.freeValue contV τ' x' := by
      intro x'
      by_cases h : G.rank x' < r
      · obtain ⟨Q, hQ⟩ := ih (G.rank x') h x' rfl
        exact ⟨Q, fun _ => hQ⟩
      · exact ⟨[], fun h' => absurd h' h⟩
    choose Q hQ using hex
    refine ⟨(G.pre x).points ++ (G.moves x).flatMap fun m => Q m.dst, fun τ τ' hτ hτ' hag => ?_⟩
    rw [P.freeValue_eq contV hG hσ τ hτ x, P.freeValue_eq contV hG hσ τ' hτ' x]
    congr 1
    refine expect_congr_of_charges _ _ _ fun p hp => ?_
    have hpQ : p ∈ (G.pre x).points := by
      obtain ⟨w, hw, -⟩ := hp
      exact List.mem_map.2 ⟨(p, w), hw, rfl⟩
    rw [hag p (List.mem_append_left _ hpQ)]
    refine expect_congr_of_charges _ _ _ fun a ha => expect_congr_of_charges _ _ _ fun x' hx' => ?_
    have ha' : a ∈ G.menuAt p.1 p.2 := by
      split_ifs at ha
      · exact hτ' _ _ a ha
      · exact hσ _ _ a ha
    have hm : G.IsMove ⟨x, p.1, p.2, a, x'⟩ := ⟨hp, ha', hx'⟩
    rw [hQ x' (hr ▸ hG _ hm) τ τ' hτ hτ' fun p' hp' => hag p' (List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, (G.mem_moves' x _).2 ⟨rfl, hm⟩, hp'⟩))]

end SetSpec

/-! ### Changing the law at one pending move -/

section SetLaw

open Classical in
/-- the state policy with the law at one pending move replaced.

* `S`, `X`, `K`: the signature, the states and the scalars
* `τ`: the state policy that is changed
* `p₀`: the pending move, an event type and a pre-event state
* `q`: the new law there

The result is the state policy equal to `q` at `p₀` and to `τ` elsewhere. -/
noncomputable def setLaw (τ : StatePolicy S X K) (p₀ : S.E × X) (q : FinDist K S.A) :
    StatePolicy S X K := fun e y => if (e, y) = p₀ then q else τ e y

/-- the changed policy at the pending move of the change.

* `S`, `X`, `K`: the signature, the states and the scalars
* `τ`: the state policy
* `p₀`: the pending move
* `q`: the new law

The result is `setLaw τ p₀ q p₀.1 p₀.2 = q`. -/
theorem setLaw_self (τ : StatePolicy S X K) (p₀ : S.E × X) (q : FinDist K S.A) :
    setLaw τ p₀ q p₀.1 p₀.2 = q := by simp [setLaw]

/-- the changed policy at another pending move.

* `S`, `X`, `K`: the signature, the states and the scalars
* `τ`: the state policy
* `p₀`, `p`: the pending move of the change and another one
* `q`: the new law
* `h`: the hypothesis `p ≠ p₀`

The result is `setLaw τ p₀ q p.1 p.2 = τ p.1 p.2`. -/
theorem setLaw_other (τ : StatePolicy S X K) {p₀ p : S.E × X} (q : FinDist K S.A) (h : p ≠ p₀) :
    setLaw τ p₀ q p.1 p.2 = τ p.1 p.2 := by simp [setLaw, h]

variable [Field K]

/-- the changed policy is on the menus if both laws are.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`: the field of the weights
* `G`: the event game form
* `τ`: the state policy
* `hτ`: the hypothesis that `τ` is on the menus of `G`
* `p₀`: the pending move
* `q`: the new law
* `hq`: the hypothesis that `q` charges only actions of the menu at `p₀`

The result is `(setLaw τ p₀ q).OnMenu G`. -/
theorem setLaw_onMenu {G : EventGameForm S X K D} {τ : StatePolicy S X K} (hτ : τ.OnMenu G)
    {p₀ : S.E × X} {q : FinDist K S.A} (hq : ∀ a, q.Charges a → a ∈ G.menuAt p₀.1 p₀.2) :
    (setLaw τ p₀ q).OnMenu G := by
  intro e y a ha
  by_cases h : (e, y) = p₀
  · subst h
    rw [setLaw_self τ (e, y) q] at ha
    exact hq a ha
  · rw [setLaw_other τ (p := (e, y)) q h] at ha
    exact hτ e y a ha

/-- the changed policy is a policy if `τ` is one and the new law is a probability on the menu.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`: the ordered field of the weights
* `G`: the event game form
* `τ`: the state policy
* `hτ`: the hypothesis that `τ` is a policy of `G`
* `p₀`: the pending move
* `q`: the new law
* `hq`: the hypothesis that `q` charges only actions of the menu at `p₀`
* `hprob`: the hypothesis that `q` is a probability

The result is `(setLaw τ p₀ q).IsPolicy G`. -/
theorem setLaw_isPolicy [LinearOrder K] {G : EventGameForm S X K D} {τ : StatePolicy S X K}
    (hτ : τ.IsPolicy G) {p₀ : S.E × X} {q : FinDist K S.A}
    (hq : ∀ a, q.Charges a → a ∈ G.menuAt p₀.1 p₀.2) (hprob : q.IsProb) :
    (setLaw τ p₀ q).IsPolicy G := by
  refine ⟨setLaw_onMenu hτ.onMenu hq, fun e y hne => ?_⟩
  by_cases h : (e, y) = p₀
  · subst h
    rw [setLaw_self τ (e, y) q]
    exact hprob
  · rw [setLaw_other τ (p := (e, y)) q h]
    exact hτ.prob e y hne

end SetLaw

/-- in a well-formed form with `SourceDetermined` two states that draw the same pending move are
equal.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field of the weights
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `hG`: the hypothesis that `G` is well formed
* `hsrc`: the hypothesis that the pre-event state of a move determines its source
* `x`, `x'`: the two states
* `p`: the pending move
* `hp`, `hp'`: the hypotheses that both draw `p` with non-zero weight

The result is `x = x'`. -/
theorem source_unique [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} (hG : G.WF) (hsrc : SourceDetermined G) {x x' : X} {p : S.E × X}
    (hp : (G.pre x).Charges p) (hp' : (G.pre x').Charges p) : x = x' := by
  obtain ⟨m, hm, h1, -, h2⟩ := exists_isMove_of_charges hG hp
  obtain ⟨m', hm', h1', -, h2'⟩ := exists_isMove_of_charges hG hp'
  rw [← h1, ← h1']
  exact hsrc m m' hm hm' (h2.trans h2'.symm)

/-! ### From a randomised state policy to pure ones -/

namespace SetSpec

variable [Field K] [LinearOrder K] [AddCommGroup V] [Module K V] {G : EventGameForm S X K D}
  (P : SetSpec G V)

/-- **the value is affine in the law at one pending move**: with the law `q` at `p₀` it is the
`q`-average of the values with the pure laws at `p₀`.  By the rank law and `SourceDetermined` a
history passes `p₀` at most once: after the move from its source only states of lower rank follow.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `P`: the data of the recursion
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `hsrc`: the hypothesis that the pre-event state of a move determines its source
* `τ`: the state policy
* `hτ`: the hypothesis that `τ` is on the menus of `G`
* `p₀`: the pending move
* `q`: the law there
* `hq`, `hqm`: the hypotheses that `q` is a probability and charges only actions of the menu

The result is, for every state `x`, the equality of the value at `x` under `setLaw τ p₀ q` with the
expectation under `q` of the values at `x` under `setLaw τ p₀ (FinDist.pure a)`. -/
theorem freeValue_setLaw [IsStrictOrderedRing K] [WaitWF D] (contV : X → V) (hG : G.WF)
    (hσ : P.σ.OnMenu G) (hsrc : SourceDetermined G) (τ : StatePolicy S X K) (hτ : τ.OnMenu G)
    (p₀ : S.E × X) (q : FinDist K S.A) (hq : q.IsProb)
    (hqm : ∀ a, q.Charges a → a ∈ G.menuAt p₀.1 p₀.2) :
    ∀ x, P.freeValue contV (setLaw τ p₀ q) x
      = q.expect fun a => P.freeValue contV (setLaw τ p₀ (FinDist.pure a)) x := by
  have hB : (setLaw τ p₀ q).OnMenu G := setLaw_onMenu hτ hqm
  have hA : ∀ a, q.Charges a → (setLaw τ p₀ (FinDist.pure a)).OnMenu G := fun a ha =>
    setLaw_onMenu hτ fun b hb => by rw [FinDist.Charges.of_pure hb]; exact hqm a ha
  intro x
  induction hr : G.rank x using Nat.strong_induction_on generalizing x with
  | _ r ih =>
    rw [P.freeValue_eq contV hG.rank_lt hσ _ hB x,
      expect_congr_of_charges q _ _ fun a ha =>
        P.freeValue_eq contV hG.rank_lt hσ _ (hA a ha) x,
      FinDist.expect_add_fun, expect_const_vec q hq.2, expect_comm_vec]
    congr 1
    refine expect_congr_of_charges _ _ _ fun p hp => ?_
    by_cases hc : p = p₀ ∧ P.free (S.owner p.1) = true
    · -- the pending move of the change: the later values do not read its law
      obtain ⟨rfl, hfree⟩ := hc
      simp only [hfree, ↓reduceIte, setLaw_self, FinDist.expect_pure]
      refine expect_congr_of_charges _ _ _ fun a ha =>
        expect_congr_of_charges _ _ _ fun x' hx' => ?_
      have hlt : G.rank x' < G.rank x := hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, hqm a ha, hx'⟩
      rw [P.freeValue_congr contV hG.rank_lt hσ hB (hA a ha) (G.rank x) ?_ x' hlt]
      intro z p' hz hp'
      have hne : p' ≠ p := by
        rintro rfl
        exact absurd (source_unique hG hsrc hp' hp ▸ hz) (lt_irrefl _)
      rw [setLaw_other τ _ hne, setLaw_other τ _ hne]
    · -- another pending move: the law is unchanged, the later values are averages
      have hlaw : ∀ q' : FinDist K S.A,
          (if P.free (S.owner p.1) then setLaw τ p₀ q' p.1 p.2 else P.σ p.1 p.2)
            = if P.free (S.owner p.1) then τ p.1 p.2 else P.σ p.1 p.2 := by
        intro q'
        split_ifs with hfree
        · exact setLaw_other τ q' fun h => hc ⟨h, hfree⟩
        · rfl
      simp only [hlaw]
      rw [expect_comm_vec]
      refine expect_congr_of_charges _ _ _ fun a ha => ?_
      rw [expect_comm_vec]
      refine expect_congr_of_charges _ _ _ fun x' hx' => ?_
      have ha' : a ∈ G.menuAt p.1 p.2 := by
        split_ifs at ha
        · exact hτ _ _ a ha
        · exact hσ _ _ a ha
      have hlt : G.rank x' < G.rank x := hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha', hx'⟩
      rw [FinDist.expect_add_fun, expect_const_vec q hq.2, expect_smul_vec,
        ← ih (G.rank x') (hr ▸ hlt) x' rfl]

/-- the value of a state policy lies in the convex hull of the values of the policies that are pure
on a list of pending moves and unchanged elsewhere (one application of `freeValue_setLaw` for each
entry of the list).

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `P`: the data of the recursion
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `hsrc`: the hypothesis that the pre-event state of a move determines its source
* `x`: the state

The result is, for every list `Q` of pending moves and every policy `τ`, that the value of `τ` at
`x` lies in the convex hull of the values at `x` of the policies `τ'` that are point masses at the
non-empty menus of `Q` and equal to `τ` outside `Q`. -/
theorem freeValue_mem_hull_list [IsStrictOrderedRing K] [WaitWF D] (contV : X → V) (hG : G.WF)
    (hσ : P.σ.OnMenu G) (hsrc : SourceDetermined G) (x : X) :
    ∀ (Q : List (S.E × X)) (τ : StatePolicy S X K), τ.IsPolicy G →
      P.freeValue contV τ x ∈ convexHull K {u | ∃ τ' : StatePolicy S X K, τ'.IsPolicy G ∧
        (∀ p ∈ Q, G.menuAt p.1 p.2 ≠ [] → ∃ a, τ' p.1 p.2 = FinDist.pure a) ∧
        (∀ p, p ∉ Q → τ' p.1 p.2 = τ p.1 p.2) ∧ u = P.freeValue contV τ' x} := by
  intro Q
  induction Q with
  | nil => exact fun τ hτ => subset_convexHull K _ ⟨τ, hτ, by simp, fun _ _ => rfl, rfl⟩
  | cons p₀ Q ih =>
    intro τ hτ
    by_cases hmenu : G.menuAt p₀.1 p₀.2 = []
    · refine convexHull_mono ?_ (ih τ hτ)
      rintro u ⟨τ', h1, h2, h3, h4⟩
      refine ⟨τ', h1, fun p hp hne => ?_, fun p hp => h3 p fun h => hp (List.mem_cons_of_mem _ h),
        h4⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact absurd hmenu hne
      · exact h2 p hp hne
    · have hself : setLaw τ p₀ (τ p₀.1 p₀.2) = τ := by
        funext e y
        by_cases h : (e, y) = p₀
        · subst h
          exact setLaw_self τ (e, y) _
        · exact setLaw_other τ (p := (e, y)) _ h
      have hqm : ∀ a, (τ p₀.1 p₀.2).Charges a → a ∈ G.menuAt p₀.1 p₀.2 := hτ.onMenu _ _
      have hval := P.freeValue_setLaw contV hG hσ hsrc τ hτ.onMenu p₀ (τ p₀.1 p₀.2)
        (hτ.prob _ _ hmenu) hqm x
      rw [hself] at hval
      rw [hval]
      refine expect_mem_convex _ (hτ.prob _ _ hmenu) _ (convex_convexHull _ _) _ fun a ha => ?_
      have hpol : (setLaw τ p₀ (FinDist.pure a)).IsPolicy G :=
        setLaw_isPolicy hτ (fun b hb => by rw [FinDist.Charges.of_pure hb]; exact hqm a ha)
          (FinDist.isProb_pure a)
      refine convexHull_mono ?_ (ih _ hpol)
      rintro u ⟨τ', h1, h2, h3, h4⟩
      refine ⟨τ', h1, fun p hp hne => ?_, fun p hp => ?_, h4⟩
      · by_cases hpQ : p ∈ Q
        · exact h2 p hpQ hne
        · rcases List.mem_cons.1 hp with rfl | hp'
          · exact ⟨a, by rw [h3 p hpQ, setLaw_self]⟩
          · exact absurd hp' hpQ
      · have hp1 : p ≠ p₀ := fun h => hp (h ▸ List.mem_cons_self)
        rw [h3 p fun h => hp (List.mem_cons_of_mem _ h), setLaw_other τ _ hp1]

/-- **from randomised to pure**: the value of a state policy of the free movers lies in the convex
hull of the values of the pure state policies on the menu.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of `G`
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  ordered field of the weights and the vector space of the values
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `G`: the event game form
* `P`: the data of the recursion
* `contV`: the continuation value at terminal states
* `hG`: the hypothesis that `G` is well formed
* `hσ`: the hypothesis that `P.σ` is on the menus of `G`
* `hsrc`: the hypothesis that the pre-event state of a move determines its source
* `x`: the state
* `τ`: the state policy
* `hτ`: the hypothesis that `τ` is a policy of `G`

The result is that `P.freeValue contV τ x` lies in the convex hull of the values
`P.freeValue contV τ' x` over the pure policies `τ'` (`PureOn G τ'`). -/
theorem freeValue_mem_hull_pure [IsStrictOrderedRing K] [WaitWF D] (contV : X → V) (hG : G.WF)
    (hσ : P.σ.OnMenu G) (hsrc : SourceDetermined G) (x : X) (τ : StatePolicy S X K)
    (hτ : τ.IsPolicy G) :
    P.freeValue contV τ x ∈ convexHull K {u | ∃ τ' : StatePolicy S X K, PureOn G τ' ∧
      u = P.freeValue contV τ' x} := by
  classical
  obtain ⟨Q, hQ⟩ := P.exists_reads contV hG.rank_lt hσ x
  refine convexHull_mono ?_ (P.freeValue_mem_hull_list contV hG hσ hsrc x Q τ hτ)
  rintro u ⟨τ', h1, h2, -, rfl⟩
  have hfst : ∀ e y, (∀ a, ((Profile.first : Profile S K) e (G.infoAt e y)).Charges a →
      a ∈ G.menuAt e y) := fun e y a ha => Profile.first_isPolicy.onMenu e _ a ha
  let τ'' : StatePolicy S X K := fun e y =>
    if (e, y) ∈ Q then τ' e y else (Profile.first : Profile S K) e (G.infoAt e y)
  have hon : τ''.OnMenu G := by
    intro e y a ha
    simp only [τ''] at ha
    split_ifs at ha
    · exact h1.onMenu e y a ha
    · exact hfst e y a ha
  refine ⟨τ'', ⟨⟨hon, fun e y hne => ?_⟩, fun e y hne => ?_⟩,
    hQ τ' τ'' h1.onMenu hon fun p hp => by simp [τ'', hp]⟩
  · simp only [τ'']
    split_ifs
    · exact h1.prob e y hne
    · exact Profile.first_isPolicy.prob e _ hne
  · simp only [τ'']
    split_ifs with h
    · exact h2 (e, y) h hne
    · unfold Profile.first
      split
      · next h' => exact absurd h' hne
      · next a l h' => exact ⟨a, rfl⟩

end SetSpec

end Aspiration

end SafeAgents
