import Trial.Resp.UnfoldRes

/-!
# Trial: the likelihoods of the unfolded tree are those of the closed model (task 4.1)

The library's likelihood `Responsibility.like ag Gr ε σ τ t r` of an outcome set `ε` in a tree
`t` reads the profile `σ` at the labels of the group `Gr`, the profile `τ` at the others, and a
resolution `r : Res t` of the ambiguity; a scenario of the library is a pair `(τ, r)`.  The
closed model has the probability `closedLike … κ ε ρ` of `ε` for a pure profile `κ` of the
opened movers and a resolution `ρ` of ambiguity per history (question B6).  Results:

* `like_unfold`: for every fuel, history and state, the likelihood of `ε` in the unfolding under
  the resolution `treeRes ρ` is `closedLike` for `ρ`, with `κ` the profile in force (`σ` on the
  labels of the group, `τ` on the others);
* `like_treeView`: the same for the view from the start state, for a well-formed model and a
  profile of the closed movers that is a policy.  The rank law is not needed: the tree and the
  closed model stop together when the fuel is used up;
* `like_treeView_profile`: the same with one pure profile `κ` for all opened movers.
-/

namespace SafeAgents.Resp

/-! ### The values of contracted nodes -/

section Values

variable {K : Type} [Field K] {α : Type}

/-- the expectation under the canonical form of a weighted list, written as a sum over its
entries, is the expectation under the list.

* `K`: the scalars
* `[Field K]`, `[DecidableEq K]`: the arithmetic and the equality test of `normal`
* `α`: the points
* `[DecidableEq α]`: their equality test
* `d`: the weighted list
* `F`: the function

The result is `∑_{(a, w) ∈ normal d} w · F a = E_d F`. -/
theorem sum_normal_entries [DecidableEq K] [DecidableEq α] (d : FinDist K α) (F : α → K) :
    (d.normal.entries.map fun p => p.2 * F p.1).sum = d.expect F := by
  have h := FinDist.expect_toFinsupp d.normal F
  rw [FinDist.toFinsupp_normal, FinDist.expect_toFinsupp] at h
  rw [h]
  simp only [FinDist.expect, smul_eq_mul]

/-- a sum over the positions of a list is the sum over its entries.

* `K`: the scalars
* `[Field K]`: the arithmetic
* `α`: the entries
* `xs`: the list
* `n`, `hn`: a number and the proof that it is the length of `xs`
* `F`: the summand at a position
* `w`: the summand at an entry
* `h`: the hypothesis `F i = w xs[i]` for every position `i`

The result is `∑_{i < n} F i = ∑_{a ∈ xs} w a`. -/
theorem sum_finRange_eq (xs : List α) (n : ℕ) (hn : n = xs.length) (F : Fin n → K) (w : α → K)
    (h : ∀ (i : Fin n) (hi : i.val < xs.length), F i = w xs[i.val]) :
    ((List.finRange n).map F).sum = (xs.map w).sum := by
  subst hn
  have h' : (List.finRange xs.length).map F = xs.map w := by
    conv_rhs => rw [← List.map_getElem_finRange xs, List.map_map]
    exact List.map_congr_left fun i _ => h i i.2
  rw [h']

variable {Sg : Responsibility.Sig} {O I : Type} [DecidableEq I]
  (ag : Responsibility.OwnerMap Sg I) (Gr : Responsibility.Group I)
  (ε : Responsibility.Event O) [DecidablePred ε] (σ τ : Responsibility.Profile Sg)

/-- weight times likelihood at a position of a list of (weight, subtree) pairs.

* `K`, `[Field K]`: the scalars and their arithmetic
* `Sg`, `O`, `I`, `[DecidableEq I]`: the tree signature, the outcomes, the agents
* `α`: the entries
* `ag`, `Gr`, `ε`, `[DecidablePred ε]`, `σ`, `τ`: as in the library's `like`
* `d`, `rd`, `f`, `g`: as in `resGet`
* `xs`: the list
* `i`: a position in the list
* `hi`: the position is in the list

For a position `i` of `xs` (the unnamed arguments) the result is
`w · like t = (f xs[i]).1 · like (f xs[i]).2 (g xs[i])` for the pair `(w, t)` at `i`. -/
theorem like_resGet {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → K × Responsibility.GTree Sg O K} (g : (a : α) → Responsibility.Res (f a).2) :
    ∀ (xs : List α) (i : ℕ) (hi : i < xs.length),
      ((xs.map f).getD i (0, d)).1 *
          Responsibility.like ag Gr ε σ τ ((xs.map f).getD i (0, d)).2 (resGet rd g xs i) =
        (f xs[i]).1 * Responsibility.like ag Gr ε σ τ (f xs[i]).2 (g xs[i])
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, hi => like_resGet rd g l i (Nat.lt_of_succ_lt_succ hi)

/-- the likelihood at a position of a list of trees.

* `K`, `Sg`, `O`, `I`, `α`, `ag`, `Gr`, `ε`, `σ`, `τ`: as in `like_resGet`
* `d`, `rd`, `f`, `g`: as in `resGetA`
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidableEq I]`: the equality test of the agents
* `[DecidablePred ε]`: the decision of the outcome set
* `xs`: the list
* `i`: a position in the list
* `hi`: the position is in the list

For a position `i` of `xs` (the unnamed arguments) the result is
`like t = like (f xs[i]) (g xs[i])` for the tree `t` at `i`. -/
theorem like_resGetA {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → Responsibility.GTree Sg O K} (g : (a : α) → Responsibility.Res (f a)) :
    ∀ (xs : List α) (i : ℕ) (hi : i < xs.length),
      Responsibility.like ag Gr ε σ τ ((xs.map f).getD i d) (resGetA rd g xs i) =
        Responsibility.like ag Gr ε σ τ (f xs[i]) (g xs[i])
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, hi => like_resGetA rd g l i (Nat.lt_of_succ_lt_succ hi)

/-- **the likelihood at a contracted chance node** whose weights sum to one: the weighted sum
over its entries, also when the node was contracted.

* `K`, `Sg`, `O`, `I`, `α`, `ag`, `Gr`, `ε`, `σ`, `τ`: as in `like_resGet`
* `d`, `rd`, `f`, `g`: as in `resChance`
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidableEq I]`: the equality test of the agents
* `[DecidablePred ε]`: the decision of the outcome set
* `xs`: the list

For a list `xs` whose weights `(f a).1` sum to 1 (the unnamed arguments) the result is
`like (mkChance d (xs.map f)) = ∑_{a ∈ xs} (f a).1 · like (f a).2 (g a)`. -/
theorem like_resChance {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → K × Responsibility.GTree Sg O K} (g : (a : α) → Responsibility.Res (f a).2) :
    ∀ (xs : List α), (xs.map fun a => (f a).1).sum = 1 →
      Responsibility.like ag Gr ε σ τ (mkChance d (xs.map f)) (resChance rd g xs) =
        (xs.map fun a => (f a).1 * Responsibility.like ag Gr ε σ τ (f a).2 (g a)).sum
  | [], h => by simp at h
  | [a], h => by
      have h1 : (f a).1 = 1 := by simpa using h
      show Responsibility.like ag Gr ε σ τ (f a).2 (g a) = _
      simp [h1]
  | a :: b :: l, _ => by
      refine sum_finRange_eq (a :: b :: l) _ (by simp) _ _ fun i hi => ?_
      exact like_resGet ag Gr ε σ τ rd g (a :: b :: l) i.val hi

/-- the likelihood at a contracted chance node without entries: that of the default tree.

* `K`, `Sg`, `O`, `I`, `α`, `ag`, `Gr`, `ε`, `σ`, `τ`: as in `like_resGet`
* `d`, `rd`, `f`, `g`: as in `resChance`
* `xs`, `h`: the list and the proof that it is empty
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidableEq I]`: the equality test of the agents
* `[DecidablePred ε]`: the decision of the outcome set

The result is `like (mkChance d (xs.map f)) = like d rd`. -/
theorem like_resChance_nil {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → K × Responsibility.GTree Sg O K} (g : (a : α) → Responsibility.Res (f a).2)
    {xs : List α} (h : xs = []) :
    Responsibility.like ag Gr ε σ τ (mkChance d (xs.map f)) (resChance rd g xs) =
      Responsibility.like ag Gr ε σ τ d rd := by
  subst h
  rfl

/-- **the likelihood at a contracted ambiguity node**: that of the chosen successor.

* `K`, `Sg`, `O`, `I`, `α`, `ag`, `Gr`, `ε`, `σ`, `τ`: as in `like_resGet`
* `d`, `rd`, `f`, `g`, `k`: as in `resAmb`
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidableEq I]`: the equality test of the agents
* `[DecidablePred ε]`: the decision of the outcome set
* `xs`: the list

For a list `xs` that is not empty (the unnamed arguments) the result is
`like (mkAmbiguity d (xs.map f)) = E_{pointAt xs k} [a ↦ like (f a) (g a)]`. -/
theorem like_resAmb {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : α → Responsibility.GTree Sg O K} (g : (a : α) → Responsibility.Res (f a)) (k : ℕ) :
    ∀ (xs : List α), xs ≠ [] →
      Responsibility.like ag Gr ε σ τ (mkAmbiguity d (xs.map f)) (resAmb rd g k xs) =
        (pointAt xs k : FinDist K α).expect fun a => Responsibility.like ag Gr ε σ τ (f a) (g a)
  | [], h => absurd rfl h
  | [a], _ => by
      have h1 : (pointAt [a] k : FinDist K α) = FinDist.pure a := by simp [pointAt]
      rw [h1, FinDist.expect_pure]
      rfl
  | a :: b :: l, _ => by
      have e : min k ((l.map f).length + 1) = min k ((a :: b :: l).length - 1) := by simp
      have hk : min k ((l.map f).length + 1) < (a :: b :: l).length := by simp
      have h1 : (pointAt (a :: b :: l) k : FinDist K α) =
          FinDist.pure (a :: b :: l)[min k ((l.map f).length + 1)] := by
        simp only [pointAt, ← e, List.getElem?_eq_getElem hk]
      rw [h1, FinDist.expect_pure]
      exact like_resGetA ag Gr ε σ τ rd g (a :: b :: l) _ hk

/-- the likelihood of a tree given by an alternative.

* `K`, `Sg`, `O`, `I`, `ag`, `Gr`, `ε`, `σ`, `τ`: as in `like_resGet`
* `c`, `A`, `B`, `ra`, `rb`: as in `resIte`
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidableEq I]`: the equality test of the agents
* `[DecidablePred ε]`: the decision of the outcome set
* `[Decidable c]`: the decision of `c`

The result is `like (if c then A else B) = if c then like A ra else like B rb`. -/
theorem like_resIte {c : Prop} [inst : Decidable c] {A B : Responsibility.GTree Sg O K}
    (ra : Responsibility.Res A) (rb : Responsibility.Res B) :
    Responsibility.like ag Gr ε σ τ (if c then A else B) (resIte ra rb) =
      if c then Responsibility.like ag Gr ε σ τ A ra
      else Responsibility.like ag Gr ε σ τ B rb := by
  cases inst <;> rfl

/-- the likelihood of a tree given by an alternative whose first tree reads the condition.

* `K`, `Sg`, `O`, `I`, `ag`, `Gr`, `ε`, `σ`, `τ`: as in `like_resGet`
* `c`, `A`, `B`, `ra`, `rb`: as in `resDite`
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidableEq I]`: the equality test of the agents
* `[DecidablePred ε]`: the decision of the outcome set
* `[Decidable c]`: the decision of `c`

The result is `like (if h : c then A h else B) = if h : c then like (A h) (ra h) else
like B rb`. -/
theorem like_resDite {c : Prop} [inst : Decidable c] {A : c → Responsibility.GTree Sg O K}
    {B : Responsibility.GTree Sg O K} (ra : (h : c) → Responsibility.Res (A h))
    (rb : Responsibility.Res B) :
    Responsibility.like ag Gr ε σ τ (if h : c then A h else B) (resDite ra rb) =
      if h : c then Responsibility.like ag Gr ε σ τ (A h) (ra h)
      else Responsibility.like ag Gr ε σ τ B rb := by
  cases inst <;> rfl

/-- the likelihood at a decision node whose successors are given by optional actions: that of
the action of the profile in force.

* `K`, `Sg`, `O`, `I`, `ag`, `Gr`, `ε`, `σ`, `τ`: as in `like_resGet`
* `S`, `d`, `rd`, `f`, `g`, `y`, `o`: as in `resDec`
* `a`: the action of the model
* `ha`: the hypothesis that `o` is `some a` at the action of the profile in force
* `[Field K]`: the arithmetic and the order of the weights, and equality tests
* `[DecidableEq I]`: the equality test of the agents
* `[DecidablePred ε]`: the decision of the outcome set

The result is `like (the decision node) = like (f a) (g a)`. -/
theorem like_resDec {S : GameSig} {d : Responsibility.GTree Sg O K} (rd : Responsibility.Res d)
    {f : S.A → Responsibility.GTree Sg O K} (g : (a : S.A) → Responsibility.Res (f a))
    (y : Sg.Y) (o : Sg.Act y → Option S.A) {a : S.A}
    (ha : o (if ag y ∈ Gr then σ y else τ y) = some a) :
    Responsibility.like ag Gr ε σ τ (.decision y fun i => match o i with
        | some a => f a
        | none => d) (resDec rd g y o) =
      Responsibility.like ag Gr ε σ τ (f a) (g a) := by
  show Responsibility.like ag Gr ε σ τ
    (match o (if ag y ∈ Gr then σ y else τ y) with
      | some a => f a
      | none => d) (resOpt rd g (o (if ag y ∈ Gr then σ y else τ y))) = _
  rw [ha]
  rfl

end Values

/-! ### The comparison -/

section Like

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label)
  (Gr : Responsibility.Group S.M)
  (ε : List (Move S X) → Prop) [DecidablePred ε]
  (σ τ : Responsibility.Profile (treeSig S occ))

/-- **the likelihood at the node of a mover** is the expectation under the closing policy of the
likelihoods after the actions.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `Gr`, `ε`, `[DecidablePred ε]`, `σ`, `τ`: as in the library's `like`
* `n`, `h`, `x`, `e`, `y`: as in `unfoldNode`
* `hmenu`: the hypothesis that the menu at the draw is not empty
* `hocc`: the hypothesis that the label of a decision move is in `occ`
* `hπ`: the hypothesis that `π` is a policy
* `k`: the resolution of ambiguity at the present history
* `ra`: a resolution of the part after every action
* `F`: the values after the actions
* `hF`: the hypothesis that the likelihood after the action `a` is `F a`, for `a` in the menu

The result is `like (unfoldNode …) = E_{closeStep … k e y} F`, for the profile in force (`σ` on
the labels of the group, `τ` on the others). -/
theorem like_resNode {n : ℕ} {h : List (Move S X)} {x : X} {e : S.E} {y : X}
    (hmenu : G.menuAt e y ≠ []) (hocc : G.isDecision opened e y = true → G.label e y ∈ occ)
    (hπ : π.IsPolicy) (k : S.E → X → ℕ)
    (ra : (a : S.A) → Responsibility.Res (unfoldAfter G opened π occ n h x e y a)) (F : S.A → K)
    (hF : ∀ a ∈ G.menuAt e y, Responsibility.like (treeOwner S occ) Gr ε σ τ
      (unfoldAfter G opened π occ n h x e y a) (ra a) = F a) :
    Responsibility.like (treeOwner S occ) Gr ε σ τ (unfoldNode G opened π occ n h x e y)
        (resNode (k e y) ra) =
      (closeStep G opened π occ (fun l => if treeOwner S occ l ∈ Gr then σ l else τ l) k e
        y).expect F := by
  have hpos : 0 < (G.menuAt e y).length := List.length_pos_iff.2 hmenu
  have hpt : ∀ i : ℕ, ∃ a ∈ G.menuAt e y,
      (pointAt (G.menuAt e y) i : FinDist K S.A) = FinDist.pure a := fun i => by
    have hi := min_lt_length i hmenu
    exact ⟨_, List.getElem_mem hi, by simp only [pointAt, List.getElem?_eq_getElem hi]⟩
  -- the value at a forced move
  have hone : Responsibility.like (treeOwner S occ) Gr ε σ τ
      (mkAmbiguity (.outcome h)
        (((G.menuAt e y).take 1).map (unfoldAfter G opened π occ n h x e y)))
      (resAmb (d := .outcome h) () ra 0 ((G.menuAt e y).take 1)) =
        (pointAt (G.menuAt e y) 0 : FinDist K S.A).expect F := by
    have htake : (G.menuAt e y).take 1 ≠ [] := by
      rw [ne_eq, List.take_eq_nil_iff]
      simp [hmenu]
    refine (like_resAmb _ _ _ _ _ _ _ _ _ htake).trans ?_
    have h0 : (pointAt ((G.menuAt e y).take 1) 0 : FinDist K S.A) = pointAt (G.menuAt e y) 0 := by
      cases hm : G.menuAt e y with
      | nil => exact absurd hm hmenu
      | cons a l => simp [pointAt]
    rw [h0]
    obtain ⟨a, ha, hpa⟩ := hpt 0
    rw [hpa, FinDist.expect_pure, FinDist.expect_pure, hF a ha]
  unfold unfoldNode resNode closeStep
  generalize S.kind (S.owner e) = kd
  cases kd with
  | ambiguity =>
      refine (like_resAmb _ _ _ _ _ _ _ _ _ hmenu).trans ?_
      obtain ⟨a, ha, hpa⟩ := hpt (k e y)
      simp only [hpa, FinDist.expect_pure, hF a ha]
  | chance => exact hone
  | player =>
      refine (like_resIte (treeOwner S occ) Gr ε σ τ
        (c := G.isDecision opened e y = true) _ _).trans ?_
      dsimp only
      by_cases hdec : G.isDecision opened e y = true
      · have hl := hocc hdec
        rw [ite_eq_left hdec, ite_eq_left hdec]
        refine (like_resDite (treeOwner S occ) Gr ε σ τ (c := G.label e y ∈ occ) _ _).trans ?_
        rw [dite_eq_left hl, dite_eq_left hl]
        set i := (if treeOwner S occ ⟨G.label e y, hl⟩ ∈ Gr then σ ⟨G.label e y, hl⟩
          else τ ⟨G.label e y, hl⟩) with hi
        have hlt : Fin.val i < (G.menuAt e y).length :=
          lt_of_lt_of_eq i.isLt (Nat.sub_add_cancel hpos)
        rw [pointAt_of_lt hlt, FinDist.expect_pure, ← hF _ (List.getElem_mem hlt)]
        refine like_resDec (Sg := treeSig S occ) (treeOwner S occ) Gr ε σ τ _ _ _ _ ?_
        exact List.getElem?_eq_getElem hlt
      · rw [ite_eq_right hdec, ite_eq_right hdec]
        refine (like_resIte (treeOwner S occ) Gr ε σ τ
          (c := opened (S.owner e) = true) _ _).trans ?_
        by_cases ho : opened (S.owner e) = true
        · rw [ite_eq_left ho, ite_eq_left ho]
          exact hone
        · rw [ite_eq_right ho, ite_eq_right ho]
          have hprob := hπ.prob e (G.infoAt e y) hmenu
          refine (like_resChance _ _ _ _ _ _ _ _ ?_).trans ?_
          · exact (normal_sum _).trans hprob.2
          · rw [← sum_normal_entries]
            refine congrArg List.sum (List.map_congr_left fun aw haw => ?_)
            exact congrArg (aw.2 * ·) (hF aw.1 (hπ.onMenu _ _ _ (charges_of_mem_normal haw)))

omit [LinearOrder K] in
/-- the likelihood after an action is the expectation over the landing states.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`, `Gr`, `ε`, `σ`, `τ`: as in `like_resNode`
* `n`, `h`, `x`, `e`, `y`, `a`: as in `unfoldAfter`
* `hland`: the hypothesis that the landing law has mass one
* `rr`: a resolution of the unfolding after every move
* `F`: the values at the landing states
* `hF`: the hypothesis that the likelihood after the move to `x'` is `F x'`, for the landing
  states of non-zero weight
* `[Field K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the order of the weights,
  and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is `like (unfoldAfter … a) = E_{land e y a} F`. -/
theorem like_resAfter {n : ℕ} {h : List (Move S X)} {x : X} {e : S.E} {y : X} {a : S.A}
    (hland : (G.land e y a).mass = 1)
    (rr : (m : Move S X) → Responsibility.Res (unfold G opened π occ n (h ++ [m]) m.dst))
    (F : X → K)
    (hF : ∀ x', (G.land e y a).Charges x' →
      Responsibility.like (treeOwner S occ) Gr ε σ τ
        (unfold G opened π occ n (h ++ [⟨x, e, y, a, x'⟩]) x') (rr ⟨x, e, y, a, x'⟩) = F x') :
    Responsibility.like (treeOwner S occ) Gr ε σ τ (unfoldAfter G opened π occ n h x e y a)
        (resAfter x e y rr a) = (G.land e y a).expect F := by
  refine (like_resChance _ _ _ _ _ _ _ _ ?_).trans ?_
  · exact (normal_sum _).trans hland
  · rw [← sum_normal_entries]
    refine congrArg List.sum (List.map_congr_left fun xw hxw => ?_)
    exact congrArg (xw.2 * ·) (hF xw.1 (charges_of_mem_normal hxw))

/-- **The likelihood in the unfolded tree is the probability in the closed model** (task 4.1).
The ambiguity of the tree is resolved by `treeRes ρ`, that of the model by `ρ`: after the moves
`h'` made since `h`, at the draw `(e, y)`, the action at the position `ρ h' e y` of the menu.

* `S`, `X`, `K`, `G`, `opened`, `π`, `occ`: as in `unfold`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `Gr`: the group of movers
* `ε`, `[DecidablePred ε]`: the outcome set, a set of histories, and its decision
* `σ`, `τ`: the pure profile at the labels of the group and at the other labels
* `hG`: the hypothesis that `G` is well formed (mass one of the draws and the landing laws,
  menus that are not empty; the rank law is not used)
* `hπ`: the hypothesis that `π` is a policy
* `n`: the fuel
* `ρ`: the resolution of ambiguity per history
* `h`: the history so far
* `x`: the state

Its unnamed arguments are the fuel `n`, the resolution `ρ` per history, the history `h` before
the state `x`, and the hypothesis that `occ` contains the label of every decision move on a
history from `x` of at most `n` moves.  The result is
`like (unfold … n h x) (treeRes … n ρ h x) = closedLike … κ ε ρ n h x` for the profile `κ` in
force: `σ` on the labels owned by the group, `τ` on the others. -/
theorem like_unfold (hG : G.WF) (hπ : π.IsPolicy) :
    ∀ (n : ℕ) (ρ : HistRes S X) (h : List (Move S X)) (x : X),
      (∀ h', G.IsHistory x h' → h'.length ≤ n → ∀ l ∈ G.decisionLabels opened h', l ∈ occ) →
      Responsibility.like (treeOwner S occ) Gr ε σ τ (unfold G opened π occ n h x)
          (treeRes G opened π occ n ρ h x) =
        closedLike G opened π occ (fun l => if treeOwner S occ l ∈ Gr then σ l else τ l) ε ρ n h x
  | 0, ρ, h, x, _ => by
      rw [closedLike_zero]
      rfl
  | n + 1, ρ, h, x, hocc => by
      by_cases ht : G.isTerminal x = true
      · rw [closedLike_terminal _ _ _ _ _ _ _ _ _ ht]
        have hnil : (G.pre x).normal.entries = [] := by
          have : (G.pre x).entries = [] := List.isEmpty_iff.1 ht
          simp [FinDist.normal, FinDist.support, this]
        exact like_resChance_nil _ _ _ _ _ _ _ hnil
      rw [closedLike_succ _ _ _ _ _ _ _ _ _ ht]
      have hmass : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left ht
      refine (like_resChance _ _ _ _ _ _ _ _ ?_).trans ?_
      · exact (normal_sum _).trans hmass
      rw [← sum_normal_entries]
      refine congrArg List.sum (List.map_congr_left fun pw hpw => ?_)
      refine congrArg (pw.2 * ·) ?_
      have hpre := charges_of_mem_normal hpw
      have hmenu := (hG.menu_ok x pw.1 hpre).1
      refine like_resNode G opened π occ Gr ε σ τ hmenu ?_ hπ (ρ []) _ _ fun a ha => ?_
      · intro hdec
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ hmenu
        obtain ⟨x', hx'⟩ := exists_charges_of_mass (hG.land_prob x pw.1 hpre a ha).2
        refine hocc [⟨x, pw.1.1, pw.1.2, a, x'⟩] ⟨rfl, ⟨hpre, ha, hx'⟩, trivial⟩ (by simp) _ ?_
        rw [decisionLabels_cons_of G opened _ _ hdec]
        exact List.mem_cons_self
      · refine like_resAfter G opened π occ Gr ε σ τ (hG.land_prob x pw.1 hpre a ha).2 _ _
          fun x' hx' => ?_
        refine like_unfold hG hπ n _ _ _ fun h' hh' hn l hl => ?_
        exact hocc (⟨x, pw.1.1, pw.1.2, a, x'⟩ :: h') ⟨rfl, ⟨hpre, ha, hx'⟩, hh'⟩
          (by simpa using hn) l (mem_decisionLabels_cons G opened _ hl)

/-- **Correctness of the tree view, likelihoods** (task 4.1): in the view of a well-formed model
from the start state `x₀`, for every pure profile of the opened movers and every set of
histories, the library's likelihood is the probability of the set in the closed model from `x₀`,
with ambiguity resolved per history.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights and the equality tests
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `ε`, `[DecidablePred ε]`: the outcome set, a set of histories, and its decision
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` is a policy
* `x₀`: the start state
* `Gr`: the group of movers whose labels play `σ`
* `σ`, `τ`: the pure profiles of the group and of the other opened movers
* `ρ`: the resolution of ambiguity per history

The result is `like (treeView G opened π x₀) (treeRes … ρ) = closedLike … κ ε ρ (rank x₀) [] x₀`
for the profile `κ` in force: `σ` on the labels owned by the group, `τ` on the others. -/
theorem like_treeView (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X) (Gr : Responsibility.Group S.M)
    (σ τ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X) :
    Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε σ τ (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) =
      closedLike G opened π (occLabels G opened x₀)
        (fun l => if treeOwner S (occLabels G opened x₀) l ∈ Gr then σ l else τ l) ε ρ
        (G.rank x₀) [] x₀ :=
  like_unfold G opened π _ Gr ε σ τ hG hπ _ ρ [] x₀ fun h' hh' hn l hl =>
    (mem_occLabels G opened x₀ l).2 ⟨h', hh', hn, hl⟩

/-- the same for one pure profile of all opened movers, whatever the group is.

* `S`, `X`, `K`, `G`, `opened`, `π`, `ε`, `hG`, `hπ`, `x₀`, `Gr`, `ρ`: as in `like_treeView`
* `κ`: the pure profile of the opened movers
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is `like (treeView G opened π x₀) (treeRes … ρ) = closedLike … κ ε ρ (rank x₀) [] x₀`
for the library's `like` with the profile `κ` for the group and for the others. -/
theorem like_treeView_profile (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X)
    (Gr : Responsibility.Group S.M)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (ρ : HistRes S X) :
    Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε κ κ (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) ρ [] x₀) =
      closedLike G opened π (occLabels G opened x₀) κ ε ρ (G.rank x₀) [] x₀ := by
  have h := like_treeView G opened π ε hG hπ x₀ Gr κ κ ρ
  simp only [ite_self] at h
  exact h

end Like

end SafeAgents.Resp
