import SafeAgents.Steer.SequentialAux

/-!
# The optimum over trajectory prevention goals is attained (task 4.5 (B), D11)

`notes/steerability.md`, Section 3; the objects are those of `SafeAgents/Steer/Sequential.lean`.
Proved as stated there: `prevCapOpt_attained`, where the information of the overseer `h`
determines its pre-event state at its moves, a family of state policies of `h` that read its
information attains `prevCapOpt`.

The route: the menu at a move of `h` is a function of its information, and by the hypothesis so is
the pre-event state; so an action that maximises a given value there can be chosen from the
information alone (`exists_informed_argmax`).  For the values of the optimum this gives one family
that attains it at every state and every automaton state, for any automaton whose transition does
not read the state before the draw (`autoOpt_attained`).
-/

namespace SafeAgents

namespace Steerability

open EventGameForm

variable {S : GameSig} {X K D Q C : Type}

/-- the pointwise maximum over a list, at a point where one element is the largest.

* `K`: the scalars
* `Q`: the points
* `α`: the elements of the list
* `[LinearOrder K]`: the order of the scalars
* `F`: the function of each element
* `q`: the point
* `a`, `l`: the head and the tail of the list
* `b`: the element
* `hb`: the hypothesis that `b` is in the list
* `h`: the hypothesis that `F b` is the largest value at `q`

The result: the fold of `pmax` over the list has at `q` the value `F b q`. -/
theorem foldl_pmax_eq_of_max {α : Type} [LinearOrder K] (F : α → Q → K) (q : Q) (a : α)
    (l : List α) (b : α) (hb : b ∈ a :: l) (h : ∀ c ∈ a :: l, F c q ≤ F b q) :
    l.foldl (fun acc c => pmax acc (F c)) (F a) q = F b q := by
  have hm : l.foldl (fun acc c => max acc (F c q)) (F a q)
      = maxD (F b q) ((a :: l).map fun c => F c q) := by
    simp only [maxD, List.map_cons, List.foldl_map]
  rw [foldl_pmax_apply, hm]
  refine le_antisymm (maxD_le_of_forall _ _ _ (fun _ => le_rfl) fun x hx => ?_)
    (le_maxD_of_mem _ _ (List.mem_map_of_mem (f := fun c => F c q) hb))
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact h c hc

/-- a best action can be chosen from the information alone, where the information determines the
pre-event state.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the states of the automaton
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[WaitWF D]`: the laws of waiting times are well-formed
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the mover that chooses
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `hinj`: the hypothesis that the information of `h` determines its pre-event state at its moves
* `f`: the value of each action, at each automaton state, event type and pre-event state

The result is a family `τ'` of policies at the draws that read the information of `h`, agree with
`τ` off `h`, and at each charged draw of `h` play one action that maximises `f` over the menu. -/
theorem exists_informed_argmax [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (h : S.M) (τ : Q → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G)
    (hinj : ∀ x x' p p', (G.pre x).Charges p → (G.pre x').Charges p' → S.owner p.1 = h →
      S.owner p'.1 = h → G.info h p.2 = G.info h p'.2 → p.2 = p'.2)
    (f : Q → S.E → X → S.A → K) :
    ∃ τ' : Q → StatePolicy S X K, (∀ q, (τ' q).IsPolicyAtDraws G) ∧
      (∀ q, (τ' q).ReadsInfo G fun i => decide (i = h)) ∧
      (∀ q e, S.owner e ≠ h → τ' q e = τ q e) ∧
      ∀ q x p, (G.pre x).Charges p → S.owner p.1 = h → ∃ a ∈ G.menuAt p.1 p.2,
        τ' q p.1 p.2 = FinDist.pure a ∧
          ∀ b ∈ G.menuAt p.1 p.2, f q p.1 p.2 b ≤ f q p.1 p.2 a := by
  -- the menu at a move of `h` is a function of the information of `h`
  have hmenu : ∀ e y, S.owner e = h → G.menuAt e y = S.menu e (G.info h y) := fun e y he =>
    congrArg (fun i => S.menu e (G.info i y)) he
  -- the distribution at an event type of `h` and a value of its information
  have hchoice : ∀ (q : Q) (e : S.E) (b : S.B), ∃ d : FinDist K S.A,
      (∀ a, d.Charges a → a ∈ S.menu e b) ∧
      ∀ x p, (G.pre x).Charges p → S.owner p.1 = h → p.1 = e → G.info h p.2 = b →
        ∃ a ∈ S.menu e b, d = FinDist.pure a ∧ ∀ c ∈ S.menu e b, f q e p.2 c ≤ f q e p.2 a := by
    intro q e b
    by_cases hex : ∃ x p, (G.pre x).Charges p ∧ S.owner p.1 = h ∧ p.1 = e ∧ G.info h p.2 = b
    · obtain ⟨x, p, hp, he, rfl, rfl⟩ := hex
      have hne : S.menu p.1 (G.info h p.2) ≠ [] := by
        rw [← hmenu p.1 p.2 he]
        exact (hG.menu_ok x p hp).1
      obtain ⟨a, ha, hmax⟩ := List.mem_map.1 (maxD_mem 0
        ((S.menu p.1 (G.info h p.2)).map (f q p.1 p.2)) (by simpa using hne))
      refine ⟨FinDist.pure a, fun a' h' => ?_, fun x' p' hp' ho' _ hinfo =>
        ⟨a, ha, rfl, fun c hc => ?_⟩⟩
      · rw [FinDist.Charges.of_pure h']
        exact ha
      · rw [hinj x' x p' p hp' hp ho' he hinfo, hmax]
        exact le_maxD_of_mem 0 _ (List.mem_map_of_mem hc)
    · refine ⟨FinDist.zero, fun a h' => ?_, fun x p hp ho he hb =>
        absurd ⟨x, p, hp, ho, he, hb⟩ hex⟩
      obtain ⟨w, hw, -⟩ := h'
      simp [FinDist.zero] at hw
  choose d hd1 hd2 using hchoice
  obtain ⟨τ', hh, ho⟩ : ∃ τ' : Q → StatePolicy S X K,
      (∀ q e y, S.owner e = h → τ' q e y = d q e (G.info h y)) ∧
      ∀ q e y, S.owner e ≠ h → τ' q e y = τ q e y :=
    ⟨fun q e y => if S.owner e = h then d q e (G.info h y) else τ q e y,
      fun _ _ _ he => ite_eq_left he, fun _ _ _ he => ite_eq_right he⟩
  refine ⟨τ', fun q => ⟨fun e y a ha => ?_, fun x p hp hne => ?_⟩, fun q e he y y' hyy => ?_,
    fun q e he => funext fun y => ho q e y he, fun q x p hp he => ?_⟩
  · by_cases he : S.owner e = h
    · rw [hh q e y he] at ha
      rw [hmenu e y he]
      exact hd1 q e _ a ha
    · rw [ho q e y he] at ha
      exact (hτ q).onMenu e y a ha
  · by_cases he : S.owner p.1 = h
    · obtain ⟨a, -, ha, -⟩ := hd2 q p.1 _ x p hp he rfl rfl
      rw [hh q p.1 p.2 he, ha]
      exact FinDist.isProb_pure a
    · rw [ho q p.1 p.2 he]
      exact (hτ q).prob x p hp hne
  · have he' : S.owner e = h := of_decide_eq_true he
    rw [hh q e y he', hh q e y' he', hyy h (decide_eq_true rfl)]
  · obtain ⟨a, ha, h1, h2⟩ := hd2 q p.1 _ x p hp he rfl rfl
    rw [hmenu p.1 p.2 he]
    exact ⟨a, ha, (hh q p.1 p.2 he).trans h1, h2⟩

/-- **attainment for any automaton that does not read the state before the draw.**  If the
information of `h` determines its pre-event state at its moves, one family of policies that read
the information of `h` attains the optimum at every state and every automaton state.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `Q`: the states of the automaton
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[WaitWF D]`: the laws of waiting times are well-formed
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the mover that chooses
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `hinj`: the hypothesis that the information of `h` determines its pre-event state at its moves
* `next`: the transition of the automaton
* `hnext`: the hypothesis that `next` does not read the state before the draw
* `acc`: the accepting states of the automaton

The result is a family `τ'` of policies at the draws that read the information of `h`, agree with
`τ` off `h`, and have the value function of the optimum. -/
theorem autoOpt_attained [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (h : S.M) (τ : Q → StatePolicy S X K)
    (hτ : ∀ q, (τ q).IsPolicyAtDraws G)
    (hinj : ∀ x x' p p', (G.pre x).Charges p → (G.pre x').Charges p' → S.owner p.1 = h →
      S.owner p'.1 = h → G.info h p.2 = G.info h p'.2 → p.2 = p'.2)
    (next : Q → Move S X → Option Q)
    (hnext : ∀ q x x' e y a z, next q ⟨x, e, y, a, z⟩ = next q ⟨x', e, y, a, z⟩)
    (acc : Q → Bool) :
    ∃ τ' : Q → StatePolicy S X K, (∀ q, (τ' q).IsPolicyAtDraws G) ∧
      (∀ q, (τ' q).ReadsInfo G fun i => decide (i = h)) ∧
      (∀ q e, S.owner e ≠ h → τ' q e = τ q e) ∧
      (autoStaged G τ' next acc).value 0
        = (autoOpt G τ next acc fun i => decide (i = h)).value 0 := by
  obtain ⟨V, hV⟩ : ∃ V, V = (autoOpt G τ next acc fun i => decide (i = h)).value 0 := ⟨_, rfl⟩
  obtain ⟨τ', h1, h2, h3, h4⟩ := exists_informed_argmax G hG h τ hτ hinj fun q e y a =>
    (G.land e y a).expect fun z => (next q ⟨y, e, y, a, z⟩).elim 0 (V z)
  refine ⟨τ', h1, h2, h3, ?_⟩
  rw [← hV]
  refine (Staged.value_unique hG.rank_lt
    (autoStaged_local G τ' (fun q => (h1 q).onMenu) next acc) 0 V fun x => ?_).symm
  have hstep : V x = (autoOpt G τ next acc fun i => decide (i = h)).step x V := by
    rw [hV]
    exact autoOpt_eq G hG.rank_lt τ (fun q => (hτ q).onMenu) next acc _ 0 x
  rw [hstep]
  funext q
  simp only [Staged.step, autoOpt, Staged.withChoice, autoStaged]
  split_ifs with hq
  · rfl
  refine FinDist.expect_congr _ _ _ fun p hp hw => ?_
  have hch : (G.pre x).Charges p.1 := ⟨p.2, hp, hw⟩
  split_ifs with hwho
  · have he : S.owner p.1.1 = h := by simpa using hwho
    obtain ⟨a, ha, hpure, hmax⟩ := h4 q x p.1 hch he
    rw [hpure, FinDist.expect_pure]
    revert ha hmax
    generalize G.menuAt p.1.1 p.1.2 = menu
    intro ha hmax
    cases menu with
    | nil => exact absurd ha List.not_mem_nil
    | cons a₀ l =>
      exact foldl_pmax_eq_of_max (fun b q => (G.land p.1.1 p.1.2 b).expect fun z =>
        (next q ⟨x, p.1.1, p.1.2, b, z⟩).elim 0 (V z)) q a₀ l a ha fun c hc => by
          simpa only [hnext q x p.1.2] using hmax c hc
  · have he : S.owner p.1.1 ≠ h := by simpa using hwho
    rw [h3 q p.1.1 he]

section Prev

variable [DecidableEq C]

/-- **D11, attainment.**  If the information map of `h` is injective on the pre-event states of
its moves, a family of state policies of `h` that read its information attains the optimum.

* `S`: the signature of the game form (movers, event types, information states, actions)
* `X`: the states of the game form
* `K`: the scalars, the type of the weights and probabilities
* `D`: the laws of waiting times
* `C`: the cells into which the actions are partitioned
* `[DecidableEq C]`: cells are compared
* `[Field K]`: the field operations of the scalars
* `[LinearOrder K]`: the order of the scalars, which `max` and `min` read
* `[IsStrictOrderedRing K]`: the scalars form an ordered field
* `[WaitWF D]`: the laws of waiting times are well-formed
* `G`: the game form
* `hG`: the well-formedness of `G`
* `h`: the overseer
* `r`: the robot
* `cellOf`: the cell of each action
* `τ`: the family of state policies
* `hτ`: the hypothesis that every `τ q` is a policy at the draws of `G`
* `hinj`: the hypothesis that the information of `h` determines its pre-event state at its moves
* `g`: the goal
* `x`: the state

The result is a family `τ'` of policies at the draws that read the information of `h`, agree with
`τ` off `h`, and attain `prevCapOpt`.  The proof is that of
`autoOpt_attained`, whose family does not depend on `g` and `x`. -/
theorem prevCapOpt_attained [Field K] [LinearOrder K] [IsStrictOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (h r : S.M) (cellOf : S.A → C)
    (τ : PrevState C → StatePolicy S X K) (hτ : ∀ q, (τ q).IsPolicyAtDraws G)
    (hinj : ∀ x x' p p', (G.pre x).Charges p → (G.pre x').Charges p' → S.owner p.1 = h →
      S.owner p'.1 = h → G.info h p.2 = G.info h p'.2 → p.2 = p'.2)
    (g : List C) (x : X) :
    ∃ τ' : PrevState C → StatePolicy S X K, (∀ q, (τ' q).IsPolicyAtDraws G) ∧
      (∀ q, (τ' q).ReadsInfo G fun i => decide (i = h)) ∧
      (∀ q e, S.owner e ≠ h → τ' q e = τ q e) ∧
      prevCap G r cellOf τ' g x = prevCapOpt G h r cellOf τ g x := by
  obtain ⟨τ', h1, h2, h3, h4⟩ := autoOpt_attained G hG h τ hτ hinj (prevNext G r cellOf)
    (fun _ _ _ _ _ _ _ => rfl) prevAcc
  exact ⟨τ', h1, h2, h3, congrFun (congrFun h4 x) (true, g)⟩

end Prev

end Steerability

end SafeAgents
