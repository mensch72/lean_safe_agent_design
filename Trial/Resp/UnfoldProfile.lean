import Trial.Resp.UnfoldCore

/-!
# Trial: the unfolded tree and the path law of a profile (task 4.1)

The closed model of the unfolding is the model under one profile of all movers, `closeProfile`:
the opened movers play a pure profile `κ` on the labels of the tree, the ambiguity agent takes
the action at a given position of its menu at every label, and the closed movers keep `π`.

* `closeProfile_isPolicy`: this profile is a policy if `π` is one;
* `like_treeView_closeProfile`: for a resolution of ambiguity per label, the likelihood in the
  tree view is the probability under the core's path law of `closeProfile`;
* `range_like_treeView_closeProfile`: on a tree-shaped model whose ambiguity agent observes the
  state, the likelihoods in the tree, over all its resolutions, are the probabilities under the
  path laws of these profiles, over all positions of the ambiguity agent.
-/

namespace SafeAgents.Resp

section Profile

variable {S : GameSig} {X K : Type}

/-- **The profile of the closed model** (task 4.1): the opened movers play the pure profile `κ`
(the first action at a label that is not in `occ`), the ambiguity agent takes the action at the
position `kA l` of its menu, chance its single action, and the closed players keep `π`.

* `S`, `K`: the signature and the scalars
* `[One K]`: the weight 1 of the point masses
* `opened`: the opened movers
* `π`: the profile, read for the closed players only
* `occ`: the list of the labels of the tree's signature
* `κ`: the pure profile of the opened movers, on the tree's signature `treeSig S occ`
* `kA`: the position that the ambiguity agent takes at a label

The result is a profile. -/
def closeProfile [One K] (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label)
    (κ : Responsibility.Profile (treeSig S occ)) (kA : S.Label → ℕ) : Profile S K := fun e b =>
  match S.kind (S.owner e) with
  | .ambiguity => pointAt (S.menu e b) (kA (e, b))
  | .chance => pointAt (S.menu e b) 0
  | .player =>
      if opened (S.owner e) then
        if hl : (e, b) ∈ occ then pointAt (S.menu e b) (Fin.val (κ ⟨(e, b), hl⟩))
        else pointAt (S.menu e b) 0
      else π e b

variable [Field K] [LinearOrder K]

/-- `pointAt` is a probability on a list that is not empty.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the ordered field
* `α`: the entries
* `l`, `i`, `hl`: the list, the position and the proof that the list is not empty

The result is `(pointAt l i).IsProb`. -/
theorem pointAt_isProb [IsStrictOrderedRing K] {α : Type} {l : List α} (i : ℕ) (hl : l ≠ []) :
    (pointAt l i : FinDist K α).IsProb := by
  have h : (pointAt l i : FinDist K α) =
      FinDist.pure (l[min i (l.length - 1)]'(min_lt_length i hl)) := by
    simp only [pointAt, List.getElem?_eq_getElem (min_lt_length i hl)]
  rw [h]
  exact FinDist.isProb_pure _

/-- **the profile of the closed model is a policy** if the profile of the closed players is one.

* `S`, `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the signature and the
  ordered field
* `opened`, `π`, `occ`, `κ`, `kA`: as in `closeProfile`
* `hπ`: the hypothesis that `π` is a policy

The result is `(closeProfile opened π occ κ kA).IsPolicy`. -/
theorem closeProfile_isPolicy [IsStrictOrderedRing K] (opened : S.M → Bool) {π : Profile S K}
    (occ : List S.Label) (κ : Responsibility.Profile (treeSig S occ)) (kA : S.Label → ℕ)
    (hπ : π.IsPolicy) : (closeProfile opened π occ κ kA).IsPolicy := by
  constructor
  · intro e b a h
    unfold closeProfile at h
    split at h
    · exact mem_of_charges_pointAt h
    · exact mem_of_charges_pointAt h
    · split at h
      · split at h <;> exact mem_of_charges_pointAt h
      · exact hπ.onMenu _ _ _ h
  · intro e b hm
    unfold closeProfile
    split
    · exact pointAt_isProb _ hm
    · exact pointAt_isProb _ hm
    · split
      · split <;> exact pointAt_isProb _ hm
      · exact hπ.prob _ _ hm

variable (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K) (occ : List S.Label)
  (κ : Responsibility.Profile (treeSig S occ))

omit [LinearOrder K] in
/-- the closing policy is the state policy of `closeProfile` at a draw whose label is in `occ` if
it is a decision move.

* `S`, `X`, `K`, `[Field K]`, `G`, `opened`, `π`, `occ`, `κ`: as in `closeStep`
* `kA`: the position that the ambiguity agent takes at a label
* `e`, `y`: the draw
* `h`: the hypothesis that the label of the draw is in `occ` if it is a decision move

The result is the equality of the two policies at `(e, y)`. -/
theorem closeStep_eq_lift (kA : S.Label → ℕ) {e : S.E} {y : X}
    (h : G.isDecision opened e y = true → G.label e y ∈ occ) :
    closeStep G opened π occ κ (fun e y => kA (G.label e y)) e y =
      G.lift (closeProfile opened π occ κ kA) e y := by
  unfold closeStep EventGameForm.lift closeProfile
  cases hk : S.kind (S.owner e) with
  | ambiguity => rfl
  | chance => rfl
  | player =>
      dsimp only
      by_cases hdec : G.isDecision opened e y = true
      · have ho : opened (S.owner e) = true := by
          simp only [EventGameForm.isDecision, Bool.and_eq_true] at hdec
          exact hdec.1.1
        have hl : (e, G.infoAt e y) ∈ occ := h hdec
        rw [ite_eq_left hdec, ite_eq_left ho, dite_eq_left hl]
        exact dite_eq_left (h hdec)
      · rw [ite_eq_right hdec]
        by_cases ho : opened (S.owner e) = true
        · rw [ite_eq_left ho, ite_eq_left ho]
          have hlen : (S.menu e (G.infoAt e y)).length - 1 = 0 := by
            simp only [EventGameForm.isDecision, ho, hk, decide_true, Bool.and_self,
              Bool.true_and, decide_eq_true_eq, not_le] at hdec
            have : (S.menu e (G.infoAt e y)).length < 2 := hdec
            omega
          have hall : ∀ i, (pointAt (S.menu e (G.infoAt e y)) i : FinDist K S.A) =
              pointAt (S.menu e (G.infoAt e y)) 0 := fun i => by simp [pointAt, hlen]
          split
          · exact (hall _).symm
          · rfl
        · rw [ite_eq_right ho, ite_eq_right ho]

omit [LinearOrder K] in
/-- **the path law reads the policy at the draws after histories only**: two state policies that
agree there give the same expectations.

* `S`, `X`, `K`, `[Field K]`, `G`: the signature, the states, the scalars and the model
* `σ`, `σ'`: two state policies
* `hσ`: the hypothesis that `σ` gives weight to actions of the menus only
* `n`: the fuel
* `x`: the state

For a fuel `n`, a state `x`, the hypothesis that `σ` and `σ'` agree at every draw after a history
from `x` of fewer than `n` moves, and a function `F` of histories (the unnamed arguments), the
result is `E_{pathLaw σ n x} F = E_{pathLaw σ' n x} F`. -/
theorem pathLaw_expect_congr {σ σ' : StatePolicy S X K}
    (hσ : ∀ e y a, (σ e y).Charges a → a ∈ G.menuAt e y) :
    ∀ (n : ℕ) (x : X),
      (∀ h' p, G.IsHistory x h' → h'.length < n →
        (G.pre (EventGameForm.endState x h')).Charges p → σ p.1 p.2 = σ' p.1 p.2) →
      ∀ F : List (Move S X) → K,
        (G.pathLaw σ n x).expect F = (G.pathLaw σ' n x).expect F
  | 0, _, _, _ => rfl
  | n + 1, x, h, F => by
      by_cases ht : G.isTerminal x = true
      · simp only [EventGameForm.pathLaw, ht, ↓reduceIte]
      · simp only [EventGameForm.pathLaw, (Bool.not_eq_true _).mp ht, Bool.false_eq_true,
          ↓reduceIte, EventGameForm.moveLaw, FinDist.expect_bind, FinDist.expect_map]
        refine expect_congr_charges _ fun p hp => ?_
        rw [← h [] p trivial (Nat.succ_pos n) hp]
        refine expect_congr_charges _ fun a ha => expect_congr_charges _ fun x' hx' => ?_
        refine pathLaw_expect_congr hσ n x' (fun h' q hh' hn hq => ?_) _
        refine h (⟨x, p.1, p.2, a, x'⟩ :: h') q ⟨rfl, ⟨hp, hσ _ _ _ ha, hx'⟩, hh'⟩
          (by simpa using hn) ?_
        rw [EventGameForm.endState_cons]
        exact hq

end Profile

section View

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] [DecidableEq K] [DecidableEq X]
  (G : EventGameForm S X K) (opened : S.M → Bool) (π : Profile S K)
  (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- **Correctness of the tree view in terms of a profile** (task 4.1): for a resolution of
ambiguity per label, the likelihood in the tree view is the probability, under the core's path
law from the start state, of the profile in which the opened movers play `κ`, the ambiguity agent
resolves by `kA` and the closed movers play `π`.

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
* `Gr`: the group of movers (it does not matter for a single profile)
* `κ`: the pure profile of the opened movers
* `kA`: the position that the ambiguity agent takes at a label

The result is `like (treeView …) (treeRes … (kA at the label of the draw)) = P_{x₀}[ε]` for the
path law of `closeProfile … κ kA`. -/
theorem like_treeView_closeProfile (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X)
    (Gr : Responsibility.Group S.M)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (kA : S.Label → ℕ) :
    Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε κ κ (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀)
          (fun _ e y => kA (G.label e y)) [] x₀) =
      (G.pathLawFrom (G.lift (closeProfile opened π (occLabels G opened x₀) κ kA)) x₀).expect
        fun H => if ε H then 1 else 0 := by
  rw [like_treeView_const G opened π ε hG hπ x₀ Gr κ fun e y => kA (G.label e y)]
  refine pathLaw_expect_congr G
    (fun e y a ha => closeStep_mem_menu G opened π _ κ hπ.onMenu ha) _ x₀
    (fun h' p hh' hn hp => closeStep_eq_lift G opened π _ κ kA fun hdec => ?_) _
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hG.menu_ok _ p hp).1
  obtain ⟨x', hx'⟩ := exists_charges_of_mass (hG.land_prob _ p hp a ha).2
  refine (mem_occLabels G opened x₀ _).2
    ⟨h' ++ [⟨EventGameForm.endState x₀ h', p.1, p.2, a, x'⟩],
      isHistory_snoc G h' x₀ _ hh' rfl ⟨hp, ha, hx'⟩, by simpa using hn, ?_⟩
  rw [decisionLabels_append, decisionLabels_cons_of G opened _ _ hdec]
  exact List.mem_append_right _ List.mem_cons_self

/-- **on a tree-shaped model whose ambiguity agent observes the state, the likelihoods in the tree
view are the probabilities under the core's path laws of profiles** (question B6): the profiles
are `closeProfile … κ kA`, for all positions `kA` of the ambiguity agent.

* `S`, `X`, `K`, `G`, `opened`, `π`, `ε`, `hG`, `hπ`, `x₀`, `Gr`, `κ`: as in
  `like_treeView_closeProfile`
* `hT`: the hypothesis that every state is reached by at most one history from `x₀`
* `hA`: the hypothesis that the ambiguity agent observes the state
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is `{like (treeView …) r | r} = {P_{x₀}[ε] under closeProfile … κ kA | kA}`. -/
theorem range_like_treeView_closeProfile (hG : G.WF) (hπ : π.IsPolicy) {x₀ : X}
    (hT : G.TreeShaped x₀) (hA : G.AmbiguityObservesState) (Gr : Responsibility.Group S.M)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) :
    (Set.range fun r : Responsibility.Res (treeView G opened π x₀) =>
      Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε κ κ
        (treeView G opened π x₀) r) =
      Set.range fun kA : S.Label → ℕ =>
        (G.pathLawFrom (G.lift (closeProfile opened π (occLabels G opened x₀) κ kA)) x₀).expect
          fun H => if ε H then 1 else 0 := by
  classical
  rw [range_like_treeView_treeShaped G opened π ε hG hπ hT Gr κ]
  have key : ∀ kA : S.Label → ℕ,
      ((G.pathLawFrom (closeStep G opened π (occLabels G opened x₀) κ
        fun e y => kA (G.label e y)) x₀).expect fun H => if ε H then (1 : K) else 0) =
        (G.pathLawFrom (G.lift (closeProfile opened π (occLabels G opened x₀) κ kA)) x₀).expect
          fun H => if ε H then 1 else 0 := fun kA =>
    (like_treeView_const G opened π ε hG hπ x₀ Gr κ _).symm.trans
      (like_treeView_closeProfile G opened π ε hG hπ x₀ Gr κ kA)
  ext v
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨fun l => if h : ∃ y, G.infoAt l.1 y = l.2 then k l.1 h.choose else 0, ?_⟩
    refine (key _).symm.trans ?_
    have hk : closeStep G opened π (occLabels G opened x₀) κ (fun e y =>
        if h : ∃ y', G.infoAt (G.label e y).1 y' = (G.label e y).2 then
          k (G.label e y).1 h.choose else 0) =
        closeStep G opened π (occLabels G opened x₀) κ k := by
      funext e y
      refine closeStep_congr G opened π _ κ fun ha => ?_
      have hex : ∃ y', G.infoAt (G.label e y).1 y' = (G.label e y).2 := ⟨y, rfl⟩
      rw [dite_eq_left hex]
      exact congrArg (k e) (hA _ ha hex.choose_spec)
    exact congrArg (fun σ : StatePolicy S X K =>
      (G.pathLawFrom σ x₀).expect fun H => if ε H then (1 : K) else 0) hk
  · rintro ⟨kA, rfl⟩
    exact ⟨_, key kA⟩

end View

end SafeAgents.Resp
