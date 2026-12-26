import Trial.Resp.UnfoldAttain

/-!
# Trial: When the likelihoods in a model's tree are the probabilities of the model

The tree resolves ambiguity per history; the core's path law `pathLaw` reads a state policy, so
it resolves ambiguity per draw, as a function `k e y` of the event type and the pre-event state.
This file says when the two agree:

* `like_treeView_const`: for a resolution per draw, the likelihood in the tree view is the
  probability under the core's path law of the closing policy `closeStep … k`;
* `like_treeView_of_no_ambiguity`: without event types of the ambiguity agent this holds for
  every resolution of the tree;
* `range_like_treeView_treeShaped`: on a tree-shaped model (every state is reached by at most
  one history) the likelihoods in the tree, over all its resolutions, are the probabilities
  under the core's path law, over all resolutions per draw.

`Trial/Resp/UnfoldPerState.lean` shows that the last statement fails for general models.
-/

namespace SafeAgents.Resp

section Core

variable {S : GameSig} {X K : Type} [Field K] (G : EventGameForm S X K) (opened : S.M → Bool)
  (π : Profile S K) (occ : List S.Label) (κ : Responsibility.Profile (treeSig S occ))

omit [Field K] in
/-- an expectation reads the charged points only.

* `K`, `[Semiring K]`: the scalars and their arithmetic
* `α`: the points
* `d`: the weighted list
* `f`, `g`: two functions
* `h`: the hypothesis that they agree at every point of non-zero weight

The result is `d.expect f = d.expect g`. -/
theorem expect_congr_charges [Semiring K] {α : Type} (d : FinDist K α) {f g : α → K}
    (h : ∀ a, d.Charges a → f a = g a) : d.expect f = d.expect g :=
  FinDist.expect_congr _ _ _ fun p hp hw => h p.1 ⟨p.2, hp, hw⟩

/-- the closing policy reads the resolution at draws of the ambiguity agent only.

* `S`, `X`, `K`, `[Field K]`, `G`, `opened`, `π`, `occ`, `κ`: as in `closeStep`
* `k`, `k'`: two resolutions of ambiguity per draw
* `e`, `y`: the draw
* `h`: the hypothesis that they agree at the draw if its owner is the ambiguity agent

The result is that the closing policies for `k` and for `k'` agree at the draw. -/
theorem closeStep_congr {k k' : S.E → X → ℕ} {e : S.E} {y : X}
    (h : S.kind (S.owner e) = .ambiguity → k e y = k' e y) :
    closeStep G opened π occ κ k e y = closeStep G opened π occ κ k' e y := by
  unfold closeStep
  split
  · rename_i hk
    rw [h hk]
  · rfl
  · rfl

/-- `pointAt` charges entries of the list only.

* `K`, `[Field K]`: the scalars and their arithmetic
* `α`: the entries
* `l`, `i`, `a`: the list, the position and a point
* `h`: the hypothesis that `pointAt l i` gives `a` a weight that is not zero

The result is `a ∈ l`. -/
theorem mem_of_charges_pointAt {α : Type} {l : List α} {i : ℕ} {a : α}
    (h : (pointAt l i : FinDist K α).Charges a) : a ∈ l := by
  unfold pointAt at h
  split at h
  · rename_i b hb
    rw [h.of_pure]
    exact List.mem_of_getElem? hb
  · obtain ⟨w, hw, -⟩ := h
    exact absurd hw List.not_mem_nil

/-- the closing policy charges actions of the menu only.

* `S`, `X`, `K`, `[Field K]`, `G`, `opened`, `π`, `occ`, `κ`, `k`: as in `closeStep`
* `hπ`: the hypothesis that `π` gives weight to actions of the menus only
* `e`, `y`, `a`: the draw and an action
* `h`: the hypothesis that the closing policy gives `a` a weight that is not zero

The result is `a ∈ G.menuAt e y`. -/
theorem closeStep_mem_menu (hπ : π.OnMenu) {k : S.E → X → ℕ} {e : S.E} {y : X} {a : S.A}
    (h : (closeStep G opened π occ κ k e y).Charges a) : a ∈ G.menuAt e y := by
  unfold closeStep at h
  split at h
  · exact mem_of_charges_pointAt h
  · exact mem_of_charges_pointAt h
  · split at h
    · split at h
      · exact mem_of_charges_pointAt h
      · obtain ⟨w, hw, -⟩ := h
        exact absurd hw List.not_mem_nil
    · split at h
      · exact mem_of_charges_pointAt h
      · exact hπ _ _ _ h

/-- **a resolution per history that agrees with one per draw on the histories from `x₀`** gives
the same probabilities.

* `S`, `X`, `K`, `[Field K]`, `G`, `opened`, `π`, `occ`, `κ`: as in `closedLike`
* `hπ`: the hypothesis that `π` gives weight to actions of the menus only
* `x₀`: the start state
* `ρ`, `k`: the resolutions per history and per draw
* `hk`: the hypothesis that they agree at every draw of the ambiguity agent after a history from
  `x₀`
* `ε`, `[DecidablePred ε]`: the outcome set and its decision
* `n`: the fuel
* `h`: the history so far
* `x`: the state

For a fuel `n` and a history `h` from `x₀` that ends at `x` (the unnamed arguments), the result
is that `closedLike` from `(h, x)` is the same for `ρ` (read after `h`) and for `k`. -/
theorem closedLike_congr_hist (hπ : π.OnMenu) (x₀ : X) (ρ : HistRes S X) (k : S.E → X → ℕ)
    (hk : ∀ h p, G.IsHistory x₀ h → (G.pre (EventGameForm.endState x₀ h)).Charges p →
      S.kind (S.owner p.1) = .ambiguity → ρ h p.1 p.2 = k p.1 p.2)
    (ε : List (Move S X) → Prop) [DecidablePred ε] :
    ∀ (n : ℕ) (h : List (Move S X)) (x : X), G.IsHistory x₀ h →
      EventGameForm.endState x₀ h = x →
        closedLike G opened π occ κ ε (fun h' => ρ (h ++ h')) n h x =
          closedLike G opened π occ κ ε (fun _ => k) n h x
  | 0, h, x, _, _ => by rw [closedLike_zero, closedLike_zero]
  | n + 1, h, x, hh, hx => by
      by_cases ht : G.isTerminal x = true
      · rw [closedLike_terminal _ _ _ _ _ _ _ _ _ ht, closedLike_terminal _ _ _ _ _ _ _ _ _ ht]
      rw [closedLike_succ _ _ _ _ _ _ _ _ _ ht, closedLike_succ _ _ _ _ _ _ _ _ _ ht]
      refine expect_congr_charges _ fun p hp => ?_
      have hstep : closeStep G opened π occ κ (ρ (h ++ [])) p.1 p.2 =
          closeStep G opened π occ κ k p.1 p.2 :=
        closeStep_congr G opened π occ κ fun ha => by
          rw [List.append_nil]
          exact hk h p hh (hx ▸ hp) ha
      rw [hstep]
      refine expect_congr_charges _ fun a ha => ?_
      refine expect_congr_charges _ fun x' hx' => ?_
      have hrec := closedLike_congr_hist hπ x₀ ρ k hk ε n (h ++ [⟨x, p.1, p.2, a, x'⟩]) x'
        (isHistory_snoc G h x₀ _ hh hx.symm
          ⟨hp, closeStep_mem_menu G opened π occ κ hπ ha, hx'⟩)
        (by simp [EventGameForm.endState])
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hrec

end Core

/-! ### When the resolution per history is one per draw -/

section Agree

variable {S : GameSig} {X K : Type} [Field K] [LinearOrder K] (G : EventGameForm S X K)
  (opened : S.M → Bool) (π : Profile S K)

/-- on a tree-shaped model a draw determines the history before it.

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the weights
* `G`: the finite model
* `hG`: the hypothesis that `G` is well formed
* `x₀`: the start state
* `hT`: the hypothesis that every state is reached by at most one history from `x₀`
* `h`, `h'`, `hh`, `hh'`: two histories from `x₀`
* `p`, `hp`, `hp'`: a draw of non-zero weight after both histories

The result is `h = h'`. -/
theorem draw_unique (hG : G.WF) {x₀ : X} (hT : G.TreeShaped x₀) {h h' : List (Move S X)}
    (hh : G.IsHistory x₀ h) (hh' : G.IsHistory x₀ h') {p : S.E × X}
    (hp : (G.pre (EventGameForm.endState x₀ h)).Charges p)
    (hp' : (G.pre (EventGameForm.endState x₀ h')).Charges p) : h = h' := by
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hG.menu_ok _ p hp).1
  obtain ⟨x', hx'⟩ := exists_charges_of_mass (hG.land_prob _ p hp a ha).2
  have h1 := isHistory_snoc G h x₀ ⟨EventGameForm.endState x₀ h, p.1, p.2, a, x'⟩ hh rfl
    ⟨hp, ha, hx'⟩
  have h2 := isHistory_snoc G h' x₀ ⟨EventGameForm.endState x₀ h', p.1, p.2, a, x'⟩ hh' rfl
    ⟨hp', ha, hx'⟩
  exact List.append_inj_left' (hT _ _ h1 h2 (by simp [EventGameForm.endState])) rfl

/-- **on a tree-shaped model every resolution of ambiguity per history is one per draw** (question
B6; the claim in the docstring of the core's `TreeShaped`).

* `S`, `X`, `K`: the signature, the states and the scalars of `G`
* `[Field K]`, `[LinearOrder K]`: the arithmetic and the order of the weights
* `G`: the finite model
* `opened`: the opened movers
* `π`: the profile of the closed movers
* `hG`: the hypothesis that `G` is well formed
* `hπ`: the hypothesis that `π` gives weight to actions of the menus only
* `x₀`: the start state
* `hT`: the hypothesis that every state is reached by at most one history from `x₀`
* `ρ`: the resolution of ambiguity per history

The result is a resolution `k` per draw (event type and pre-event state) that gives, for every
list `occ` of labels, every pure profile `κ`, every outcome set `ε` and every fuel `n`, the same
probability `closedLike … κ ε · n [] x₀` as `ρ`. -/
theorem closedLike_treeShaped (hG : G.WF) (hπ : π.OnMenu) {x₀ : X} (hT : G.TreeShaped x₀)
    (ρ : HistRes S X) :
    ∃ k : S.E → X → ℕ, ∀ (occ : List S.Label) (κ : Responsibility.Profile (treeSig S occ))
      (ε : List (Move S X) → Prop) [DecidablePred ε] (n : ℕ),
      closedLike G opened π occ κ ε ρ n [] x₀ =
        closedLike G opened π occ κ ε (fun _ => k) n [] x₀ := by
  classical
  refine ⟨fun e y => if hex : ∃ h, G.IsHistory x₀ h ∧
      (G.pre (EventGameForm.endState x₀ h)).Charges (e, y) then ρ hex.choose e y else 0,
    fun occ κ ε _ n => ?_⟩
  refine closedLike_congr_hist G opened π occ κ hπ x₀ ρ _ (fun h p hh hp _ => ?_) ε n [] x₀
    trivial rfl
  have hex : ∃ h, G.IsHistory x₀ h ∧
      (G.pre (EventGameForm.endState x₀ h)).Charges (p.1, p.2) := ⟨h, hh, hp⟩
  rw [dite_eq_left hex, draw_unique G hG hT hh hex.choose_spec.1 hp hex.choose_spec.2]

variable [DecidableEq K] [DecidableEq X] (ε : List (Move S X) → Prop) [DecidablePred ε]

/-- **for a resolution of ambiguity per draw the likelihood in the tree view is the probability
under the core's path law** of the closing policy.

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
* `k`: the resolution of ambiguity per draw, a position in the menu

The result is `like (treeView …) (treeRes … (fun _ => k)) = P_{x₀}[ε]` for the path law
`G.pathLawFrom (closeStep … κ k) x₀`. -/
theorem like_treeView_const (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X) (Gr : Responsibility.Group S.M)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) (k : S.E → X → ℕ) :
    Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε κ κ (treeView G opened π x₀)
        (treeRes G opened π (occLabels G opened x₀) (G.rank x₀) (fun _ => k) [] x₀) =
      (G.pathLawFrom (closeStep G opened π (occLabels G opened x₀) κ k) x₀).expect fun H =>
        if ε H then 1 else 0 := by
  rw [like_treeView_profile G opened π ε hG hπ x₀ Gr κ (fun _ => k), closedLike_const]
  rfl

/-- **without event types of the ambiguity agent the likelihood in the tree view is the
probability under the core's path law**, for every resolution of the tree.

* `S`, `X`, `K`, `G`, `opened`, `π`, `ε`, `hG`, `hπ`, `x₀`, `Gr`, `κ`: as in
  `like_treeView_const`
* `hA`: the hypothesis that no event type is owned by the ambiguity agent
* `r`: a resolution of the ambiguity of the tree (there is none to resolve)
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is `like (treeView …) r = P_{x₀}[ε]` for the path law of the closing policy. -/
theorem like_treeView_of_no_ambiguity (hG : G.WF) (hπ : π.IsPolicy) (x₀ : X)
    (Gr : Responsibility.Group S.M)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀)))
    (hA : ∀ e, S.kind (S.owner e) ≠ .ambiguity)
    (r : Responsibility.Res (treeView G opened π x₀)) :
    Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε κ κ
        (treeView G opened π x₀) r =
      (G.pathLawFrom (closeStep G opened π (occLabels G opened x₀) κ fun _ _ => 0) x₀).expect
        fun H => if ε H then 1 else 0 := by
  obtain ⟨ρ, rfl⟩ := treeRes_surj G opened π _ hG _ [] x₀ r
  have h1 := like_treeView_profile G opened π ε hG hπ x₀ Gr κ ρ
  have h2 := closedLike_congr_hist G opened π (occLabels G opened x₀) κ hπ.onMenu x₀ ρ
    (fun _ _ => 0) (fun _ p _ _ ha => absurd ha (hA p.1)) ε (G.rank x₀) [] x₀ trivial rfl
  exact h1.trans (h2.trans (by rw [closedLike_const]; rfl))

/-- **on a tree-shaped model the likelihoods in the tree view, over all resolutions of the tree,
are the probabilities under the core's path law, over all resolutions per draw** (question B6).

* `S`, `X`, `K`, `G`, `opened`, `π`, `ε`, `hG`, `hπ`, `x₀`, `Gr`, `κ`: as in
  `like_treeView_const`
* `hT`: the hypothesis that every state is reached by at most one history from `x₀`
* `[Field K]`, `[LinearOrder K]`, `[DecidableEq K]`, `[DecidableEq X]`: the arithmetic and the
  order of the weights, and equality tests
* `[DecidablePred ε]`: the decision of the outcome set

The result is `{like (treeView …) r | r} = {P_{x₀}[ε] under closeStep … κ k | k}`. -/
theorem range_like_treeView_treeShaped (hG : G.WF) (hπ : π.IsPolicy) {x₀ : X}
    (hT : G.TreeShaped x₀) (Gr : Responsibility.Group S.M)
    (κ : Responsibility.Profile (treeSig S (occLabels G opened x₀))) :
    (Set.range fun r : Responsibility.Res (treeView G opened π x₀) =>
      Responsibility.like (treeOwner S (occLabels G opened x₀)) Gr ε κ κ
        (treeView G opened π x₀) r) =
      Set.range fun k : S.E → X → ℕ =>
        (G.pathLawFrom (closeStep G opened π (occLabels G opened x₀) κ k) x₀).expect fun H =>
          if ε H then 1 else 0 := by
  ext v
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨ρ, rfl⟩ := treeRes_surj G opened π _ hG _ [] x₀ r
    obtain ⟨k, hk⟩ := closedLike_treeShaped G opened π hG hπ.onMenu hT ρ
    refine ⟨k, ?_⟩
    have h1 := like_treeView_profile G opened π ε hG hπ x₀ Gr κ ρ
    exact ((h1.trans (hk _ κ ε _)).trans (by rw [closedLike_const]; rfl)).symm
  · rintro ⟨k, rfl⟩
    exact ⟨_, like_treeView_const G opened π ε hG hπ x₀ Gr κ k⟩

end Agree

end SafeAgents.Resp
