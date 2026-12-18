import SafeAgents.Power.Metrics
import SafeAgents.Models.Humans
import SafeAgents.Models.World
import SafeAgents.Models.GoalSets

/-!
# The state-wise minimum is a lower bound of the capability under a policy

The repaired form of the statement `gacMinOver_le_profile` of the robot-policy bases
(`notes/robot-policy-bases.md`; rulings 65 and 112): the capability with the action stage of the
modeller's own movers replaced by the minimum over their menus is at most the capability under
every own profile that is a policy, when both sides close the model with the same profile and the
believed players' policy is a policy.  As stated in `Trial/Power/Bases.lean` the comparison is
false (`not_gacMinOver_le_profile` there): the left side lets chance and the ambiguity agent
follow an arbitrary profile.  Added in Phase A (plan task 3.8 (b)); the helpers have the prefix
`domQB`.

* `EventGameForm.domQB_withChoice_min_le`: on a well-formed form, with weights that are not
  negative and a state policy that is a policy at the draws, the staged recursion of GAC with the
  minimum over the menus of a group of movers is at most the one under the policy, at every state
  (by induction on the rank).
* `gacMinOver_le_profile_same`: the repaired statement.
-/

namespace SafeAgents

namespace FinDist

variable {α K : Type}

/-- **Monotonicity of the expectation** under a weighted list with weights that are not
negative: if `f ≤ g` at every charged point, then `E_d[f] ≤ E_d[g]`.

* `α`: the points
* `K`: the scalars
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: `K` is an ordered semiring
* `d`: the weighted list
* `hd`: `d` has no negative weight
* `f`, `g`: the two integrands
* `h`: `f a ≤ g a` at every point `a` that `d` charges

The result is `d.expect f ≤ d.expect g`. -/
theorem domQB_expect_mono [Semiring K] [PartialOrder K] [IsOrderedRing K] (d : FinDist K α)
    (hd : d.NonNeg) (f g : α → K) (h : ∀ a, d.Charges a → f a ≤ g a) :
    d.expect f ≤ d.expect g := by
  obtain ⟨L⟩ := d
  induction L with
  | nil => simp [expect]
  | cons e L ih =>
    simp only [expect, List.map_cons, List.sum_cons, smul_eq_mul]
    have he : 0 ≤ e.2 := hd e (by simp)
    apply add_le_add
    · by_cases h0 : e.2 = 0
      · simp [h0]
      · exact mul_le_mul_of_nonneg_left (h e.1 ⟨e.2, by simp, h0⟩) he
    · exact ih (fun p hp => hd p (by simp [hp]))
        (fun a ⟨w, hw, hw0⟩ => h a ⟨w, by simp [hw], hw0⟩)

/-- **The expectation of a constant** is the mass times the constant.

* `α`: the points
* `K`: the scalars
* `[Semiring K]`: the scalars form a semiring
* `d`: the weighted list
* `c`: the constant

The result is `E_d[c] = d.mass * c`. -/
theorem domQB_expect_const_mul [Semiring K] (d : FinDist K α) (c : K) :
    d.expect (fun _ => c) = d.mass * c := by
  obtain ⟨L⟩ := d
  induction L with
  | nil => simp [expect, mass]
  | cons e L ih =>
    simp only [expect, mass, List.map_cons, List.sum_cons, smul_eq_mul] at ih ⊢
    rw [ih, add_mul]

end FinDist

/-- **A fold with the minimum** is at most its start and at most every folded value.

* `γ`: the values, linearly ordered
* `β`: the folded elements
* `[LinearOrder γ]`: the order of the values (for `min`)
* `q`: the value of each element
* `l`: the list folded
* `i`: the start of the fold

The result is the conjunction: the fold is at most `i`, and at most `q b` for every `b` of `l`. -/
theorem domQB_foldl_min_le {γ β : Type} [LinearOrder γ] (q : β → γ) :
    ∀ (l : List β) (i : γ), l.foldl (fun acc b => min acc (q b)) i ≤ i ∧
      ∀ b ∈ l, l.foldl (fun acc b => min acc (q b)) i ≤ q b
  | [], i => ⟨le_rfl, by simp⟩
  | c :: l, i => by
    obtain ⟨h1, h2⟩ := domQB_foldl_min_le q l (min i (q c))
    refine ⟨h1.trans (min_le_left _ _), ?_⟩
    intro b hb
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1.trans (min_le_right _ _)
    · exact h2 b hb

namespace EventGameForm

variable {S : GameSig} {X K : Type}

/-- **The minimum over the menus is at most the policy, state by state**: on a well-formed form,
with weights that are not negative and a state policy `σ` that is a policy at the draws, the
value of the staged recursion of GAC in which the action stage of the movers in `who` is the
minimum over their menus is at most the value of the staged recursion under `σ`.  By induction on
the rank: at a draw of a mover in `who` the minimum is at most every action's value, hence at
most their mean under the probability `σ`; at the other draws both sides are means under `σ`.

* `S`, `X`, `K`: the signature, the states and the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `G`: the event game form
* `hG`: the laws of `G` (`G.WF`)
* `w`: the weight of every move
* `hw`: no move has a negative weight
* `σ`: the state policy
* `hσ`: `σ` is a policy at the draws of `G`
* `who`: the movers whose action stage is the minimum over their menus
* `g`: the reach goal, the indicator of its set of states
* `cont`: the continuation value at terminal states
* `x`: the state

The result is that inequality of the two values at `x`. -/
theorem domQB_withChoice_min_le [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (G : EventGameForm S X K) (hG : G.WF) (w : Move S X → K) (hw : ∀ m, 0 ≤ w m)
    (σ : StatePolicy S X K) (hσ : σ.IsPolicyAtDraws G) (who : S.M → Bool) (g : X → Bool)
    (cont : X → K) (x : X) :
    ((G.gacStaged w σ g cont).withChoice who min).value 0 x
      ≤ (G.gacStaged w σ g cont).value 0 x := by
  induction hn : G.rank x using Nat.strong_induction_on generalizing x with
  | _ k ih =>
  rw [Staged.value_eq hG.rank_lt
      (Staged.withChoice_local (G.gacStaged_local w σ hσ.onMenu g cont) who min),
    Staged.value_eq hG.rank_lt (G.gacStaged_local w σ hσ.onMenu g cont)]
  generalize ((G.gacStaged w σ g cont).withChoice who min).value 0 = vm at ih ⊢
  generalize (G.gacStaged w σ g cont).value 0 = v at ih ⊢
  simp only [Staged.step, Staged.withChoice, gacStaged, Staged.linear]
  refine add_le_add le_rfl ?_
  apply FinDist.domQB_expect_mono _ (hG.pre_nonneg x)
  intro p hp
  have hL : ∀ a ∈ G.menuAt p.1 p.2,
      ((G.land p.1 p.2 a).expect fun x' =>
        w ⟨x, p.1, p.2, a, x'⟩ • (if G.hit g ⟨x, p.1, p.2, a, x'⟩ then (1 : K) else 0) +
          (w ⟨x, p.1, p.2, a, x'⟩ * if G.hit g ⟨x, p.1, p.2, a, x'⟩ then 0 else 1) • vm x')
      ≤ ((G.land p.1 p.2 a).expect fun x' =>
        w ⟨x, p.1, p.2, a, x'⟩ • (if G.hit g ⟨x, p.1, p.2, a, x'⟩ then (1 : K) else 0) +
          (w ⟨x, p.1, p.2, a, x'⟩ * if G.hit g ⟨x, p.1, p.2, a, x'⟩ then 0 else 1) • v x') := by
    intro a ha
    apply FinDist.domQB_expect_mono _ (hG.land_prob x p hp a ha).1
    intro x' hx'
    refine add_le_add le_rfl ?_
    rw [smul_eq_mul, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left
    · exact ih _ (by rw [← hn]; exact hG.rank_lt ⟨x, p.1, p.2, a, x'⟩ ⟨hp, ha, hx'⟩) x' rfl
    · exact mul_nonneg (hw _) (by split_ifs <;> norm_num)
  have hne := (hG.menu_ok x p hp).1
  have hprob := hσ.prob x p hp hne
  have hon : ∀ a, (σ p.1 p.2).Charges a → a ∈ G.menuAt p.1 p.2 := hσ.onMenu _ _
  split_ifs with hwho
  · generalize G.menuAt p.1 p.2 = menu at hne hL hon
    cases menu with
    | nil => exact absurd rfl hne
    | cons a l =>
      simp only
      obtain ⟨h1, h2⟩ := domQB_foldl_min_le (fun b => (G.land p.1 p.2 b).expect fun x' =>
        w ⟨x, p.1, p.2, b, x'⟩ • (if G.hit g ⟨x, p.1, p.2, b, x'⟩ then (1 : K) else 0) +
          (w ⟨x, p.1, p.2, b, x'⟩ * if G.hit g ⟨x, p.1, p.2, b, x'⟩ then 0 else 1) • vm x') l
        ((G.land p.1 p.2 a).expect fun x' =>
        w ⟨x, p.1, p.2, a, x'⟩ • (if G.hit g ⟨x, p.1, p.2, a, x'⟩ then (1 : K) else 0) +
          (w ⟨x, p.1, p.2, a, x'⟩ * if G.hit g ⟨x, p.1, p.2, a, x'⟩ then 0 else 1) • vm x')
      set m := List.foldl _ _ l with hm
      have hle : ∀ b ∈ a :: l, m ≤ (G.land p.1 p.2 b).expect fun x' =>
          w ⟨x, p.1, p.2, b, x'⟩ • (if G.hit g ⟨x, p.1, p.2, b, x'⟩ then (1 : K) else 0) +
            (w ⟨x, p.1, p.2, b, x'⟩ * if G.hit g ⟨x, p.1, p.2, b, x'⟩ then 0 else 1) • vm x' :=
        fun b hb => by
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h1
        · exact h2 b hb
      calc m = (σ p.1 p.2).expect fun _ => m := by
              rw [FinDist.domQB_expect_const_mul, hprob.2, one_mul]
        _ ≤ _ := by
          apply FinDist.domQB_expect_mono _ hprob.1
          intro b hb
          exact (hle b (hon b hb)).trans (hL b (hon b hb))
  · apply FinDist.domQB_expect_mono _ hprob.1
    intro a ha
    exact hL a (hon a ha)

end EventGameForm

/-- **the state-wise minimum is a lower bound of the capability under a policy** (ruling 65; the
repair, by ruling 112, of `gacMinOver_le_profile` of `Trial/Power/Bases.lean`, which is false as
stated): when both sides close the model with the same profile `σ`, a policy, and the believed
players' policy `π_H(a)` of `h` is a policy, the capability with the action stage of the
modeller's own movers replaced by the minimum over their menus is at most the capability under
`σ`.

In a formula: `C_min(x) ≤ C_σ(x)`, where `C_min` is `gacMinOver` and `C_σ` is `gac`, both under
the closed policy `H.aimed W σ h a`, with the weight `w`, the reach goal `tg` and continuation 0
at terminal states.

* `K`: the scalars
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `S`: the signature of the game (movers, event types, information states, actions)
* `Γ`, `A`, `X`: the goal labels, the aims and the states
* `W`: the world model, whose event game form is evaluated
* `H`: the modeller's record of the other players, with goal sets as goal families
* `w`: the weight of every move (the metric's discounting)
* `σ`: the profile of the movers that are not believed, on both sides; on the left the minimum
  replaces the action stage of the own movers
* `h`: the human whose aim is conditioned on
* `a`: the aim of `h`
* `tg`: the reach goal, the indicator of its set of states
* `x`: the state at which the two capabilities are compared
* `hW`: the world model satisfies its laws (`WorldModel.WF`)
* `hw`: no move has a negative weight
* `hσ`: `σ` is a policy (only menu actions, a probability where the menu is not empty)
* `hH`: the believed players' policy `H.cond h a` is a policy on the believed players

The result: the minimum-based capability at `x` is at most the capability under `σ`. -/
theorem gacMinOver_le_profile_same {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {S : GameSig} {Γ A X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ A X K) A X K)
    (w : Move S X → K) (σ : Profile S K) (h : S.M) (a : A) (tg : X → Bool) (x : X)
    (hW : W.WF) (hw : ∀ m, 0 ≤ w m) (hσ : σ.IsPolicy)
    (hH : (H.cond h a).IsPolicyOn W.toEventGameForm H.believed) :
    W.toEventGameForm.gacMinOver H.own w (H.aimed W.toEventGameForm σ h a) tg (fun _ => 0) x
      ≤ W.toEventGameForm.gac w (H.aimed W.toEventGameForm σ h a) tg (fun _ => 0) x := by
  unfold EventGameForm.gacMinOver EventGameForm.gac
  split_ifs
  · exact le_rfl
  · rw [← EventGameForm.gacStaged_value]
    exact EventGameForm.domQB_withChoice_min_le _ hW.form w hw _
      (W.toEventGameForm.closeWith_isPolicy H.own hσ hH) _ _ _ x

end SafeAgents
