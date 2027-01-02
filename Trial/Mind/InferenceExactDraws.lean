import SafeAgents.Mind.InferenceRealJensen
import Trial.Mind.InferenceTower

/-!
# Exact beliefs at own draws are conditional laws

`Mind.ExactAtDraws` says that a belief can be used in place of the pre-event state at each of the
agent's own draws.  This file identifies that predicate with the ordinary posterior condition:
for every label and event type, the belief is a posterior of the corresponding fibre of the own-draw
law.  The equivalence needs no probability, nonnegativity or well-formedness hypothesis; those are
needed only when one wants to construct the posterior by normalisation.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D L : Type}

/-- **The posterior form of exactness at one own draw**.  For each label `l` and event type `e`,
`bel l e` is a posterior of the pre-event-state image of the part of the `k`-th own-draw law whose
label and event type are `(l, e)`.

* `S`, `X`, `K`, `D`, `L`: the signature, states, scalars, waiting laws and labels
* `[Semiring K]`, `[DecidableEq L]`: the arithmetic and the label equality test
* `G`, `σ`, `r`, `n`, `x₀`, `k`: the form, closed policy, agent, search horizon, start and draw index
* `lab`, `bel`: the label of a draw and the belief given its label and event type

The result is a proposition about conditional laws, with no normalisation or positivity hypothesis.
-/
def DrawPosterior [Semiring K] [DecidableEq L] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (r : S.M) (n : ℕ) (x₀ : X) (k : ℕ)
    (lab : S.E × X → L) (bel : L → S.E → FinDist K X) : Prop :=
  ∀ l e, IsPosteriorOf (bel l e).toFinsupp
    (Meas.map Prod.snd (fibre (fun p : S.E × X => (lab p, p.1))
      (ownDrawLaw G σ r n x₀ k).toFinsupp (l, e)))

/-- **A posterior at every own draw gives `ExactAtDraws`**.  This is the tower law applied to the
label `(lab p, p.1)` and the pre-event-state projection.

* `S`, `X`, `K`, `D`, `L`: as in `DrawPosterior`
* `[CommSemiring K]`, `[DecidableEq L]`: commutative arithmetic and the label equality test
* `G`, `σ`, `r`, `n`, `x₀`, `T`, `lab`, `bel`: as in `ExactAtDraws`
* `h`: the posterior condition at every draw below `T`

The result is `ExactAtDraws G σ r n x₀ T lab bel`, for every value module and integrand.
-/
theorem exactAtDraws_of_drawPosterior [CommSemiring K] [DecidableEq L]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (n : ℕ)
    (x₀ : X) (T : ℕ) (lab : S.E × X → L) (bel : L → S.E → FinDist K X)
    (h : ∀ k < T, DrawPosterior G σ r n x₀ k lab bel) :
    ExactAtDraws G σ r n x₀ T lab bel := by
  intro k hk V _ _ φ
  have ht := expect_tower (ownDrawLaw G σ r n x₀ k).toFinsupp
    (fun p : S.E × X => (lab p, p.1)) Prod.snd
    (fun q : L × S.E => (bel q.1 q.2).toFinsupp) (fun q => h k hk q.1 q.2)
    (fun q : L × S.E => φ q.1 q.2)
  simpa only [FinDist.expect_toFinsupp] using ht

end Mind
end SafeAgents

namespace SafeAgents
namespace Mind

variable {S : GameSig} {X K D L : Type}

private theorem expect_ite_fibre [CommSemiring K] [DecidableEq L]
    (j : Meas K (S.E × X)) (lab : S.E × X → L) (l : L) (f : S.E × X → K) :
    Meas.expect j (fun p => if lab p = l then f p else 0) =
      Meas.expect (fibre lab j l) f := by
  classical
  simp only [Meas.expect, fibre, Finsupp.sum, Finsupp.support_filter, Finsupp.filter_apply]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : lab p = l <;> simp [h]

private theorem expect_indicator [CommSemiring K] [DecidableEq X] (d : Meas K X) (y : X) :
    Meas.expect d (fun y' => if y' = y then (1 : K) else 0) = d y := by
  classical
  rw [Meas.expect_eq_linearCombination]
  simp [Finsupp.linearCombination_apply]
  intro h
  exact h.symm

private theorem expect_draw_indicator [CommSemiring K] [DecidableEq L] [DecidableEq X]
    (j : Meas K (S.E × X)) (lab : S.E × X → L) (l : L) (e : S.E) (y : X) :
    Meas.expect j (fun p => if (lab p, p.1) = (l, e) ∧ p.2 = y then (1 : K) else 0) =
      Meas.map Prod.snd (fibre (fun p : S.E × X => (lab p, p.1)) j (l, e)) y := by
  let lab' : S.E × X → L × S.E := fun p => (lab p, p.1)
  calc
    _ = Meas.expect (fibre lab' j (l, e)) (fun p => if p.2 = y then (1 : K) else 0) := by
      simpa only [ite_and] using
        (expect_ite_fibre j lab' (l, e) (fun p => if p.2 = y then (1 : K) else 0))
    _ = Meas.expect (Meas.map Prod.snd (fibre lab' j (l, e)))
        (fun y' => if y' = y then (1 : K) else 0) := by
      rw [Meas.expect_map]
    _ = _ := expect_indicator _ _

private theorem expect_belief_indicator [CommSemiring K] [DecidableEq L] [DecidableEq X]
    (j : Meas K (S.E × X)) (lab : S.E × X → L) (bel : L → S.E → FinDist K X)
    (l : L) (e : S.E) (y : X) :
    Meas.expect j (fun p => Meas.expect (bel (lab p) p.1).toFinsupp
      (fun y' => if (lab p, p.1) = (l, e) ∧ y' = y then (1 : K) else 0)) =
      Meas.mass (fibre (fun p : S.E × X => (lab p, p.1)) j (l, e)) * (bel l e).toFinsupp y := by
  have hi : ∀ p : S.E × X, Meas.expect (bel (lab p) p.1).toFinsupp
      (fun y' => if (lab p, p.1) = (l, e) ∧ y' = y then (1 : K) else 0) =
        if (lab p, p.1) = (l, e) then (bel l e).toFinsupp y else 0 := by
    intro p
    by_cases h : (lab p, p.1) = (l, e)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      simpa using expect_indicator (bel (lab p) p.1).toFinsupp y
    · have hz : (fun y' => if (lab p, p.1) = (l, e) ∧ y' = y then (1 : K) else 0) =
          fun _ => 0 := by
        funext y'
        simp [h]
      rw [hz, expect_const_meas, smul_zero]
      simp [h]
  rw [Meas.expect_congr (fun p _ => hi p)]
  let lab' : S.E × X → L × S.E := fun p => (lab p, p.1)
  rw [show (fun p : S.E × X => if (lab p, p.1) = (l, e) then (bel l e).toFinsupp y else 0) =
    (fun p => if lab' p = (l, e) then (bel l e).toFinsupp y else 0) from rfl]
  rw [expect_ite_fibre, expect_const_meas, smul_eq_mul]

/-- **`ExactAtDraws` implies the posterior condition at every own draw**.  The converse of
`exactAtDraws_of_drawPosterior` uses scalar indicators of one label, event type and pre-event state.

* `S`, `X`, `K`, `D`, `L`: as in `DrawPosterior`
* `[CommSemiring K]`, `[DecidableEq L]`, `[DecidableEq X]`: commutative arithmetic and the equality
  tests needed for the indicators
* `G`, `σ`, `r`, `n`, `x₀`, `T`, `lab`, `bel`: as in `ExactAtDraws`
* `hex`: the exactness hypothesis

The result is the posterior condition `DrawPosterior` at every draw below `T`; no positivity or
normalisation is required, including on fibres of mass zero.
-/
theorem drawPosterior_of_exactAtDraws [CommSemiring K] [DecidableEq L] [DecidableEq X]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (n : ℕ)
    (x₀ : X) (T : ℕ) (lab : S.E × X → L) (bel : L → S.E → FinDist K X)
    (hex : ExactAtDraws G σ r n x₀ T lab bel) :
    ∀ k < T, DrawPosterior G σ r n x₀ k lab bel := by
  intro k hk l e y
  have h := hex k hk (V := K) (fun l' e' y' =>
    if (l', e') = (l, e) ∧ y' = y then (1 : K) else 0)
  simp only [← FinDist.expect_toFinsupp] at h
  rw [expect_draw_indicator, expect_belief_indicator] at h
  rw [Meas.mass_map, mul_comm]
  exact h.symm

/-- **Exactness at own draws is exactly the posterior condition**.  This is the predicate bridge
between the module-valued expectation form of `ExactAtDraws` and conditional laws of the own-draw
measure.  It holds for every form, policy, horizon and labelling, with no well-formedness,
probability or nonnegativity assumption.

* `S`, `X`, `K`, `D`, `L`: as in `DrawPosterior`
* `[CommSemiring K]`, `[DecidableEq L]`, `[DecidableEq X]`: the arithmetic and equality tests of the
  two proofs
* `G`, `σ`, `r`, `n`, `x₀`, `T`, `lab`, `bel`: as in `ExactAtDraws`

The result is the equivalence between `ExactAtDraws` and the posterior condition at every draw below
`T`.
-/
theorem exactAtDraws_iff_drawPosterior [CommSemiring K] [DecidableEq L] [DecidableEq X]
    (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (n : ℕ)
    (x₀ : X) (T : ℕ) (lab : S.E × X → L) (bel : L → S.E → FinDist K X) :
    ExactAtDraws G σ r n x₀ T lab bel ↔
      ∀ k < T, DrawPosterior G σ r n x₀ k lab bel :=
  ⟨drawPosterior_of_exactAtDraws G σ r n x₀ T lab bel,
    exactAtDraws_of_drawPosterior G σ r n x₀ T lab bel⟩

end Mind
end SafeAgents

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D L : Type}

/-- **The unnormalised pre-event-state law in one own-draw fibre**.  This is the part of the `k`-th
own-draw law with label `l` and event type `e`, projected to the pre-event state.

* `S`, `X`, `K`, `D`, `L`: the signature, states, scalars, waiting laws and labels
* `[Semiring K]`, `[DecidableEq L]`: the arithmetic and label equality test
* `G`, `σ`, `r`, `n`, `x₀`, `k`, `lab`: the form, policy, agent, horizons, start, draw index and label
* `l`, `e`: the selected label and event type

The result is a finite weighted list on the pre-event states.
-/
def drawFibre [Semiring K] [DecidableEq L] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (r : S.M) (n : ℕ) (x₀ : X) (k : ℕ)
    (lab : S.E × X → L) (l : L) (e : S.E) : FinDist K X :=
  ((ownDrawLaw G σ r n x₀ k).filter fun p => decide ((lab p, p.1) = (l, e))).map Prod.snd

/-- The list form of `drawFibre` denotes exactly the measure fibre used by `DrawPosterior`.

* `S`, `X`, `K`, `D`, `L`: as in `drawFibre`
* `[Semiring K]`, `[DecidableEq L]`: the arithmetic and label equality test
* `G`, `σ`, `r`, `n`, `x₀`, `k`, `lab`, `l`, `e`: as in `drawFibre`

The result is the agreement of the list and measure forms.
-/
theorem drawFibre_toFinsupp [Semiring K] [DecidableEq L] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (r : S.M) (n : ℕ) (x₀ : X) (k : ℕ)
    (lab : S.E × X → L) (l : L) (e : S.E) :
    (drawFibre G σ r n x₀ k lab l e).toFinsupp =
      Meas.map Prod.snd (fibre (fun p : S.E × X => (lab p, p.1))
        (ownDrawLaw G σ r n x₀ k).toFinsupp (l, e)) := by
  classical
  rw [drawFibre, FinDist.toFinsupp_map, FinDist.toFinsupp_filter]
  congr 1
  ext p
  simp [fibre, Finsupp.filter_apply]

/-- **The normalised Bayes belief in one own-draw fibre**.  It is the conditional pre-event-state
law obtained by normalising `drawFibre`; on a fibre of mass zero it is the zero list, and the
posterior equation is vacuous there.

* `S`, `X`, `K`, `D`, `L`: as in `drawFibre`
* `[Field K]`, `[DecidableEq L]`: the scalar inverse and label equality test
* `G`, `σ`, `r`, `n`, `x₀`, `k`, `lab`, `l`, `e`: as in `drawFibre`

The result is the normalised conditional belief used at that label and event type.
-/
noncomputable def normalisedDrawBelief [Field K] [DecidableEq L] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (r : S.M) (n : ℕ) (x₀ : X) (k : ℕ)
    (lab : S.E × X → L) (l : L) (e : S.E) : FinDist K X :=
  normalise (drawFibre G σ r n x₀ k lab l e)

/-- **The normalised own-draw fibre belief is a posterior**.  Nonnegativity of the own-draw law is
the only hypothesis; no well-formedness or positive-mass assumption is needed.

* `S`, `X`, `K`, `D`, `L`: as in `normalisedDrawBelief`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq L]`: the ordered-field
  arithmetic and label equality test
* `G`, `σ`, `r`, `n`, `x₀`, `k`, `lab`, `l`, `e`: as in `normalisedDrawBelief`
* `hd`: the own-draw law is nonnegative

The result is precisely the `DrawPosterior` equation at `l` and `e`.
-/
theorem drawPosterior_normalisedDrawBelief [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq L] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (n : ℕ)
    (x₀ : X) (k : ℕ) (lab : S.E × X → L) (l : L) (e : S.E)
    (hd : (ownDrawLaw G σ r n x₀ k).NonNeg) :
    IsPosteriorOf (normalisedDrawBelief G σ r n x₀ k lab l e).toFinsupp
      (Meas.map Prod.snd (fibre (fun p : S.E × X => (lab p, p.1))
        (ownDrawLaw G σ r n x₀ k).toFinsupp (l, e))) := by
  rw [normalisedDrawBelief, ← drawFibre_toFinsupp]
  exact normalise_isPosteriorOf (FD.nonNeg_map _ (FD.nonNeg_filter _ hd))

/-- **A label records the own-draw index**.  At every draw charged by the `k`-th own-draw law, the
first component of `lab p` is `k`.  This is the additional information needed when one belief
function is used at all draw indices, as `ExactAtDraws` requires.

* `S`, `X`, `K`, `D`, `L`: the signature, states, scalars, waiting laws and remaining labels
* `[Semiring K]`: the arithmetic of the own-draw laws
* `G`, `σ`, `r`, `n`, `x₀`, `T`: the form, policy, agent, horizons and start
* `lab`: the label, with its first component recording the draw index

The result is a proposition about the charged draws only.
-/
def LabelsDrawIndex [Semiring K] (G : EventGameForm S X K D) (σ : StatePolicy S X K)
    (r : S.M) (n : ℕ) (x₀ : X) (T : ℕ) (lab : S.E × X → ℕ × L) : Prop :=
  ∀ k < T, ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p → (lab p).1 = k

/-- **The indexed normalised conditional belief**.  At label `l = (j, l₀)`, this is the normalised
fibre of the `j`-th own-draw law at the full label `l` and event type `e`.

* `S`, `X`, `K`, `D`, `L`: as in `LabelsDrawIndex`
* `[Field K]`, `[DecidableEq L]`: the scalar inverse and equality test of the remaining label
* `G`, `σ`, `r`, `n`, `x₀`, `lab`: the form, policy, agent, search horizon, start and indexed label
* `l`, `e`: the full label and event type

The result is one belief function independent of the draw at which it is evaluated; its first label
component selects the conditional law.
-/
noncomputable def indexedDrawBelief [Field K] [DecidableEq L] (G : EventGameForm S X K D)
    (σ : StatePolicy S X K) (r : S.M) (n : ℕ) (x₀ : X) (lab : S.E × X → ℕ × L)
    (l : ℕ × L) (e : S.E) : FinDist K X :=
  normalisedDrawBelief G σ r n x₀ l.1 lab l e

/-- **Indexed normalised conditional laws are exact at own draws**.  If the label records the draw
index, the belief at `(j, l₀)` is the posterior of the `j`-th own-draw fibre.  At the `k`-th draw,
labels with `j ≠ k` have zero fibre by `LabelsDrawIndex`, so their posterior equation is vacuous;
labels with `j = k` use `drawPosterior_normalisedDrawBelief`.

* `S`, `X`, `K`, `D`, `L`: as in `indexedDrawBelief`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq L]`: the ordered-field
  arithmetic and label equality test
* `G`, `σ`, `r`, `n`, `x₀`, `T`, `lab`: as in `ExactAtDraws`, with indexed labels
* `hindex`: the label records the own-draw index on every charged draw
* `hd`: every own-draw law below `T` is nonnegative

The result is `ExactAtDraws` for `indexedDrawBelief`.  This is the precise extra history information
needed to use one belief function at all draw indices; no such claim is made for an unindexed label.
-/
theorem exactAtDraws_indexedDrawBelief [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [DecidableEq L] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M) (n : ℕ)
    (x₀ : X) (T : ℕ) (lab : S.E × X → ℕ × L)
    (hindex : LabelsDrawIndex G σ r n x₀ T lab)
    (hd : ∀ k < T, (ownDrawLaw G σ r n x₀ k).NonNeg) :
    ExactAtDraws G σ r n x₀ T lab (indexedDrawBelief G σ r n x₀ lab) := by
  apply exactAtDraws_of_drawPosterior
  intro k hk l e
  by_cases hjk : l.1 = k
  · obtain ⟨j, l₀⟩ := l
    simp only at hjk
    subst j
    exact drawPosterior_normalisedDrawBelief G σ r n x₀ k lab (k, l₀) e (hd k hk)
  · have hf : fibre (fun p : S.E × X => (lab p, p.1))
        (ownDrawLaw G σ r n x₀ k).toFinsupp (l, e) = 0 := by
      ext p
      by_cases hp : (ownDrawLaw G σ r n x₀ k).toFinsupp p = 0
      · simp [fibre, Finsupp.filter_apply, hp]
      · simp only [fibre, Finsupp.filter_apply, Finsupp.zero_apply]
        split_ifs with hpl
        · have hc : (ownDrawLaw G σ r n x₀ k).Charges p :=
            FinDist.charges_of_mem_support (Finsupp.mem_support_iff.2 hp)
          have hi := hindex k hk p hc
          have hlab : lab p = l := congrArg Prod.fst hpl
          exfalso
          apply hjk
          rw [← hlab]
          exact hi
        · rfl
    simp [hf, IsPosteriorOf, Meas.map, Meas.mass]

end Mind
end SafeAgents

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D L : Type}

/-- **The own-draw laws are sub-probabilities in a well-formed model**.  The proof follows the
next-own-draw recursion: a list search is a sub-probability, and each successive own draw composes
it with the legal action and landing laws.

* `S`, `X`, `K`, `D`: the signature, states, scalars and waiting laws
* `[CommRing K]`, `[PartialOrder K]`, `[IsOrderedRing K]`, `[WaitWF D]`: the ordered arithmetic and
  well-formed waiting laws
* `G`, `σ`, `r`: the form, closed policy and agent
* `hG`, `hσ`: well-formedness of the form and legality of the policy at its draws
* `n`, `x₀`, `k`: the search horizon, start state and own-draw index

The result is that the `k`-th own-draw law is nonnegative and has mass at most one.
-/
theorem ownDrawLaw_isSubProb [CommRing K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    {G : EventGameForm S X K D} {σ : StatePolicy S X K} {r : S.M}
    (hG : G.WF) (hσ : σ.IsPolicyAtDraws G) (n : ℕ) (x₀ : X) (k : ℕ) :
    (ownDrawLaw G σ r n x₀ k).IsSubProb := by
  have hc : ∀ n x p, (ownDrawList G σ r n x).Charges p → ∃ x₁, (G.pre x₁).Charges p := by
    intro n
    induction n with
    | zero => rintro x p ⟨w, hw, -⟩; exact absurd hw (List.not_mem_nil)
    | succ n ih =>
      intro x p hp
      obtain ⟨m, hm, hp⟩ := FinDist.Charges.of_bind hp
      obtain ⟨-, hmv, -⟩ := G.moveLaw_charges hσ.onMenu hm
      split_ifs at hp with ho
      · obtain rfl := FinDist.Charges.of_pure hp
        exact ⟨m.src, hmv.1⟩
      · exact ih m.dst p hp
  have h1 : ∀ n x, (ownDrawList G σ r n x).IsSubProb := by
    intro n
    induction n with
    | zero => exact fun x => ⟨fun p hp => absurd hp (List.not_mem_nil), zero_le_one⟩
    | succ n ih =>
      intro x
      refine (G.moveLaw_isSubProb hG hσ x).bind fun p _ _ => ?_
      split_ifs
      · exact (FinDist.isProb_pure _).isSubProb
      · exact ih _
  have hlaw : ∀ k, (ownDrawLaw G σ r n x₀ k).IsSubProb ∧
      ∀ p, (ownDrawLaw G σ r n x₀ k).Charges p → ∃ x₁, (G.pre x₁).Charges p := by
    intro k
    induction k with
    | zero => exact ⟨h1 n x₀, hc n x₀⟩
    | succ k ih =>
      refine ⟨ih.1.bind fun p hp hp0 => ?_, fun p hp => ?_⟩
      · obtain ⟨x₁, hx₁⟩ := ih.2 p.1 ⟨p.2, hp, hp0⟩
        refine (hσ.prob x₁ p.1 hx₁ (hG.menu_ok x₁ p.1 hx₁).1).isSubProb.bind fun a ha ha0 => ?_
        exact (hG.land_prob x₁ p.1 hx₁ a.1 (hσ.onMenu _ _ _ ⟨a.2, ha, ha0⟩)).isSubProb.bind
          fun _ _ _ => h1 n _
      · obtain ⟨q, -, hp⟩ := FinDist.Charges.of_bind hp
        obtain ⟨a, -, hp⟩ := FinDist.Charges.of_bind hp
        obtain ⟨x', -, hp⟩ := FinDist.Charges.of_bind hp
        exact hc n x' p hp
  exact (hlaw k).1

/-- **Exact indexed Bayes beliefs in a well-formed model**.  This discharges the nonnegativity
hypothesis of `exactAtDraws_indexedDrawBelief` using `ownDrawLaw_isSubProb`.

* `S`, `X`, `K`, `D`, `L`: as in `exactAtDraws_indexedDrawBelief`
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[WaitWF D]`, `[DecidableEq L]`: the
  ordered-field arithmetic, waiting laws and label equality test
* `G`, `σ`, `r`, `n`, `x₀`, `T`, `lab`: the form, policy, agent, horizons, start and indexed label
* `hG`, `hσ`: well-formedness of the form and legality of the policy at its draws
* `hindex`: the label records the own-draw index on every charged draw

The result is `ExactAtDraws` for `indexedDrawBelief`, with no separate nonnegativity hypothesis.
-/
theorem exactAtDraws_indexedDrawBelief_of_wf [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [WaitWF D] [DecidableEq L] (G : EventGameForm S X K D) (σ : StatePolicy S X K) (r : S.M)
    (n : ℕ) (x₀ : X) (T : ℕ) (lab : S.E × X → ℕ × L) (hG : G.WF)
    (hσ : σ.IsPolicyAtDraws G) (hindex : LabelsDrawIndex G σ r n x₀ T lab) :
    ExactAtDraws G σ r n x₀ T lab (indexedDrawBelief G σ r n x₀ lab) :=
  exactAtDraws_indexedDrawBelief G σ r n x₀ T lab hindex
    (fun k _ => (ownDrawLaw_isSubProb hG hσ n x₀ k).1)

end Mind
end SafeAgents

namespace SafeAgents.Mind.UnindexedCounter

open EventGameForm

/-- The three states of the two-draw counterexample: the first pre-event state, the second, and the
terminal state. -/
inductive St
  | A
  | B
  | C
  deriving DecidableEq, Repr

/-- All three states, for the finite well-formedness checker. -/
instance : Enum St := ⟨[.A, .B, .C], fun x => by cases x <;> decide, by decide⟩

/-- A finite enumeration for kernel evaluation. -/
instance : Fintype St := Fintype.ofList [.A, .B, .C] (fun x => by cases x <;> decide)

/-- One player, one event type, one information state and one action. -/
abbrev sig : GameSig where
  M := Unit
  E := Unit
  B := Unit
  A := Unit
  kind _ := .player
  owner _ := ()
  menu _ _ := [()]

/-- The first own move goes from `A` to `B`, and the second from `B` to the terminal state `C`.
Every draw has the same event type and information state. -/
def form : EventGameForm sig St ℚ where
  info _ _ := ()
  pre x := match x with
    | .A => FinDist.pure ((), .A)
    | .B => FinDist.pure ((), .B)
    | .C => FinDist.zero
  land _ y _ := match y with
    | .A => FinDist.pure .B
    | .B => FinDist.pure .C
    | .C => FinDist.zero
  hold _ := WaitLaw.fixed 1
  wp _ _ := true
  rank x := match x with
    | .A => 2
    | .B => 1
    | .C => 0

/-- The sole-action policy. -/
def policy : StatePolicy sig St ℚ := fun _ _ => FinDist.pure ()

/-- The constant label: it does not record which own draw occurs. -/
def lab : Unit × St → ℕ × Unit := fun _ => (0, ())

/-- The finite form is well formed. -/
theorem form_wf : form.WF := form.wfB_iff.1 (by decide +kernel)

/-- The sole-action policy is legal at every draw. -/
theorem policy_atDraws : policy.IsPolicyAtDraws form := by
  constructor
  · intro e y a ha
    rw [FinDist.Charges.of_pure ha]
    exact List.mem_cons_self
  · intro x p hp hne
    exact FinDist.isProb_pure _

/-- The first own-draw law is concentrated at `((), A)`. -/
theorem draw_zero : ownDrawLaw form policy () 3 .A 0 = FinDist.pure ((), .A) := by
  apply FinDist.ext
  decide +kernel

/-- The second own-draw law is concentrated at `((), B)`. -/
theorem draw_one : ownDrawLaw form policy () 3 .A 1 = FinDist.pure ((), .B) := by
  apply FinDist.ext
  decide +kernel

/-- The first labelled fibre is the point mass at `A`. -/
theorem fibre_zero : drawFibre form policy () 3 .A 0 lab (0, ()) () = FinDist.pure .A := by
  rw [drawFibre, draw_zero]
  rfl

/-- The second labelled fibre is the point mass at `B`. -/
theorem fibre_one : drawFibre form policy () 3 .A 1 lab (0, ()) () = FinDist.pure .B := by
  rw [drawFibre, draw_one]
  rfl

/-- The constant label does not record the own-draw index. -/
theorem not_labelsDrawIndex : ¬ LabelsDrawIndex form policy () 3 .A 2 lab := by
  intro h
  have hc : (ownDrawLaw form policy () 3 .A 1).Charges ((), .B) := by
    rw [draw_one]
    exact FinDist.charges_pure _
  have hi := h 1 (by omega) ((), .B) hc
  norm_num [lab] at hi

/-- **No belief function is exact at both draws with the constant label**.  Exactness would make
the same belief at label `(0, ())` and event `()` a posterior both of the point mass at `A` and of
the point mass at `B`.  Evaluating the two posterior equations at `A` gives its weight as both `1`
and `0`.

* `bel`: an arbitrary belief function on the indexed label type and event type

The result is the negation of `ExactAtDraws` for the constant label, with horizon two.  Thus the
draw-index hypothesis of `exactAtDraws_indexedDrawBelief` is necessary in this model, not merely a
convenient sufficient condition.
-/
theorem no_exactBelief (bel : ℕ × Unit → Unit → FinDist ℚ St) :
    ¬ ExactAtDraws form policy () 3 .A 2 lab bel := by
  intro h
  have h0 := (drawPosterior_of_exactAtDraws form policy () 3 .A 2 lab bel h)
    0 (by omega) (0, ()) ()
  have h1 := (drawPosterior_of_exactAtDraws form policy () 3 .A 2 lab bel h)
    1 (by omega) (0, ()) ()
  rw [← drawFibre_toFinsupp, fibre_zero, FinDist.toFinsupp_pure] at h0
  rw [← drawFibre_toFinsupp, fibre_one, FinDist.toFinsupp_pure] at h1
  have h0A := h0 .A
  have h1A := h1 .A
  rw [Meas.mass_pure] at h0A h1A
  norm_num [Meas.pure, Finsupp.single_apply] at h0A h1A
  rw [h0A] at h1A
  norm_num at h1A

end SafeAgents.Mind.UnindexedCounter
