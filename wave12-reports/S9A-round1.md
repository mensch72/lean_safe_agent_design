# S9A, round 1 (wave 12, Group B; tasks 2.8, 2.16, 9.2): aspiration-based rules
All seven `sorry` statements are proved, wording unchanged; `Trial/Aspiration/` has no `sorry`.
But **`exists_rule` does not mean what its name says**: its intended form is false, and repaired.
## Items (files in `Trial/Aspiration/`)
- proved: `convexHull_subset_mix`, `SetSpec.exists_drawSplit`, `.exists_actSplit`, `.exists_landSplit`
  (`SetValuedSplit`); `feas_eq_values_hist` (`RuleGuarantee`, with `guarantee`, which rests on it);
  Lemma 1, `SetSpec.feas_eq_convexHull_pure` (`SetValuedLemma1`)
- proved, but weak: `exists_rule` (`RuleExists`).  Labels may be any sets, so they can code the
  history; neither the family nor its convexity is needed (`exists_rule_of_meets`)
- disproved: the intended form `ExistsPropagatingRule` (`RulePropagates`), by
  `not_existsPropagatingRule` (`RuleCounter`)
- proved, new: its repairs `exists_rule_of_sourceDetermined` (**carries the intended meaning**), the
  more general `exists_rule_of_sharedDrawsAgree`, and `exists_rule_sourceLabel` (`RuleRepair`);
  `SetSpec.feas_eq_values_markov` (`SetValuedLemma1`)
- counter-models, new (`SetValuedCounter`): Lemma 1 fails without `SourceDetermined`
  (`HiddenCoin.feas_ne_convexHull_pure`) or with a negative factor (`SignedFactor`).  Open: nothing
## New statements that carry meaning (`r : AspRule S X K V Λ`, `P : SetSpec G V`, `F : Family G V`)
```lean
def Reached r P (z₀ z : X × Λ) : Prop :=
  Relation.ReflTransGen (fun z z' => ((r.form G).step (r.policy P.free P.σ) z).Charges z') z₀ z
def PropagatesFrom r P contV F (z₀ : X × Λ) : Prop :=  -- the weak reading
  ∀ z, r.Reached P z₀ z → r.mean z.2 ⊆ F.st z.1 ∧ (r.mean z.2).Nonempty ∧ r.Splits P contV z.1 z.2
structure PropagatesAt r P contV F (x : X) (ℓ : Λ) : Prop where  -- the strong reading
  term : G.isTerminal x = true → contV x ∈ r.mean ℓ
  draw : G.isTerminal x = false → DrawSplit F x (r.mean ℓ) fun e y => r.mean (r.updDraw ℓ x e y)
  move : ∀ p, (G.pre x).Charges p → ∃ ℰ' : S.A → Set V,  -- here ℓₚ := r.updDraw ℓ x p.1 p.2 and
    P.ActSplit F x p.1 p.2 (r.mean ℓₚ) q ℰ' ∧            -- q := r.policy P.free P.σ p.1 (p.2, ℓₚ)
      ∀ a, q.Charges a → P.LandSplit F x p.1 p.2 a (ℰ' a) fun x' => r.mean (r.updLand ℓₚ p.1 p.2 a x')
def ExistsPropagatingRule : Prop :=
  ∀ (S : GameSig) (X K D V : Type) [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
    [IsStrictOrderedRing K] [WaitWF D] (G : EventGameForm S X K D) (P : SetSpec G V)
    (contV : X → V) (F : Family G V) (x₀ : X) (ℰ : Set V),
    G.WF → P.σ.IsPolicyAtDraws G → (∀ x, P.cont x = {contV x}) → P.SelfSupporting F →
    (∀ x, Convex K (F.st x)) → (∀ x e y, Convex K (F.pend x e y)) →
    (∀ x e y a, Convex K (F.act x e y a)) → ℰ ⊆ F.st x₀ → ℰ.Nonempty →
    ∃ r : AspRule S X K V (Set V), r.mean = id ∧ r.OnMenu G ∧ r.PropagatesFrom P contV F (x₀, ℰ)
def SharedDrawsAgree P F : Prop := ∀ x x' p, (G.pre x).Charges p → (G.pre x').Charges p →
  F.pend x p.1 p.2 = F.pend x' p.1 p.2 ∧ F.act x p.1 p.2 = F.act x' p.1 p.2 ∧
    ∀ a z, P.cm ⟨x, p.1, p.2, a, z⟩ = P.cm ⟨x', p.1, p.2, a, z⟩ ∧ [the same for P.κ]
```
The repairs add `SourceDetermined G`, or `SharedDrawsAgree P F`, or neither with labels `X × Set V`
and `r.mean = Prod.snd`.  Then one such `r` serves **all** `x` and non-empty `ℰ ⊆ F.st x`, also in the
strong reading, with `r.value P contV (x, ℰ) ∈ ℰ`; its laws are policies at the draws and its updates
write at most one point.  `feas_eq_values_markov`: under Lemma 1's hypotheses `P.feas x` is the set of
values of the state policies `τ.IsPolicy G`.
## Files and checks
`Trial` is built by globs: no import line, no trial copy to remove; nothing moves to `SafeAgents/`.
`leancheck` of all 12 files: `rc=0 errors=0 warnings=0`; `lake build`: "completed successfully (18293
jobs)".  `#print axioms` of all results above: `[propext, Classical.choice, Quot.sound]`.
## Points for the user's review
1. The counter-model: chance tosses a coin, and the AI player guesses in a pre-event state that hides
   it.  `{1}` must be held after both results, so one law would have to be right twice.  It refutes
   the claim for the largest family (all feasibility sets) and for any law, even off the menu.
2. So aspiration sets alone are not enough as labels (L6, C26): the form must show the source, or
   nothing may depend on it, or the label must store it (the rule may then act on what the mover does
   not observe, D11).  If `cm` and `κ` do not read the source, `sharedDrawsAgree_feasFamily` applies.
3. For existence point aspirations suffice; under Lemma 1's hypotheses not even memory is needed.
## Proposed rows; next round
`Trial/README.md`: 0 `sorry`, ten new files.  `notes/aspiration.md`, Sections 4, 5, 7, 9: all proved,
with points 1 to 3.  `NAMES.md`: `PropagatesFrom`, `PropagatesAt`, `freeValue`.  The task is finished.
