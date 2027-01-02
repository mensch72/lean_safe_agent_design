# P07: macro soundness from an explicit micro/macro relation

**Source:** `Trial/Mind/SatisficeMacroRelation.lean` (namespace `SafeAgents.Aspiration`).

## Answer first

`Trial/Mind/SatisficeMacro.lean` proved the macro aspiration guarantee conditional on the one-step
condition `SetSpec.MacroSound P p W`, and left open deriving that condition from a relation between
two models.  The new file supplies the relation `SetSpec.MacroRefines P Q p` between a micro model
`(G, P)` on states `X` and a macro model `(H, Q)` on states `Y` along `p : X → Y`, and proves:

- `SetSpec.MacroRefines.land_subset`, `.act_subset`, `.step_subset`: at every micro state `x`, each
  stage (landing, action, and the full one-step operator) of the macro recursion with macro sets `W`
  is contained in the corresponding stage of the micro recursion with the pulled-back sets
  `fun x' => W (p x')`.
- `SetSpec.macroSound_of_refines`: under `H.RankLaw` and `Q.σ.OnMenu H`, the macro feasibility
  family is macro sound for the micro model,
  `P.MacroSound p Q.feas`.
- `SetSpec.MacroRefines.subset_feas`: under both rank laws and both `OnMenu` hypotheses,
  `Q.feas (p x) ⊆ P.feas x` for every micro state `x`.
- `SetSpec.MacroRefines.guarantee`: under the additional micro well-formedness, `IsStrictOrderedRing K`
  and `WaitWF D`, an aspiration meeting `Q.feas (p x₀)` is met by a micro policy with memory
  (the existing `SetSpec.MacroSound.guarantee`).

## The relation

`P.MacroRefines Q p` consists of eight explicit conditions on the shared signature `S` and weights
`K`:

1. `pre_map : H.pre (p x) = (G.pre x).map (fun q => (q.1, p q.2))` for every micro state `x`;
2. `cont_subset : Q.cont (p x) ⊆ P.cont x`;
3. `free_eq : Q.free m = P.free m` for every mover `m`;
4. `σ_eq : P.σ e y = Q.σ e (p y)` for every event type `e` and micro pre-event state `y`;
5. `menu_subset : H.menuAt e (p y) ⊆ G.menuAt e y`;
6. `land_map : H.land e (p y) a = (G.land e y a).map p`;
7. `cm_eq : Q.cm ⟨p x, e, p y, a, p x'⟩ = P.cm ⟨x, e, y, a, x'⟩`;
8. `κ_eq : Q.κ ⟨p x, e, p y, a, p x'⟩ = P.κ ⟨x, e, y, a, x'⟩`.

The relation is one-sided: the micro menu may be larger than the macro menu and the micro policy may
charge actions outside the macro menu, both of which only enlarge the micro sets.  No
well-formedness, positivity or convexity hypothesis is used for the stage inclusions or for
`SetSpec.macroSound_of_refines`; `WF` enters only in the final guarantee corollary.

The key set-theoretic lemma is `FinDist.setSum_map_subset`: if `H.pre (p x)` is the pointwise image
of `G.pre x`, then the weighted Minkowski sum over the image is contained in the sum over the
original list whenever the set at each image contains the set at every charged preimage.  It is
proved directly on the weighted-list representation and needs no merging of duplicate entries.

## What remains open

This closes the "`MacroSound` from a relation between two models" part of P07, not the recursive
Bayes own-draw fibre identity.  `ownInput_bayes_isBeliefAt` remains an occupation-measure theorem;
identifying the memory produced by recursive `bayes` or `ownInput … bayes` with the labelled
own-draw fibres (`DrawPosterior` at each draw) is still open.  Set-valued elimination is being
handled separately (`m10`).  No `PaperSetting` consequence is claimed.

## Verification

- `bash scripts/check.sh .ultramath/smyeqyrv8/m4/MacroSoundRelation.lean` exited 0, with no warnings.
- `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 .ultramath/smyeqyrv8/m4/MacroSoundRelation.lean` exited 0.
- Forbidden-token scan (`sorry`, `admit`, `axiom `, `native_decide`, `unsafe`) was empty.
- `#print axioms` for `FinDist.setSum_map_subset`, `SetSpec.macroSound_of_refines`,
  `SetSpec.MacroRefines.subset_feas` and `SetSpec.MacroRefines.guarantee` returned only
  `propext`, `Classical.choice` and `Quot.sound`.
