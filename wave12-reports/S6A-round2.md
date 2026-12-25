# S6A, round 2 (wave 12, Group B; task 6.2, Stage 6): policies over options
**Proved, for drawn options, no `sorry`**: with the inputs `macroInputs`, the coarse value of a linear
metric is the value of the behaviour that the policy over options induces, at every retained state.
## Items (files `Trial/Levels/HierarchyOptions<suffix>.lean`; definitions in the file without suffix)
- proved: `linValueRepl_macro_options` (`Exact`), the theorem, under `InputsAgree`
- proved: `linValue_optionForm` (`Value`): the recursion over exits (form (i), `optionsValue`) is the value
  of the behaviour (form (ii)); it needs the rank law and the menus only.  (i) alone only evaluates
- proved: `linValueRepl_macro_mean` (`Mean`): under `CellsKept` (implied by unresolvability) the coarse
  value is the mean of the fine values over the cell weight; they may differ within the cell
- proved, variant (ruling 112; `Mem`): `linValueRepl_macro_optionMemory`: the landing draws the next option
  (laws of mass 1), no added move; `linValueRepl_macro_augment`: pure policies, on `EventGameForm.augment`
- proved (`Cells`): `InputsAgree.of_cells`, `.of_pure`, `.of_lump`; `linValue_optionForm_one` (one option
  used throughout has the value of its refinement).  Disproved: nothing
- proved, checks of the definitions (`WF`): `optionForm_wf`, `MacroSpec.behaviour_isPolicyAtDraws`,
  `MacroSpec.behaviour_eq_lift` (a profile, if the movers whose policy depends on the option know it)
## The instance (`Ex`, on `BldgExample`): `mixed_exact` discharges every hypothesis of the theorem
`hG` (`form_wf`), `hGc` (`coarse_wf`), `hopt` (`refine_onMenu`), `hσc` (`mixed_onMenu`), `hI`
(`effort_inputsAgree`, by `of_lump`; retained: the 18 round states), `hy`.  The policy `mixed` changes and
draws options; the metric (reward minus effort) collects inside the stretches.  Coarse and fine value 5/64;
drawing anew in every round gives 7/64 (`anew_value`; other policies without memory are not excluded).
`ExMean`, discounted: fine −57/512 and −121/1024, coarse their mean −235/2048; there `InputsAgree` fails.
## Statements that carry meaning (abridged: types and docstrings left out; verbatim in the files)
```lean
def optionSig … where  E := Option S.E  -- none: the choice, owned by who;  A := S.A ⊕ O
  B := (S.B × Option O) ⊕ Bc            -- running: fine (and the option, if told); choosing: coarse
def EventGameForm.optionForm G M (knows : S.M → Bool) : EventGameForm (optionSig …) (X × Option (O × C)) K D
  pre z := match z.2 with | none => if G.isTerminal z.1 then zero else pure (none, z)
    | some r => (G.pre z.1).map fun q => (some q.1, (q.2, some r))
  land e z a := match e, z.2, a with | none, none, .inr o => pure (z.1, some (o, M.cellOf z.1))
    | some e, some r, .inl a => (G.land e z.1 a).map fun x' =>
        (x', if x' ∈ runSet M.cellOf M.term r.2 then some r else none) | _, _, _ => zero
  -- the choice: no wait, no waypoint; runSet cellOf term c = {y | cellOf y = c ∧ term y = false}
def MacroSpec.behaviour M σc := fun e z => match e, z.2 with | none, none => (σc () (M.p z.1)).map .inr
  | some e, some r => (M.refine r.1 e z.1).map .inl | _, _ => zero
structure InputsAgree G M w cm κ cont ret : Prop  -- at retained y, o ∈ M.opts; `const`, `kern` if y is live
  -- exits: exits are retained;  term: M.termC (M.p y) = G.isTerminal y;  bound: mean of cont = cont y
  -- const, kern: the means over M.μ (M.p y) of the eliminated constant and of p_* exit law = those at y
theorem linValueRepl_macro_options (hG : G.RankLaw) (hGc : (G.macroForm M).RankLaw)
    (hopt : ∀ o, (M.refine o).OnMenu G) (hσc : σc.OnMenu (G.macroForm M)) (ret : X → Prop)
    (hI : InputsAgree G M w cm κ cont ret) (y : X) (hy : ret y) :
    (G.macroForm M).linValueRepl (fun _ => 1) (macroInputs G M w cm κ cont) σc (fun _ => 0) (fun _ => 1) (M.p y)
      = (G.optionForm M knows).linValue (fun m => m.fineOf.elim 1 w) (M.behaviour σc)
          (fun m => m.fineOf.elim 0 cm) (fun m => m.fineOf.elim 1 κ) (fun z => cont z.1) (y, none)
-- CellsKept.land, for live xc, o ∈ M.opts, k̃ the exit law:  μ xc >>= k̃ = (μ xc >>= p_* k̃) >>= μ
```
## Checks
`leancheck`: all nine files rc=0 errors=0 warnings=0 (5 to 9 s; `Ex` 19 s, `ExMean` 36 s); all nine built.
Axioms of all 254 constants: at most `propext`, `Classical.choice`, `Quot.sound`.  No name clash after the merge.
After merge 51715c1 five files changed in comments only (`check_doc_only.py`): some claimed too much.
**The process killed at 06:04 was mine, but not `ev.lean`**: it was the first, never committed `ExMean`, one
kernel evaluation over all options and states (exit 137; kernel log: 12.6 GB).  The committed `ExMean` peaks
at 781 MB of private memory (7.0 GB resident, nearly all mapped oleans).
## For `Trial.lean` and the registers
Imports: `Trial.Levels.HierarchyOptions` and the same with `Value`, `Exact`, `Cells`, `WF`, `Mem`, `Mean`, `Ex`,
`ExMean`.  Rows: `NAMES.md` (policy over options: `optionForm`, `behaviour`), `Trial/README.md`, note Section 2.5.
## For the user's review; next round
(1) The choice as a move without time and waypoint, or drawn by the landing (`Mem`)?  (2) `knows`: who is told
the running option (no value depends on it).  (3) `hopt` also binds unlisted options.  Next, open: the maximum
over policies over options; the counts of task 6.2 (nothing here covers them); one-sided bounds otherwise.
