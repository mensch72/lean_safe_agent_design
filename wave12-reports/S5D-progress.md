# S5D progress (round 1): model codes, plan task 5.4 (extension point A)

Done (compiled, committed):
- `Trial/Mind/CodeOrder.lean` (new, no `sorry`): the hypothesis of HX-4. `isEmpty_of_refersBelow`
  (as formalised, `RefersBelow lt` with `lt` well-founded holds only if there is no code, for any
  start state), `not_refersBelow_of_start` (the natural case); the repair `RefersAfter` (states
  after at least one move; a state may hold no code); `WellNested` with its three
  characterisations; `innerBelow` along an order: existence, uniqueness, independence of the
  order; `wellNested_iff_existsUnique` (the hypothesis is also necessary, over all steps).

In progress: `Trial/Mind/CodeFinite.lean` (goal (a): finitely many reachable beliefs and codes).

Next: `CodeDepth.lean` (nesting depth, the cut-off evaluation, the order by the horizon, codes
paired with a state); `CodeInner.lean` (the linear value that reads inner values), with instances;
`CodeFixedPoint.lean` (the separate, marked construction (c)), with the examples without a
solution and with several; the agreement (d).
