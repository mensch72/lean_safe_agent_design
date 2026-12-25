# S9B progress (round 1)

Task: the two open statements of `Trial/Mind/InferenceOpen.lean` (plan task 2.7).

## Done
- `Trial/Mind/InferenceOcc.lean` (0 errors): `rank_induction`, `expect_moveLaw_congr`,
  `linValue_eq_expect_occ`, `expect_occ_eq`, `occ_nonNeg`, `occ_support_inv`, `FD.expect_comm`,
  `add_right_cancel_of_module`.
- `Trial/Mind/InferenceCounter.lean` (0 errors, built, no `sorryAx`): `sophFixed_eq_linear` is
  false as stated: the closed claim `SophFixedEqLinear` (verbatim) with `not_sophFixedEqLinear`;
  counter-model `Phantom` (chain 3 → 2 → 1 → 0, start 2, horizon 2): linear 2, sophisticated 7/4.

## Plan of the proof of the repair (duality with the occupation measure) [by hand]
Write o = occ on the form with a mind from (x₀, b₀), W_n = `sophFixed … n`.
1. fixedValue = ⟨o, mean cost of the next move⟩ (`linValue_eq_expect_occ`).
2. ⟨o, k⟩ = k z₀ + ⟨o, P k⟩ for every test function k (`expect_occ_eq`).
3. Tower law for a label with posteriors: used for `hbel` (label = memory) and for the draws
   (label = event type and information state, posterior = `decBelief`).
4. One step: at a memory of mass 1 and non-negative as a measure, W_(n+1) is the mean over the
   memory of the mean of cost + W_n under the next move of the form with a mind.
5. Horizon: W_n = W_(n+1) where every listed state has rank ≤ n (well-formedness: rank 0 is
   terminal).  So the extra hypothesis is `∀ x, b₀.Charges x → G.rank x ≤ n`; it replaces `hn`.
6. ⟨o, W_n ∘ snd⟩ = ⟨o, W_(n+1) ∘ snd⟩, expand both sides, cancel.

## Plan for `sophFixed_eq_linear_bayes` [by hand]
A direct proof without `Filter.exact` and `fwd_factor`: one step of `ownInput r dec bayes` is a
posterior of the moves with the reading (factor `pol`'s weight of the action shown), then
induction on the rank.  The point mass at x₀ charges x₀ only, so `≤ n` holds by `hn`.

## Next
- `Trial/Mind/InferenceFixed.lean`: steps 3 to 6; then the second statement.
