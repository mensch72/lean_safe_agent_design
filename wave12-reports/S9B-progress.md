# S9B progress (round 1)

Task: the two open statements of `Trial/Mind/InferenceOpen.lean` (plan task 2.7).

## Done
- `Trial/Mind/InferenceOcc.lean` (0 errors): `rank_induction`, `expect_moveLaw_congr`,
  `linValue_eq_expect_occ`, `expect_occ_eq`, `occ_nonNeg`, `occ_support_inv`, `FD.expect_comm`,
  `add_right_cancel_of_module`.

## Plan of the proof of `sophFixed_eq_linear` (duality with the occupation measure) [by hand]
Write o = occ on the form with a mind from (x₀, b₀), W_n = `sophFixed … n`.
1. fixedValue = ⟨o, mean cost of the next move⟩ (`linValue_eq_expect_occ`).
2. ⟨o, k⟩ = k z₀ + ⟨o, P k⟩ for every test function k (`expect_occ_eq`).
3. Consistency (from `hbel`): ⟨o, φ z.2 z.1⟩ = ⟨o, mean of φ z.2 under the memory z.2⟩.
4. Disintegration: at a visited memory (mass 1, non-negative), the mean over the draws of the
   one-step value with the landing law equals the one with `predObs` (the step of `sophV`).
5. Hence ⟨o, cost⟩ + ⟨o, P(W_n ∘ snd)⟩ = ⟨o, W_(n+1) ∘ snd⟩, and W_(n+1) = W_n on the memories
   that o charges (`sophV_fuel`, `occ_support_inv`); cancel with 2 at k = W_n ∘ snd.

## Finding [by hand]
`sophFixed_eq_linear` as stated is false at n = rank x₀ if the list b₀ has entries that cancel
(`Charges` reads the list, `hbel` the measure): such "phantom" entries let a memory recur at two
times.  Repair: add `∀ x, b₀.Charges x → G.rank x < n` (or `≤ n`).

## Next
- `Trial/Mind/InferenceFixed.lean`: steps 3 to 5.
