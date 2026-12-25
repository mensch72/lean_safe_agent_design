import Trial.Ambiguity.RobustEx

/-!
# Power under ambiguity: three versions that differ (trial; plan task 4.6)

A human's power counts many goals at once, for example `∑_g C_g ^ ζ`, where `C_g` is the capability
for the goal `g`.  If the model is ambiguous, "the worst case" can mean three things:

1. **each goal against its own worst case**: `∑_g (min_q C_g(q)) ^ ζ`; the ambiguity may be resolved
   differently for each goal;
2. **one resolution for all goals, random choices allowed**: `min_q ∑_g C_g(q) ^ ζ` over all laws
`q` of
   the ambiguity agent's choice;
3. **one sure resolution for all goals**: `min_ϑ ∑_g C_g(ϑ) ^ ζ`.

For one goal the second and the third are the same (`hidden_isLeast`).  For several goals they can
differ, because the sum is not linear in the path law if `ζ ≠ 1`.  The example is that of the two
boxes (`Trial/Ambiguity/RobustEx.lean`) with the policy that opens the box: the goals are "the prize
out of the first box" and "the prize out of the second box", and `ζ = 2`.  The three numbers are

    0   <   1/8   <   1/4

(`three_versions`), so on the scale `log₂` the last two are −3 and −2 bits, and the first is −∞.

**Status**: example for review (plan rule 37); note: `notes/ambiguity.md`.  No `sorry`.
-/

namespace SafeAgents.Ambiguity.TwoBoxes

/-- **The prize comes out of a given box**, as a function of the history.

* `s`: the state in which the box is opened (`opened` for the first, `right` for the second)
* `h`: the history

The result is 1 if a move from `s` to the prize is in the history, and 0 otherwise. -/
def outOf (s : St) (h : List (Move sig St)) : ℚ :=
  if h.any (fun m => decide (m.src = s) && decide (m.dst = .win)) then 1 else 0

/-- **The capability for the prize out of a given box**, if the ambiguity agent chooses which box
holds the prize by the law `q`, nobody sees it, and the agent opens the box that it is led to.

* `q`: the law of the ambiguity agent's choice
* `s`: the state in which the box is opened

The result is a probability, a rational number. -/
def capOf (q : FinDist ℚ Bool) (s : St) : ℚ :=
  ((hiddenForm (fun ϑ => form (some ϑ)) [true, false] .start WaitLaw.none).pathLawFrom
    (hiddenPolicy q (pol 1)) none).expect fun h => outOf s (core h)

/-- **The count of the two goals** with `ζ = 2`: the sum of the squares of the two capabilities.

* `q`: the law of the ambiguity agent's choice

The result is a rational number. -/
def count (q : FinDist ℚ Bool) : ℚ := capOf q .opened ^ 2 + capOf q .right ^ 2

/-- the two capabilities, for any law of the ambiguity agent's choice: half the probability that the
box in question holds the prize.

* `q`: the law of the ambiguity agent's choice
* `hq`: the hypothesis that it is a probability

The result: with `p` the probability of `true`, the capabilities are `p/2` and `(1 − p)/2`, and
`0 ≤ p ≤ 1`. -/
theorem capOf_eq {q : FinDist ℚ Bool} (hq : q.IsProb) :
    ∃ p : ℚ, 0 ≤ p ∧ p ≤ 1 ∧ (p = q.expect fun b => if b = true then 1 else 0) ∧
      capOf q .opened = p / 2 ∧ capOf q .right = (1 - p) / 2 := by
  have hmix : ∀ s, capOf q s = q.expect fun ϑ =>
      ((form (some ϑ)).pathLawFrom (pol 1) .start).expect (outOf s) := by
    intro s
    have h := hidden_expect (θs := [true, false]) (x₀ := St.start)
      (d₀ := (WaitLaw.none : WaitLaw ℚ)) (fun ϑ => form_wf (some ϑ)) (q := q)
      (fun ϑ _ => by cases ϑ <;> simp)
      (fun ϑ => pol_isPolicy (some ϑ) zero_le_one le_rfl) fun h => outOf s (core h)
    simp only [core_tag] at h
    exact h
  have hv : ((form (some true)).pathLawFrom (pol 1) .start).expect (outOf .opened) = 1 / 2 ∧
      ((form (some false)).pathLawFrom (pol 1) .start).expect (outOf .opened) = 0 ∧
        ((form (some true)).pathLawFrom (pol 1) .start).expect (outOf .right) = 0 ∧
          ((form (some false)).pathLawFrom (pol 1) .start).expect (outOf .right) = 1 / 2 := by
    decide +kernel
  have htwo := fun f => expect_two (a := true) (b := false) (by decide) hq
    (fun c _ => by cases c <;> simp) f
  refine ⟨q.expect fun b => if b = true then 1 else 0,
    le_expect hq fun b _ => by cases b <;> simp, ?_, rfl, ?_, ?_⟩
  · have h1 : q.expect (fun _ => (1 : ℚ)) = 1 := by
      rw [← FinDist.mass_eq_expect]
      exact hq.2
    refine le_trans (expect_mono q hq.1 (g := fun _ => 1) fun b _ => ?_) h1.le
    cases b <;> simp
  · rw [hmix, htwo, hv.1, hv.2.1]
    ring
  · rw [hmix, htwo, hv.2.2.1, hv.2.2.2]
    ring

/-- **Three versions of the worst case, three numbers.**  No parameters.  The four parts:

* each goal against its own worst case: the least capability is 0 for both goals, so the count is 0;
* one resolution for all goals, random choices allowed: the least count is 1/8;
* one sure resolution for all goals: the count is 1/4 for both. -/
theorem three_versions :
    (IsLeast {v | ∃ q : FinDist ℚ Bool, q.IsProb ∧ v = capOf q .opened} 0 ∧
      IsLeast {v | ∃ q : FinDist ℚ Bool, q.IsProb ∧ v = capOf q .right} 0) ∧
    IsLeast {v | ∃ q : FinDist ℚ Bool, q.IsProb ∧ v = count q} (1 / 8) ∧
    ∀ ϑ, count (FinDist.pure ϑ) = 1 / 4 := by
  have hpure : ∀ ϑ, capOf (FinDist.pure ϑ) .opened = (if ϑ then 1 / 2 else 0) ∧
      capOf (FinDist.pure ϑ) .right = (if ϑ then 0 else 1 / 2) := by
    intro ϑ
    obtain ⟨p, -, -, h1, h2, h3⟩ := capOf_eq (FinDist.isProb_pure ϑ)
    rw [FinDist.expect_pure] at h1
    rw [h2, h3, h1]
    cases ϑ <;> norm_num
  refine ⟨⟨⟨⟨FinDist.pure false, FinDist.isProb_pure _, (hpure false).1.symm⟩, ?_⟩,
    ⟨⟨FinDist.pure true, FinDist.isProb_pure _, (hpure true).2.symm⟩, ?_⟩⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro v ⟨q, hq, rfl⟩
    obtain ⟨p, h0, -, -, h2, -⟩ := capOf_eq hq
    rw [h2]
    linarith
  · rintro v ⟨q, hq, rfl⟩
    obtain ⟨p, -, h1, -, -, h3⟩ := capOf_eq hq
    rw [h3]
    linarith
  · have hq : (⟨[(true, 1 / 2), (false, 1 / 2)]⟩ : FinDist ℚ Bool).IsProb := by decide +kernel
    refine ⟨_, hq, ?_⟩
    obtain ⟨p, -, -, h1, h2, h3⟩ := capOf_eq hq
    have h4 : p = 1 / 2 := h1.trans (by decide +kernel)
    unfold count
    rw [h2, h3, h4]
    norm_num
  · rintro v ⟨q, hq, rfl⟩
    obtain ⟨p, -, -, -, h2, h3⟩ := capOf_eq hq
    unfold count
    rw [h2, h3]
    nlinarith [sq_nonneg (2 * p - 1)]
  · intro ϑ
    unfold count
    rw [(hpure ϑ).1, (hpure ϑ).2]
    cases ϑ <;> norm_num

end SafeAgents.Ambiguity.TwoBoxes
