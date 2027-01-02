import Trial.Levels.FamilyCountSum

/-!
# Finite-play aggregation for macro counts

The generic family theorems become statements about `countFamily` when its waypoint terms are
nonnegative and its unused exit inputs are positive.  Well-posedness and nonnegativity of the value
are both needed: `Trial/Levels/FamilyCountLoops.lean` contains a well-posed count family whose
unique value is negative and whose finite-play sums are unbounded.
-/

namespace SafeAgents

variable {D H A Ar ι : Type} {St : ι → Type}

/-- **Bounded finite-play sums for a macro count are exactly a well-posed, nonnegative count.**
The entry laws must be probabilities, all waypoint terms nonnegative, hand-overs alone must
terminate, and every input at an unused exit positive. -/
theorem countFamily_sums_bounded_iff [Finite ι] [∀ i, Finite (St i)]
    {M : (i : ι) → WayModel ℝ D H A Ar (St i)}
    {L : (i j : ι) → PartLink ℝ (St i) (St j)} {term : ℝ → ℝ → ℝ}
    {p₀ : ι → ℝ} {disc : D → ℝ} {h : H} {r : PassRule ι St} {b : Place ι St → ℝ}
    (hε : ∀ i j, (L i j).EntryProb)
    (ht : ∀ i x, ∀ y ∈ (M i).ways h x,
      0 ≤ (M i).wayTerm term (p₀ i) disc h x y)
    (hη : (countFamily M L term p₀ disc h).HandEnds r)
    (hb : ∀ i x, (countFamily M L term p₀ disc h).handAt r ⟨i, x⟩ = none →
      (M i).terminal x = true → 0 < b ⟨i, x⟩) :
    (∀ p, BddAbove (Set.range fun n =>
      cutSolve ((countFamily M L term p₀ disc h).joinPay r b)
        ((countFamily M L term p₀ disc h).joinKern r) 0 n p)) ↔
      WellPosed ℝ ((countFamily M L term p₀ disc h).joinKern r) ∧
        ∀ p, 0 ≤ (countFamily M L term p₀ disc h).value r b p := by
  let F := countFamily M L term p₀ disc h
  have hk : ∀ i x, Meas.NonNeg ((F.model i).kern x) := by
    intro i x
    exact WayModel.countKern_nonNeg (ht i) x
  have hc : ∀ p, F.handAt r p = none → 0 < F.joinPay r b p := by
    rintro ⟨i, x⟩ hp
    cases hx : (M i).terminal x with
    | true =>
        rw [F.joinPay_stop b hp hx]
        exact hb i x hp hx
    | false =>
        rw [F.joinPay_move b hp hx]
        exact one_pos
  change (∀ p, BddAbove (Set.range fun n =>
    cutSolve (F.joinPay r b) (F.joinKern r) 0 n p)) ↔
      WellPosed ℝ (F.joinKern r) ∧ ∀ p, 0 ≤ F.value r b p
  exact ModelFamily.sums_bounded_iff hε hk hη hc

/-- **A macro count is the supremum of its finite joined-play sums.**  In addition to the
hypotheses of `countFamily_sums_bounded_iff`, assume that the joined system is well posed and that
its value is nonnegative.  Both are explicit: `not_WellPosedIsCount` shows that well-posedness alone
does not imply nonnegativity. -/
theorem countFamily_value_eq_iSup [Finite ι] [∀ i, Finite (St i)]
    {M : (i : ι) → WayModel ℝ D H A Ar (St i)}
    {L : (i j : ι) → PartLink ℝ (St i) (St j)} {term : ℝ → ℝ → ℝ}
    {p₀ : ι → ℝ} {disc : D → ℝ} {h : H} {r : PassRule ι St} {b : Place ι St → ℝ}
    (hε : ∀ i j, (L i j).EntryProb)
    (ht : ∀ i x, ∀ y ∈ (M i).ways h x,
      0 ≤ (M i).wayTerm term (p₀ i) disc h x y)
    (hη : (countFamily M L term p₀ disc h).HandEnds r)
    (hb : ∀ i x, (countFamily M L term p₀ disc h).handAt r ⟨i, x⟩ = none →
      (M i).terminal x = true → 0 < b ⟨i, x⟩)
    (hw : WellPosed ℝ ((countFamily M L term p₀ disc h).joinKern r))
    (h0 : ∀ p, 0 ≤ (countFamily M L term p₀ disc h).value r b p) (p : Place ι St) :
    (countFamily M L term p₀ disc h).value r b p =
      ⨆ n, cutSolve ((countFamily M L term p₀ disc h).joinPay r b)
        ((countFamily M L term p₀ disc h).joinKern r) 0 n p := by
  let F := countFamily M L term p₀ disc h
  have hk : ∀ i x, Meas.NonNeg ((F.model i).kern x) := by
    intro i x
    exact WayModel.countKern_nonNeg (ht i) x
  have hc : ∀ p, F.handAt r p = none → 0 < F.joinPay r b p := by
    rintro ⟨i, x⟩ hp
    cases hx : (M i).terminal x with
    | true =>
        rw [F.joinPay_stop b hp hx]
        exact hb i x hp hx
    | false =>
        rw [F.joinPay_move b hp hx]
        exact one_pos
  change F.value r b p = ⨆ n, cutSolve (F.joinPay r b) (F.joinKern r) 0 n p
  exact ModelFamily.value_eq_iSup hε hk hη hc hw h0 p

end SafeAgents
