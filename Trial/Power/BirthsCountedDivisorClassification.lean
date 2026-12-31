import Trial.Power.BirthsCountedDivisorScale

/-!
# What the over-time order and cut axioms can classify

A separated positive divisor is sufficient for both axioms, uniformly in all
positive evaluation-independent weights.  It is not necessary for `SameOrder`:
that axiom never reads a diagonal entry `n s s`.  We prove the resulting
off-diagonal invariance and give a positive non-separated divisor on `Four`
which satisfies `SameOrder` for every such weight function.
-/

namespace SafeAgents.CountedTime.DivisorClassification

open WholeLow Births Relation

variable {S H : Type}

/-- A weight function does not read the evaluation situation. -/
def EvalIndependent (w : S → H → S → ℝ) : Prop :=
  ∀ s s' u h, w s h u = w s' h u

/-- A positive evaluation factor times a positive factor of the summed situation. -/
def SeparatedDivisor (n : S → S → ℝ) : Prop :=
  ∃ c d : S → ℝ, (∀ s, 0 < c s) ∧ (∀ u, 0 < d u) ∧
    ∀ s u, n s u = c s * d u

/-- Separability away from the diagonal; diagonal entries are unrestricted. -/
def OffDiagonalSeparatedDivisor (n : S → S → ℝ) : Prop :=
  ∃ c d : S → ℝ, (∀ s, 0 < c s) ∧ (∀ u, 0 < d u) ∧
    ∀ s u, s ≠ u → n s u = c s * d u

/-- Two divisors agree wherever the evaluation and summed situations differ. -/
def OffDiagonalEq (n n' : S → S → ℝ) : Prop :=
  ∀ s u, s ≠ u → n s u = n' s u

/-- Separated divisors satisfy both axioms for every positive evaluation-independent
weight function.  This is the uniform form of the existing separated-divisor theorem. -/
theorem cutOwn_and_sameOrder_of_separated_evalIndependent
    [Fintype H] [Nonempty H] [Nonempty S]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (hwpos : ∀ s h u, 0 < w s h u) (hw : EvalIndependent w)
    (hn : SeparatedDivisor n) :
    CutOwn p w n ∧ SameOrder p w n := by
  classical
  obtain ⟨c, d, hc, hd, hcd⟩ := hn
  let s₀ : S := Classical.arbitrary S
  let w₀ : H → S → ℝ := fun h u => w s₀ h u
  have hw₀ : ∀ h u, 0 < w₀ h u := by
    intro h u
    exact hwpos s₀ h u
  have hw_eq : w = fun _ h u => w₀ h u := by
    funext s h u
    exact hw s s₀ u h
  have hn_eq : n = fun s u => c s * d u := by
    funext s u
    exact hcd s u
  rw [hw_eq, hn_eq]
  exact Scaled.cutOwn_and_sameOrder_of_separatedDivisor p w₀ d c hw₀ hd hc

/-- A long-term value at a strictly lower-rank situation does not read the
 diagonal entry of its evaluation's divisor. -/
theorem lowFrom_congr_offDiagonal_of_rank_lt [Fintype H]
    (F : Flow S) (p : LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (I : H → S → ℝ) {s u : S} (hrank : F.rank u < F.rank s)
    (hn : ∀ v, v ≠ s → n s v = n' s v) :
    lowFrom F p w n I s u = lowFrom F p w n' I s u := by
  unfold lowFrom
  apply Births.longLow_congr p u
  intro v hv
  have hvr : F.rank v ≤ F.rank u := Births.Flow.reach_rank hv
  have hvs : v ≠ s := by
    intro h
    subst v
    omega
  simp only [present, countedSum, hn v hvs]

/-- `SameOrder` is unchanged by an arbitrary modification of diagonal entries. -/
theorem sameOrder_of_offDiagonalEq [Fintype H]
    (p : LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hn : OffDiagonalEq n n') (h : SameOrder p w n) :
    SameOrder p w n' := by
  intro F I s s' hreach u v hu hv
  have hrank : ∀ {a b : S}, F.Moves a b → F.rank b < F.rank a := by
    intro a b hab
    obtain ⟨ha, d, hd⟩ := hab
    exact F.lower a ha (d, b) hd
  have hs'r : F.rank s' ≤ F.rank s := Births.Flow.reach_rank hreach
  have hur' : F.rank u < F.rank s' := hrank hu
  have hvr' : F.rank v < F.rank s' := hrank hv
  have hur : F.rank u < F.rank s := hur'.trans_le hs'r
  have hvr : F.rank v < F.rank s := hvr'.trans_le hs'r
  have e_s_u := lowFrom_congr_offDiagonal_of_rank_lt F p w n n' I hur
    (fun v hvs => hn s v (Ne.symm hvs))
  have e_s_v := lowFrom_congr_offDiagonal_of_rank_lt F p w n n' I hvr
    (fun v hvs => hn s v (Ne.symm hvs))
  have e_s'_u := lowFrom_congr_offDiagonal_of_rank_lt F p w n n' I hur'
    (fun v hvs => hn s' v (Ne.symm hvs))
  have e_s'_v := lowFrom_congr_offDiagonal_of_rank_lt F p w n n' I hvr'
    (fun v hvs => hn s' v (Ne.symm hvs))
  rw [← e_s_u, ← e_s_v, ← e_s'_u, ← e_s'_v]
  exact h F I s s' hreach u v hu hv

/-- Exact invariance of `SameOrder` under off-diagonal agreement. -/
theorem sameOrder_offDiagonal_iff [Fintype H]
    (p : LongPar) (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hn : OffDiagonalEq n n') :
    SameOrder p w n ↔ SameOrder p w n' := by
  constructor
  · exact sameOrder_of_offDiagonalEq p w n n' hn
  · exact sameOrder_of_offDiagonalEq p w n' n
      (fun s u hsu => (hn s u hsu).symm)

/-- Off-diagonal separability suffices for `SameOrder`, uniformly in all positive
evaluation-independent weights.  The diagonal entries need not even be positive. -/
theorem sameOrder_of_offDiagonalSeparated_evalIndependent
    [Fintype H] [Nonempty H]
    (p : LongPar) (w : S → H → S → ℝ) (n : S → S → ℝ)
    (hwpos : ∀ s h u, 0 < w s h u) (hw : EvalIndependent w)
    (hn : OffDiagonalSeparatedDivisor n) :
    SameOrder p w n := by
  classical
  cases isEmpty_or_nonempty S with
  | inl hS =>
      intro F I s
      exact (IsEmpty.false s).elim
  | inr hS =>
      haveI : Nonempty S := hS
      obtain ⟨c, d, hc, hd, hcd⟩ := hn
      let m : S → S → ℝ := fun s u => c s * d u
      have hm : SeparatedDivisor m := ⟨c, d, hc, hd, fun _ _ => rfl⟩
      have hbase := (cutOwn_and_sameOrder_of_separated_evalIndependent
        p w m hwpos hw hm).2
      apply sameOrder_of_offDiagonalEq p w m n _ hbase
      intro s u hsu
      exact (hcd s u hsu).symm

/-! ### A non-separated divisor which `SameOrder` cannot detect -/

/-- The unit divisor except at the invisible diagonal entry `before, before`. -/
def diagonalDivisor : Four → Four → ℝ
  | .before, .before => 2
  | _, _ => 1

theorem diagonalDivisor_pos (s u : Four) : 0 < diagonalDivisor s u := by
  cases s <;> cases u <;> norm_num [diagonalDivisor]

theorem offDiagonal_unit_diagonalDivisor :
    OffDiagonalEq (fun _ _ : Four => (1 : ℝ)) diagonalDivisor := by
  intro s u hsu
  cases s <;> cases u <;> simp_all [diagonalDivisor]

/-- The one changed diagonal entry genuinely obstructs global separability. -/
theorem diagonalDivisor_not_separated : ¬ SeparatedDivisor diagonalDivisor := by
  rintro ⟨c, d, hc, hd, h⟩
  have hbb := h .before .before
  have hbn := h .before .now
  have hnb := h .now .before
  have hnn := h .now .now
  norm_num [diagonalDivisor] at hbb hbn hnb hnn
  have hd_eq : d .before = d .now := by
    apply mul_left_cancel₀ (hc .now).ne'
    exact hnb.symm.trans hnn
  have hfalse : (2 : ℝ) = 1 :=
    hbb.trans ((congrArg (fun x => c .before * x) hd_eq).trans hbn.symm)
  norm_num at hfalse

/-- The example is separable everywhere that `SameOrder` can read. -/
theorem diagonalDivisor_offDiagonalSeparated :
    OffDiagonalSeparatedDivisor diagonalDivisor := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos, ?_⟩
  intro s u hsu
  cases s <;> cases u <;> simp_all [diagonalDivisor]

/-- **Separatedness is not necessary for `SameOrder`.**  This positive,
non-separated divisor satisfies the axiom for every positive evaluation-independent
weight function, with any finite nonempty player type. -/
theorem sameOrder_diagonalDivisor_evalIndependent
    {H : Type} [Fintype H] [Nonempty H]
    (w : Four → H → Four → ℝ)
    (hwpos : ∀ s h u, 0 < w s h u) (hw : EvalIndependent w) :
    SameOrder onePar w diagonalDivisor := by
  have hbase : CutOwn onePar w (fun _ _ => (1 : ℝ)) ∧
      SameOrder onePar w (fun _ _ => (1 : ℝ)) := by
    apply cutOwn_and_sameOrder_of_normalized onePar w (fun _ _ => (1 : ℝ))
    · exact hwpos
    · intros
      norm_num
    · intro s s' u h
      simp only [normalized, div_one]
      exact hw s s' u h
  exact sameOrder_of_offDiagonalEq onePar w (fun _ _ => (1 : ℝ)) diagonalDivisor
    offDiagonal_unit_diagonalDivisor hbase.2

/-- The invisible diagonal entry is visible in the actual long-term value. -/
theorem lowAt_stays_diagonalDivisor_before :
    lowAt stays onePar unitWeight diagonalDivisor (fun _ _ => 0) .before = 1 / 2 := by
  simp only [lowAt, lowFrom_stays]
  norm_num [present, countedSum, unitWeight, diagonalDivisor, onePar, lowOf]

/-- The corresponding unit-divisor value is one. -/
theorem lowAt_stays_unitDivisor_before :
    lowAt stays onePar unitWeight (fun _ _ => (1 : ℝ)) (fun _ _ => 0) .before = 1 := by
  simp only [lowAt, lowFrom_stays]
  norm_num [present, countedSum, unitWeight, onePar, lowOf]

/-- Off-diagonal invariance of `SameOrder` must not be read as invariance of `lowAt`. -/
theorem lowAt_stays_diagonalDivisor_before_ne_unit :
    lowAt stays onePar unitWeight diagonalDivisor (fun _ _ => 0) .before ≠
      lowAt stays onePar unitWeight (fun _ _ => (1 : ℝ)) (fun _ _ => 0) .before := by
  rw [lowAt_stays_diagonalDivisor_before, lowAt_stays_unitDivisor_before]
  norm_num

/-! ### The fork divisor also defeats `CutOwn` -/

/-- The first profile has powerlessness `4` at `left` and `1/2` at `right`. -/
noncomputable def cutForkPower : Unit → Four → ℝ
  | _, .left => -2
  | _, .right => 1
  | _, _ => 0

/-- The second profile has powerlessness `2` at `left` and `1` at `right`. -/
noncomputable def cutForkPower' : Unit → Four → ℝ
  | _, .left => -1
  | _, _ => 0

/-- The one-step equation at `before`. -/
theorem fork_before_longLow (p : LongPar) (y : Four → ℝ) :
    longLow fork p y .before =
      p.κ * (1 - expFactor p.r 1) * y .before +
        expFactor p.r 1 * longLow fork p y .now := by
  rw [longLow_step fork_not_edge.1]
  show Meas.expect (Meas.pure (1, Four.now)) _ = _
  rw [Meas.expect_pure]

/-- The only next situation of `before` is `now`. -/
theorem eq_now_of_fork_before_moves {u : Four} (hu : fork.Moves .before u) : u = .now := by
  obtain ⟨-, d, hd⟩ := hu
  exact congrArg Prod.snd (eq_of_mem_support_pure hd)

/-- **The arbitrary positive fork divisor refutes the own-values cut as well as
common order.**  At `now` the two profiles have the same value, but at `before`
their values differ. -/
theorem not_cutOwn_forkDivisor : ¬ CutOwn onePar unitWeight forkDivisor := by
  intro hcut
  have hcount :
      countedSum onePar.ξ unitWeight forkDivisor cutForkPower .before .before =
        countedSum onePar.ξ unitWeight forkDivisor cutForkPower' .before .before := by
    norm_num [countedSum, unitWeight, forkDivisor, cutForkPower, cutForkPower', onePar,
      lowOf]
  have hown :
      lowAt fork onePar unitWeight forkDivisor cutForkPower .now =
        lowAt fork onePar unitWeight forkDivisor cutForkPower' .now := by
    simp only [lowAt, lowFrom]
    rw [fork_now, fork_now]
    norm_num [present, countedSum, unitWeight, forkDivisor, cutForkPower, cutForkPower',
      onePar, lowOf, Real.rpow_neg, Real.rpow_intCast, Real.rpow_neg_one]
  have hnext : ∀ u, fork.Moves .before u →
      lowAt fork onePar unitWeight forkDivisor cutForkPower u =
        lowAt fork onePar unitWeight forkDivisor cutForkPower' u := by
    intro u hu
    rw [eq_now_of_fork_before_moves hu]
    exact hown
  have hconcl := hcut fork cutForkPower cutForkPower' .before fork_not_edge.1 hcount hnext
  have hne :
      lowAt fork onePar unitWeight forkDivisor cutForkPower .before ≠
        lowAt fork onePar unitWeight forkDivisor cutForkPower' .before := by
    intro h
    simp only [lowAt, lowFrom] at h
    rw [fork_before_longLow, fork_before_longLow, fork_now, fork_now] at h
    norm_num [present, countedSum, unitWeight, forkDivisor, cutForkPower, cutForkPower',
      onePar, lowOf, Real.rpow_neg, Real.rpow_intCast, Real.rpow_neg_one] at h
    have he : 0 < expFactor (1 : ℝ) 1 := expFactor_pos _ _
    nlinarith [mul_pos he he]
  exact hne hconcl

/-! ### Exact long-term scaling for a separated divisor -/

/-- A separated divisor scales the situation-only baseline by one positive factor
per evaluation. -/
theorem lowFrom_separatedDivisor_eq_scale [Fintype H]
    (F : Flow S) (p : LongPar) (w₀ : H → S → ℝ) (d c : S → ℝ)
    (hw : ∀ h u, 0 ≤ w₀ h u) (hd : ∀ u, 0 < d u) (hc : ∀ s, 0 < c s)
    (I : H → S → ℝ) (s u : S) :
    lowFrom F p (fun _ h u => w₀ h u) (fun s u => c s * d u) I s u =
      DivisorScale.scaleFactor p.ξ p.η c s *
        lowFrom F p (fun _ h u => w₀ h u) (fun _ u => d u) I s u := by
  exact DivisorScale.lowFrom_scaleDivisor F p (fun _ h u => w₀ h u)
    (fun _ u => d u) c (fun _ h u => hw h u) (fun _ u => hd u) hc I s u

/-- The situation-only baseline is independent of the evaluation when the raw
weights are evaluation-independent. -/
theorem lowFrom_situationOnly_evalIndependent [Fintype H] [Nonempty H]
    (F : Flow S) (p : LongPar) (w₀ : H → S → ℝ) (d : S → ℝ)
    (hw : ∀ h u, 0 < w₀ h u) (hd : ∀ u, 0 < d u)
    (I : H → S → ℝ) (s s' u : S) :
    lowFrom F p (fun _ h u => w₀ h u) (fun _ u => d u) I s u =
      lowFrom F p (fun _ h u => w₀ h u) (fun _ u => d u) I s' u := by
  apply (lowFrom_evalIndependent_iff_normalized p (fun _ h u => w₀ h u)
    (fun _ u => d u) (fun _ h u => hw h u) (fun _ u => hd u)).2
  intro s₁ s₂ v h
  rfl

end SafeAgents.CountedTime.DivisorClassification
