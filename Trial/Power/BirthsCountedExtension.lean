import Trial.Power.BirthsCountedTime

/-!
# Zero-weight extensions and the divisor

The counted time construction has no separate population argument: a player is
an index `h`, and its effective weight is `w s h u`.  These lemmas make the
population extension explicit by adding an `Option.none` coordinate.  The new
coordinate has weight zero and is dead, while its power is arbitrary.
-/

namespace SafeAgents.CountedExtension

open SafeAgents.CountedTime SafeAgents.WholeLow

variable {S H : Type}

/-- Add a zero-effective-weight coordinate to a counted weight function. -/
def extendWeight (w : S → H → S → ℝ) : S → Option H → S → ℝ
  | _, none, _ => 0
  | s, some h, u => w s h u

/-- Extend powers, giving the added coordinate an arbitrary power `x`. -/
def extendPower (I : H → S → ℝ) (x : ℝ) : Option H → S → ℝ
  | none, _ => x
  | some h, u => I h u

/-- Extend aliveness; the added coordinate is alive nowhere. -/
def extendAlive (alive : H → S → Prop) : Option H → S → Prop
  | none, _ => False
  | some h, u => alive h u

/-- The total effective weight at an evaluation and situation. -/
def totalWeight [Fintype H] (w : S → H → S → ℝ) (s u : S) : ℝ :=
  ∑ h, w s h u

/-- Adding a zero-weight coordinate does not change the weighted powerlessness sum. -/
theorem sum_extendWeight [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ)
    (I : H → S → ℝ) (x : ℝ) (s u : S) :
    (∑ j : Option H, extendWeight w s j u * lowOf ξ (extendPower I x j u)) =
      ∑ h, w s h u * lowOf ξ (I h u) := by
  rw [Fintype.sum_option]
  simp [extendWeight, extendPower]

/-- Adding a zero-weight coordinate does not change total effective weight. -/
theorem totalWeight_extend [Fintype H] (w : S → H → S → ℝ) (s u : S) :
    totalWeight (extendWeight w) s u = totalWeight w s u := by
  rw [totalWeight, totalWeight, Fintype.sum_option]
  simp [extendWeight]

/-- The counted sum after extension, with an arbitrary new divisor. -/
theorem countedSum_extend [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ)
    (n : S → S → ℝ) (I : H → S → ℝ) (x : ℝ) (s u : S) :
    countedSum ξ (extendWeight w) n (extendPower I x) s u =
      (∑ h, w s h u * lowOf ξ (I h u)) / n s u := by
  unfold countedSum
  rw [sum_extendWeight]

/-- If extension leaves the divisor unchanged, it leaves every counted sum unchanged. -/
theorem countedSum_extend_of_divisor_eq [Fintype H] (ξ : ℝ) (w : S → H → S → ℝ)
    (n n' : S → S → ℝ) (I : H → S → ℝ) (x : ℝ) (s u : S)
    (hn : n' s u = n s u) :
    countedSum ξ w n I s u =
      countedSum ξ (extendWeight w) n' (extendPower I x) s u := by
  rw [countedSum_extend, countedSum, hn]

/-- A zero-weight extension with the same divisor has exactly the same long-term value. -/
theorem lowAt_extend_of_divisor_eq [Fintype H] (F : Births.Flow S) (p : Births.LongPar)
    (w : S → H → S → ℝ) (n n' : S → S → ℝ) (I : H → S → ℝ) (x : ℝ) (s : S)
    (hn : ∀ s u, n' s u = n s u) :
    lowAt F p w n I s = lowAt F p (extendWeight w) n' (extendPower I x) s := by
  have hp : present p.ξ p.η w n I s =
      present p.ξ p.η (extendWeight w) n' (extendPower I x) s := by
    funext u
    unfold present
    rw [countedSum_extend_of_divisor_eq p.ξ w n n' I x s u (hn s u)]
  simp only [lowAt, lowFrom, hp]

/-- A divisor computed from total effective weight is invariant under zero-weight extension. -/
theorem lowAt_extend_totalWeightDivisor [Fintype H] (F : Births.Flow S) (p : Births.LongPar)
    (w : S → H → S → ℝ) (d : ℝ → ℝ) (I : H → S → ℝ) (x : ℝ) (s : S) :
    lowAt F p w (fun s u => d (totalWeight w s u)) I s =
      lowAt F p (extendWeight w)
        (fun s u => d (totalWeight (extendWeight w) s u)) (extendPower I x) s := by
  apply lowAt_extend_of_divisor_eq F p w _ _ I x s
  intro s' u
  rw [totalWeight_extend]

/-- Dummy-player invariance for a specified zero-weight extension.  The extended
 divisor `n'` is allowed to differ from the old divisor `n`: this is precisely
 the situation-dependent population dependence at issue. -/
def DummyInvariance [Fintype H] (p : Births.LongPar)
    (w : S → H → S → ℝ) (n n' : S → S → ℝ) : Prop :=
  ∀ (F : Births.Flow S) (I : H → S → ℝ) (s : S) (x : ℝ),
    lowAt F p w n I s = lowAt F p (extendWeight w) n' (extendPower I x) s

/-- An unchanged divisor gives dummy-player invariance for every flow and power profile. -/
theorem dummyInvariance_of_divisor_eq [Fintype H] (p : Births.LongPar)
    (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (hn : ∀ s u, n' s u = n s u) : DummyInvariance p w n n' := by
  intro F I s x
  exact lowAt_extend_of_divisor_eq F p w n n' I x s hn

/-- A divisor depending only on total effective weight gives dummy-player invariance. -/
theorem dummyInvariance_totalWeightDivisor [Fintype H] (p : Births.LongPar)
    (w : S → H → S → ℝ) (d : ℝ → ℝ) :
    DummyInvariance p w (fun s u => d (totalWeight w s u))
      (fun s u => d (totalWeight (extendWeight w) s u)) := by
  intro F I s x
  exact lowAt_extend_totalWeightDivisor F p w d I x s

/-- Aliveness of the added coordinate can be specified separately from its
 (zero) effective weight. -/
def extendAliveWith (alive : H → S → Prop) (newAlive : S → Prop) : Option H → S → Prop
  | none, u => newAlive u
  | some h, u => alive h u

/-- Absent-player invariance for a specified extension.  The added player may
 be alive outside the situations reachable from the evaluation, but not inside
 them. -/
def AbsentInvariance [Fintype H] (p : Births.LongPar)
    (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (alive : H → S → Prop) (newAlive : S → Prop) : Prop :=
  ∀ (F : Births.Flow S) (I : H → S → ℝ) (s : S) (x : ℝ),
    (∀ u, F.Reach s u → ¬ extendAliveWith alive newAlive none u) →
    lowAt F p w n I s = lowAt F p (extendWeight w) n' (extendPower I x) s

/-- An unchanged divisor gives absent-player invariance. -/
theorem absentInvariance_of_divisor_eq [Fintype H] (p : Births.LongPar)
    (w : S → H → S → ℝ) (n n' : S → S → ℝ)
    (alive : H → S → Prop) (newAlive : S → Prop)
    (hn : ∀ s u, n' s u = n s u) : AbsentInvariance p w n n' alive newAlive := by
  intro F I s x _
  exact lowAt_extend_of_divisor_eq F p w n n' I x s hn

/-- Parameters with all four positive constants equal to one. -/
def unitPar : Births.LongPar where
  ξ := 1
  η := 1
  κ := 1
  r := 1
  ξ_pos := by norm_num
  η_pos := by norm_num
  κ_pos := by norm_num
  r_pos := by norm_num

/-- One old player, with weight one and power zero. -/
def oneWeight : Unit → Unit → Unit → ℝ := fun _ _ _ => 1
def oneDivisor : Unit → Unit → ℝ := fun _ _ => 1
def onePower : Unit → Unit → ℝ := fun _ _ => 0

/-- The added player has weight zero but the extended divisor is two. -/
def twoDivisor : Unit → Unit → ℝ := fun _ _ => 2

/-- The one-player edge-only value is one. -/
theorem one_lowAt :
    lowAt (Births.stays : Births.Flow Unit) unitPar oneWeight oneDivisor onePower () = 1 := by
  rw [lowAt, lowFrom_stays]
  norm_num [present, countedSum, oneWeight, oneDivisor, onePower, unitPar, lowOf_zero]

/-- The extended edge-only value is one half, despite the added weight being zero. -/
theorem extended_lowAt :
    lowAt (Births.stays : Births.Flow Unit) unitPar (extendWeight oneWeight) twoDivisor
      (extendPower onePower 0) () = 1 / 2 := by
  rw [lowAt, lowFrom_stays]
  norm_num [present, countedSum, extendWeight, extendPower, oneWeight, twoDivisor,
    onePower, unitPar, lowOf_zero, Fintype.sum_option]

/-- The added coordinate is dead in every situation. -/
theorem added_dead (alive : Unit → Unit → Prop) (u : Unit) :
    ¬ extendAlive alive none u := by
  simp [extendAlive]

/-- The added coordinate has zero effective weight in every evaluation and situation. -/
theorem added_weight_zero (s u : Unit) :
    extendWeight oneWeight s none u = 0 := by
  rfl

/-- **Finite obstruction.** A dead, zero-weight added player changes the counted
long-term value when the divisor changes from one to two.  Thus an arbitrary
situational divisor need not satisfy even the dummy-player invariance law. -/
theorem dead_zero_weight_divisor_counterexample :
    lowAt (Births.stays : Births.Flow Unit) unitPar oneWeight oneDivisor onePower () ≠
      lowAt (Births.stays : Births.Flow Unit) unitPar (extendWeight oneWeight) twoDivisor
        (extendPower onePower 0) () := by
  rw [one_lowAt, extended_lowAt]
  norm_num

/-- The explicit finite model refutes dummy-player invariance for the pair of
 divisors `oneDivisor` and `twoDivisor`. -/
theorem not_dummyInvariance_unit :
    ¬ DummyInvariance (S := Unit) (H := Unit) unitPar oneWeight oneDivisor twoDivisor := by
  intro h
  exact dead_zero_weight_divisor_counterexample (h Births.stays onePower () 0)

/-- The same finite model refutes absent-player invariance: the added player is
 alive nowhere, hence in particular nowhere reachable from the evaluation. -/
theorem not_absentInvariance_unit :
    ¬ AbsentInvariance (S := Unit) (H := Unit) unitPar oneWeight oneDivisor twoDivisor
      (fun _ _ => True) (fun _ => False) := by
  intro h
  apply dead_zero_weight_divisor_counterexample
  apply h Births.stays onePower () 0
  intro u _
  simp [extendAliveWith]

end SafeAgents.CountedExtension
