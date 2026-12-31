import Trial.Power.CountRand
import SafeAgents.Power.RandLow

/-!
# Finite independent waits: a bridge from `eventRule` to the random-wait metric

The count rules in `Trial.Power.CountRand` separate a law of durations from a
multiset of successors.  The metric in `SafeAgents.Power.RandLow` instead reads
their joint law.  This file makes the additional hypothesis explicit: the joint
law is the product of the two finite laws.  At count exponent one, and with the
normalization `κ * lowOf η P = 1 / (1 - exp (-ω))`, the two recursions agree.
-/

namespace SafeAgents

open Set WholeLow

namespace RandomCountBridge

/-- The finite law denoted by a multiset of `(weight, value)` pairs. -/
noncomputable def pairsLaw {X : Type} (D : Multiset (ℝ × X)) : Meas ℝ X :=
  (D.map fun p => p.1 • Meas.pure p.2).sum

/-- Expectation under `pairsLaw` is the weighted multiset sum. -/
theorem expect_pairsLaw {X : Type} (D : Multiset (ℝ × X)) (f : X → ℝ) :
    Meas.expect (pairsLaw D) f = (D.map fun p => p.1 * f p.2).sum := by
  induction D using Multiset.induction with
  | empty => simp [pairsLaw]
  | cons p D ih =>
    simp only [pairsLaw, Multiset.sum_cons, Meas.expect_add, Meas.expect_smul,
      Meas.expect_pure, Multiset.map_cons, Multiset.sum_cons, smul_eq_mul] at ih ⊢
    rw [ih]

/-- The mass of `pairsLaw` is the sum of the weights. -/
theorem mass_pairsLaw {X : Type} (D : Multiset (ℝ × X)) :
    Meas.mass (pairsLaw D) = (D.map Prod.fst).sum := by
  rw [Meas.mass_eq_expect, expect_pairsLaw]
  simp

/-- Nonnegative weights give a nonnegative finite law. -/
theorem nonNeg_pairsLaw {X : Type} {D : Multiset (ℝ × X)}
    (h : ∀ p ∈ D, 0 ≤ p.1) : Meas.NonNeg (pairsLaw D) := by
  induction D using Multiset.induction with
  | empty => simp [pairsLaw, Meas.NonNeg]
  | cons p D ih =>
    simp only [pairsLaw, Multiset.map_cons, Multiset.sum_cons, Meas.NonNeg]
    exact add_nonneg
      (smul_nonneg (h p (Multiset.mem_cons_self p D)) (Meas.isProb_pure p.2).1)
      (ih fun q hq => h q (Multiset.mem_cons_of_mem hq))

/-- A normalized multiset of nonnegative weights denotes a probability law. -/
theorem isProb_pairsLaw {X : Type} {D : Multiset (ℝ × X)}
    (h0 : ∀ p ∈ D, 0 ≤ p.1) (h1 : (D.map Prod.fst).sum = 1) :
    Meas.IsProb (pairsLaw D) :=
  ⟨nonNeg_pairsLaw h0, by rw [mass_pairsLaw, h1]⟩

/-- A wait in the sense of `CountRand` denotes a probability law. -/
theorem isProb_pairsLaw_of_isWait {D : Multiset (ℝ × ℝ)} (hD : IsWait D) :
    Meas.IsProb (pairsLaw D) :=
  isProb_pairsLaw (fun p hp => (hD.1 p hp).1) hD.2

/-- Every point in the support of `pairsLaw` is a value occurring in the multiset. -/
theorem exists_of_mem_support_pairsLaw {X : Type} [DecidableEq X] {D : Multiset (ℝ × X)} {x : X}
    (hx : x ∈ (pairsLaw D).support) : ∃ p ∈ D, p.2 = x := by
  induction D using Multiset.induction with
  | empty => simp [pairsLaw] at hx
  | cons p D ih =>
    simp only [pairsLaw, Multiset.map_cons, Multiset.sum_cons] at hx
    rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
    · exact ⟨p, Multiset.mem_cons_self p D,
        (WholeLow.eq_of_mem_support_pure (Finsupp.support_smul h)).symm⟩
    · obtain ⟨q, hq, hqx⟩ := ih h
      exact ⟨q, Multiset.mem_cons_of_mem hq, hqx⟩

/-- The product law: draw a duration and then independently draw a later value. -/
noncomputable def independentMove {D : Type} (wait : Meas ℝ D) (landing : Meas ℝ ℝ) :
    Meas ℝ (D × ℝ) :=
  Meas.bind wait fun d => WholeLow.afterWait d landing

/-- Finite sure durations, regarded as random durations. -/
noncomputable def waitRand (D : Multiset (ℝ × ℝ)) : Meas ℝ RandTime :=
  Meas.map RandTime.sure (pairsLaw D)

/-- The product of a finite wait law and a finite landing law, for `RandLow`. -/
noncomputable def independentRandMove (D N : Multiset (ℝ × ℝ)) : Meas ℝ (RandTime × ℝ) :=
  independentMove (waitRand D) (pairsLaw N)

/-- The product finite law is a law of one move. -/
theorem isMoveLaw_independentRandMove {D N : Multiset (ℝ × ℝ)} (hD : IsWait D)
    (hN : Meas.IsProb (pairsLaw N)) : IsMoveLaw (independentRandMove D N) where
  prob := (isProb_pairsLaw_of_isWait hD).map RandTime.sure |>.bind fun _ _ => hN.map _
  wait_nonneg z hz := by
    change z ∈ (Meas.bind (waitRand D) fun d => WholeLow.afterWait d (pairsLaw N)).support at hz
    obtain ⟨d, hd, hz'⟩ := WholeLow.exists_of_mem_support_bind hz
    rw [WholeLow.afterWait] at hz'
    obtain ⟨x, hx, rfl⟩ := WholeLow.exists_of_mem_support_map hz'
    exact RandTime.zero_le d

/-- Expectation over the product law is an iterated finite expectation. -/
theorem expect_independentRandMove (D N : Multiset (ℝ × ℝ))
    (F : RandTime × ℝ → ℝ) :
    Meas.expect (independentRandMove D N) F =
      waitMean (fun d => Meas.expect (pairsLaw N) fun x => F (RandTime.sure d, x)) D := by
  rw [independentRandMove, independentMove, Meas.expect_bind, waitRand, Meas.expect_map]
  simp only [WholeLow.afterWait, Meas.expect_map]
  exact expect_pairsLaw D _

end RandomCountBridge

end SafeAgents
