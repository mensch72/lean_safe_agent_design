import Trial.Rules.EndlessConstantBaseline

/-!
# Uniqueness under a constant long-term baseline and constant positive power

If the power is the same number `P` at every situation of `F`, for every policy and every
solution of the count recursion, then the constant long-term value
`2 ^ (-η * P) / ωr` solves the long-term recursion for every policy. This is the positive-power
analogue of `ConstantBaseline`: the present-power contribution and the discounted later value
cancel exactly, independently of the duration and landing of a move. Consequently feedback and
action-dependent durations do not affect uniqueness.
-/

namespace SafeAgents.OpenHier.ConstantPowerBaseline

open Hierarchy Constrained

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- At constant power `P`, the constant value `2 ^ (-η * P) / ωr` is unchanged by every move. -/
theorem lowAfter_const [Fintype H] (hS : N.Sound) {V : H → Sit ι St → ℝ} {P : ℝ}
    {ix : Σ i, St i} {up : Sit ι St} {a : Ar} (hm : N.Moves (ix :: up))
    (ha : a ∈ N.base.menuAt (ix :: up)) (hP : N.powerOf V (ix :: up) = P) :
    N.lowAfter V (fun _ => (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr) ix up a =
      (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr := by
  unfold lowAfter
  rw [hP]
  have hpoint : ∀ m ∈ ((N.base.model ix.1).moveLawOf ix.2 a).support,
      (2 : ℝ) ^ (-(N.par.η * P)) * stayExp N.par.ωr m.1 +
          expFactor N.par.ωr m.1 * ((2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr) =
        (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr := by
    intro m _
    unfold stayExp
    ring
  rw [Meas.expect_congr hpoint, expect_const, (hS.move ix.1 ix.2 hm.2 a ha).2, one_mul]

/-- The constant baseline solves `LowsOn` for every policy when all powers equal `P` and all edge
values agree with it. -/
theorem lowsOn_const [Fintype H] (hS : N.Sound) {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {P : ℝ} (hp : N.LawsIn F p)
    (hP : ∀ s ∈ F, N.powerOf V s = P)
    (hEdge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
      N.edgeVL s = (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr) :
    N.LowsOn F p V (fun _ => (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr) where
  pos _ _ := div_pos (Real.rpow_pos_of_pos two_pos _) hS.rate
  hand s _ μ hμ := by
    rw [expect_const, (hS.handed s μ hμ).2, one_mul]
  edge s hs hn he := (hEdge s hs hn he).symm
  move ix up hs hm := by
    have hsum : ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a = 1 := by
      have e := (hp (ix :: up) hs hm).2.2
      rwa [Finset.sum_map_toList] at e
    have hlow : ∀ a ∈ (N.base.model ix.1).robotMenu ix.2,
        N.lowAfter V (fun _ => (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr) ix up a =
          (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr := by
      intro a ha
      exact lowAfter_const hS hm ha (hP _ hs)
    rw [Finset.sum_congr rfl fun a ha => congrArg (fun z => p (ix :: up) a * z) (hlow a ha)]
    rw [← Finset.sum_mul, hsum, one_mul]

/-- Every solution of the long-term recursion is the constant baseline. -/
theorem lowsOn_eq_const [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F) {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ} {P : ℝ} (hp : N.LawsIn F p)
    (hP : ∀ s ∈ F, N.powerOf V s = P)
    (hEdge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
      N.edgeVL s = (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr) (h : N.LowsOn F p V W) :
    ∀ s ∈ F, W s = (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr := by
  have hconst : N.LowsOn F p V (fun _ => (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr) :=
    lowsOn_const hS hp hP hEdge
  have e := LowsOn.unique hH hS hF hT hp hconst h
  exact fun s hs => (e s hs).symm

/-- Two steady solutions whose counts have the same constant power have the same long-term
values, even when their policies and goal counts differ. -/
theorem steady_values_unique [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {W W' : Sit ι St → ℝ} {P : ℝ}
    (hP : ∀ s ∈ F, N.powerOf V s = P) (hP' : ∀ s ∈ F, N.powerOf V' s = P)
    (hEdge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
      N.edgeVL s = (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr)
    (h : N.Steady F p V W) (h' : N.Steady F p' V' W') :
    ∀ s ∈ F, W s = W' s := by
  have hW := lowsOn_eq_const hH hS hF hT (h.laws hm) hP hEdge h.lows
  have hW' := lowsOn_eq_const hH hS hF hT (h'.laws hm) hP' hEdge h'.lows
  exact fun s hs => (hW s hs).trans (hW' s hs).symm

/-- Two steady solutions whose counts have the same constant power give the same policy. No
`SameTime`, `NoHand`, or `β ≤ η` assumption is needed. -/
theorem steady_policy_unique [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    {p p' : Sit ι St → Ar → ℝ} {V V' : H → Sit ι St → ℝ} {W W' : Sit ι St → ℝ} {P : ℝ}
    (hP : ∀ s ∈ F, N.powerOf V s = P) (hP' : ∀ s ∈ F, N.powerOf V' s = P)
    (hEdge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
      N.edgeVL s = (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr)
    (h : N.Steady F p V W) (h' : N.Steady F p' V' W') :
    ∀ s ∈ F, N.Moves s → ∀ a, p s a = p' s a := by
  have hW := steady_values_unique hH hS hF hT hm hP hP' hEdge h h'
  intro s hs hs' a
  rw [h.rule s hs hs' a, h'.rule s hs hs' a]
  exact ruleOf_congr hF hW hs hs' a

/-- Exactly one consistent policy under `TimeRuns` when every count solution has the same
constant power `P` on `F` and the edge has the corresponding constant baseline. The power `P`
may be strictly positive. -/
theorem steady_exactly_one [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ q, N.LawsIn F q → ∃ U, N.CountsOn F q U) {P : ℝ}
    (hPower : ∀ q U, N.LawsIn F q → N.CountsOn F q U → ∀ s ∈ F, N.powerOf U s = P)
    (hEdge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
      N.edgeVL s = (2 : ℝ) ^ (-(N.par.η * P)) / N.par.ωr) :
    ∃ p V W, N.LawsIn F p ∧ N.Steady F p V W ∧
      ∀ p' V' W', N.Steady F p' V' W' → ∀ s ∈ F, N.Moves s → ∀ a, p' s a = p s a := by
  obtain ⟨p, V, W, hp, h⟩ := steady_exists hH hS hF hT hm hV
  refine ⟨p, V, W, hp, h, fun p' V' W' h' => ?_⟩
  exact steady_policy_unique hH hS hF hT hm (hPower p' V' (h'.laws hm) h'.counts)
    (hPower p V hp h.counts) hEdge h' h

end SafeAgents.OpenHier.ConstantPowerBaseline
