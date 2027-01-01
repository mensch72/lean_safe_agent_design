import Trial.Rules.EndlessRuleOne

/-!
# A self-referential long-term-power rule, reduced to the endless fixed point

The endless-rule development uses the powerlessness count `W = 2^(-ηL)`.  Here we state the
same coupled system directly in terms of long-term power `L`.  In particular, the score of an
action reads the levels `L` at the situations after that action, while the long-term recursion
reads the policy.  The main results convert solutions in both directions and hence transfer the
existing existence and uniqueness theorems to this explicitly self-referential formulation.
-/

namespace SafeAgents.OpenHier.SelfReferential

open Hierarchy Constrained
open SafeAgents.WholeLow

variable {H A Ar ι : Type} {St : ι → Type}
variable {N : OpenHier H A Ar ι St} {F : Finset (Sit ι St)}

/-- The powerlessness counts belonging to a family of long-term powers. -/
noncomputable def lowValues (η : ℝ) (L : Sit ι St → ℝ) : Sit ι St → ℝ :=
  fun s => lowOf η (L s)

/-- The long-term powers belonging to a family of positive powerlessness counts. -/
noncomputable def levelValues (η : ℝ) (W : Sit ι St → ℝ) : Sit ι St → ℝ :=
  fun s => levelL η (W s)

/-- The long-term recursion written with `L` as the unknown.  Its equations say
`2^(-ηL(s)) = W(s)` for the usual endless recursion `W`; no positivity field is needed, since
`2^(-ηL(s))` is positive automatically. -/
structure LevelRecursion [Fintype H] (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (p : Sit ι St → Ar → ℝ) (V : H → Sit ι St → ℝ) (L : Sit ι St → ℝ) : Prop where
  hand : ∀ s ∈ F, ∀ μ, N.base.hand s = some μ →
    lowOf N.par.η (L s) = Meas.expect μ (lowValues N.par.η L)
  edge : ∀ s ∈ F, N.base.hand s = none → N.base.atEdge s = true →
    lowOf N.par.η (L s) = N.edgeVL s
  move : ∀ (ix : Σ i, St i) (up : Sit ι St), ix :: up ∈ F → N.Moves (ix :: up) →
    lowOf N.par.η (L (ix :: up)) =
      ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
        N.lowAfter V (lowValues N.par.η L) ix up a

/-- The robot rule whose action values are computed from the long-term powers after the action. -/
noncomputable def ruleOfLevels (N : OpenHier H A Ar ι St) (L : Sit ι St → ℝ)
    (s : Sit ι St) (a : Ar) : ℝ :=
  softRule (N.base.menuAt s) N.par.β
    (fun c => levelL N.par.η (N.after (lowValues N.par.η L) s c)) a

/-- A coupled solution: counts and long-term power solve their recursions under `p`, and `p` is
the soft rule computed from the later long-term powers. -/
structure Coupled [Fintype H] (N : OpenHier H A Ar ι St) (F : Finset (Sit ι St))
    (p : Sit ι St → Ar → ℝ) (V : H → Sit ι St → ℝ) (L : Sit ι St → ℝ) : Prop where
  counts : N.CountsOn F p V
  levels : LevelRecursion N F p V L
  rule : ∀ s ∈ F, N.Moves s → ∀ a, p s a = ruleOfLevels N L s a

/-- `LevelRecursion` is exactly the usual `LowsOn` recursion after `W = 2^(-ηL)`. -/
theorem levelRecursion_iff_lowsOn [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} :
    LevelRecursion N F p V L ↔ N.LowsOn F p V (lowValues N.par.η L) := by
  constructor
  · intro h
    exact ⟨fun s _ => lowOf_pos _ _, h.hand, h.edge, h.move⟩
  · intro h
    exact ⟨h.hand, h.edge, h.move⟩

/-- At a hand-over, the `L` recursion is the level of the mean powerlessness. -/
theorem LevelRecursion.hand_eq [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (hη : N.par.η ≠ 0)
    (h : LevelRecursion N F p V L) {s : Sit ι St} (hs : s ∈ F) {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) :
    L s = levelL N.par.η (Meas.expect μ (lowValues N.par.η L)) := by
  have e := congrArg (levelL N.par.η) (h.hand s hs μ hμ)
  simpa only [lowValues, levelL_lowOf hη] using e

/-- At the edge, `L` is the level of the given edge count. -/
theorem LevelRecursion.edge_eq [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (hη : N.par.η ≠ 0)
    (h : LevelRecursion N F p V L) {s : Sit ι St} (hs : s ∈ F)
    (hn : N.base.hand s = none) (he : N.base.atEdge s = true) :
    L s = levelL N.par.η (N.edgeVL s) := by
  have e := congrArg (levelL N.par.η) (h.edge s hs hn he)
  simpa only [lowValues, levelL_lowOf hη] using e

/-- At a move, `L` is the level of the policy-weighted long-term recursion. -/
theorem LevelRecursion.move_eq [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (hη : N.par.η ≠ 0)
    (h : LevelRecursion N F p V L) (ix : Σ i, St i) (up : Sit ι St)
    (hs : ix :: up ∈ F) (hm : N.Moves (ix :: up)) :
    L (ix :: up) = levelL N.par.η
      (∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
        N.lowAfter V (lowValues N.par.η L) ix up a) := by
  have e := congrArg (levelL N.par.η) (h.move ix up hs hm)
  simpa only [lowValues, levelL_lowOf hη] using e

/-- The explicitly `L`-reading rule is the old rule at `W = 2^(-ηL)`. -/
theorem ruleOfLevels_eq_ruleOf (L : Sit ι St → ℝ) (s : Sit ι St) (a : Ar) :
    ruleOfLevels N L s a = N.ruleOf (lowValues N.par.η L) s a := by
  rfl

/-- Every coupled `(policy, L)` solution gives an endless `Steady` solution. -/
theorem steady_of_coupled [Fintype H] {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {L : Sit ι St → ℝ} (h : Coupled N F p V L) :
    N.Steady F p V (lowValues N.par.η L) := by
  refine ⟨h.counts, levelRecursion_iff_lowsOn.1 h.levels, ?_⟩
  intro s hs hm a
  exact (h.rule s hs hm a).trans (ruleOfLevels_eq_ruleOf (N := N) L s a)

/-- The endless low-value recursion is unchanged when its values are changed off the closed set. -/
theorem lowsOn_congr [Fintype H] (hF : N.StaysIn F) {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {W W' : Sit ι St → ℝ} (h : ∀ s ∈ F, W s = W' s)
    (hW : N.LowsOn F p V W) : N.LowsOn F p V W' := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    rw [← h s hs]
    exact hW.pos s hs
  · intro s hs μ hμ
    calc
      W' s = W s := (h s hs).symm
      _ = Meas.expect μ W := hW.hand s hs μ hμ
      _ = Meas.expect μ W' := Meas.expect_congr fun s' hs' =>
        h s' (hF.hand s hs μ hμ s' hs')
  · intro s hs hn he
    exact (h s hs).symm.trans (hW.edge s hs hn he)
  · intro ix up hs hm
    calc
      W' (ix :: up) = W (ix :: up) := (h _ hs).symm
      _ = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
          N.lowAfter V W ix up a := hW.move ix up hs hm
      _ = ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p (ix :: up) a *
          N.lowAfter V W' ix up a := by
        apply Finset.sum_congr rfl
        intro a ha
        apply congrArg (fun z : ℝ => p (ix :: up) a * z)
        unfold lowAfter
        apply Meas.expect_congr
        intro m hm'
        rw [h _ (hF.move ix up hs hm a ha m hm')]

/-- A `Steady` solution is unchanged when its values are changed off the closed set. -/
theorem steady_congr [Fintype H] (hF : N.StaysIn F) {p : Sit ι St → Ar → ℝ}
    {V : H → Sit ι St → ℝ} {W W' : Sit ι St → ℝ} (h : ∀ s ∈ F, W s = W' s)
    (hW : N.Steady F p V W) : N.Steady F p V W' := by
  refine ⟨hW.counts, lowsOn_congr hF h hW.lows, ?_⟩
  intro s hs hm a
  exact (hW.rule s hs hm a).trans (ruleOf_congr hF h hs hm a)

/-- Every endless `Steady` solution gives a coupled solution with an explicit `L`.  Off `F`, the
count is first replaced by `1`; this makes the logarithm invertible globally without changing
any equation on `F`. -/
theorem exists_coupled_of_steady [Fintype H] (hF : N.StaysIn F) (hη : N.par.η ≠ 0)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} {W : Sit ι St → ℝ}
    (h : N.Steady F p V W) : ∃ L, Coupled N F p V L := by
  classical
  let W' : Sit ι St → ℝ := fun s => if s ∈ F then W s else 1
  have hWW' : ∀ s ∈ F, W s = W' s := by
    intro s hs
    simp [W', hs]
  have hpos : ∀ s, 0 < W' s := by
    intro s
    by_cases hs : s ∈ F
    · simpa only [W', if_pos hs] using h.lows.pos s hs
    · simp [W', hs]
  have hs' : N.Steady F p V W' := steady_congr hF hWW' h
  let L : Sit ι St → ℝ := levelValues N.par.η W'
  have hlow : lowValues N.par.η L = W' := by
    funext s
    exact lowOf_levelL hη (hpos s)
  refine ⟨L, hs'.counts, ?_, ?_⟩
  · apply levelRecursion_iff_lowsOn.2
    rw [hlow]
    exact hs'.lows
  · intro s hs hm a
    calc
      p s a = N.ruleOf W' s a := hs'.rule s hs hm a
      _ = ruleOfLevels N L s a := by rw [ruleOfLevels_eq_ruleOf (N := N), hlow]

/-- For fixed policy and counts, existence of an explicit `L` solution is equivalent to existence
of the usual endless value solution. -/
theorem exists_coupled_iff_exists_steady [Fintype H] (hF : N.StaysIn F) (hη : N.par.η ≠ 0)
    {p : Sit ι St → Ar → ℝ} {V : H → Sit ι St → ℝ} :
    (∃ L, Coupled N F p V L) ↔ ∃ W, N.Steady F p V W := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨lowValues N.par.η L, steady_of_coupled hL⟩
  · rintro ⟨W, hW⟩
    exact exists_coupled_of_steady hF hη hW

/-- **Existence for the self-referential long-term-power rule.**  This is the existing Brouwer
fixed-point theorem after the exact change of variables `W = 2^(-ηL)`. -/
theorem coupled_exists [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F) (hη : N.par.η ≠ 0)
    (hm : ∀ s ∈ F, N.Moves s → (N.base.menuAt s).Nonempty)
    (hV : ∀ p, N.LawsIn F p → ∃ V, N.CountsOn F p V) :
    ∃ p V L, N.LawsIn F p ∧ Coupled N F p V L := by
  obtain ⟨p, V, W, hp, hW⟩ := steady_exists hH hS hF hT hm hV
  obtain ⟨L, hL⟩ := exists_coupled_of_steady hF hη hW
  exact ⟨p, V, L, hp, hL⟩

/-- For a fixed lawful policy and fixed counts, time running on makes the explicit long-term
power unique on the closed set. -/
theorem LevelRecursion.unique [Fintype H] (hH : N.base.HandLaw) (hS : N.Sound)
    (hF : N.StaysIn F) (hT : N.TimeRuns F) (hη : N.par.η ≠ 0)
    {p : Sit ι St → Ar → ℝ} (hp : N.LawsIn F p) {V : H → Sit ι St → ℝ}
    {L L' : Sit ι St → ℝ} (h : LevelRecursion N F p V L) (h' : LevelRecursion N F p V L') :
    ∀ s ∈ F, L s = L' s := by
  intro s hs
  apply lowOf_inj hη
  exact LowsOn.unique hH hS hF hT hp (levelRecursion_iff_lowsOn.1 h)
    (levelRecursion_iff_lowsOn.1 h') s hs

end SafeAgents.OpenHier.SelfReferential
