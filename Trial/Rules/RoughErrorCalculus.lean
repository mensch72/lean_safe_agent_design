import Trial.Rules.RoughMenuLeastBounds

/-!
# Composition and accumulation of rough-model errors

This file adds the error calculus around `Near`: symmetry, composition with
addition of the one-step and edge errors, and accumulation along a finite chain.
It also gives monotonicity of the older `bound`/`ruleError` bounds and explicit
additive mismatch terms for `BothBounds`.  No menu or relabelling result is
reproved here.
-/

namespace SafeAgents.Rough.ErrorCalculus

open Hierarchy Constrained Finset
open SafeAgents SafeAgents.Rough

variable {H A Ar ι : Type} {St : ι → Type}

/-- `Upto` is reflexive at zero error, without a sign assumption on the number. -/
theorem upto_zero_refl (x : ℝ) : Upto 0 x x := by
  simp [Upto]

/-- Every hierarchy is near itself at zero error. -/
theorem near_refl (N : OpenHier H A Ar ι St) : Near N N 0 0 where
  par := rfl
  humans := rfl
  hand_none _ := Iff.rfl
  hand_law s μ μ' hμ hμ' := by
    have h : μ = μ' := Option.some.inj (hμ.symm.trans hμ')
    subst μ'
    intro a
    simpa using upto_zero_refl (μ a)
  terminal _ _ := rfl
  menu _ _ := rfl
  ways _ _ _ := rfl
  volume _ _ _ := rfl
  aim _ _ _ _ _ := upto_zero_refl _
  move _ _ _ _ _ _ _ _ _ := upto_zero_refl _
  land _ _ _ _ _ _ _ := upto_zero_refl _
  edgeV j s := by simpa using upto_zero_refl (N.edgeV j s)
  edgeVL s := by simpa using upto_zero_refl (N.edgeVL s)

variable {N N' N'' : OpenHier H A Ar ι St} {ε ε₀ δ δ₀ : ℝ}

/-- Symmetry of `Near`, with unchanged error parameters. -/
theorem near_symm (h : Near N N' ε ε₀) : Near N' N ε ε₀ where
  par := h.par.symm
  humans := h.humans.symm
  hand_none s := (h.hand_none s).symm
  hand_law s μ μ' hμ hμ' := by
    have hh := h.hand_law s μ' μ hμ' hμ
    rw [h.par]
    intro a
    exact (hh a).symm
  terminal i x := (h.terminal i x).symm
  menu i x := (h.menu i x).symm
  ways i j x := (h.ways i j x).symm
  volume i j y := (h.volume i j y).symm
  aim i j x y a := by
    rw [h.par]
    exact (h.aim i j x y a).symm
  move i x ht a ha u v hu hv := by
    rw [h.par]
    apply Upto.symm
    have ha' : a ∈ (N.base.model i).robotMenu x := by
      rw [← h.menu i x]
      exact ha
    apply h.move i x ((h.terminal i x).symm.trans ht) a ha' u v hu hv
  land i x ht a ha v hv := by
    apply Upto.symm
    have ha' : a ∈ (N.base.model i).robotMenu x := by
      rw [← h.menu i x]
      exact ha
    exact h.land i x ((h.terminal i x).symm.trans ht) a ha' v hv
  edgeV j s := by
    rw [h.par]
    exact (h.edgeV j s).symm
  edgeVL s := by
    rw [h.par]
    exact (h.edgeVL s).symm

/-- Composition of rough-model comparisons adds both error parameters. -/
theorem near_trans (h : Near N N' ε ε₀) (h' : Near N' N'' δ δ₀) :
    Near N N'' (ε + δ) (ε₀ + δ₀) where
  par := h'.par.trans h.par
  humans := h'.humans.trans h.humans
  hand_none s := (h.hand_none s).trans (h'.hand_none s)
  hand_law s μ μ'' hμ hμ'' := by
    cases hmid : N'.base.hand s with
    | none =>
        have hn : N.base.hand s = none := (h.hand_none s).2 hmid
        rw [hn] at hμ
        simp at hμ
    | some μ' =>
        have h1 := h.hand_law s μ μ' hμ hmid
        have h2 := h'.hand_law s μ' μ'' hmid hμ''
        rw [h.par] at h2
        intro a
        simpa [mul_add] using (h1 a).trans (h2 a)
  terminal i x := (h'.terminal i x).trans (h.terminal i x)
  menu i x := (h'.menu i x).trans (h.menu i x)
  ways i j x := (h'.ways i j x).trans (h.ways i j x)
  volume i j y := (h'.volume i j y).trans (h.volume i j y)
  aim i j x y a := by
    have h1 := h.aim i j x y a
    have h2 := h'.aim i j x y a
    rw [h.par] at h2
    exact h1.trans h2
  move i x ht a ha u v hu hv := by
    have ht' : (N'.base.model i).terminal x = false := (h.terminal i x).trans ht
    have ha' : a ∈ (N'.base.model i).robotMenu x := (h.menu i x).symm ▸ ha
    have h1 := h.move i x ht a ha u v hu hv
    have h2 := h'.move i x ht' a ha' u v hu hv
    rw [h.par] at h2
    exact h1.trans h2
  land i x ht a ha v hv := by
    have ht' : (N'.base.model i).terminal x = false := (h.terminal i x).trans ht
    have ha' : a ∈ (N'.base.model i).robotMenu x := (h.menu i x).symm ▸ ha
    have h1 := h.land i x ht a ha v hv
    have h2 := h'.land i x ht' a ha' v hv
    exact h1.trans h2
  edgeV j s := by
    have h1 := h.edgeV j s
    have h2 := h'.edgeV j s
    rw [h.par] at h2
    simpa [mul_add] using h1.trans h2
  edgeVL s := by
    have h1 := h.edgeVL s
    have h2 := h'.edgeVL s
    rw [h.par] at h2
    simpa [mul_add] using h1.trans h2

/-- A sequence of one-step rough-model comparisons. -/
def NearSeq (M : ℕ → OpenHier H A Ar ι St) (ε ε₀ : ℕ → ℝ) : Prop :=
  ∀ n, Near (M n) (M (n + 1)) (ε n) (ε₀ n)

/-- The two endpoint hierarchies of a finite chain are near, with errors given by
the sums of all one-step and edge errors along the chain. -/
theorem nearSeq_near {M : ℕ → OpenHier H A Ar ι St} {ε ε₀ : ℕ → ℝ}
    (h : NearSeq M ε ε₀) (n : ℕ) :
    Near (M 0) (M n) (∑ k ∈ range n, ε k) (∑ k ∈ range n, ε₀ k) := by
  induction n with
  | zero => simpa using near_refl (M 0)
  | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      exact near_trans ih (h n)

/-- The older closed-form bound is monotone in both error parameters. -/
theorem bound_mono_errors (m : MetricPar) (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    {ε ε₀ δ δ₀ : ℝ} (hε : ε ≤ δ) (h0 : ε₀ ≤ δ₀) (n : ℕ) :
    bound m ε ε₀ n ≤ bound m δ δ₀ n := by
  unfold bound
  apply mul_le_mul_of_nonneg_left _
    (pow_nonneg (zero_le_one.trans (one_le_swing hβ hη)) n)
  exact add_le_add h0 (mul_le_mul_of_nonneg_left hε (Nat.cast_nonneg n))

/-- The older rank-wise probability error is monotone in both error parameters. -/
theorem ruleError_mono_errors (m : MetricPar) (hβ : 0 ≤ m.β) (hη : 0 < m.η)
    {ε ε₀ δ δ₀ : ℝ} (hε : ε ≤ δ) (h0 : ε₀ ≤ δ₀) : ∀ n : ℕ,
    ruleError m ε ε₀ n ≤ ruleError m δ δ₀ n
  | 0 => le_rfl
  | n + 1 => by
      unfold ruleError
      apply mul_le_mul_of_nonneg_left _ two_pos.le
      apply mul_le_mul_of_nonneg_left _ hβ
      apply div_le_div_of_nonneg_right _ hη.le
      exact add_le_add hε (mul_le_mul_of_nonneg_left
        (bound_mono_errors m hβ hη hε h0 n) (by linarith : 0 ≤ 1 + m.η))

/-- The additional long-term-level bound caused by increasing `(ε, ε₀)` by
`(δ, δ₀)`. -/
noncomputable def ruleLMismatch (m : MetricPar) (ε ε₀ δ δ₀ : ℝ) (n : ℕ) : ℝ :=
  ruleL m (ε + δ) (ε₀ + δ₀) n - ruleL m ε ε₀ n

/-- The additional power bound caused by increasing `(ε, ε₀)` by `(δ, δ₀)`. -/
noncomputable def rulePMismatch (m : MetricPar) (ε ε₀ δ δ₀ : ℝ) (n : ℕ) : ℝ :=
  ruleP m (ε + δ) (ε₀ + δ₀) n - ruleP m ε ε₀ n

/-- The explicit long-term-level mismatch term is nonnegative for nonnegative
increments. -/
theorem ruleLMismatch_nonneg (m : MetricPar) {ε ε₀ δ δ₀ : ℝ}
    (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hδ : 0 ≤ δ) (hδ₀ : 0 ≤ δ₀) (n : ℕ) :
    0 ≤ ruleLMismatch m ε ε₀ δ δ₀ n := by
  exact sub_nonneg.2 (MenuLeast.rule_mono_errors m hβ hη hδ hδ₀ n).2

/-- The explicit power mismatch term is nonnegative for nonnegative increments. -/
theorem rulePMismatch_nonneg (m : MetricPar) {ε ε₀ δ δ₀ : ℝ}
    (hβ : 0 ≤ m.β) (hη : 0 < m.η) (hδ : 0 ≤ δ) (hδ₀ : 0 ≤ δ₀) (n : ℕ) :
    0 ≤ rulePMismatch m ε ε₀ δ δ₀ n := by
  exact sub_nonneg.2 (MenuLeast.rule_mono_errors m hβ hη hδ hδ₀ n).1

/-- Valid least-bound certificates can be transported to larger error parameters
by adding the exact differences of the `ruleL` and `ruleP` recurrences. -/
theorem bothBounds_add_mismatch {m : MetricPar} {ε ε₀ δ δ₀ : ℝ} {E F : ℕ → ℝ}
    (hζ : 0 < m.ζ) (hξ : 0 < m.ξ) (hη : 0 < m.η) (hβ : 0 < m.β)
    (hp₀ : 0 < m.p₀) (hω : 0 < m.ωr) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (h0 : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀) (h : BothBounds m ε ε₀ E F) :
    BothBounds m (ε + δ) (ε₀ + δ₀)
      (fun n => E n + ruleLMismatch m ε ε₀ δ δ₀ n)
      (fun n => F n + rulePMismatch m ε ε₀ δ δ₀ n) := by
  have hbase := (bothBounds_iff hζ hξ hη hβ hp₀ hω hε h0).1 h
  apply (bothBounds_iff hζ hξ hη hβ hp₀ hω
    (add_nonneg hε hδ) (add_nonneg h0 hδ₀)).2
  intro n
  obtain ⟨hL, hP⟩ := hbase n
  constructor
  · dsimp only [ruleLMismatch]
    linarith
  · dsimp only [rulePMismatch]
    linarith

/-- Composition of the rank-wise `ruleError` probability bound. -/
theorem ruleError_upto_trans [Fintype H] [Nonempty H]
    (h : Near N N' ε ε₀) (h' : Near N' N'' δ δ₀)
    (hN : N.Ok) (hN'' : N''.Ok) (hS : N.Sound) (hS'' : N''.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h0 : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀)
    {p p'' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc'' : N''.Consistent p'') (n : ℕ) :
    ∀ s, N.Moves s → N.base.rank s < n → ∀ a ∈ N.base.menuAt s,
      Upto (ruleError N.par (ε + δ) (ε₀ + δ₀) (N.base.rank s)) (p s a) (p'' s a) := by
  exact policies_upto (near_trans h h') hN hN'' hS hS'' hξ hη hβ
    (add_nonneg hε hδ) (add_nonneg h0 hδ₀) hc hc'' n

/-- Composition of the full `near_rule` bound, with both mismatch parameters
added explicitly. -/
theorem near_rule_trans [Fintype H] [Nonempty H]
    (h : Near N N' ε ε₀) (h' : Near N' N'' δ δ₀)
    (hN : N.Ok) (hN'' : N''.Ok) (hS : N.Sound) (hS'' : N''.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h0 : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀)
    {p p'' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc'' : N''.Consistent p'') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N''.V p'' j s)| ≤
        bound N.par (ε + δ) (ε₀ + δ₀) (N.base.rank s)) ∧
      |N.P p s - N''.P p'' s| ≤ bound N.par (ε + δ) (ε₀ + δ₀) (N.base.rank s) ∧
      |N.L p s - N''.L p'' s| ≤
        (1 + 1 / N.par.η) * bound N.par (ε + δ) (ε₀ + δ₀) (N.base.rank s) ∧
      (N.Moves s → ∀ a ∈ N.base.menuAt s,
        Upto (bound N.par (ε + δ) (ε₀ + δ₀) (N.base.rank s)) (p s a) (p'' s a)) := by
  exact near_rule (near_trans h h') hN hN'' hS hS'' hξ hη hβ
    (add_nonneg hε hδ) (add_nonneg h0 hδ₀) hc hc'' s

/-- Composition of the sharper `ruleP`/`ruleL` bounds.  The two edge-VL
hypotheses are composed with the same addition of errors. -/
theorem near_both_trans [Fintype H] [Nonempty H]
    (h : Near N N' ε ε₀) (h' : Near N' N'' δ δ₀)
    (hL : ∀ s, Upto (N.par.η * ε₀) (N.edgeVL s) (N'.edgeVL s))
    (hL' : ∀ s, Upto (N'.par.η * δ₀) (N'.edgeVL s) (N''.edgeVL s))
    (hN : N.Ok) (hN'' : N''.Ok) (hS : N.Sound) (hS'' : N''.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) (hβ : 0 ≤ N.par.β)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (h0 : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀)
    {p p'' : Sit ι St → Ar → ℝ} (hc : N.Consistent p)
    (hc'' : N''.Consistent p'') (s : Sit ι St) :
    (∀ j, |levelI N.par.ζ (N.V p j s) - levelI N.par.ζ (N''.V p'' j s)| ≤
        ruleP N.par (ε + δ) (ε₀ + δ₀) (N.base.rank s)) ∧
      |N.P p s - N''.P p'' s| ≤ ruleP N.par (ε + δ) (ε₀ + δ₀) (N.base.rank s) ∧
      |N.L p s - N''.L p'' s| ≤ ruleL N.par (ε + δ) (ε₀ + δ₀) (N.base.rank s) ∧
      (N.Moves s → ∀ a ∈ N.base.menuAt s,
        Upto (ruleP N.par (ε + δ) (ε₀ + δ₀) (N.base.rank s)) (p s a) (p'' s a)) := by
  have hLsum : ∀ s, Upto (N.par.η * (ε₀ + δ₀)) (N.edgeVL s) (N''.edgeVL s) := by
    intro s
    have h2 := hL' s
    rw [h.par] at h2
    simpa [mul_add] using (hL s).trans h2
  exact near_both (near_trans h h') hLsum hN hN'' hS hS'' hξ hη hβ
    (add_nonneg hε hδ) (add_nonneg h0 hδ₀) hc hc'' s

/-- The `ruleError` probability bound accumulated along a finite chain. -/
theorem ruleError_upto_seq [Fintype H] [Nonempty H]
    {M : ℕ → OpenHier H A Ar ι St} {e e₀ : ℕ → ℝ}
    (h : NearSeq M e e₀) (n : ℕ)
    (hN : (M 0).Ok) (hN' : (M n).Ok) (hS : (M 0).Sound) (hS' : (M n).Sound)
    (hξ : 0 < (M 0).par.ξ) (hη : 0 < (M 0).par.η) (hβ : 0 ≤ (M 0).par.β)
    (he : ∀ k, 0 ≤ e k) (he₀ : ∀ k, 0 ≤ e₀ k)
    {p p' : Sit ι St → Ar → ℝ} (hc : (M 0).Consistent p)
    (hc' : (M n).Consistent p') (m : ℕ) :
    ∀ s, (M 0).Moves s → (M 0).base.rank s < m → ∀ a ∈ (M 0).base.menuAt s,
      Upto (ruleError (M 0).par (∑ k ∈ range n, e k) (∑ k ∈ range n, e₀ k)
        ((M 0).base.rank s)) (p s a) (p' s a) := by
  have heSum : 0 ≤ ∑ k ∈ range n, e k :=
    sum_nonneg fun k _ => he k
  have he₀Sum : 0 ≤ ∑ k ∈ range n, e₀ k :=
    sum_nonneg fun k _ => he₀ k
  exact policies_upto (nearSeq_near h n) hN hN' hS hS' hξ hη hβ heSum he₀Sum hc hc' m

/-- The full `near_rule` bound accumulated along a finite chain.  Both error
arguments are the explicit sums of the link errors. -/
theorem near_rule_seq [Fintype H] [Nonempty H]
    {M : ℕ → OpenHier H A Ar ι St} {e e₀ : ℕ → ℝ}
    (h : NearSeq M e e₀) (n : ℕ)
    (hN : (M 0).Ok) (hN' : (M n).Ok) (hS : (M 0).Sound) (hS' : (M n).Sound)
    (hξ : 0 < (M 0).par.ξ) (hη : 0 < (M 0).par.η) (hβ : 0 ≤ (M 0).par.β)
    (he : ∀ k, 0 ≤ e k) (he₀ : ∀ k, 0 ≤ e₀ k)
    {p p' : Sit ι St → Ar → ℝ} (hc : (M 0).Consistent p)
    (hc' : (M n).Consistent p') (s : Sit ι St) :
    (∀ j, |levelI (M 0).par.ζ ((M 0).V p j s) -
        levelI (M 0).par.ζ ((M n).V p' j s)| ≤
      bound (M 0).par (∑ k ∈ range n, e k) (∑ k ∈ range n, e₀ k)
        ((M 0).base.rank s)) ∧
    |(M 0).P p s - (M n).P p' s| ≤
      bound (M 0).par (∑ k ∈ range n, e k) (∑ k ∈ range n, e₀ k)
        ((M 0).base.rank s) ∧
    |(M 0).L p s - (M n).L p' s| ≤
      (1 + 1 / (M 0).par.η) *
        bound (M 0).par (∑ k ∈ range n, e k) (∑ k ∈ range n, e₀ k)
          ((M 0).base.rank s) ∧
    ((M 0).Moves s → ∀ a ∈ (M 0).base.menuAt s,
      Upto (bound (M 0).par (∑ k ∈ range n, e k) (∑ k ∈ range n, e₀ k)
        ((M 0).base.rank s)) (p s a) (p' s a)) := by
  have heSum : 0 ≤ ∑ k ∈ range n, e k :=
    sum_nonneg fun k _ => he k
  have he₀Sum : 0 ≤ ∑ k ∈ range n, e₀ k :=
    sum_nonneg fun k _ => he₀ k
  exact near_rule (nearSeq_near h n) hN hN' hS hS' hξ hη hβ heSum he₀Sum hc hc' s

end SafeAgents.Rough.ErrorCalculus
