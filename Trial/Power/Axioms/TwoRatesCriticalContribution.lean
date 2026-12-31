import Mathlib
import Trial.Power.Axioms.TwoRatesCycleAccountCritical
import Trial.Power.Axioms.TwoRatesCycleAccountCriticalAux
import Trial.Power.Axioms.TwoRatesCycleAccountBoundedAux

/-!
# Critical boundedness by vertex contributions

A unit-product zero-gain cycle has zero increment at every visited vertex.
Consequently, returns to a vertex with positive increment are uniformly strictly
contracting.  The account is expanded as a finite sum of vertex contributions;
the contribution at each such vertex satisfies a scalar geometric recurrence.
-/

namespace SafeAgents.TwoRates.CriticalContribution

open SafeAgents.TwoRates.FiniteHeightAccount
open SafeAgents.TwoRates.CycleErasure
open SafeAgents.TwoRates.CycleAccountBounded
open SafeAgents.TwoRates.CycleAccountUnbounded
open SafeAgents.TwoRates.CycleAccountCritical

universe u

variable {σ : Type u}
variable {step : σ → σ → Prop}

/-! ### From vertex chains to finite plays -/

/-- Prepend one edge to a finite play. -/
def consPlay {s t v : σ} (h : step s t) (p : FinitePlay step t v) :
    FinitePlay step s v :=
  match p with
  | .start _ => .extend (.start s) h
  | .extend q h' => .extend (consPlay h q) h'

/-- The head edge of a two-or-more-vertex chain, with its exact endpoint types. -/
theorem chainHead {s t : σ} {ts : List σ} (h : (s :: t :: ts).IsChain step) :
    step s t := h.rel

/-- The tail of a two-or-more-vertex chain, with its exact list type. -/
theorem chainTail {s t : σ} {ts : List σ} (h : (s :: t :: ts).IsChain step) :
    (t :: ts).IsChain step := h.tail

/-- Build the play with the given vertex chain as its source and targets. -/
def playOfChain (s : σ) : (ts : List σ) → (s :: ts).IsChain step →
    FinitePlay step s (endpoint s ts)
  | [], _ => .start s
  | t :: ts, h => consPlay (chainHead h) (playOfChain t ts (chainTail h))

@[simp] theorem length_consPlay {s t v : σ} (h : step s t) (p : FinitePlay step t v) :
    (consPlay h p).length = p.length + 1 := by
  induction p generalizing s with
  | start => rfl
  | extend p h' ih => simp only [consPlay, FinitePlay.length_extend, ih]

@[simp] theorem length_playOfChain (s : σ) (ts : List σ) (h : (s :: ts).IsChain step) :
    (playOfChain s ts h).length = ts.length := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
      change (consPlay (chainHead h) (playOfChain t ts (chainTail h))).length = (t :: ts).length
      rw [length_consPlay, ih t (chainTail h)]
      rfl

@[simp] theorem targets_consPlay {s t v : σ} (h : step s t) (p : FinitePlay step t v) :
    targets (consPlay h p) = t :: targets p := by
  induction p generalizing s with
  | start => rfl
  | @extend t v p h' ih =>
      simp only [consPlay, targets_extend, ih h, List.cons_append]

@[simp] theorem targets_playOfChain (s : σ) (ts : List σ) (h : (s :: ts).IsChain step) :
    targets (playOfChain s ts h) = ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
      change targets (consPlay (chainHead h) (playOfChain t ts (chainTail h))) = t :: ts
      rw [targets_consPlay, ih t (chainTail h)]

@[simp] theorem prod_consPlay (ρ : σ → σ → ℝ) {s t v : σ}
    (h : step s t) (p : FinitePlay step t v) :
    prod ρ (consPlay h p) = ρ s t * prod ρ p := by
  induction p generalizing s with
  | start => simp [consPlay]
  | extend p h' ih =>
      simp only [consPlay, prod_extend, ih]
      ring

@[simp] theorem prod_playOfChain (ρ : σ → σ → ℝ) (s : σ) (ts : List σ)
    (h : (s :: ts).IsChain step) :
    prod ρ (playOfChain s ts h) = edgeProd ρ (s :: ts) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
      change prod ρ (consPlay (chainHead h) (playOfChain t ts (chainTail h))) =
        edgeProd ρ (s :: t :: ts)
      rw [prod_consPlay, ih t (chainTail h), edgeProd_cons_cons]

@[simp] theorem visits_consPlay {s t v : σ} (w : σ) (h : step s t)
    (p : FinitePlay step t v) :
    Visits w (consPlay h p) ↔ w = s ∨ Visits w p := by
  induction p generalizing s with
  | start => simp [consPlay]
  | extend p h' ih => simp only [consPlay, visits_extend, ih]; tauto

theorem visits_of_mem_playOfChain {w s : σ} {ts : List σ}
    (h : (s :: ts).IsChain step) (hw : w ∈ s :: ts) :
    Visits w (playOfChain s ts h) := by
  induction ts generalizing s with
  | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      subst w
      simp [playOfChain]
  | cons t ts ih =>
      change Visits w (consPlay (chainHead h) (playOfChain t ts (chainTail h)))
      rw [visits_consPlay]
      rcases List.mem_cons.mp hw with hws | hw
      · exact Or.inl hws
      · exact Or.inr (ih (chainTail h) hw)

theorem eqRec_target_length {s t t' : σ} (h : t = t') (p : FinitePlay step s t) :
    (@Eq.rec σ t (fun b _ => FinitePlay step s b) p t' h).length = p.length := by
  cases h
  rfl

theorem eqRec_target_prod (ρ : σ → σ → ℝ) {s t t' : σ} (h : t = t')
    (p : FinitePlay step s t) :
    prod ρ (@Eq.rec σ t (fun b _ => FinitePlay step s b) p t' h) = prod ρ p := by
  cases h
  rfl

theorem eqRec_target_visits (w : σ) {s t t' : σ} (h : t = t')
    (p : FinitePlay step s t) :
    Visits w (@Eq.rec σ t (fun b _ => FinitePlay step s b) p t' h) = Visits w p := by
  cases h
  rfl

theorem increment_eq_zero_of_mem_closed_of_prod_eq_one
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ)
    (hu : ∀ s, 0 ≤ u s) (hρ : ∀ s t, 0 ≤ ρ s t)
    (hcritical : ∀ {v : σ} (c : FinitePlay step v v),
      Relation.ReflTransGen step s₀ v → 0 < c.length →
        prod ρ c = 1 → cycleGain u ρ c = 0)
    {x w : σ} {pre : List σ}
    (hchain : (x :: (pre ++ [x])).IsChain step)
    (hreach : ∀ v ∈ x :: (pre ++ [x]), Relation.ReflTransGen step s₀ v)
    (hprod : edgeProd ρ (x :: (pre ++ [x])) = 1)
    (hw : w ∈ x :: (pre ++ [x])) : u w = 0 := by
  let c0 := playOfChain x (pre ++ [x]) hchain
  have hc0len : c0.length = (pre ++ [x]).length :=
    length_playOfChain x (pre ++ [x]) hchain
  have hc0prod : prod ρ c0 = 1 := by
    rw [show prod ρ c0 = edgeProd ρ (x :: (pre ++ [x])) from
      prod_playOfChain ρ x (pre ++ [x]) hchain]
    exact hprod
  have hc0vis : Visits w c0 := visits_of_mem_playOfChain hchain hw
  have hend : endpoint x (pre ++ [x]) = x := endpoint_append_singleton x x pre
  let c : FinitePlay step x x :=
    @Eq.rec σ (endpoint x (pre ++ [x])) (fun b _ => FinitePlay step x b) c0 x hend
  have hclen : c.length = (pre ++ [x]).length := by
    rw [eqRec_target_length hend c0, hc0len]
  have hcprod : prod ρ c = 1 := by
    rw [eqRec_target_prod ρ hend c0, hc0prod]
  have hcvis : Visits w c := by
    rw [eqRec_target_visits w hend c0]
    exact hc0vis
  have hcpos : 0 < c.length := by rw [hclen]; simp
  have hg : cycleGain u ρ c = 0 :=
    hcritical c (hreach x (by simp)) hcpos hcprod
  exact increment_eq_zero_of_visits_of_unit_cycle_of_cycleGain_eq_zero
    u ρ hu hρ c hcpos hcprod hg hcvis

/-! ### Contribution append algebra -/

/-- The edge product of a snoc is the old product times the new edge factor. -/
theorem edgeProd_snoc (ρ : σ → σ → ℝ) (s : σ) (ts : List σ) (a : σ) :
    edgeProd ρ ((s :: ts) ++ [a]) =
      edgeProd ρ (s :: ts) * ρ (endpoint s ts) a := by
  rw [show (s :: ts) ++ [a] = s :: (ts ++ [a]) by simp]
  rw [← factorProd_eq_edgeProd, ← factorProd_eq_edgeProd]
  simpa using factorProd_append ρ s ts [a]

/-- Appending one vertex scales all old contributions and adds the new vertex's
own contribution. -/
theorem contrib_snoc (u : σ → ℝ) (ρ : σ → σ → ℝ) (w s : σ) (ts : List σ) (a : σ) :
    contrib u ρ w ((s :: ts) ++ [a]) =
      ρ (endpoint s ts) a * contrib u ρ w (s :: ts) + contrib u ρ w [a] := by
  induction ts generalizing s with
  | nil =>
      simp only [List.nil_append, List.singleton_append, endpoint_nil, contrib_cons,
        contrib_nil, edgeProd_singleton, mul_one, add_zero]
      by_cases hsw : s = w <;> by_cases haw : a = w <;>
        simp [hsw, haw, edgeProd_cons_cons, add_comm, mul_comm]
  | cons b ts ih =>
      rw [show (s :: b :: ts) ++ [a] = s :: b :: (ts ++ [a]) by simp]
      conv_lhs => rw [contrib_cons u ρ w s (b :: (ts ++ [a]))]
      conv_rhs => rw [contrib_cons u ρ w s (b :: ts)]
      have hprod := edgeProd_snoc ρ s (b :: ts) a
      rw [show (s :: b :: ts) ++ [a] = s :: b :: (ts ++ [a]) by simp] at hprod
      rw [hprod]
      rw [show b :: (ts ++ [a]) = (b :: ts) ++ [a] by simp]
      rw [ih b]
      simp only [endpoint_cons]
      split_ifs <;> ring

/-- Appending a suffix scales all earlier contributions by the suffix product and
adds the contributions made inside the suffix. -/
theorem contrib_append_scale (u : σ → ℝ) (ρ : σ → σ → ℝ) (w s : σ)
    (ts suf : List σ) :
    contrib u ρ w ((s :: ts) ++ suf) =
      factorProd ρ (endpoint s ts) suf * contrib u ρ w (s :: ts) +
        contrib u ρ w suf := by
  induction suf generalizing s ts with
  | nil => simp
  | cons a suf ih =>
      rw [show (s :: ts) ++ a :: suf = ((s :: ts) ++ [a]) ++ suf by simp]
      rw [show (s :: ts) ++ [a] = s :: (ts ++ [a]) by simp]
      rw [ih]
      rw [show s :: (ts ++ [a]) = (s :: ts) ++ [a] by simp]
      rw [contrib_snoc]
      have hsingle : contrib u ρ w (a :: suf) =
          factorProd ρ a suf * contrib u ρ w [a] + contrib u ρ w suf := by
        simpa using ih a []
      rw [hsingle]
      simp only [endpoint_nil, endpoint_append_singleton, List.singleton_append,
        factorProd_cons]
      ring

end SafeAgents.TwoRates.CriticalContribution
