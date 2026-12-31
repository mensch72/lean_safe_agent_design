import Mathlib
import Trial.Power.Axioms.TwoRatesCycleAccountBounded
import Trial.Power.Axioms.TwoRatesCycleAccountBoundedAux
import Trial.Power.Axioms.TwoRatesCycleAccountBoundedPaths

/-!
# Critical two-rate cycle accounts

Helpers and the critical-case boundedness theorem are developed in this fresh
namespace.  The first results localize Bellman certificates to edges reachable
from the source, so that unreachable edges need not satisfy any hypothesis.
-/

namespace SafeAgents.TwoRates.CycleAccountCritical

open SafeAgents.TwoRates.FiniteHeightAccount
open SafeAgents.TwoRates.CycleAccountBounded
open SafeAgents.TwoRates.CycleAccountUnbounded
open SafeAgents.TwoRates.CycleErasure

universe u

variable {σ : Type u}
variable {step : σ → σ → Prop}

/-- The target of a finite play is reachable from its source. -/
theorem reflTransGen_of_play {s₀ t : σ} (p : FinitePlay step s₀ t) :
    Relation.ReflTransGen step s₀ t := by
  induction p with
  | start => exact Relation.ReflTransGen.refl
  | extend p h ih => exact ih.tail h

/-- A Bellman certificate only on reachable edges bounds every play from the
source.  This is the reachable-edge version of
`CycleAccountBellman.account_le_of_potential`. -/
theorem account_le_of_reachable_potential (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (K : σ → ℝ) (s₀ : σ) (hρ : ∀ s t, 0 ≤ ρ s t)
    (hincrement : ∀ v, u v ≤ K v)
    (hedge : ∀ {s t : σ}, step s t → Relation.ReflTransGen step s₀ s →
      u t + ρ s t * K s ≤ K t)
    {t : σ} (p : FinitePlay step s₀ t) : p.account u ρ ≤ K t := by
  induction p with
  | start => exact hincrement _
  | @extend t v p h ih =>
      rw [FinitePlay.account_extend]
      calc
        u v + ρ t v * p.account u ρ ≤ u v + ρ t v * K t :=
          add_le_add (le_refl (u v)) (mul_le_mul_of_nonneg_left ih (hρ t v))
        _ ≤ K v := hedge h (reflTransGen_of_play p)

/-- A finite reachable-edge Bellman certificate gives one uniform bound. -/
theorem account_bounded_of_reachable_potential [Fintype σ]
    (u : σ → ℝ) (ρ : σ → σ → ℝ) (K : σ → ℝ) (s₀ : σ)
    (hρ : ∀ s t, 0 ≤ ρ s t) (hK : ∀ v, 0 ≤ K v)
    (hincrement : ∀ v, u v ≤ K v)
    (hedge : ∀ {s t : σ}, step s t → Relation.ReflTransGen step s₀ s →
      u t + ρ s t * K s ≤ K t) :
    ∃ C : ℝ, ∀ t : σ, ∀ p : FinitePlay step s₀ t, p.account u ρ ≤ C := by
  classical
  refine ⟨∑ v : σ, K v, ?_⟩
  intro t p
  calc
    p.account u ρ ≤ K t :=
      account_le_of_reachable_potential u ρ K s₀ hρ hincrement hedge p
    _ ≤ ∑ v : σ, K v :=
      Finset.single_le_sum (fun v _ => hK v) (Finset.mem_univ t)

/-- A list of the form `x :: mid ++ [x]`, with every consecutive pair an edge. -/
def IsClosedWalk (step : σ → σ → Prop) (l : List σ) : Prop :=
  ∃ x mid, l = x :: (mid ++ [x]) ∧ (x :: (mid ++ [x])).IsChain step

/-- Two occurrences of a duplicate vertex give an explicit middle split. -/
theorem duplicate_exists_split {α : Type*} {x : α} {l : List α}
    (h : List.Duplicate x l) :
    ∃ pre mid post : List α, l = pre ++ (x :: (mid ++ (x :: post))) := by
  induction h with
  | cons_mem h =>
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem h
      exact ⟨[], pre, post, by simp [List.append_assoc]⟩
  | @cons_duplicate y l h ih =>
      obtain ⟨pre, mid, post, rfl⟩ := ih
      exact ⟨y :: pre, mid, post, by simp [List.append_assoc]⟩

/-- Erasing the segment between two occurrences of a vertex preserves the chain;
the erased segment is itself a closed chain. -/
theorem isChain_erase_middle {x : σ} {pre mid post : List σ}
    (h : (pre ++ (x :: (mid ++ (x :: post)))).IsChain step) :
    (pre ++ (x :: post)).IsChain step ∧ (x :: (mid ++ [x])).IsChain step := by
  rw [List.isChain_append] at h
  rcases h with ⟨hpre, hmid, hconn⟩
  rw [List.isChain_cons_split] at hmid
  rw [List.isChain_append]
  exact ⟨⟨hpre, hmid.2, hconn⟩, hmid.1⟩

/-- Erasing a repeated-vertex middle multiplies the edge product by the removed
closed segment.  This lemma is adapted from m9's checked `Critical.lean` helper. -/
theorem edgeProd_erase_middle (ρ : σ → σ → ℝ) (x : σ) (pre mid post : List σ) :
    edgeProd ρ (pre ++ (x :: (mid ++ (x :: post)))) =
      edgeProd ρ (pre ++ (x :: post)) * edgeProd ρ (x :: (mid ++ [x])) := by
  cases pre with
  | nil =>
      simpa only [List.nil_append, mul_comm] using
        (edgeProd_split ρ x x mid post)
  | cons a pre =>
      simp only [List.cons_append]
      rw [show a :: (pre ++ (x :: (mid ++ (x :: post)))) =
        a :: ((pre ++ (x :: mid)) ++ (x :: post)) by
          simp only [List.cons_append, List.append_assoc]]
      rw [edgeProd_split ρ a x (pre ++ (x :: mid)) post]
      rw [show a :: ((pre ++ (x :: mid)) ++ [x]) =
        a :: (pre ++ (x :: (mid ++ [x]))) by
          simp only [List.cons_append, List.append_assoc]]
      rw [edgeProd_split ρ a x pre (mid ++ [x])]
      rw [edgeProd_split ρ a x pre post]
      ring

/-- Every closed walk factors, at the level of edge products, into simple cycles.
The factors also retain their vertex membership in the original walk. -/
theorem exists_simpleCycle_factors (ρ : σ → σ → ℝ) :
    ∀ (n : ℕ) (l : List σ), l.length = n → IsClosedWalk step l →
      ∃ cs : List (List σ),
        (∀ c ∈ cs, IsSimpleCycle step c) ∧
        (∀ c ∈ cs, ∀ v ∈ c, v ∈ l) ∧
        edgeProd ρ l = (cs.map (fun c => edgeProd ρ (closeCycle c))).prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro l hn hl
      rcases hl with ⟨x, mid, rfl, hchain⟩
      by_cases hnodup : (x :: mid).Nodup
      · refine ⟨[x :: mid], ?_, ?_, ?_⟩
        · intro c hc
          simp only [List.mem_singleton] at hc
          subst c
          exact ⟨hnodup, by simp, by simpa only [closeCycle_cons] using hchain⟩
        · intro c hc v hv
          simp only [List.mem_singleton] at hc
          subst c
          simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hv ⊢
          tauto
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
            mul_one, closeCycle_cons]
      · obtain ⟨a, ha⟩ := List.exists_duplicate_iff_not_nodup.mpr hnodup
        obtain ⟨pre, mid', post, hsplit⟩ := duplicate_exists_split ha
        have hfull : x :: (mid ++ [x]) =
            pre ++ (a :: (mid' ++ (a :: (post ++ [x])))) := by
          calc
            x :: (mid ++ [x]) = (x :: mid) ++ [x] := rfl
            _ = (pre ++ (a :: (mid' ++ (a :: post)))) ++ [x] := by rw [hsplit]
            _ = pre ++ (a :: (mid' ++ (a :: (post ++ [x])))) := by
              simp only [List.cons_append, List.append_assoc]
        rw [hfull] at hchain hn ⊢
        rcases isChain_erase_middle hchain with ⟨hrchain, hcchain⟩
        have hcclosed : IsClosedWalk step (a :: (mid' ++ [a])) :=
          ⟨a, mid', rfl, hcchain⟩
        have hrclosed : IsClosedWalk step (pre ++ (a :: (post ++ [x]))) := by
          cases pre with
          | nil =>
              have hxa : x = a := by
                simp only [List.nil_append, List.cons.injEq] at hsplit
                exact hsplit.1
              subst a
              exact ⟨x, post, by simp, by simpa using hrchain⟩
          | cons b pre =>
              have hxb : x = b := by
                simp only [List.cons_append, List.cons.injEq] at hsplit
                exact hsplit.1
              subst b
              refine ⟨x, pre ++ (a :: post), ?_, ?_⟩
              · simp only [List.cons_append, List.append_assoc]
              · simpa only [List.cons_append, List.append_assoc] using hrchain
        have hclt : (a :: (mid' ++ [a])).length < n := by
          rw [← hn]
          simp only [List.length_append, List.length_cons, List.length_singleton] at ⊢
          omega
        have hrlt : (pre ++ (a :: (post ++ [x]))).length < n := by
          rw [← hn]
          simp only [List.length_append, List.length_cons, List.length_singleton] at ⊢
          omega
        obtain ⟨csC, hCsimple, hCsubset, hCprod⟩ :=
          ih _ hclt _ rfl hcclosed
        obtain ⟨csR, hRsimple, hRsubset, hRprod⟩ :=
          ih _ hrlt _ rfl hrclosed
        refine ⟨csR ++ csC, ?_, ?_, ?_⟩
        · intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact hRsimple c hc
          · exact hCsimple c hc
        · intro c hc v hv
          rcases List.mem_append.mp hc with hc | hc
          · have hmem := hRsubset c hc v hv
            simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hmem ⊢
            tauto
          · have hmem := hCsubset c hc v hv
            simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hmem ⊢
            tauto
        · rw [edgeProd_erase_middle ρ a pre mid' (post ++ [x]), hRprod, hCprod]
          simp only [List.map_append, List.prod_append]

end SafeAgents.TwoRates.CycleAccountCritical
