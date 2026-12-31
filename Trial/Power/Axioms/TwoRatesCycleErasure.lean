import Mathlib
import Trial.Power.Axioms.TwoRatesAccountFinite

/-!
# Cycle erasure for accounts on finite directed graphs

This file develops a combinatorial route to uniform bounds. A walk is represented by
its list of vertices. Erasing a closed subwalk leaves a walk with the same head, and
repeating this operation leaves a nodup residual path and a list of simple cycles.
The exact product and length identities are retained throughout the construction.
-/

namespace SafeAgents.TwoRates.CycleErasure

universe u

variable {σ : Type u}

/-- The product of the edge factors along a list of vertices. -/
noncomputable def edgeProd (ρ : σ → σ → ℝ) : List σ → ℝ
  | [] => 1
  | [_] => 1
  | a :: b :: l => ρ a b * edgeProd ρ (b :: l)

@[simp] theorem edgeProd_nil (ρ : σ → σ → ℝ) : edgeProd ρ [] = 1 := rfl

@[simp] theorem edgeProd_singleton (ρ : σ → σ → ℝ) (a : σ) : edgeProd ρ [a] = 1 := rfl

@[simp] theorem edgeProd_cons_cons (ρ : σ → σ → ℝ) (a b : σ) (l : List σ) :
    edgeProd ρ (a :: b :: l) = ρ a b * edgeProd ρ (b :: l) := rfl

/-- Close a nonempty vertex list by appending its first vertex. -/
def closeCycle (l : List σ) : List σ := l ++ l.take 1

@[simp] theorem closeCycle_cons (a : σ) (l : List σ) :
    closeCycle (a :: l) = a :: (l ++ [a]) := by
  simp [closeCycle]

/-- A simple cycle is represented by its distinct vertices, without repeating the head.
The closing edge is part of `closeCycle c`. -/
def IsSimpleCycle (step : σ → σ → Prop) (c : List σ) : Prop :=
  c.Nodup ∧ c ≠ [] ∧ (closeCycle c).IsChain step

/-- The product along a walk whose residual head is known. -/
theorem edgeProd_cons_of_head? (ρ : σ → σ → ℝ) {a b : σ} {r : List σ}
    (hr : r.head? = some b) : edgeProd ρ (a :: r) = ρ a b * edgeProd ρ r := by
  obtain ⟨r', rfl⟩ := List.head?_eq_some_iff.mp hr
  rfl

/-- Splitting at a repeated vertex splits the edge product into the closed prefix and
the suffix starting at the second occurrence. -/
theorem edgeProd_split (ρ : σ → σ → ℝ) (x c : σ) : ∀ (pre post : List σ),
    edgeProd ρ (x :: (pre ++ c :: post)) =
      edgeProd ρ (x :: (pre ++ [c])) * edgeProd ρ (c :: post)
  | [], post => by simp [edgeProd]
  | b :: pre, post => by
      simp only [List.cons_append, edgeProd_cons_cons]
      rw [edgeProd_split ρ b c pre post]
      ring

/-- The output of cycle erasure. Besides the nodup residual and simple cycles, we keep
membership in the original walk (used for reachability), the head, and exact product and
vertex-length identities. -/
structure PreDecomposition (step : σ → σ → Prop) (ρ : σ → σ → ℝ)
    (l r : List σ) (cs : List (List σ)) : Prop where
  chain : l.IsChain step
  residual_chain : r.IsChain step
  head_eq : r.head? = l.head?
  residual_subset : ∀ v, v ∈ r → v ∈ l
  simple_cycles : ∀ c ∈ cs, IsSimpleCycle step c
  cycles_subset : ∀ c ∈ cs, ∀ v ∈ c, v ∈ l
  prod_eq : edgeProd ρ l = edgeProd ρ r *
    (cs.map (fun c => edgeProd ρ (closeCycle c))).prod
  length_eq : l.length = r.length + (cs.map (fun c => c.length)).sum

/-- A decomposition whose residual is nodup. -/
structure Decomposition (step : σ → σ → Prop) (ρ : σ → σ → ℝ)
    (l r : List σ) (cs : List (List σ)) : Prop extends
    toPre : PreDecomposition step ρ l r cs where
  residual_nodup : r.Nodup

/-- Every finite walk has a cycle-erasure decomposition. The induction is structural:
first decompose the tail, prepend its head, and erase at most one newly exposed cycle.
Since the residual was nodup, that new cycle is automatically simple. -/
theorem exists_decomposition (step : σ → σ → Prop) (ρ : σ → σ → ℝ) :
    ∀ (l : List σ), l.IsChain step →
      ∃ r cs, Decomposition step ρ l r cs := by
  intro l
  induction l with
  | nil =>
      intro h
      refine ⟨[], [], Decomposition.mk
        { chain := h
          residual_chain := by simp
          head_eq := rfl
          residual_subset := by simp
          simple_cycles := by simp
          cycles_subset := by simp
          prod_eq := by simp
          length_eq := by simp }
        (by simp)⟩
  | cons a tail ih =>
      intro h
      cases tail with
      | nil =>
          refine ⟨[a], [], Decomposition.mk
            { chain := h
              residual_chain := by simp
              head_eq := rfl
              residual_subset := by simp
              simple_cycles := by simp
              cycles_subset := by simp
              prod_eq := by simp
              length_eq := by simp }
            (by simp)⟩
      | cons b tail =>
          obtain ⟨r, cs, d⟩ := ih h.tail
          have hrhead : r.head? = some b := by simpa using d.head_eq
          have hliftchain : (a :: r).IsChain step := by
            apply d.residual_chain.cons
            intro y hy
            rw [hrhead] at hy
            have hyb : y = b := by
              have : b = y := by simpa using hy
              exact this.symm
            subst y
            exact h.rel
          have lift : PreDecomposition step ρ (a :: b :: tail) (a :: r) cs :=
            { chain := h
              residual_chain := hliftchain
              head_eq := rfl
              residual_subset := by
                intro v hv
                rcases List.mem_cons.mp hv with rfl | hv
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem a (d.residual_subset v hv)
              simple_cycles := d.simple_cycles
              cycles_subset := by
                intro c hc v hv
                exact List.mem_cons_of_mem a (d.cycles_subset c hc v hv)
              prod_eq := by
                rw [edgeProd_cons_cons, edgeProd_cons_of_head? ρ hrhead, d.prod_eq]
                ring
              length_eq := by
                have hlen := d.length_eq
                simp only [List.length_cons] at hlen ⊢
                omega }
          by_cases ha : a ∈ r
          · rcases List.append_of_mem ha with ⟨pre, post, rfl⟩
            have hsplit := List.isChain_cons_split.mp lift.residual_chain
            have hnodup : (pre ++ a :: post).Nodup := d.residual_nodup
            have haPre : a ∉ pre := by
              intro haPre
              have hne := (List.nodup_append.mp hnodup).2.2 a haPre a (by simp)
              exact hne rfl
            have hcycleNodup : (a :: pre).Nodup :=
              List.nodup_cons.mpr ⟨haPre, (List.nodup_append.mp hnodup).1⟩
            refine ⟨a :: post, (a :: pre) :: cs, Decomposition.mk
              { chain := lift.chain
                residual_chain := hsplit.2
                head_eq := rfl
                residual_subset := by
                  intro v hv
                  apply lift.residual_subset v
                  simp only [List.mem_cons, List.mem_append] at hv ⊢
                  tauto
                simple_cycles := by
                  intro c hc
                  rcases List.mem_cons.mp hc with rfl | hc
                  · refine ⟨hcycleNodup, by simp, ?_⟩
                    simpa only [closeCycle_cons, List.cons_append] using hsplit.1
                  · exact lift.simple_cycles c hc
                cycles_subset := by
                  intro c hc v hv
                  rcases List.mem_cons.mp hc with rfl | hc
                  · apply lift.residual_subset v
                    simp only [List.mem_cons, List.mem_append] at hv ⊢
                    tauto
                  · exact lift.cycles_subset c hc v hv
                prod_eq := by
                  rw [lift.prod_eq, edgeProd_split]
                  simp only [List.map_cons, List.prod_cons, closeCycle_cons]
                  ring
                length_eq := by
                  have hlen := lift.length_eq
                  simp only [List.length_cons, List.length_append, List.map_cons,
                    List.sum_cons] at hlen ⊢
                  omega }
              (List.nodup_append.mp hnodup).2.1⟩
          · exact ⟨a :: r, cs, Decomposition.mk lift
              (List.nodup_cons.mpr ⟨ha, d.residual_nodup⟩)⟩

theorem edgeProd_nonneg (ρ : σ → σ → ℝ) (hρ : ∀ a b, 0 ≤ ρ a b) :
    ∀ l : List σ, 0 ≤ edgeProd ρ l
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
      rw [edgeProd_cons_cons]
      exact mul_nonneg (hρ a b) (edgeProd_nonneg ρ hρ (b :: l))

/-- A finite maximum over all nodup vertex lists, with the maximizer retained. -/
theorem exists_nodup_max [Fintype σ] (f : List σ → ℝ) :
    ∃ c : {l : List σ // l.Nodup}, ∀ l : List σ, l.Nodup → f l ≤ f c.val := by
  letI : Nonempty {l : List σ // l.Nodup} := ⟨⟨[], by simp⟩⟩
  obtain ⟨c, hc⟩ := Finite.exists_max (fun c : {l : List σ // l.Nodup} => f c.val)
  exact ⟨c, fun l hl => hc ⟨l, hl⟩⟩

/-- Edge products on nodup residual paths have a uniform bound at least one. -/
theorem exists_nodup_edgeProd_max [Fintype σ] (ρ : σ → σ → ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ l : List σ, l.Nodup → edgeProd ρ l ≤ C := by
  obtain ⟨c, hc⟩ := exists_nodup_max (edgeProd ρ)
  refine ⟨edgeProd ρ c.val, ?_, fun l hl => hc l hl⟩
  have h := hc [] (by simp)
  simpa using h

/-- If `q` bounds a list of nonnegative reals termwise, its product is at most
`q ^ l.length`; nonnegativity of the product is returned at the same time. -/
theorem list_prod_nonneg_and_le_pow {q : ℝ} (hq : 0 ≤ q) :
    ∀ (l : List ℝ), (∀ x ∈ l, 0 ≤ x ∧ x ≤ q) →
      0 ≤ l.prod ∧ l.prod ≤ q ^ l.length
  | [], _ => by simp
  | x :: l, h => by
      have hx := h x (by simp)
      have htail := list_prod_nonneg_and_le_pow hq l (fun y hy => h y (by simp [hy]))
      constructor
      · exact mul_nonneg hx.1 htail.1
      · rw [List.prod_cons, List.length_cons, pow_succ]
        calc
          x * l.prod ≤ q * q ^ l.length := mul_le_mul hx.2 htail.2 htail.1 hq
          _ = q ^ l.length * q := mul_comm _ _

/-- A termwise bound on a natural-number list sum gives a length-times-bound estimate. -/
theorem list_sum_le_length_mul {α : Type*} (f : α → ℕ) (N : ℕ) :
    ∀ (l : List α), (∀ a ∈ l, f a ≤ N) → (l.map f).sum ≤ l.length * N
  | [], _ => by simp
  | a :: l, h => by
      have ha := h a (by simp)
      have htail := list_sum_le_length_mul f N l (fun b hb => h b (by simp [hb]))
      simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add ha htail

/-- On a finite graph, reachable simple-cycle products have a uniform bound `q < 1`
when each is strictly below one. Non-cycles are assigned score zero in the finite maximum. -/
theorem exists_reachable_cycle_max [Fintype σ] (step : σ → σ → Prop) (ρ : σ → σ → ℝ)
    (s₀ : σ) (hρ : ∀ a b, 0 ≤ ρ a b)
    (hcycles : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) → edgeProd ρ (closeCycle c) < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) → edgeProd ρ (closeCycle c) ≤ q := by
  classical
  let score (c : List σ) : ℝ :=
    if IsSimpleCycle step c ∧ (∀ v ∈ c, Relation.ReflTransGen step s₀ v)
    then edgeProd ρ (closeCycle c) else 0
  obtain ⟨c, hc⟩ := exists_nodup_max score
  have hc_nodup : c.val.Nodup := c.property
  by_cases h : IsSimpleCycle step c.val ∧
      (∀ v ∈ c.val, Relation.ReflTransGen step s₀ v)
  · have hclt : edgeProd ρ (closeCycle c.val) < 1 := hcycles c.val h.1 h.2
    have hc0 : 0 ≤ edgeProd ρ (closeCycle c.val) := edgeProd_nonneg ρ hρ _
    refine ⟨score c.val, ?_, ?_, ?_⟩
    · simpa only [score, if_pos h] using hc0
    · simpa only [score, if_pos h] using hclt
    · intro l hl hreach
      have hle := hc l hl.1
      have h' : IsSimpleCycle step l ∧
          (∀ v ∈ l, Relation.ReflTransGen step s₀ v) := ⟨hl, hreach⟩
      simpa only [score, if_pos h'] using hle
  · have hscore : score c.val = 0 := by simp [score, h]
    refine ⟨score c.val, ?_, ?_, ?_⟩
    · rw [hscore]
    · rw [hscore]
      exact zero_lt_one
    · intro l hl hreach
      have hle := hc l hl.1
      have h' : IsSimpleCycle step l ∧
          (∀ v ∈ l, Relation.ReflTransGen step s₀ v) := ⟨hl, hreach⟩
      rw [hscore] at hle ⊢
      simpa only [score, if_pos h'] using hle

end SafeAgents.TwoRates.CycleErasure
