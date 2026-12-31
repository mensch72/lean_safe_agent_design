import Trial.AxiomPool.OthersPlay

/-!
# Finite-depth simultaneous plays with arbitrarily many sides

`ManyContest k Ω` has `k` sides.  At every move each side has its own finite,
nonempty action type; a plan is behavioural and may depend on the whole action
profile and the chance state.  `reach` uses the product of the sides' local
lots, so the sides act independently.  For `k + 1` sides, `sureIn` treats side
`0` against one coordinated coalition of the other `k` sides.  The main theorem
proves that this backward value is still guaranteed when those `k` sides use
independent behavioural plans.
-/

namespace SafeAgents.Others

open Finset

variable {Ω : Type}

/-- A finite-depth play with `k` simultaneously acting sides. -/
inductive ManyContest (k : ℕ) (Ω : Type) : Type 1
  | done (ω : Ω) : ManyContest k Ω
  | move {A : Fin k → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
      {S : Type} [Fintype S]
      (p : (∀ i, A i) → S → ℝ) (next : S → ManyContest k Ω) : ManyContest k Ω

namespace ManyContest

variable {k : ℕ}

/-- The chances in a play are laws and all continuation plays are valid. -/
def Ok : ManyContest k Ω → Prop
  | done _ => True
  | move p next => (∀ a, IsLaw (p a)) ∧ ∀ s, (next s).Ok

/-- No chance in the play is negative. -/
def Nonneg : ManyContest k Ω → Prop
  | done _ => True
  | move p next => (∀ a s, 0 ≤ p a s) ∧ ∀ s, (next s).Nonneg

/-- A behavioural plan for side `i`. -/
def Plan : (T : ManyContest k Ω) → Fin k → Type
  | done _, _ => Unit
  | move (A := A) (S := S) _ next, i =>
      (A i → ℝ) × ((a : ∀ j, A j) → (s : S) → Plan (next s) i)

/-- All local lots in a side's plan are laws. -/
def PlanOk : (T : ManyContest k Ω) → (i : Fin k) → T.Plan i → Prop
  | done _, _, _ => True
  | move _ next, i, x => IsLaw x.1 ∧ ∀ a s, PlanOk (next s) i (x.2 a s)

/-- The product lot on a dependent finite action-profile type. -/
noncomputable def piLot {A : Fin k → Type} [∀ i, Fintype (A i)]
    (x : ∀ i, A i → ℝ) (a : ∀ i, A i) : ℝ :=
  ∏ i, x i (a i)

/-- A product of independent laws on a dependent finite product is a law. -/
theorem piLot_law {A : Fin k → Type} [∀ i, Fintype (A i)]
    (x : ∀ i, A i → ℝ) (hx : ∀ i, IsLaw (x i)) : IsLaw (piLot x) := by
  induction k with
  | zero =>
      constructor
      · intro a
        simp [piLot]
      · simp [piLot]
  | succ k ih =>
      have htail : IsLaw (piLot (fun j : Fin k => x j.succ)) :=
        ih (A := fun j : Fin k => A j.succ) (fun j : Fin k => x j.succ)
          (fun j => hx j.succ)
      have hp := prodLaw (hx 0) htail
      constructor
      · intro a
        exact Finset.prod_nonneg fun i _ => (hx i).1 (a i)
      · rw [← Equiv.sum_comp (Fin.consEquiv A) (piLot x)]
        rw [Fintype.sum_prod_type]
        simpa only [piLot, Fin.consEquiv_apply, Fin.prod_univ_succ,
          Fin.cons_zero, Fin.cons_succ, Fintype.sum_prod_type] using hp.2

/-- The mean terminal value under independent behavioural plans of all sides. -/
noncomputable def reach (u : Ω → ℝ) : (T : ManyContest k Ω) →
    (∀ i, T.Plan i) → ℝ
  | done ω, _ => u ω
  | move p next, x => ∑ a, piLot (fun i => (x i).1) a *
      ∑ s, p a s * reach u (next s) (fun i => (x i).2 a s)

/-- Expand independent reach at a move into side `0`'s action and one joint
action profile for the other sides. -/
theorem reach_move_cons (u : Ω → ℝ) {A : Fin (k + 1) → Type}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {S : Type} [Fintype S]
    (p : (∀ i, A i) → S → ℝ) (next : S → ManyContest (k + 1) Ω)
    (x : (move p next).Plan 0) (y : (i : Fin k) → (move p next).Plan i.succ) :
    reach u (move p next) (Fin.cons x y) =
      ∑ a, x.1 a * ∑ r, piLot (fun j => (y j).1) r *
        ∑ s, p (Fin.cons a r) s *
          reach u (next s) (Fin.cons (x.2 (Fin.cons a r) s)
            (fun j => (y j).2 (Fin.cons a r) s)) := by
  change (∑ a : (∀ i, A i), piLot (fun i => (Fin.cons x y i).1) a *
    ∑ s, p a s * reach u (next s) (fun i => (Fin.cons x y i).2 a s)) = _
  rw [← Equiv.sum_comp (Fin.consEquiv A) (fun a =>
    piLot (fun i => (Fin.cons x y i).1) a *
      ∑ s, p a s * reach u (next s) (fun i => (Fin.cons x y i).2 a s))]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, piLot, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro s _
  have hplan : (fun i => (Fin.cons x y i).2 (Fin.cons a r) s) =
      Fin.cons (x.2 (Fin.cons a r) s) (fun j => (y j).2 (Fin.cons a r) s) := by
    exact (Fin.cons_self_tail _).symm
  rw [hplan]
  ring

/-- Backward recursion for side `0`, with the other `k` sides as one coalition.
Thus the lot over their joint action profiles may correlate those sides. -/
noncomputable def sureIn (u : Ω → ℝ) : ManyContest (k + 1) Ω → ℝ
  | done ω => u ω
  | move (A := A) p next =>
      sureHidden fun (a : A 0) (r : (j : Fin k) → A j.succ) =>
        ∑ s, p (Fin.cons a r) s * sureIn u (next s)

/-- The backward coalition value is guaranteed against independent plans of
all the other sides. -/
theorem sureIn_guaranteed (u : Ω → ℝ) : ∀ T : ManyContest (k + 1) Ω, T.Nonneg →
    ∃ x : T.Plan 0, T.PlanOk 0 x ∧
      ∀ y : (i : Fin k) → T.Plan i.succ,
        (∀ i, T.PlanOk i.succ (y i)) →
          T.sureIn u ≤ T.reach u (Fin.cons x y)
  | done _, _ => ⟨(), trivial, fun _ _ => by simp [sureIn, reach]⟩
  | move (A := A) (S := S) p next, h => by
    choose w hw g using fun s => sureIn_guaranteed u (next s) (h.2 s)
    let M : A 0 → ((j : Fin k) → A j.succ) → ℝ := fun a r =>
      ∑ s, p (Fin.cons a r) s * sureIn u (next s)
    obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec M
    let X : (move p next).Plan 0 := (x, fun _ s => w s)
    have hX : (move p next).PlanOk 0 X := ⟨hx, fun _ s => hw s⟩
    refine ⟨X, hX, ?_⟩
    intro y hy
    let q : ((j : Fin k) → A j.succ) → ℝ := piLot (fun j => (y j).1)
    let N : A 0 → ((j : Fin k) → A j.succ) → ℝ := fun a r =>
      ∑ s, p (Fin.cons a r) s *
        reach u (next s) (Fin.cons (w s)
          (fun j => (y j).2 (Fin.cons a r) s))
    have hq : IsLaw q := piLot_law (fun j => (y j).1) (fun j => (hy j).1)
    have hMN : ∀ a r, M a r ≤ N a r := by
      intro a r
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (g s (fun j => (y j).2 (Fin.cons a r) s)
          (fun j => (hy j).2 (Fin.cons a r) s)) (h.1 (Fin.cons a r) s)
    have hn := Contest.node_ge hx hq h1 hMN
    change sureHidden M ≤ reach u (move p next) (Fin.cons X y)
    rw [reach_move_cons u p next X y]
    simpa only [q, N, X] using hn

/-- The explicit four-side case: side `0` guarantees the backward coalition
value against three independent behavioural opponents. -/
theorem sureIn_guaranteed_four (u : Ω → ℝ) (T : ManyContest 4 Ω) (hT : T.Nonneg) :
    ∃ x : T.Plan 0, T.PlanOk 0 x ∧
      ∀ y : (i : Fin 3) → T.Plan i.succ,
        (∀ i, T.PlanOk i.succ (y i)) →
          T.sureIn u ≤ T.reach u (Fin.cons x y) :=
  sureIn_guaranteed (k := 3) u T hT

end ManyContest
end SafeAgents.Others
