import Mathlib
import Trial.Power.Axioms.TwoRatesCycleErasure
import Trial.Power.Axioms.TwoRatesCycleAccountBellman
import Trial.Power.Axioms.TwoRatesAccountAcyclic

/-!
# Uniform bounds for two-rate accounts on finite cyclic graphs

The proofs here use target lists.  If `ts = [t₁, ..., tₙ]`, then `transfer u ρ s m ts`
starts with the incoming account `m` at `s` and successively visits the targets `tᵢ`.
Splitting off a final block gives an affine recurrence; cycle erasure supplies a
uniform contraction for a sufficiently long block.
-/

namespace SafeAgents.TwoRates.CycleAccountBounded

open SafeAgents.TwoRates.FiniteHeightAccount
open SafeAgents.TwoRates.CycleErasure

universe u

variable {σ : Type u}
variable {step : σ → σ → Prop}

/-- The vertex reached after following a target list, or the initial vertex for `[]`. -/
def endpoint (s : σ) : List σ → σ
  | [] => s
  | t :: ts => endpoint t ts

@[simp] theorem endpoint_nil (s : σ) : endpoint s [] = s := rfl
@[simp] theorem endpoint_cons (s t : σ) (ts : List σ) :
    endpoint s (t :: ts) = endpoint t ts := rfl

/-- Product of the factors on the edges from `s` through a target list. -/
noncomputable def factorProd (ρ : σ → σ → ℝ) (s : σ) : List σ → ℝ
  | [] => 1
  | t :: ts => ρ s t * factorProd ρ t ts

@[simp] theorem factorProd_nil (ρ : σ → σ → ℝ) (s : σ) :
    factorProd ρ s [] = 1 := rfl
@[simp] theorem factorProd_cons (ρ : σ → σ → ℝ) (s t : σ) (ts : List σ) :
    factorProd ρ s (t :: ts) = ρ s t * factorProd ρ t ts := rfl

/-- Transfer an incoming account through a target list. -/
noncomputable def transfer (u : σ → ℝ) (ρ : σ → σ → ℝ) (s : σ) (m : ℝ) :
    List σ → ℝ
  | [] => m
  | t :: ts => transfer u ρ t (u t + ρ s t * m) ts

@[simp] theorem transfer_nil (u : σ → ℝ) (ρ : σ → σ → ℝ) (s : σ) (m : ℝ) :
    transfer u ρ s m [] = m := rfl
@[simp] theorem transfer_cons (u : σ → ℝ) (ρ : σ → σ → ℝ) (s t : σ) (m : ℝ)
    (ts : List σ) :
    transfer u ρ s m (t :: ts) = transfer u ρ t (u t + ρ s t * m) ts := rfl

theorem factorProd_eq_edgeProd (ρ : σ → σ → ℝ) (s : σ) (ts : List σ) :
    factorProd ρ s ts = edgeProd ρ (s :: ts) := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => exact congrArg (fun x => ρ s t * x) (ih t)

theorem factorProd_nonneg (ρ : σ → σ → ℝ) (hρ : ∀ a b, 0 ≤ ρ a b)
    (s : σ) (ts : List σ) : 0 ≤ factorProd ρ s ts := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih => exact mul_nonneg (hρ s t) (ih t)

theorem transfer_nonneg (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (hu : ∀ v, 0 ≤ u v) (hρ : ∀ a b, 0 ≤ ρ a b)
    (s : σ) (m : ℝ) (hm : 0 ≤ m) (ts : List σ) :
    0 ≤ transfer u ρ s m ts := by
  induction ts generalizing s m with
  | nil => exact hm
  | cons t ts ih =>
      exact ih t (u t + ρ s t * m) (add_nonneg (hu t) (mul_nonneg (hρ s t) hm))

/-- Appending target lists composes transfers, with `endpoint` supplying the middle vertex. -/
theorem transfer_append (u : σ → ℝ) (ρ : σ → σ → ℝ) (s : σ) (m : ℝ)
    (pre suf : List σ) :
    transfer u ρ s m (pre ++ suf) =
      transfer u ρ (endpoint s pre) (transfer u ρ s m pre) suf := by
  induction pre generalizing s m with
  | nil => rfl
  | cons t pre ih =>
      simp only [List.cons_append, transfer_cons, endpoint_cons]
      exact ih (s := t) (m := u t + ρ s t * m)

theorem factorProd_append (ρ : σ → σ → ℝ) (s : σ) (pre suf : List σ) :
    factorProd ρ s (pre ++ suf) =
      factorProd ρ s pre * factorProd ρ (endpoint s pre) suf := by
  induction pre generalizing s with
  | nil => simp
  | cons t pre ih =>
      simp only [List.cons_append, factorProd_cons, endpoint_cons, ih]
      ring

/-- The transfer is affine in its incoming account. -/
theorem transfer_eq_offset_add_prod_mul (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (s : σ) (m : ℝ) (ts : List σ) :
    transfer u ρ s m ts = transfer u ρ s 0 ts + factorProd ρ s ts * m := by
  induction ts generalizing s m with
  | nil => simp
  | cons t ts ih =>
      simp only [transfer_cons, factorProd_cons]
      rw [ih (s := t) (m := u t + ρ s t * m),
        ih (s := t) (m := u t + ρ s t * 0)]
      ring

/-- The source of a suffix after a prefix still gives a chain. -/
theorem chain_endpoint_append {s : σ} {pre suf : List σ}
    (h : (s :: (pre ++ suf)).IsChain step) :
    (endpoint s pre :: suf).IsChain step := by
  induction pre generalizing s with
  | nil => exact h
  | cons t pre ih =>
      exact ih (s := t) h.tail

theorem endpoint_mem (s : σ) (ts : List σ) : endpoint s ts ∈ s :: ts := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
      simp only [endpoint_cons, List.mem_cons]
      rcases List.mem_cons.mp (ih t) with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

theorem reachable_prefix_append {s₀ s : σ} {pre suf : List σ}
    (h : ∀ v ∈ s :: (pre ++ suf), Relation.ReflTransGen step s₀ v) :
    ∀ v ∈ s :: pre, Relation.ReflTransGen step s₀ v := by
  intro v hv
  apply h
  simp only [List.mem_cons, List.mem_append] at hv ⊢
  rcases hv with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem reachable_endpoint_append {s₀ s : σ} {pre suf : List σ}
    (h : ∀ v ∈ s :: (pre ++ suf), Relation.ReflTransGen step s₀ v) :
    ∀ v ∈ endpoint s pre :: suf, Relation.ReflTransGen step s₀ v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · apply h
    have hm := endpoint_mem s pre
    simp only [List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · apply h
    simp only [List.mem_cons, List.mem_append]
    exact Or.inr (Or.inr hv)

theorem transfer_eq_pathAccountAux (u : σ → ℝ) (ρ : σ → σ → ℝ)
    (s : σ) (m : ℝ) (ts : List σ) :
    transfer u ρ s m ts = SafeAgents.TwoRatesFinite.pathAccountAux u ρ s m ts := by
  induction ts generalizing s m with
  | nil => rfl
  | cons t ts ih =>
      simp only [transfer_cons, SafeAgents.TwoRatesFinite.pathAccountAux_cons, ih]

/-- A finite-horizon bound for the offset (the transfer of incoming account zero). -/
theorem transfer_offset_le (u : σ → ℝ) (ρ : σ → σ → ℝ) {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hu0 : ∀ v, 0 ≤ u v) (huM : ∀ v, u v ≤ M)
    (hρ0 : ∀ a b, 0 ≤ ρ a b) (hρR : ∀ a b, ρ a b ≤ R)
    (ts : List σ) (s : σ) :
    transfer u ρ s 0 ts ≤ M * SafeAgents.TwoRates.geomSum R ts.length := by
  rw [transfer_eq_pathAccountAux]
  have h := SafeAgents.TwoRatesFinite.pathAccountAux_bound
    (u := u) (ρ := ρ) (M := M) (R := R) hM hR
    (fun v => by rw [abs_of_nonneg (hu0 v)]; exact huM v)
    (fun a b => by rw [abs_of_nonneg (hρ0 a b)]; exact hρR a b)
    ts 0 le_rfl s 0 (by simp)
  calc
    SafeAgents.TwoRatesFinite.pathAccountAux u ρ s 0 ts ≤
        |SafeAgents.TwoRatesFinite.pathAccountAux u ρ s 0 ts| := le_abs_self _
    _ ≤ M * SafeAgents.TwoRates.geomSum R ts.length + R ^ ts.length * 0 := h
    _ = M * SafeAgents.TwoRates.geomSum R ts.length := by ring

/-- A finite-horizon bound for a product, with the exponent subsequently weakened to `L`. -/
theorem factorProd_le_pow (ρ : σ → σ → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hρ0 : ∀ a b, 0 ≤ ρ a b) (hρR : ∀ a b, ρ a b ≤ R)
    (s : σ) (ts : List σ) : factorProd ρ s ts ≤ R ^ ts.length := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
      rw [factorProd_cons, List.length_cons]
      calc
        ρ s t * factorProd ρ t ts ≤ R * R ^ ts.length :=
          mul_le_mul (hρR s t) (ih t) (factorProd_nonneg ρ hρ0 t ts) hR
        _ = R ^ (ts.length + 1) := by rw [pow_succ]; ring

/-- Cycle erasure gives a sufficiently long block whose product is uniformly below one. -/
theorem exists_long_block_contraction [Fintype σ] (step : σ → σ → Prop)
    (ρ : σ → σ → ℝ) (s₀ : σ) (hρ : ∀ a b, 0 ≤ ρ a b)
    (hcycles : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) →
        edgeProd ρ (closeCycle c) < 1) :
    ∃ (L : ℕ) (Q : ℝ), 0 < L ∧ 0 ≤ Q ∧ Q < 1 ∧
      ∀ (s : σ) (ts : List σ), (s :: ts).IsChain step →
        (∀ v ∈ s :: ts, Relation.ReflTransGen step s₀ v) →
          L ≤ ts.length → factorProd ρ s ts ≤ Q := by
  classical
  obtain ⟨q, hq0, hq1, hq⟩ :=
    exists_reachable_cycle_max step ρ s₀ hρ hcycles
  obtain ⟨C, hC1, hC⟩ := exists_nodup_edgeProd_max ρ
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hCpos : 0 < C := zero_lt_one.trans_le hC1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (x := 1 / (C + 1)) (y := q) (by positivity) hq1
  let N := Fintype.card σ
  let L := N + n * N + 1
  let Q := C * q ^ (n + 1)
  have hL : 0 < L := by dsimp [L]; omega
  have hQ0 : 0 ≤ Q := by
    dsimp [Q]
    exact mul_nonneg hC0 (pow_nonneg hq0 _)
  have hpow : q ^ (n + 1) ≤ q ^ n := by
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_left hq1.le (pow_nonneg hq0 n)
  have hQ1 : Q < 1 := by
    have h₁ : C * q ^ (n + 1) ≤ C * q ^ n :=
      mul_le_mul_of_nonneg_left hpow hC0
    have h₂ : C * q ^ n < C * (1 / (C + 1)) :=
      mul_lt_mul_of_pos_left hn hCpos
    have h₃ : C * (1 / (C + 1)) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    exact h₁.trans_lt (h₂.trans h₃)
  refine ⟨L, Q, hL, hQ0, hQ1, ?_⟩
  intro s ts hchain hreach hLts
  obtain ⟨r, cs, d⟩ := exists_decomposition step ρ (s :: ts) hchain
  have hrlen : r.length ≤ N := by
    dsimp [N]
    exact d.residual_nodup.length_le_card
  have hclen : ∀ c ∈ cs, c.length ≤ N := by
    intro c hc
    dsimp [N]
    exact (d.simple_cycles c hc).1.length_le_card
  have hsum : (cs.map (fun c => c.length)).sum ≤ cs.length * N :=
    list_sum_le_length_mul (fun c : List σ => c.length) N cs hclen
  have hcs : n + 1 ≤ cs.length := by
    by_contra hnot
    have hle : cs.length ≤ n := by omega
    have hmul : cs.length * N ≤ n * N := Nat.mul_le_mul_right N hle
    have hlen := d.length_eq
    simp only [List.length_cons] at hlen
    have hupper : ts.length + 1 ≤ N + n * N := by
      calc
        ts.length + 1 = r.length + (cs.map (fun c => c.length)).sum := hlen
        _ ≤ N + cs.length * N := Nat.add_le_add hrlen hsum
        _ ≤ N + n * N := Nat.add_le_add_left hmul N
    dsimp [L] at hLts
    omega
  have hcyc : 0 ≤ (cs.map (fun c => edgeProd ρ (closeCycle c))).prod ∧
      (cs.map (fun c => edgeProd ρ (closeCycle c))).prod ≤ q ^ cs.length := by
    simpa only [List.length_map] using
      (list_prod_nonneg_and_le_pow hq0
        (cs.map (fun c => edgeProd ρ (closeCycle c))) (by
          intro x hx
          rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
          constructor
          · exact edgeProd_nonneg ρ hρ _
          · apply hq c (d.simple_cycles c hc)
            intro v hv
            exact hreach v (d.cycles_subset c hc v hv)))
  have hres : edgeProd ρ r ≤ C := hC r d.residual_nodup
  have hprod : edgeProd ρ (s :: ts) ≤ C * q ^ (n + 1) := by
    rw [d.prod_eq]
    calc
      edgeProd ρ r * (cs.map (fun c => edgeProd ρ (closeCycle c))).prod
          ≤ C * q ^ cs.length := mul_le_mul hres hcyc.2 hcyc.1 hC0
      _ ≤ C * q ^ (n + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq1.le hcs) hC0
  rw [factorProd_eq_edgeProd]
  dsimp [Q]
  exact hprod

/-- A uniform affine bound for target-list transfers when every long final block contracts. -/
theorem transfer_le_of_block_contraction (u : σ → ℝ) (ρ : σ → σ → ℝ)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 1 ≤ R)
    (hu0 : ∀ v, 0 ≤ u v) (huM : ∀ v, u v ≤ M)
    (hρ0 : ∀ a b, 0 ≤ ρ a b) (hρR : ∀ a b, ρ a b ≤ R)
    {L : ℕ} {Q : ℝ} (hL : 0 < L) (hQ0 : 0 ≤ Q) (hQ1 : Q < 1)
    (s₀ s : σ) (m : ℝ) (hm : 0 ≤ m)
    (hblock : ∀ (a : σ) (bs : List σ), (a :: bs).IsChain step →
      (∀ v ∈ a :: bs, Relation.ReflTransGen step s₀ v) →
        L ≤ bs.length → factorProd ρ a bs ≤ Q) :
    ∀ ts : List σ, (s :: ts).IsChain step →
      (∀ v ∈ s :: ts, Relation.ReflTransGen step s₀ v) →
        transfer u ρ s m ts ≤
          (M * SafeAgents.TwoRates.geomSum R L) / (1 - Q) + R ^ L * m := by
  let B := M * SafeAgents.TwoRates.geomSum R L
  let C := B / (1 - Q)
  let D := R ^ L
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hden : 0 < 1 - Q := sub_pos.mpr hQ1
  have hgeom0 : 0 ≤ SafeAgents.TwoRates.geomSum R L := by
    rw [SafeAgents.TwoRates.geomSum]
    exact Finset.sum_nonneg (fun i _ => pow_nonneg hR0 i)
  have hB0 : 0 ≤ B := mul_nonneg hM hgeom0
  have hD0 : 0 ≤ D := pow_nonneg hR0 L
  have hBC : B ≤ C := by
    dsimp [B, C]
    rw [le_div_iff₀ hden]
    have hBQ : 0 ≤ (M * SafeAgents.TwoRates.geomSum R L) * Q :=
      mul_nonneg hB0 hQ0
    nlinarith
  have hCid : B + Q * C = C := by
    dsimp [C]
    field_simp [ne_of_gt hden]
    ring
  change ∀ ts : List σ, (s :: ts).IsChain step →
    (∀ v ∈ s :: ts, Relation.ReflTransGen step s₀ v) →
      transfer u ρ s m ts ≤ C + D * m
  intro ts hchain hreach
  suffices hP : ∀ n : ℕ, ∀ bs : List σ, bs.length = n →
      (s :: bs).IsChain step →
      (∀ v ∈ s :: bs, Relation.ReflTransGen step s₀ v) →
        transfer u ρ s m bs ≤ C + D * m by
    exact hP ts.length ts rfl hchain hreach
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro bs hn hchain hreach
      by_cases hshort : bs.length < L
      · have hlenL : bs.length ≤ L := by omega
        have hoff : transfer u ρ s 0 bs ≤ B := by
          have h := transfer_offset_le u ρ hM hR0 hu0 huM hρ0 hρR bs s
          exact h.trans (mul_le_mul_of_nonneg_left
            (SafeAgents.TwoRates.geomSum_mono hR0 hlenL) hM)
        have hprod : factorProd ρ s bs ≤ D := by
          have h := factorProd_le_pow ρ hR0 hρ0 hρR s bs
          exact h.trans (pow_le_pow_right₀ hR hlenL)
        have hmul : factorProd ρ s bs * m ≤ D * m :=
          mul_le_mul_of_nonneg_right hprod hm
        rw [transfer_eq_offset_add_prod_mul]
        exact (add_le_add hoff hmul).trans (add_le_add hBC le_rfl)
      · have hLbs : L ≤ bs.length := by omega
        let k := bs.length - L
        let pre := bs.take k
        let suf := bs.drop k
        have hpre_suf : pre ++ suf = bs := by
          dsimp [pre, suf, k]
          exact List.take_append_drop _ _
        have hsuflen : suf.length = L := by
          dsimp [suf, k]
          rw [List.length_drop]
          omega
        have hprelen : pre.length = bs.length - L := by
          dsimp [pre, k]
          rw [List.length_take, min_eq_left (Nat.sub_le _ _)]
        have hprelt : pre.length < n := by
          rw [hprelen]
          omega
        have hchain' : (s :: (pre ++ suf)).IsChain step := by
          rw [hpre_suf]
          exact hchain
        have hreach' : ∀ v ∈ s :: (pre ++ suf),
            Relation.ReflTransGen step s₀ v := by
          rw [hpre_suf]
          exact hreach
        have hprechain : (s :: pre).IsChain step := by
          have happend : ((s :: pre) ++ suf).IsChain step := by
            simpa only [List.cons_append] using hchain'
          exact (List.isChain_append.mp happend).1
        have hprereach : ∀ v ∈ s :: pre, Relation.ReflTransGen step s₀ v :=
          reachable_prefix_append hreach'
        have hsufchain : (endpoint s pre :: suf).IsChain step :=
          chain_endpoint_append hchain'
        have hsufreach : ∀ v ∈ endpoint s pre :: suf,
            Relation.ReflTransGen step s₀ v := reachable_endpoint_append hreach'
        have hprodSuf : factorProd ρ (endpoint s pre) suf ≤ Q :=
          hblock _ _ hsufchain hsufreach (by rw [hsuflen])
        have hoffSuf : transfer u ρ (endpoint s pre) 0 suf ≤ B := by
          have h := transfer_offset_le u ρ hM hR0 hu0 huM hρ0 hρR suf (endpoint s pre)
          rw [hsuflen] at h
          exact h
        have hprefix : transfer u ρ s m pre ≤ C + D * m :=
          ih pre.length hprelt pre rfl hprechain hprereach
        have hprefix0 : 0 ≤ transfer u ρ s m pre :=
          transfer_nonneg u ρ hu0 hρ0 s m hm pre
        have hmul : factorProd ρ (endpoint s pre) suf * transfer u ρ s m pre ≤
            Q * transfer u ρ s m pre :=
          mul_le_mul_of_nonneg_right hprodSuf hprefix0
        have hmul' : Q * transfer u ρ s m pre ≤ Q * (C + D * m) :=
          mul_le_mul_of_nonneg_left hprefix hQ0
        have hDm : 0 ≤ D * m := mul_nonneg hD0 hm
        have hQD : Q * (D * m) ≤ D * m := by
          simpa using mul_le_mul_of_nonneg_right hQ1.le hDm
        rw [← hpre_suf, transfer_append, transfer_eq_offset_add_prod_mul]
        calc
          transfer u ρ (endpoint s pre) 0 suf +
              factorProd ρ (endpoint s pre) suf * transfer u ρ s m pre
              ≤ B + Q * transfer u ρ s m pre := add_le_add hoffSuf hmul
          _ ≤ B + Q * (C + D * m) := add_le_add le_rfl hmul'
          _ = (B + Q * C) + Q * (D * m) := by ring
          _ = C + Q * (D * m) := by rw [hCid]
          _ ≤ C + D * m := add_le_add le_rfl hQD

/-! ### From finite plays to target lists -/

/-- Targets in reverse order; this version is structural on `FinitePlay`. -/
noncomputable def revTargets {s t : σ} (p : FinitePlay step s t) : List σ :=
  FinitePlay.recOn p (motive := fun _ _ => List σ) []
    (fun {t v} _ _ ih => v :: ih)

/-- The targets of a play, in traversal order. -/
noncomputable def targets {s t : σ} (p : FinitePlay step s t) : List σ :=
  (revTargets p).reverse

@[simp] theorem targets_start (s : σ) :
    targets (FinitePlay.start (step := step) s) = [] := rfl

@[simp] theorem targets_extend {s t v : σ} (p : FinitePlay step s t) (h : step t v) :
    targets (p.extend h) = targets p ++ [v] := by
  simp [targets, revTargets]

theorem length_targets {s t : σ} (p : FinitePlay step s t) :
    (targets p).length = p.length := by
  induction p with
  | start => rfl
  | extend p h ih => simp [ih]

theorem endpoint_append_singleton (s v : σ) (ts : List σ) :
    endpoint s (ts ++ [v]) = v := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih => exact ih (s := t)

theorem endpoint_targets {s t : σ} (p : FinitePlay step s t) :
    endpoint s (targets p) = t := by
  induction p with
  | start => rfl
  | extend p h ih => simp [endpoint_append_singleton]

theorem chain_snoc {s t v : σ} {ts : List σ}
    (h : (s :: ts).IsChain step) (hend : endpoint s ts = t) (hv : step t v) :
    (s :: (ts ++ [v])).IsChain step := by
  induction ts generalizing s t with
  | nil =>
      simp only [endpoint_nil] at hend
      subst t
      exact List.IsChain.cons_cons hv (List.isChain_singleton v)
  | cons a ts ih =>
      simp only [endpoint_cons] at hend
      exact List.IsChain.cons_cons h.rel (ih (s := a) h.tail hend hv)

theorem chain_targets {s t : σ} (p : FinitePlay step s t) :
    (s :: targets p).IsChain step := by
  induction p with
  | start => exact List.isChain_singleton s
  | @extend t v p h ih =>
      rw [targets_extend]
      exact chain_snoc ih (endpoint_targets p) h

theorem reachable_targets {s₀ t : σ} (p : FinitePlay step s₀ t) :
    ∀ v ∈ s₀ :: targets p, Relation.ReflTransGen step s₀ v := by
  induction p with
  | start =>
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Relation.ReflTransGen.refl
      · simp at hv
  | @extend t v p h ih =>
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Relation.ReflTransGen.refl
      · rw [targets_extend, List.mem_append] at hw
        rcases hw with hw | hw
        · exact ih w (List.mem_cons_of_mem s₀ hw)
        · have hwv : w = v := by simpa using hw
          subst w
          have hmem : endpoint s₀ (targets p) ∈ s₀ :: targets p :=
            endpoint_mem _ _
          rw [endpoint_targets p] at hmem
          exact (ih t hmem).tail h

theorem transfer_snoc (u : σ → ℝ) (ρ : σ → σ → ℝ) (s : σ) (m : ℝ)
    (ts : List σ) (v : σ) :
    transfer u ρ s m (ts ++ [v]) =
      u v + ρ (endpoint s ts) v * transfer u ρ s m ts := by
  rw [transfer_append]
  rfl

theorem account_eq_transfer_targets (u : σ → ℝ) (ρ : σ → σ → ℝ)
    {s t : σ} (p : FinitePlay step s t) :
    p.account u ρ = transfer u ρ s (u s) (targets p) := by
  induction p with
  | start => rfl
  | @extend t v p h ih =>
      rw [FinitePlay.account_extend, targets_extend, transfer_snoc,
        endpoint_targets, ← ih]

/-- **Strict contraction on every reachable simple cycle gives a uniform account bound.** -/
theorem account_bounded_of_reachable_simpleCycles_lt_one [Fintype σ]
    (step : σ → σ → Prop) (u : σ → ℝ) (ρ : σ → σ → ℝ) (s₀ : σ)
    {M R : ℝ} (hu0 : ∀ v, 0 ≤ u v) (huM : ∀ v, u v ≤ M)
    (hρ0 : ∀ a b, 0 ≤ ρ a b) (hρR : ∀ a b, ρ a b ≤ R)
    (hcycles : ∀ c : List σ, IsSimpleCycle step c →
      (∀ v ∈ c, Relation.ReflTransGen step s₀ v) →
        edgeProd ρ (closeCycle c) < 1) :
    ∃ C : ℝ, ∀ t : σ, ∀ p : FinitePlay step s₀ t, p.account u ρ ≤ C := by
  have hM : 0 ≤ M := (hu0 s₀).trans (huM s₀)
  have hR0 : 0 ≤ R := (hρ0 s₀ s₀).trans (hρR s₀ s₀)
  let R' := max 1 R
  have hR'0 : 0 ≤ R' := zero_le_one.trans (le_max_left _ _)
  have hR'1 : 1 ≤ R' := le_max_left _ _
  have hρR' : ∀ a b, ρ a b ≤ R' := fun a b =>
    (hρR a b).trans (le_max_right _ _)
  obtain ⟨L, Q, hL, hQ0, hQ1, hblock⟩ :=
    exists_long_block_contraction step ρ s₀ hρ0 hcycles
  let C := (M * SafeAgents.TwoRates.geomSum R' L) / (1 - Q) + R' ^ L * u s₀
  refine ⟨C, ?_⟩
  intro t p
  rw [account_eq_transfer_targets]
  exact transfer_le_of_block_contraction u ρ hM hR'1 hu0 huM hρ0 hρR'
    hL hQ0 hQ1 s₀ s₀ (u s₀) (hu0 s₀) hblock (targets p)
    (chain_targets p) (reachable_targets p)

end SafeAgents.TwoRates.CycleAccountBounded
