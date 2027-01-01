import Trial.AxiomPool.OthersMeanPayoff

/-!
# Energy games on finite weighted turn-based arenas

This file develops finite-energy games on top of the deterministic
turn-based `Arena S A` of `Trial/AxiomPool/OthersMeanPayoff.lean`.

For a self-map `f : S → S` and a weight `w : S → ℝ`, the energy along the
orbit from `s` is an initial credit plus the cumulative sum of the weights
(`iterCum`).  On a finite state space the orbit is eventually periodic, and a
credit keeps the energy nonnegative forever (`OrbitSafe`) exactly when the
total weight around every repeated-state cycle is nonnegative
(`exists_credit_orbitSafe_iff`); a negative cycle exhausts every credit
(`not_orbitSafe_of_cycleWeight_neg`).  For a weighted arena this covers a
fixed positional strategy once the strategy is substituted for `f`, and it
also yields the one-player criterion by taking `f` to be the chosen-action
map.
-/

namespace SafeAgents.Others.EnergyGames

open Finset
open scoped BigOperators

/-! ## General finite orbits -/

section Orbit

variable {S : Type*}

/-- Cumulative weight along the orbit of a self-map `f` from `s`. -/
def iterCum (f : S → S) (w : S → ℝ) (s : S) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, w (f^[k] s)

@[simp] theorem iterCum_zero (f : S → S) (w : S → ℝ) (s : S) :
    iterCum f w s 0 = 0 := by
  simp [iterCum]

@[simp] theorem iterCum_succ (f : S → S) (w : S → ℝ) (s : S) (n : ℕ) :
    iterCum f w s (n + 1) = iterCum f w s n + w (f^[n] s) := by
  simp [iterCum, Finset.sum_range_succ]

theorem iterCum_add (f : S → S) (w : S → ℝ) (s : S) (n m : ℕ) :
    iterCum f w s (n + m) =
      iterCum f w s n + ∑ k ∈ Finset.range m, w (f^[n + k] s) := by
  unfold iterCum
  rw [Finset.sum_range_add]

/-- Finite-state pigeonhole: some iterate repeats. -/
theorem exists_iterate_repeat [Fintype S] (f : S → S) (s : S) :
    ∃ i j : ℕ, i < j ∧ f^[i] s = f^[j] s := by
  classical
  let N := Fintype.card S
  let g : Fin (N + 1) → S := fun k => f^[k.val] s
  have hcard : Fintype.card S < Fintype.card (Fin (N + 1)) := by
    simp [N]
  obtain ⟨x, y, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  have hxy : x.val ≠ y.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact ⟨x.val, y.val, hlt, heq⟩
  · exact ⟨y.val, x.val, hgt, heq.symm⟩

/-- Once an iterate repeats, the orbit is periodic from the first repeat. -/
theorem iterate_periodic_of_repeat {f : S → S} {s : S} {i j : ℕ} (hij : i < j)
    (heq : f^[i] s = f^[j] s) (m : ℕ) :
    f^[i + (j - i) + m] s = f^[i + m] s := by
  have hp : f^[i + (j - i)] s = f^[i] s := by
    rw [Nat.add_sub_of_le hij.le]
    exact heq.symm
  calc
    f^[i + (j - i) + m] s = f^[m] (f^[i + (j - i)] s) := by
      rw [show i + (j - i) + m = m + (i + (j - i)) by omega,
        Function.iterate_add_apply]
    _ = f^[m] (f^[i] s) := by rw [hp]
    _ = f^[i + m] s := by
      rw [Nat.add_comm i m, Function.iterate_add_apply]

/-- A periodic sequence with period `p` has the same sum over any `p`
consecutive indices. -/
theorem sum_range_shift_periodic {g : ℕ → ℝ} {p : ℕ}
    (hg : ∀ k, g (k + p) = g k) (a : ℕ) :
    ∑ k ∈ Finset.range p, g (a + k) = ∑ k ∈ Finset.range p, g k := by
  induction a with
  | zero => simp
  | succ a ih =>
      have h1 := Finset.sum_range_succ (fun k => g (a + k)) p
      have h2 := Finset.sum_range_succ' (fun k => g (a + k)) p
      simp only [Nat.add_zero] at h2
      have hEq : (∑ k ∈ Finset.range p, g (a + k)) + g (a + p) =
          (∑ k ∈ Finset.range p, g (a + (k + 1))) + g a := by
        rw [← h1, h2]
      rw [hg a] at hEq
      have hstep : ∑ k ∈ Finset.range p, g (a + 1 + k) =
          ∑ k ∈ Finset.range p, g (a + k) := by
        have hcongr : ∑ k ∈ Finset.range p, g (a + 1 + k) =
            ∑ k ∈ Finset.range p, g (a + (k + 1)) := by
          apply Finset.sum_congr rfl
          intro k _
          congr 1
          omega
        rw [hcongr]
        linarith
      calc
        ∑ k ∈ Finset.range p, g (a + 1 + k)
            = ∑ k ∈ Finset.range p, g (a + k) := hstep
        _ = ∑ k ∈ Finset.range p, g k := ih

/-- Shifting a periodic sequence by any multiple of its period does nothing. -/
theorem periodic_add_mul {g : ℕ → ℝ} {p : ℕ}
    (hg : ∀ k, g (k + p) = g k) (q k : ℕ) :
    g (k + q * p) = g k := by
  induction q with
  | zero => simp
  | succ q ih =>
      have h : k + (q + 1) * p = (k + q * p) + p := by ring
      rw [h, hg, ih]

/-- Sum over `q` full periods. -/
theorem sum_range_periodic_mul {g : ℕ → ℝ} {p : ℕ}
    (hg : ∀ k, g (k + p) = g k) (q : ℕ) :
    ∑ k ∈ Finset.range (q * p), g k = (q : ℝ) * ∑ k ∈ Finset.range p, g k := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hsplit : (q + 1) * p = q * p + p := by ring
      rw [hsplit, Finset.sum_range_add]
      have hshift : ∑ k ∈ Finset.range p, g (q * p + k) =
          ∑ k ∈ Finset.range p, g k := by
        have := sum_range_shift_periodic hg (q * p)
        simpa only [Nat.add_comm] using this
      rw [hshift, ih]
      push_cast
      ring

/-- Sum over a full number of periods plus a remainder. -/
theorem sum_range_periodic_div {g : ℕ → ℝ} {p : ℕ}
    (hg : ∀ k, g (k + p) = g k) (m : ℕ) :
    ∑ k ∈ Finset.range m, g k =
      ((m / p : ℕ) : ℝ) * ∑ k ∈ Finset.range p, g k +
        ∑ k ∈ Finset.range (m % p), g k := by
  have hdm : (m / p) * p + m % p = m := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod m p
  conv_lhs => rw [← hdm]
  rw [Finset.sum_range_add]
  have hrem : ∑ k ∈ Finset.range (m % p), g ((m / p) * p + k) =
      ∑ k ∈ Finset.range (m % p), g k := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.add_comm]
    exact periodic_add_mul hg (m / p) k
  rw [hrem, sum_range_periodic_mul hg (m / p)]

/-- The total weight around the eventual cycle selected by a repeat `i < j`. -/
def cycleWeight (f : S → S) (w : S → ℝ) (s : S) (i j : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (j - i), w (f^[i + t] s)

theorem iterCum_decomp_of_repeat {f : S → S} {w : S → ℝ} {s : S} {i j : ℕ}
    (hij : i < j) (heq : f^[i] s = f^[j] s) (m : ℕ) :
    iterCum f w s (i + m) =
      iterCum f w s i + ((m / (j - i) : ℕ) : ℝ) * cycleWeight f w s i j +
        ∑ k ∈ Finset.range (m % (j - i)), w (f^[i + k] s) := by
  let g : ℕ → ℝ := fun k => w (f^[i + k] s)
  have hg : ∀ k, g (k + (j - i)) = g k := by
    intro k
    simp only [g]
    have h := iterate_periodic_of_repeat hij heq k
    rw [show i + (k + (j - i)) = i + (j - i) + k by omega]
    rw [h]
  have hsplit : iterCum f w s (i + m) =
      iterCum f w s i + ∑ k ∈ Finset.range m, g k := by
    unfold iterCum
    rw [Finset.sum_range_add]
  rw [hsplit, sum_range_periodic_div hg m]
  unfold cycleWeight
  simp only [g, add_assoc]

/-! ### The finite-orbit energy criterion -/

/-- A credit `c` is safe along the orbit of `f` from `s` when all cumulative
energies are nonnegative. -/
def OrbitSafe (f : S → S) (w : S → ℝ) (s : S) (c : ℝ) : Prop :=
  ∀ n, 0 ≤ c + iterCum f w s n

/-- If the eventual cycle weight is nonnegative then some nonnegative initial
credit keeps all cumulative energies nonnegative. -/
theorem exists_credit_of_cycleWeight_nonneg {f : S → S} {w : S → ℝ} {s : S}
    {i j : ℕ} (hij : i < j) (heq : f^[i] s = f^[j] s)
    (hW : 0 ≤ cycleWeight f w s i j) :
    ∃ c : ℝ, 0 ≤ c ∧ OrbitSafe f w s c := by
  let p := j - i
  have hp : 0 < p := Nat.sub_pos_of_lt hij
  let g : ℕ → ℝ := fun k => w (f^[i + k] s)
  have hg : ∀ k, g (k + p) = g k := by
    intro k
    simp only [g, p]
    have h := iterate_periodic_of_repeat hij heq k
    rw [show i + (k + (j - i)) = i + (j - i) + k by omega]
    rw [h]
  let pre := iterCum f w s i
  let prefixBound := ∑ t ∈ Finset.range i, |w (f^[t] s)|
  let tailBound := ∑ t ∈ Finset.range p, |g t|
  let c := prefixBound + tailBound
  have hc : 0 ≤ c := by
    dsimp [c, prefixBound, tailBound]
    positivity
  refine ⟨c, hc, ?_⟩
  intro n
  by_cases hn : n < i
  · have hpart : |iterCum f w s n| ≤ prefixBound := by
      have h1 : |iterCum f w s n| ≤
          ∑ k ∈ Finset.range n, |w (f^[k] s)| := by
        unfold iterCum
        exact Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ k ∈ Finset.range n, |w (f^[k] s)| ≤ prefixBound := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          simp only [Finset.mem_range] at hk ⊢
          omega
        · intro k _ _
          positivity
      exact le_trans h1 h2
    have hlower : -prefixBound ≤ iterCum f w s n := (abs_le.mp hpart).1
    have htail : 0 ≤ tailBound := by
      dsimp [tailBound]
      positivity
    dsimp [c]
    linarith
  · have hnle : i ≤ n := le_of_not_gt hn
    let m := n - i
    have hn_eq : n = i + m := by omega
    rw [hn_eq, iterCum_decomp_of_repeat hij heq m]
    have hmodlt : m % p < p := Nat.mod_lt m hp
    have hpart : -(tailBound) ≤ ∑ k ∈ Finset.range (m % p), g k := by
      have h1 : |∑ k ∈ Finset.range (m % p), g k| ≤
          ∑ k ∈ Finset.range (m % p), |g k| := Finset.abs_sum_le_sum_abs _ _
      have h2 : ∑ k ∈ Finset.range (m % p), |g k| ≤ tailBound := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          simp only [Finset.mem_range] at hk ⊢
          omega
        · intro k _ _
          positivity
      exact (abs_le.mp (le_trans h1 h2)).1
    have hpre : -prefixBound ≤ pre := by
      have h1 : |pre| ≤ prefixBound := by
        dsimp [pre]
        unfold iterCum
        exact Finset.abs_sum_le_sum_abs _ _
      exact (abs_le.mp h1).1
    have hq : 0 ≤ ((m / p : ℕ) : ℝ) * cycleWeight f w s i j := by
      exact mul_nonneg (Nat.cast_nonneg _) hW
    have hfinal : c + pre + ((m / p : ℕ) : ℝ) * cycleWeight f w s i j +
        ∑ k ∈ Finset.range (m % p), g k ≥ 0 := by
      dsimp [c]
      linarith
    simpa [add_assoc] using hfinal

/-- If the eventual cycle weight is negative, every credit is eventually
exhausted. -/
theorem not_orbitSafe_of_cycleWeight_neg {f : S → S} {w : S → ℝ} {s : S}
    {i j : ℕ} (hij : i < j) (heq : f^[i] s = f^[j] s)
    (hW : cycleWeight f w s i j < 0) (c : ℝ) :
    ¬ OrbitSafe f w s c := by
  intro hsafe
  let p := j - i
  have hp : 0 < p := Nat.sub_pos_of_lt hij
  let pre := iterCum f w s i
  have hAt : ∀ q : ℕ, iterCum f w s (i + q * p) = pre + (q : ℝ) * cycleWeight f w s i j := by
    intro q
    have h := iterCum_decomp_of_repeat (w := w) hij heq (q * p)
    have hdiv : (q * p) / p = q := Nat.mul_div_cancel q hp
    have hmod : (q * p) % p = 0 := by
      rw [Nat.mul_comm]
      exact Nat.mul_mod_right p q
    rw [h, hdiv, hmod]
    simp [pre]
  let d := -cycleWeight f w s i j
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨q, hqdiv⟩ := exists_nat_gt ((c + pre) / d)
  have hq : c + pre < (q : ℝ) * d := by
    have := (div_lt_iff₀ hd).mp hqdiv
    linarith
  have hneg : c + iterCum f w s (i + q * p) < 0 := by
    rw [hAt q]
    dsimp [d] at hq
    linarith
  exact (not_le_of_gt hneg) (hsafe (i + q * p))

/-- **Finite-orbit energy criterion.**  On a finite state space, some
nonnegative initial credit keeps the cumulative energy along the orbit of `f`
nonnegative forever exactly when every repeated-state cycle has nonnegative
total weight (equivalently, the eventual cycle has nonnegative weight). -/
theorem exists_credit_orbitSafe_iff [Fintype S] (f : S → S) (w : S → ℝ) (s : S) :
    (∃ c : ℝ, 0 ≤ c ∧ OrbitSafe f w s c) ↔
      ∀ i j : ℕ, i < j → f^[i] s = f^[j] s →
        0 ≤ cycleWeight f w s i j := by
  constructor
  · rintro ⟨c, _, hc⟩ i j hij heq
    by_contra hneg
    exact not_orbitSafe_of_cycleWeight_neg hij heq (not_le.mp hneg) c hc
  · intro h
    obtain ⟨i, j, hij, heq⟩ := exists_iterate_repeat f s
    exact exists_credit_of_cycleWeight_nonneg hij heq (h i j hij heq)

end Orbit

end SafeAgents.Others.EnergyGames
