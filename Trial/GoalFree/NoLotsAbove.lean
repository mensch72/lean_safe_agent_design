import Trial.GoalFree.NoLotsNumbers

/-!
# Prospects without the axiom on seen lots: a bound from above by random rooms

How much power is there at most in a prospect with fixed times? The bound of this file holds for
every metric with the numbers `c`, `χ`, `ρ` (`PointForm`, `NoLotsNumbers.lean`) and needs no axiom
on seen lots.

The idea: a choice between finitely many *items* can stand in for the plans. An item brings about
one outcome with a certain chance. A lot, which is shown, puts each item into one of `N` rooms. Now
let the person have a free choice between the rooms and a plan for each of them. Such a plan gives
weights to the items; instead of it the person draws one item of the room, in proportion to these
weights. This works unless the room is crowded, so the free choice between the rooms is paid with
the chance `1/(K + 2)` only (`room_load`). The lot of the rooms does not matter
(`NoLotAxioms.timed_le_lot`), and `PointForm.pool` gives the power of the choice between the items
and that of the choice between the rooms.

* `sum_rooms`, `room_load`: the lot of the rooms.
* `PointForm.rooms_step`: the bound for a given number of rooms and given items.
* **`PointForm.rooms_le`**: the bound when the number of rooms grows.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

/-! ### Items sent to rooms at random -/

open Classical in
/-- items go to `N` rooms, each to every room with the same chance and independently of the others:
the chance that all items of a set land in the same given room.

* `J`, `[Fintype J]`: the items (implicit), finitely many
* `N`, `hN`: the number of rooms (implicit), at least one
* `S`: the set of items
* `r`: the room

The result is the equation: the chance is `N^(-|S|)`. -/
theorem sum_rooms {J : Type} [Fintype J] {N : ℕ} (hN : 0 < N) (S : Finset J) (r : Fin N) :
    ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J * ∏ i ∈ S, (if σ i = r then (1 : ℝ) else 0) =
      (N : ℝ)⁻¹ ^ S.card := by
  have N0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have e : ∀ σ : J → Fin N,
      (N : ℝ)⁻¹ ^ Fintype.card J * ∏ i ∈ S, (if σ i = r then (1 : ℝ) else 0) =
        ∏ i, (N : ℝ)⁻¹ * (if i ∈ S then (if σ i = r then 1 else 0) else 1) := fun σ => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_ite_mem,
      Finset.univ_inter]
  rw [Finset.sum_congr rfl fun σ _ => e σ, ← Fintype.prod_sum fun (i : J) (r' : Fin N) =>
    (N : ℝ)⁻¹ * (if i ∈ S then (if r' = r then 1 else 0) else 1)]
  have e2 : ∀ i : J, ∑ r' : Fin N, (N : ℝ)⁻¹ *
      (if i ∈ S then (if r' = r then (1 : ℝ) else 0) else 1) =
        if i ∈ S then (N : ℝ)⁻¹ else 1 := fun i => by
    split_ifs with hi
    · simp
    · simp [N0]
  rw [Finset.prod_congr rfl fun i _ => e2 i, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

open Classical in
/-- **The chance of a room, weighted down by its load.** Items with weights at most 1 go to `N`
rooms at random. The chance that the item `j` lands in the room `r`, divided by 1 plus the load of
this room, is at least `1/(N (K + 2))`.

* `J`, `[Fintype J]`: the items (implicit), finitely many
* `N`, `hN`: the number of rooms (implicit), at least one
* `ω`, `ω0`, `ω1`: the weights of the items (implicit), between 0 and 1
* `K`, `K0`, `hK`: a bound (implicit), not negative, on the mean load of a room
* `j`: the item
* `r`: the room

The result is the inequality. -/
theorem room_load {J : Type} [Fintype J] {N : ℕ} (hN : 0 < N) {ω : J → ℝ} {K : ℝ}
    (ω0 : ∀ i, 0 ≤ ω i) (ω1 : ∀ i, ω i ≤ 1) (K0 : 0 ≤ K) (hK : ∑ i, ω i ≤ N * K) (j : J)
    (r : Fin N) :
    (N : ℝ)⁻¹ * (K + 2)⁻¹ ≤ ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J *
      ((if σ j = r then 1 else 0) / (1 + ∑ i, (if σ i = r then ω i else 0))) := by
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have x0 : 0 < K + 2 := by linarith
  -- the tangent
  have tan : ∀ L : ℝ, 0 ≤ L →
      2 * (K + 2)⁻¹ - (1 + L) * (K + 2)⁻¹ ^ 2 ≤ 1 / (1 + L) := fun L hL => by
    have hL' : 0 < 1 + L := by linarith
    rw [le_div_iff₀ hL']
    have : 0 ≤ ((1 + L) * (K + 2)⁻¹ - 1) ^ 2 := sq_nonneg _
    nlinarith
  have L0 : ∀ σ : J → Fin N, 0 ≤ ∑ i, (if σ i = r then ω i else 0) := fun σ =>
    Finset.sum_nonneg fun i _ => by
      split_ifs
      exacts [ω0 i, le_rfl]
  -- one item, and two items
  have one : ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J * (if σ j = r then (1 : ℝ) else 0) =
      (N : ℝ)⁻¹ := by
    have := sum_rooms hN {j} r
    simpa using this
  have two : ∀ i, ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J *
      ((if σ j = r then (1 : ℝ) else 0) * (if σ i = r then ω i else 0)) ≤
        (N : ℝ)⁻¹ * (if i = j then ω i else 0) + (N : ℝ)⁻¹ ^ 2 * ω i := fun i => by
    have e : ∀ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J *
        ((if σ j = r then (1 : ℝ) else 0) * (if σ i = r then ω i else 0)) =
          ω i * ((N : ℝ)⁻¹ ^ Fintype.card J * ∏ i' ∈ {j, i}, (if σ i' = r then (1 : ℝ) else 0)) :=
      fun σ => by
        by_cases hij : j = i
        · subst hij
          simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self j), Finset.prod_singleton]
          split_ifs <;> ring
        · rw [Finset.prod_pair hij]
          split_ifs <;> ring
    rw [Finset.sum_congr rfl fun σ _ => e σ, ← Finset.mul_sum, sum_rooms hN]
    by_cases hij : i = j
    · subst hij
      rw [Finset.insert_eq_of_mem (Finset.mem_singleton_self i), Finset.card_singleton, pow_one,
        ite_eq_left rfl]
      have := mul_nonneg (sq_nonneg (N : ℝ)⁻¹) (ω0 i)
      linarith
    · rw [Finset.card_pair (Ne.symm hij), ite_eq_right hij]
      linarith
  have load : ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J *
      ((if σ j = r then (1 : ℝ) else 0) * ∑ i, (if σ i = r then ω i else 0)) ≤
        (N : ℝ)⁻¹ * (1 + K) := by
    have e : ∀ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J *
        ((if σ j = r then (1 : ℝ) else 0) * ∑ i, (if σ i = r then ω i else 0)) =
          ∑ i, (N : ℝ)⁻¹ ^ Fintype.card J *
            ((if σ j = r then (1 : ℝ) else 0) * (if σ i = r then ω i else 0)) := fun σ => by
      rw [Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun σ _ => e σ, Finset.sum_comm]
    refine (Finset.sum_le_sum fun i _ => two i).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq',
      ite_eq_left (Finset.mem_univ j), mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_left (ω1 j) (inv_nonneg.2 N0.le)) ?_
    refine (mul_le_mul_of_nonneg_left hK (sq_nonneg _)).trans (le_of_eq ?_)
    field_simp
  have pw : (0 : ℝ) ≤ (N : ℝ)⁻¹ ^ Fintype.card J := pow_nonneg (inv_nonneg.2 N0.le) _
  calc (N : ℝ)⁻¹ * (K + 2)⁻¹
      = (2 * (K + 2)⁻¹ - (K + 2)⁻¹ ^ 2) * (N : ℝ)⁻¹ -
          (K + 2)⁻¹ ^ 2 * ((N : ℝ)⁻¹ * (1 + K)) := by
        have e : (K + 2)⁻¹ * (K + 2) = 1 := inv_mul_cancel₀ x0.ne'
        linear_combination ((N : ℝ)⁻¹ * (K + 2)⁻¹) * e
    _ ≤ (2 * (K + 2)⁻¹ - (K + 2)⁻¹ ^ 2) * (N : ℝ)⁻¹ - (K + 2)⁻¹ ^ 2 *
          ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J *
            ((if σ j = r then (1 : ℝ) else 0) * ∑ i, (if σ i = r then ω i else 0)) :=
        sub_le_sub_left (mul_le_mul_of_nonneg_left load (sq_nonneg _)) _
    _ = ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J * ((if σ j = r then (1 : ℝ) else 0) *
          (2 * (K + 2)⁻¹ - (1 + ∑ i, (if σ i = r then ω i else 0)) * (K + 2)⁻¹ ^ 2)) := by
        have e : (2 * (K + 2)⁻¹ - (K + 2)⁻¹ ^ 2) * (N : ℝ)⁻¹ = (2 * (K + 2)⁻¹ - (K + 2)⁻¹ ^ 2) *
            ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J * (if σ j = r then (1 : ℝ) else 0) := by
          rw [one]
        rw [e, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun σ _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (by
        split_ifs
        · rw [one_mul]
          exact tan _ (L0 σ)
        · rw [zero_mul, zero_div]) pw

/-! ### The bound -/

variable {X : Prospect → ℝ} {c χ ρ : ℝ} {A Ω : Type} [Nonempty A] [Fintype Ω]
  {q : A → Ω → ℝ} {v d : Ω → ℝ}

open Classical in
/-- **A bound from above by random rooms**, for a given number of rooms and given items.

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `ι`, `[Fintype ι]`, `out`: the kinds of items (implicit), finitely many, and the outcome that each
  kind brings about (implicit)
* `s`, `s0`, `s1`: the chance with which an item of a kind brings about its outcome (implicit),
  positive and at most 1
* `b`, `b0`, `hb`: the volumes of the kinds (implicit), positive; those with the same outcome have
  together at most the volume of this outcome
* `g`: the greatest weight that a plan gives to a kind (implicit)
* `K`, `K0`: a bound (implicit) on the total weight that a plan gives to the kinds, not negative
* `hq`: each plan can be written with weights `x i` between 0 and `g i`, together at most `K`: the
  chance of an outcome is at most the sum of `s i * x i` over its kinds
* `J`, `[Fintype J]`, `kind`: the items (implicit), finitely many, and their kinds (implicit)
* `n`, `kinds`: there are `n i` items of the kind `i` (implicit)
* `N`, `hN`: the number of rooms (implicit), at least one
* `ng`: of each kind there are at least `g i` items for each room

The result is the inequality. -/
theorem PointForm.rooms_step (h : PointForm X c χ ρ) (h' : TimedOk q v d) {ι J : Type} [Fintype ι]
    [Fintype J] {out : ι → Ω} {s b g : ι → ℝ} {K : ℝ} (K0 : 0 ≤ K) (s0 : ∀ i, 0 < s i)
    (s1 : ∀ i, s i ≤ 1) (b0 : ∀ i, 0 < b i) (hb : ∀ y, ∑ i, (if out i = y then b i else 0) ≤ v y)
    (hq : ∀ a, ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ g i) ∧ ∑ i, x i ≤ K ∧
      ∀ y, q a y ≤ ∑ i, if out i = y then s i * x i else 0) {kind : J → ι} {n : ι → ℕ}
    (kinds : ∀ F : ι → ℝ, ∑ j, F (kind j) = ∑ i, (n i : ℝ) * F i) {N : ℕ} (hN : 0 < N)
    (ng : ∀ i, g i * N ≤ n i) :
    2 ^ X (timed q v d) ≤ (K + 2) ^ χ *
      ∑ i, s i ^ χ * (((n i : ℝ) / N) ^ (1 + c) * sureCount c ρ (b i) (d (out i))) := by
  have x0 : 0 < K + 2 := by linarith
  have c1 : 0 < 1 + c := by linarith [h.vol]
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have number : ∀ i, (n i : ℝ) = ∑ j, if kind j = i then 1 else 0 := fun i => by
    rw [kinds fun i' => if i' = i then 1 else 0]
    simp
  have npos : ∀ j : J, (0 : ℝ) < n (kind j) := fun j => by
    rw [number]
    refine one_pos.trans_le ?_
    refine le_trans (le_of_eq (ite_eq_left rfl).symm) (Finset.single_le_sum
      (f := fun j' => if kind j' = kind j then (1 : ℝ) else 0) (fun j' _ => ?_)
      (Finset.mem_univ j))
    split_ifs <;> norm_num
  have hJ : Nonempty J := by
    obtain ⟨a, y, hy⟩ := h'.some
    obtain ⟨x, h0, h1, _, h3⟩ := hq a
    by_contra hn'
    rw [not_nonempty_iff] at hn'
    have z : ∀ i, x i = 0 := fun i => by
      have h4 := ng i
      rw [number, Finset.univ_eq_empty, Finset.sum_empty] at h4
      exact le_antisymm ((h1 i).trans (nonpos_of_mul_nonpos_left h4 N0)) (h0 i)
    refine (hy.trans_le (h3 y)).ne' (Finset.sum_eq_zero fun i _ => ?_)
    rw [z, mul_zero, ite_self]
  -- the pool of all items
  have oJ := timedOk_pool (ι := J) (p := fun j => s (kind j))
    (v := fun j => b (kind j) / (n (kind j) / N)) (t := fun j => d (out (kind j)))
    (fun j => s0 _) (fun j => s1 _) (fun j => div_pos (b0 _) (div_pos (npos j) N0))
    fun j => h'.delay _
  have eJ := h.pool J (fun j => s (kind j)) (fun j => b (kind j) / (n (kind j) / N))
    (fun j => d (out (kind j))) (fun j => s0 _) (fun j => s1 _)
    (fun j => div_pos (b0 _) (div_pos (npos j) N0))
    fun j => h'.delay _
  -- the choice of a room, before the given prospect
  have x1 : (K + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have oN := timedOk_pool (ι := Fin N) (p := fun _ => (K + 2)⁻¹) (v := fun _ => 1)
    (t := fun _ => 0) (fun _ => inv_pos.2 x0) (fun _ => x1) (fun _ => one_pos) fun _ => le_rfl
  have eN := h.pool (Fin N) (fun _ => (K + 2)⁻¹) (fun _ => 1) (fun _ => 0)
    (fun _ => inv_pos.2 x0) (fun _ => x1) (fun _ => one_pos) fun _ => le_rfl
  have e := h.ax.timed_mul oN h'
  -- the comparison
  have lγ : IsLaw fun _ : J → Fin N => (N : ℝ)⁻¹ ^ Fintype.card J :=
    ⟨fun _ => pow_nonneg (inv_nonneg.2 N0.le) _, by
      have := sum_rooms (J := J) hN ∅ (Classical.arbitrary _)
      simpa using this⟩
  have oneItem : ∀ (j : J) (r : Fin N), ∑ σ : J → Fin N,
      (N : ℝ)⁻¹ ^ Fintype.card J * (if σ j = r then (1 : ℝ) else 0) = (N : ℝ)⁻¹ := fun j r => by
    simpa using sum_rooms hN {j} r
  have h1 : ∀ z : Fin N × Ω, ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J *
      ∑ j : J, (if some (σ j, out (kind j)) = some z then b (kind j) / (n (kind j) / N) else 0) ≤
        1 * v z.2 := by
    rintro ⟨r, y⟩
    have e1 : ∀ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J *
        ∑ j : J, (if some (σ j, out (kind j)) = some (r, y) then
          b (kind j) / (n (kind j) / N) else 0) =
          ∑ j : J, (if out (kind j) = y then b (kind j) / (n (kind j) / N) else 0) *
            ((N : ℝ)⁻¹ ^ Fintype.card J * (if σ j = r then (1 : ℝ) else 0)) := fun σ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Option.some.injEq, Prod.mk.injEq]
      by_cases h3 : σ j = r <;> by_cases h4 : out (kind j) = y <;> simp [h3, h4, mul_comm]
    rw [Finset.sum_congr rfl fun σ _ => e1 σ, Finset.sum_comm]
    simp only [← Finset.mul_sum, oneItem]
    rw [kinds fun i => (if out i = y then b i / (n i / N) else 0) * (N : ℝ)⁻¹, one_mul]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hb y)
    split_ifs with h4
    · rcases Nat.eq_zero_or_pos (n i) with h5 | h5
      · rw [h5, Nat.cast_zero, zero_mul]
        exact (b0 i).le
      · have h6 : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h5.ne'
        refine le_of_eq ?_
        field_simp
    · rw [zero_mul, mul_zero]
  have h2 : ∀ (σ : J → Fin N) (j : J) (z : Fin N × Ω), some (σ j, out (kind j)) = some z →
      d (out (kind j)) ≤ 0 + d z.2 := fun σ j z hz => by
    rw [zero_add, ← Option.some.inj hz]
  have h3 : ∀ f : Fin N × (Fin N → A), ∃ (I : Type) (_ : Fintype I) (w : (J → Fin N) → I → ℝ)
      (g' : (J → Fin N) → I → J), (∀ σ, IsLaw (w σ)) ∧ ∀ z : Fin N × Ω,
        (if f.1 = z.1 then (K + 2)⁻¹ else 0) * q (f.2 z.1) z.2 ≤
          ∑ σ, (N : ℝ)⁻¹ ^ Fintype.card J * ∑ i, w σ i * ∑ j : J,
            if some (σ j, out (kind j)) = some z then
              (if g' σ i = j then s (kind j) else 0) else 0 := by
    rintro ⟨r, a⟩
    obtain ⟨x, hx0, hx1, hxK, hxq⟩ := hq (a r)
    obtain ⟨ω, hω⟩ : ∃ ω : J → ℝ, ∀ j, ω j = x (kind j) / (n (kind j) / N) := ⟨_, fun _ => rfl⟩
    have nz : ∀ i, n i = 0 → x i = 0 := fun i hi => by
      have h4 := ng i
      rw [hi, Nat.cast_zero] at h4
      exact le_antisymm ((hx1 i).trans (nonpos_of_mul_nonpos_left h4 N0)) (hx0 i)
    have ω0 : ∀ j, 0 ≤ ω j := fun j => hω j ▸ div_nonneg (hx0 _) (div_pos (npos j) N0).le
    have ω1 : ∀ j, ω j ≤ 1 := fun j => by
      rw [hω, div_le_one₀ (div_pos (npos j) N0), le_div_iff₀ N0]
      exact (mul_le_mul_of_nonneg_right (hx1 _) N0.le).trans (ng _)
    have ωK : ∑ j, ω j ≤ N * K := by
      rw [Finset.sum_congr rfl fun j _ => hω j, kinds fun i => x i / (n i / N)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hxK N0.le)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases Nat.eq_zero_or_pos (n i) with h5 | h5
      · rw [h5, Nat.cast_zero, zero_mul, nz i h5, mul_zero]
      · have h6 : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h5.ne'
        field_simp
    obtain ⟨L, hL⟩ : ∃ L : (J → Fin N) → ℝ, ∀ σ, L σ = ∑ j, if σ j = r then ω j else 0 :=
      ⟨_, fun _ => rfl⟩
    have L1 : ∀ σ, 0 < 1 + L σ := fun σ => by
      have : 0 ≤ L σ := hL σ ▸ Finset.sum_nonneg fun j _ => by
        split_ifs
        exacts [ω0 j, le_rfl]
      linarith
    have w0 : ∀ σ j, 0 ≤ (if σ j = r then ω j else 0) / (1 + L σ) := fun σ j =>
      div_nonneg (by split_ifs; exacts [ω0 j, le_rfl]) (L1 σ).le
    have inner0 : ∀ (σ : J → Fin N) (o : Option J) (z : Fin N × Ω), 0 ≤ ∑ j : J,
        if some (σ j, out (kind j)) = some z then
          (if o.getD (Classical.arbitrary J) = j then s (kind j) else 0) else 0 := fun σ o z =>
      Finset.sum_nonneg fun j _ => by
        split_ifs
        exacts [(s0 _).le, le_rfl, le_rfl]
    refine ⟨Option J, inferInstance, fun σ o => o.elim (1 / (1 + L σ)) fun j =>
      (if σ j = r then ω j else 0) / (1 + L σ), fun _ o => o.getD (Classical.arbitrary J),
      fun σ => ⟨?_, ?_⟩, ?_⟩
    · rintro (_ | j)
      exacts [(div_pos one_pos (L1 σ)).le, w0 σ j]
    · rw [Fintype.sum_option]
      show 1 / (1 + L σ) + ∑ j, (if σ j = r then ω j else 0) / (1 + L σ) = 1
      rw [← Finset.sum_div, ← hL, ← add_div, div_self (L1 σ).ne']
    rintro ⟨r', y⟩
    by_cases hr : r = r'
    · subst hr
      show (if r = r then (K + 2)⁻¹ else 0) * q (a r) y ≤ _
      rw [ite_eq_left rfl]
      obtain ⟨u, hu⟩ : ∃ u : J → ℝ, ∀ j, u j = if out (kind j) = y then s (kind j) * ω j else 0 :=
        ⟨_, fun _ => rfl⟩
      have u0 : ∀ j, 0 ≤ u j := fun j => by
        rw [hu]
        split_ifs
        exacts [mul_nonneg (s0 _).le (ω0 _), le_rfl]
      calc (K + 2)⁻¹ * q (a r) y
          ≤ (K + 2)⁻¹ * ∑ i, (if out i = y then s i * x i else 0) :=
            mul_le_mul_of_nonneg_left (hxq y) (inv_nonneg.2 x0.le)
        _ = ∑ j, u j * ((N : ℝ)⁻¹ * (K + 2)⁻¹) := by
            have e3 : ∑ j, u j * ((N : ℝ)⁻¹ * (K + 2)⁻¹) = ∑ j, (if out (kind j) = y then
                s (kind j) * (x (kind j) / (n (kind j) / N)) else 0) * ((N : ℝ)⁻¹ * (K + 2)⁻¹) :=
              Finset.sum_congr rfl fun j _ => by rw [hu, hω]
            rw [e3, kinds fun i => (if out i = y then s i * (x i / (n i / N)) else 0) *
              ((N : ℝ)⁻¹ * (K + 2)⁻¹), Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs
            · rcases Nat.eq_zero_or_pos (n i) with h5 | h5
              · rw [h5, Nat.cast_zero, zero_mul, nz i h5, mul_zero, mul_zero]
              · have h6 : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h5.ne'
                field_simp
            · rw [zero_mul, mul_zero, mul_zero]
        _ ≤ ∑ j, u j * ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J *
              ((if σ j = r then 1 else 0) / (1 + L σ)) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (u0 j)
            simp only [hL]
            exact room_load hN ω0 ω1 K0 ωK j r
        _ = ∑ σ : J → Fin N, (N : ℝ)⁻¹ ^ Fintype.card J *
              ∑ j, u j * ((if σ j = r then 1 else 0) / (1 + L σ)) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := by
            refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (lγ.1 σ)
            rw [Fintype.sum_option]
            refine le_trans (Finset.sum_le_sum fun j _ => ?_) (le_add_of_nonneg_left
              (mul_nonneg (div_pos one_pos (L1 σ)).le (inner0 σ none (r, y))))
            show u j * ((if σ j = r then 1 else 0) / (1 + L σ)) ≤
              (if σ j = r then ω j else 0) / (1 + L σ) * ∑ j' : J,
                if some (σ j', out (kind j')) = some (r, y) then
                  (if j = j' then s (kind j') else 0) else 0
            have e2 : ∑ j' : J, (if some (σ j', out (kind j')) = some (r, y) then
                (if j = j' then s (kind j') else 0) else 0) =
                  if some (σ j, out (kind j)) = some (r, y) then s (kind j) else 0 := by
              rw [Finset.sum_eq_single j (fun j' _ hj' => by
                rw [ite_eq_right (Ne.symm hj'), ite_self])
                fun hj => absurd (Finset.mem_univ j) hj, ite_eq_left rfl]
            rw [e2, hu]
            simp only [Option.some.injEq, Prod.mk.injEq]
            by_cases h3 : σ j = r <;> by_cases h4 : out (kind j) = y <;> simp [h3, h4]
            exact le_of_eq (by ring)
    · show (if r = r' then (K + 2)⁻¹ else 0) * q (a r') y ≤ _
      rw [ite_eq_right hr, zero_mul]
      refine Finset.sum_nonneg fun σ _ => mul_nonneg (lγ.1 σ) (Finset.sum_nonneg fun o _ =>
        mul_nonneg ?_ (inner0 σ o _))
      rcases o with _ | j
      exacts [(div_pos one_pos (L1 σ)).le, w0 σ j]
  have cmp := h.ax.timed_le_lot lγ (oN.mul h') oJ
    (fun (σ : J → Fin N) (j : J) => some (σ j, out (kind j))) h1 h2 (by convert h3)
  have cmp2 := Real.rpow_le_rpow_of_exponent_le one_le_two cmp
  rw [e, Real.rpow_add two_pos, eN, eJ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sureCount_one, mul_one,
    kinds fun i => s i ^ χ * sureCount c ρ (b i / (n i / N)) (d (out i))] at cmp2
  have sum : ∑ i, (n i : ℝ) * (s i ^ χ * sureCount c ρ (b i / (n i / N)) (d (out i))) =
      N * ∑ i, s i ^ χ * (((n i : ℝ) / N) ^ (1 + c) * sureCount c ρ (b i) (d (out i))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases Nat.eq_zero_or_pos (n i) with h5 | h5
    · rw [h5, Nat.cast_zero, zero_mul, zero_div, Real.zero_rpow c1.ne', zero_mul, mul_zero,
        mul_zero]
    · have h6 : (0 : ℝ) < n i := Nat.cast_pos.2 h5
      have h7 : (0 : ℝ) < n i / N := div_pos h6 N0
      rw [sureCount_over (b0 i) h7, Real.rpow_add h7, Real.rpow_one]
      have h8 : (n i : ℝ) / N * N = n i := div_mul_cancel₀ _ N0.ne'
      linear_combination (-(s i ^ χ * ((n i / N : ℝ) ^ c * sureCount c ρ (b i) (d (out i))))) * h8
  rw [sum, mul_assoc] at cmp2
  have cmp3 := le_of_mul_le_mul_left cmp2 N0
  rwa [Real.inv_rpow x0.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos x0 _)] at cmp3

open Classical in
/-- **A bound from above by random rooms.**

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `ι`, `[Fintype ι]`, `out`: the kinds of items (implicit), finitely many, and the outcome that each
  kind brings about (implicit)
* `s`, `s0`, `s1`: the chance with which an item of a kind brings about its outcome (implicit),
  positive and at most 1
* `b`, `b0`, `hb`: the volumes of the kinds (implicit), positive; those with the same outcome have
  together at most the volume of this outcome
* `g`: the greatest weight that a plan gives to a kind (implicit)
* `K`, `K0`: a bound (implicit) on the total weight that a plan gives to the kinds, not negative
* `hq`: each plan can be written with weights `x i` between 0 and `g i`, together at most `K`: the
  chance of an outcome is at most the sum of `s i * x i` over its kinds

The result is the inequality `2^X ≤ (K + 2)^χ ∑_i s_i^χ g_i^(1 + c) u_i`, where `u_i` is the number
of options of one sure outcome with the volume `b i` and the time of `out i`. -/
theorem PointForm.rooms_le (h : PointForm X c χ ρ) (h' : TimedOk q v d) {ι : Type} [Fintype ι]
    {out : ι → Ω} {s b g : ι → ℝ} {K : ℝ} (K0 : 0 ≤ K) (s0 : ∀ i, 0 < s i) (s1 : ∀ i, s i ≤ 1)
    (b0 : ∀ i, 0 < b i) (hb : ∀ y, ∑ i, (if out i = y then b i else 0) ≤ v y)
    (hq : ∀ a, ∃ x : ι → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ g i) ∧ ∑ i, x i ≤ K ∧
      ∀ y, q a y ≤ ∑ i, if out i = y then s i * x i else 0) :
    2 ^ X (timed q v d) ≤ (K + 2) ^ χ *
      ∑ i, s i ^ χ * (g i ^ (1 + c) * sureCount c ρ (b i) (d (out i))) := by
  have x0 : 0 < K + 2 := by linarith
  have c1 : 0 < 1 + c := by linarith [h.vol]
  have g0 : ∀ i, 0 ≤ g i := fun i => by
    obtain ⟨x, h0, h1, _, _⟩ := hq (Classical.arbitrary A)
    exact (h0 i).trans (h1 i)
  -- it is enough to compare for each number of rooms
  suffices H : ∀ N : ℕ, 0 < N → 2 ^ X (timed q v d) ≤ (K + 2) ^ χ *
      ∑ i, s i ^ χ * (((⌈g i * N⌉₊ : ℝ) / N) ^ (1 + c) * sureCount c ρ (b i) (d (out i))) by
    have lim : Tendsto (fun N : ℕ => (K + 2) ^ χ * ∑ i, s i ^ χ *
        (((⌈g i * N⌉₊ : ℝ) / N) ^ (1 + c) * sureCount c ρ (b i) (d (out i)))) atTop
          (𝓝 ((K + 2) ^ χ * ∑ i, s i ^ χ * (g i ^ (1 + c) *
            sureCount c ρ (b i) (d (out i))))) := by
      refine (tendsto_finsetSum _ fun i _ => ?_).const_mul _
      refine (Tendsto.mul_const _ ?_).const_mul _
      have := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (g0 i)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      exact this.rpow_const (Or.inr c1.le)
    exact ge_of_tendsto lim ((eventually_gt_atTop 0).mono H)
  intro N hN
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 hN
  obtain ⟨n, hn⟩ : ∃ n : ι → ℕ, ∀ i, n i = ⌈g i * N⌉₊ := ⟨_, fun _ => rfl⟩
  have ng : ∀ i, g i * N ≤ n i := fun i => hn i ▸ Nat.le_ceil _
  simp only [← hn]
  refine h.rooms_step h' K0 s0 s1 b0 hb hq (J := Σ i, Fin (n i)) (kind := Sigma.fst) (fun F => ?_)
    hN ng
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  show ∑ _m : Fin (n i), F i = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end GoalFree

end SafeAgents
