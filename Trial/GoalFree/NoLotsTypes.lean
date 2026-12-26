import Trial.GoalFree.NoLotsBelow
import SafeAgents.GoalFree.MeanTypes
import SafeAgents.GoalFree.MeanLots

/-!
# Prospects without the axiom on seen lots: the bound from below without a constant

`n` plays of a prospect side by side are sorted by *counts*: how often each pair of a plan and an
outcome occurs. There are only few counts, at most a power of `n + 1` (`card_counts`). For the plays
with given counts the random code book (`PointForm.type_le`, `NoLotsBelow.lean`) gives a bound with
the constant 4 (`PointForm.count_le`). Added up over all counts, and with `n → ∞`, the constant and
the number of counts do not matter any more: **`PointForm.le_of_counts`**.

* `pairs`, `counts`: the counts of `n` plays, and all counts that occur.
* `fits`: the chance that plans drawn at random fit given outcomes with given counts. It depends on
  the counts and on how often each outcome occurs, not on the order (`fits_eq`).
* `Prospect.TimedOk.side`, `NoLotAxioms.side_le`: plays side by side, where no plan depends on the
  outcome of another play. They give at most `n` times the power of one play.
-/

namespace SafeAgents

open Pool MeasureTheory Set Filter

open scoped ENNReal Topology

namespace GoalFree

open Prospect

/-! ### How often each pair of a plan and an outcome occurs -/

section Pairs

/-- two rows with the same entries, counted with their numbers, differ by a permutation.

* `α`, `β`, `[Fintype α]`: the places (implicit), finitely many, and the entries (implicit)
* `f`, `g`: the two rows (implicit)
* `h`: they have the same entries with the same numbers

The result has the permutation. -/
theorem exists_perm_of_map {α β : Type} [Fintype α] {f g : α → β}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ σ : Equiv.Perm α, f = g ∘ σ := by
  classical
  have e : ∀ c, Fintype.card {a // f a = c} = Fintype.card {b // g b = c} := fun c => by
    have := congrArg (Multiset.count c) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype, Finset.card_def, Finset.card_def,
      Finset.filter_val, Finset.filter_val]
    simpa only [eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun c => Fintype.equivOfCardEq (e c),
    funext fun a => (Equiv.ofFiberEquiv_map _ a).symm⟩

variable {A Ω : Type} {n : ℕ}

/-- How often each pair of a plan and an outcome occurs in `n` plays.

* `A`, `Ω`: the plans and the outcomes (implicit)
* `n`: the number of plays (implicit)
* `a`, `y`: the plan and the outcome of each play

The result is a multiset of pairs. -/
def pairs (a : Fin n → A) (y : Fin n → Ω) : Multiset (A × Ω) :=
  Finset.univ.val.map fun i => (a i, y i)

/-- a product over the plays depends on the counts only.

* `A`, `Ω`: the plans and the outcomes (implicit)
* `n`: the number of plays (implicit)
* `f`: a number for each pair of a plan and an outcome
* `a`, `y`: the plan and the outcome of each play

The result is the equation. -/
theorem prod_pairs (f : A → Ω → ℝ) (a : Fin n → A) (y : Fin n → Ω) :
    ((pairs a y).map fun x => f x.1 x.2).prod = ∏ i, f (a i) (y i) := by
  rw [pairs, Multiset.map_map]
  rfl

/-- a sum over the plays depends on the counts only.

* `A`, `Ω`: the plans and the outcomes (implicit)
* `n`: the number of plays (implicit)
* `f`: a number for each pair of a plan and an outcome
* `a`, `y`: the plan and the outcome of each play

The result is the equation. -/
theorem sum_pairs (f : A → Ω → ℝ) (a : Fin n → A) (y : Fin n → Ω) :
    ((pairs a y).map fun x => f x.1 x.2).sum = ∑ i, f (a i) (y i) := by
  rw [pairs, Multiset.map_map]
  rfl

/-- the order of the plays does not matter for the counts.

* `A`, `Ω`: the plans and the outcomes (implicit)
* `n`: the number of plays (implicit)
* `σ`: the new order
* `a`, `y`: the plan and the outcome of each play

The result is the equation. -/
theorem pairs_perm (σ : Equiv.Perm (Fin n)) (a : Fin n → A) (y : Fin n → Ω) :
    pairs (a ∘ σ) (y ∘ σ) = pairs a y := by
  have := Multiset.map_map (fun i => (a i, y i)) σ (Finset.univ : Finset (Fin n)).val
  rw [Multiset.map_univ_val_equiv] at this
  exact this.symm

open Classical in
/-- The chance that plans drawn independently by `p` have the counts `t` together with the outcomes
`y`.

* `A`, `Ω`, `[Fintype A]`: the plans (implicit), finitely many; the outcomes (implicit)
* `p`: a law on the plans
* `n`: the number of plays (implicit)
* `t`: the counts
* `y`: the outcomes of the plays

The result is a real between 0 and 1 if `p` is a law. -/
noncomputable def fits [Fintype A] (p : A → ℝ) (t : Multiset (A × Ω)) (y : Fin n → Ω) : ℝ :=
  ∑ a : Fin n → A, if pairs a y = t then ∏ i, p (a i) else 0

variable [Fintype A] {p : A → ℝ} {t : Multiset (A × Ω)}

/-- this chance is not negative.

* `A`, `Ω`, `[Fintype A]`: the plans (implicit), finitely many; the outcomes (implicit)
* `p`: a law on the plans (implicit)
* `n`, `t`: the number of plays and the counts (implicit)
* `p0`: the weights of the plans are not negative
* `y`: the outcomes of the plays

The result is the inequality. -/
theorem fits_nonneg (p0 : ∀ a, 0 ≤ p a) (y : Fin n → Ω) : 0 ≤ fits p t y :=
  Finset.sum_nonneg fun a _ => by
    split_ifs
    exacts [Finset.prod_nonneg fun i _ => p0 _, le_rfl]

/-- if the chance is positive, some plans have these counts with the outcomes.

* `A`, `Ω`, `[Fintype A]`: the plans (implicit), finitely many; the outcomes (implicit)
* `p`: a law on the plans (implicit)
* `n`, `t`, `y`: the number of plays, the counts and the outcomes (implicit)
* `h`: the chance is positive

The result has the plans. -/
theorem exists_pairs {y : Fin n → Ω} (h : 0 < fits p t y) : ∃ a, pairs a y = t := by
  by_contra hn
  refine h.ne' (Finset.sum_eq_zero fun a _ => ite_eq_right fun ha => hn ⟨a, ha⟩)

/-- the chance is the same for all rows of outcomes that can have these counts.

* `A`, `Ω`, `[Fintype A]`: the plans (implicit), finitely many; the outcomes (implicit)
* `p`: a law on the plans
* `n`, `t`: the number of plays and the counts (implicit)
* `a`, `a'`, `y`, `y'`: two rows of plans and outcomes (implicit)
* `h`, `h'`: both have the counts `t`

The result is the equation. -/
theorem fits_eq (p : A → ℝ) {a a' : Fin n → A} {y y' : Fin n → Ω} (h : pairs a y = t)
    (h' : pairs a' y' = t) : fits p t y = fits p t y' := by
  classical
  obtain ⟨σ, hσ⟩ := exists_perm_of_map (h.trans h'.symm)
  have hy : y = y' ∘ σ := funext fun i => congrArg Prod.snd (congrFun hσ i)
  rw [hy, fits, fits, ← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl A))]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : Equiv.arrowCongr σ.symm (Equiv.refl A) b = b ∘ σ := rfl
  rw [e, pairs_perm]
  congr 1
  exact Equiv.prod_comp σ fun i => p (b i)

variable [Fintype Ω]

open Classical in
/-- The counts that occur in `n` plays.

* `A`, `Ω`, `[Fintype A]`, `[Fintype Ω]`: the plans, finitely many; the outcomes, finitely many
* `n`: the number of plays

The result is a finite set of multisets of pairs. -/
noncomputable def counts (A Ω : Type) [Fintype A] [Fintype Ω] (n : ℕ) :
    Finset (Multiset (A × Ω)) :=
  (Finset.univ : Finset ((Fin n → A) × (Fin n → Ω))).image fun x => pairs x.1 x.2

/-- the counts of `n` plays are among them.

* `A`, `Ω`, `[Fintype A]`, `[Fintype Ω]`: the plans (implicit), finitely many; the outcomes
  (implicit), finitely many
* `n`: the number of plays (implicit)
* `a`, `y`: the plan and the outcome of each play

The result is the membership. -/
theorem mem_counts (a : Fin n → A) (y : Fin n → Ω) : pairs a y ∈ counts A Ω n := by
  classical
  exact Finset.mem_image_of_mem (fun x : (Fin n → A) × (Fin n → Ω) => pairs x.1 x.2)
    (Finset.mem_univ (a, y))

/-- **there are few counts**: at most a power of `n + 1`, since each pair occurs at most `n` times.

* `A`, `Ω`, `[Fintype A]`, `[Fintype Ω]`: the plans, finitely many; the outcomes, finitely many
* `n`: the number of plays

The result is the inequality. -/
theorem card_counts (A Ω : Type) [Fintype A] [Fintype Ω] (n : ℕ) :
    (counts A Ω n).card ≤ (n + 1) ^ (Fintype.card A * Fintype.card Ω) := by
  classical
  have le : ∀ t ∈ counts A Ω n, ∀ x, t.count x < n + 1 := fun t ht x => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 ht
    refine Nat.lt_succ_iff.2 ((Multiset.count_le_card _ _).trans (le_of_eq ?_))
    rw [pairs, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  have := Finset.card_le_card_of_injOn (s := counts A Ω n)
    (t := (Finset.univ : Finset (A × Ω → Fin (n + 1)))) (fun t x => Fin.ofNat (n + 1) (t.count x))
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) fun t ht t' ht' h => by
      refine Multiset.ext.2 fun x => ?_
      have := congrArg Fin.val (congrFun h x)
      simpa [Nat.mod_eq_of_lt (le t ht x), Nat.mod_eq_of_lt (le t' ht' x)] using this
  simpa [Fintype.card_prod] using this

end Pairs

/-! ### Plays side by side -/

variable {X : Prospect → ℝ} {c χ ρ β : ℝ} {A Ω : Type} [Fintype A] [Nonempty A] [Fintype Ω]
  {q : A → Ω → ℝ} {v d : Ω → ℝ}

/-- the numbers of options of several sure outcomes multiply, if their volumes multiply and their
times add up.

* `ρ`, `b`: what a wait and more volume cost (implicit)
* `ι`: the outcomes (implicit)
* `s`: a finite set of them
* `a`, `ha`: their volumes (implicit), positive
* `δ`: their times

The result is the equation. -/
theorem sureCount_prod {ι : Type} (s : Finset ι) {b : ℝ} {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (δ : ι → ℝ) :
    ∏ i ∈ s, sureCount b ρ (a i) (δ i) = sureCount b ρ (∏ i ∈ s, a i) (∑ i ∈ s, δ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sureCount_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, ih,
      sureCount_mul (ha i) (Finset.prod_pos fun i _ => ha i)]

omit [Fintype A] [Nonempty A] in
/-- the chances, volumes and times of `n` plays side by side: no plan depends on the outcome of
another play.

* `A`, `Ω`, `[Fintype Ω]`: the plans (implicit); the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `n`: the number of plays

The result is `Prospect.TimedOk`. -/
theorem _root_.SafeAgents.GoalFree.Prospect.TimedOk.side (h : TimedOk q v d) (n : ℕ) :
    TimedOk (fun (a : Fin n → A) (y : Fin n → Ω) => ∏ i, q (a i) (y i)) (fun y => ∏ i, v (y i))
      fun y => ∑ i, d (y i) where
  nonneg := fun _ _ => Finset.prod_nonneg fun _ _ => h.nonneg _ _
  total := fun a => by
    rw [← Fintype.prod_sum fun (i : Fin n) (y : Ω) => q (a i) y]
    exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg fun y _ => h.nonneg _ _)
      fun i _ => h.total _
  vol := fun _ => Finset.prod_pos fun _ _ => h.vol _
  delay := fun _ => Finset.sum_nonneg fun _ _ => h.delay _
  some := by
    obtain ⟨a, y, hy⟩ := h.some
    exact ⟨fun _ => a, fun _ => y, Finset.prod_pos fun _ _ => hy⟩

omit [Fintype A] in
/-- plays side by side give no more power than plays one after the other, where a plan may depend on
earlier outcomes.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `n`: the number of plays

The result is the inequality. -/
theorem NoLotAxioms.side_le (hX : NoLotAxioms X) (h : TimedOk q v d) (n : ℕ) :
    X (timed (fun (a : Fin n → A) (y : Fin n → Ω) => ∏ i, q (a i) (y i)) (fun y => ∏ i, v (y i))
      fun y => ∑ i, d (y i)) ≤ n * X (timed q v d) := by
  induction n with
  | zero =>
    have o : TimedOk (fun (_ : Unit) (_ : Unit) => (1 : ℝ)) (fun _ => 1) fun _ => 0 :=
      timedOk_seen (fun _ => one_pos) (by simp)
    rw [Nat.cast_zero, zero_mul, ← hX.point_one]
    refine hX.timed_le_equiv (h.side 0) o ⟨fun _ => (), fun _ i => i.elim0,
      fun _ => Subsingleton.elim _ _, fun _ => rfl⟩ (fun _ => ?_) (fun _ => ?_) fun _ => ⟨(),
        fun _ => ?_⟩
    · simp
    · simp
    · simp
  | succ n ih =>
    refine (hX.timed_le_equiv (h.side (n + 1)) (h.mul (h.side n)) ⟨fun y => (y 0, Fin.tail y),
      fun z => Fin.cons z.1 z.2, fun y => Fin.cons_self_tail y, fun z => rfl⟩ (fun y => ?_)
      (fun y => ?_) fun a => ⟨(a 0, fun _ => Fin.tail a), fun y => ?_⟩).trans ?_
    · exact (Fin.prod_univ_succ fun i => v (y i)).ge
    · exact (Fin.sum_univ_succ fun i => d (y i)).ge
    · exact (Fin.prod_univ_succ fun i => q (a i) (y i)).le
    · rw [hX.timed_mul h (h.side n)]
      push_cast
      linarith

omit [Fintype A] in
/-- the same for a power `β` of the numbers of options.

* `X`: the metric, in bits (implicit)
* `hX`: `X` meets the five axioms
* `A`, `Ω`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), at least one; the outcomes
  (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `β`, `β0`: the power (implicit), not negative
* `n`: the number of plays

The result is the inequality. -/
theorem NoLotAxioms.side_pow (hX : NoLotAxioms X) (h : TimedOk q v d) (β0 : 0 ≤ β) (n : ℕ) :
    ((2 : ℝ) ^ X (timed (fun (a : Fin n → A) (y : Fin n → Ω) => ∏ i, q (a i) (y i))
      (fun y => ∏ i, v (y i)) fun y => ∑ i, d (y i))) ^ β ≤ ((2 ^ X (timed q v d)) ^ β) ^ n := by
  have e : (((2 : ℝ) ^ X (timed q v d)) ^ β) ^ n = (2 ^ (n * X (timed q v d))) ^ β := by
    rw [← Real.rpow_mul two_pos.le, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_mul two_pos.le]
    congr 1
    ring
  rw [e]
  exact Real.rpow_le_rpow (Real.rpow_nonneg two_pos.le _)
    (Real.rpow_le_rpow_of_exponent_le one_le_two (hX.side_le h n)) β0

open Classical in
/-- the share of the plays with given counts in the bound from below: the random code book for the
outcomes that can have these counts.

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Fintype A]`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), finitely many and at
  least one; the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `p`, `hp`: a law on the plans (implicit)
* `β`, `hβ`: the number `1 / (χ - c)` (implicit)
* `n`: the number of plays (implicit)
* `t`: the counts

The result is the inequality. -/
theorem PointForm.count_le (h : PointForm X c χ ρ) (h' : TimedOk q v d) {p : A → ℝ}
    (hp : IsLaw p) (hβ : β * (χ - c) = 1) {n : ℕ} (t : Multiset (A × Ω)) :
    ∑ y : Fin n → Ω, (if 0 < fits p t y then fits p t y ^ (1 - β) *
      (sureCount c ρ (∏ i, v (y i)) (∑ i, d (y i)) ^ β *
        (t.map fun x => q x.1 x.2).prod ^ (β * χ)) else 0) ≤
      4 * ((2 ^ X (timed q v d)) ^ β) ^ n := by
  have g1 : 1 ≤ χ - c := by linarith [h.chance]
  have β0 : 0 < β := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (zero_le_one.trans g1)
    linarith
  have χ0 : 0 < χ := by linarith [h.chance, h.vol]
  have F0 : (0 : ℝ) < 2 ^ X (timed q v d) := Real.rpow_pos_of_pos two_pos _
  have R0 : 0 ≤ 4 * (((2 : ℝ) ^ X (timed q v d)) ^ β) ^ n := by positivity
  rcases (Finset.univ.filter fun y : Fin n → Ω => 0 < fits p t y).eq_empty_or_nonempty with
    hY | ⟨y₀, hy₀⟩
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun y _ => ite_eq_right fun hy => ?_)) R0
    exact Finset.eq_empty_iff_forall_notMem.1 hY y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩)
  have hy1 := (Finset.mem_filter.1 hy₀).2
  obtain ⟨a₀, ha₀⟩ := exists_pairs hy1
  -- what the counts fix
  obtain ⟨V, hV⟩ : ∃ V, V = (t.map fun x => v x.2).prod := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (t.map fun x => d x.2).sum := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (t.map fun x => q x.1 x.2).prod := ⟨_, rfl⟩
  have eV : ∀ {a : Fin n → A} {y : Fin n → Ω}, pairs a y = t → ∏ i, v (y i) = V :=
    fun {a y} e => by rw [hV, ← e, prod_pairs fun _ y => v y]
  have eδ : ∀ {a : Fin n → A} {y : Fin n → Ω}, pairs a y = t → ∑ i, d (y i) = δ :=
    fun {a y} e => by rw [hδ, ← e, sum_pairs fun _ y => d y]
  have eW : ∀ {a : Fin n → A} {y : Fin n → Ω}, pairs a y = t → ∏ i, q (a i) (y i) = W :=
    fun {a y} e => by rw [hW, ← e, prod_pairs q]
  rw [← hW]
  have o := h'.side n
  rcases (eW ha₀ ▸ Finset.prod_nonneg fun i _ => h'.nonneg _ _ : 0 ≤ W).eq_or_lt with W0 | W0
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun y _ => ?_)) R0
    rw [← W0, Real.zero_rpow (mul_pos β0 χ0).ne', mul_zero, mul_zero, ite_self]
  have lp : IsLaw fun a : Fin n → A => ∏ i, p (a i) := by
    refine ⟨fun a => Finset.prod_nonneg fun i _ => hp.1 _, ?_⟩
    rw [← Fintype.prod_sum fun (_ : Fin n) (a : A) => p a, Finset.prod_eq_one fun _ _ => hp.2]
  have key := h.type_le o lp (E := fun a y => pairs a y = t)
    (Y := Finset.univ.filter fun y : Fin n → Ω => 0 < fits p t y) (w := W) (v₀ := V) (δ₀ := δ)
    (κ := fits p t y₀) W0 (eV ha₀ ▸ Finset.prod_pos fun i _ => h'.vol _)
    (eδ ha₀ ▸ Finset.sum_nonneg fun i _ => h'.delay _) (fun a y _ e => (eW e).ge)
    (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) hy1 hβ
  · have e : ∑ y : Fin n → Ω, (if 0 < fits p t y then fits p t y ^ (1 - β) *
        (sureCount c ρ (∏ i, v (y i)) (∑ i, d (y i)) ^ β * W ^ (β * χ)) else 0) =
          ((Finset.univ.filter fun y : Fin n → Ω => 0 < fits p t y).card : ℝ) *
            (fits p t y₀ ^ (1 - β) * (sureCount c ρ V δ ^ β * W ^ (β * χ))) := by
      rw [← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨a, ha⟩ := exists_pairs (Finset.mem_filter.1 hy).2
      rw [fits_eq p ha ha₀, eV ha, eδ ha]
    rw [e]
    exact key.trans (mul_le_mul_of_nonneg_left (h.ax.side_pow h' β0.le n) (by norm_num))
  · obtain ⟨a, ha⟩ := exists_pairs (Finset.mem_filter.1 hy).2
    exact (eV ha).le
  · obtain ⟨a, ha⟩ := exists_pairs (Finset.mem_filter.1 hy).2
    exact (eδ ha).le
  · obtain ⟨a, ha⟩ := exists_pairs (Finset.mem_filter.1 hy).2
    exact Eq.trans (Finset.sum_congr rfl fun a _ => ite_congr rfl (fun _ => rfl) fun _ => rfl)
      (fits_eq p ha ha₀)

open Classical in
/-- **The bound from below without a constant.** If the products of the numbers `m y` over `n` plays
are, for each `n`, at most the sum of these shares over all counts, then the sum of the numbers `m
y` is a bound from below.

* `X`: the metric, in bits (implicit)
* `c`, `χ`, `ρ`: the numbers of the metric (implicit)
* `h`: `X` meets the five axioms and has these numbers
* `A`, `Ω`, `[Fintype A]`, `[Nonempty A]`, `[Fintype Ω]`: the plans (implicit), finitely many and at
  least one; the outcomes (implicit), finitely many
* `q`, `v`, `d`: the chance of each outcome under each plan; the volume and the time of each outcome
  (implicit)
* `h'`: they make a prospect with fixed times (`Prospect.TimedOk`)
* `p`, `hp`: a law on the plans (implicit)
* `β`, `hβ`: the number `1 / (χ - c)` (implicit)
* `m`, `m0`: a number for each outcome (implicit), not negative
* `hm`: the products are at most the sums over all counts

The result is the inequality. -/
theorem PointForm.le_of_counts (h : PointForm X c χ ρ) (h' : TimedOk q v d) {p : A → ℝ}
    (hp : IsLaw p) (hβ : β * (χ - c) = 1) {m : Ω → ℝ} (m0 : ∀ y, 0 ≤ m y)
    (hm : ∀ (n : ℕ) (y : Fin n → Ω), ∏ i, m (y i) ≤ ∑ t ∈ counts A Ω n,
      if 0 < fits p t y then fits p t y ^ (1 - β) *
        (sureCount c ρ (∏ i, v (y i)) (∑ i, d (y i)) ^ β *
          (t.map fun x => q x.1 x.2).prod ^ (β * χ)) else 0) :
    ∑ y, m y ≤ (2 ^ X (timed q v d)) ^ β := by
  have F0 : (0 : ℝ) < (2 ^ X (timed q v d)) ^ β :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos two_pos _) _
  rcases (Finset.sum_nonneg fun y (_ : y ∈ Finset.univ) => m0 y).eq_or_lt with h0 | h0
  · rw [← h0]
    exact F0.le
  refine le_of_pow_le_poly (c := 4) (J := 1) (L := Fintype.card A * Fintype.card Ω) h0 F0
    fun n => ?_
  rw [Fintype.sum_pow]
  refine (Finset.sum_le_sum fun y _ => hm n y).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun t _ => h.count_le h' hp hβ t).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have := card_counts A Ω n
  have c1 : ((counts A Ω n).card : ℝ) ≤ ((n : ℝ) + 1) ^ (Fintype.card A * Fintype.card Ω) := by
    exact_mod_cast this
  calc ((counts A Ω n).card : ℝ) * (4 * ((2 ^ X (timed q v d)) ^ β) ^ n)
      ≤ ((n : ℝ) + 1) ^ (Fintype.card A * Fintype.card Ω) *
          (4 * ((2 ^ X (timed q v d)) ^ β) ^ n) :=
        mul_le_mul_of_nonneg_right c1 (by positivity)
    _ = _ := by ring

end GoalFree

end SafeAgents
