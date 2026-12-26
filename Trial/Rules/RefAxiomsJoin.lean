import SafeAgents.Power.Axioms.FirstTSCCore

/-!
# Joining two levels: soft maximum, maximum, and their mirror images (trial)

The real-number core of `Trial/Rules/RefAxiomsSoftMax.lean`. If a group of actions counts as one
action with the group's reference as its level, a reference that reads levels only is given by one
operation `x ⊕ y`, the reference of two actions with the levels `x` and `y`. `JoinOn` collects its
laws: the order plays no role (`comm`, `assoc`), it is monotone (`mono`), and a common shift shifts
it (`shift`).

* **`JoinOn.classify`**: then `x ⊕ y = (1/β) log (e^(β x) + e^(β y))` for some `β ≠ 0`, or
  `x ⊕ y = max x y`, or `x ⊕ y = min x y`. Neither continuity nor strict monotonicity is asked.

The way of the proof: if `0 ⊕ 0 = 0`, it is `max` or `min` (`JoinOn.max_or_min`). If `0 ⊕ 0 > 0`,
the join of `n` levels 0 is a multiple of `log n` (`JoinOn.copies_log`), since it turns products
into sums and rises with `n`; so the join is known for all levels that are logarithms of fractions,
and it is monotone (`JoinOn.eq_soft_of_pos`). The case `0 ⊕ 0 < 0` is the mirror image.

**Status**: proved with the standard axioms only; no `sorry`. New definitions: `JoinOn`,
`softJoin`, `joinCopies`, devices of the proof.
-/

namespace SafeAgents.Constrained

/-- **The laws of joining two levels.**

* `op`: the operation `x ⊕ y`

The result is a proposition, the conjunction of the fields. -/
structure JoinOn (op : ℝ → ℝ → ℝ) : Prop where
  /-- the order of the two levels plays no role -/
  comm : ∀ x y, op x y = op y x
  /-- the order in which three levels are joined plays no role -/
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  /-- a higher level never lowers the join -/
  mono : ∀ x x' y, x ≤ x' → op x y ≤ op x' y
  /-- a common shift of the two levels shifts the join -/
  shift : ∀ x y t, op (x + t) (y + t) = op x y + t

/-- **The soft join** `(1/β) log (e^(β x) + e^(β y))` of two levels.

* `β`: the sharpness, not 0 where this is used
* `x`, `y`: the two levels

The result is a real number. -/
noncomputable def softJoin (β x y : ℝ) : ℝ :=
  1 / β * Real.log (Real.exp (β * x) + Real.exp (β * y))

/-- The join of `n + 1` levels 0.

* `op`: the operation
* `n`: the number less 1

The result is a real number. -/
def joinCopies (op : ℝ → ℝ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => op (joinCopies op n) 0

/-- The soft join with the opposite sharpness is the mirror image.

* `β`: the sharpness
* `x`, `y`: the two levels

The result is that equation. -/
theorem softJoin_neg (β x y : ℝ) : softJoin (-β) x y = -softJoin β (-x) (-y) := by
  unfold softJoin
  rw [show -β * x = β * -x by ring, show -β * y = β * -y by ring, one_div, one_div, inv_neg,
    neg_mul]

namespace JoinOn

variable {op : ℝ → ℝ → ℝ}

/-- a higher second level never lowers the join.

* `op`, `h`: the operation (implicit), and its laws
* `x`: the first level
* `y`, `y'`, `hy`: the two second levels (implicit), and `y ≤ y'`

The result is `x ⊕ y ≤ x ⊕ y'`. -/
theorem mono_right (h : JoinOn op) (x : ℝ) {y y' : ℝ} (hy : y ≤ y') : op x y ≤ op x y' := by
  rw [h.comm x y, h.comm x y']
  exact h.mono _ _ _ hy

/-- the join reads the difference of the two levels, up to a shift.

* `op`, `h`: the operation (implicit), and its laws
* `x`, `y`: the two levels

The result is `x ⊕ y = ((x − y) ⊕ 0) + y`. -/
theorem eq_sub (h : JoinOn op) (x y : ℝ) : op x y = op (x - y) 0 + y := by
  have e := h.shift (x - y) 0 y
  rwa [sub_add_cancel, zero_add] at e

/-- the mirror image of a join is a join.

* `op`, `h`: the operation (implicit), and its laws

The result is the laws of `−((−x) ⊕ (−y))`. -/
theorem neg (h : JoinOn op) : JoinOn fun x y => -op (-x) (-y) where
  comm x y := by rw [h.comm]
  assoc x y z := by simp only [neg_neg, h.assoc]
  mono x x' y hx := neg_le_neg (h.mono _ _ _ (neg_le_neg hx))
  shift x y t := by rw [neg_add, neg_add, h.shift, neg_add, neg_neg]

/-! ### Two equal levels give the same level -/

/-- **If two equal levels join to the same level, the join is the maximum or the minimum.**

* `op`, `h`, `h0`: the operation (implicit), its laws, and `0 ⊕ 0 = 0`

The result is that one of the two holds for all levels. -/
theorem max_or_min (h : JoinOn op) (h0 : op 0 0 = 0) :
    (∀ x y, op x y = max x y) ∨ ∀ x y, op x y = min x y := by
  have hx : ∀ x, op x x = x := fun x => by
    have e := h.shift 0 0 x
    rwa [h0, zero_add] at e
  have hge : ∀ t, 0 ≤ t → 0 ≤ op t 0 := fun t ht => by
    have := h.mono 0 t 0 ht
    rwa [h0] at this
  by_cases hu : ∀ t, 0 ≤ t → op t 0 = t
  · left
    have key : ∀ x y, y ≤ x → op x y = x := fun x y hxy => by
      rw [h.eq_sub, hu _ (sub_nonneg.2 hxy), sub_add_cancel]
    intro x y
    rcases le_total y x with hxy | hxy
    · rw [key x y hxy, max_eq_left hxy]
    · rw [h.comm, key y x hxy, max_eq_right hxy]
  · right
    simp only [not_forall] at hu
    obtain ⟨t, ht, hne⟩ := hu
    -- the gap `z = t − t ⊕ 0` is positive, and `z ⊕ 0 = 0`
    have hle : op t 0 ≤ t := by
      have := h.mono_right t ht
      rwa [hx] at this
    have e1 : op t (op t 0) = op t 0 := by rw [← h.assoc, hx]
    obtain ⟨z, hz0, hz⟩ : ∃ z : ℝ, 0 < z ∧ op z 0 = 0 := by
      refine ⟨t - op t 0, sub_pos.2 (lt_of_le_of_ne hle hne), ?_⟩
      have e := h.eq_sub t (op t 0)
      rw [e1] at e
      linarith
    -- so the same holds for every multiple of `z`, and below it by monotonicity
    have hn : ∀ n : ℕ, op ((n : ℝ) * z) 0 = 0 := by
      intro n
      induction n with
      | zero => rw [Nat.cast_zero, zero_mul, h0]
      | succ n ih =>
        have e2 : op (((n + 1 : ℕ) : ℝ) * z) z = z := by
          rw [h.eq_sub, show ((n + 1 : ℕ) : ℝ) * z - z = n * z by push_cast; ring, ih, zero_add]
        calc op (((n + 1 : ℕ) : ℝ) * z) 0 = op (((n + 1 : ℕ) : ℝ) * z) (op z 0) := by rw [hz]
          _ = op (op (((n + 1 : ℕ) : ℝ) * z) z) 0 := (h.assoc _ _ _).symm
          _ = 0 := by rw [e2, hz]
    have hlow : ∀ s, 0 ≤ s → op s 0 = 0 := by
      intro s hs
      obtain ⟨n, hn'⟩ := exists_nat_ge (s / z)
      refine le_antisymm ?_ (hge s hs)
      have := h.mono _ _ 0 ((div_le_iff₀ hz0).1 hn')
      rwa [hn n] at this
    have key : ∀ x y, y ≤ x → op x y = y := fun x y hxy => by
      rw [h.eq_sub, hlow _ (sub_nonneg.2 hxy), zero_add]
    intro x y
    rcases le_total y x with hxy | hxy
    · rw [key x y hxy, min_eq_right hxy]
    · rw [h.comm, key y x hxy, min_eq_left hxy]

/-! ### Many equal levels -/

/-- the join of two groups of levels 0.

* `op`, `h`: the operation (implicit), and its laws
* `m`, `n`: the two numbers less 1

The result is the join of all `m + n + 2` levels. -/
theorem copies_add (h : JoinOn op) (m n : ℕ) :
    op (joinCopies op m) (joinCopies op n) = joinCopies op (m + n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show op (joinCopies op m) (op (joinCopies op n) 0) = op (joinCopies op (m + n + 1)) 0
    rw [← h.assoc, ih]

/-- a group of equal groups of levels 0: `(m + 1)(n + 1)` levels join to the sum of the two joins.

* `op`, `h`: the operation (implicit), and its laws
* `m`, `n`: the two numbers less 1

The result is that equation; `m n + m + n` is `(m + 1)(n + 1) − 1`. -/
theorem copies_mul (h : JoinOn op) (m n : ℕ) :
    joinCopies op (m * n + m + n) = joinCopies op m + joinCopies op n := by
  induction n with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero, show joinCopies op 0 = 0 from rfl, add_zero]
  | succ n ih =>
    have e : m * (n + 1) + m + (n + 1) = m * n + m + n + m + 1 := by ring
    have s := h.shift (joinCopies op n) 0 (joinCopies op m)
    rw [zero_add] at s
    rw [e, ← h.copies_add, ih, add_comm (joinCopies op m) (joinCopies op n), s, add_comm]
    rfl

/-- joins of levels 0 take every multiple of `0 ⊕ 0` as a value.

* `op`, `h`: the operation (implicit), and its laws
* `j`: the multiple

The result is a number of levels that has this join. -/
theorem exists_copies (h : JoinOn op) (j : ℕ) : ∃ i, joinCopies op i = j * op 0 0 := by
  induction j with
  | zero => exact ⟨0, by rw [Nat.cast_zero, zero_mul]; rfl⟩
  | succ j ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨1 * i + 1 + i, ?_⟩
    rw [h.copies_mul, hi, show joinCopies op 1 = op 0 0 from rfl]
    push_cast
    ring

/-- **If two levels 0 join to more than 0, a further level never lowers the join.** Otherwise many
copies of it would lower it too, although they join to an arbitrarily high level.

* `op`, `h`, `h0`: the operation (implicit), its laws, and `0 < 0 ⊕ 0`
* `x`, `y`: the two levels

The result is `x ≤ x ⊕ y`. -/
theorem le_join (h : JoinOn op) (h0 : 0 < op 0 0) (x y : ℝ) : x ≤ op x y := by
  by_contra hcon
  rw [not_le] at hcon
  have key : ∀ n, op x (joinCopies op n + y) ≤ op x y := by
    intro n
    induction n with
    | zero => rw [show joinCopies op 0 = 0 from rfl, zero_add]
    | succ n ih =>
      have e : joinCopies op (n + 1) + y = op (joinCopies op n + y) y := by
        have s := h.shift (joinCopies op n) 0 y
        rw [zero_add] at s
        exact s.symm
      rw [e, ← h.assoc]
      exact h.mono _ _ y (ih.trans hcon.le)
  obtain ⟨j, hj⟩ := exists_nat_ge ((x - y) / op 0 0)
  obtain ⟨i, hi⟩ := h.exists_copies j
  have h1 := (div_le_iff₀ h0).1 hj
  have h2 := h.mono_right x (show x ≤ joinCopies op i + y by rw [hi]; linarith)
  have h3 : op x x = op 0 0 + x := by
    have e := h.shift 0 0 x
    rwa [zero_add] at e
  have h4 := key i
  linarith

/-- **Many levels 0 join to a logarithm of their number.**

* `op`, `h`, `h0`: the operation (implicit), its laws, and `0 < 0 ⊕ 0`
* `n`: the number less 1

The result is that the join is `(0 ⊕ 0) log₂ (n + 1)`. -/
theorem copies_log (h : JoinOn op) (h0 : 0 < op 0 0) (n : ℕ) :
    joinCopies op n = op 0 0 * Real.logb 2 ((n + 1 : ℕ) : ℝ) := by
  have hm : Monotone (joinCopies op) := monotone_nat_of_le_succ fun n => h.le_join h0 _ 0
  have e := firstTSC_additive_log (τ := fun k => joinCopies op (k - 1)) (fun k j hk hj => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have e : (m + 1) * (i + 1) - 1 = m * i + m + i := by
      rw [show (m + 1) * (i + 1) = m * i + m + i + 1 by ring, Nat.add_sub_cancel]
    simp only [Nat.add_sub_cancel, e, h.copies_mul])
    (fun k j _ hkj => hm (Nat.sub_le_sub_right hkj 1)) (n + 1) (Nat.le_add_left 1 n)
  have e1 : joinCopies op (2 - 1) = op 0 0 := rfl
  rwa [e1, Nat.add_sub_cancel] at e

/-! ### All levels -/

/-- the join of two levels that are logarithms of fractions with one denominator.

* `op`, `h`, `h0`: the operation (implicit), its laws, and `0 < 0 ⊕ 0`
* `β`, `hβ`: the sharpness (implicit), and `β = log 2 / (0 ⊕ 0)`
* `a`, `b`, `m`: the two numerators less 1, and the denominator less 1

The result is that the numerators add up. -/
theorem join_levels (h : JoinOn op) (h0 : 0 < op 0 0) {β : ℝ} (hβ : β = Real.log 2 / op 0 0)
    (a b m : ℕ) :
    op ((Real.log ((a + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) / β)
      ((Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) / β) =
      (Real.log ((a + b + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) / β := by
  have hl : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have e : ∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) / β = joinCopies op n := fun n => by
    rw [h.copies_log h0, hβ, Real.logb]
    field_simp
  have s := h.shift (joinCopies op a) (joinCopies op b) (-joinCopies op m)
  rw [h.copies_add] at s
  rw [sub_div, sub_div, sub_div, e a, e b, e m, show a + b + 2 = a + b + 1 + 1 from rfl,
    e (a + b + 1), sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, s]

/-- **If two levels 0 join to more than 0, the join is a soft maximum**, with the sharpness
`log 2 / (0 ⊕ 0)`.

* `op`, `h`, `h0`: the operation (implicit), its laws, and `0 < 0 ⊕ 0`
* `x`, `y`: the two levels

The result is that equation. -/
theorem eq_soft_of_pos (h : JoinOn op) (h0 : 0 < op 0 0) (x y : ℝ) :
    op x y = softJoin (Real.log 2 / op 0 0) x y := by
  obtain ⟨β, hβ⟩ : ∃ β, β = Real.log 2 / op 0 0 := ⟨_, rfl⟩
  have hβ0 : 0 < β := hβ ▸ div_pos (Real.log_pos one_lt_two) h0
  rw [← hβ]
  have hX := Real.exp_pos (β * x)
  have hY := Real.exp_pos (β * y)
  -- a level compared with a logarithm of a fraction
  have hM : ∀ m : ℕ, (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := fun m => Nat.cast_pos.2 m.succ_pos
  have hle : ∀ (t : ℝ) (a m : ℕ), ((m + 1 : ℕ) : ℝ) * Real.exp (β * t) ≤ ((a + 1 : ℕ) : ℝ) →
      t ≤ (Real.log ((a + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) / β := fun t a m hh => by
    have := Real.log_le_log (mul_pos (hM m) (Real.exp_pos _)) hh
    rw [Real.log_mul (hM m).ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [le_div_iff₀ hβ0]
    linarith
  have hge : ∀ (t : ℝ) (a m : ℕ), ((a + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (β * t) →
      (Real.log ((a + 1 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ)) / β ≤ t := fun t a m hh => by
    have := Real.log_le_log (hM a) hh
    rw [Real.log_mul (hM m).ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [div_le_iff₀ hβ0]
    linarith
  have hup : Real.exp (β * op x y) ≤ Real.exp (β * x) + Real.exp (β * y) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (2 / ε)
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (mul_pos (hM m) hX)).ne'
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (mul_pos (hM m) hY)).ne'
    have ha1 := Nat.le_ceil (((m + 1 : ℕ) : ℝ) * Real.exp (β * x))
    have hb1 := Nat.le_ceil (((m + 1 : ℕ) : ℝ) * Real.exp (β * y))
    have ha2 := Nat.ceil_lt_add_one (mul_pos (hM m) hX).le
    have hb2 := Nat.ceil_lt_add_one (mul_pos (hM m) hY).le
    rw [ha] at ha1 ha2
    rw [hb] at hb1 hb2
    have h1 := (h.mono _ _ y (hle x a m ha1)).trans (h.mono_right _ (hle y b m hb1))
    rw [h.join_levels h0 hβ, le_div_iff₀ hβ0, mul_comm] at h1
    have h2 : Real.exp (β * op x y) ≤ ((a + b + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      refine (Real.exp_le_exp.2 h1).trans (le_of_eq ?_)
      rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (by omega)), Real.exp_log (hM m)]
    refine h2.trans ?_
    rw [div_le_iff₀ (hM m)]
    have h3 : 2 ≤ ε * ((m + 1 : ℕ) : ℝ) := by
      have := (div_le_iff₀ hε).1 hm
      push_cast
      linarith
    push_cast at ha2 hb2 h3 ⊢
    linarith
  have hlow : Real.exp (β * x) + Real.exp (β * y) ≤ Real.exp (β * op x y) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm⟩ := exists_nat_ge (2 / ε + 1 / Real.exp (β * x) + 1 / Real.exp (β * y))
    have p1 : 0 < 2 / ε := by positivity
    have p2 : 0 < 1 / Real.exp (β * x) := by positivity
    have p3 : 0 < 1 / Real.exp (β * y) := by positivity
    have q1 : 1 ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (β * x) :=
      (div_le_iff₀ hX).1 (by push_cast; linarith)
    have q2 : 1 ≤ ((m + 1 : ℕ) : ℝ) * Real.exp (β * y) :=
      (div_le_iff₀ hY).1 (by push_cast; linarith)
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.2 q1).ne'
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.floor_pos.2 q2).ne'
    have ha1 := Nat.floor_le (mul_pos (hM m) hX).le
    have hb1 := Nat.floor_le (mul_pos (hM m) hY).le
    have ha2 := Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * Real.exp (β * x))
    have hb2 := Nat.lt_floor_add_one (((m + 1 : ℕ) : ℝ) * Real.exp (β * y))
    rw [ha] at ha1 ha2
    rw [hb] at hb1 hb2
    have h1 := (h.mono_right _ (hge y b m hb1)).trans (h.mono _ _ y (hge x a m ha1))
    rw [h.join_levels h0 hβ, div_le_iff₀ hβ0, mul_comm] at h1
    have h2 : ((a + b + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (β * op x y) := by
      refine le_trans (le_of_eq ?_) (Real.exp_le_exp.2 h1)
      rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (by omega)), Real.exp_log (hM m)]
    refine le_trans ?_ (add_le_add_left h2 ε)
    have h3 : 2 ≤ ε * ((m + 1 : ℕ) : ℝ) := by
      have : 2 / ε ≤ ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := (div_le_iff₀ hε).1 this
      linarith
    rw [← sub_le_iff_le_add, le_div_iff₀ (hM m)]
    push_cast at ha2 hb2 h3 ⊢
    linarith
  unfold softJoin
  rw [← le_antisymm hup hlow, Real.log_exp]
  field_simp

/-- **The joins are the soft maxima, the maximum and their mirror images.**

* `op`, `h`: the operation (implicit), and its laws

The result: a soft join with one sharpness `β ≠ 0`, or the maximum, or the minimum. -/
theorem classify (h : JoinOn op) :
    (∃ β : ℝ, β ≠ 0 ∧ ∀ x y, op x y = softJoin β x y) ∨ (∀ x y, op x y = max x y) ∨
      ∀ x y, op x y = min x y := by
  rcases lt_trichotomy (op 0 0) 0 with h0 | h0 | h0
  · left
    have h1 : 0 < -op (-0) (-0) := by rw [neg_zero]; exact neg_pos.2 h0
    refine ⟨-(Real.log 2 / -op (-0) (-0)), neg_ne_zero.2
      (div_pos (Real.log_pos one_lt_two) h1).ne', fun x y => ?_⟩
    have e := h.neg.eq_soft_of_pos h1 (-x) (-y)
    simp only [neg_neg] at e
    rw [softJoin_neg, ← e, neg_neg]
  · exact Or.inr (h.max_or_min h0)
  · exact Or.inl ⟨_, (div_pos (Real.log_pos one_lt_two) h0).ne', h.eq_soft_of_pos h0⟩

end JoinOn

end SafeAgents.Constrained
