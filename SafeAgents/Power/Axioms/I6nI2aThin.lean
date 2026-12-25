import Mathlib.Data.Multiset.Fold
import SafeAgents.Power.Axioms.Common

/-!
# The largest entry on a thin family of profiles: (I2a) and (I6n) hold together

The argument of (M7) (`SafeAgents/Power/Axioms/I6nI2aZero.lean`) reads three profiles with an
entry 0.  This file has the pure part of a model in which two of them, `{1, 1, 0}` and `{1, 0}`,
are not realised: the power is the largest entry of the profile, and the realised profiles lie
in a thin family, in which a change of one entry is a change of the largest entry.  There (I1a),
(I4b), (I2a) and (I6n) hold together, the profiles `{1, y, y}`, `{1, 1, 1}` and `{1, 1}` are
realised, and so is every scaling of a realised profile.

## What is here

* `I6nI2a.maxEntry`: the largest entry of a profile, 0 for the empty profile; it does not change
  with one more entry 0 (`maxEntry_cons_zero`), it scales (`maxEntry_map_mul`), and it moves by
  less than `δ` between profiles that are `δ`-near (`maxEntry_near`).
* `I6nI2a.Thin`: the family of the profiles `{a, b, …, b}` with `0 ≤ b ≤ a ≤ 1`, where a profile
  of two entries has `a = b`.
* `I6nI2a.maxEntry_lt_of_thin`: on the family the largest entry is strictly increasing in one
  entry.
* `I6nI2a.thin_model`: for a relation between profiles and values whose values are the largest
  entries, whose profiles are thin or empty, and which holds at every thin profile with `a > 0`,
  the shapes of the axioms and of the hypotheses on realised profiles.

**Status**: every result is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

namespace I6nI2a

/-! ### The largest entry -/

/-- **the largest entry of a profile**, counted from 0: the empty profile has 0, and the value
is never negative.

* `m`: the profile

The result is the largest of 0 and the entries of `m`, a real number. -/
noncomputable def maxEntry (m : Multiset ℝ) : ℝ := m.fold max 0

/-- The empty profile has the largest entry 0.

The result is `maxEntry 0 = 0`. -/
theorem maxEntry_zero : maxEntry 0 = 0 := Multiset.fold_zero _ _

/-- One more entry: the largest entry is the larger of it and the former one.

* `a`: the new entry
* `m`: the profile

The result is `maxEntry (a ::ₘ m) = max a (maxEntry m)`. -/
theorem maxEntry_cons (a : ℝ) (m : Multiset ℝ) : maxEntry (a ::ₘ m) = max a (maxEntry m) :=
  Multiset.fold_cons_left _ _ _ _

/-- The largest entry is not negative.

* `m`: the profile

The result is `0 ≤ maxEntry m`. -/
theorem maxEntry_nonneg (m : Multiset ℝ) : 0 ≤ maxEntry m := by
  induction m using Multiset.induction_on with
  | empty => exact maxEntry_zero.ge
  | cons a s ih =>
    rw [maxEntry_cons]
    exact le_max_of_le_right ih

/-- **One more entry 0 does not change the largest entry.**

* `m`: the profile

The result is `maxEntry (0 ::ₘ m) = maxEntry m`. -/
theorem maxEntry_cons_zero (m : Multiset ℝ) : maxEntry (0 ::ₘ m) = maxEntry m := by
  rw [maxEntry_cons, max_eq_right (maxEntry_nonneg m)]

/-- **The largest entry scales** with a factor that is not negative.

* `γ`: the factor (implicit)
* `hγ`: `0 ≤ γ`
* `m`: the profile

The result is `maxEntry (m.map fun a => γ * a) = γ * maxEntry m`. -/
theorem maxEntry_map_mul {γ : ℝ} (hγ : 0 ≤ γ) (m : Multiset ℝ) :
    maxEntry (m.map fun a => γ * a) = γ * maxEntry m := by
  induction m using Multiset.induction_on with
  | empty => rw [Multiset.map_zero, maxEntry_zero, mul_zero]
  | cons a s ih =>
    rw [Multiset.map_cons, maxEntry_cons, ih, maxEntry_cons, mul_max_of_nonneg _ _ hγ]

/-- A positive bound above every entry is above the largest entry.

* `m`: the profile (implicit)
* `c`: the bound (implicit)
* `hc`: `0 < c`
* `h`: every entry of `m` is below `c`

The result is `maxEntry m < c`. -/
theorem maxEntry_lt {m : Multiset ℝ} {c : ℝ} (hc : 0 < c) (h : ∀ a ∈ m, a < c) :
    maxEntry m < c := by
  induction m using Multiset.induction_on with
  | empty => rwa [maxEntry_zero]
  | cons a s ih =>
    rw [maxEntry_cons]
    exact max_lt (h a (Multiset.mem_cons_self a s))
      (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))

/-- The largest entry of a sum of profiles is the larger of the two largest entries.

* `s`, `t`: the profiles

The result is `maxEntry (s + t) = max (maxEntry s) (maxEntry t)`. -/
theorem maxEntry_add (s t : Multiset ℝ) :
    maxEntry (s + t) = max (maxEntry s) (maxEntry t) := by
  induction s using Multiset.induction_on with
  | empty => rw [zero_add, maxEntry_zero, max_eq_right (maxEntry_nonneg t)]
  | cons a s ih => rw [Multiset.cons_add, maxEntry_cons, ih, maxEntry_cons, max_assoc]

/-- The largest entry of a profile of entries 1 is at most 1.

* `k`: the number of entries

The result is `maxEntry (Multiset.replicate k 1) ≤ 1`. -/
theorem maxEntry_replicate_one_le (k : ℕ) : maxEntry (Multiset.replicate k 1) ≤ 1 := by
  induction k with
  | zero =>
    rw [Multiset.replicate_zero, maxEntry_zero]
    exact zero_le_one
  | succ k ih =>
    rw [Multiset.replicate_succ, maxEntry_cons]
    exact max_le le_rfl ih

/-- The largest entry of a profile of at least one entry 1, and no other, is 1.

* `k`: the number of entries, less one

The result is `maxEntry (Multiset.replicate (k + 1) 1) = 1`. -/
theorem maxEntry_replicate_succ_one (k : ℕ) : maxEntry (Multiset.replicate (k + 1) 1) = 1 := by
  rw [Multiset.replicate_succ, maxEntry_cons, max_eq_left (maxEntry_replicate_one_le k)]

/-- **The largest entry is continuous**: between two listings that differ by less than `δ`
entry by entry it moves by less than `δ`.

* `δ`: the bound (implicit)
* `hδ`: `0 < δ`
* `xs`, `ys`: the listings (implicit)
* `h`: `NearList δ xs ys`

The result is `|maxEntry ys - maxEntry xs| < δ`. -/
theorem maxEntry_near {δ : ℝ} (hδ : 0 < δ) {xs ys : List ℝ} (h : NearList δ xs ys) :
    |maxEntry (ys : Multiset ℝ) - maxEntry (xs : Multiset ℝ)| < δ := by
  have h' : List.Forall₂ (fun x y : ℝ => |x - y| < δ) xs ys := h
  induction h' with
  | nil =>
    rw [sub_self, abs_zero]
    exact hδ
  | cons hab _ ih =>
    rw [← Multiset.cons_coe, ← Multiset.cons_coe, maxEntry_cons, maxEntry_cons]
    exact lt_of_le_of_lt (abs_max_sub_max_le_max _ _ _ _)
      (max_lt (by rwa [abs_sub_comm]) (ih (by assumption)))

/-! ### The thin family -/

/-- **the thin family of profiles**: one entry `a` and `n` entries `b` with `0 ≤ b ≤ a ≤ 1`;
with `n = 1`, a profile of two entries, `a = b`.  It holds the profiles `{1, y, y}`, `{1, 1, 1}`
and `{1, 1}` of (M7) and their scalings, and no profile with an entry 1 and an entry 0 but
`{1, 0, …, 0}` with at least two entries 0; in it, a change of one entry is a change of the
largest entry (`maxEntry_lt_of_thin`).

* `m`: the profile

The result is the proposition that `m` is `{a, b, …, b}` for such `a`, `b` and `n`. -/
def Thin (m : Multiset ℝ) : Prop :=
  ∃ (a b : ℝ) (n : ℕ), 0 ≤ b ∧ b ≤ a ∧ a ≤ 1 ∧ (n = 1 → a = b) ∧
    m = a ::ₘ Multiset.replicate n b

/-- What the proofs read of a thin profile: a lower bound `b ≥ 0` of all entries that is the
value of all entries but at most one, and of all entries in a profile of two entries.

* `m`: the profile (implicit)
* `h`: `Thin m`

The result is the existence of such a `b`, with the counts in `Multiset.count`. -/
theorem Thin.spec {m : Multiset ℝ} (h : Thin m) :
    ∃ b : ℝ, 0 ≤ b ∧ (∀ e ∈ m, b ≤ e) ∧ Multiset.card m ≤ Multiset.count b m + 1 ∧
      (Multiset.card m = 2 → Multiset.count b m = 2) := by
  obtain ⟨a, b, n, hb, hba, -, hn, rfl⟩ := h
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · intro e he
    rcases Multiset.mem_cons.1 he with rfl | he
    · exact hba
    · exact (Multiset.eq_of_mem_replicate he).ge
  · have h1 : n ≤ Multiset.count b (a ::ₘ Multiset.replicate n b) :=
      le_of_eq_of_le (Multiset.count_replicate_self b n).symm
        (Multiset.count_le_count_cons b a _)
    rw [Multiset.card_cons, Multiset.card_replicate]
    omega
  · intro hc
    rw [Multiset.card_cons, Multiset.card_replicate] at hc
    have hn1 : n = 1 := by omega
    rw [← hn hn1, hn1, Multiset.count_cons_self, Multiset.count_replicate_self]

/-- **On the thin family the largest entry is strictly increasing in one entry**: two thin
profiles that differ in one entry differ in their largest entries, in the same direction.

* `r`: the common rest of the two profiles (implicit)
* `x`, `y`: the entries that differ (implicit)
* `hx`: `x ::ₘ r` is thin
* `hy`: `y ::ₘ r` is thin
* `hxy`: `x < y`

The result is `maxEntry (x ::ₘ r) < maxEntry (y ::ₘ r)`. -/
theorem maxEntry_lt_of_thin {r : Multiset ℝ} {x y : ℝ} (hx : Thin (x ::ₘ r))
    (hy : Thin (y ::ₘ r)) (hxy : x < y) : maxEntry (x ::ₘ r) < maxEntry (y ::ₘ r) := by
  obtain ⟨b, hb0, hbx, hcx, h2x⟩ := hx.spec
  obtain ⟨b', -, hby, hcy, h2y⟩ := hy.spec
  have hbx' : b ≤ x := hbx x (Multiset.mem_cons_self x r)
  have hy0 : 0 < y := lt_of_le_of_lt (hb0.trans hbx') hxy
  have cx : Multiset.card (x ::ₘ r) = Multiset.card r + 1 := Multiset.card_cons x r
  have cy : Multiset.card (y ::ₘ r) = Multiset.card r + 1 := Multiset.card_cons y r
  have ux : Multiset.count b (x ::ₘ r) ≤ Multiset.count b r + 1 := by
    by_cases h : b = x
    · rw [h, Multiset.count_cons_self]
    · rw [Multiset.count_cons_of_ne h]
      exact Nat.le_succ _
  have uy : Multiset.count b' (y ::ₘ r) ≤ Multiset.count b' r + 1 := by
    by_cases h : b' = y
    · rw [h, Multiset.count_cons_self]
    · rw [Multiset.count_cons_of_ne h]
      exact Nat.le_succ _
  have hr : ∀ e ∈ r, e < y := by
    intro e he
    have hpos : 0 < Multiset.card r := Multiset.card_pos_iff_exists_mem.2 ⟨e, he⟩
    by_cases hN : Multiset.card r = 1
    · have ex : Multiset.count b (x ::ₘ r) = Multiset.card (x ::ₘ r) := by
        have := h2x (by omega)
        omega
      have ey : Multiset.count b' (y ::ₘ r) = Multiset.card (y ::ₘ r) := by
        have := h2y (by omega)
        omega
      have hx1 := Multiset.count_eq_card.1 ex
      have hy1 := Multiset.count_eq_card.1 ey
      have hxe : x = y :=
        calc x = b := (hx1 x (Multiset.mem_cons_self x r)).symm
          _ = e := hx1 e (Multiset.mem_cons_of_mem he)
          _ = b' := (hy1 e (Multiset.mem_cons_of_mem he)).symm
          _ = y := hy1 y (Multiset.mem_cons_self y r)
      exact absurd hxe hxy.ne
    · have hbr : b ∈ r := Multiset.count_pos.1 (by omega)
      have hbr' : b' ∈ r := Multiset.count_pos.1 (by omega)
      have hbb : b = b' := le_antisymm (hbx b' (Multiset.mem_cons_of_mem hbr'))
        (hby b (Multiset.mem_cons_of_mem hbr))
      have hne : b' ≠ y := by
        rw [← hbb]
        exact (lt_of_le_of_lt hbx' hxy).ne
      rw [Multiset.count_cons_of_ne hne] at hcy
      have hall := Multiset.count_eq_card.1
        (le_antisymm (Multiset.count_le_card b' r) (by omega))
      rw [← hall e he, ← hbb]
      exact lt_of_le_of_lt hbx' hxy
  rw [maxEntry_cons, maxEntry_cons]
  exact lt_of_lt_of_le (max_lt hxy (maxEntry_lt hy0 hr)) (le_max_left _ _)

/-- A profile of entries 0 is thin or empty.

* `ι`: the type of the labels (implicit)
* `l`: the list of the labels

The result is that the profile `l.map fun _ => 0` is thin or is 0. -/
theorem thin_or_zero_const {ι : Type} (l : List ι) :
    Thin ((l.map fun _ => (0 : ℝ) : List ℝ) : Multiset ℝ) ∨
      ((l.map fun _ => (0 : ℝ) : List ℝ) : Multiset ℝ) = 0 := by
  cases l with
  | nil => exact Or.inr rfl
  | cons i l =>
    refine Or.inl ⟨0, 0, l.length, le_rfl, le_rfl, zero_le_one, fun _ => rfl, ?_⟩
    rw [List.map_cons, List.map_const', ← Multiset.cons_coe, Multiset.coe_replicate]

/-! ### The model on a relation -/

/-- **The largest entry on thin profiles meets (I1a), (I4b), (I2a) and (I6n)**, and the profiles
of the claims of (M7) and all scalings are realised, in the shapes of the axioms on a relation
`R` between profiles and values (on the two domains `R` is `SMIPAt C I` and `TickIPAt C I`).

* `R`: the relation, "the profile `m` is realised with the power `v`" (implicit)
* `hR`: the power of a realised profile is its largest entry, and the profile is thin or empty
* `hreal`: every thin profile `{a, b, …, b}` with `0 < a` is realised

The result is the conjunction of: (I1a); (I4b); every scaling of a realised profile by a factor
in `(0, 1)` is realised; the profiles `{1, y, y}` with `0 < y < 1`, `{1, 1, 1}` and `{1, 1}` are
realised; (I2a), its two parts; (I6n). -/
theorem thin_model {R : Multiset ℝ → ℝ → Prop}
    (hR : ∀ (m : Multiset ℝ) (v : ℝ), R m v → v = maxEntry m ∧ (Thin m ∨ m = 0))
    (hreal : ∀ (n : ℕ) (a b : ℝ), 0 < a → a ≤ 1 → 0 ≤ b → b ≤ a → (n = 1 → a = b) →
      ∃ v, R (a ::ₘ Multiset.replicate n b) v) :
    (∀ (m : Multiset ℝ) (v v' : ℝ), R m v → R m v' → v = v') ∧
    (∀ (m : Multiset ℝ) (v v' : ℝ), R m v → R (0 ::ₘ m) v' → v = v') ∧
    (∀ (m : Multiset ℝ) (v γ : ℝ), R m v → 0 < γ → γ < 1 →
      ∃ w, R (m.map fun a => γ * a) w) ∧
    (∀ y : ℝ, 0 < y → y < 1 → ∃ v, R {1, y, y} v) ∧
    (∃ v, R {1, 1, 1} v) ∧ (∃ v, R {1, 1} v) ∧
    ((∀ (r : Multiset ℝ) (x y v w : ℝ), R (x ::ₘ r) v → R (y ::ₘ r) w → x < y → v < w) ∧
      (∀ (m : Multiset ℝ) (v : ℝ), R m v → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (m' : Multiset ℝ) (v' : ℝ), R m' v' → NearProfile δ m m' → |v' - v| < ε)) ∧
    (∀ (k k' : ℕ) (x x' : Multiset ℝ) (γ v v' w w' : ℝ), 0 < γ → γ < 1 →
      (∀ a ∈ x, a < 1) → (∀ a ∈ x', a < 1) →
      R (Multiset.replicate k 1 + x) v → R (Multiset.replicate k' 1 + x') v' →
      R (Multiset.replicate k 1 + x.map fun a => γ * a) w →
      R (Multiset.replicate k' 1 + x'.map fun a => γ * a) w' → v < v' → w < w') := by
  refine ⟨fun m v v' h h' => (hR m v h).1.trans (hR m v' h').1.symm, ?_, ?_, ?_, ?_, ?_,
    ⟨?_, ?_⟩, ?_⟩
  · intro m v v' h h'
    rw [(hR m v h).1, (hR _ v' h').1, maxEntry_cons_zero]
  · intro m v γ h hγ0 hγ1
    rcases (hR m v h).2 with ⟨a, b, n, hb, hba, ha1, hn, rfl⟩ | rfl
    · rw [Multiset.map_cons, Multiset.map_replicate]
      rcases eq_or_lt_of_le (hb.trans hba) with ha0 | ha0
      · have hb0 : b = 0 := le_antisymm (hba.trans ha0.ge) hb
        rw [← ha0, hb0] at h ⊢
        rw [mul_zero]
        exact ⟨v, h⟩
      · exact hreal n (γ * a) (γ * b) (mul_pos hγ0 ha0)
          (by nlinarith [mul_nonneg (sub_nonneg.2 hγ1.le) ha0.le]) (mul_nonneg hγ0.le hb)
          (mul_le_mul_of_nonneg_left hba hγ0.le) (fun h1 => by rw [hn h1])
    · exact ⟨v, by rwa [Multiset.map_zero]⟩
  · exact fun y hy0 hy1 => hreal 2 1 y one_pos le_rfl hy0.le hy1.le (fun h => by omega)
  · exact hreal 2 1 1 one_pos le_rfl zero_le_one le_rfl (fun _ => rfl)
  · exact hreal 1 1 1 one_pos le_rfl zero_le_one le_rfl (fun _ => rfl)
  · intro r x y v w h h' hxy
    rw [(hR _ v h).1, (hR _ w h').1]
    exact maxEntry_lt_of_thin ((hR _ v h).2.resolve_right Multiset.cons_ne_zero)
      ((hR _ w h').2.resolve_right Multiset.cons_ne_zero) hxy
  · intro m v h ε hε
    refine ⟨ε, hε, fun m' v' h' hn => ?_⟩
    obtain ⟨xs, ys, rfl, rfl, hl⟩ := hn
    rw [(hR _ v h).1, (hR _ v' h').1]
    exact maxEntry_near hε hl
  · intro k k' x x' γ v v' w w' hγ0 hγ1 hx hx' hv hv' hw hw'
    rw [(hR _ v hv).1, (hR _ v' hv').1, (hR _ w hw).1, (hR _ w' hw').1, maxEntry_add,
      maxEntry_add, maxEntry_add, maxEntry_add, maxEntry_map_mul hγ0.le,
      maxEntry_map_mul hγ0.le]
    have hX := maxEntry_lt one_pos hx
    have hX' := maxEntry_lt one_pos hx'
    have hX0 := maxEntry_nonneg x
    have hX0' := maxEntry_nonneg x'
    cases k with
    | zero =>
      rw [Multiset.replicate_zero, maxEntry_zero, max_eq_right hX0,
        max_eq_right (mul_nonneg hγ0.le hX0)]
      cases k' with
      | zero =>
        rw [Multiset.replicate_zero, maxEntry_zero, max_eq_right hX0',
          max_eq_right (mul_nonneg hγ0.le hX0')]
        exact fun h => mul_lt_mul_of_pos_left h hγ0
      | succ k' =>
        intro _
        rw [maxEntry_replicate_succ_one]
        refine lt_of_lt_of_le ?_ (le_max_left _ _)
        calc γ * maxEntry x ≤ 1 * maxEntry x := mul_le_mul_of_nonneg_right hγ1.le hX0
          _ = maxEntry x := one_mul _
          _ < 1 := hX
    | succ k =>
      rw [maxEntry_replicate_succ_one, max_eq_left hX.le]
      intro h
      exact absurd h (not_lt.2 (max_le (maxEntry_replicate_one_le k') hX'.le))

end I6nI2a

end SafeAgents
