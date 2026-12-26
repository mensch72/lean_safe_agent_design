import Trial.Power.BirthsMeans

/-!
# Only the shares of the numbers count

For a mean over groups of people (`Trial/Power/BirthsMeans.lean`):

* `IsMean.copies`: `n ≥ 1` copies of a group have the value of the group;
* `IsMean.exists_large`: one player among sufficiently many equal ones has a small effect;
* `IsMean.scaled`: if all numbers of humans are multiplied by the same real `k > 0`, the value
  stays the same.

**The idea of `exists_large`.** Two players of the same size have the powers `s > p`, and `y`. The
gain from `p` to `s` of the first is worth a loss of at least `γ > 0` of the second, for every `y`
of the interval in question, since the value is continuous in `y` and strictly larger with `s`. So
`n` players at `s` make up for a loss of `n γ` of one player, as far as down to `z`.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives

namespace Births

/-! ### Copies and multiples -/

/-- **All numbers of humans multiplied by `k`**, the powers unchanged.

* `k`: the factor
* `m`: the group

The result is a group. -/
def scaled (k : ℝ) (m : Multiset (ℝ × ℝ)) : Multiset (ℝ × ℝ) := m.map fun q => (k * q.1, q.2)

/-- One player more in a multiplied group.

* `k`, `q`, `m`: the factor, the player and the others

The result is an equation. -/
theorem scaled_cons (k : ℝ) (q : ℝ × ℝ) (m : Multiset (ℝ × ℝ)) :
    scaled k (q ::ₘ m) = (k * q.1, q.2) ::ₘ scaled k m := Multiset.map_cons _ _ _

/-- A multiplied group has positive numbers.

* `k`, `hk`: a positive factor
* `m`, `hm`: the group

The result is `AllPos (scaled k m)`. -/
theorem allPos_scaled {k : ℝ} (hk : 0 < k) {m : Multiset (ℝ × ℝ)} (hm : AllPos m) :
    AllPos (scaled k m) := fun q hq => by
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
  exact mul_pos hk (hm r hr)

/-- A multiplied group with a player has a player.

* `k`: the factor
* `m`, `hne`: the group

The result is `scaled k m ≠ 0`. -/
theorem scaled_ne_zero (k : ℝ) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0) : scaled k m ≠ 0 := fun h =>
  hne (Multiset.map_eq_zero.1 h)

/-- The number of humans of a multiplied group.

* `k`, `m`: the factor and the group

The result is an equation. -/
theorem size_scaled (k : ℝ) (m : Multiset (ℝ × ℝ)) : size (scaled k m) = k * size m := by
  induction m using Multiset.induction_on with
  | empty => simp [scaled, size]
  | cons q m ih => rw [scaled_cons, size_cons, ih, show size (q ::ₘ m) = q.1 + size m from
      size_cons q.1 q.2 m, mul_add]

/-- Multiplying twice.

* `j`, `k`, `m`: the two factors and the group

The result is an equation. -/
theorem scaled_scaled (j k : ℝ) (m : Multiset (ℝ × ℝ)) :
    scaled j (scaled k m) = scaled (j * k) m := by
  rw [scaled, scaled, Multiset.map_map, scaled]
  refine Multiset.map_congr rfl fun q _ => ?_
  simp only [Function.comp, mul_assoc]

/-- Multiplying by 1.

* `m`: the group

The result is an equation. -/
theorem scaled_one (m : Multiset (ℝ × ℝ)) : scaled 1 m = m := by
  rw [scaled]
  simp

/-- Copies of a group have positive numbers.

* `n`: how many copies
* `m`, `hm`: the group

The result is `AllPos (n • m)`. -/
theorem allPos_nsmul (n : ℕ) {m : Multiset (ℝ × ℝ)} (hm : AllPos m) : AllPos (n • m) := fun q hq =>
  hm q (Multiset.mem_of_mem_nsmul hq)

/-- The number of humans of copies.

* `n`, `m`: how many copies, and of which group

The result is an equation. -/
theorem size_nsmul (n : ℕ) (m : Multiset (ℝ × ℝ)) : size (n • m) = n * size m := by
  induction n with
  | zero => simp [size]
  | succ n ih => rw [succ_nsmul, size_add, ih, Nat.cast_succ]; ring

namespace IsMean

variable {E : Multiset (ℝ × ℝ) → ℝ}

/-- **Copies of a group have the value of the group.**

* `E`, `h`: a mean
* `n`, `hn`: how many copies, at least one
* `m`, `hne`, `hm`: the group

The result is an equation. -/
theorem copies (h : IsMean E) {n : ℕ} (hn : 1 ≤ n) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0)
    (hm : AllPos m) : E (n • m) = E m := by
  induction n, hn using Nat.le_induction with
  | base => rw [one_nsmul]
  | succ n hn ih =>
    have hs := size_pos' hne hm
    have hne' : n • m ≠ 0 := fun h0 => by
      have h1 := size_nsmul n m
      rw [h0] at h1
      have : (0 : ℝ) < n * size m := mul_pos (by exact_mod_cast hn) hs
      simp [size] at h1
      rcases h1 with h1 | h1
      · omega
      · exact absurd h1 (ne_of_gt hs)
    have hp := allPos_nsmul n hm
    rw [succ_nsmul, h.add_eq hne' hp hm, ih, ← Multiset.singleton_add, add_comm,
      h.add_eq hne hm (allPos_one (size_pos' hne' hp) _)]
    exact h.pair_same hs (size_pos' hne' hp) _

/-- `n` equal players count as one with `n` times the number.

* `E`, `h`: a mean
* `n`, `hn`: how many, at least one
* `ω`, `hω`, `x`: the number and the power of each
* `t`, `ht`: the others

The result is an equation. -/
theorem replicate (h : IsMean E) {n : ℕ} (hn : 1 ≤ n) {ω : ℝ} (hω : 0 < ω) (x : ℝ)
    {t : Multiset (ℝ × ℝ)} (ht : AllPos t) :
    E (n • ({(ω, x)} : Multiset (ℝ × ℝ)) + t) = E ((n * ω, x) ::ₘ t) := by
  induction n, hn using Nat.le_induction generalizing t with
  | base => rw [one_nsmul, Nat.cast_one, one_mul, Multiset.singleton_add]
  | succ n hn ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [succ_nsmul, add_assoc, Multiset.singleton_add, ih (allPos_cons (q := (ω, x)) hω ht),
      Nat.cast_succ, add_mul, one_mul, h.split _ _ x t (mul_pos hn0 hω) hω ht]

/-- A group with all numbers multiplied by `n ≥ 1` counts as `n` copies.

* `E`, `h`: a mean
* `n`, `hn`: how many, at least one
* `m`, `hm`: the group
* `t`, `ht`: the others

The result is an equation. -/
theorem scaled_nat (h : IsMean E) {n : ℕ} (hn : 1 ≤ n) {m : Multiset (ℝ × ℝ)} (hm : AllPos m)
    {t : Multiset (ℝ × ℝ)} (ht : AllPos t) : E (scaled n m + t) = E (n • m + t) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  induction m using Multiset.induction_on generalizing t with
  | empty => simp [scaled]
  | cons q m ih =>
    have hq := hm q (Multiset.mem_cons_self _ _)
    have hm' : AllPos m := fun r hr => hm r (Multiset.mem_cons_of_mem hr)
    have hp := allPos_nsmul n hm'
    rw [scaled_cons, Multiset.cons_add, ← Multiset.add_cons,
      ih hm' (allPos_cons (q := ((n : ℝ) * q.1, q.2)) (mul_pos hn0 hq) ht), Multiset.add_cons,
      ← h.replicate hn hq q.2 (allPos_add hp ht), ← Multiset.singleton_add, nsmul_add, add_assoc]

/-- A group with all numbers multiplied by `j + k` counts as two groups.

* `E`, `h`: a mean
* `j`, `k`, `hj`, `hk`: two positive numbers
* `m`, `hm`: the group
* `t`, `ht`: the others

The result is an equation. -/
theorem scaled_add (h : IsMean E) {j k : ℝ} (hj : 0 < j) (hk : 0 < k) {m : Multiset (ℝ × ℝ)}
    (hm : AllPos m) {t : Multiset (ℝ × ℝ)} (ht : AllPos t) :
    E (scaled (j + k) m + t) = E (scaled j m + scaled k m + t) := by
  induction m using Multiset.induction_on generalizing t with
  | empty => simp [scaled]
  | cons q m ih =>
    have hq := hm q (Multiset.mem_cons_self _ _)
    have hm' : AllPos m := fun r hr => hm r (Multiset.mem_cons_of_mem hr)
    have h1 : AllPos ((j * q.1, q.2) ::ₘ (k * q.1, q.2) ::ₘ t) :=
      allPos_cons (mul_pos hj hq) (allPos_cons (mul_pos hk hq) ht)
    have e : scaled j (q ::ₘ m) + scaled k (q ::ₘ m) + t =
        scaled j m + scaled k m + ((j * q.1, q.2) ::ₘ (k * q.1, q.2) ::ₘ t) := by
      rw [scaled_cons, scaled_cons]
      simp only [← Multiset.singleton_add]
      abel
    rw [e, ← ih hm' h1, scaled_cons, Multiset.cons_add, add_mul,
      h.split _ _ _ _ (mul_pos hj hq) (mul_pos hk hq)
        (allPos_add (allPos_scaled (add_pos hj hk) hm') ht), Multiset.add_cons, Multiset.add_cons]

/-- Multiplying all numbers by a positive fraction changes nothing.

* `E`, `h`: a mean
* `i`, `j`, `hi`, `hj`: the fraction `i/j`
* `m`, `hne`, `hm`: the group

The result is an equation. -/
theorem scaled_frac (h : IsMean E) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {m : Multiset (ℝ × ℝ)}
    (hne : m ≠ 0) (hm : AllPos m) : E (scaled ((i : ℝ) / j) m) = E m := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have none : AllPos (0 : Multiset (ℝ × ℝ)) := fun q hq => absurd hq (Multiset.notMem_zero q)
  have nat : ∀ {n : ℕ}, 1 ≤ n → ∀ {m : Multiset (ℝ × ℝ)}, m ≠ 0 → AllPos m →
      E (scaled n m) = E m := fun {n} hn {m} hne hm => by
    have e := h.scaled_nat hn hm none
    rw [add_zero, add_zero] at e
    exact e.trans (h.copies hn hne hm)
  have hq := div_pos hi0 hj0
  rw [← nat hj (scaled_ne_zero _ hne) (allPos_scaled hq hm), scaled_scaled,
    mul_div_cancel₀ _ hj0.ne', nat hi hne hm]

/-! ### A small group among many -/

/-- **One player among sufficiently many equal ones has a small effect**: if one player has the
power `z` and `n` others of the same size have `s`, the value reaches any given `p < s`.

* `E`, `h`: a mean
* `a`, `ha`: the size of each player
* `z`, `p`, `s`, `hz`, `hs`: three powers, `z < p < s`

The result is such a number `n`. -/
theorem exists_large (h : IsMean E) {a z p s : ℝ} (ha : 0 < a) (hz : z < p) (hs : p < s) :
    ∃ n : ℕ, 1 ≤ n ∧ p ≤ E ((n * a, s) ::ₘ {(a, z)}) := by
  obtain ⟨y₀, -, hmin⟩ := isCompact_Icc.exists_isMinOn
    (⟨z, le_rfl, hz.le⟩ : (Set.Icc z p).Nonempty)
    ((h.pair_continuous ha ha s).sub (h.pair_continuous ha ha p)).continuousOn
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = E ((a, s) ::ₘ {(a, y₀)}) - E ((a, p) ::ₘ {(a, y₀)}) := ⟨_, rfl⟩
  have h0 : 0 < γ := by
    rw [hγ, sub_pos]
    exact not_le.1 fun hle => absurd ((h.cons_le ha (allPos_one ha y₀)).1 hle) (not_le.2 hs)
  have h1 : ∀ y ∈ Set.Icc z p, γ ≤ E ((a, s) ::ₘ {(a, y)}) - E ((a, p) ::ₘ {(a, y)}) :=
    fun y hy => by
      rw [hγ]
      exact hmin hy
  -- `j` players at `s` make up for the loss of one player down to `p - jγ`, but not below `z`
  have h2 : ∀ j : ℕ, p ≤ E (j • ({(a, s)} : Multiset (ℝ × ℝ)) + {(a, max (p - j * γ) z)}) := by
    intro j
    induction j with
    | zero =>
      rw [zero_nsmul, zero_add, Nat.cast_zero, zero_mul, sub_zero, max_eq_left hz.le, h.one _ _ ha]
    | succ j ih =>
      obtain ⟨y, hy⟩ : ∃ y, y = max (p - (j : ℝ) * γ) z := ⟨_, rfl⟩
      obtain ⟨y', hy'⟩ : ∃ y', y' = max (p - ((j + 1 : ℕ) : ℝ) * γ) z := ⟨_, rfl⟩
      have hjγ : 0 ≤ (j : ℝ) * γ := mul_nonneg (Nat.cast_nonneg _) h0.le
      have hyI : y ∈ Set.Icc z p := ⟨hy ▸ le_max_right _ _, by
        rw [hy]
        exact max_le (by linarith) hz.le⟩
      have e : p - ((j + 1 : ℕ) : ℝ) * γ = p - j * γ - γ := by push_cast; ring
      have hle : y' ≤ y := by
        rw [hy, hy', e]
        exact max_le_max (by linarith) le_rfl
      have hge : y - y' ≤ γ := by
        rw [hy, hy', e, sub_le_iff_le_add]
        refine max_le ?_ ?_
        · linarith [le_max_left (p - j * γ - γ) z]
        · linarith [le_max_right (p - j * γ - γ) z]
      rw [← hy] at ih
      rw [← hy']
      have pc : AllPos (j • ({(a, s)} : Multiset (ℝ × ℝ))) := allPos_nsmul j (allPos_one ha s)
      have pm : AllPos (j • ({(a, s)} : Multiset (ℝ × ℝ)) + {(a, y)}) :=
        allPos_add pc (allPos_one ha y)
      have nm : j • ({(a, s)} : Multiset (ℝ × ℝ)) + {(a, y)} ≠ 0 := fun h3 =>
        Multiset.singleton_ne_zero _ (add_eq_zero.1 h3).2
      -- a further player at `p` keeps the value at `p` at least
      have s1 : p ≤ E (j • ({(a, s)} : Multiset (ℝ × ℝ)) + {(a, y)} + {(a, p)}) := by
        rw [h.add_eq nm pm (allPos_one ha p)]
        exact h.le_pair (size_pos' nm pm) ha ih le_rfl
      -- the gain of this player to `s` is worth the loss of the other one
      have s2 : E ((a, p) ::ₘ {(a, y)}) ≤ E ((a, s) ::ₘ {(a, y')}) := by
        have h3 := h.pair_lip ha ha s hle
        linarith [h1 y hyI]
      refine s1.trans ?_
      have s3 := (h.add_le Multiset.cons_ne_zero Multiset.cons_ne_zero
        (allPos_cons (q := (a, p)) ha (allPos_one ha y))
        (allPos_cons (q := (a, s)) ha (allPos_one ha y'))
        (by rw [size_cons, size_cons, size_one, size_one]) pc).2 s2
      have e1 : j • ({(a, s)} : Multiset (ℝ × ℝ)) + {(a, y)} + {(a, p)} =
          ((a, p) ::ₘ {(a, y)}) + j • {(a, s)} := by
        rw [← Multiset.singleton_add]
        abel
      have e2 : (j + 1) • ({(a, s)} : Multiset (ℝ × ℝ)) + {(a, y')} =
          ((a, s) ::ₘ {(a, y')}) + j • {(a, s)} := by
        rw [← Multiset.singleton_add, succ_nsmul]
        abel
      rw [e1, e2]
      exact s3
  obtain ⟨n, hn⟩ := exists_nat_ge ((p - z) / γ)
  have h3 : p - (n : ℝ) * γ ≤ z := by
    have := (div_le_iff₀ h0).1 hn
    linarith
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h4
    · rw [Nat.cast_zero, zero_mul, sub_zero] at h3
      exact absurd h3 (not_le.2 hz)
    · exact h4
  refine ⟨n, hn1, ?_⟩
  have h4 := h2 n
  rwa [max_eq_right h3, h.replicate hn1 ha s (allPos_one ha z)] at h4

/-! ### The mirror image -/

/-- **All powers with the opposite sign.**

* `m`: the group

The result is a group. -/
def flip (m : Multiset (ℝ × ℝ)) : Multiset (ℝ × ℝ) := m.map fun q => (q.1, -q.2)

/-- A mirrored group has positive numbers.

* `m`, `hm`: the group

The result is `AllPos (flip m)`. -/
theorem allPos_flip {m : Multiset (ℝ × ℝ)} (hm : AllPos m) : AllPos (flip m) := fun q hq => by
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hq
  exact hm r hr

/-- The number of humans of a mirrored group.

* `m`: the group

The result is an equation. -/
theorem size_flip (m : Multiset (ℝ × ℝ)) : size (flip m) = size m := by
  rw [size, flip, Multiset.map_map, size]
  rfl

/-- **The mirror image of a mean is a mean**: the value of the mirrored group, with the opposite
sign.

* `E`, `h`: a mean

The result is `IsMean`. -/
theorem mirror (h : IsMean E) : IsMean fun m => -E (flip m) where
  one ω x hω := by
    rw [flip, Multiset.map_singleton, h.one _ _ hω, neg_neg]
  raise c m hne hm := by
    have e : flip (WholeAgg.raise c m) = WholeAgg.raise (-c) (flip m) := by
      rw [flip, WholeAgg.raise, Multiset.map_map, WholeAgg.raise, flip, Multiset.map_map]
      refine Multiset.map_congr rfl fun q _ => ?_
      simp only [Function.comp]
      rw [neg_add]
    rw [e, h.raise (-c) (flip m) (fun h0 => hne (Multiset.map_eq_zero.1 h0)) (allPos_flip hm)]
    ring
  split ω ω' x m hω hω' hm := by
    simp only [flip, Multiset.map_cons]
    exact congrArg Neg.neg (h.split ω ω' (-x) _ hω hω' (allPos_flip hm))
  sep q m m' hq hne hne' hm hm' e := by
    simp only [flip, Multiset.map_cons, neg_le_neg_iff]
    exact h.sep (q.1, -q.2) (flip m') (flip m) hq (fun h0 => hne' (Multiset.map_eq_zero.1 h0))
      (fun h0 => hne (Multiset.map_eq_zero.1 h0)) (allPos_flip hm') (allPos_flip hm)
      (by rw [size_flip, size_flip, e])

/-! ### Only the shares count -/

/-- Multiplying all numbers does not lower the value.

* `E`, `h`: a mean
* `k`, `hk`: a positive factor
* `m`, `hne`, `hm`: the group

The result is an inequality. -/
theorem le_scaled (h : IsMean E) {k : ℝ} (hk : 0 < k) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0)
    (hm : AllPos m) : E m ≤ E (scaled k m) := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨p, hp1, hp2⟩ := exists_between hlt
  have hN := size_pos' hne hm
  -- a lower bound of all powers
  obtain ⟨lo, hlo⟩ : ∃ lo, ∀ q ∈ m, lo ≤ q.2 := ⟨-lift m, fun q hq => by linarith [lift_spec hq]⟩
  have lo_scaled : ∀ {r : ℝ}, 0 < r → lo ≤ E (scaled r m) := fun {r} hr =>
    h.le_of_forall (scaled_ne_zero r hne) (allPos_scaled hr hm) fun q hq => by
      obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.1 hq
      exact hlo q' hq'
  have hlo1 : lo < p := (lo_scaled hk).trans_lt hp1
  obtain ⟨n, hn, h1⟩ := h.exists_large hN hlo1 hp2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- blocks so small that `n` and one more of them are less than the factor
  obtain ⟨j, hj⟩ := exists_nat_gt ((n + 1 : ℝ) / k)
  have hj0 : (0 : ℝ) < j := (div_pos (by linarith) hk).trans hj
  have hj1 : 1 ≤ j := by exact_mod_cast hj0
  have h2 : ((n : ℝ) + 1) / j < k := by
    rw [div_lt_iff₀ hj0, mul_comm]
    exact (div_lt_iff₀ hk).1 hj
  have h3 : (n : ℝ) / j < k - 1 / j := by
    rw [lt_sub_iff_add_lt, ← add_div]
    exact h2
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show k - 1 / (j : ℝ) < k by
    linarith [one_div_pos.2 hj0])
  have hr0 : (0 : ℝ) < r := (div_pos hn0 hj0).trans (h3.trans hr1)
  have hr0' : 0 < r := by exact_mod_cast hr0
  have er : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
    have h4 : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_pos.2 hr0').le
    have h5 : ((r.num.toNat : ℕ) : ℝ) = ((r.num : ℤ) : ℝ) := by exact_mod_cast h4
    rw [h5]
    exact_mod_cast (Rat.num_div_den r).symm
  have hnum : 1 ≤ r.num.toNat := by
    have := Rat.num_pos.2 hr0'
    omega
  have hd : 0 < k - r := sub_pos.2 hr2
  -- the group in blocks: the fraction `r` of it, and the rest
  have none : AllPos (0 : Multiset (ℝ × ℝ)) := fun q hq => absurd hq (Multiset.notMem_zero q)
  have e1 : E (scaled k m) =
      E ((r * size m, E m) ::ₘ {((k - r) * size m, E (scaled (k - r) m))}) := by
    have e2 := h.scaled_add hr0 hd hm none
    rw [add_sub_cancel, add_zero, add_zero] at e2
    have e3 : E (scaled r m) = E m := by
      rw [er]
      exact h.scaled_frac hnum r.den_pos hne hm
    rw [e2, h.add_eq (scaled_ne_zero _ hne) (allPos_scaled hr0 hm) (allPos_scaled hd hm), e3,
      size_scaled, ← Multiset.singleton_add, add_comm,
      h.add_eq (scaled_ne_zero _ hne) (allPos_scaled hd hm) (allPos_one (mul_pos hr0 hN) _),
      size_scaled]
    exact congrArg E (Multiset.pair_comm _ _)
  -- the comparison with the blocks
  have e4 : E ((n * size m, E m) ::ₘ {(size m, lo)}) =
      E ((n / j * size m, E m) ::ₘ {(1 / j * size m, lo)}) := by
    have e5 := h.scaled_frac (i := 1) le_rfl hj1 (Multiset.cons_ne_zero (a := (n * size m, E m))
      (m := {(size m, lo)})) (allPos_cons (q := (n * size m, E m)) (mul_pos hn0 hN)
        (allPos_one hN lo))
    rw [scaled_cons, scaled, Multiset.map_singleton, Nat.cast_one] at e5
    rw [← e5]
    refine congrArg (fun z => E ((z, E m) ::ₘ _)) ?_
    ring
  have h6 : E ((n / j * size m, E m) ::ₘ {(1 / j * size m, lo)}) ≤ E (scaled k m) := by
    rw [e1]
    refine (h.pair_size (hlo1.le.trans hp2.le) (mul_pos (div_pos hn0 hj0) hN)
      (mul_le_mul_of_nonneg_right (h3.trans hr1).le hN.le) (mul_pos hd hN)
      (mul_le_mul_of_nonneg_right (by linarith) hN.le)).trans ?_
    exact h.pair_mono (mul_pos hr0 hN) (mul_pos hd hN) le_rfl (lo_scaled hd)
  exact absurd (h1.trans (e4.le.trans h6)) (not_le.2 hp1)

/-- **Only the shares of the numbers count**: if all numbers of humans are multiplied by the same
positive real, the value stays the same.

* `E`, `h`: a mean
* `k`, `hk`: a positive factor
* `m`, `hne`, `hm`: the group

The result is an equation. -/
theorem scaled (h : IsMean E) {k : ℝ} (hk : 0 < k) {m : Multiset (ℝ × ℝ)} (hne : m ≠ 0)
    (hm : AllPos m) : E (scaled k m) = E m := by
  refine le_antisymm ?_ (h.le_scaled hk hne hm)
  have h1 := h.mirror.le_scaled hk (m := flip m) (fun h0 => hne (Multiset.map_eq_zero.1 h0))
    (allPos_flip hm)
  have e1 : flip (flip m) = m := by
    rw [flip, flip, Multiset.map_map]
    simp
  have e2 : flip (Births.scaled k (flip m)) = Births.scaled k m := by
    rw [flip, Births.scaled, flip, Multiset.map_map, Multiset.map_map, Births.scaled]
    refine Multiset.map_congr rfl fun q _ => ?_
    simp only [Function.comp, neg_neg]
  simp only [e1, e2] at h1
  exact neg_le_neg_iff.1 h1

end IsMean

end Births

end SafeAgents
