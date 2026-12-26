import Trial.Power.BirthsKindsNumbersAffine

/-!
# Groups with players of several kinds, and a divisor: the weights and the divisor

The axioms are those of `LowRule` in `Trial/Power/BirthsKindsNumbersCore.lean`: groups are given by
the powerlessness `y > 0` of their players, and `W` is the powerlessness of the group. By
`Trial/Power/BirthsKindsNumbersAffine.lean` a list of players adds an amount `C` that is additive
and is multiplied with their powerlessnesses. So (`LowRule.form`) `C = ∑ ω c(k) y` with a weight
`c(k) ≥ 0` for each kind, 1 for the reference kind; and for a group with a player of the reference
kind `W` is this sum, divided by a positive function of the numbers of each kind.
-/

namespace SafeAgents

open WholeAgg WholeLow

namespace Births

variable {K : Type*}

/-- one more player adds its term to the weighted sum.

* `K`: the kinds (implicit)
* `c`: the weights
* `q`, `b`: the further player and the list

The result is the equation. -/
theorem lowSum_cons (c : K → ℝ) (q : K × ℝ × ℝ) (b : Multiset (K × ℝ × ℝ)) :
    lowSum c (q ::ₘ b) = q.2.1 * c q.1 * q.2.2 + lowSum c b := by
  rw [lowSum, Multiset.map_cons, Multiset.sum_cons, lowSum]

/-- the weighted sum of a group is positive.

* `K`: the kinds (implicit)
* `c`, `hc`: the weights, none negative (`c` implicit)
* `k₀`, `h1`: the reference kind, which has the weight 1 (`k₀` implicit)
* `g`, `hg`: the group (`g` implicit)

The result is the inequality. -/
theorem lowSum_pos {c : K → ℝ} (hc : ∀ k, 0 ≤ c k) {k₀ : K} (h1 : c k₀ = 1)
    {g : Multiset (K × ℝ × ℝ)} (hg : LowGroup k₀ g) : 0 < lowSum c g := by
  obtain ⟨⟨q, hq, hk⟩, hg'⟩ := hg
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hq
  obtain ⟨hq1, hq2⟩ := hg' q hq
  rw [lowSum_cons, hk, h1, mul_one]
  refine add_pos_of_pos_of_nonneg (mul_pos hq1 hq2) (Multiset.sum_nonneg fun x hx => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
  obtain ⟨hr1, hr2⟩ := hg' r (Multiset.mem_cons_of_mem hr)
  exact mul_nonneg (mul_nonneg hr1.le (hc _)) hr2.le

namespace LowRule

variable {k₀ : K} {W : Multiset (K × ℝ × ℝ) → ℝ}

/-- **What a list of players adds is a weighted sum.**

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms

The result is that there are weights `c`, 1 for the reference kind, none negative, such that for
every list `W` is affine in the powerlessness of one further player of the reference kind, where the
list adds the sum with these weights. -/
theorem exists_weights (h : LowRule k₀ W) : ∃ c : K → ℝ, c k₀ = 1 ∧ (∀ k, 0 ≤ c k) ∧
    ∀ b, AllLow b → ∃ σ, Affine k₀ W b σ (lowSum c b) := by
  choose! σ C hA using fun b (hb : AllLow b) => h.affine hb
  have add : ∀ b b', AllLow b → AllLow b' → C (b + b') = C b + C b' := fun b b' hb hb' =>
    h.extra_add hb hb' (hA b hb) (hA b' hb') (hA _ (hb.add hb'))
  have times : ∀ w b, 0 < w → AllLow b → C (timesLow w b) = w * C b := fun w b hw hb =>
    (affine_unique (fun _ _ => rfl) (hA _ (hb.times hw)) (Affine.times h hb hw (hA b hb))).2
  have one : ∀ {k : K} {ω y : ℝ}, 0 < ω → 0 < y → AllLow {(k, ω, y)} := fun hω hy =>
    allLow_one hω hy
  -- one player for `ω` beings adds `ω` times what one being adds
  have num : ∀ (k : K) (ω : ℝ), 0 < ω → C {(k, ω, 1)} = ω * C {(k, 1, 1)} := fun k ω hω => by
    have hadd : ∀ M N, 0 < M → 0 < N → C {(k, M + N, 1)} = C {(k, M, 1)} + C {(k, N, 1)} :=
      fun M N hM hN => by
        have two := (one (k := k) hM one_pos).add (one (k := k) hN one_pos)
        rw [← add _ _ (one hM one_pos) (one hN one_pos)]
        refine (affine_unique (fun s hs => ?_) (hA _ (one (add_pos hM hN) one_pos)) (hA _ two)).2
        have hg : LowGroup k₀ ((k, M + N, 1) ::ₘ {(k₀, 1, s)}) :=
          ⟨⟨_, Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _), rfl⟩,
            (one one_pos hs).cons (add_pos hM hN) one_pos⟩
        have e := h.split k M N 1 _ hM hN one_pos hg
        rw [show (k, M + N, (1 : ℝ)) ::ₘ {(k₀, (1 : ℝ), s)} =
            (k₀, 1, s) ::ₘ {(k, M + N, 1)} from Multiset.pair_comm _ _] at e
        rw [e]
        congr 1
        rw [← Multiset.singleton_add, ← Multiset.singleton_add, ← Multiset.singleton_add]
        abel
    have e := linear_of_additive (u := fun N => C {(k, N, 1)} + N)
      (fun N hN => add_pos_of_nonneg_of_pos (hA _ (one hN one_pos)).2.1 hN)
      (fun M N hM hN => by show _ = _; rw [hadd M N hM hN]; ring) hω
    have e' : C {(k, ω, 1)} + ω = (C {(k, 1, 1)} + 1) * ω := e
    linarith
  have single : ∀ q : K × ℝ × ℝ, 0 < q.2.1 → 0 < q.2.2 →
      C {q} = q.2.1 * C {(q.1, 1, 1)} * q.2.2 := fun q hω hy => by
    have e := times q.2.2 {(q.1, q.2.1, 1)} hy (one hω one_pos)
    rw [timesLow, Multiset.map_singleton, mul_one, num _ _ hω] at e
    rw [show q = (q.1, q.2.1, q.2.2) from rfl, e]
    ring
  have none : AllLow (0 : Multiset (K × ℝ × ℝ)) := fun q hq => absurd hq (Multiset.notMem_zero q)
  have sum : ∀ b, AllLow b → C b = lowSum (fun k => C {(k, 1, 1)}) b := by
    intro b
    induction b using Multiset.induction_on with
    | empty =>
      intro _
      have e := add 0 0 none none
      rw [add_zero, left_eq_add] at e
      rw [e, lowSum, Multiset.map_zero, Multiset.sum_zero]
    | cons q b ih =>
      intro hb
      obtain ⟨h1, h2⟩ := hb q (Multiset.mem_cons_self _ _)
      have hb' : AllLow b := fun r hr => hb r (Multiset.mem_cons_of_mem hr)
      rw [← Multiset.singleton_add, add _ _ (allLow_one h1 h2) hb', ih hb', single q h1 h2,
        Multiset.singleton_add, lowSum_cons]
  refine ⟨fun k => C {(k, 1, 1)}, ?_, fun k => (hA _ (one one_pos one_pos)).2.1, fun b hb =>
    ⟨σ b, sum b hb ▸ hA b hb⟩⟩
  obtain ⟨r, hr0, hr⟩ := h.two
  exact (affine_unique (fun _ _ => rfl) (hA _ (one one_pos one_pos))
    ⟨hr0, zero_le_one, fun s hs => hr s 1 hs one_pos⟩).2

/-- **The formula in terms of powerlessness**: the weighted sum, divided by a positive function of
the numbers of each kind.

* `K`, `k₀`, `W`: the kinds, the reference kind and the powerlessness of a group (implicit)
* `h`: the axioms

The result is that there are weights `c`, 1 for the reference kind and none negative, and a positive
divisor `u` with this formula for all groups. -/
theorem form (h : LowRule k₀ W) : ∃ (c : K → ℝ) (u : (K →₀ ℝ) → ℝ), c k₀ = 1 ∧ (∀ k, 0 ≤ c k) ∧
    (∀ N, 0 < u N) ∧ ∀ g, LowGroup k₀ g → W g = lowSum c g / u (kindNumbers g) := by
  classical
  obtain ⟨c, h1, hc, hA⟩ := h.exists_weights
  -- groups with the same numbers have the same quotient
  have key : ∀ g g', LowGroup k₀ g → LowGroup k₀ g' → kindNumbers g = kindNumbers g' →
      W g * lowSum c g' = lowSum c g * W g' := fun g g' hg hg' e => by
    have p := lowSum_pos hc h1 hg
    have p' := lowSum_pos hc h1 hg'
    have hw := div_pos p p'
    obtain ⟨σ, A⟩ := hA g hg.2
    obtain ⟨σ', A'⟩ := hA g' hg'.2
    have B := Affine.times h hg'.2 hw A'
    rw [div_mul_cancel₀ _ p'.ne'] at B
    have en : kindNumbers g = kindNumbers (timesLow (lowSum c g / lowSum c g') g') := by
      rw [kindNumbers_times, e]
    have hσ := h.slope_eq hg.2 (hg'.2.times hw) en A B
    have ev : W ({(k₀, 1, 1)} + g) = W ({(k₀, 1, 1)} + timesLow (lowSum c g / lowSum c g') g') := by
      rw [Multiset.singleton_add, Multiset.singleton_add, A.2.2 1 one_pos, B.2.2 1 one_pos, hσ]
    have ev' := (h.eq_add (allLow_one one_pos one_pos) hg (hg'.times hw) en).1 ev
    rw [h.times _ _ hw hg'] at ev'
    rw [ev']
    field_simp
  refine ⟨c, fun N => if hN : ∃ g, LowGroup k₀ g ∧ kindNumbers g = N then
    lowSum c hN.choose / W hN.choose else 1, h1, hc, fun N => ?_, fun g hg => ?_⟩
  · dsimp only
    split_ifs with hN
    · exact div_pos (lowSum_pos hc h1 hN.choose_spec.1) (h.pos _ hN.choose_spec.1)
    · exact one_pos
  · have hN : ∃ g', LowGroup k₀ g' ∧ kindNumbers g' = kindNumbers g := ⟨g, hg, rfl⟩
    dsimp only
    rw [dite_eq_left hN]
    obtain ⟨hg', e⟩ := hN.choose_spec
    have p := lowSum_pos hc h1 hg'
    have q := h.pos _ hg'
    have ev := key g _ hg hg' e.symm
    rw [eq_div_iff (div_pos p q).ne', mul_div_assoc', ev, mul_div_cancel_right₀ _ q.ne']

end LowRule

end Births

end SafeAgents
