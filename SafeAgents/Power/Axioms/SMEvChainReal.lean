import SafeAgents.Power.Axioms.SMEvChainPlay
import SafeAgents.Power.Axioms.SMFirstTEvFresh
import SafeAgents.Power.Axioms.SMFirstPOne

/-!
# The realisation per event on the SemiMarkov domain, with the fresh race products

Under the hypotheses of `SMFirstTheoremPOne` every list of a play is realised per event, with its
shifts by static components, when the race products are read at their fresh pairs of start
states (`SMEvRealisationFresh`, `SafeAgents/Power/Axioms/SMFirstTEvFresh.lean`): the theorem
`SMEvChain.smEvRealisationFresh`.

The witness is the chain of `SafeAgents/Power/Axioms/SMEvChainWorld.lean`. For the list
`qs ++ [(y, 1)]` with `n = qs.length`, the links have the durations of `qs`; at `x k` the goals of
the link `k` have a capability `c k` and the others 0 (`SMEvChain.capv_x`), so the power of the
human is `λ ld (N φ(c k))` (`SMIPC01.logForm_filled`) and the aggregate `κ λ ld (N φ(c k))`
(`SMIPC01.one_linear`). One `N` and the `c k` with `N φ(c k) = 2^(p k/(κ λ))` are chosen below
the capabilities that the durations allow (`SMEvChain.exists_params`). The race product with
`SMIPC01.stat j` has `j` copies of each goal (`SMEvChain.race_capv`), which adds `κ λ ld j`.
-/

namespace SafeAgents

namespace SMEvChain

open SMGadget

/-! ### The parameters -/

/-- **One number of goals and capabilities for prescribed values**: for `f` and `φ` continuous
and strictly increasing on `[0, 1]` with `f 0 = 0`, `f 1 = 1`, `φ 0 = 0`, a base `a ∈ (0, 1)`,
durations `d k ≥ 0` and values `Y k > 0`, there are `N ≥ 1`, capabilities `c k ∈ (0, 1]` and
delays `D k ≥ 0` with `N φ(c k) = Y k` and `f (c k) = a^(d k + D k)` for `k ≤ n`.

* `f`, `φ`: the two functions (implicit)
* `a`: the base (implicit)
* `hfc`, `hfm`, `hf0`, `hf1`: `f` is continuous and strictly increasing on `[0, 1]`, `f 0 = 0`,
  `f 1 = 1`
* `ha0`, `ha1`: `0 < a < 1`
* `hφc`, `hφm`, `hφ0`: `φ` is continuous and strictly increasing on `[0, 1]`, `φ 0 = 0`
* `n`: the last index
* `d`, `Y`: the durations and the values
* `hd`: `0 ≤ d k`
* `hY`: `0 < Y k`

The result is the existence of such `N`, `c` and `D`. -/
theorem exists_params {f φ : ℝ → ℝ} {a : ℝ} (hfc : ContinuousOn f (Set.Icc 0 1))
    (hfm : StrictMonoOn f (Set.Icc 0 1)) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hφc : ContinuousOn φ (Set.Icc 0 1)) (hφm : StrictMonoOn φ (Set.Icc 0 1))
    (hφ0 : φ 0 = 0) (n : ℕ) (d Y : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (hY : ∀ k, 0 < Y k) :
    ∃ (N : ℕ) (c D : ℕ → ℝ), 1 ≤ N ∧ (∀ k, 0 ≤ D k) ∧ ∀ k ≤ n, c k ∈ Set.Ioc (0 : ℝ) 1 ∧
      (N : ℝ) * φ (c k) = Y k ∧ f (c k) = a ^ (d k + D k) := by
  have h0S : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- the capabilities that the durations allow
  have hb : ∀ k, ∃ b : ℝ, 0 < b ∧ b ≤ 1 ∧ f b = a ^ d k := by
    intro k
    have hpos : 0 < a ^ d k := Real.rpow_pos_of_pos ha0 _
    obtain ⟨b, hbS, hfb⟩ := intermediate_value_Icc zero_le_one hfc
      (show a ^ d k ∈ Set.Icc (f 0) (f 1) from
        ⟨by rw [hf0]; exact hpos.le, by rw [hf1]; exact Real.rpow_le_one ha0.le ha1.le (hd k)⟩)
    refine ⟨b, ?_, hbS.2, hfb⟩
    rcases hbS.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hf0] at hfb
      exact absurd hfb hpos.ne
  choose b hb0 hb1 hfb using hb
  have hφb : ∀ k, 0 < φ (b k) := fun k => hφ0 ▸ hφm h0S ⟨(hb0 k).le, hb1 k⟩ (hb0 k)
  -- one number of goals
  set M := ∑ k ∈ Finset.range (n + 1), Y k / φ (b k) with hM
  have hle : ∀ k ≤ n, Y k / φ (b k) ≤ M := fun k hk =>
    Finset.single_le_sum (f := fun k => Y k / φ (b k))
      (fun i _ => (div_pos (hY i) (hφb i)).le) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hMpos : 0 < M := lt_of_lt_of_le (div_pos (hY 0) (hφb 0)) (hle 0 (Nat.zero_le _))
  have hN1 : 1 ≤ N := by
    by_contra h
    have : N = 0 := by omega
    rw [this, Nat.cast_zero] at hN
    linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlt : ∀ k ≤ n, Y k / N < φ (b k) := by
    intro k hk
    have h1 := (hle k hk).trans_lt hN
    rw [div_lt_iff₀ (hφb k)] at h1
    rw [div_lt_iff₀ hNpos]
    linarith
  -- the capabilities
  have hc : ∀ k, ∃ c : ℝ, k ≤ n → 0 < c ∧ c < b k ∧ φ c = Y k / N := by
    intro k
    by_cases hk : k ≤ n
    · have hYN : 0 < Y k / N := div_pos (hY k) hNpos
      obtain ⟨c, hcS, hφc'⟩ := intermediate_value_Icc (hb0 k).le
        (hφc.mono (Set.Icc_subset_Icc le_rfl (hb1 k)))
        (show Y k / N ∈ Set.Icc (φ 0) (φ (b k)) from ⟨by rw [hφ0]; exact hYN.le, (hlt k hk).le⟩)
      refine ⟨c, fun _ => ⟨?_, ?_, hφc'⟩⟩
      · rcases hcS.1.lt_or_eq with h | h
        · exact h
        · rw [← h, hφ0] at hφc'
          exact absurd hφc' hYN.ne
      · rcases hcS.2.lt_or_eq with h | h
        · exact h
        · rw [h] at hφc'
          exact absurd hφc' (hlt k hk).ne'
    · exact ⟨0, fun h => absurd h hk⟩
  choose c hc using hc
  have hcS : ∀ k ≤ n, c k ∈ Set.Icc (0 : ℝ) 1 := fun k hk =>
    ⟨(hc k hk).1.le, ((hc k hk).2.1.trans_le (hb1 k)).le⟩
  have hfcpos : ∀ k ≤ n, 0 < f (c k) := fun k hk => hf0 ▸ hfm h0S (hcS k hk) (hc k hk).1
  have hfclt : ∀ k ≤ n, f (c k) ≤ a ^ d k := fun k hk =>
    hfb k ▸ (hfm (hcS k hk) ⟨(hb0 k).le, hb1 k⟩ (hc k hk).2.1).le
  -- the delays
  refine ⟨N, c, fun k => if k ≤ n then Real.logb a (f (c k)) - d k else 0, hN1, fun k => ?_,
    fun k hk => ⟨⟨(hc k hk).1, (hcS k hk).2⟩, ?_, ?_⟩⟩
  · dsimp only
    split_ifs with hk
    · have h := (Real.logb_le_logb_of_base_lt_one ha0 ha1 (Real.rpow_pos_of_pos ha0 (d k))
        (hfcpos k hk)).2 (hfclt k hk)
      rw [Real.logb_rpow ha0 ha1.ne] at h
      linarith
    · exact le_rfl
  · rw [(hc k hk).2.2]
    field_simp
  · simp only [hk, ↓reduceIte, add_sub_cancel]
    exact (Real.rpow_logb ha0 ha1.ne (hfcpos k hk)).symm

/-! ### The capabilities and the powers at `x k` -/

section Values

variable {C : GACObject ℝ} {I : IPObject ℝ}

/-- **The capabilities at `x k`**: for a capability object with the form `SMGACForm` (here with
`f` and `a`), the goal `(k', i)` has at `x k` the capability `c` if `k' = k`, where
`f c = a^(E k)`, and 0 otherwise.

* `C`: the capability object (implicit)
* `f`: the function of the form
* `a`: the base of the form
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `hform`: the equation of the form
* `hmem`: `C` lies in `[0, 1]` at the start states of the admissible timed situations
* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`
* `k`: the index (implicit)
* `hk`: `k ≤ s.n`
* `c`: the capability (implicit)
* `hc`: `c ∈ [0, 1]`
* `hfc`: `f c = a^(s.E k)`
* `g`: the goal (implicit)
* `hg`: `g` is listed

The result is `(sit s N).capv C human g (x k) = if g.1 = k then c else 0`. -/
theorem capv_x (f : ℝ → ℝ) (a : ℝ) (hfm : StrictMonoOn f (Set.Icc 0 1)) (hf0 : f 0 = 0)
    (hform : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true →
      f (σ.capv C h g x) = (σ.hitTimeLaw h g x).expect fun o => match o with
        | some k => Real.rpow a k
        | none => 0)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {s : Spec} (hs : s.WF) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ s.n) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) (hfc : f c = a ^ s.E k) {g : ℕ × Fin N}
    (hg : g ∈ goalList s.n N) :
    (sit s N).capv C Mv.human g (St.x k) = if g.1 = k then c else 0 := by
  have hA := sit_adm hs hN
  have hgl : (sit s N).IsGoal Mv.human g := ⟨List.mem_singleton_self _, hg⟩
  have hx : (sit s N).start (St.x k) = true := by simp [chainStart, hk]
  have he := hform _ _ _ _ hA hgl hx
  rw [expect_hitTimeLaw_x s N g hk] at he
  have hcm := hmem _ _ _ _ hA hgl hx
  split_ifs with h1
  · simp only [h1, ↓reduceIte] at he
    exact hfm.injOn hcm hc (he.trans hfc.symm)
  · simp only [h1, ↓reduceIte] at he
    exact hfm.injOn hcm ⟨le_rfl, zero_le_one⟩ (he.trans hf0.symm)

/-- **The sum of a function vanishing at 0 over `N` copies of the profile `c` at `k`, 0
elsewhere**: `N φ(c)`.

* `φ`: the function
* `hφ0`: `φ 0 = 0`
* `n`, `N`, `k`: the last index, the number of copies and the index
* `hk`: `k ≤ n`
* `c`: the entry at `k`

The result is that sum equal to `N φ(c)`. -/
theorem sum_profile (φ : ℝ → ℝ) (hφ0 : φ 0 = 0) (n N k : ℕ) (hk : k ≤ n) (c : ℝ) :
    ((N • (((List.range (n + 1)).map fun i => if i = k then c else 0 : List ℝ) :
        Multiset ℝ)).map φ).sum = N * φ c := by
  rw [Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_coe, Multiset.sum_coe, List.map_map,
    nsmul_eq_mul]
  congr 1
  have e : ∀ i, (φ ∘ fun i => if i = k then c else 0) i = if i = k then φ c else 0 := by
    intro i
    simp only [Function.comp_apply]
    split_ifs <;> simp [hφ0]
  rw [List.map_congr_left fun i _ => e i, ← Multiset.sum_coe, ← Multiset.map_coe,
    Multiset.coe_range, ← Finset.range_val, ← Finset.sum_eq_multiset_sum,
    Finset.sum_ite_eq' (Finset.range (n + 1)) k]
  simp [Nat.lt_succ_of_le hk]

/-- **The profile at `x k` is filled.**

* `n`, `N`, `k`: the last index, the number of copies and the index
* `hN`: `0 < N`
* `hk`: `k ≤ n`
* `c`: the entry at `k`
* `hc`: `c ∈ (0, 1]`

The result is `Fill` of `N` copies of the profile `c` at `k`, 0 elsewhere. -/
theorem fill_profile {n N k : ℕ} (hN : 0 < N) (hk : k ≤ n) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    SMIPC01.Fill (N • (((List.range (n + 1)).map fun i => if i = k then c else 0 : List ℝ) :
      Multiset ℝ)) := by
  refine ⟨fun y hy => ?_, c, ?_, hc.1⟩
  · rw [Multiset.mem_nsmul_of_ne_zero hN.ne', Multiset.mem_coe, List.mem_map] at hy
    obtain ⟨i, -, rfl⟩ := hy
    split_ifs
    · exact ⟨hc.1.le, hc.2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · rw [Multiset.mem_nsmul_of_ne_zero hN.ne', Multiset.mem_coe, List.mem_map]
    exact ⟨k, List.mem_range.2 (Nat.lt_succ_of_le hk), by simp⟩

/-- **The profile at `x k` as `N` copies**: the capability `c` at the goals of the link `k` and 0
at the others, as a multiset over `goalList n N`.

* `n`, `N`, `k`: the last index, the number of goals of each link and the index
* `c`: the entry at `k`

The result is the multiset equal to `N` copies of the profile over the links. -/
theorem coe_profile (n N k : ℕ) (c : ℝ) :
    (((goalList n N).map fun g => if g.1 = k then c else 0 : List ℝ) : Multiset ℝ)
      = N • (((List.range (n + 1)).map fun i => if i = k then c else 0 : List ℝ) :
          Multiset ℝ) :=
  (SMIPC01.coe_map_product_fst (List.range (n + 1)) (List.finRange N)
    (fun i => if i = k then c else 0)).trans (by rw [List.length_finRange])

/-- **The power of the human at `x k`**: `λ ld (N φ(c))`, for a level I with the logarithmic form
on the filled profiles and the capabilities of `capv_x`.

* `C`, `I`: the capability object and the individual power object (implicit)
* `lam`, `φ`: the constant and the generator of the logarithmic form (implicit)
* `hφ0`: `φ 0 = 0`
* `hv`: the logarithmic form on the filled profiles
* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`
* `k`: the index (implicit)
* `hk`: `k ≤ s.n`
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`
* `hcap`: the capabilities at `x k`

The result is `(sit s N).ipv I human (x k) = λ ld (N φ(c))`. -/
theorem ipv_x {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hv : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → SMIPC01.Fill m →
      v = lam * Real.logb 2 (m.map φ).sum)
    {s : Spec} (hs : s.WF) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ s.n) {c : ℝ}
    (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hcap : ∀ g ∈ goalList s.n N,
      (sit s N).capv C Mv.human g (St.x k) = if g.1 = k then c else 0) :
    (sit s N).ipv I Mv.human (St.x k) = lam * Real.logb 2 (N * φ c) := by
  have hprof : (((goalList s.n N).map fun g => (sit s N).capv C Mv.human g (St.x k) : List ℝ) :
      Multiset ℝ) = N • (((List.range (s.n + 1)).map fun i => if i = k then c else 0 : List ℝ) :
        Multiset ℝ) := by
    rw [List.map_congr_left hcap]
    exact coe_profile s.n N k c
  have hR : SMIPAt C I (N • (((List.range (s.n + 1)).map fun i => if i = k then c else 0 :
      List ℝ) : Multiset ℝ)) ((sit s N).ipv I Mv.human (St.x k)) :=
    ⟨(sit s N).toSemiMarkovSit, Mv.human, St.x k, goalList s.n N, tgt, fun _ => 1,
      (sit_adm hs hN).1, List.mem_singleton_self _, rfl,
      List.nodup_range.product (List.nodup_finRange N), by simp [chainStart, hk], hprof, rfl⟩
  rw [hv _ _ hR (fill_profile hN hk hc), sum_profile φ hφ0 s.n N k hk c]

/-- **The power of the human at `(x k, (), fresh)` in the race product with `SMIPC01.stat j`**:
`λ ld (j N φ(c))`, the pairs of goals carrying the capabilities of the chain (`race_capv`).

* `C`, `I`: the capability object and the individual power object (implicit)
* `lam`, `φ`: the constant and the generator of the logarithmic form (implicit)
* `hφ0`: `φ 0 = 0`
* `hv`: the logarithmic form on the filled profiles
* `hF`: `C` has the form `SMGACForm`
* `hmem`: `C` lies in `[0, 1]` at the start states of the admissible timed situations
* `s`: the specification (implicit)
* `hs`: the laws of `s`
* `N`: the number of goals of each link (implicit)
* `hN`: `0 < N`
* `j`: the number of goals of the static situation (implicit)
* `hj`: `0 < j`
* `k`: the index (implicit)
* `hk`: `k ≤ s.n`
* `c`: the capability (implicit)
* `hc`: `c ∈ (0, 1]`
* `hcap`: the capabilities at `x k` in the chain

The result is the power in the product equal to `λ ld (j (N φ(c)))`. -/
theorem ipv_race_x {lam : ℝ} {φ : ℝ → ℝ} (hφ0 : φ 0 = 0)
    (hv : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → SMIPC01.Fill m →
      v = lam * Real.logb 2 (m.map φ).sum)
    (hF : SMGACForm C)
    (hmem : ∀ (σ : TimedSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm → σ.IsGoal h g →
      σ.start x = true → σ.capv C h g x ∈ Set.Icc (0 : ℝ) 1)
    {s : Spec} (hs : s.WF) {N : ℕ} (hN : 0 < N) {j : ℕ} (hj : 0 < j) {k : ℕ} (hk : k ≤ s.n)
    {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hcap : ∀ g ∈ goalList s.n N,
      (sit s N).capv C Mv.human g (St.x k) = if g.1 = k then c else 0) :
    (raceFresh s N j).ipv I Mv.human (St.x k, (), .fresh) = lam * Real.logb 2 (j * (N * φ c)) := by
  have hx : chainStart s.n (St.x k) = true := by simp [chainStart, hk]
  have hprof : (((goalList s.n N ×ˢ List.finRange j).map fun g =>
      (raceFresh s N j).capv C Mv.human g (St.x k, (), .fresh) : List ℝ) : Multiset ℝ)
      = (j * N) • (((List.range (s.n + 1)).map fun i => if i = k then c else 0 : List ℝ) :
          Multiset ℝ) := by
    have e : ∀ g ∈ goalList s.n N ×ˢ List.finRange j,
        (raceFresh s N j).capv C Mv.human g (St.x k, (), .fresh) = if g.1.1 = k then c else 0 :=
      fun g hg => (race_capv hF hmem hs hN hj (List.mem_product.1 hg).1 g.2 hx).trans
        (hcap g.1 (List.mem_product.1 hg).1)
    refine (congrArg (fun l : List ℝ => (l : Multiset ℝ)) (List.map_congr_left e)).trans ?_
    rw [mul_nsmul', ← coe_profile s.n N k c]
    exact (SMIPC01.coe_map_product_fst (goalList s.n N) (List.finRange j)
      (fun g => if g.1 = k then c else 0)).trans (by rw [List.length_finRange])
  have hR : SMIPAt C I ((j * N) • (((List.range (s.n + 1)).map fun i => if i = k then c else 0 :
      List ℝ) : Multiset ℝ)) ((raceFresh s N j).ipv I Mv.human (St.x k, (), .fresh)) :=
    ⟨(raceFresh s N j).toSemiMarkovSit, Mv.human, (St.x k, (), .fresh),
      goalList s.n N ×ˢ List.finRange j, _, _, (raceFresh_adm hs hN hj).1,
      List.mem_singleton_self _, race_goals s N j Mv.human,
      (List.nodup_range.product (List.nodup_finRange N)).product (List.nodup_finRange j),
      by simp [parFreshStart, ParPhase.isFresh, hx], hprof, rfl⟩
  rw [hv _ _ hR (fill_profile (Nat.mul_pos hj hN) hk hc),
    sum_profile φ hφ0 s.n (j * N) k hk c, Nat.cast_mul, mul_assoc]

end Values

/-! ### The realisation -/

/-- **The realisation per event with the fresh race products** [proved]: under Q1 for sequences
and for lotteries, Q3, the level C, (I1a) to (I4b), (I7-S), (P1a), (P2a) and (P8-S), the domain
realises every list of a play with its shifts by static components, the race products read at
their fresh pairs of start states. The coefficient is `c₀ = κ λ`, with `κ` of
`SMIPC01.one_linear` and `λ` of `SMIPC01.logForm_filled`.

* `C`, `I`, `P`: the capability object, the individual power object and the aggregate (implicit)
* `hQ1`, `hQL`, `hAO`: Q1 for sequences and for lotteries, Q3
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the end of the
  event
* `hI1`, `hI2`, `hI3`, `hI4`: (I1a), (I2a), (I3a) and (I4b)
* `hI7`: (I7-S)
* `hP1`, `hP2`: (P1a) and (P2a)
* `hP8`: (P8-S)

The result is `SMEvRealisationFresh P`. -/
theorem smEvRealisationFresh {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter)
    (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C) (h4 : AxiomC4tSMEnd C)
    (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I) (hI3 : AxiomI3aSM C I)
    (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I) (hP1 : AxiomP1aSM I P) (hP2 : AxiomP2aSM I P)
    (hP8 : AxiomP8SSM P) : SMEvRealisationFresh P := by
  have hF := smFirstTheoremGACEnd hQL hAO C h1 h2 h3 h4 h5
  have hmem := SMLeak.capv_mem_Icc_of_axioms h1 h2 h3 h4 h5
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hv⟩ :=
    SMIPC01.logForm_filled hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7
  obtain ⟨κ, hκ, hlin⟩ :=
    SMIPC01.one_linear hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8
  obtain ⟨f, a, hfc, hfm, hf0, hf1, ha0, ha1, hform⟩ := id hF
  refine ⟨κ * lam, mul_pos hκ hlam, fun ps j hps hj => ?_⟩
  obtain ⟨qs, y, rfl, hq⟩ := hps
  -- the values and the durations of the list
  set pv : ℕ → ℝ := fun i => if h : i < qs.length then qs[i].1 else y with hpv
  set dd : ℕ → ℝ := fun i => if h : i < qs.length then qs[i].2 else 0 with hdd
  have hdd0 : ∀ i, 0 ≤ dd i := by
    intro i
    simp only [hdd]
    split_ifs with h
    · exact hq _ (List.getElem_mem h)
    · exact le_rfl
  set d' : ℕ → ℝ := fun i => if i < qs.length then dd i else 0 with hd'
  obtain ⟨N, c, D, hN1, hD, hcs⟩ := exists_params hfc hfm hf0 hf1 ha0 ha1 hφc hφm hφ0
    qs.length d' (fun i => (2 : ℝ) ^ (pv i / (κ * lam)))
    (fun i => by simp only [hd']; split_ifs; exacts [hdd0 i, le_rfl])
    (fun i => Real.rpow_pos_of_pos two_pos _)
  set s : Spec := ⟨qs.length, dd, D⟩ with hsdef
  have hs : s.WF := ⟨hdd0, hD⟩
  have hN : 0 < N := hN1
  have hj0 : 0 < j := hj
  have hE : ∀ k, s.E k = d' k + D k := by
    intro k
    simp only [Spec.E, hd', hsdef]
    split_ifs <;> simp
  have hcap : ∀ k ≤ qs.length, ∀ g ∈ goalList s.n N,
      (sit s N).capv C Mv.human g (St.x k) = if g.1 = k then c k else 0 := fun k hk g hg =>
    capv_x f a hfm hf0 hform hmem hs hN hk ⟨(hcs k hk).1.1.le, (hcs k hk).1.2⟩
      (by rw [hE]; exact (hcs k hk).2.2) hg
  have hY : ∀ k ≤ qs.length, κ * (lam * Real.logb 2 (N * φ (c k))) = pv k := by
    intro k hk
    rw [(hcs k hk).2.1, Real.logb_rpow two_pos (by norm_num)]
    field_simp
  have hU₁ : (sit s N).Unit := fun _ _ _ => rfl
  have hU₂ : (SMIPC01.stat j).Unit := fun _ _ _ => rfl
  have hU₃ : (raceFresh s N j).Unit := fun _ _ _ => rfl
  -- the aggregates
  have hppv₁ : ∀ k ≤ qs.length, (sit s N).ppv P (St.x k) = pv k := by
    intro k hk
    rw [hlin ((sit s N).ipv I Mv.human (St.x k)) _
      ⟨(sit s N).toSemiMarkovSit, St.x k, (sit_adm hs hN).1, hU₁, List.cons_ne_nil _ _,
        show chainStart s.n (St.x k) = true by
          simp only [chainStart, decide_eq_true_eq]; exact hk, rfl, rfl⟩,
      ipv_x hφ0 hv hs hN hk (hcs k hk).1 (hcap k hk), hY k hk]
  have hppv₂ : ∀ k ≤ qs.length, (raceFresh s N j).ppv P (St.x k, (), .fresh)
      = pv k + κ * lam * Real.logb 2 j := by
    intro k hk
    have hφc0 : 0 < φ (c k) := hφ0 ▸ hφm ⟨le_rfl, zero_le_one⟩
      ⟨(hcs k hk).1.1.le, (hcs k hk).1.2⟩ (hcs k hk).1.1
    rw [hlin ((raceFresh s N j).ipv I Mv.human (St.x k, (), .fresh)) _
      ⟨(raceFresh s N j).toSemiMarkovSit, (St.x k, (), .fresh),
      (raceFresh_adm hs hN hj0).1, hU₃, List.cons_ne_nil _ _,
      show (chainStart s.n (St.x k) && true && ParPhase.isFresh .fresh) = true by
        simp only [chainStart, ParPhase.isFresh, Bool.and_true, decide_eq_true_eq]; exact hk,
      rfl, rfl⟩,
      ipv_race_x hφ0 hv hF hmem hs hN hj0 hk (hcs k hk).1 (hcap k hk),
      Real.logb_mul (by exact_mod_cast hj0.ne') (by positivity), ← hY k hk]
    ring
  have hstat : (SMIPC01.stat j).ppv P () = κ * lam * Real.logb 2 j := by
    have hR : SMIPAt C I (Multiset.replicate j 1) ((SMIPC01.stat j).ipv I Mv.human ()) := by
      refine ⟨_, Mv.human, (), List.finRange j, fun _ _ => true, fun _ => 1,
        (SMIPC01.stat_adm hj0).1, List.mem_singleton_self _, rfl, List.nodup_finRange _, rfl, ?_,
        rfl⟩
      rw [List.map_congr_left fun i _ => SMIPC01.stat_capv hF hmem hj0 i]
      simp only [List.map_const', List.length_finRange]
      rfl
    rw [hlin ((SMIPC01.stat j).ipv I Mv.human ()) _
      ⟨(SMIPC01.stat j).toSemiMarkovSit, (), (SMIPC01.stat_adm hj0).1, hU₂, List.cons_ne_nil _ _,
        rfl, rfl, rfl⟩, hv _ _ hR (SMIPC01.fill_replicate hj one_pos le_rfl),
      Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, hφ1, mul_one]
    ring
  -- the realisation
  refine ⟨sit s N, SMIPC01.stat j, id, id, Mv.human, St.x 0, (), raceHist s N j,
    race_staticPair hs hN hj0, hU₁, hU₂, rfl, race_weakCoverage_playStarts hs hN hj0,
    race_isPlay s N j, ?_, ?_, ?_⟩
  · rw [parHist₁_raceHist]
    refine ⟨sit_adm hs hN, hU₁, List.cons_ne_nil _ _, isPlay_chainHist s N, ?_⟩
    rw [startSeq_chainHist, eventPairs_map]
    refine (eventPairs_range' _ (fun i => s.T i) qs y (fun i hi => ?_) (fun i hi => ?_) ?_
      qs.length 0 (Nat.zero_add _)).trans (by rw [List.drop_zero])
    · simp only [Function.comp_apply]
      rw [hppv₁ i hi.le]
      simp [hpv, hi]
    · rw [Spec.T_succ]
      simp [hsdef, hdd, hi]
    · simp only [Function.comp_apply]
      rw [hppv₁ _ le_rfl]
      simp [hpv]
  · refine ⟨SMIPC01.stat_adm hj0, hU₂, List.cons_ne_nil _ _, ⟨rfl, trivial, rfl⟩, ?_⟩
    show [((SMIPC01.stat j).ppv P (), (1 : ℝ))] = _
    rw [hstat]
  · refine ⟨raceFresh_adm hs hN hj0, hU₃, List.cons_ne_nil _ _, raceFresh_isPlay s N j, ?_⟩
    rw [show (raceFresh s N j).W.startSeq (St.x 0, (), .fresh) (raceHist s N j) = _ from
      race_startSeq s N j, List.map_map, List.map_append]
    refine (eventPairs_map _ _ _ _).trans ?_
    have hlen : (qs.map fun p => (p.1 + κ * lam * Real.logb 2 j, p.2)).length = qs.length :=
      List.length_map _
    refine (eventPairs_range' _ _ _ (y + κ * lam * Real.logb 2 j)
      (fun i hi => ?_) (fun i hi => ?_) ?_ qs.length 0 (by rw [hlen, Nat.zero_add])).trans ?_
    · rw [hlen] at hi
      show (raceFresh s N j).ppv P (St.x i, (), .fresh) = _
      rw [hppv₂ i hi.le, List.getElem_map]
      simp [hpv, hi]
    · rw [hlen] at hi
      show max (s.T (i + 1)) 0 - max (s.T i) 0 = _
      rw [max_eq_left (Spec.T_nonneg hs _), max_eq_left (Spec.T_nonneg hs _), Spec.T_succ]
      simp [hsdef, hdd, hi]
    · show (raceFresh s N j).ppv P (St.x _, (), .fresh) = _
      rw [hlen, hppv₂ _ le_rfl]
      simp [hpv]
    · simp

end SMEvChain

end SafeAgents
