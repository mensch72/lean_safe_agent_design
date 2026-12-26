import SafeAgents.Power.Axioms.FirstPRound
import SafeAgents.Axiomatics.Translation

/-!
# The first theorem of the level P on the Round domain, sum form: X6, sufficiency

Step X6 of `notes/phase-a-ptl-findings.md`, Section 7 (the note's Section 6.2, many humans, the
sum form first, ruling 111): the sufficiency of the candidate `FirstTheoremPRoundSum`, moved here
from the trial (`Trial/Power/Axioms/FirstPRound.lean`) with its statement unchanged and proved
(`firstTheoremPRoundSum`). Its necessity and the independence of its axioms are in
`SafeAgents/Power/Axioms/FirstPRound.lean`.

* **The analytic steps**, on a function `Φ` of the non-empty multisets of `[0, ∞)` (the realised
  profiles): `pRound_sumRep` (step (3): Q1 and U5 at a size `N ≥ 3`, one generator `h`),
  `pRound_diag` (the aggregate on the diagonal is affine, by the shift lemma X1), `pRound_gen`
  (step (5): U4 and the translation step X2, `h` affine or exponential), `pRound_formN` (steps
  (4) and (6): (P4a) excludes an unbounded `h`; the form at the size `N`), `pRound_descent` (the
  form passes to smaller sizes, by (P4a)) and `pRound_logSum` (step (7): all sizes, one `κ'` and
  one `ξ`); the helpers `pRound_exists_point`, `pRound_map_update`, `pRound_forall₂_ofFn` and
  `pRound_forall₂_replicate`.
* **The aggregate as a function of the profile** `pRoundF` (`Φ`), with `pRoundF_ppAt`,
  `pRoundF_eq` ((P1a)) and `pRound_ppAt_ne`; on the realised profiles, (P5-SC) gives
  `pRoundF_shift` (a shift `λ ld k` of all entries changes `Φ` by an amount that depends on the
  size and on `k` only) and (P4a) with the bystander of X4 gives `pRoundF_lim`; the helpers
  `pRound_point` and `pRound_ipProfile`.
* **The claim** `FirstTheoremPRoundSum` and its proof `firstTheoremPRoundSum`.

**Status**: every result is proved in Lean, with the standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`), under the named hypotheses Q1 and Q3, taken as arguments.

**Departures from the note's proof** (Section 6.2, steps (3) to (7)). Q1 is applied at each size
`N ≥ 3` on its own, and the form is found at each size before the sizes are linked. (P5-SC) is
used as it is stated, cardinally: equal aggregates stay equal under the shifts (step (5)), and
the aggregate is affine on the diagonal (`pRound_diag`), which gives the outer function at the
size `N` directly (`β − κ' ld S`, from the diagonal point with the same sum `S`). The bound of
step (4) is read on the profiles `{z, 0, …, 0}`: (P4a) keeps their aggregate below that of
`{0, …, 0}` plus 1, while an unbounded generator would make it grow as on the diagonal. The sizes
are linked downwards by (P4a) (`pRound_descent`), not by the uniqueness of additive
representations (U4 serves within one size only); `FirstTheoremPOne` gives `β = 0` and
`κ' ξ = κ`, and the value at `{0, 0}` makes `κ'` and `ξ` the same at every size.
-/

namespace SafeAgents

open Set

/-! ### The analytic steps -/

section Analytic

variable {Φ : Multiset ℝ → ℝ}

/-- every multiset of size `n` is the multiset of the entries of a point of `ℝⁿ`.

* `n`: the size (implicit)
* `m`: the multiset (implicit)
* `hm`: `m` has `n` elements

The result is a point `p : Fin n → ℝ` with `Finset.univ.val.map p = m`. -/
theorem pRound_exists_point {n : ℕ} {m : Multiset ℝ} (hm : Multiset.card m = n) :
    ∃ p : Fin n → ℝ, Finset.univ.val.map p = m := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hl : l.length = n := hm
  subst hl
  exact ⟨fun i => l[i.val], by rw [Fin.univ_val_map, List.ofFn_getElem]; rfl⟩

/-- the entries of a point with the entry `i` changed to `a`: `a` and the other entries of `p`.

* `n`: the number of entries (implicit)
* `p`: the point
* `i`: the entry changed
* `a`: its new value

The result is `Finset.univ.val.map (update p i a) = a ::ₘ (Finset.univ.erase i).val.map p`. -/
theorem pRound_map_update {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    Finset.univ.val.map (Function.update p i a) = a ::ₘ (Finset.univ.erase i).val.map p := by
  rw [← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons, Function.update_self,
    ← Finset.erase_val]
  congr 1
  exact Multiset.map_congr rfl fun j hj =>
    Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_def.2 hj)) _ _

/-- two lists of the same length, `List.ofFn p` and `List.ofFn q`, are related entry by entry by
`R` if `R (p i) (q i)` for every `i`.

* `R`: the relation
* `n`: the length (implicit)
* `p`: the first point
* `q`: the second point
* `h`: `R (p i) (q i)` for every `i`

The result is `List.Forall₂ R (List.ofFn p) (List.ofFn q)`. -/
theorem pRound_forall₂_ofFn (R : ℝ → ℝ → Prop) {n : ℕ} (p q : Fin n → ℝ)
    (h : ∀ i, R (p i) (q i)) : List.Forall₂ R (List.ofFn p) (List.ofFn q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ fun i => h i.succ)

/-- **Step (3) of the sum form: Q1 on `[0, ∞)ᴺ`** (`notes/phase-a-ptl-findings.md`, Section 6.2):
for a size `N ≥ 3`, the map `p ↦ Φ {p₁, …, p_N}` is continuous ((P2a)), strictly increasing in
each entry ((P2a)) and independent in each entry ((P3a)) on `[0, ∞)ᴺ`; Q1 gives a sum form, and as
the map is symmetric, U5 (`sumForm_common_generator`) gives one generator `h` with `h 0 = 0`. The
outer function is strictly increasing, so the order of two profiles of size `N` is that of their
sums of `h`.

* `Φ`: the aggregate as a function of the profile, read on the non-empty profiles in
  `[0, ∞)` (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hmono`: `Φ` is strictly increasing in one entry of a profile in `[0, ∞)`, the others kept
  ((P2a))
* `hcont`: `Φ` is continuous at every non-empty profile in `[0, ∞)`, in the sense of
  `NearProfile` ((P2a))
* `hind`: the order of two profiles of one size with a common entry does not depend on that
  entry ((P3a))
* `N`: the size (implicit)
* `hN`: `3 ≤ N`

The result is the existence of `h`, continuous and strictly increasing on `[0, ∞)` with `h 0 = 0`,
such that `Φ m < Φ m' ↔ ∑_{x ∈ m} h x < ∑_{x ∈ m'} h x` for all profiles `m`, `m'` of size `N`
in `[0, ∞)`. -/
theorem pRound_sumRep (hQ1 : QuasiArithRepSeq)
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    (hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (∀ x ∈ r₁, 0 ≤ x) → (∀ x ∈ r₂, 0 ≤ x) → 0 ≤ z → 0 ≤ z' →
      (Φ (z ::ₘ r₁) < Φ (z ::ₘ r₂) ↔ Φ (z' ::ₘ r₁) < Φ (z' ::ₘ r₂)))
    {N : ℕ} (hN : 3 ≤ N) :
    ∃ h : ℝ → ℝ, ContinuousOn h (Ici 0) ∧ StrictMonoOn h (Ici 0) ∧ h 0 = 0 ∧
      ∀ m m' : Multiset ℝ, Multiset.card m = N → Multiset.card m' = N → (∀ x ∈ m, 0 ≤ x) →
        (∀ x ∈ m', 0 ≤ x) → (Φ m < Φ m' ↔ (m.map h).sum < (m'.map h).sum) := by
  set S : Set ℝ := Ici 0 with hS
  have h0S : (0 : ℝ) ∈ S := mem_Ici.2 le_rfl
  have hpos : ∀ p : Fin N → ℝ, (∀ i, p i ∈ S) → ∀ x ∈ Finset.univ.val.map p, 0 ≤ x := by
    intro p hp x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact hp i
  have hne : ∀ p : Fin N → ℝ, Finset.univ.val.map p ≠ 0 := by
    intro p h0
    have := congrArg Multiset.card h0
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Multiset.card_zero] at this
    omega
  have hrest : ∀ (p : Fin N → ℝ) (i : Fin N), (∀ j, p j ∈ S) →
      ∀ x ∈ (Finset.univ.erase i).val.map p, 0 ≤ x := by
    intro p i hp x hx
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    exact hp j
  set ΦN : (Fin N → ℝ) → ℝ := fun p => Φ (Finset.univ.val.map p) with hΦN
  -- continuity
  have hcontN : ContinuousOn ΦN {p | ∀ i, p i ∈ S} := by
    refine Metric.continuousOn_iff.2 fun p hp ε hε => ?_
    obtain ⟨δ, hδ, H⟩ := hcont _ (hne p) (hpos p hp) ε hε
    refine ⟨δ, hδ, fun q hq hqp => ?_⟩
    rw [Real.dist_eq]
    refine H _ (hne q) (hpos q hq) ⟨List.ofFn p, List.ofFn q, ?_, ?_, ?_⟩
    · rw [Fin.univ_val_map]
    · rw [Fin.univ_val_map]
    · refine pRound_forall₂_ofFn _ p q fun i => ?_
      have := (dist_pi_lt_iff hδ).1 hqp i
      rwa [Real.dist_eq, abs_sub_comm] at this
  -- strictly increasing in each entry
  have hmonoN : ∀ (i : Fin N) (x : Fin N → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → a ∈ S → b ∈ S →
      a < b → ΦN (Function.update x i a) < ΦN (Function.update x i b) := by
    intro i x a b hx ha _ hab
    simp only [ΦN, pRound_map_update]
    exact hmono _ a b (hrest x i hx) ha hab
  -- independent in each entry
  have hindN : ∀ (i : Fin N) (x y : Fin N → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → (∀ j, y j ∈ S) →
      a ∈ S → b ∈ S →
      (ΦN (Function.update x i a) < ΦN (Function.update y i a) ↔
        ΦN (Function.update x i b) < ΦN (Function.update y i b)) := by
    intro i x y a b hx hy ha hb
    simp only [ΦN, pRound_map_update]
    exact hind _ _ a b (by simp) (hrest x i hx) (hrest y i hy) ha hb
  obtain ⟨f, F, hf, hFc, hFm, hrep⟩ := hQ1 N hN S ordConnected_Ici ΦN hcontN hmonoN hindN
  -- symmetric
  have hsymm : ∀ x : Fin N → ℝ, (∀ i, x i ∈ S) → ∀ σ : Equiv.Perm (Fin N),
      F (∑ i, f i (x (σ i))) = F (∑ i, f i (x i)) := by
    intro x hx σ
    have e₁ := hrep x hx
    have e₂ := hrep (fun i => x (σ i)) fun i => hx _
    rw [← e₁, ← e₂]
    simp only [ΦN]
    rw [show (fun i => x (σ i)) = x ∘ σ from rfl, ← Multiset.map_map,
      Multiset.map_univ_val_equiv]
  obtain ⟨h, G, hhc, hhm, hh0, -, hGm, hrep₂⟩ :=
    sumForm_common_generator (by omega) h0S hf hFc hFm hsymm
  refine ⟨h, hhc, hhm, hh0, fun m m' hm hm' hpm hpm' => ?_⟩
  obtain ⟨p, rfl⟩ := pRound_exists_point hm
  obtain ⟨q, rfl⟩ := pRound_exists_point hm'
  have hp : ∀ i, p i ∈ S := fun i => hpm _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have hq : ∀ i, q i ∈ S := fun i => hpm' _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have hsum : ∀ r : Fin N → ℝ, ((Finset.univ.val.map r).map h).sum = ∑ i, h (r i) := by
    intro r; rw [Multiset.map_map]; rfl
  rw [hsum, hsum]
  change ΦN p < ΦN q ↔ _
  rw [hrep p hp, hrep q hq, hrep₂ p hp, hrep₂ q hq]
  exact hGm.lt_iff_lt ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩

/-- two lists of `N` equal entries are related entry by entry by `R` if `R a b`.

* `R`: the relation
* `N`: the length
* `a`: the entry of the first list (implicit)
* `b`: the entry of the second list (implicit)
* `h`: `R a b`

The result is `List.Forall₂ R (List.replicate N a) (List.replicate N b)`. -/
theorem pRound_forall₂_replicate (R : ℝ → ℝ → Prop) (N : ℕ) {a b : ℝ} (h : R a b) :
    List.Forall₂ R (List.replicate N a) (List.replicate N b) := by
  induction N with
  | zero => simp
  | succ N ih => exact List.Forall₂.cons h ih

/-- **The aggregate on the diagonal is affine**: `u ↦ Φ (N × {u}) − Φ (N × {0})` is continuous
on `[0, ∞)` ((P2a)) and additive under the shifts `λ ld k` ((P5-SC), comparing `N × {u}` with
`N × {0}`), so the shift lemma (`shift_linear`, X1) makes it linear.

* `Φ`: the aggregate as a function of the profile, read on the non-empty profiles in
  `[0, ∞)` (implicit)
* `hcont`: `Φ` is continuous at every non-empty profile in `[0, ∞)`, in the sense of
  `NearProfile` ((P2a))
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `hshift`: the shift of every entry by `λ ld k` changes `Φ` by an amount that depends only on
  the size of the profile and on `k` ((P5-SC))
* `N`: the size (implicit)
* `hN`: `0 < N`

The result is the existence of `α` with `Φ (N × {u}) = Φ (N × {0}) + α u` for every `u ≥ 0`. -/
theorem pRound_diag (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' →
        |Φ m' - Φ m| < ε)
    {lam : ℝ} (hlam : 0 < lam)
    (hshift : ∀ (m m' : Multiset ℝ) (k : ℕ), m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) →
      Multiset.card m = Multiset.card m' → 1 ≤ k →
      Φ (m.map (· + lam * Real.logb 2 k)) - Φ m = Φ (m'.map (· + lam * Real.logb 2 k)) - Φ m')
    {N : ℕ} (hN : 0 < N) :
    ∃ α : ℝ, ∀ u, 0 ≤ u →
      Φ (Multiset.replicate N u) = Φ (Multiset.replicate N 0) + α * u := by
  have hne : ∀ u : ℝ, Multiset.replicate N u ≠ 0 := fun u h0 => by
    have := congrArg Multiset.card h0
    simp only [Multiset.card_replicate, Multiset.card_zero] at this
    omega
  have hpos : ∀ u : ℝ, 0 ≤ u → ∀ x ∈ Multiset.replicate N u, 0 ≤ x := fun u hu x hx => by
    rw [Multiset.eq_of_mem_replicate hx]; exact hu
  set F : ℝ → ℝ := fun u => Φ (Multiset.replicate N u) - Φ (Multiset.replicate N 0) with hF
  have hFc : ContinuousOn F (Ici 0) := by
    refine Metric.continuousOn_iff.2 fun u hu ε hε => ?_
    obtain ⟨δ, hδ, H⟩ := hcont _ (hne u) (hpos u hu) ε hε
    refine ⟨δ, hδ, fun v hv hvu => ?_⟩
    rw [Real.dist_eq] at hvu ⊢
    have := H _ (hne v) (hpos v hv) ⟨List.replicate N u, List.replicate N v, rfl, rfl,
      pRound_forall₂_replicate _ N (show |u - v| < δ by rwa [abs_sub_comm])⟩
    simp only [hF]
    rwa [show Φ (Multiset.replicate N v) - Φ (Multiset.replicate N 0) -
      (Φ (Multiset.replicate N u) - Φ (Multiset.replicate N 0))
      = Φ (Multiset.replicate N v) - Φ (Multiset.replicate N u) by ring]
  have hFs : ∀ x, 0 ≤ x → ∀ k : ℕ, 1 ≤ k →
      F (x + lam * Real.logb 2 k) = F x + F (lam * Real.logb 2 k) := by
    intro x hx k hk
    have e := hshift (Multiset.replicate N x) (Multiset.replicate N 0) k (hne x) (hpos x hx)
      (hpos 0 le_rfl) (by simp) hk
    simp only [Multiset.map_replicate, zero_add] at e
    simp only [hF]
    linarith
  obtain ⟨α, hα⟩ := shift_linear hFc hlam hFs
  exact ⟨α, fun u hu => by have := hα u hu; simp only [hF] at this; linarith⟩

/-- **Step (5) of the sum form: the generator is affine or exponential**
(`notes/phase-a-ptl-findings.md`, Section 6.2): if the order of the profiles of size `N ≥ 2` is
that of the sums of `h`, and the shifts `λ ld k` of all entries keep equal aggregates equal, then
Jensen pairs of `h` (`{x, y, 0, …}` against `{z, z, 0, …}`) are Jensen pairs of
`h (· + λ ld k) − h (λ ld k)`; U4 (`jensen_pairs_unique`, on every `[0, γ₀]`) gives
`h (x + λ ld k) = A h x + h (λ ld k)`, and the translation step (`translation_affine_or_exp_of_ld`,
X2) makes `h` affine or exponential.

* `Φ`: the aggregate as a function of the profile, read on the non-empty profiles in
  `[0, ∞)` (implicit)
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `N`: the size (implicit)
* `hN`: `2 ≤ N`
* `h`: the generator (implicit)
* `hhc`: `h` is continuous on `[0, ∞)`
* `hhm`: `h` is strictly increasing on `[0, ∞)`
* `hh0`: `h 0 = 0`
* `hrep`: `Φ m < Φ m' ↔ ∑_{m} h < ∑_{m'} h` for profiles of size `N` in `[0, ∞)`
* `hshiftEq`: profiles of size `N` in `[0, ∞)` with the same aggregate keep the same aggregate when
  every entry is shifted by `λ ld k`, `k ≥ 1`

The result is the disjunction: `h y = a y + b` with `a > 0` on `[0, ∞)`, or
`h y = a e^(r y) + b` with `a r > 0` on `[0, ∞)`. -/
theorem pRound_gen {lam : ℝ} (hlam : 0 < lam) {N : ℕ} (hN : 2 ≤ N) {h : ℝ → ℝ}
    (hhc : ContinuousOn h (Ici 0)) (hhm : StrictMonoOn h (Ici 0)) (hh0 : h 0 = 0)
    (hrep : ∀ m m' : Multiset ℝ, Multiset.card m = N → Multiset.card m' = N →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → (Φ m < Φ m' ↔ (m.map h).sum < (m'.map h).sum))
    (hshiftEq : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = N → Multiset.card m' = N →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → 1 ≤ k → Φ m = Φ m' →
      Φ (m.map (· + lam * Real.logb 2 k)) = Φ (m'.map (· + lam * Real.logb 2 k))) :
    (∃ a b : ℝ, 0 < a ∧ ∀ y, 0 ≤ y → h y = a * y + b) ∨
      ∃ a r b : ℝ, 0 < a * r ∧ ∀ y, 0 ≤ y → h y = a * Real.exp (r * y) + b := by
  -- equal sums give equal aggregates and back
  have heq : ∀ m m' : Multiset ℝ, Multiset.card m = N → Multiset.card m' = N →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → (Φ m = Φ m' ↔ (m.map h).sum = (m'.map h).sum) := by
    intro m m' hm hm' hp hp'
    have h₁ := hrep m m' hm hm' hp hp'
    have h₂ := hrep m' m hm' hm hp' hp
    constructor
    · intro e
      rcases lt_trichotomy (m.map h).sum (m'.map h).sum with hl | hl | hl
      · exact absurd (h₁.2 hl) (by rw [e]; exact lt_irrefl _)
      · exact hl
      · exact absurd (h₂.2 hl) (by rw [e]; exact lt_irrefl _)
    · intro e
      rcases lt_trichotomy (Φ m) (Φ m') with hl | hl | hl
      · exact absurd (h₁.1 hl) (by rw [e]; exact lt_irrefl _)
      · exact hl
      · exact absurd (h₂.1 hl) (by rw [e]; exact lt_irrefl _)
  have hh1 : 0 < h 1 := hh0 ▸ hhm (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  refine translation_affine_or_exp_of_ld hhc hhm hlam fun k hk => ?_
  set c : ℝ := lam * Real.logb 2 k with hc
  have hc0 : 0 ≤ c := mul_nonneg hlam.le (Real.logb_nonneg one_lt_two (by exact_mod_cast hk))
  -- Jensen pairs of `h` are Jensen pairs of `g = h (· + c) − h c`
  have hpair : ∀ γ₀ : ℝ, ∀ x ∈ Icc 0 γ₀, ∀ y ∈ Icc 0 γ₀, ∀ z ∈ Icc 0 γ₀, h x + h y = 2 * h z →
      (h (x + c) - h c) + (h (y + c) - h c) = 2 * (h (z + c) - h c) := by
    intro γ₀ x hx y hy z hz hxyz
    have hp : ∀ w ∈ x ::ₘ y ::ₘ Multiset.replicate (N - 2) 0, 0 ≤ w := by
      intro w hw
      rcases Multiset.mem_cons.1 hw with rfl | hw
      · exact hx.1
      rcases Multiset.mem_cons.1 hw with rfl | hw
      · exact hy.1
      rw [Multiset.eq_of_mem_replicate hw]
    have hq : ∀ w ∈ z ::ₘ z ::ₘ Multiset.replicate (N - 2) 0, 0 ≤ w := by
      intro w hw
      rcases Multiset.mem_cons.1 hw with rfl | hw
      · exact hz.1
      rcases Multiset.mem_cons.1 hw with rfl | hw
      · exact hz.1
      rw [Multiset.eq_of_mem_replicate hw]
    have hcp : Multiset.card (x ::ₘ y ::ₘ Multiset.replicate (N - 2) (0 : ℝ)) = N := by
      simp; omega
    have hcq : Multiset.card (z ::ₘ z ::ₘ Multiset.replicate (N - 2) (0 : ℝ)) = N := by
      simp; omega
    have e₀ := (heq _ _ hcp hcq hp hq).2 (by
      simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons,
        Multiset.sum_replicate, hh0, smul_zero]
      linarith)
    have e₁ := (heq _ _ (by simpa using hcp) (by simpa using hcq)
      (fun w hw => by
        obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hw
        exact add_nonneg (hp v hv) hc0)
      (fun w hw => by
        obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.1 hw
        exact add_nonneg (hq v hv) hc0)).1 (hshiftEq _ _ k hcp hcq hp hq hk e₀)
    simp only [Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons,
      Multiset.sum_replicate, zero_add, nsmul_eq_mul] at e₁
    linarith
  have hgc : ∀ γ₀ : ℝ, ContinuousOn (fun x => h (x + c) - h c) (Icc 0 γ₀) := fun γ₀ =>
    (hhc.comp (continuousOn_id.add continuousOn_const) fun x (hx : x ∈ Icc 0 γ₀) =>
      mem_Ici.2 (add_nonneg hx.1 hc0)).sub continuousOn_const
  have hjp : ∀ γ₀ : ℝ, ∃ a : ℝ, ∀ x ∈ Icc 0 γ₀, h (x + c) - h c = a * h x := fun γ₀ =>
    jensen_pairs_unique (hhc.mono Icc_subset_Ici_self) (hhm.mono Icc_subset_Ici_self) hh0
      (hgc γ₀) (by simp) (hpair γ₀)
  obtain ⟨a₁, ha₁⟩ := hjp 1
  refine ⟨a₁, h c, fun x hx => ?_⟩
  obtain ⟨a', ha'⟩ := hjp (max x 1)
  have e1 := ha' 1 ⟨zero_le_one, le_max_right _ _⟩
  rw [ha₁ 1 ⟨zero_le_one, le_rfl⟩] at e1
  have haa : a' = a₁ := (mul_right_cancel₀ hh1.ne' e1).symm
  have := ha' x ⟨hx, le_max_left _ _⟩
  rw [haa] at this
  linarith

/-- **The log-sum form at one size `N ≥ 3`** (`notes/phase-a-ptl-findings.md`, Section 6.2, steps
(3) to (6)): Q1 gives the generator `h` (`pRound_sumRep`), (P5-SC) makes it affine or exponential
(`pRound_gen`) and the aggregate affine on the diagonal (`pRound_diag`, `α > 0`); (P4a) bounds
`Φ {z, 0, …, 0}` above by `Φ {0, …, 0} + 1` (`N − 1` zeros), against an unbounded `h` (affine,
or exponential with `a, r > 0`), so `h y = c (1 − 2^(−ξ y))`, `c, ξ > 0`; every profile of size
`N` has the aggregate of the diagonal point with the same sum `S = ∑ 2^(−ξ x)`.

* `Φ`: the aggregate as a function of the profile, read on the non-empty profiles in
  `[0, ∞)` (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hmono`: `Φ` is strictly increasing in one entry of a profile in `[0, ∞)`, the others kept
  ((P2a))
* `hcont`: `Φ` is continuous at every non-empty profile in `[0, ∞)`, in the sense of
  `NearProfile` ((P2a))
* `hind`: the order of two profiles of one size with a common entry does not depend on that
  entry ((P3a))
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `hshift`: the shift of every entry by `λ ld k` changes `Φ` by an amount that depends only on
  the size of the profile and on `k` ((P5-SC))
* `hlim`: an added entry `λ ld k` changes `Φ` by less than any `ε > 0` once `λ ld k` is large
  ((P4a))
* `N`: the size (implicit)
* `hN`: `3 ≤ N`

The result is the existence of `β`, `κ' > 0` and `ξ > 0` with
`Φ m = β − κ' ld ∑_{x ∈ m} 2^(−ξ x)` for every profile `m` of size `N` in `[0, ∞)`. -/
theorem pRound_formN (hQ1 : QuasiArithRepSeq)
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    (hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (∀ x ∈ r₁, 0 ≤ x) → (∀ x ∈ r₂, 0 ≤ x) → 0 ≤ z → 0 ≤ z' →
      (Φ (z ::ₘ r₁) < Φ (z ::ₘ r₂) ↔ Φ (z' ::ₘ r₁) < Φ (z' ::ₘ r₂)))
    {lam : ℝ} (hlam : 0 < lam)
    (hshift : ∀ (m m' : Multiset ℝ) (k : ℕ), m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) →
      Multiset.card m = Multiset.card m' → 1 ≤ k →
      Φ (m.map (· + lam * Real.logb 2 k)) - Φ m = Φ (m'.map (· + lam * Real.logb 2 k)) - Φ m')
    (hlim : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
      ∀ k : ℕ, 0 < k → B < lam * Real.logb 2 k → |Φ ((lam * Real.logb 2 k) ::ₘ m) - Φ m| < ε)
    {N : ℕ} (hN : 3 ≤ N) :
    ∃ β κ' ξ : ℝ, 0 < κ' ∧ 0 < ξ ∧ ∀ m : Multiset ℝ, Multiset.card m = N →
      (∀ x ∈ m, 0 ≤ x) → Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  obtain ⟨h, hhc, hhm, hh0, hrep⟩ := pRound_sumRep hQ1 hmono hcont hind hN
  obtain ⟨α, hα⟩ := pRound_diag hcont hlam hshift (by omega : 0 < N)
  have hrpos : ∀ u : ℝ, 0 ≤ u → ∀ (j : ℕ), ∀ x ∈ Multiset.replicate j u, 0 ≤ x :=
    fun u hu j x hx => by rw [Multiset.eq_of_mem_replicate hx]; exact hu
  have hh1 : 0 < h 1 := hh0 ▸ hhm (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_lt_one
  -- `α > 0`
  have hα0 : 0 < α := by
    have := (hrep (Multiset.replicate N 0) (Multiset.replicate N 1) (by simp) (by simp)
      (hrpos 0 le_rfl N) (hrpos 1 zero_le_one N)).2 (by
        simp only [Multiset.map_replicate, Multiset.sum_replicate, hh0, smul_zero,
          nsmul_eq_mul]
        exact mul_pos (by exact_mod_cast (show 0 < N by omega)) hh1)
    rw [hα 1 zero_le_one] at this
    linarith
  have hshiftEq : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = N → Multiset.card m' = N →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → 1 ≤ k → Φ m = Φ m' →
      Φ (m.map (· + lam * Real.logb 2 k)) = Φ (m'.map (· + lam * Real.logb 2 k)) := by
    intro m m' k hm hm' hp hp' hk e
    have hne : m ≠ 0 := fun h0 => by rw [h0] at hm; simp at hm; omega
    have := hshift m m' k hne hp hp' (hm.trans hm'.symm) hk
    linarith
  have hgen := pRound_gen hlam (by omega) hhc hhm hh0 hrep hshiftEq
  -- the bound of (P4a)
  set r0 : Multiset ℝ := Multiset.replicate (N - 1) 0 with hr0
  have hr0ne : r0 ≠ 0 := fun h0 => by
    have := congrArg Multiset.card h0
    simp only [hr0, Multiset.card_replicate, Multiset.card_zero] at this
    omega
  have hbound : ∀ z, 0 ≤ z → Φ (z ::ₘ r0) < Φ r0 + 1 := by
    intro z hz
    obtain ⟨B, hB⟩ := hlim r0 hr0ne (hrpos 0 le_rfl _) 1 one_pos
    obtain ⟨j, hj⟩ := exists_nat_gt (max B z / lam)
    rw [div_lt_iff₀ hlam] at hj
    have hl : lam * Real.logb 2 ((2 ^ j : ℕ) : ℝ) = lam * j := by rw [firstP_logb_two_pow]
    have e := hB (2 ^ j) (pow_pos (by norm_num) j)
      (by rw [hl]; linarith [le_max_left B z])
    rw [hl] at e
    have := hmono r0 z (lam * j) (hrpos 0 le_rfl _) hz (by linarith [le_max_right B z])
    linarith [(abs_lt.1 e).2]
  -- an unbounded generator is excluded
  have hnot : ¬ ∀ C : ℝ, ∃ z, 0 ≤ z ∧ C ≤ h z := by
    intro hunb
    set u := max 0 ((Φ r0 + 1 - Φ (Multiset.replicate N 0)) / α) with hu
    have hu0 : 0 ≤ u := le_max_left _ _
    have hu1 : Φ r0 + 1 ≤ Φ (Multiset.replicate N 0) + α * u := by
      have := le_max_right 0 ((Φ r0 + 1 - Φ (Multiset.replicate N 0)) / α)
      rw [← hu, div_le_iff₀ hα0] at this
      linarith
    obtain ⟨z, hz, hzC⟩ := hunb (N * h u)
    have hcard : Multiset.card (z ::ₘ r0) = N := by simp [hr0]; omega
    have hzr : ∀ x ∈ z ::ₘ r0, 0 ≤ x := fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact hz
      · exact hrpos 0 le_rfl _ x hx
    have hge : ¬ Φ (z ::ₘ r0) < Φ (Multiset.replicate N u) := fun hl => by
      have := (hrep _ _ hcard (by simp) hzr (hrpos u hu0 N)).1 hl
      simp only [hr0, Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons,
        Multiset.sum_replicate, hh0, smul_zero, add_zero, nsmul_eq_mul] at this
      linarith
    rw [hα u hu0] at hge
    linarith [hbound z hz]
  rcases hgen with ⟨a, b, ha, hab⟩ | ⟨a, r, b, har, hab⟩
  · refine absurd (fun C => ⟨max 0 ((C - b) / a), le_max_left _ _, ?_⟩) hnot
    rw [hab _ (le_max_left _ _)]
    have h1 := le_max_right 0 ((C - b) / a)
    have h2 : a * ((C - b) / a) = C - b := by field_simp
    nlinarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos har with ⟨ha, hr⟩ | ⟨ha, hr⟩
  · refine absurd (fun C => ⟨max 0 ((C - a - b) / (a * r)), le_max_left _ _, ?_⟩) hnot
    set z := max 0 ((C - a - b) / (a * r)) with hz
    rw [hab _ (le_max_left _ _)]
    have h1 := le_max_right 0 ((C - a - b) / (a * r))
    rw [← hz, div_le_iff₀ har] at h1
    have h2 := Real.add_one_le_exp (r * z)
    nlinarith
  -- the generator `a e^(r y) − a`, `a, r < 0`
  have hb : b = -a := by
    have := hab 0 le_rfl
    rw [hh0, mul_zero, Real.exp_zero, mul_one] at this
    linarith
  set ξ : ℝ := -r / Real.log 2 with hξd
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hξ : 0 < ξ := div_pos (neg_pos.2 hr) hlog2
  have hexp : ∀ y : ℝ, (2 : ℝ) ^ (-(ξ * y)) = Real.exp (r * y) := by
    intro y
    rw [Real.rpow_def_of_pos two_pos]
    congr 1
    rw [hξd]
    field_simp
  have hsumS : ∀ m : Multiset ℝ, (∀ x ∈ m, 0 ≤ x) →
      (m.map h).sum = a * (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum
        - a * Multiset.card m := by
    intro m hm
    rw [Multiset.map_congr rfl fun y hy => by rw [hab y (hm y hy), hb, ← hexp y],
      Multiset.sum_map_add, Multiset.sum_map_mul_left, Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul]
    ring
  set S : Multiset ℝ → ℝ := fun m => (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum with hSd
  have hSeq : ∀ m m' : Multiset ℝ, Multiset.card m = N → Multiset.card m' = N →
      (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) → S m = S m' → Φ m = Φ m' := by
    intro m m' hm hm' hp hp' e
    have h₁ := hrep m m' hm hm' hp hp'
    have h₂ := hrep m' m hm' hm hp' hp
    rw [hsumS m hp, hsumS m' hp', hm, hm'] at h₁ h₂
    simp only [hSd] at e
    rw [e] at h₁ h₂
    rcases lt_trichotomy (Φ m) (Φ m') with hl | hl | hl
    · exact absurd (h₁.1 hl) (lt_irrefl _)
    · exact hl
    · exact absurd (h₂.1 hl) (lt_irrefl _)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨Φ (Multiset.replicate N 0) + α / ξ * Real.logb 2 N, α / ξ, ξ, div_pos hα0 hξ, hξ,
    fun m hm hp => ?_⟩
  have hm0 : m ≠ 0 := fun h0 => by rw [h0] at hm; simp at hm; omega
  have hSpos : 0 < S m := firstP_sum_pos (A := univ) (fun _ _ => Real.rpow_pos_of_pos two_pos _)
    hm0 fun _ _ => mem_univ _
  have hSle : S m ≤ N := by
    have := Multiset.sum_le_card_nsmul (m.map fun x => (2 : ℝ) ^ (-(ξ * x))) 1 (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
      exact Real.rpow_le_one_of_one_le_of_nonpos one_le_two
        (neg_nonpos.2 (mul_nonneg hξ.le (hp x hx))))
    rw [Multiset.card_map, hm, nsmul_eq_mul, mul_one] at this
    exact this
  set t : ℝ := Real.logb 2 (N / S m) / ξ with ht
  have ht0 : 0 ≤ t := div_nonneg (Real.logb_nonneg one_lt_two
    (by rw [le_div_iff₀ hSpos, one_mul]; exact hSle)) hξ.le
  have hSt : S (Multiset.replicate N t) = S m := by
    simp only [hSd, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    rw [show ξ * t = Real.logb 2 (N / S m) by rw [ht]; field_simp, Real.rpow_neg zero_le_two,
      Real.rpow_logb two_pos (by norm_num) (div_pos hN0 hSpos)]
    field_simp
    rfl
  have e := hSeq m (Multiset.replicate N t) hm (by simp) hp (hrpos t ht0 N) hSt.symm
  rw [e, hα t ht0, ht, Real.logb_div hN0.ne' hSpos.ne']
  ring

/-- **The form passes from the size `n + 1` to the size `n`** ((P4a)): an added entry `λ j`
(`k = 2^j` goals) changes the aggregate by less than any `ε` for large `j`, and under the form at
`n + 1` the aggregate with the added entry tends to the form at `n`, as `2^(−ξ λ j) → 0`.

* `m`: an element of `Multiset ℝ`
* `Φ`: the aggregate as a function of the profile, read on the non-empty profiles in
  `[0, ∞)` (implicit)
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `hlim`: an added entry `λ ld k` changes `Φ` by less than any `ε > 0` once `λ ld k` is large
  ((P4a))
* `β`: the constant term of the form (implicit)
* `κ'`: the factor of the logarithm (implicit)
* `ξ`: the exponent of the form (implicit)
* `hξ`: `0 < ξ`
* `n`: the smaller size (implicit)
* `hn`: `0 < n`
* `hform`: `Φ m = β − κ' ld ∑_{x ∈ m} 2^(−ξ x)` for every profile of size `n + 1` in `[0, ∞)`

The result is the same equation for every profile of size `n` in `[0, ∞)`. -/
theorem pRound_descent {lam : ℝ} (hlam : 0 < lam)
    (hlim : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
      ∀ k : ℕ, 0 < k → B < lam * Real.logb 2 k → |Φ ((lam * Real.logb 2 k) ::ₘ m) - Φ m| < ε)
    {β κ' ξ : ℝ} (hξ : 0 < ξ) {n : ℕ} (hn : 0 < n)
    (hform : ∀ m : Multiset ℝ, Multiset.card m = n + 1 → (∀ x ∈ m, 0 ≤ x) →
      Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum) :
    ∀ m : Multiset ℝ, Multiset.card m = n → (∀ x ∈ m, 0 ≤ x) →
      Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  intro m hm hp
  have hm0 : m ≠ 0 := fun h0 => by rw [h0] at hm; simp at hm; omega
  set S : ℝ := (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum with hS
  have hSpos : 0 < S := firstP_sum_pos (A := univ) (fun _ _ => Real.rpow_pos_of_pos two_pos _)
    hm0 fun _ _ => mem_univ _
  set q : ℝ := (2 : ℝ) ^ (-(ξ * lam)) with hq
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos two_pos _).le
  have hq1 : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos (mul_pos hξ hlam))
  set a : ℕ → ℝ := fun j => Φ ((lam * j) ::ₘ m) with hadef
  have hl : ∀ j : ℕ, lam * Real.logb 2 ((2 ^ j : ℕ) : ℝ) = lam * j := fun j => by
    rw [firstP_logb_two_pow]
  -- the limit by (P4a)
  have h1 : Filter.Tendsto a Filter.atTop (nhds (Φ m)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨B, hB⟩ := hlim m hm0 hp ε hε
    obtain ⟨J, hJ⟩ := exists_nat_gt (B / lam)
    rw [div_lt_iff₀ hlam] at hJ
    refine ⟨J, fun j hj => ?_⟩
    have hjJ : (J : ℝ) ≤ j := by exact_mod_cast hj
    have := hB (2 ^ j) (pow_pos (by norm_num) j) (by rw [hl]; nlinarith)
    rw [hl] at this
    rwa [Real.dist_eq]
  -- the limit by the form at `n + 1`
  have ha : ∀ j : ℕ, a j = β - κ' * Real.logb 2 (q ^ j + S) := by
    intro j
    simp only [hadef]
    rw [hform _ (by simp [hm]) (fun x hx => by
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact mul_nonneg hlam.le (Nat.cast_nonneg j)
      · exact hp x hx), Multiset.map_cons, Multiset.sum_cons, hq, ← Real.rpow_natCast,
      ← Real.rpow_mul zero_le_two]
    congr 4
    ring_nf
  have h2 : Filter.Tendsto a Filter.atTop (nhds (β - κ' * Real.logb 2 S)) := by
    rw [show a = fun j : ℕ => β - κ' * Real.logb 2 (q ^ j + S) from funext ha]
    have hc : Filter.Tendsto (fun j : ℕ => q ^ j + S) Filter.atTop (nhds (0 + S)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).add_const S
    rw [zero_add] at hc
    exact ((hc.logb hSpos.ne').const_mul κ').const_sub β
  exact tendsto_nhds_unique h1 h2

/-- **The log-sum form on all realised profiles, from the properties of the aggregate**
(`notes/phase-a-ptl-findings.md`, Section 6.2, steps (3) to (7)): with Q1, a function `Φ` of the
non-empty profiles in `[0, ∞)` that has the properties that (P2a), (P3a), (P5-SC), (P4a) and
`FirstTheoremPOne` give is `−κ' ld ∑ 2^(−ξ x)`. At each size `N ≥ 3` the form holds
(`pRound_formN`), and with it at every smaller size (`pRound_descent`); at the size 1 it is
`β + κ' ξ x = κ x`, so `β = 0` and `κ' ξ = κ`; at `{0, 0}` it is `−κ'`, so `κ'` and `ξ` do not
depend on `N`.

* `Φ`: the aggregate as a function of the profile, read on the non-empty profiles in
  `[0, ∞)` (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hmono`: `Φ` is strictly increasing in one entry of a profile in `[0, ∞)`, the others kept
  ((P2a))
* `hcont`: `Φ` is continuous at every non-empty profile in `[0, ∞)`, in the sense of
  `NearProfile` ((P2a))
* `hind`: the order of two profiles of one size with a common entry does not depend on that
  entry ((P3a))
* `lam`: the factor `λ` of the shifts `λ ld k` (implicit)
* `hlam`: `0 < λ`
* `hshift`: the shift of every entry by `λ ld k` changes `Φ` by an amount that depends only on
  the size of the profile and on `k` ((P5-SC))
* `hlim`: an added entry `λ ld k` changes `Φ` by less than any `ε > 0` once `λ ld k` is large
  ((P4a))
* `κ`: the factor of the one-human aggregate (implicit)
* `hκ`: `0 < κ`
* `hone`: `Φ {x} = κ x` for every `x ≥ 0` (`FirstTheoremPOne`)

The result is the existence of `κ' > 0` and `ξ > 0` with `Φ m = −κ' ld ∑_{x ∈ m} 2^(−ξ x)` for every
non-empty profile `m` in `[0, ∞)`. -/
theorem pRound_logSum (hQ1 : QuasiArithRepSeq)
    (hmono : ∀ (r : Multiset ℝ) (x y : ℝ), (∀ z ∈ r, 0 ≤ z) → 0 ≤ x → x < y →
      Φ (x ::ₘ r) < Φ (y ::ₘ r))
    (hcont : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ m' : Multiset ℝ, m' ≠ 0 → (∀ x ∈ m', 0 ≤ x) → NearProfile δ m m' → |Φ m' - Φ m| < ε)
    (hind : ∀ (r₁ r₂ : Multiset ℝ) (z z' : ℝ), Multiset.card r₁ = Multiset.card r₂ →
      (∀ x ∈ r₁, 0 ≤ x) → (∀ x ∈ r₂, 0 ≤ x) → 0 ≤ z → 0 ≤ z' →
      (Φ (z ::ₘ r₁) < Φ (z ::ₘ r₂) ↔ Φ (z' ::ₘ r₁) < Φ (z' ::ₘ r₂)))
    {lam : ℝ} (hlam : 0 < lam)
    (hshift : ∀ (m m' : Multiset ℝ) (k : ℕ), m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → (∀ x ∈ m', 0 ≤ x) →
      Multiset.card m = Multiset.card m' → 1 ≤ k →
      Φ (m.map (· + lam * Real.logb 2 k)) - Φ m = Φ (m'.map (· + lam * Real.logb 2 k)) - Φ m')
    (hlim : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) → ∀ ε : ℝ, 0 < ε → ∃ B : ℝ,
      ∀ k : ℕ, 0 < k → B < lam * Real.logb 2 k → |Φ ((lam * Real.logb 2 k) ::ₘ m) - Φ m| < ε)
    {κ : ℝ} (hκ : 0 < κ) (hone : ∀ x : ℝ, 0 ≤ x → Φ {x} = κ * x) :
    ∃ κ' ξ : ℝ, 0 < κ' ∧ 0 < ξ ∧ ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) →
      Φ m = -κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
  -- the form at every size up to `N ≥ 3`, with `β = 0`, `κ' ξ = κ` and `κ' = −Φ {0, 0}`
  have hall : ∀ N : ℕ, 3 ≤ N → ∃ ξ : ℝ, 0 < ξ ∧ -Φ (0 ::ₘ {0}) * ξ = κ ∧
      ∀ n : ℕ, 0 < n → n ≤ N → ∀ m : Multiset ℝ, Multiset.card m = n → (∀ x ∈ m, 0 ≤ x) →
        Φ m = -(-Φ (0 ::ₘ {0})) * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
    intro N hN
    obtain ⟨β, κ', ξ, hκ', hξ, hform⟩ :=
      pRound_formN hQ1 hmono hcont hind hlam hshift hlim hN
    have hdown : ∀ d : ℕ, d < N → ∀ m : Multiset ℝ, Multiset.card m = N - d →
        (∀ x ∈ m, 0 ≤ x) →
        Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum := by
      intro d
      induction d with
      | zero => intro _ m hm hp; exact hform m (by simpa using hm) hp
      | succ d ih =>
        intro hd
        exact pRound_descent hlam hlim hξ (by omega) fun m hm hp =>
          ih (by omega) m (by rw [hm]; omega) hp
    have hsize : ∀ n : ℕ, 0 < n → n ≤ N → ∀ m : Multiset ℝ, Multiset.card m = n →
        (∀ x ∈ m, 0 ≤ x) →
        Φ m = β - κ' * Real.logb 2 (m.map fun x => (2 : ℝ) ^ (-(ξ * x))).sum :=
      fun n hn hnN m hm hp => hdown (N - n) (by omega) m (by rw [hm]; omega) hp
    -- size 1
    have h1 : ∀ x : ℝ, 0 ≤ x → κ * x = β + κ' * ξ * x := by
      intro x hx
      have := hsize 1 one_pos (by omega) {x} rfl (fun y hy => by
        rw [Multiset.mem_singleton.1 hy]; exact hx)
      rw [hone x hx, Multiset.map_singleton, Multiset.sum_singleton,
        Real.logb_rpow two_pos (by norm_num)] at this
      rw [this]; ring
    have hβ : β = 0 := by have := h1 0 le_rfl; linarith
    have hκξ : κ' * ξ = κ := by have := h1 1 zero_le_one; rw [hβ] at this; linarith
    -- size 2
    have h2 := hsize 2 two_pos (by omega) (0 ::ₘ {0}) rfl (fun y hy => by
      rcases Multiset.mem_cons.1 hy with rfl | hy
      · exact le_rfl
      · rw [Multiset.mem_singleton.1 hy])
    rw [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
      mul_zero, neg_zero, Real.rpow_zero, hβ, show (1 : ℝ) + 1 = 2 by norm_num,
      Real.logb_self_eq_one one_lt_two] at h2
    have hκ'0 : κ' = -Φ (0 ::ₘ {0}) := by linarith
    refine ⟨ξ, hξ, by rw [← hκ'0]; exact hκξ, fun n hn hnN m hm hp => ?_⟩
    rw [hsize n hn hnN m hm hp, hβ, ← hκ'0]
    ring
  obtain ⟨ξ₃, hξ₃, hκξ₃, -⟩ := hall 3 le_rfl
  have hK : 0 < -Φ (0 ::ₘ {0}) := by
    by_contra hle
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hle) hξ₃.le
    linarith
  refine ⟨-Φ (0 ::ₘ {0}), κ / -Φ (0 ::ₘ {0}), hK, div_pos hκ hK, fun m hm hp => ?_⟩
  obtain ⟨ξ, -, hκξ, hform⟩ := hall (Multiset.card m + 3) (by omega)
  have hξe : ξ = κ / -Φ (0 ::ₘ {0}) := by rw [← hκξ, mul_div_cancel_left₀ _ hK.ne']
  rw [hform _ (Multiset.card_pos.2 hm) (by omega) m rfl hp, hξe]

end Analytic

/-! ### The aggregate as a function of the realised profile -/

section Model

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {P : RoundPPObject ℝ}

open Classical in
/-- **The aggregate as a function of the profile** (`notes/phase-a-ptl-findings.md`, Section 6.2,
step (2)): the aggregate of the profile `m` realised on the Round domain (`PPAt`), chosen if `m` is
realised, and 0 otherwise. With (P1a) the aggregate of a realised profile is unique
(`pRoundF_eq`); `firstPF` is its restriction to one-human profiles.

* `I`: the individual power object (level I) on the Round domain over ℝ
* `P`: the present aggregate power object (level P) on the Round domain over ℝ
* `m`: the profile

The result is a real number, `Φ(m)`. -/
noncomputable def pRoundF (I : RoundIPObject ℝ) (P : RoundPPObject ℝ) (m : Multiset ℝ) : ℝ :=
  if h : ∃ v, PPAt I P (roundDomain ℝ) m v then h.choose else 0

/-- a realised profile is realised with the aggregate `pRoundF I P m`.

* `I`: the individual power object on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object on the Round domain over ℝ (implicit)
* `m`: the profile (implicit)
* `hm`: `m` is realised: `PPAt I P (roundDomain ℝ) m v` for some `v`

The result is `PPAt I P (roundDomain ℝ) m (pRoundF I P m)`. -/
theorem pRoundF_ppAt {m : Multiset ℝ} (hm : ∃ v, PPAt I P (roundDomain ℝ) m v) :
    PPAt I P (roundDomain ℝ) m (pRoundF I P m) := by
  unfold pRoundF
  split_ifs
  exact Exists.choose_spec ‹_›

/-- **`pRoundF` is the aggregate of every realised profile** ((P1a)).

* `I`: the individual power object on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object on the Round domain over ℝ (implicit)
* `hP1`: (P1a) for `I` and `P` on the Round domain
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `PPAt I P (roundDomain ℝ) m v`

The result is `pRoundF I P m = v`. -/
theorem pRoundF_eq (hP1 : AxiomP1a I P (roundDomain ℝ)) {m : Multiset ℝ} {v : ℝ}
    (h : PPAt I P (roundDomain ℝ) m v) : pRoundF I P m = v :=
  hP1 _ _ _ (pRoundF_ppAt ⟨v, h⟩) h

/-- a realised profile is not empty (the counted humans are not).

* `I`: the individual power object on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object on the Round domain over ℝ (implicit)
* `m`: the profile (implicit)
* `v`: the aggregate (implicit)
* `h`: `PPAt I P (roundDomain ℝ) m v`

The result is `m ≠ 0`. -/
theorem pRound_ppAt_ne {m : Multiset ℝ} {v : ℝ} (h : PPAt I P (roundDomain ℝ) m v) : m ≠ 0 := by
  obtain ⟨n, St, Ar, Ah, Γ, M, πr, who, s, -, -, hne, rfl, -⟩ := h
  simp [ipProfile, hne]

/-- a non-empty multiset is the multiset of the entries of a point of `ℝⁿ⁺¹`.

* `m`: the multiset (implicit)
* `hm`: `m ≠ 0`

The result is `n` and a point `xs : Fin (n + 1) → ℝ` with `Finset.univ.val.map xs = m`. -/
theorem pRound_point {m : Multiset ℝ} (hm : m ≠ 0) :
    ∃ (n : ℕ) (xs : Fin (n + 1) → ℝ), Finset.univ.val.map xs = m := by
  obtain ⟨n, hn⟩ : ∃ n, Multiset.card m = n + 1 :=
    ⟨Multiset.card m - 1, by have := Multiset.card_pos.2 hm; omega⟩
  obtain ⟨xs, hxs⟩ := pRound_exists_point hn
  exact ⟨n, xs, hxs⟩

/-- the profile of all humans, where the human `h` has the power `xs h`, is the multiset of the
entries of `xs`.

* `I`: the individual power object on the Round domain over ℝ (implicit)
* `n`: the number of humans (implicit)
* `St`: the type of states (implicit)
* `Ar`: the type of robot actions (implicit)
* `Ah`: the type of human actions (implicit)
* `Γ`: the type of goals (implicit)
* `M`: the model
* `πr`: the robot's policy
* `s`: the state
* `xs`: the powers (implicit)
* `hI`: `I_h(s) = xs h` for every human `h`

The result is `ipProfile I M πr (List.finRange n) s = Finset.univ.val.map xs`. -/
theorem pRound_ipProfile {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
    (πr : St → FinDist ℝ Ar) (s : St) {xs : Fin n → ℝ}
    (hI : ∀ h, I.val M πr h s = xs h) :
    ipProfile I M πr (List.finRange n) s = Finset.univ.val.map xs := by
  rw [ipProfile, Fin.univ_val_map, List.ofFn_eq_map, List.map_congr_left fun h _ => hI h]

/-- **(P5-SC) on the realised profiles** (`notes/phase-a-ptl-findings.md`, Section 6.2, step (5)):
the shift of every entry by `λ ld k` changes the aggregate by an amount that depends only on the
size of the profile and on `k`. The profiles are realised at the root of `n`-human profile models
(`profileNModel_ip_realised`, X4), the static component is R4 with `n` humans in `k` goals
(`staticModel`), and with (I7-S) the product adds `λ ld k` to every power (`firstP_static_shift`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object (level P) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `h7`: (I7-S) for `I` on the Round domain
* `hP1`: (P1a) for `I` and `P` on the Round domain
* `hP5`: (P5-SC) for `P` on the Round domain
* `m`: the first profile
* `m'`: the second profile
* `k`: the number of goals of the static component
* `hm`: `m ≠ 0`
* `hp`: every entry of `m` is at least 0
* `hp'`: every entry of `m'` is at least 0
* `hcard`: `m` and `m'` have the same size
* `hk`: `1 ≤ k`

The result is `Φ(m + λ ld k) − Φ(m) = Φ(m' + λ ld k) − Φ(m')` for `Φ = pRoundF I P`. -/
theorem pRoundF_shift (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (h7 : AxiomI7S I (roundDomain ℝ)) (hP1 : AxiomP1a I P (roundDomain ℝ))
    (hP5 : AxiomP5SC P (roundDomain ℝ)) (m m' : Multiset ℝ) (k : ℕ) (hm : m ≠ 0)
    (hp : ∀ x ∈ m, 0 ≤ x) (hp' : ∀ x ∈ m', 0 ≤ x)
    (hcard : Multiset.card m = Multiset.card m') (hk : 1 ≤ k) :
    pRoundF I P (m.map (· + lam * Real.logb 2 k)) - pRoundF I P m
      = pRoundF I P (m'.map (· + lam * Real.logb 2 k)) - pRoundF I P m' := by
  obtain ⟨n, xs, rfl⟩ := pRound_point hm
  have hm' : Multiset.card m' = n + 1 := by rw [← hcard]; simp
  obtain ⟨xs', rfl⟩ := pRound_exists_point hm'
  have hxs : ∀ h, 0 ≤ xs h := fun h => hp _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val h))
  have hxs' : ∀ h, 0 ≤ xs' h := fun h =>
    hp' _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val h))
  have hk0 : 0 < k := hk
  have hM₂ := staticModel_wf (K := ℝ) (n + 1) hk0
  have hst := staticModel_isStatic ℝ (n + 1) k
  have hgc : (staticModel ℝ (n + 1) k).GoalCountIs (List.finRange (n + 1)) () k :=
    fun h _ => staticModel_goalCount ℝ (n + 1) k h
  -- the two situations realised, and their products with the static component
  have key : ∀ (vss : Fin (n + 1) → List ℝ) (ys : Fin (n + 1) → ℝ),
      (∀ h, I.val (profileNModel n vss (gacInv C)) unitPolicy h .root = ys h) →
      (roundDomain ℝ) ((profileNModel n vss (gacInv C)).prodStatic (staticModel ℝ (n + 1) k)) ∧
      pRoundF I P (Finset.univ.val.map ys)
        = P.val (profileNModel n vss (gacInv C)) unitPolicy (List.finRange (n + 1)) .root ∧
      pRoundF I P ((Finset.univ.val.map ys).map (· + lam * Real.logb 2 k))
        = P.val ((profileNModel n vss (gacInv C)).prodStatic (staticModel ℝ (n + 1) k))
          (RoundModel.staticPolicy unitPolicy) (List.finRange (n + 1)) (.root, ()) := by
    intro vss ys hI
    have hA₁ := profileNModel_adm n vss (gacInv C)
    have hP := RoundModel.prodStatic_wf _ _ hA₁.1 hM₂
    have hAP : Adm (roundDomain ℝ)
        ((profileNModel n vss (gacInv C)).prodStatic (staticModel ℝ (n + 1) k))
        (RoundModel.staticPolicy unitPolicy) := ⟨hP, staticPolicy_isPolicy _ hA₁.2⟩
    refine ⟨hP, pRoundF_eq hP1 ⟨_, _, _, _, _, _, unitPolicy, List.finRange (n + 1), .root, hA₁,
      List.nodup_finRange _, by simp, pRound_ipProfile _ _ _ hI, rfl⟩,
      pRoundF_eq hP1 ⟨_, _, _, _, _, _, _, List.finRange (n + 1), (.root, ()), hAP,
        List.nodup_finRange _, by simp, ?_, rfl⟩⟩
    rw [Multiset.map_map]
    refine pRound_ipProfile _ _ _ fun h => ?_
    rw [firstP_static_shift h2 h3 hφ0 hφ1 hsum h7 hA₁ hM₂ hst hP h .root (),
      staticModel_goalCount, hI h]
    rfl
  obtain ⟨vss, -, hI⟩ := profileNModel_ip_realised h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum n xs hxs
  obtain ⟨vss', -, hI'⟩ :=
    profileNModel_ip_realised h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum n xs' hxs'
  obtain ⟨hP, e₁, e₂⟩ := key vss xs hI
  obtain ⟨hP', e₁', e₂'⟩ := key vss' xs' hI'
  rw [e₁, e₂, e₁', e₂']
  exact hP5 _ unitPolicy _ (List.finRange (n + 1)) .root () _ unitPolicy _
    (List.finRange (n + 1)) .root () k (profileNModel_adm n vss (gacInv C)) hM₂ hst hP
    (List.nodup_finRange _) (by simp) (profileNModel_adm n vss' (gacInv C)) hM₂ hst hP'
    (List.nodup_finRange _) (by simp) rfl hgc hgc

/-- **(P4a) on the realised profiles** (`notes/phase-a-ptl-findings.md`, Section 6.2, step (4)):
the profile `m`, realised at the root of an `n`-human profile model, with the bystander of X4
(`addBystander`, `profileN_realised`) of power `λ ld k` added: for every `ε > 0` there is `B` such
that the aggregate changes by less than `ε` once `λ ld k > B`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `P`: the present aggregate power object (level P) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `lam`: the factor `λ` of the form (implicit)
* `φ`: the generator of the form (implicit)
* `hlam`: `0 < λ`
* `hφc`: `φ` is continuous on `[0, 1]`
* `hφm`: `φ` is strictly increasing on `[0, 1]`
* `hφ0`: `φ 0 = 0`
* `hφ1`: `φ 1 = 1`
* `hsum`: `I` has the sum form `λ ld ∑_g φ(C^g)` on the Round domain (`IPSumForm`)
* `hP1`: (P1a) for `I` and `P` on the Round domain
* `hP4`: (P4a) for `I` and `P` on the Round domain
* `m`: the profile
* `hm`: `m ≠ 0`
* `hp`: every entry of `m` is at least 0
* `ε`: the bound on the change
* `hε`: `0 < ε`

The result is the existence of `B` with `|Φ(λ ld k ::ₘ m) − Φ(m)| < ε` for every `k > 0` with
`B < λ ld k`, for `Φ = pRoundF I P`. -/
theorem pRoundF_lim (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) {lam : ℝ}
    {φ : ℝ → ℝ} (hlam : 0 < lam) (hφc : ContinuousOn φ (Icc 0 1))
    (hφm : StrictMonoOn φ (Icc 0 1)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hsum : IPSumForm C I (roundDomain ℝ) φ fun y => lam * Real.logb 2 y)
    (hP1 : AxiomP1a I P (roundDomain ℝ)) (hP4 : AxiomP4a I P (roundDomain ℝ))
    (m : Multiset ℝ) (hm : m ≠ 0) (hp : ∀ x ∈ m, 0 ≤ x) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, ∀ k : ℕ, 0 < k → B < lam * Real.logb 2 k →
      |pRoundF I P ((lam * Real.logb 2 k) ::ₘ m) - pRoundF I P m| < ε := by
  obtain ⟨n, xs, rfl⟩ := pRound_point hm
  have hxs : ∀ h, 0 ≤ xs h := fun h => hp _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val h))
  obtain ⟨M, hadm, hI, hby⟩ :=
    profileN_realised h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum n xs hxs
  have e₀ : pRoundF I P (Finset.univ.val.map xs)
      = P.val M unitPolicy (List.finRange (n + 1)) .root :=
    pRoundF_eq hP1 ⟨_, _, _, _, _, M, unitPolicy, List.finRange (n + 1), .root, hadm,
      List.nodup_finRange _, by simp, pRound_ipProfile _ _ _ hI, rfl⟩
  obtain ⟨B, hB⟩ := hP4 M unitPolicy (List.finRange (n + 1)) .root hadm (List.nodup_finRange _)
    (by simp) ε hε
  refine ⟨B, fun k hk hBk => ?_⟩
  obtain ⟨hA', hK, hold, hlast⟩ := hby k hk
  have e := hB (fun _ => [none]) (List.range k) (fun _ _ => true) (M.bystanderCond none)
    (M.bystanderJoint none) hA'.1 hK (by
      change B < I.val (M.addBystander none k) unitPolicy (Fin.last (n + 1)) .root
      rw [hlast]; exact hBk)
  have hwho : (List.finRange (n + 1)).map Fin.castSucc ++ [Fin.last (n + 1)]
      = List.finRange (n + 2) := List.finRange_succ_last.symm
  have e₁ : pRoundF I P ((lam * Real.logb 2 k) ::ₘ Finset.univ.val.map xs)
      = P.val (M.addBystander none k) unitPolicy
        ((List.finRange (n + 1)).map Fin.castSucc ++ [Fin.last (n + 1)]) .root := by
    refine pRoundF_eq hP1 ⟨_, _, _, _, _, M.addBystander none k, unitPolicy, _, .root, hA',
      by rw [hwho]; exact List.nodup_finRange _, by simp, ?_, rfl⟩
    rw [ipProfile, List.map_append, List.map_map, List.map_singleton]
    change (((List.finRange (n + 1)).map fun h =>
      I.val (M.addBystander none k) unitPolicy h.castSucc .root) ++
      [I.val (M.addBystander none k) unitPolicy (Fin.last (n + 1)) .root] : Multiset ℝ) = _
    rw [List.map_congr_left fun h _ => hold h, hlast,
      Multiset.coe_eq_coe.2 (List.perm_append_singleton _ _), ← Multiset.cons_coe,
      ← List.ofFn_eq_map, ← Fin.univ_val_map]
  rw [e₀, e₁]
  exact e

end Model

/-! ### The first theorem of the level P, sum form -/

/-- **Candidate first theorem of the level P, sum form** (`notes/phase-a-ptl-findings.md`,
Section 6.2, many humans): the hypotheses of `FirstTheoremPOne`, with (P3a), (P4a) and (P5-SC),
give `PPLogSumForm`. Status [proved in Lean, standard axioms only]: `firstTheoremPRoundSum` below.

The claim has no parameters. Inside it, the named hypotheses Q1 (`QuasiArithRepSeq`) and Q3
(`AdditiveOuter`) are arguments (rule 8a); for every capability object `C`, individual power
object `I` and aggregate `P` on the Round domain `roundDomain ℝ`, the hypotheses are those of
`FirstTheoremIPRound` ((C1a)–(C6a), (I1a)–(I4a)), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a)
and (P5-SC).

The result is that proposition: under them, `P` has `PPLogSumForm` on the Round domain. -/
def FirstTheoremPRoundSum : Prop :=
  QuasiArithRepSeq → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (P : RoundPPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    AxiomP1a I P (roundDomain ℝ) → AxiomP2a I P (roundDomain ℝ) →
    AxiomP8S P (roundDomain ℝ) → AxiomP3a I P (roundDomain ℝ) →
    AxiomP4a I P (roundDomain ℝ) → AxiomP5SC P (roundDomain ℝ) →
    PPLogSumForm I P (roundDomain ℝ)

/-- **`FirstTheoremPRoundSum` holds** (proved in Lean): `firstTheoremIPRound` gives `IPLogForm`,
`firstTheoremPOne` the one-human aggregate `κ x`; the aggregate as a function of the profile
(`pRoundF`) has the properties of `pRound_logSum` by (P2a), (P3a), (P5-SC) (`pRoundF_shift`) and
(P4a) (`pRoundF_lim`), and every non-empty profile in `[0, ∞)` is realised (`profileN_ppAt`, X4).
(C1a) and (C6a) are not used.

The theorem has no parameters; it proves the claim `FirstTheoremPRoundSum`, whose hypotheses are
named there. -/
theorem firstTheoremPRoundSum : FirstTheoremPRoundSum := by
  intro hQ1 hAO C I P h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 hP1 hP2 hP8 hP3 hP4 hP5
  obtain ⟨κ, hκ, hone⟩ :=
    firstTheoremPOne hQ1 hAO C I P h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7 hP1 hP2 hP8
  obtain ⟨⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hsum⟩, -⟩ :=
    firstTheoremIPRound hQ1 hAO C I h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7
  have hreal : ∀ m : Multiset ℝ, m ≠ 0 → (∀ x ∈ m, 0 ≤ x) →
      PPAt I P (roundDomain ℝ) m (pRoundF I P m) := fun m hm hp =>
    pRoundF_ppAt (profileN_ppAt h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum P hm hp)
  have hcons : ∀ (x : ℝ) (r : Multiset ℝ), 0 ≤ x → (∀ z ∈ r, 0 ≤ z) → ∀ z ∈ x ::ₘ r, 0 ≤ z :=
    fun x r hx hr z hz => by
      rcases Multiset.mem_cons.1 hz with rfl | hz
      · exact hx
      · exact hr z hz
  obtain ⟨κ', ξ, hκ', hξ, hform⟩ := pRound_logSum (Φ := pRoundF I P) hQ1
    (fun r x y hr hx hxy => hP2.1 r x y _ _
      (hreal _ (Multiset.cons_ne_zero) (hcons x r hx hr))
      (hreal _ (Multiset.cons_ne_zero) (hcons y r (hx.trans hxy.le) hr)) hxy)
    (fun m hm hp ε hε => by
      obtain ⟨δ, hδ, H⟩ := hP2.2 m _ (hreal m hm hp) ε hε
      exact ⟨δ, hδ, fun m' hm' hp' hn => H m' _ (hreal m' hm' hp') hn⟩)
    (fun r₁ r₂ z z' hc hr₁ hr₂ hz hz' => hP3 r₁ r₂ z z' _ _ _ _ hc
      (hreal _ Multiset.cons_ne_zero (hcons z r₁ hz hr₁))
      (hreal _ Multiset.cons_ne_zero (hcons z r₂ hz hr₂))
      (hreal _ Multiset.cons_ne_zero (hcons z' r₁ hz' hr₁))
      (hreal _ Multiset.cons_ne_zero (hcons z' r₂ hz' hr₂)))
    hlam
    (fun m m' k hm hp hp' hc hk =>
      pRoundF_shift h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum i7 hP1 hP5 m m' k hm hp hp' hc hk)
    (fun m hm hp ε hε =>
      pRoundF_lim h2 h3 h4 h5 hlam hφc hφm hφ0 hφ1 hsum hP1 hP4 m hm hp ε hε)
    hκ (fun x hx => hone x _ (hreal {x} (Multiset.singleton_ne_zero x) fun z hz => by
      rw [Multiset.mem_singleton.1 hz]; exact hx))
  refine ⟨κ', ξ, hκ', hξ, fun m v hmv => ?_⟩
  rw [← pRoundF_eq hP1 hmv]
  exact hform m (pRound_ppAt_ne hmv)
    (firstP_ppAt_nonneg h2 h3 h4 h5 hlam hφm hφ0 hφ1 hsum hmv)

end SafeAgents
