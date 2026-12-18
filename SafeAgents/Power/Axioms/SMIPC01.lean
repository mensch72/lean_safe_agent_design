import SafeAgents.Power.Axioms.SMIPC01Gadget
import SafeAgents.Axiomatics.Steps

/-!
# The separable form of the level I on the SemiMarkov domain, with (C01)

The argument for the repair `SMFirstTheoremIPSepC01` (`notes/phase-a-g-semimarkov.md`, Section
3.3; step Y6 of its Section 6): with (C01) the separable form of the level I holds on the
SemiMarkov domain.  The claim, moved from `Trial/Power/SMFirstIP.lean` with its statement
unchanged, and its proof are in `SMIPC01Claim.lean`.  For the logarithmic form, the variant
`SMFirstTheoremIPC01Static` of `SMFirstTheoremIPC01` adds the hypothesis `SMStaticMultiples`
(static race products realise `m`, `k` ones and `k • m` together) and is proved here.

Write `Φ(m)` for the power of a realised profile `m` (`SMIPC01.phi`; unique by (I1a)), and call a
profile *filled* (`SMIPC01.Fill`) if its entries lie in `[0, 1]` and one is positive.  The level C
gives the form `SMGACForm` (`smFirstTheoremGACEnd`) and the values in `[0, 1]` on the timed part
(`SMLeak.capv_mem_Icc_of_axioms`), so the gadget of `SMIPC01Gadget.lean` realises every filled
profile (`SMIPC01.realised_of_fill`).

* **Level one** (Q1, as P3 of `firstTheoremIP7S`): for `n ≥ 3` the map `p ↦ Φ(1 ::ₘ p)` on
  `[0, 1]ⁿ` is continuous, strictly increasing and independent in each entry ((I2a), (I3a)), so Q1
  and U5 (`sumForm_common_generator`) give it a sum form with one generator `h`, `h 0 = 0`; U4
  (`jensen_pairs_unique`) makes the generators of all sizes multiples of one `f`, through Jensen
  pairs padded with zeros ((I4b)).  So `Φ(1 ::ₘ x) < Φ(1 ::ₘ x') ↔ Σ f(x) < Σ f(x')` for all `x`,
  `x'` on `[0, 1]` (`SMIPC01.levelOne_lt_iff`).
* **Every filled profile** (`SMIPC01.phi_lt_iff`): pad `m` and `m'` with zeros to one size, with
  at least one 0 each ((I4b)); (I3a) with that 0 replaced by 1 moves the comparison to level one.
  So `Φ(m) < Φ(m') ↔ Σ f(m) < Σ f(m')`.  This step does the work of P4 to P8 of
  `firstTheoremIP7S`, which need (I7-S): here the profiles need not contain a 1.
* **The outer function** `F(u) = Φ(m)` for any filled `m` with `Σ f(m) = u`: well defined and
  strictly increasing on `(0, ∞)` by the comparison, continuous by the continuity of (I2a) at
  the profiles `replicate N c` (`SMIPC01.separable_of_fill`).
* **The claim**: (C01), (C2a) and weak coverage make every realised profile filled
  (`SMIPC01.fill_of_smIPAt`), so `SMIPC01.separable_of_C01`.  Without (C01) the form still holds
  on the realised profiles with entries in `[0, 1]` (`SMIPC01.separable_on_unit`), which include
  those of the timed part; the leak (`SMLeak.leakC`) adds profiles outside `[0, 1]` only.
* **The logarithmic form** (`smFirstTheoremIPC01Static`): (I7-S) at the static multiples gives
  `F (k u) = F u + F k`, and Q3 the logarithm (`SMIPC01.logForm_of_static`); with (I5a) the
  transfers make `φ` strictly convex on `[0, 1]` (F7).  Admissible static race products supply the
  static multiples (`smStaticMultiples`, `SMIPC01Race.lean`), and with them
  `SMFirstTheoremIPC01` is proved (`smFirstTheoremIPC01`, `SMIPC01LogClaim.lean`).
-/

namespace SafeAgents

open Set

namespace SMIPC01

section Form

variable {C : GACObject ℝ} {I : IPObject ℝ}

/-! ### The dependence `Φ` and the filled profiles -/

/-- **a filled profile**: its entries lie in `[0, 1]` and one of them is positive.

* `m`: the profile

The result is that proposition. -/
def Fill (m : Multiset ℝ) : Prop := (∀ y ∈ m, y ∈ Icc (0 : ℝ) 1) ∧ ∃ y ∈ m, 0 < y

open Classical in
/-- **The dependence `Φ` of individual power on the profile**: the power of a profile `m` realised
on the SemiMarkov domain (`SMIPAt`), chosen if `m` is realised, and 0 otherwise.  With (I1a) the
power of a realised profile is unique (`phi_eq`).

* `C`: the capability object (level C) over ℝ
* `I`: the individual power object (level I) over ℝ
* `m`: the profile

The result is a real number. -/
noncomputable def phi (C : GACObject ℝ) (I : IPObject ℝ) (m : Multiset ℝ) : ℝ :=
  if h : ∃ v, SMIPAt C I m v then h.choose else 0

/-- A realised profile has the power `Φ`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `m`: the profile (implicit)
* `hm`: `m` is realised

The result is `SMIPAt C I m (phi C I m)`. -/
theorem phi_spec {m : Multiset ℝ} (hm : ∃ v, SMIPAt C I m v) : SMIPAt C I m (phi C I m) := by
  rw [phi]
  split_ifs
  exact hm.choose_spec

/-- Under (I1a), `Φ` is the power of every realisation.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hI1`: (I1a)
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `h`: `(m, v)` is realised

The result is `phi C I m = v`. -/
theorem phi_eq (hI1 : AxiomI1aSM C I) {m : Multiset ℝ} {v : ℝ} (h : SMIPAt C I m v) :
    phi C I m = v :=
  hI1 m _ _ (phi_spec ⟨v, h⟩) h

/-- The monotonicity of (I2a) for `Φ`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hI2`: (I2a)
* `r`: the other entries (implicit)
* `x`, `y`: the changed entry, before and after (implicit)
* `hx`, `hy`: `x ::ₘ r` and `y ::ₘ r` are realised
* `hxy`: `x < y`

The result is `phi C I (x ::ₘ r) < phi C I (y ::ₘ r)`. -/
theorem phi_lt (hI2 : AxiomI2aSM C I) {r : Multiset ℝ} {x y : ℝ}
    (hx : ∃ v, SMIPAt C I (x ::ₘ r) v) (hy : ∃ v, SMIPAt C I (y ::ₘ r) v) (hxy : x < y) :
    phi C I (x ::ₘ r) < phi C I (y ::ₘ r) :=
  hI2.1 r x y _ _ (phi_spec hx) (phi_spec hy) hxy

/-- `1 ::ₘ x` is filled for every `x` on `[0, 1]`.

* `x`: the other entries (implicit)
* `hx`: they lie in `[0, 1]`

The result is `Fill (1 ::ₘ x)`. -/
theorem fill_one_cons {x : Multiset ℝ} (hx : ∀ y ∈ x, y ∈ Icc (0 : ℝ) 1) : Fill (1 ::ₘ x) := by
  refine ⟨fun y hy => ?_, 1, Multiset.mem_cons_self _ _, one_pos⟩
  rcases Multiset.mem_cons.1 hy with rfl | hy
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hx y hy

/-- Zeros added to a filled profile keep it filled.

* `m`: the profile (implicit)
* `hm`: `m` is filled
* `j`: the number of zeros

The result is `Fill (m + replicate j 0)`. -/
theorem fill_add_zeros {m : Multiset ℝ} (hm : Fill m) (j : ℕ) :
    Fill (m + Multiset.replicate j 0) := by
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases Multiset.mem_add.1 hy with hy | hy
    · exact hm.1 y hy
    · rw [Multiset.eq_of_mem_replicate hy]; exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨y, hy, hy0⟩ := hm.2
    exact ⟨y, Multiset.mem_add.2 (Or.inl hy), hy0⟩

/-- **(I4b) for `Φ`**: zeros added to a filled profile keep its power, if every filled profile is
realised.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hR`: every filled profile is realised
* `hI4`: (I4b)
* `m`: the profile (implicit)
* `hm`: `m` is filled
* `j`: the number of zeros

The result is `phi C I (m + replicate j 0) = phi C I m`. -/
theorem phi_add_zeros (hR : ∀ m, Fill m → ∃ v, SMIPAt C I m v) (hI4 : AxiomI4bSM C I)
    {m : Multiset ℝ} (hm : Fill m) (j : ℕ) :
    phi C I (m + Multiset.replicate j 0) = phi C I m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hz : m + Multiset.replicate (j + 1) 0 = 0 ::ₘ (m + Multiset.replicate j 0) := by
      rw [Multiset.replicate_succ, Multiset.add_cons]
    have h₁ := fill_add_zeros hm (j + 1)
    rw [hz] at h₁ ⊢
    rw [← ih]
    exact (hI4 _ _ _ (phi_spec (hR _ (fill_add_zeros hm j))) (phi_spec (hR _ h₁))).symm

/-! ### Level one: Q1, U5 and U4 -/

/-- a multiset with `n` elements is the multiset of the entries of a point of `ℝⁿ`.

* `n`: the number of elements (implicit)
* `m`: the multiset (implicit)
* `hm`: `m` has `n` elements

The result is a point `p : Fin n → ℝ` with `Finset.univ.val.map p = m`. -/
theorem exists_point {n : ℕ} {m : Multiset ℝ} (hm : Multiset.card m = n) :
    ∃ p : Fin n → ℝ, Finset.univ.val.map p = m := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hl : l.length = n := hm
  subst hl
  exact ⟨fun i => l[i.val], by rw [Fin.univ_val_map, List.ofFn_getElem]; rfl⟩

/-- the entries of a point with the entry `i` changed to `a`, with the entry 1 in front:
`a ::ₘ 1 ::ₘ r`, where `r` is the multiset of the other entries of `p`.

* `n`: the number of entries (implicit)
* `p`: the point
* `i`: the entry changed
* `a`: its new value

The result is `1 ::ₘ Finset.univ.val.map (Function.update p i a) =
a ::ₘ 1 ::ₘ (Finset.univ.erase i).val.map p`. -/
private theorem cons_map_update {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    1 ::ₘ Finset.univ.val.map (Function.update p i a) =
      a ::ₘ 1 ::ₘ (Finset.univ.erase i).val.map p := by
  rw [← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons, Function.update_self,
    ← Finset.erase_val, Multiset.cons_swap]
  congr 2
  exact Multiset.map_congr rfl fun j hj =>
    Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_def.2 hj)) _ _

/-- two lists `List.ofFn p` and `List.ofFn q` are related entry by entry by `R` if
`R (p i) (q i)` for every `i`.

* `R`: the relation
* `n`: the length (implicit)
* `p`, `q`: the two points
* `h`: `R (p i) (q i)` for every `i`

The result is `List.Forall₂ R (List.ofFn p) (List.ofFn q)`. -/
private theorem forall₂_ofFn (R : ℝ → ℝ → Prop) {n : ℕ} (p q : Fin n → ℝ)
    (h : ∀ i, R (p i) (q i)) : List.Forall₂ R (List.ofFn p) (List.ofFn q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ fun i => h i.succ)

/-- **Level one at one size `n ≥ 3`**: Q1 and U5.  The map `p ↦ Φ(1 ::ₘ p)` on `[0, 1]ⁿ` is
continuous ((I2a)), strictly increasing in each entry ((I2a)) and independent in each entry
((I3a)); Q1 gives a sum form, and since the map is symmetric, U5 gives one generator `h` with
`h 0 = 0`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hR`: every filled profile is realised
* `hI2`: (I2a)
* `hI3`: (I3a)
* `n`: the number of entries besides the 1 (implicit)
* `hn`: `3 ≤ n`

The result is the existence of `h` and `G` such that `h` is continuous and strictly increasing on
`[0, 1]` with `h 0 = 0`, `G` is strictly increasing on the set `A` of the sums `∑ᵢ h (pᵢ)` over
`[0, 1]ⁿ`, and for every multiset `x` on `[0, 1]` of size `n`, `∑ h (x) ∈ A` and
`Φ(1 ::ₘ x) = G (∑ h (x))`. -/
private theorem sizeForm (hQ1 : QuasiArithRepSeq) (hR : ∀ m, Fill m → ∃ v, SMIPAt C I m v)
    (hI2 : AxiomI2aSM C I) (hI3 : AxiomI3aSM C I) {n : ℕ} (hn : 3 ≤ n) :
    ∃ h G : ℝ → ℝ, ContinuousOn h (Icc 0 1) ∧ StrictMonoOn h (Icc 0 1) ∧ h 0 = 0 ∧
      StrictMonoOn G ((fun p : Fin n → ℝ => ∑ i, h (p i)) '' {p | ∀ i, p i ∈ Icc (0 : ℝ) 1}) ∧
      ∀ x : Multiset ℝ, (∀ y ∈ x, y ∈ Icc (0 : ℝ) 1) → Multiset.card x = n →
        (x.map h).sum ∈
          (fun p : Fin n → ℝ => ∑ i, h (p i)) '' {p | ∀ i, p i ∈ Icc (0 : ℝ) 1} ∧
        phi C I (1 ::ₘ x) = G (x.map h).sum := by
  set S := Icc (0 : ℝ) 1 with hS
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have hreal : ∀ p : Fin n → ℝ, (∀ i, p i ∈ S) →
      ∃ v, SMIPAt C I (1 ::ₘ Finset.univ.val.map p) v := fun p hp =>
    hR _ (fill_one_cons fun y hy => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
      exact hp i)
  have hupd : ∀ (p : Fin n → ℝ) (i : Fin n) (a : ℝ), (∀ j, p j ∈ S) → a ∈ S →
      ∀ j, Function.update p i a j ∈ S := by
    intro p i a hp ha j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]; exact ha
    · rw [Function.update_of_ne hj]; exact hp j
  set Φn : (Fin n → ℝ) → ℝ := fun p => phi C I (1 ::ₘ Finset.univ.val.map p) with hΦn
  -- continuity, (I2a)
  have hcont : ContinuousOn Φn {p | ∀ i, p i ∈ S} := by
    refine Metric.continuousOn_iff.2 fun p hp ε hε => ?_
    obtain ⟨δ, hδ, H⟩ := hI2.2 _ _ (phi_spec (hreal p hp)) ε hε
    refine ⟨δ, hδ, fun q hq hqp => ?_⟩
    rw [Real.dist_eq]
    refine H _ _ (phi_spec (hreal q hq)) ⟨1 :: List.ofFn p, 1 :: List.ofFn q, ?_, ?_, ?_⟩
    · rw [Fin.univ_val_map]; rfl
    · rw [Fin.univ_val_map]; rfl
    · refine List.Forall₂.cons (by simpa using hδ) (forall₂_ofFn _ p q fun i => ?_)
      have := (dist_pi_lt_iff hδ).1 hqp i
      rwa [Real.dist_eq, abs_sub_comm] at this
  -- strictly increasing in each entry, (I2a)
  have hmono : ∀ (i : Fin n) (x : Fin n → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → a ∈ S → b ∈ S →
      a < b → Φn (Function.update x i a) < Φn (Function.update x i b) := by
    intro i x a b hx ha hb hab
    have ra := hreal _ (hupd x i a hx ha)
    have rb := hreal _ (hupd x i b hx hb)
    simp only [Φn, cons_map_update] at ra rb ⊢
    exact phi_lt hI2 ra rb hab
  -- independent in each entry, (I3a)
  have hind : ∀ (i : Fin n) (x y : Fin n → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → (∀ j, y j ∈ S) →
      a ∈ S → b ∈ S →
      (Φn (Function.update x i a) < Φn (Function.update y i a) ↔
        Φn (Function.update x i b) < Φn (Function.update y i b)) := by
    intro i x y a b hx hy ha hb
    have r₁ := hreal _ (hupd x i a hx ha)
    have r₂ := hreal _ (hupd y i a hy ha)
    have r₁' := hreal _ (hupd x i b hx hb)
    have r₂' := hreal _ (hupd y i b hy hb)
    simp only [Φn, cons_map_update] at r₁ r₂ r₁' r₂' ⊢
    exact hI3 _ _ a b _ _ _ _ (by simp) (phi_spec r₁) (phi_spec r₂) (phi_spec r₁')
      (phi_spec r₂')
  obtain ⟨f, F, hf, hFc, hFm, hrep⟩ := hQ1 n hn S ordConnected_Icc Φn hcont hmono hind
  -- symmetric
  have hsymm : ∀ x : Fin n → ℝ, (∀ i, x i ∈ S) → ∀ σ : Equiv.Perm (Fin n),
      F (∑ i, f i (x (σ i))) = F (∑ i, f i (x i)) := by
    intro x hx σ
    have e₁ := hrep x hx
    have e₂ := hrep (fun i => x (σ i)) fun i => hx _
    rw [← e₁, ← e₂]
    simp only [Φn]
    rw [show (fun i => x (σ i)) = x ∘ σ from rfl, ← Multiset.map_map,
      Multiset.map_univ_val_equiv]
  obtain ⟨h, G, hhc, hhm, hh0, -, hGm, hrep₂⟩ :=
    sumForm_common_generator (by omega) h0S hf hFc hFm hsymm
  refine ⟨h, G, hhc, hhm, hh0, hGm, fun x hx hcard => ?_⟩
  obtain ⟨p, rfl⟩ := exists_point hcard
  have hp : ∀ i, p i ∈ S := fun i => hx _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have hsum : ((Finset.univ.val.map p).map h).sum = ∑ i, h (p i) := by
    rw [Multiset.map_map]; rfl
  rw [hsum]
  exact ⟨⟨p, hp, rfl⟩, by rw [← hrep₂ p hp, ← hrep p hp]⟩

/-- **Level one at every size `n ≥ 3` with one generator**: the generator of the size 3 serves
at every size.  Jensen pairs of the generator `f` of the size 3 are Jensen pairs of the generator
`g` of the size `n` (`{x, y, 0}` against `{z, z, 0}`, with `n − 3` more zeros by (I4b)), so U4
(`jensen_pairs_unique`) gives `g = a f` on `[0, 1]` with `a > 0`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hR`: every filled profile is realised
* `hI2`: (I2a)
* `hI3`: (I3a)
* `hI4`: (I4b)

The result is the existence of `f`, continuous and strictly increasing on `[0, 1]` with
`f 0 = 0`, such that for every `n ≥ 3` there are `H` and a set `A` with `H` strictly increasing on
`A` and, for every multiset `x` on `[0, 1]` of size `n`, `∑ f (x) ∈ A` and
`Φ(1 ::ₘ x) = H (∑ f (x))`. -/
private theorem sizeForm_common (hQ1 : QuasiArithRepSeq)
    (hR : ∀ m, Fill m → ∃ v, SMIPAt C I m v) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧ f 0 = 0 ∧
      ∀ n, 3 ≤ n → ∃ (H : ℝ → ℝ) (A : Set ℝ), StrictMonoOn H A ∧
        ∀ x : Multiset ℝ, (∀ y ∈ x, y ∈ Icc (0 : ℝ) 1) → Multiset.card x = n →
          (x.map f).sum ∈ A ∧ phi C I (1 ::ₘ x) = H (x.map f).sum := by
  set S := Icc (0 : ℝ) 1 with hS
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have h1S : (1 : ℝ) ∈ S := ⟨zero_le_one, le_rfl⟩
  have hzeros : ∀ (w : Multiset ℝ) (j : ℕ), (∀ y ∈ w, y ∈ S) →
      ∀ y ∈ w + Multiset.replicate j 0, y ∈ S := by
    intro w j hw y hy
    rcases Multiset.mem_add.1 hy with hy | hy
    · exact hw y hy
    · rw [Multiset.eq_of_mem_replicate hy]; exact h0S
  have hpad : ∀ (w : Multiset ℝ) (j : ℕ), (∀ y ∈ w, y ∈ S) →
      phi C I (1 ::ₘ (w + Multiset.replicate j 0)) = phi C I (1 ::ₘ w) := by
    intro w j hw
    rw [← Multiset.cons_add]
    exact phi_add_zeros hR hI4 (fill_one_cons hw) j
  obtain ⟨f, G₃, hfc, hfm, hf0, -, hrep₃⟩ := sizeForm hQ1 hR hI2 hI3 le_rfl
  refine ⟨f, hfc, hfm, hf0, fun n hn => ?_⟩
  obtain ⟨g, G, hgc, hgm, hg0, hGm, hrep⟩ := sizeForm hQ1 hR hI2 hI3 hn
  -- Jensen pairs of `f` are Jensen pairs of `g`
  have hpair : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, f x + f y = 2 * f z → g x + g y = 2 * g z := by
    intro x hx y hy z hz hxyz
    have hmx : ∀ w ∈ x ::ₘ y ::ₘ ({0} : Multiset ℝ), w ∈ S := by
      simp only [Multiset.mem_cons, Multiset.mem_singleton]
      rintro w (rfl | rfl | rfl) <;> assumption
    have hmz : ∀ w ∈ z ::ₘ z ::ₘ ({0} : Multiset ℝ), w ∈ S := by
      simp only [Multiset.mem_cons, Multiset.mem_singleton]
      rintro w (rfl | rfl | rfl) <;> assumption
    have e₃ : phi C I (1 ::ₘ x ::ₘ y ::ₘ ({0} : Multiset ℝ)) =
        phi C I (1 ::ₘ z ::ₘ z ::ₘ ({0} : Multiset ℝ)) := by
      rw [(hrep₃ _ hmx (by simp)).2, (hrep₃ _ hmz (by simp)).2]
      congr 1
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton, hf0]
      linarith
    have eₙ := hpad _ (n - 3) hmx
    rw [e₃, ← hpad _ (n - 3) hmz] at eₙ
    obtain ⟨ax, ex⟩ := hrep _ (hzeros _ (n - 3) hmx) (by simp; omega)
    obtain ⟨az, ez⟩ := hrep _ (hzeros _ (n - 3) hmz) (by simp; omega)
    rw [ex, ez] at eₙ
    have := hGm.injOn ax az eₙ
    simp only [Multiset.map_add, Multiset.map_cons, Multiset.map_singleton,
      Multiset.map_replicate, Multiset.sum_add, Multiset.sum_cons, Multiset.sum_singleton,
      Multiset.sum_replicate, hg0, smul_zero] at this
    linarith
  obtain ⟨a, ha⟩ := jensen_pairs_unique hfc hfm hf0 hgc hg0 hpair
  have ha0 : 0 < a := by
    have hg : 0 < g 1 := hg0 ▸ hgm h0S h1S one_pos
    have hf : 0 < f 1 := hf0 ▸ hfm h0S h1S one_pos
    rw [ha _ h1S] at hg
    exact pos_of_mul_pos_left hg hf.le
  refine ⟨fun u => G (a * u),
    {u | a * u ∈ (fun p : Fin n → ℝ => ∑ i, g (p i)) '' {p | ∀ i, p i ∈ S}},
    fun u hu v hv huv => hGm hu hv (mul_lt_mul_of_pos_left huv ha0), fun x hx hcx => ?_⟩
  have hsum : (x.map g).sum = a * (x.map f).sum := by
    rw [Multiset.map_congr rfl fun y hy => ha y (hx y hy), Multiset.sum_map_mul_left]
  obtain ⟨hA, e⟩ := hrep x hx hcx
  rw [hsum] at hA e
  exact ⟨hA, e⟩

/-- **Level one**: under Q1, (I2a), (I3a) and (I4b), with every filled profile realised, there is
`f`, continuous and strictly increasing on `[0, 1]` with `f 0 = 0`, such that for all multisets `x`,
`x'` on `[0, 1]`, `Φ(1 ::ₘ x) < Φ(1 ::ₘ x')` exactly when `∑ f(x) < ∑ f(x')`.  Two profiles of
any sizes are padded with zeros to one size `n ≥ 3` ((I4b)).

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hR`: every filled profile is realised
* `hI2`: (I2a)
* `hI3`: (I3a)
* `hI4`: (I4b)

The result is the existence of such an `f`. -/
theorem levelOne_lt_iff (hQ1 : QuasiArithRepSeq) (hR : ∀ m, Fill m → ∃ v, SMIPAt C I m v)
    (hI2 : AxiomI2aSM C I) (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧ f 0 = 0 ∧
      ∀ x x' : Multiset ℝ, (∀ y ∈ x, y ∈ Icc (0 : ℝ) 1) → (∀ y ∈ x', y ∈ Icc (0 : ℝ) 1) →
        (phi C I (1 ::ₘ x) < phi C I (1 ::ₘ x') ↔ (x.map f).sum < (x'.map f).sum) := by
  obtain ⟨f, hfc, hfm, hf0, hform⟩ := sizeForm_common hQ1 hR hI2 hI3 hI4
  set S := Icc (0 : ℝ) 1 with hS
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have hzeros : ∀ (w : Multiset ℝ) (j : ℕ), (∀ y ∈ w, y ∈ S) →
      ∀ y ∈ w + Multiset.replicate j 0, y ∈ S := by
    intro w j hw y hy
    rcases Multiset.mem_add.1 hy with hy | hy
    · exact hw y hy
    · rw [Multiset.eq_of_mem_replicate hy]; exact h0S
  have hpad1 : ∀ (w : Multiset ℝ) (j : ℕ), (∀ y ∈ w, y ∈ S) →
      phi C I (1 ::ₘ (w + Multiset.replicate j 0)) = phi C I (1 ::ₘ w) := by
    intro w j hw
    rw [← Multiset.cons_add]
    exact phi_add_zeros hR hI4 (fill_one_cons hw) j
  refine ⟨f, hfc, hfm, hf0, fun x x' hx hx' => ?_⟩
  obtain ⟨H, A, hHm, hrep⟩ := hform (Multiset.card x + Multiset.card x' + 3) (by omega)
  have hs : ∀ (w : Multiset ℝ) (j : ℕ),
      ((w + Multiset.replicate j 0).map f).sum = (w.map f).sum := by
    intro w j
    simp [hf0]
  obtain ⟨a₁, e₁⟩ := hrep (x + Multiset.replicate (Multiset.card x' + 3) 0)
    (hzeros _ _ hx) (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)
  obtain ⟨a₂, e₂⟩ := hrep (x' + Multiset.replicate (Multiset.card x + 3) 0)
    (hzeros _ _ hx') (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)
  rw [hs] at a₁ e₁ a₂ e₂
  rw [hpad1 _ _ hx] at e₁
  rw [hpad1 _ _ hx'] at e₂
  rw [e₁, e₂]
  exact hHm.lt_iff_lt a₁ a₂

/-! ### Every filled profile -/

/-- **The comparison of filled profiles**: with `f` as in `levelOne_lt_iff`,
`Φ(m) < Φ(m') ↔ ∑ f(m) < ∑ f(m')` for all filled `m`, `m'`.  The profiles are padded with zeros
to one size, each with at least one 0 ((I4b)); (I3a), with that 0 replaced by 1, moves the
comparison to level one.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hR`: every filled profile is realised
* `hI3`: (I3a)
* `hI4`: (I4b)
* `f`: the generator (implicit)
* `hf0`: `f 0 = 0`
* `hlev`: the comparison at level one with `f`
* `m`, `m'`: the two profiles (implicit)
* `hm`, `hm'`: they are filled

The result is `phi C I m < phi C I m' ↔ (m.map f).sum < (m'.map f).sum`. -/
theorem phi_lt_iff (hR : ∀ m, Fill m → ∃ v, SMIPAt C I m v) (hI3 : AxiomI3aSM C I)
    (hI4 : AxiomI4bSM C I) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hlev : ∀ x x' : Multiset ℝ, (∀ y ∈ x, y ∈ Icc (0 : ℝ) 1) →
      (∀ y ∈ x', y ∈ Icc (0 : ℝ) 1) →
      (phi C I (1 ::ₘ x) < phi C I (1 ::ₘ x') ↔ (x.map f).sum < (x'.map f).sum))
    {m m' : Multiset ℝ} (hm : Fill m) (hm' : Fill m') :
    phi C I m < phi C I m' ↔ (m.map f).sum < (m'.map f).sum := by
  set r₁ := m + Multiset.replicate (Multiset.card m') 0 with hr₁
  set r₂ := m' + Multiset.replicate (Multiset.card m) 0 with hr₂
  have hc : Multiset.card r₁ = Multiset.card r₂ := by
    simp only [hr₁, hr₂, Multiset.card_add, Multiset.card_replicate]; omega
  have hf₁ : Fill r₁ := fill_add_zeros hm _
  have hf₂ : Fill r₂ := fill_add_zeros hm' _
  have hz : ∀ (w : Multiset ℝ) (j : ℕ), (0 : ℝ) ::ₘ (w + Multiset.replicate j 0) =
      w + Multiset.replicate (j + 1) 0 := by
    intro w j
    rw [Multiset.replicate_succ, Multiset.add_cons]
  have hz₁ : Fill ((0 : ℝ) ::ₘ r₁) := by rw [hr₁, hz]; exact fill_add_zeros hm _
  have hz₂ : Fill ((0 : ℝ) ::ₘ r₂) := by rw [hr₂, hz]; exact fill_add_zeros hm' _
  have ho₁ : Fill ((1 : ℝ) ::ₘ r₁) := fill_one_cons hf₁.1
  have ho₂ : Fill ((1 : ℝ) ::ₘ r₂) := fill_one_cons hf₂.1
  have e₁ : phi C I ((0 : ℝ) ::ₘ r₁) = phi C I m := by
    rw [hr₁, hz]; exact phi_add_zeros hR hI4 hm _
  have e₂ : phi C I ((0 : ℝ) ::ₘ r₂) = phi C I m' := by
    rw [hr₂, hz]; exact phi_add_zeros hR hI4 hm' _
  have hs : ∀ (w : Multiset ℝ) (j : ℕ),
      ((w + Multiset.replicate j 0).map f).sum = (w.map f).sum := by
    intro w j
    simp [hf0]
  have h3 := hI3 r₁ r₂ 0 1 _ _ _ _ hc (phi_spec (hR _ hz₁)) (phi_spec (hR _ hz₂))
    (phi_spec (hR _ ho₁)) (phi_spec (hR _ ho₂))
  rw [e₁, e₂] at h3
  rw [h3, hlev r₁ r₂ hf₁.1 hf₂.1, hr₁, hr₂, hs, hs]

/-- **Equal sums give equal powers**: with `f` as in `levelOne_lt_iff`, filled profiles with the
same sum `∑ f` have the same power.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hR`: every filled profile is realised
* `hI3`: (I3a)
* `hI4`: (I4b)
* `f`: the generator (implicit)
* `hf0`: `f 0 = 0`
* `hlev`: the comparison at level one with `f`
* `m`, `m'`: the two profiles (implicit)
* `hm`, `hm'`: they are filled
* `he`: `∑ f(m) = ∑ f(m')`

The result is `phi C I m = phi C I m'`. -/
theorem phi_eq_of_sum (hR : ∀ m, Fill m → ∃ v, SMIPAt C I m v) (hI3 : AxiomI3aSM C I)
    (hI4 : AxiomI4bSM C I) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hlev : ∀ x x' : Multiset ℝ, (∀ y ∈ x, y ∈ Icc (0 : ℝ) 1) →
      (∀ y ∈ x', y ∈ Icc (0 : ℝ) 1) →
      (phi C I (1 ::ₘ x) < phi C I (1 ::ₘ x') ↔ (x.map f).sum < (x'.map f).sum))
    {m m' : Multiset ℝ} (hm : Fill m) (hm' : Fill m') (he : (m.map f).sum = (m'.map f).sum) :
    phi C I m = phi C I m' := by
  have h₁ := (phi_lt_iff hR hI3 hI4 hf0 hlev hm hm').not
  have h₂ := (phi_lt_iff hR hI3 hI4 hf0 hlev hm' hm).not
  rw [he] at h₁ h₂
  exact le_antisymm (not_lt.1 (h₂.2 (lt_irrefl _))) (not_lt.1 (h₁.2 (lt_irrefl _)))

/-! ### The outer function -/

/-- `n` copies of `c ∈ (0, 1]` form a filled profile, for `n ≥ 1`.

* `n`: the number of copies (implicit)
* `c`: the entry (implicit)
* `hn`: `1 ≤ n`
* `hc0`: `0 < c`
* `hc1`: `c ≤ 1`

The result is `Fill (replicate n c)`. -/
theorem fill_replicate {n : ℕ} {c : ℝ} (hn : 1 ≤ n) (hc0 : 0 < c) (hc1 : c ≤ 1) :
    Fill (Multiset.replicate n c) :=
  ⟨fun y hy => (Multiset.eq_of_mem_replicate hy) ▸ ⟨hc0.le, hc1⟩,
    c, Multiset.mem_replicate.2 ⟨by omega, rfl⟩, hc0⟩

/-- `n` copies of `c` and of `c'` are near when `c` and `c'` are.

* `n`: the number of copies
* `c`, `c'`: the entries
* `δ`: the bound (implicit)
* `h`: `|c − c'| < δ`

The result is `NearProfile δ (replicate n c) (replicate n c')`. -/
theorem near_replicate (n : ℕ) (c c' : ℝ) {δ : ℝ} (h : |c - c'| < δ) :
    NearProfile δ (Multiset.replicate n c) (Multiset.replicate n c') := by
  refine ⟨List.replicate n c, List.replicate n c', rfl, rfl, ?_⟩
  induction n with
  | zero => exact List.Forall₂.nil
  | succ n ih => exact List.Forall₂.cons h ih

/-- **Every positive sum is the sum of a filled profile `replicate N c`** with `0 < c < 1`, for a
generator `f` continuous and strictly increasing on `[0, 1]` with `f 0 = 0`.

* `f`: the generator (implicit)
* `hfc`: `f` is continuous on `[0, 1]`
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `u`: the sum (implicit)
* `hu`: `0 < u`

The result is the existence of `N ≥ 1` and `c ∈ (0, 1)` with `N f(c) = u`. -/
theorem exists_replicate {f : ℝ → ℝ} (hfc : ContinuousOn f (Icc 0 1))
    (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0) {u : ℝ} (hu : 0 < u) :
    ∃ (N : ℕ) (c : ℝ), 1 ≤ N ∧ 0 < c ∧ c < 1 ∧ (N : ℝ) * f c = u := by
  have h0S : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1S : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hf1 : 0 < f 1 := hf0 ▸ hfm h0S h1S one_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (u / f 1)
  have hN1 : 1 ≤ N := by
    by_contra h
    have : N = 0 := by omega
    rw [this, Nat.cast_zero] at hN
    exact absurd hN (not_lt.2 (div_pos hu hf1).le)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have huN : u / N < f 1 := by
    rw [div_lt_iff₀ hNpos]
    rw [div_lt_iff₀ hf1] at hN
    linarith
  obtain ⟨c, hc, hfc'⟩ := intermediate_value_Icc zero_le_one hfc
    (show u / N ∈ Icc (f 0) (f 1) from ⟨by rw [hf0]; exact (div_pos hu hNpos).le, huN.le⟩)
  have hc0 : 0 < c := by
    rcases hc.1.lt_or_eq with h | h
    · exact h
    · rw [← h, hf0] at hfc'
      exact absurd hfc' (div_pos hu hNpos).ne
  have hc1 : c < 1 := by
    rcases hc.2.lt_or_eq with h | h
    · exact h
    · rw [h] at hfc'
      exact absurd hfc' huN.ne'
  refine ⟨N, c, hN1, hc0, hc1, ?_⟩
  rw [hfc']
  field_simp

/-- **The separable form on the filled profiles**: under Q1 and (I1a) to (I4b), with every filled
profile realised, there are `f`, continuous and strictly increasing on `[0, 1]` with `f 0 = 0`
and `f 1 = 1`, and `F`, continuous and strictly increasing on `(0, ∞)`, such that every realised
filled profile `m` has the power `F (∑ f(m))`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hR`: every filled profile is realised
* `hI1`: (I1a)
* `hI2`: (I2a)
* `hI3`: (I3a)
* `hI4`: (I4b)

The result is the existence of such `f` and `F`. -/
theorem separable_of_fill (hQ1 : QuasiArithRepSeq) (hR : ∀ m, Fill m → ∃ v, SMIPAt C I m v)
    (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I) (hI3 : AxiomI3aSM C I)
    (hI4 : AxiomI4bSM C I) :
    ∃ f F : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧
      ContinuousOn F (Ioi 0) ∧ StrictMonoOn F (Ioi 0) ∧
      ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → Fill m → v = F (m.map f).sum := by
  classical
  obtain ⟨f₀, hfc₀, hfm₀, hf0₀, hlev₀⟩ := levelOne_lt_iff hQ1 hR hI2 hI3 hI4
  have h0S : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1S : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hα : 0 < f₀ 1 := hf0₀ ▸ hfm₀ h0S h1S one_pos
  -- the generator normalised to `f 1 = 1`
  set f : ℝ → ℝ := fun y => f₀ y / f₀ 1 with hfdef
  have hfc : ContinuousOn f (Icc 0 1) := hfc₀.div_const _
  have hfm : StrictMonoOn f (Icc 0 1) := fun a ha b hb hab =>
    div_lt_div_of_pos_right (hfm₀ ha hb hab) hα
  have hf0 : f 0 = 0 := by simp [hfdef, hf0₀]
  have hf1 : f 1 = 1 := div_self hα.ne'
  have hsumf : ∀ m : Multiset ℝ, (m.map f).sum = (m.map f₀).sum / f₀ 1 := by
    intro m
    rw [hfdef, Multiset.sum_map_div]
  have hlev : ∀ x x' : Multiset ℝ, (∀ y ∈ x, y ∈ Icc (0 : ℝ) 1) →
      (∀ y ∈ x', y ∈ Icc (0 : ℝ) 1) →
      (phi C I (1 ::ₘ x) < phi C I (1 ::ₘ x') ↔ (x.map f).sum < (x'.map f).sum) := by
    intro x x' hx hx'
    rw [hlev₀ x x' hx hx', hsumf, hsumf, div_lt_div_iff_of_pos_right hα]
  have hlt := fun {m m'} (hm : Fill m) (hm' : Fill m') =>
    phi_lt_iff hR hI3 hI4 hf0 hlev hm hm'
  have heq := fun {m m'} (hm : Fill m) (hm' : Fill m') =>
    phi_eq_of_sum hR hI3 hI4 hf0 hlev hm hm'
  -- the outer function
  set F : ℝ → ℝ := fun u =>
    if hu : ∃ m : Multiset ℝ, Fill m ∧ (m.map f).sum = u then phi C I hu.choose else 0 with hFdef
  have hF : ∀ m : Multiset ℝ, Fill m → F (m.map f).sum = phi C I m := by
    intro m hm
    have hu : ∃ w : Multiset ℝ, Fill w ∧ (w.map f).sum = (m.map f).sum := ⟨m, hm, rfl⟩
    simp only [hFdef]
    split_ifs
    exact heq hu.choose_spec.1 hm hu.choose_spec.2
  have hwit : ∀ u : ℝ, 0 < u → ∃ (N : ℕ) (c : ℝ), 1 ≤ N ∧ 0 < c ∧ c < 1 ∧
      Fill (Multiset.replicate N c) ∧ ((Multiset.replicate N c).map f).sum = u := by
    intro u hu
    obtain ⟨N, c, hN, hc0, hc1, hNc⟩ := exists_replicate hfc hfm hf0 hu
    refine ⟨N, c, hN, hc0, hc1, fill_replicate hN hc0 hc1.le, ?_⟩
    rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, hNc]
  have hFm : StrictMonoOn F (Ioi 0) := by
    intro u hu u' hu' huu'
    obtain ⟨N, c, -, -, -, hfill, hs⟩ := hwit u hu
    obtain ⟨N', c', -, -, -, hfill', hs'⟩ := hwit u' hu'
    rw [← hs, ← hs', hF _ hfill, hF _ hfill']
    exact (hlt hfill hfill').2 (by rw [hs, hs']; exact huu')
  refine ⟨f, F, hfc, hfm, hf0, hf1, ?_, hFm, fun m v hmv hm => ?_⟩
  · -- continuity, by the continuity of (I2a) at `replicate N c`
    intro u hu
    refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.2 fun ε hε => ?_)
    obtain ⟨N, c, hN, hc0, hc1, hfill, hs⟩ := hwit u hu
    obtain ⟨δ, hδ, H⟩ := hI2.2 _ _ (phi_spec (hR _ hfill)) ε hε
    set cl := max (c - δ / 2) (c / 2) with hcl
    set cr := min (c + δ / 2) ((c + 1) / 2) with hcr
    have hcl0 : 0 < cl := lt_max_of_lt_right (half_pos hc0)
    have hclc : cl < c := max_lt (by linarith) (by linarith)
    have hcrc : c < cr := lt_min (by linarith) (by linarith)
    have hcr1 : cr < 1 := min_lt_of_right_lt (by linarith)
    have hdistl : |c - cl| < δ := by
      rw [abs_of_pos (by linarith)]
      have : c - δ / 2 ≤ cl := le_max_left _ _
      linarith
    have hdistr : |c - cr| < δ := by
      rw [abs_of_neg (by linarith)]
      have : cr ≤ c + δ / 2 := min_le_left _ _
      linarith
    have hfilll : Fill (Multiset.replicate N cl) := fill_replicate hN hcl0 (by linarith)
    have hfillr : Fill (Multiset.replicate N cr) := fill_replicate hN (by linarith) hcr1.le
    have hvl := H _ _ (phi_spec (hR _ hfilll)) (near_replicate N c cl hdistl)
    have hvr := H _ _ (phi_spec (hR _ hfillr)) (near_replicate N c cr hdistr)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hsr : ∀ y, ((Multiset.replicate N y).map f).sum = N * f y := by
      intro y
      rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    have hcS : c ∈ Icc (0 : ℝ) 1 := ⟨hc0.le, hc1.le⟩
    have hclS : cl ∈ Icc (0 : ℝ) 1 := ⟨hcl0.le, by linarith⟩
    have hcrS : cr ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hcr1.le⟩
    have hul : N * f cl < u := by
      rw [← hs, hsr]
      exact mul_lt_mul_of_pos_left (hfm hclS hcS hclc) hNpos
    have hur : u < N * f cr := by
      rw [← hs, hsr]
      exact mul_lt_mul_of_pos_left (hfm hcS hcrS hcrc) hNpos
    have hposl : 0 < N * f cl :=
      mul_pos hNpos (hf0 ▸ hfm h0S hclS hcl0)
    refine ⟨min (u - N * f cl) (N * f cr - u), lt_min (by linarith) (by linarith),
      fun u' hu' => ?_⟩
    rw [Real.dist_eq] at hu' ⊢
    have hl : N * f cl < u' := by
      have := lt_of_lt_of_le hu' (min_le_left _ _)
      rw [abs_lt] at this
      linarith
    have hr : u' < N * f cr := by
      have := lt_of_lt_of_le hu' (min_le_right _ _)
      rw [abs_lt] at this
      linarith
    have hFu : F u = phi C I (Multiset.replicate N c) := by rw [← hs]; exact hF _ hfill
    have hFl : F (N * f cl) = phi C I (Multiset.replicate N cl) := by
      rw [← hsr]; exact hF _ hfilll
    have hFr : F (N * f cr) = phi C I (Multiset.replicate N cr) := by
      rw [← hsr]; exact hF _ hfillr
    have h₁ : F (N * f cl) < F u' := hFm hposl (hposl.trans hl) hl
    have h₂ : F u' < F (N * f cr) := hFm (hposl.trans hl) (hposl.trans (hl.trans hr)) hr
    rw [hFl] at h₁
    rw [hFr] at h₂
    rw [hFu]
    rw [abs_lt] at hvl hvr ⊢
    constructor <;> linarith [hvl.1, hvl.2, hvr.1, hvr.2]
  · rw [← phi_eq hI1 hmv, hF m hm]

/-! ### The level C realises the filled profiles; (C01) makes every profile filled -/

/-- **The level C realises every filled profile**, on the timed part: with the form
`SMGACForm` (`smFirstTheoremGACEnd`) and the values in `[0, 1]`
(`SMLeak.capv_mem_Icc_of_axioms`), the gadget `realise` realises it.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hQL`: Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: Q3 (`AdditiveOuter`)
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the end of the
  event
* `m`: the profile
* `hm`: `m` is filled

The result is `∃ v, SMIPAt C I m v`. -/
theorem realised_of_fill (hQL : QuasiArithRepLottery) (hAO : AdditiveOuter)
    (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C) (h4 : AxiomC4tSMEnd C)
    (h5 : AxiomC5aSMEnd C) (m : Multiset ℝ) (hm : Fill m) : ∃ v, SMIPAt C I m v := by
  obtain ⟨p, hpm⟩ := exists_point (rfl : Multiset.card m = Multiset.card m)
  have hp : ∀ j, p j ∈ Icc (0 : ℝ) 1 := fun j =>
    hm.1 _ (hpm ▸ Multiset.mem_map_of_mem p (Finset.mem_univ_val j))
  have hpos : ∃ j, 0 < p j := by
    obtain ⟨y, hy, hy0⟩ := hm.2
    rw [← hpm] at hy
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hy
    exact ⟨j, hy0⟩
  obtain ⟨v, hv⟩ := realise I (smFirstTheoremGACEnd hQL hAO C h1 h2 h3 h4 h5)
    (SMLeak.capv_mem_Icc_of_axioms h1 h2 h3 h4 h5) p hp hpos
  exact ⟨v, hpm ▸ hv.smIPAt⟩

/-- **A realised profile on `[0, 1]` is filled**, under (C2a): weak coverage gives a goal of
positive probability, whose value is not 0 by (C2a).

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `h2`: (C2a)
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hR`: `(m, v)` is realised
* `hm`: the entries of `m` lie in `[0, 1]`

The result is `Fill m`. -/
theorem fill_of_unit (h2 : AxiomC2aSM C) {m : Multiset ℝ} {v : ℝ} (hR : SMIPAt C I m v)
    (hm : ∀ y ∈ m, y ∈ Icc (0 : ℝ) 1) : Fill m := by
  refine ⟨hm, ?_⟩
  obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, -, hx, hcm, -⟩ := hR
  obtain ⟨g, hg, hp⟩ := hA.2.2 h hh x hx
  have hg' : g ∈ goals := by rw [hL] at hg; exact hg
  have hmem : σ.capv C h g x ∈ m := hcm ▸ Multiset.mem_coe.2 (List.mem_map_of_mem hg')
  have h0 : σ.capv C h g x ≠ 0 := fun h0 => (h2 σ h g x hA ⟨hh, hg⟩ hx).1 h0 hp
  exact ⟨_, hmem, lt_of_le_of_ne (hm _ hmem).1 (Ne.symm h0)⟩

/-- **(C01) makes every realised profile filled**, with (C2a).

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `h2`: (C2a)
* `h01`: (C01)
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hR`: `(m, v)` is realised

The result is `Fill m`. -/
theorem fill_of_smIPAt (h2 : AxiomC2aSM C) (h01 : AxiomC01SM C) {m : Multiset ℝ} {v : ℝ}
    (hR : SMIPAt C I m v) : Fill m := by
  refine fill_of_unit h2 hR fun y hy => ?_
  obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, -, hx, rfl, -⟩ := hR
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hy)
  exact h01 σ h g x hA ⟨hh, by rw [hL]; exact hg⟩ hx

/-- **The separable form on the profiles in `[0, 1]`, without (C01)**: under Q1 for sequences
and for lotteries, Q3, the level C and (I1a) to (I4b), every realised profile with its entries in
`[0, 1]` has the power `F (∑ f(m))`, with `f` continuous and strictly increasing on `[0, 1]`,
`f 0 = 0`, `f 1 = 1`, and `F` continuous and strictly increasing on `(0, ∞)`.  These profiles
include those of the timed part; the leak `SMLeak.leakC` adds only profiles outside `[0, 1]`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hQ1`: Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: Q3 (`AdditiveOuter`)
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the end of the
  event
* `hI1`, `hI2`, `hI3`, `hI4`: (I1a), (I2a), (I3a) and (I4b)

The result is the existence of such `f` and `F`. -/
theorem separable_on_unit (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) :
    ∃ f F : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧ StrictMonoOn f (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧
      ContinuousOn F (Ioi 0) ∧ StrictMonoOn F (Ioi 0) ∧
      ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → (∀ y ∈ m, y ∈ Icc (0 : ℝ) 1) →
        v = F (m.map f).sum := by
  obtain ⟨f, F, hfc, hfm, hf0, hf1, hFc, hFm, hv⟩ :=
    separable_of_fill hQ1 (realised_of_fill hQL hAO h1 h2 h3 h4 h5) hI1 hI2 hI3 hI4
  exact ⟨f, F, hfc, hfm, hf0, hf1, hFc, hFm, fun m v hR hm => hv m v hR (fill_of_unit h2 hR hm)⟩

/-- **The separable form of the level I with (C01)**: the hypotheses of
`SMFirstTheoremIPSepC01` give `SMIPSeparable` (the proof of that claim, in
`SMIPC01Claim.lean`).

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hQ1`: Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: Q3 (`AdditiveOuter`)
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the end of the
  event
* `h01`: (C01)
* `hI1`, `hI2`, `hI3`, `hI4`: (I1a), (I2a), (I3a) and (I4b)

The result is `SMIPSeparable C I`. -/
theorem separable_of_C01 (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (h01 : AxiomC01SM C) (hI1 : AxiomI1aSM C I)
    (hI2 : AxiomI2aSM C I) (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) :
    SMIPSeparable C I := by
  obtain ⟨f, F, hfc, hfm, hf0, -, hFc, hFm, hv⟩ :=
    separable_on_unit hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4
  exact ⟨f, F, hfm, hfc, hf0, hFc, hFm, fun m v hR => hv m v hR (fill_of_smIPAt h2 h01 hR).1⟩

/-! ### The logarithmic form, with static race products -/

/-- The sum of a generator over a filled profile is positive.

* `f`: the generator (implicit)
* `hfm`: `f` is strictly increasing on `[0, 1]`
* `hf0`: `f 0 = 0`
* `m`: the profile (implicit)
* `hm`: `m` is filled

The result is `0 < (m.map f).sum`. -/
theorem sum_pos_of_fill {f : ℝ → ℝ} (hfm : StrictMonoOn f (Icc 0 1)) (hf0 : f 0 = 0)
    {m : Multiset ℝ} (hm : Fill m) : 0 < (m.map f).sum := by
  have h0S : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨y, hy, hy0⟩ := hm.2
  rw [← Multiset.cons_erase hy, Multiset.map_cons, Multiset.sum_cons]
  have hfy : 0 < f y := hf0 ▸ hfm h0S (hm.1 y hy) hy0
  have hrest : 0 ≤ ((m.erase y).map f).sum := Multiset.sum_nonneg fun z hz => by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    have hwS := hm.1 w (Multiset.mem_of_mem_erase hw)
    exact hf0 ▸ hfm.monotoneOn h0S hwS hwS.1
  linarith

end Form

end SMIPC01

/-- **Static race products realise the multiples of the filled profiles**: for every profile `m`
on `[0, 1]` with a positive entry and every `k ≥ 1`, a static pair (`StaticPairSM`) with a counted
human `h` has at `x₁` the power of a realisation of `m`, for `μ h` at `x₂` that of a realisation
of `k` ones, and at `(x₁, x₂, fresh)` in the race product that of a realisation of `k • m` (each
entry `k` times).  Every capability object with the form `SMGACForm` and values in `[0, 1]` on
the timed part has them (`smStaticMultiples`, `SMIPC01Race.lean`).

* `C`: the capability object over ℝ
* `I`: the individual power object over ℝ

The result is that proposition. -/
def SMStaticMultiples (C : GACObject ℝ) (I : IPObject ℝ) : Prop :=
  ∀ (m : Multiset ℝ), (∀ y ∈ m, y ∈ Set.Icc (0 : ℝ) 1) → (∃ y ∈ m, 0 < y) →
    ∀ k : ℕ, 1 ≤ k →
      ∃ (σ₁ σ₂ : TimedSit ℝ) (μ : σ₁.S.M → σ₂.S.M) (κ : σ₂.S.M → σ₁.S.M) (h : σ₁.S.M)
        (x₁ : σ₁.X) (x₂ : σ₂.X), StaticPairSM σ₁ σ₂ μ κ x₁ x₂ ∧ h ∈ σ₁.humans ∧
        SMIPAt C I m (σ₁.ipv I h x₁) ∧
        SMIPAt C I (Multiset.replicate k 1) (σ₂.ipv I (μ h) x₂) ∧
        SMIPAt C I (k • m) ((σ₁.par σ₂ μ κ).ipv I h (x₁, x₂, .fresh))

namespace SMIPC01

section Log

variable {C : GACObject ℝ} {I : IPObject ℝ}

/-- **The logarithmic form on the filled profiles**: with every filled profile realised and the
static multiples (`SMStaticMultiples`), (I7-S) gives `F (k u) = F u + F k` for the outer
function of `separable_of_fill`, every `u > 0` and every natural `k ≥ 1`; Q3
(`logOuter_of_multipliers_one`) gives `F u = λ log₂ u` on `[1, ∞)`, and the same equation with
`k u ≥ 1` on `(0, 1)`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `hQ1`: Q1 for sequences (`QuasiArithRepSeq`)
* `hAO`: Q3 (`AdditiveOuter`)
* `hR`: every filled profile is realised
* `hI1`, `hI2`, `hI3`, `hI4`: (I1a), (I2a), (I3a) and (I4b)
* `hI7`: (I7-S)
* `hS`: the static multiples

The result is the existence of `λ > 0` and `φ`, continuous and strictly increasing on `[0, 1]`
with `φ 0 = 0` and `φ 1 = 1`, such that every realised filled profile `m` has the power
`λ log₂ ∑ φ(m)`. -/
theorem logForm_of_static (hQ1 : QuasiArithRepSeq) (hAO : AdditiveOuter)
    (hR : ∀ m, Fill m → ∃ v, SMIPAt C I m v) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I)
    (hS : SMStaticMultiples C I) :
    ∃ (lam : ℝ) (φ : ℝ → ℝ), 0 < lam ∧ ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧
      φ 0 = 0 ∧ φ 1 = 1 ∧
      ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → Fill m →
        v = lam * Real.logb 2 (m.map φ).sum := by
  obtain ⟨f, F, hfc, hfm, hf0, hf1, hFc, hFm, hv⟩ := separable_of_fill hQ1 hR hI1 hI2 hI3 hI4
  have hsr : ∀ (N : ℕ) (c : ℝ), ((Multiset.replicate N c).map f).sum = N * f c := by
    intro N c
    rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
  have hmul : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, 0 < y → F (k * y) = F y + F k := by
    intro k hk y hy
    obtain ⟨N, c, hN, hc0, hc1, hNc⟩ := exists_replicate hfc hfm hf0 hy
    have hm : Fill (Multiset.replicate N c) := fill_replicate hN hc0 hc1.le
    obtain ⟨σ₁, σ₂, μ, κ, h, x₁, x₂, hP, hh, r₁, r₂, r₃⟩ := hS _ hm.1 hm.2 k hk
    have hkm : Fill (k • Multiset.replicate N c) := by
      refine ⟨fun z hz => hm.1 z (Multiset.mem_of_mem_nsmul hz), ?_⟩
      obtain ⟨z, hz, hz0⟩ := hm.2
      exact ⟨z, Multiset.mem_nsmul.2 ⟨by omega, hz⟩, hz0⟩
    have v₁ := hv _ _ r₁ hm
    have v₂ := hv _ _ r₂ (fill_replicate hk one_pos le_rfl)
    have v₃ := hv _ _ r₃ hkm
    rw [hsr, hNc] at v₁
    rw [hsr, hf1, mul_one] at v₂
    rw [Multiset.map_nsmul, Multiset.sum_nsmul, hsr, hNc, nsmul_eq_mul] at v₃
    rw [← v₁, ← v₂, ← v₃]
    exact hI7 σ₁ σ₂ μ κ h x₁ x₂ hP hh
  have hIci : Ici (1 : ℝ) ⊆ Ioi 0 := fun y hy => mem_Ioi.2 (zero_lt_one.trans_le (mem_Ici.1 hy))
  obtain ⟨lam, hlam, hlog⟩ := logOuter_of_multipliers_one hAO (hFc.mono hIci) (hFm.mono hIci)
    fun k hk y hy => hmul k hk y (zero_lt_one.trans_le hy)
  have hlogpos : ∀ u : ℝ, 0 < u → F u = lam * Real.logb 2 u := by
    intro u hu
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / u)
    have hkpos : (0 : ℝ) < k := (one_div_pos.2 hu).trans hk
    have hk1 : 1 ≤ k := by exact_mod_cast hkpos
    have hku : 1 ≤ k * u := by
      rw [div_lt_iff₀ hu] at hk
      linarith
    have e := hmul k hk1 u hu
    rw [hlog _ hku, hlog (k : ℝ) (by exact_mod_cast hk1),
      Real.logb_mul hkpos.ne' hu.ne', mul_add] at e
    linarith
  refine ⟨lam, f, hlam, hfc, hfm, hf0, hf1, fun m v hmv hm => ?_⟩
  rw [hv m v hmv hm, hlogpos _ (sum_pos_of_fill hfm hf0 hm)]

end Log

end SMIPC01

open SMIPC01

/-- **The first theorem of the level I with (C01) and static multiples** (ruling 112, a variant
of `SMFirstTheoremIPC01` with the further hypothesis `SMStaticMultiples`). **Status**: [proved]
(`smFirstTheoremIPC01Static`).

The claim has no parameters. Inside it, the named hypotheses Q1 for sequences and for lotteries
and Q3 are arguments (rule 8a); for every capability object `C` and individual power object `I`
over ℝ, the hypotheses are those of `SMFirstTheoremIPC01` and `SMStaticMultiples C I`.

The result is that proposition: under them, `I` has `SMIPLogForm`, and `SMIPLogFormConvex` if
(I5a) holds as well. -/
def SMFirstTheoremIPC01Static : Prop :=
  QuasiArithRepSeq → QuasiArithRepLottery → AdditiveOuter →
  ∀ (C : GACObject ℝ) (I : IPObject ℝ),
    AxiomC1cSM C → AxiomC2aSM C → AxiomC3tSM C → AxiomC4tSMEnd C → AxiomC5aSMEnd C →
    AxiomC01SM C → AxiomI1aSM C I → AxiomI2aSM C I → AxiomI3aSM C I → AxiomI4bSM C I →
    AxiomI7SSM I → SMStaticMultiples C I →
    SMIPLogForm C I ∧ (AxiomI5aSM C I → SMIPLogFormConvex C I)

/-- **The first theorem of the level I with (C01) and static multiples** [proved]: the level C
realises every filled profile (`realised_of_fill`), (C01) makes every realised profile filled
(`fill_of_smIPAt`), and `logForm_of_static` gives the logarithmic form; with (I5a), a spreading
transfer `{x, y}` to `{x − δ, y + δ}` within `[0, 1]` raises `∑ φ`, so `φ` is strictly convex
(F7, `strictConvexOn_Icc_of_transfer`).

It has no parameters; the result is the claim `SMFirstTheoremIPC01Static`. -/
theorem smFirstTheoremIPC01Static : SMFirstTheoremIPC01Static := by
  intro hQ1 hQL hAO C I h1 h2 h3 h4 h5 h01 hI1 hI2 hI3 hI4 hI7 hS
  have hR := realised_of_fill (I := I) hQL hAO h1 h2 h3 h4 h5
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hv⟩ :=
    logForm_of_static hQ1 hAO hR hI1 hI2 hI3 hI4 hI7 hS
  have hmono : StrictMonoOn (fun y : ℝ => lam * Real.logb 2 y) (Ioi 0) := fun a ha b _ hab =>
    mul_lt_mul_of_pos_left (Real.logb_lt_logb one_lt_two ha hab) hlam
  have hform : SMIPSumForm C I φ fun y => lam * Real.logb 2 y :=
    ⟨hφc, hφ0, continuousOn_const.mul (Real.continuousOn_logb.mono fun y hy => ne_of_gt hy),
      hmono, fun m v hmv => hv m v hmv (fill_of_smIPAt h2 h01 hmv)⟩
  refine ⟨⟨lam, φ, hlam, hφm, hφ1, hform⟩, fun hI5 => ⟨lam, φ, hlam, hφm, hφ1, ?_, hform⟩⟩
  refine strictConvexOn_Icc_of_transfer hφc fun x y δ hxy hδ hx hy => ?_
  have hx0 : 0 < x := by linarith
  have hfill₁ : Fill (x ::ₘ y ::ₘ (0 : Multiset ℝ)) := by
    refine ⟨fun z hz => ?_, y, by simp, by linarith⟩
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  have hfill₂ : Fill ((x - δ) ::ₘ (y + δ) ::ₘ (0 : Multiset ℝ)) := by
    refine ⟨fun z hz => ?_, y + δ, by simp, by linarith⟩
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩
  obtain ⟨v₁, r₁⟩ := hR _ hfill₁
  obtain ⟨v₂, r₂⟩ := hR _ hfill₂
  have hlt := hI5 0 x y δ v₁ v₂ hxy hδ r₁ r₂
  rw [hv _ _ r₁ hfill₁, hv _ _ r₂ hfill₂] at hlt
  have hs₁ := sum_pos_of_fill hφm hφ0 hfill₁
  have hs₂ := sum_pos_of_fill hφm hφ0 hfill₂
  have e₁ : (Multiset.map φ (x ::ₘ y ::ₘ (0 : Multiset ℝ))).sum = φ x + φ y := by simp
  have e₂ : (Multiset.map φ ((x - δ) ::ₘ (y + δ) ::ₘ (0 : Multiset ℝ))).sum =
      φ (x - δ) + φ (y + δ) := by simp
  rw [e₁, e₂] at hlt
  rw [e₁] at hs₁
  rw [e₂] at hs₂
  exact (hmono.lt_iff_lt hs₁ hs₂).1 hlt

end SafeAgents
