import SafeAgents.Power.Axioms.FirstIP

/-!
# Steps U12 and U13 of `FirstTheoremIP7S`: profiles, zeros, the form at level one, equality
# under replacement, the levels

Steps U12 and U13 of `notes/phase-a-ip-findings.md`, Section 7: the steps P1 to P5 of its
Section 6, as lemmas for the proof of `FirstTheoremIP7S` (step U14), on the Round domain
`roundDomain ℝ` under the readings (C2a), (C3), (C4a) and (C5a) of the level C; P3 takes the
named hypothesis Q1 (`QuasiArithRepSeq`) as an argument (rule 8a). `S` is `[0, γ_C]`
(`Icc 0 (gacGap C)`), `V₀ = S ∪ {1}` is `gacValues C`.

* **The dependence** `ip7SPhi` (`Φ`): the power of a realised profile, and 0 elsewhere;
  `ip7SPhi_ipAt` (a realised profile has the power `Φ`), `ip7SPhi_eq` (and only that one, by
  (I1a)); `ip7SPsi` (`ψ k = Φ(1ᵏ)`).
* **P1, profiles**: `ip7S_realised_iff` (the realised profiles are those that contain 1 and lie
  on `V₀`, by `LemmaV4`) and `ip7S_realised_iff_replicate` (they are the `1ᵏ + x` with `k ≥ 1`
  and `x` on `S`); `ip7SPhi_lt`, the monotonicity of (I2a) for `Φ`.
* **P2, zeros**: `ip7S_ipAt_zero_cons` (an entry 0 added to a realised profile keeps the power:
  `addGoal` with the empty target, `GACSim.addGoal`, (C2a) and (I4a)), so (I4b) holds
  (`ip7S_axiomI4b`); `ip7SPhi_zero_cons`, `ip7S_ipAt_add_zeros`, `ip7SPhi_add_zeros`.
* **P3, the form at level one** (step U13): `ip7SPhi_levelOne`: there are `f`, continuous and
  strictly increasing on `S` with `f 0 = 0`, and `F₁`, continuous and strictly increasing on
  `[0, ∞)`, with `Φ(1 ::ₘ x) = F₁(∑ f(x))` for every multiset `x` on `S`; Q1 and U5
  (`sumForm_common_generator`) at every size `n ≥ 3`, U4 (`jensen_pairs_unique`) for one
  generator. With `ip7S_realised_one_cons` (P1 at level one) and `ip7SPhi_one_cons_add_zeros`
  (P2 at level one).
* **P4, equality under replacement**: `ip7SPhi_replace`, from (I3a) in both orders, for
  profiles of any sizes (matched by zeros, P2).
* **P5, the levels**: `ip7SPhi_nsmul` (`Φ(k • m) = Φ(m) + ψ(k)`, (I7-S) at the product of R3
  with R4, `LemmaV5`), `ip7SPsi_one`, `ip7SPsi_mul`, `ip7SPsi_lt_succ`, `ip7SPsi_strictMonoOn`.

**Status**: proved in Lean, with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`). Of the hypotheses of `FirstTheoremIP7S`, (C1a), (C6a) are not used here; P3
does not use (I7-S).

**Departures from the note.** P4 is proved for profiles of any sizes: the zeros of P2 that the
note adds by hand are added inside the lemma. P5 adds `ψ k < ψ (k + 1)` for `k ≥ 1` and its
consequence `StrictMonoOn ψ [1, ∞)`; `ψ 0 = Φ 0 = 0` is a value outside the realised profiles.
In P3 the generator is made common by U5 (two entries exchanged) instead of the mean over the
cyclic shifts, and of the glue only its direction from the size 3 to the size `n` is used (U4's
hypothesis). `F₁` is not glued from the outer functions of the sizes: `F₁ u` is `Φ(1 ::ₘ x)`
for any multiset `x` on `S` with `∑ f(x) = u`, well defined because two such profiles, padded
with zeros to one size `n ≥ 3`, have equal powers; it is strictly increasing for the same
reason, and continuous since on `[0, n f(γ_C)]` it is the outer function of the size `n`.
-/

namespace SafeAgents

open Set

section IP7S

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ}

/-! ### The dependence `Φ` and P1: the realised profiles -/

open Classical in
/-- **The dependence `Φ` of individual power on the profile** (`notes/phase-a-ip-findings.md`,
Section 6, P1): the power of a profile `m` realised on the Round domain (`IPAt`), chosen if `m`
is realised, and 0 otherwise. With (I1a) the power of a realised profile is unique
(`ip7SPhi_eq`).

* `C`: the capability object (level C) on the Round domain over ℝ
* `I`: the individual power object (level I) on the Round domain over ℝ
* `m`: the profile

The result is a real number, `Φ(m)`. -/
noncomputable def ip7SPhi (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (m : Multiset ℝ) : ℝ :=
  if h : ∃ v, IPAt C I (roundDomain ℝ) m v then h.choose else 0

/-- **The levels `ψ`** (`notes/phase-a-ip-findings.md`, Section 6, P5): `ψ(k) = Φ(1ᵏ)`, the power
of the profile of `k` entries 1.

* `C`: the capability object (level C) on the Round domain over ℝ
* `I`: the individual power object (level I) on the Round domain over ℝ
* `k`: the number of entries 1

The result is `ip7SPhi C I (Multiset.replicate k 1)`. -/
noncomputable def ip7SPsi (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (k : ℕ) : ℝ :=
  ip7SPhi C I (Multiset.replicate k 1)

/-- **a realised profile has the power `Φ`**: if `m` is realised with some power, it is realised
with the power `ip7SPhi C I m`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `m`: the profile (implicit)
* `hm`: `m` is realised: `IPAt C I (roundDomain ℝ) m v` for some `v`

The result is `IPAt C I (roundDomain ℝ) m (ip7SPhi C I m)`. -/
theorem ip7SPhi_ipAt {m : Multiset ℝ} (hm : ∃ v, IPAt C I (roundDomain ℝ) m v) :
    IPAt C I (roundDomain ℝ) m (ip7SPhi C I m) := by
  unfold ip7SPhi
  split_ifs
  exact Exists.choose_spec ‹_›

/-- **`Φ` is the power of every realised profile** ((I1a)): if `m` is realised with the power
`v`, then `Φ(m) = v`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: `IPAt C I (roundDomain ℝ) m v`

The result is `ip7SPhi C I m = v`. -/
theorem ip7SPhi_eq (hI1 : AxiomI1a C I (roundDomain ℝ)) {m : Multiset ℝ} {v : ℝ}
    (hmv : IPAt C I (roundDomain ℝ) m v) : ip7SPhi C I m = v :=
  hI1 m _ v (ip7SPhi_ipAt ⟨v, hmv⟩) hmv

/-- **P1: the realised profiles** (`notes/phase-a-ip-findings.md`, Section 6, P1; `LemmaV4`): a
profile is realised on the Round domain if and only if it contains 1 and lies on `V₀`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `m`: the profile

The result is `(∃ v, IPAt C I (roundDomain ℝ) m v) ↔ 1 ∈ m ∧ ∀ y ∈ m, y ∈ gacValues C`. -/
theorem ip7S_realised_iff (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ)) (m : Multiset ℝ) :
    (∃ v, IPAt C I (roundDomain ℝ) m v) ↔ 1 ∈ m ∧ ∀ y ∈ m, y ∈ gacValues C := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨m', rfl, hm'⟩ := (LemmaV4 h2 h3 h4 h5 I).2 _ v hv
    refine ⟨Multiset.mem_cons_self _ _, fun y hy => ?_⟩
    rcases Multiset.mem_cons.1 hy with rfl | hy
    · exact one_mem_gacValues
    · exact hm' y hy
  · rintro ⟨h1, hV⟩
    classical
    rw [← Multiset.cons_erase h1]
    exact (LemmaV4 h2 h3 h4 h5 I).1 _ fun y hy => hV y (Multiset.mem_of_mem_erase hy)

/-- **P1: the realised profiles are the `1ᵏ + x`** (`notes/phase-a-ip-findings.md`, Section 6,
P1): a profile is realised on the Round domain if and only if it is `k` entries 1 and a multiset
`x` on `S = [0, γ_C]`, with `k ≥ 1`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `m`: the profile

The result is `(∃ v, IPAt C I (roundDomain ℝ) m v) ↔ ∃ k x, 1 ≤ k ∧ (∀ y ∈ x, y ∈ S) ∧
m = Multiset.replicate k 1 + x`. -/
theorem ip7S_realised_iff_replicate (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (m : Multiset ℝ) :
    (∃ v, IPAt C I (roundDomain ℝ) m v) ↔ ∃ (k : ℕ) (x : Multiset ℝ), 1 ≤ k ∧
      (∀ y ∈ x, y ∈ Icc 0 (gacGap C)) ∧ m = Multiset.replicate k 1 + x := by
  rw [ip7S_realised_iff h2 h3 h4 h5]
  constructor
  · rintro ⟨h1, hV⟩
    classical
    refine ⟨m.count 1, m.filter fun y => ¬ y = 1, Multiset.count_pos.2 h1, fun y hy => ?_, ?_⟩
    · obtain ⟨hym, hy1⟩ := Multiset.mem_filter.1 hy
      exact (hV y hym).resolve_right hy1
    · rw [← Multiset.filter_eq', Multiset.filter_add_not]
  · rintro ⟨k, x, hk, hx, rfl⟩
    refine ⟨Multiset.mem_add.2 (Or.inl (Multiset.mem_replicate.2 ⟨by omega, rfl⟩)),
      fun y hy => ?_⟩
    rcases Multiset.mem_add.1 hy with hy | hy
    · rw [Multiset.eq_of_mem_replicate hy]
      exact one_mem_gacValues
    · exact Or.inl (hx y hy)

/-- **the monotonicity of (I2a) for `Φ`**: if `x ::ₘ r` and `y ::ₘ r` are realised and `x < y`,
then `Φ(x ::ₘ r) < Φ(y ::ₘ r)`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `hI2`: (I2a) for `C` and `I` on the Round domain
* `r`: the common entries (implicit)
* `x`, `y`: the two entries compared (implicit)
* `hx`, `hy`: `x ::ₘ r` and `y ::ₘ r` are realised
* `hxy`: `x < y`

The result is `ip7SPhi C I (x ::ₘ r) < ip7SPhi C I (y ::ₘ r)`. -/
theorem ip7SPhi_lt (hI2 : AxiomI2a C I (roundDomain ℝ)) {r : Multiset ℝ} {x y : ℝ}
    (hx : ∃ v, IPAt C I (roundDomain ℝ) (x ::ₘ r) v)
    (hy : ∃ v, IPAt C I (roundDomain ℝ) (y ::ₘ r) v) (hxy : x < y) :
    ip7SPhi C I (x ::ₘ r) < ip7SPhi C I (y ::ₘ r) :=
  hI2.1 r x y _ _ (ip7SPhi_ipAt hx) (ip7SPhi_ipAt hy) hxy

/-! ### P2: zeros -/

/-- **P2: an entry 0 keeps the power** (`notes/phase-a-ip-findings.md`, Section 6, P2): if `m`
is realised with the power `v`, so is `0 ::ₘ m`. At the state of the realisation, a goal with
the empty target is added (`addGoal`, believed behaviour `M.joint`, in the domain by
`addGoal_wf`); the old goals keep their capabilities (`GACSim.addGoal`), the new one has the
capability 0 ((C2a)), and (I4a) keeps the power.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: `IPAt C I (roundDomain ℝ) m v`

The result is `IPAt C I (roundDomain ℝ) (0 ::ₘ m) v`. -/
theorem ip7S_ipAt_zero_cons (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (hI4 : AxiomI4a C I (roundDomain ℝ)) {m : Multiset ℝ}
    {v : ℝ} (hmv : IPAt C I (roundDomain ℝ) m v) : IPAt C I (roundDomain ℝ) (0 ::ₘ m) v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, s, hM, rfl, rfl⟩ := hmv
  have hσ := hM.1.joint_joint
  have hA : Adm (roundDomain ℝ) (M.addGoal h (fun _ => false) M.joint) π :=
    ⟨M.addGoal_wf hM.1 h _ hσ, hM.2⟩
  have h0 : C.val (M.addGoal h (fun _ => false) M.joint) π h none s = 0 := by
    refine (h2 _ π h none s hA (by simp [RoundModel.addGoal])).2 ?_
    rw [RoundForm.reachProb_eq_zero_of_invariant
      (t := (M.addGoal h (fun _ => false) M.joint).target none) _ _ _ (fun _ => True)
      (fun _ _ => rfl) (fun _ _ _ _ _ => trivial) trivial]
    exact lt_irrefl 0
  refine ⟨n, St, Ar, Ah, Option Γ, M.addGoal h (fun _ => false) M.joint, π, h, s, hA, ?_,
    hI4 M π h _ _ s hM hA.1 h0⟩
  have hl : ((M.goals h).map some ++ [none]).map
      (fun g => C.val (M.addGoal h (fun _ => false) M.joint) π h g s) =
      (M.goals h).map (fun g => C.val M π h g s) ++ [0] := by
    rw [List.map_append, List.map_map]
    congr 1
    · exact List.map_congr_left fun g hg => GACSim.addGoal h2 h3 h4 hM h _ hσ hg s
    · simp [h0]
  rw [capProfile, capProfile,
    show (M.addGoal h (fun _ => false) M.joint).goals h = (M.goals h).map some ++ [none] by
      simp [RoundModel.addGoal], hl, Multiset.cons_coe, Multiset.coe_eq_coe]
  exact List.perm_append_singleton _ _

/-- **P2 as (I4b)**: with (I1a) and (I4a), a realised profile and the realised profile with one
more entry 0 have the same power (`ip7S_ipAt_zero_cons`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain

The result is `AxiomI4b C I (roundDomain ℝ)`. -/
theorem ip7S_axiomI4b (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI4 : AxiomI4a C I (roundDomain ℝ)) : AxiomI4b C I (roundDomain ℝ) :=
  fun _ v v' hv hv' => hI1 _ v v' (ip7S_ipAt_zero_cons h2 h3 h4 hI4 hv) hv'

/-- **P2 for `Φ`**: `Φ(0 ::ₘ m) = Φ(m)` for a realised profile `m`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `m`: the profile (implicit)
* `hm`: `m` is realised

The result is `ip7SPhi C I (0 ::ₘ m) = ip7SPhi C I m`. -/
theorem ip7SPhi_zero_cons (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI4 : AxiomI4a C I (roundDomain ℝ)) {m : Multiset ℝ}
    (hm : ∃ v, IPAt C I (roundDomain ℝ) m v) : ip7SPhi C I (0 ::ₘ m) = ip7SPhi C I m :=
  ip7SPhi_eq hI1 (ip7S_ipAt_zero_cons h2 h3 h4 hI4 (ip7SPhi_ipAt hm))

/-- **P2, `j` zeros**: if `m` is realised with the power `v`, so is `m` with `j` more entries 0.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: `IPAt C I (roundDomain ℝ) m v`
* `j`: the number of entries 0 added

The result is `IPAt C I (roundDomain ℝ) (m + Multiset.replicate j 0) v`. -/
theorem ip7S_ipAt_add_zeros (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (hI4 : AxiomI4a C I (roundDomain ℝ)) {m : Multiset ℝ}
    {v : ℝ} (hmv : IPAt C I (roundDomain ℝ) m v) (j : ℕ) :
    IPAt C I (roundDomain ℝ) (m + Multiset.replicate j 0) v := by
  induction j with
  | zero => simpa using hmv
  | succ j ih =>
    rw [Multiset.replicate_succ, Multiset.add_cons]
    exact ip7S_ipAt_zero_cons h2 h3 h4 hI4 ih

/-- **P2 for `Φ`, `j` zeros**: `Φ(m + 0ʲ) = Φ(m)` for a realised profile `m`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `m`: the profile (implicit)
* `hm`: `m` is realised
* `j`: the number of entries 0 added

The result is `ip7SPhi C I (m + Multiset.replicate j 0) = ip7SPhi C I m`. -/
theorem ip7SPhi_add_zeros (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI4 : AxiomI4a C I (roundDomain ℝ)) {m : Multiset ℝ}
    (hm : ∃ v, IPAt C I (roundDomain ℝ) m v) (j : ℕ) :
    ip7SPhi C I (m + Multiset.replicate j 0) = ip7SPhi C I m :=
  ip7SPhi_eq hI1 (ip7S_ipAt_add_zeros h2 h3 h4 hI4 (ip7SPhi_ipAt hm) j)

/-! ### P3: the form at level one -/

/-- every multiset of size `n` is the multiset of the entries of a point of `ℝⁿ`.

* `n`: the size (implicit)
* `m`: the multiset (implicit)
* `hm`: `m` has `n` elements

The result is a point `p : Fin n → ℝ` with `Finset.univ.val.map p = m`. -/
private theorem ip7S_exists_point {n : ℕ} {m : Multiset ℝ} (hm : Multiset.card m = n) :
    ∃ p : Fin n → ℝ, Finset.univ.val.map p = m := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep m
  have hl : l.length = n := hm
  subst hl
  exact ⟨fun i => l[i.val], by rw [Fin.univ_val_map, List.ofFn_getElem]; rfl⟩

/-- the entries of a point with the entry `i` changed to `a`: the multiset of the entries of
`update p i a`, with the entry 1 in front, is `a ::ₘ 1 ::ₘ r`, where `r` is the multiset of the
other entries of `p`.

* `n`: the number of entries (implicit)
* `p`: the point
* `i`: the entry changed
* `a`: its new value

The result is `1 ::ₘ Finset.univ.val.map (Function.update p i a) =
a ::ₘ 1 ::ₘ (Finset.univ.erase i).val.map p`. -/
private theorem ip7S_cons_map_update {n : ℕ} (p : Fin n → ℝ) (i : Fin n) (a : ℝ) :
    1 ::ₘ Finset.univ.val.map (Function.update p i a) =
      a ::ₘ 1 ::ₘ (Finset.univ.erase i).val.map p := by
  rw [← Multiset.cons_erase (Finset.mem_univ_val i), Multiset.map_cons, Function.update_self,
    ← Finset.erase_val, Multiset.cons_swap]
  congr 2
  exact Multiset.map_congr rfl fun j hj =>
    Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_def.2 hj)) _ _

/-- two lists of the same length `n`, `List.ofFn p` and `List.ofFn q`, are related entry by
entry by `R` if `R (p i) (q i)` for every `i`.

* `R`: the relation
* `n`: the length (implicit)
* `p`, `q`: the two points
* `h`: `R (p i) (q i)` for every `i`

The result is `List.Forall₂ R (List.ofFn p) (List.ofFn q)`. -/
private theorem ip7S_forall₂_ofFn (R : ℝ → ℝ → Prop) {n : ℕ} (p q : Fin n → ℝ)
    (h : ∀ i, R (p i) (q i)) : List.Forall₂ R (List.ofFn p) (List.ofFn q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    exact List.Forall₂.cons (h 0) (ih _ _ fun i => h i.succ)

/-- **P1 at level one**: the profile `1 ::ₘ x` (`{1} + x`) is realised on the Round domain for
every multiset `x` on `S = [0, γ_C]` (`ip7S_realised_iff_replicate` with `k = 1`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `x`: the entries besides the 1 (implicit)
* `hx`: every entry of `x` lies in `S`

The result is `∃ v, IPAt C I (roundDomain ℝ) (1 ::ₘ x) v`. -/
theorem ip7S_realised_one_cons (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) {x : Multiset ℝ}
    (hx : ∀ y ∈ x, y ∈ Icc 0 (gacGap C)) : ∃ v, IPAt C I (roundDomain ℝ) (1 ::ₘ x) v :=
  (ip7S_realised_iff_replicate h2 h3 h4 h5 _).2
    ⟨1, x, le_rfl, hx, by rw [Multiset.replicate_one, Multiset.singleton_add]⟩

/-- **P2 at level one**: `Φ(1 ::ₘ (x + 0ʲ)) = Φ(1 ::ₘ x)` for every multiset `x` on
`S = [0, γ_C]` (`ip7SPhi_add_zeros`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `x`: the entries besides the 1 (implicit)
* `hx`: every entry of `x` lies in `S`
* `j`: the number of entries 0 added

The result is `ip7SPhi C I (1 ::ₘ (x + Multiset.replicate j 0)) = ip7SPhi C I (1 ::ₘ x)`. -/
theorem ip7SPhi_one_cons_add_zeros (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI4 : AxiomI4a C I (roundDomain ℝ)) {x : Multiset ℝ}
    (hx : ∀ y ∈ x, y ∈ Icc 0 (gacGap C)) (j : ℕ) :
    ip7SPhi C I (1 ::ₘ (x + Multiset.replicate j 0)) = ip7SPhi C I (1 ::ₘ x) := by
  rw [← Multiset.cons_add]
  exact ip7SPhi_add_zeros h2 h3 h4 hI1 hI4 (ip7S_realised_one_cons h2 h3 h4 h5 hx) j

/-- P3 at one size `n ≥ 3`: Q1 and U5. The map `Φₙ(p) = Φ(1 ::ₘ {p₁, …, pₙ})` on `Sⁿ` is
continuous ((I2a), continuous part), strictly increasing in each entry ((I2a), monotone part)
and independent in each entry ((I3a)); Q1 gives a sum form, and since `Φₙ` is symmetric, U5
(`sumForm_common_generator`) gives one generator `h` with `h 0 = 0`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI2`: (I2a) for `C` and `I` on the Round domain
* `hI3`: (I3a) for `C` and `I` on the Round domain
* `n`: the number of entries besides the 1 (implicit)
* `hn`: `3 ≤ n`

The result is the existence of `h` and `G` such that `h` is continuous and strictly increasing on
`S = [0, γ_C]` with `h 0 = 0`, `G` is continuous and strictly increasing on the set `A` of the
sums `∑ᵢ h (pᵢ)` over `Sⁿ`, and for every multiset `x` on `S` of size `n`, `∑ h (x) ∈ A` and
`Φ(1 ::ₘ x) = G (∑ h (x))`. -/
private theorem ip7S_sizeForm (hQ1 : QuasiArithRepSeq) (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI2 : AxiomI2a C I (roundDomain ℝ))
    (hI3 : AxiomI3a C I (roundDomain ℝ)) {n : ℕ} (hn : 3 ≤ n) :
    ∃ h G : ℝ → ℝ, ContinuousOn h (Icc 0 (gacGap C)) ∧ StrictMonoOn h (Icc 0 (gacGap C)) ∧
      h 0 = 0 ∧
      ContinuousOn G ((fun p : Fin n → ℝ => ∑ i, h (p i)) '' {p | ∀ i, p i ∈ Icc 0 (gacGap C)}) ∧
      StrictMonoOn G ((fun p : Fin n → ℝ => ∑ i, h (p i)) '' {p | ∀ i, p i ∈ Icc 0 (gacGap C)}) ∧
      ∀ x : Multiset ℝ, (∀ y ∈ x, y ∈ Icc 0 (gacGap C)) → Multiset.card x = n →
        (x.map h).sum ∈
          (fun p : Fin n → ℝ => ∑ i, h (p i)) '' {p | ∀ i, p i ∈ Icc 0 (gacGap C)} ∧
        ip7SPhi C I (1 ::ₘ x) = G (x.map h).sum := by
  set S := Icc 0 (gacGap C) with hS
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, (gacGap_pos h2 h3 h5).le⟩
  have hreal : ∀ p : Fin n → ℝ, (∀ i, p i ∈ S) →
      ∃ v, IPAt C I (roundDomain ℝ) (1 ::ₘ Finset.univ.val.map p) v := fun p hp =>
    ip7S_realised_one_cons h2 h3 h4 h5 fun y hy => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
      exact hp i
  have hupd : ∀ (p : Fin n → ℝ) (i : Fin n) (a : ℝ), (∀ j, p j ∈ S) → a ∈ S →
      ∀ j, Function.update p i a j ∈ S := by
    intro p i a hp ha j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]; exact ha
    · rw [Function.update_of_ne hj]; exact hp j
  set Φn : (Fin n → ℝ) → ℝ := fun p => ip7SPhi C I (1 ::ₘ Finset.univ.val.map p) with hΦn
  -- continuity, (I2a)
  have hcont : ContinuousOn Φn {p | ∀ i, p i ∈ S} := by
    refine Metric.continuousOn_iff.2 fun p hp ε hε => ?_
    obtain ⟨δ, hδ, H⟩ := hI2.2 _ _ (ip7SPhi_ipAt (hreal p hp)) ε hε
    refine ⟨δ, hδ, fun q hq hqp => ?_⟩
    rw [Real.dist_eq]
    refine H _ _ (ip7SPhi_ipAt (hreal q hq)) ⟨1 :: List.ofFn p, 1 :: List.ofFn q, ?_, ?_, ?_⟩
    · rw [Fin.univ_val_map]; rfl
    · rw [Fin.univ_val_map]; rfl
    · refine List.Forall₂.cons (by simpa using hδ) (ip7S_forall₂_ofFn _ p q fun i => ?_)
      have := (dist_pi_lt_iff hδ).1 hqp i
      rwa [Real.dist_eq, abs_sub_comm] at this
  -- strictly increasing in each entry, (I2a)
  have hmono : ∀ (i : Fin n) (x : Fin n → ℝ) (a b : ℝ), (∀ j, x j ∈ S) → a ∈ S → b ∈ S →
      a < b → Φn (Function.update x i a) < Φn (Function.update x i b) := by
    intro i x a b hx ha hb hab
    have ra := hreal _ (hupd x i a hx ha)
    have rb := hreal _ (hupd x i b hx hb)
    simp only [Φn, ip7S_cons_map_update] at ra rb ⊢
    exact ip7SPhi_lt hI2 ra rb hab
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
    simp only [Φn, ip7S_cons_map_update] at r₁ r₂ r₁' r₂' ⊢
    exact hI3 _ _ a b _ _ _ _ (by simp) (ip7SPhi_ipAt r₁) (ip7SPhi_ipAt r₂) (ip7SPhi_ipAt r₁')
      (ip7SPhi_ipAt r₂')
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
  obtain ⟨h, G, hhc, hhm, hh0, hGc, hGm, hrep₂⟩ :=
    sumForm_common_generator (by omega) h0S hf hFc hFm hsymm
  refine ⟨h, G, hhc, hhm, hh0, hGc, hGm, fun x hx hcard => ?_⟩
  obtain ⟨p, rfl⟩ := ip7S_exists_point hcard
  have hp : ∀ i, p i ∈ S := fun i => hx _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
  have hsum : ((Finset.univ.val.map p).map h).sum = ∑ i, h (p i) := by
    rw [Multiset.map_map]; rfl
  rw [hsum]
  exact ⟨⟨p, hp, rfl⟩, by rw [← hrep₂ p hp, ← hrep p hp]⟩

/-- P3 at every size `n ≥ 3` with one generator: the generator of the size 3 serves at every
size. Jensen pairs of the generator `f` of the size 3 are Jensen pairs of the generator `g` of
the size `n` (`{x, y, 0}` against `{z, z, 0}`, with `n − 3` more zeros by P2), so U4
(`jensen_pairs_unique`) gives `g = a f` on `S` with `a > 0`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI2`: (I2a) for `C` and `I` on the Round domain
* `hI3`: (I3a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain

The result is the existence of `f`, continuous and strictly increasing on `S = [0, γ_C]` with
`f 0 = 0`, such that for every `n ≥ 3` there are `H` and a set `A` with `H` continuous and
strictly increasing on `A` and, for every multiset `x` on `S` of size `n`, `∑ f (x) ∈ A` and
`Φ(1 ::ₘ x) = H (∑ f (x))`. -/
private theorem ip7S_sizeForm_common (hQ1 : QuasiArithRepSeq) (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI2 : AxiomI2a C I (roundDomain ℝ)) (hI3 : AxiomI3a C I (roundDomain ℝ))
    (hI4 : AxiomI4a C I (roundDomain ℝ)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 (gacGap C)) ∧ StrictMonoOn f (Icc 0 (gacGap C)) ∧
      f 0 = 0 ∧ ∀ n, 3 ≤ n → ∃ (H : ℝ → ℝ) (A : Set ℝ), ContinuousOn H A ∧ StrictMonoOn H A ∧
        ∀ x : Multiset ℝ, (∀ y ∈ x, y ∈ Icc 0 (gacGap C)) → Multiset.card x = n →
          (x.map f).sum ∈ A ∧ ip7SPhi C I (1 ::ₘ x) = H (x.map f).sum := by
  set S := Icc 0 (gacGap C) with hS
  have hγ := gacGap_pos h2 h3 h5
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, hγ.le⟩
  have hγS : gacGap C ∈ S := ⟨hγ.le, le_rfl⟩
  have hzeros : ∀ (w : Multiset ℝ) (j : ℕ), (∀ y ∈ w, y ∈ S) →
      ∀ y ∈ w + Multiset.replicate j 0, y ∈ S := by
    intro w j hw y hy
    rcases Multiset.mem_add.1 hy with hy | hy
    · exact hw y hy
    · rw [Multiset.eq_of_mem_replicate hy]; exact h0S
  obtain ⟨f, G₃, hfc, hfm, hf0, -, -, hrep₃⟩ := ip7S_sizeForm hQ1 h2 h3 h4 h5 hI2 hI3 le_rfl
  refine ⟨f, hfc, hfm, hf0, fun n hn => ?_⟩
  obtain ⟨g, G, hgc, hgm, hg0, hGc, hGm, hrep⟩ := ip7S_sizeForm hQ1 h2 h3 h4 h5 hI2 hI3 hn
  -- Jensen pairs of `f` are Jensen pairs of `g`
  have hpair : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, f x + f y = 2 * f z → g x + g y = 2 * g z := by
    intro x hx y hy z hz hxyz
    have hmx : ∀ w ∈ x ::ₘ y ::ₘ ({0} : Multiset ℝ), w ∈ S := by
      simp only [Multiset.mem_cons, Multiset.mem_singleton]
      rintro w (rfl | rfl | rfl) <;> assumption
    have hmz : ∀ w ∈ z ::ₘ z ::ₘ ({0} : Multiset ℝ), w ∈ S := by
      simp only [Multiset.mem_cons, Multiset.mem_singleton]
      rintro w (rfl | rfl | rfl) <;> assumption
    have e₃ : ip7SPhi C I (1 ::ₘ x ::ₘ y ::ₘ ({0} : Multiset ℝ)) =
        ip7SPhi C I (1 ::ₘ z ::ₘ z ::ₘ ({0} : Multiset ℝ)) := by
      rw [(hrep₃ _ hmx (by simp)).2, (hrep₃ _ hmz (by simp)).2]
      congr 1
      simp only [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
        Multiset.sum_singleton, hf0]
      linarith
    have eₙ := ip7SPhi_one_cons_add_zeros h2 h3 h4 h5 hI1 hI4 hmx (n - 3)
    rw [e₃, ← ip7SPhi_one_cons_add_zeros h2 h3 h4 h5 hI1 hI4 hmz (n - 3)] at eₙ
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
    have hg : 0 < g (gacGap C) := hg0 ▸ hgm h0S hγS hγ
    have hf : 0 < f (gacGap C) := hf0 ▸ hfm h0S hγS hγ
    rw [ha _ hγS] at hg
    exact pos_of_mul_pos_left hg hf.le
  refine ⟨fun u => G (a * u),
    {u | a * u ∈ (fun p : Fin n → ℝ => ∑ i, g (p i)) '' {p | ∀ i, p i ∈ S}},
    hGc.comp (continuousOn_const.mul continuousOn_id) fun u hu => hu,
    fun u hu v hv huv => hGm hu hv (mul_lt_mul_of_pos_left huv ha0), fun x hx hcx => ?_⟩
  have hsum : (x.map g).sum = a * (x.map f).sum := by
    rw [Multiset.map_congr rfl fun y hy => ha y (hx y hy), Multiset.sum_map_mul_left]
  obtain ⟨hA, e⟩ := hrep x hx hcx
  rw [hsum] at hA e
  exact ⟨hA, e⟩

/-- **P3: the form at level one** (`notes/phase-a-ip-findings.md`, Section 6, P3): under Q1,
(C2a), (C3), (C4a), (C5a) and (I1a) to (I4a), there are `f`, continuous and strictly increasing
on `S = [0, γ_C]` with `f 0 = 0`, and `F₁`, continuous and strictly increasing on `[0, ∞)`, with
`Φ(1 ::ₘ x) = F₁(∑ f(x))` (the profile `{1} + x`) for every multiset `x` on `S`.

Proof: Q1 and U5 at every size `n ≥ 3` (`Φ(1 ::ₘ x)` for `x ∈ Sⁿ` is continuous, strictly
increasing and independent in each entry, and symmetric), U4 glues the sizes to one generator
`f`; padding with zeros (P2) compares profiles of any sizes: equal sums of `f` give equal
powers, smaller sums smaller powers. `F₁ u` is `Φ(1 ::ₘ x)` for any `x` on `S` with
`∑ f(x) = u` (such `x` exist for every `u ≥ 0`: `n` copies of a point `c` with `f c = u / n`);
on `[0, n f(γ_C)]` it is the outer function of the size `n`, so continuous there.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI2`: (I2a) for `C` and `I` on the Round domain
* `hI3`: (I3a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain

The result is the existence of `f` and `F₁` with `f` continuous and strictly increasing on
`Icc 0 (gacGap C)`, `f 0 = 0`, `F₁` continuous and strictly increasing on `Ici 0`, and
`ip7SPhi C I (1 ::ₘ x) = F₁ (x.map f).sum` for every multiset `x` on `Icc 0 (gacGap C)`. -/
theorem ip7SPhi_levelOne (hQ1 : QuasiArithRepSeq) (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI2 : AxiomI2a C I (roundDomain ℝ)) (hI3 : AxiomI3a C I (roundDomain ℝ))
    (hI4 : AxiomI4a C I (roundDomain ℝ)) :
    ∃ f F₁ : ℝ → ℝ, ContinuousOn f (Icc 0 (gacGap C)) ∧ StrictMonoOn f (Icc 0 (gacGap C)) ∧
      f 0 = 0 ∧ ContinuousOn F₁ (Ici 0) ∧ StrictMonoOn F₁ (Ici 0) ∧
      ∀ x : Multiset ℝ, (∀ y ∈ x, y ∈ Icc 0 (gacGap C)) →
        ip7SPhi C I (1 ::ₘ x) = F₁ (x.map f).sum := by
  classical
  obtain ⟨f, hfc, hfm, hf0, hform⟩ := ip7S_sizeForm_common hQ1 h2 h3 h4 h5 hI1 hI2 hI3 hI4
  set S := Icc 0 (gacGap C) with hS
  have hγ := gacGap_pos h2 h3 h5
  have h0S : (0 : ℝ) ∈ S := ⟨le_rfl, hγ.le⟩
  have hγS : gacGap C ∈ S := ⟨hγ.le, le_rfl⟩
  have hfγ : 0 < f (gacGap C) := hf0 ▸ hfm h0S hγS hγ
  have hzeros : ∀ (w : Multiset ℝ) (j : ℕ), (∀ y ∈ w, y ∈ S) →
      ∀ y ∈ w + Multiset.replicate j 0, y ∈ S := by
    intro w j hw y hy
    rcases Multiset.mem_add.1 hy with hy | hy
    · exact hw y hy
    · rw [Multiset.eq_of_mem_replicate hy]; exact h0S
  -- two profiles of any sizes, padded to one size
  have hpad : ∀ x x' : Multiset ℝ, (∀ y ∈ x, y ∈ S) → (∀ y ∈ x', y ∈ S) →
      ∃ (H : ℝ → ℝ) (A : Set ℝ), StrictMonoOn H A ∧ (x.map f).sum ∈ A ∧
        (x'.map f).sum ∈ A ∧ ip7SPhi C I (1 ::ₘ x) = H (x.map f).sum ∧
        ip7SPhi C I (1 ::ₘ x') = H (x'.map f).sum := by
    intro x x' hx hx'
    obtain ⟨H, A, -, hHm, hrep⟩ :=
      hform (Multiset.card x + Multiset.card x' + 3) (by omega)
    have hs : ∀ (w : Multiset ℝ) (j : ℕ),
        ((w + Multiset.replicate j 0).map f).sum = (w.map f).sum := by
      intro w j
      simp [hf0]
    obtain ⟨a₁, e₁⟩ := hrep (x + Multiset.replicate (Multiset.card x' + 3) 0)
      (hzeros _ _ hx) (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)
    obtain ⟨a₂, e₂⟩ := hrep (x' + Multiset.replicate (Multiset.card x + 3) 0)
      (hzeros _ _ hx') (by simp only [Multiset.card_add, Multiset.card_replicate]; omega)
    rw [hs] at a₁ e₁ a₂ e₂
    rw [ip7SPhi_one_cons_add_zeros h2 h3 h4 h5 hI1 hI4 hx] at e₁
    rw [ip7SPhi_one_cons_add_zeros h2 h3 h4 h5 hI1 hI4 hx'] at e₂
    exact ⟨H, A, hHm, a₁, a₂, e₁, e₂⟩
  have heq : ∀ x x' : Multiset ℝ, (∀ y ∈ x, y ∈ S) → (∀ y ∈ x', y ∈ S) →
      (x.map f).sum = (x'.map f).sum → ip7SPhi C I (1 ::ₘ x) = ip7SPhi C I (1 ::ₘ x') := by
    intro x x' hx hx' he
    obtain ⟨H, A, -, -, -, e₁, e₂⟩ := hpad x x' hx hx'
    rw [e₁, e₂, he]
  have hlt : ∀ x x' : Multiset ℝ, (∀ y ∈ x, y ∈ S) → (∀ y ∈ x', y ∈ S) →
      (x.map f).sum < (x'.map f).sum → ip7SPhi C I (1 ::ₘ x) < ip7SPhi C I (1 ::ₘ x') := by
    intro x x' hx hx' hl
    obtain ⟨H, A, hHm, a₁, a₂, e₁, e₂⟩ := hpad x x' hx hx'
    rw [e₁, e₂]
    exact hHm a₁ a₂ hl
  -- every `u ∈ [0, n f(γ_C)]` is the sum of `f` over `n` copies of a point of `S`
  have hwit : ∀ n : ℕ, 1 ≤ n → ∀ u ∈ Icc 0 (n * f (gacGap C)),
      ∃ c ∈ S, ((Multiset.replicate n c).map f).sum = u := by
    intro n hn u hu
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨c, hc, hfc'⟩ := intermediate_value_Icc hγ.le hfc
      (show u / n ∈ Icc (f 0) (f (gacGap C)) from
        ⟨by rw [hf0]; exact div_nonneg hu.1 hn'.le,
          (div_le_iff₀ hn').2 (by linarith [hu.2])⟩)
    refine ⟨c, hc, ?_⟩
    rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, hfc']
    field_simp
  have hrepS : ∀ (n : ℕ) (c : ℝ), c ∈ S → ∀ y ∈ Multiset.replicate n c, y ∈ S :=
    fun n c hc y hy => (Multiset.eq_of_mem_replicate hy) ▸ hc
  have hbig : ∀ u : ℝ, ∃ n : ℕ, 3 ≤ n ∧ u < n * f (gacGap C) := by
    intro u
    obtain ⟨N, hN⟩ := exists_nat_gt (u / f (gacGap C))
    refine ⟨N + 3, by omega, ?_⟩
    rw [div_lt_iff₀ hfγ] at hN
    push_cast
    nlinarith
  -- the outer function at level one
  let F₁ : ℝ → ℝ := fun u =>
    if hu : ∃ x : Multiset ℝ, (∀ y ∈ x, y ∈ S) ∧ (x.map f).sum = u then
      ip7SPhi C I (1 ::ₘ hu.choose) else 0
  have hF₁ : ∀ x : Multiset ℝ, (∀ y ∈ x, y ∈ S) →
      F₁ (x.map f).sum = ip7SPhi C I (1 ::ₘ x) := by
    intro x hx
    have hu : ∃ w : Multiset ℝ, (∀ y ∈ w, y ∈ S) ∧ (w.map f).sum = (x.map f).sum :=
      ⟨x, hx, rfl⟩
    simp only [F₁]
    rw [dite_eq_left hu]
    exact heq _ _ hu.choose_spec.1 hx hu.choose_spec.2
  refine ⟨f, F₁, hfc, hfm, hf0, ?_, ?_, fun x hx => (hF₁ x hx).symm⟩
  · -- continuous: on `[0, n f(γ_C)]`, `F₁` is the outer function of the size `n`
    intro u hu
    obtain ⟨n, hn, hun⟩ := hbig u
    obtain ⟨H, A, hHc, -, hrep⟩ := hform n hn
    have hsub : ∀ v ∈ Icc 0 (n * f (gacGap C)), v ∈ A ∧ F₁ v = H v := by
      intro v hv
      obtain ⟨c, hc, hcs⟩ := hwit n (by omega) v hv
      obtain ⟨a₁, e₁⟩ := hrep _ (hrepS n c hc) (Multiset.card_replicate n c)
      refine ⟨hcs ▸ a₁, ?_⟩
      rw [← hcs, hF₁ _ (hrepS n c hc), e₁]
    have hcont : ContinuousOn F₁ (Icc 0 (n * f (gacGap C))) :=
      (hHc.mono fun v hv => (hsub v hv).1).congr fun v hv => (hsub v hv).2
    refine (hcont u ⟨hu, hun.le⟩).mono_of_mem_nhdsWithin ?_
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds hun)
  · -- strictly increasing: smaller sums give smaller powers
    intro u hu u' hu' huu'
    obtain ⟨n, hn, hun⟩ := hbig u'
    obtain ⟨c, hc, hcs⟩ := hwit n (by omega) u ⟨hu, by linarith⟩
    obtain ⟨c', hc', hcs'⟩ := hwit n (by omega) u' ⟨hu', hun.le⟩
    rw [← hcs, ← hcs', hF₁ _ (hrepS n c hc), hF₁ _ (hrepS n c' hc')]
    exact hlt _ _ (hrepS n c hc) (hrepS n c' hc') (by rw [hcs, hcs']; exact huu')

/-! ### P4: equality under replacement -/

/-- P4 for rests of the same size: (I3a) in both orders.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `hI3`: (I3a) for `C` and `I` on the Round domain
* `r₁`, `r₂`: the two rests (implicit)
* `z`, `z'`: the entry and its replacement (implicit)
* `hcard`: `r₁` and `r₂` have the same size
* `h₁`, `h₂`, `h₁'`, `h₂'`: `z ::ₘ r₁`, `z ::ₘ r₂`, `z' ::ₘ r₁`, `z' ::ₘ r₂` are realised
* `he`: `Φ(z ::ₘ r₁) = Φ(z ::ₘ r₂)`

The result is `ip7SPhi C I (z' ::ₘ r₁) = ip7SPhi C I (z' ::ₘ r₂)`. -/
private theorem ip7SPhi_replace_of_card (hI3 : AxiomI3a C I (roundDomain ℝ))
    {r₁ r₂ : Multiset ℝ} {z z' : ℝ} (hcard : Multiset.card r₁ = Multiset.card r₂)
    (h₁ : ∃ v, IPAt C I (roundDomain ℝ) (z ::ₘ r₁) v)
    (h₂ : ∃ v, IPAt C I (roundDomain ℝ) (z ::ₘ r₂) v)
    (h₁' : ∃ v, IPAt C I (roundDomain ℝ) (z' ::ₘ r₁) v)
    (h₂' : ∃ v, IPAt C I (roundDomain ℝ) (z' ::ₘ r₂) v)
    (he : ip7SPhi C I (z ::ₘ r₁) = ip7SPhi C I (z ::ₘ r₂)) :
    ip7SPhi C I (z' ::ₘ r₁) = ip7SPhi C I (z' ::ₘ r₂) := by
  have a := hI3 r₁ r₂ z z' _ _ _ _ hcard (ip7SPhi_ipAt h₁) (ip7SPhi_ipAt h₂)
    (ip7SPhi_ipAt h₁') (ip7SPhi_ipAt h₂')
  have b := hI3 r₂ r₁ z z' _ _ _ _ hcard.symm (ip7SPhi_ipAt h₂) (ip7SPhi_ipAt h₁)
    (ip7SPhi_ipAt h₂') (ip7SPhi_ipAt h₁')
  exact le_antisymm (not_lt.1 fun h => (b.2 h).ne he.symm) (not_lt.1 fun h => (a.2 h).ne he)

/-- **P4: equality under replacement** (`notes/phase-a-ip-findings.md`, Section 6, P4): if
`z ::ₘ r₁`, `z ::ₘ r₂`, `z' ::ₘ r₁`, `z' ::ₘ r₂` are realised and `Φ(z ::ₘ r₁) = Φ(z ::ₘ r₂)`,
then `Φ(z' ::ₘ r₁) = Φ(z' ::ₘ r₂)`. The rests may have any sizes: `r₁` gets `|r₂|` entries 0 and
`r₂` gets `|r₁|` (P2), and (I3a) is applied in both orders.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI3`: (I3a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `r₁`, `r₂`: the two rests (implicit)
* `z`, `z'`: the entry and its replacement (implicit)
* `h₁`, `h₂`, `h₁'`, `h₂'`: `z ::ₘ r₁`, `z ::ₘ r₂`, `z' ::ₘ r₁`, `z' ::ₘ r₂` are realised
* `he`: `Φ(z ::ₘ r₁) = Φ(z ::ₘ r₂)`

The result is `ip7SPhi C I (z' ::ₘ r₁) = ip7SPhi C I (z' ::ₘ r₂)`. -/
theorem ip7SPhi_replace (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI3 : AxiomI3a C I (roundDomain ℝ)) (hI4 : AxiomI4a C I (roundDomain ℝ))
    {r₁ r₂ : Multiset ℝ} {z z' : ℝ}
    (h₁ : ∃ v, IPAt C I (roundDomain ℝ) (z ::ₘ r₁) v)
    (h₂ : ∃ v, IPAt C I (roundDomain ℝ) (z ::ₘ r₂) v)
    (h₁' : ∃ v, IPAt C I (roundDomain ℝ) (z' ::ₘ r₁) v)
    (h₂' : ∃ v, IPAt C I (roundDomain ℝ) (z' ::ₘ r₂) v)
    (he : ip7SPhi C I (z ::ₘ r₁) = ip7SPhi C I (z ::ₘ r₂)) :
    ip7SPhi C I (z' ::ₘ r₁) = ip7SPhi C I (z' ::ₘ r₂) := by
  have pad : ∀ (y : ℝ) (r : Multiset ℝ) (j : ℕ), (∃ v, IPAt C I (roundDomain ℝ) (y ::ₘ r) v) →
      (∃ v, IPAt C I (roundDomain ℝ) (y ::ₘ (r + Multiset.replicate j 0)) v) ∧
        ip7SPhi C I (y ::ₘ (r + Multiset.replicate j 0)) = ip7SPhi C I (y ::ₘ r) := by
    intro y r j hy
    rw [← Multiset.cons_add]
    exact ⟨⟨_, ip7S_ipAt_add_zeros h2 h3 h4 hI4 (ip7SPhi_ipAt hy) j⟩,
      ip7SPhi_add_zeros h2 h3 h4 hI1 hI4 hy j⟩
  obtain ⟨a₁, e₁⟩ := pad z r₁ (Multiset.card r₂) h₁
  obtain ⟨a₂, e₂⟩ := pad z r₂ (Multiset.card r₁) h₂
  obtain ⟨a₁', e₁'⟩ := pad z' r₁ (Multiset.card r₂) h₁'
  obtain ⟨a₂', e₂'⟩ := pad z' r₂ (Multiset.card r₁) h₂'
  have hcard : Multiset.card (r₁ + Multiset.replicate (Multiset.card r₂) 0) =
      Multiset.card (r₂ + Multiset.replicate (Multiset.card r₁) 0) := by
    simp [add_comm]
  have := ip7SPhi_replace_of_card hI3 hcard a₁ a₂ a₁' a₂' (by rw [e₁, e₂, he])
  rwa [e₁', e₂'] at this

/-! ### P5: the levels -/

/-- **P5: (I7-S) at the product with a static component** (`notes/phase-a-ip-findings.md`,
Section 6, P5): `Φ(k • m) = Φ(m) + ψ(k)` for a realised profile `m` and `k ≥ 1`. The profile is
`1 ::ₘ m'` with `m'` on `V₀` (`LemmaV4`), realised at the root of R3 for `m'`; the product with
R4 in `k` goals (in which every goal contains the state) has the profile `k • m` (`LemmaV5`), R4
has `1ᵏ`, and (I7-S) adds the powers.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `m`: the profile (implicit)
* `hm`: `m` is realised
* `k`: the number of goals of R4 (implicit)
* `hk`: `1 ≤ k`

The result is `ip7SPhi C I (k • m) = ip7SPhi C I m + ip7SPsi C I k`. -/
theorem ip7SPhi_nsmul (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hI1 : AxiomI1a C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ)) {m : Multiset ℝ}
    (hm : ∃ v, IPAt C I (roundDomain ℝ) m v) {k : ℕ} (hk : 1 ≤ k) :
    ip7SPhi C I (k • m) = ip7SPhi C I m + ip7SPsi C I k := by
  obtain ⟨v, hv⟩ := hm
  obtain ⟨m', rfl, hm'⟩ := (LemmaV4 h2 h3 h4 h5 I).2 _ v hv
  have hvs : ∀ x ∈ m'.toList, x ∈ gacValues C := fun x hx => hm' x (Multiset.mem_toList.1 hx)
  have hA₁ := profileModel_adm m'.toList (gacInv C)
  have hM₂ : (staticModel ℝ 1 k).WF := staticModel_wf 1 hk
  have hA₂ : Adm (roundDomain ℝ) (staticModel ℝ 1 k) unitPolicy :=
    ⟨hM₂, unitPolicy_isPolicy _ fun _ => rfl⟩
  have hAP : Adm (roundDomain ℝ)
      ((profileModel m'.toList (gacInv C)).prodStatic (staticModel ℝ 1 k))
      (RoundModel.staticPolicy unitPolicy) :=
    ⟨RoundModel.prodStatic_wf _ _ hA₁.1 hM₂, staticPolicy_isPolicy _ hA₁.2⟩
  have hp₁ : capProfile C (profileModel m'.toList (gacInv C)) unitPolicy 0 .root = 1 ::ₘ m' := by
    rw [profileModel_capProfile h2 h3 h4 h5 _ hvs, Multiset.coe_toList]
  have hp : capProfile C ((profileModel m'.toList (gacInv C)).prodStatic (staticModel ℝ 1 k))
      (RoundModel.staticPolicy unitPolicy) 0 (.root, ()) = k • (1 ::ₘ m') := by
    rw [LemmaV5 h2 h3 h4 hA₁ hM₂, hp₁, staticModel_goalCount]
    simp [staticModel]
  have e := h7 (profileModel m'.toList (gacInv C)) unitPolicy (staticModel ℝ 1 k) unitPolicy 0
    .root () hA₁ hA₂ (staticModel_isStatic ℝ 1 k) hAP.1
  rw [ip7SPhi_eq hI1 ⟨_, _, _, _, _, _, _, 0, (.root, ()), hAP, hp, rfl⟩, e,
    ip7SPhi_eq hI1 ⟨_, _, _, _, _, _, _, 0, .root, hA₁, hp₁, rfl⟩, ip7SPsi,
    ip7SPhi_eq hI1 ⟨_, _, _, _, _, _, _, 0, (), hA₂, staticModel_capProfile h3 hk, rfl⟩]

/-- the profile `1ᵏ` is realised for `k ≥ 1` (`ip7S_realised_iff`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `k`: the number of entries 1 (implicit)
* `hk`: `1 ≤ k`

The result is `∃ v, IPAt C I (roundDomain ℝ) (Multiset.replicate k 1) v`. -/
theorem ip7S_realised_replicate (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ v, IPAt C I (roundDomain ℝ) (Multiset.replicate k 1) v :=
  (ip7S_realised_iff h2 h3 h4 h5 _).2 ⟨Multiset.mem_replicate.2 ⟨by omega, rfl⟩,
    fun y hy => Multiset.eq_of_mem_replicate hy ▸ one_mem_gacValues⟩

/-- **P5: `ψ(1) = 0`**: `ip7SPhi_nsmul` with `m = {1}` and `k = 1`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain

The result is `ip7SPsi C I 1 = 0`. -/
theorem ip7SPsi_one (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hI1 : AxiomI1a C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ)) :
    ip7SPsi C I 1 = 0 := by
  have e := ip7SPhi_nsmul h2 h3 h4 h5 hI1 h7 (ip7S_realised_replicate h2 h3 h4 h5 le_rfl)
    le_rfl
  rw [one_nsmul] at e
  linarith

/-- **P5: `ψ` is additive on products**: `ψ(j k) = ψ(j) + ψ(k)` for `j, k ≥ 1`
(`ip7SPhi_nsmul` with `m = 1ʲ`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `j`, `k`: the two factors (implicit)
* `hj`: `1 ≤ j`
* `hk`: `1 ≤ k`

The result is `ip7SPsi C I (j * k) = ip7SPsi C I j + ip7SPsi C I k`. -/
theorem ip7SPsi_mul (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hI1 : AxiomI1a C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ)) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) : ip7SPsi C I (j * k) = ip7SPsi C I j + ip7SPsi C I k := by
  have e := ip7SPhi_nsmul h2 h3 h4 h5 hI1 h7 (ip7S_realised_replicate h2 h3 h4 h5 hj) hk
  rw [Multiset.nsmul_replicate] at e
  show ip7SPhi C I (Multiset.replicate (j * k) 1) = ip7SPhi C I (Multiset.replicate j 1) + _
  rw [mul_comm, e]

/-- **P5: `ψ` increases at every level**: `ψ(k) < ψ(k + 1)` for `k ≥ 1`, by the monotonicity of
(I2a) for `0 ::ₘ 1ᵏ` against `1 ::ₘ 1ᵏ`, and `Φ(0 ::ₘ 1ᵏ) = ψ(k)` (P2).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI2`: (I2a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `k`: the level (implicit)
* `hk`: `1 ≤ k`

The result is `ip7SPsi C I k < ip7SPsi C I (k + 1)`. -/
theorem ip7SPsi_lt_succ (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hI1 : AxiomI1a C I (roundDomain ℝ)) (hI2 : AxiomI2a C I (roundDomain ℝ))
    (hI4 : AxiomI4a C I (roundDomain ℝ)) {k : ℕ} (hk : 1 ≤ k) :
    ip7SPsi C I k < ip7SPsi C I (k + 1) := by
  have hr := ip7S_realised_replicate (I := I) h2 h3 h4 h5 hk
  have h1 : ∃ v, IPAt C I (roundDomain ℝ) (1 ::ₘ Multiset.replicate k 1) v := by
    rw [← Multiset.replicate_succ]
    exact ip7S_realised_replicate h2 h3 h4 h5 (by omega)
  have e := ip7SPhi_lt hI2 ⟨_, ip7S_ipAt_zero_cons h2 h3 h4 hI4 (ip7SPhi_ipAt hr)⟩ h1
    zero_lt_one
  rwa [ip7SPhi_zero_cons h2 h3 h4 hI1 hI4 hr, ← Multiset.replicate_succ] at e

/-- **P5: `ψ` is strictly increasing on the levels `k ≥ 1`** (`ip7SPsi_lt_succ`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI2`: (I2a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain

The result is `StrictMonoOn (ip7SPsi C I) (Ici 1)`. -/
theorem ip7SPsi_strictMonoOn (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hI1 : AxiomI1a C I (roundDomain ℝ)) (hI2 : AxiomI2a C I (roundDomain ℝ))
    (hI4 : AxiomI4a C I (roundDomain ℝ)) : StrictMonoOn (ip7SPsi C I) (Ici 1) :=
  fun _ hj _ _ hjk => Nat.rel_of_forall_rel_succ_of_le_of_lt (· < ·) (f := ip7SPsi C I) (a := 1)
    (fun _ hi => ip7SPsi_lt_succ h2 h3 h4 h5 hI1 hI2 hI4 hi) hj hjk

end IP7S

end SafeAgents
