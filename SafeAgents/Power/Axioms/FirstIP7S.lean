import SafeAgents.Power.Axioms.FirstIP

/-!
# Step U12 of `FirstTheoremIP7S`: profiles, zeros, equality under replacement, the levels

Step U12 of `notes/phase-a-ip-findings.md`, Section 7: the steps P1, P2, P4 and P5 of its
Section 6, as lemmas for the proof of `FirstTheoremIP7S` (steps U13 and U14), on the Round
domain `roundDomain ℝ` under the readings (C2a), (C3), (C4a) and (C5a) of the level C. `S` is
`[0, γ_C]` (`Icc 0 (gacGap C)`), `V₀ = S ∪ {1}` is `gacValues C`.

* **The dependence** `ip7SPhi` (`Φ`): the power of a realised profile, and 0 elsewhere;
  `ip7SPhi_ipAt` (a realised profile has the power `Φ`), `ip7SPhi_eq` (and only that one, by
  (I1a)); `ip7SPsi` (`ψ k = Φ(1ᵏ)`).
* **P1, profiles**: `ip7S_realised_iff` (the realised profiles are those that contain 1 and lie
  on `V₀`, by `LemmaV4`) and `ip7S_realised_iff_replicate` (they are the `1ᵏ + x` with `k ≥ 1`
  and `x` on `S`); `ip7SPhi_lt`, the monotonicity of (I2a) for `Φ`.
* **P2, zeros**: `ip7S_ipAt_zero_cons` (an entry 0 added to a realised profile keeps the power:
  `addGoal` with the empty target, `GACSim.addGoal`, (C2a) and (I4a)), so (I4b) holds
  (`ip7S_axiomI4b`); `ip7SPhi_zero_cons`, `ip7S_ipAt_add_zeros`, `ip7SPhi_add_zeros`.
* **P4, equality under replacement**: `ip7SPhi_replace`, from (I3a) in both orders, for
  profiles of any sizes (matched by zeros, P2).
* **P5, the levels**: `ip7SPhi_nsmul` (`Φ(k • m) = Φ(m) + ψ(k)`, (I7-S) at the product of R3
  with R4, `LemmaV5`), `ip7SPsi_one`, `ip7SPsi_mul`, `ip7SPsi_lt_succ`, `ip7SPsi_strictMonoOn`.

**Status**: proved in Lean, with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`). Of the hypotheses of `FirstTheoremIP7S`, (C1a), (C6a) are not used here.

**Departures from the note.** P4 is proved for profiles of any sizes: the zeros of P2 that the
note adds by hand are added inside the lemma. P5 adds `ψ k < ψ (k + 1)` for `k ≥ 1` and its
consequence `StrictMonoOn ψ [1, ∞)`; `ψ 0 = Φ 0 = 0` is a value outside the realised profiles.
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
