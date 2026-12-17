import SafeAgents.Power.Axioms.FirstIP

/-!
# `FirstTheoremIP7S` and `FirstTheoremIPRound`: steps U12 to U14, profiles, zeros, the form at
# level one, equality under replacement, the levels, one exchange, the separable form

Steps U12 to U14 of `notes/phase-a-ip-findings.md`, Section 7: the steps P1 to P9 of its
Section 6 as lemmas, and the proof of `FirstTheoremIP7S`, on the Round domain `roundDomain ℝ`
under the readings (C2a), (C3), (C4a) and (C5a) of the level C; P3 takes the named hypothesis
Q1 (`QuasiArithRepSeq`) as an argument (rule 8a). `S` is `[0, γ_C]` (`Icc 0 (gacGap C)`),
`V₀ = S ∪ {1}` is `gacValues C`.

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
* **P6, one exchange** (step U14): `ip7SPhi_exchange`: there are `K ≥ 1` and `y` on `S` with
  `Φ(1ᴷ + y) = ψ(K + 1)`, by the intermediate value theorem.
* **P7, moving the exchange**: `ip7SPhi_exchange_move`: `Φ(1ᵏ + y + x) = Φ(1ᵏ⁺¹ + x)` for every
  `k ≥ 1` and `x` on `S` (P4 with an entry 1 replaced by 0, and with entries added).
* **P8, back to level one**: `ip7SPhi_levels`: `Φ(1ᵏ + x) = F₁((k − 1) ∑ f(y) + ∑ f(x))`.
* **P9, the separable form**: `ip7S_separable` (`IPSeparable`), with `f` extended linearly to
  `[γ_C, 1]`.
* **The claims** `FirstTheoremIP7S` (ruling 97) and `FirstTheoremIPRound` (ruling 103), with
  `firstTheoremIPRound_of_IP7S`, moved from `Trial/Power/Axioms/FirstTheorems.lean` with their
  statements and documentation comments unchanged but for the statuses (rule 37), and their
  proofs `firstTheoremIP7S` and `firstTheoremIPRound`.

**Status**: proved in Lean, with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`). Of the hypotheses of `FirstTheoremIP7S`, (C1a) and (C6a) are not used; P3 does
not use (I7-S), and P6 uses neither Q1 nor (I3a).

**Departures from the note.** P4 is proved for profiles of any sizes: the zeros of P2 that the
note adds by hand are added inside the lemma. P5 adds `ψ k < ψ (k + 1)` for `k ≥ 1` and its
consequence `StrictMonoOn ψ [1, ∞)`; `ψ 0 = Φ 0 = 0` is a value outside the realised profiles.
In P3 the generator is made common by U5 (two entries exchanged) instead of the mean over the
cyclic shifts, and of the glue only its direction from the size 3 to the size `n` is used (U4's
hypothesis). `F₁` is not glued from the outer functions of the sizes: `F₁ u` is `Φ(1 ::ₘ x)`
for any multiset `x` on `S` with `∑ f(x) = u`, well defined because two such profiles, padded
with zeros to one size `n ≥ 3`, have equal powers; it is strictly increasing for the same
reason, and continuous since on `[0, n f(γ_C)]` it is the outer function of the size `n`.
In P6 the path is `c ↦ K • {c, 1}` for `c ∈ S` (the note's `τ γ_C`), and the continuity of
(I2a) is used at the profiles `{c, 1}` only: P5 gives `Φ(K • {c, 1}) = Φ{c, 1} + ψ(K)`. In P7
the exchange is moved down to the level 1 only; adding the entries of `1ᵏ⁻¹ + x` to both
profiles (P4 with `z = 0`) moves it up. In P9 `f̂` and `F` are written with `min` and `max`.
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

/-! ### P6: one exchange -/

/-- the profile `{c, 1}` (`c ::ₘ {1}`) is realised on the Round domain for every `c ∈ V₀`
(`ip7S_realised_iff`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `c`: the entry besides the 1 (implicit)
* `hc`: `c ∈ V₀` (`gacValues C`)

The result is `∃ v, IPAt C I (roundDomain ℝ) (c ::ₘ {1}) v`. -/
private theorem ip7S_realised_pair (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) {c : ℝ} (hc : c ∈ gacValues C) :
    ∃ v, IPAt C I (roundDomain ℝ) (c ::ₘ {1}) v :=
  (ip7S_realised_iff h2 h3 h4 h5 _).2 ⟨by simp, fun y hy => by
    rcases Multiset.mem_cons.1 hy with rfl | hy
    · exact hc
    · rw [Multiset.mem_singleton.1 hy]; exact one_mem_gacValues⟩

/-- the continuity of (I2a) at level one: `c ↦ Φ{c, 1}` (`Φ(c ::ₘ {1})`) is continuous on
`S = [0, γ_C]`, since the lists `[c, 1]` and `[c', 1]` of two such profiles differ by
`|c − c'|` in one entry and by 0 in the other (`NearProfile`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI2`: (I2a) for `C` and `I` on the Round domain

The result is `ContinuousOn (fun c => ip7SPhi C I (c ::ₘ {1})) (Icc 0 (gacGap C))`. -/
private theorem ip7SPhi_continuousOn_pair (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI2 : AxiomI2a C I (roundDomain ℝ)) :
    ContinuousOn (fun c => ip7SPhi C I (c ::ₘ {1})) (Icc 0 (gacGap C)) := by
  refine Metric.continuousOn_iff.2 fun c hc ε hε => ?_
  obtain ⟨δ, hδ, H⟩ :=
    hI2.2 _ _ (ip7SPhi_ipAt (ip7S_realised_pair h2 h3 h4 h5 (Or.inl hc))) ε hε
  refine ⟨δ, hδ, fun c' hc' hcc' => ?_⟩
  rw [Real.dist_eq]
  refine H _ _ (ip7SPhi_ipAt (ip7S_realised_pair h2 h3 h4 h5 (Or.inl hc')))
    ⟨[c, 1], [c', 1], rfl, rfl, ?_⟩
  refine List.Forall₂.cons ?_ (List.Forall₂.cons (by simpa using hδ) List.Forall₂.nil)
  rw [Real.dist_eq] at hcc'
  rwa [abs_sub_comm]

/-- a small increment of the levels: for every `ε > 0` there is `K ≥ 1` with
`ψ(K + 1) − ψ(K) < ε`. Otherwise every increment is at least `ε`, so `ψ(2N) ≥ ψ(N) + N ε`;
since `ψ(2N) = ψ(2) + ψ(N)` (`ip7SPsi_mul`), `ψ(2) ≥ N ε` for every `N ≥ 1`, which no real
number is.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain
* `ε`: the bound (implicit)
* `hε`: `0 < ε`

The result is `∃ K, 1 ≤ K ∧ ip7SPsi C I (K + 1) - ip7SPsi C I K < ε`. -/
private theorem ip7SPsi_exists_small_step (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (h7 : AxiomI7S I (roundDomain ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ip7SPsi C I (K + 1) - ip7SPsi C I K < ε := by
  by_contra hcon
  push Not at hcon
  have hstep : ∀ N : ℕ, 1 ≤ N → ∀ j : ℕ, ip7SPsi C I N + j * ε ≤ ip7SPsi C I (N + j) := by
    intro N hN j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hcon (N + j) (by omega)
      rw [show N + (j + 1) = N + j + 1 by omega]
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (ip7SPsi C I 2 / ε)
  have e := hstep (N + 1) (by omega) (N + 1)
  rw [show N + 1 + (N + 1) = 2 * (N + 1) by ring,
    ip7SPsi_mul h2 h3 h4 h5 hI1 h7 (by norm_num) (by omega)] at e
  rw [div_lt_iff₀ hε] at hN
  push_cast at e
  nlinarith

/-- **P6: one exchange** (`notes/phase-a-ip-findings.md`, Section 6, P6): there are `K ≥ 1` and
a multiset `y` on `S = [0, γ_C]` with `Φ(1ᴷ + y) = ψ(K + 1)`. Let `ε = Φ{γ_C, 1}`; it exceeds
`Φ{0, 1} = ψ(1) = 0` ((I2a), P2, P5). Take `K ≥ 1` with `ψ(K + 1) − ψ(K) < ε`
(`ψ(2N) = ψ(2) + ψ(N)`). By the continuity of (I2a), `c ↦ Φ{c, 1}` is continuous on `S`, and
the intermediate value theorem gives `c ∈ S` with `Φ{c, 1} = ψ(K + 1) − ψ(K)`; then `y = K • {c}`,
since `Φ(K • {c, 1}) = Φ{c, 1} + ψ(K)` (P5).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI2`: (I2a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `h7`: (I7-S) for `I` on the Round domain

The result is `∃ K y, 1 ≤ K ∧ (∀ z ∈ y, z ∈ Icc 0 (gacGap C)) ∧
ip7SPhi C I (Multiset.replicate K 1 + y) = ip7SPsi C I (K + 1)`. -/
theorem ip7SPhi_exchange (h2 : AxiomC2a C (roundDomain ℝ)) (h3 : AxiomC3 C (roundDomain ℝ))
    (h4 : AxiomC4a C (roundDomain ℝ)) (h5 : AxiomC5a C (roundDomain ℝ))
    (hI1 : AxiomI1a C I (roundDomain ℝ)) (hI2 : AxiomI2a C I (roundDomain ℝ))
    (hI4 : AxiomI4a C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ)) :
    ∃ (K : ℕ) (y : Multiset ℝ), 1 ≤ K ∧ (∀ z ∈ y, z ∈ Icc 0 (gacGap C)) ∧
      ip7SPhi C I (Multiset.replicate K 1 + y) = ip7SPsi C I (K + 1) := by
  have hγ := gacGap_pos h2 h3 h5
  have h0 : ip7SPhi C I ((0 : ℝ) ::ₘ {1}) = 0 := by
    have hr := ip7S_realised_replicate (I := I) h2 h3 h4 h5 (le_refl 1)
    rw [Multiset.replicate_one] at hr
    rw [ip7SPhi_zero_cons h2 h3 h4 hI1 hI4 hr, ← ip7SPsi_one h2 h3 h4 h5 hI1 h7, ip7SPsi,
      Multiset.replicate_one]
  have hε : 0 < ip7SPhi C I (gacGap C ::ₘ {1}) := h0 ▸
    ip7SPhi_lt hI2 (ip7S_realised_pair h2 h3 h4 h5 (zero_mem_gacValues h2 h3 h5))
      (ip7S_realised_pair h2 h3 h4 h5 (Or.inl ⟨hγ.le, le_rfl⟩)) hγ
  obtain ⟨K, hK, hKε⟩ := ip7SPsi_exists_small_step h2 h3 h4 h5 hI1 h7 hε
  have hpos := ip7SPsi_lt_succ h2 h3 h4 h5 hI1 hI2 hI4 hK
  obtain ⟨c, hc, hcv⟩ := intermediate_value_Icc hγ.le
    (ip7SPhi_continuousOn_pair h2 h3 h4 h5 hI2)
    (show ip7SPsi C I (K + 1) - ip7SPsi C I K ∈
      Icc (ip7SPhi C I ((0 : ℝ) ::ₘ {1})) (ip7SPhi C I (gacGap C ::ₘ {1})) from
      ⟨by rw [h0]; linarith, hKε.le⟩)
  simp only at hcv
  refine ⟨K, Multiset.replicate K c, hK, fun z hz => (Multiset.eq_of_mem_replicate hz) ▸ hc, ?_⟩
  have e := ip7SPhi_nsmul h2 h3 h4 h5 hI1 h7 (ip7S_realised_pair h2 h3 h4 h5 (Or.inl hc)) hK
  rw [show K • (c ::ₘ {1}) = Multiset.replicate K 1 + Multiset.replicate K c by
    rw [← Multiset.singleton_add, nsmul_add, Multiset.nsmul_singleton, Multiset.nsmul_singleton,
      add_comm], hcv] at e
  rw [e]
  ring

/-! ### P7: moving the exchange -/

/-- a realised profile with more entries on `V₀` is realised (`ip7S_realised_iff`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `r`: the realised profile (implicit)
* `hr`: `r` is realised
* `x`: the entries added (implicit)
* `hx`: every entry of `x` lies in `V₀`

The result is `∃ v, IPAt C I (roundDomain ℝ) (r + x) v`. -/
private theorem ip7S_realised_add (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) {r : Multiset ℝ}
    (hr : ∃ v, IPAt C I (roundDomain ℝ) r v) {x : Multiset ℝ}
    (hx : ∀ z ∈ x, z ∈ gacValues C) : ∃ v, IPAt C I (roundDomain ℝ) (r + x) v := by
  obtain ⟨h1, hV⟩ := (ip7S_realised_iff h2 h3 h4 h5 r).1 hr
  refine (ip7S_realised_iff h2 h3 h4 h5 _).2 ⟨Multiset.mem_add.2 (Or.inl h1), fun z hz => ?_⟩
  rcases Multiset.mem_add.1 hz with hz | hz
  · exact hV z hz
  · exact hx z hz

/-- a realised profile with one more entry in `V₀` is realised (`ip7S_realised_add`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `c`: the entry added (implicit)
* `hc`: `c ∈ V₀`
* `r`: the realised profile (implicit)
* `hr`: `r` is realised

The result is `∃ v, IPAt C I (roundDomain ℝ) (c ::ₘ r) v`. -/
private theorem ip7S_realised_cons (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) {c : ℝ} (hc : c ∈ gacValues C) {r : Multiset ℝ}
    (hr : ∃ v, IPAt C I (roundDomain ℝ) r v) : ∃ v, IPAt C I (roundDomain ℝ) (c ::ₘ r) v := by
  rw [← Multiset.singleton_add, add_comm]
  exact ip7S_realised_add h2 h3 h4 h5 hr fun z hz => (Multiset.mem_singleton.1 hz) ▸ hc

/-- an entry added to two realised profiles of equal power keeps the powers equal: for
`c ∈ V₀`, `Φ(r₁) = Φ(r₂)` gives `Φ(c ::ₘ r₁) = Φ(c ::ₘ r₂)` (P4 with `z = 0` and `z' = c`, and
P2).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI3`: (I3a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `c`: the entry added (implicit)
* `hc`: `c ∈ V₀`
* `r₁`, `r₂`: the two profiles (implicit)
* `h₁`, `h₂`: `r₁` and `r₂` are realised
* `he`: `Φ(r₁) = Φ(r₂)`

The result is `ip7SPhi C I (c ::ₘ r₁) = ip7SPhi C I (c ::ₘ r₂)`. -/
private theorem ip7SPhi_cons_eq (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI3 : AxiomI3a C I (roundDomain ℝ)) (hI4 : AxiomI4a C I (roundDomain ℝ)) {c : ℝ}
    (hc : c ∈ gacValues C) {r₁ r₂ : Multiset ℝ} (h₁ : ∃ v, IPAt C I (roundDomain ℝ) r₁ v)
    (h₂ : ∃ v, IPAt C I (roundDomain ℝ) r₂ v) (he : ip7SPhi C I r₁ = ip7SPhi C I r₂) :
    ip7SPhi C I (c ::ₘ r₁) = ip7SPhi C I (c ::ₘ r₂) := by
  have h0 := zero_mem_gacValues h2 h3 h5
  exact ip7SPhi_replace h2 h3 h4 hI1 hI3 hI4 (ip7S_realised_cons h2 h3 h4 h5 h0 h₁)
    (ip7S_realised_cons h2 h3 h4 h5 h0 h₂) (ip7S_realised_cons h2 h3 h4 h5 hc h₁)
    (ip7S_realised_cons h2 h3 h4 h5 hc h₂)
    (by rw [ip7SPhi_zero_cons h2 h3 h4 hI1 hI4 h₁, ip7SPhi_zero_cons h2 h3 h4 hI1 hI4 h₂, he])

/-- an entry 1 taken from two profiles of equal power keeps the powers equal if what remains is
realised: `Φ(1 ::ₘ r₁) = Φ(1 ::ₘ r₂)` gives `Φ(r₁) = Φ(r₂)` for realised `r₁`, `r₂` (P4 with
`z = 1` and `z' = 0`, and P2).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI3`: (I3a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `r₁`, `r₂`: the two profiles without the entry 1 (implicit)
* `h₁`, `h₂`: `r₁` and `r₂` are realised
* `he`: `Φ(1 ::ₘ r₁) = Φ(1 ::ₘ r₂)`

The result is `ip7SPhi C I r₁ = ip7SPhi C I r₂`. -/
private theorem ip7SPhi_one_cons_cancel (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI3 : AxiomI3a C I (roundDomain ℝ)) (hI4 : AxiomI4a C I (roundDomain ℝ))
    {r₁ r₂ : Multiset ℝ} (h₁ : ∃ v, IPAt C I (roundDomain ℝ) r₁ v)
    (h₂ : ∃ v, IPAt C I (roundDomain ℝ) r₂ v)
    (he : ip7SPhi C I (1 ::ₘ r₁) = ip7SPhi C I (1 ::ₘ r₂)) :
    ip7SPhi C I r₁ = ip7SPhi C I r₂ := by
  have h0 := zero_mem_gacValues h2 h3 h5
  have e := ip7SPhi_replace h2 h3 h4 hI1 hI3 hI4
    (ip7S_realised_cons h2 h3 h4 h5 one_mem_gacValues h₁)
    (ip7S_realised_cons h2 h3 h4 h5 one_mem_gacValues h₂)
    (ip7S_realised_cons h2 h3 h4 h5 h0 h₁) (ip7S_realised_cons h2 h3 h4 h5 h0 h₂) he
  rwa [ip7SPhi_zero_cons h2 h3 h4 hI1 hI4 h₁, ip7SPhi_zero_cons h2 h3 h4 hI1 hI4 h₂] at e

/-- entries added to two realised profiles of equal power keep the powers equal: for a multiset
`x` on `V₀`, `Φ(r₁) = Φ(r₂)` gives `Φ(r₁ + x) = Φ(r₂ + x)` (`ip7SPhi_cons_eq`, one entry at a
time).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI3`: (I3a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `r₁`, `r₂`: the two profiles (implicit)
* `h₁`, `h₂`: `r₁` and `r₂` are realised
* `he`: `Φ(r₁) = Φ(r₂)`
* `x`: the entries added (implicit)
* `hx`: every entry of `x` lies in `V₀`

The result is `ip7SPhi C I (r₁ + x) = ip7SPhi C I (r₂ + x)`. -/
private theorem ip7SPhi_add_eq (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI3 : AxiomI3a C I (roundDomain ℝ)) (hI4 : AxiomI4a C I (roundDomain ℝ))
    {r₁ r₂ : Multiset ℝ} (h₁ : ∃ v, IPAt C I (roundDomain ℝ) r₁ v)
    (h₂ : ∃ v, IPAt C I (roundDomain ℝ) r₂ v) (he : ip7SPhi C I r₁ = ip7SPhi C I r₂)
    {x : Multiset ℝ} (hx : ∀ z ∈ x, z ∈ gacValues C) :
    ip7SPhi C I (r₁ + x) = ip7SPhi C I (r₂ + x) := by
  induction x using Multiset.induction_on with
  | empty => simpa using he
  | cons c x ih =>
    have hx' : ∀ z ∈ x, z ∈ gacValues C := fun z hz => hx z (Multiset.mem_cons_of_mem hz)
    rw [Multiset.add_cons, Multiset.add_cons]
    exact ip7SPhi_cons_eq h2 h3 h4 h5 hI1 hI3 hI4 (hx c (Multiset.mem_cons_self c x))
      (ip7S_realised_add h2 h3 h4 h5 h₁ hx') (ip7S_realised_add h2 h3 h4 h5 h₂ hx') (ih hx')

/-- **P7: moving the exchange** (`notes/phase-a-ip-findings.md`, Section 6, P7): if `K ≥ 1` and
a multiset `y` on `S = [0, γ_C]` satisfy `Φ(1ᴷ + y) = ψ(K + 1)` (P6), then
`Φ(1ᵏ + y + x) = Φ(1ᵏ⁺¹ + x)` for every `k ≥ 1` and every multiset `x` on `S`; with `x = 0`,
`Φ(1ᵏ + y) = ψ(k + 1)`. Down from `K` to 1, an entry 1 is taken from both profiles (P4 with
`z = 1` and `z' = 0`, and P2), so `Φ({1} + y) = Φ{1, 1}`; then the entries of `1ᵏ⁻¹ + x` are
added to both, one at a time (P4 with `z = 0`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI3`: (I3a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `K`: the level of the exchange (implicit)
* `y`: the entries exchanged for one entry 1 (implicit)
* `hK`: `1 ≤ K`
* `hy`: every entry of `y` lies in `S`
* `hKy`: `Φ(1ᴷ + y) = ψ(K + 1)`
* `k`: the level to which the exchange is moved (implicit)
* `hk`: `1 ≤ k`
* `x`: the further entries (implicit)
* `hx`: every entry of `x` lies in `S`

The result is `ip7SPhi C I (Multiset.replicate k 1 + y + x) =
ip7SPhi C I (Multiset.replicate (k + 1) 1 + x)`. -/
theorem ip7SPhi_exchange_move (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI3 : AxiomI3a C I (roundDomain ℝ)) (hI4 : AxiomI4a C I (roundDomain ℝ)) {K : ℕ}
    {y : Multiset ℝ} (hK : 1 ≤ K) (hy : ∀ z ∈ y, z ∈ Icc 0 (gacGap C))
    (hKy : ip7SPhi C I (Multiset.replicate K 1 + y) = ip7SPsi C I (K + 1)) {k : ℕ}
    (hk : 1 ≤ k) {x : Multiset ℝ} (hx : ∀ z ∈ x, z ∈ Icc 0 (gacGap C)) :
    ip7SPhi C I (Multiset.replicate k 1 + y + x) =
      ip7SPhi C I (Multiset.replicate (k + 1) 1 + x) := by
  have hreal : ∀ j : ℕ, ∃ v, IPAt C I (roundDomain ℝ) (Multiset.replicate (j + 1) 1 + y) v :=
    fun j => (ip7S_realised_iff_replicate h2 h3 h4 h5 _).2 ⟨j + 1, y, by omega, hy, rfl⟩
  -- down to the level 1
  have hdown : ∀ j : ℕ, ip7SPhi C I (Multiset.replicate (j + 1) 1 + y) =
      ip7SPsi C I (j + 2) → ip7SPhi C I (1 ::ₘ y) = ip7SPhi C I (1 ::ₘ {1}) := by
    intro j
    induction j with
    | zero =>
      intro e
      rw [Multiset.replicate_one, Multiset.singleton_add] at e
      rw [e, ip7SPsi, Multiset.replicate_succ, Multiset.replicate_one]
    | succ j ih =>
      intro e
      refine ih (ip7SPhi_one_cons_cancel h2 h3 h4 h5 hI1 hI3 hI4 (hreal j)
        (ip7S_realised_replicate h2 h3 h4 h5 (by omega)) ?_)
      rw [← Multiset.cons_add, ← Multiset.replicate_succ, e, ip7SPsi, ← Multiset.replicate_succ]
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have h1 := hdown K' hKy
  -- up to the level `k`, and the entries of `x`
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hw : ∀ z ∈ Multiset.replicate j 1 + x, z ∈ gacValues C := by
    intro z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    · rw [Multiset.eq_of_mem_replicate hz]; exact one_mem_gacValues
    · exact Or.inl (hx z hz)
  have e := ip7SPhi_add_eq h2 h3 h4 h5 hI1 hI3 hI4 (ip7S_realised_one_cons h2 h3 h4 h5 hy)
    (ip7S_realised_pair h2 h3 h4 h5 one_mem_gacValues) h1 hw
  rw [show Multiset.replicate (j + 1) 1 + y + x = 1 ::ₘ y + (Multiset.replicate j 1 + x) by
      simp only [Multiset.replicate_succ, ← Multiset.singleton_add]; abel,
    show Multiset.replicate (j + 1 + 1) 1 + x = 1 ::ₘ {1} + (Multiset.replicate j 1 + x) by
      simp only [Multiset.replicate_succ, ← Multiset.singleton_add]; abel]
  exact e

/-! ### P8: back to level one -/

/-- **P8: back to level one** (`notes/phase-a-ip-findings.md`, Section 6, P8): with a form at
level one, `Φ({1} + x) = F₁(∑ f(x))` for every multiset `x` on `S = [0, γ_C]` (P3), and `K`, `y`
as in P6, `Φ(1ᵏ + x) = F₁((k − 1) Y + ∑ f(x))` with `Y = ∑ f(y)`, for every `k ≥ 1` and every
multiset `x` on `S`. By P7 and induction on `k`, `Φ(1ᵏ + x) = Φ({1} + (k − 1) • y + x)`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `h2`: (C2a) for `C` on the Round domain
* `h3`: (C3) for `C` on the Round domain
* `h4`: (C4a) for `C` on the Round domain
* `h5`: (C5a) for `C` on the Round domain
* `hI1`: (I1a) for `C` and `I` on the Round domain
* `hI3`: (I3a) for `C` and `I` on the Round domain
* `hI4`: (I4a) for `C` and `I` on the Round domain
* `f`, `F₁`: the inner and the outer function at level one (implicit)
* `hF`: `Φ(1 ::ₘ x) = F₁ (∑ f(x))` for every multiset `x` on `S`
* `K`: the level of the exchange (implicit)
* `y`: the entries exchanged for one entry 1 (implicit)
* `hK`: `1 ≤ K`
* `hy`: every entry of `y` lies in `S`
* `hKy`: `Φ(1ᴷ + y) = ψ(K + 1)`
* `k`: the number of entries 1 (implicit)
* `hk`: `1 ≤ k`
* `x`: the other entries (implicit)
* `hx`: every entry of `x` lies in `S`

The result is `ip7SPhi C I (Multiset.replicate k 1 + x) =
F₁ ((k - 1) * (y.map f).sum + (x.map f).sum)`. -/
theorem ip7SPhi_levels (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI3 : AxiomI3a C I (roundDomain ℝ)) (hI4 : AxiomI4a C I (roundDomain ℝ)) {f F₁ : ℝ → ℝ}
    (hF : ∀ x : Multiset ℝ, (∀ z ∈ x, z ∈ Icc 0 (gacGap C)) →
      ip7SPhi C I (1 ::ₘ x) = F₁ (x.map f).sum) {K : ℕ}
    {y : Multiset ℝ} (hK : 1 ≤ K) (hy : ∀ z ∈ y, z ∈ Icc 0 (gacGap C))
    (hKy : ip7SPhi C I (Multiset.replicate K 1 + y) = ip7SPsi C I (K + 1)) {k : ℕ}
    (hk : 1 ≤ k) {x : Multiset ℝ} (hx : ∀ z ∈ x, z ∈ Icc 0 (gacGap C)) :
    ip7SPhi C I (Multiset.replicate k 1 + x) =
      F₁ (((k : ℝ) - 1) * (y.map f).sum + (x.map f).sum) := by
  have hS : ∀ (j : ℕ) (w : Multiset ℝ), (∀ z ∈ w, z ∈ Icc 0 (gacGap C)) →
      ∀ z ∈ j • y + w, z ∈ Icc 0 (gacGap C) := by
    intro j w hw z hz
    rcases Multiset.mem_add.1 hz with hz | hz
    · exact hy z (Multiset.mem_of_mem_nsmul hz)
    · exact hw z hz
  have hind : ∀ (j : ℕ) (w : Multiset ℝ), (∀ z ∈ w, z ∈ Icc 0 (gacGap C)) →
      ip7SPhi C I (Multiset.replicate (j + 1) 1 + w) = ip7SPhi C I (1 ::ₘ (j • y + w)) := by
    intro j
    induction j with
    | zero =>
      intro w _
      rw [zero_add, Multiset.replicate_one, Multiset.singleton_add, zero_nsmul, zero_add]
    | succ j ih =>
      intro w hw
      have hyw : ∀ z ∈ y + w, z ∈ Icc 0 (gacGap C) := by
        intro z hz
        rcases Multiset.mem_add.1 hz with hz | hz
        · exact hy z hz
        · exact hw z hz
      rw [← ip7SPhi_exchange_move h2 h3 h4 h5 hI1 hI3 hI4 hK hy hKy (by omega) hw, add_assoc,
        ih _ hyw, succ_nsmul, add_assoc]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [hind j x hx, hF _ (hS j x hx), Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul,
    Multiset.sum_nsmul, nsmul_eq_mul]
  push_cast
  ring_nf

/-! ### P9: the separable form -/

/-- **P9: the separable form** (`notes/phase-a-ip-findings.md`, Section 6, P9): under Q1, (C2a),
(C3), (C4a), (C5a), (I1a) to (I4a) and (I7-S), individual power has the separable form on the
Round domain (`IPSeparable`). With `f`, `F₁` of P3 and `K`, `y` of P6, `Y = ∑ f(y)` exceeds
`f(γ_C)`: `Φ{γ_C, 1} < Φ{1, 1} = Φ({1} + y)` ((I2a), P7), and `F₁` is strictly increasing. The
inner function `f̂` is `f` on `[0, γ_C]` and linear on `[γ_C, 1]` from `f(γ_C)` to `f̂(1) = Y`;
the outer function `F` is `F₁(X − Y)` for `X ≥ Y` and `F₁(0) + X − Y` below `Y` (both written
with `min` and `max`). For a realised profile `1ᵏ + x` (P1), `∑ f̂ = k Y + ∑ f(x)` and
`F(k Y + ∑ f(x)) = Φ(1ᵏ + x)` (P8); with (I1a) and `sum_goals_eq_capProfile` this is
`IPSumForm C I (roundDomain ℝ) f̂ F`.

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
* `h7`: (I7-S) for `I` on the Round domain

The result is `IPSeparable C I (roundDomain ℝ)`. -/
theorem ip7S_separable (hQ1 : QuasiArithRepSeq) (h2 : AxiomC2a C (roundDomain ℝ))
    (h3 : AxiomC3 C (roundDomain ℝ)) (h4 : AxiomC4a C (roundDomain ℝ))
    (h5 : AxiomC5a C (roundDomain ℝ)) (hI1 : AxiomI1a C I (roundDomain ℝ))
    (hI2 : AxiomI2a C I (roundDomain ℝ)) (hI3 : AxiomI3a C I (roundDomain ℝ))
    (hI4 : AxiomI4a C I (roundDomain ℝ)) (h7 : AxiomI7S I (roundDomain ℝ)) :
    IPSeparable C I (roundDomain ℝ) := by
  obtain ⟨f, F₁, hfc, hfm, hf0, hF₁c, hF₁m, hF⟩ :=
    ip7SPhi_levelOne hQ1 h2 h3 h4 h5 hI1 hI2 hI3 hI4
  obtain ⟨K, y, hK, hy, hKy⟩ := ip7SPhi_exchange h2 h3 h4 h5 hI1 hI2 hI4 h7
  have hγ := gacGap_pos h2 h3 h5
  have hγ1 := gacGap_lt_one h3
  set γ := gacGap C with hγdef
  have h0S : (0 : ℝ) ∈ Icc 0 γ := ⟨le_rfl, hγ.le⟩
  have hγS : γ ∈ Icc 0 γ := ⟨hγ.le, le_rfl⟩
  have hfnn : ∀ z ∈ Icc 0 γ, 0 ≤ f z := fun z hz => hf0 ▸ hfm.monotoneOn h0S hz hz.1
  have hsnn : ∀ x : Multiset ℝ, (∀ z ∈ x, z ∈ Icc 0 γ) → 0 ≤ (x.map f).sum := by
    intro x hx
    refine Multiset.sum_nonneg fun a ha => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ha
    exact hfnn z (hx z hz)
  set Y := (y.map f).sum with hYdef
  -- `Y > f(γ_C)`
  have hY : f γ < Y := by
    have hl := ip7SPhi_lt hI2 (ip7S_realised_pair h2 h3 h4 h5 (Or.inl hγS))
      (ip7S_realised_pair h2 h3 h4 h5 one_mem_gacValues) hγ1
    have e₁ : ip7SPhi C I (γ ::ₘ {1}) = F₁ (f γ) := by
      rw [← Multiset.cons_zero, Multiset.cons_swap, Multiset.cons_zero,
        hF _ fun z hz => (Multiset.mem_singleton.1 hz) ▸ hγS]
      simp
    have e₂ : ip7SPhi C I ((1 : ℝ) ::ₘ {1}) = F₁ Y := by
      have := ip7SPhi_exchange_move h2 h3 h4 h5 hI1 hI3 hI4 hK hy hKy le_rfl
        (x := 0) (fun z hz => absurd hz (Multiset.notMem_zero z))
      rw [add_zero, add_zero, Multiset.replicate_one, Multiset.singleton_add] at this
      rw [show ((1 : ℝ) ::ₘ {1}) = Multiset.replicate (1 + 1) 1 by rfl, ← this, hF _ hy]
    rw [e₁, e₂] at hl
    exact (hF₁m.lt_iff_lt (hfnn γ hγS) (hsnn y hy)).1 hl
  set sl := (Y - f γ) / (1 - γ) with hsl
  have hsl0 : 0 < sl := div_pos (by linarith) (by linarith)
  set fh : ℝ → ℝ := fun z => f (min z γ) + (max z γ - γ) * sl with hfh
  set F : ℝ → ℝ := fun X => F₁ (max (X - Y) 0) + min (X - Y) 0 with hFdef
  refine ⟨fh, F, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `f̂` is continuous on `[0, 1]`
    rw [hfh]
    refine ContinuousOn.add ?_ ?_
    · exact hfc.comp (continuous_id.min continuous_const).continuousOn
        fun z hz => ⟨le_min hz.1 hγ.le, min_le_right _ _⟩
    · exact (((continuous_id.max continuous_const).sub continuous_const).mul
        continuous_const).continuousOn
  · -- `f̂` is strictly increasing on `[0, 1]`
    intro a ha b hb hab
    have hma : min a γ ∈ Icc 0 γ := ⟨le_min ha.1 hγ.le, min_le_right _ _⟩
    have hmb : min b γ ∈ Icc 0 γ := ⟨le_min hb.1 hγ.le, min_le_right _ _⟩
    rcases lt_or_ge a γ with haγ | haγ
    · have e₁ : f (min a γ) < f (min b γ) :=
        hfm hma hmb (by rw [min_eq_left haγ.le]; exact lt_min hab haγ)
      have e₂ : (max a γ - γ) * sl ≤ (max b γ - γ) * sl :=
        mul_le_mul_of_nonneg_right (by linarith [max_le_max hab.le (le_refl γ)]) hsl0.le
      simp only [fh]
      linarith
    · have e₁ : f (min a γ) ≤ f (min b γ) := hfm.monotoneOn hma hmb (min_le_min hab.le le_rfl)
      have e₂ : (max a γ - γ) * sl < (max b γ - γ) * sl :=
        mul_lt_mul_of_pos_right
          (by rw [max_eq_left haγ, max_eq_left (haγ.trans hab.le)]; linarith) hsl0
      simp only [fh]
      linarith
  · -- `f̂(0) = 0`
    simp only [fh, min_eq_left hγ.le, max_eq_right hγ.le, sub_self, zero_mul, add_zero, hf0]
  · -- `F` is continuous on `(0, ∞)`
    rw [hFdef]
    exact ((hF₁c.comp_continuous ((continuous_id.sub continuous_const).max continuous_const)
      fun X => Set.mem_Ici.2 (le_max_right _ _)).add
      ((continuous_id.sub continuous_const).min continuous_const)).continuousOn
  · -- `F` is strictly increasing on `(0, ∞)`
    intro a _ b _ hab
    simp only [F]
    rcases lt_or_ge a Y with haY | haY
    · have e₁ : F₁ (max (a - Y) 0) ≤ F₁ (max (b - Y) 0) :=
        hF₁m.monotoneOn (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _))
          (max_le_max (by linarith) le_rfl)
      have e₂ : min (a - Y) 0 < min (b - Y) 0 := by
        rw [min_eq_left (by linarith : a - Y ≤ 0)]
        exact lt_min (by linarith) (by linarith)
      linarith
    · have e₁ : F₁ (max (a - Y) 0) < F₁ (max (b - Y) 0) := by
        rw [max_eq_left (by linarith : (0 : ℝ) ≤ a - Y),
          max_eq_left (by linarith : (0 : ℝ) ≤ b - Y)]
        exact hF₁m (show (0 : ℝ) ≤ a - Y by linarith) (show (0 : ℝ) ≤ b - Y by linarith)
          (by linarith)
      have e₂ : min (a - Y) 0 = min (b - Y) 0 := by
        rw [min_eq_right (by linarith : (0 : ℝ) ≤ a - Y),
          min_eq_right (by linarith : (0 : ℝ) ≤ b - Y)]
      linarith
  · -- the sum form, from P8
    intro n St Ar Ah Γ M πr h s hM
    have hat : IPAt C I (roundDomain ℝ) (capProfile C M πr h s) (I.val M πr h s) :=
      ⟨n, St, Ar, Ah, Γ, M, πr, h, s, hM, rfl, rfl⟩
    rw [sum_goals_eq_capProfile, ← ip7SPhi_eq hI1 hat]
    obtain ⟨k, x, hk, hx, hm⟩ := (ip7S_realised_iff_replicate h2 h3 h4 h5 _).1 ⟨_, hat⟩
    rw [hm, ip7SPhi_levels h2 h3 h4 h5 hI1 hI3 hI4 hF hK hy hKy hk hx]
    have hfh1 : fh 1 = Y := by
      simp only [hfh]
      rw [min_eq_right hγ1.le, max_eq_left hγ1.le, hsl]
      field_simp
      ring
    have hfhS : ∀ z ∈ x, fh z = f z := by
      intro z hz
      simp only [hfh]
      rw [min_eq_left (show z ≤ γ from (hx z hz).2), max_eq_right (show z ≤ γ from (hx z hz).2),
        sub_self, zero_mul, add_zero]
    have hsum : ((Multiset.replicate k 1 + x).map fh).sum = k * Y + (x.map f).sum := by
      rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
        hfh1, nsmul_eq_mul, Multiset.map_congr rfl hfhS]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hnn : 0 ≤ ((k : ℝ) - 1) * Y + (x.map f).sum :=
      add_nonneg (mul_nonneg (by linarith) (by linarith [hfnn γ hγS])) (hsnn x hx)
    simp only [hsum, hFdef, ← hYdef]
    rw [show (k : ℝ) * Y + (x.map f).sum - Y = ((k : ℝ) - 1) * Y + (x.map f).sum by ring,
      max_eq_left hnn, min_eq_right hnn, add_zero]

end IP7S

/-! ### The first theorems -/

/-- **Part 1 of Proposition 2 on the Round domain, with (I7-S) added** (ruling 97): with the
readings of the level C as in `FirstTheoremIP`, (I1a) to (I4a) and (I7-S) give the separable
form on the Round domain over the real numbers.  Proved below, `firstTheoremIP7S`.

Status [proved in Lean, standard axioms only] (`notes/phase-a-ip-findings.md`, Section 6): Q1 is
applied at level one only, `Φ({1} + x) = F₁(∑ f(x))` on `[0, γ_C]` (P3); (I7-S) gives the levels
`ψ(k) = Φ(1ᵏ)` and one exchange `Φ(1ᴷ + y) = ψ(K + 1)` with `y` on `[0, γ_C]` (P5, P6), which
(I3a), with an entry 1 replaced by 0, moves to every level (P7).  So
`Φ(1ᵏ + x) = F₁((k − 1) ∑ f(y) + ∑ f(x))` (P8), and `f` extended linearly to `[γ_C, 1]` with
the value `∑ f(y)` at 1 gives the separable form (P9).  (C1a) and (C6a) are not used.  The
lexicographic counter-model of `FirstTheoremIP` fails (I7-S), so it does not refute this
statement.

The claim has no parameters; inside it, the named hypothesis Q1 (`QuasiArithRepSeq`) comes first,
then the capability `C` and the individual power `I` on the Round domain over ℝ, the readings
(C1a) to (C6a) of the level C (as in `FirstTheoremIP`), the axioms (I1a) to (I4a) and (I7-S)
(`AxiomI7S`).  Its conclusion is the separable form, `IPSeparable`. -/
def FirstTheoremIP7S : Prop :=
  QuasiArithRepSeq →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) → IPSeparable C I (roundDomain ℝ)

/-- **`FirstTheoremIP7S` holds** (proved in Lean; the claim of ruling 97): P9,
`ip7S_separable`.  (C1a) and (C6a) are not used.

The theorem has no parameters; it proves the claim `FirstTheoremIP7S`, whose hypotheses are named
there. -/
theorem firstTheoremIP7S : FirstTheoremIP7S := by
  intro hQ1 C I _ h2 h3 h4 h5 _ hI1 hI2 hI3 hI4 h7
  exact ip7S_separable hQ1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 h7

/-- **Parts 1 and 4 of Proposition 2 on the Round domain, from named hypotheses only** (ruling
103; `notes/phase-a-ip-findings.md`, Section 8, point 3): with Q1 and Q3, the readings of the
level C of `FirstTheoremIP`, (I1a) to (I4a) and (I7-S), individual power has the logarithmic form
`λ ld ∑_g φ(C^g)`; with (I5a), `φ` is strictly convex on `[0, c]` for every capability `c < 1`
that occurs (ruling 98).  Unlike `FirstTheoremIP4SRound`, the separable form is not a hypothesis:
`FirstTheoremIP7S` supplies it.

The claim has no parameters; inside it, the named hypotheses Q1 (`QuasiArithRepSeq`) and Q3
(`AdditiveOuter`, rule 8a) come first, then the capability `C` (the level C) and the individual
power `I` (the level I), the readings of the level C on the Round domain over ℝ, and the axioms
(I1a) to (I4a) and (I7-S).  Its conclusion is `IPLogForm`, and with (I5a) `IPLogFormConvexRealised`.
Status [proved in Lean, standard axioms only]: it follows from `FirstTheoremIP7S` and
`firstTheoremIP4SRound` (`firstTheoremIPRound_of_IP7S` below), and so holds
(`firstTheoremIPRound` below, steps U12 to U14 of `notes/phase-a-ip-findings.md`). -/
def FirstTheoremIPRound : Prop :=
  QuasiArithRepSeq → AdditiveOuter →
  ∀ (C : RoundGACObject ℝ) (I : RoundIPObject ℝ),
    AxiomC1a C (roundDomain ℝ) → AxiomC2a C (roundDomain ℝ) → AxiomC3 C (roundDomain ℝ) →
    AxiomC4a C (roundDomain ℝ) → AxiomC5a C (roundDomain ℝ) → AxiomC6a C (roundDomain ℝ) →
    AxiomI1a C I (roundDomain ℝ) → AxiomI2a C I (roundDomain ℝ) →
    AxiomI3a C I (roundDomain ℝ) → AxiomI4a C I (roundDomain ℝ) →
    AxiomI7S I (roundDomain ℝ) →
    IPLogForm C I (roundDomain ℝ) ∧
      (AxiomI5a C I (roundDomain ℝ) → IPLogFormConvexRealised C I (roundDomain ℝ))

/-- `FirstTheoremIPRound` from `FirstTheoremIP7S`: the separable form that `FirstTheoremIP7S`
gives is the hypothesis of `firstTheoremIP4SRound`.

* `h7S`: the Round candidate `FirstTheoremIP7S` (ruling 97)

The result is `FirstTheoremIPRound`. -/
theorem firstTheoremIPRound_of_IP7S (h7S : FirstTheoremIP7S) : FirstTheoremIPRound := by
  intro hQ1 hAO C I h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7
  exact firstTheoremIP4SRound hAO C I h1 h2 h3 h4 h5 h6 i1 i2 i3 i4
    (h7S hQ1 C I h1 h2 h3 h4 h5 h6 i1 i2 i3 i4 i7) i7

/-- **`FirstTheoremIPRound` holds** (proved in Lean; the claim of ruling 103):
`firstTheoremIPRound_of_IP7S` with `firstTheoremIP7S`.  (C1a) and (C6a) are not used.

The theorem has no parameters; it proves the claim `FirstTheoremIPRound`, whose hypotheses are
named there. -/
theorem firstTheoremIPRound : FirstTheoremIPRound :=
  firstTheoremIPRound_of_IP7S firstTheoremIP7S

end SafeAgents
