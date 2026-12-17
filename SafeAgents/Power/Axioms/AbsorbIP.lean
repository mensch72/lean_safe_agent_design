import SafeAgents.Power.Axioms.AbsorbRealise
import SafeAgents.Power.Axioms.FirstIP7S

/-!
# Step U16, level I: individual power on a closed domain carried to the Round domain

Step U16 of `notes/phase-a-ip-findings.md`, Section 7, at the level I, after
`SafeAgents/Power/Axioms/AbsorbRealise.lean`. Let `𝒟` be a closed domain (`AbsorbClosed`), the
part of the Round domain with absorbing goals among them (`absorbClosed_absorbing`), and let `C`
and `I` satisfy on `𝒟` the readings that `FirstTheoremIP7S` takes, with (I7o) in place of
(I7-S). Then `C' = absorbExt C` and `I' = absorbIP C I 𝒟` satisfy them on the Round domain, and
P1 to P9 of `SafeAgents/Power/Axioms/FirstIP7S.lean` apply to them as they stand; on the models
of `𝒟`, `C'` is `C` and `I'` is `I`.

* **The dependence on `𝒟`** `absorbPhi C I 𝒟` (`Φ`): the power of a profile realised on `𝒟`,
  and 0 elsewhere (`absorbPhi_ipAt`, `absorbPhi_eq`).
* **The extension** `absorbIP C I 𝒟`: `I'(M, π, h, s) = Φ(capProfile C' M π h s)`. Every
  profile of `C'` on the Round domain, `1 ::ₘ m'` with `m'` on `V₀` of `C'` (`LemmaV4` for
  `C'`), is realised on `𝒟` at the root of R3 (`absorb_ipAt_one_cons`, `absorb_realised_of_ext`),
  so `IPAt C' I'` on the Round domain gives `IPAt C I` on `𝒟` (`absorbIP_ipAt`), and (I1a),
  (I2a), (I3a) carry over (`absorbIP_axiomI1a` to `absorbIP_axiomI3a`).
* **(I4a)**: an entry 0 keeps the power on `𝒟` (`absorb_ipAt_zero_cons`: a goal of the empty
  set, (C2a), `GACSim.addGoal` for `C'` and (I4a) on `𝒟`), and `GACSim.addGoal` for `C'` gives
  the new profile on the Round domain (`absorbIP_axiomI4a`).
* **(I7-S)**: `Φ(k • m) = Φ(m) + Φ(1ᵏ)` on `𝒟` for `m = 1 ::ₘ vs` with `vs` on `V₀`, by (I7o) at
  the product of R3 for `vs` with R3 for `1ᵏ⁻¹`, both one-shot at the root
  (`absorb_ipAt_nsmul`, with `absorb_prod_val`); with `LemmaV5` for `C'`, (I7-S) holds for `I'`
  (`absorbIP_axiomI7S`).
* **The separable form**: `absorb_separable` (`IPSeparable C' I'` on the Round domain, by
  `ip7S_separable`), and on `𝒟` itself `absorb_ipSeparable` (`IPSeparable C I 𝒟`), since
  `I' = I` on the models of `𝒟` (`absorbIP_val_eq`).

**Status**: proved in Lean, with the standard axioms only (`propext`, `Classical.choice`,
`Quot.sound`). Not used: (C1a), (C6a), (CM), (I5a), (I6a). (I7o) is used on products of two
models R3 only, which are one-shot at the pair of roots.
-/

namespace SafeAgents

section IP

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {𝒟 : RoundDomain ℝ}

open Classical in
/-- **The dependence `Φ` of individual power on the profile, on a domain**: the power of a
profile `m` realised on `𝒟` (`IPAt`), chosen if `m` is realised, and 0 otherwise. With (I1a)
the power of a realised profile is unique (`absorbPhi_eq`).

* `C`: the capability object (level C) on the Round domain over ℝ
* `I`: the individual power object (level I) on the Round domain over ℝ
* `𝒟`: the domain
* `m`: the profile

The result is a real number, `Φ(m)`. -/
noncomputable def absorbPhi (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ)
    (m : Multiset ℝ) : ℝ :=
  if h : ∃ v, IPAt C I 𝒟 m v then h.choose else 0

/-- **a realised profile has the power `Φ`**: if `m` is realised on `𝒟` with some power, it is
realised with the power `absorbPhi C I 𝒟 m`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the domain (implicit)
* `m`: the profile (implicit)
* `hm`: `m` is realised: `IPAt C I 𝒟 m v` for some `v`

The result is `IPAt C I 𝒟 m (absorbPhi C I 𝒟 m)`. -/
theorem absorbPhi_ipAt {m : Multiset ℝ} (hm : ∃ v, IPAt C I 𝒟 m v) :
    IPAt C I 𝒟 m (absorbPhi C I 𝒟 m) := by
  unfold absorbPhi
  split_ifs
  exact Exists.choose_spec ‹_›

/-- **`Φ` is the power of every realised profile** ((I1a)): if `m` is realised on `𝒟` with the
power `v`, then `Φ(m) = v`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the domain (implicit)
* `hI1`: (I1a) for `C` and `I` on `𝒟`
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: `IPAt C I 𝒟 m v`

The result is `absorbPhi C I 𝒟 m = v`. -/
theorem absorbPhi_eq (hI1 : AxiomI1a C I 𝒟) {m : Multiset ℝ} {v : ℝ} (hmv : IPAt C I 𝒟 m v) :
    absorbPhi C I 𝒟 m = v :=
  hI1 m _ v (absorbPhi_ipAt ⟨v, hmv⟩) hmv

/-- **The extension of individual power to the Round domain**: the power at `s` is `Φ` on `𝒟`
(`absorbPhi C I 𝒟`) of the profile of the extended capability `absorbExt C` at `s`.

* `C`: the capability object (level C) on the Round domain over ℝ
* `I`: the individual power object (level I) on the Round domain over ℝ
* `𝒟`: the domain

The result is the individual power object `I'` with
`I'(M, π, h, s) = absorbPhi C I 𝒟 (capProfile (absorbExt C) M π h s)`. -/
noncomputable def absorbIP (C : RoundGACObject ℝ) (I : RoundIPObject ℝ) (𝒟 : RoundDomain ℝ) :
    RoundIPObject ℝ where
  val M π h s := absorbPhi C I 𝒟 (capProfile (absorbExt C) M π h s)

/-- **R3 realises the profile `1 ::ₘ vs` on the closed domain** for every list `vs` on `V₀` of the
extension, with the power of `I` at its root: R3 for `vs` with the probabilities `gacInv` of the
extension lies in `𝒟`, where the extension is `C` (`absorbExt_capProfile`), and R3 has the
profile `1 ::ₘ vs` for the extension (`profileModel_capProfile`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: (C5a) for `C` on `𝒟`
* `vs`: the values besides the 1 (implicit)
* `hvs`: every entry of `vs` lies in `gacValues (absorbExt C)`

The result is `IPAt C I 𝒟 (1 ::ₘ vs) (I.val R3 unitPolicy 0 .root)`, with R3 the model
`profileModel vs (gacInv (absorbExt C))`. -/
theorem absorb_ipAt_one_cons (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (h5 : AxiomC5a C 𝒟) {vs : List ℝ}
    (hvs : ∀ x ∈ vs, x ∈ gacValues (absorbExt C)) :
    IPAt C I 𝒟 (1 ::ₘ (vs : Multiset ℝ))
      (I.val (profileModel vs (gacInv (absorbExt C))) unitPolicy 0 .root) := by
  have hA : Adm 𝒟 (profileModel vs (gacInv (absorbExt C))) unitPolicy :=
    ⟨hD.profile _ _, (profileModel_adm _ _).2⟩
  refine ⟨_, _, _, _, _, _, _, 0, .root, hA, ?_, rfl⟩
  rw [← absorbExt_capProfile hD h2 h3 h4 hA, profileModel_capProfile (absorbExt_axiomC2a hD h2)
    (absorbExt_axiomC3 hD h3) (absorbExt_axiomC4a hD h4) (absorbExt_axiomC5a hD h5) vs hvs]

/-- **Every profile of the extension on the Round domain is realised on the closed domain**: it
is `1 ::ₘ m'` with `m'` on `V₀` of the extension (`LemmaV4` for the extension), realised on `𝒟`
by `absorb_ipAt_one_cons`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: (C5a) for `C` on `𝒟`
* `J`: any individual power object on the Round domain (implicit)
* `m`: the profile (implicit)
* `v`: the power of `J` (implicit)
* `hmv`: `IPAt (absorbExt C) J (roundDomain ℝ) m v`

The result is `∃ w, IPAt C I 𝒟 m w`. -/
theorem absorb_realised_of_ext (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (h5 : AxiomC5a C 𝒟) {J : RoundIPObject ℝ} {m : Multiset ℝ} {v : ℝ}
    (hmv : IPAt (absorbExt C) J (roundDomain ℝ) m v) : ∃ w, IPAt C I 𝒟 m w := by
  obtain ⟨m', rfl, hm'⟩ := (LemmaV4 (absorbExt_axiomC2a hD h2) (absorbExt_axiomC3 hD h3)
    (absorbExt_axiomC4a hD h4) (absorbExt_axiomC5a hD h5) J).2 m v hmv
  have := absorb_ipAt_one_cons (I := I) hD h2 h3 h4 h5 (vs := m'.toList)
    fun x hx => hm' x (Multiset.mem_toList.1 hx)
  rw [Multiset.coe_toList] at this
  exact ⟨_, this⟩

/-- **The power of the extension is `Φ` of the profile**: a profile realised by the extensions on
the Round domain has the power `absorbPhi C I 𝒟 m`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the domain (implicit)
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: `IPAt (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ) m v`

The result is `v = absorbPhi C I 𝒟 m`. -/
theorem absorbIP_ipAt_eq {m : Multiset ℝ} {v : ℝ}
    (hmv : IPAt (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ) m v) : v = absorbPhi C I 𝒟 m := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, s, hM, rfl, rfl⟩ := hmv
  rfl

/-- **A profile and power of the extensions on the Round domain are realised by `C` and `I` on
the closed domain** (`absorbIP_ipAt_eq`, `absorb_realised_of_ext`, `absorbPhi_ipAt`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: (C5a) for `C` on `𝒟`
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: `IPAt (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ) m v`

The result is `IPAt C I 𝒟 m v`. -/
theorem absorbIP_ipAt (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (h5 : AxiomC5a C 𝒟) {m : Multiset ℝ} {v : ℝ}
    (hmv : IPAt (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ) m v) : IPAt C I 𝒟 m v := by
  rw [absorbIP_ipAt_eq hmv]
  exact absorbPhi_ipAt (absorb_realised_of_ext hD h2 h3 h4 h5 hmv)

/-- **(I1a) holds for the extensions on the Round domain**, with no hypothesis: both powers are
`Φ` of the profile (`absorbIP_ipAt_eq`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the domain (implicit)

The result is `AxiomI1a (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ)`. -/
theorem absorbIP_axiomI1a : AxiomI1a (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ) :=
  fun _ _ _ hv hv' => (absorbIP_ipAt_eq hv).trans (absorbIP_ipAt_eq hv').symm

/-- **(I2a) carries to the extensions** (`absorbIP_ipAt`, in both parts).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: (C5a) for `C` on `𝒟`
* `hI2`: (I2a) for `C` and `I` on `𝒟`

The result is `AxiomI2a (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ)`. -/
theorem absorbIP_axiomI2a (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (h5 : AxiomC5a C 𝒟) (hI2 : AxiomI2a C I 𝒟) :
    AxiomI2a (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ) := by
  refine ⟨fun r x y v w hv hw hxy => hI2.1 r x y v w (absorbIP_ipAt hD h2 h3 h4 h5 hv)
    (absorbIP_ipAt hD h2 h3 h4 h5 hw) hxy, fun m v hv ε hε => ?_⟩
  obtain ⟨δ, hδ, H⟩ := hI2.2 m v (absorbIP_ipAt hD h2 h3 h4 h5 hv) ε hε
  exact ⟨δ, hδ, fun m' v' hv' hm => H m' v' (absorbIP_ipAt hD h2 h3 h4 h5 hv') hm⟩

/-- **(I3a) carries to the extensions** (`absorbIP_ipAt`, at the four profiles).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: (C5a) for `C` on `𝒟`
* `hI3`: (I3a) for `C` and `I` on `𝒟`

The result is `AxiomI3a (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ)`. -/
theorem absorbIP_axiomI3a (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (h5 : AxiomC5a C 𝒟) (hI3 : AxiomI3a C I 𝒟) :
    AxiomI3a (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ) :=
  fun r₁ r₂ z z' v₁ v₂ v₁' v₂' hc h₁ h₂ h₁' h₂' => hI3 r₁ r₂ z z' v₁ v₂ v₁' v₂' hc
    (absorbIP_ipAt hD h2 h3 h4 h5 h₁) (absorbIP_ipAt hD h2 h3 h4 h5 h₂)
    (absorbIP_ipAt hD h2 h3 h4 h5 h₁') (absorbIP_ipAt hD h2 h3 h4 h5 h₂')

/-- **P2 on the closed domain: an entry 0 keeps the power**: if `m` is realised on `𝒟` with the
power `v`, so is `0 ::ₘ m`, at the model with a goal of the empty set added (it lies in `𝒟`); the
new goal has the capability 0 by (C2a), the old goals keep theirs (`absorbExt_val_eq` and
`GACSim.addGoal` for the extension), and (I4a) keeps the power.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `hI4`: (I4a) for `C` and `I` on `𝒟`
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: `IPAt C I 𝒟 m v`

The result is `IPAt C I 𝒟 (0 ::ₘ m) v`. -/
theorem absorb_ipAt_zero_cons (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (hI4 : AxiomI4a C I 𝒟) {m : Multiset ℝ} {v : ℝ}
    (hmv : IPAt C I 𝒟 m v) : IPAt C I 𝒟 (0 ::ₘ m) v := by
  obtain ⟨n, St, Ar, Ah, Γ, M, π, h, s, hM, rfl, rfl⟩ := hmv
  have hMr : Adm (roundDomain ℝ) M π := ⟨hD.wf M hM.1, hM.2⟩
  have hσ := hMr.1.joint_joint
  have hA : Adm 𝒟 (M.addGoal h (fun _ => false) M.joint) π := ⟨hD.addGoal M hM.1 h, hM.2⟩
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
    · refine List.map_congr_left fun g hg => ?_
      rw [Function.comp_apply,
        ← absorbExt_val_eq hD h2 h3 h4 hA (by simp [RoundModel.addGoal, hg]),
        ← absorbExt_val_eq hD h2 h3 h4 hM hg]
      exact GACSim.addGoal (absorbExt_axiomC2a hD h2) (absorbExt_axiomC3 hD h3)
        (absorbExt_axiomC4a hD h4) hMr h _ hσ hg s
    · simp [h0]
  rw [capProfile, capProfile,
    show (M.addGoal h (fun _ => false) M.joint).goals h = (M.goals h).map some ++ [none] by
      simp [RoundModel.addGoal], hl, Multiset.cons_coe, Multiset.coe_eq_coe]
  exact List.perm_append_singleton _ _

/-- **P2 on the closed domain, `j` zeros**: if `m` is realised on `𝒟` with the power `v`, so is
`m` with `j` more entries 0.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `hI4`: (I4a) for `C` and `I` on `𝒟`
* `m`: the profile (implicit)
* `v`: the power (implicit)
* `hmv`: `IPAt C I 𝒟 m v`
* `j`: the number of entries 0 added

The result is `IPAt C I 𝒟 (m + Multiset.replicate j 0) v`. -/
theorem absorb_ipAt_add_zeros (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (hI4 : AxiomI4a C I 𝒟) {m : Multiset ℝ} {v : ℝ}
    (hmv : IPAt C I 𝒟 m v) (j : ℕ) : IPAt C I 𝒟 (m + Multiset.replicate j 0) v := by
  induction j with
  | zero => simpa using hmv
  | succ j ih =>
    rw [Multiset.replicate_succ, Multiset.add_cons]
    exact absorb_ipAt_zero_cons hD h2 h3 h4 hI4 ih

/-- **P2 for `Φ` on the closed domain, `j` zeros**: `Φ(m + 0ʲ) = Φ(m)` for a profile `m`
realised on `𝒟`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `hI1`: (I1a) for `C` and `I` on `𝒟`
* `hI4`: (I4a) for `C` and `I` on `𝒟`
* `m`: the profile (implicit)
* `hm`: `m` is realised on `𝒟`
* `j`: the number of entries 0 added

The result is `absorbPhi C I 𝒟 (m + Multiset.replicate j 0) = absorbPhi C I 𝒟 m`. -/
theorem absorbPhi_add_zeros (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (hI1 : AxiomI1a C I 𝒟) (hI4 : AxiomI4a C I 𝒟) {m : Multiset ℝ}
    (hm : ∃ v, IPAt C I 𝒟 m v) (j : ℕ) :
    absorbPhi C I 𝒟 (m + Multiset.replicate j 0) = absorbPhi C I 𝒟 m :=
  absorbPhi_eq hI1 (absorb_ipAt_add_zeros hD h2 h3 h4 hI4 (absorbPhi_ipAt hm) j)

/-- **(I4a) carries to the extensions**: with a new goal of capability 0 for the extension, the
old goals keep their capabilities (`GACSim.addGoal` for the extension), so the profile gains an
entry 0, and `Φ` keeps its value on the realised profile (`absorbPhi_add_zeros`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: (C5a) for `C` on `𝒟`
* `hI1`: (I1a) for `C` and `I` on `𝒟`
* `hI4`: (I4a) for `C` and `I` on `𝒟`

The result is `AxiomI4a (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ)`. -/
theorem absorbIP_axiomI4a (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (h5 : AxiomC5a C 𝒟) (hI1 : AxiomI1a C I 𝒟) (hI4 : AxiomI4a C I 𝒟) :
    AxiomI4a (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ) := by
  intro n St Ar Ah Γ M π h t σ s hM hA' hz
  have hσ : M.toRoundForm.IsJoint σ := hA'.cond_joint h none (by simp [RoundModel.addGoal])
  have hl : ((M.goals h).map some ++ [none]).map
      (fun g => (absorbExt C).val (M.addGoal h t σ) π h g s) =
      (M.goals h).map (fun g => (absorbExt C).val M π h g s) ++ [0] := by
    rw [List.map_append, List.map_map]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun g hg => ?_) (by simp [hz])
    exact GACSim.addGoal (absorbExt_axiomC2a hD h2) (absorbExt_axiomC3 hD h3)
      (absorbExt_axiomC4a hD h4) hM h t hσ hg s
  have hp : capProfile (absorbExt C) (M.addGoal h t σ) π h s =
      capProfile (absorbExt C) M π h s + Multiset.replicate 1 0 := by
    rw [capProfile, capProfile,
      show (M.addGoal h t σ).goals h = (M.goals h).map some ++ [none] by
        simp [RoundModel.addGoal], hl, ← Multiset.coe_add]
    rfl
  show absorbPhi C I 𝒟 (capProfile (absorbExt C) (M.addGoal h t σ) π h s) =
    absorbPhi C I 𝒟 (capProfile (absorbExt C) M π h s)
  rw [hp]
  exact absorbPhi_add_zeros hD h2 h3 h4 hI1 hI4
    (absorb_realised_of_ext (J := absorbIP C I 𝒟) hD h2 h3 h4 h5
      ⟨n, St, Ar, Ah, Γ, M, π, h, s, hM, rfl, rfl⟩) 1

end IP

/-! ### (I7-S) and the separable form -/

section IP7S

variable {C : RoundGACObject ℝ} {I : RoundIPObject ℝ} {𝒟 : RoundDomain ℝ}

/-- **(I7o) on the closed domain gives `Φ(k • m) = Φ(m) + Φ(1ᵏ)`** for `m = 1 ::ₘ vs` with `vs`
on `V₀` of the extension and `k = j + 1`: at the pair of roots of the product of R3 for `vs`
with R3 for `1ʲ` (both one-shot at the root, the product in `𝒟`), every pair goal has the
capability of its first goal (`absorb_prod_val`), so the profile is `(j + 1) • m`
(`coe_map_product_ite`), and (I7o) adds the powers of the two components, whose profiles are
`m` and `1ʲ⁺¹` (`absorb_ipAt_one_cons`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: (C5a) for `C` on `𝒟`
* `hI1`: (I1a) for `C` and `I` on `𝒟`
* `h7`: (I7o) for `I` on `𝒟`
* `vs`: the values besides the 1 (implicit)
* `hvs`: every entry of `vs` lies in `gacValues (absorbExt C)`
* `j`: the number of copies of `m` less one

The result is `IPAt C I 𝒟 ((j + 1) • (1 ::ₘ vs)) (Φ(1 ::ₘ vs) + Φ(1ʲ⁺¹))`, with
`Φ = absorbPhi C I 𝒟`. -/
theorem absorb_ipAt_nsmul (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (h5 : AxiomC5a C 𝒟) (hI1 : AxiomI1a C I 𝒟) (h7 : AxiomI7o I 𝒟)
    {vs : List ℝ} (hvs : ∀ x ∈ vs, x ∈ gacValues (absorbExt C)) (j : ℕ) :
    IPAt C I 𝒟 ((j + 1) • (1 ::ₘ (vs : Multiset ℝ)))
      (absorbPhi C I 𝒟 (1 ::ₘ (vs : Multiset ℝ)) +
        absorbPhi C I 𝒟 (Multiset.replicate (j + 1) 1)) := by
  have h2' : AxiomC2a (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC2a hD h2
  have h3' : AxiomC3 (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC3 hD h3
  have h4' : AxiomC4a (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC4a hD h4
  have h5' : AxiomC5a (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC5a hD h5
  have hv₂ : ∀ x ∈ List.replicate j (1 : ℝ), x ∈ gacValues (absorbExt C) := fun x hx => by
    rw [List.eq_of_mem_replicate hx]
    exact one_mem_gacValues
  have e₁ := absorb_ipAt_one_cons (I := I) hD h2 h3 h4 h5 hvs
  have e₂ := absorb_ipAt_one_cons (I := I) hD h2 h3 h4 h5 hv₂
  rw [Multiset.coe_replicate, ← Multiset.replicate_succ] at e₂
  have hA₁ : Adm 𝒟 (profileModel vs (gacInv (absorbExt C))) unitPolicy :=
    ⟨hD.profile _ _, (profileModel_adm _ _).2⟩
  have hA₂ : Adm 𝒟 (profileModel (List.replicate j 1) (gacInv (absorbExt C))) unitPolicy :=
    ⟨hD.profile _ _, (profileModel_adm _ _).2⟩
  have hAP : Adm 𝒟 ((profileModel vs (gacInv (absorbExt C))).prod
      (profileModel (List.replicate j 1) (gacInv (absorbExt C))))
      (RoundModel.prodPolicy unitPolicy unitPolicy) :=
    ⟨hD.prod _ _ _, absorb_profileModel_prod_isPolicy _ _ _⟩
  have e := h7 _ unitPolicy _ unitPolicy 0 .root .root hA₁ hA₂ hAP.1
    (absorb_profileModel_oneShotAt _ _) (absorb_profileModel_oneShotAt _ _)
  rw [absorbPhi_eq hI1 e₁, absorbPhi_eq hI1 e₂, ← e]
  refine ⟨_, _, _, _, _, _, _, 0, (.root, .root), hAP, ?_, rfl⟩
  rw [← absorbExt_capProfile hD h2 h3 h4 hAP, capProfile]
  have hl : (((profileModel vs (gacInv (absorbExt C))).prod
      (profileModel (List.replicate j 1) (gacInv (absorbExt C)))).goals 0).map
      (fun g => (absorbExt C).val ((profileModel vs (gacInv (absorbExt C))).prod
        (profileModel (List.replicate j 1) (gacInv (absorbExt C))))
        (RoundModel.prodPolicy unitPolicy unitPolicy) 0 g (.root, .root)) =
      (((profileModel vs (gacInv (absorbExt C))).goals 0).product
      ((profileModel (List.replicate j 1) (gacInv (absorbExt C))).goals 0)).map
      (fun g => if (fun _ => true) g.2 then
        (absorbExt C).val (profileModel vs (gacInv (absorbExt C))) unitPolicy 0 g.1 .root
        else 0) := by
    refine List.map_congr_left fun ⟨g₁, g₂⟩ hg => ?_
    obtain ⟨hg₁, hg₂⟩ := List.pair_mem_product.1 hg
    simp only [↓reduceIte]
    exact absorb_prod_val h2' h3' h4' vs j _ hg₁ hg₂
  have hp₁ := profileModel_capProfile h2' h3' h4' h5' vs hvs
  rw [capProfile] at hp₁
  rw [hl, coe_map_product_ite (T := fun _ => true) (c := fun g =>
      (absorbExt C).val (profileModel vs (gacInv (absorbExt C))) unitPolicy 0 g .root),
    List.filter_true, hp₁, Nat.sub_self, mul_zero,
    Multiset.replicate_zero, add_zero]
  simp [profileModel]

/-- **(I7-S) holds for the extension of individual power**: at a pair `(s₁, t₂)` of the product
with a static model, the profile of the extension is `k • m₁ + 0ʲ` (`LemmaV5` for the extension),
with `k ≥ 1` the number of goals of the static model at `t₂` (coverage), `m₁ = 1 ::ₘ m'` the
profile at `s₁` (`LemmaV4`); the static model has the profile `1ᵏ + 0ʲ'` ((C3), (C2a)). P2 on
`𝒟` drops the zeros, and `absorb_ipAt_nsmul` adds the powers.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: (C5a) for `C` on `𝒟`
* `hI1`: (I1a) for `C` and `I` on `𝒟`
* `hI4`: (I4a) for `C` and `I` on `𝒟`
* `h7`: (I7o) for `I` on `𝒟`

The result is `AxiomI7S (absorbIP C I 𝒟) (roundDomain ℝ)`. -/
theorem absorbIP_axiomI7S (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (h5 : AxiomC5a C 𝒟) (hI1 : AxiomI1a C I 𝒟) (hI4 : AxiomI4a C I 𝒟)
    (h7 : AxiomI7o I 𝒟) : AxiomI7S (absorbIP C I 𝒟) (roundDomain ℝ) := by
  intro n St₁ Ar₁ Ah₁ Γ₁ St₂ Ar₂ Ah₂ Γ₂ M₁ π₁ M₂ π₂ h s₁ t₂ hM₁ hM₂ hst _
  have h2' : AxiomC2a (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC2a hD h2
  have h3' : AxiomC3 (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC3 hD h3
  have h4' : AxiomC4a (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC4a hD h4
  have h5' : AxiomC5a (absorbExt C) (roundDomain ℝ) := absorbExt_axiomC5a hD h5
  show absorbPhi C I 𝒟 (capProfile (absorbExt C) (M₁.prodStatic M₂)
      (RoundModel.staticPolicy π₁) h (s₁, t₂)) =
    absorbPhi C I 𝒟 (capProfile (absorbExt C) M₁ π₁ h s₁) +
      absorbPhi C I 𝒟 (capProfile (absorbExt C) M₂ π₂ h t₂)
  obtain ⟨m', hm₁, hm'⟩ := (LemmaV4 h2' h3' h4' h5' (absorbIP C I 𝒟)).2 _ _
    ⟨_, _, _, _, _, M₁, π₁, h, s₁, hM₁, rfl, rfl⟩
  have hk : 0 < M₂.goalCount h t₂ := by
    obtain ⟨g, hg, hgt⟩ := hM₂.1.coverage h t₂
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨hg, hgt⟩)
  obtain ⟨j, hj⟩ : ∃ j, M₂.goalCount h t₂ = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hk).symm⟩
  have hc : ∀ g ∈ M₂.goals h,
      (absorbExt C).val M₂ π₂ h g t₂ = if M₂.target g t₂ then 1 else 0 := by
    intro g hg
    cases ht : M₂.target g t₂
    · exact gac_terminal h2' hM₂ hg (hst t₂) ht
    · exact gac_target h3' hM₂ hg ht
  have hp₂ : capProfile (absorbExt C) M₂ π₂ h t₂ = Multiset.replicate (j + 1) 1 +
      Multiset.replicate ((M₂.goals h).length - (j + 1)) 0 := by
    rw [capProfile, List.map_congr_left hc, coe_map_ite,
      show ((M₂.goals h).filter fun g => M₂.target g t₂).length = j + 1 from hj,
      Multiset.nsmul_singleton]
  have hv₂ : ∀ x ∈ List.replicate j (1 : ℝ), x ∈ gacValues (absorbExt C) := fun x hx => by
    rw [List.eq_of_mem_replicate hx]
    exact one_mem_gacValues
  have hN := absorb_ipAt_nsmul (I := I) hD h2 h3 h4 h5 hI1 h7 (vs := m'.toList)
    (fun x hx => hm' x (Multiset.mem_toList.1 hx)) j
  rw [Multiset.coe_toList] at hN
  have hR := absorb_ipAt_one_cons (I := I) hD h2 h3 h4 h5 hv₂
  rw [Multiset.coe_replicate, ← Multiset.replicate_succ] at hR
  rw [LemmaV5 h2' h3' h4' hM₁ hM₂.1 h s₁ t₂, hj, hp₂, hm₁,
    absorbPhi_add_zeros hD h2 h3 h4 hI1 hI4 ⟨_, hN⟩,
    absorbPhi_add_zeros hD h2 h3 h4 hI1 hI4 ⟨_, hR⟩, absorbPhi_eq hI1 hN]

/-- **The extensions have the separable form on the Round domain**: they satisfy there (C2a),
(C3), (C4a), (C5a), (I1a) to (I4a) and (I7-S), and P9 (`ip7S_separable`) applies under Q1.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: (C5a) for `C` on `𝒟`
* `hI1`: (I1a) for `C` and `I` on `𝒟`
* `hI2`: (I2a) for `C` and `I` on `𝒟`
* `hI3`: (I3a) for `C` and `I` on `𝒟`
* `hI4`: (I4a) for `C` and `I` on `𝒟`
* `h7`: (I7o) for `I` on `𝒟`

The result is `IPSeparable (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ)`. -/
theorem absorb_separable (hQ1 : QuasiArithRepSeq) (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟)
    (h3 : AxiomC3 C 𝒟) (h4 : AxiomC4a C 𝒟) (h5 : AxiomC5a C 𝒟) (hI1 : AxiomI1a C I 𝒟)
    (hI2 : AxiomI2a C I 𝒟) (hI3 : AxiomI3a C I 𝒟) (hI4 : AxiomI4a C I 𝒟)
    (h7 : AxiomI7o I 𝒟) : IPSeparable (absorbExt C) (absorbIP C I 𝒟) (roundDomain ℝ) :=
  ip7S_separable hQ1 (absorbExt_axiomC2a hD h2) (absorbExt_axiomC3 hD h3)
    (absorbExt_axiomC4a hD h4) (absorbExt_axiomC5a hD h5) absorbIP_axiomI1a
    (absorbIP_axiomI2a hD h2 h3 h4 h5 hI2) (absorbIP_axiomI3a hD h2 h3 h4 h5 hI3)
    (absorbIP_axiomI4a hD h2 h3 h4 h5 hI1 hI4) (absorbIP_axiomI7S hD h2 h3 h4 h5 hI1 hI4 h7)

/-- **On the models of the closed domain the extension of individual power is `I`**: the
profile of the extension is that of `C` (`absorbExt_capProfile`), realised with the power of `I`.

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `hI1`: (I1a) for `C` and `I` on `𝒟`
* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the robot's and the humans'
  actions, and the goal labels of the model (implicit)
* `M`: the model (implicit)
* `π`: the robot's policy (implicit)
* `hM`: `(M, π)` is an admissible pair of `𝒟`
* `h`: the human
* `s`: the state

The result is `(absorbIP C I 𝒟).val M π h s = I.val M π h s`. -/
theorem absorbIP_val_eq (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟) (h3 : AxiomC3 C 𝒟)
    (h4 : AxiomC4a C 𝒟) (hI1 : AxiomI1a C I 𝒟) {n : ℕ} {St Ar Ah Γ : Type}
    {M : RoundModel n St Ar Ah Γ ℝ} {π : St → FinDist ℝ Ar} (hM : Adm 𝒟 M π) (h : Fin n)
    (s : St) : (absorbIP C I 𝒟).val M π h s = I.val M π h s := by
  show absorbPhi C I 𝒟 (capProfile (absorbExt C) M π h s) = _
  rw [absorbExt_capProfile hD h2 h3 h4 hM]
  exact absorbPhi_eq hI1 ⟨_, _, _, _, _, M, π, h, s, hM, rfl, rfl⟩

/-- **U16: the separable form on a closed domain**, the part of the Round domain with absorbing
goals among them (`absorbClosed_absorbing`): under Q1, (C2a), (C3), (C4a), (C5a), (I1a) to
(I4a) and (I7o) on `𝒟`, individual power has the separable form on `𝒟` (`IPSeparable`), with
the functions of `absorb_separable`, since on the models of `𝒟` the extensions are `C` and `I`
(`absorbExt_val_eq`, `absorbIP_val_eq`).

* `C`: the capability object (level C) on the Round domain over ℝ (implicit)
* `I`: the individual power object (level I) on the Round domain over ℝ (implicit)
* `𝒟`: the closed domain (implicit)
* `hQ1`: Q1 (`QuasiArithRepSeq`)
* `hD`: `𝒟` is closed (`AbsorbClosed`)
* `h2`: (C2a) for `C` on `𝒟`
* `h3`: (C3) for `C` on `𝒟`
* `h4`: (C4a) for `C` on `𝒟`
* `h5`: (C5a) for `C` on `𝒟`
* `hI1`: (I1a) for `C` and `I` on `𝒟`
* `hI2`: (I2a) for `C` and `I` on `𝒟`
* `hI3`: (I3a) for `C` and `I` on `𝒟`
* `hI4`: (I4a) for `C` and `I` on `𝒟`
* `h7`: (I7o) for `I` on `𝒟`

The result is `IPSeparable C I 𝒟`. -/
theorem absorb_ipSeparable (hQ1 : QuasiArithRepSeq) (hD : AbsorbClosed 𝒟) (h2 : AxiomC2a C 𝒟)
    (h3 : AxiomC3 C 𝒟) (h4 : AxiomC4a C 𝒟) (h5 : AxiomC5a C 𝒟) (hI1 : AxiomI1a C I 𝒟)
    (hI2 : AxiomI2a C I 𝒟) (hI3 : AxiomI3a C I 𝒟) (hI4 : AxiomI4a C I 𝒟)
    (h7 : AxiomI7o I 𝒟) : IPSeparable C I 𝒟 := by
  obtain ⟨f, F, hfc, hfm, hf0, hFc, hFm, hsum⟩ :=
    absorb_separable hQ1 hD h2 h3 h4 h5 hI1 hI2 hI3 hI4 h7
  refine ⟨f, F, hfc, hfm, hf0, hFc, hFm, fun M π h s hM => ?_⟩
  rw [← absorbIP_val_eq hD h2 h3 h4 hI1 hM, hsum M π h s ⟨hD.wf M hM.1, hM.2⟩]
  congr 2
  exact List.map_congr_left fun g hg => by rw [absorbExt_val_eq hD h2 h3 h4 hM hg]

end IP7S

end SafeAgents
