import Responsibility.Results.HasMax

/-!
# The sub-self closure of an arbitrary base

`Results/Subself.lean` builds variant 10 as the greatest value of variant 6 on the orbit of a
configuration.  Nothing in that construction uses variant 6 except the values it takes on the
orbit.  For any responsibility function `B` (the *base*), `RF.subself B` takes the greatest
value of `B` on the orbit.  It satisfies (OwnOnly), (GSM), (IGC), (IND), (IAT), (IST), (PAM),
(CAM), invariance under renaming (`RF.IsoInv`: (OCon), (Relabel), (ULI)) and under re-indexing
(`RF.Reindex`, `subself_Reindex`), lies above `B`, and is the least function with these properties, as soon as every
orbit's value set has a greatest element (`HasMaxOf B`).  That holds whenever the values of `B`
lie in the finite value sets of `Results/HasMax.lean` (`FinBounded`, over every ordered field), as
for variant 6 (`odrsuw_finBounded`); for `K = ℚ` also when they lie on the grid `1/D^K` and are
bounded by `(psi + 1) · 2 M^K` for the bounds `K, D, M` of the tree (`GridBounded`).

Variant 10 is the case `B = odrsuw ownerInfos` (`odrsuw_h_eq_subself`); the variant with coherent
group histories (`Results/Variant_odrspuw.lean`) is another.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### Orbit values of a base and their maximum -/

/-- the values of a base `B` on the orbit of a configuration -/
def orbitOf (B : RF K) (c : Config K) : Set K := {x | ∃ c', Deriv c c' ∧ x = c'.val B}

theorem self_mem_orbitOf (B : RF K) (c : Config K) : c.val B ∈ orbitOf B c := ⟨c, Deriv.refl c, rfl⟩

theorem Deriv.orbitOf_subset (B : RF K) {c c' : Config K} (h : Deriv c c') :
    orbitOf B c' ⊆ orbitOf B c :=
  fun _ ⟨d, hd, hx⟩ => ⟨d, h.trans hd, hx⟩

/-- every orbit's value set has a greatest element -/
def HasMaxOf (B : RF K) : Prop := ∀ c : Config K, ∃ m, IsGreatest (orbitOf B c) m

theorem HasMaxOf.of_finite {B : RF K} (hfin : ∀ c : Config K, (orbitOf B c).Finite) : HasMaxOf B := by
  intro c
  have hne : (hfin c).toFinset.Nonempty := ⟨_, (hfin c).mem_toFinset.2 (self_mem_orbitOf B c)⟩
  refine ⟨(hfin c).toFinset.max' hne, (hfin c).mem_toFinset.1 (Finset.max'_mem _ hne), ?_⟩
  intro x hx
  exact Finset.le_max' _ _ ((hfin c).mem_toFinset.2 hx)

open Classical in
/-- the greatest orbit value of `B` (`0` if there is none) -/
noncomputable def orbitMaxOf (B : RF K) (c : Config K) : K :=
  if h : ∃ m, IsGreatest (orbitOf B c) m then h.choose else 0

section
variable {B : RF K}

theorem orbitMaxOf_spec (hmax : HasMaxOf B) (c : Config K) : IsGreatest (orbitOf B c) (orbitMaxOf B c) := by
  unfold orbitMaxOf
  split_ifs with h
  · exact h.choose_spec
  · exact absurd (hmax c) h

theorem le_orbitMaxOf (hmax : HasMaxOf B) {c : Config K} {x : K} (hx : x ∈ orbitOf B c) :
    x ≤ orbitMaxOf B c :=
  (orbitMaxOf_spec hmax c).2 hx

theorem orbitMaxOf_le_of_deriv (hmax : HasMaxOf B) {c c' : Config K} (h : Deriv c c') :
    orbitMaxOf B c' ≤ orbitMaxOf B c :=
  le_orbitMaxOf hmax (h.orbitOf_subset B (orbitMaxOf_spec hmax c').1)

theorem orbitMaxOf_eq_of_eqStep (hmax : HasMaxOf B) {c c' : Config K} (h : EqStep c c') :
    orbitMaxOf B c' = orbitMaxOf B c :=
  le_antisymm (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq h)))
    (orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.eq' h)))

end

/-! ### The closure -/

/-- the sub-self closure of a base `B`: the greatest value of `B` on the orbit -/
noncomputable def RF.subself (B : RF K) : RF K where
  Rb S ag T ε _ G p := orbitMaxOf B (Config.mk S ag T ε G p false)
  Rf S ag T ε _ G p := orbitMaxOf B (Config.mk S ag T ε G p true)

namespace RF

variable {B : RF K}

theorem subself_val (B : RF K) (c : Config K) : c.val B.subself = orbitMaxOf B c := by
  rcases c with ⟨S, ag, T, ε, G, p, b⟩
  cases b <;> rfl

theorem subself_OwnOnly (hmax : HasMaxOf B) : B.subself.OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  exact ⟨(orbitMaxOf_eq_of_eqStep hmax (EqStep.own S ag ag' T ε G G' hm p false)).symm,
    (orbitMaxOf_eq_of_eqStep hmax (EqStep.own S ag ag' T ε G G' hm p true)).symm⟩

theorem subself_GSM (hmax : HasMaxOf B) : B.subself.GSM := by
  intro I O _ S ag T hT ε _ G G' hGG' p
  exact ⟨orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.sub S ag T hT ε G' G hGG' p false)),
    orbitMaxOf_le_of_deriv hmax (Deriv.single (OrbitStep.sub S ag T hT ε G' G hGG' p true))⟩

theorem subself_IGC (hmax : HasMaxOf B) : B.subself.IGC := by
  intro I O _ S ag T hT ε _ G i i' hi hi' p
  exact ⟨orbitMaxOf_eq_of_eqStep hmax (EqStep.igc S ag T hT ε G i i' hi hi' p false),
    orbitMaxOf_eq_of_eqStep hmax (EqStep.igc S ag T hT ε G i i' hi hi' p true)⟩

theorem subself_IND (hmax : HasMaxOf B) : B.subself.IND := by
  intro I O _ S y' ι ag T T' hT hT' h ε _ G hag c1 c2 c3 c4 c5 q
  exact ⟨fun hq => orbitMaxOf_eq_of_eqStep hmax
      (EqStep.ind S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq),
    fun hq hql => orbitMaxOf_eq_of_eqStep hmax
      (EqStep.indf S y' ι ag T T' hT hT' h ε G hag c1 c2 c3 c4 c5 q hq hql)⟩

theorem subself_IATdec (hmax : HasMaxOf B) : B.subself.IATdec := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G c1 q
  exact ⟨fun hq => orbitMaxOf_eq_of_eqStep hmax (EqStep.iat S ι κ ag T T' hT hT' h ε G c1 q hq),
    fun hq => orbitMaxOf_eq_of_eqStep hmax (EqStep.iatf S ι κ ag T T' hT hT' h ε G c1 q hq)⟩

theorem subself_IATchn (hmax : HasMaxOf B) : B.subself.IATchn := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q
  exact ⟨fun hq => orbitMaxOf_eq_of_eqStep hmax (EqStep.iatc S ag T T' hT hT' h ε G q hq),
    fun hq => orbitMaxOf_eq_of_eqStep hmax (EqStep.iatcf S ag T T' hT hT' h ε G q hq)⟩

theorem subself_IAT (hmax : HasMaxOf B) : B.subself.IAT :=
  ⟨subself_IATchn hmax, subself_IATdec hmax⟩

theorem subself_IST (hmax : HasMaxOf B) : B.subself.IST := by
  intro I O _ S ag T T' hT hT' h ε _ G hc q
  exact ⟨fun hq => orbitMaxOf_eq_of_eqStep hmax (EqStep.ist S ag T T' hT hT' h hc ε G q hq),
    fun hq => orbitMaxOf_eq_of_eqStep hmax (EqStep.istf S ag T T' hT hT' h hc ε G q hq)⟩

theorem subself_PAM (hmax : HasMaxOf B) : B.subself.PAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hl hq hy c1 r hr
  exact orbitMaxOf_le_of_deriv hmax
    (Deriv.single (OrbitStep.pam S ι ag y T T' hT hT' h ε G q hl hq hy c1 r hr))

theorem subself_CAM (hmax : HasMaxOf B) : B.subself.CAM := by
  intro I O _ S ι ag y T T' hT hT' h ε _ G q hl hq hy c1
  exact orbitMaxOf_le_of_deriv hmax
    (Deriv.single (OrbitStep.cam S ι ag y T T' hT hT' h ε G q hl hq hy c1))

theorem subself_IsoInv (hmax : HasMaxOf B) : B.subself.IsoInv := by
  intro I O O' _ S S' φ hf g ag ag' hag T T' h hT ε _ ε' _ hε G q
  exact ⟨orbitMaxOf_eq_of_eqStep hmax
      (EqStep.iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q false),
    orbitMaxOf_eq_of_eqStep hmax (EqStep.iso S S' φ hf g ag ag' hag T T' h hT ε ε' hε G q true)⟩

/-- **the closure is invariant under re-indexing** the successors of ambiguity and chance nodes,
anywhere in the tree: a re-indexing is an equality move of the orbit -/
theorem subself_Reindex (hmax : HasMaxOf B) : B.subself.Reindex := by
  intro I O _ S ag T T' hT hT' h ε _ G _ q
  exact ⟨fun hq => orbitMaxOf_eq_of_eqStep hmax (EqStep.reidx S ag T T' hT hT' h ε G q hq),
    fun hq => orbitMaxOf_eq_of_eqStep hmax (EqStep.reidxf S ag T T' hT hT' h ε G q hq)⟩

theorem subself_OCon (hmax : HasMaxOf B) : B.subself.OCon := IsoInv.OCon (subself_IsoInv hmax)
theorem subself_Relabel (hmax : HasMaxOf B) : B.subself.Relabel := IsoInv.Relabel (subself_IsoInv hmax)
theorem subself_ULI (hmax : HasMaxOf B) : B.subself.ULI := IsoInv.ULI (subself_IsoInv hmax)

/-- the closure lies above its base -/
theorem le_subself (hmax : HasMaxOf B) (c : Config K) : c.val B ≤ c.val B.subself := by
  rw [subself_val]
  exact le_orbitMaxOf hmax (self_mem_orbitOf B c)

/-- the closure is the least function above its base (on well-formed trees) with (OwnOnly),
(GSM), (IGC), (IND), (IAT), (IST), (PAM), (CAM) and invariance under renaming (`RF.IsoInv`) and
re-indexing (`RF.Reindex`) -/
theorem subself_least (hmax : HasMaxOf B) (R : RF K) (hO : R.OwnOnly) (hG : R.GSM) (hI : R.IGC)
    (hN : R.IND) (hA : R.IAT) (hS : R.IST) (hP : R.PAM) (hC : R.CAM) (hR : R.IsoInv)
    (hX : R.Reindex) (hle : ∀ c : Config K, c.T.WF → c.val B ≤ c.val R) (c : Config K) (hc : c.T.WF) :
    c.val B.subself ≤ c.val R := by
  rw [subself_val]
  obtain ⟨c', hd, hx⟩ := (orbitMaxOf_spec hmax c).1
  rw [hx]
  exact (hle c' (hd.wf hc)).trans (hd.le R hO hG hI hN hA.2 hA.1 hS hP hC hR hX)

/-- a smaller base has a smaller closure (on well-formed trees) -/
theorem subself_mono {B' : RF K} (hmax : HasMaxOf B) (hmax' : HasMaxOf B')
    (hle : ∀ c : Config K, c.T.WF → c.val B ≤ c.val B') (c : Config K) (hc : c.T.WF) :
    c.val B.subself ≤ c.val B'.subself := by
  rw [subself_val, subself_val]
  obtain ⟨c', hd, hx⟩ := (orbitMaxOf_spec hmax c).1
  rw [hx]
  exact (hle c' (hd.wf hc)).trans (le_orbitMaxOf hmax' ⟨c', hd, rfl⟩)

end RF

/-- variant 10 is the sub-self closure of variant 6 -/
theorem odrsuw_h_eq_subself : odrsuw_h K = RF.subself (odrsuw (ownerInfos K)) := rfl

theorem hasMax_iff : HasMax K ↔ HasMaxOf (odrsuw (ownerInfos K)) := Iff.rfl

/-! ### Bases with values in the finite value sets (every ordered field) -/

/-- the values of `B` at a configuration lie in the finite set `valSet V N Kn psi` of
`Results/HasMax.lean`, for every chance depth `Kn`, probability set `V` and branching bound `N`
of the tree -/
def FinBounded (B : RF K) : Prop :=
  ∀ (c : Config K) {Kn N : ℕ} {V : Set K}, c.T.CD Kn → c.T.FB V N → c.val B ∈ valSet V N Kn c.T.psi

/-- the values of a finitely bounded base on an orbit form a finite set -/
theorem FinBounded.orbitOf_finite {B : RF K} (hB : FinBounded B) (c : Config K) :
    (orbitOf B c).Finite := by
  obtain ⟨Kn, hK⟩ := c.T.exists_CD
  set V : Set K := {x | x ∈ c.T.probs} ∪ {1} with hVdef
  set N : ℕ := max 1 c.T.maxBranch with hNdef
  have hV1 : (1 : K) ∈ V := Or.inr rfl
  have hN1 : 1 ≤ N := le_max_left _ _
  have hF : c.T.FB V N := c.T.FB_probs.mono Set.subset_union_left (le_max_right _ _)
  refine (valSet_finite (c.T.probs.finite_toSet.union (Set.finite_singleton 1)) N Kn c.T.psi).subset ?_
  rintro x ⟨c', hd, rfl⟩
  have hb := hd.boundsF hV1 hN1 (⟨hK, hF, le_rfl⟩ : BoundsF c Kn V N c.T.psi)
  exact valSet_mono hb.psi (hB c' hb.cd hb.fb)

theorem FinBounded.hasMaxOf {B : RF K} (hB : FinBounded B) : HasMaxOf B :=
  HasMaxOf.of_finite hB.orbitOf_finite

/-- variant 6 is finitely bounded -/
theorem odrsuw_finBounded : FinBounded (odrsuw (ownerInfos K)) := fun c _ _ _ hK hF => c.val_fin hK hF

/-! ### Bases with values on a grid -/

/-- the values of `B` at a configuration lie on the grid `1/D^K` and are bounded by
`(psi + 1) · 2 M^K`, for all bounds `K, D, M` of the tree -/
def GridBounded (B : RF ℚ) : Prop :=
  ∀ (c : Config ℚ) {K D : ℕ} {M : ℚ}, 1 ≤ M → c.T.CD K → c.T.PD D → c.T.MB M →
    OnGrid (D ^ K) (c.val B) ∧ |c.val B| ≤ (c.T.psi + 1) * (2 * M ^ K)

/-- the values of a grid-bounded base on an orbit form a finite set -/
theorem orbitOf_finite {B : RF ℚ} (hB : GridBounded B) (c : Config ℚ) : (orbitOf B c).Finite := by
  obtain ⟨K, hK⟩ := c.T.exists_CD
  obtain ⟨D, hD0, hD⟩ := c.T.exists_PD
  obtain ⟨M, hM1, hM⟩ := c.T.exists_MB
  have hN0 : (0 : ℚ) < ((D ^ K : ℕ) : ℚ) := by exact_mod_cast pow_pos hD0 K
  have hM0 : (0 : ℚ) ≤ 2 * M ^ K := by
    have := pow_nonneg (show (0 : ℚ) ≤ M by linarith) K; linarith
  set Bd : ℚ := ((c.T.psi : ℚ) + 1) * (2 * M ^ K) with hBd
  set Z : ℤ := ⌈Bd * ((D ^ K : ℕ) : ℚ)⌉ with hZ
  refine ((Finset.Icc (-Z) Z).image fun z : ℤ => (z : ℚ) / ((D ^ K : ℕ) : ℚ)).finite_toSet.subset ?_
  rintro x ⟨c', hd, rfl⟩
  have hb := hd.bounds hM1 (⟨hK, hD, hM, le_rfl⟩ : Bounds c K D M c.T.psi)
  obtain ⟨⟨z, hz⟩, habs⟩ := hB c' hM1 hb.cd hb.pd hb.mb
  have hpsi : (c'.T.psi : ℚ) + 1 ≤ (c.T.psi : ℚ) + 1 := by
    have := hb.psi
    have : (c'.T.psi : ℚ) ≤ c.T.psi := by exact_mod_cast this
    linarith
  have habs' : |c'.val B| ≤ Bd :=
    habs.trans (mul_le_mul_of_nonneg_right hpsi hM0)
  have hz' : |(z : ℚ)| ≤ Bd * ((D ^ K : ℕ) : ℚ) := by
    rw [← hz, abs_mul, abs_of_pos hN0, mul_comm]
    exact mul_le_mul_of_nonneg_right habs' hN0.le
  have hceil := Int.le_ceil (Bd * ((D ^ K : ℕ) : ℚ))
  rw [Finset.coe_image]
  refine ⟨z, ?_, ?_⟩
  · rw [Finset.mem_coe, Finset.mem_Icc]
    have h1 := (abs_le.1 hz').1
    have h2 := (abs_le.1 hz').2
    constructor
    · have : ((-Z : ℤ) : ℚ) ≤ (z : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · have : (z : ℚ) ≤ (Z : ℚ) := by linarith
      exact_mod_cast this
  · show (z : ℚ) / ((D ^ K : ℕ) : ℚ) = c'.val B
    rw [← hz]
    field_simp

theorem GridBounded.hasMaxOf {B : RF ℚ} (hB : GridBounded B) : HasMaxOf B :=
  HasMaxOf.of_finite (orbitOf_finite hB)

/-- variant 6 is grid-bounded -/
theorem odrsuw_gridBounded : GridBounded (odrsuw (ownerInfos ℚ)) :=
  fun c _ _ _ hM1 hK hD hM => c.val_bounds hM1 hK hD hM

end Responsibility
