import Responsibility.Results.CastTransport
import Responsibility.Results.PContHH

/-!
# The continuity failures of odrsuw over every ordered field

`odrsuw_not_PContJ_zeroReach` and the (PCont) failure of odrsuw (`Results/NoPContIZP.lean`,
`Results/PContHH.lean`) are proved over `ℚ`, with one value computed by the kernel: odrsuw's
value `0` at `u2` of the zero-reach tree for `p = 0`.  Here they hold over every linearly ordered
field `K`, in particular over `ℝ`:

* the value at `p = 0` is carried from `ℚ` to `K` by the cast transport of variant 6
  (`Rf_odrsuw_ratCast`, `Results/CastTransport.lean`): `T 0` over `K` is the image of `T 0` over `ℚ`
  under `Rat.cast` (`shT0`, `shT0_isMap`);
* the lower bound `1` for `p ∈ (0, 1)` is symbolic: the catalogue chain `Rf_T_ge` (generic) with
  odrsuw's (IOAci), (FIU), (AMF), (IST) (generic) and the lone-node value, whose one kernel
  computation (`term_U1`, on the chance-free tree `U1`) is again cast (`term_U1_K`);
* so `odrsuw_not_PContJ_K`, `odrsuw_not_PCont_K` for every `K`, and `…_real` for `ℝ`.

No completeness or `Archimedean` assumption is used: the witness family `T p` is indexed by
`p ∈ K`, and only the single point `p = 0` is computed over `ℚ`.
-/

set_option linter.unusedSectionVars false

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

open Examples

namespace Examples.ZeroReach

/-- `u2` over `ℚ` and over `K` -/
def shu2 : (u2 : GTree Sg (Fin 6) ℚ).SameShape (u2 : GTree Sg (Fin 6) K) :=
  show (GTree.decision (S := Sg) (some 0) ![.outcome 0, .outcome 1] : GTree Sg (Fin 6) ℚ).SameShape
    (GTree.decision (S := Sg) (some 0) ![.outcome 0, .outcome 1] : GTree Sg (Fin 6) K) from
  GTree.SameShape.decision (S := Sg) (O := Fin 6) (K := ℚ) (L := K) (some 0) fun (a : Fin 2) => match a with
    | 0 => .outcome 0
    | 1 => .outcome 1

/-- `Dj` over `ℚ` and over `K` -/
def shDj : (Dj : GTree Sg (Fin 6) ℚ).SameShape (Dj : GTree Sg (Fin 6) K) :=
  show (GTree.decision (S := Sg) none fun a => Option.elim a u2 fun _ => .outcome 4 :
      GTree Sg (Fin 6) ℚ).SameShape
    (GTree.decision (S := Sg) none fun a => Option.elim a u2 fun _ => .outcome 4 : GTree Sg (Fin 6) K) from
  GTree.SameShape.decision (S := Sg) (O := Fin 6) (K := ℚ) (L := K) none fun (a : Option (Fin 1)) => match a with
    | none => shu2
    | some _ => .outcome 4

/-- `T 0` over `ℚ` and over `K` -/
def shT0 : (T (0 : ℚ)).SameShape (T (0 : K)) :=
  show (GTree.chance (.opt (.fin 0)) (pv 0) fun j => Option.elim j U1 fun _ => Dj :
      GTree Sg (Fin 6) ℚ).SameShape
    (GTree.chance (.opt (.fin 0)) (pv 0) fun j => Option.elim j U1 fun _ => Dj : GTree Sg (Fin 6) K) from
  GTree.SameShape.chance (S := Sg) (O := Fin 6) (K := ℚ) (L := K) (.opt (.fin 0)) (pv 0) (pv 0) fun (j : Option (Fin 1)) => match j with
    | none => shU1
    | some _ => shDj

theorem shu2_isMap : (shu2 (K := K)).IsMap (Rat.castHom K) := fun a => by
  fin_cases a <;> exact True.intro

theorem shDj_isMap : (shDj (K := K)).IsMap (Rat.castHom K) := fun a => by
  rcases a with _ | _
  · exact shu2_isMap
  · exact True.intro

theorem shT0_isMap : (shT0 (K := K)).IsMap (Rat.castHom K) := by
  refine ⟨fun j => ?_, fun j => ?_⟩
  · rcases j with _ | _ <;> simp [pv]
  · rcases j with _ | _
    · exact shU1_isMap
    · exact shDj_isMap

theorem transport_shT0 : (shT0 (K := K)).transport (vu2 0) = vu2 0 := rfl

/-- odrsuw's value at `u2` for `p = 0`, over every ordered field -/
theorem odrsuw_zeroReach_zero_K :
    (odrsuw (ownerInfos K)).Rf Sg ag (T (0 : K)) MinProb.ε G (vu2 0) = 0 := by
  have e := Rf_odrsuw_ratCast ag G MinProb.ε (shT0 (K := K)) shT0_isMap (vu2 0)
  rw [transport_shT0, odrsuw_zeroReach_zero, Rat.cast_zero] at e
  exact e

/-- the lone-node value of odrsuw over every ordered field: `1` for every `p > 0` -/
theorem one_le_Rf_odrsuw_L_K (p : K) (hp : 0 < p) :
    1 ≤ (odrsuw (ownerInfos K)).Rf Sg ag (L p) MinProb.ε G (vU1L p) := by
  show 1 ≤ Rf_odrsuw ownerInfo ag G MinProb.ε (L p) (vU1L p)
  have hl : (vU1L p).subtree.label? = some (some 0) := rfl
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G MinProb.ε (vU1L p) hl]
  refine le_trans ?_ (le_lmax (rho_odrsuw_Dec ownerInfo ag G MinProb.ε (vU1L p) (some 0))
    (Ix.mem_elems _ (1 : Fin 2)))
  refine le_trans ?_ (le_pmax_rmax
    (fun τ r => riskZ_odrsuw_Dec ownerInfo ag G MinProb.ε τ r (vU1L p) (some 0) 1)
    Sg.defaultProfile (Res.default (L p)))
  have hmem : vU1L p ∈ ((ownerInfo : InfoModel (Fin 2) Sg (Fin 6) K).cls (L p) ag G (vU1L p)).filter
      fun q => Path.reachable ag G Sg.defaultProfile (Res.default (L p)) q := by
    refine List.mem_filter.2 ⟨InfoModel.self_mem _ _ _ _ _, ?_⟩
    show (decide (0 < pv p none) && true) = true
    simp [pv, hp]
  refine le_trans (le_of_eq ?_) (le_lmax _ hmem)
  exact term_U1_K.symm

/-- odrsuw's value at `u2` for `p ∈ (0, 1)`, over every ordered field -/
theorem odrsuw_zeroReach_lower_K (p : K) (hp0 : 0 < p) (hp1 : p < 1) :
    1 ≤ (odrsuw (ownerInfos K)).Rf Sg ag (T p) MinProb.ε G (vu2 p) :=
  Rf_T_ge (odrsuw (ownerInfos K)) odrsuw_IOAci odrsuw_FIU odrsuw_AMF odrsuw_IST 1
    (fun p hp _ => one_le_Rf_odrsuw_L_K p hp) p hp0 hp1

end Examples.ZeroReach

open Examples.ZeroReach

/-- **odrsuw fails (PContJ) over every ordered field** -/
theorem odrsuw_not_PContJ_K : ¬ (odrsuw (ownerInfos K)).PContJ := fun hP =>
  no_PContJ_IZP_of_values _ hP 1 one_pos odrsuw_zeroReach_lower_K odrsuw_zeroReach_zero_K.le

/-- **odrsuw fails H&H's (PCont) over every ordered field** -/
theorem odrsuw_not_PCont_K : ¬ (odrsuw (ownerInfos K)).PCont :=
  not_PCont_of_T _ 1 one_pos odrsuw_zeroReach_lower_K odrsuw_zeroReach_zero_K.le

/-- **odrsuw is a sharp example for the impossibility over every ordered field**: it has
(IOAci), (FIU), (AMF), (IST), (MBF), (NSR) and the lone-node value `1`, and fails (PContJ) -/
theorem odrsuw_zeroReach_sharp_K :
    (odrsuw (ownerInfos K)).IOAci ∧ (odrsuw (ownerInfos K)).FIU ∧ (odrsuw (ownerInfos K)).AMF ∧
      (odrsuw (ownerInfos K)).IST ∧ (odrsuw (ownerInfos K)).MBF ∧ (odrsuw (ownerInfos K)).NSR ∧
      (∀ p : K, 0 < p → p < 1 → 1 ≤ (odrsuw (ownerInfos K)).Rf Sg ag (L p) MinProb.ε G (vU1L p)) ∧
      ¬ (odrsuw (ownerInfos K)).PContJ :=
  ⟨odrsuw_IOAci, odrsuw_FIU, odrsuw_AMF, odrsuw_IST, odrsuw_MBF _, odrsuw_NSR, fun p hp _ => one_le_Rf_odrsuw_L_K p hp,
    odrsuw_not_PContJ_K⟩

/-- variant 7 (the subgroup closure of variant 6) agrees with variant 6 for the group `{i}` -/
theorem Rf_odrsuw_g_zeroReach_eq {t : GTree Sg (Fin 6) K} (q : Path t) :
    (odrsuw_g (ownerInfos K)).Rf Sg ag t MinProb.ε G q = (odrsuw (ownerInfos K)).Rf Sg ag t MinProb.ε G q :=
  Rf_odrsuw_g_singleton _ ag MinProb.ε _ 0 q

/-- **variant 7 fails (PContJ) over every ordered field** -/
theorem odrsuw_g_not_PContJ_K : ¬ (odrsuw_g (ownerInfos K)).PContJ := fun hP =>
  no_PContJ_IZP_of_values _ hP 1 one_pos
    (fun p hp0 hp1 => (Rf_odrsuw_g_zeroReach_eq (vu2 p)).symm ▸ odrsuw_zeroReach_lower_K p hp0 hp1)
    ((Rf_odrsuw_g_zeroReach_eq (vu2 0)).trans odrsuw_zeroReach_zero_K).le

/-- **variant 7 fails H&H's (PCont) over every ordered field** -/
theorem odrsuw_g_not_PCont_K : ¬ (odrsuw_g (ownerInfos K)).PCont :=
  not_PCont_of_T _ 1 one_pos
    (fun p hp0 hp1 => (Rf_odrsuw_g_zeroReach_eq (vu2 p)).symm ▸ odrsuw_zeroReach_lower_K p hp0 hp1)
    ((Rf_odrsuw_g_zeroReach_eq (vu2 0)).trans odrsuw_zeroReach_zero_K).le

/-! ### Over the reals -/

theorem odrsuw_not_PContJ_real : ¬ (odrsuw (ownerInfos ℝ)).PContJ := odrsuw_not_PContJ_K
theorem odrsuw_not_PCont_real : ¬ (odrsuw (ownerInfos ℝ)).PCont := odrsuw_not_PCont_K
theorem odrsuw_g_not_PContJ_real : ¬ (odrsuw_g (ownerInfos ℝ)).PContJ := odrsuw_g_not_PContJ_K
theorem odrsuw_g_not_PCont_real : ¬ (odrsuw_g (ownerInfos ℝ)).PCont := odrsuw_g_not_PCont_K

open Examples.ZeroReach in
/-- the impossibility theorem for H&H's (PCont), over the reals -/
theorem no_PCont_IZPn_LocPos_Norm_real (R : RF ℝ) (hP : R.PCont) (hZ : R.IZPn)
    (hIOAci : R.IOAci) (hF : R.FIU) (hA : R.AMFn) (hS : R.ISTna) (hM : R.MBF) (hN : R.NSRdom)
    (hLoc : R.LocPos) (hNorm : R.Norm) (hRe : R.Reindex) (hAn : R.Anon) (hU : R.ULI) : False :=
  no_PCont_IZPn_LocPos_Norm R hP hZ hIOAci hF hA hS hM hN hLoc hNorm hRe hAn hU

/-- the impossibility theorem for (PContJ), over the reals -/
theorem no_PContJ_IZPn_LocPos_Norm_real (R : RF ℝ) (hP : R.PContJ) (hZ : R.IZPn)
    (hIOAci : R.IOAci) (hF : R.FIU) (hA : R.AMFn) (hS : R.ISTna) (hM : R.MBF) (hN : R.NSRdom)
    (hLoc : R.LocPos) (hNorm : R.Norm) (hRe : R.Reindex) (hAn : R.Anon) (hU : R.ULI) : False :=
  no_PContJ_IZPn_LocPos_Norm R hP hZ hIOAci hF hA hS hM hN hLoc hNorm hRe hAn hU

/-- the impossibility theorem with (IZP) and (Loc) for (PCont), over the reals -/
theorem no_PCont_IZP_Loc_Norm_real (R : RF ℝ) (hP : R.PCont) (hZ : R.IZP) (hIOAci : R.IOAci)
    (hF : R.FIU) (hA : R.AMF) (hS : R.IST) (hM : R.MBF) (hN : R.NSR) (hLoc : R.Loc)
    (hNorm : R.Norm) (hRe : R.Reindex) (hAn : R.Anon) (hU : R.ULI) : False :=
  no_PCont_IZP_Loc_Norm R hP hZ hIOAci hF hA hS hM hN hLoc hNorm hRe hAn hU

end Responsibility
