import Responsibility.PRIMA.Composite
import Responsibility.Results.CastWeighted
import Responsibility.Results.IGCminus

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# (CC) and (NIRV) for H&H's variant 2 and the main candidates

* (NIRV) holds for odrsuw (`odrsuw`), odrsuw.t (`odrsuw_t`), eodpsuw (`eodpsuw`), eodpsuw.t (`eodpsuw_t`), eodksuw
  (`eodksuw`) and eodksuw.t (`eodksuw_t`): each has (NRVpiv) (`Results/NRVSumInst.lean`), which gives
  (NIRV) (`RF.NIRV_of_NRVpiv`).
* (CC) fails for variant 2 and all six: in the tree `PRIMAex.Forget` (one agent who does not
  remember its first action) the harmless outcome reached by playing `0` twice gets backward
  value `1` for every one of them (computed over `ℚ`, `decide +kernel`), and the rational
  counterexample lifts to every ordered field (`RF.IsCast.cc`).
-/

namespace Responsibility

open PRIMA GTree.SameShape

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### (CC) is pulled back along order embeddings -/

namespace PRIMA

theorem mem_prefixes_transport {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    {S : Sig} {O : Type} {I : Type} [DecidableEq I] (ag : OwnerMap S I) (G : Group I)
    {t : GTree S O K} {t' : GTree S O L} (h : t.SameShape t') (q : Path t)
    (hp : ∀ x ∈ q.prefixes, x.1.subtree.isGdec ag G = true) :
    ∀ x' ∈ (h.transport q).prefixes, x'.1.subtree.isGdec ag G = true := by
  intro x' hx'
  have e := h.map_prefixes (fun x => x.1.subtree.isGdec ag G) q
  have hm : x'.1.subtree.isGdec ag G ∈ (h.transport q).prefixes.map
      (fun x => x.1.subtree.isGdec ag G) := List.mem_map_of_mem hx'
  rw [e] at hm
  obtain ⟨x, hx, hv⟩ := List.mem_map.1 hm
  rw [← hv, (h.sub x.1).isGdec_eq ag G]
  exact hp x hx

end PRIMA

theorem RF.IsCast.cc {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L] {φ : K →+* L}
    {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ) (h : R'.CC) : R.CC := by
  intro I O _ S ag T hT ε _ i q hq hne hp
  have h1 := h S ag (T.mapP φ) (RF.IsCast.wf hφ hT) ε i ((ofMapP φ T).transport q)
    ((isOutcome_transport _ q).trans hq) (by rw [inEvent_transport]; exact hne)
    (mem_prefixes_transport ag {i} (ofMapP φ T) q hp)
  rw [RF.IsCast.rb hc hφ _ _ hT, ← map_zero φ] at h1
  exact hφ.injective h1

theorem RF.IsCast.not_cc {L : Type} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    {φ : K →+* L} {R : RF K} {R' : RF L} (hc : R.IsCast φ R') (hφ : StrictMono φ) (h : ¬ R.CC) :
    ¬ R'.CC := fun h' => h (hc.cc hφ h')

/-! ### The rational values in the forgetful tree -/

namespace PRIMA.PRIMAex.Forget

theorem Rb_quwods_w : Rb_quwods ownerInfo ag {0} ε (T ℚ) (w ℚ) = 1 := by decide +kernel
theorem Rb_odrsuw_w : Rb_odrsuw ownerInfo ag {0} ε (T ℚ) (w ℚ) = 1 := by decide +kernel
theorem Rb_eodpsuw_w : Rb_eodpsuw ownerInfo ag {0} ε (T ℚ) (w ℚ) = 1 := by decide +kernel
theorem Rb_eodksuw_w : Rb_eodksuw ownerInfo ag {0} ε (T ℚ) (w ℚ) = 1 := by decide +kernel
theorem Rb_odrsuw_t_w : (odrsuw_t ℚ).Rb Sg ag (T ℚ) ε {0} (w ℚ) = 1 := by decide +kernel
theorem Rb_eodpsuw_t_w : (eodpsuw_t ℚ).Rb Sg ag (T ℚ) ε {0} (w ℚ) = 1 := by decide +kernel
theorem Rb_eodksuw_t_w : (eodksuw_t ℚ).Rb Sg ag (T ℚ) ε {0} (w ℚ) = 1 := by decide +kernel

/-- a value `1` at `w` refutes (CC) -/
theorem not_cc_of (R : RF ℚ) (h1 : R.Rb Sg ag (T ℚ) ε {0} (w ℚ) = 1) : ¬ R.CC := by
  intro h
  obtain ⟨hq, hne, hp⟩ := cc_hyps ℚ
  have := h Sg ag (T ℚ) (wf ℚ) ε 0 (w ℚ) hq hne hp
  rw [h1] at this
  exact one_ne_zero this

end PRIMA.PRIMAex.Forget

open PRIMA.PRIMAex.Forget in
theorem quwods_not_CC_Q : ¬ (quwods (ownerInfos ℚ)).CC := not_cc_of _ Rb_quwods_w
open PRIMA.PRIMAex.Forget in
theorem odrsuw_not_CC_Q : ¬ (odrsuw (ownerInfos ℚ)).CC := not_cc_of _ Rb_odrsuw_w
open PRIMA.PRIMAex.Forget in
theorem eodpsuw_not_CC_Q : ¬ (eodpsuw (ownerInfos ℚ)).CC := not_cc_of _ Rb_eodpsuw_w
open PRIMA.PRIMAex.Forget in
theorem eodksuw_not_CC_Q : ¬ (eodksuw (ownerInfos ℚ)).CC := not_cc_of _ Rb_eodksuw_w
open PRIMA.PRIMAex.Forget in
theorem odrsuw_t_not_CC_Q : ¬ (odrsuw_t ℚ).CC := not_cc_of _ Rb_odrsuw_t_w
open PRIMA.PRIMAex.Forget in
theorem eodpsuw_t_not_CC_Q : ¬ (eodpsuw_t ℚ).CC := not_cc_of _ Rb_eodpsuw_t_w
open PRIMA.PRIMAex.Forget in
theorem eodksuw_t_not_CC_Q : ¬ (eodksuw_t ℚ).CC := not_cc_of _ Rb_eodksuw_t_w

/-! ### (CC) fails over every ordered field -/

theorem quwods_not_CC : ¬ (quwods (ownerInfos K)).CC :=
  RF.IsCast.not_cc (quwods_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono quwods_not_CC_Q
theorem odrsuw_not_CC : ¬ (odrsuw (ownerInfos K)).CC :=
  RF.IsCast.not_cc (odrsuw_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono odrsuw_not_CC_Q
theorem eodpsuw_not_CC : ¬ (eodpsuw (ownerInfos K)).CC :=
  RF.IsCast.not_cc (eodpsuw_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono eodpsuw_not_CC_Q
theorem eodksuw_not_CC : ¬ (eodksuw (ownerInfos K)).CC :=
  RF.IsCast.not_cc (eodksuw_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono eodksuw_not_CC_Q
theorem odrsuw_t_not_CC : ¬ (odrsuw_t K).CC :=
  RF.IsCast.not_cc (odrsuw_t_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono odrsuw_t_not_CC_Q
theorem eodpsuw_t_not_CC : ¬ (eodpsuw_t K).CC :=
  RF.IsCast.not_cc (eodpsuw_t_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono eodpsuw_t_not_CC_Q
theorem eodksuw_t_not_CC : ¬ (eodksuw_t K).CC :=
  RF.IsCast.not_cc (eodksuw_t_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono eodksuw_t_not_CC_Q

/-! ### (NIRV) -/

/- The order lemmas used below (`eodpsuw_eq_odrsuw_of_noChance`, `eodksuw_eq_eodpsuw_of_noChance`,
`eodpsuw_le_eodpsuw_t`, `eodksuw_le_eodksuw_t`, `odrsuw_g_le_odrsuw_t`) are generic, so these five (NIRV) verdicts hold over
every ordered field `K`. -/

namespace PRIMA

theorem odrsuw_RbLeNU_eodpsuw' : (odrsuw (ownerInfos K)).RbLeNU (eodpsuw (ownerInfos K)) :=
  fun S ag T hT ε _ hnu G q => (eodpsuw_eq_odrsuw_of_noChance S ag T hT
    (GTree.hasChance_of_noUncertainty hnu) ε G q).1.ge
theorem eodpsuw_RbLeNU_eodksuw' : (eodpsuw (ownerInfos K)).RbLeNU (eodksuw (ownerInfos K)) :=
  fun S ag T hT ε _ hnu G q => (eodksuw_eq_eodpsuw_of_noChance S ag T hT
    (GTree.hasChance_of_noUncertainty hnu) ε G q).1.ge
theorem eodpsuw_RbLeNU_eodpsuw_t' : (eodpsuw (ownerInfos K)).RbLeNU (eodpsuw_t K) :=
  fun S ag T _ ε _ _ G q => (eodpsuw_le_eodpsuw_t S ag T ε G q).1
theorem eodksuw_RbLeNU_eodksuw_t' : (eodksuw (ownerInfos K)).RbLeNU (eodksuw_t K) :=
  fun S ag T _ ε _ _ G q => (eodksuw_le_eodksuw_t S ag T ε G q).1
theorem odrsuw_g_RbLeNU_odrsuw_t' : (odrsuw_g (ownerInfos K)).RbLeNU (odrsuw_t K) :=
  fun S ag T _ ε _ _ G q => (odrsuw_g_le_odrsuw_t S ag T ε G q).1

theorem eodpsuw_NRVpiv' : (eodpsuw (ownerInfos K)).NRVpiv :=
  RF.NRVpiv.of_le (odrsuw_NRVpiv (ownerInfos K)) odrsuw_RbLeNU_eodpsuw'
theorem eodpsuw_t_NRVpiv' : (eodpsuw_t K).NRVpiv := eodpsuw_NRVpiv'.of_le eodpsuw_RbLeNU_eodpsuw_t'
theorem eodksuw_NRVpiv' : (eodksuw (ownerInfos K)).NRVpiv := eodpsuw_NRVpiv'.of_le eodpsuw_RbLeNU_eodksuw'
theorem eodksuw_t_NRVpiv' : (eodksuw_t K).NRVpiv := eodksuw_NRVpiv'.of_le eodksuw_RbLeNU_eodksuw_t'
theorem odrsuw_t_NRVpiv' : (odrsuw_t K).NRVpiv :=
  RF.NRVpiv.of_le (odrsuw_g_NRVpiv (ownerInfos K)) odrsuw_g_RbLeNU_odrsuw_t'

end PRIMA

theorem odrsuw_NIRV : (odrsuw (ownerInfos K)).NIRV := RF.NIRV_of_NRVpiv _ (odrsuw_NRVpiv (ownerInfos K))
theorem odrsuw_t_NIRV : (odrsuw_t K).NIRV := RF.NIRV_of_NRVpiv _ odrsuw_t_NRVpiv'
theorem eodpsuw_NIRV : (eodpsuw (ownerInfos K)).NIRV := RF.NIRV_of_NRVpiv _ eodpsuw_NRVpiv'
theorem eodpsuw_t_NIRV : (eodpsuw_t K).NIRV := RF.NIRV_of_NRVpiv _ eodpsuw_t_NRVpiv'
theorem eodksuw_NIRV : (eodksuw (ownerInfos K)).NIRV := RF.NIRV_of_NRVpiv _ eodksuw_NRVpiv'
theorem eodksuw_t_NIRV : (eodksuw_t K).NIRV := RF.NIRV_of_NRVpiv _ eodksuw_t_NRVpiv'

end Responsibility
