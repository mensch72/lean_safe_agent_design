import Responsibility.PRIMA.ContribEx
import Responsibility.PRIMA.Agg
import Responsibility.PRIMA.Outcome
import Responsibility.Results.NRVSum
import Responsibility.Results.NSR_odrsuw
import Responsibility.Results.NRV
import Responsibility.Results.CastVariants

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Composite measures of Hiller, Israel and Heitzig (PRIMA 2022): `agg ∘ r`

`PRIMA.ofAgg agg r` is the responsibility function whose backward value at `p` aggregates the
contributions `r` of the group's decisions on the path to `p` (the paper's
`R(G, w) = agg((r(G, i, v, a_{v→w}))_{i ∈ G, v ∈ V_i ∩ H(w)})`); the paper defines no forward
responsibility, so `R_f = 0`.

| operator string (contribution `odquw`, `odquwn` or `lbod`, then `v` = `Agg.mprod` or `m` = `Agg.max` along the path) | Lean | contribution |
|---|---|---|
| `odquwv` | `odquwv` | `ρ` (= printed `r^risk`, `odquwv_Rb_printed`) |
| `odquwnv` | `odquwnv` | `Δρ` (= printed `r^negl`, `odquwnv_Rb_printed`) |
| `lbodv` | `lbodv` | `Δγ` (= `r^like`) |
| `odquwm` | `odquwm` | `ρ` |

On well-formed trees the contributions lie in `[0,1]`, so by (RED) of `mprod` and `max` a
composite vanishes exactly where H&H's path sum of the same contribution vanishes (variants 3,
4, 1; `RF.SameZerosP`).  This transfers (NUR), (NSR), (CC) and, with nonnegativity, (NRV) and
(NIRV) between the composite and the variant.

Verdicts (every ordered field `K`; `(n)` = H&H's variant `n`, its (CC) and (NIRV)):

| | (CC) | (NIRV) | (NUR) | (NRV) | (NRV1) | (NSR) |
|---|---|---|---|---|---|---|
| `odquwv` | ✗ | ✓ | ✗ | ✓ | ✓ | ✓ |
| `odquwnv` | ✗ | ✗ | ✓ | ✗ | ✗ | ✓ |
| `lbodv` | ✓ | ✓ | ✗ | ✓ | ✓ | ✓ |
| `odquwm` | ✗ | ✓ | ✗ | ✓ | ✓ | ✓ |
| (0) | ✓ | ✓ | | | | |
| (1) | ✓ | ✓ | | | | |
| (2) | | ✗ | | | | |
| (3) | ✗ | ✓ | | | | |
| (4) | ✗ | ✗ | | | | |

The paper claims (CC) for all three contributions; it fails for `r^risk` and `r^negl` when the
agent does not remember its own earlier action (`PRIMAex.Forget`), which (CC) does not exclude.
Since `odquwv` has (NSR), (NSR) does not imply (CC) (`not_NSR_imp_CC`).
-/

namespace Responsibility

open PRIMA

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace PRIMA

/-! ### Composite responsibility functions -/

/-- the contributions of the group's decisions on the path to `p` -/
def MC.contribs (r : MC K) {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I)
    (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (p : Path T) : List K :=
  (p.prefixes.filter fun x => x.1.subtree.isGdec ag G).map fun x => r.r S ag T ε G x.1 x.2

/-- the outcome responsibility `agg ∘ r` (forward responsibility `0`) -/
def ofAgg (agg : List K → K) (r : MC K) : RF K where
  Rb S ag T ε _ G p := agg (r.contribs S ag T ε G p)
  Rf _ _ _ _ _ _ _ := 0

end PRIMA

/-- `odquwv` -/
def odquwv (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  ofAgg (Agg.mprod K) (MC.rho (ownerInfos K))
/-- `odquwnv` -/
def odquwnv (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  ofAgg (Agg.mprod K) (MC.drho (ownerInfos K))
/-- `lbodv` -/
def lbodv (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  ofAgg (Agg.mprod K) (MC.like K)
/-- `odquwm` -/
def odquwm (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  ofAgg (Agg.max K) (MC.rho (ownerInfos K))

namespace PRIMA

/-! ### Lists of contributions -/

section basic
variable {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
  (ε : Event O) [DecidablePred ε] (G : Group I)

theorem MC.contribs_eqOn {r r' : MC K} (he : r.EqOn r') (hT : T.WF) (p : Path T) :
    r.contribs S ag T ε G p = r'.contribs S ag T ε G p := by
  unfold MC.contribs
  refine List.map_congr_left fun x hx => ?_
  exact he S ag T hT ε G x.1 (by simpa using (List.mem_filter.1 hx).2) x.2

theorem mem_contribs {r : MC K} {p : Path T} {v : K} (hv : v ∈ r.contribs S ag T ε G p) :
    ∃ x ∈ p.prefixes, x.1.subtree.isGdec ag G = true ∧ v = r.r S ag T ε G x.1 x.2 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  obtain ⟨hx1, hx2⟩ := List.mem_filter.1 hx
  exact ⟨x, hx1, by simpa using hx2, rfl⟩

theorem contribs_mem {r : MC K} {p : Path T} {x : Σ q : Path T, Step q.subtree}
    (hx : x ∈ p.prefixes) (hG : x.1.subtree.isGdec ag G = true) :
    r.r S ag T ε G x.1 x.2 ∈ r.contribs S ag T ε G p :=
  List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, by simpa using hG⟩, rfl⟩

theorem contribs_In01 {r : MC K} (p : Path T)
    (h : ∀ (x : Path T) (s : Step x.subtree), x.subtree.isGdec ag G = true →
      0 ≤ r.r S ag T ε G x s ∧ r.r S ag T ε G x s ≤ 1) :
    Agg.In01 (r.contribs S ag T ε G p) := fun v hv => by
  obtain ⟨x, -, hG, rfl⟩ := mem_contribs S ag T ε G hv
  exact h x.1 x.2 hG

theorem contribs_zero {r : MC K} (p : Path T)
    (h : ∀ x ∈ p.prefixes, x.1.subtree.isGdec ag G = true → r.r S ag T ε G x.1 x.2 = 0) :
    ∀ v ∈ r.contribs S ag T ε G p, v = 0 := fun v hv => by
  obtain ⟨x, hx, hG, rfl⟩ := mem_contribs S ag T ε G hv
  exact h x hx hG

theorem sum_map_ite_filter {α : Type*} (P : α → Bool) (g : α → K) :
    ∀ l : List α, (l.map fun x => if P x then g x else 0).sum = ((l.filter P).map g).sum
  | [] => rfl
  | x :: l => by
      by_cases h : P x
      · simp [h, List.filter_cons, sum_map_ite_filter P g l]
      · simp [h, List.filter_cons, sum_map_ite_filter P g l]

theorem pathSum_eq_sum_filter (Δ : (q : Path T) → Step q.subtree → K) (p : Path T) :
    pathSum ag G T Δ p =
      ((p.prefixes.filter fun x => x.1.subtree.isGdec ag G).map fun x => Δ x.1 x.2).sum :=
  sum_map_ite_filter _ _ _

end basic

/-! ### Zeros and ones of `mprod` and `max` -/

theorem mprod_eq_zero_iff_sum {l : List K} (h : Agg.In01 l) : Agg.mprod K l = 0 ↔ l.sum = 0 := by
  rw [Agg.sum_eq_zero_iff' fun x hx => (h x hx).1, ← Agg.prod_eq_one_iff l h]
  unfold Agg.mprod
  constructor <;> intro e <;> linarith

theorem max_eq_zero_iff_sum {l : List K} (h : Agg.In01 l) : Agg.max K l = 0 ↔ l.sum = 0 := by
  rw [Agg.sum_eq_zero_iff' fun x hx => (h x hx).1]
  constructor
  · intro e x hx
    exact le_antisymm (e ▸ Agg.le_fmax hx) (h x hx).1
  · intro hz
    exact le_antisymm (Agg.fmax_le le_rfl fun x hx => (hz x hx).le) (Agg.fmax_nonneg l)

theorem mprod_eq_zero_of {l : List K} (h : ∀ x ∈ l, x = 0) : Agg.mprod K l = 0 := by
  unfold Agg.mprod
  rw [List.prod_eq_one fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [h x hx, sub_zero], sub_self]

theorem max_eq_zero_of {l : List K} (h : ∀ x ∈ l, x = 0) : Agg.max K l = 0 :=
  le_antisymm (Agg.fmax_le le_rfl fun x hx => (h x hx).le) (Agg.fmax_nonneg l)

theorem mprod_eq_one_of {l : List K} (h : Agg.In01 l) {v : K} (hv : v ∈ l) (h1 : 1 ≤ v) :
    Agg.mprod K l = 1 :=
  Agg.AggMprod_AN1 l h (le_antisymm (h v hv).2 h1 ▸ hv)

theorem max_eq_one_of {l : List K} (h : Agg.In01 l) {v : K} (hv : v ∈ l) (h1 : 1 ≤ v) :
    Agg.max K l = 1 :=
  Agg.AggMax_AN1 l h (le_antisymm (h v hv).2 h1 ▸ hv)

theorem mprod_nonneg {l : List K} (h : Agg.In01 l) : 0 ≤ Agg.mprod K l := by
  have := (Agg.prod_one_sub_bounds l h).2
  unfold Agg.mprod; linarith

/-! ### Bounds of the contributions -/

section bounds
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) {T : GTree S O K}
  (ε : Event O) [DecidablePred ε] (G : Group I) (hT : T.WF)
include hT

theorem dgamma_bounds (x : Path T) (s : Step x.subtree) (hG : x.subtree.isGdec ag G = true) :
    0 ≤ dgamma ag G ε T x s ∧ dgamma ag G ε T x s ≤ 1 := by
  obtain ⟨y, child, e, hy⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hG
  have hlab : x.subtree.label? = some y := by rw [e]; rfl
  obtain ⟨b, hb⟩ := actAt_of_label hlab s
  have hx := hT.subtree x
  have h1 := gammaT_le_target ag G ε hx s hb
  have h2 := gammaT_le_one ag G ε (Step.target_WF hx s)
  have h3 := gammaT_nonneg ag G ε hx
  show 0 ≤ gammaT ag G ε s.target - gammaT ag G ε x.subtree ∧
    gammaT ag G ε s.target - gammaT ag G ε x.subtree ≤ 1
  constructor <;> linarith

theorem rho_bounds (x : Path T) (s : Step x.subtree) :
    0 ≤ rho ownerInfo ag G ε T x s ∧ rho ownerInfo ag G ε T x s ≤ 1 :=
  ⟨rho_nonneg _ ag G ε x s, rho_le_one _ ag G ε hT x s⟩

theorem drho_bounds (x : Path T) (s : Step x.subtree) :
    0 ≤ drho ownerInfo ag G ε T x s ∧ drho ownerInfo ag G ε T x s ≤ 1 :=
  ⟨drho_nonneg _ ag G ε x s, drho_le_one _ ag G ε hT x s⟩

end bounds

end PRIMA

/-! ### Same zeros -/

namespace RF

/-- `R` and `R'` vanish at the same positions of well-formed trees -/
def SameZerosP (R R' : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T),
      R.Rb S ag T ε G q = 0 ↔ R'.Rb S ag T ε G q = 0

/-- backward responsibility is nonnegative on well-formed trees -/
def RbNonnegP (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (q : Path T), 0 ≤ R.Rb S ag T ε G q

namespace SameZerosP
variable {R R' : RF K} (h : R.SameZerosP R')
include h

theorem symm : R'.SameZerosP R := fun S ag T hT ε _ G q => (h S ag T hT ε G q).symm

theorem nur (hR : R.NUR) : R'.NUR := by
  intro I O _ S ag T hT ε _ G
  obtain ⟨σ, hσ⟩ := hR S ag T hT ε G
  exact ⟨σ, fun q hq hf => (h S ag T hT ε G q).1 (hσ q hq hf)⟩

theorem nsr (hR : R.NSR) : R'.NSR := fun S ag T hT ε _ G hci σ hs q hq hf =>
  (h S ag T hT ε G q).1 (hR S ag T hT ε G hci σ hs q hq hf)

theorem cc (hR : R.CC) : R'.CC := fun S ag T hT ε _ i q hq hne hp =>
  (h S ag T hT ε {i} q).1 (hR S ag T hT ε i q hq hne hp)

theorem pos (h0 : R'.RbNonnegP) {I O : Type} [DecidableEq I]
    {S : Sig} {ag : OwnerMap S I} {T : GTree S O K} (hT : T.WF) {ε : Event O} [DecidablePred ε]
    {G : Group I} {q : Path T} (hq : 0 < R.Rb S ag T ε G q) : 0 < R'.Rb S ag T ε G q :=
  lt_of_le_of_ne (h0 S ag T hT ε G q) fun e => hq.ne' ((h S ag T hT ε G q).2 e.symm)

theorem nrv (h0 : R'.RbNonnegP) (hR : R.NRV) : R'.NRV := by
  intro I O _ S ag T hT ε _ hnu hc q hq
  obtain ⟨G, hG, hpos⟩ := hR S ag T hT ε hnu hc q hq
  exact ⟨G, hG, pos h h0 hT hpos⟩

theorem nirv (h0 : R'.RbNonnegP) (hR : R.NIRV) : R'.NIRV := by
  intro I O _ S ag T hT ε _ hnu hc q hq
  obtain ⟨i, hpos⟩ := hR S ag T hT ε hnu hc q hq
  exact ⟨i, pos h h0 hT hpos⟩

end SameZerosP

/-- (NRVpiv) gives (NIRV): the pivot's owner alone gets at least `1` -/
theorem NIRV_of_NRVpiv (R : RF K) (h : R.NRVpiv) : R.NIRV := by
  intro I O _ S ag T hT ε _ hnu hc q hq
  obtain ⟨i, -, hi⟩ := h S ag T hT ε hnu hc q hq
  exact ⟨i, lt_of_lt_of_le one_pos (hi {i} (Finset.mem_singleton_self i))⟩

end RF

/-! ### The composites have the zeros of H&H's variants -/

theorem odquwv_sameZeros : (odquwv K).SameZerosP (odquws (ownerInfos K)) := by
  intro I O _ S ag T hT ε _ G q
  show Agg.mprod K ((MC.rho (ownerInfos K)).contribs S ag T ε G q) = 0 ↔
    pathSum ag G T (rho ownerInfo ag G ε T) q = 0
  rw [pathSum_eq_sum_filter]
  exact mprod_eq_zero_iff_sum (contribs_In01 S ag T ε G q fun x s _ => rho_bounds ag ε G hT x s)

theorem odquwm_sameZeros : (odquwm K).SameZerosP (odquws (ownerInfos K)) := by
  intro I O _ S ag T hT ε _ G q
  show Agg.max K ((MC.rho (ownerInfos K)).contribs S ag T ε G q) = 0 ↔
    pathSum ag G T (rho ownerInfo ag G ε T) q = 0
  rw [pathSum_eq_sum_filter]
  exact max_eq_zero_iff_sum (contribs_In01 S ag T ε G q fun x s _ => rho_bounds ag ε G hT x s)

theorem odquwnv_sameZeros : (odquwnv K).SameZerosP (odquwns (ownerInfos K)) := by
  intro I O _ S ag T hT ε _ G q
  show Agg.mprod K ((MC.drho (ownerInfos K)).contribs S ag T ε G q) = 0 ↔
    pathSum ag G T (drho ownerInfo ag G ε T) q = 0
  rw [pathSum_eq_sum_filter]
  exact mprod_eq_zero_iff_sum (contribs_In01 S ag T ε G q fun x s _ => drho_bounds ag ε G hT x s)

theorem lbodv_sameZeros : (lbodv K).SameZerosP (lbods K) := by
  intro I O _ S ag T hT ε _ G q
  show Agg.mprod K ((MC.like K).contribs S ag T ε G q) = 0 ↔
    pathSum ag G T (dgamma ag G ε T) q = 0
  rw [pathSum_eq_sum_filter]
  exact mprod_eq_zero_iff_sum
    (contribs_In01 S ag T ε G q fun x s hG => dgamma_bounds ag ε G hT x s hG)

theorem odquwv_RbNonneg : (odquwv K).RbNonnegP := fun S ag T hT ε _ G q =>
  mprod_nonneg (contribs_In01 S ag T ε G q fun x s _ => rho_bounds ag ε G hT x s)
theorem odquwm_RbNonneg : (odquwm K).RbNonnegP := fun S ag T hT ε _ G q =>
  Agg.fmax_nonneg _
theorem odquwnv_RbNonneg : (odquwnv K).RbNonnegP := fun S ag T hT ε _ G q =>
  mprod_nonneg (contribs_In01 S ag T ε G q fun x s _ => drho_bounds ag ε G hT x s)
theorem lbodv_RbNonneg : (lbodv K).RbNonnegP := fun S ag T hT ε _ G q =>
  mprod_nonneg (contribs_In01 S ag T ε G q fun x s hG => dgamma_bounds ag ε G hT x s hG)

theorem lbods_RbNonnegP : (lbods K).RbNonnegP := fun S ag T hT ε _ G q =>
  pathSum_nonneg ag G _ (fun x s hG => (dgamma_bounds ag ε G hT x s hG).1) q
theorem odquws_RbNonnegP : (odquws (ownerInfos K)).RbNonnegP := fun S ag T hT ε _ G q =>
  pathSum_nonneg ag G _ (fun x s _ => rho_nonneg _ ag G ε x s) q
theorem odquwns_RbNonnegP : (odquwns (ownerInfos K)).RbNonnegP := fun S ag T hT ε _ G q =>
  pathSum_nonneg ag G _ (fun x s _ => drho_nonneg _ ag G ε x s) q

/-! ### Printed forms -/

section printed
variable {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K)
  (ε : Event O) [DecidablePred ε] (G : Group I)

/-- on well-formed trees, `odquwv` is the printed `mprod ∘ r^risk` -/
theorem odquwv_Rb_printed (hT : T.WF) (p : Path T) :
    (odquwv K).Rb S ag T ε G p = Agg.mprod K ((MC.risk (ownerInfos K)).contribs S ag T ε G p) :=
  congrArg (Agg.mprod K) (MC.contribs_eqOn S ag T ε G MCrisk_eqOn.symm hT p)

/-- on well-formed trees, `odquwnv` is the printed `mprod ∘ r^negl` -/
theorem odquwnv_Rb_printed (hT : T.WF) (p : Path T) :
    (odquwnv K).Rb S ag T ε G p = Agg.mprod K ((MC.negl (ownerInfos K)).contribs S ag T ε G p) :=
  congrArg (Agg.mprod K) (MC.contribs_eqOn S ag T ε G MCnegl_eqOn.symm hT p)

/-- on well-formed trees, `odquwm` is the printed `max ∘ r^risk` -/
theorem odquwm_Rb_printed (hT : T.WF) (p : Path T) :
    (odquwm K).Rb S ag T ε G p = Agg.max K ((MC.risk (ownerInfos K)).contribs S ag T ε G p) :=
  congrArg (Agg.max K) (MC.contribs_eqOn S ag T ε G MCrisk_eqOn.symm hT p)

end printed

/-! ### Safety: the contributions vanish along a safe strategy -/

namespace PRIMA

section safe
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (σ : Profile S) {T : GTree S O K}

/-- the data of a decision of the group on a path following `σ` -/
theorem gdecData {q : Path T} (hq : q.follows ag G σ = true) {x : Σ p : Path T, Step p.subtree}
    (hx : x ∈ q.prefixes) (hG : x.1.subtree.isGdec ag G = true) :
    ∃ (y : S.Y) (a : S.Act y), x.2.actAt = some ⟨y, a⟩ ∧ x.1.subtree.label? = some y ∧
      ag y ∈ G ∧ a = σ y := by
  obtain ⟨y, child, e, hy⟩ := (GTree.isGdec_eq_true_iff ag G _).1 hG
  have hlab : x.1.subtree.label? = some y := by rw [e]; rfl
  obtain ⟨a, ha⟩ := actAt_of_label hlab x.2
  exact ⟨y, a, ha, hlab, hy, Path.follows_prefix ag G σ q hq x hx hG y a ha⟩

variable (hT : T.WF)
  (hsafe : ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → ¬ q.inEvent ε)
include hT hsafe

/-- `Δγ` vanishes at the group's decisions along a safe strategy (no information assumption) -/
theorem dgamma_eq_zero_of_safe {x : Path T} (hx : x.follows ag G σ = true) (s : Step x.subtree)
    {y : S.Y} {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G) (ha : a = σ y) :
    dgamma ag G ε T x s = 0 := by
  have hxw := hT.subtree x
  let ρ : Res x.subtree := (Res.default T).restrict x
  have h0 : like ag G ε σ S.defaultProfile x.subtree ρ = 0 :=
    likeAt_eq_zero_of_safe ag G ε σ _ hsafe x hx _
  have e1 : gammaT ag G ε x.subtree = 0 :=
    le_antisymm ((pmin_le _ σ).trans ((pmin_le _ S.defaultProfile).trans
      ((rmin_le _ ρ).trans h0.le))) (gammaT_nonneg ag G ε hxw)
  have e2 : gammaT ag G ε s.target = 0 := by
    refine le_antisymm ((pmin_le _ σ).trans ((pmin_le _ S.defaultProfile).trans
      ((rmin_le _ (ρ.step s)).trans ?_))) (gammaT_nonneg ag G ε (Step.target_WF hxw s))
    rw [← like_step_of_actAt ag G ε s hs hy ρ ha.symm, h0]
  show gammaT ag G ε s.target - gammaT ag G ε x.subtree = 0
  rw [e1, e2, sub_zero]

/-- the risk vanishes at the group's decisions along a safe strategy under complete
information -/
theorem rho_eq_zero_of_safe (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) {x : Path T}
    (hx : x.follows ag G σ = true) (s : Step x.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (hlab : x.subtree.label? = some y) (hy : ag y ∈ G)
    (ha : a = σ y) : rho ownerInfo ag G ε T x s = 0 := by
  have hU : UniqM (fun y => ag y ∈ G) T := UniqM.of_countLabel hci
  refine le_antisymm ?_ (rho_nonneg ownerInfo ag G ε x s)
  unfold rho
  rw [hs]
  simp only
  unfold rhoDec
  refine pmax_le fun τ => rmax_le fun r => cmax_le ownerInfo ag G fun q hq => ?_
  have hq' := (ownerInfo_mem_cls ag G hlab q).1 hq
  rw [hU y hy q x hq' hlab]
  have h1 : (pmin fun σ' => likeAt ag G ε (Function.update σ' y a) τ T r x) ≤ 0 := by
    refine (pmin_le _ σ).trans ?_
    rw [ha, Function.update_eq_self, likeAt_eq_zero_of_safe ag G ε σ τ hsafe x hx r]
  have h2 : 0 ≤ pmin fun σ' => likeAt ag G ε σ' τ T r x :=
    le_pmin fun σ' => likeAt_nonneg ag G ε σ' τ hT r x
  linarith

theorem drho_eq_zero_of_safe (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1) {x : Path T}
    (hx : x.follows ag G σ = true) (s : Step x.subtree) {y : S.Y} {a : S.Act y}
    (hs : s.actAt = some ⟨y, a⟩) (hlab : x.subtree.label? = some y) (hy : ag y ∈ G)
    (ha : a = σ y) : drho ownerInfo ag G ε T x s = 0 := by
  refine le_antisymm ?_ (drho_nonneg ownerInfo ag G ε x s)
  unfold drho
  rw [rho_eq_zero_of_safe ag G ε σ hT hsafe hci hx s hs hlab hy ha]
  linarith [rhoMin_nonneg ownerInfo ag G ε x]

end safe

end PRIMA

/-! ### (NSR) -/

theorem lbodv_NSR : (lbodv K).NSR := by
  intro I O _ S ag T hT ε _ G hci σ hsafe q hq hf
  refine mprod_eq_zero_of (contribs_zero S ag T ε G q fun x hx hG => ?_)
  obtain ⟨y, a, hs, -, hy, ha⟩ := gdecData ag G σ hf hx hG
  exact dgamma_eq_zero_of_safe ag G ε σ hT hsafe (Path.follows_of_mem_prefixes ag G σ q hf x hx)
    x.2 hs hy ha

theorem odquwv_NSR : (odquwv K).NSR := by
  intro I O _ S ag T hT ε _ G hci σ hsafe q hq hf
  refine mprod_eq_zero_of (contribs_zero S ag T ε G q fun x hx hG => ?_)
  obtain ⟨y, a, hs, hlab, hy, ha⟩ := gdecData ag G σ hf hx hG
  exact rho_eq_zero_of_safe ag G ε σ hT hsafe hci (Path.follows_of_mem_prefixes ag G σ q hf x hx)
    x.2 hs hlab hy ha

theorem odquwm_NSR : (odquwm K).NSR := by
  intro I O _ S ag T hT ε _ G hci σ hsafe q hq hf
  refine max_eq_zero_of (contribs_zero S ag T ε G q fun x hx hG => ?_)
  obtain ⟨y, a, hs, hlab, hy, ha⟩ := gdecData ag G σ hf hx hG
  exact rho_eq_zero_of_safe ag G ε σ hT hsafe hci (Path.follows_of_mem_prefixes ag G σ q hf x hx)
    x.2 hs hlab hy ha

theorem odquwnv_NSR : (odquwnv K).NSR := by
  intro I O _ S ag T hT ε _ G hci σ hsafe q hq hf
  refine mprod_eq_zero_of (contribs_zero S ag T ε G q fun x hx hG => ?_)
  obtain ⟨y, a, hs, hlab, hy, ha⟩ := gdecData ag G σ hf hx hG
  exact drho_eq_zero_of_safe ag G ε σ hT hsafe hci (Path.follows_of_mem_prefixes ag G σ q hf x hx)
    x.2 hs hlab hy ha

/-! ### (CC) -/

/-- under the hypotheses of (CC), the path's own profile is safe for `{i}` -/
theorem PRIMA.cc_safe {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) {T : GTree S O K}
    (hT : T.WF) (ε : Event O) [DecidablePred ε] (i : I) (q : Path T)
    (hq : q.subtree.isOutcome = true) (hne : ¬ q.inEvent ε)
    (hp : ∀ x ∈ q.prefixes, x.1.subtree.isGdec ag {i} = true) :
    ∀ q' : Path T, q'.subtree.isOutcome = true →
      q'.follows ag {i} (Path.prof S.defaultProfile q) = true → ¬ q'.inEvent ε := by
  intro q' hq' hf'
  rw [Path.eq_of_follows_allG ag {i} _ q q' hp hq hq' (Path.follows_prof ag {i} _ hT q) hf']
  exact hne

theorem lbodv_CC : (lbodv K).CC := by
  intro I O _ S ag T hT ε _ i q hq hne hp
  have hsafe := cc_safe ag hT ε i q hq hne hp
  have hf := Path.follows_prof ag {i} S.defaultProfile hT q
  refine mprod_eq_zero_of (contribs_zero S ag T ε {i} q fun x hx hG => ?_)
  obtain ⟨y, a, hs, -, hy, ha⟩ := gdecData ag {i} _ hf hx hG
  exact dgamma_eq_zero_of_safe ag {i} ε _ hT hsafe (Path.follows_of_mem_prefixes ag {i} _ q hf x hx)
    x.2 hs hy ha

/-- **H&H's variant 1 has (CC)** -/
theorem lbods_CC : (lbods K).CC := lbodv_sameZeros.cc lbodv_CC

namespace PRIMA

/-- an outcome below a node at which the event is certain lies in the event -/
theorem inEvent_of_certain {S : Sig} {O : Type} (ε : Event O) [DecidablePred ε] :
    ∀ {t : GTree S O K}, t.certain ε = true → ∀ q : Path t, q.subtree.isOutcome = true →
      q.inEvent ε
  | .outcome o, h, .here, _ => ⟨o, rfl, by simpa [GTree.certain] using h⟩
  | .decision _ _, _, .here, hq => by simp [GTree.isOutcome] at hq
  | .ambiguity _ _, _, .here, hq => by simp [GTree.isOutcome] at hq
  | .chance _ _ _, _, .here, hq => by simp [GTree.isOutcome] at hq
  | .decision y child, h, .cons (.dec a) q, hq => by
      simp only [GTree.certain, List.all_eq_true] at h
      exact inEvent_of_certain ε (h a (Ix.mem_elems _ a)) q hq
  | .ambiguity _ child, h, .cons (.amb i) q, hq => by
      simp only [GTree.certain, List.all_eq_true] at h
      exact inEvent_of_certain ε (h i (Ix.mem_elems _ i)) q hq
  | .chance _ _ child, h, .cons (.chn i) q, hq => by
      simp only [GTree.certain, List.all_eq_true] at h
      exact inEvent_of_certain ε (h i (Ix.mem_elems _ i)) q hq

/-- on the path to a harmless outcome, the event is certain after no step -/
theorem target_not_certain {S : Sig} {O : Type} (ε : Event O) [DecidablePred ε] :
    ∀ {t : GTree S O K} (q : Path t), q.subtree.isOutcome = true → ¬ q.inEvent ε →
      ∀ x ∈ q.prefixes, x.2.target.certain ε = false
  | _, .here, _, _, x, hx => by simp [Path.prefixes] at hx
  | _, .cons s q, hq, hne, x, hx => by
      simp only [Path.prefixes, List.mem_cons, List.mem_map] at hx
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · by_contra hc
        exact hne (inEvent_of_certain ε (by simpa using hc) q hq)
      · exact target_not_certain ε q hq hne x' hx'

end PRIMA

/-- **strict causation (variant 0) has (CC)** -/
theorem clbodm_CC : (clbodm K).CC := by
  intro I O _ S ag T hT ε _ i q hq hne hp
  show Rb_clbodm ag {i} ε T q = 0
  unfold Rb_clbodm
  rw [if_neg]
  rw [List.any_eq_true]
  rintro ⟨x, hx, h⟩
  rw [target_not_certain ε q hq hne x hx] at h
  simp at h

/-! ### (CC) fails for risk and negligence: an agent forgetting its own action -/

namespace PRIMA.PRIMAex.Forget

/-- one agent; label `0` its root, label `1` its information set `{v, v'}` (it does not remember
its first action); two actions each -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 1 := fun _ => 0

/-- after the root's action `0` both actions are harmless; after action `1`, action `0` leads to
the event (outcome `3`) -/
def T (K : Type) : GTree Sg (Fin 5) K :=
  .decision 0 ![.decision 1 ![.outcome 1, .outcome 2], .decision 1 ![.outcome 3, .outcome 4]]

def ε (o : Fin 5) : Prop := o = 3
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 3))

def v (K : Type) : Path (T K) := .cons (.dec 0) .here
def v' (K : Type) : Path (T K) := .cons (.dec 1) .here
/-- the harmless outcome reached by playing `0` twice -/
def w (K : Type) : Path (T K) := .cons (.dec 0) (.cons (.dec 0) .here)

variable (K)

theorem wf : (T K).WF := rfl

def root0 : Step (T K) := .dec 0
def a0 : Step (v K).subtree :=
  (Step.dec 0 : Step (GTree.decision (S := Sg) (O := Fin 5) (K := K) 1 ![.outcome 1, .outcome 2]))
def a1 : Step (v K).subtree :=
  (Step.dec 1 : Step (GTree.decision (S := Sg) (O := Fin 5) (K := K) 1 ![.outcome 1, .outcome 2]))
def b0 : Step (v' K).subtree :=
  (Step.dec 0 : Step (GTree.decision (S := Sg) (O := Fin 5) (K := K) 1 ![.outcome 3, .outcome 4]))
def b1 : Step (v' K).subtree :=
  (Step.dec 1 : Step (GTree.decision (S := Sg) (O := Fin 5) (K := K) 1 ![.outcome 3, .outcome 4]))

theorem prefixes_w : (w K).prefixes = [⟨.here, root0 K⟩, ⟨v K, a0 K⟩] := rfl

theorem cc_hyps : (w K).subtree.isOutcome = true ∧ ¬ (w K).inEvent ε ∧
    ∀ x ∈ (w K).prefixes, x.1.subtree.isGdec ag {0} = true := by
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨o, ho, he⟩
    have : o = 1 := (Option.some.inj ho).symm
    subst this
    exact absurd he (by decide)
  · intro x hx
    rw [prefixes_w] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl

/-- the positions with label `1` are `v` and `v'` -/
theorem lab1 (q : Path (T K)) (hq : q.subtree.label? = some 1) : q = v K ∨ q = v' K := by
  have h := (ownerInfo_mem_cls (I := Fin 1) ag {0} (p := v K) rfl q).2 hq
  have e : (ownerInfo : InfoModel (Fin 1) Sg (Fin 5) K).cls (T K) ag {0} (v K) =
    [v K, v K, v' K] := rfl
  rw [e] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  tauto

theorem rho_a0 : rho ownerInfo ag {0} ε (T K) (v K) (a0 K) = 1 :=
  rho_eq_one_of ag {0} ε (wf K) (a0 K) rfl (by decide) (q := v' K) rfl 1
    (fun sa hsa => by rw [Step.eq_of_actAt hsa (show (b0 K).actAt = _ from rfl)]; rfl)
    (fun sb hsb => by rw [Step.eq_of_actAt hsb (show (b1 K).actAt = _ from rfl)]; rfl)

theorem rho_a1 : rho ownerInfo ag {0} ε (T K) (v K) (a1 K) = 0 := by
  refine rho_eq_zero_of ag {0} ε (wf K) (a1 K) rfl (by decide) fun q sb hsb => ?_
  rcases lab1 K q (Step.label_of_actAt sb hsb) with rfl | rfl
  · rw [Step.eq_of_actAt hsb (show (a1 K).actAt = _ from rfl)]; rfl
  · rw [Step.eq_of_actAt hsb (show (b1 K).actAt = _ from rfl)]; rfl

theorem drho_a0 : drho ownerInfo ag {0} ε (T K) (v K) (a0 K) = 1 := by
  have hmin : rhoMin ownerInfo ag {0} ε (T K) (v K) = 0 :=
    le_antisymm ((rhoMin_le ownerInfo ag {0} ε (v K) (a1 K)).trans (rho_a1 K).le)
      (rhoMin_nonneg ownerInfo ag {0} ε (v K))
  unfold drho; rw [rho_a0 K, hmin, sub_zero]

end PRIMA.PRIMAex.Forget

open PRIMA.PRIMAex.Forget in
/-- **H&H's variant 3 fails (CC)** -/
theorem odquws_not_CC : ¬ (odquws (ownerInfos K)).CC := by
  intro h
  obtain ⟨hq, hne, hp⟩ := cc_hyps K
  have e := h Sg ag (T K) (wf K) ε 0 (w K) hq hne hp
  have hle : rho ownerInfo ag {0} ε (T K) (v K) (a0 K) ≤ Rb_odquws ownerInfo ag {0} ε (T K) (w K) :=
    le_pathSum_of_mem ag {0} _ (fun q s _ => rho_nonneg ownerInfo ag {0} ε q s) (w K)
      (x := ⟨v K, a0 K⟩) (by rw [prefixes_w]; exact List.mem_cons_of_mem _ List.mem_cons_self) rfl
  rw [rho_a0 K] at hle
  have : Rb_odquws ownerInfo ag {0} ε (T K) (w K) = 0 := e
  linarith

open PRIMA.PRIMAex.Forget in
/-- **H&H's variant 4 fails (CC)** -/
theorem odquwns_not_CC : ¬ (odquwns (ownerInfos K)).CC := by
  intro h
  obtain ⟨hq, hne, hp⟩ := cc_hyps K
  have e := h Sg ag (T K) (wf K) ε 0 (w K) hq hne hp
  have hle : drho ownerInfo ag {0} ε (T K) (v K) (a0 K) ≤ Rb_odquwns ownerInfo ag {0} ε (T K) (w K) :=
    le_pathSum_of_mem ag {0} _ (fun q s _ => drho_nonneg ownerInfo ag {0} ε q s) (w K)
      (x := ⟨v K, a0 K⟩) (by rw [prefixes_w]; exact List.mem_cons_of_mem _ List.mem_cons_self) rfl
  rw [drho_a0 K] at hle
  have : Rb_odquwns ownerInfo ag {0} ε (T K) (w K) = 0 := e
  linarith

theorem odquwv_not_CC : ¬ (odquwv K).CC :=
  fun h => odquws_not_CC (odquwv_sameZeros.cc h)
theorem odquwm_not_CC : ¬ (odquwm K).CC :=
  fun h => odquws_not_CC (odquwm_sameZeros.cc h)
theorem odquwnv_not_CC : ¬ (odquwnv K).CC :=
  fun h => odquwns_not_CC (odquwnv_sameZeros.cc h)

/-- (NSR) does not imply (CC) -/
theorem not_NSR_imp_CC : ¬ ∀ R : RF K, R.NSR → R.CC :=
  fun h => odquwv_not_CC (h _ odquwv_NSR)

/-! ### (NRV), (NRV1), (NIRV): the pivot -/

namespace PRIMA

section doom
variable {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] {T : GTree S O K} (hT : T.WF) (hnu : T.noUncertainty = true)
include hT hnu

/-- the risk of the dooming action at the pivot is `1` -/
theorem one_le_rho_of_doom (p : Path T) (hp : p.subtree.certain ε = false) (s : Step p.subtree)
    {y : S.Y} {a : S.Act y} (hs : s.actAt = some ⟨y, a⟩) (hy : ag y ∈ G)
    (hc : s.target.certain ε = true) : 1 ≤ rho ownerInfo ag G ε T p s := by
  obtain ⟨h₀, o, ho, hno⟩ := exists_outcome_not_of_certain_eq_false ε p.subtree hp
  unfold rho
  rw [hs]
  unfold rhoDec
  refine le_trans ?_ (le_pmax _ ((p.append h₀).toProfile S.defaultProfile))
  refine le_trans ?_ (le_rmax _ (Res.default T))
  exact (one_le_doom ag G ε hT hnu p s hs hy hc h₀ o ho hno _).trans (self_le_cmax ownerInfo ag G p _)

/-- the increase in guaranteed likelihood at the pivot is `1` -/
theorem one_le_dgamma_of_doom (p : Path T) (hp : p.subtree.certain ε = false) (s : Step p.subtree)
    (hc : s.target.certain ε = true) : 1 ≤ dgamma ag G ε T p s := by
  have hpu := Path.subtree_noUncertainty hnu p
  have hwt : s.target.WF := (hT.subtree p).subtree (.cons s .here)
  unfold dgamma dgammaT
  rw [gammaT_eq_ite ag G ε hwt (Step.target_noUncertainty hpu s),
    gammaT_eq_ite ag G ε (hT.subtree p) hpu, if_pos hc, hp]
  norm_num

end doom

end PRIMA

theorem odquwv_NRVpiv : (odquwv K).NRVpiv :=
  RF.NRVpiv_of_doom _ fun S ag G T hT ε _ hnu p hp s _ _ hs hy hc w =>
    (mprod_eq_one_of (contribs_In01 S ag T ε G _ fun x s _ => rho_bounds ag ε G hT x s)
      (contribs_mem S ag T ε G (r := MC.rho (ownerInfos K)) (Path.mem_prefixes_append_cons p s w)
        (isGdec_of_label' ag G (Step.label_of_actAt s hs) hy))
      (one_le_rho_of_doom ag G ε hT hnu p hp s hs hy hc)).ge

theorem odquwm_NRVpiv : (odquwm K).NRVpiv :=
  RF.NRVpiv_of_doom _ fun S ag G T hT ε _ hnu p hp s _ _ hs hy hc w =>
    (max_eq_one_of (contribs_In01 S ag T ε G _ fun x s _ => rho_bounds ag ε G hT x s)
      (contribs_mem S ag T ε G (r := MC.rho (ownerInfos K)) (Path.mem_prefixes_append_cons p s w)
        (isGdec_of_label' ag G (Step.label_of_actAt s hs) hy))
      (one_le_rho_of_doom ag G ε hT hnu p hp s hs hy hc)).ge

theorem lbodv_NRVpiv : (lbodv K).NRVpiv :=
  RF.NRVpiv_of_doom _ fun S ag G T hT ε _ hnu p hp s _ _ hs hy hc w =>
    (mprod_eq_one_of (contribs_In01 S ag T ε G _ fun x s hG => dgamma_bounds ag ε G hT x s hG)
      (contribs_mem S ag T ε G (r := MC.like K) (Path.mem_prefixes_append_cons p s w)
        (isGdec_of_label' ag G (Step.label_of_actAt s hs) hy))
      (one_le_dgamma_of_doom ag G ε hT hnu p hp s hc)).ge

theorem odquwv_NIRV : (odquwv K).NIRV := RF.NIRV_of_NRVpiv _ odquwv_NRVpiv
theorem odquwm_NIRV : (odquwm K).NIRV := RF.NIRV_of_NRVpiv _ odquwm_NRVpiv
theorem lbodv_NIRV : (lbodv K).NIRV := RF.NIRV_of_NRVpiv _ lbodv_NRVpiv
theorem odquwv_NRV : (odquwv K).NRV := RF.NRV_of_NIRV _ odquwv_NIRV
theorem odquwm_NRV : (odquwm K).NRV := RF.NRV_of_NIRV _ odquwm_NIRV
theorem lbodv_NRV : (lbodv K).NRV := RF.NRV_of_NIRV _ lbodv_NIRV
theorem odquwv_NRV1 : (odquwv K).NRV1 := RF.NRV1_of_NRVpiv _ odquwv_NRVpiv
theorem odquwm_NRV1 : (odquwm K).NRV1 := RF.NRV1_of_NRVpiv _ odquwm_NRVpiv
theorem lbodv_NRV1 : (lbodv K).NRV1 := RF.NRV1_of_NRVpiv _ lbodv_NRVpiv

/-! ### H&H's variants: (NIRV) -/

theorem clbodm_NIRV : (clbodm K).NIRV := RF.NIRV_of_NRVpiv _ clbodm_NRVpiv
theorem lbods_NIRV : (lbods K).NIRV := RF.NIRV_of_NRVpiv _ lbods_NRVpiv
theorem odquws_NIRV : (odquws (ownerInfos K)).NIRV := RF.NIRV_of_NRVpiv _ (odquws_NRVpiv _)

/-! ### Lifted rational counterexamples -/

theorem PRIMA.castQ_strictMono : StrictMono (Rat.castHom K) := Rat.cast_strictMono

theorem lbods_not_NUR_K' : ¬ (lbods K).NUR :=
  RF.IsCast.not_nur (lbods_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono lbods_not_NUR
theorem odquws_not_NUR_K' : ¬ (odquws (ownerInfos K)).NUR :=
  RF.IsCast.not_nur (odquws_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono odquws_not_NUR
theorem quwods_not_NRV_K' : ¬ (quwods (ownerInfos K)).NRV :=
  RF.IsCast.not_nrv (quwods_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono quwods_not_NRV
theorem odquwns_not_NRV_K' : ¬ (odquwns (ownerInfos K)).NRV :=
  RF.IsCast.not_nrv (odquwns_isCast (Rat.castHom K) castQ_strictMono) castQ_strictMono odquwns_not_NRV

theorem quwods_not_NIRV : ¬ (quwods (ownerInfos K)).NIRV := fun h => quwods_not_NRV_K' (RF.NRV_of_NIRV _ h)
theorem odquwns_not_NIRV : ¬ (odquwns (ownerInfos K)).NIRV := fun h => odquwns_not_NRV_K' (RF.NRV_of_NIRV _ h)

/-! ### (NUR) -/

theorem odquwnv_NUR : (odquwnv K).NUR := RF.SameZerosP.nur (RF.SameZerosP.symm odquwnv_sameZeros) odquwns_NUR
theorem odquwv_not_NUR : ¬ (odquwv K).NUR :=
  fun h => odquws_not_NUR_K' (odquwv_sameZeros.nur h)
theorem odquwm_not_NUR : ¬ (odquwm K).NUR :=
  fun h => odquws_not_NUR_K' (odquwm_sameZeros.nur h)
theorem lbodv_not_NUR : ¬ (lbodv K).NUR :=
  fun h => lbods_not_NUR_K' (lbodv_sameZeros.nur h)

/-! ### `odquwnv` has voids -/

theorem odquwnv_not_NRV : ¬ (odquwnv K).NRV :=
  fun h => odquwns_not_NRV_K' (odquwnv_sameZeros.nrv odquwns_RbNonnegP h)
theorem odquwnv_not_NIRV : ¬ (odquwnv K).NIRV :=
  fun h => odquwnv_not_NRV (RF.NRV_of_NIRV _ h)
theorem odquwnv_not_NRV1 : ¬ (odquwnv K).NRV1 :=
  fun h => odquwnv_not_NRV (RF.NRV_of_NRV1 _ h)

/-! ### The printed (NRV) -/

theorem PRIMA.ofAgg_Rb_empty (agg : List K → K) (h0 : agg [] = 0) (r : MC K) {I O : Type}
    [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε]
    (q : Path T) : (ofAgg agg r).Rb S ag T ε ∅ q = 0 := by
  show agg (r.contribs S ag T ε ∅ q) = 0
  have : r.contribs S ag T ε ∅ q = [] := by
    unfold MC.contribs
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro x _
    cases h : x.1.subtree <;> simp [h, GTree.isGdec]
  rw [this, h0]

theorem odquwnv_not_NRV_HIH : ¬ (odquwnv K).NRV_HIH := fun h =>
  odquwnv_not_NRV (RF.NRV_of_NRV_HIH _ h fun S ag T _ ε _ q =>
    ofAgg_Rb_empty _ (by simp [Agg.mprod]) _ S ag T ε q)
theorem odquwv_NRV_HIH : (odquwv K).NRV_HIH := RF.NRV_HIH_of_NRV _ odquwv_NRV
theorem lbodv_NRV_HIH : (lbodv K).NRV_HIH := RF.NRV_HIH_of_NRV _ lbodv_NRV
theorem odquwm_NRV_HIH : (odquwm K).NRV_HIH := RF.NRV_HIH_of_NRV _ odquwm_NRV

end Responsibility
