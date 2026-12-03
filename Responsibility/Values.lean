import Responsibility.Likelihood
import Responsibility.InfoModel

/-!
# The auxiliary quantities of the responsibility functions

For a fixed information model `IM`, group `G`, event `ε` and tree `T` we define, at a
position `p : Path T` (and a step `s` from there), the quantities of Section 3 of the paper:

* `gamma p` — guaranteed (best-case) likelihood `γ(v)`, minimising over the group's
  strategies and over scenarios *at the actual node* (no information sets);
* `lam p σ` / `mu p` — worst-case likelihood `λ(v,σ)` and minimax likelihood `μ(v)`, where the
  worst case also ranges over the information class of `p`;
* `dmu p s` — the *corrected* caused increase in minimax likelihood (Plan, finding F2):
  `min {λ(p,σ) | σ(y) = a} − μ(p)`, which is nonnegative by construction;
* `rho p s` — the risk `ρ(v_d, a)` taken by choosing `a`: the largest shortfall, over all
  scenarios and true nodes, between the best achievable likelihood when committing to `a`
  and the best achievable likelihood;
* `drho p s` — negligence, the excess of `rho` over the minimal risk at `p`;
* `influence p` — the range of likelihoods the group can achieve, maximised over scenarios.

All minima/maxima are `lmin`/`lmax` over the explicit enumerations of profiles, resolutions
and information classes.
-/

namespace Responsibility

variable {I : Type} {S : Sig} {O : Type} {K : Type}

/-! ### Minima and maxima over profiles, resolutions and information classes -/

section minmax
variable {M : Type} [LinearOrder M] [Zero M]

/-- minimum over all profiles -/
def pmin (f : Profile S → M) : M := lmin f S.allProfiles
/-- maximum over all profiles -/
def pmax (f : Profile S → M) : M := lmax f S.allProfiles
/-- minimum over all resolutions of `T` -/
def rmin (T : GTree S O K) (f : Res T → M) : M := lmin f T.allRes
/-- maximum over all resolutions of `T` -/
def rmax (T : GTree S O K) (f : Res T → M) : M := lmax f T.allRes
/-- maximum over the information class of `p` -/
def cmax (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (T : GTree S O K) (p : Path T)
    (f : Path T → M) : M :=
  lmax f (IM.cls T ag G p)

section minmax_lemmas
variable {T : GTree S O K} (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I)

theorem pmin_le (f : Profile S → M) (σ : Profile S) : pmin f ≤ f σ :=
  lmin_le f (S.mem_allProfiles σ)
theorem le_pmin {f : Profile S → M} {x : M} (h : ∀ σ, x ≤ f σ) : x ≤ pmin f :=
  le_lmin f S.allProfiles_ne_nil fun σ _ => h σ
theorem exists_pmin_eq (f : Profile S → M) : ∃ σ, pmin f = f σ := by
  obtain ⟨σ, -, h⟩ := exists_lmin_eq f S.allProfiles_ne_nil
  exact ⟨σ, h⟩
theorem le_pmax (f : Profile S → M) (σ : Profile S) {x : M} (hx : f σ = x := by rfl) :
    x ≤ pmax f :=
  le_lmax f (S.mem_allProfiles σ) hx
theorem pmax_le {f : Profile S → M} {x : M} (h : ∀ σ, f σ ≤ x) : pmax f ≤ x :=
  lmax_le f S.allProfiles_ne_nil fun σ _ => h σ
theorem exists_pmax_eq (f : Profile S → M) : ∃ σ, pmax f = f σ := by
  obtain ⟨σ, -, h⟩ := exists_lmax_eq f S.allProfiles_ne_nil
  exact ⟨σ, h⟩
theorem pmin_mono {f g : Profile S → M} (h : ∀ σ, f σ ≤ g σ) : pmin f ≤ pmin g :=
  lmin_mono f S.allProfiles_ne_nil fun σ _ => h σ
theorem pmax_mono {f g : Profile S → M} (h : ∀ σ, f σ ≤ g σ) : pmax f ≤ pmax g :=
  lmax_mono f S.allProfiles_ne_nil fun σ _ => h σ
theorem pmin_congr {f g : Profile S → M} (h : ∀ σ, f σ = g σ) : pmin f = pmin g :=
  lmin_congr f fun σ _ => h σ
theorem pmax_congr {f g : Profile S → M} (h : ∀ σ, f σ = g σ) : pmax f = pmax g :=
  lmax_congr f fun σ _ => h σ
theorem pmin_le_pmax (f : Profile S → M) : pmin f ≤ pmax f :=
  lmin_le_lmax f S.allProfiles_ne_nil

theorem rmin_le (f : Res T → M) (r : Res T) : rmin T f ≤ f r :=
  lmin_le f (T.mem_allRes r)
theorem le_rmin {f : Res T → M} {x : M} (h : ∀ r, x ≤ f r) : x ≤ rmin T f :=
  le_lmin f T.allRes_ne_nil fun r _ => h r
theorem exists_rmin_eq (f : Res T → M) : ∃ r, rmin T f = f r := by
  obtain ⟨r, -, h⟩ := exists_lmin_eq f T.allRes_ne_nil
  exact ⟨r, h⟩
theorem le_rmax (f : Res T → M) (r : Res T) {x : M} (hx : f r = x := by rfl) :
    x ≤ rmax T f :=
  le_lmax f (T.mem_allRes r) hx
theorem rmax_le {f : Res T → M} {x : M} (h : ∀ r, f r ≤ x) : rmax T f ≤ x :=
  lmax_le f T.allRes_ne_nil fun r _ => h r
theorem exists_rmax_eq (f : Res T → M) : ∃ r, rmax T f = f r := by
  obtain ⟨r, -, h⟩ := exists_lmax_eq f T.allRes_ne_nil
  exact ⟨r, h⟩
theorem rmin_mono {f g : Res T → M} (h : ∀ r, f r ≤ g r) : rmin T f ≤ rmin T g :=
  lmin_mono f T.allRes_ne_nil fun r _ => h r
theorem rmax_mono {f g : Res T → M} (h : ∀ r, f r ≤ g r) : rmax T f ≤ rmax T g :=
  lmax_mono f T.allRes_ne_nil fun r _ => h r
theorem rmin_congr {f g : Res T → M} (h : ∀ r, f r = g r) : rmin T f = rmin T g :=
  lmin_congr f fun r _ => h r
theorem rmax_congr {f g : Res T → M} (h : ∀ r, f r = g r) : rmax T f = rmax T g :=
  lmax_congr f fun r _ => h r

theorem le_cmax (p : Path T) (f : Path T → M) {q : Path T} (hq : q ∈ IM.cls T ag G p) {x : M}
    (hx : f q = x := by rfl) : x ≤ cmax IM ag G T p f :=
  le_lmax f hq hx
theorem self_le_cmax (p : Path T) (f : Path T → M) {x : M} (hx : f p = x := by rfl) :
    x ≤ cmax IM ag G T p f :=
  le_cmax IM ag G p f (IM.self_mem T ag G p) hx
theorem cmax_le {p : Path T} {f : Path T → M} {x : M} (h : ∀ q ∈ IM.cls T ag G p, f q ≤ x) :
    cmax IM ag G T p f ≤ x :=
  lmax_le f (IM.cls_ne_nil T ag G p) h
theorem exists_cmax_eq (p : Path T) (f : Path T → M) :
    ∃ q ∈ IM.cls T ag G p, cmax IM ag G T p f = f q :=
  exists_lmax_eq f (IM.cls_ne_nil T ag G p)
theorem cmax_mono {p : Path T} {f g : Path T → M} (h : ∀ q ∈ IM.cls T ag G p, f q ≤ g q) :
    cmax IM ag G T p f ≤ cmax IM ag G T p g :=
  lmax_mono f (IM.cls_ne_nil T ag G p) h
theorem cmax_congr {p : Path T} {f g : Path T → M} (h : ∀ q ∈ IM.cls T ag G p, f q = g q) :
    cmax IM ag G T p f = cmax IM ag G T p g :=
  lmax_congr f h

end minmax_lemmas

end minmax

/-- the label and action of a decision step (`none` for other steps) -/
def Step.actAt : {t : GTree S O K} → Step t → Option (Σ y : S.Y, S.Act y)
  | _, .dec (y := y) a => some ⟨y, a⟩
  | _, .amb _ => none
  | _, .chn _ => none

theorem Step.label_of_actAt {t : GTree S O K} (s : Step t) {y : S.Y} {a : S.Act y}
    (h : s.actAt = some ⟨y, a⟩) : t.label? = some y := by
  cases s with
  | dec a' =>
    simp only [Step.actAt, Option.some.injEq, Sigma.mk.injEq] at h
    rw [GTree.label?, h.1]
  | amb _ => simp [Step.actAt] at h
  | chn _ => simp [Step.actAt] at h

theorem Step.label_of_actAt_none {t : GTree S O K} (s : Step t) (h : s.actAt = none) :
    t.label? = none := by
  cases s <;> simp_all [Step.actAt, GTree.label?]

section values
variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable [DecidableEq I] (IM : InfoModel I S O K) (ag : OwnerMap S I) (G : Group I) (ε : Event O)
  [DecidablePred ε] (T : GTree S O K)

/-! ### Variant 1: guaranteed likelihood -/

/-- `γ(t)`: the smallest likelihood the group can guarantee at the root of `t`, where
"guarantee" means: in the best case over scenarios (no information sets are involved, so
this only depends on the subtree) -/
def gammaT (t : GTree S O K) : K :=
  pmin fun σ => pmin fun τ => rmin t fun r => like ag G ε σ τ t r

/-- `γ(p)`: the guaranteed likelihood at position `p` -/
def gamma (p : Path T) : K := gammaT ag G ε p.subtree

/-- `Δγ(t, s)`: caused increase in guaranteed likelihood by the step `s` from the root of `t` -/
def dgammaT (t : GTree S O K) (s : Step t) : K := gammaT ag G ε s.target - gammaT ag G ε t

/-- `Δγ(p, s)`: caused increase in guaranteed likelihood -/
def dgamma (p : Path T) (s : Step p.subtree) : K := dgammaT ag G ε p.subtree s

theorem gamma_snoc (p : Path T) (s : Step p.subtree) :
    gamma ag G ε T (p.snoc s) = gammaT ag G ε s.target := by
  unfold gamma; rw [Path.subtree_snoc]

theorem dgamma_eq (p : Path T) (s : Step p.subtree) :
    dgamma ag G ε T p s = gamma ag G ε T (p.snoc s) - gamma ag G ε T p := by
  rw [gamma_snoc]; rfl

/-! ### Variant 2: minimax likelihood -/

/-- `λ(p, σ)`: the worst-case likelihood of `σ`, over scenarios and over the positions the
group cannot distinguish from `p` -/
def lam (p : Path T) (σ : Profile S) : K :=
  pmax fun τ => rmax T fun r => cmax IM ag G T p fun q => likeAt ag G ε σ τ T r q

/-- `μ(p)`: the minimax likelihood -/
def mu (p : Path T) : K := pmin fun σ => lam IM ag G ε T p σ

/-- the minimax likelihood at `p` when committing to action `a` in information set `y` -/
def muActDec (p : Path T) (y : S.Y) (a : S.Act y) : K :=
  pmin fun σ => lam IM ag G ε T p (Function.update σ y a)

/-- the minimax likelihood when committing to the action of step `s` at `p`
(equal to `μ(p)` for non-decision steps) -/
def muAct (p : Path T) (s : Step p.subtree) : K :=
  match s.actAt with
  | some ⟨y, a⟩ => muActDec IM ag G ε T p y a
  | none => mu IM ag G ε T p

/-- `Δμ(p, s)`: caused increase in minimax likelihood (corrected version, see the plan) -/
def dmu (p : Path T) (s : Step p.subtree) : K := muAct IM ag G ε T p s - mu IM ag G ε T p

/-! ### Variants 3 and 4: risk and negligence -/

/-- the risk taken by committing to action `a` in information set `y` at `p` -/
def rhoDec (p : Path T) (y : S.Y) (a : S.Act y) : K :=
  pmax fun τ => rmax T fun r => cmax IM ag G T p fun q =>
    (pmin fun σ => likeAt ag G ε (Function.update σ y a) τ T r q) -
      (pmin fun σ => likeAt ag G ε σ τ T r q)

/-- `ρ(p, s)`: the risk taken by choosing `s` at `p`, i.e. the largest shortfall (over all
scenarios and true nodes) of the best likelihood achievable when committed to `s` relative
to the best achievable likelihood (`0` for non-decision steps) -/
def rho (p : Path T) (s : Step p.subtree) : K :=
  match s.actAt with
  | some ⟨y, a⟩ => rhoDec IM ag G ε T p y a
  | none => 0

/-- the minimal risk at `p` -/
def rhoMin (p : Path T) : K := lmin (rho IM ag G ε T p) (Step.all p.subtree)

/-- `Δρ(p, s)`: negligence, the excess risk over the minimal risk -/
def drho (p : Path T) (s : Step p.subtree) : K := rho IM ag G ε T p s - rhoMin IM ag G ε T p

/-- `Δℓ(p)`: the group's maximal influence, i.e. the largest range of likelihoods spanned by
its strategies in some scenario -/
def influence (p : Path T) : K :=
  pmax fun τ => rmax T fun r => cmax IM ag G T p fun q =>
    (pmax fun σ => likeAt ag G ε σ τ T r q) - (pmin fun σ => likeAt ag G ε σ τ T r q)

/-! ### Nonnegativity -/

variable {T}

theorem mu_le_muActDec (p : Path T) (y : S.Y) (a : S.Act y) :
    mu IM ag G ε T p ≤ muActDec IM ag G ε T p y a :=
  le_pmin fun σ => pmin_le _ _

theorem mu_le_muAct (p : Path T) (s : Step p.subtree) : mu IM ag G ε T p ≤ muAct IM ag G ε T p s := by
  unfold muAct
  split
  · exact mu_le_muActDec IM ag G ε _ _ _
  · exact le_rfl

theorem dmu_nonneg (p : Path T) (s : Step p.subtree) : 0 ≤ dmu IM ag G ε T p s :=
  sub_nonneg.2 (mu_le_muAct IM ag G ε p s)

theorem rhoDec_nonneg (p : Path T) (y : S.Y) (a : S.Act y) : 0 ≤ rhoDec IM ag G ε T p y a :=
  calc (0 : K)
      ≤ (pmin fun σ => likeAt ag G ε (Function.update σ y a) S.defaultProfile T (Res.default T) p) -
          (pmin fun σ => likeAt ag G ε σ S.defaultProfile T (Res.default T) p) :=
        sub_nonneg.2 (le_pmin fun σ => pmin_le _ _)
    _ ≤ cmax IM ag G T p fun q =>
          (pmin fun σ => likeAt ag G ε (Function.update σ y a) S.defaultProfile T (Res.default T) q) -
            (pmin fun σ => likeAt ag G ε σ S.defaultProfile T (Res.default T) q) :=
        self_le_cmax IM ag G p _
    _ ≤ rmax T fun r => cmax IM ag G T p fun q =>
          (pmin fun σ => likeAt ag G ε (Function.update σ y a) S.defaultProfile T r q) -
            (pmin fun σ => likeAt ag G ε σ S.defaultProfile T r q) :=
        le_rmax _ _
    _ ≤ rhoDec IM ag G ε T p y a := le_pmax _ _

theorem rho_nonneg (p : Path T) (s : Step p.subtree) : 0 ≤ rho IM ag G ε T p s := by
  unfold rho
  split
  · exact rhoDec_nonneg IM ag G ε _ _ _
  · exact le_rfl

theorem rhoMin_le (p : Path T) (s : Step p.subtree) : rhoMin IM ag G ε T p ≤ rho IM ag G ε T p s :=
  lmin_le _ (Step.mem_all s)

theorem drho_nonneg (p : Path T) (s : Step p.subtree) : 0 ≤ drho IM ag G ε T p s :=
  sub_nonneg.2 (rhoMin_le IM ag G ε p s)

theorem rhoMin_nonneg (p : Path T) : 0 ≤ rhoMin IM ag G ε T p := by
  unfold rhoMin
  rcases eq_or_ne (Step.all p.subtree) [] with h | h
  · rw [h]; rfl
  · exact lmin_nonneg _ h fun s _ => rho_nonneg IM ag G ε p s

theorem influence_nonneg (p : Path T) : 0 ≤ influence IM ag G ε T p :=
  calc (0 : K)
      ≤ (pmax fun σ => likeAt ag G ε σ S.defaultProfile T (Res.default T) p) -
          (pmin fun σ => likeAt ag G ε σ S.defaultProfile T (Res.default T) p) :=
        sub_nonneg.2 (pmin_le_pmax _)
    _ ≤ cmax IM ag G T p fun q =>
          (pmax fun σ => likeAt ag G ε σ S.defaultProfile T (Res.default T) q) -
            (pmin fun σ => likeAt ag G ε σ S.defaultProfile T (Res.default T) q) :=
        self_le_cmax IM ag G p _
    _ ≤ rmax T fun r => cmax IM ag G T p fun q =>
          (pmax fun σ => likeAt ag G ε σ S.defaultProfile T r q) -
            (pmin fun σ => likeAt ag G ε σ S.defaultProfile T r q) :=
        le_rmax _ _
    _ ≤ influence IM ag G ε T p := le_pmax _ _

/-! ### Bounds under well-formedness -/

variable (hT : T.WF)
include hT

omit hT in
theorem gammaT_nonneg {t : GTree S O K} (ht : t.WF) : 0 ≤ gammaT ag G ε t :=
  le_pmin fun σ => le_pmin fun τ => le_rmin fun r => like_nonneg ag G ε σ τ t ht r

omit hT in
theorem gammaT_le_one {t : GTree S O K} (ht : t.WF) : gammaT ag G ε t ≤ 1 := by
  obtain ⟨σ, h1⟩ :=
    exists_pmin_eq (fun σ => pmin fun τ => rmin t fun r => like ag G ε σ τ t r)
  obtain ⟨τ, h2⟩ := exists_pmin_eq (fun τ => rmin t fun r => like ag G ε σ τ t r)
  obtain ⟨r, h3⟩ := exists_rmin_eq (fun r => like ag G ε σ τ t r)
  unfold gammaT
  rw [h1, h2, h3]
  exact like_le_one ag G ε σ τ t ht r

theorem gamma_nonneg (p : Path T) : 0 ≤ gamma ag G ε T p :=
  gammaT_nonneg ag G ε (hT.subtree p)

theorem gamma_le_one (p : Path T) : gamma ag G ε T p ≤ 1 :=
  gammaT_le_one ag G ε (hT.subtree p)

theorem lam_nonneg (p : Path T) (σ : Profile S) : 0 ≤ lam IM ag G ε T p σ :=
  calc (0 : K) ≤ likeAt ag G ε σ S.defaultProfile T (Res.default T) p :=
        likeAt_nonneg ag G ε σ _ hT _ p
    _ ≤ cmax IM ag G T p fun q => likeAt ag G ε σ S.defaultProfile T (Res.default T) q :=
        self_le_cmax IM ag G p _
    _ ≤ rmax T fun r => cmax IM ag G T p fun q => likeAt ag G ε σ S.defaultProfile T r q :=
        le_rmax _ _
    _ ≤ lam IM ag G ε T p σ := le_pmax _ _

theorem lam_le_one (p : Path T) (σ : Profile S) : lam IM ag G ε T p σ ≤ 1 :=
  pmax_le fun τ => rmax_le fun r => cmax_le IM ag G fun q _ => likeAt_le_one ag G ε σ τ hT r q

theorem mu_nonneg (p : Path T) : 0 ≤ mu IM ag G ε T p :=
  le_pmin fun σ => lam_nonneg IM ag G ε hT p σ

theorem mu_le_one (p : Path T) : mu IM ag G ε T p ≤ 1 :=
  (pmin_le _ S.defaultProfile).trans (lam_le_one IM ag G ε hT p _)

theorem muActDec_le_one (p : Path T) (y : S.Y) (a : S.Act y) : muActDec IM ag G ε T p y a ≤ 1 :=
  (pmin_le _ S.defaultProfile).trans (lam_le_one IM ag G ε hT p _)

theorem muAct_le_one (p : Path T) (s : Step p.subtree) : muAct IM ag G ε T p s ≤ 1 := by
  unfold muAct
  split
  · exact muActDec_le_one IM ag G ε hT _ _ _
  · exact mu_le_one IM ag G ε hT p

theorem dmu_le_one (p : Path T) (s : Step p.subtree) : dmu IM ag G ε T p s ≤ 1 :=
  (sub_le_self _ (mu_nonneg IM ag G ε hT p)).trans (muAct_le_one IM ag G ε hT p s)

theorem rhoDec_le_one (p : Path T) (y : S.Y) (a : S.Act y) : rhoDec IM ag G ε T p y a ≤ 1 := by
  refine pmax_le fun τ => rmax_le fun r => cmax_le IM ag G fun q _ => ?_
  refine (sub_le_self _ ?_).trans ?_
  · exact le_pmin fun σ => likeAt_nonneg ag G ε σ τ hT r q
  · exact (pmin_le _ S.defaultProfile).trans (likeAt_le_one ag G ε _ τ hT r q)

theorem rho_le_one (p : Path T) (s : Step p.subtree) : rho IM ag G ε T p s ≤ 1 := by
  unfold rho
  split
  · exact rhoDec_le_one IM ag G ε hT _ _ _
  · norm_num

theorem drho_le_one (p : Path T) (s : Step p.subtree) : drho IM ag G ε T p s ≤ 1 :=
  (sub_le_self _ (rhoMin_nonneg IM ag G ε p)).trans (rho_le_one IM ag G ε hT p s)

theorem influence_le_one (p : Path T) : influence IM ag G ε T p ≤ 1 := by
  refine pmax_le fun τ => rmax_le fun r => cmax_le IM ag G fun q _ => ?_
  refine (sub_le_self _ ?_).trans ?_
  · exact le_pmin fun σ => likeAt_nonneg ag G ε σ τ hT r q
  · exact pmax_le fun σ => likeAt_le_one ag G ε σ τ hT r q

end values

end Responsibility
