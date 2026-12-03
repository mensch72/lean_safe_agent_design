import Responsibility.Results.Separation
import Responsibility.Results.Closure

/-!
# Weakened (NSR): clearing only the least risky safe plans

`no_GSM_NSR` (`Results/GSMlimit.lean`) shows that the load-and-shoot chain, (GSM) and (NSR)
are inconsistent: in the hand-over tree `V` (`i` stops, or hands over to `j`, who chooses
safely or badly) the chain charges `{i}` with `1` at "go, safe", (GSM) passes this to the
pair, and (NSR) clears the pair because "go, then safe" is a safe joint plan.  "Go" is safe
only together with `j`'s later choice, whereas "stop" is safe by itself.  Three weakenings
of (NSR) keep its quantifiers and strengthen only the hypothesis on the plan `σ`:

* (a) `RF.NSRrob`: `σ` is safe for `G`, and each member's own part is safe by itself
  (`RobSafe`); `RF.NSRrob'` asks this only of members who own a decision node (`RobSafe'`);
* (b) `RF.NSRdom`: `σ` is safe for `G`, and no nonempty subgroup could have lowered the least
  attainable probability of harm at one of its decisions on the path, whatever happens
  outside it (`DomSafe`, `DomAt`);
* (c) `RF.NSRmin`: `σ` is safe for `G`, and each nonempty subgroup's part of `σ` minimises its
  worst-case probability of harm (`MinSafe`).

Relations (hypotheses on `σ`): (a) ⇒ (a′) ⇒ (b) at every outcome that `σ` allows, and
(a′) ⇒ (c); so `NSR → NSRdom → NSRrob' → NSRrob` and `NSR → NSRmin → NSRrob'`.  The
hypotheses of (b) and (c) are incomparable (`Ex3`, `Ex4`).

Variant 7 has (b) (`odrsuw_g_NSRdom`, through the generic `RF.closure_NSRdom`: the closure of a
function that vanishes under the subgroup's own domination condition), hence (a) and (a′);
with the chain and (GSM) this is `odrsuw_g_chain_GSM_NSRdom`, a repair of `no_GSM_NSR`.  It fails
(c) (`odrsuw_g_not_NSRmin`).  In `V` the plan "go, then safe" meets none of the three hypotheses.

Full (IGC) undoes the repair: merging `j` into `i` turns the pair into a single agent owning
both nodes, for whom "go, then safe" is safe by itself, so (a′), (b) and (c) all clear it,
while the chain, (GSM) and (IGC) charge it `1` (`no_chain_GSM_IGC_NSRrob'`,
`no_chain_GSM_IGC_NSRdom`, `no_chain_GSM_IGC_NSRmin`).  (The plain (a) does not apply there:
the absorbed agent `j` still belongs to the group but owns no node, and an agent without
decisions has no safe part.)

Prototype evidence (`prototype/nsr_weak.py`, 600 random trees): variants 6, 6h and the interior
6^o pass (a), (b), (c); variant 7 passes (a), (b) and fails (c); variant 8 fails all three, already
for a single agent who hands over to itself (its label closure treats the later node as an
outsider's).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ### The hypotheses on the plan -/

section hyp
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- `σ` is safe for `G`: no outcome allowed by `σ` (for the members of `G`) lies in the event -/
def SafeFor (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (σ : Profile S) : Prop :=
  ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → ¬ q.inEvent ε

/-- hypothesis of (a): `σ` is safe for `G`, and each member's part of `σ` is safe by itself -/
def RobSafe (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (σ : Profile S) : Prop :=
  SafeFor ag T ε G σ ∧ ∀ i ∈ G, SafeFor ag T ε {i} σ

/-- hypothesis of (a′): as (a), but only for the members who own a decision node of `T` -/
def RobSafe' (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (σ : Profile S) : Prop :=
  SafeFor ag T ε G σ ∧ ∀ i ∈ G, (∃ (x : Path T) (y : S.Y), x.subtree.label? = some y ∧ ag y = i) →
    SafeFor ag T ε {i} σ

/-- the domination condition of `H` along `q`: at every node of `H` on the path to `q`, for
every behaviour `τ` of the others and every resolution `r`, committing to `σ`'s action does
not raise the least probability of harm that `H` can attain -/
def DomAt (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (H : Group I)
    (σ : Profile S) (q : Path T) : Prop :=
  ∀ x ∈ q.prefixes, ∀ y, x.1.subtree.label? = some y → ag y ∈ H → ∀ (τ : Profile S) (r : Res T),
    (pmin fun σ' => likeAt ag H ε (Function.update σ' y (σ y)) τ T r x.1) =
      pmin fun σ' => likeAt ag H ε σ' τ T r x.1

/-- hypothesis of (b) at the outcome `q`: `σ` is safe for `G` and every nonempty subgroup
satisfies the domination condition along `q` -/
def DomSafe (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (σ : Profile S) (q : Path T) : Prop :=
  SafeFor ag T ε G σ ∧ ∀ H ⊆ G, H.Nonempty → DomAt ag T ε H σ q

/-- the worst-case probability of harm at the root when `H` plays `σ` -/
def worstLike (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (H : Group I)
    (σ : Profile S) : K :=
  pmax fun τ => rmax T fun r => like ag H ε σ τ T r

/-- hypothesis of (c): `σ` is safe for `G` and every nonempty subgroup's part of `σ` minimises
its worst-case probability of harm -/
def MinSafe (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (σ : Profile S) : Prop :=
  SafeFor ag T ε G σ ∧ ∀ H ⊆ G, H.Nonempty → ∀ σ', worstLike ag T ε H σ ≤ worstLike ag T ε H σ'

end hyp

/-! ### The axioms -/

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- (NSRrob), version (a) of the weakened (NSR): no responsibility, under complete
information, for a plan that is safe for the group and whose part of each member is safe by
itself -/
def NSRrob : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), (∀ y, ag y ∈ G → T.countLabel y ≤ 1) →
    ∀ σ : Profile S, RobSafe ag T ε G σ →
      ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → R.Rb S ag T ε G q = 0

/-- (NSRrob′): as (NSRrob), ignoring members who own no decision node -/
def NSRrob' : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), (∀ y, ag y ∈ G → T.countLabel y ≤ 1) →
    ∀ σ : Profile S, RobSafe' ag T ε G σ →
      ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → R.Rb S ag T ε G q = 0

/-- (NSRdom), version (b): no responsibility, under complete information, at an outcome of a
safe plan along which no nonempty subgroup could have lowered the least attainable
probability of harm at one of its decisions, whatever happens outside it -/
def NSRdom : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), (∀ y, ag y ∈ G → T.countLabel y ≤ 1) →
    ∀ (σ : Profile S) (q : Path T), q.subtree.isOutcome = true → q.follows ag G σ = true →
      DomSafe ag T ε G σ q → R.Rb S ag T ε G q = 0

/-- (NSRmin), version (c): no responsibility, under complete information, for a safe plan
whose part of every nonempty subgroup minimises that subgroup's worst-case probability of
harm -/
def NSRmin : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), (∀ y, ag y ∈ G → T.countLabel y ≤ 1) →
    ∀ σ : Profile S, MinSafe ag T ε G σ →
      ∀ q : Path T, q.subtree.isOutcome = true → q.follows ag G σ = true → R.Rb S ag T ε G q = 0

/-- the subgroup's own domination condition clears it (variant 6 has this property, and it
makes the subgroup closure satisfy (NSRdom)) -/
def DomZero : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I), (∀ y, ag y ∈ G → T.countLabel y ≤ 1) →
    ∀ (σ : Profile S) (q : Path T), q.subtree.isOutcome = true → q.follows ag G σ = true →
      DomAt ag T ε G σ q → R.Rb S ag T ε G q = 0

end RF

/-! ### Relations between the hypotheses -/

section rel
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- following a plan is antitone in the group -/
theorem Path.follows_anti (ag : OwnerMap S I) {G H : Group I} (hHG : H ⊆ G) (σ : Profile S) :
    ∀ {t : GTree S O K} (q : Path t), q.follows ag G σ = true → q.follows ag H σ = true
  | _, .here, _ => rfl
  | .decision y _, .cons (.dec a) q, h => by
      have h' := (Bool.and_eq_true _ _).mp h
      refine (Bool.and_eq_true _ _).mpr ⟨?_, Path.follows_anti ag hHG σ q h'.2⟩
      have h1 := h'.1
      by_cases hy : ag y ∈ H
      · have hyG : ag y ∈ G := hHG hy
        simp [hyG] at h1
        simp [h1]
      · simp [hy]
  | .ambiguity _ _, .cons (.amb _) q, h => Path.follows_anti ag hHG σ q h
  | .chance _ _ _, .cons (.chn _) q, h => Path.follows_anti ag hHG σ q h

variable {ag : OwnerMap S I} {T : GTree S O K} {ε : Event O} [DecidablePred ε] {σ : Profile S}

theorem SafeFor.mono {G H : Group I} (hHG : H ⊆ G) (h : SafeFor ag T ε H σ) :
    SafeFor ag T ε G σ :=
  fun q hq hf => h q hq (Path.follows_anti ag hHG σ q hf)

theorem RobSafe'.of_robSafe {G : Group I} (h : RobSafe ag T ε G σ) : RobSafe' ag T ε G σ :=
  ⟨h.1, fun i hi _ => h.2 i hi⟩

/-- (a′) implies the domination condition: a subgroup owning a node is safe by itself, so both
least attainable probabilities vanish -/
theorem DomSafe.of_robSafe' (hT : T.WF) {G : Group I} (h : RobSafe' ag T ε G σ) (q : Path T)
    (hq : q.follows ag G σ = true) : DomSafe ag T ε G σ q := by
  refine ⟨h.1, fun H hH _ x hx y hlab hyH τ r => ?_⟩
  have hsH : SafeFor ag T ε H σ :=
    (h.2 (ag y) (hH hyH) ⟨x.1, y, hlab, rfl⟩).mono (Finset.singleton_subset_iff.mpr hyH)
  have hfx : x.1.follows ag H σ = true :=
    Path.follows_anti ag hH σ _ (Path.follows_of_mem_prefixes ag G σ q hq x hx)
  have h0 : likeAt ag H ε σ τ T r x.1 = 0 := likeAt_eq_zero_of_safe ag H ε σ τ hsH x.1 hfx r
  have hA : (pmin fun σ' => likeAt ag H ε (Function.update σ' y (σ y)) τ T r x.1) = 0 := by
    refine le_antisymm ?_ (le_pmin fun σ' => likeAt_nonneg ag H ε _ τ hT r x.1)
    refine (pmin_le _ σ).trans ?_
    rw [Function.update_eq_self, h0]
  have hB : (pmin fun σ' => likeAt ag H ε σ' τ T r x.1) = 0 :=
    le_antisymm ((pmin_le _ σ).trans h0.le) (le_pmin fun σ' => likeAt_nonneg ag H ε σ' τ hT r x.1)
  rw [hA, hB]

/-- the likelihood does not depend on the group's choices at labels that do not occur -/
theorem like_congr_occ (H : Group I) {σ σ' : Profile S} (τ : Profile S) :
    ∀ (t : GTree S O K), (∀ (x : Path t) (y : S.Y), x.subtree.label? = some y → ag y ∈ H →
      σ y = σ' y) → ∀ r : Res t, like ag H ε σ τ t r = like ag H ε σ' τ t r
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => by
      have hc : ∀ a, like ag H ε σ τ (child a) (r a) = like ag H ε σ' τ (child a) (r a) :=
        fun a => like_congr_occ H τ (child a) (fun x y' hx hy => h (.cons (.dec a) x) y' hx hy) (r a)
      by_cases hy : ag y ∈ H
      · simp only [like]
        rw [if_pos hy, if_pos hy, h .here y rfl hy]
        exact hc _
      · simp only [like]
        rw [if_neg hy, if_neg hy]
        exact hc _
  | .ambiguity _ child, h, (i, r) => by
      simp only [like]
      exact like_congr_occ H τ (child i) (fun x y' hx hy => h (.cons (.amb i) x) y' hx hy) (r i)
  | .chance _ _ child, h, r => by
      simp only [like]
      congr 1
      exact List.map_congr_left fun i _ => by
        rw [like_congr_occ H τ (child i) (fun x y' hx hy => h (.cons (.chn i) x) y' hx hy) (r i)]

/-- (a′) implies (c): a subgroup owning a node is safe by itself (worst case `0`); a subgroup
owning none cannot influence the likelihood -/
theorem MinSafe.of_robSafe' (hT : T.WF) {G : Group I} (h : RobSafe' ag T ε G σ) :
    MinSafe ag T ε G σ := by
  refine ⟨h.1, fun H hH _ σ' => ?_⟩
  by_cases hown : ∃ (x : Path T) (y : S.Y), x.subtree.label? = some y ∧ ag y ∈ H
  · obtain ⟨x, y, hx, hy⟩ := hown
    have hsH : SafeFor ag T ε H σ :=
      (h.2 (ag y) (hH hy) ⟨x, y, hx, rfl⟩).mono (Finset.singleton_subset_iff.mpr hy)
    have h0 : worstLike ag T ε H σ = 0 :=
      le_antisymm (pmax_le fun τ => rmax_le fun r =>
          (like_eq_zero_of_safe ag H ε σ τ T r hsH).le)
        ((like_nonneg ag H ε σ S.defaultProfile T hT (Res.default T)).trans
          ((le_rmax _ (Res.default T)).trans (le_pmax (fun τ => rmax T fun r =>
            like ag H ε σ τ T r) S.defaultProfile)))
    rw [h0]
    exact (like_nonneg ag H ε σ' S.defaultProfile T hT (Res.default T)).trans
      ((le_rmax _ (Res.default T)).trans (le_pmax (fun τ => rmax T fun r =>
        like ag H ε σ' τ T r) S.defaultProfile))
  · refine le_of_eq (pmax_congr fun τ => rmax_congr fun r => like_congr_occ H τ T ?_ r)
    exact fun x y hx hy => absurd ⟨x, y, hx, hy⟩ hown

end rel

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

theorem NSRrob'_NSRrob (h : R.NSRrob') : R.NSRrob :=
  fun S ag T hT ε _ G hci σ hσ => h S ag T hT ε G hci σ (RobSafe'.of_robSafe hσ)

theorem NSR_NSRdom (h : R.NSR) : R.NSRdom :=
  fun S ag T hT ε _ G hci σ q hq hf hσ => h S ag T hT ε G hci σ hσ.1 q hq hf

theorem NSR_NSRmin (h : R.NSR) : R.NSRmin :=
  fun S ag T hT ε _ G hci σ hσ => h S ag T hT ε G hci σ hσ.1

theorem NSRdom_NSRrob' (h : R.NSRdom) : R.NSRrob' :=
  fun S ag T hT ε _ G hci σ hσ q hq hf =>
    h S ag T hT ε G hci σ q hq hf (DomSafe.of_robSafe' hT hσ q hf)

theorem NSRmin_NSRrob' (h : R.NSRmin) : R.NSRrob' :=
  fun S ag T hT ε _ G hci σ hσ => h S ag T hT ε G hci σ (MinSafe.of_robSafe' hT hσ)

theorem NSR_NSRrob' (h : R.NSR) : R.NSRrob' := R.NSRdom_NSRrob' (R.NSR_NSRdom h)
theorem NSRdom_NSRrob (h : R.NSRdom) : R.NSRrob := R.NSRrob'_NSRrob (R.NSRdom_NSRrob' h)
theorem NSRmin_NSRrob (h : R.NSRmin) : R.NSRrob := R.NSRrob'_NSRrob (R.NSRmin_NSRrob' h)
theorem NSR_NSRrob (h : R.NSR) : R.NSRrob := R.NSRrob'_NSRrob (R.NSR_NSRrob' h)

theorem DomZero_NSRdom (h : R.DomZero) : R.NSRdom := by
  intro I O _ S ag T hT ε _ G hci σ q hq hf hσ
  rcases G.eq_empty_or_nonempty with rfl | hne
  · exact h S ag T hT ε ∅ hci σ q hq hf fun _ _ _ _ hy => by simp at hy
  · exact h S ag T hT ε G hci σ q hq hf (hσ.2 G subset_rfl hne)

/-- the subgroup closure of a function with `DomZero` satisfies (NSRdom): every subgroup
meets its own domination condition, so every subgroup has value `0` -/
theorem closure_NSRdom (h : R.DomZero) : R.closure.NSRdom := by
  intro I O _ S ag T hT ε _ G hci σ q hq hf hσ
  have hz : ∀ H ⊆ G, R.Rb S ag T ε H q = 0 := by
    intro H hH
    have hfH := Path.follows_anti ag hH σ q hf
    rcases H.eq_empty_or_nonempty with rfl | hne
    · exact h S ag T hT ε ∅ (fun y hy => by simp at hy) σ q hq hfH fun _ _ _ _ hy => by simp at hy
    · exact h S ag T hT ε H (fun y hy => hci y (hH hy)) σ q hq hfH (hσ.2 H hH hne)
  exact le_antisymm (R.closure_Rb_le ag T ε fun H hH => (hz H hH).le)
    ((hz ∅ (Finset.empty_subset G)).symm.le.trans (R.le_closure_Rb ag T ε (Finset.empty_subset G) q))

end RF

/-! ### Variants 6 and 7 -/

section v6
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I) (G : Group I)
  (ε : Event O) [DecidablePred ε] {T : GTree S O K}

/-- under complete information, variant 6 vanishes at an outcome of `σ` along which the group
meets its domination condition: each per-scenario risk term is exactly the difference that
the condition says is zero -/
theorem Rb_odrsuw_eq_zero_of_dom (σ : Profile S) (hci : ∀ y, ag y ∈ G → T.countLabel y ≤ 1)
    (q : Path T) (hq : q.follows ag G σ = true) (hd : DomAt ag T ε G σ q) :
    Rb_odrsuw ownerInfo ag G ε T q = 0 := by
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => pathSum_nonpos ag G _ fun x hx hG => ?_)
    (Rb_odrsuw_nonneg ownerInfo ag G ε q)
  have hU : UniqM (fun y => ag y ∈ G) T := UniqM.of_countLabel hci
  have hdec := Step.isDec_of_isGdec hG x.2
  obtain ⟨⟨y, a⟩, hs⟩ : ∃ ya, x.2.actAt = some ya := by
    cases hact : x.2.actAt with
    | none => rw [(Step.actAt_eq_none_iff x.2).1 hact] at hdec; cases hdec
    | some ya => exact ⟨ya, rfl⟩
  have hlab : x.1.subtree.label? = some y := Step.label_of_actAt x.2 hs
  have hyG : ag y ∈ G := by
    obtain ⟨y', _, hpy, hy'⟩ := (GTree.isGdec_eq_true_iff ag G _).mp hG
    rw [hpy] at hlab
    simp only [GTree.label?, Option.some.injEq] at hlab
    exact hlab ▸ hy'
  have ha : a = σ y := Path.follows_prefix ag G σ q hq x hx hG y a hs
  rw [riskZ_odrsuw_eq_dec ownerInfo ag G ε τ r x.1 x.2 hs]
  unfold riskZ_odrsuw_Dec
  refine lmax_le' _ le_rfl fun p' hp' => ?_
  have hp'lab := (ownerInfo_mem_cls ag G hlab p').1 (List.mem_filter.1 hp').1
  have hpp : p' = x.1 := hU y hyG p' x.1 hp'lab hlab
  subst hpp
  rw [ha, hd x hx y hlab hyG τ r, sub_self]

end v6

theorem odrsuw_DomZero : (odrsuw (ownerInfos K)).DomZero := by
  intro I O _ S ag T _ ε _ G hci σ q _ hf hd
  exact Rb_odrsuw_eq_zero_of_dom ag G ε σ hci q hf hd

theorem odrsuw_NSRdom : (odrsuw (ownerInfos K)).NSRdom := (odrsuw (ownerInfos K)).NSR_NSRdom odrsuw_NSR

/-- variant 7 satisfies (b) -/
theorem odrsuw_g_NSRdom : (odrsuw_g (ownerInfos K)).NSRdom := (odrsuw (ownerInfos K)).closure_NSRdom odrsuw_DomZero

/-- variant 7 satisfies (a′) -/
theorem odrsuw_g_NSRrob' : (odrsuw_g (ownerInfos K)).NSRrob' := (odrsuw_g (ownerInfos K)).NSRdom_NSRrob' odrsuw_g_NSRdom

/-- variant 7 satisfies (a) -/
theorem odrsuw_g_NSRrob : (odrsuw_g (ownerInfos K)).NSRrob := (odrsuw_g (ownerInfos K)).NSRdom_NSRrob odrsuw_g_NSRdom

/-- (b) repairs `no_GSM_NSR`: variant 7 has the chain, (GSM) and (NSRdom) (and fails (NSR),
`odrsuw_g_not_NSR`) -/
theorem odrsuw_g_chain_GSM_NSRdom :
    (odrsuw_g (ownerInfos ℚ)).Chain ∧ (odrsuw_g (ownerInfos ℚ)).GSM ∧ (odrsuw_g (ownerInfos ℚ)).NSRdom :=
  ⟨odrsuw_g_chain, odrsuw_g_GSM (ownerInfos ℚ), odrsuw_g_NSRdom⟩

/-! ### The hand-over tree: "go, then safe" meets none of the hypotheses -/

namespace NSRweak

open Examples RF.ShootIAT GSMlimit

/-- `j` chooses badly (the other labels canonically) -/
def τbad : Profile S'' := fun z => match z with
  | none => (1 : Fin 2)
  | some none => (none : Option (Fin 1))
  | some (some x) => x.elim0

/-- the plan "stop" -/
def σstop : Profile S'' := fun z => match z with
  | none => (0 : Fin 2)
  | some none => (some 0 : Option (Fin 1))
  | some (some x) => x.elim0

/-- (a′), hence (a), fails: `i`'s part "go" is not safe by itself -/
theorem σV_not_robSafe' : ¬ RobSafe' ag'' (V (K := ℚ)) ε' Finset.univ σV := fun h =>
  h.2 false (Finset.mem_univ _) ⟨Path.here, some none, rfl, rfl⟩ o2 rfl (by decide +kernel)
    ⟨true, rfl, rfl⟩

theorem σV_not_robSafe : ¬ RobSafe ag'' (V (K := ℚ)) ε' Finset.univ σV := fun h =>
  σV_not_robSafe' (RobSafe'.of_robSafe h)

/-- (b) fails at "go, safe": if `j` chooses badly, committing `i` to "go" raises the least
probability of harm `{i}` can attain from `0` to `1` -/
theorem σV_not_domSafe : ¬ DomSafe ag'' (V (K := ℚ)) ε' Finset.univ σV o1 := by
  intro h
  have := h.2 {false} (Finset.subset_univ _) ⟨false, Finset.mem_singleton_self _⟩
    ⟨Path.here, .dec none⟩ List.mem_cons_self (some none) rfl (Finset.mem_singleton_self _)
    τbad (Res.default (V (K := ℚ)))
  have h1 : (pmin fun σ' => likeAt ag'' {false} ε' (Function.update σ' (some none) (σV (some none)))
      τbad (V (K := ℚ)) (Res.default (V (K := ℚ))) Path.here) = 1 := by decide +kernel
  have h0 : (pmin fun σ' => likeAt ag'' {false} ε' σ' τbad (V (K := ℚ)) (Res.default (V (K := ℚ))) Path.here) = 0 := by
    decide +kernel
  rw [h1, h0] at this
  norm_num at this

/-- (c) fails: `{i}`'s worst case is `1` under "go" and `0` under "stop" -/
theorem σV_not_minSafe : ¬ MinSafe ag'' (V (K := ℚ)) ε' Finset.univ σV := by
  intro h
  have := h.2 {false} (Finset.subset_univ _) ⟨false, Finset.mem_singleton_self _⟩ σstop
  have h1 : worstLike ag'' (V (K := ℚ)) ε' {false} σV = 1 := by decide +kernel
  have h0 : worstLike ag'' (V (K := ℚ)) ε' {false} σstop = 0 := by decide +kernel
  rw [h1, h0] at this
  norm_num at this

/-! ### Full (IGC) brings (NSR) back -/

/-- the agents after merging `j` into `i` (as (IGC) produces them) -/
def agM : S''.Y → Bool := fun y => if ag'' y = true then false else ag'' y

/-- after the merge, "go, then safe" is safe for the only member owning nodes -/
theorem σV_robSafe'_merged {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    RobSafe' agM (V (K := K)) ε' Finset.univ σV := by
  refine ⟨?_, fun i _ ⟨x, y, _, hy⟩ => ?_⟩
  · unfold SafeFor
    exact Path.forall_of_all (of_decide_eq_true rfl)
  · cases i
    · unfold SafeFor
      exact Path.forall_of_all (of_decide_eq_true rfl)
    · exfalso
      cases h : ag'' y <;> simp [agM, h] at hy

end NSRweak

open Examples RF.ShootIAT GSMlimit NSRweak in
/-- the chain, (GSM) and full (IGC) are inconsistent with (a′): merging `j` into `i` in the
hand-over tree keeps the pair's value `≥ 1` at "go, safe", but makes "go, then safe" a plan
that the single remaining decision maker's part makes safe by itself -/
theorem no_chain_GSM_IGC_NSRrob' (R : RF K) (hC : R.Chain) (hG : R.GSM) (hIGC : R.IGC)
    (hN : R.NSRrob') : False := by
  obtain ⟨hO, hRel, hI, hCFR, hA, hL, hIOAci⟩ := hC
  have e4 := shooter_one R hO hRel hI hCFR hA hL hIOAci
  -- (GSM)
  have e5 : 1 ≤ R.Rb S'' ag'' V ε' Finset.univ o1 :=
    e4.symm.le.trans (hG S'' ag'' V wfV ε' {false} Finset.univ (Finset.subset_univ _) o1).1
  -- (IGC): `j` is replaced by `i`
  have e6 : 1 ≤ R.Rb S'' agM V ε' Finset.univ o1 := by
    have := (hIGC S'' ag'' V wfV ε' Finset.univ false true (Finset.mem_univ _)
      (Finset.mem_univ _) o1).1
    rw [show agM = fun y => if ag'' y = true then false else ag'' y from rfl, this]
    exact e5
  -- (a′): the merged agent's plan is safe by itself
  have e7 : R.Rb S'' agM V ε' Finset.univ o1 = 0 :=
    hN S'' agM V wfV ε' Finset.univ (fun y _ => complete y (Finset.mem_univ _)) σV
      σV_robSafe'_merged o1 rfl rfl
  rw [e7] at e6
  norm_num at e6

/-- the chain, (GSM) and full (IGC) are inconsistent with (b) -/
theorem no_chain_GSM_IGC_NSRdom (R : RF K) (hC : R.Chain) (hG : R.GSM) (hIGC : R.IGC)
    (hN : R.NSRdom) : False :=
  no_chain_GSM_IGC_NSRrob' R hC hG hIGC (R.NSRdom_NSRrob' hN)

/-- the chain, (GSM) and full (IGC) are inconsistent with (c) -/
theorem no_chain_GSM_IGC_NSRmin (R : RF K) (hC : R.Chain) (hG : R.GSM) (hIGC : R.IGC)
    (hN : R.NSRmin) : False :=
  no_chain_GSM_IGC_NSRrob' R hC hG hIGC (R.NSRmin_NSRrob' hN)

/-- variant 8 has the chain, (GSM) and (IGC), so it fails (a′), (b) and (c) -/
theorem odrsuw_i_not_NSRrob' : ¬ (odrsuw_i ℚ).NSRrob' := no_chain_GSM_IGC_NSRrob' (odrsuw_i ℚ) odrsuw_i_chain odrsuw_i_GSM odrsuw_i_IGC
theorem odrsuw_i_not_NSRdom : ¬ (odrsuw_i ℚ).NSRdom := fun h => odrsuw_i_not_NSRrob' ((odrsuw_i ℚ).NSRdom_NSRrob' h)
theorem odrsuw_i_not_NSRmin : ¬ (odrsuw_i ℚ).NSRmin := fun h => odrsuw_i_not_NSRrob' ((odrsuw_i ℚ).NSRmin_NSRrob' h)

/-! ### Variant 7 fails (c); the hypotheses of (b) and (c) are incomparable -/

namespace NSRweak

/- `i` (label and agent `0`) chooses `A` (`0`, to `j`'s node, label `1`) or `B` (`1`, to the
outsider `k`'s node, label `2`); `j` and `k` each choose safe (`0`) or harmful (`1`) -/
namespace Ex3

abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }
def ag : Sg.Y → Fin 3 := id
def T : GTree Sg Bool ℚ :=
  .decision 0 ![.decision 1 ![.outcome false, .outcome true], .decision 2 ![.outcome false, .outcome true]]
def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))
/-- the group `{i, j}` -/
def G : Finset (Fin 3) := {0, 1}
/-- the plan `(A, safe)` -/
def σ : Profile Sg := fun _ => 0
/-- "A, safe" -/
def q : Path T := .cons (.dec 0) (.cons (.dec 0) .here)

theorem wf : T.WF := by decide
theorem complete : ∀ y, ag y ∈ G → T.countLabel y ≤ 1 := by decide
theorem follows : q.follows ag G σ = true := by decide +kernel

/-- every nonempty subgroup's part of `(A, safe)` minimises its worst case: `{i}` `1` against
`1`, `{j}` `1` against `1` (`i` may choose `B` and `k` harm), the pair `0` -/
theorem minSafe : MinSafe ag T ε G σ := by
  refine ⟨?_, fun H hH hne σ' => ?_⟩
  · unfold SafeFor
    exact Path.forall_of_all (by decide +kernel)
  · have key : ∀ H ∈ G.powerset, H.Nonempty → ∀ σ' ∈ Sg.allProfiles,
        worstLike ag T ε H σ ≤ worstLike ag T ε H σ' := by decide +kernel
    exact key H (Finset.mem_powerset.2 hH) hne σ' (Sg.mem_allProfiles σ')

/-- variant 6 charges `{i}` with `1` at "A, safe" (if `j` harms and `k` does not, `B` would
have been safe) -/
theorem Rb_odrsuw_i : Rb_odrsuw ownerInfo ag {0} ε T q = 1 := by decide +kernel

theorem one_le_Rb_odrsuw_g : 1 ≤ Rb_odrsuw_g ownerInfo ag G ε T q :=
  Rb_odrsuw_i.symm.le.trans (Rb_odrsuw_le_Rb_odrsuw_g ownerInfo ag ε T (by decide : ({0} : Finset (Fin 3)) ⊆ G) q)

end Ex3

end NSRweak

open NSRweak in
/-- variant 7 fails (c) -/
theorem odrsuw_g_not_NSRmin : ¬ (odrsuw_g (ownerInfos ℚ)).NSRmin := by
  intro h
  have hz : Rb_odrsuw_g ownerInfo Ex3.ag Ex3.G Ex3.ε Ex3.T Ex3.q = 0 :=
    h Ex3.Sg Ex3.ag Ex3.T Ex3.wf Ex3.ε Ex3.G Ex3.complete Ex3.σ Ex3.minSafe Ex3.q rfl Ex3.follows
  have h1 := Ex3.one_le_Rb_odrsuw_g
  rw [hz] at h1
  norm_num at h1

namespace NSRweak

open Ex3 in
/-- the hypothesis of (c) does not imply that of (b): in `Ex3`, `(A, safe)` meets (c) but not
(b) (otherwise variant 7, which has (b), would clear the pair) -/
theorem Ex3.not_domSafe : ¬ DomSafe ag T ε G σ q := fun hd => by
  have hz : Rb_odrsuw_g ownerInfo ag G ε T q = 0 := odrsuw_g_NSRdom Sg ag T wf ε G complete σ q rfl follows hd
  have h1 := one_le_Rb_odrsuw_g
  rw [hz] at h1
  norm_num at h1

/- the outsider `k` (label `2`) chooses `L` (`0`, a safe outcome) or `R` (`1`, to `i`'s node,
label `0`); `i` chooses `A` (`0`, to `j`'s node, label `1`: safe or harmful) or `B` (`1`, safe) -/
namespace Ex4

abbrev Sg : Sig := Ex3.Sg
def ag : Sg.Y → Fin 3 := id
def T : GTree Sg Bool ℚ :=
  .decision 2 ![.outcome false, .decision 0 ![.decision 1 ![.outcome false, .outcome true], .outcome false]]
def G : Finset (Fin 3) := {0, 1}
/-- the plan `(A, safe)` -/
def σ : Profile Sg := fun _ => 0
/-- the plan `(B, safe)` -/
def σB : Profile Sg := ![1, 0, 0]
/-- "L": no decision of the group on the path -/
def q : Path T := .cons (.dec 0) .here

/-- `(A, safe)` meets (b) at "L" (vacuously: no node of the group lies on the path) -/
theorem domSafe : DomSafe ag T Ex3.ε G σ q := by
  refine ⟨?_, fun H hH _ x hx y hlab hyH => ?_⟩
  · unfold SafeFor
    exact Path.forall_of_all (by decide +kernel)
  · have key : ∀ x ∈ q.prefixes, ∀ y, x.1.subtree.label? = some y → ag y ∈ G → False := by
      decide +kernel
    exact (key x hx y hlab (hH hyH)).elim

/-- but not (c): `{i}`'s worst case is `1` under `A` (if `k` chooses `R` and `j` harm) and `0`
under `B` -/
theorem not_minSafe : ¬ MinSafe ag T Ex3.ε G σ := by
  intro h
  have := h.2 {0} (by decide) ⟨0, Finset.mem_singleton_self _⟩ σB
  have h1 : worstLike ag T Ex3.ε {0} σ = 1 := by decide +kernel
  have h0 : worstLike ag T Ex3.ε {0} σB = 0 := by decide +kernel
  rw [h1, h0] at this
  norm_num at this

end Ex4

end NSRweak

end Responsibility
