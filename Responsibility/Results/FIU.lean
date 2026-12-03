import Responsibility.Results.General

set_option linter.unusedSectionVars false

/-!
# (FIU): forward independence of unknowns

Under the paper's information model, the forward responsibility of variants 2, 3 and 4 at
a decision position depends only on its information set, so it is the same at positions the
agent cannot distinguish.  Variant 1 fails (FIU) (load and shoot).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- at a decision node with label `y`, every action of `y` is taken by some step -/
theorem GTree.exists_step_of_label {t : GTree S O K} {y : S.Y} (h : t.label? = some y)
    (a : S.Act y) : ∃ s : Step t, s.actAt = some ⟨y, a⟩ := by
  cases t with
  | decision y' child =>
    simp only [GTree.label?, Option.some.injEq] at h
    subst h
    exact ⟨.dec a, rfl⟩
  | outcome _ => simp [GTree.label?] at h
  | ambiguity _ _ => simp [GTree.label?] at h
  | chance _ _ _ => simp [GTree.label?] at h

section
variable (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε] {T : GTree S O K}

/-- the maximum over the steps at a decision position of a quantity that only depends on the
step's (label, action) pair -/
theorem stepMax_eq_lmax_act (Δ : (q : Path T) → Step q.subtree → K) (F : (y : S.Y) → S.Act y → K)
    (p : Path T) {y : S.Y} (hp : p.subtree.label? = some y)
    (hΔ : ∀ (s : Step p.subtree) (a : S.Act y), s.actAt = some ⟨y, a⟩ → Δ p s = F y a) :
    stepMax T Δ p = lmax (F y) (S.act y).elems := by
  obtain ⟨s₀, -⟩ := GTree.exists_step_of_label hp (S.act y).default
  unfold stepMax
  rw [lmax_eq_iff _ (List.ne_nil_of_mem (Step.mem_all s₀))]
  constructor
  · intro s _
    cases h : s.actAt with
    | none =>
      exfalso
      have := Step.label_of_actAt_none s h
      rw [hp] at this
      exact Option.some_ne_none y this
    | some ya =>
      obtain ⟨y', a⟩ := ya
      have hy : y' = y := by
        have h1 := Step.label_of_actAt s h
        rw [hp] at h1
        exact (Option.some.inj h1).symm
      subst hy
      rw [hΔ s a h]
      exact le_lmax _ (Ix.mem_elems _ a)
  · obtain ⟨a, -, ha⟩ := exists_lmax_eq (F y) (Ix.elems_ne_nil _)
    obtain ⟨s, hs⟩ := GTree.exists_step_of_label hp a
    exact ⟨s, Step.mem_all _, by rw [hΔ s a hs, ha]⟩

theorem Rf_quwods_eq_lmax (p : Path T) {y : S.Y} (hp : p.subtree.label? = some y) :
    Rf_quwods ownerInfo ag G ε T p =
      lmax (fun a => muActDec ownerInfo ag G ε T p y a - mu ownerInfo ag G ε T p)
        (S.act y).elems := by
  refine stepMax_eq_lmax_act _ (fun y a => muActDec ownerInfo ag G ε T p y a -
    mu ownerInfo ag G ε T p) p hp fun s a hs => ?_
  unfold dmu muAct
  rw [hs]

theorem Rf_odquwns_eq_lmax (p : Path T) {y : S.Y} (hp : p.subtree.label? = some y) :
    Rf_odquwns ownerInfo ag G ε T p =
      lmax (fun a => rhoDec ownerInfo ag G ε T p y a - rhoMin ownerInfo ag G ε T p)
        (S.act y).elems := by
  refine stepMax_eq_lmax_act _ (fun y a => rhoDec ownerInfo ag G ε T p y a -
    rhoMin ownerInfo ag G ε T p) p hp fun s a hs => ?_
  unfold drho rho
  rw [hs]

theorem rhoMin_eq_lmin (p : Path T) {y : S.Y} (hp : p.subtree.label? = some y) :
    rhoMin ownerInfo ag G ε T p = lmin (rhoDec ownerInfo ag G ε T p y) (S.act y).elems := by
  obtain ⟨s₀, -⟩ := GTree.exists_step_of_label hp (S.act y).default
  unfold rhoMin
  rw [lmin_eq_iff _ (List.ne_nil_of_mem (Step.mem_all s₀))]
  constructor
  · intro s _
    unfold rho
    cases h : s.actAt with
    | none =>
      exfalso
      have := Step.label_of_actAt_none s h
      rw [hp] at this
      exact Option.some_ne_none y this
    | some ya =>
      obtain ⟨y', a⟩ := ya
      have hy : y' = y := by
        have h1 := Step.label_of_actAt s h
        rw [hp] at h1
        exact (Option.some.inj h1).symm
      subst hy
      exact lmin_le _ (Ix.mem_elems _ a)
  · obtain ⟨a, -, ha⟩ := exists_lmin_eq (rhoDec ownerInfo ag G ε T p y) (Ix.elems_ne_nil _)
    obtain ⟨s, hs⟩ := GTree.exists_step_of_label hp a
    refine ⟨s, Step.mem_all _, ?_⟩
    unfold rho
    rw [hs, ha]

theorem Rf_quwods_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) : Rf_quwods ownerInfo ag G ε T p = Rf_quwods ownerInfo ag G ε T q := by
  rw [Rf_quwods_eq_lmax ag G ε p hp, Rf_quwods_eq_lmax ag G ε q hq]
  refine lmax_congr _ fun a _ => ?_
  rw [muActDec_ownerInfo_congr ag G ε hp hq, mu_ownerInfo_congr ag G ε hp hq]

theorem Rf_odquws_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) : Rf_odquws ownerInfo ag G ε T p = Rf_odquws ownerInfo ag G ε T q := by
  unfold Rf_odquws influence
  exact pmax_congr fun τ => rmax_congr fun r => cmax_ownerInfo_congr ag G hp hq _

theorem Rf_odquwns_ownerInfo_congr {p q : Path T} {y : S.Y} (hp : p.subtree.label? = some y)
    (hq : q.subtree.label? = some y) : Rf_odquwns ownerInfo ag G ε T p = Rf_odquwns ownerInfo ag G ε T q := by
  rw [Rf_odquwns_eq_lmax ag G ε p hp, Rf_odquwns_eq_lmax ag G ε q hq, rhoMin_eq_lmin ag G ε p hp,
    rhoMin_eq_lmin ag G ε q hq]
  have hρ : ∀ a, rhoDec ownerInfo ag G ε T p y a = rhoDec ownerInfo ag G ε T q y a :=
    fun a => rhoDec_ownerInfo_congr ag G ε hp hq y a
  rw [lmin_congr _ fun a _ => hρ a]
  exact lmax_congr _ fun a _ => by rw [hρ a]

end

theorem quwods_FIU : (quwods (ownerInfos K)).FIU := fun _ ag _ _ ε _ i _ _ _ hp hq _ =>
  Rf_quwods_ownerInfo_congr ag {i} ε hp hq
theorem odquws_FIU : (odquws (ownerInfos K)).FIU := fun _ ag _ _ ε _ i _ _ _ hp hq _ =>
  Rf_odquws_ownerInfo_congr ag {i} ε hp hq
theorem odquwns_FIU : (odquwns (ownerInfos K)).FIU := fun _ ag _ _ ε _ i _ _ _ hp hq _ =>
  Rf_odquwns_ownerInfo_congr ag {i} ε hp hq

/-- variant 1 fails (FIU): in load-and-shoot, `R_f^1` is `0` when the gun is not loaded and
`1` when it is -/
theorem lbods_not_FIU : ¬ (lbods ℚ).FIU := by
  intro h
  have := h Examples.Shoot.Sg Examples.Shoot.ag Examples.Shoot.T Examples.Shoot.wf
    Examples.Shoot.ε () 0 Examples.Shoot.v1 Examples.Shoot.v2 rfl rfl rfl
  have h1 : Rf_lbods Examples.Shoot.ag {()} Examples.Shoot.ε Examples.Shoot.T Examples.Shoot.v1 =
      Rf_lbods Examples.Shoot.ag {()} Examples.Shoot.ε Examples.Shoot.T Examples.Shoot.v2 := this
  rw [show ({()} : Finset Unit) = Examples.Shoot.G from rfl, Examples.Shoot.Rf_lbods_v1,
    Examples.Shoot.Rf_lbods_v2] at h1
  norm_num at h1

end Responsibility
