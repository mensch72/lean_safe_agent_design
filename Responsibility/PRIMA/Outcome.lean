import Responsibility.Axioms.NRVSum
import Responsibility.Results.Lemmas

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Outcome axioms of Hiller, Israel and Heitzig (PRIMA 2022, Section 5)

New axioms on responsibility functions (backward responsibility at outcomes):

* (CC) complete control (`RF.CC`): a singleton group `{i}` bears no backward responsibility at
  a harmless outcome whose path consists of decision nodes of `i` only (`H(w) ⊆ V_i`);
* (NIRV) no individual responsibility voids (`RF.NIRV`): in a tree without ambiguity and chance
  nodes whose event is not certain, every outcome in the event has an agent `i` with
  `R_b({i}) > 0`.

The paper's (NUR) is literally our `RF.NUR` (every group has a strategy all of whose outcomes
carry zero backward responsibility; strategies are uniform, as our profiles), so no new name is
needed.  The paper's (NRV) asks for *some* group `G ⊆ I`, possibly empty, with `R(G, w) > 0`; ours
(`RF.NRV`) asks for a nonempty one.  The printed form is `RF.NRV_HIH`; `RF.NRV_HIH_of_NRV`, and
the converse when the empty group gets `0` (`RF.NRV_of_NRV_HIH`).

Relations:
* (CC) is the special case of (NSR) only under complete information: (NSR) implies the form
  `RF.CCci` of (CC) restricted to trees in which `i`'s labels occur at most once
  (`RF.CCci_of_NSR`), and (CC) implies (CCci) (`RF.CCci_of_CC`); (NSR) does not imply (CC)
  (`not_NSR_imp_CC` in `PRIMA/Composite.lean`: `odquwv` has (NSR), not (CC)).
* (NIRV) ⇒ (NRV) (`RF.NRV_of_NIRV`); (NIRV) does not imply (NRV1) (`not_NIRV_imp_NRV1`: the
  constant `1/2`), and (NRV1) does not imply (NIRV) (`not_NRV1_imp_NIRV`: `1` exactly for groups
  containing all agents).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable (R : RF K)

/-- (CC) complete control -/
def CC : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (i : I) (q : Path T), q.subtree.isOutcome = true →
      ¬ q.inEvent ε → (∀ x ∈ q.prefixes, x.1.subtree.isGdec ag {i} = true) →
      R.Rb S ag T ε {i} q = 0

/-- (CC) restricted to trees in which every label of `i` occurs at most once -/
def CCci : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (i : I), (∀ y, ag y = i → T.countLabel y ≤ 1) →
    ∀ q : Path T, q.subtree.isOutcome = true →
      ¬ q.inEvent ε → (∀ x ∈ q.prefixes, x.1.subtree.isGdec ag {i} = true) →
      R.Rb S ag T ε {i} q = 0

/-- (NIRV) no individual responsibility voids -/
def NIRV : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true → T.certain ε = false →
    ∀ q : Path T, q.inEvent ε → ∃ i : I, 0 < R.Rb S ag T ε {i} q

/-- (NRV) as printed by Hiller, Israel and Heitzig: some group, possibly empty -/
def NRV_HIH : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε], T.noUncertainty = true → T.certain ε = false →
    ∀ q : Path T, q.inEvent ε → ∃ G : Group I, 0 < R.Rb S ag T ε G q

theorem CCci_of_CC (h : R.CC) : R.CCci :=
  fun S ag T hT ε _ i _ q hq hne hp => h S ag T hT ε i q hq hne hp

theorem NRV_of_NIRV (h : R.NIRV) : R.NRV := by
  intro I O _ S ag T hT ε _ hnu hc q hq
  obtain ⟨i, hi⟩ := h S ag T hT ε hnu hc q hq
  exact ⟨{i}, Finset.singleton_nonempty i, hi⟩

theorem NRV_HIH_of_NRV (h : R.NRV) : R.NRV_HIH := by
  intro I O _ S ag T hT ε _ hnu hc q hq
  obtain ⟨G, -, hG⟩ := h S ag T hT ε hnu hc q hq
  exact ⟨G, hG⟩

/-- the two forms agree when the empty group bears no responsibility -/
theorem NRV_of_NRV_HIH (h : R.NRV_HIH)
    (h0 : ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
      ∀ (ε : Event O) [DecidablePred ε] (q : Path T), R.Rb S ag T ε ∅ q = 0) : R.NRV := by
  intro I O _ S ag T hT ε _ hnu hc q hq
  obtain ⟨G, hG⟩ := h S ag T hT ε hnu hc q hq
  refine ⟨G, Finset.nonempty_iff_ne_empty.2 fun e => ?_, hG⟩
  subst e
  rw [h0 S ag T hT ε q] at hG
  exact lt_irrefl _ hG

end RF

namespace PRIMA

/-! ### (NSR) gives (CC) under complete information -/

section cc
variable {I : Type} [DecidableEq I] {S : Sig} {O : Type} (ag : OwnerMap S I) (G : Group I)

theorem Path.follows_update_of_countLabel (σ : Profile S) (y : S.Y) (a : S.Act y) :
    ∀ {t : GTree S O K}, t.countLabel y = 0 → ∀ q : Path t,
      q.follows ag G (Function.update σ y a) = q.follows ag G σ
  | _, _, .here => rfl
  | .decision y' child, h, .cons (.dec b) q => by
      rw [countLabel_eq_zero_iff, positionsWithLabel_decision_eq_nil] at h
      obtain ⟨hne, hchild⟩ := h
      show ((!decide (ag y' ∈ G) || decide (b = Function.update σ y a y')) &&
        q.follows ag G (Function.update σ y a)) = ((!decide (ag y' ∈ G) || decide (b = σ y')) &&
        q.follows ag G σ)
      rw [Function.update_of_ne hne]
      exact congrArg (fun z => ((!decide (ag y' ∈ G) || decide (b = σ y')) && z))
        (Path.follows_update_of_countLabel σ y a (countLabel_eq_zero_iff.2 (hchild b)) q)
  | .ambiguity ι child, h, .cons (.amb i) q => by
      refine Path.follows_update_of_countLabel σ y a ?_ q
      rw [countLabel_eq_zero_iff] at h ⊢
      simp only [positionsWithLabel, List.flatMap_eq_nil_iff] at h
      exact List.map_eq_nil_iff.1 (h i (Ix.mem_elems _ i))
  | .chance ι p child, h, .cons (.chn i) q => by
      refine Path.follows_update_of_countLabel σ y a ?_ q
      rw [countLabel_eq_zero_iff] at h ⊢
      simp only [positionsWithLabel, List.flatMap_eq_nil_iff] at h
      exact List.map_eq_nil_iff.1 (h i (Ix.mem_elems _ i))

/-- the profile playing the actions along a path -/
def Path.prof (c₀ : Profile S) : {t : GTree S O K} → Path t → Profile S
  | _, .here => c₀
  | .decision y _, .cons (.dec a) q => Function.update (Path.prof c₀ q) y a
  | .ambiguity _ _, .cons (.amb _) q => Path.prof c₀ q
  | .chance _ _ _, .cons (.chn _) q => Path.prof c₀ q

/-- a path follows its own profile (well-formed trees) -/
theorem Path.follows_prof (c₀ : Profile S) :
    ∀ {t : GTree S O K}, t.WF → ∀ q : Path t, q.follows ag G (Path.prof c₀ q) = true
  | _, _, .here => rfl
  | .decision y child, ht, .cons (.dec a) q => by
      show ((!decide (ag y ∈ G) || decide (a = Function.update (Path.prof c₀ q) y a y)) &&
        q.follows ag G (Function.update (Path.prof c₀ q) y a)) = true
      have e : q.follows ag G (Function.update (Path.prof c₀ q) y a) = true :=
        (Path.follows_update_of_countLabel ag G _ y a (ht.countLabel_child a) q).trans
          (Path.follows_prof c₀ (ht.decision a) q)
      rw [Function.update_self]
      simp only [decide_true, Bool.or_true, Bool.true_and]
      exact e
  | .ambiguity _ _, ht, .cons (.amb i) q => Path.follows_prof c₀ (ht.ambiguity i) q
  | .chance _ _ _, ht, .cons (.chn i) q => Path.follows_prof c₀ (ht.chance.2.2 i) q

/-- if every node on `q` is a decision node of the group, `q` is the only outcome path
following a profile that `q` follows -/
theorem Path.eq_of_follows_allG (σ : Profile S) :
    ∀ {t : GTree S O K} (q q' : Path t), (∀ x ∈ q.prefixes, x.1.subtree.isGdec ag G = true) →
      q.subtree.isOutcome = true → q'.subtree.isOutcome = true →
      q.follows ag G σ = true → q'.follows ag G σ = true → q' = q
  | .outcome _, .here, .here, _, _, _, _, _ => rfl
  | .decision _ _, .here, _, _, hq, _, _, _ => by simp [GTree.isOutcome] at hq
  | .ambiguity _ _, .here, _, _, hq, _, _, _ => by simp [GTree.isOutcome] at hq
  | .chance _ _ _, .here, _, _, hq, _, _, _ => by simp [GTree.isOutcome] at hq
  | .decision y child, .cons (.dec a) q, .here, _, _, hq', _, _ => by
      simp [GTree.isOutcome] at hq'
  | .decision y child, .cons (.dec a) q, .cons (.dec b) q', hp, hq, hq', hf, hf' => by
      have hy : ag y ∈ G := by
        have := hp ⟨.here, .dec a⟩ List.mem_cons_self
        simpa [GTree.isGdec] using this
      have h1 := (Bool.and_eq_true _ _).mp hf
      have h2 := (Bool.and_eq_true _ _).mp hf'
      have ha : a = σ y := by simpa [hy] using h1.1
      have hb : b = σ y := by simpa [hy] using h2.1
      obtain rfl : b = a := hb.trans ha.symm
      have ih := Path.eq_of_follows_allG σ q q'
        (fun x hx => hp ⟨.cons (.dec b) x.1, x.2⟩
          (List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩))) hq hq' h1.2 h2.2
      rw [ih]
  | .ambiguity _ _, .cons (.amb i) q, _, hp, _, _, _, _ => by
      have := hp ⟨.here, .amb i⟩ List.mem_cons_self
      simp [GTree.isGdec] at this
  | .chance _ _ _, .cons (.chn i) q, _, hp, _, _, _, _ => by
      have := hp ⟨.here, .chn i⟩ List.mem_cons_self
      simp [GTree.isGdec] at this

end cc

end PRIMA

open PRIMA in
/-- **(NSR) gives (CC) under complete information** -/
theorem RF.CCci_of_NSR (R : RF K) (h : R.NSR) : R.CCci := by
  intro I O _ S ag T hT ε _ i hci q hq hne hp
  refine h S ag T hT ε {i} (fun y hy => hci y (Finset.mem_singleton.1 hy))
    (Path.prof S.defaultProfile q) (fun q' hq' hf' hev => hne ?_) q hq
    (Path.follows_prof ag {i} _ hT q)
  rwa [← Path.eq_of_follows_allG ag {i} _ q q' hp hq hq' (Path.follows_prof ag {i} _ hT q) hf']

namespace PRIMA

/-! ### (NIRV) versus (NRV1) -/

namespace PRIMAex

/-- the constant `1/2` -/
def RFhalf (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K where
  Rb _ _ _ _ _ _ _ := 1 / 2
  Rf _ _ _ _ _ _ _ := 0

/-- `1` for groups containing all agents of the signature, else `0` -/
def RFgrand (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K where
  Rb S ag _ _ _ G _ := if sigAgents S ag ⊆ G then 1 else 0
  Rf _ _ _ _ _ _ _ := 0

namespace One
/-- one agent, one decision: action `1` causes the event -/
abbrev Sg : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }
def T (K : Type) : GTree Sg (Fin 2) K := .decision 0 ![.outcome 0, .outcome 1]
def ε (o : Fin 2) : Prop := o = 1
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1))
def q (K : Type) : Path (T K) := .cons (.dec 1) .here
end One

namespace Two
/-- two agents deciding in turn; the event needs both -/
abbrev Sg : Sig := { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }
def ag : Sg.Y → Fin 2 := id
def T (K : Type) : GTree Sg (Fin 3) K :=
  .decision 0 ![.outcome 0, .decision 1 ![.outcome 1, .outcome 2]]
def ε (o : Fin 3) : Prop := o = 2
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 2))
def q (K : Type) : Path (T K) := .cons (.dec 1) (.cons (.dec 1) .here)
end Two

end PRIMAex

open PRIMAex in
theorem RFhalf_NIRV : (RFhalf K).NIRV := by
  intro I O _ S ag T _ ε _ hnu hc q hq
  suffices hi : Nonempty I by
    obtain ⟨i⟩ := hi
    exact ⟨i, by show (0 : K) < 1 / 2; norm_num⟩
  cases T with
  | decision y _ => exact ⟨ag y⟩
  | outcome o =>
    obtain ⟨o', ho, he⟩ := hq
    cases q with
    | here =>
      simp only [Path.outcome?, Path.subtree_here, Option.some.injEq] at ho
      subst ho
      simp [GTree.certain, he] at hc
    | cons s _ => cases s
  | ambiguity _ _ => simp [GTree.noUncertainty] at hnu
  | chance _ _ _ => simp [GTree.noUncertainty] at hnu

open PRIMAex in
theorem RFhalf_not_NRV1 : ¬ (RFhalf K).NRV1 := by
  intro h
  have := h One.Sg (fun _ => ()) (One.T K) rfl One.ε rfl rfl (One.q K)
    ⟨1, rfl, rfl⟩
  change (1 : K) ≤ 1 / 2 at this
  norm_num at this

theorem not_NIRV_imp_NRV1 : ¬ ∀ R : RF K, R.NIRV → R.NRV1 :=
  fun h => RFhalf_not_NRV1 (h _ RFhalf_NIRV)

open PRIMAex in
theorem RFgrand_NRV1 : (RFgrand K).NRV1 := fun S ag T _ ε _ _ _ q _ => by
  show (1 : K) ≤ if sigAgents S ag ⊆ sigAgents S ag then 1 else 0
  rw [if_pos (Finset.Subset.refl _)]

open PRIMAex in
theorem RFgrand_not_NIRV : ¬ (RFgrand K).NIRV := by
  intro h
  obtain ⟨i, hi⟩ := h Two.Sg Two.ag (Two.T K) rfl Two.ε rfl rfl (Two.q K)
    ⟨2, rfl, rfl⟩
  change (0 : K) < if sigAgents Two.Sg Two.ag ⊆ {i} then 1 else 0 at hi
  have hall : ∀ j : Fin 2, ¬ sigAgents Two.Sg Two.ag ⊆ {j} := by decide
  have := hall i
  rw [if_neg this] at hi
  exact lt_irrefl _ hi

theorem not_NRV1_imp_NIRV : ¬ ∀ R : RF K, R.NRV1 → R.NIRV :=
  fun h => RFgrand_not_NIRV (h _ RFgrand_NRV1)

end PRIMA

end Responsibility
