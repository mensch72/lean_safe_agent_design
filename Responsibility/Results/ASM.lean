import Responsibility.Results.IND_odrsuw_t

/-!
# (ASM) agent splitting monotonicity

(IGC) replaces a member `i'` of the group `G` by another member `i ∈ G` in all its information
sets and asks for equality.  (ASM) asks only for one direction: splitting a member into two
members of the group never lowers the group's backward or forward responsibility;
equivalently, merging two members (replacing `i'` by `i`) never raises it.

**Results.**
* `RF.ASM_of_IGC`: (IGC) ⇒ (ASM).
* `RF.atomClosure_ASM`: for every `R` with (OwnOnly) the atom closure has (ASM), for *all*
  merges of two members, with or without new nesting.  Proof: under the merged assignment
  every nested pair of labels with one agent before still has one agent, so every union of
  atoms after the merge is one before (`atomSets_merge_subset`; the group's labels do not
  change), and for each candidate set `M` the fictitious group owning `M` is the same before
  and after, so (OwnOnly) identifies the two terms.  The maximum over the smaller family is at
  most the maximum over the larger one.  With `atomClosure_IGCminus` (equality when the merge
  creates no new nesting) this is the uniform form of (IGC) that the atom closure has.
* `odrsuw_t_ASM`, and the combination `odrsuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom`.
* Strictness.  For merges that create a new nesting the inequality can be strict, so the
  equality of (IGC⁻) admits no extension to such merges that `odrsuw_t` satisfies:
  - the hand-over tree `V` of `no_GSM_NSR`, `j` merged into `i`: the pair's value at `o1`
    ("`i` handed over, `j` chose safely") drops from `1` to `0` (`odrsuw_t_V_before`,
    `odrsuw_t_V_after`, `odrsuw_t_V_strict`);
  - the same after a sure-thing ambiguity node between `i`'s and `j`'s nodes (`Vpad`):
    `1` to `0` (`odrsuw_t_Vpad_strict`);
  - the same with a sure-thing decision node of an outsider `k` between `i`'s and `j`'s nodes
    (`Examples.ASM.T`): `1` to `0` (`odrsuw_t_outsider_strict`).  So readings of "new nesting"
    that count only direct nesting, or only nesting without an outsider's node in between, do
    not rescue the equality either.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace RF

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K)

/-- (ASM) agent splitting monotonicity: splitting a member into two members of the group never
lowers the group's backward or forward responsibility; stated as: replacing the member `i'` by
the member `i` (merging) never raises it -/
def ASM : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ag : OwnerMap S I) (T : GTree S O K), T.WF →
    ∀ (ε : Event O) [DecidablePred ε] (G : Group I) (i i' : I), i ∈ G → i' ∈ G → ∀ p : Path T,
      R.Rb S (fun y => if ag y = i' then i else ag y) T ε G p ≤ R.Rb S ag T ε G p ∧
        R.Rf S (fun y => if ag y = i' then i else ag y) T ε G p ≤ R.Rf S ag T ε G p

/-- (IGC) implies (ASM) -/
theorem ASM_of_IGC (h : R.IGC) : R.ASM :=
  fun S ag T hT ε _ G i i' hi hi' p =>
    ⟨(h S ag T hT ε G i i' hi hi' p).1.le, (h S ag T hT ε G i i' hi hi' p).2.le⟩

/-- after a merge of two members of the group every union of atoms is one before the merge -/
theorem atomSets_merge_subset {I O : Type} [DecidableEq I] {S : Sig} (ag : OwnerMap S I)
    (T : GTree S O K) {G : Group I} {i i' : I} (hi : i ∈ G) (hi' : i' ∈ G) :
    atomSets (fun y => if ag y = i' then i else ag y) T G ⊆ atomSets ag T G := by
  intro M hM
  rw [mem_atomSets] at hM ⊢
  refine ⟨?_, fun pr hpr h => hM.2 pr hpr (by simp only [h])⟩
  rw [labelsOf_congr (own_iff_merge ag G hi hi')]
  exact hM.1

/-- the atom closure has (ASM) for every merge, with or without new nesting -/
theorem atomClosure_ASM (hO : R.OwnOnly) : R.atomClosure.ASM := by
  intro I O _ S ag T _ ε _ G i i' hi hi' p
  have e : ∀ M,
      R.Rb S (agFict (fun y => if ag y = i' then i else ag y) M) T ε {none} p =
          R.Rb S (agFict ag M) T ε {none} p ∧
        R.Rf S (agFict (fun y => if ag y = i' then i else ag y) M) T ε {none} p =
          R.Rf S (agFict ag M) T ε {none} p := fun M =>
    hO S _ (agFict ag M) T ε {none} {none} (fun y => by rw [agFict_mem_iff, agFict_mem_iff]) p
  have hs := atomSets_merge_subset ag T hi hi'
  exact ⟨R.atomClosure_Rb_le _ T ε fun M hM =>
      (e M).1.le.trans (R.le_atomClosure_Rb ag T ε (hs hM) p),
    R.atomClosure_Rf_le _ T ε fun M hM =>
      (e M).2.le.trans (R.le_atomClosure_Rf ag T ε (hs hM) p)⟩

end RF

theorem odrsuw_t_ASM {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (odrsuw_t K).ASM := RF.atomClosure_ASM _ odrsuw_ownOnly

-- `odrsuw_t_chain_GSM_IGCminus_ASM_IND_NSRdom`: stated over every ordered field in `Results/ClaimsK.lean`

/-! ### Strictness for merges with new nesting -/

namespace GSMlimit

open Examples RF.ShootIAT

/-- before the merge the pair is charged `1` at `o1` (as forced by the chain and (GSM),
`shooter_one`) -/
theorem odrsuw_t_V_before : (odrsuw_t ℚ).Rb S'' ag'' V ε' Finset.univ o1 = 1 := by decide +kernel

/-- after `j` is merged into `i` the pair is one agent owning one atom, and variant 6 clears
its safe strategy: `0` -/
theorem odrsuw_t_V_after : (odrsuw_t ℚ).Rb S'' agM V ε' Finset.univ o1 = 0 := by decide +kernel

/-- the merge on which `one_node_two_safe` rests strictly lowers `odrsuw_t` -/
theorem odrsuw_t_V_strict : (odrsuw_t ℚ).Rb S'' agM V ε' Finset.univ o1 < (odrsuw_t ℚ).Rb S'' ag'' V ε' Finset.univ o1 := by
  rw [odrsuw_t_V_before, odrsuw_t_V_after]; norm_num

/-- "`i` handed over, (sure-thing node), `j` chose safely" in `Vpad` -/
def o1pad : Path Vpad := .cons (.dec none) (.cons (.amb 0) (.cons (.dec 0) .here))

theorem odrsuw_t_Vpad_before : (odrsuw_t ℚ).Rb S'' ag'' Vpad ε' Finset.univ o1pad = 1 := by decide +kernel
theorem odrsuw_t_Vpad_after : (odrsuw_t ℚ).Rb S'' agM Vpad ε' Finset.univ o1pad = 0 := by decide +kernel

/-- strict also after a sure-thing ambiguity node is inserted -/
theorem odrsuw_t_Vpad_strict :
    (odrsuw_t ℚ).Rb S'' agM Vpad ε' Finset.univ o1pad < (odrsuw_t ℚ).Rb S'' ag'' Vpad ε' Finset.univ o1pad := by
  rw [odrsuw_t_Vpad_before, odrsuw_t_Vpad_after]; norm_num

end GSMlimit

namespace Examples.ASM

/-- three labels with two actions each: `0` belongs to `i`, `1` to `j`, `2` to the outsider
`k` -/
abbrev Sg : Sig := { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 3 := id

/-- `j` replaced by `i` -/
def agM : Sg.Y → Fin 3 := fun y => if ag y = 1 then 0 else ag y

/-- the group `{i, j}` -/
def G : Finset (Fin 3) := {0, 1}

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- `j`'s node: `0` safe, `1` harmful -/
def J : GTree Sg Bool K := .decision 1 ![.outcome false, .outcome true]

/-- the outsider's sure-thing node: both actions lead to `j`'s node -/
def Kk : GTree Sg Bool K := .decision 2 ![J, J]

/-- `i` hands over (`0`, via `k` to `j`) or stops (`1`, safe) -/
def T : GTree Sg Bool K := .decision 0 ![Kk, .outcome false]

/-- "`i` handed over, `k` passed on, `j` chose safely" -/
def q : (Path (K := K)) (T (K := K)) := .cons (.dec 0) (.cons (.dec 0) (.cons (.dec 0) .here))

theorem wfT : (T (K := ℚ)).WF := by decide +kernel

/-- the merge creates a new nesting (so (IGC⁻) does not apply) -/
theorem T_newNesting : (T (K := ℚ)).newNesting ag agM = true := by decide +kernel

theorem odrsuw_t_before : (odrsuw_t ℚ).Rb Sg ag T ε G q = 1 := by decide +kernel
theorem odrsuw_t_after : (odrsuw_t ℚ).Rb Sg agM T ε G q = 0 := by decide +kernel

end Examples.ASM

open Examples.ASM in
/-- strict also with an outsider's node between `i`'s and `j`'s nodes -/
theorem odrsuw_t_outsider_strict : (odrsuw_t ℚ).Rb Sg agM T ε G q < (odrsuw_t ℚ).Rb Sg ag T ε G q := by
  rw [odrsuw_t_before, odrsuw_t_after]; norm_num

end Responsibility
