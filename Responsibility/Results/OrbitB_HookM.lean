import Responsibility.Results.OrbitB_K
import Responsibility.Examples.Hook
import Responsibility.Results.ClaimsHookQ
import Responsibility.Results.CastWeighted

/-!
# The hook tree with the board, presented in the form of (IND) (agent B, round 4; CLAIMS X8, X9)

On the presentations `M3 q`, `M4 q` of `Examples.Hook.TB q`, in which `k`'s node `k1` carries the
merged label of an (IND) step (inner node `{report, exploit}` resp. `{stay, exploit}`), variants
10 and 10h charge `k` with `1` at `v3` resp. `v4` (`hookM_k_v3_v4`, `q = 1/4`): the upper bound is
the block bound, the lower bound the derivation `deriv_pres` (the (IND) unmerger, the inner node
handed to a new agent, (GSM) back to `{k}`) and a kernel evaluation of variant 6 (6h).  Variant
6 gives `0` at `v3` of `M3` (`hookM_odrsuw_3`).  Kernel computations: build alone.
-/

namespace Responsibility


variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
namespace OrbitB

namespace HookB
open Examples.Hook

/-! ### The presentations with `k1` in the merged form of (IND) -/

/-- labels `0` (`i`), `1` (`j`), `2` (the inner node of `k1`, two actions), `3` (`k2`, three
actions) -/
abbrev S0 : Sig :=
  { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun y => .fin (y.val / 3 + 1) }
/-- the outer node of `k1` gets the label `none` -/
abbrev S1 : Sig := S0.addLabel (.opt (.fin 0))
/-- the merged node `k1` gets the label `none` of the merged signature -/
abbrev D : Sig := S1.addLabel (.sum (S0.act 2) (.fin 0))

def agU : S1.Y → Fin 3 := fun z => z.elim 2 ![0, 1, 2, 2]
def agM : D.Y → Fin 3 := fun z => z.elim (agU none) agU
/-- the inner node handed to a new agent `3` -/
def agU2 : S1.Y → Fin 4 := fun z => z.elim 2 ![0, 1, 3, 2]
def G2 : Finset (Fin 4) := {2, 3}
def Hk : Finset (Fin 4) := {2}

def φ : SigHom S1 D := S1.addLabelHom (.sum (S0.act 2) (.fin 0))

def K2u : GTree S1 (Fin 9) K := .decision (some 3) ![.outcome 6, .outcome 7, .outcome 8]

section pres
variable (inner : Fin 2 → GTree S1 (Fin 9) K) (other : Fin 1 → GTree S1 (Fin 9) K) (q : K)

def K1u : GTree S1 (Fin 9) K := .decision none fun a => Option.elim a (.decision (some 2) inner) other
def U : GTree S1 (Fin 9) K :=
  .decision (some 0) ![.outcome 1, .chance (.fin 1) ![1 - q, q]
    ![.outcome 2, .decision (some 1) ![K1u inner other, K2u]]]

def K1m : GTree D (Fin 9) K :=
  .decision none fun j => Sum.elim (fun c => (inner c).relabel φ) (fun i => (other i).relabel φ) j
def M : GTree D (Fin 9) K :=
  .decision (some (some 0)) ![.outcome 1, .chance (.fin 1) ![1 - q, q]
    ![.outcome 2, .decision (some (some 1)) ![K1m inner other, K2u.relabel φ]]]

/-- the (IND) merger of `k1` in context -/
def hInd : Ctx φ (Responsibility.IND (S := S0) 2 (.fin 0)) (U inner other q) (M inner other q) :=
  Ctx.decision (S := S1) (S' := D) (O := Fin 9) (φ := φ) (L := Responsibility.IND (S := S0) 2 (.fin 0))
    (some 0) fun (b : Fin 2) =>
    match b with
    | 0 => Ctx.outcome 1
    | 1 => Ctx.chance (.fin 1) ![1 - q, q] fun (i : Fin 2) =>
      match i with
      | 0 => Ctx.outcome 2
      | 1 => Ctx.decision (S := S1) (S' := D) (O := Fin 9) (φ := φ)
          (L := Responsibility.IND (S := S0) 2 (.fin 0)) (some 1) fun (b : Fin 2) =>
          match b with
          | 0 => Ctx.here (show Responsibility.IND (S := S0) 2 (.fin 0) (K1u inner other)
              (K1m inner other) from @IND.merge S0 (Fin 9) _ 2 (.fin 0) inner other)
          | 1 => Ctx.ofRelabel φ _ K2u

/-- the position below the first action of the inner node -/
def vM : Path (M inner other q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec (Sum.inl 0)) .here)))

end pres

/-- `v3`: the inner node is `{report, exploit}`, the outer node's other action is `stay` -/
def inner3 : Fin 2 → GTree S1 (Fin 9) K := ![.outcome 3, .outcome 5]
def other3 : Fin 1 → GTree S1 (Fin 9) K := fun _ => .outcome 4
/-- `v4`: the inner node is `{stay, exploit}`, the outer node's other action is `report` -/
def inner4 : Fin 2 → GTree S1 (Fin 9) K := ![.outcome 4, .outcome 5]
def other4 : Fin 1 → GTree S1 (Fin 9) K := fun _ => .outcome 3

abbrev M3 (q : ℚ) := M inner3 other3 q
abbrev M4 (q : ℚ) := M inner4 other4 q

section value
variable (inner : Fin 2 → GTree S1 (Fin 9) K) (other : Fin 1 → GTree S1 (Fin 9) K) (q : K)

theorem hm2 : ∀ y, agU y ∈ Gk ↔ agU2 y ∈ G2 := by decide

/-- the derivation: the (IND) unmerger of `k1`, the inner node handed to agent `3`, the group
shrunk back to `k` -/
theorem deriv_pres (wfU : (U inner other q).WF) (wfM : (M inner other q).WF)
    (c1 : (U inner other q).countLabel none = 1) (c2 : (U inner other q).countLabel (some 2) = 1)
    (c3 : (M inner other q).countLabel none = 1) (c4 : (M inner other q).countLabel (some none) = 0)
    (c5 : (M inner other q).countLabel (some (some 2)) = 0)
    (hq : (vM inner other q).subtree.isOutcome = true) :
    Deriv (Config.mk D agM (M inner other q) ε Gk (vM inner other q) false)
      (Config.mk S1 agU2 (U inner other q) ε Hk ((hInd inner other q).back IND.bk (vM inner other q))
        false) := by
  have s1 := OrbitStep.eq' (EqStep.ind S0 2 (.fin 0) agU (U inner other q) (M inner other q) wfU wfM
    (hInd inner other q) ε Gk rfl c1 c2 c3 c4 c5 (vM inner other q) hq)
  have s2 := OrbitStep.eq (EqStep.own S1 agU agU2 (U inner other q) ε Gk G2 hm2
    ((hInd inner other q).back IND.bk (vM inner other q)) false)
  have s3 := OrbitStep.sub S1 agU2 (U inner other q) wfU ε G2 Hk (by decide)
    ((hInd inner other q).back IND.bk (vM inner other q)) false
  exact (Deriv.single s1).trans ((Deriv.single s2).trans (Deriv.single s3))

theorem pres_odrsuw_h (wfU : (U inner other q).WF) (wfM : (M inner other q).WF)
    (c1 : (U inner other q).countLabel none = 1) (c2 : (U inner other q).countLabel (some 2) = 1)
    (c3 : (M inner other q).countLabel none = 1) (c4 : (M inner other q).countLabel (some none) = 0)
    (c5 : (M inner other q).countLabel (some (some 2)) = 0)
    (hq : (vM inner other q).subtree.isOutcome = true) (hamb : (M inner other q).ambLe1 = true)
    (hci : CIm agM Gk (M inner other q)) (hblk : (M inner other q).blk agM Gk false = 1)
    (h6 : (odrsuw (ownerInfos K)).Rb S1 agU2 (U inner other q) ε Hk
      ((hInd inner other q).back IND.bk (vM inner other q)) = 1) :
    (odrsuw_h K).Rb D agM (M inner other q) ε Gk (vM inner other q) = 1 := by
  refine le_antisymm ?_ ?_
  · have := odrsuw_h_Rb_le_blk D agM (M inner other q) ε Gk wfM hamb hci (vM inner other q)
    rw [hblk] at this; exact_mod_cast this
  · have X := le_odrsuw_h_of_deriv (deriv_pres inner other q wfU wfM c1 c2 c3 c4 c5 hq)
    rw [Config.val_mk_false, Config.val_mk_false, h6] at X
    exact X

theorem pres_odrspuw_h (wfU : (U inner other q).WF) (wfM : (M inner other q).WF)
    (c1 : (U inner other q).countLabel none = 1) (c2 : (U inner other q).countLabel (some 2) = 1)
    (c3 : (M inner other q).countLabel none = 1) (c4 : (M inner other q).countLabel (some none) = 0)
    (c5 : (M inner other q).countLabel (some (some 2)) = 0)
    (hq : (vM inner other q).subtree.isOutcome = true) (hamb : (M inner other q).ambLe1 = true)
    (hci : CIm agM Gk (M inner other q)) (hblk : (M inner other q).blk agM Gk false = 1)
    (h6 : (odrspuw (ownerInfos K)).Rb S1 agU2 (U inner other q) ε Hk
      ((hInd inner other q).back IND.bk (vM inner other q)) = 1) :
    (odrspuw_h K).Rb D agM (M inner other q) ε Gk (vM inner other q) = 1 := by
  refine le_antisymm ?_ ?_
  · have := odrspuw_h_Rb_le_blk D agM (M inner other q) ε Gk wfM hamb hci (vM inner other q)
    rw [hblk] at this; exact_mod_cast this
  · have X := le_odrspuw_h_of_deriv (deriv_pres inner other q wfU wfM c1 c2 c3 c4 c5 hq)
    rw [Config.val_mk_false, Config.val_mk_false, h6] at X
    exact X

end value

section facts3
abbrev U3 (q : ℚ) := U inner3 other3 q
theorem f3_wfU : (U3 (1/4)).WF := by decide +kernel
theorem f3_wfM : (M3 (1/4)).WF := by decide +kernel
theorem f3_c1 : (U3 (1/4)).countLabel none = 1 := by decide +kernel
theorem f3_c2 : (U3 (1/4)).countLabel (some 2) = 1 := by decide +kernel
theorem f3_c3 : (M3 (1/4)).countLabel none = 1 := by decide +kernel
theorem f3_c4 : (M3 (1/4)).countLabel (some none) = 0 := by decide +kernel
theorem f3_c5 : (M3 (1/4)).countLabel (some (some 2)) = 0 := by decide +kernel
theorem f3_hq : (vM inner3 other3 (1/4 : K)).subtree.isOutcome = true := rfl
theorem f3_amb : (M3 (1/4)).ambLe1 = true := by decide +kernel
theorem f3_ci : CIm agM Gk (M3 (1/4)) := by unfold CIm; decide +kernel
theorem f3_blk : (M3 (1/4)).blk agM Gk false = 1 := by decide +kernel
theorem f3_h6 : (odrsuw (ownerInfos ℚ)).Rb S1 agU2 (U3 (1/4)) ε Hk
    ((hInd inner3 other3 (1/4)).back IND.bk (vM inner3 other3 (1/4))) = 1 := by decide +kernel
theorem f3_h6h : (odrspuw (ownerInfos ℚ)).Rb S1 agU2 (U3 (1/4)) ε Hk
    ((hInd inner3 other3 (1/4)).back IND.bk (vM inner3 other3 (1/4))) = 1 := by decide +kernel

end facts3

section facts4
abbrev U4 (q : ℚ) := U inner4 other4 q
theorem f4_wfU : (U4 (1/4)).WF := by decide +kernel
theorem f4_wfM : (M4 (1/4)).WF := by decide +kernel
theorem f4_c1 : (U4 (1/4)).countLabel none = 1 := by decide +kernel
theorem f4_c2 : (U4 (1/4)).countLabel (some 2) = 1 := by decide +kernel
theorem f4_c3 : (M4 (1/4)).countLabel none = 1 := by decide +kernel
theorem f4_c4 : (M4 (1/4)).countLabel (some none) = 0 := by decide +kernel
theorem f4_c5 : (M4 (1/4)).countLabel (some (some 2)) = 0 := by decide +kernel
theorem f4_hq : (vM inner4 other4 (1/4 : K)).subtree.isOutcome = true := rfl
theorem f4_amb : (M4 (1/4)).ambLe1 = true := by decide +kernel
theorem f4_ci : CIm agM Gk (M4 (1/4)) := by unfold CIm; decide +kernel
theorem f4_blk : (M4 (1/4)).blk agM Gk false = 1 := by decide +kernel
theorem f4_h6 : (odrsuw (ownerInfos ℚ)).Rb S1 agU2 (U4 (1/4)) ε Hk
    ((hInd inner4 other4 (1/4)).back IND.bk (vM inner4 other4 (1/4))) = 1 := by decide +kernel
theorem f4_h6h : (odrspuw (ownerInfos ℚ)).Rb S1 agU2 (U4 (1/4)) ε Hk
    ((hInd inner4 other4 (1/4)).back IND.bk (vM inner4 other4 (1/4))) = 1 := by decide +kernel
end facts4

/-- variant 6 gives `k` nothing at `v3`, `v4` of the presentations (the merged node `k1` is one
decision of `k` with a safe action taken) -/
theorem hookM_odrsuw_3 : (odrsuw (ownerInfos ℚ)).Rb D agM (M3 (1/4)) ε Gk (vM inner3 other3 _) = 0 := by
  decide +kernel


/-- **X8 on the presentations** (`q = 1/4`): with `k1` in the merged form of (IND), variants 10
and 10h charge `k` with `1` at `v3` (reported after `j` stayed) and at `v4` (stayed); variant 6
gives `0` at `v3` -/
theorem hookM_k_v3_v4 :
    (odrsuw_h ℚ).Rb D agM (M3 (1/4)) ε Gk (vM inner3 other3 _) = 1 ∧
    (odrspuw_h ℚ).Rb D agM (M3 (1/4)) ε Gk (vM inner3 other3 _) = 1 ∧
    (odrsuw_h ℚ).Rb D agM (M4 (1/4)) ε Gk (vM inner4 other4 _) = 1 ∧
    (odrspuw_h ℚ).Rb D agM (M4 (1/4)) ε Gk (vM inner4 other4 _) = 1 :=
  ⟨pres_odrsuw_h _ _ _ f3_wfU f3_wfM f3_c1 f3_c2 f3_c3 f3_c4 f3_c5 f3_hq f3_amb f3_ci f3_blk f3_h6,
    pres_odrspuw_h _ _ _ f3_wfU f3_wfM f3_c1 f3_c2 f3_c3 f3_c4 f3_c5 f3_hq f3_amb f3_ci f3_blk f3_h6h,
    pres_odrsuw_h _ _ _ f4_wfU f4_wfM f4_c1 f4_c2 f4_c3 f4_c4 f4_c5 f4_hq f4_amb f4_ci f4_blk f4_h6,
    pres_odrspuw_h _ _ _ f4_wfU f4_wfM f4_c1 f4_c2 f4_c3 f4_c4 f4_c5 f4_hq f4_amb f4_ci f4_blk f4_h6h⟩

/-! ### The presentations over every ordered field

The rational presentations at `1/4` and the generic ones at `1/4 : K` have the same shape
(`shU`, `shM`, probabilities mapped by `Rat.castHom K`), so well-formedness, the label counts and
the values of variants 6 and 6h are carried from the kernel computations above. -/

section fieldK

/-- relabelling two trees of the same shape -/
def relabelSh {S S' : Sig} {O : Type} (ψ : SigHom S S') :
    {t : GTree S O ℚ} → {t' : GTree S O K} → t.SameShape t' → (t.relabel ψ).SameShape (t'.relabel ψ)
  | _, _, .outcome o => .outcome o
  | _, _, .decision y h => .decision (ψ.f y) fun b => relabelSh ψ (h (ψ.actBack b))
  | _, _, .ambiguity ι h => .ambiguity ι fun i => relabelSh ψ (h i)
  | _, _, .chance ι p p' h => .chance ι p p' fun i => relabelSh ψ (h i)

theorem relabelSh_isMap {S S' : Sig} {O : Type} (ψ : SigHom S S') :
    ∀ {t : GTree S O ℚ} {t' : GTree S O K} {h : t.SameShape t'}, h.IsMap (Rat.castHom K) →
      (relabelSh ψ h).IsMap (Rat.castHom K)
  | _, _, .outcome _, _ => trivial
  | _, _, .decision _ _, hm => fun b => relabelSh_isMap ψ (hm _)
  | _, _, .ambiguity _ _, hm => fun i => relabelSh_isMap ψ (hm i)
  | _, _, .chance _ _ _ _, hm => ⟨hm.1, fun i => relabelSh_isMap ψ (hm.2 i)⟩

def shK2u : (K2u (K := ℚ)).SameShape (K2u (K := K)) :=
  .decision (S := S1) (O := Fin 9) (K := ℚ) (L := K) (some 3) fun c => match c with
    | ⟨0, _⟩ => .outcome 6
    | ⟨1, _⟩ => .outcome 7
    | ⟨2, _⟩ => .outcome 8

theorem shK2u_isMap : (shK2u (K := K)).IsMap (Rat.castHom K) := fun c => by fin_cases c <;> trivial

variable {inner : Fin 2 → GTree S1 (Fin 9) ℚ} {other : Fin 1 → GTree S1 (Fin 9) ℚ}
  {inner' : Fin 2 → GTree S1 (Fin 9) K} {other' : Fin 1 → GTree S1 (Fin 9) K}

def shU (hi : ∀ c, (inner c).SameShape (inner' c)) (ho : ∀ i, (other i).SameShape (other' i))
    (p : ℚ) (q : K) : (U inner other p).SameShape (U inner' other' q) :=
  .decision (S := S1) (O := Fin 9) (K := ℚ) (L := K) (some 0) fun b => match b with
    | ⟨0, _⟩ => .outcome 1
    | ⟨1, _⟩ => .chance (.fin 1) ![1 - p, p] ![1 - q, q] fun i => match i with
      | ⟨0, _⟩ => .outcome 2
      | ⟨1, _⟩ => GTree.SameShape.decision (S := S1) (O := Fin 9) (K := ℚ) (L := K) (some 1) fun b => match b with
        | ⟨0, _⟩ => GTree.SameShape.decision (S := S1) (O := Fin 9) (K := ℚ) (L := K) none fun a => match a with
          | none => GTree.SameShape.decision (S := S1) (O := Fin 9) (K := ℚ) (L := K) (some 2) hi
          | some j => ho j
        | ⟨1, _⟩ => shK2u

def shM (hi : ∀ c, (inner c).SameShape (inner' c)) (ho : ∀ i, (other i).SameShape (other' i))
    (p : ℚ) (q : K) : (M inner other p).SameShape (M inner' other' q) :=
  .decision (S := D) (O := Fin 9) (K := ℚ) (L := K) (some (some 0)) fun b => match b with
    | ⟨0, _⟩ => .outcome 1
    | ⟨1, _⟩ => .chance (.fin 1) ![1 - p, p] ![1 - q, q] fun i => match i with
      | ⟨0, _⟩ => .outcome 2
      | ⟨1, _⟩ => GTree.SameShape.decision (S := D) (O := Fin 9) (K := ℚ) (L := K) (some (some 1)) fun b => match b with
        | ⟨0, _⟩ => GTree.SameShape.decision (S := D) (O := Fin 9) (K := ℚ) (L := K) none fun j => match j with
          | .inl c => relabelSh φ (hi c)
          | .inr i => relabelSh φ (ho i)
        | ⟨1, _⟩ => relabelSh φ shK2u

theorem shU_isMap {hi : ∀ c, (inner c).SameShape (inner' c)} {ho : ∀ i, (other i).SameShape (other' i)}
    (him : ∀ c, (hi c).IsMap (Rat.castHom K)) (hom : ∀ i, (ho i).IsMap (Rat.castHom K))
    (p : ℚ) (q : K) (e : q = p) : (shU hi ho p q).IsMap (Rat.castHom K) := by
  subst e
  intro b
  fin_cases b
  · trivial
  · refine ⟨fun i => by fin_cases i <;> simp, fun i => ?_⟩
    fin_cases i
    · trivial
    · intro b
      fin_cases b
      · intro a
        rcases a with _ | j
        · exact him
        · exact hom j
      · exact shK2u_isMap

theorem shM_isMap {hi : ∀ c, (inner c).SameShape (inner' c)} {ho : ∀ i, (other i).SameShape (other' i)}
    (him : ∀ c, (hi c).IsMap (Rat.castHom K)) (hom : ∀ i, (ho i).IsMap (Rat.castHom K))
    (p : ℚ) (q : K) (e : q = p) : (shM hi ho p q).IsMap (Rat.castHom K) := by
  subst e
  intro b
  fin_cases b
  · trivial
  · refine ⟨fun i => by fin_cases i <;> simp, fun i => ?_⟩
    fin_cases i
    · trivial
    · intro b
      fin_cases b
      · intro j
        rcases j with c | i
        · exact relabelSh_isMap φ (him c)
        · exact relabelSh_isMap φ (hom i)
      · exact relabelSh_isMap φ shK2u_isMap

def shIn3 : ∀ c, (inner3 (K := ℚ) c).SameShape (inner3 (K := K) c)
  | ⟨0, _⟩ => .outcome 3
  | ⟨1, _⟩ => .outcome 5
def shOt3 : ∀ i, (other3 (K := ℚ) i).SameShape (other3 (K := K) i) := fun _ => .outcome 4
def shIn4 : ∀ c, (inner4 (K := ℚ) c).SameShape (inner4 (K := K) c)
  | ⟨0, _⟩ => .outcome 4
  | ⟨1, _⟩ => .outcome 5
def shOt4 : ∀ i, (other4 (K := ℚ) i).SameShape (other4 (K := K) i) := fun _ => .outcome 3

theorem shIn3_isMap : ∀ c, (shIn3 (K := K) c).IsMap (Rat.castHom K) := fun c => by fin_cases c <;> trivial
theorem shOt3_isMap : ∀ i, (shOt3 (K := K) i).IsMap (Rat.castHom K) := fun _ => trivial
theorem shIn4_isMap : ∀ c, (shIn4 (K := K) c).IsMap (Rat.castHom K) := fun c => by fin_cases c <;> trivial
theorem shOt4_isMap : ∀ i, (shOt4 (K := K) i).IsMap (Rat.castHom K) := fun _ => trivial

abbrev sU3 := shU (K := K) shIn3 shOt3 (1/4) (1/4)
abbrev sM3 := shM (K := K) shIn3 shOt3 (1/4) (1/4)
abbrev sU4 := shU (K := K) shIn4 shOt4 (1/4) (1/4)
abbrev sM4 := shM (K := K) shIn4 shOt4 (1/4) (1/4)
theorem sU3_isMap : (sU3 (K := K)).IsMap (Rat.castHom K) := shU_isMap shIn3_isMap shOt3_isMap _ _ quarter_eq
theorem sM3_isMap : (sM3 (K := K)).IsMap (Rat.castHom K) := shM_isMap shIn3_isMap shOt3_isMap _ _ quarter_eq
theorem sU4_isMap : (sU4 (K := K)).IsMap (Rat.castHom K) := shU_isMap shIn4_isMap shOt4_isMap _ _ quarter_eq
theorem sM4_isMap : (sM4 (K := K)).IsMap (Rat.castHom K) := shM_isMap shIn4_isMap shOt4_isMap _ _ quarter_eq

theorem cast_odrsuw {S : Sig} {t : GTree S (Fin 9) ℚ} {t' : GTree S (Fin 9) K} {I : Type} [DecidableEq I]
    (ag : OwnerMap S I) (G : Group I) (h : t.SameShape t') (hm : h.IsMap (Rat.castHom K)) (x : Path t)
    (hx : (odrsuw (ownerInfos ℚ)).Rb S ag t ε G x = 1) :
    (odrsuw (ownerInfos K)).Rb S ag t' ε G (h.transport x) = 1 := by
  rw [(odrsuw_isCast _ castQ_strictMono S ag _ _ h hm ε G x).1, hx, map_one]

theorem cast_odrspuw {S : Sig} {t : GTree S (Fin 9) ℚ} {t' : GTree S (Fin 9) K} {I : Type} [DecidableEq I]
    (ag : OwnerMap S I) (G : Group I) (h : t.SameShape t') (hm : h.IsMap (Rat.castHom K)) (x : Path t)
    (hx : (odrspuw (ownerInfos ℚ)).Rb S ag t ε G x = 1) :
    (odrspuw (ownerInfos K)).Rb S ag t' ε G (h.transport x) = 1 := by
  rw [(odrspuw_isCast _ castQ_strictMono S ag _ _ h hm ε G x).1, hx, map_one]

theorem amb3K : (M inner3 other3 (1/4 : K)).ambLe1 = true := rfl
theorem amb4K : (M inner4 other4 (1/4 : K)).ambLe1 = true := rfl
theorem blk3K : (M inner3 other3 (1/4 : K)).blk agM Gk false = 1 := rfl
theorem blk4K : (M inner4 other4 (1/4 : K)).blk agM Gk false = 1 := rfl

theorem tr3 : (sU3 (K := K)).transport ((hInd inner3 other3 (1/4 : ℚ)).back IND.bk (vM inner3 other3 (1/4 : ℚ))) =
    (hInd inner3 other3 (1/4 : K)).back IND.bk (vM inner3 other3 (1/4 : K)) := rfl
theorem tr4 : (sU4 (K := K)).transport ((hInd inner4 other4 (1/4 : ℚ)).back IND.bk (vM inner4 other4 (1/4 : ℚ))) =
    (hInd inner4 other4 (1/4 : K)).back IND.bk (vM inner4 other4 (1/4 : K)) := rfl

theorem h6_3K : (odrsuw (ownerInfos K)).Rb S1 agU2 (U inner3 other3 (1/4 : K)) ε Hk
    ((hInd inner3 other3 (1/4 : K)).back IND.bk (vM inner3 other3 (1/4 : K))) = 1 := by
  rw [← tr3]
  exact cast_odrsuw (K := K) _ _ _ sU3_isMap _ f3_h6
theorem h6h_3K : (odrspuw (ownerInfos K)).Rb S1 agU2 (U inner3 other3 (1/4 : K)) ε Hk
    ((hInd inner3 other3 (1/4 : K)).back IND.bk (vM inner3 other3 (1/4 : K))) = 1 := by
  rw [← tr3]
  exact cast_odrspuw (K := K) _ _ _ sU3_isMap _ f3_h6h
theorem h6_4K : (odrsuw (ownerInfos K)).Rb S1 agU2 (U inner4 other4 (1/4 : K)) ε Hk
    ((hInd inner4 other4 (1/4 : K)).back IND.bk (vM inner4 other4 (1/4 : K))) = 1 := by
  rw [← tr4]
  exact cast_odrsuw (K := K) _ _ _ sU4_isMap _ f4_h6
theorem h6h_4K : (odrspuw (ownerInfos K)).Rb S1 agU2 (U inner4 other4 (1/4 : K)) ε Hk
    ((hInd inner4 other4 (1/4 : K)).back IND.bk (vM inner4 other4 (1/4 : K))) = 1 := by
  rw [← tr4]
  exact cast_odrspuw (K := K) _ _ _ sU4_isMap _ f4_h6h

theorem w3UK : (U inner3 other3 (1/4 : K)).WF := (sU3_isMap (K := K)).wf _ castQ_strictMono f3_wfU
theorem w3MK : (M inner3 other3 (1/4 : K)).WF := (sM3_isMap (K := K)).wf _ castQ_strictMono f3_wfM
theorem w4UK : (U inner4 other4 (1/4 : K)).WF := (sU4_isMap (K := K)).wf _ castQ_strictMono f4_wfU
theorem w4MK : (M inner4 other4 (1/4 : K)).WF := (sM4_isMap (K := K)).wf _ castQ_strictMono f4_wfM

theorem ci3K : CIm agM Gk (M inner3 other3 (1/4 : K)) := fun y hy h2 =>
  ((sM3 (K := K)).countLabel_eq y).trans_le (f3_ci y hy h2)
theorem ci4K : CIm agM Gk (M inner4 other4 (1/4 : K)) := fun y hy h2 =>
  ((sM4 (K := K)).countLabel_eq y).trans_le (f4_ci y hy h2)

/-- `hookM_k_v3_v4` over every ordered field -/
theorem hookM_k_v3_v4_K :
    (odrsuw_h K).Rb D agM (M inner3 other3 (1/4 : K)) ε Gk (vM inner3 other3 _) = 1 ∧
    (odrspuw_h K).Rb D agM (M inner3 other3 (1/4 : K)) ε Gk (vM inner3 other3 _) = 1 ∧
    (odrsuw_h K).Rb D agM (M inner4 other4 (1/4 : K)) ε Gk (vM inner4 other4 _) = 1 ∧
    (odrspuw_h K).Rb D agM (M inner4 other4 (1/4 : K)) ε Gk (vM inner4 other4 _) = 1 :=
  ⟨pres_odrsuw_h _ _ _ w3UK w3MK ((sU3 (K := K)).countLabel_eq _ |>.trans f3_c1)
      ((sU3 (K := K)).countLabel_eq _ |>.trans f3_c2) ((sM3 (K := K)).countLabel_eq _ |>.trans f3_c3)
      ((sM3 (K := K)).countLabel_eq _ |>.trans f3_c4) ((sM3 (K := K)).countLabel_eq _ |>.trans f3_c5)
      f3_hq amb3K ci3K blk3K h6_3K,
    pres_odrspuw_h _ _ _ w3UK w3MK ((sU3 (K := K)).countLabel_eq _ |>.trans f3_c1)
      ((sU3 (K := K)).countLabel_eq _ |>.trans f3_c2) ((sM3 (K := K)).countLabel_eq _ |>.trans f3_c3)
      ((sM3 (K := K)).countLabel_eq _ |>.trans f3_c4) ((sM3 (K := K)).countLabel_eq _ |>.trans f3_c5)
      f3_hq amb3K ci3K blk3K h6h_3K,
    pres_odrsuw_h _ _ _ w4UK w4MK ((sU4 (K := K)).countLabel_eq _ |>.trans f4_c1)
      ((sU4 (K := K)).countLabel_eq _ |>.trans f4_c2) ((sM4 (K := K)).countLabel_eq _ |>.trans f4_c3)
      ((sM4 (K := K)).countLabel_eq _ |>.trans f4_c4) ((sM4 (K := K)).countLabel_eq _ |>.trans f4_c5)
      f4_hq amb4K ci4K blk4K h6_4K,
    pres_odrspuw_h _ _ _ w4UK w4MK ((sU4 (K := K)).countLabel_eq _ |>.trans f4_c1)
      ((sU4 (K := K)).countLabel_eq _ |>.trans f4_c2) ((sM4 (K := K)).countLabel_eq _ |>.trans f4_c3)
      ((sM4 (K := K)).countLabel_eq _ |>.trans f4_c4) ((sM4 (K := K)).countLabel_eq _ |>.trans f4_c5)
      f4_hq amb4K ci4K blk4K h6h_4K⟩

end fieldK

end HookB

end OrbitB

end Responsibility
