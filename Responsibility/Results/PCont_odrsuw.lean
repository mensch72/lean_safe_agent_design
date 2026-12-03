import Responsibility.Results.Variant_odrsuw_g

/-!
# Variant 6 is not continuous at zero probabilities

Variant 6 takes the class maximum of the per-scenario risk over the class members that are
*reachable* under the scenario, and a member behind a chance branch of probability `0` is not
reachable.  The member's own risk term is the likelihood difference *at* that member, which
does not shrink with the probability of reaching it.  So when the probability of reaching a
member of an information set tends to `0`, its term stays and then drops out at `0`:

a chance node leads with probability `p` to a node `u1` where action `x` is bad and `y` safe,
and with probability `1 - p` to a node `u2` of the same information set where both actions
are safe.  Forward responsibility at `u2` is `0` for `p = 0` (`Rf_zero`) and at least `1` for
every `p > 0` (`one_le_Rf`), so (PContJ) fails for variant 6 (`odrsuw_not_PContJ`) and for its
(GSM) closure (`odrsuw_g_not_PContJ`).  Variants 2–5 keep `1` at `p = 0` as well: they count `u1`
even when it cannot be reached, which is why they fail (IZP) instead (`Results/Printed.lean`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Examples.ZeroProb

/-- one label with two actions (`0` = `x`, `1` = `y`) -/
abbrev Sg : Sig := { Y := Fin 1, ys := [0], mem_ys := by decide, act := fun _ => .fin 1 }

def ag : Sg.Y → Fin 1 := fun _ => 0
def G : Finset (Fin 1) := {0}

def ε (b : Bool) : Prop := b = true
instance : DecidablePred ε := fun b => inferInstanceAs (Decidable (b = true))

/-- the node behind the branch of probability `p`: `x` bad, `y` safe -/
def u1 : GTree Sg Bool K := .decision 0 ![.outcome true, .outcome false]
/-- the other node of the information set: both actions safe -/
def u2 : GTree Sg Bool K := .decision 0 ![.outcome false, .outcome false]

def Tp (p : K) : GTree Sg Bool K := .chance (.fin 1) ![p, 1 - p] ![u1, u2]

def pu1 (p : K) : Path (Tp p) := .cons (.chn 0) .here
def pu2 (p : K) : Path (Tp p) := .cons (.chn 1) .here

theorem wf_Tp (p : ℚ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : (Tp p).WF := by
  have h2 : 0 ≤ 1 - p := by linarith
  have hu1 : (u1 (K := ℚ)).wfB = true := by decide
  have hu2 : (u2 (K := ℚ)).wfB = true := by decide
  show (GTree.chance (.fin 1) ![p, 1 - p] ![u1, u2]).wfB = true
  simp [GTree.wfB, Ix.elems, List.finRange_succ, h0, h2, hu1, hu2]

/-- forward responsibility at `u2` vanishes when `u1` cannot be reached -/
theorem Rf_zero : (odrsuw (ownerInfos ℚ)).Rf Sg ag (Tp 0) ε G (pu2 0) = 0 := by decide +kernel

/-- the risk term of `x` at `u1`, which does not involve `p` -/
theorem term_u1 :
    (pmin fun σ : Profile Sg => (like (K := ℚ)) ag G ε (Function.update σ 0 0) Sg.defaultProfile u1
        (Res.default u1)) -
      (pmin fun σ : Profile Sg => (like (K := ℚ)) ag G ε σ Sg.defaultProfile u1 (Res.default u1)) = 1 := by
  decide +kernel

/-- forward responsibility at `u2` is at least `1` as soon as `u1` can be reached -/
theorem one_le_Rf (p : ℚ) (hp : 0 < p) : 1 ≤ (odrsuw (ownerInfos ℚ)).Rf Sg ag (Tp p) ε G (pu2 p) := by
  show 1 ≤ Rf_odrsuw ownerInfo ag G ε (Tp p) (pu2 p)
  have hl : (pu2 p).subtree.label? = some (0 : Fin 1) := rfl
  rw [Rf_odrsuw_eq_lmax ownerInfo ag G ε (pu2 p) hl]
  refine le_trans ?_ (le_lmax (rho_odrsuw_Dec ownerInfo ag G ε (pu2 p) 0) (Ix.mem_elems _ (0 : Fin 2)))
  refine le_trans ?_ (le_pmax_rmax (fun τ r => riskZ_odrsuw_Dec ownerInfo ag G ε τ r (pu2 p) 0 0)
    Sg.defaultProfile (Res.default (Tp p)))
  have hmem : pu1 p ∈ ((ownerInfo : InfoModel (Fin 1) Sg Bool ℚ).cls (Tp p) ag G (pu2 p)).filter
      fun q => Path.reachable ag G Sg.defaultProfile (Res.default (Tp p)) q := by
    refine List.mem_filter.2 ⟨(ownerInfo_mem_cls ag G hl (pu1 p)).2 rfl, ?_⟩
    show (decide (0 < (![p, 1 - p] : Fin 2 → ℚ) 0) && true) = true
    simp [hp]
  refine le_trans (le_of_eq ?_) (le_lmax _ hmem)
  exact term_u1.symm

/-- every tree has the same shape as itself -/
def refl' : (t : GTree Sg Bool K) → t.SameShape t
  | .outcome o => .outcome o
  | .decision y child => .decision y fun a => refl' (child a)
  | .ambiguity ι child => .ambiguity ι fun i => refl' (child i)
  | .chance ι q child => .chance ι q q fun i => refl' (child i)

/-- the two trees have the same shape; they differ in the probabilities only -/
def shape (p : K) : ((Tp (K := K)) 0).SameShape (Tp p) :=
  .chance (.fin 1) ![0, 1 - 0] ![p, 1 - p] fun i => refl' ((![u1, u2] : Fin 2 → GTree Sg Bool K) i)

theorem transport_shape (p : K) : (shape p).transport (pu2 0) = pu2 p := rfl

theorem lmax_zero' {α : Type} : ∀ l : List α, lmax (fun _ => (0 : K)) l = 0
  | [] => rfl
  | _ :: l => by
    show l.foldr (fun _ m => max 0 m) 0 = 0
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [List.foldr_cons, ih, max_self]

theorem dist_refl' : ∀ t : GTree Sg Bool K, (refl' t).dist = 0
  | .outcome _ => rfl
  | .decision y child => by
    have e : (fun a => (refl' (child a)).dist) = fun _ => (0 : K) := funext fun a => dist_refl' (child a)
    show lmax (fun a => (refl' (child a)).dist) _ = 0
    rw [e]; exact lmax_zero' _
  | .ambiguity ι child => by
    have e : (fun i => (refl' (child i)).dist) = fun _ => (0 : K) := funext fun i => dist_refl' (child i)
    show lmax (fun i => (refl' (child i)).dist) _ = 0
    rw [e]; exact lmax_zero' _
  | .chance ι q child => by
    have e : (fun i => (refl' (child i)).dist) = fun _ => (0 : K) := funext fun i => dist_refl' (child i)
    have e' : (fun i => |q i - q i|) = fun _ => (0 : K) := funext fun i => by simp
    show max (lmax (fun i => |q i - q i|) _) (lmax (fun i => (refl' (child i)).dist) _) = 0
    rw [e, e', lmax_zero', max_self]

theorem dist_u1 : (refl' (u1 (K := K))).dist = 0 := dist_refl' _
theorem dist_u2 : (refl' (u2 (K := K))).dist = 0 := dist_refl' _

theorem dist_shape (p : K) (h0 : 0 ≤ p) : (shape p).dist ≤ p := by
  have e : (shape p).dist =
      max (max |(1 - 0 : K) - (1 - p)| |0 - p|) (max (refl' u2).dist (refl' u1).dist) := rfl
  rw [e, dist_u1, dist_u2]
  have h3 : |(0 : K) - p| = p := by rw [zero_sub, abs_neg, abs_of_nonneg h0]
  have h4 : |(1 - 0 : K) - (1 - p)| = p := by rw [sub_zero, sub_sub_cancel, abs_of_nonneg h0]
  rw [h3, h4]
  simp [h0]

end Examples.ZeroProb

open Examples.ZeroProb in
/-- variant 6 violates (PContJ): forward responsibility jumps from `0` to `1` when the
probability of reaching another node of the information set leaves `0` -/
theorem odrsuw_not_PContJ : ¬ (odrsuw (ownerInfos ℚ)).PContJ := by
  intro h
  obtain ⟨η, hη, hη'⟩ := h Sg ag (Tp 0) (wf_Tp 0 le_rfl zero_le_one) ε G (pu2 0) (1 / 2)
    (by norm_num)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (Tp p) (shape p) (wf_Tp p hp0.le hp1) hd).2
  rw [transport_shape, Rf_zero, sub_zero] at h2
  have h3 := one_le_Rf p hp0
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

open Examples.ZeroProb in
/-- so does its (GSM) closure, which agrees with it on single agents -/
theorem odrsuw_g_not_PContJ : ¬ (odrsuw_g (ownerInfos ℚ)).PContJ := by
  intro h
  obtain ⟨η, hη, hη'⟩ := h Sg ag (Tp 0) (wf_Tp 0 le_rfl zero_le_one) ε G (pu2 0) (1 / 2)
    (by norm_num)
  set p : ℚ := min (η / 2) (1 / 2) with hp
  have hp0 : 0 < p := lt_min (by linarith) (by norm_num)
  have hp1 : p ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hd : (shape p).dist < η :=
    (dist_shape p hp0.le).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  have h2 := (hη' (Tp p) (shape p) (wf_Tp p hp0.le hp1) hd).2
  have e1 : (odrsuw_g (ownerInfos ℚ)).Rf Sg ag (Tp p) ε G (pu2 p) =
      (odrsuw (ownerInfos ℚ)).Rf Sg ag (Tp p) ε G (pu2 p) := Rf_odrsuw_g_singleton _ ag ε _ 0 _
  have e0 : (odrsuw_g (ownerInfos ℚ)).Rf Sg ag (Tp 0) ε G (pu2 0) =
      (odrsuw (ownerInfos ℚ)).Rf Sg ag (Tp 0) ε G (pu2 0) := Rf_odrsuw_g_singleton _ ag ε _ 0 _
  rw [transport_shape, e1, e0, Rf_zero, sub_zero] at h2
  have h3 := one_le_Rf p hp0
  rw [abs_of_nonneg (by linarith)] at h2
  linarith

end Responsibility
