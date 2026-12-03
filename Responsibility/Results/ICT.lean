import Responsibility.Results.Weighted

/-!
# (ICT): independence of chance timing

The chance analogue of the decision part of (IAT) (`paper_v2/WEIGHTED_CLASS.md` §6, prototype
`weighted_class.ict_pulls`): a chance node directly below an action of a complete-information
decision node is pulled before that node, which is copied once per successor of the chance
node; the copies share the node's label and hence form one information set (the draw is not
observed).  The subtrees of the node's other actions are copied once per successor as well;
they must contain no ambiguity node (`ICTdec.Admissible`), since copies of an ambiguity node are
resolved independently, which would let the resolution depend on the draw.  Nothing about the
decision problem changes.

As for `IATdec`, the rewrite is stated for a node carrying the fresh label `none` of
`S.addLabel (.opt ι)`, whose action `none` leads to the chance node.

* `odrsuw_not_ICT`: odrsuw (variant 6) fails (ICT) already in Choosing probabilities (`p = 1/4`,
  `q = 3/4`): pulling the chance node of the riskier action before the decision node turns
  `R_f = 1/2` into `3/4`, and the value after the safer action from `0` into `1/4` (in the copy
  where the riskier action would have been safe, the safer one has shortfall `1/4`); so does
  odrsuw.t (`odrsuw_t_not_ICT`).
* eodpsuw keeps `1/2`, `1/2`, `0` there (`Examples.ICTfail.Rf_eodpsuw_T'` …), and has (ICT) in general
  (`eodpsuw_ICT`); so has eodpsuw.t (`eodpsuw_t_ICT`).
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

variable {S : Sig} {O : Type}

/-! ### The rewrite -/

/-- (ICT): a complete-information decision node with the fresh label `none` whose action
`none` leads to a chance node; the chance node is pulled before the decision node, which is
copied once per successor (the copies share the label) -/
inductive ICTdec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (ι κ : Ix) :
    GTree (S.addLabel (.opt ι)) O K → GTree (S.addLabel (.opt ι)) O K → Type
  | pull (p : κ.T → K) (inner : κ.T → GTree (S.addLabel (.opt ι)) O K)
      (other : ι.T → GTree (S.addLabel (.opt ι)) O K) :
      ICTdec ι κ (.decision none fun a => Option.elim a (.chance κ p inner) other)
        (.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other)

/-- a position below action `a` in the `k`-th copy, mapped back into the branch below `a` of the
original node (through the chance node if `a = none`) -/
def ICTdec.liftOpt {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι κ : Ix} {p : κ.T → K} {inner : κ.T → GTree (S.addLabel (.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (.opt ι)) O K} (k : κ.T) :
    (a : Option ι.T) → Path (Option.elim a (inner k) other) →
      Path (Option.elim a (.chance κ p inner) other)
  | none, q => .cons (.chn k) q
  | some _, q => q

/-- positions inside the `k`-th copy, mapped back -/
def ICTdec.bkCopy {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι κ : Ix} {p : κ.T → K} {inner : κ.T → GTree (S.addLabel (.opt ι)) O K}
    {other : ι.T → GTree (S.addLabel (.opt ι)) O K} (k : κ.T) :
    Path (.decision none fun a => Option.elim a (inner k) other) →
      Path (.decision none fun a => Option.elim a (.chance κ p inner) other)
  | .here => .here
  | .cons (.dec a) q => .cons (.dec a) (ICTdec.liftOpt k a q)

def ICTdec.bk {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι κ : Ix} : {t t' : GTree (S.addLabel (.opt ι)) O K} → ICTdec ι κ t t' →
    Path t' → Path t
  | _, _, .pull _ _ _, .here => .here
  | _, _, .pull _ _ _, .cons (.chn k) q => ICTdec.bkCopy k q

/-- the pulls admitted by (ICT): the copied subtrees of the other actions contain no
ambiguity node -/
def ICTdec.Admissible {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {ι κ : Ix} : {t t' : GTree (S.addLabel (.opt ι)) O K} → ICTdec ι κ t t' → Prop
  | _, _, .pull _ _ other => ∀ i, (other i).ambFree = true

namespace RF

/-- (ICT) independence of chance timing: a chance node directly below an action of a
complete-information decision node may be pulled before that node (whose copies then form one
information set), provided the copied subtrees of the other actions contain no ambiguity node;
stated for a node with the fresh label `none` of `S.addLabel (.opt ι)`, see `ICTdec` -/
def ICT {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (R : RF K) : Prop :=
  ∀ {I O : Type} [DecidableEq I] (S : Sig) (ι κ : Ix) (ag : Option S.Y → I)
    {T T' : GTree (S.addLabel (.opt ι)) O K}, T.WF → T'.WF →
    ∀ (h : Ctx (SigHom.id _) (ICTdec ι κ) T T') (ε : Event O) [DecidablePred ε]
    (G : Group I), T.countLabel none = 1 → (∀ l ∈ h.locals, l.2.2.Admissible) → ∀ q : Path T',
      (q.subtree.isOutcome = true → R.Rb _ ag T' ε G q = R.Rb _ ag T ε G (h.back ICTdec.bk q)) ∧
        (q.subtree.isDecision = true → R.Rf _ ag T' ε G q = R.Rf _ ag T ε G (h.back ICTdec.bk q))

end RF

/-! ### Choosing probabilities with the riskier lottery pulled before the decision -/

namespace Examples.ICTfail

open Examples.IATfail (Sg0 ag)

/-- the signature with one label `none` and actions `none` (`B`, the riskier lottery) and
`some 0` (`A`) -/
abbrev Sg : Sig := Sg0.addLabel (.opt (.fin 0))

/-- the probability of harm under `A` and under `B` -/
def pA : K := 1/4
def pB : K := 3/4

/-- the outcomes of `B` (`5` harmful) -/
def innerB : (Ix.fin 1).T → GTree Sg (Fin 6) K := ![.outcome 4, .outcome 5]
/-- action `A`: a lottery with harm (`3`) with probability `1/4` -/
def otherA : (Ix.fin 0).T → GTree Sg (Fin 6) K := fun _ =>
  .chance (.fin 1) ![1 - pA, pA] ![.outcome 2, .outcome 3]

def probB : (Ix.fin 1).T → K := ![1 - pB, pB]

/-- Choosing probabilities: the decision node first -/
def T : GTree Sg (Fin 6) K :=
  .decision none fun a => Option.elim a (.chance (.fin 1) probB innerB) otherA
/-- the chance node of `B` pulled before the decision node -/
def T' : GTree Sg (Fin 6) K :=
  .chance (.fin 1) probB fun k => .decision none fun a => Option.elim a (innerB k) otherA

def ε : Fin 6 → Prop := fun o => o = 3 ∨ o = 5
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 3 ∨ o = 5))

def h : Ctx (SigHom.id Sg) (ICTdec (.fin 0) (.fin 1)) (T (K := K)) T' := .here (.pull probB innerB otherA)

theorem wf : (T (K := ℚ)).WF := by decide +kernel
theorem wf' : (T' (K := ℚ)).WF := by decide +kernel
theorem count : (T (K := K)).countLabel none = 1 := rfl
theorem admissible : ∀ l ∈ (h (K := K)).locals, l.2.2.Admissible := by
  intro l hl
  simp only [h, Ctx.locals, List.mem_cons, List.not_mem_nil, or_false] at hl
  subst hl
  intro i
  rfl

/-- the copy of the decision node in the branch where `B` would be safe -/
def c0 : Path (T' (K := K)) := .cons (.chn 0) .here
/-- in that copy, `A` chosen, the safe outcome of `A` -/
def cA : Path (T' (K := K)) := .cons (.chn 0) (.cons (.dec (some 0)) (.cons (.chn 0) .here))
/-- in that copy, `B` chosen (safe outcome `4`) -/
def cB : Path (T' (K := K)) := .cons (.chn 0) (.cons (.dec none) .here)

theorem Rf_odrsuw_T : (Rf_odrsuw (K := ℚ)) ownerInfo ag {()} ε T (h.back ICTdec.bk c0) = 1/2 := by decide +kernel
theorem Rf_odrsuw_T' : (Rf_odrsuw (K := ℚ)) ownerInfo ag {()} ε T' c0 = 3/4 := by decide +kernel
theorem Rb_odrsuw_T_A : (Rb_odrsuw (K := ℚ)) ownerInfo ag {()} ε T (h.back ICTdec.bk cA) = 0 := by decide +kernel
theorem Rb_odrsuw_T'_A : (Rb_odrsuw (K := ℚ)) ownerInfo ag {()} ε T' cA = 1/4 := by decide +kernel
theorem Rb_odrsuw_T_B : (Rb_odrsuw (K := ℚ)) ownerInfo ag {()} ε T (h.back ICTdec.bk cB) = 1/2 := by decide +kernel
theorem Rb_odrsuw_T'_B : (Rb_odrsuw (K := ℚ)) ownerInfo ag {()} ε T' cB = 3/4 := by decide +kernel

theorem Rf_eodpsuw_T : (Rf_eodpsuw (K := ℚ)) ownerInfo ag {()} ε T (h.back ICTdec.bk c0) = 1/2 := by decide +kernel
theorem Rf_eodpsuw_T' : (Rf_eodpsuw (K := ℚ)) ownerInfo ag {()} ε T' c0 = 1/2 := by decide +kernel
theorem Rb_eodpsuw_T'_A : (Rb_eodpsuw (K := ℚ)) ownerInfo ag {()} ε T' cA = 0 := by decide +kernel
theorem Rb_eodpsuw_T'_B : (Rb_eodpsuw (K := ℚ)) ownerInfo ag {()} ε T' cB = 1/2 := by decide +kernel

end Examples.ICTfail

open Examples.ICTfail in
/-- **odrsuw fails (ICT)** (Choosing probabilities, `p = 1/4`, `q = 3/4`): `1/2` becomes `3/4` -/
theorem odrsuw_not_ICT : ¬ (odrsuw (ownerInfos ℚ)).ICT := by
  intro hax
  have := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count admissible c0).2 rfl
  have h1 : (Rf_odrsuw (K := ℚ)) ownerInfo Examples.IATfail.ag {()} ε T' c0 = (Rf_odrsuw (K := ℚ)) ownerInfo Examples.IATfail.ag {()} ε T (h.back ICTdec.bk c0) := this
  rw [Rf_odrsuw_T', Rf_odrsuw_T] at h1
  norm_num at h1

namespace Examples.ICTfail
theorem Rf_odrsuw_t_T : (odrsuw_t ℚ).Rf Sg Examples.IATfail.ag T ε {()} (h.back ICTdec.bk c0) = 1/2 := by
  decide +kernel
theorem Rf_odrsuw_t_T' : (odrsuw_t ℚ).Rf Sg Examples.IATfail.ag T' ε {()} c0 = 3/4 := by decide +kernel
end Examples.ICTfail

open Examples.ICTfail in
/-- so does odrsuw.t -/
theorem odrsuw_t_not_ICT : ¬ (odrsuw_t ℚ).ICT := by
  intro hax
  have h1 := (hax Examples.IATfail.Sg0 (.fin 0) (.fin 1) Examples.IATfail.ag wf wf' h ε {()} count
    admissible c0).2 rfl
  rw [Rf_odrsuw_t_T', Rf_odrsuw_t_T] at h1
  norm_num at h1

variable {I : Type}

/-! ### Correspondences with fibres that carry likelihoods

The rewrites of `Results/Weighted.lean` keep the likelihood at every reachable position.  The
pull of (ICT) does not: the likelihood at the `k`-th copy of the decision node is that of the
`k`-th branch only, and only the chance-weighted average over the copies is the likelihood at
the original node.  This is exactly what the weighted class sees: the cells are compared
through the fibres of the back map, and it suffices that the fibre over a reached position
carries its path probability (`ScenCorrW.fiber`) and its probability-weighted likelihood
(`ScenCorrW.fiberL`).  The prefix structure of the path sums needs only the prefix
correspondence (`PathSpec`). -/

section fiberW

/-- the total weight `g` of the positions with label `y` of `t'` that are reached under `π`
and `r'` and lie over `x` -/
def fiberSum {t t' : GTree S O K} (f : Path t' → Path t) (π : Profile S) (y : S.Y) (r' : Res t')
    (g : Path t' → K) (x : Path t) : K :=
  (((reachLab π y r').filter fun x' => decide (f x' = x)).map g).sum

theorem fiberSum_mul_left {t t' : GTree S O K} (f : Path t' → Path t) (π : Profile S) (y : S.Y)
    (r' : Res t') (g : Path t' → K) (c : K) (x : Path t) :
    fiberSum f π y r' (fun x' => c * g x') x = c * fiberSum f π y r' g x := by
  unfold fiberSum
  rw [List.sum_map_mul_left]

theorem fiberSum_congr {t t' : GTree S O K} (f : Path t' → Path t) (π : Profile S) (y : S.Y)
    (r' : Res t') (g g' : Path t' → K) (x : Path t) (hg : ∀ x', g x' = g' x') :
    fiberSum f π y r' g x = fiberSum f π y r' g' x := by
  unfold fiberSum
  exact congrArg List.sum (List.map_congr_left fun x' _ => hg x')

theorem fiberSum_here_of {t t' : GTree S O K} (F : Path t' → Path t) (π : Profile S) (y : S.Y)
    (r' : Res t') (g : Path t' → K) (hF : F .here = .here)
    (hcons : ∀ (s : Step t') (q : Path s.target), F (.cons s q) ≠ .here)
    (hy : t'.label? = some y) : fiberSum F π y r' g .here = g .here := by
  unfold fiberSum
  have hperm : ((reachLab π y r').filter fun x' => decide (F x' = .here)).Perm [.here] := by
    refine (List.perm_ext_iff_of_nodup ((reachLab_nodup π y r').filter _)
      (List.nodup_singleton _)).2 fun x' => ?_
    rw [List.mem_filter, List.mem_singleton, mem_reachLab]
    constructor
    · rintro ⟨-, e⟩
      have e' : F x' = .here := of_decide_eq_true e
      cases x' with
      | here => rfl
      | cons s q => exact absurd e' (hcons s q)
    · rintro rfl
      exact ⟨⟨hy, rfl⟩, decide_eq_true hF⟩
  rw [(hperm.map g).sum_eq]
  simp

theorem fiberSum_cons_dec {z : S.Y} {child child' : S.Act z → GTree S O K}
    (F : Path (.decision z child') → Path (.decision z child))
    (Fb : ∀ b, Path (child' b) → Path (child b)) (hF0 : F .here = .here)
    (hF : ∀ b (q : Path (child' b)), F (.cons (.dec b) q) = .cons (.dec b) (Fb b q)) (π : Profile S)
    (y : S.Y) (r' : Res (.decision z child')) (g : Path (.decision z child') → K) (b : S.Act z)
    (x₀ : Path (child b)) (hb : π z = b) :
    fiberSum F π y r' g (.cons (.dec b) x₀) =
      fiberSum (Fb b) π y (r' b) (fun q => g (.cons (.dec b) q)) x₀ := by
  unfold fiberSum
  have hperm : ((reachLab π y r').filter fun x' => decide (F x' = .cons (.dec b) x₀)).Perm
      (((reachLab π y (r' b)).filter fun q => decide (Fb b q = x₀)).map (Path.cons (.dec b))) := by
    refine (List.perm_ext_iff_of_nodup ((reachLab_nodup π y r').filter _)
      (((reachLab_nodup π y (r' b)).filter _).map fun q₁ q₂ e => eq_of_heq (Path.cons.inj e).2)).2
      fun x' => ?_
    rw [List.mem_filter, List.mem_map, mem_reachLab]
    constructor
    · rintro ⟨⟨hl, hr⟩, e⟩
      have e' : F x' = .cons (.dec b) x₀ := of_decide_eq_true e
      cases x' with
      | here => rw [hF0] at e'; cases e'
      | cons s q =>
        cases s with
        | dec b' =>
          obtain ⟨e1, e2⟩ := Path.cons.inj ((hF b' q).symm.trans e')
          cases e1
          simp only [Path.reachP, Bool.and_eq_true] at hr
          exact ⟨q, List.mem_filter.2 ⟨mem_reachLab.2 ⟨hl, hr.2⟩, decide_eq_true (eq_of_heq e2)⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq, e⟩ := List.mem_filter.1 hq
      obtain ⟨hl, hr⟩ := mem_reachLab.1 hq
      have e' : Fb b q = x₀ := of_decide_eq_true e
      refine ⟨⟨hl, ?_⟩, ?_⟩
      · show (decide (π z = b) && Path.reachP π (r' b) q) = true
        simp [hb, hr]
      · exact decide_eq_true ((hF b q).trans (congrArg _ e'))
  rw [(hperm.map g).sum_eq]
  exact congrArg List.sum (List.map_map.trans (List.map_congr_left fun q _ => rfl))

theorem fiberSum_cons_amb {ι : Ix} {child child' : ι.T → GTree S O K}
    (F : Path (.ambiguity ι child') → Path (.ambiguity ι child))
    (Fj : ∀ j, Path (child' j) → Path (child j)) (hF0 : F .here = .here)
    (hF : ∀ j (q : Path (child' j)), F (.cons (.amb j) q) = .cons (.amb j) (Fj j q)) (π : Profile S)
    (y : S.Y) (r' : Res (.ambiguity ι child')) (g : Path (.ambiguity ι child') → K) (j : ι.T)
    (x₀ : Path (child j)) (hi : r'.1 = j) :
    fiberSum F π y r' g (.cons (.amb j) x₀) =
      fiberSum (Fj j) π y (r'.2 j) (fun q => g (.cons (.amb j) q)) x₀ := by
  have hre : ∀ (j' : ι.T) (q : Path (child' j')),
      Path.reachP π r' (.cons (.amb j') q) = (decide (r'.1 = j') && Path.reachP π (r'.2 j') q) := by
    obtain ⟨i, r'⟩ := r'
    intro j' q
    rfl
  unfold fiberSum
  have hperm : ((reachLab π y r').filter fun x' => decide (F x' = .cons (.amb j) x₀)).Perm
      (((reachLab π y (r'.2 j)).filter fun q => decide (Fj j q = x₀)).map (Path.cons (.amb j))) := by
    refine (List.perm_ext_iff_of_nodup ((reachLab_nodup π y r').filter _)
      (((reachLab_nodup π y (r'.2 j)).filter _).map fun q₁ q₂ e => eq_of_heq (Path.cons.inj e).2)).2
      fun x' => ?_
    rw [List.mem_filter, List.mem_map, mem_reachLab]
    constructor
    · rintro ⟨⟨hl, hr⟩, e⟩
      have e' : F x' = .cons (.amb j) x₀ := of_decide_eq_true e
      cases x' with
      | here => rw [hF0] at e'; cases e'
      | cons s q =>
        cases s with
        | amb j' =>
          obtain ⟨e1, e2⟩ := Path.cons.inj ((hF j' q).symm.trans e')
          cases e1
          have hr2 := (Bool.and_eq_true _ _).mp ((hre j q).symm.trans hr)
          exact ⟨q, List.mem_filter.2 ⟨mem_reachLab.2 ⟨hl, hr2.2⟩, decide_eq_true (eq_of_heq e2)⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq, e⟩ := List.mem_filter.1 hq
      obtain ⟨hl, hr⟩ := mem_reachLab.1 hq
      have e' : Fj j q = x₀ := of_decide_eq_true e
      refine ⟨⟨hl, ?_⟩, ?_⟩
      · rw [hre]
        simp [hi, hr]
      · exact decide_eq_true ((hF j q).trans (congrArg _ e'))
  rw [(hperm.map g).sum_eq]
  exact congrArg List.sum (List.map_map.trans (List.map_congr_left fun q _ => rfl))

theorem fiberSum_cons_chn {ι : Ix} {p : ι.T → K} {child child' : ι.T → GTree S O K}
    (F : Path (.chance ι p child') → Path (.chance ι p child))
    (Fj : ∀ j, Path (child' j) → Path (child j)) (hF0 : F .here = .here)
    (hF : ∀ j (q : Path (child' j)), F (.cons (.chn j) q) = .cons (.chn j) (Fj j q)) (π : Profile S)
    (y : S.Y) (r' : Res (.chance ι p child')) (g : Path (.chance ι p child') → K) (j : ι.T)
    (x₀ : Path (child j)) (hj : 0 < p j) :
    fiberSum F π y r' g (.cons (.chn j) x₀) =
      fiberSum (Fj j) π y (r' j) (fun q => g (.cons (.chn j) q)) x₀ := by
  unfold fiberSum
  have hperm : ((reachLab π y r').filter fun x' => decide (F x' = .cons (.chn j) x₀)).Perm
      (((reachLab π y (r' j)).filter fun q => decide (Fj j q = x₀)).map (Path.cons (.chn j))) := by
    refine (List.perm_ext_iff_of_nodup ((reachLab_nodup π y r').filter _)
      (((reachLab_nodup π y (r' j)).filter _).map fun q₁ q₂ e => eq_of_heq (Path.cons.inj e).2)).2
      fun x' => ?_
    rw [List.mem_filter, List.mem_map, mem_reachLab]
    constructor
    · rintro ⟨⟨hl, hr⟩, e⟩
      have e' : F x' = .cons (.chn j) x₀ := of_decide_eq_true e
      cases x' with
      | here => rw [hF0] at e'; cases e'
      | cons s q =>
        cases s with
        | chn j' =>
          obtain ⟨e1, e2⟩ := Path.cons.inj ((hF j' q).symm.trans e')
          cases e1
          simp only [Path.reachP, Bool.and_eq_true] at hr
          exact ⟨q, List.mem_filter.2 ⟨mem_reachLab.2 ⟨hl, hr.2⟩, decide_eq_true (eq_of_heq e2)⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨hq, e⟩ := List.mem_filter.1 hq
      obtain ⟨hl, hr⟩ := mem_reachLab.1 hq
      have e' : Fj j q = x₀ := of_decide_eq_true e
      refine ⟨⟨hl, ?_⟩, ?_⟩
      · show (decide (0 < p j) && Path.reachP π (r' j) q) = true
        simp [hj, hr]
      · exact decide_eq_true ((hF j q).trans (congrArg _ e'))
  rw [(hperm.map g).sum_eq]
  exact congrArg List.sum (List.map_map.trans (List.map_congr_left fun q _ => rfl))

/-- a fibre with one member -/
theorem fiberSum_of_unique {t t' : GTree S O K} (f : Path t' → Path t) (π : Profile S) (y : S.Y)
    (r' : Res t') (g : Path t' → K) (x : Path t) (x₀ : Path t') (h₀ : x₀ ∈ reachLab π y r')
    (hf₀ : f x₀ = x) (huniq : ∀ x' ∈ reachLab π y r', f x' = x → x' = x₀) :
    fiberSum f π y r' g x = g x₀ := by
  unfold fiberSum
  have hperm : ((reachLab π y r').filter fun x' => decide (f x' = x)).Perm [x₀] :=
    (List.perm_ext_iff_of_nodup ((reachLab_nodup π y r').filter _) (List.nodup_singleton _)).2
      fun x' => by
        rw [List.mem_filter, List.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => huniq x' h1 (of_decide_eq_true h2),
          fun e => e ▸ ⟨h₀, decide_eq_true hf₀⟩⟩
  rw [(hperm.map g).sum_eq]
  simp

end fiberW

section wcorr
variable [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {T T' : GTree S O K} (f : Path T' → Path T) (P : S.Y → Prop)

/-- the back map preserves labels and the prefixes of the two trees correspond -/
structure PathSpec : Prop where
  lab : ∀ (q' : Path T') (y : S.Y), q'.subtree.label? = some y → (f q').subtree.label? = some y
  corr : ∀ q' : Path T', Corr (PrefixCorr ag G f fun _ _ => True) (ZeroPrefix ag G)
    (ZeroPrefix' ag G) (f q').prefixes q'.prefixes

/-- the scenarios `(τ, r')` and `(τ, r)` correspond along `f` for the weighted class, through
the fibres -/
structure ScenCorrW (τ : Profile S) (r : Res T) (r' : Res T') : Prop where
  reachP : ∀ (π : Profile S) (q' : Path T'), Path.reachP π r' q' = true →
    Path.reachP π r (f q') = true
  surjP : ∀ (π : Profile S) (q : Path T) (y : S.Y), P y → q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path T', f q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true
  fiber : ∀ (π : Profile S) (y : S.Y) (x : Path T), P y → x.subtree.label? = some y →
    Path.reachP π r x = true → fiberSum f π y r' Path.prob x = x.prob
  fiberL : ∀ (π σ : Profile S) (y : S.Y) (x : Path T), P y → x.subtree.label? = some y →
    Path.reachP π r x = true →
    fiberSum f π y r' (fun x' => x'.prob * likeAt ag G ε σ τ T' r' x') x =
      x.prob * likeAt ag G ε σ τ T r x

variable {ag G ε f P}

theorem PathSpec.pathSum_eq (hs : PathSpec ag G f)
    (Δ : (q : Path T) → Step q.subtree → K) (Δ' : (q : Path T') → Step q.subtree → K)
    (hΔ : ∀ (q' : Path T') (s : Step (f q').subtree) (s' : Step q'.subtree) (y : S.Y) (a : S.Act y),
      q'.subtree.isGdec ag G = true → s.actAt = some ⟨y, a⟩ → s'.actAt = some ⟨y, a⟩ →
        Δ (f q') s = Δ' q' s')
    (hZ : ∀ (q : Path T) (s : Step q.subtree),
      (∀ (y : S.Y) (a : S.Act y), s.actAt = some ⟨y, a⟩ → ∀ b : S.Act y, b = a) → Δ q s = 0)
    (q' : Path T') : pathSum ag G T' Δ' q' = pathSum ag G T Δ (f q') := by
  unfold pathSum
  refine ((hs.corr q').sum_eq ?_ ?_ ?_).symm
  · rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ ⟨h1, h2, h3, -⟩
    simp only at h1 h2 h3
    subst h1
    simp only [h2]
    split_ifs with hg
    · obtain ⟨y, a, ha⟩ := Step.exists_actAt_of_isGdec hg x2'
      exact hΔ x1' x2 x2' y a hg (h3.trans ha) ha
    · rfl
  · rintro ⟨x1, x2⟩ (h | h)
    · simp [h]
    · simp only
      split_ifs
      · exact hZ x1 x2 (single_of_zeroPrefix h)
      · rfl
  · rintro ⟨x1, x2⟩ h
    simp [ZeroPrefix'] at h
    simp [h]

variable (hs : PathSpec ag G f) (hP : ∀ y, Occ y T' → P y)
include hs hP

/-- sums over corresponding cells agree when the fibres carry the weights -/
theorem ScenCorrW.cell_sum {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrW ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) (g' : Path T' → K) (g : Path T → K)
    (hfib : ∀ x : Path T, x.subtree.label? = some y → Path.reachP (combine ag G h τ) r x = true →
      fiberSum f (combine ag G h τ) y r' g' x = g x) :
    ((cellE ownerInfo ag G T' τ h r' q').map g').sum =
      ((cellE ownerInfo ag G T τ h r (f q')).map g).sum := by
  set π := combine ag G h τ
  rw [((cellE_perm_reachLab hq' τ h r').map _).sum_eq,
    ((cellE_perm_reachLab (hs.lab q' y hq') τ h r).map _).sum_eq]
  rw [sum_fiberwise_list _ f (reachLab_nodup π y r') (reachLab_nodup π y r) fun x' hx' => by
    obtain ⟨h1, h2⟩ := mem_reachLab.1 hx'
    exact mem_reachLab.2 ⟨hs.lab x' y h1, hc.reachP π x' h2⟩]
  refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
  obtain ⟨h1, h2⟩ := mem_reachLab.1 hx
  exact hfib x h1 h2

theorem ScenCorrW.cellE_eq_nil_iff {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrW ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) :
    cellE ownerInfo ag G T' τ h r' q' = [] ↔ cellE ownerInfo ag G T τ h r (f q') = [] := by
  rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
  constructor
  · intro H x hx
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx
    have hl := (ownerInfo_mem_cls ag G (hs.lab q' y hq') x).1 h1
    obtain ⟨x', -, hl', hr'⟩ := hc.surjP _ x y (hP y ⟨q', hq'⟩) hl h2
    exact H x' ((mem_cellE ownerInfo ag G).2 ⟨(ownerInfo_mem_cls ag G hq' x').2 hl', hr'⟩)
  · intro H x' hx'
    obtain ⟨h1, h2⟩ := (mem_cellE ownerInfo ag G).1 hx'
    have hl := (ownerInfo_mem_cls ag G hq' x').1 h1
    exact H (f x') ((mem_cellE ownerInfo ag G).2
      ⟨(ownerInfo_mem_cls ag G (hs.lab q' y hq') _).2 (hs.lab x' y hl), hc.reachP _ x' h2⟩)

theorem ScenCorrW.cellLike_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrW ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y)
    (h : Profile S) (σ : Profile S) :
    cellLike ownerInfo ag G ε T' τ h r' q' σ = cellLike ownerInfo ag G ε T τ h r (f q') σ := by
  unfold cellLike cellMass
  rw [hc.cell_sum hs hP q' hq' h _ (fun x => x.prob * likeAt ag G ε σ τ T r x)
      (fun x hx hr => hc.fiberL _ σ y x (hP y ⟨q', hq'⟩) hx hr),
    hc.cell_sum hs hP q' hq' h Path.prob Path.prob
      (fun x hx hr => hc.fiber _ y x (hP y ⟨q', hq'⟩) hx hr)]

theorem ScenCorrW.pastsE_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrW ag G ε f P τ r r') (q' : Path T') {y : S.Y} (hq' : q'.subtree.label? = some y) :
    pastsE ownerInfo ag G T' τ r' q' = pastsE ownerInfo ag G T τ r (f q') := by
  unfold pastsE
  refine List.filter_congr fun h _ => ?_
  congr 1
  rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, hc.cellE_eq_nil_iff hs hP q' hq' h]

theorem ScenCorrW.riskZ_eodpsuw_Dec_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrW ag G ε f P τ r r') (q' : Path T') {z : S.Y}
    (hq' : q'.subtree.label? = some z) (y : S.Y) (a : S.Act y) :
    riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ r' q' y a = riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (f q') y a := by
  unfold riskZ_eodpsuw_Dec
  rw [hc.pastsE_eq hs hP q' hq']
  exact lmax_congr _ fun h _ => by
    rw [pmin_congr fun σ => hc.cellLike_eq hs hP q' hq' h _,
      pmin_congr fun σ => hc.cellLike_eq hs hP q' hq' h σ]

theorem ScenCorrW.pathSum_eq {τ : Profile S} {r : Res T} {r' : Res T'}
    (hc : ScenCorrW ag G ε f P τ r r') (q' : Path T') :
    pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') q' =
      pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (f q') := by
  refine hs.pathSum_eq _ _ (fun q' s s' y a _ hs1 hs2 => ?_)
    (fun q s hsing => riskZ_eodpsuw_eq_zero_of_single ownerInfo ag G ε τ r q s hsing) q'
  have hy := Step.label_of_actAt s' hs2
  rw [riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r _ s hs1, riskZ_eodpsuw_eq_dec ownerInfo ag G ε τ r' q' s' hs2]
  exact (hc.riskZ_eodpsuw_Dec_eq hs hP q' hy y a).symm

variable (H1 : ∀ (τ : Profile S) (r' : Res T'), ∃ r : Res T, ScenCorrW ag G ε f P τ r r')
  (H2 : ∀ (τ : Profile S) (r : Res T), ∃ r' : Res T', ScenCorrW ag G ε f P τ r r')
include H1 H2

theorem Rb_eodpsuw_eq_of_corrW (q' : Path T') :
    Rb_eodpsuw ownerInfo ag G ε T' q' = Rb_eodpsuw ownerInfo ag G ε T (f q') := by
  unfold Rb_eodpsuw
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.pathSum_eq hs hP q']
    exact le_pmax_rmax (fun τ r => pathSum ag G T (riskZ_eodpsuw ownerInfo ag G ε T τ r) (f q')) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.pathSum_eq hs hP q']
    exact le_pmax_rmax (fun τ r' => pathSum ag G T' (riskZ_eodpsuw ownerInfo ag G ε T' τ r') q') τ r'

theorem rho_eodpsuw_Dec_eq_of_corrW (q' : Path T') {z : S.Y} (hq' : q'.subtree.label? = some z) (y : S.Y)
    (a : S.Act y) :
    rho_eodpsuw_Dec ownerInfo ag G ε q' y a = rho_eodpsuw_Dec ownerInfo ag G ε (f q') y a := by
  unfold rho_eodpsuw_Dec
  apply le_antisymm
  · refine pmax_le fun τ => rmax_le fun r' => ?_
    obtain ⟨r, hc⟩ := H1 τ r'
    rw [hc.riskZ_eodpsuw_Dec_eq hs hP q' hq' y a]
    exact le_pmax_rmax (fun τ r => riskZ_eodpsuw_Dec ownerInfo ag G ε T τ r (f q') y a) τ r
  · refine pmax_le fun τ => rmax_le fun r => ?_
    obtain ⟨r', hc⟩ := H2 τ r
    rw [← hc.riskZ_eodpsuw_Dec_eq hs hP q' hq' y a]
    exact le_pmax_rmax (fun τ r' => riskZ_eodpsuw_Dec ownerInfo ag G ε T' τ r' q' y a) τ r'

theorem Rf_eodpsuw_eq_of_corrW (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodpsuw ownerInfo ag G ε T' q' = Rf_eodpsuw ownerInfo ag G ε T (f q') := by
  obtain ⟨z, hz⟩ := GTree.label?_of_isDecision hd
  rw [Rf_eodpsuw_eq_lmax ownerInfo ag G ε q' hz, Rf_eodpsuw_eq_lmax ownerInfo ag G ε (f q') (hs.lab q' z hz)]
  exact lmax_congr _ fun a _ => rho_eodpsuw_Dec_eq_of_corrW hs hP H1 H2 q' hz z a

end wcorr

/-! ### Local data with fibres, lifted along derivations -/

section wspecW
variable [DecidableEq I] (ag : OwnerMap S I) (G : Group I) (ε : Event O) [DecidablePred ε]
variable {L : GTree S O K → GTree S O K → Type}
variable (bk : ∀ {t t' : GTree S O K}, L t t' → Path t' → Path t)
variable (Good : ∀ {t t' : GTree S O K}, L t t' → Prop) (P : S.Y → Prop)

/-- the local data of a fibre correspondence for the weighted class -/
structure ReachSpecW (Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop) : Prop where
  ex : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ r' : Res t', ∃ r, Rel l r r'
  ex' : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ r : Res t, ∃ r', Rel l r r'
  root : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ σ τ : Profile S, like ag G ε σ τ t' r' = like ag G ε σ τ t r
  reachP : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (π : Profile S) (q' : Path t'), Path.reachP π r' q' = true →
    Path.reachP π r (bk l q') = true
  surjP : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (π : Profile S) (q : Path t) (y : S.Y), P y → q.subtree.label? = some y →
    Path.reachP π r q = true →
    ∃ q' : Path t', bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true
  fiber : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (π : Profile S) (y : S.Y) (x : Path t), P y → x.subtree.label? = some y →
    Path.reachP π r x = true → fiberSum (bk l) π y r' Path.prob x = x.prob
  fiberL : ∀ {t t'} (l : L t t'), t.WF → Good l → ∀ {r : Res t} {r' : Res t'}, Rel l r r' →
    ∀ (π σ τ : Profile S) (y : S.Y) (x : Path t), P y → x.subtree.label? = some y →
    Path.reachP π r x = true →
    fiberSum (bk l) π y r' (fun x' => x'.prob * likeAt ag G ε σ τ t' r' x') x =
      x.prob * likeAt ag G ε σ τ t r x

variable {ag G ε bk Good P} {Rel : ∀ {t t' : GTree S O K}, L t t' → Res t → Res t' → Prop}

namespace ReachSpecW

variable (hR : ReachSpecW ag G ε bk Good P Rel)
include hR

theorem relRes_ex : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ r' : Res T', ∃ r : Res T, Ctx.RelRes Rel h r r'
  | _, _, .outcome _, _, _, _ => ⟨(), trivial⟩
  | _, _, .here l, hwf, hg, r' => hR.ex l hwf (hg _ List.mem_cons_self) r'
  | _, _, .decision _ hc, hwf, hg, r' =>
      have ih := fun a => relRes_ex (hc a) (hwf.decision a)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hx⟩)) (r' a)
      ⟨fun a => Classical.choose (ih a), fun a => Classical.choose_spec (ih a)⟩
  | _, _, .ambiguity _ hc, hwf, hg, (i, r') =>
      have ih := fun j => relRes_ex (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r' j)
      ⟨(i, fun j => Classical.choose (ih j)), rfl, fun j => Classical.choose_spec (ih j)⟩
  | _, _, .chance _ _ hc, hwf, hg, r' =>
      have ih := fun j => relRes_ex (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r' j)
      ⟨fun j => Classical.choose (ih j), fun j => Classical.choose_spec (ih j)⟩

theorem relRes_ex' : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ r : Res T, ∃ r' : Res T', Ctx.RelRes Rel h r r'
  | _, _, .outcome _, _, _, _ => ⟨(), trivial⟩
  | _, _, .here l, hwf, hg, r => hR.ex' l hwf (hg _ List.mem_cons_self) r
  | _, _, .decision _ hc, hwf, hg, r =>
      have ih := fun a => relRes_ex' (hc a) (hwf.decision a)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨a, Ix.mem_elems _ a, hx⟩)) (r a)
      ⟨fun a => Classical.choose (ih a), fun a => Classical.choose_spec (ih a)⟩
  | _, _, .ambiguity _ hc, hwf, hg, (i, r) =>
      have ih := fun j => relRes_ex' (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j)
      ⟨(i, fun j => Classical.choose (ih j)), rfl, fun j => Classical.choose_spec (ih j)⟩
  | _, _, .chance _ _ hc, hwf, hg, r =>
      have ih := fun j => relRes_ex' (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j)
      ⟨fun j => Classical.choose (ih j), fun j => Classical.choose_spec (ih j)⟩

theorem like_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ σ τ : Profile S, like ag G ε σ τ T' r' = like ag G ε σ τ T r
  | _, _, .outcome _, _, _, _, _, _, _, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, σ, τ => hR.root l hwf (hg _ List.mem_cons_self) hrel σ τ
  | _, _, .decision y hc, hwf, hg, r, r', hrel, σ, τ => by
      show like ag G ε σ τ (.decision y _) r' = like ag G ε σ τ (.decision y _) r
      simp only [like]
      exact like_rel (hc _) (hwf.decision _)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨_, Ix.mem_elems _ _, hx⟩)) (r _) (r' _) (hrel _) σ τ
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, σ, τ => by
      obtain ⟨rfl, hrel⟩ := hrel
      exact like_rel (hc i) (hwf.ambiguity i)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨i, Ix.mem_elems _ i, hx⟩)) (r i) (r' i) (hrel i) σ τ
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, σ, τ => by
      show like ag G ε σ τ (.chance κ p _) r' = like ag G ε σ τ (.chance κ p _) r
      simp only [like]
      congr 1
      exact List.map_congr_left fun j _ =>
        congrArg (p j * ·) (like_rel (hc j) (hwf.chance.2.2 j)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j) σ τ)

theorem reachP_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (π : Profile S) (q' : Path T'),
      Path.reachP π r' q' = true → Path.reachP π r (h.back bk q') = true
  | _, _, .outcome _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .here l, hwf, hg, r, r', hrel, π, q', hq' =>
      hR.reachP l hwf (hg _ List.mem_cons_self) hrel π q' hq'
  | _, _, .decision _ _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .decision y hc, hwf, hg, r, r', hrel, π, .cons (.dec b) q', hq' => by
      simp only [Path.reachP, Bool.and_eq_true] at hq'
      have ih := reachP_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        π q' hq'.2
      exact (Bool.and_eq_true _ _).mpr ⟨hq'.1, ih⟩
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, .here, _ => rfl
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, π, .cons (.amb j) q', hq' => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachP, Bool.and_eq_true] at hq'
      show (decide (i = j) && Path.reachP π (r j) ((hc j).back bk q')) = true
      simp only [Bool.and_eq_true]
      exact ⟨hq'.1, reachP_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q' hq'.2⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, _ => rfl
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, π, .cons (.chn j) q', hq' => by
      simp only [Path.reachP, Bool.and_eq_true] at hq'
      show (decide (0 < p j) && Path.reachP π (r j) ((hc j).back bk q')) = true
      simp only [Bool.and_eq_true]
      exact ⟨hq'.1, reachP_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q' hq'.2⟩

theorem surjP_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (π : Profile S) (q : Path T) (y : S.Y), P y →
      q.subtree.label? = some y → Path.reachP π r q = true →
      ∃ q' : Path T', h.back bk q' = q ∧ q'.subtree.label? = some y ∧
        Path.reachP π r' q' = true
  | _, _, .outcome _, _, _, _, _, _, _, .here, _, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .here l, hwf, hg, r, r', hrel, π, q, y, hP, hy, hq =>
      hR.surjP l hwf (hg _ List.mem_cons_self) hrel π q y hP hy hq
  | _, _, .decision _ _, _, _, _, _, _, _, .here, _, _, hy, _ => ⟨.here, rfl, hy, rfl⟩
  | _, _, .decision y₀ hc, hwf, hg, r, r', hrel, π, .cons (.dec b) q, y, hP, hy, hq => by
      simp only [Path.reachP, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surjP_rel (hc b) (hwf.decision b)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
        π q y hP hy hq.2
      refine ⟨.cons (.dec b) q', congrArg _ hq'b, hq'y, ?_⟩
      exact (Bool.and_eq_true _ _).mpr ⟨hq.1, hq'r⟩
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, .here, _, _, hy, _ => by
      simp [GTree.label?] at hy
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, π, .cons (.amb j) q, y, hP, hy, hq => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachP, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surjP_rel (hc j) (hwf.ambiguity j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q y hP hy hq.2
      refine ⟨.cons (.amb j) q', congrArg _ hq'b, hq'y, ?_⟩
      show (decide (i = j) && Path.reachP π (r' j) q') = true
      simp only [Bool.and_eq_true]
      exact ⟨hq.1, hq'r⟩
  | _, _, .chance _ _ _, _, _, _, _, _, _, .here, _, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, π, .cons (.chn j) q, y, hP, hy, hq => by
      simp only [Path.reachP, Bool.and_eq_true] at hq
      obtain ⟨q', hq'b, hq'y, hq'r⟩ := surjP_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π q y hP hy hq.2
      refine ⟨.cons (.chn j) q', congrArg _ hq'b, hq'y, ?_⟩
      show (decide (0 < p j) && Path.reachP π (r' j) q') = true
      simp only [Bool.and_eq_true]
      exact ⟨hq.1, hq'r⟩

/-- the fibres carry the path probabilities -/
theorem fiber_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (π : Profile S) (y : S.Y) (x : Path T), P y →
      x.subtree.label? = some y → Path.reachP π r x = true →
      fiberSum (h.back bk) π y r' Path.prob x = x.prob
  | _, _, .outcome _, _, _, _, _, _, _, _, .here, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .here l, hwf, hg, r, r', hrel, π, y, x, hP, hy, hx =>
      hR.fiber l hwf (hg _ List.mem_cons_self) hrel π y x hP hy hx
  | _, _, .decision z hc, _, _, _, _, _, π, y, .here, _, hy, _ => by
      have hz : z = y := Option.some.inj hy
      subst hz
      exact fiberSum_here_of _ π z _ _ rfl (fun s q e => by cases s; cases e) rfl
  | _, _, .decision z hc, hwf, hg, r, r', hrel, π, y, .cons (.dec b) x₀, hP, hy, hx => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (fiberSum_cons_dec ((Ctx.decision z hc).back bk) (fun b q => (hc b).back bk q) rfl
        (fun _ _ => rfl) π y r' _ b x₀ hx.1).trans (fiber_rel (hc b) (hwf.decision b)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
          π y x₀ hP hy hx.2)
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, _, .here, _, hy, _ => by
      simp [GTree.label?] at hy
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, π, y, .cons (.amb j) x₀, hP, hy, hx => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (fiberSum_cons_amb ((Ctx.ambiguity κ hc).back bk) (fun j q => (hc j).back bk q) rfl
        (fun _ _ => rfl) π y (i, r') _ j x₀ hx.1).trans (fiber_rel (hc j) (hwf.ambiguity j)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
          π y x₀ hP hy hx.2)
  | _, _, .chance _ _ _, _, _, _, _, _, _, _, .here, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, π, y, .cons (.chn j) x₀, hP, hy, hx => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      refine (fiberSum_cons_chn ((Ctx.chance κ p hc).back bk) (fun j q => (hc j).back bk q) rfl
        (fun _ _ => rfl) π y r' _ j x₀ hx.1).trans ?_
      refine (fiberSum_mul_left _ π y (r' j) Path.prob (p j) x₀).trans ?_
      exact congrArg (p j * ·) (fiber_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π y x₀ hP hy hx.2)

/-- the fibres carry the probability-weighted likelihoods -/
theorem fiberL_rel : ∀ {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T'), T.WF →
    (∀ x ∈ h.locals, Good x.2.2) → ∀ (r : Res T) (r' : Res T'),
    Ctx.RelRes Rel h r r' → ∀ (π σ τ : Profile S) (y : S.Y) (x : Path T), P y →
      x.subtree.label? = some y → Path.reachP π r x = true →
      fiberSum (h.back bk) π y r' (fun x' => x'.prob * likeAt ag G ε σ τ T' r' x') x =
        x.prob * likeAt ag G ε σ τ T r x
  | _, _, .outcome _, _, _, _, _, _, _, _, _, _, .here, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .here l, hwf, hg, r, r', hrel, π, σ, τ, y, x, hP, hy, hx =>
      hR.fiberL l hwf (hg _ List.mem_cons_self) hrel π σ τ y x hP hy hx
  | _, _, .decision z hc, hwf, hg, r, r', hrel, π, σ, τ, y, .here, _, hy, _ => by
      have hz : z = y := Option.some.inj hy
      subst hz
      rw [fiberSum_here_of _ π z _ _ rfl (fun s q e => by cases s; cases e) rfl]
      show (1 : K) * likeAt ag G ε σ τ _ r' .here = 1 * likeAt ag G ε σ τ _ r .here
      rw [likeAt_here, likeAt_here, hR.like_rel (.decision z hc) hwf hg r r' hrel σ τ]
  | _, _, .decision z hc, hwf, hg, r, r', hrel, π, σ, τ, y, .cons (.dec b) x₀, hP, hy, hx => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (fiberSum_cons_dec ((Ctx.decision z hc).back bk) (fun b q => (hc b).back bk q) rfl
        (fun _ _ => rfl) π y r' _ b x₀ hx.1).trans (fiberL_rel (hc b) (hwf.decision b)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨b, Ix.mem_elems _ b, hx⟩)) (r b) (r' b) (hrel b)
          π σ τ y x₀ hP hy hx.2)
  | _, _, .ambiguity _ _, _, _, (_, _), (_, _), _, _, _, _, _, .here, _, hy, _ => by
      simp [GTree.label?] at hy
  | _, _, .ambiguity κ hc, hwf, hg, (i, r), (i', r'), hrel, π, σ, τ, y, .cons (.amb j) x₀, hP, hy,
      hx => by
      obtain ⟨rfl, hrel⟩ := hrel
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact (fiberSum_cons_amb ((Ctx.ambiguity κ hc).back bk) (fun j q => (hc j).back bk q) rfl
        (fun _ _ => rfl) π y (i, r') _ j x₀ hx.1).trans (fiberL_rel (hc j) (hwf.ambiguity j)
          (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
          π σ τ y x₀ hP hy hx.2)
  | _, _, .chance _ _ _, _, _, _, _, _, _, _, _, _, .here, _, hy, _ => by simp [GTree.label?] at hy
  | _, _, .chance κ p hc, hwf, hg, r, r', hrel, π, σ, τ, y, .cons (.chn j) x₀, hP, hy, hx => by
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      refine (fiberSum_cons_chn ((Ctx.chance κ p hc).back bk) (fun j q => (hc j).back bk q) rfl
        (fun _ _ => rfl) π y r' _ j x₀ hx.1).trans ?_
      refine (fiberSum_congr _ π y (r' j) _ (fun q => p j * (q.prob * likeAt ag G ε σ τ _ (r' j) q))
        x₀ fun q => ?_).trans ?_
      · show p j * q.prob * _ = _
        rw [mul_assoc]
        rfl
      refine (fiberSum_mul_left _ π y (r' j)
        (fun q => q.prob * likeAt ag G ε σ τ _ (r' j) q) (p j) x₀).trans ?_
      refine (congrArg (p j * ·) (fiberL_rel (hc j) (hwf.chance.2.2 j)
        (fun x hx => hg x (List.mem_flatMap.2 ⟨j, Ix.mem_elems _ j, hx⟩)) (r j) (r' j) (hrel j)
        π σ τ y x₀ hP hy hx.2)).trans ?_
      show p j * (x₀.prob * _) = p j * x₀.prob * _
      rw [mul_assoc]
      rfl

theorem scenCorrW {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
    (hg : ∀ x ∈ h.locals, Good x.2.2) {r : Res T} {r' : Res T'}
    (hrel : Ctx.RelRes Rel h r r') (τ : Profile S) :
    ScenCorrW ag G ε (h.back bk) P τ r r' where
  reachP π q' hq' := hR.reachP_rel h hwf hg r r' hrel π q' hq'
  surjP π q y hP hy hq := hR.surjP_rel h hwf hg r r' hrel π q y hP hy hq
  fiber π y x hP hy hx := hR.fiber_rel h hwf hg r r' hrel π y x hP hy hx
  fiberL π σ y x hP hy hx := hR.fiberL_rel h hwf hg r r' hrel π σ τ y x hP hy hx

variable {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hwf : T.WF)
  (hg : ∀ x ∈ h.locals, Good x.2.2) (hs : PathSpec ag G (h.back bk))
  (hP : ∀ y, Occ y T' → P y)
include hwf hg hs hP

theorem Rb_eodpsuw_eq (q' : Path T') :
    Rb_eodpsuw ownerInfo ag G ε T' q' = Rb_eodpsuw ownerInfo ag G ε T (h.back bk q') :=
  Rb_eodpsuw_eq_of_corrW hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrW h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrW h hwf hg hrel τ⟩) q'

theorem Rf_eodpsuw_eq (q' : Path T') (hd : q'.subtree.isDecision = true) :
    Rf_eodpsuw ownerInfo ag G ε T' q' = Rf_eodpsuw ownerInfo ag G ε T (h.back bk q') :=
  Rf_eodpsuw_eq_of_corrW hs hP
    (fun τ r' => let ⟨r, hrel⟩ := hR.relRes_ex h hwf hg r'
      ⟨r, hR.scenCorrW h hwf hg hrel τ⟩)
    (fun τ r => let ⟨r', hrel⟩ := hR.relRes_ex' h hwf hg r
      ⟨r', hR.scenCorrW h hwf hg hrel τ⟩) q' hd

end ReachSpecW

/-- the prefix correspondence along a derivation from the local data -/
theorem Ctx.pathSpec {T T' : GTree S O K} (h : Ctx (SigHom.id S) L T T') (hT : T.WF)
    (hlab : ∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → ∀ (q' : Path t') (y : S.Y),
      q'.subtree.label? = some y → (bk l q').subtree.label? = some y)
    (hcorr : ∀ {t t'} (l : L t t'), ⟨t, t', l⟩ ∈ h.locals → t.WF → ∀ q' : Path t',
      Corr (PrefixCorr ag G (bk l) fun _ _ => True) (ZeroPrefix ag G) (ZeroPrefix' ag G)
        (bk l q').prefixes q'.prefixes) :
    PathSpec (K := K) ag G (h.back bk) where
  lab := Ctx.back_label bk h hlab
  corr := Ctx.corr_prefixes ag G bk (fun _ _ => True) (fun _ => False) (fun _ => False) h
    (fun _ _ _ _ _ => trivial) (fun l hl hwf _ _ => hcorr l hl hwf) hT (UniqM.false T)
    (UniqM.false T')

end wspecW

/-! ### (ICT) for eodpsuw and eodpsuw.t -/

/-- an ambiguity-free tree has a single resolution -/
theorem GTree.res_eq_of_ambFree : ∀ {t : GTree S O K}, t.ambFree = true → ∀ r₁ r₂ : Res t, r₁ = r₂
  | .outcome _, _, r₁, r₂ => Subsingleton.elim (α := Unit) r₁ r₂
  | .decision _ _, h, r₁, r₂ =>
      funext fun a => GTree.res_eq_of_ambFree (GTree.ambFree_decision h a) _ _
  | .ambiguity _ _, h, _, _ => by simp [GTree.ambFree] at h
  | .chance _ _ _, h, r₁, r₂ =>
      funext fun i => GTree.res_eq_of_ambFree (GTree.ambFree_chance h i) _ _

theorem sum_filter_pos_mul {α : Type} (l : List α) (p : α → K) (hp : ∀ k, 0 ≤ p k) (F : α → K) :
    ((l.filter fun k => decide (0 < p k)).map fun k => p k * F k).sum =
      (l.map fun k => p k * F k).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : 0 < p a
    · simp [ha, ih]
    · have h0 : p a = 0 := le_antisymm (not_lt.1 ha) (hp a)
      simp [ih, h0]

theorem sum_filter_pos {α : Type} (l : List α) (p : α → K) (hp : ∀ k, 0 ≤ p k) :
    ((l.filter fun k => decide (0 < p k)).map p).sum = (l.map p).sum := by
  have := sum_filter_pos_mul l p hp fun _ => 1
  simpa using this

theorem exists_pos_of_sum_eq_one {α : Type} (l : List α) (p : α → K) (h : (l.map p).sum = 1) :
    ∃ k ∈ l, 0 < p k := by
  by_contra hc
  simp only [not_exists, not_and, not_lt] at hc
  have : (l.map p).sum ≤ (l.map fun _ => (0 : K)).sum := List.sum_le_sum fun k hk => hc k hk
  simp only [List.map_const', List.sum_replicate, smul_zero] at this
  linarith

section ictlocal
variable [DecidableEq I] {ι κ : Ix} (ag : (S.addLabel (Ix.opt ι)).Y → I) (G : Group I)
  (ε : Event O) [DecidablePred ε]

/-- the scenario relation of (ICT): the `k`-th copy is resolved as the `k`-th branch of the
pulled chance node, and the copies of the other actions' subtrees alike -/
def ICTdec.Rel : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K}, ICTdec ι κ t t' → Res t → Res t' → Prop
  | _, _, .pull _ _ _, r, r' => (∀ k, r none k = r' k none) ∧ ∀ k i, r (some i) = r' k (some i)

variable {p : κ.T → K} {inner : κ.T → GTree (S.addLabel (.opt ι)) O K}
  {other : ι.T → GTree (S.addLabel (.opt ι)) O K}

/-- related scenarios have the same likelihood at the root -/
theorem ICTdec.like_rel (hsum : (κ.elems.map p).sum = 1)
    (r : Res ((.decision none fun a => Option.elim a (.chance κ p inner) other :
      GTree (S.addLabel (.opt ι)) O K)))
    (r' : Res ((.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other :
      GTree (S.addLabel (.opt ι)) O K)))
    (h1 : ∀ k, r none k = r' k none) (h2 : ∀ k i, r (some i) = r' k (some i))
    (σ τ : Profile (S.addLabel (.opt ι))) :
    like ag G ε σ τ ((.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other :
        GTree (S.addLabel (.opt ι)) O K)) r' =
      like ag G ε σ τ ((.decision none fun a => Option.elim a (.chance κ p inner) other :
        GTree (S.addLabel (.opt ι)) O K)) r := by
  simp only [like]
  generalize (if ag none ∈ G then σ none else τ none) = a
  cases a with
  | none =>
    show (κ.elems.map fun k => p k * like ag G ε σ τ (inner k) (r' k none)).sum =
      (κ.elems.map fun k => p k * like ag G ε σ τ (inner k) (r none k)).sum
    simp only [h1]
  | some i =>
    show (κ.elems.map fun k => p k * like ag G ε σ τ (other i) (r' k (some i))).sum =
      like ag G ε σ τ (other i) (r (some i))
    simp only [← h2]
    rw [List.sum_map_mul_right, hsum, one_mul]

variable (p inner other)

/-- the fibre over the decision node: its copies behind positive branches -/
theorem ICTdec.fiber_here (π : Profile (S.addLabel (.opt ι)))
    (r' : Res ((.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other :
      GTree (S.addLabel (.opt ι)) O K)))
    (g : Path ((.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other :
      GTree (S.addLabel (.opt ι)) O K)) → K) :
    fiberSum (ICTdec.bk (.pull p inner other)) π none r' g .here =
      ((κ.elems.filter fun k => decide (0 < p k)).map fun k => g (.cons (.chn k) .here)).sum := by
  unfold fiberSum
  have hinj : Function.Injective fun k : κ.T =>
      (Path.cons (t := (.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other :
        GTree (S.addLabel (.opt ι)) O K)) (.chn k) .here) := fun k₁ k₂ e => by
    have := (Path.cons.inj e).1
    cases this
    rfl
  have hperm : ((reachLab π none r').filter fun x' =>
        decide (ICTdec.bk (.pull p inner other) x' = .here)).Perm
      ((κ.elems.filter fun k => decide (0 < p k)).map fun k => .cons (.chn k) .here) := by
    refine (List.perm_ext_iff_of_nodup ((reachLab_nodup π none r').filter _)
      (((Ix.elems_nodup κ).filter _).map hinj)).2 fun x' => ?_
    rw [List.mem_filter, List.mem_map, mem_reachLab]
    constructor
    · rintro ⟨⟨hl, hr⟩, e⟩
      cases x' with
      | here => simp [GTree.label?] at hl
      | cons s q =>
        cases s with
        | chn k =>
          cases q with
          | here =>
            simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hr
            exact ⟨k, List.mem_filter.2 ⟨Ix.mem_elems _ k, decide_eq_true hr.1⟩, rfl⟩
          | cons s q =>
            cases s with
            | dec a =>
              have e' := of_decide_eq_true e
              cases e'
    · rintro ⟨k, hk, rfl⟩
      have hk' : 0 < p k := of_decide_eq_true (List.mem_filter.1 hk).2
      refine ⟨⟨rfl, ?_⟩, decide_eq_true rfl⟩
      show (decide (0 < p k) && true) = true
      simp [hk']
  rw [(hperm.map g).sum_eq, List.map_map]
  rfl

/-- the fibre over a position in the copied subtree of an other action: its copies behind
positive branches -/
theorem ICTdec.fiber_other (π : Profile (S.addLabel (.opt ι))) (y : (S.addLabel (.opt ι)).Y)
    (r' : Res ((.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other :
      GTree (S.addLabel (.opt ι)) O K)))
    (g : Path ((.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other :
      GTree (S.addLabel (.opt ι)) O K)) → K) (i : ι.T) (x₁ : Path (other i))
    (hy : x₁.subtree.label? = some y) (hπ : π none = some i)
    (hr : ∀ k, 0 < p k → Path.reachP π (r' k (some i)) x₁ = true) :
    fiberSum (ICTdec.bk (.pull p inner other)) π y r' g
        (Path.cons (t := (.decision none fun a => Option.elim a (.chance κ p inner) other :
          GTree (S.addLabel (.opt ι)) O K)) (.dec (some i)) x₁) =
      ((κ.elems.filter fun k => decide (0 < p k)).map fun k =>
        g (.cons (.chn k) (Path.cons (t := (.decision none fun a => Option.elim a (inner k) other :
          GTree (S.addLabel (.opt ι)) O K)) (.dec (some i)) x₁))).sum := by
  unfold fiberSum
  have hinj : Function.Injective fun k : κ.T =>
      (Path.cons (t := (.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other :
        GTree (S.addLabel (.opt ι)) O K)) (.chn k)
        (Path.cons (t := (.decision none fun a => Option.elim a (inner k) other :
          GTree (S.addLabel (.opt ι)) O K)) (.dec (some i)) x₁)) := fun k₁ k₂ e => by
    have := (Path.cons.inj e).1
    cases this
    rfl
  have hperm : ((reachLab π y r').filter fun x' =>
        decide (ICTdec.bk (.pull p inner other) x' =
          Path.cons (t := (.decision none fun a => Option.elim a (.chance κ p inner) other :
            GTree (S.addLabel (.opt ι)) O K)) (.dec (some i)) x₁)).Perm
      ((κ.elems.filter fun k => decide (0 < p k)).map fun k =>
        .cons (.chn k) (Path.cons (t := (.decision none fun a => Option.elim a (inner k) other :
          GTree (S.addLabel (.opt ι)) O K)) (.dec (some i)) x₁)) := by
    refine (List.perm_ext_iff_of_nodup ((reachLab_nodup π y r').filter _)
      (((Ix.elems_nodup κ).filter _).map hinj)).2 fun x' => ?_
    rw [List.mem_filter, List.mem_map, mem_reachLab]
    constructor
    · rintro ⟨⟨hl, hr'⟩, e⟩
      have e' := of_decide_eq_true e
      cases x' with
      | here => cases e'
      | cons s q =>
        cases s with
        | chn k =>
          cases q with
          | here => cases e'
          | cons s q =>
            cases s with
            | dec a =>
              obtain ⟨e1, e2⟩ := Path.cons.inj e'
              cases e1
              cases (eq_of_heq e2)
              simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hr'
              exact ⟨k, List.mem_filter.2 ⟨Ix.mem_elems _ k, decide_eq_true hr'.1⟩, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have hk' : 0 < p k := of_decide_eq_true (List.mem_filter.1 hk).2
      refine ⟨⟨hy, ?_⟩, decide_eq_true rfl⟩
      show (decide (0 < p k) && (decide (π none = some i) && Path.reachP π (r' k (some i)) x₁)) = true
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨decide_eq_true hk', decide_eq_true hπ, hr k hk'⟩
  rw [(hperm.map g).sum_eq, List.map_map]
  rfl

variable {p inner other}

theorem ICTdec.reachP_local : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : ICTdec ι κ t t')
    {r : Res t} {r' : Res t'}, ICTdec.Rel l r r' → ∀ (π : Profile _) (q' : Path t'),
    Path.reachP π r' q' = true → Path.reachP π r (ICTdec.bk l q') = true := by
  intro t t' l r r' hrel π q' hq'
  cases l with
  | pull p inner other =>
    obtain ⟨h1, h2⟩ := hrel
    cases q' with
    | here => rfl
    | cons s q₂ =>
      cases s with
      | chn k =>
        obtain ⟨hk, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
        cases q₂ with
        | here => rfl
        | cons s q₃ =>
          cases s with
          | dec a =>
            obtain ⟨ha, hq'⟩ := (Bool.and_eq_true _ _).mp hq'
            refine (Bool.and_eq_true _ _).mpr ⟨ha, ?_⟩
            cases a with
            | none =>
              show (decide (0 < p k) && Path.reachP π (r none k) q₃) = true
              rw [h1 k]
              exact (Bool.and_eq_true _ _).mpr ⟨hk, hq'⟩
            | some i =>
              show Path.reachP π (r (some i)) q₃ = true
              rw [h2 k i]
              exact hq'

theorem ICTdec.surjP_local : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : ICTdec ι κ t t'),
    t.WF → ∀ {r : Res t} {r' : Res t'}, ICTdec.Rel l r r' → ∀ (π : Profile _) (q : Path t) (y : _),
    q.subtree.label? = some y → Path.reachP π r q = true →
    ∃ q' : Path t', ICTdec.bk l q' = q ∧ q'.subtree.label? = some y ∧ Path.reachP π r' q' = true := by
  intro t t' l hwf r r' hrel π q y hy hq
  cases l with
  | pull p inner other =>
    obtain ⟨h1, h2⟩ := hrel
    have hc := (hwf.decision none).chance
    obtain ⟨k₀, -, hk₀⟩ := exists_pos_of_sum_eq_one κ.elems p hc.2.1
    cases q with
    | here =>
      refine ⟨.cons (.chn k₀) .here, rfl, hy, ?_⟩
      show (decide (0 < p k₀) && true) = true
      simp [hk₀]
    | cons s q₁ =>
      cases s with
      | dec a =>
        simp only [Path.reachP, Bool.and_eq_true] at hq
        cases a with
        | none =>
          cases q₁ with
          | here =>
            change (GTree.chance κ p inner).label? = some y at hy
            simp [GTree.label?] at hy
          | cons s q₂ =>
            cases s with
            | chn k =>
              have h3 := hq.2
              obtain ⟨hk, h3⟩ := (Bool.and_eq_true _ _).mp h3
              rw [h1 k] at h3
              exact ⟨.cons (.chn k) (Path.cons
                (t := (.decision none fun a => Option.elim a (inner k) other :
                  GTree (S.addLabel (.opt ι)) O K)) (.dec none) q₂), rfl, hy,
                (Bool.and_eq_true _ _).mpr ⟨hk, (Bool.and_eq_true _ _).mpr ⟨hq.1, h3⟩⟩⟩
        | some i =>
          have h3 := hq.2
          rw [h2 k₀ i] at h3
          exact ⟨.cons (.chn k₀) (Path.cons
            (t := (.decision none fun a => Option.elim a (inner k₀) other :
              GTree (S.addLabel (.opt ι)) O K)) (.dec (some i)) q₁), rfl, hy,
            (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hk₀, (Bool.and_eq_true _ _).mpr ⟨hq.1, h3⟩⟩⟩

/-- the fibres: over the decision node its copies (weights `p k`), over a position in a
branch of the chance node its single copy, over a position in an other action's subtree its
copies (weights `p k`) -/
theorem ICTdec.fiber_local (g' : Res ((.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other : GTree (S.addLabel (.opt ι)) O K)) → Path ((.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other : GTree (S.addLabel (.opt ι)) O K)) → K)
    (g : Res ((.decision none fun a => Option.elim a (.chance κ p inner) other : GTree (S.addLabel (.opt ι)) O K)) → Path ((.decision none fun a => Option.elim a (.chance κ p inner) other : GTree (S.addLabel (.opt ι)) O K)) → K)
    (hhere : ∀ (r : Res ((.decision none fun a => Option.elim a (.chance κ p inner) other :
        GTree (S.addLabel (.opt ι)) O K)))
      (r' : Res ((.chance κ p fun k => .decision none fun a => Option.elim a (inner k) other :
        GTree (S.addLabel (.opt ι)) O K))), ICTdec.Rel (.pull p inner other) r r' →
      ((κ.elems.filter fun k => decide (0 < p k)).map fun k => g' r' (.cons (.chn k) .here)).sum =
        g r .here)
    (hinner : ∀ r r' k (x₂ : Path (inner k)), ICTdec.Rel (.pull p inner other) r r' →
      g' r' (.cons (.chn k) (Path.cons (t := (.decision none fun a => Option.elim a (inner k) other :
          GTree (S.addLabel (.opt ι)) O K)) (.dec none) x₂)) =
        g r (Path.cons (t := (.decision none fun a => Option.elim a (.chance κ p inner) other :
          GTree (S.addLabel (.opt ι)) O K)) (.dec none) (.cons (.chn k) x₂)))
    (hother : ∀ r r' i (x₁ : Path (other i)), ICTdec.Rel (.pull p inner other) r r' →
      ((κ.elems.filter fun k => decide (0 < p k)).map fun k =>
        g' r' (.cons (.chn k) (Path.cons (t := (.decision none fun a => Option.elim a (inner k) other :
          GTree (S.addLabel (.opt ι)) O K)) (.dec (some i)) x₁))).sum =
        g r (Path.cons (t := (.decision none fun a => Option.elim a (.chance κ p inner) other :
          GTree (S.addLabel (.opt ι)) O K)) (.dec (some i)) x₁))
    {r r'} (hrel : ICTdec.Rel (.pull p inner other) r r') (π : Profile _) (y : _) (x : Path _)
    (hy : x.subtree.label? = some y) (hx : Path.reachP π r x = true) :
    fiberSum (ICTdec.bk (.pull p inner other)) π y r' (g' r') x = g r x := by
  obtain ⟨h1, h2⟩ := hrel
  cases x with
  | here =>
    have hyn : y = none := (Option.some.inj hy).symm
    subst hyn
    rw [ICTdec.fiber_here p inner other π r' (g' r')]
    exact hhere r r' ⟨h1, h2⟩
  | cons s x₁ =>
    cases s with
    | dec a =>
      simp only [Path.reachP, Bool.and_eq_true, decide_eq_true_eq] at hx
      cases a with
      | none =>
        cases x₁ with
        | here =>
          change (GTree.chance κ p inner).label? = some y at hy
          simp [GTree.label?] at hy
        | cons s x₂ =>
          cases s with
          | chn k =>
            obtain ⟨hk, hx₂⟩ := (Bool.and_eq_true _ _).mp hx.2
            rw [h1 k] at hx₂
            refine (fiberSum_of_unique _ π y r' (g' r') _ (.cons (.chn k) (Path.cons
              (t := (.decision none fun a => Option.elim a (inner k) other :
                GTree (S.addLabel (.opt ι)) O K)) (.dec none) x₂))
              (mem_reachLab.2 ⟨hy, ?_⟩) rfl ?_).trans (hinner r r' k x₂ ⟨h1, h2⟩)
            · show (decide (0 < p k) && (decide (π none = none) && Path.reachP π (r' k none) x₂)) = true
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨of_decide_eq_true hk, hx.1, hx₂⟩
            · intro x' _ e'
              cases x' with
              | here => cases e'
              | cons s q =>
                cases s with
                | chn k' =>
                  cases q with
                  | here => cases e'
                  | cons s q =>
                    cases s with
                    | dec a' =>
                      cases a' with
                      | some i => cases e'
                      | none =>
                        obtain ⟨-, e2⟩ := Path.cons.inj e'
                        obtain ⟨e3, e4⟩ := Path.cons.inj (eq_of_heq e2)
                        cases e3
                        cases (eq_of_heq e4)
                        rfl
      | some i =>
        rw [ICTdec.fiber_other p inner other π y r' (g' r') i x₁ hy hx.1
          (fun k _ => by rw [← h2 k i]; exact hx.2)]
        exact hother r r' i x₁ ⟨h1, h2⟩

theorem ICTdec.reachSpecW :
    ReachSpecW (K := K) ag G ε ICTdec.bk (fun l => ICTdec.Admissible l) (fun _ => True)
      (ICTdec.Rel (ι := ι) (κ := κ)) where
  ex := by
    intro t t' l _ hg r'
    cases l with
    | pull p inner other =>
      refine ⟨fun a => match a with
        | none => fun k => r' k none
        | some i => r' κ.default (some i), fun _ => rfl, fun k i => ?_⟩
      exact GTree.res_eq_of_ambFree (hg i) _ _
  ex' := by
    intro t t' l _ _ r
    cases l with
    | pull p inner other =>
      exact ⟨fun k a => match a with
        | none => r none k
        | some i => r (some i), fun _ => rfl, fun _ _ => rfl⟩
  root := by
    intro t t' l hwf _ r r' hrel σ τ
    cases l with
    | pull p inner other =>
      exact ICTdec.like_rel ag G ε (hwf.decision none).chance.2.1 r r' hrel.1 hrel.2 σ τ
  reachP l _ _ _ _ hrel π q' hq' := ICTdec.reachP_local l hrel π q' hq'
  surjP l hwf _ _ _ hrel π q y _ hy hq := ICTdec.surjP_local l hwf hrel π q y hy hq
  fiber := by
    intro t t' l hwf _ r r' hrel π y x _ hy hx
    cases l with
    | pull p inner other =>
      have hc := (hwf.decision none).chance
      refine ICTdec.fiber_local (g' := fun _ q => q.prob) (g := fun _ q => q.prob)
        (fun r r' _ => ?_) (fun r r' k x₂ _ => rfl) (fun r r' i x₁ _ => ?_) hrel π y x hy hx
      · show ((κ.elems.filter fun k => decide (0 < p k)).map fun k => p k * 1).sum = 1
        simp only [mul_one]
        rw [sum_filter_pos κ.elems p hc.1, hc.2.1]
      · show ((κ.elems.filter fun k => decide (0 < p k)).map fun k => p k * x₁.prob).sum = x₁.prob
        rw [List.sum_map_mul_right, sum_filter_pos κ.elems p hc.1, hc.2.1, one_mul]
  fiberL := by
    intro t t' l hwf _ r r' hrel π σ τ y x _ hy hx
    cases l with
    | pull p inner other =>
      have hc := (hwf.decision none).chance
      refine ICTdec.fiber_local (g' := fun r' q => q.prob * likeAt ag G ε σ τ _ r' q)
        (g := fun r q => q.prob * likeAt ag G ε σ τ _ r q)
        (fun r r' hrel' => ?_) (fun r r' k x₂ hrel' => ?_) (fun r r' i x₁ hrel' => ?_)
        hrel π y x hy hx
      · show ((κ.elems.filter fun k => decide (0 < p k)).map fun k =>
            p k * 1 * like ag G ε σ τ _ (r' k)).sum = 1 * like ag G ε σ τ _ r
        rw [← ICTdec.like_rel ag G ε hc.2.1 r r' hrel'.1 hrel'.2 σ τ]
        simp only [mul_one, one_mul]
        rw [sum_filter_pos_mul κ.elems p hc.1 fun k => like ag G ε σ τ _ (r' k)]
        rfl
      · show p k * x₂.prob * likeAt ag G ε σ τ (inner k) (r' k none) x₂ =
          p k * x₂.prob * likeAt ag G ε σ τ (inner k) (r none k) x₂
        rw [hrel'.1 k]
      · show ((κ.elems.filter fun k => decide (0 < p k)).map fun k =>
            p k * x₁.prob * likeAt ag G ε σ τ (other i) (r' k (some i)) x₁).sum =
          x₁.prob * likeAt ag G ε σ τ (other i) (r (some i)) x₁
        have e : ∀ k, p k * x₁.prob * likeAt ag G ε σ τ (other i) (r' k (some i)) x₁ =
            p k * (x₁.prob * likeAt ag G ε σ τ (other i) (r (some i)) x₁) := fun k => by
          rw [← hrel'.2 k i]
          ring
        simp only [e]
        rw [List.sum_map_mul_right, sum_filter_pos κ.elems p hc.1, hc.2.1, one_mul]

theorem ICTdec.lab_local : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : ICTdec ι κ t t')
    (q' : Path t') (y : (S.addLabel (.opt ι)).Y), q'.subtree.label? = some y →
    (ICTdec.bk l q').subtree.label? = some y := by
  intro t t' l q' y hy
  cases l with
  | pull p inner other =>
    cases q' with
    | here => simp [GTree.label?] at hy
    | cons s q =>
      cases s with
      | chn k =>
        cases q with
        | here => exact hy
        | cons s q =>
          cases s with
          | dec a => cases a <;> exact hy

theorem ICTdec.corr_local : ∀ {t t' : GTree (S.addLabel (.opt ι)) O K} (l : ICTdec ι κ t t')
    (q' : Path t'), Corr (PrefixCorr ag G (ICTdec.bk l) fun _ _ => True) (ZeroPrefix ag G)
      (ZeroPrefix' ag G) (ICTdec.bk l q').prefixes q'.prefixes := by
  intro t t' l q'
  cases l with
  | pull p inner other =>
    cases q' with
    | here => exact .nil
    | cons s q =>
      cases s with
      | chn k =>
        cases q with
        | here => exact .skip' rfl .nil
        | cons s q =>
          cases s with
          | dec a =>
            refine .skip' rfl (.keep ⟨rfl, rfl, rfl, trivial⟩ ?_)
            cases a with
            | none =>
              refine .skip (Or.inl rfl) ?_
              refine (Corr.map_refl (K := fun a b =>
                  PrefixCorr ag G (ICTdec.bk (.pull p inner other)) (fun _ _ => True)
                    ⟨.cons (.dec none) a.1, a.2⟩ ⟨.cons (.chn k) b.1, b.2⟩)
                (Z := ZeroPrefix ag G) (Z' := ZeroPrefix' ag G) q.prefixes _ _ ?_).map _ _
                (fun a b h => h) (fun x hx => hx) (fun x hx => hx)
              exact fun x _ => ⟨rfl, rfl, rfl, trivial⟩
            | some i =>
              refine (Corr.map_refl (K := fun a b =>
                  PrefixCorr ag G (ICTdec.bk (.pull p inner other)) (fun _ _ => True)
                    a ⟨.cons (.chn k) b.1, b.2⟩)
                (Z := ZeroPrefix ag G) (Z' := ZeroPrefix' ag G) q.prefixes _ _ ?_).map_right' _
                (fun a b h => h) (fun x hx => hx)
              exact fun x _ => ⟨rfl, rfl, rfl, trivial⟩

end ictlocal

/-- **eodpsuw satisfies (ICT)** -/
theorem eodpsuw_ICT : (eodpsuw (ownerInfos K)).ICT := by
  intro I O _ S ι κ ag T T' hT _ h ε _ G _ hadm q'
  have hs : PathSpec ag G (h.back ICTdec.bk) :=
    Ctx.pathSpec (bk := ICTdec.bk) h hT (fun l _ => ICTdec.lab_local l)
      (fun l _ _ => ICTdec.corr_local ag G l)
  exact ⟨fun _ => (ICTdec.reachSpecW ag G ε).Rb_eodpsuw_eq h hT hadm hs (fun _ _ => trivial) q',
    fun hd => (ICTdec.reachSpecW ag G ε).Rf_eodpsuw_eq h hT hadm hs (fun _ _ => trivial) q' hd⟩

/-- (ICT) keeps the nesting: the copies of the decision node carry its label, and below them
lie the same labels -/
theorem ICTdec.nestKeep {ι κ : Ix} {P : (S.addLabel (.opt ι)).Y → Prop}
    {t t' : GTree (S.addLabel (.opt ι)) O K} (l : ICTdec ι κ t t') : NestKeep P t t' := by
  cases l with
  | pull p inner other =>
    refine ⟨fun z _ => ?_, fun u v _ _ => ?_⟩
    · rw [GTree.mem_decLabels_optDec, GTree.mem_decLabels_chance, GTree.mem_decLabels_chance]
      constructor
      · rintro (h | ⟨k, hk⟩ | ⟨i, hi⟩)
        · exact ⟨κ.default, GTree.mem_decLabels_optDec.2 (Or.inl h)⟩
        · exact ⟨k, GTree.mem_decLabels_optDec.2 (Or.inr (Or.inl hk))⟩
        · exact ⟨κ.default, GTree.mem_decLabels_optDec.2 (Or.inr (Or.inr ⟨i, hi⟩))⟩
      · rintro ⟨k, hk⟩
        rcases GTree.mem_decLabels_optDec.1 hk with h | hk | ⟨i, hi⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨k, hk⟩)
        · exact Or.inr (Or.inr ⟨i, hi⟩)
    · rw [GTree.mem_nestPairs_optDec, GTree.mem_nestPairs_chance, GTree.mem_decLabels_chance,
        GTree.mem_nestPairs_chance]
      constructor
      · rintro (⟨hu, ⟨k, hk⟩ | ⟨i, hi⟩⟩ | ⟨k, hk⟩ | ⟨i, hi⟩)
        · exact ⟨k, GTree.mem_nestPairs_optDec.2 (Or.inl ⟨hu, Or.inl hk⟩)⟩
        · exact ⟨κ.default, GTree.mem_nestPairs_optDec.2 (Or.inl ⟨hu, Or.inr ⟨i, hi⟩⟩)⟩
        · exact ⟨k, GTree.mem_nestPairs_optDec.2 (Or.inr (Or.inl hk))⟩
        · exact ⟨κ.default, GTree.mem_nestPairs_optDec.2 (Or.inr (Or.inr ⟨i, hi⟩))⟩
      · rintro ⟨k, hk⟩
        rcases GTree.mem_nestPairs_optDec.1 hk with ⟨hu, hk | ⟨i, hi⟩⟩ | hk | ⟨i, hi⟩
        · exact Or.inl ⟨hu, Or.inl ⟨k, hk⟩⟩
        · exact Or.inl ⟨hu, Or.inr ⟨i, hi⟩⟩
        · exact Or.inr (Or.inl ⟨k, hk⟩)
        · exact Or.inr (Or.inr ⟨i, hi⟩)

/-- the atom closure keeps (ICT) -/
theorem RF.atomClosure_ICT (R : RF K) (hR : R.ICT) : R.atomClosure.ICT := by
  intro I O _ S ι κ ag T T' hT hT' h ε _ G hc hadm q
  have hS : atomSets ag T G = atomSets ag T' G :=
    atomSets_eq_of_nestKeep (Ctx.nestKeep _ h fun l _ => ICTdec.nestKeep l.2.2)
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · apply R.atomClosure_Rb_eq_of (S := S.addLabel (.opt ι)) ag G ε hS
    intro M _
    exact (hR S ι κ (agFict ag M) hT hT' h ε {none} hc hadm q).1 hq
  · apply R.atomClosure_Rf_eq_of (S := S.addLabel (.opt ι)) ag G ε hS
    intro M _
    exact (hR S ι κ (agFict ag M) hT hT' h ε {none} hc hadm q).2 hq

/-- **eodpsuw.t satisfies (ICT)** -/
theorem eodpsuw_t_ICT : (eodpsuw_t K).ICT := RF.atomClosure_ICT _ eodpsuw_ICT

/-! ### (IAT) chance part and (FIU) for the atom closures -/

/-- the chance part of (IAT) keeps the nesting: the copies of the chance node have the same
subtrees -/
theorem IATchn.nestKeep {P : S.Y → Prop} {t t' : GTree S O K} (l : IATchn t t') : NestKeep P t t' := by
  cases l with
  | pull ι κ p inner other =>
    refine ⟨fun z _ => ?_, fun u v _ _ => ?_⟩
    · rw [GTree.mem_decLabels_chance, GTree.mem_decLabels_ambiguity]
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | none =>
          obtain ⟨k, hk⟩ := GTree.mem_decLabels_ambiguity.1 hj
          exact ⟨k, GTree.mem_decLabels_chance.2 ⟨none, hk⟩⟩
        | some i => exact ⟨κ.default, GTree.mem_decLabels_chance.2 ⟨some i, hj⟩⟩
      · rintro ⟨k, hk⟩
        obtain ⟨j, hj⟩ := GTree.mem_decLabels_chance.1 hk
        cases j with
        | none => exact ⟨none, GTree.mem_decLabels_ambiguity.2 ⟨k, hj⟩⟩
        | some i => exact ⟨some i, hj⟩
    · rw [GTree.mem_nestPairs_chance, GTree.mem_nestPairs_ambiguity]
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | none =>
          obtain ⟨k, hk⟩ := GTree.mem_nestPairs_ambiguity.1 hj
          exact ⟨k, GTree.mem_nestPairs_chance.2 ⟨none, hk⟩⟩
        | some i => exact ⟨κ.default, GTree.mem_nestPairs_chance.2 ⟨some i, hj⟩⟩
      · rintro ⟨k, hk⟩
        obtain ⟨j, hj⟩ := GTree.mem_nestPairs_chance.1 hk
        cases j with
        | none => exact ⟨none, GTree.mem_nestPairs_ambiguity.2 ⟨k, hj⟩⟩
        | some i => exact ⟨some i, hj⟩

/-- the atom closure keeps the chance part of (IAT) -/
theorem RF.atomClosure_IATchn (R : RF K) (hR : R.IATchn) : R.atomClosure.IATchn :=
  R.atomClosure_InvariantUnder (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ _ _ h _ => atomSets_eq_of_nestKeep
      (Ctx.nestKeep _ h fun l _ => IATchn.nestKeep l.2.2)) hR

/-- **eodpsuw.t satisfies the chance part of (IAT)** -/
theorem eodpsuw_t_IATchn : (eodpsuw_t K).IATchn := RF.atomClosure_IATchn _ eodpsuw_IATchn

/-- **eodpsuw.t satisfies (IAT)** -/
theorem eodpsuw_t_IAT : (eodpsuw_t K).IAT := ⟨eodpsuw_t_IATchn, eodpsuw_t_IATdec⟩

/-- odrsuw.t satisfies the chance part of (IAT) as well (same argument) -/
theorem odrsuw_t_IATchn : (odrsuw_t K).IATchn := RF.atomClosure_IATchn _ odrsuw_IATchn

/-- **eodpsuw.t satisfies (FIU)**: every fictitious group's value is the same at positions with
one label (`Rf_eodpsuw_ownerInfo_congr`) -/
theorem eodpsuw_t_FIU : (eodpsuw_t K).FIU := by
  intro I O _ S ag T _ ε _ i y p q hp hq _
  exact Finset.sup'_congr ⟨∅, empty_mem_atomSets ag T {i}⟩ rfl fun M _ =>
    Rf_eodpsuw_ownerInfo_congr (agFict ag M) {none} ε hp hq

end Responsibility
