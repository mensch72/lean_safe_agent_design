import Responsibility.Results.NSR_odrsuw
import Responsibility.Results.Variant_odrsuw_g
import Responsibility.Results.Subself

set_option linter.unusedSectionVars false

/-!
# The (NUR) correction

The original variants obtain (NUR) by measuring responsibility relative to the group's best
strategy.  Applied *after* a closure such as variants 7 or 10, the only place for such a
correction is the global one: subtract from the backward responsibility the *unavoidable*
responsibility `c = min over the group's strategies of the max value among the outcomes
possible under the strategy`, and cut at `0`:

`R′_b(o) = max (R_b(o) − c, 0)`,  `R′_f = R_f`.

`R′` satisfies (NUR) by construction (`nurCorrect_NUR`), and it inherits the axioms that
only rename agents or groups without changing the possible-outcome structure: (OwnOnly),
(IGC), (Anon).  By `no_GSM_IGC_IND_NUR_NRV` it cannot keep (GSM), (IGC), (IND), (NRV) and the
chain together; the prototype (`prototype/nur_correction.py`) shows that (GSM), (MBF), (PAM)
and, for variant 10, (NRV) are lost.  The invariance axioms that change the tree ((IOAci),
(IAT), (IND), (IST), (ICPs), (INA), (INP)) transfer as well, through a correspondence of the
possible-outcome structures across the rewrites (`Results/NURtransfer.lean`).
-/

namespace Responsibility

variable {I O : Type} [DecidableEq I] {S : Sig} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the outcome positions possible under a profile of the group -/
def possibleOutcomes (ag : OwnerMap S I) (G : Group I) (T : GTree S O K) (σ : Profile S) : List (Path T) :=
  (Path.all T).filter fun q => q.subtree.isOutcome && q.follows ag G σ

theorem mem_possibleOutcomes {ag : OwnerMap S I} {G : Group I} {T : GTree S O K} {σ : Profile S}
    {q : Path T} (hq : q.subtree.isOutcome = true) (hf : q.follows ag G σ = true) :
    q ∈ possibleOutcomes ag G T σ := by
  simp only [possibleOutcomes, List.mem_filter, Path.mem_all, true_and, Bool.and_eq_true]
  exact ⟨hq, hf⟩

/-- `follows` depends on the agents and the group only through membership -/
theorem Path.follows_congr {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (ag' : OwnerMap S I')
    (G : Group I) (G' : Group I') (hm : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (σ : Profile S) :
    ∀ {t : GTree S O K} (q : Path t), q.follows ag G σ = q.follows ag' G' σ
  | _, .here => rfl
  | .decision y _, .cons (.dec a) q => by
    have h1 : decide (ag y ∈ G) = decide (ag' y ∈ G') := decide_eq_decide.mpr (hm y)
    simp only [Path.follows, h1, Path.follows_congr ag ag' G G' hm σ q]
  | .ambiguity _ _, .cons (.amb _) q => Path.follows_congr ag ag' G G' hm σ q
  | .chance _ _ _, .cons (.chn _) q => Path.follows_congr ag ag' G G' hm σ q

theorem possibleOutcomes_congr {I' : Type} [DecidableEq I'] (ag : OwnerMap S I) (ag' : OwnerMap S I')
    (G : Group I) (G' : Group I') (hm : ∀ y, ag y ∈ G ↔ ag' y ∈ G') (T : GTree S O K)
    (σ : Profile S) : possibleOutcomes ag G T σ = possibleOutcomes ag' G' T σ := by
  unfold possibleOutcomes
  exact List.filter_congr fun q _ => by rw [Path.follows_congr ag ag' G G' hm σ q]

namespace RF

variable (R : RF K)

/-- the unavoidable responsibility: the least, over the group's strategies, of the largest
value among the outcomes possible under the strategy -/
def unavoidable (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) : K :=
  pmin fun σ : Profile S => lmax (fun q => R.Rb S ag T ε G q) (possibleOutcomes ag G T σ)

/-- the (NUR) correction: backward responsibility minus the unavoidable one, cut at `0` -/
def nurCorrect : RF K where
  Rb S ag T ε _ G p := max (R.Rb S ag T ε G p - R.unavoidable ag T ε G) 0
  Rf S ag T ε _ G p := R.Rf S ag T ε G p

theorem nurCorrect_Rb (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (p : Path T) :
    R.nurCorrect.Rb S ag T ε G p = max (R.Rb S ag T ε G p - R.unavoidable ag T ε G) 0 := rfl

theorem nurCorrect_Rf (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I)
    (p : Path T) : R.nurCorrect.Rf S ag T ε G p = R.Rf S ag T ε G p := rfl

theorem nurCorrect_Rb_nonneg (ag : OwnerMap S I) (T : GTree S O K) (ε : Event O) [DecidablePred ε]
    (G : Group I) (p : Path T) : 0 ≤ R.nurCorrect.Rb S ag T ε G p := le_max_right _ _

/-- (NUR) holds by construction: a strategy attaining the unavoidable responsibility is
charged nothing at any of its possible outcomes -/
theorem nurCorrect_NUR : R.nurCorrect.NUR := by
  intro I O _ S ag T _ ε _ G
  obtain ⟨σ, hσ⟩ :=
    exists_pmin_eq fun σ : Profile S => lmax (fun q => R.Rb S ag T ε G q) (possibleOutcomes ag G T σ)
  refine ⟨σ, fun q hq hf => ?_⟩
  rw [nurCorrect_Rb]
  have : R.Rb S ag T ε G q ≤ R.unavoidable ag T ε G := by
    unfold unavoidable
    rw [hσ]
    exact le_lmax _ (mem_possibleOutcomes hq hf)
  exact max_eq_right (by linarith)

/-- the unavoidable responsibility depends on the agents and the group only through
membership, if `R` does -/
theorem unavoidable_congr (hO : R.OwnOnly) {I' : Type} [DecidableEq I'] (ag : OwnerMap S I)
    (ag' : OwnerMap S I') (T : GTree S O K) (ε : Event O) [DecidablePred ε] (G : Group I) (G' : Group I')
    (hm : ∀ y, ag y ∈ G ↔ ag' y ∈ G') : R.unavoidable ag T ε G = R.unavoidable ag' T ε G' := by
  unfold unavoidable
  congr 1
  funext σ
  rw [possibleOutcomes_congr ag ag' G G' hm T σ]
  exact lmax_congr _ fun q _ => (hO S ag ag' T ε G G' hm q).1

theorem nurCorrect_OwnOnly (hO : R.OwnOnly) : R.nurCorrect.OwnOnly := by
  intro I I' O _ _ S ag ag' T ε _ G G' hm p
  refine ⟨?_, (hO S ag ag' T ε G G' hm p).2⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, (hO S ag ag' T ε G G' hm p).1, R.unavoidable_congr hO ag ag' T ε G G' hm]

/-- replacing one member by another does not change membership -/
theorem mem_replace_iff (ag : OwnerMap S I) (G : Group I) {i i' : I} (hi : i ∈ G) (hi' : i' ∈ G) (y : S.Y) :
    ag y ∈ G ↔ (if ag y = i' then i else ag y) ∈ G := by
  by_cases h : ag y = i'
  · simp [h, hi, hi']
  · simp [h]

theorem nurCorrect_IGC (hI : R.IGC) : R.nurCorrect.IGC := by
  intro I O _ S ag T hT ε _ G i i' hi hi' p
  have hm := mem_replace_iff ag G hi hi'
  refine ⟨?_, (hI S ag T hT ε G i i' hi hi' p).2⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, (hI S ag T hT ε G i i' hi hi' p).1]
  congr 2
  unfold unavoidable
  congr 1
  funext σ
  rw [possibleOutcomes_congr ag (fun y => if ag y = i' then i else ag y) G G hm T σ]
  exact lmax_congr _ fun q _ => (hI S ag T hT ε G i i' hi hi' q).1

theorem nurCorrect_Anon (hA : R.Anon) : R.nurCorrect.Anon := by
  intro I I' O _ _ S ag T hT ε _ G f hf p
  have hm : ∀ y, (f ∘ ag) y ∈ G.image f ↔ ag y ∈ G := fun y =>
    ⟨fun h => by
      obtain ⟨b, hb, hfb⟩ := Finset.mem_image.mp h
      exact hf hfb ▸ hb,
     fun h => Finset.mem_image_of_mem f h⟩
  refine ⟨?_, (hA S ag T hT ε G f hf p).2⟩
  rw [nurCorrect_Rb, nurCorrect_Rb, (hA S ag T hT ε G f hf p).1]
  congr 2
  unfold unavoidable
  congr 1
  funext σ
  rw [possibleOutcomes_congr (f ∘ ag) ag (G.image f) G hm T σ]
  exact lmax_congr _ fun q _ => (hA S ag T hT ε G f hf q).1

end RF

/-- the corrected variants 7 and 10 -/
def odrsuw_gc (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K := (odrsuw_g (ownerInfos K)).nurCorrect
noncomputable def odrsuw_hc (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : RF K :=
  (odrsuw_h K).nurCorrect

theorem odrsuw_gc_NUR : (odrsuw_gc K).NUR := RF.nurCorrect_NUR _
theorem odrsuw_hc_NUR : (odrsuw_hc K).NUR := RF.nurCorrect_NUR _
theorem odrsuw_hc_OwnOnly (hmax : HasMax K) : (odrsuw_hc K).OwnOnly := RF.nurCorrect_OwnOnly _ (odrsuw_h_OwnOnly hmax)
theorem odrsuw_hc_IGC (hmax : HasMax K) : (odrsuw_hc K).IGC := RF.nurCorrect_IGC _ (odrsuw_h_IGC hmax)
theorem odrsuw_gc_Anon : (odrsuw_gc K).Anon := RF.nurCorrect_Anon _ odrsuw_g_Anon

/-! ### The correction loses (GSM)

A random tree from the prototype survey: a chance node (probabilities `1/3`) leads to `j`'s
node (label 0), to a safe outcome and to a bad one; `j` either hands over to `i` (label 1, safe
or bad) or faces an ambiguity (bad or safe).  For `i` alone nothing is unavoidable (`c = 0`),
but every strategy of the pair has a possible outcome with value `1` (`c = 1`), so the
corrected pair value drops to `0` at the bad outcome where `i` alone keeps `1`. -/

namespace Examples.NURfail

abbrev Sg : Sig :=
  { Y := Fin 2, ys := [0, 1], mem_ys := by decide, act := fun _ => .fin 1 }

/-- label 0 belongs to `j = 1`, label 1 to `i = 0` -/
def ag : Sg.Y → Fin 2 := ![1, 0]

def T : GTree Sg (Fin 6) K :=
  .chance (.fin 2) ![1/3, 1/3, 1/3]
    ![.decision 0 ![.decision 1 ![.outcome 0, .outcome 1],
                    .ambiguity (.fin 1) ![.outcome 2, .outcome 3]],
      .outcome 4, .outcome 5]

def ε (o : Fin 6) : Prop := o = 1 ∨ o = 2 ∨ o = 5
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 1 ∨ o = 2 ∨ o = 5))

/-- the bad outcome after `j` handed over and `i` chose badly -/
def o5 : Path (T (K := K)) := .cons (.chn 0) (.cons (.dec 0) (.cons (.dec 1) .here))

def Gi : Finset (Fin 2) := {0}
def Gij : Finset (Fin 2) := {0, 1}

theorem wf : (T (K := ℚ)).WF := by decide +kernel
theorem Gi_subset : Gi ⊆ Gij := by decide

theorem Rb_odrsuw_gc_i : (odrsuw_gc ℚ).Rb Sg ag T ε Gi o5 = 1 := by decide +kernel
theorem Rb_odrsuw_gc_ij : (odrsuw_gc ℚ).Rb Sg ag T ε Gij o5 = 0 := by decide +kernel

end Examples.NURfail

open Examples.NURfail in
/-- the corrected variant 7 fails (GSM) -/
theorem odrsuw_gc_not_GSM : ¬ (odrsuw_gc ℚ).GSM := by
  intro h
  have := (h Sg ag T wf ε Gi Gij Gi_subset o5).1
  rw [Rb_odrsuw_gc_i, Rb_odrsuw_gc_ij] at this
  norm_num at this

end Responsibility
