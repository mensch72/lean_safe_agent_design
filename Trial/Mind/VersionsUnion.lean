import SafeAgents.Mind.CodeFixedPointModel
import Trial.Mind.VersionsUnionForm

/-!
# Models of different make, as one family

In the library all models that codes stand for have the same players, kinds of events and states.
`CodeSpec.Bundled` allows models of different make, for example a coarser one inside a finer one.
Their states can be put side by side in one model (`Trial/Mind/VersionsUnionForm.lean`).

* So models of different make are one family of the present kind, with the same inner values
  (`innerStep_union`, `sameValues`).
* The theorems on inner values apply to them.  Every code has exactly one value if there are no
  endless chains of codes (`existsUnique_of_nested`), or if there are finitely many codes and inner
  values count little enough (`existsUnique_of_lt_one`).
-/

namespace SafeAgents

namespace Mind

namespace Union

open EventGameForm

variable {C K D V : Type} [DecidableEq C] (cs : CodeSpec.Bundled C K D)
  (M : (c : C) → InnerMetric (cs.mean c).S (cs.mean c).X K V)

section Values

variable [Semiring K] [NoWait D] [AddCommMonoid V] [Module K V]

variable (start : (c : C) → (cs.mean c).X) (codeOf : (c : C) → (cs.mean c).X → Option C)

/-- **The value of the model of a code, given the values of the codes**, for models of different
make: a move that lands in a state with a code reads the value of this code.

* `C`, `K`, `D`, `V`: the codes, the scalars, the laws of waiting times and the values
* `[Semiring K]`: the arithmetic of the scalars
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `cs`: the models of the codes
* `start`: the state in which each model starts
* `codeOf`: the code in a state of each model, if there is one
* `M`: the metric of each model
* `c`: the code
* `q`: the values of the codes

The result is the value of the model of `c` from its start. -/
noncomputable def step (c : C) (q : C → V) : V :=
  (cs.mean c).G.linValue (M c).w (M c).σ (fun m => (M c).cm m ((codeOf c m.dst).map q)) (M c).κ
    (M c).cont (start c)

/-- **Models of different make are one family of the present kind**: with the union as the model of
every code, started in the part of the code, the present step `innerStep` is the step of the models
of different make.

* `C`, `K`, `D`, `V`: the codes, the scalars, the laws of waiting times and the values
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Semiring K]`: the arithmetic of the scalars
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `start`: the state in which each model starts
* `codeOf`: the code in a state of each model, if there is one
* `M`: the metric of each model
* `hG`: the hypothesis that every move lowers the rank, in each model
* `hσ`: the hypothesis that the policies do what is on offer

The result is the equality of the two steps; so all that holds of `innerStep` holds of `step`. -/
theorem innerStep_union (hG : ∀ c, (cs.mean c).G.RankLaw)
    (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c).G) :
    innerStep (⟨fun _ => form cs⟩ : CodeSpec C (sig cs) (State cs) K D) (fun c => ⟨c, start c⟩)
      (fun x => codeOf x.1 x.2) (fun _ => metric cs M) = step cs M start codeOf :=
  funext fun c => funext fun _ => linValue_union cs M hG hσ _ c _
    (fun m => by simp only [metric, onOwn_tag, Option.getD_some]; rfl) (start c)

/-- **The inner values are the same**: numbers for the codes solve the equations of the models of
different make exactly if they solve the equations of the one family.

* `C`, `K`, `D`, `V`: the codes, the scalars, the laws of waiting times and the values
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Semiring K]`: the arithmetic of the scalars
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `start`: the state in which each model starts
* `codeOf`: the code in a state of each model, if there is one
* `M`: the metric of each model
* `hG`: the hypothesis that every move lowers the rank, in each model
* `hσ`: the hypothesis that the policies do what is on offer
* `q`: the numbers

The result is the equivalence. -/
theorem sameValues (hG : ∀ c, (cs.mean c).G.RankLaw) (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c).G)
    (q : C → V) : (∀ c, q c = innerStep (⟨fun _ => form cs⟩ : CodeSpec C (sig cs) (State cs) K D)
      (fun c => ⟨c, start c⟩) (fun x => codeOf x.1 x.2) (fun _ => metric cs M) c q)
      ↔ ∀ c, q c = step cs M start codeOf c q := by
  rw [innerStep_union cs M start codeOf hG hσ]

/-- The model of the first code can read the second one: some move after the start lands in a state
with it.

* `C`, `K`, `D`, `cs`: the codes, the scalars, the laws of waiting times and the models of the codes
* `[Semiring K]`: the arithmetic of the scalars
* `start`: the state in which each model starts
* `codeOf`: the code in a state of each model, if there is one
* `c`, `c'`: the two codes

The result is a statement. -/
def Reads (c c' : C) : Prop :=
  ∃ x, Relation.TransGen (cs.mean c).G.Succ (start c) x ∧ codeOf c x = some c'

/-- **Every code has exactly one value if there are no endless chains of codes**, for models of
different make.

* `C`, `K`, `D`, `V`: the codes, the scalars, the laws of waiting times and the values
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Semiring K]`: the arithmetic of the scalars
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `[AddCommMonoid V]`: values can be added
* `[Module K V]`: and multiplied by scalars
* `start`: the state in which each model starts
* `codeOf`: the code in a state of each model, if there is one
* `M`: the metric of each model
* `hG`: the hypothesis that every move lowers the rank, in each model
* `hσ`: the hypothesis that the policies do what is on offer
* `hW`: the hypothesis that there are no endless chains

The result is that exactly one family of numbers solves the equations. -/
theorem existsUnique_of_nested (hG : ∀ c, (cs.mean c).G.RankLaw)
    (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c).G) (hW : WellNested (Reads cs start codeOf)) :
    ∃! q : C → V, ∀ c, q c = step cs M start codeOf c q := by
  have h1 : ∀ c x z, Relation.TransGen (form cs).Succ ⟨c, x⟩ z →
      ∃ x', z = ⟨c, x'⟩ ∧ Relation.TransGen (cs.mean c).G.Succ x x' := by
    have h2 : ∀ c x z, (form cs).Succ ⟨c, x⟩ z →
        ∃ x', z = ⟨c, x'⟩ ∧ (cs.mean c).G.Succ x x' := by
      rintro c x z ⟨m, hm, h3, h4⟩
      obtain ⟨c', m', hm', rfl⟩ := exists_of_isMove cs hm
      obtain ⟨rfl, h5⟩ := Sigma.mk.inj h3
      exact ⟨m'.dst, h4.symm, m', hm', eq_of_heq h5, rfl⟩
    intro c x z h
    induction h with
    | single h => obtain ⟨x', rfl, h3⟩ := h2 c x _ h; exact ⟨x', rfl, .single h3⟩
    | tail _ h ih =>
      obtain ⟨x', rfl, h3⟩ := ih
      obtain ⟨x'', rfl, h4⟩ := h2 c x' _ h
      exact ⟨x'', rfl, h3.tail h4⟩
  have h3 := innerValue_existsUnique (V := V)
    (cs := (⟨fun _ => form cs⟩ : CodeSpec C (sig cs) (State cs) K D))
    (fun _ => form_rankLaw cs hG) (start := fun c => ⟨c, start c⟩)
    (codeOf := fun x => codeOf x.1 x.2)
    (Subrelation.wf (fun {c' c} ⟨z, hz, hz'⟩ => by
      obtain ⟨x', rfl, h⟩ := h1 c _ z hz
      exact ⟨x', h, hz'⟩) hW) (M := fun _ => metric cs M) (fun _ => metric_onMenu cs M hσ)
  rwa [innerStep_union cs M start codeOf hG hσ] at h3

end Values

/-- **Every code has exactly one value if inner values count little enough**, for finitely many
models of different make, also if models contain themselves: in each model the total weight of the
inner values that are read, signs left aside, is on average at most some number smaller than 1.

* `C`, `K`, `D`: the codes, the scalars and the laws of waiting times
* `[DecidableEq C]`: codes can be compared
* `cs`: the models of the codes
* `[Field K]`: the arithmetic of the scalars
* `[LinearOrder K]`: their order
* `[IsStrictOrderedRing K]`: the order fits the arithmetic
* `[NoWait D]`: the law of no wait, for moves with components of different codes
* `[Fintype C]`: there are finitely many codes
* `start`: the state in which each model starts
* `codeOf`: the code in a state of each model, if there is one
* `M`: the metric of each model, with its weight for the inner values
* `hG`: the hypothesis that every move lowers the rank, in each model
* `hσ`: the hypothesis that the policies do what is on offer
* `hn`: the hypothesis that the weights of the moves are not negative
* `hκ`: the hypothesis that the factors of the moves are not negative
* `q`, `hq`: a number smaller than 1
* `hb`: the hypothesis that the total weight of inner values is at most this number

The result is that exactly one family of numbers solves the equations. -/
theorem existsUnique_of_lt_one [Field K] [LinearOrder K] [IsStrictOrderedRing K] [NoWait D]
    [Fintype C] (M : (c : C) → LinearInnerMetric (cs.mean c).S (cs.mean c).X K)
    (start : (c : C) → (cs.mean c).X) (codeOf : (c : C) → (cs.mean c).X → Option C)
    (hG : ∀ c, (cs.mean c).G.RankLaw) (hσ : ∀ c, (M c).σ.OnMenu (cs.mean c).G)
    (hn : ∀ c x, ((cs.mean c).G.moveLawAt (M c).w (M c).σ x).NonNeg)
    (hκ : ∀ c m, (cs.mean c).G.IsMove m → 0 ≤ (M c).κ m) {q : K} (hq : q < 1)
    (hb : ∀ c, (cs.mean c).G.linValue (M c).w (M c).σ (fun m => |(M c).lam m|) (M c).κ
      (fun _ => 0) (start c) ≤ q) :
    ∃! v : C → K, ∀ c, v c = step cs (fun c => (M c).toInner) start codeOf c v := by
  let M' : LinearInnerMetric (sig cs) (State cs) K :=
    ⟨(metric cs fun c => (M c).toInner).w, (metric cs fun c => (M c).toInner).σ,
      fun m => (onOwn cs (fun c => (M c).g) m).getD 0,
      fun m => (onOwn cs (fun c => (M c).lam) m).getD 0,
      (metric cs fun c => (M c).toInner).κ, (metric cs fun c => (M c).toInner).cont⟩
  have hO : M'.σ.OnMenu (form cs) := metric_onMenu cs (fun c => (M c).toInner) hσ
  have h := fixedPoint_model_existsUnique
    (cs := (⟨fun _ => form cs⟩ : CodeSpec C (sig cs) (State cs) K D))
    (fun _ => form_rankLaw cs hG) (fun c => ⟨c, start c⟩) (fun x => codeOf x.1 x.2)
    (M := fun _ => M') (fun _ => hO) ?_ ?_ hq ?_
  · convert h using 5 with v c
    exact (linValue_union cs (fun c => (M c).toInner) hG hσ _ c _
      (fun m => by simp only [M', LinearInnerMetric.toInner, onOwn_tag, Option.getD_some]; rfl)
      (start c)).symm
  · intro _ z p hp
    obtain ⟨c, x⟩ := z
    change p ∈ (((form cs).moveLaw (metric cs fun c => (M c).toInner).σ ⟨c, x⟩).reweight
      M'.w).entries at hp
    rw [moveLaw_union] at hp
    obtain ⟨p1, hp1, rfl⟩ := FinDist.mem_entries_reweight.1 hp
    obtain ⟨p2, hp2, rfl⟩ := FinDist.mem_entries_map.1 hp1
    have h1 := hn c x _ (FinDist.mem_entries_reweight.2 ⟨p2, hp2, rfl⟩)
    simp only [M', metric, onOwn_tag, Option.getD_some]
    exact h1
  · intro c m hm
    obtain ⟨c', m', hm', rfl⟩ := exists_of_isMove cs hm
    simp only [M', metric, onOwn_tag, Option.getD_some]
    exact hκ c' m' hm'
  · intro c
    refine (linValue_union cs (fun c => (⟨(M c).w, (M c).σ, fun _ _ => 0, (M c).κ, fun _ => 0⟩ :
      InnerMetric (cs.mean c).S (cs.mean c).X K K)) hG hσ (fun m => |M'.lam m|) c
      (fun m => |(M c).lam m|) (fun m => ?_) (start c)).trans_le (hb c)
    simp only [M', onOwn_tag, Option.getD_some]

end Union

end Mind

end SafeAgents
