import SafeAgents.Power.Axioms.CountGraphB4
import Trial.Power.CountInfoObs

/-!
# Trial: step G4: chain models with an observation map (wave 12)

`FinChain.obsModel C b L`: the chain model of `SafeAgents/Power/Axioms/CountGraphB4.lean` (one
human and the robot, one action each) with an observation map `b` and the observations `L` as
goals. It is an admissible situation with observed states as waypoints
(`FinChain.obsModel_obsAdm`), with the one-step equation of the probability of a sequence of
observations (`FinChain.obsModel_seqProb_cons`) and N2 as a sum over the listed successors
(`FinChain.chainModel_n2Count`). `RoundModel.seqGoals_congr` and `seqGoals_of_sure` give the goals
reached in the models of `Trial/Power/CountInfoFork.lean`.

**Status**: proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

/-! ### Chain models with an observation map -/

namespace FinChain

variable {St O : Type} [DecidableEq St] [DecidableEq O]

/-- **The chain model with an observation map**: the round of `C.chainModel` (one human and the
robot, each with one action), whose goals are the observations of a list `L`; the goal `o` is the
set of the states that show `o`.

* `St`, `O`: the states and the observations (implicit)
* `[DecidableEq St]`, `[DecidableEq O]`: they are compared
* `C`: the chain
* `b`: the observation map
* `L`: the listed observations

The result is a model of the Round domain over ℝ with one human. -/
noncomputable def obsModel (C : FinChain St) (b : St → O) (L : List O) :
    RoundModel 1 St Unit Unit O ℝ :=
  { C.chainModel.toRoundForm with
    goals := fun _ => L
    target := fun g x => decide (b x = g)
    cond := fun _ _ _ => FinDist.pure [()]
    joint := fun _ => FinDist.pure [()]
    weight := countingWeight C.all }

/-- with full information the model is `C.chainModel`.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain

The result is `C.obsModel (fun s => s) C.all = C.chainModel`. -/
theorem obsModel_id (C : FinChain St) : C.obsModel (fun s => s) C.all = C.chainModel := rfl

/-- **a chain model with an observation map is an admissible situation** with observed states as
waypoints, if `L` lists the observations that occur, each once.

* `St`, `O`: the states and the observations (implicit)
* `[DecidableEq St]`, `[DecidableEq O]`: they are compared
* `C`: the chain
* `b`: the observation map (implicit)
* `L`: the listed observations (implicit)
* `hL`: none is listed twice
* `hb`: those listed are those that some state shows

The result is `ObsAdm (C.obsModel b L) (fun _ => b) b unitPolicy`. -/
theorem obsModel_obsAdm (C : FinChain St) {b : St → O} {L : List O} (hL : L.Nodup)
    (hb : ∀ o, o ∈ L ↔ ∃ x, b x = o) :
    ObsAdm (C.obsModel b L) (fun _ => b) b unitPolicy where
  wf := ⟨(chainModel_wf (C := C)).form, fun _ => hL, fun _ _ _ => chainModel_isJoint (C := C),
    chainModel_isJoint (C := C), fun _ s => ⟨b s, (hb _).2 ⟨s, rfl⟩, by simp [obsModel]⟩⟩
  cells := by
    intro _
    refine ⟨fun g hg => ?_, fun x => ⟨b x, ⟨(hb _).2 ⟨x, rfl⟩, fun s => by simp [obsModel]⟩, ?_⟩⟩
    · obtain ⟨x, hx⟩ := (hb g).1 hg
      exact ⟨x, fun s => by simp [obsModel, hx]⟩
    · rintro g ⟨-, hg⟩
      exact (of_decide_eq_true ((hg x).2 rfl)).symm
  reads := ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩
  policy := unitPolicy_isPolicy _ fun _ => rfl
  policy_reads := fun _ _ _ _ _ => rfl

/-- a chain model with full information is an admissible situation with observed states as
waypoints.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain

The result is `ObsAdm C.chainModel (fun _ s => s) (fun s => s) unitPolicy`. -/
theorem chainModel_obsAdm (C : FinChain St) :
    ObsAdm C.chainModel (fun _ s => s) (fun s => s) unitPolicy :=
  C.obsModel_obsAdm (b := fun s => s) (L := C.all) C.all_nodup
    fun o => ⟨fun _ => ⟨o, rfl⟩, fun _ => C.mem_all o⟩

/-- **the probability of a sequence of observations** in a chain model: one step of the chain.

* `St`, `O`: the states and the observations (implicit)
* `[DecidableEq St]`, `[DecidableEq O]`: they are compared
* `C`: the chain
* `b`: the observation map
* `L`: the listed observations
* `g`: the first observation
* `gs`: the others
* `s`: the state

The result is `P_s(g :: gs) = E_{c ∼ next s}[P_c(gs) if c shows g, else 0]`. -/
theorem obsModel_seqProb_cons (C : FinChain St) (b : St → O) (L : List O) (g : O) (gs : List O)
    (s : St) : (C.obsModel b L).seqProb unitPolicy 0 (g :: gs) s =
      (C.next s).expect fun c =>
        if b c = g then (C.obsModel b L).seqProb unitPolicy 0 gs c else 0 := by
  have hf : (fun c => if (C.obsModel b L).target g c = true then
      (C.obsModel b L).seqProb unitPolicy 0 gs c else 0) =
      fun c => if b c = g then (C.obsModel b L).seqProb unitPolicy 0 gs c else 0 := by
    funext c
    exact if_congr decide_eq_true_iff rfl rfl
  rw [RoundModel.seqProb, hf]
  split_ifs with hs
  · have hs' : (C.next s).entries = [] := List.isEmpty_iff.1 hs
    unfold FinDist.expect
    rw [hs']
    rfl
  · exact chainModel_expect (C := C) s s _

/-- **N2 on a chain model** as a sum over the listed successors.

* `St`: the states (implicit)
* `[DecidableEq St]`: states are compared
* `C`: the chain
* `a`, `ζ`: the discount per step and the exponent
* `s`: the state
* `S`: its successors (implicit)
* `hS`: they are those that the law of the next state charges

The result is `V(s) = 1 + Σ_{c ∈ S} (a P(s → c))^ζ V(c)`. -/
theorem chainModel_n2Count (C : FinChain St) (a ζ : ℝ) (s : St) {S : Finset St}
    (hS : ∀ c, (C.next s).Charges c ↔ c ∈ S) :
    (n2Count a ζ).val C.chainModel unitPolicy 0 s = 1 + ∑ c ∈ S,
      (a * (C.next s).toFinsupp c) ^ ζ * (n2Count a ζ).val C.chainModel unitPolicy 0 c := by
  have hch : C.chainModel.children s = S := by
    ext c
    rw [RoundModel.mem_children, chainModel_isChild, hS]
  rw [n2Count_eq_sum a ζ chainModel_wf.form, hch]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => ?_)
  rw [chainModel_aimProb]

end FinChain

namespace RoundModel

/-- the goals reached agree in two situations with the same labels, the same rank and the same
probability of every sequence.

* `n`, `St`, `St'`, `Ar`, `Ar'`, `Ah`, `Ah'`: the number of humans, the states, the states, the
  robot's actions, the robot's actions, the humans' actions, the humans' actions (implicit)
* `n'`: a natural number (implicit)
* `n`, `St`, `Ar`, `Ah`, and the same with `'`: the two types of models (implicit)
* `Γ`: the goal labels, the same in both (implicit)
* `M`, `M'`: the models (implicit)
* `πr`, `πr'`: the policies (implicit)
* `h`, `h'`: the humans (implicit)
* `s`, `s'`: the states (implicit)
* `hg`: the same goals are listed
* `hr`: the states have the same rank
* `hp`: every sequence has the same probability

The result is `M.seqGoals πr h s = M'.seqGoals πr' h' s'`. -/
theorem seqGoals_congr {n n' : ℕ} {St St' Ar Ar' Ah Ah' Γ : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {M' : RoundModel n' St' Ar' Ah' Γ ℝ} {πr : St → FinDist ℝ Ar} {πr' : St' → FinDist ℝ Ar'}
    {h : Fin n} {h' : Fin n'} {s : St} {s' : St'} (hg : M.goals h = M'.goals h')
    (hr : M.rank s = M'.rank s') (hp : ∀ gs, M.seqProb πr h gs s = M'.seqProb πr' h' gs s') :
    M.seqGoals πr h s = M'.seqGoals πr' h' s' := by
  unfold seqGoals
  rw [hg, hr]
  simp only [hp]

end RoundModel

/-- **the observed sequences from a state of rank 1 with one sure successor**: the empty one and
the observation at the successor, both surely.

* `St`, `O`: the states and the observations (implicit)
* `[DecidableEq St]`, `[DecidableEq O]`: they are compared
* `C`: the chain
* `b`: the observation map
* `L`: the listed observations (implicit)
* `hL`: none is listed twice
* `s`, `c`, `o`: the state, its successor and the observation there (implicit)
* `hr`: `s` has the rank 1
* `hc`: the next state is `c`, surely
* `ho`: `c` shows `o`
* `hoL`: `o` is listed

The result is that the goals reached from `s` are `{(0, 1), (1, 1)}`. -/
theorem seqGoals_of_sure {St O : Type} [DecidableEq St] [DecidableEq O] (C : FinChain St)
    (b : St → O) {L : List O} (hL : L.Nodup) {s c : St} {o : O} (hr : C.rank s = 1)
    (hc : ∀ f : St → ℝ, (C.next s).expect f = f c) (ho : b c = o) (hoL : o ∈ L) :
    (C.obsModel b L).seqGoals unitPolicy 0 s = {(0, 1), (1, 1)} := by
  have h1 : ∀ g, (C.obsModel b L).seqProb unitPolicy 0 [g] s = if g = o then 1 else 0 := by
    intro g
    rw [FinChain.obsModel_seqProb_cons, hc, ho]
    exact if_congr eq_comm rfl rfl
  have hl : listsUpTo L 1 = [] :: L.map fun g => [g] :=
    congrArg (List.cons []) List.map_eq_flatMap.symm
  have h2 : (([] :: L.map fun g => [g]).map fun gs =>
      (gs.length, (C.obsModel b L).seqProb unitPolicy 0 gs s)) =
      (0, (1 : ℝ)) :: L.map fun g => (1, if g = o then (1 : ℝ) else 0) := by
    rw [List.map_cons, List.map_map, RoundModel.seqProb_nil]
    exact congrArg (List.cons _) (List.map_congr_left fun g _ => congrArg (Prod.mk 1) (h1 g))
  have h3 : Multiset.filter ((fun kp : ℕ × ℝ => kp.2 ≠ 0) ∘ fun g =>
      ((1 : ℕ), if g = o then (1 : ℝ) else 0)) (L : Multiset O) = {o} := by
    rw [Multiset.filter_congr (q := fun g => g = o) fun g _ => by simp, Multiset.filter_eq',
      Multiset.count_eq_one_of_mem (Multiset.coe_nodup.2 hL) (Multiset.mem_coe.2 hoL),
      Multiset.replicate_one]
  unfold RoundModel.seqGoals
  rw [show (C.obsModel b L).rank s = 1 from hr, show (C.obsModel b L).goals 0 = L from rfl, hl, h2,
    ← Multiset.cons_coe, Multiset.filter_cons_of_pos _ (by norm_num), ← Multiset.map_coe,
    Multiset.filter_map, h3, Multiset.map_singleton, ite_eq_left rfl]
  rfl

end SafeAgents
