import SafeAgents.Power.Axioms.SMFirstPSumLat
import SafeAgents.Power.Axioms.SMFirstPMean
import SafeAgents.Power.Axioms.SMLevelsWF
import SafeAgents.Models.Domains.SemiMarkovModelImage

/-!
# The log-sum form of the level P on the SemiMarkov domain

Step Y7 of `notes/phase-a-g-semimarkov.md`, Section 6, the sum form: under Q1 for sequences and
for lotteries, Q3, the level C, (I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a) on the
well-formed models (`AxiomP4aSMWF`) and (P5-SC), every realised profile has the log-sum aggregate
`−κ ld ∑ 2^(−ξ x)` (`SMLat.logSumForm`).

* **The models of whole goal counts** (`SMLat.latModel ks`): one state, terminal, that lies in
  each of the `ks h` goals of every human `h`, with fixed waits of the duration 1. The situation
  of such a model is admissible (`SMLat.sit_adm`) and timed with the time 0
  (`SMLat.timed_adm`); every goal is attained now, so by (C3-t) every capability is 1
  (`SMLat.capv_one`) and the power of `h` is `λ ld (ks h)` (`SMLat.ipv_eq`).
* **The bystander**: adding a human with `k` goals that contain the state
  (`SemiMarkovModel.addHuman`) keeps the believed behaviour and gives a well-formed model of the
  same kind, in which the new human has the power `λ ld k`; so (P4a) on the well-formed models
  holds at every profile of whole goal counts (`SMLat.latLimAt`).
* **The analytic steps** (`SafeAgents/Power/Axioms/SMFirstPSumLat.lean`) need (P4a) at those
  profiles only (`pLatLine_logSum`); (P5-SC) is read on the static pairs of `SMMulti.multiPair`.
-/

namespace SafeAgents

namespace SMLat

open Set

/-! ### Models whose states lie in every goal -/

section Static

variable {n : ℕ} {St Ar Ah Γ : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The situation of a model whose states lie in every goal is admissible**: the image lies in
the SemiMarkov domain (`toWorld_isSemiMarkov`), the profile of policies on the menus is a policy
(`toProfile_isPolicy`), and weak coverage holds, since at the start of every round each goal of
each human is attained now (capability 1).

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions and the goal labels
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `M`: the model
* `hM`: the laws of `M`
* `htgt`: every state lies in every goal
* `hgoal`: every human has a goal
* `πr`: the robot's policy (implicit)
* `πh`: the humans' policies (implicit)
* `hr`: `πr` is a policy on the robot's menu
* `hh`: each `πh h` is a policy on the menu of `h`

The result is `(M.sit πr πh).Adm`. -/
theorem sit_adm (M : SemiMarkovModel n St Ar Ah Γ ℝ) (hM : M.WF)
    (htgt : ∀ g s, M.target g s = true) (hgoal : ∀ h, M.goals h ≠ [])
    {πr : St → FinDist ℝ Ar} {πh : Fin n → St → FinDist ℝ Ah} (hr : IsPolicy M.robotMenu πr)
    (hh : ∀ h, IsPolicy (M.humanMenu h) (πh h)) : (M.sit πr πh).Adm := by
  refine ⟨M.toWorld_isSemiMarkov hM, M.toRoundForm.toProfile_isPolicy hr hh, ?_⟩
  intro i hi x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
  cases x with
  | mid s ar as => simp [SemiMarkovModel.sit, RoundState.stage] at hx
  | round s =>
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil _ (hgoal j)
    refine ⟨g, hg, ?_⟩
    simp [HumanModel.cap, SemiMarkovModel.sit, SemiMarkovModel.toHumanModel,
      RoundModel.toHumanModel, GoalSet.listed, HumanModel.capability, EventGameForm.gac,
      RoundState.stage, RoundState.base, htgt]

/-- **With fixed waits of the duration 1 and terminal states, the situation is timed** with the
time 0 and the event times 1 (`toWorld_timed`, the clock 0).

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions and the goal labels
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `M`: the model
* `hM`: the laws of `M`
* `hterm`: every state is terminal
* `hwait`: every wait has the fixed duration 1
* `πr`: the robot's policy (implicit)
* `πh`: the humans' policies (implicit)
* `hA`: the situation of `M` is admissible

The result is that the timed situation with the time 0 and the event times `0 + 1` is
admissible. -/
theorem timed_adm (M : SemiMarkovModel n St Ar Ah Γ ℝ) (hM : M.WF)
    (hterm : ∀ s, M.terminal s = true) (hwait : ∀ y s', M.wait y s' = WaitLaw.fixed 1)
    {πr : St → FinDist ℝ Ar} {πh : Fin n → St → FinDist ℝ Ah} (hA : (M.sit πr πh).Adm) :
    (TimedSit.mk (M.sit πr πh) (fun _ => 0) (fun _ => 0 + 1)).Adm :=
  ⟨hA, M.toWorld_timed hM (dur := fun _ => 1) (clock := fun _ => 0)
    { dur_nonneg := fun _ => zero_le_one
      clock_step := fun s hs => by simp [hterm] at hs
      wait_eq := fun _ _ _ _ => hwait _ _ }⟩

/-- **Every capability is 1**: at the start of a round each goal is attained now, so (C3-t) on
the timed situation of `timed_adm` gives the capability 1.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions and the goal labels
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `C`: the capability object (implicit)
* `h3`: (C3-t)
* `M`: the model
* `hM`: the laws of `M`
* `hterm`: every state is terminal
* `hwait`: every wait has the fixed duration 1
* `htgt`: every state lies in every goal
* `πr`: the robot's policy (implicit)
* `πh`: the humans' policies (implicit)
* `hA`: the situation of `M` is admissible
* `i`: the human
* `g`: the goal (implicit)
* `hg`: `g` is a goal of `i`
* `s`: the state

The result is `(M.sit πr πh).capv C (human i) g (round s) = 1`. -/
theorem capv_one {C : GACObject ℝ} (h3 : AxiomC3tSM C) (M : SemiMarkovModel n St Ar Ah Γ ℝ)
    (hM : M.WF) (hterm : ∀ s, M.terminal s = true)
    (hwait : ∀ y s', M.wait y s' = WaitLaw.fixed 1) (htgt : ∀ g s, M.target g s = true)
    {πr : St → FinDist ℝ Ar} {πh : Fin n → St → FinDist ℝ Ah} (hA : (M.sit πr πh).Adm)
    (i : Fin n) {g : Γ} (hg : g ∈ M.goals i) (s : St) :
    (M.sit πr πh).capv C (RoundMover.human i) g (RoundState.round s) = 1 := by
  refine (h3 (TimedSit.mk (M.sit πr πh) (fun _ => 0) (fun _ => 0 + 1)) (RoundMover.human i) g
    (RoundState.round s) (timed_adm M hM hterm hwait hA)
    ⟨List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hg⟩ rfl).1 ?_
  intro o ho
  obtain ⟨hist, -, rfl⟩ := FinDist.charges_map_iff.1 ho
  simp [EventGameForm.hitTimeIn, EventGameForm.startSeq, SemiMarkovSit.target,
    Meaning.reachTarget, SemiMarkovModel.sit, SemiMarkovModel.toHumanModel,
    RoundModel.toHumanModel, GoalSet.listed, RoundState.stage, RoundState.base, htgt]

/-- **The power of a human is `λ ld` of the number of its goals**: its profile of capabilities
is `{1, …, 1}` (`capv_one`), a filled profile, whose power is `λ ld (n φ(1)) = λ ld n`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the number of humans, the states, the actions and the goal labels
  (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `h3`: (C3-t)
* `lam`: the factor `λ` (implicit)
* `φ`: the generator (implicit)
* `hφ1`: `φ 1 = 1`
* `hv`: every realised filled profile `m` has the power `λ ld Σ φ(m)`
* `M`: the model
* `hM`: the laws of `M`
* `hterm`: every state is terminal
* `hwait`: every wait has the fixed duration 1
* `htgt`: every state lies in every goal
* `πr`: the robot's policy (implicit)
* `πh`: the humans' policies (implicit)
* `hA`: the situation of `M` is admissible
* `i`: the human
* `hne`: `i` has a goal
* `s`: the state

The result is `(M.sit πr πh).ipv I (human i) (round s) = λ ld |goals i|`. -/
theorem ipv_eq {C : GACObject ℝ} {I : IPObject ℝ} (h3 : AxiomC3tSM C) {lam : ℝ}
    {φ : ℝ → ℝ} (hφ1 : φ 1 = 1)
    (hv : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → SMIPC01.Fill m →
      v = lam * Real.logb 2 (m.map φ).sum)
    (M : SemiMarkovModel n St Ar Ah Γ ℝ) (hM : M.WF) (hterm : ∀ s, M.terminal s = true)
    (hwait : ∀ y s', M.wait y s' = WaitLaw.fixed 1) (htgt : ∀ g s, M.target g s = true)
    {πr : St → FinDist ℝ Ar} {πh : Fin n → St → FinDist ℝ Ah} (hA : (M.sit πr πh).Adm)
    (i : Fin n) (hne : M.goals i ≠ []) (s : St) :
    (M.sit πr πh).ipv I (RoundMover.human i) (RoundState.round s)
      = lam * Real.logb 2 (M.goals i).length := by
  have hR : SMIPAt C I (Multiset.replicate (M.goals i).length 1)
      ((M.sit πr πh).ipv I (RoundMover.human i) (RoundState.round s)) := by
    refine ⟨M.sit πr πh, RoundMover.human i, RoundState.round s, M.goals i,
      fun g x => decide (x.stage = 0) && M.target g x.base, fun _ => 1, hA,
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, rfl, hM.goals_nodup i, rfl, ?_, rfl⟩
    refine (congrArg _ (List.map_congr_left fun g hg =>
      capv_one h3 M hM hterm hwait htgt hA i hg s)).trans ?_
    rw [List.map_const']
    rfl
  rw [hv _ _ hR (SMIPC01.fill_replicate (List.length_pos_of_ne_nil hne) one_pos le_rfl),
    Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul, hφ1, mul_one]

end Static

/-- The sure law on `()` is a policy on every menu that contains `()`.

* `St`: the states (implicit)
* `menu`: the menu
* `h`: `()` is on the menu at every state

The result is `IsPolicy menu fun _ => FinDist.pure ()`. -/
theorem unit_isPolicy {St : Type} (menu : St → List Unit) (h : ∀ s, () ∈ menu s) :
    IsPolicy menu fun _ => (FinDist.pure () : FinDist ℝ Unit) :=
  fun s => ⟨fun a _ => by cases a; exact h s, fun _ => FinDist.isProb_pure _⟩

/-! ### The models of whole goal counts -/

section Lat

variable {n : ℕ}

/-- **The model of whole goal counts**: one state, terminal, which lies in each of the `ks h`
goals `0, …, ks h − 1` of every human `h` (as `staticCountsModel`), with the single actions `()`,
the sure joint law, and fixed waits of the duration 1.

* `n`: the number of humans (implicit)
* `ks`: the number of goals of each human

The result is a model of the SemiMarkov domain on the single state `()`. -/
def latModel (ks : Fin n → ℕ) : SemiMarkovModel n Unit Unit Unit ℕ ℝ where
  terminal := fun _ => true
  robotMenu := fun _ => [()]
  humanMenu := fun _ _ => [()]
  trans := fun _ _ _ => FinDist.zero
  rank := fun _ => 0
  goals := fun h => List.range (ks h)
  target := fun _ _ => true
  cond := fun _ _ _ => FinDist.pure (List.replicate n ())
  joint := fun _ => FinDist.pure (List.replicate n ())
  weight := ⟨[((), 1)]⟩
  wait := fun _ _ => WaitLaw.fixed 1

/-- The model of whole goal counts meets the laws of a model of the SemiMarkov domain: its state
is terminal, so the laws of the form and of the joint laws ask nothing.

* `n`: the number of humans (implicit)
* `ks`: the number of goals of each human

The result is `(latModel ks).WF`. -/
theorem latModel_wf (ks : Fin n → ℕ) : (latModel ks).WF where
  form := ⟨fun _ hs => by simp [latModel] at hs, fun _ hs => by simp [latModel] at hs,
    fun _ hs => by simp [latModel] at hs, fun _ hs => by simp [latModel] at hs⟩
  goals_nodup := fun _ => List.nodup_range
  cond_joint := fun _ _ _ _ hs => by simp [latModel] at hs
  joint_joint := fun _ hs => by simp [latModel] at hs
  wait_wf := fun _ _ => WaitLaw.fixed_wf zero_le_one

/-- **The model of whole goal counts with a bystander**: `SemiMarkovModel.addHuman` with the menu
`[()]`, the `k` goals `0, …, k − 1` that contain the state, and the sure joint laws of the
`n + 1` humans.

* `n`: the number of old humans (implicit)
* `ks`: the number of goals of each old human
* `k`: the number of goals of the new human

The result is a model with `n + 1` humans. -/
def latAdd (ks : Fin n → ℕ) (k : ℕ) : SemiMarkovModel (n + 1) Unit Unit Unit (ℕ ⊕ ℕ) ℝ :=
  (latModel ks).addHuman (fun _ => [()]) (List.range k) (fun _ _ => true)
    (fun _ _ _ => FinDist.pure (List.replicate (n + 1) ()))
    (fun _ => FinDist.pure (List.replicate (n + 1) ()))

/-- The model with the bystander meets the laws of a model of the SemiMarkov domain.

* `n`: the number of old humans (implicit)
* `ks`: the number of goals of each old human
* `k`: the number of goals of the new human

The result is `(latAdd ks k).WF`. -/
theorem latAdd_wf (ks : Fin n → ℕ) (k : ℕ) : (latAdd ks k).WF where
  form := ⟨fun _ hs => by simp [latAdd, latModel, SemiMarkovModel.addHuman,
      RoundModel.addHuman] at hs,
    fun _ hs => by simp [latAdd, latModel, SemiMarkovModel.addHuman, RoundModel.addHuman] at hs,
    fun _ hs => by simp [latAdd, latModel, SemiMarkovModel.addHuman, RoundModel.addHuman] at hs,
    fun _ hs => by simp [latAdd, latModel, SemiMarkovModel.addHuman, RoundModel.addHuman] at hs⟩
  goals_nodup := fun h => by
    simp only [latAdd, latModel, SemiMarkovModel.addHuman, RoundModel.addHuman]
    split_ifs
    · exact List.nodup_range.map Sum.inl_injective
    · exact List.nodup_range.map Sum.inr_injective
  cond_joint := fun _ _ _ _ hs => by
    simp [latAdd, latModel, SemiMarkovModel.addHuman, RoundModel.addHuman] at hs
  joint_joint := fun _ hs => by
    simp [latAdd, latModel, SemiMarkovModel.addHuman, RoundModel.addHuman] at hs
  wait_wf := fun _ _ => WaitLaw.fixed_wf zero_le_one

/-- An old human keeps its goals in the model with the bystander, as `inl`.

* `n`: the number of old humans (implicit)
* `ks`: the number of goals of each old human
* `k`: the number of goals of the new human
* `i`: the old human

The result is `|goals (castSucc i)| = ks i`. -/
theorem latAdd_goals_castSucc (ks : Fin n → ℕ) (k : ℕ) (i : Fin n) :
    ((latAdd ks k).goals i.castSucc).length = ks i := by
  simp [latAdd, latModel, SemiMarkovModel.addHuman, RoundModel.addHuman]

/-- The new human has the `k` goals.

* `n`: the number of old humans (implicit)
* `ks`: the number of goals of each old human
* `k`: the number of goals of the new human

The result is `|goals (last n)| = k`. -/
theorem latAdd_goals_last (ks : Fin n → ℕ) (k : ℕ) :
    ((latAdd ks k).goals (Fin.last n)).length = k := by
  simp [latAdd, latModel, SemiMarkovModel.addHuman, RoundModel.addHuman]

/-- **The bystander keeps the old behaviour**: the first `n` actions of the sure joint action of
`n + 1` humans are the sure joint action of `n` humans.

* `n`: the number of old humans (implicit)
* `ks`: the number of goals of each old human
* `k`: the number of goals of the new human

The result is `KeepsOldBehaviour` of the data of `latAdd ks k`. -/
theorem latAdd_keeps (ks : Fin n → ℕ) (k : ℕ) :
    (latModel ks).toRoundModel.KeepsOldBehaviour (List.range k)
      (fun _ _ _ => FinDist.pure (List.replicate (n + 1) ()))
      (fun _ => FinDist.pure (List.replicate (n + 1) ())) := by
  have e : ((FinDist.pure (List.replicate (n + 1) ()) : FinDist ℝ (List Unit)).map (List.take n))
      = FinDist.pure (List.replicate n ()) := by
    simp [FinDist.map, FinDist.pure, List.take_replicate]
  exact ⟨fun _ => by rw [e]; rfl, fun _ _ _ _ => by rw [e]; rfl, fun _ _ _ => by rw [e]; rfl⟩

/-- **(P4a) at the profile of the model of whole goal counts**: in `latModel ks` the human `i`
has the power `λ ld (ks i)` (`ipv_eq`); the bystander of `latAdd ks k` has the power `λ ld k`,
the old humans keep theirs, so the aggregate with the bystander is that of the profile with the
added entry `λ ld k`, and (P4a) on the well-formed models gives the bound.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `h3`: (C3-t)
* `lam`: the factor `λ` (implicit)
* `φ`: the generator (implicit)
* `hφ1`: `φ 1 = 1`
* `hv`: every realised filled profile `m` has the power `λ ld Σ φ(m)`
* `hP1`: (P1a)
* `hP4`: (P4a) on the well-formed models
* `n`: the number of humans (implicit)
* `hn`: `0 < n`
* `ks`: the number of goals of each human
* `hks`: every human has a goal

The result is `LatLimAt (ppF I P) λ` at the profile `{λ ld (ks i)}`. -/
theorem latLimAt_ks {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ} (h3 : AxiomC3tSM C)
    {lam : ℝ} {φ : ℝ → ℝ} (hφ1 : φ 1 = 1)
    (hv : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → SMIPC01.Fill m →
      v = lam * Real.logb 2 (m.map φ).sum)
    (hP1 : AxiomP1aSM I P) (hP4 : AxiomP4aSMWF I P) (hn : 0 < n) (ks : Fin n → ℕ)
    (hks : ∀ i, 1 ≤ ks i) :
    LatLimAt (SMMulti.ppF I P) lam
      (((List.finRange n).map fun i => lam * Real.logb 2 (ks i) : List ℝ) : Multiset ℝ) := by
  intro ε hε
  have hM := latModel_wf ks
  have hgoal : ∀ h, (latModel ks).goals h ≠ [] := fun h => by
    simp only [latModel, ne_eq, List.range_eq_nil]
    have := hks h
    omega
  have hr : IsPolicy (latModel ks).robotMenu fun _ => (FinDist.pure () : FinDist ℝ Unit) :=
    unit_isPolicy _ fun _ => List.mem_singleton.2 rfl
  have hh : ∀ h, IsPolicy ((latModel ks).humanMenu h)
      fun _ => (FinDist.pure () : FinDist ℝ Unit) :=
    fun _ => unit_isPolicy _ fun _ => List.mem_singleton.2 rfl
  have hA := sit_adm (latModel ks) hM (fun _ _ => rfl) hgoal hr hh
  have hne : ((latModel ks).sit (fun _ => FinDist.pure ()) fun _ _ => FinDist.pure ()).humans
      ≠ [] := by
    simp only [SemiMarkovModel.sit, ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
    omega
  obtain ⟨B, hB⟩ := hP4 (latModel ks) (fun _ => FinDist.pure ()) (fun _ _ => FinDist.pure ()) ()
    hM hA (fun _ _ _ => rfl) hne ε hε
  refine ⟨B, fun k hk hBk => ?_⟩
  have hM' := latAdd_wf ks k
  have hgoal' : ∀ h, (latAdd ks k).goals h ≠ [] := fun h => by
    intro h0
    have := congrArg List.length h0
    rw [List.length_nil] at this
    by_cases hh : h.val < n
    · have e : h = (⟨h.val, hh⟩ : Fin n).castSucc := Fin.ext rfl
      rw [e, latAdd_goals_castSucc] at this
      have := hks ⟨h.val, hh⟩
      omega
    · obtain rfl : h = Fin.last n := Fin.ext (by simp; omega)
      rw [latAdd_goals_last] at this
      omega
  have htgt' : ∀ g s, (latAdd ks k).target g s = true := fun g _ => by cases g <;> rfl
  have hr' : IsPolicy (latAdd ks k).robotMenu fun _ => (FinDist.pure () : FinDist ℝ Unit) :=
    unit_isPolicy _ fun _ => List.mem_singleton.2 rfl
  have hh' : ∀ h, IsPolicy ((latAdd ks k).humanMenu h)
      fun _ => (FinDist.pure () : FinDist ℝ Unit) := fun h => unit_isPolicy _ fun _ => by
    simp only [latAdd, latModel, SemiMarkovModel.addHuman, RoundModel.addHuman]
    split_ifs <;> exact List.mem_singleton.2 rfl
  have hA' := sit_adm (latAdd ks k) hM' htgt' hgoal' hr' hh'
  have ipv₁ := ipv_eq h3 hφ1 hv (latModel ks) hM (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    hA
  have ipv₂ := ipv_eq h3 hφ1 hv (latAdd ks k) hM' (fun _ => rfl) (fun _ _ => rfl) htgt' hA'
  have hnew := ipv₂ (Fin.last n) (hgoal' _) ()
  rw [latAdd_goals_last] at hnew
  have key := hB (fun _ => [()]) (List.range k) (fun _ _ => true)
    (fun _ _ _ => FinDist.pure (List.replicate (n + 1) ()))
    (fun _ => FinDist.pure (List.replicate (n + 1) ())) (fun _ _ => FinDist.pure ()) hM' hA'
    (fun _ _ _ => rfl) (fun _ => rfl) (latAdd_keeps ks k) (by
      show B < ((latAdd ks k).sit _ _).ipv I _ _
      rw [hnew]
      exact hBk)
  -- the two realised profiles
  have r₀ : SMPPAt I P (((List.finRange n).map fun i => lam * Real.logb 2 (ks i) : List ℝ) :
      Multiset ℝ) (((latModel ks).sit (fun _ => FinDist.pure ()) fun _ _ => FinDist.pure ()).ppv
        P (RoundState.round ())) := by
    refine ⟨_, RoundState.round (), hA, fun _ _ _ => rfl, hne, rfl, ?_, rfl⟩
    refine congrArg _ (List.map_map.trans (List.map_congr_left fun i _ => ?_))
    show ((latModel ks).sit _ _).ipv I (RoundMover.human i) (RoundState.round ()) = _
    rw [ipv₁ i (hgoal i) ()]
    simp [latModel]
  have r₁ : SMPPAt I P ((lam * Real.logb 2 k) ::ₘ
      (((List.finRange n).map fun i => lam * Real.logb 2 (ks i) : List ℝ) : Multiset ℝ))
      (((latAdd ks k).sit (fun _ => FinDist.pure ()) fun _ _ => FinDist.pure ()).ppv
        P (RoundState.round ())) := by
    refine ⟨_, RoundState.round (), hA', fun _ _ _ => rfl, by simp [SemiMarkovModel.sit], rfl,
      ?_, rfl⟩
    have e : (((List.finRange (n + 1)).map
        (RoundMover.human : Fin (n + 1) → RoundMover (n + 1))).map
        (fun h => ((latAdd ks k).sit (fun _ => FinDist.pure ()) fun _ _ => FinDist.pure ()).ipv I
          h (RoundState.round ())) : List ℝ)
        = ((List.finRange n).map fun i => lam * Real.logb 2 (ks i)) ++ [lam * Real.logb 2 k] := by
      refine List.map_map.trans ?_
      rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton]
      congr 1
      · refine List.map_congr_left fun i _ => ?_
        show ((latAdd ks k).sit _ _).ipv I (RoundMover.human i.castSucc) (RoundState.round ()) = _
        rw [ipv₂ i.castSucc (hgoal' _) (), latAdd_goals_castSucc]
      · show [((latAdd ks k).sit _ _).ipv I (RoundMover.human (Fin.last n))
          (RoundState.round ())] = _
        rw [hnew]
    refine (congrArg (fun l : List ℝ => (l : Multiset ℝ)) e).trans ?_
    exact Multiset.coe_eq_coe.2 (List.perm_append_singleton _ _)
  rw [SMMulti.ppF_eq hP1 r₀, SMMulti.ppF_eq hP1 r₁]
  exact key

/-- **(P4a) at every profile of whole goal counts**: such a profile is `{λ ld (ks i)}` for some
counts `ks i ≥ 1` (`SMMulti.exists_vec`), so `latLimAt_ks` applies.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `h3`: (C3-t)
* `lam`: the factor `λ` (implicit)
* `φ`: the generator (implicit)
* `hφ1`: `φ 1 = 1`
* `hv`: every realised filled profile `m` has the power `λ ld Σ φ(m)`
* `hP1`: (P1a)
* `hP4`: (P4a) on the well-formed models
* `m`: the profile (implicit)
* `hm`: `m ≠ 0`
* `hl`: `m` has whole goal counts

The result is `LatLimAt (ppF I P) λ m`. -/
theorem latLimAt {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ} (h3 : AxiomC3tSM C)
    {lam : ℝ} {φ : ℝ → ℝ} (hφ1 : φ 1 = 1)
    (hv : ∀ (m : Multiset ℝ) (v : ℝ), SMIPAt C I m v → SMIPC01.Fill m →
      v = lam * Real.logb 2 (m.map φ).sum)
    (hP1 : AxiomP1aSM I P) (hP4 : AxiomP4aSMWF I P) {m : Multiset ℝ} (hm : m ≠ 0)
    (hl : LatProfile lam m) : LatLimAt (SMMulti.ppF I P) lam m := by
  obtain ⟨a, ha⟩ := SMMulti.exists_vec (rfl : Multiset.card m = Multiset.card m)
  have hc : ∀ i, ∃ j : ℕ, 1 ≤ j ∧ a i = lam * Real.logb 2 j := fun i =>
    hl (a i) (by rw [← ha]; exact Multiset.mem_coe.2 (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))
  choose ks hks hka using hc
  have e : ((List.finRange (Multiset.card m)).map fun i => lam * Real.logb 2 (ks i) : List ℝ)
      = (List.finRange (Multiset.card m)).map a :=
    List.map_congr_left fun i _ => (hka i).symm
  have := latLimAt_ks h3 hφ1 hv hP1 hP4 (Multiset.card_pos.2 hm) ks hks
  rwa [e, ha] at this

end Lat

/-! ### The log-sum form -/

/-- **The log-sum form on the SemiMarkov domain**: under Q1 for sequences and for lotteries, Q3,
the level C, (I1a) to (I4b), (I7-S), (P1a), (P2a), (P8-S), (P3a), (P4a) on the well-formed
models and (P5-SC), the aggregate has the log-sum form on every realised profile. The aggregate
of the realised profiles is a function `ppF` ((P1a)); every non-empty real profile is realised,
and two profiles of one size with their shifts by `λ ld k` by one static pair
(`SMMulti.multiPair`), so (P5-SC) gives the shifts of `pLatLine_logSum`; (P4a) holds at the
profiles of whole goal counts (`latLimAt`); `ppF {x} = κ x` by `SMIPC01.one_linear`.

* `C`: the capability object (implicit)
* `I`: the individual power object (implicit)
* `P`: the aggregate object (implicit)
* `hQ1`: Q1 for sequences (`QuasiArithRepSeq`)
* `hQL`: Q1 for lotteries (`QuasiArithRepLottery`)
* `hAO`: Q3 (`AdditiveOuter`)
* `h1`, `h2`, `h3`, `h4`, `h5`: (C1c), (C2a), (C3-t), (C4-t) and (C5a), read at the end of the
  event
* `hI1`, `hI2`, `hI3`, `hI4`: (I1a), (I2a), (I3a) and (I4b)
* `hI7`: (I7-S)
* `hP1`, `hP2`, `hP8`, `hP3`: (P1a), (P2a), (P8-S) and (P3a)
* `hP4`: (P4a) on the well-formed models (`AxiomP4aSMWF`)
* `hP5`: (P5-SC)

The result is `SMPPLogSumForm I P`. -/
theorem logSumForm {C : GACObject ℝ} {I : IPObject ℝ} {P : PPObject ℝ}
    (hQ1 : QuasiArithRepSeq) (hQL : QuasiArithRepLottery)
    (hAO : AdditiveOuter) (h1 : AxiomC1cSM C) (h2 : AxiomC2aSM C) (h3 : AxiomC3tSM C)
    (h4 : AxiomC4tSMEnd C) (h5 : AxiomC5aSMEnd C) (hI1 : AxiomI1aSM C I) (hI2 : AxiomI2aSM C I)
    (hI3 : AxiomI3aSM C I) (hI4 : AxiomI4bSM C I) (hI7 : AxiomI7SSM I) (hP1 : AxiomP1aSM I P)
    (hP2 : AxiomP2aSM I P) (hP8 : AxiomP8SSM P) (hP3 : AxiomP3aSM I P)
    (hP4 : AxiomP4aSMWF I P) (hP5 : AxiomP5SCSM P) : SMPPLogSumForm I P := by
  have hF := smFirstTheoremGACEnd hQL hAO C h1 h2 h3 h4 h5
  have hmem := SMLeak.capv_mem_Icc_of_axioms h1 h2 h3 h4 h5
  obtain ⟨lam, φ, hlam, hφc, hφm, hφ0, hφ1, hv⟩ :=
    SMIPC01.logForm_filled hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7
  obtain ⟨κ, hκ, hκv⟩ :=
    SMIPC01.one_linear hQ1 hQL hAO h1 h2 h3 h4 h5 hI1 hI2 hI3 hI4 hI7 hP1 hP2 hP8
  have hmapc : ∀ {N : ℕ} (a : Fin N → ℝ) (s : ℝ),
      (((List.finRange N).map a : List ℝ) : Multiset ℝ).map (· + s)
        = ((List.finRange N).map fun i => a i + s : List ℝ) := fun a s => by
    rw [Multiset.map_coe, List.map_map]
    rfl
  -- two profiles of one size and their shifts, realised by one static pair
  have hpair : ∀ (m m' : Multiset ℝ) (k : ℕ), Multiset.card m = Multiset.card m' → m ≠ 0 →
      1 ≤ k → SMPPAt I P m (SMMulti.ppF I P m) ∧ SMPPAt I P m' (SMMulti.ppF I P m') ∧
      SMMulti.ppF I P (m.map (· + lam * Real.logb 2 k)) - SMMulti.ppF I P m
        = SMMulti.ppF I P (m'.map (· + lam * Real.logb 2 k)) - SMMulti.ppF I P m' := by
    intro m m' k hc hm hk
    obtain ⟨a₀, ha₀⟩ := SMMulti.exists_vec (rfl : Multiset.card m = Multiset.card m)
    obtain ⟨a₁, ha₁⟩ := SMMulti.exists_vec hc.symm
    obtain ⟨σ₁, σ₂, μ, κ', x, x₂, hst, hU₁, hU₂, hne, hgc, hR, hR'⟩ :=
      SMMulti.multiPair I P hF hmem hlam hφc hφm hφ0 hφ1 hv hI7 (Multiset.card_pos.2 hm)
        (fun l => if l then a₁ else a₀) hk
    have r₀ := hR false
    have r₁ := hR true
    have r₀' := hR' false
    have r₁' := hR' true
    simp only [Bool.false_eq_true, ite_false, ite_true] at r₀ r₁ r₀' r₁'
    rw [ha₀] at r₀
    rw [ha₁] at r₁
    rw [← hmapc, ha₀] at r₀'
    rw [← hmapc, ha₁] at r₁'
    refine ⟨(SMMulti.ppF_eq hP1 r₀).symm ▸ r₀, (SMMulti.ppF_eq hP1 r₁).symm ▸ r₁, ?_⟩
    rw [SMMulti.ppF_eq hP1 r₀, SMMulti.ppF_eq hP1 r₁, SMMulti.ppF_eq hP1 r₀',
      SMMulti.ppF_eq hP1 r₁']
    exact hP5 σ₁ σ₂ μ κ' (x false) x₂ σ₁ σ₂ μ κ' (x true) x₂ k (hst false) hU₁ hU₂ hne
      (hst true) hU₁ hU₂ hne rfl hgc hgc
  have hreal : ∀ m : Multiset ℝ, m ≠ 0 → SMPPAt I P m (SMMulti.ppF I P m) := fun m hm =>
    (hpair m m 1 rfl hm le_rfl).1
  have hc0 : ∀ (x : ℝ) (r : Multiset ℝ), x ::ₘ r ≠ 0 := fun _ _ => Multiset.cons_ne_zero
  obtain ⟨κ'', ξ, hκ'', hξ, hform⟩ := pLatLine_logSum (Φ := SMMulti.ppF I P) hQ1
    (fun r x y hxy => hP2.1 r x y _ _ (hreal _ (hc0 _ _)) (hreal _ (hc0 _ _)) hxy)
    (fun m hm ε hε => by
      obtain ⟨δ, hδ, H⟩ := hP2.2 m _ (hreal m hm) ε hε
      exact ⟨δ, hδ, fun m' hm' hn => H m' _ (hreal m' hm') hn⟩)
    (fun r₁ r₂ z z' hc => hP3 r₁ r₂ z z' _ _ _ _ hc (hreal _ (hc0 _ _)) (hreal _ (hc0 _ _))
      (hreal _ (hc0 _ _)) (hreal _ (hc0 _ _)))
    hlam (fun m m' k hm hc hk => (hpair m m' k hc hm hk).2.2)
    (fun m hm hl => latLimAt h3 hφ1 hv hP1 hP4 hm hl)
    hκ (fun x => hκv x _ (hreal {x} (Multiset.singleton_ne_zero x)))
  refine ⟨κ'', ξ, hκ'', hξ, fun m v h => ?_⟩
  rw [← SMMulti.ppF_eq hP1 h]
  exact hform m (SMMulti.ne_zero_of_smPPAt h)

end SMLat

end SafeAgents
