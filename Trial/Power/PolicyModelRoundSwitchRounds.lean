import Trial.Power.PolicyModelRoundSwitchData

/-!
# The switching basis on the Round domain, round by round (trial; plan task 3.6, ruling 74 (c))

The recursion of `RoundModel.switchingValue` from one start of a round to the next, for all policy
models before and after the change and for the path that obey their laws.

* `RoundModel.switchingValue_terminal`: the values at a terminal state.
* `RoundModel.switchingValue_start`: the robot's move at the start of a round.
* `RoundModel.switchingValue_action`: the humans' moves and the landing by chance, joined to one
  mean over the humans' joint action and the next state.
-/

namespace SafeAgents

open EventGameForm

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [IsStrictOrderedRing K] in
/-- auxiliary: the weighted component after a move, with the change drawn once per round

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`:
  equality in `St` can be decided; equality in `Ar` can be decided; equality in `Ah` can be decided;
  `K` is a field; `K` is linearly ordered
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `m`: the move
* `v`: the value at the landing state
* `b`, `i`: whether the change has happened, and the aim

The result: the component goes on as it is at a sub-move; at the landing by chance it is
discounted and, before the change, mixed with the changed one; it is dropped after the goal. -/
theorem RoundModel.switchNext_round (M : RoundModel n St Ar Ah Γ K) (p γh γr : K)
    (F : St → (Fin n × Γ → K) → K) (m : Move M.sig (RoundState St Ar Ah))
    (v : (Bool × (Fin n × Γ) → K) × K) (b : Bool) (i : Fin n × Γ) :
    switchNext (M.powerData γh γr F) (.ofStay (M.powerData γh γr F) (roundStay p)) m v (b, i)
      = M.missed i m * if m.e = .chance then
          γh * if b then v.1 (true, i) else p * v.1 (true, i) + (1 - p) * v.1 (false, i)
        else v.1 (b, i) := by
  by_cases hc : m.e = RoundMover.chance <;> cases b <;>
    simp only [switchNext, SwitchWeights.ofStay, roundStay, RoundModel.powerData, hc, ↓reduceIte,
      Bool.false_eq_true] <;> ring

variable {M : RoundModel n St Ar Ah Γ K} {p γh γr : K} {F : St → (Fin n × Γ → K) → K}
  {planned alt : Fin n × Γ → PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)}
  {path : PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)}
  {V : RoundState St Ar Ah → (Bool × (Fin n × Γ) → K) × K}

/-- auxiliary: the value of the switching basis solves the equations of its recursion

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `planned`, `alt`: a policy model for each human with a goal (implicit)
* `path`: an element of `PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`: the laws of the model
* `hpl`, `ha`, `hp`: the policy models before and after the change and for the path obey their laws
* `V`, `hV`: the value of the switching basis
* `x`: the state

The result is the equation at `x`. -/
theorem RoundModel.switchingValue_eq (hM : M.WF) (hpl : ∀ i, (planned i).IsModel M.toGame)
    (ha : ∀ i, (alt i).IsModel M.toGame) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F planned alt path) (x : RoundState St Ar Ah) :
    V x = (switchStaged M.toGame (M.powerData γh γr F)
      (.ofStay (M.powerData γh γr F) (roundStay p)) planned alt path).step x V := by
  subst hV
  exact Staged.value_eq (M.toRoundForm.toGame_wf hM.form).rank_lt
    (switchStaged_local _ _ _ hpl ha hp (fun _ => M.believed_onMenu _) (M.believed_onMenu _)) _ x

/-- **The values at a terminal state**: a component is 1 in the goal and 0 outside it, and the
aggregate is the per-state term.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `planned`, `alt`: a policy model for each human with a goal (implicit)
* `path`: an element of `PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`, `hpl`, `ha`, `hp`, `V`, `hV`: as in `RoundModel.switchingValue_eq`
* `s`, `hs`: the terminal state

The result is the pair of the two equations. -/
theorem RoundModel.switchingValue_terminal (hM : M.WF) (hpl : ∀ i, (planned i).IsModel M.toGame)
    (ha : ∀ i, (alt i).IsModel M.toGame) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F planned alt path) {s : St} (hs : M.terminal s = true) :
    (∀ b i, (V (.round s)).1 (b, i) = if M.target i.2 s then 1 else 0) ∧
      (V (.round s)).2 = F s fun i => (V (.round s)).1 (false, i) := by
  let T := switchStaged M.toGame (M.powerData γh γr F)
    (.ofStay (M.powerData γh γr F) (roundStay p)) planned alt path
  have h : V (.round s) = T.step (.round s) V :=
    RoundModel.switchingValue_eq hM hpl ha hp hV (.round s)
  have hx : M.toGame.pre (.round s) = FinDist.zero := by
    have h0 : M.toGame.pre (.round s)
      = if M.terminal s then FinDist.zero else FinDist.pure (.robot, .round s) := rfl
    rw [h0, hs]; rfl
  have ht : M.toGame.isTerminal (.round s) = true := by
    show (M.toGame.pre (.round s)).entries.isEmpty = true
    rw [hx]; rfl
  constructor
  · intro b i
    rw [h]
    show (if M.toGame.isTerminal (.round s) then (if M.target i.2 s then (1 : K) else 0) else 0)
      + (M.toGame.pre (.round s)).expect (fun q =>
        (T.act (.round s) q.1 q.2 fun a => T.land (.round s) q.1 q.2 a V).1 (b, i)) = _
    rw [ht, hx, FinDist.expect_zero, add_zero, ite_eq_left rfl]
  · have h2 : (V (.round s)).2 = F s (fun i => (T.step (.round s) V).1 (false, i))
        + (M.toGame.pre (.round s)).expect (fun q =>
          (T.act (.round s) q.1 q.2 fun a => T.land (.round s) q.1 q.2 a V).2) :=
      congrArg Prod.snd h
    rw [← h, hx, FinDist.expect_zero, add_zero] at h2
    exact h2

/-- **The robot's move at the start of a round**: a component is the mean of the values of the
robot's actions under the model with its flag, the aggregate is the per-state term plus the mean
under `path`; the value of an action is that of the state after it, and 1 in the goal.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `planned`, `alt`: a policy model for each human with a goal (implicit)
* `path`: an element of `PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`, `hpl`, `ha`, `hp`, `V`, `hV`: as in `RoundModel.switchingValue_eq`
* `s`, `hs`: the state, which is not terminal

The result: there are values `q` of the actions with these four equations. -/
theorem RoundModel.switchingValue_start (hM : M.WF) (hpl : ∀ i, (planned i).IsModel M.toGame)
    (ha : ∀ i, (alt i).IsModel M.toGame) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F planned alt path) {s : St} (hs : M.terminal s = false) :
    ∃ q : RoundAct Ar Ah → (Bool × (Fin n × Γ) → K) × K,
      (∀ ar b i, (q (.r ar)).1 (b, i)
        = if M.target i.2 s then 1 else (V (.mid s ar [])).1 (b, i)) ∧
      (∀ ar, (q (.r ar)).2 = (V (.mid s ar [])).2) ∧
      (∀ b i, (V (.round s)).1 (b, i)
        = (switchEval planned alt (b, i) .robot (.round s) q).expect fun a => (q a).1 (b, i)) ∧
      (V (.round s)).2 = F s (fun i => (V (.round s)).1 (false, i))
        + (path .robot (.round s) fun a => atFlag false (q a)).expect fun a => (q a).2 := by
  let T := switchStaged M.toGame (M.powerData γh γr F)
    (.ofStay (M.powerData γh γr F) (roundStay p)) planned alt path
  have h : V (.round s) = T.step (.round s) V :=
    RoundModel.switchingValue_eq hM hpl ha hp hV (.round s)
  have hx : M.toGame.pre (.round s) = FinDist.pure (.robot, .round s) := by
    have h0 : M.toGame.pre (.round s)
      = if M.terminal s then FinDist.zero else FinDist.pure (.robot, .round s) := rfl
    rw [h0, hs]; rfl
  have ht : M.toGame.isTerminal (.round s) = false := by
    show (M.toGame.pre (.round s)).entries.isEmpty = false
    rw [hx]; rfl
  refine ⟨fun a => T.land (.round s) .robot (.round s) a V, fun ar b i => ?_, fun ar => ?_,
    fun b i => ?_, ?_⟩
  · show (FinDist.pure (RoundState.mid s ar []) : FinDist K _).expect (fun x' =>
      (M.powerData γh γr F).cm i ⟨.round s, .robot, .round s, .r ar, x'⟩
        + switchNext (M.powerData γh γr F) (.ofStay (M.powerData γh γr F) (roundStay p))
          ⟨.round s, .robot, .round s, .r ar, x'⟩ (V x') (b, i)) = _
    rw [FinDist.expect_pure, RoundModel.switchNext_round]
    by_cases hg : M.target i.2 s = true <;> simp [RoundModel.powerData, RoundModel.missed, hg]
  · show (FinDist.pure (RoundState.mid s ar []) : FinDist K _).expect (fun x' =>
      (M.powerData γh γr F).κ₀ ⟨.round s, .robot, .round s, .r ar, x'⟩ * (V x').2) = _
    rw [FinDist.expect_pure]
    simp [RoundModel.powerData]
  · rw [h]
    show (if M.toGame.isTerminal (.round s) then (M.powerData γh γr F).cont i (.round s) else 0)
      + (M.toGame.pre (.round s)).expect (fun q =>
        (T.act (.round s) q.1 q.2 fun a => T.land (.round s) q.1 q.2 a V).1 (b, i)) = _
    rw [ht, hx, FinDist.expect_pure, switchStaged_act_ai _ _ _ _ _ _ _ _ _ rfl]
    exact zero_add _
  · have h2 : (V (.round s)).2 = F s (fun i => (T.step (.round s) V).1 (false, i))
        + (M.toGame.pre (.round s)).expect (fun q =>
          (T.act (.round s) q.1 q.2 fun a => T.land (.round s) q.1 q.2 a V).2) :=
      congrArg Prod.snd h
    rw [← h, hx, FinDist.expect_pure, switchStaged_act_ai _ _ _ _ _ _ _ _ _ rfl] at h2
    exact h2

/-- **The humans' moves and the landing**: after the robot's action, a component is the discounted
mean over the humans' joint action under the goal and the landing state, where before the change
the change happens with probability `p`; the aggregate is the discounted mean under the
unconditioned joint law.

* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[Field K]`, `[LinearOrder K]`,
  `[IsStrictOrderedRing K]`: equality in `St` can be decided; equality in `Ar` can be decided;
  equality in `Ah` can be decided; `K` is a field; `K` is linearly ordered; sums and products in `K`
  respect the order strictly
* `planned`, `alt`: a policy model for each human with a goal (implicit)
* `path`: an element of `PolicyModel M.sig (RoundState St Ar Ah) K ((Fin n × Γ → K) × K)`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`, `M`, `p`, `γh`, `γr`, `F`: as in `RoundModel.switchingValue`
* `hM`, `hpl`, `ha`, `hp`, `V`, `hV`: as in `RoundModel.switchingValue_eq`
* `s`, `hs`: the state, which is not terminal
* `ar`, `har`: the robot's action, on its menu

The result is the pair of the two equations, the first for the listed goals. -/
theorem RoundModel.switchingValue_action (hM : M.WF) (hpl : ∀ i, (planned i).IsModel M.toGame)
    (ha : ∀ i, (alt i).IsModel M.toGame) (hp : path.IsModel M.toGame)
    (hV : V = M.switchingValue p γh γr F planned alt path) {s : St} (hs : M.terminal s = false)
    {ar : Ar} (har : ar ∈ M.robotMenu s) :
    (∀ b h, ∀ g ∈ M.goals h, (V (.mid s ar [])).1 (b, (h, g))
      = (M.cond h g s).expect fun as => (M.trans s ar as).expect fun s' =>
        γh * if b then (V (.round s')).1 (true, (h, g)) else
          p * (V (.round s')).1 (true, (h, g)) + (1 - p) * (V (.round s')).1 (false, (h, g))) ∧
    (V (.mid s ar [])).2 = (M.joint s).expect fun as => (M.trans s ar as).expect fun s' =>
      γr * (V (.round s')).2 := by
  let T := switchStaged M.toGame (M.powerData γh γr F)
    (.ofStay (M.powerData γh γr F) (roundStay p)) planned alt path
  -- a state with one draw
  have hd : ∀ x e y, M.toGame.pre x = FinDist.pure (e, y) →
      (∀ k, (V x).1 k = (T.act x e y fun a => T.land x e y a V).1 k) ∧
        (V x).2 = (M.powerData γh γr F).F x (fun i => (V x).1 (false, i))
          + (T.act x e y fun a => T.land x e y a V).2 := by
    intro x e y hx
    have h : V x = T.step x V := RoundModel.switchingValue_eq hM hpl ha hp hV x
    have ht : M.toGame.isTerminal x = false := by
      show (M.toGame.pre x).entries.isEmpty = false
      rw [hx]; rfl
    constructor
    · intro k
      rw [h]
      show (if M.toGame.isTerminal x then (M.powerData γh γr F).cont k.2 x else 0)
        + (M.toGame.pre x).expect (fun q =>
          (T.act x q.1 q.2 fun a => T.land x q.1 q.2 a V).1 k) = _
      rw [ht, hx, FinDist.expect_pure]
      exact zero_add _
    · have h2 : (V x).2 = (M.powerData γh γr F).F x (fun i => (T.step x V).1 (false, i))
          + (M.toGame.pre x).expect (fun q =>
            (T.act x q.1 q.2 fun a => T.land x q.1 q.2 a V).2) := congrArg Prod.snd h
      rw [← h, hx, FinDist.expect_pure] at h2
      exact h2
  have hpre : ∀ ar as, M.toGame.pre (.mid s ar as) = if M.validMid s ar as then
      if h : as.length < n then FinDist.pure (.human ⟨as.length, h⟩, .mid s ar as)
      else FinDist.pure (.chance, .mid s ar as) else FinDist.zero := fun _ _ => rfl
  constructor
  · intro b h g hg
    refine M.toRoundForm.domQB_chain_start hM.form (M.cond h g) hs (hM.cond_joint h g hg s hs)
      (fun x => (V x).1 (b, (h, g))) (fun ar as => (M.trans s ar as).expect fun s' =>
        γh * if b then (V (.round s')).1 (true, (h, g)) else
          p * (V (.round s')).1 (true, (h, g)) + (1 - p) * (V (.round s')).1 (false, (h, g)))
      (fun ar as hl hv => ?_) (fun ar as hv hl => ?_) har
    · show (V (.mid s ar as)).1 (b, (h, g)) = _
      rw [(hd (.mid s ar as) (.human ⟨as.length, hl⟩) (.mid s ar as) (by simp [hpre, hv, hl])).1,
        switchStaged_act_other _ _ _ _ _ _ _ _ _ (by simp [RoundModel.powerData])]
      show ((FinDist.condNext (M.cond h g s) as (M.humanMenu ⟨as.length, hl⟩ s)).map
        RoundAct.h).expect (fun a => (T.land (.mid s ar as) (.human ⟨as.length, hl⟩)
          (.mid s ar as) a V).1 (b, (h, g))) = _
      rw [FinDist.expect_map]
      refine congrArg _ (funext fun ah => ?_)
      show (FinDist.pure (RoundState.mid s ar (as ++ [ah])) : FinDist K _).expect (fun x' =>
        (M.powerData γh γr F).cm (h, g)
            ⟨.mid s ar as, .human ⟨as.length, hl⟩, .mid s ar as, .h ah, x'⟩
          + switchNext (M.powerData γh γr F) (.ofStay (M.powerData γh γr F) (roundStay p))
            ⟨.mid s ar as, .human ⟨as.length, hl⟩, .mid s ar as, .h ah, x'⟩ (V x')
            (b, (h, g))) = _
      rw [FinDist.expect_pure, RoundModel.switchNext_round]
      simp [RoundModel.powerData, RoundModel.missed]
    · show (V (.mid s ar as)).1 (b, (h, g)) = _
      rw [(hd (.mid s ar as) .chance (.mid s ar as) (by simp [hpre, hv, hl])).1,
        switchStaged_act_other _ _ _ _ _ _ _ _ _ (by simp [RoundModel.powerData])]
      show (FinDist.pure RoundAct.go : FinDist K (RoundAct Ar Ah)).expect (fun a =>
        (T.land (.mid s ar as) .chance (.mid s ar as) a V).1 (b, (h, g))) = _
      rw [FinDist.expect_pure]
      show ((M.trans s ar as).map RoundState.round).expect (fun x' =>
        (M.powerData γh γr F).cm (h, g) ⟨.mid s ar as, .chance, .mid s ar as, .go, x'⟩
          + switchNext (M.powerData γh γr F) (.ofStay (M.powerData γh γr F) (roundStay p))
            ⟨.mid s ar as, .chance, .mid s ar as, .go, x'⟩ (V x') (b, (h, g))) = _
      rw [FinDist.expect_map]
      refine congrArg _ (funext fun s' => ?_)
      rw [RoundModel.switchNext_round]
      simp [RoundModel.powerData, RoundModel.missed]
  · refine M.toRoundForm.domQB_chain_start hM.form M.joint hs (hM.joint_joint s hs)
      (fun x => (V x).2) (fun ar as => (M.trans s ar as).expect fun s' => γr * (V (.round s')).2)
      (fun ar as hl hv => ?_) (fun ar as hv hl => ?_) har
    · show (V (.mid s ar as)).2 = _
      rw [(hd (.mid s ar as) (.human ⟨as.length, hl⟩) (.mid s ar as) (by simp [hpre, hv, hl])).2,
        switchStaged_act_other _ _ _ _ _ _ _ _ _ (by simp [RoundModel.powerData])]
      show (0 : K) + ((FinDist.condNext (M.joint s) as (M.humanMenu ⟨as.length, hl⟩ s)).map
        RoundAct.h).expect (fun a => (T.land (.mid s ar as) (.human ⟨as.length, hl⟩)
          (.mid s ar as) a V).2) = _
      rw [zero_add, FinDist.expect_map]
      refine congrArg _ (funext fun ah => ?_)
      show (FinDist.pure (RoundState.mid s ar (as ++ [ah])) : FinDist K _).expect (fun x' =>
        (M.powerData γh γr F).κ₀
          ⟨.mid s ar as, .human ⟨as.length, hl⟩, .mid s ar as, .h ah, x'⟩ * (V x').2) = _
      rw [FinDist.expect_pure]
      simp [RoundModel.powerData]
    · show (V (.mid s ar as)).2 = _
      rw [(hd (.mid s ar as) .chance (.mid s ar as) (by simp [hpre, hv, hl])).2,
        switchStaged_act_other _ _ _ _ _ _ _ _ _ (by simp [RoundModel.powerData])]
      show (0 : K) + (FinDist.pure RoundAct.go : FinDist K (RoundAct Ar Ah)).expect (fun a =>
        (T.land (.mid s ar as) .chance (.mid s ar as) a V).2) = _
      rw [zero_add, FinDist.expect_pure]
      show ((M.trans s ar as).map RoundState.round).expect (fun x' =>
        (M.powerData γh γr F).κ₀ ⟨.mid s ar as, .chance, .mid s ar as, .go, x'⟩ * (V x').2) = _
      rw [FinDist.expect_map]
      refine congrArg _ (funext fun s' => ?_)
      simp [RoundModel.powerData]

end SafeAgents
