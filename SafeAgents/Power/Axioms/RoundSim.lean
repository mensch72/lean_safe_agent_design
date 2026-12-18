import SafeAgents.Models.RoundImage
import SafeAgents.Power.Metrics

/-!
# One round of the capability on the images of the Round domain

Two lemmas on a round of an image of a form of the Round domain (`RoundForm.toGame`) with any law
of the waiting times, as the Tick and the SemiMarkov domains have, for the goal-attainment
capability `EventGameForm.gac` under the policy that closes the image with the robot as the own
mover:

* `RoundForm.domQB_gacBelow_round`: the chain rule over a round, with the weight 1 for every
  sub-move: from the start of a round, `gacBelow` is the expectation over the robot's action, the
  joint action and the landing of the weight of the landing times the capability at the landing;
* `RoundForm.domQB_gacBelow_sim`: two starts of rounds with the same data have the same
  `gacBelow`, if their landings have the same capabilities; no joint law is asked.

They serve the operations of the Tick and the SemiMarkov domains
(`SafeAgents/Power/Axioms/TickOps.lean`, `SafeAgents/Power/Axioms/SemiMarkovOps.lean`).  Added in
Phase A (plan task 3.8 (b)); the names carry the prefix `domQB`.
-/

namespace SafeAgents

namespace RoundForm

variable {n : ℕ} {St St' Ar Ah K : Type} [DecidableEq St] [DecidableEq St'] [DecidableEq Ar]
  [DecidableEq Ah]

omit [DecidableEq St'] in
/-- **The rank law of the image with other waits**: an event game form that is the image of a form
of the Round domain with another law of the waiting times has the rank law, as the image has.

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality, which the
  interpreted signature needs
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `F`: the form
* `hF`: the laws of the form
* `G`: the event game form
* `hG`: `G` is the image `F.toGame` with the waits `G.hold`

The result is the rank law of `G`. -/
theorem domQB_rankLaw [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold }) :
    G.RankLaw := by
  rw [hG]
  exact (F.toGame_wf hF).rank_lt

omit [DecidableEq St'] in
/-- **The closed policy of the image with other waits is on the menus** where the robot's policy is
(`domQB_closeWith_onMenu`, read on `G`).

* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_rankLaw`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`: the division of the conditional laws
* `[DecidableEq K]`: the test of the mass 0 in the conditional laws
* `F`: the form
* `G`: the event game form
* `hG`: `G` is the image `F.toGame` with the waits `G.hold`
* `πr`: the robot's policy
* `hr`: `πr` charges only actions of the robot's menu
* `πh`: the humans' part of the profile (not read)
* `ν`: the joint law of the humans at each state

The result is `StatePolicy.OnMenu` of the closed policy at `G`. -/
theorem domQB_onMenu [Field K] [DecidableEq K] (F : RoundForm n St Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    {πr : St → FinDist K Ar} (hr : ∀ s a, (πr s).Charges a → a ∈ F.robotMenu s)
    (πh : Fin n → St → FinDist K Ah) (ν : St → FinDist K (List Ah)) :
    (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
      (F.toInfoPolicy ν)).OnMenu G := by
  rw [hG]
  exact F.domQB_closeWith_onMenu hr πh ν

omit [DecidableEq St'] in
/-- **The waypoints of the image with other waits**: only the landing of chance is a waypoint.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_rankLaw`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Semiring K]`: the scalars
* `F`: the form
* `G`: the event game form
* `hG`: `G` is the image `F.toGame` with the waits `G.hold`
* `e`: the mover of the event
* `y`: the state at which the event starts

The result is `G.wp e y = decide (e = RoundMover.chance)`. -/
theorem domQB_wp [Semiring K] (F : RoundForm n St Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (e : RoundMover n) (y : RoundState St Ar Ah) :
    G.wp e y = decide (e = RoundMover.chance) := by
  rw [hG]
  rfl

omit [DecidableEq St] [DecidableEq St'] [DecidableEq Ar] [DecidableEq Ah] in
/-- **The point mass on a joint action is a joint law** at a state where every human's menu
holds the action.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_rankLaw`
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: an ordered semiring
* `F`: the form
* `s`: the state
* `ah`: the action of every human
* `hm`: `ah` is on the menu of every human at `s`

The result: the point mass on `List.replicate n ah` is a probability that charges only joint
actions at `s`. -/
theorem domQB_joint_pure [Semiring K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (s : St) (ah : Ah)
    (hm : ∀ i, ah ∈ F.humanMenu i s) :
    (FinDist.pure (List.replicate n ah) : FinDist K (List Ah)).IsProb ∧
      ∀ as, (FinDist.pure (List.replicate n ah) : FinDist K (List Ah)).Charges as →
        F.JointAction s as := by
  refine ⟨FinDist.isProb_pure _, fun as has => ?_⟩
  rw [FinDist.Charges.of_pure has]
  refine ⟨by simp, by simp, fun i a ha => ?_⟩
  have : a = ah := by
    rw [List.getElem?_replicate] at ha
    split_ifs at ha; simp_all
  subst this
  exact hm i

omit [DecidableEq St'] in
/-- **One round of the capability, by the chain rule**: from the start of a round at a state that
is not terminal, under a weight that gives every move but the landing the weight 1, the value of
`gacBelow` is the expectation over the robot's action, the joint action and the landing of the
weight of the landing times the capability at the landing.  The joint law is asked to be a joint
law at `s` only.  In a formula:
`gacBelow(round s) = E_{ar ∼ πr s} E_{l ∼ ν s} E_{s₁ ∼ T(s, ar, l)}[w(landing) · C(round s₁)]`.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_rankLaw`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: `K` is an ordered field
* `[DecidableEq K]`: the test of the mass 0 in the conditional laws
* `F`: the form
* `hF`: the laws of the form
* `G`: the event game form
* `hG`: `G` is the image `F.toGame` with the waits `G.hold`
* `w`: the weight of every move
* `hw`: every move that is not the landing of chance weighs 1
* `πr`: the robot's policy
* `hr`: `πr` charges only actions of the robot's menu
* `πh`: the humans' part of the profile (not read)
* `ν`: the joint law of the humans at each state
* `tg`: the reach goal, as the indicator of its set of states
* `s`: the state at which the round starts
* `hs`: `s` is not terminal
* `hν`: `ν s` is a joint law at `s`

The result is that equation, with `C = G.gac` and the closed policy of the image with the robot
as the own mover, continuation 0. -/
theorem domQB_gacBelow_round [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (w : Move F.sig (RoundState St Ar Ah) → K)
    (hw : ∀ m : Move F.sig (RoundState St Ar Ah), m.e ≠ RoundMover.chance → w m = 1)
    {πr : St → FinDist K Ar} (hr : ∀ s a, (πr s).Charges a → a ∈ F.robotMenu s)
    (πh : Fin n → St → FinDist K Ah) (ν : St → FinDist K (List Ah))
    {tg : RoundState St Ar Ah → Bool} {s : St} (hs : F.terminal s = false)
    (hν : (ν s).IsProb ∧ ∀ as, (ν s).Charges as → F.JointAction s as) :
    G.gacBelow w (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν)) tg (fun _ => 0) (.round s)
      = (πr s).expect fun ar => (ν s).expect fun l => (F.trans s ar l).expect fun s₁ =>
          w ⟨.mid s ar l, RoundMover.chance, .mid s ar l, RoundAct.go, .round s₁⟩ *
            G.gac w (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
              (F.toInfoPolicy ν)) tg (fun _ => 0) (.round s₁) := by
  have hR := domQB_rankLaw F hF G hG
  have hon := domQB_onMenu F G hG hr πh ν
  have hwp := domQB_wp F G hG
  rw [G.gacBelow_eq hR w _ hon, F.domQB_moveLawAt_round G hG w πr πh _ hs]
  simp only [ite_self, zero_add]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  have har : p.1 ∈ F.robotMenu s := hr s p.1 ⟨p.2, hp, hp0⟩
  rw [hw _ (by simp), one_smul]
  simp only [EventGameForm.hit, hwp, reduceCtorEq, decide_false, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  refine F.domQB_chain_start (V := K) hF ν hs hν
    (fun x => G.gacBelow w (G.closeWith (fun i => decide (i = RoundMover.robot))
      (F.toProfile πr πh) (F.toInfoPolicy ν)) tg (fun _ => 0) x)
    (fun ar l => (F.trans s ar l).expect fun s₁ =>
      w ⟨.mid s ar l, RoundMover.chance, .mid s ar l, RoundAct.go, .round s₁⟩ *
        G.gac w (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
          (F.toInfoPolicy ν)) tg (fun _ => 0) (.round s₁))
    (fun ar as hl hv => ?_) (fun ar as hv hl => ?_) har
  · rw [G.gacBelow_eq hR w _ hon, F.domQB_moveLawAt_human G hG w πr πh ν hv hl]
    simp only [ite_self, zero_add]
    simp (disch := simp) only [hw, one_smul, EventGameForm.hit, hwp, reduceCtorEq,
      decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    convert rfl
  · rw [G.gacBelow_eq hR w _ hon, F.domQB_moveLawAt_chance G hG w πr πh _ hv hl]
    simp only [ite_self, zero_add]
    simp only [EventGameForm.hit, hwp, decide_true, Bool.true_and, smul_eq_mul,
      EventGameForm.gac]

omit [DecidableEq St'] in
/-- **At a terminal start of a round** `gacBelow` with the continuation 0 is 0.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `domQB_rankLaw`
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality
* `[Field K]`: the scalars
* `[DecidableEq K]`: the test of the mass 0 in the conditional laws
* `F`: the form
* `G`: the event game form
* `hG`: `G` is the image `F.toGame` with the waits `G.hold`
* `hR`: the rank law of `G`
* `w`: the weight of every move
* `πr`: the robot's policy
* `hr`: `πr` charges only actions of the robot's menu
* `πh`: the humans' part of the profile (not read)
* `ν`: the joint law of the humans at each state
* `tg`: the reach goal
* `s`: the state
* `hs`: `s` is terminal

The result is that `gacBelow` at the start of the round at `s` is 0. -/
theorem domQB_gacBelow_terminal [Field K] [DecidableEq K] (F : RoundForm n St Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (hR : G.RankLaw) (w : Move F.sig (RoundState St Ar Ah) → K)
    {πr : St → FinDist K Ar} (hr : ∀ s a, (πr s).Charges a → a ∈ F.robotMenu s)
    (πh : Fin n → St → FinDist K Ah) (ν : St → FinDist K (List Ah))
    (tg : RoundState St Ar Ah → Bool) {s : St} (hs : F.terminal s = true) :
    G.gacBelow w (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν)) tg (fun _ => 0) (.round s) = 0 := by
  rw [G.gacBelow_eq hR w _ (domQB_onMenu F G hG hr πh ν)]
  simp only [ite_self, zero_add]
  exact F.domQB_moveLawAt_round_terminal G hG w _ hs _

/-- **One round of two images with the same data**: let the start of a round at `s` in the image of
`F` and at `s'` in the image of `F'` have the same terminal flag, menus, robot's policy, joint law
and weights of the sub-moves, and let the landing law at `s'` be the image under `ψ` of that at
`s`, with the same weights; if the capability at `round (ψ s₁)` equals that at `round s₁` for every
landing `s₁` from a valid state inside the round, the values of `gacBelow` at the two starts of
rounds are equal.  No joint law is asked: the round is compared move by move.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: the number of humans, the states of the two forms, the
  robot's and the humans' actions and the scalars
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable
  equality
* `[Field K]`: the scalars
* `[DecidableEq K]`: the test of the mass 0 in the conditional laws
* `F`, `F'`: the two forms
* `G`: the event game form of `F`
* `hG`: `G` is the image `F.toGame` with the waits `G.hold`
* `G'`: the event game form of `F'`
* `hG'`: `G'` is the image `F'.toGame` with the waits `G'.hold`
* `hR`, `hR'`: the rank laws of `G` and `G'`
* `w`, `w'`: the weights of the moves of `G` and `G'`
* `πr`: the robot's policy in `F`
* `hr`: `πr` charges only actions of the robot's menu of `F`
* `πh`: the humans' part of the profile in `F` (not read)
* `ν`: the joint law of the humans in `F`
* `πr'`: the robot's policy in `F'`
* `hr'`: `πr'` charges only actions of the robot's menu of `F'`
* `πh'`: the humans' part of the profile in `F'` (not read)
* `ν'`: the joint law of the humans in `F'`
* `tg`, `tg'`: the reach goals in the two images
* `ψ`: the map of the landings of `F` to those of `F'`
* `s`, `s'`: the two states at which the rounds start
* `hterm`: the terminal flags agree
* `hrm`: the robot's menus agree
* `hhm`: every human's menus agree
* `hπ`: the robot's policies agree
* `hν`: the joint laws agree
* `htrans`: the landing law at `s'` is the image under `ψ` of that at `s`
* `hwr`: the robot's moves weigh the same
* `hwh`: the humans' sub-moves weigh the same
* `hwc`: the landings weigh the same
* `hnext`: the capabilities agree at the landings from the valid states inside the round

The result is that the values of `gacBelow` (continuation 0) at `round s'` in `G'` and at
`round s` in `G` are equal. -/
theorem domQB_gacBelow_sim [Field K] [DecidableEq K]
    (F : RoundForm n St Ar Ah K) (F' : RoundForm n St' Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (G' : EventGameForm F'.sig (RoundState St' Ar Ah) K)
    (hG' : G' = { F'.toGame with hold := G'.hold }) (hR : G.RankLaw) (hR' : G'.RankLaw)
    (w : Move F.sig (RoundState St Ar Ah) → K) (w' : Move F'.sig (RoundState St' Ar Ah) → K)
    {πr : St → FinDist K Ar} (hr : ∀ s a, (πr s).Charges a → a ∈ F.robotMenu s)
    (πh : Fin n → St → FinDist K Ah) (ν : St → FinDist K (List Ah))
    {πr' : St' → FinDist K Ar} (hr' : ∀ s a, (πr' s).Charges a → a ∈ F'.robotMenu s)
    (πh' : Fin n → St' → FinDist K Ah) (ν' : St' → FinDist K (List Ah))
    {tg : RoundState St Ar Ah → Bool} {tg' : RoundState St' Ar Ah → Bool} (ψ : St → St')
    {s : St} {s' : St'}
    (hterm : F'.terminal s' = F.terminal s) (hrm : F'.robotMenu s' = F.robotMenu s)
    (hhm : ∀ i, F'.humanMenu i s' = F.humanMenu i s) (hπ : πr' s' = πr s) (hν : ν' s' = ν s)
    (htrans : ∀ ar as, F'.trans s' ar as = (F.trans s ar as).map ψ)
    (hwr : ∀ ar, w' ⟨.round s', RoundMover.robot, .round s', RoundAct.r ar, .mid s' ar []⟩
      = w ⟨.round s, RoundMover.robot, .round s, RoundAct.r ar, .mid s ar []⟩)
    (hwh : ∀ ar as i a, w' ⟨.mid s' ar as, RoundMover.human i, .mid s' ar as, RoundAct.h a,
        .mid s' ar (as ++ [a])⟩
      = w ⟨.mid s ar as, RoundMover.human i, .mid s ar as, RoundAct.h a, .mid s ar (as ++ [a])⟩)
    (hwc : ∀ ar as s₁, w' ⟨.mid s' ar as, RoundMover.chance, .mid s' ar as, RoundAct.go,
        .round (ψ s₁)⟩
      = w ⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go, .round s₁⟩)
    (hnext : ∀ ar as s₁, F.validMid s ar as = true → as.length = n →
      (F.trans s ar as).Charges s₁ →
      G'.gac w' (G'.closeWith (fun i => decide (i = RoundMover.robot)) (F'.toProfile πr' πh')
          (F'.toInfoPolicy ν')) tg' (fun _ => 0) (.round (ψ s₁))
        = G.gac w (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
          (F.toInfoPolicy ν)) tg (fun _ => 0) (.round s₁)) :
    G'.gacBelow w' (G'.closeWith (fun i => decide (i = RoundMover.robot)) (F'.toProfile πr' πh')
        (F'.toInfoPolicy ν')) tg' (fun _ => 0) (.round s')
      = G.gacBelow w (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
        (F.toInfoPolicy ν)) tg (fun _ => 0) (.round s) := by
  have hon := domQB_onMenu F G hG hr πh ν
  have hon' := domQB_onMenu F' G' hG' hr' πh' ν'
  have hwp := domQB_wp F G hG
  have hwp' := domQB_wp F' G' hG'
  have hval : ∀ ar as, F'.validMid s' ar as = F.validMid s ar as := fun ar as => by
    simp only [validMid, okPrefix, hterm, hrm, hhm]
  have hmid : ∀ k ar (as : List Ah), n - as.length = k → as.length ≤ n →
      G'.gacBelow w' (G'.closeWith (fun i => decide (i = RoundMover.robot))
          (F'.toProfile πr' πh') (F'.toInfoPolicy ν')) tg' (fun _ => 0) (.mid s' ar as)
        = G.gacBelow w (G.closeWith (fun i => decide (i = RoundMover.robot))
          (F.toProfile πr πh) (F.toInfoPolicy ν)) tg (fun _ => 0) (.mid s ar as) := by
    intro k
    induction k with
    | zero =>
      intro ar as hk hle
      have hl : as.length = n := by omega
      rw [G.gacBelow_eq hR w _ hon, G'.gacBelow_eq hR' w' _ hon']
      simp only [ite_self, zero_add]
      by_cases hv : F.validMid s ar as = true
      · rw [F.domQB_moveLawAt_chance G hG w πr πh _ hv hl,
          F'.domQB_moveLawAt_chance G' hG' w' πr' πh' _ ((hval ar as).trans hv) hl, htrans,
          FinDist.expect_map]
        refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
        have := hnext ar as p.1 hv hl ⟨p.2, hp, hp0⟩
        simp only [EventGameForm.gac] at this
        simp only [EventGameForm.hit, hwp, hwp', decide_true, Bool.true_and, hwc, this]
      · rw [Bool.not_eq_true] at hv
        rw [F.domQB_moveLawAt_invalid G hG w _ hv,
          F'.domQB_moveLawAt_invalid G' hG' w' _ ((hval ar as).trans hv)]
    | succ k ih =>
      intro ar as hk hle
      have hl : as.length < n := by omega
      rw [G.gacBelow_eq hR w _ hon, G'.gacBelow_eq hR' w' _ hon']
      simp only [ite_self, zero_add]
      by_cases hv : F.validMid s ar as = true
      · rw [F.domQB_moveLawAt_human G hG w πr πh ν hv hl,
          F'.domQB_moveLawAt_human G' hG' w' πr' πh' ν' ((hval ar as).trans hv) hl, hν,
          hhm]
        refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
        rw [hwh, ih ar (as ++ [p.1]) (by simp; omega) (by simp; omega)]
        simp only [EventGameForm.hit, hwp, hwp', reduceCtorEq, decide_false, Bool.false_and]
      · rw [Bool.not_eq_true] at hv
        rw [F.domQB_moveLawAt_invalid G hG w _ hv,
          F'.domQB_moveLawAt_invalid G' hG' w' _ ((hval ar as).trans hv)]
  rw [G.gacBelow_eq hR w _ hon, G'.gacBelow_eq hR' w' _ hon']
  simp only [ite_self, zero_add]
  cases hs : F.terminal s
  · rw [F.domQB_moveLawAt_round G hG w πr πh _ hs,
      F'.domQB_moveLawAt_round G' hG' w' πr' πh' _ (hterm.trans hs), hπ]
    refine FinDist.expect_congr _ _ _ fun p _ _ => ?_
    rw [hwr, hmid n p.1 [] (by simp) (by simp)]
    simp only [EventGameForm.hit, hwp, hwp', reduceCtorEq, decide_false, Bool.false_and]
  · rw [F.domQB_moveLawAt_round_terminal G hG w _ hs,
      F'.domQB_moveLawAt_round_terminal G' hG' w' _ (hterm.trans hs)]

end RoundForm

end SafeAgents
