import SafeAgents.Power.Axioms.LevelCOps
import SafeAgents.Models.Domains.SemiMarkovModelImage

/-!
# The laws that an admissible situation gives its model, and the image from them

Tools for the statements of the trial `Trial/Power/LevelCSelection.lean` that the operations do
not lead out of the domains (ruling 101).  Admissibility does not give the laws `M.WF` of a model
(a goal label listed twice, or a joint law that charges lists longer than the number of humans,
is not seen by the image), but it gives the three that the image reads:

* **the laws of the form** (`RoundForm.levelCAdm_wf_of_game`): the menus at the draws of the
  image, the landing laws and the rank law of the image give `F.WF`;
* **the conditional laws at the draws** (`RoundForm.LevelCAdmDraws`, the hypothesis
  `RoundForm.ProbAtDraws` read at the valid states inside a round,
  `RoundForm.levelCAdm_probAtDraws_iff`; from the laws of the record,
  `RoundModel.levelCAdm_draws_of_wf`);
* **the clock along the valid rounds**.

From these three the image lies in the Tick domain (`TickModel.levelCAdm_isTick_of`) and in the
SemiMarkov domain (`SemiMarkovModel.levelCAdm_isSemiMarkov_of`), as `toWorld_isTick` and
`toWorld_isSemiMarkov` show from `M.WF`.  The capability with the weight 1 is kept along a
simulation of two models with these laws (`RoundModel.levelCAdm_gac_sim`), as
`TickModel.domQB_delay_some` shows it for a delay.

Names carry the prefix `levelCAdm`.
-/

namespace SafeAgents

namespace RoundForm

variable {n : ℕ} {St Ar Ah K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The laws of a form from the laws of its image**: an event game form that is the image of
`F` with some waits and is well-formed gives `F.WF` (the menus at the draws, the landing laws and
the rank law).

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the robot's and the humans'
  actions and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Semiring K]`, `[PartialOrder K]`, `[Nontrivial K]`: an ordered semiring with `0 ≠ 1`
* `F`: the form
* `G`: the event game form
* `hG`: `G` is the image `F.toGame` with the waits `G.hold`
* `hW`: the laws of `G`

The result is `F.WF`. -/
theorem levelCAdm_wf_of_game [Semiring K] [PartialOrder K] [Nontrivial K]
    (F : RoundForm n St Ar Ah K) (G : EventGameForm F.sig (RoundState St Ar Ah) K)
    (hG : G = { F.toGame with hold := G.hold }) (hW : G.WF) : F.WF := by
  have ep : G.pre = F.toGame.pre := by rw [hG]
  have el : G.land = F.toGame.land := by rw [hG]
  have er : G.rank = F.toGame.rank := by rw [hG]
  have em : ∀ e y, G.menuAt e y = F.toGame.menuAt e y := by
    intro e y
    have ei : G.info = F.toGame.info := by rw [hG]
    simp only [EventGameForm.menuAt, EventGameForm.infoAt, ei]
  have hmenu : ∀ x p, (F.toGame.pre x).Charges p →
      F.toGame.menuAt p.1 p.2 ≠ [] ∧ (F.toGame.menuAt p.1 p.2).Nodup := by
    intro x p hp
    rw [← em]
    exact hW.menu_ok x p (ep ▸ hp)
  have hrob : ∀ s, F.terminal s = false → F.robotMenu s ≠ [] ∧ (F.robotMenu s).Nodup := by
    intro s hs
    have hp : (F.toGame.pre (.round s)).Charges (RoundMover.robot, .round s) := by
      simp only [toGame, hs, Bool.false_eq_true, ↓reduceIte]
      exact FinDist.charges_pure _
    obtain ⟨h1, h2⟩ := hmenu _ _ hp
    change ((F.robotMenu s).map RoundAct.r) ≠ [] at h1
    change ((F.robotMenu s).map RoundAct.r).Nodup at h2
    exact ⟨fun h => h1 (by simp [h]), h2.of_map _⟩
  have hdraw : ∀ s, F.terminal s = false → ∀ ar ∈ F.robotMenu s, ∀ (as : List Ah)
      (hl : as.length < n), F.OkPrefix s as →
      F.humanMenu ⟨as.length, hl⟩ s ≠ [] ∧ (F.humanMenu ⟨as.length, hl⟩ s).Nodup := by
    intro s hs ar har as hl hok
    have hv : F.validMid s ar as = true := (domQB_validMid_iff F s ar as).2 ⟨hs, har, hok⟩
    have hp : (F.toGame.pre (.mid s ar as)).Charges
        (RoundMover.human ⟨as.length, hl⟩, .mid s ar as) := by
      simp only [toGame, hv, hl, ↓reduceIte, ↓reduceDIte]
      exact FinDist.charges_pure _
    obtain ⟨h1, h2⟩ := hmenu _ _ hp
    change ((F.humanMenu ⟨as.length, hl⟩ s).map RoundAct.h) ≠ [] at h1
    change ((F.humanMenu ⟨as.length, hl⟩ s).map RoundAct.h).Nodup at h2
    exact ⟨fun h => h1 (by simp [h]), h2.of_map _⟩
  have hchance : ∀ s ar as, F.validMid s ar as = true → as.length = n →
      (F.toGame.pre (.mid s ar as)).Charges (RoundMover.chance, .mid s ar as) := by
    intro s ar as hv hl
    simp only [toGame, hv, show ¬ as.length < n by omega, ↓reduceIte, ↓reduceDIte]
    exact FinDist.charges_pure _
  refine ⟨hrob, fun s hs h => ?_, fun s hs ar har as has => ?_,
    fun s hs ar har as has s' hs' => ?_⟩
  · obtain ⟨ar, har⟩ := List.exists_mem_of_ne_nil _ (hrob s hs).1
    have hex : ∀ k, k ≤ n → ∃ as : List Ah, as.length = k ∧ F.OkPrefix s as := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨[], rfl, Nat.zero_le _, fun _ _ ha => by simp at ha⟩
      | succ k ih =>
        intro hk
        obtain ⟨as, hl, hok⟩ := ih (by omega)
        have hl' : as.length < n := by omega
        obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hdraw s hs ar har as hl' hok).1
        exact ⟨as ++ [a], by simp [hl], domQB_okPrefix_append F hok hl' ha⟩
    obtain ⟨as, hl, hok⟩ := hex h.val h.isLt.le
    have hlt : as.length < n := hl ▸ h.isLt
    have e : (⟨as.length, hlt⟩ : Fin n) = h := Fin.ext hl
    have := hdraw s hs ar har as hlt hok
    rwa [e] at this
  · have hv : F.validMid s ar as = true := (domQB_validMid_iff F s ar as).2 ⟨hs, har, has.2⟩
    have hp := hchance s ar as hv has.1
    have hg : RoundAct.go ∈ G.menuAt RoundMover.chance (.mid s ar as) := by
      rw [em]
      exact List.mem_singleton_self _
    have := hW.land_prob _ _ (ep ▸ hp) _ hg
    rw [el] at this
    exact (FinDist.isProb_map_iff _ _).1 this
  · have hv : F.validMid s ar as = true := (domQB_validMid_iff F s ar as).2 ⟨hs, har, has.2⟩
    have hm : G.IsMove ⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go, .round s'⟩ := by
      refine ⟨ep ▸ hchance s ar as hv has.1, ?_, ?_⟩
      · rw [em]
        exact List.mem_singleton_self _
      · show (G.land RoundMover.chance (.mid s ar as) RoundAct.go).Charges (.round s')
        rw [el]
        exact FinDist.charges_map_iff.2 ⟨s', hs', rfl⟩
    have h := hW.rank_lt _ hm
    simp only [er, toGame, has.1, Nat.sub_self, add_zero] at h
    by_contra hc
    have := Nat.mul_le_mul_left (n + 2) (not_lt.1 hc)
    omega

/-- **The conditional laws at the valid draws**: at every valid state inside a round before every
human has moved, the conditional law of the next human's action given the recorded ones, over
its menu, is a probability (`ProbAtDraws`, read at the draws: `levelCAdm_probAtDraws_iff`).

* `n`, `St`, `Ar`, `Ah`, `K`: the number of humans, the states, the actions and the scalars
  (implicit)
* `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of the actions
* `[DivisionRing K]`, `[DecidableEq K]`, `[PartialOrder K]`: the arithmetic of `condNext` and the
  order of a probability
* `F`: the form
* `ν`: the joint law of the humans at each state

The result is a proposition. -/
def LevelCAdmDraws [DivisionRing K] [DecidableEq K] [PartialOrder K] (F : RoundForm n St Ar Ah K)
    (ν : St → FinDist K (List Ah)) : Prop :=
  ∀ s ar (as : List Ah) (hl : as.length < n), F.validMid s ar as = true →
    (FinDist.condNext (ν s) as (F.humanMenu ⟨as.length, hl⟩ s)).IsProb

/-- **The lifted policy at a human's draw** is the conditional law of its action given the
recorded sub-moves, over its menu.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `LevelCAdmDraws` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[DivisionRing K]`, `[DecidableEq K]`: the arithmetic of `condNext`
* `F`: the form
* `ν`: the joint law of the humans at each state
* `k`: the human
* `s`: the state at which the round began
* `ar`: the robot's action
* `as`: the humans' actions so far
* `hle`: `as.length ≤ n`

The result is that the lifted policy of `k` at `mid s ar as` is
`(condNext (ν s) as (F.humanMenu k s)).map RoundAct.h`. -/
theorem levelCAdm_liftInfo_human [DivisionRing K] [DecidableEq K] (F : RoundForm n St Ar Ah K)
    (ν : St → FinDist K (List Ah)) (k : Fin n) (s : St) (ar : Ar) (as : List Ah)
    (hle : as.length ≤ n) :
    F.toGame.liftInfo (roundBelieved F) (F.toInfoPolicy ν) (RoundMover.human k) (.mid s ar as)
      = (FinDist.condNext (ν s) as (F.humanMenu k s)).map RoundAct.h := by
  have hr := F.recorded_infoTuple s ar as hle
  have ht : F.toGame.infoTuple (roundBelieved F) (.mid s ar as) (RoundMover.human k)
      = some (s, as[k.val]?) := by
    simp [EventGameForm.infoTuple, believed, toGame, RoundState.info, RoundState.base,
      RoundState.subs]
  simp only [EventGameForm.liftInfo, toInfoPolicy, ht]
  rw [hr]

/-- **`ProbAtDraws` is `LevelCAdmDraws`**: the charged draws of the believed players are the
humans' draws at the valid states inside a round.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `LevelCAdmDraws` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[DecidableEq K]`, `[PartialOrder K]`: the arithmetic and the order
* `F`: the form
* `ν`: the joint law of the humans at each state

The result is `F.ProbAtDraws ν ↔ F.LevelCAdmDraws ν`. -/
theorem levelCAdm_probAtDraws_iff [Field K] [DecidableEq K] [PartialOrder K]
    (F : RoundForm n St Ar Ah K) (ν : St → FinDist K (List Ah)) :
    F.ProbAtDraws ν ↔ F.LevelCAdmDraws ν := by
  constructor
  · intro h s ar as hl hv
    have hp : (F.toGame.pre (.mid s ar as)).Charges
        (RoundMover.human ⟨as.length, hl⟩, .mid s ar as) := by
      simp only [toGame, hv, hl, ↓reduceIte, ↓reduceDIte]
      exact FinDist.charges_pure _
    have := h _ _ hp (by simp [believed])
    rw [levelCAdm_liftInfo_human F ν _ s ar as hl.le] at this
    exact (FinDist.isProb_map_iff _ _).1 this
  · intro h x p hp hb
    rcases domQB_pre_charges F hp with ⟨s, rfl, -, rfl⟩ | ⟨s, ar, as, rfl, hv, ⟨hl, rfl⟩ | ⟨-, rfl⟩⟩
    · simp [believed] at hb
    · show (F.toGame.liftInfo (roundBelieved F) (F.toInfoPolicy ν) (RoundMover.human _)
        (.mid s ar as)).IsProb
      rw [levelCAdm_liftInfo_human F ν _ s ar as ((domQB_validMid_iff F s ar as).1 hv).2.2.1]
      exact (h s ar as hl hv).map _
    · simp [believed] at hb

/-- **The landing of chance from a valid state with every human moved is a move** of the image
with any waits.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `levelCAdm_wf_of_game` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Semiring K]`, `[Nontrivial K]`: the weights, with `0 ≠ 1`
* `F`: the form
* `G`: the event game form
* `hG`: `G` is the image `F.toGame` with the waits `G.hold`
* `s`, `ar`, `as`, `s'`: the state, the robot's action, the joint action and the landing
  (implicit)
* `hv`: `mid s ar as` is valid
* `hl`: every human has moved
* `hc`: the transition charges `s'`

The result is that the landing at `round s'` is a move of `G`. -/
theorem levelCAdm_isMove_chance [Semiring K] [Nontrivial K] (F : RoundForm n St Ar Ah K)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    {s : St} {ar : Ar} {as : List Ah} {s' : St} (hv : F.validMid s ar as = true)
    (hl : as.length = n) (hc : (F.trans s ar as).Charges s') :
    G.IsMove ⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go, .round s'⟩ := by
  have ep : G.pre = F.toGame.pre := by rw [hG]
  have el : G.land = F.toGame.land := by rw [hG]
  refine ⟨?_, ?_, ?_⟩
  · show (G.pre (.mid s ar as)).Charges _
    rw [ep]
    simp only [toGame, hv, show ¬ as.length < n by omega, ↓reduceIte, ↓reduceDIte]
    exact FinDist.charges_pure _
  · exact List.mem_singleton_self _
  · show (G.land _ _ _).Charges _
    rw [el]
    exact FinDist.charges_map_iff.2 ⟨s', hc, rfl⟩

variable {St' : Type} [DecidableEq St']

/-- **The capability with the weight 1 along a map of the states**: if `F'` has at `ψ s` the
terminal flag, the menus, the robot's policy, the joint law and the target of `s` and the
transitions of `s` carried along `ψ`, the capabilities at the starts of the rounds at `ψ s` and at
`s` are equal (by the rank of `s`, `domQB_gacBelow_sim`).

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: the number of humans, the two types of states, the actions
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`, `[DecidableEq St']`: decidable
  equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `F`, `F'`: the two forms
* `hF`, `hF'`: their laws
* `G`, `G'`: event game forms on their images
* `hG`, `hG'`: `G` and `G'` are the images with the waits `G.hold` and `G'.hold`
* `ψ`: the map of the states
* `hterm`, `hrm`, `hhm`, `htrans`: `F'` has at `ψ s` the terminal flag, the robot's and the
  humans' menus and the transitions (carried along `ψ`) of `s`
* `πr`: the robot's policy in `F` (implicit)
* `hr`: it charges only actions of the robot's menu
* `πh`: the humans' part of the profile in `F` (not read)
* `πr'`: the robot's policy in `F'` (implicit)
* `hr'`: it charges only actions of the robot's menu of `F'`
* `πh'`: the humans' part of the profile in `F'` (not read)
* `hπ`: `πr' (ψ s) = πr s`
* `ν`, `ν'`: the joint laws of the humans in `F` and `F'`
* `hν`: `ν' (ψ s) = ν s`
* `tg`, `tg'`: the targets in `F` and `F'`
* `htg`: `tg' (ψ s) = tg s`
* `s`: the state

The result is the equality of the two capabilities, with the weight 1 and continuation 0, of
the goals read at stage 0. -/
theorem levelCAdm_gac_sim [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (F : RoundForm n St Ar Ah K) (F' : RoundForm n St' Ar Ah K) (hF : F.WF) (hF' : F'.WF)
    (G : EventGameForm F.sig (RoundState St Ar Ah) K) (hG : G = { F.toGame with hold := G.hold })
    (G' : EventGameForm F'.sig (RoundState St' Ar Ah) K)
    (hG' : G' = { F'.toGame with hold := G'.hold }) (ψ : St → St')
    (hterm : ∀ s, F'.terminal (ψ s) = F.terminal s)
    (hrm : ∀ s, F'.robotMenu (ψ s) = F.robotMenu s)
    (hhm : ∀ i s, F'.humanMenu i (ψ s) = F.humanMenu i s)
    (htrans : ∀ s ar as, F'.trans (ψ s) ar as = (F.trans s ar as).map ψ)
    {πr : St → FinDist K Ar} (hr : ∀ s a, (πr s).Charges a → a ∈ F.robotMenu s)
    (πh : Fin n → St → FinDist K Ah) {πr' : St' → FinDist K Ar}
    (hr' : ∀ s a, (πr' s).Charges a → a ∈ F'.robotMenu s) (πh' : Fin n → St' → FinDist K Ah)
    (hπ : ∀ s, πr' (ψ s) = πr s) (ν : St → FinDist K (List Ah))
    (ν' : St' → FinDist K (List Ah)) (hν : ∀ s, ν' (ψ s) = ν s) (tg : St → Bool)
    (tg' : St' → Bool) (htg : ∀ s, tg' (ψ s) = tg s) (s : St) :
    G'.gac (fun _ => 1) (G'.closeWith (fun i => decide (i = RoundMover.robot))
        (F'.toProfile πr' πh') (F'.toInfoPolicy ν')) (fun x => decide (x.stage = 0) && tg' x.base)
        (fun _ => 0) (.round (ψ s))
      = G.gac (fun _ => 1) (G.closeWith (fun i => decide (i = RoundMover.robot))
          (F.toProfile πr πh) (F.toInfoPolicy ν)) (fun x => decide (x.stage = 0) && tg x.base)
          (fun _ => 0) (.round s) := by
  have hR := domQB_rankLaw F hF G hG
  have hR' := domQB_rankLaw F' hF' G' hG'
  induction hk : F.rank s using Nat.strong_induction_on generalizing s with
  | _ k ih =>
  unfold EventGameForm.gac
  simp only [RoundState.stage, RoundState.base, htg, decide_true, Bool.true_and]
  split_ifs
  · rfl
  · exact domQB_gacBelow_sim F F' G hG G' hG' hR hR' _ _ hr πh ν hr' πh' ν' ψ (hterm s) (hrm s)
      (fun i => hhm i s) (hπ s) (hν s) (htrans s) (fun _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) fun ar as s₁ hv hl hs₁ => by
        obtain ⟨hs, har, hok⟩ := (domQB_validMid_iff F s ar as).1 hv
        exact ih _ (hk ▸ hF.rank_lt s hs ar har as ⟨hl, hok⟩ s₁ hs₁) s₁ rfl

omit [DecidableEq St'] in
/-- **The capability with the weight 1 at a round with single actions**: at a state that is not
terminal, not in the target, where the robot plays `ar` for sure, every human has `ah` on the menu
and the joint law is the point mass on `ah, …, ah`, the capability is the expectation of the
capability at the landing under the transition at `ar`.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `levelCAdm_wf_of_game` (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `F`: the form
* `hF`: its laws
* `G`: an event game form on its image
* `hG`: `G` is the image with the waits `G.hold`
* `πr`: the robot's policy (implicit)
* `hr`: it charges only actions of the robot's menu
* `πh`: the humans' part of the profile (not read)
* `ν`: the joint law of the humans
* `tg`: the target
* `x`, `ar`, `ah`: the state and the single actions (implicit)
* `hx`: `x` is not terminal
* `htg`: `x` is not in the target
* `hπ`: `πr x = pure ar`
* `hm`: every human has `ah` on the menu at `x`
* `hν`: `ν x = pure (replicate n ah)`

The result is the capability at `round x` as that expectation. -/
theorem levelCAdm_gac_single [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (F : RoundForm n St Ar Ah K) (hF : F.WF) (G : EventGameForm F.sig (RoundState St Ar Ah) K)
    (hG : G = { F.toGame with hold := G.hold }) {πr : St → FinDist K Ar}
    (hr : ∀ s a, (πr s).Charges a → a ∈ F.robotMenu s) (πh : Fin n → St → FinDist K Ah)
    (ν : St → FinDist K (List Ah)) (tg : St → Bool) {x : St} {ar : Ar} {ah : Ah}
    (hx : F.terminal x = false) (htg : tg x = false) (hπ : πr x = FinDist.pure ar)
    (hm : ∀ i, ah ∈ F.humanMenu i x) (hν : ν x = FinDist.pure (List.replicate n ah)) :
    G.gac (fun _ => 1) (G.closeWith (fun i => decide (i = RoundMover.robot))
        (F.toProfile πr πh) (F.toInfoPolicy ν)) (fun y => decide (y.stage = 0) && tg y.base)
        (fun _ => 0) (.round x)
      = (F.trans x ar (List.replicate n ah)).expect fun s₁ => G.gac (fun _ => 1)
          (G.closeWith (fun i => decide (i = RoundMover.robot)) (F.toProfile πr πh)
            (F.toInfoPolicy ν)) (fun y => decide (y.stage = 0) && tg y.base) (fun _ => 0)
          (.round s₁) := by
  have e0 : ∀ σ, G.gac (fun _ => 1) σ (fun y => decide (y.stage = 0) && tg y.base) (fun _ => 0)
      (.round x) = G.gacBelow (fun _ => 1) σ (fun y => decide (y.stage = 0) && tg y.base)
        (fun _ => 0) (.round x) := fun σ => by
    simp [EventGameForm.gac, RoundState.stage, RoundState.base, htg]
  have hj : (ν x).IsProb ∧ ∀ as, (ν x).Charges as → F.JointAction x as := by
    rw [hν]
    exact domQB_joint_pure F x ah hm
  rw [e0, domQB_gacBelow_round F hF G hG _ (fun _ _ => rfl) hr πh ν hx hj, hπ, hν,
    FinDist.expect_pure, FinDist.expect_pure]
  simp only [one_mul]

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] [DecidableEq St'] in
/-- a valid prefix of the humans' actions where every human's menu is `[ah]` is `ah, …, ah`.

* `n`, `St`, `Ar`, `Ah`, `K`: as in `levelCAdm_wf_of_game` (implicit)
* `F`: the form
* `x`: the state (implicit)
* `ah`: the action (implicit)
* `hm`: every human's menu at `x` is `[ah]`
* `as`: the humans' actions (implicit)
* `hok`: `as` is a valid prefix at `x`

The result is `as = List.replicate as.length ah`. -/
theorem levelCAdm_eq_replicate (F : RoundForm n St Ar Ah K) {x : St} {ah : Ah}
    (hm : ∀ i, F.humanMenu i x = [ah]) {as : List Ah} (hok : F.OkPrefix x as) :
    as = List.replicate as.length ah := by
  refine List.eq_replicate_iff.2 ⟨rfl, fun b hb => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
  have := hok.2 ⟨i, by have := hok.1; omega⟩ _ (List.getElem?_eq_getElem hi)
  rwa [hm, List.mem_singleton] at this

omit [DecidableEq St] [DecidableEq St'] in
/-- **The conditional laws at the draws, carried to a form whose states are copies or new
states with single actions**: if at every state `x` of `F'` either `F'` has the terminal flag,
the menus and the joint law of some state of `F`, or every human's menu is `[ah]` and the joint
law is the point mass on `ah, …, ah`, then `LevelCAdmDraws` passes from `F` to `F'`.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: the number of humans, the two types of states, the actions
  and the scalars (implicit)
* `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of the actions
* `[Field K]`, `[DecidableEq K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: the arithmetic and the
  order
* `F`, `F'`: the two forms
* `ν`, `ν'`: their joint laws of the humans
* `h`: `LevelCAdmDraws` of `ν` in `F`
* `hcover`: every state of `F'` is a copy or a new state with single actions

The result is `F'.LevelCAdmDraws ν'`. -/
theorem levelCAdm_draws_cover [Field K] [DecidableEq K] [PartialOrder K] [IsOrderedRing K]
    (F : RoundForm n St Ar Ah K) (F' : RoundForm n St' Ar Ah K) (ν : St → FinDist K (List Ah))
    (ν' : St' → FinDist K (List Ah)) (h : F.LevelCAdmDraws ν)
    (hcover : ∀ x, (∃ s, F'.terminal x = F.terminal s ∧ F'.robotMenu x = F.robotMenu s ∧
        (∀ i, F'.humanMenu i x = F.humanMenu i s) ∧ ν' x = ν s) ∨
      ∃ ah, (∀ i, F'.humanMenu i x = [ah]) ∧ ν' x = FinDist.pure (List.replicate n ah)) :
    F'.LevelCAdmDraws ν' := by
  intro x ar as hl hv
  rcases hcover x with ⟨s, hterm, hrm, hhm, hν⟩ | ⟨ah, hm, hν⟩
  · have hv' : F.validMid s ar as = true := by
      rw [← hv]
      simp only [validMid, okPrefix, hterm, hrm, hhm]
    rw [hν, hhm]
    exact h s ar as hl hv'
  · have has := levelCAdm_eq_replicate F' hm ((domQB_validMid_iff F' x ar as).1 hv).2.2
    have e : FinDist.condNext (FinDist.pure (List.replicate n ah) : FinDist K (List Ah)) as [ah]
        = FinDist.pure ah := by
      rw [has]
      exact levelCOps_condNext_replicate ah (by simpa using hl)
    rw [hν, hm, e]
    exact FinDist.isProb_pure _

omit [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah] [DecidableEq St'] in
/-- **The laws of a form whose states are copies or new states with single actions**: if at
every state `x` of `F'` either `F'` has the terminal flag, the menus, the rank and the
transitions (carried along a map `ψ` that keeps the ranks) of some state of `F`, or, where `x` is
not terminal, the robot's and every human's menu are `[ar]` and `[ah]` and the transition at
these actions is a probability that lowers the rank, then the laws of `F` give those of `F'`.

* `n`, `St`, `St'`, `Ar`, `Ah`, `K`: as in `levelCAdm_draws_cover` (implicit)
* `[Semiring K]`, `[PartialOrder K]`: the arithmetic and the order of a probability
* `F`, `F'`: the two forms
* `hF`: the laws of `F`
* `hcover`: every state of `F'` is a copy or a new state with single actions

The result is `F'.WF`. -/
theorem levelCAdm_wf_cover [Semiring K] [PartialOrder K] (F : RoundForm n St Ar Ah K)
    (F' : RoundForm n St' Ar Ah K) (hF : F.WF)
    (hcover : ∀ x, (∃ (s : St) (ψ : St → St'), F'.terminal x = F.terminal s ∧
        F'.robotMenu x = F.robotMenu s ∧ (∀ i, F'.humanMenu i x = F.humanMenu i s) ∧
        (∀ a as, F'.trans x a as = (F.trans s a as).map ψ) ∧ F'.rank x = F.rank s ∧
        ∀ s', F'.rank (ψ s') = F.rank s') ∨
      (F'.terminal x = false → ∃ ar ah, F'.robotMenu x = [ar] ∧
        (∀ i, F'.humanMenu i x = [ah]) ∧ (F'.trans x ar (List.replicate n ah)).IsProb ∧
        ∀ s', (F'.trans x ar (List.replicate n ah)).Charges s' → F'.rank s' < F'.rank x)) :
    F'.WF := by
  have hja : ∀ x ah, (∀ i, F'.humanMenu i x = [ah]) → ∀ as, F'.JointAction x as →
      as = List.replicate n ah := by
    intro x ah hm as has
    have := levelCAdm_eq_replicate F' hm has.2
    rwa [has.1] at this
  refine ⟨fun x hx => ?_, fun x hx i => ?_, fun x hx a ha as has => ?_,
    fun x hx a ha as has s' hs' => ?_⟩
  · rcases hcover x with ⟨s, ψ, hterm, hrm, -⟩ | hn
    · rw [hrm]
      exact hF.robotMenu_ok s (hterm ▸ hx)
    · obtain ⟨ar, ah, hrm, -⟩ := hn hx
      simp [hrm]
  · rcases hcover x with ⟨s, ψ, hterm, -, hhm, -⟩ | hn
    · rw [hhm]
      exact hF.humanMenu_ok s (hterm ▸ hx) i
    · obtain ⟨ar, ah, -, hhm, -⟩ := hn hx
      simp [hhm]
  · rcases hcover x with ⟨s, ψ, hterm, hrm, hhm, htr, -⟩ | hn
    · have has' : F.JointAction s as :=
        ⟨has.1, has.2.1, fun i b hb => hhm i ▸ has.2.2 i b hb⟩
      rw [htr]
      exact (hF.trans_prob s (hterm ▸ hx) a (hrm ▸ ha) as has').map _
    · obtain ⟨ar, ah, hrm, hhm, hp, -⟩ := hn hx
      rw [hrm, List.mem_singleton] at ha
      rw [ha, hja x ah hhm as has]
      exact hp
  · rcases hcover x with ⟨s, ψ, hterm, hrm, hhm, htr, hrk, hrk'⟩ | hn
    · have has' : F.JointAction s as :=
        ⟨has.1, has.2.1, fun i b hb => hhm i ▸ has.2.2 i b hb⟩
      rw [htr] at hs'
      obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hs'
      rw [hrk, hrk']
      exact hF.rank_lt s (hterm ▸ hx) a (hrm ▸ ha) as has' s'' hs''
    · obtain ⟨ar, ah, hrm, hhm, -, hlt⟩ := hn hx
      rw [hrm, List.mem_singleton] at ha
      rw [ha, hja x ah hhm as has] at hs'
      exact hlt s' hs'

end RoundForm

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq Ar] [DecidableEq Ah]

/-- **The conditional laws at the draws from the laws of the record**: if the image of `M` with
some waits is well-formed and the record has its laws there, the joint law and the law under
every listed goal meet `LevelCAdmDraws`.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `G`: the event game form
* `hG`: `G` is the image `M.toRoundForm.toGame` with the waits `G.hold`
* `hW`: the laws of `G`
* `hH`: the laws of the record at `G`

The result is `LevelCAdmDraws` of `M.joint` and of `M.cond h g` for every listed goal `g` of `h`. -/
theorem levelCAdm_draws_of_wf [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : RoundModel n St Ar Ah Γ K) (G : EventGameForm M.toRoundForm.sig (RoundState St Ar Ah) K)
    (hG : G = { M.toRoundForm.toGame with hold := G.hold }) (hW : G.WF)
    (hH : M.toHumanModel.WF G GoalSet.toGoalFamily) :
    M.toRoundForm.LevelCAdmDraws M.joint ∧
      ∀ h, ∀ g ∈ M.goals h, M.toRoundForm.LevelCAdmDraws (M.cond h g) := by
  have ep : G.pre = M.toRoundForm.toGame.pre := by rw [hG]
  have ei : G.info = M.toRoundForm.toGame.info := by rw [hG]
  have eL : ∀ grp τ e y, G.liftInfo grp τ e y = M.toRoundForm.toGame.liftInfo grp τ e y := by
    intro grp τ e y
    simp only [EventGameForm.liftInfo]
    unfold EventGameForm.infoTuple
    rw [ei]
  have key : ∀ (ν : St → FinDist K (List Ah)) (τ : InfoPolicy M.toRoundForm.sig K),
      (∀ _ : St, τ.IsPolicyOn G M.toHumanModel.believed) → τ = M.toRoundForm.toInfoPolicy ν →
      M.toRoundForm.LevelCAdmDraws ν := by
    intro ν τ hτ' hν s ar as hl hv
    have hτ := hτ' s
    have hp : (M.toRoundForm.toGame.pre (.mid s ar as)).Charges
        (RoundMover.human ⟨as.length, hl⟩, .mid s ar as) := by
      simp only [RoundForm.toGame, hv, hl, ↓reduceIte, ↓reduceDIte]
      exact FinDist.charges_pure _
    have hp' : (G.pre (.mid s ar as)).Charges (RoundMover.human ⟨as.length, hl⟩, .mid s ar as) :=
      ep ▸ hp
    have := hτ.prob _ _ hp' (by simp [believed, toHumanModel]) (hW.menu_ok _ _ hp').1
    rw [eL, hν] at this
    change (M.toRoundForm.toGame.liftInfo (roundBelieved M.toRoundForm)
      (M.toRoundForm.toInfoPolicy ν) (RoundMover.human ⟨as.length, hl⟩) (.mid s ar as)).IsProb
      at this
    rw [RoundForm.levelCAdm_liftInfo_human _ ν _ s ar as hl.le] at this
    exact (FinDist.isProb_map_iff _ _).1 this
  refine ⟨key M.joint _ (fun _ => hH.joint_isPolicy) rfl, fun h g hg => ?_⟩
  refine key (M.cond h g) _ (fun s => ?_) rfl
  have hrel : RoundMover.human h ∈ M.toHumanModel.relevant (.round s) :=
    List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩
  exact hH.cond_isPolicy _ _ hrel g hg g (by simp [toHumanModel, GoalSet.listed])

end RoundModel

namespace TickModel

variable {n : ℕ} {St St' Ar Ah Γ K : Type} [DecidableEq St] [DecidableEq St'] [DecidableEq Ar]
  [DecidableEq Ah]

omit [DecidableEq St'] in
/-- **The image lies in the Tick domain, from the laws it reads**: the laws of the form, the
conditional laws at the draws and the clock along the valid rounds give `IsTick` of the image (the
proof of `toWorld_isTick`, which has them from `M.WF`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `hF`: the laws of its form
* `hj`: the conditional laws of the joint law at the draws
* `hc`: those of the law under every listed goal
* `hstep`: along every valid round the clock rises by the duration

The result is `IsTick` of the image with the witnesses of `toWorld_isTick`. -/
theorem levelCAdm_isTick_of [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (hF : M.toRoundForm.WF)
    (hj : M.toRoundForm.LevelCAdmDraws M.joint)
    (hc : ∀ h, ∀ g ∈ M.goals h, M.toRoundForm.LevelCAdmDraws (M.cond h g))
    (hstep : ∀ s ar as s', M.toRoundForm.validMid s ar as = true → as.length = n →
      (M.trans s ar as).Charges s' → M.clock s' = M.clock s + M.durZ s) :
    IsTick M.toWorld M.toHumanModel RoundMover.robot ((List.finRange n).map RoundMover.human)
      (fun x => x.stage == 0) M.time M.eventTime := by
  have hwf : M.toRoundModel.toHumanModel.WF M.toRoundForm.toGame GoalSet.toGoalFamily :=
    M.toRoundModel.toHumanModel_wf ((RoundForm.levelCAdm_probAtDraws_iff _ _).2 hj)
      fun h g hg => (RoundForm.levelCAdm_probAtDraws_iff _ _).2 (hc h g hg)
  have hwf' : M.toHumanModel.WF M.toWorld.toEventGameForm GoalSet.toGoalFamily :=
    ⟨hwf.own_player, hwf.relevant_nodup, hwf.relevant_believed,
      ⟨hwf.joint_isPolicy.onMenu, hwf.joint_isPolicy.prob⟩,
      fun x h hh g hg a ha => ⟨(hwf.cond_isPolicy x h hh g hg a ha).onMenu,
        (hwf.cond_isPolicy x h hh g hg a ha).prob⟩⟩
  have hdur : ∀ s, (0 : ℤ) ≤ M.durZ s := fun s => by unfold durZ; split_ifs <;> norm_num
  refine
    { gameWF := M.domQB_toGame_wf hF
      dataWF := ⟨hwf', fun h hh => ?_⟩
      flat := M.toRoundModel.toHumanModel_unweighted
      unitWeights := M.toRoundModel.toHumanModel_unitWeights
      robot := fun i => by simp [toHumanModel, RoundModel.toHumanModel]
      relevant_eq := fun _ => rfl
      listed := fun h hh => ?_
      reach := fun h hh g hg => ?_
      starts := ⟨fun m hm hwp => ?_, fun m hm hwp => ?_⟩
      time := fun m hm => ?_
      unit := fun m hm hwp => ?_
      sub := fun m hm hwp => M.toGame_hold_sub m hwp
      events := ⟨fun m hm hwp => ?_, fun m hm hwp p hp => ?_, fun x p hp => ?_⟩ }
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact ⟨fun g _ => zero_lt_one, fun g t _ _ => rfl, fun g cells _ hc => by
      simp [toHumanModel, RoundModel.toHumanModel, GoalSet.listed] at hc⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact ⟨_, _, _, rfl⟩
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hh
    exact ⟨_, rfl⟩
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, hl, -⟩ <;>
      simp_all [toWorld, toGame, RoundForm.toGame, RoundState.stage]
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, hl, -⟩ <;>
      simp_all [toWorld, toGame, RoundForm.toGame, RoundState.stage]
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hc⟩
    · simp [toWorld, toGame, RoundForm.toGame, time, RoundState.base]
    · simp [toWorld, toGame, RoundForm.toGame, time, RoundState.base]
    · have := hstep s ar as s' hv hl hc
      refine ⟨fun _ => ?_, fun h => by simp [toWorld, toGame, RoundForm.toGame] at h⟩
      show M.toGame.hold _ = _
      rw [M.toGame_hold_waypoint _ rfl]
      simp only [time, RoundState.base, this, durZ]
      by_cases hd : M.dur s <;> simp [hd]
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hc⟩
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · have := hstep s ar as s' hv hl hc
      simp only [time, RoundState.base, this]
      unfold durZ
      split_ifs <;> simp
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, hv, hl, hc⟩
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
    · have := hstep s ar as s' hv hl hc
      simp [time, eventTime, RoundState.base, this]
  · rcases RoundForm.domQB_isMove_cases M.toRoundForm hm with
      ⟨s, ar, rfl, -, -⟩ | ⟨s, ar, as, ah, hl, rfl, -, -⟩ | ⟨s, ar, as, s', rfl, -, -, -⟩
    · rcases RoundForm.domQB_pre_charges (x := .mid s ar []) M.toRoundForm hp with
        ⟨s₁, h₁, -, -⟩ | ⟨s₁, ar₁, as₁, h₁, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · cases h₁
      · cases h₁; rfl
      · cases h₁; rfl
    · rcases RoundForm.domQB_pre_charges (x := .mid s ar (as ++ [ah])) M.toRoundForm hp with
        ⟨s₁, h₁, -, -⟩ | ⟨s₁, ar₁, as₁, h₁, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
      · cases h₁
      · cases h₁; rfl
      · cases h₁; rfl
    · simp [toWorld, toGame, RoundForm.toGame] at hwp
  · rcases RoundForm.domQB_pre_charges M.toRoundForm hp with ⟨s, rfl, -, rfl⟩ |
      ⟨s, ar, as, rfl, -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ <;>
      simp [time, eventTime, RoundState.base, hdur]

omit [DecidableEq St'] in
/-- **The laws that an admissible situation gives its model**: the laws of the form, the
conditional laws at the draws, the clock along the valid rounds and a robot's policy on its menu.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy (implicit)
* `πh`: the humans' policies (implicit)
* `hA`: the situation of `M` is admissible

The result is the conjunction of the five. -/
theorem levelCAdm_laws_of_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    {M : TickModel n St Ar Ah Γ K} {πr : St → FinDist K Ar} {πh : Fin n → St → FinDist K Ah}
    (hA : (M.sit πr πh).Adm) :
    M.toRoundForm.WF ∧ M.toRoundForm.LevelCAdmDraws M.joint ∧
      (∀ h, ∀ g ∈ M.goals h, M.toRoundForm.LevelCAdmDraws (M.cond h g)) ∧
      (∀ s ar as s', M.toRoundForm.validMid s ar as = true → as.length = n →
        (M.trans s ar as).Charges s' → M.clock s' = M.clock s + M.durZ s) ∧
      IsPolicy M.robotMenu πr := by
  have hT := hA.1
  have hW : M.toGame.WF := hT.gameWF
  obtain ⟨hj, hc⟩ := RoundModel.levelCAdm_draws_of_wf M.toRoundModel M.toGame rfl hW hT.dataWF.1
  refine ⟨RoundForm.levelCAdm_wf_of_game M.toRoundForm M.toGame rfl hW, hj, hc,
    fun s ar as s' hv hl hch => ?_, (M.toRoundForm.levelCOps_isPolicy_of_toProfile hA.2.1).1⟩
  have hm := RoundForm.levelCAdm_isMove_chance M.toRoundForm M.toGame rfl hv hl hch
  have h1 := (hT.time _ hm).1 rfl
  have h2 : M.toGame.hold ⟨.mid s ar as, RoundMover.chance, .mid s ar as, RoundAct.go, .round s'⟩
      = WaitLaw.fixed (if M.dur s then 1 else 0) := M.toGame_hold_waypoint _ rfl
  have h3 := WaitLaw.fixed_inj (h2.symm.trans h1)
  have h4 : ((M.durZ s : ℤ) : K) = ((M.clock s' - M.clock s : ℤ) : K) := by
    rw [Int.cast_sub]
    simp only [durZ] at h3 ⊢
    split_ifs at h3 ⊢ <;> simpa [TickModel.sit, time, RoundState.base] using h3
  have := Int.cast_injective h4
  omega

/-- **The capability with the weight 1 along a simulation**, for models of the Tick domain
whose forms have their laws.

* `n`, `St`, `St'`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the two types of states, the
  actions, the goal labels and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq St']`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable
  equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`, `M'`: the two models
* `ψ`: the map of the states
* `hS`: `M'` simulates `M` along `ψ`
* `hF`, `hF'`: the laws of their forms
* `πr`: the robot's policy on `M` (implicit)
* `hr`: it is a policy on the robot's menu
* `πh`: the humans' policies on `M`
* `πr'`: the robot's policy on `M'` (implicit)
* `hr'`: it is a policy on the robot's menu of `M'`
* `πh'`: the humans' policies on `M'`
* `hπ`: `πr' (ψ s) = πr s`
* `h`: the human
* `g`: the goal label
* `s`: the state

The result is the equality of the capabilities (weight 1, continuation 0) at `round (ψ s)` and at
`round s`. -/
theorem levelCAdm_cap_sim [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (M' : TickModel n St' Ar Ah Γ K) (ψ : St → St')
    (hS : M.toRoundModel.LevelCOpsSim M'.toRoundModel ψ) (hF : M.toRoundForm.WF)
    (hF' : M'.toRoundForm.WF) {πr : St → FinDist K Ar} (hr : IsPolicy M.robotMenu πr)
    (πh : Fin n → St → FinDist K Ah) {πr' : St' → FinDist K Ar}
    (hr' : IsPolicy M'.robotMenu πr') (πh' : Fin n → St' → FinDist K Ah)
    (hπ : ∀ s, πr' (ψ s) = πr s) (h : Fin n) (g : Γ) (s : St) :
    M'.toHumanModel.cap M'.toWorld.toEventGameForm (fun _ => 1)
        (M'.toRoundForm.toProfile πr' πh') (RoundMover.human h) (fun _ _ => 0) g
        (RoundState.round (ψ s))
      = M.toHumanModel.cap M.toWorld.toEventGameForm (fun _ => 1)
          (M.toRoundForm.toProfile πr πh) (RoundMover.human h) (fun _ _ => 0) g
          (RoundState.round s) := by
  rw [domQB_cap_eq, domQB_cap_eq]
  exact RoundForm.levelCAdm_gac_sim M.toRoundForm M'.toRoundForm hF hF' _ rfl _ rfl ψ hS.terminal
    hS.robotMenu hS.humanMenu hS.trans (fun s a ha => (hr s).1 a ha) πh
    (fun s a ha => (hr' s).1 a ha) πh' hπ _ _ (hS.cond h g) _ _ (hS.target g) s

omit [DecidableEq St'] in
/-- **A delay does not lead out of the Tick domain**: if the situation of `M` is admissible, so
is that of the delay before `s₀`, with the single actions at the new state.  No law of `M`
beyond admissibility is asked (`levelCAdm_laws_of_adm`).

* `n`, `St`, `Ar`, `Ah`, `Γ`, `K`: the number of humans, the states, the actions, the goal labels
  and the scalars (implicit)
* `[DecidableEq St]`, `[DecidableEq Ar]`, `[DecidableEq Ah]`: decidable equality of them
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`, `[DecidableEq K]`: an ordered field
  with decidable equality
* `M`: the model
* `πr`: the robot's policy
* `πh`: the humans' policies
* `s₀`: the state before which the delay is put
* `ar`, `ah`: the single actions at the new state
* `d`: the duration of the delay (`true` for one unit of time)
* `hM`: the situation of `M` is admissible

The result is that the situation of `M.delay s₀ ar ah d` is admissible. -/
theorem levelCAdm_delay_adm [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq K]
    (M : TickModel n St Ar Ah Γ K) (πr : St → FinDist K Ar) (πh : Fin n → St → FinDist K Ah)
    (s₀ : St) (ar : Ar) (ah : Ah) (d : Bool) (hM : (M.sit πr πh).Adm) :
    ((M.delay s₀ ar ah d).sit (delayPolicy πr ar)
      fun i => RoundModel.delayPolicy (πh i) ah).Adm := by
  obtain ⟨hF, hj, hc, hstep, hr⟩ := levelCAdm_laws_of_adm hM
  have hF' : (M.delay s₀ ar ah d).toRoundForm.WF :=
    RoundForm.levelCAdm_wf_cover M.toRoundForm _ hF fun x => by
      cases x with
      | none =>
        refine Or.inr fun _ => ⟨ar, ah, rfl, fun _ => rfl, FinDist.isProb_pure _, fun s' hs' => ?_⟩
        obtain rfl := FinDist.Charges.of_pure hs'
        simp [delay, RoundModel.delay]
      | some s => exact Or.inl ⟨s, some, rfl, rfl, fun _ => rfl, fun _ _ => rfl, rfl, fun _ => rfl⟩
  have hcov : ∀ (ν : St → FinDist K (List Ah)) (ν' : Option St → FinDist K (List Ah)),
      (∀ s, ν' (some s) = ν s) → ν' none = FinDist.pure (List.replicate n ah) →
      M.toRoundForm.LevelCAdmDraws ν → (M.delay s₀ ar ah d).toRoundForm.LevelCAdmDraws ν' :=
    fun ν ν' hs h0 h => RoundForm.levelCAdm_draws_cover _ _ ν ν' h fun x => by
      cases x with
      | none => exact Or.inr ⟨ah, fun _ => rfl, h0⟩
      | some s => exact Or.inl ⟨s, rfl, rfl, fun _ => rfl, hs s⟩
  have hstep' : ∀ x a as x', (M.delay s₀ ar ah d).toRoundForm.validMid x a as = true →
      as.length = n → ((M.delay s₀ ar ah d).trans x a as).Charges x' →
      (M.delay s₀ ar ah d).clock x' = (M.delay s₀ ar ah d).clock x + (M.delay s₀ ar ah d).durZ x
      := by
    intro x a as x' hv hl hch
    cases x with
    | none =>
      obtain rfl := FinDist.Charges.of_pure hch
      cases d <;> simp [delay, durZ]
    | some s =>
      obtain ⟨s'', hs'', rfl⟩ := FinDist.charges_map_iff.1 hch
      exact hstep s a as s'' hv hl hs''
  have hr' : IsPolicy (M.delay s₀ ar ah d).robotMenu (delayPolicy πr ar) := by
    intro x
    cases x with
    | none =>
      exact ⟨fun a ha => by rw [FinDist.Charges.of_pure ha]; exact List.mem_singleton_self ar,
        fun _ => FinDist.isProb_pure _⟩
    | some s => exact hr s
  refine ⟨levelCAdm_isTick_of _ hF' (hcov _ _ (fun _ => rfl) rfl hj)
      (fun h g hg => hcov _ _ (fun _ => rfl) rfl (hc h g hg)) hstep',
    M.toRoundModel.levelCOps_delay_isPolicy s₀ ar ah hM.2.1, ?_⟩
  intro i hi x hx
  obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi
  have hsim := fun g s => levelCAdm_cap_sim M (M.delay s₀ ar ah d) some
    (levelCOps_delay_sim M s₀ ar ah d) hF hF' hr πh hr'
    (fun i => RoundModel.delayPolicy (πh i) ah) (fun _ => rfl) h g s
  cases x with
  | mid _ _ _ => simp [TickModel.sit, RoundState.stage] at hx
  | round x =>
    cases x with
    | none =>
      obtain ⟨g, hg, hpos⟩ := hM.2.2 _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
        (.round s₀) rfl
      refine ⟨g, hg, ?_⟩
      have e := RoundForm.levelCAdm_gac_single (M.delay s₀ ar ah d).toRoundForm hF'
        (M.delay s₀ ar ah d).toWorld.toEventGameForm rfl (fun s a ha => (hr' s).1 a ha)
        (fun i => RoundModel.delayPolicy (πh i) ah) ((M.delay s₀ ar ah d).cond h g)
        ((M.delay s₀ ar ah d).target g) (x := none) (ar := ar) (ah := ah) rfl rfl rfl
        (fun _ => List.mem_singleton_self _) rfl
      have e1 : (M.delay s₀ ar ah d).toRoundForm.trans none ar (List.replicate n ah)
          = FinDist.pure (some s₀) := rfl
      rw [e1, FinDist.expect_pure] at e
      show 0 < (M.delay s₀ ar ah d).toHumanModel.cap
        (M.delay s₀ ar ah d).toWorld.toEventGameForm (fun _ => 1)
        ((M.delay s₀ ar ah d).toRoundForm.toProfile (delayPolicy πr ar)
          fun i => RoundModel.delayPolicy (πh i) ah) (RoundMover.human h) (fun _ _ => 0) g
        (RoundState.round none)
      exact lt_of_lt_of_eq hpos ((hsim g s₀).symm.trans e.symm)
    | some s =>
      obtain ⟨g, hg, hpos⟩ := hM.2.2 _ (List.mem_map.2 ⟨h, List.mem_finRange h, rfl⟩)
        (.round s) rfl
      refine ⟨g, hg, ?_⟩
      show 0 < (M.delay s₀ ar ah d).toHumanModel.cap
        (M.delay s₀ ar ah d).toWorld.toEventGameForm (fun _ => 1)
        ((M.delay s₀ ar ah d).toRoundForm.toProfile (delayPolicy πr ar)
          fun i => RoundModel.delayPolicy (πh i) ah) (RoundMover.human h) (fun _ _ => 0) g
        (RoundState.round (some s))
      rw [hsim g s]
      exact hpos

end TickModel

end SafeAgents
