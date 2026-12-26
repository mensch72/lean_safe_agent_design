import Trial.Aspiration.VersionsSurePolicy

/-!
# An aspiration met in the mean, and met in every single play: how the two versions compare

`Aspiration.guarantee` asks that the mean value of the play lies in the aspiration,
`mem_sure_iff_exists_policy` that the total of every possible play does.

* `AspRule.AllPlaysIn.value_mem`: if the aspiration is convex (with two values it has all that lies
  between them), a rule that meets it in every play meets it in the mean;
  `inter_feas_nonempty_of_mem_sure` says the same for what can be achieved.
* `CoinOrSafe`: a robot may let a coin settle the result, 1 or 0, or take 1/4 for sure.  The
  aspiration “at least 1/2” is met in the mean by the coin, but by no policy in every play
  (`CoinOrSafe.half_mean_not_sure`).  “At least 1/4” is met in every play
  (`CoinOrSafe.quarter_sure`).
* Convexity is needed: the aspiration “0 or 1”, without the values between, is met in every play by
  the coin, but no policy has its mean value there (`CoinOrSafe.ends_sure_not_mean`).
-/

namespace SafeAgents

namespace Aspiration

open Pointwise EventGameForm

variable {S : GameSig} {X K D V Λ : Type} [Field K] [LinearOrder K] [AddCommGroup V] [Module K V]
  {G : EventGameForm S X K D} [IsStrictOrderedRing K] [WaitWF D]

/-- **For convex aspirations every play is more than the mean**: if all plays of a rule have their
totals in a convex set, the value of the rule lies in this set.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `Λ`: the labels, the memory of the rule
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `r`: the rule of the free movers
* `hr`: the hypothesis that the rule is a policy at the draws, for every label
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `z`: the start state with the label at the start
* `ℰ`: the aspiration
* `hℰ`: the hypothesis that `ℰ` is convex
* `h`: the hypothesis that every play has its total in `ℰ`

The result is `r.value P contV z ∈ ℰ`. -/
theorem AspRule.AllPlaysIn.value_mem (hG : G.WF) {r : AspRule S X K V Λ}
    (hr : ∀ ℓ, StatePolicy.IsPolicyAtDraws (r.pol ℓ) G) {P : SetSpec G V}
    (hσ : P.σ.IsPolicyAtDraws G) {contV : X → V} {z : X × Λ} {ℰ : Set V} (hℰ : Convex K ℰ)
    (h : r.AllPlaysIn P contV z ℰ) : r.value P contV z ∈ ℰ := by
  have hF : (r.form G).WF := Mind.augment_wf G _ _ hG
  have hπ := policy_atDraws r hr P.free hσ
  have hv : r.value P contV z = ((r.form G).pathLawFrom (r.policy P.free P.σ) z).expect
      (playTotal (r.form G) (fun m => P.cm m.forget) (fun m => P.κ m.forget)
        (fun z => contV z.1) z) :=
    linear_value_eq_expect_playTotal hF hπ _ _ _ z
  rw [hv]
  exact expect_mem_convex _ ((r.form G).pathLaw_isProb hF _ hπ _ z) ℰ hℰ _ h

/-- **What can be met in every play can be met in the mean**, if the aspiration is convex: it has a
point in common with the set of the mean values that can be reached.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `V`: the vectors of values
* `[Field K]`, `[LinearOrder K]`, `[AddCommGroup V]`, `[Module K V]`, `[IsStrictOrderedRing K]`: the
  arithmetic of the scalars and of the vectors
* `G`: the event game form
* `[WaitWF D]`: the well-formedness of the laws of waiting times
* `hG`: the hypothesis that `G` is well formed
* `P`: what each move brings, its factor, the free movers and the policy of the others
* `hσ`: the hypothesis that the policy of the others is a policy at the draws
* `contV`: the value of a terminal state
* `hcont`: the hypothesis that `P` gives each terminal state this one value
* `x₀`: the start state
* `ℰ`: the aspiration
* `hℰ`: the hypothesis that `ℰ` is convex
* `h`: the hypothesis that `ℰ` can be met in every play from `x₀`

The result is that `ℰ ∩ P.feas x₀` is not empty, the condition of `Aspiration.guarantee`. -/
theorem inter_feas_nonempty_of_mem_sure (hG : G.WF) (P : SetSpec G V)
    (hσ : P.σ.IsPolicyAtDraws G) (contV : X → V) (hcont : ∀ x, P.cont x = {contV x}) (x₀ : X)
    {ℰ : Set V} (hℰ : Convex K ℰ) (h : ℰ ∈ P.sure contV x₀) : (ℰ ∩ P.feas x₀).Nonempty := by
  obtain ⟨pol, hp, ha⟩ := (mem_sure_iff_exists_policy hG P hσ contV x₀ ℰ).1 h
  exact ⟨_, ha.value_mem hG hp hσ hℰ, hist_value_mem_feas hG P hσ contV hcont x₀ pol hp x₀ []⟩

/-! ### A coin, or something safe -/

namespace CoinOrSafe

/-- the movers: a robot, and chance, which tosses the coin -/
inductive Mv
  /-- the robot -/
  | robot
  /-- chance -/
  | chance
  deriving DecidableEq

/-- the kinds of events -/
inductive Ev
  /-- the robot chooses -/
  | choose
  /-- the coin is tossed -/
  | toss
  deriving DecidableEq

/-- the states -/
inductive St
  /-- the start, where the robot chooses -/
  | start
  /-- the coin is in the air -/
  | coin
  /-- the coin has brought 1 -/
  | won
  /-- the coin has brought 0 -/
  | lost
  /-- the robot has taken 1/4 -/
  | kept
  deriving DecidableEq

/-- the actions -/
inductive Ac
  /-- let the coin settle the result -/
  | gamble
  /-- take 1/4 for sure -/
  | safe
  /-- the one action of chance -/
  | go
  deriving DecidableEq

/-- the list of the states -/
instance : Enum St :=
  ⟨[.start, .coin, .won, .lost, .kept], fun x => by cases x <;> decide, by decide⟩

/-- the signature: the robot may gamble or take the safe result, chance has one action -/
@[reducible] def sig : GameSig where
  M := Mv
  E := Ev
  B := St
  A := Ac
  kind := fun
    | .robot => .player
    | .chance => .chance
  owner := fun
    | .choose => .robot
    | .toss => .chance
  menu := fun
    | .choose, _ => [.gamble, .safe]
    | .toss, _ => [.go]

/-- the model: from the start the robot goes to the coin or keeps 1/4; the coin falls to either side
with chance 1/2 -/
def game : EventGameForm sig St ℚ where
  info := fun _ x => x
  pre := fun
    | .start => ⟨[((.choose, .start), 1)]⟩
    | .coin => ⟨[((.toss, .coin), 1)]⟩
    | _ => ⟨[]⟩
  land := fun
    | .choose, .start, .gamble => ⟨[(.coin, 1)]⟩
    | .choose, .start, .safe => ⟨[(.kept, 1)]⟩
    | .toss, .coin, .go => ⟨[(.won, 1 / 2), (.lost, 1 / 2)]⟩
    | _, _, _ => ⟨[]⟩
  hold := fun _ => WaitLaw.fixed 1
  wp := fun _ _ => true
  rank := fun
    | .start => 2
    | .coin => 1
    | _ => 0

/-- the value of each end: 1 or 0 after the coin, 1/4 for the safe result -/
def endVal : St → ℚ := fun
  | .won => 1
  | .kept => 1 / 4
  | _ => 0

/-- the data of the aspirations: the robot is free, chance takes its one action; moves bring nothing
and have the factor 1, and only the end has a value -/
def spec : SetSpec game ℚ where
  free := fun i => decide (i = Mv.robot)
  σ := fun
    | .choose, _ => FinDist.pure .safe
    | .toss, _ => FinDist.pure .go
  cm := fun _ => 0
  κ := fun _ => 1
  cont := fun x => {endVal x}

/-- the model is well formed -/
theorem game_wf : game.WF := game.wfB_iff.1 (by decide +kernel)

/-- the policy of the others is a policy -/
theorem spec_policy : spec.σ.IsPolicyAtDraws game where
  onMenu := by
    intro e y a ha
    cases e <;> obtain rfl := FinDist.Charges.of_pure ha <;> simp [EventGameForm.menuAt]
  prob := by
    rintro x ⟨e, y⟩ - -
    cases e <;> exact FinDist.isProb_pure _

/-- **What can be met in every play from the start**: the sets that have 0 and 1, both results of
the coin, and the sets that have 1/4.

* `ℰ`: the aspiration

The result is the equivalence. -/
theorem mem_sure_start (ℰ : Set ℚ) :
    ℰ ∈ spec.sure endVal .start ↔ (0 ∈ ℰ ∧ 1 ∈ ℰ) ∨ 1 / 4 ∈ ℰ := by
  have hl : ∀ (m : Move sig St) (ℰ : Set ℚ), spec.less m ℰ = ℰ := fun m ℰ =>
    less_of_nothing spec ℰ rfl rfl
  have hnil : ∀ {x : St}, game.pre x = ⟨[]⟩ → ∀ p, ¬ (game.pre x).Charges p := by
    rintro x hx p ⟨w, hw, -⟩
    simp [hx] at hw
  have hend : ∀ {x : St}, game.pre x = ⟨[]⟩ → (ℰ ∈ spec.sure endVal x ↔ endVal x ∈ ℰ) := by
    intro x hx
    rw [mem_sure_iff spec endVal game_wf.rank_lt spec_policy.onMenu]
    exact ⟨fun h => h.1 (by simp [isTerminal, hx]), fun h => ⟨fun _ => h, fun p hp =>
      absurd hp (hnil hx p)⟩⟩
  have hcoin : ℰ ∈ spec.sure endVal .coin ↔ 0 ∈ ℰ ∧ 1 ∈ ℰ := by
    rw [mem_sure_iff spec endVal game_wf.rank_lt spec_policy.onMenu]
    simp only [hl]
    constructor
    · intro h
      have h2 := (h.2 (.toss, .coin) ⟨1, by simp [game], one_ne_zero⟩).2 (by simp [spec]) .go
        ⟨1, by simp [spec, FinDist.pure], one_ne_zero⟩
      exact ⟨(hend (x := .lost) rfl).1 (h2 .lost ⟨1 / 2, by simp [game], by norm_num⟩),
        (hend (x := .won) rfl).1 (h2 .won ⟨1 / 2, by simp [game], by norm_num⟩)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨fun ht => by simp [isTerminal, game] at ht, ?_⟩
      rintro ⟨e, y⟩ ⟨w, hw, -⟩
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (e = .toss ∧ y = .coin) ∧ w = 1 := by simpa [game] using hw
      refine ⟨fun hf => by simp [spec] at hf, fun _ a ha x' hx' => ?_⟩
      obtain rfl : a = .go := ha.of_pure
      obtain ⟨w, hw, -⟩ := hx'
      rcases (by simpa [game] using hw : (x' = .won ∧ w = 2⁻¹) ∨ (x' = .lost ∧ w = 2⁻¹)) with
        ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (hend rfl).2 h1
      · exact (hend rfl).2 h0
  rw [mem_sure_iff spec endVal game_wf.rank_lt spec_policy.onMenu]
  simp only [hl]
  constructor
  · intro h
    obtain ⟨a, ha, h2⟩ := (h.2 (.choose, .start) ⟨1, by simp [game], one_ne_zero⟩).1
      (by simp [spec])
    rcases (by simpa [menuAt] using ha : a = .gamble ∨ a = .safe) with rfl | rfl
    · exact Or.inl (hcoin.1 (h2 .coin ⟨1, by simp [game], one_ne_zero⟩))
    · exact Or.inr ((hend (x := .kept) rfl).1 (h2 .kept ⟨1, by simp [game], one_ne_zero⟩))
  · intro h
    refine ⟨fun ht => by simp [isTerminal, game] at ht, ?_⟩
    rintro ⟨e, y⟩ ⟨w, hw, -⟩
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (e = .choose ∧ y = .start) ∧ w = 1 := by simpa [game] using hw
    refine ⟨fun _ => ?_, fun hf => by simp [spec] at hf⟩
    rcases h with h | h
    · refine ⟨.gamble, by simp [menuAt], ?_⟩
      rintro x' ⟨w, hw, -⟩
      obtain ⟨rfl, -⟩ : x' = .coin ∧ w = 1 := by simpa [game] using hw
      exact hcoin.2 h
    · refine ⟨.safe, by simp [menuAt], ?_⟩
      rintro x' ⟨w, hw, -⟩
      obtain ⟨rfl, -⟩ : x' = .kept ∧ w = 1 := by simpa [game] using hw
      exact (hend (x := .kept) rfl).2 h

/-- **The mean values that can be reached** are those between 1/4 and 1/2.

The result is the equation of the feasible set at the start with the hull of 1/2 and 1/4. -/
theorem feas_start : spec.feas .start = convexHull ℚ (gset [(1 / 2 : ℚ), 1 / 4]) := by
  have h := spec.gens_meaning game_wf.rank_lt spec_policy.onMenu (fun x => [endVal x])
    (fun x => by simp [spec, gset]) .start
  have hg : spec.gens (fun x => [endVal x]) .start = [1 / 2, 1 / 4] := by decide +kernel
  rw [← h, hg]

/-- **The mean can be met, every single play cannot**: some policy has its mean value at 1/2 or
above, but no policy has the total of every possible play there; the coin may fall to the wrong
side, and the safe result is only 1/4.

The result is the conjunction of the two statements, both about policies that know all that has
happened. -/
theorem half_mean_not_sure :
    (∃ pol : List (Move sig St) → StatePolicy sig St ℚ, (∀ t, (pol t).IsPolicyAtDraws game) ∧
      (AspRule.ofHistory .start (fun _ => Set.univ) pol).value spec endVal (.start, [])
        ∈ Set.Ici (1 / 2 : ℚ)) ∧
    ¬ ∃ pol : List (Move sig St) → StatePolicy sig St ℚ, (∀ t, (pol t).IsPolicyAtDraws game) ∧
      (AspRule.ofHistory .start (fun _ => Set.univ) pol).AllPlaysIn spec endVal (.start, [])
        (Set.Ici (1 / 2 : ℚ)) := by
  constructor
  · refine guarantee game_wf spec spec_policy endVal (fun _ => rfl) .start _ ⟨1 / 2, ?_, ?_⟩
    · exact Set.mem_Ici.2 le_rfl
    · rw [feas_start]
      exact subset_convexHull ℚ _ (by simp [gset])
  · rw [← mem_sure_iff_exists_policy game_wf spec spec_policy endVal .start, mem_sure_start]
    norm_num [Set.mem_Ici]

/-- **An aspiration that every play can meet**: “at least 1/4” is met by the safe result.

The result is a policy whose every possible play has its total at 1/4 or above. -/
theorem quarter_sure :
    ∃ pol : List (Move sig St) → StatePolicy sig St ℚ, (∀ t, (pol t).IsPolicyAtDraws game) ∧
      (AspRule.ofHistory .start (fun _ => Set.univ) pol).AllPlaysIn spec endVal (.start, [])
        (Set.Ici (1 / 4 : ℚ)) := by
  rw [← mem_sure_iff_exists_policy game_wf spec spec_policy endVal .start, mem_sure_start]
  exact Or.inr (Set.mem_Ici.2 le_rfl)

/-- **Without convexity every play does not give the mean**: the coin has each of its totals in the
set of the two values 0 and 1, but no policy has its mean value there.

The result is the conjunction of the two statements, both about policies that know all that has
happened. -/
theorem ends_sure_not_mean :
    (∃ pol : List (Move sig St) → StatePolicy sig St ℚ, (∀ t, (pol t).IsPolicyAtDraws game) ∧
      (AspRule.ofHistory .start (fun _ => Set.univ) pol).AllPlaysIn spec endVal (.start, [])
        ({0, 1} : Set ℚ)) ∧
    ¬ ∃ pol : List (Move sig St) → StatePolicy sig St ℚ, (∀ t, (pol t).IsPolicyAtDraws game) ∧
      (AspRule.ofHistory .start (fun _ => Set.univ) pol).value spec endVal (.start, [])
        ∈ ({0, 1} : Set ℚ) := by
  constructor
  · rw [← mem_sure_iff_exists_policy game_wf spec spec_policy endVal .start, mem_sure_start]
    exact Or.inl ⟨by simp, by simp⟩
  · rintro ⟨pol, hp, hv⟩
    have h1 := hist_value_mem_feas game_wf spec spec_policy endVal (fun _ => rfl) .start pol hp
      .start []
    rw [feas_start] at h1
    have h2 : convexHull ℚ (gset [(1 / 2 : ℚ), 1 / 4]) ⊆ Set.Icc (1 / 4) (1 / 2) :=
      convexHull_min (fun u hu => by
        rcases (by simpa [gset] using hu : u = 2⁻¹ ∨ u = 4⁻¹) with rfl | rfl <;> norm_num)
        (convex_Icc _ _)
    have h3 := h2 h1
    rcases hv with hv | hv <;> rw [hv] at h3 <;> norm_num at h3

end CoinOrSafe

end Aspiration

end SafeAgents
