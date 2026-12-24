import Trial.Resp.Recall

/-!
# Trial: a check of perfect group recall and the toy as a separating example (plan task 4.3)

`perfectGroupRecallB` walks the pairs of histories from `x₀` and is sound for
`EventGameForm.PerfectGroupRecall` under the rank law (`perfectGroupRecall_of_B`).  In the toy
(`SafeAgents.Toy.game`) the human cannot tell the robot's two hidden sub-moves apart, and its
information map at the chance move does not show what it did itself.  Hence, from `s0`:

* the human has perfect recall at its decision points (`toy_human_perfectRecall`);
* the human has not complete information (`toy_human_not_completeInformation`);
* the human has not perfect recall at all histories (`toy_human_not_perfectRecallAll`).

So complete information is strictly stronger than perfect recall at decision points, and the
strength at all histories is strictly stronger than the strength at decision points.
-/

namespace SafeAgents.EventGameForm

variable {S : GameSig} {X K D : Type} (G : EventGameForm S X K D) [Zero K] [DecidableEq K]

/-- Boolean check of perfect group recall at decision points (walks the pairs of histories from
`x₀` of length at most the rank of `x₀`)

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `who`: the group of movers
* `x₀`: the start state

The result is a Boolean: for all pairs of non-empty listed histories whose last moves are owned
by members and have equal labels, the group records before the last moves are equal
(`perfectGroupRecall_of_B`). -/
def perfectGroupRecallB (who : S.M → Bool) (x₀ : X) : Bool :=
  (G.histories (G.rank x₀) x₀).all fun k => (G.histories (G.rank x₀) x₀).all fun k' =>
    match k.getLast?, k'.getLast? with
    | some m, some m' =>
        !(who (S.owner m.e) && who (S.owner m'.e) && decide (G.labelOf m = G.labelOf m')) ||
          decide (G.groupRecord who k.dropLast = G.groupRecord who k'.dropLast)
    | _, _ => true

variable {G}

/-- soundness of the check, under the rank law

* `S`, `X`, `K`, `D`: the signature, states, scalars and laws of waiting times
* `G`: the game form
* `[Zero K]`, `[DecidableEq K]`: weights are compared with 0
* `hG`: `G` obeys the rank law
* `who`: the group of movers
* `x₀`: the start state
* `hb`: the check succeeds

The result is `G.PerfectGroupRecall who x₀`. -/
theorem perfectGroupRecall_of_B (hG : G.RankLaw) {who : S.M → Bool} {x₀ : X}
    (hb : G.perfectGroupRecallB who x₀ = true) : G.PerfectGroupRecall who x₀ := by
  intro h h' m m' hh hh' hm hm' hl
  have h1 : h ++ [m] ∈ G.histories (G.rank x₀) x₀ :=
    (G.mem_histories _ _ _).2 ⟨hh, G.isHistory_length_le hG _ x₀ hh⟩
  have h2 : h' ++ [m'] ∈ G.histories (G.rank x₀) x₀ :=
    (G.mem_histories _ _ _).2 ⟨hh', G.isHistory_length_le hG _ x₀ hh'⟩
  have := List.all_eq_true.1 (List.all_eq_true.1 hb _ h1) _ h2
  simpa [hm, hm', hl] using this

end SafeAgents.EventGameForm

namespace SafeAgents.Toy

open SafeAgents SafeAgents.EventGameForm

/-- the group of the toy with the human as its only member; the result is a Boolean predicate
of movers -/
def onlyH : Mv → Bool := fun j => decide (j = Mv.h)

/-- **the toy's human has perfect recall at its decision points** from `s0` (by the check); the
result is `game.PerfectRecall .s0 .h` -/
theorem toy_human_perfectRecall : game.PerfectRecall .s0 .h :=
  (perfectGroupRecall_single (G := game) .s0 .h).1
    (perfectGroupRecall_of_B game_wf.rank_lt (by decide +kernel))

/-- the ambiguity agent's move of the toy with action `a0` to `s1`; the result is a move -/
def mvAmb : Move sig St := ⟨.s0, .eAmb, .s0, .a0, .s1⟩

/-- **the toy's human has not complete information** from `s0`: its label at `sL` after the
robot's `L` is its label at `sR` after the robot's `R`; the result is the negation of
`game.CompleteInformation onlyH .s0` -/
theorem toy_human_not_completeInformation : ¬ game.CompleteInformation onlyH .s0 := by
  intro hc
  have h1 : game.IsHistory .s0
      ([mvAmb, ⟨.s1, .eR, .s1, .L, .sL⟩] ++ [⟨.sL, .eH, .sL, .L, .sM⟩]) :=
    ((game.mem_histories 4 _ _).1 (by decide +kernel)).1
  have h2 : game.IsHistory .s0
      ([mvAmb, ⟨.s1, .eR, .s1, .R, .sR⟩] ++ [⟨.sR, .eH, .sR, .L, .sU⟩]) :=
    ((game.mem_histories 4 _ _).1 (by decide +kernel)).1
  exact absurd (hc _ _ _ _ h1 h2 rfl rfl rfl) (by decide)

/-- **the toy's human has not perfect recall at all histories** from `s0`: before the chance
move at `sM` its information state is the same after (robot `L`, human `L`) and after (robot
`R`, human `R`), and its own records differ in the action; the result is the negation of
`game.PerfectRecallAll .s0 .h` -/
theorem toy_human_not_perfectRecallAll : ¬ game.PerfectRecallAll .s0 .h := by
  intro hr
  have h1 : game.IsHistory .s0
      ([mvAmb, ⟨.s1, .eR, .s1, .L, .sL⟩, ⟨.sL, .eH, .sL, .L, .sM⟩] ++
        [⟨.sM, .eCh, .sM, .go, .win⟩]) :=
    ((game.mem_histories 4 _ _).1 (by decide +kernel)).1
  have h2 : game.IsHistory .s0
      ([mvAmb, ⟨.s1, .eR, .s1, .R, .sR⟩, ⟨.sR, .eH, .sR, .R, .sM⟩] ++
        [⟨.sM, .eCh, .sM, .go, .win⟩]) :=
    ((game.mem_histories 4 _ _).1 (by decide +kernel)).1
  exact absurd (hr _ _ _ _ h1 h2 rfl) (by decide)

end SafeAgents.Toy
