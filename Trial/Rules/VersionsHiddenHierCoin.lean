import Trial.Rules.VersionsHiddenHier

/-!
# On a hierarchy: what hidden lots gain

`V(s)` (`OpenHier.hiddenLeast`) is the least chance of harm that the robot can promise if it draws
lots that people do not see, and `W(s)` (`OpenHier.worst`) if people may see its action first.

* **`hiddenLeast_le_worst`**, **`only_le_hiddenLeast`**: `V(s)` is at most `W(s)`, and at least the
  least chance of harm for any fixed behaviour of people.
* **Example** (`HiddenCoin.coin_values`): the robot shows one side of a coin, and a person another
  one at the same time. If the sides are the same, there is harm. With a hidden lot the robot can
  promise 1/2. If the person sees its side first, it can promise nothing: `W = 1`.

Definitions: `HiddenCoin.CoinSt`, `HiddenCoin.showSide`, `HiddenCoin.coinData`,
`HiddenCoin.shownSides`, `HiddenCoin.sameSide`, `HiddenCoin.begin`.
-/

namespace SafeAgents

open Hierarchy Constrained Responsibility
open HierProposal (meanAct)

variable {H A Ar C ι : Type} {St : ι → Type}

namespace OpenHier

variable {N : OpenHier H A Ar ι St} {R : Reactions ι St Ar C} {e : Sit ι St → ℝ}

/-! ### Beside the other numbers -/

/-- **With hidden lots the robot can promise at least as much**: `V(s) ≤ W(s)`.

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `hN`, `hS`, `hR`: the data, what the humans may do, and their laws (the first two
  implicit)
* `e`: the harm at the edge of the hierarchy (implicit)
* `s`: the situation

The result is an inequality. -/
theorem hiddenLeast_le_worst (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (s : Sit ι St) :
    N.hiddenLeast R e s ≤ N.worst R e s := by
  obtain ⟨p, hp, h⟩ := worst_guaranteed (e := e) hN hS hR
  obtain ⟨ν, hν, _, h1⟩ := hiddenLeast_reached (e := e) hN hS hR
  have h2 := h1 (fun _ => p) (fun _ => hp) s []
  rw [playPast_const] at h2
  exact h2.trans (h ν hν s [])

/-- **It is at least the least chance of harm for any fixed behaviour of the humans.**

* `H`, `A`, `Ar`, `C`, `ι`, `St`: the players, the players' actions, the robot's actions, what the
  humans can do in one move, the names of the models, the states of each model (implicit)
* `N`, `R`, `hN`, `hS`, `hR`: the data, what the humans may do, and their laws (the first two
  implicit)
* `e`: the harm at the edge of the hierarchy (implicit)
* `x`, `hx`: a fixed behaviour; it stays within what the humans may do (the first implicit)
* `s`: the situation

The result is an inequality. -/
theorem only_le_hiddenLeast (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) {x : Sit ι St → C}
    (hx : x ∈ R.Ways N) (s : Sit ι St) : N.worst (R.only x) e s ≤ N.hiddenLeast R e s := by
  obtain ⟨p, hp, _, h⟩ := hiddenLeast_guaranteed (e := e) hN hS hR
  have hx' := follow_within (N := N) (R := R) (Ar := Ar) x
  have hν : R.Within N (follow x) := fun past s hs a ha =>
    ⟨(hx' past s hs a ha).1, fun c hc => by
      rw [List.mem_singleton.1 ((hx' past s hs a ha).2 c hc)]
      exact hx s hs⟩
  refine le_trans ?_ (h _ hν (fun _ _ _ _ => rfl) s [])
  refine le_play (R := R.only x) hN hS (hR.only hx) hx' hp (fun s hs he => (worst_edge hs he).le)
    (fun s μ hμ => (worst_hand hN hμ).le) (fun s hs a ha c hc => ?_) s []
  rw [zero_add, worst_move (hR.only hx) hs]
  refine (lmin_le _ (Finset.mem_toList.2 ha)).trans ?_
  rw [List.mem_singleton.1 hc]
  exact (afterWorst_only x _ s a).le

/-! ### Example: the same side of a coin -/

namespace HiddenCoin

/-- The states of the only model: nothing has been shown yet, or whether the sides are the same.

* the name of the model

The result is a type. -/
abbrev CoinSt (_ : Unit) : Type := Option Bool

/-- **One move**: the robot shows one side of a coin. Then the play is over.

The result is a model with the states of `CoinSt`. -/
noncomputable def showSide : WayModel ℝ ℝ Unit Unit Bool (Option Bool) where
  terminal x := x.isSome
  stateW _ := 1
  actW _ _ := 1
  ways _ _ := ∅
  aimLaw _ _ _ := 0
  moveLaw _ := 0
  robotMenu _ := Finset.univ
  moveLawOf _ _ := Meas.pure (1, some false)
  rank x := if x.isSome then 0 else 1

/-- The data of the hierarchy with this one model; all numbers are 1.

The result is the data. -/
noncomputable def coinData : OpenHier Unit Unit Bool Unit CoinSt where
  base :=
    { model := fun _ => showSide
      humans := fun _ => 1
      root := ()
      parent := fun _ => ()
      depth := fun _ => 0
      enter := fun _ _ => none
      exit := fun _ x => Meas.pure x
      rank := fun s => (s.map fun ix => if ix.2.isSome then 1 else 2).sum }
  aimOf _ _ _ _ _ := 0
  par := ⟨1, 1, 1, 1, 1, 1, 1⟩
  edgeV _ _ := 1
  edgeVL _ := 1

/-- **What the person may do**: show one of the two shownSides.

The result: what may be done, and the state after both have shown their shownSides. -/
noncomputable def shownSides : Reactions Unit CoinSt Bool Bool where
  may _ := [false, true]
  law _ _ a c := Meas.pure (1, some (a == c))

/-- **The harm**: 1 if the sides are the same, else 0.

* the situation

The result is a number. -/
def sameSide : Sit Unit CoinSt → ℝ
  | ⟨_, some true⟩ :: _ => 1
  | _ => 0

/-- The start: nothing has been shown yet.

The result is a situation. -/
def begin : Sit Unit CoinSt := [⟨(), none⟩]

/-- A hand-over is due only after the move, in a longer chain; it shortens the chain.

* `s`, `μ`, `h`: a situation and the hand-over that is due (the first two implicit)

The result is the form of the situation and of the law. -/
theorem hand_coin {s : Sit Unit CoinSt} {μ : Meas ℝ (Sit Unit CoinSt)}
    (h : coinData.base.hand s = some μ) : ∃ (b : Bool) (j : Σ i, CoinSt i) (up : Sit Unit CoinSt),
      s = (⟨(), some b⟩ : Σ i, CoinSt i) :: j :: up ∧
        μ = Meas.pure ((⟨(), some b⟩ : Σ i, CoinSt i) :: up) := by
  match s with
  | [] => exact absurd h (by simp [hand])
  | ⟨_, x⟩ :: [] =>
    cases x <;> exact absurd h (by simp [hand, enterStep, exitStep, coinData, showSide])
  | ⟨_, none⟩ :: j :: up => exact absurd h (by simp [hand, enterStep, coinData, showSide])
  | ⟨_, some b⟩ :: j :: up =>
    refine ⟨b, j, up, rfl, ?_⟩
    have h1 : coinData.base.hand ((⟨(), some b⟩ : Σ i, CoinSt i) :: j :: up) =
        some (Meas.pure ((⟨(), some b⟩ : Σ i, CoinSt i) :: up)) := by
      simp [hand, exitStep, coinData, showSide, Meas.map, Meas.pure]
    exact (Option.some.inj (h1.symm.trans h)).symm

/-- The robot chooses only where nothing has been shown yet.

* `s`, `h`: a situation where the robot chooses (the first implicit)

The result is the form of the situation. -/
theorem moves_coin {s : Sit Unit CoinSt} (h : coinData.Moves s) :
    ∃ up, s = (⟨(), none⟩ : Σ i, CoinSt i) :: up := by
  match s with
  | [] => exact absurd h.2 (by simp [atEdge])
  | ⟨_, none⟩ :: up => exact ⟨up, rfl⟩
  | ⟨_, some b⟩ :: up => exact absurd h.2 (by simp [atEdge, coinData, showSide])

/-- **Every play ends.**

The result is `Ok`. -/
theorem coinData_ok : coinData.Ok where
  hand s μ hμ s' hs' := by
    obtain ⟨b, j, up, rfl, rfl⟩ := hand_coin hμ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hs')
    simp only [coinData, List.map_cons, List.sum_cons, Option.isSome_some, ite_true]
    split_ifs <;> omega
  way _ _ _ _ _ _ y hy := absurd hy (Finset.notMem_empty y)
  act i x up hh ht a _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    cases x with
    | some b => exact absurd ht (by simp [coinData, showSide])
    | none => exact Nat.add_lt_add_right one_lt_two _
  menu s hs he := by
    obtain ⟨up, rfl⟩ := moves_coin ⟨hs, he⟩
    exact ⟨true, Finset.mem_univ _⟩

/-- The data are sound.

The result is `Sound`. -/
theorem coin_sound : coinData.Sound where
  stateW _ _ := zero_le_one
  actW _ _ _ := zero_le_one
  unit := zero_le_one
  zeta := zero_lt_one
  humans _ := zero_lt_one
  aim _ _ _ _ _ _ := le_rfl
  move _ _ _ _ _ := Meas.isProb_pure _
  dur _ _ _ a _ m hm := by
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact zero_le_one
  handed s μ hμ := by
    obtain ⟨b, j, up, rfl, rfl⟩ := hand_coin hμ
    exact Meas.isProb_pure _
  rate := zero_lt_one
  one_le_edge _ _ := le_rfl
  edge_pos _ := zero_lt_one

/-- What the person may do obeys its laws.

The result is `Reactions.Ok`. -/
theorem sides_ok : shownSides.Ok coinData where
  ne_nil _ _ := List.cons_ne_nil _ _
  prob _ _ _ _ _ _ _ := Meas.isProb_pure _
  leads s hs a _ c _ := by
    obtain ⟨up, rfl⟩ := moves_coin hs
    intro m hm
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    exact Nat.add_lt_add_right one_lt_two _

/-- At the start the robot chooses.

The result is a proposition. -/
theorem begin_moves : coinData.Moves begin :=
  ⟨by simp [hand, enterStep, coinData, showSide, begin], rfl⟩

/-- **After the two sides have been shown there is harm if they are the same.**

* `f`, `hf`: numbers that are the harm at the edge (the first implicit)
* `a`, `c`: the side that the robot shows, and that of the person

The result is an equation. -/
theorem after_begin {f : Sit Unit CoinSt → ℝ}
    (hf : ∀ s, coinData.base.hand s = none → coinData.base.atEdge s = true → f s = sameSide s)
    (a c : Bool) : shownSides.after f begin a c = if a = c then 1 else 0 := by
  show Meas.expect (Meas.pure ((1 : ℝ), some (a == c))) (fun m => f [⟨(), m.2⟩]) = _
  rw [Meas.expect_pure, hf _ (by simp [hand, exitStep, coinData, showSide]) rfl]
  cases a <;> cases c <;> rfl

/-- At the start some action is available.

The result is a proposition. -/
theorem menu_begin : (coinData.base.menuAt begin).toList ≠ [] := menu_ne_nil coinData_ok begin_moves

/-- **With a hidden lot the robot can promise 1/2; if its action is seen, it can promise nothing.**

The result is two equations: `V = 1/2` and `W = 1`. -/
theorem coin_values : coinData.hiddenLeast shownSides sameSide begin = 1 / 2 ∧
    coinData.worst shownSides sameSide begin = 1 := by
  constructor
  · rw [hiddenLeast_move coinData_ok sides_ok begin_moves]
    have hq : (fun _ => 1 / 2 : Bool → ℝ) ∈ lawsOn (Finset.univ : Finset Bool).toList := by
      refine ⟨fun _ => by norm_num, fun a ha => absurd (Finset.mem_toList.2 (Finset.mem_univ a)) ha,
        ?_⟩
      rw [Finset.sum_map_toList, Fintype.sum_bool]
      norm_num
    have hq' : (fun _ => 1 / 2 : Bool → ℝ) ∈ lawsOn [false, true] :=
      ⟨fun _ => by norm_num, fun a ha => absurd (by cases a <;> simp) ha, by norm_num⟩
    refine lotsValue_unique (List.cons_ne_nil _ _) hq hq' (fun c _ => ?_) fun a _ => ?_
    · rw [expect_ofFn_menu, meanAct, Fintype.sum_bool,
        after_begin fun s hs he => hiddenLeast_edge hs he,
        after_begin fun s hs he => hiddenLeast_edge hs he]
      cases c <;> norm_num
    · show 1 / 2 ≤ (FinDist.ofFn [false, true] fun _ => (1 / 2 : ℝ)).expect _
      simp only [FinDist.ofFn, FinDist.expect, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, smul_eq_mul, after_begin fun s hs he => hiddenLeast_edge hs he]
      cases a <;> norm_num
  · rw [worst_move sides_ok begin_moves]
    have h1 : ∀ a, shownSides.afterWorst (coinData.worst shownSides sameSide) begin a = 1 := by
      intro a
      have h2 := fun c => after_begin (f := coinData.worst shownSides sameSide)
        (fun s hs he => worst_edge hs he) a c
      refine le_antisymm (lmax_le _ (List.cons_ne_nil _ _) fun c _ => ?_) ?_
      · rw [h2]
        split_ifs <;> norm_num
      · refine le_trans ?_ (le_lmax _ (show a ∈ shownSides.may begin by
          cases a <;> simp [shownSides]) rfl)
        rw [h2, ite_eq_left rfl]
    obtain ⟨a, _, ha⟩ := exists_lmin_eq
      (shownSides.afterWorst (coinData.worst shownSides sameSide) begin) menu_begin
    rw [ha, h1]

end HiddenCoin

end OpenHier

end SafeAgents
