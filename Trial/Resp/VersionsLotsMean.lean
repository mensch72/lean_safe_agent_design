import Trial.Resp.VersionsLots

/-!
# The mean of what the lots add to what all players bear together

Along each history, `1(event) − γ(start)` is what all players bear together plus what the lots and
ambiguity add (`Trial/Resp/VersionsLots.lean`); `γ` is the least chance of the event that all
players can reach together. This file asks whether what the lots add is luck: whether its mean is 0.

* **Not if a lot stays hidden** (`not_LotsFair`). A person has to guess a coin that they cannot see:
  all players together can avoid a wrong guess with chance 1/2 only. Once the coin has fallen, some
  guess avoids it for sure. So the lot adds −1/2 on every history, and for a wrong guess the person
  bears 1 (`hidden_coin`).
* In general the mean of what the lots add is at most 0 (`lots_mean_le`).
* **`lots_mean_eq`: it is 0 if every lot shows in what is decided after it** (`SeenLots`), whatever
  the players do. Then, if nothing is ambiguous, all players together bear on average just the
  chance of the event that they could have avoided (`shares_mean`).
* `risky_shares`: a person takes a risk of 1/2 that they could have avoided. If the event comes,
  they bear 1/2 and the lot has added 1/2, which is the gap; if it does not come, they bear 1/2,
  too, and the lot has added −1/2.

Definitions: `histMean`, `SeenLots`, `LotsFair`, `guessSig`, `guessOwner`, `hiddenCoin`,
`riskyTree`.
-/

namespace SafeAgents.Resp

open Responsibility (Sig GTree Step Path Res Ix OwnerMap Event Occ gammaT like Rb_lbods
  allAgents)

section Tree

variable {K : Type} {S : Sig} {O I : Type}

/-- the changes at the lots, after a decision, an ambiguity node and a lot.

* `K`, `[Field K]`, `S`, `O`: the scalars, the information sets with their actions, the ends
  (implicit)
* `f`: the number at each node

The result is an equation for each kind of first step. -/
theorem lots_cons [Field K] (f : GTree S O K → K) :
    (∀ (y : S.Y) (child : S.Act y → GTree S O K) (a : S.Act y) (q : Path (child a)),
      stepSum isLot f (.cons (.dec a : Step (.decision y child)) q) = stepSum isLot f q) ∧
    (∀ (ι : Ix) (child : ι.T → GTree S O K) (i : ι.T) (q : Path (child i)),
      stepSum isLot f (.cons (.amb i : Step (.ambiguity ι child)) q) = stepSum isLot f q) ∧
    ∀ (ι : Ix) (p : ι.T → K) (child : ι.T → GTree S O K) (i : ι.T) (q : Path (child i)),
      stepSum isLot f (.cons (.chn i : Step (.chance ι p child)) q) =
        (f (child i) - f (.chance ι p child)) + stepSum isLot f q :=
  ⟨fun y child a q => (stepSum_cons isLot f (.dec a : Step (.decision y child)) q).trans
      (zero_add _),
    fun ι child i q => (stepSum_cons isLot f (.amb i : Step (.ambiguity ι child)) q).trans
      (zero_add _),
    fun ι p child i q => stepSum_cons isLot f (.chn i : Step (.chance ι p child)) q⟩

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K] [DecidableEq I]

/-- **The mean of a function of the whole history**, if the players follow the strategies `σ` and
ambiguity is settled by `r`.

* `K`, `[Field K]`, `S`, `O`: the scalars, the information sets with their actions, the ends
  (implicit)
* `σ`: an action for each information set
* `t`: the tree
* the resolution of the ambiguity
* the function of the history

The result is a scalar. -/
def histMean {K : Type} [Field K] (σ : Responsibility.Profile S) :
    (t : GTree S O K) → Res t → (Path t → K) → K
  | .outcome _, _, f => f .here
  | .decision y child, r, f => histMean σ (child (σ y)) (r (σ y)) fun q => f (.cons (.dec (σ y)) q)
  | .ambiguity _ child, (i, r), f => histMean σ (child i) (r i) fun q => f (.cons (.amb i) q)
  | .chance ι p child, r, f =>
      (ι.elems.map fun i => p i * histMean σ (child i) (r i) fun q => f (.cons (.chn i) q)).sum

/-- the mean of the least chance at the end is the chance of the event: `histMean` is the mean that
belongs to the chance `like` of the library.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`, `G`, `ε`: as in `lotSum`
* `σ`: an action for each information set
* `t`, `r`: the tree and the resolution of its ambiguity
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is the equation. -/
theorem histMean_event (ag : OwnerMap S I) (G : Responsibility.Group I) (ε : Event O)
    [DecidablePred ε] (σ : Responsibility.Profile S) : ∀ (t : GTree S O K) (r : Res t),
    histMean σ t r (fun q => gammaT ag G ε q.subtree) = like ag G ε σ σ t r
  | .outcome o, _ => Responsibility.gammaT_outcome ag G ε o
  | .decision y child, r => by
    show histMean σ (child (σ y)) (r (σ y)) (fun q => gammaT ag G ε q.subtree) =
      like ag G ε σ σ (child (if ag y ∈ G then σ y else σ y)) (r (if ag y ∈ G then σ y else σ y))
    rw [show (if ag y ∈ G then σ y else σ y) = σ y from ite_self _]
    exact histMean_event ag G ε σ (child (σ y)) (r (σ y))
  | .ambiguity _ child, (i, r) => histMean_event ag G ε σ (child i) (r i)
  | .chance ι p child, r => congrArg List.sum (List.map_congr_left fun i _ =>
      congrArg (p i * ·) (histMean_event ag G ε σ (child i) (r i)))

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the mean of a sum of two functions of the history.

* `[Field K]`: the scalars are a field
* `K`, `S`, `O`: the scalars, the information sets with their actions, the ends (implicit)
* `σ`: an action for each information set
* `t`, `r`: the tree and the resolution of its ambiguity
* `f`, `g`: the two functions of the history

The result is the equation. -/
theorem histMean_add (σ : Responsibility.Profile S) : ∀ (t : GTree S O K) (r : Res t)
    (f g : Path t → K), histMean σ t r (fun q => f q + g q) = histMean σ t r f + histMean σ t r g
  | .outcome _, _, _, _ => rfl
  | .decision y child, r, _, _ => histMean_add σ (child (σ y)) (r (σ y)) _ _
  | .ambiguity _ child, (i, r), _, _ => histMean_add σ (child i) (r i) _ _
  | .chance ι p child, r, f, g => by
    simp only [histMean]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
    rw [← mul_add]
    exact congrArg (p i * ·) (histMean_add σ (child i) (r i) _ _)

/-- the mean of a constant is this constant.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`: the scalars, the information sets with their actions, the ends (implicit)
* `σ`: an action for each information set
* `c`: the constant
* `t`: the tree, with the proof of its laws, and the resolution of its ambiguity

The result is the equation. -/
theorem histMean_const (σ : Responsibility.Profile S) (c : K) : ∀ (t : GTree S O K), t.WF →
    ∀ r : Res t, histMean σ t r (fun _ => c) = c
  | .outcome _, _, _ => rfl
  | .decision y child, h, r => histMean_const σ c (child (σ y)) (h.decision _) (r (σ y))
  | .ambiguity _ child, h, (i, r) => histMean_const σ c (child i) (h.ambiguity _) (r i)
  | .chance ι p child, h, r => by
    refine (congrArg List.sum (List.map_congr_left fun i _ =>
      congrArg (p i * ·) (histMean_const σ c (child i) (h.chance.2.2 i) (r i)))).trans ?_
    rw [List.sum_map_mul_right, h.chance.2.1, one_mul]

/-- the mean of a sum of changes at the nodes of one kind, one step at a time: only a lot whose
least chance differs from the mean over its results adds something.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`: the scalars, the information sets with their actions, the ends (implicit)
* `σ`, `f`: an action for each information set, and the number at each node
* `ι`, `p`, `child`: the results of a lot, their chances and what follows (implicit)
* `h`: the laws of the tree
* `r`: the resolution of the ambiguity

The result is the equation. -/
theorem histMean_lot (σ : Responsibility.Profile S) (f : GTree S O K → K) {ι : Ix} {p : ι.T → K}
    {child : ι.T → GTree S O K} (h : (GTree.chance ι p child).WF) (r : Res (.chance ι p child)) :
    histMean σ (.chance ι p child) r (stepSum isLot f) =
      ((ι.elems.map fun i => p i * f (child i)).sum - f (.chance ι p child)) +
        (ι.elems.map fun i => p i * histMean σ (child i) (r i) (stepSum isLot f)).sum := by
  have e : ∀ i, p i * (histMean σ (child i) (r i) fun q => stepSum isLot f
      (.cons (.chn i : Step (.chance ι p child)) q)) = (p i * f (child i) +
        p i * histMean σ (child i) (r i) (stepSum isLot f)) + p i * -f (.chance ι p child) :=
    fun i => by
      have h1 := histMean_add σ (child i) (r i) (fun _ => f (child i) - f (.chance ι p child))
        (stepSum isLot f)
      rw [histMean_const σ _ _ (h.chance.2.2 i)] at h1
      have h2 : (histMean σ (child i) (r i) fun q => stepSum isLot f
          (.cons (.chn i : Step (.chance ι p child)) q)) = _ :=
        (congrArg (histMean σ (child i) (r i)) (funext
          ((lots_cons f).2.2 ι p child i))).trans h1
      rw [h2]
      ring
  refine (congrArg List.sum (List.map_congr_left fun i _ => e i)).trans ?_
  rw [List.sum_map_add, List.sum_map_add, List.sum_map_mul_right, h.chance.2.1, one_mul]
  ring

/-- **What the lots add has a mean of at most 0**: the least chance of the event before a lot falls
is at least the mean of the least chances after it, since the players can choose better once they
know its result.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`, `G`, `ε`: as in `lotSum`
* `σ`: an action for each information set
* `t`: the tree, with the proof of its laws, and the resolution of its ambiguity
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is the inequality. -/
theorem lots_mean_le (ag : OwnerMap S I) (G : Responsibility.Group I) (ε : Event O)
    [DecidablePred ε] (σ : Responsibility.Profile S) : ∀ (t : GTree S O K), t.WF →
    ∀ r : Res t, histMean σ t r (lotSum ag G ε) ≤ 0
  | .outcome _, _, _ => by simp [histMean, lotSum, stepSum, Path.prefixes]
  | .decision y child, h, r =>
    (congrArg (histMean σ (child (σ y)) (r (σ y))) (funext
      ((lots_cons (gammaT ag G ε)).1 y child (σ y)))).trans_le
        (lots_mean_le ag G ε σ (child (σ y)) (h.decision _) (r (σ y)))
  | .ambiguity ι child, h, (i, r) =>
    (congrArg (histMean σ (child i) (r i)) (funext
      ((lots_cons (gammaT ag G ε)).2.1 ι child i))).trans_le
        (lots_mean_le ag G ε σ (child i) (h.ambiguity _) (r i))
  | .chance ι p child, h, r => by
    refine (histMean_lot σ (gammaT ag G ε) h r).trans_le (add_nonpos (sub_nonpos.2 ?_) ?_)
    · refine Responsibility.le_pmin fun σ => Responsibility.le_pmin fun τ =>
        Responsibility.le_rmin fun r => ?_
      exact List.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (Responsibility.gammaT_le_like ag G ε σ τ _ _) (h.chance.1 i)
    · refine (List.sum_le_sum (g := fun _ => (0 : K)) fun i _ => mul_nonpos_of_nonneg_of_nonpos
        (h.chance.1 i) (lots_mean_le ag G ε σ (child i) (h.chance.2.2 i) (r i))).trans ?_
      simp

/-- **Every lot shows in what is decided after it**: no information set stands after two different
results of the same lot.

* `K`, `S`, `O`: the scalars, the information sets with their actions, the ends (implicit)
* the tree

The result is a proposition. -/
def SeenLots {K : Type} : GTree S O K → Prop
  | .outcome _ => True
  | .decision _ child => ∀ a, SeenLots (child a)
  | .ambiguity _ child => ∀ i, SeenLots (child i)
  | .chance _ _ child =>
      (∀ i j z, Occ z (child i) → Occ z (child j) → i = j) ∧ ∀ i, SeenLots (child i)

/-- **If every lot shows in what is decided after it, what the lots add has the mean 0**, whatever
the players do and however ambiguity is settled.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`, `G`, `ε`: as in `lotSum`
* `σ`: an action for each information set
* `t`: the tree, with the proof of its laws and that its lots are seen, and the resolution of its
  ambiguity
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is the equation. -/
theorem lots_mean_eq (ag : OwnerMap S I) (G : Responsibility.Group I) (ε : Event O)
    [DecidablePred ε] (σ : Responsibility.Profile S) : ∀ (t : GTree S O K), t.WF → SeenLots t →
    ∀ r : Res t, histMean σ t r (lotSum ag G ε) = 0
  | .outcome _, _, _, _ => by simp [histMean, lotSum, stepSum, Path.prefixes]
  | .decision y child, h, hs, r =>
    (congrArg (histMean σ (child (σ y)) (r (σ y))) (funext
      ((lots_cons (gammaT ag G ε)).1 y child (σ y)))).trans
        (lots_mean_eq ag G ε σ (child (σ y)) (h.decision _) (hs _) (r (σ y)))
  | .ambiguity ι child, h, hs, (i, r) =>
    (congrArg (histMean σ (child i) (r i)) (funext
      ((lots_cons (gammaT ag G ε)).2.1 ι child i))).trans
        (lots_mean_eq ag G ε σ (child i) (h.ambiguity _) (hs _) (r i))
  | .chance ι p child, h, hs, r => by
    refine (histMean_lot σ (gammaT ag G ε) h r).trans ?_
    rw [Responsibility.gammaT_chance_eq ag G ε h.chance.1 hs.1, sub_self, zero_add]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact mul_eq_zero_of_right _ (lots_mean_eq ag G ε σ (child i) (h.chance.2.2 i) (hs.2 i) (r i))

/-- **On average all players together bear just the chance of the event that they could have
avoided**, if every lot shows in what is decided after it and nothing is ambiguous.

* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars are an ordered field
* `K`, `S`, `O`, `I`: the scalars, the information sets with their actions, the ends, the players
  (implicit)
* `ag`, `ε`: who decides in each information set, and the event
* `σ`: an action for each information set
* `t`, `h`, `hs`, `hd`: the tree (implicit), with its laws, seen lots and no ambiguity
* `r`: the resolution of the ambiguity (there is none)
* `[DecidableEq I]`: players can be compared
* `[DecidablePred ε]`: it can be decided whether the event has happened

The result is the equation. -/
theorem shares_mean (ag : OwnerMap S I) (ε : Event O) [DecidablePred ε]
    (σ : Responsibility.Profile S) {t : GTree S O K} (h : t.WF) (hs : SeenLots t) (hd : NoDoubt t)
    (r : Res t) : histMean σ t r (Rb_lbods ag (allAgents ag S) ε t) =
      like ag (allAgents ag S) ε σ σ t r - gammaT ag (allAgents ag S) ε t := by
  have h1 := lots_mean_eq ag (allAgents ag S) ε σ t h hs r
  have h2 := histMean_add σ t r (Rb_lbods ag (allAgents ag S) ε t)
    (lotSum ag (allAgents ag S) ε)
  have h3 := histMean_add σ t r (fun q => gammaT ag (allAgents ag S) ε q.subtree)
    (fun _ => -gammaT ag (allAgents ag S) ε t)
  rw [histMean_event, histMean_const σ _ _ h] at h3
  rw [h1, add_zero] at h2
  rw [← h2, sub_eq_add_neg, ← h3]
  refine congrArg _ (funext fun q => ?_)
  have h4 := stepSum_three (gammaT ag (allAgents ag S) ε) q
  rw [stepSum_doubt _ hd, add_zero] at h4
  rw [all_eq_stepSum, lotSum, h4, sub_eq_add_neg]

end Tree

/-! ### Examples -/

/-- One information set with two actions.

The result is the signature. -/
@[reducible] def guessSig : Sig where
  Y := Unit
  ys := [()]
  mem_ys _ := List.mem_singleton.2 rfl
  act _ := .fin 1

/-- One person decides.

The result is the map from the information sets to the players. -/
def guessOwner : OwnerMap guessSig Unit := fun _ => ()

/-- **A hidden coin**: it falls on 0 or 1, each with chance 1/2; then a person guesses without
having seen it. The end says whether the guess was wrong.

The result is the tree. -/
def hiddenCoin : GTree guessSig Bool ℚ :=
  .chance (.fin 1) (fun _ => 1 / 2) fun i =>
    .decision () fun a => .outcome (decide ((a : Fin 2) ≠ i))

/-- **An avoidable risk**: action 0 is safe; action 1 leads to the event with chance 1/2. The end
says whether the event has come.

The result is the tree. -/
def riskyTree : GTree guessSig Bool ℚ := .decision () fun a => match (a : Fin 2) with
  | 0 => .outcome false
  | 1 => .chance (.fin 1) (fun _ => 1 / 2) fun i => .outcome (decide ((i : Fin 2) = 0))

/-- **A claim that is false**: on every tree, what the lots add has the mean 0, whatever the players
do and however ambiguity is settled.

The result is a proposition; it is refuted by `not_LotsFair`. -/
def LotsFair : Prop := ∀ (S : Sig) (O I : Type) [DecidableEq I] (ag : OwnerMap S I)
  (G : Responsibility.Group I) (ε : Event O) [DecidablePred ε] (σ : Responsibility.Profile S)
  (t : GTree S O ℚ), t.WF → ∀ r : Res t, histMean σ t r (lotSum ag G ε) = 0

/-- **The hidden coin in numbers**: the tree obeys its laws; all players can avoid a wrong guess
with chance 1/2 only; what the lot adds has the mean −1/2; and for the wrong guess 1 after the coin
fell on 0 the person bears 1.

The result is the conjunction. -/
theorem hidden_coin : hiddenCoin.WF ∧
    gammaT guessOwner ∅ (fun o : Bool => o = true) hiddenCoin = 1 / 2 ∧
    histMean (fun _ => (0 : Fin 2)) hiddenCoin (Res.default hiddenCoin)
      (lotSum guessOwner ∅ fun o : Bool => o = true) = -1 / 2 ∧
    Rb_lbods guessOwner (allAgents guessOwner guessSig) (fun o : Bool => o = true) hiddenCoin
      (.cons (.chn (0 : Fin 2)) (.cons (.dec (1 : Fin 2)) .here)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **What the lots add need not have the mean 0**: the hidden coin.

The result is the negation. -/
theorem not_LotsFair : ¬ LotsFair := fun h => by
  have h1 := h guessSig Bool Unit guessOwner ∅ (fun o => o = true) (fun _ => (0 : Fin 2))
    hiddenCoin hidden_coin.1 (Res.default hiddenCoin)
  rw [hidden_coin.2.2.1] at h1
  norm_num at h1

/-- **An avoidable risk in numbers**: the event could have been avoided for sure. Whoever takes the
risk bears 1/2, whether the event comes (the lot has added 1/2, which is what is missing to 1) or
not (the lot has added −1/2).

The result is the conjunction. -/
theorem risky_shares : riskyTree.WF ∧
    gammaT guessOwner ∅ (fun o : Bool => o = true) riskyTree = 0 ∧
    Rb_lbods guessOwner (allAgents guessOwner guessSig) (fun o : Bool => o = true) riskyTree
      (.cons (.dec (1 : Fin 2)) (.cons (.chn (0 : Fin 2)) .here)) = 1 / 2 ∧
    lotSum guessOwner ∅ (fun o : Bool => o = true) (t := riskyTree)
      (.cons (.dec (1 : Fin 2)) (.cons (.chn (0 : Fin 2)) .here)) = 1 / 2 ∧
    Rb_lbods guessOwner (allAgents guessOwner guessSig) (fun o : Bool => o = true) riskyTree
      (.cons (.dec (1 : Fin 2)) (.cons (.chn (1 : Fin 2)) .here)) = 1 / 2 ∧
    lotSum guessOwner ∅ (fun o : Bool => o = true) (t := riskyTree)
      (.cons (.dec (1 : Fin 2)) (.cons (.chn (1 : Fin 2)) .here)) = -1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end SafeAgents.Resp
