import Trial.Mind.Belief
import SafeAgents.Bridges.Mathlib
import Trial.Models.Discount

/-!
# Trial: utility goals, the label, the prior and the values of an assistance game (plan task 2.4)

The specification is `notes/assistance-games.md`, Sections 1, 3 and 6.2, with the answers of
ruling 86 (Section 10 there).  Nothing here changes the core or another trial file.  The names are
in the namespace `SafeAgents.CIRL`, the name of the planned strand library.

* **Utility goals** (Section 1.2).  `UtilMeaning` (reward at the landing, stopping factor, final
  value, the human's own discount as a weight on laws of waits), `UtilFamily`,
  `UtilFamily.ofMeanings`, `UtilMeaning.ofReach`, `UtilMeaning.pull`, `UtilFamily.pull`.
* **The human's own discount** (Section 3.2; ruling 86 (a)): any weight on laws; exponential is a
  named property, `ExpAt` and `LaplaceAt`, asked by `utilWeight_unitWeight` and
  `utilWeight_unitWeight_laplace` only.
* **The prior** (Section 1.3).  `Assist` with `Assist.WF`, `Assist.closed`.
* **The values** (Section 3).  `utilValue` with `utilValue_eq` and `utilValue_ofReach` (a reach
  goal is GAC, by `rfl`); `histSum` and `utilValue_eq_pathLaw` (statement, task 5.2);
  `Assist.value`, `meanValue` (the value from a state under a belief).
* **The label** (Section 1.1).  `withLabel`, `withLabel_hypFixed`, `withLabel_wf`, `byLabel`,
  `labelValue`, `labelValue_withLabel`, `value_atPrior`.
* **For the kernel.**  `linValue_eq_table`, `linValue_eq_tableReach`, `linValue_eq_tableT`: a
  linear metric is its table on a list that passes `closedB`, for instance the reachable states,
  also on the trie with a key (`tableValueT`).

Deviation from Section 6.2: `UtilMeaning.ofReach` takes the form, since a hit reads the waypoint
flag of the move (`EventGameForm.hit`).
-/

namespace SafeAgents
namespace CIRL

open EventGameForm

variable {S : GameSig} {X K D Γ : Type}

/-! ### Section 1.2: utility goals and their meaning -/

/-- **the meaning of a utility goal in a model**: the arguments of a linear metric and the
human's own discount (ruling 21: the discount sits inside the goal) -/
structure UtilMeaning (S : GameSig) (X K D : Type) where
  /-- received at the landing of the move -/
  reward : Move S X → K
  /-- 1 continues the sum; 0 ends it -/
  factor : Move S X → K
  /-- the value at a terminal state -/
  final : X → K
  /-- the human's own discount: a weight for every law of a wait -/
  disc : D → K

/-- **utility goals**: a goal family whose meanings are utility meanings; no volume, no prior -/
abbrev UtilFamily (S : GameSig) (X K D Γ : Type) : Type := GoalFamily Γ Γ (UtilMeaning S X K D)

/-- the utility family of a list of meanings: every label aims at itself -/
def UtilFamily.ofMeanings (carrier : Γ → Prop) (meaning : Γ → UtilMeaning S X K D) :
    UtilFamily S X K D Γ := ⟨carrier, meaning, fun θ => [θ]⟩

/-- **a reach goal as a utility**: reward 1 and factor 0 at a hit, reward 0 and factor 1
elsewhere, the continuation value `cont` at terminal states (a hit reads the form's waypoint
flag, so the form is an argument) -/
def UtilMeaning.ofReach [Zero K] [One K] (G : EventGameForm S X K D) (g : X → Bool) (δ : D → K)
    (cont : X → K) : UtilMeaning S X K D where
  reward m := if G.hit g m then 1 else 0
  factor m := if G.hit g m then 0 else 1
  final := cont
  disc := δ

/-- a meaning pulled back to a form with a component, along `Move.forget` -/
def UtilMeaning.pull {Mem : Type} (u : UtilMeaning S X K D) : UtilMeaning S (X × Mem) K D where
  reward m := u.reward m.forget
  factor m := u.factor m.forget
  final z := u.final z.1
  disc := u.disc

/-- the family of the pulled meanings -/
def UtilFamily.pull {Mem : Type} (𝒰 : UtilFamily S X K D Γ) : UtilFamily S (X × Mem) K D Γ :=
  ⟨𝒰.carrier, fun θ => (𝒰.meaning θ).pull, 𝒰.aims⟩

/-! ### Section 3.2: exponential discounting, a named property (ruling 86 (a)) -/

/-- the human's own discount is exponential at the rate `ω`, on the finite family -/
def ExpAt [Field K] (u : UtilMeaning S X K (WaitLaw K)) (ω : K) (χ : K → K) : Prop :=
  u.disc = WaitLaw.discount ω χ

/-- the human's own discount is exponential at the rate `ω`, on Mathlib's laws on `[0, ∞)` -/
def LaplaceAt (u : UtilMeaning S X ℝ (MeasureTheory.ProbabilityMeasure NNReal)) (ω : ℝ) : Prop :=
  u.disc = laplaceWeight ω

/-! ### Section 1.3: the prior -/

/-- **the data of an assistance game**: the principal, and the prior over its labels -/
structure Assist (S : GameSig) (K Γ : Type) where
  /-- the human whose label is unknown -/
  principal : S.M
  /-- the AI player's prior over the labels -/
  prior : FinDist K Γ

/-- the laws of an assistance game for a record: the prior is a probability that charges only
goals of the principal's family, and the principal is a believed player -/
structure Assist.WF [Semiring K] [PartialOrder K] (A : Assist S K Γ)
    (H : HumanModel S (UtilFamily S X K D Γ) Γ X K) : Prop where
  prior_prob : A.prior.IsProb
  prior_carrier : ∀ θ, A.prior.Charges θ → (H.goals A.principal).carrier θ
  principal_believed : H.believed A.principal = true

/-- **the standard behaviour given a label**: the model closed with the AI player's profile and
the record's believed behaviour while the principal has the utility `θ` -/
def Assist.closed (A : Assist S K Γ) (H : HumanModel S (UtilFamily S X K D Γ) Γ X K)
    (G : EventGameForm S X K D) (π : Profile S K) (θ : Γ) : StatePolicy S X K :=
  H.aimed G π A.principal θ

/-! ### Section 3.1: the value of a meaning -/

/-- **the value of a meaning** under the state policy `σ`: the linear metric with the weight of
every move given by the human's own discount, the reward as contribution, the stopping factor,
and the final value at terminal states -/
noncomputable def utilValue [Semiring K] (G : EventGameForm S X K D) (u : UtilMeaning S X K D)
    (σ : StatePolicy S X K) : X → K :=
  G.linValue (G.weight u.disc) σ u.reward u.factor u.final

/-- **the defining equation**: the final value at a terminal state, plus the mean over the move
law, every move weighted by the discount of its wait, of the reward plus the factor times the
value at the landing state -/
theorem utilValue_eq [Semiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (u : UtilMeaning S X K D) (σ : StatePolicy S X K) (hσ : σ.OnMenu G) (x : X) :
    utilValue G u σ x = (if G.isTerminal x then u.final x else 0)
      + (G.moveLawAt (G.weight u.disc) σ x).expect fun m =>
          u.reward m + u.factor m * utilValue G u σ m.dst :=
  G.linValue_eq hG _ σ hσ _ _ _ x

/-- **a reach goal is the special case**: its value is GAC below the start state -/
theorem utilValue_ofReach [Semiring K] (G : EventGameForm S X K D) (g : X → Bool) (δ : D → K)
    (cont : X → K) (σ : StatePolicy S X K) :
    utilValue G (UtilMeaning.ofReach G g δ cont) σ = G.gacBelow (G.weight δ) σ g cont :=
  rfl

/-! ### Section 3.2: the weights of a meaning are unit weights where the discount is
exponential -/

/-- a product of numbers in `[0, 1]` is at most 1 -/
theorem prod_le_one_of [CommSemiring K] [PartialOrder K] [IsOrderedRing K] :
    ∀ l : List K, (∀ x ∈ l, 0 ≤ x) → (∀ x ∈ l, x ≤ 1) → l.prod ≤ 1
  | [], _, _ => le_refl _
  | a :: l, h0, h1 => by
    rw [List.prod_cons]
    calc a * l.prod ≤ 1 * 1 :=
          mul_le_mul (h1 a List.mem_cons_self)
            (prod_le_one_of l (fun x hx => h0 x (List.mem_cons_of_mem a hx))
              (fun x hx => h1 x (List.mem_cons_of_mem a hx)))
            (List.prod_nonneg fun x hx => h0 x (List.mem_cons_of_mem a hx)) zero_le_one
      _ = 1 := one_mul 1

/-- the multiplicative weight of a probability whose charged pieces have weights in `[0, 1]` is
at most 1 -/
theorem weightOf_le_one [CommSemiring K] [PartialOrder K] [IsOrderedRing K]
    {w : WaitPiece K → K} {l : WaitLaw K} (hl : l.IsProb)
    (h0 : ∀ ps, l.Charges ps → ∀ p ∈ ps, 0 ≤ w p)
    (h1 : ∀ ps, l.Charges ps → ∀ p ∈ ps, w p ≤ 1) : WaitLaw.weightOf w l ≤ 1 := by
  unfold WaitLaw.weightOf FinDist.expect
  rw [← hl.2]
  unfold FinDist.mass
  refine List.sum_le_sum fun q hq => ?_
  simp only [smul_eq_mul]
  by_cases hw : q.2 = 0
  · simp [hw]
  · have hc : l.Charges q.1 := ⟨q.2, hq, hw⟩
    calc q.2 * (q.1.map w).prod ≤ q.2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (hl.1 q hq)
          refine prod_le_one_of _ (fun x hx => ?_) (fun x hx => ?_)
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
            exact h0 _ hc p hp
          · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
            exact h1 _ hc p hp
      _ = q.2 := mul_one _

/-- **the weights of a meaning are unit weights** where its discount is exponential at a rate
`ω ≥ 0` with factors in `[0, 1]`, on a well-formed form whose charged pieces have weights at
most 1 (fixed durations and clocks have, `WaitPiece.discount_fixed_le_one` and
`WaitPiece.discount_clock_le_one`; a cut clock under the link of
`WaitPiece.discount_cut_le_one_iff`) -/
theorem utilWeight_unitWeight [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {G : EventGameForm S X K} (hG : G.WF) {u : UtilMeaning S X K (WaitLaw K)} {ω : K}
    {χ : K → K} (hu : ExpAt u ω χ) (hω : 0 ≤ ω) (hχ0 : ∀ d, 0 ≤ d → 0 ≤ χ d)
    (hχ1 : ∀ d, 0 ≤ d → χ d ≤ 1)
    (hp : ∀ m, G.IsMove m → ∀ ps, (G.hold m).Charges ps → ∀ p ∈ ps, p.discount ω χ ≤ 1) :
    G.UnitWeight (G.weight u.disc) := by
  intro m hm
  have hl : (G.hold m).WF := hG.hold_wf m hm
  show 0 ≤ u.disc (G.hold m) ∧ u.disc (G.hold m) ≤ 1
  rw [show u.disc = WaitLaw.discount ω χ from hu]
  refine ⟨WaitLaw.discount_nonneg hω hχ0 hχ1 hl, weightOf_le_one hl.1 ?_ (hp m hm)⟩
  exact fun ps hps p hpp => WaitPiece.discount_nonneg hω hχ0 hχ1 (hl.2 ps hps p hpp)

/-- the same on Mathlib's laws, where the discount is the Laplace weight at a rate `ω ≥ 0` -/
theorem utilWeight_unitWeight_laplace
    {G : EventGameForm S X ℝ (MeasureTheory.ProbabilityMeasure NNReal)}
    {u : UtilMeaning S X ℝ (MeasureTheory.ProbabilityMeasure NNReal)} {ω : ℝ} (hu : LaplaceAt u ω)
    (hω : 0 ≤ ω) : G.UnitWeight (G.weight u.disc) := by
  rw [show u.disc = laplaceWeight ω from hu]
  exact G.laplaceWeight_unitWeight hω

/-! ### Section 3.2: the value as an expected discounted sum -/

/-- the discounted sum of the meaning along a history from `x`: every reward weighted by the
weights and factors of the moves up to it, and the final value at the end if it is terminal -/
def histSum [Semiring K] (G : EventGameForm S X K D) (u : UtilMeaning S X K D) :
    X → List (Move S X) → K
  | x, [] => if G.isTerminal x then u.final x else 0
  | _, m :: h => G.weight u.disc m * (u.reward m + u.factor m * histSum G u m.dst h)

/-- statement (task 5.2): the value of a meaning is the mean of its discounted sum under the path
law (step (2) of Section 3.2; step (1), the waits given the moves, is task 2.11's) -/
theorem utilValue_eq_pathLaw [Semiring K] [PartialOrder K] [IsOrderedRing K] [WaitWF D]
    (G : EventGameForm S X K D) (hG : G.WF) (u : UtilMeaning S X K D) (σ : StatePolicy S X K)
    (hσ : σ.IsPolicyAtDraws G) (x : X) :
    utilValue G u σ x = (G.pathLawFrom σ x).expect (histSum G u x) := by
  sorry

/-! ### Section 3.3: the value of an assistance game -/

/-- **the value from the state `z` under the belief `b`**: the mean over `b` of the value of
each label's meaning under the state policy of that label -/
noncomputable def meanValue [Semiring K] (𝒰 : UtilFamily S X K D Γ) (G : EventGameForm S X K D)
    (σ : Γ → StatePolicy S X K) (b : FinDist K Γ) (z : X) : K :=
  b.expect fun θ => utilValue G (𝒰.meaning θ) (σ θ) z

/-- **the value of an assistance game**: the mean over the prior of the value of each label's
meaning, under the state policy of that label -/
noncomputable def Assist.value [Semiring K] (A : Assist S K Γ) (𝒰 : UtilFamily S X K D Γ)
    (G : EventGameForm S X K D) (σ : Γ → StatePolicy S X K) (x₀ : X) : K :=
  A.prior.expect fun θ => utilValue G (𝒰.meaning θ) (σ θ) x₀

theorem Assist.value_eq_meanValue [Semiring K] (A : Assist S K Γ) (𝒰 : UtilFamily S X K D Γ)
    (G : EventGameForm S X K D) (σ : Γ → StatePolicy S X K) (x₀ : X) :
    A.value 𝒰 G σ x₀ = meanValue 𝒰 G σ A.prior x₀ := rfl

/-! ### Section 1.1: the label as a state component -/

/-- **the label as a component** that no move changes and no information map shows -/
def withLabel (G : EventGameForm S X K D) (Γ : Type) : EventGameForm S (X × Γ) K D :=
  G.augment (fun θ _ _ _ => θ) (fun θ _ _ _ _ => θ)

/-- no move changes the label -/
theorem withLabel_hypFixed [Zero K] (G : EventGameForm S X K D) :
    Mind.HypFixed (withLabel G Γ) Prod.snd := by
  intro m hm
  obtain ⟨-, h1, h2⟩ := (G.augment_isMove _ _ m).1 hm
  exact ⟨h2.trans h1, h1⟩

theorem withLabel_wf [Semiring K] [PartialOrder K] [WaitWF D] (G : EventGameForm S X K D)
    (hG : G.WF) : (withLabel G Γ).WF :=
  Mind.augment_wf G _ _ hG

/-- **the policy of the label of the state** -/
def byLabel (σ : Γ → StatePolicy S X K) : StatePolicy S (X × Γ) K := fun e z => σ z.2 e z.1

theorem byLabel_onMenu [Zero K] (G : EventGameForm S X K D) {σ : Γ → StatePolicy S X K}
    (hσ : ∀ θ, (σ θ).OnMenu G) : (byLabel σ).OnMenu (withLabel G Γ) :=
  fun e z a ha => hσ z.2 e z.1 a ha

/-- **the value with the label in the state**: the meaning of the label at the source of each
move gives its weight, reward and factor, the label of a terminal state its final value -/
noncomputable def labelValue [Semiring K] (G : EventGameForm S X K D)
    (𝒰 : UtilFamily S X K D Γ) (labelOf : X → Γ) (σ : StatePolicy S X K) : X → K :=
  G.linValue (fun m => (𝒰.meaning (labelOf m.src)).disc (G.hold m)) σ
    (fun m => (𝒰.meaning (labelOf m.src)).reward m) (fun m => (𝒰.meaning (labelOf m.src)).factor m)
    (fun x => (𝒰.meaning (labelOf x)).final x)

/-- **the two forms of the model have the same value**: on `withLabel`, under the policy of the
label, the value at `(x, θ)` is the value of `θ`'s meaning under `σ θ` at `x` -/
theorem labelValue_withLabel [CommSemiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (𝒰 : UtilFamily S X K D Γ) (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G) (x : X)
    (θ : Γ) :
    labelValue (withLabel G Γ) 𝒰.pull Prod.snd (byLabel σ) (x, θ)
      = utilValue G (𝒰.meaning θ) (σ θ) x := by
  set T' := Staged.linear (withLabel G Γ) (byLabel σ)
    (fun m => (𝒰.pull.meaning m.src.2).disc ((withLabel G Γ).hold m) •
      (𝒰.pull.meaning m.src.2).reward m)
    (fun m => (𝒰.pull.meaning m.src.2).disc ((withLabel G Γ).hold m) *
      (𝒰.pull.meaning m.src.2).factor m)
    (fun z => (𝒰.pull.meaning z.2).final z) with hT'
  let T : Γ → Staged G K K K := fun θ => Staged.linear G (σ θ)
    (fun m => G.weight (𝒰.meaning θ).disc m • (𝒰.meaning θ).reward m)
    (fun m => G.weight (𝒰.meaning θ).disc m * (𝒰.meaning θ).factor m) (𝒰.meaning θ).final
  have hl' : T'.Local := Staged.linear_local _ _ (byLabel_onMenu G hσ) _ _ _
  have hl : ∀ θ, (T θ).Local := fun θ => Staged.linear_local _ _ (hσ θ) _ _ _
  have hv : (fun z : X × Γ => (T z.2).value 0 z.1) = T'.value 0 := by
    refine Staged.value_unique (G.augment_rankLaw _ _ hG) hl' 0 _ fun z => ?_
    obtain ⟨x, θ⟩ := z
    rw [Staged.value_eq hG (hl θ) 0 x]
    simp only [T, T', Staged.step, Staged.linear, withLabel, augment_isTerminal]
    simp only [EventGameForm.augment, FinDist.expect_map, byLabel, UtilFamily.pull,
      UtilMeaning.pull, Move.forget, EventGameForm.weight]
  have h1 : labelValue (withLabel G Γ) 𝒰.pull Prod.snd (byLabel σ) = T'.value 0 :=
    (Staged.linear_value _ _ _ _ _ _).symm
  have h2 : utilValue G (𝒰.meaning θ) (σ θ) = (T θ).value 0 :=
    (Staged.linear_value _ _ _ _ _ _).symm
  rw [h1, h2, ← hv]

/-- **the value at the prior** (the analyst's law of the label equal to the AI player's prior):
the mean of the label route over the prior is the value of the assistance game -/
theorem value_atPrior [CommSemiring K] (G : EventGameForm S X K D) (hG : G.RankLaw)
    (𝒰 : UtilFamily S X K D Γ) (σ : Γ → StatePolicy S X K) (hσ : ∀ θ, (σ θ).OnMenu G)
    (A : Assist S K Γ) (x₀ : X) :
    atBelief (A.prior.map fun θ => (x₀, θ)) (labelValue (withLabel G Γ) 𝒰.pull Prod.snd (byLabel σ))
      = A.value 𝒰 G σ x₀ := by
  unfold atBelief Assist.value
  rw [FinDist.expect_map]
  congr 1
  funext θ
  exact labelValue_withLabel G hG 𝒰 σ hσ x₀ θ

/-! ### For the kernel: a linear metric is its table -/

/-- a linear metric is the table of its staged recursion on a list that passes `closedB` -/
theorem linValue_eq_table [CommSemiring K] [DecidableEq K] [DecidableEq X]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (cm κ : Move S X → K) (cont : X → K) (xs : List X) (h : G.closedB xs = true) (x : X)
    (hx : x ∈ xs) :
    G.linValue w σ cm κ cont x
      = tableValue (Staged.linear G σ (fun m => w m • cm m) (fun m => w m * κ m) cont).step 0
          xs x := by
  rw [← Staged.linear_value]
  exact (Staged.table_eq (Staged.linear_local _ _ hσ _ _ _) 0 xs h x hx).symm

/-- the same on the reachable states, at the start state -/
theorem linValue_eq_tableReach [CommSemiring K] [DecidableEq K] [DecidableEq X]
    (G : EventGameForm S X K D) (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (cm κ : Move S X → K) (cont : X → K) (x₀ : X) :
    G.linValue w σ cm κ cont x₀
      = tableValue (Staged.linear G σ (fun m => w m • cm m) (fun m => w m * κ m) cont).step 0
          (G.reachableStates x₀) x₀ :=
  linValue_eq_table G w σ hσ cm κ cont _ (closedB_reachableStates hG x₀) x₀
    ((mem_reachableStates hG x₀ x₀).2 Relation.ReflTransGen.refl)

/-- the same with the table on a trie and the reachable states listed with a key -/
theorem linValue_eq_tableT [CommSemiring K] [DecidableEq K] [DecidableEq X]
    (G : EventGameForm S X K D) (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (cm κ : Move S X → K) (cont : X → K) (key : X → ℕ) (d : ℕ) (x₀ : X) :
    G.linValue w σ cm κ cont x₀
      = tableValueT (Staged.linear G σ (fun m => w m • cm m) (fun m => w m * κ m) cont).step 0
          key d (G.reachableStates x₀ key d) x₀ := by
  rw [tableValueT_eq]
  exact linValue_eq_table G w σ hσ cm κ cont _ (closedB_reachableStates hG x₀) x₀
    ((mem_reachableStates hG x₀ x₀).2 Relation.ReflTransGen.refl)

end CIRL
end SafeAgents
