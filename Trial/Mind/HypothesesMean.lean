import SafeAgents.Mind.Belief
import SafeAgents.Power.IPPointwiseGen

/-!
# Power if the model is uncertain: hypothesis known to the humans, or hidden from them

An AI player is uncertain about a hypothesis ϑ, a component of the state of its model `G`.  Two
quantities, one metric:

* **the humans' ϑ known or knowable, the credence outside** (`powerUnderCredence`): the metric is
  computed at every state `(ϑ, x)` of `G`, for each hypothesis separately, and the AI player's
  credence enters only the outer expectation.  *This is what "the power under uncertainty" means
  in this project* (plan task 5.6; a working default, question C18);
* **ϑ hidden from the humans too** (`HiddenStart.form`): a second model, in which a root in front
  draws `(ϑ, x)` by the credence, so ϑ is integrated out before the metric is read, at the root.
  No second metric is needed.

Results, for the first-hit capability `gac` and for `HumanModel.cap` on reach goals:

* (a) `gac_hidden`, `cap_hidden`: for one behaviour, the capability in the second model is the
  mean of the capabilities per hypothesis.  It holds for every state policy; the policies that are
  open to a human who does not know ϑ are those that do not read it;
* (b) `hidden_best_le_mean`: for the best behaviour the second model gives at most the mean of the
  best values per hypothesis (strictly less in `Guess`, `Trial/Mind/HypothesesEx.lean`);
* (c) `count_mean_le`, `hidden_powerCount_le`: after the count (volume times the ζ-th power of the
  capability per volume, ζ a natural number) the second model gives at most the first quantity, by
  convexity, also for behaviour that does not read ϑ.  After the logarithm neither order holds in
  general (`Landing.log_both_ways`).
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Γ A : Type}

/-! ### The two quantities -/

/-- **the power under uncertainty**: the mean, under the AI player's credence over the states
`(ϑ, x)`, of a metric that was computed at each state, so for each hypothesis separately.

Mathematically `∑_x b(x) · Φ(x)`.  This, and not the value in the second model
(`HiddenStart.form`), is what "the power under uncertainty" means.

* `X`, `K`: the states, of which ϑ is a component, and the scalars
* `[Semiring K]`: the sum of the products
* `b`: the credence of the AI player, a weighted list of states
* `Φ`: the metric as a function of the state (a capability, a count, a logarithm of a count)

The result is a scalar. -/
def powerUnderCredence [Semiring K] (b : FinDist K X) (Φ : X → K) : K := b.expect Φ

/-- **the data of a root that hides ϑ**: what the form with a root (`withRoot`) needs in front of
a model whose start state is drawn by the credence.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times

The result is the type of such records. -/
structure HiddenStart (S : GameSig) (X K D : Type) where
  /-- the event type of the root draw (a chance event of the signature) -/
  ev : S.E
  /-- the one action of the owner of `ev` at the root -/
  act : S.A
  /-- the credence by which the start state `(ϑ, x)` is drawn -/
  prior : FinDist K X
  /-- the information state of each mover at the root; it cannot show ϑ -/
  info : S.M → S.B
  /-- the rank of the root -/
  rank : ℕ
  /-- the law of the waiting time of a root move -/
  hold : Move S (Option X) → D
  /-- the waypoint flag of the root draw -/
  wp : Bool

/-- **the second model, in which ϑ is hidden from the humans too**: the root in front of `G`.
Its value at the root `none` is read before anyone has learnt anything about ϑ.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[One K]`: the weight 1 of the root draw
* `ρ`: the data of the root
* `G`: the model, with ϑ in its states

The result is a form on `Option X`. -/
def HiddenStart.form [One K] (ρ : HiddenStart S X K D) (G : EventGameForm S X K D) :
    EventGameForm S (Option X) K D :=
  withRoot G ρ.ev (fun _ => ρ.prior) ρ.info ρ.rank ρ.hold ρ.wp

/-- **the root adds nothing but the draw**: the hypotheses under which the second model is
compared with the first.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`: the weights
* `ρ`: the data of the root
* `G`: the model
* `w`: the weight of every move of the second model (the discounting)
* `σ`: the state policy on the second model

The result is a proposition, the conjunction of the fields. -/
structure HiddenStart.Fits [Semiring K] (ρ : HiddenStart S X K D) (G : EventGameForm S X K D)
    (w : Move S (Option X) → K) (σ : StatePolicy S (Option X) K) : Prop where
  /-- every move of `G` lowers the rank -/
  rankLaw : G.RankLaw
  /-- the start states that the credence charges have ranks below the root -/
  below : ∀ x, ρ.prior.Charges x → G.rank x < ρ.rank
  /-- the policy charges menu actions only -/
  onMenu : σ.OnMenu (ρ.form G)
  /-- the owner of the root draw plays its one action -/
  root : σ ρ.ev none = FinDist.pure ρ.act
  /-- the root move is not discounted -/
  weight : ∀ x, w (rootMove ρ.ev ρ.act x) = 1

/-! ### (a) One behaviour: the mean of the capabilities -/

section Mean

variable [Semiring K] {ρ : HiddenStart S X K D} {G : EventGameForm S X K D}
  {w : Move S (Option X) → K} {σ : StatePolicy S (Option X) K}

/-- the second model obeys the rank law.

* `S`, `X`, `K`, `D`, `[Semiring K]`: as for `HiddenStart.Fits`
* `ρ`, `G`, `w`, `σ`: the root, the model, the weight and the policy (implicit)
* `h`: the root fits

The result is the rank law of `ρ.form G`. -/
theorem HiddenStart.Fits.form_rankLaw (h : ρ.Fits G w σ) : (ρ.form G).RankLaw := by
  intro m hm
  rcases withRoot_isMove G ρ.ev (fun _ => ρ.prior) ρ.info ρ.rank ρ.hold ρ.wp hm with
    ⟨x, h1, -, h2⟩ | ⟨m', rfl, hm'⟩
  · rw [h1]
    exact h.below x h2
  · exact h.rankLaw m' hm'

/-- a linear metric after the root is the linear metric of `G`.

* `S`, `X`, `K`, `D`, `[Semiring K]`, `ρ`, `G`, `w`, `σ`: as for `HiddenStart.Fits`
* `h`: the root fits
* `cm`: the contribution of each move of the second model
* `κ`: the continuation factor of each move
* `cont`: the continuation value at terminal states
* `x`: a state of `G`

The result is the equation of the two values, at `some x` and at `x`. -/
theorem linValue_hidden_some (h : ρ.Fits G w σ) (cm κ : Move S (Option X) → K)
    (cont : Option X → K) (x : X) :
    (ρ.form G).linValue w σ cm κ cont (some x)
      = G.linValue (fun m => w (liftMove m)) (fun e y => σ e (some y)) (fun m => cm (liftMove m))
          (fun m => κ (liftMove m)) (fun x => cont (some x)) x := by
  have hσ' : StatePolicy.OnMenu (fun e y => σ e (some y)) G := fun e y a ha =>
    h.onMenu e (some y) a ha
  suffices H : ∀ n x, G.rank x < n → (ρ.form G).linValue w σ cm κ cont (some x)
      = G.linValue (fun m => w (liftMove m)) (fun e y => σ e (some y))
          (fun m => cm (liftMove m)) (fun m => κ (liftMove m)) (fun x => cont (some x)) x from
    H _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx; omega
  | succ n ih =>
    intro x hx
    rw [linValue_eq _ h.form_rankLaw w σ h.onMenu, linValue_eq _ h.rankLaw _ _ hσ', moveLawAt,
      moveLawAt, FinDist.expect_reweight, FinDist.expect_reweight]
    have h1 : (ρ.form G).moveLaw σ (some x)
        = (G.moveLaw (fun e y => σ e (some y)) x).map liftMove :=
      withRoot_moveLaw_some σ (fun e y => σ e (some y)) (fun _ _ => rfl) x
    have h2 : (ρ.form G).isTerminal (some x) = G.isTerminal x := withRoot_isTerminal_some x
    rw [h1, h2, FinDist.expect_map]
    congr 1
    refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
    have hm := G.moveLaw_charges hσ' ⟨p.2, hp, hp0⟩
    have hlt := h.rankLaw _ hm.2.1
    rw [hm.1] at hlt
    have h3 := ih p.1.dst (by omega)
    show w (liftMove p.1) • (cm (liftMove p.1) + κ (liftMove p.1) •
      (ρ.form G).linValue w σ cm κ cont (some p.1.dst)) = _
    rw [h3]

/-- **(a) for one behaviour the capability with hidden ϑ is the mean of the capabilities per
hypothesis**: at the root of the second model the first-hit capability is the power under
uncertainty of the first-hit capability of `G`.

It holds for every state policy `σ`.  A human who does not know ϑ can follow only policies that do
not read it; for those both sides describe the same person.

* `S`, `X`, `K`, `D`, `[Semiring K]`, `ρ`, `G`, `w`, `σ`: as for `HiddenStart.Fits`
* `h`: the root fits
* `g`: the reach goal on the second model
* `hg`: the root is not in the goal
* `hw`: the root draw is a waypoint, or no start state is in the goal (a sub-move cannot count the
  start state as a hit)
* `cont`: the continuation value at terminal states

The result is the equation `gac (root) = ∑_x b(x) · gac(x)`. -/
theorem gac_hidden (h : ρ.Fits G w σ) (g : Option X → Bool) (hg : g none = false)
    (hw : ρ.wp = true ∨ ∀ x, ρ.prior.Charges x → g (some x) = false) (cont : Option X → K) :
    (ρ.form G).gac w σ g cont none
      = powerUnderCredence ρ.prior fun x => G.gac (fun m => w (liftMove m))
          (fun e y => σ e (some y)) (fun x => g (some x)) (fun x => cont (some x)) x := by
  have h1 : (ρ.form G).moveLaw σ none = ρ.prior.map (rootMove ρ.ev ρ.act) :=
    withRoot_moveLaw_none σ ρ.act h.root
  have h2 : (ρ.form G).isTerminal none = false := rfl
  unfold gac gacBelow powerUnderCredence
  rw [hg, ite_eq_right (by decide), linValue_eq _ h.form_rankLaw w σ h.onMenu, h2,
    ite_eq_right (by decide), zero_add, moveLawAt, FinDist.expect_reweight, h1, FinDist.expect_map]
  refine FinDist.expect_congr _ _ _ fun p hp hp0 => ?_
  have hc : ρ.prior.Charges p.1 := ⟨p.2, hp, hp0⟩
  have hhit : (ρ.form G).hit g (rootMove ρ.ev ρ.act p.1) = g (some p.1) := by
    show (ρ.wp && g (some p.1)) = _
    rcases hw with hw | hw
    · rw [hw, Bool.true_and]
    · rw [hw p.1 hc, Bool.and_false]
  have h3 := linValue_hidden_some h (fun m => if (ρ.form G).hit g m then (1 : K) else 0)
    (fun m => if (ρ.form G).hit g m then (0 : K) else 1) cont p.1
  show w (rootMove ρ.ev ρ.act p.1) • ((if (ρ.form G).hit g (rootMove ρ.ev ρ.act p.1) then (1 : K)
    else 0) + (if (ρ.form G).hit g (rootMove ρ.ev ρ.act p.1) then (0 : K) else 1) •
      (ρ.form G).linValue w σ _ _ cont (some p.1)) = _
  rw [h.weight, hhit, h3, one_smul]
  by_cases hgx : g (some p.1) = true
  · rw [ite_eq_left hgx, ite_eq_left hgx, zero_smul, add_zero]
    exact (ite_eq_left hgx).symm
  · rw [ite_eq_right hgx, ite_eq_right hgx, zero_add, one_smul]
    exact (ite_eq_right hgx).symm

/-- a goal set read on the states of the second model: the root is in no target and in no cell.

* `Γ`, `A`, `X`, `K`: the goal labels, the aims, the states and the scalars
* `𝒢`: the goal set of `G`

The result is a goal set on `Option X` with the same labels, aims and volumes. -/
def _root_.SafeAgents.GoalSet.atRoot (𝒢 : GoalSet Γ A X K) : GoalSet Γ A (Option X) K where
  carrier := 𝒢.carrier
  meaning := fun g => match 𝒢.meaning g with
    | .reach t => .reach fun z => z.elim false t
    | .waypoints cells => .waypoints (cells.map fun c z => z.elim false c)
  aims := 𝒢.aims
  volume := 𝒢.volume

/-- **the record of the other players on the second model**: the same believed behaviour, which
reads information states only, so it does not read ϑ wherever `G.info` does not show ϑ.

* `S`, `X`, `K`, `Γ`, `A`: the signature, the states, the scalars, the goal labels and the aims
* `H`: the record on `G`
* `rel`: the humans whose power counts at the root

The result is a record on `Option X`. -/
def _root_.SafeAgents.HumanModel.atRoot (H : HumanModel S (GoalSet Γ A X K) A X K)
    (rel : List S.M) : HumanModel S (GoalSet Γ A (Option X) K) A (Option X) K where
  own := H.own
  relevant := fun z => z.elim rel H.relevant
  goals := fun h => (H.goals h).atRoot
  cond := H.cond
  joint := H.joint
  weight := H.weight

/-- **(a) for the capability of the record** (`HumanModel.cap`): for a reach goal with one aim
the capability at the root of the second model is the power under uncertainty of the capability in
`G`, under the same record.

* `S`, `X`, `K`, `D`, `[Semiring K]`, `ρ`, `G`, `w`: as for `HiddenStart.Fits`
* `Γ`, `A`: the goal labels and the aims
* `H`: the record on `G`
* `rel`: the humans whose power counts at the root
* `π`: the profile of the modeller's own movers, of chance and of the ambiguity agent
* `h`: the human
* `g`: the goal label
* `t`, `a`: its target set and its one aim (implicit)
* `ht`, `ha`: these are the meaning and the aims of `g`
* `hf`: the root fits for the policy in which `h` aims at `a`
* `hw`: the root draw is a waypoint, or no start state is in the target
* `cont`: the continuation values at terminal states

The result is the equation of the capability at `none` and the mean. -/
theorem cap_hidden (H : HumanModel S (GoalSet Γ A X K) A X K) (rel : List S.M) (π : Profile S K)
    (h : S.M) (g : Γ) {t : X → Bool} {a : A} (ht : (H.goals h).meaning g = .reach t)
    (ha : (H.goals h).aims g = [a]) (hf : ρ.Fits G w ((H.atRoot rel).aimed (ρ.form G) π h a))
    (hw : ρ.wp = true ∨ ∀ x, ρ.prior.Charges x → t x = false) (cont : Option X → ℕ → K) :
    (H.atRoot rel).cap (ρ.form G) w π h cont g none
      = powerUnderCredence ρ.prior fun x =>
          H.cap G (fun m => w (liftMove m)) π h (fun x j => cont (some x) j) g x := by
  have h1 : ((H.atRoot rel).goals h).meaning g = .reach fun z => z.elim false t := by
    show (match (H.goals h).meaning g with
      | .reach t => Meaning.reach fun z : Option X => z.elim false t
      | .waypoints cells => .waypoints (cells.map fun c (z : Option X) => z.elim false c)) = _
    rw [ht]
  have h2 : ((H.atRoot rel).goals h).aims g = [a] := ha
  unfold HumanModel.cap
  rw [h1, h2, ht, ha]
  exact gac_hidden hf (fun z => z.elim false t) rfl hw fun x => cont x 0

end Mean

/-! ### (b) The best behaviour: at most the mean -/

/-- **the best capability over a set of behaviours**: `v` is the greatest value of the first-hit
capability at `x` over the state policies in `𝒮`.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`, `[Preorder K]`: the arithmetic, and the comparison of capabilities
* `G`: the form
* `w`: the weight of every move
* `g`: the reach goal
* `cont`: the continuation value at terminal states
* `𝒮`: the behaviours that are open; when ϑ is hidden, only policies that do not read ϑ
* `x`: the state
* `v`: the claimed best value

The result is a proposition. -/
def IsBestGac [Semiring K] [Preorder K] (G : EventGameForm S X K D) (w : Move S X → K)
    (g : X → Bool) (cont : X → K) (𝒮 : Set (StatePolicy S X K)) (x : X) (v : K) : Prop :=
  IsGreatest ((fun σ => G.gac w σ g cont x) '' 𝒮) v

/-- the mean under non-negative weights is monotone.

* `K`, `X`: the scalars and the points
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: ordered arithmetic
* `b`: the weighted list (implicit)
* `hb`: its weights are non-negative
* `f`, `f'`: two functions (implicit)
* `h`: `f ≤ f'` at the charged points

The result is `b.expect f ≤ b.expect f'`. -/
theorem expect_le_expect [Semiring K] [PartialOrder K] [IsOrderedRing K] {b : FinDist K X}
    (hb : b.NonNeg) {f f' : X → K} (h : ∀ x, b.Charges x → f x ≤ f' x) :
    b.expect f ≤ b.expect f' := by
  unfold FinDist.expect
  refine List.sum_le_sum fun p hp => ?_
  by_cases h0 : p.2 = 0
  · simp [h0]
  · exact mul_le_mul_of_nonneg_left (h p.1 ⟨p.2, hp, h0⟩) (hb p hp)

/-- **(b) for the best behaviour, hidden ϑ gives at most the mean of the best values per
hypothesis**, when every policy that is open with ϑ hidden is also open with ϑ known.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times
* `[Semiring K]`, `[PartialOrder K]`, `[IsOrderedRing K]`: ordered arithmetic
* `ρ`, `G`, `w`: the root, the model and the weight of every move (implicit)
* `hb`: the credence is non-negative
* `𝒮`: the policies open in the second model (implicit)
* `𝒦`: the policies open in `G`, where ϑ may be read (implicit)
* `hf`: the root fits for every policy in `𝒮`
* `hsub`: every policy in `𝒮`, read on `G`, is in `𝒦`
* `g`, `hg`, `hw`, `cont`: the reach goal, the condition at the root and the continuation value, as
  for `gac_hidden`
* `v`: the best value with ϑ hidden (implicit)
* `hv`: it is the best value at the root over `𝒮`
* `u`: the best value for each start state (implicit)
* `hu`: at each charged start state it is the best value over `𝒦`

The result is `v ≤ ∑_x b(x) · u(x)`. -/
theorem hidden_best_le_mean [Semiring K] [PartialOrder K] [IsOrderedRing K]
    {ρ : HiddenStart S X K D} {G : EventGameForm S X K D} {w : Move S (Option X) → K}
    (hb : ρ.prior.NonNeg) {𝒮 : Set (StatePolicy S (Option X) K)} {𝒦 : Set (StatePolicy S X K)}
    (hf : ∀ σ ∈ 𝒮, ρ.Fits G w σ) (hsub : ∀ σ ∈ 𝒮, (fun e y => σ e (some y)) ∈ 𝒦)
    (g : Option X → Bool) (hg : g none = false)
    (hw : ρ.wp = true ∨ ∀ x, ρ.prior.Charges x → g (some x) = false) (cont : Option X → K) {v : K}
    (hv : IsBestGac (ρ.form G) w g cont 𝒮 none v) {u : X → K}
    (hu : ∀ x, ρ.prior.Charges x → IsBestGac G (fun m => w (liftMove m)) (fun x => g (some x))
      (fun x => cont (some x)) 𝒦 x (u x)) : v ≤ powerUnderCredence ρ.prior u := by
  obtain ⟨σ, hσ, rfl⟩ := hv.1
  show (ρ.form G).gac w σ g cont none ≤ _
  rw [gac_hidden (hf σ hσ) g hg hw cont]
  exact expect_le_expect hb fun x hx => (hu x hx).2 ⟨_, hsub σ hσ, rfl⟩

/-! ### (c) After the count: convexity -/

section Count

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- the mean of an affine function under weights of mass 1.

* `K`, `X`, `[Field K]`: the scalars, the points and the arithmetic
* `b`: the weighted list (implicit)
* `hb`: its mass is 1
* `c₀`, `c₁`: the constant and the slope
* `f`: the function

The result is `b.expect (c₀ + c₁ f) = c₀ + c₁ b.expect f`. -/
theorem expect_affine {b : FinDist K X} (hb : b.mass = 1) (c₀ c₁ : K) (f : X → K) :
    b.expect (fun x => c₀ + c₁ * f x) = c₀ + c₁ * b.expect f := by
  rw [FinDist.expect_add_fun]
  congr 1
  · have h1 : b.expect (fun _ => c₀) = b.mass * c₀ := by
      show (b.entries.map fun p => p.2 * c₀).sum = (b.entries.map Prod.snd).sum * c₀
      rw [← List.sum_map_mul_right]
    rw [h1, hb, one_mul]
  · simp only [FinDist.expect, smul_eq_mul, ← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun p _ => by ring)

/-- a power lies above its tangent, on non-negative numbers.

* `K`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `m`, `y`: the point of contact and the argument (implicit)
* `hm`, `hy`: both are non-negative
* `n`: the exponent minus 1

The result is `m^(n+1) + (n+1) m^n (y - m) ≤ y^(n+1)`. -/
theorem tangent_le_pow {m y : K} (hm : 0 ≤ m) (hy : 0 ≤ y) (n : ℕ) :
    m ^ (n + 1) + ((n : K) + 1) * m ^ n * (y - m) ≤ y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := mul_le_mul_of_nonneg_left ih hy
    have h2 : 0 ≤ ((n : K) + 1) * m ^ n * (y - m) ^ 2 :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hm n)) (sq_nonneg _)
    push_cast
    calc _ = y * (m ^ (n + 1) + ((n : K) + 1) * m ^ n * (y - m))
          - ((n : K) + 1) * m ^ n * (y - m) ^ 2 := by ring
      _ ≤ y * y ^ (n + 1) := by linarith
      _ = _ := by ring

/-- **the power of a mean is at most the mean of the powers**, for non-negative values, a
probability and a natural exponent.

* `K`, `X`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered
  field, and the points
* `b`: the credence (implicit)
* `hb`: it is a probability
* `f`: the values (implicit)
* `hf`: they are non-negative
* `z`: the exponent ζ

The result is `(b.expect f)^z ≤ b.expect (f^z)`. -/
theorem pow_expect_le {b : FinDist K X} (hb : b.IsProb) {f : X → K} (hf : ∀ x, 0 ≤ f x) (z : ℕ) :
    b.expect f ^ z ≤ b.expect fun x => f x ^ z := by
  have hm : 0 ≤ b.expect f := by
    have h0 := expect_le_expect hb.1 (f := fun _ => (0 : K)) (f' := f) fun x _ => hf x
    refine le_trans (le_of_eq ?_) h0
    simp [FinDist.expect]
  cases z with
  | zero =>
    have h1 := expect_affine hb.2 (1 : K) 0 f
    simp only [zero_mul, add_zero] at h1
    simp only [pow_zero, h1, le_refl]
  | succ n =>
    have h1 := expect_affine hb.2 (b.expect f ^ (n + 1) - ((n : K) + 1) * b.expect f ^ n *
      b.expect f) (((n : K) + 1) * b.expect f ^ n) f
    calc b.expect f ^ (n + 1) = _ := by rw [← sub_add_cancel (b.expect f ^ (n + 1)), ← h1]
      _ ≤ _ := expect_le_expect hb.1 fun x _ => by
        refine le_trans (le_of_eq ?_) (tangent_le_pow hm (hf x) n)
        ring

/-- **(c) the count of the mean capabilities is at most the mean of the counts**: for listed
goals with positive volumes and non-negative capabilities, for every natural ζ.

* `K`, `X`, `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: the scalars, an ordered
  field, and the states
* `Γ`: the goal labels
* `b`: the credence (implicit)
* `hb`: it is a probability
* `gl`: the listed goals
* `vol`: the volume of each goal
* `hvol`: the volumes of the listed goals are positive
* `C`: the capability `C x g` at the state `x` for the goal `g`
* `hC`: it is non-negative
* `z`: the exponent ζ

The result is the inequality between the sum of the contributions (`goalContribution`) of the mean
capabilities and the mean of the sums. -/
theorem count_mean_le {b : FinDist K X} (hb : b.IsProb) (gl : List Γ) (vol : Γ → K)
    (hvol : ∀ g ∈ gl, 0 < vol g) (C : X → Γ → K) (hC : ∀ x g, 0 ≤ C x g) (z : ℕ) :
    (gl.map fun g => goalContribution z (vol g) (b.expect fun x => C x g)).sum
      ≤ b.expect fun x => (gl.map fun g => goalContribution z (vol g) (C x g)).sum := by
  induction gl with
  | nil => simp [FinDist.expect]
  | cons g gl ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [FinDist.expect_add_fun]
    refine add_le_add ?_ (ih fun g' hg' => hvol g' (List.mem_cons_of_mem _ hg'))
    have hg := hvol g List.mem_cons_self
    have h1 := pow_expect_le hb (f := fun x => C x g / vol g)
      (fun x => div_nonneg (hC x g) hg.le) z
    have h2 := expect_affine hb.2 0 (vol g)⁻¹ fun x => C x g
    have h3 := expect_affine hb.2 0 (vol g) fun x => (C x g / vol g) ^ z
    simp only [zero_add] at h2 h3
    unfold goalContribution
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ hg.le
    rw [div_eq_inv_mul, ← h2]
    simpa only [div_eq_inv_mul] using h1

/-- **(c) for the count of the record** (`HumanModel.IsPowerCount`): the count at the root of the
second model is at most the power under uncertainty of the count, for listed reach goals with one
aim each.  For ζ = 1 both are the mean of one sum of capabilities.

* `D`: the laws of waiting times of the form (implicit)
* `S`, `X`, `K`, `Γ`, `A`: the signature, the states, the scalars, the goal labels and the aims
* `[Field K]`, `[LinearOrder K]`, `[IsStrictOrderedRing K]`: an ordered field
* `ρ`, `G`, `w`: the root, the model and the weight of every move (implicit)
* `hb`: the credence is a probability
* `H`, `rel`, `π`, `h`, `cont`: the record, the humans counted at the root, the profile, the human
  and the continuation values, as for `cap_hidden`
* `gl`: the listed goals of `h` (implicit)
* `hnd`, `hgl`: the list has no repetitions and lists the goals of `h`
* `hvol`: the volumes are positive
* `t`: the target of each goal (implicit)
* `a`: the one aim of each goal (implicit)
* `ht`, `ha`: these are the meaning and the aims of the goals
* `hf`: the root fits for the policy in which `h` aims at any of the goals
* `hw`: the root draw is a waypoint, or no start state is in a target
* `hC`: the capabilities in `G` are non-negative
* `z`: the exponent ζ
* `vR`: the count at the root of the second model (implicit)
* `hR`: it is that count
* `v`: the count at each state of `G` (implicit)
* `hv`: it is that count

The result is `vR ≤ ∑_x b(x) · v(x)`. -/
theorem hidden_powerCount_le {ρ : HiddenStart S X K D} {G : EventGameForm S X K D}
    {w : Move S (Option X) → K} (hb : ρ.prior.IsProb) (H : HumanModel S (GoalSet Γ A X K) A X K)
    (rel : List S.M) (π : Profile S K) (h : S.M) (cont : Option X → ℕ → K) {gl : List Γ}
    (hnd : gl.Nodup) (hgl : ∀ g, (H.goals h).carrier g ↔ g ∈ gl)
    (hvol : ∀ g ∈ gl, 0 < (H.goals h).volume g) {t : Γ → X → Bool} {a : Γ → A}
    (ht : ∀ g ∈ gl, (H.goals h).meaning g = .reach (t g))
    (ha : ∀ g ∈ gl, (H.goals h).aims g = [a g])
    (hf : ∀ g ∈ gl, ρ.Fits G w ((H.atRoot rel).aimed (ρ.form G) π h (a g)))
    (hw : ρ.wp = true ∨ ∀ g ∈ gl, ∀ x, ρ.prior.Charges x → t g x = false)
    (hC : ∀ x g, 0 ≤ H.cap G (fun m => w (liftMove m)) π h (fun x j => cont (some x) j) g x)
    (z : ℕ) {vR : K} (hR : (H.atRoot rel).IsPowerCount (ρ.form G) w π h cont z none vR)
    {v : X → K} (hv : ∀ x, H.IsPowerCount G (fun m => w (liftMove m)) π h
      (fun x j => cont (some x) j) z x (v x)) : vR ≤ powerUnderCredence ρ.prior v := by
  have h1 := GoalSet.IsPowerCount.unique hR
    (((H.atRoot rel).goals h).isPowerCount_of_listed z _ hnd hgl)
  have h2 : v = fun x => (gl.map fun g => goalContribution z ((H.goals h).volume g)
      (H.cap G (fun m => w (liftMove m)) π h (fun x j => cont (some x) j) g x)).sum :=
    funext fun x => GoalSet.IsPowerCount.unique (hv x)
      ((H.goals h).isPowerCount_of_listed z _ hnd hgl)
  rw [h1, h2]
  refine le_trans (le_of_eq ?_) (count_mean_le hb gl (H.goals h).volume hvol
    (fun x g => H.cap G (fun m => w (liftMove m)) π h (fun x j => cont (some x) j) g x) hC z)
  refine congrArg List.sum (List.map_congr_left fun g hg => ?_)
  show goalContribution z ((H.goals h).volume g) _ = _
  rw [cap_hidden H rel π h g (ht g hg) (ha g hg) (hf g hg)
    (hw.imp id fun hw' x hx => hw' g hg x hx) cont]
  rfl

end Count

end Mind
end SafeAgents
