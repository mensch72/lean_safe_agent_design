import Trial.Measurable.ProofsLaplace
import Trial.Measurable.ProofsPath
import Trial.Power.WholeLowRule

/-!
# Agreement of the finite and the measurable layer for the power quantities (plan task 7.2)

A finite form over ℝ has an image among the measurable forms, `EventGameForm.toKernelForm`: every
weighted list becomes a sum of point masses. `Embed.lean` and `ProofsPath.lean` prove that the law
of one move, the law of the path and every linear value agree. This file adds the power quantities,
for finitely many people with finite lists of goals:

* the capability `C_h^g(x)` of the person `h` at the goal `g`, under a policy that may depend on
  both;
* the count `X_h(x) = ∑_g ψ_h(g) C_h^g(x)^ζ_h` with weights and exponents;
* individual power `I_h = (1/ζ_h) log₂ X_h`;
* present power `P = −(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)`;
* long-term power `L = −(1/η) log₂ V`, with the recursion
  `V(x) = E[κ (1 − w) 2^(−η P(x)) + w V(x′)]`, where `w` is the discount of the time of the move.

`PowerSpec` lists what these quantities read besides the model. They are defined for both kinds of
forms by the same formulas (`powerCap` to `powerLong`). The theorem to quote is `agreement`; it is
generic in the laws of waiting times. `agreement_laws` is the case of the core's finite family of
laws (`WaitLaw`): the measurable form then carries probability measures on `ℝ≥0` and discounts by
their Laplace weights.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- **What the power quantities read besides the model.** Parameters: `S`: the signature; `X`: the
states; `D`: the laws of waiting times; `H`: the people; `Γ`: the names of goals.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals
* `S`: the signature: who moves at an event, and with which actions -/
structure PowerSpec (S : GameSig) (X D H Γ : Type) where
  /-- the finite list of goals of every person -/
  goals : H → List Γ
  /-- the states at which a goal is reached -/
  target : H → Γ → X → Bool
  /-- the weight `ψ_h(g)` of a goal in the count -/
  weight : H → Γ → ℝ
  /-- the exponent `ζ_h` of the capabilities in the count of a person -/
  ζ : H → ℝ
  /-- the weight `ω_h` of a person in present power -/
  people : H → ℝ
  /-- the exponent `ξ` of present power -/
  ξ : ℝ
  /-- the exponent `η` of long-term power -/
  η : ℝ
  /-- the unit `κ` of long-term power -/
  κ : ℝ
  /-- the discount of a wait in the capabilities, a function of its law -/
  discH : D → ℝ
  /-- the discount of a wait in long-term power, a function of its law -/
  discR : D → ℝ
  /-- the behaviour of all players when the person `h` aims at the goal `g` -/
  aim : H → Γ → StatePolicy S X ℝ
  /-- the behaviour of all players under which long-term power is read -/
  play : StatePolicy S X ℝ
  /-- the capability at terminal states outside the goal -/
  capEnd : H → Γ → X → ℝ
  /-- the powerlessness `V` at terminal states -/
  lowEnd : X → ℝ

namespace PowerSpec

variable {S : GameSig} {X D D' H Γ : Type}

/-- **the count** `∑_g ψ_h(g) C_h^g(x)^ζ_h`. `P`: the specification; `C`: the capabilities; `h`: the
person; `x`: the state. The result is a real.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `P`: an element of `PowerSpec S X D H Γ`
* `C`: an element of `H → Γ → X → ℝ`
* `h`: a player
* `x`: a state -/
noncomputable def countOf (P : PowerSpec S X D H Γ) (C : H → Γ → X → ℝ) (h : H) (x : X) : ℝ :=
  ((P.goals h).map fun g => P.weight h g * C h g x ^ P.ζ h).sum

/-- **individual power** `(1/ζ_h) log₂` of the count. `P`: the specification; `C`: the
capabilities; `h`: the person; `x`: the state. The result is a real, in bits.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `P`: an element of `PowerSpec S X D H Γ`
* `C`: an element of `H → Γ → X → ℝ`
* `h`: a player
* `x`: a state -/
noncomputable def indivOf (P : PowerSpec S X D H Γ) (C : H → Γ → X → ℝ) (h : H) (x : X) : ℝ :=
  levelI (P.ζ h) (P.countOf C h x)

/-- **present power** `−(1/ξ) log₂ ∑_h ω_h 2^(−ξ I_h)`. `P`: the specification; `C`: the
capabilities; `x`: the state. The result is a real, in bits.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `[Fintype H]`: `H` is finite
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `P`: an element of `PowerSpec S X D H Γ`
* `C`: an element of `H → Γ → X → ℝ`
* `x`: a state -/
noncomputable def presentOf [Fintype H] (P : PowerSpec S X D H Γ) (C : H → Γ → X → ℝ) (x : X) : ℝ :=
  levelP P.ξ P.people fun h => P.indivOf C h x

/-- **the contribution of a stay** to the recursion of long-term power, `κ (1 − w) 2^(−η P(x))`.
`P`: the specification; `C`: the capabilities; `w`: the discount of every move; `m`: the move, whose
start is the state `x` of the stay. The result is a real.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `[Fintype H]`: `H` is finite
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `P`: an element of `PowerSpec S X D H Γ`
* `C`: an element of `H → Γ → X → ℝ`
* `w`: a number for each move
* `m`: an element of `Move S X` -/
noncomputable def stayOf [Fintype H] (P : PowerSpec S X D H Γ) (C : H → Γ → X → ℝ)
    (w : Move S X → ℝ) (m : Move S X) : ℝ :=
  P.κ * (1 - w m) * WholeLow.lowOf P.η (P.presentOf C m.src)

/-- the same specification with other discounts, for another type of laws of waits. `P`: the
specification; `dH`, `dR`: the two discounts. The result is a specification for the laws `D'`.

* `X`, `D`, `D'`, `H`, `Γ`: the states, the laws of waiting times, the second type of laws, the
  players, the goals (implicit)
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `P`: an element of `PowerSpec S X D H Γ`
* `dH`, `dR`: an element of `D' → ℝ` -/
def withDisc (P : PowerSpec S X D H Γ) (dH dR : D' → ℝ) : PowerSpec S X D' H Γ :=
  { P with discH := dH, discR := dR }

end PowerSpec

/-! ### The quantities of the two kinds of forms -/

namespace EventGameForm

variable {S : GameSig} {X D H Γ : Type} (G : EventGameForm S X ℝ D) (P : PowerSpec S X D H Γ)

/-- the capability in a finite form. `G`: the form; `P`: the specification; `h`: the person; `g`:
the goal. The result is a function of the state.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form
* `P`: an element of `PowerSpec S X D H Γ`
* `h`: a player
* `g`: a goal -/
noncomputable def powerCap (h : H) (g : Γ) : X → ℝ :=
  G.gac (G.weight P.discH) (P.aim h g) (P.target h g) (P.capEnd h g)

variable [Fintype H]

/-- the powerlessness `V` of long-term power in a finite form: `V(x) = E[κ (1 − w) 2^(−η P(x)) +
w V(x′)]` before the end. `G`: the form; `P`: the specification. The result is a function of the
state.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `[Fintype H]`: `H` is finite
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form
* `P`: an element of `PowerSpec S X D H Γ` -/
noncomputable def powerLow : X → ℝ :=
  G.linValue (fun _ => 1) P.play (P.stayOf (G.powerCap P) (G.weight P.discR)) (G.weight P.discR)
    P.lowEnd

/-- long-term power in a finite form, `−(1/η) log₂ V`. `G`: the form; `P`: the specification; `x`:
the state. The result is a real, in bits.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `[Fintype H]`: `H` is finite
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form
* `P`: an element of `PowerSpec S X D H Γ`
* `x`: a state -/
noncomputable def powerLong (x : X) : ℝ := levelL P.η (G.powerLow P x)

end EventGameForm

namespace KernelForm

variable {S : GameSig} {X D H Γ : Type} [MeasurableSpace X] [Countable S.E] [Countable S.A]
  (G : KernelForm S X D) (P : PowerSpec S X D H Γ)

/-- the capability in a measurable form. `G`: the form; `P`: the specification; `h`: the person;
`g`: the goal. The result is a function of the state.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `[MeasurableSpace X]`, `[Countable S.E]`, `[Countable S.A]`: the measurable sets of `X`; `S.E` is
  countable; `S.A` is countable
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form in measurable form
* `P`: an element of `PowerSpec S X D H Γ`
* `h`: a player
* `g`: a goal -/
noncomputable def powerCap (h : H) (g : Γ) : X → ℝ :=
  G.gac (G.weight P.discH) (P.aim h g) (P.target h g) (P.capEnd h g)

variable [Fintype H]

/-- the powerlessness `V` of long-term power in a measurable form (`powerLow_eq` is its recursion).
`G`: the form; `P`: the specification. The result is a function of the state.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `[MeasurableSpace X]`, `[Countable S.E]`, `[Countable S.A]`, `[Fintype H]`: the measurable sets of
  `X`; `S.E` is countable; `S.A` is countable; `H` is finite
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form in measurable form
* `P`: an element of `PowerSpec S X D H Γ` -/
noncomputable def powerLow : X → ℝ :=
  G.linValue (fun _ => 1) P.play (P.stayOf (G.powerCap P) (G.weight P.discR)) (G.weight P.discR)
    P.lowEnd

/-- long-term power in a measurable form, `−(1/η) log₂ V`. `G`: the form; `P`: the specification;
`x`: the state. The result is a real, in bits.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `[MeasurableSpace X]`, `[Countable S.E]`, `[Countable S.A]`, `[Fintype H]`: the measurable sets of
  `X`; `S.E` is countable; `S.A` is countable; `H` is finite
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form in measurable form
* `P`: an element of `PowerSpec S X D H Γ`
* `x`: a state -/
noncomputable def powerLong (x : X) : ℝ := levelL P.η (G.powerLow P x)

open Classical in
/-- **the recursion of long-term power** in a measurable form with the rank law. `hG`: the rank law;
`hσ`: the behaviour plays menu actions only; `hr`: the rank is measurable; `x`: the state. The
result is `V(x) = E[κ (1 − w) 2^(−η P(x)) + w V(x′)]` before the end, and `V(x) = lowEnd x` at the
end.

* `X`, `D`, `H`, `Γ`: the states, the laws of waiting times, the players, the goals (implicit)
* `[MeasurableSpace X]`, `[Countable S.E]`, `[Countable S.A]`, `[Fintype H]`,
  `[ProbabilityTheory.IsSFiniteKernel G.landKernel]`: the measurable sets of `X`; `S.E` is
  countable; `S.A` is countable; `H` is finite; the kernel is a sum of finite ones
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form in measurable form
* `P`: an element of `PowerSpec S X D H Γ`
* `x`: a state
* `hG`, `hσ`, `hr`: `G.RankLaw`; `G.OnMenu P.play`; `Measurable G.rank` -/
theorem powerLow_eq [IsSFiniteKernel G.landKernel] (hG : G.RankLaw) (hσ : G.OnMenu P.play)
    (hr : Measurable G.rank) (x : X) :
    G.powerLow P x = (if G.IsTerminal x then P.lowEnd x else 0) +
      ∫ m, P.κ * (1 - G.weight P.discR m) *
          WholeLow.lowOf P.η (P.presentOf (G.powerCap P) m.src)
        + G.weight P.discR m * G.powerLow P m.dst ∂(G.moveLaw P.play x) := by
  have h := G.linValue_eq hG hσ hr (fun _ => 1) (P.stayOf (G.powerCap P) (G.weight P.discR))
    (G.weight P.discR) P.lowEnd x
  unfold powerLow
  simpa only [one_mul, smul_eq_mul, PowerSpec.stayOf] using h

omit [Fintype H] in
/-- a linear value reads its three functions of moves at almost every move only. `hG`: the rank law;
`σ`, `hσ`: a policy that plays menu actions only; `hr`: the rank is measurable; `h`: the weights
`w`, `w'`, the contributions `cm`, `cm'` and the factors `κ`, `κ'` agree at almost every move;
`cont`: the values at the end. The result is the equality of the two values.

* `X`, `D`: the states, the laws of waiting times (implicit)
* `[MeasurableSpace X]`, `[Countable S.E]`, `[Countable S.A]`, `[ProbabilityTheory.IsSFiniteKernel
  G.landKernel]`: the measurable sets of `X`; `S.E` is countable; `S.A` is countable; the kernel is
  a sum of finite ones
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form in measurable form
* `σ`: the policy (implicit)
* `w`, `w'`, `cm`, `cm'`, `κ`, `κ'`: a number for each move (implicit)
* `cont`: a number for each state
* `hG`, `hσ`, `hr`: `G.RankLaw`; `G.OnMenu σ`; `Measurable G.rank`
* `h`: `∀ (x : X), ∀ᵐ (m : Move S X) ∂(G.moveLaw σ) x, w m = w' m ∧ cm m = cm' m ∧ κ m = κ' m` -/
theorem linValue_congr_ae [IsSFiniteKernel G.landKernel] (hG : G.RankLaw) {σ : StatePolicy S X ℝ}
    (hσ : G.OnMenu σ) (hr : Measurable G.rank) {w w' cm cm' κ κ' : Move S X → ℝ}
    (h : ∀ x, ∀ᵐ m ∂(G.moveLaw σ x), w m = w' m ∧ cm m = cm' m ∧ κ m = κ' m) (cont : X → ℝ) :
    G.linValue w σ cm κ cont = G.linValue w' σ cm' κ' cont := by
  refine G.linValue_unique hG hσ hr w' cm' κ' cont _ fun x => ?_
  rw [G.linValue_eq hG hσ hr w cm κ cont x]
  congr 1
  refine integral_congr_ae ((h x).mono fun m hm => ?_)
  simp only [hm.1, hm.2.1, hm.2.2]

omit [Fintype H] in
/-- the law of the path does not read the laws of the waits. `f`: a map of the laws; `σ`: a policy;
`n`: the number of moves. The result is the equality of the two kernels.

* `X`, `D`, `D'`, `n`: the states, the laws of waiting times, the second type of laws, the number of
  events
* `[MeasurableSpace X]`, `[Countable S.E]`, `[Countable S.A]`: the measurable sets of `X`; `S.E` is
  countable; `S.A` is countable
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form in measurable form
* `f`: a map of the durations
* `σ`: the policy -/
theorem pathLaw_mapLaw {D' : Type} (f : D → D') (σ : StatePolicy S X ℝ) (n : ℕ) :
    (G.mapLaw f).pathLaw σ n = G.pathLaw σ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pathLaw, ih]; rfl

end KernelForm

/-! ### The theorem of agreement -/

/-- **A finite form and a measurable form agree**: on the end, the laws of one move and of paths,
the linear values and all power quantities. Parameters: `G`: the finite form; `K`: the measurable
form; `P`, `Q`: what the power quantities of `G` and of `K` read (they may differ in the discounts,
which are functions of different types of laws).

* `X`, `D`, `D'`, `H`, `Γ`: the states, the laws of waiting times, the second type of laws, the
  players, the goals (implicit)
* `[MeasurableSpace X]`, `[Countable S.E]`, `[Countable S.A]`, `[Fintype H]`: the measurable sets of
  `X`; `S.E` is countable; `S.A` is countable; `H` is finite
* `S`: the signature: who moves at an event, and with which actions (implicit)
* `G`: the game form
* `K`: an element of `KernelForm S X D'`
* `P`: an element of `PowerSpec S X D H Γ`
* `Q`: an element of `PowerSpec S X D' H Γ` -/
structure Agreement {S : GameSig} {X D D' H Γ : Type} [MeasurableSpace X] [Countable S.E]
    [Countable S.A] [Fintype H] (G : EventGameForm S X ℝ D) (K : KernelForm S X D')
    (P : PowerSpec S X D H Γ) (Q : PowerSpec S X D' H Γ) : Prop where
  /-- the terminal states are the same -/
  terminal : ∀ x, K.IsTerminal x ↔ G.isTerminal x = true
  /-- the law of one move under every policy of `G` -/
  move : ∀ σ : StatePolicy S X ℝ, σ.IsPolicyAtDraws G → ∀ x,
    K.moveLaw σ x = (G.moveLaw σ x).toFinsupp.toMeasure
  /-- the law of the first `n` moves under every policy of `G` -/
  path : ∀ σ : StatePolicy S X ℝ, σ.IsPolicyAtDraws G → ∀ n x,
    K.pathLaw σ n x = (G.pathLaw σ n x).toFinsupp.toMeasure
  /-- every linear value: contributions `cm`, factors `κ`, values `cont` at the end -/
  linear : ∀ σ : StatePolicy S X ℝ, σ.IsPolicyAtDraws G → ∀ (w cm κ : Move S X → ℝ) (cont : X → ℝ),
    K.linValue w σ cm κ cont = G.linValue w σ cm κ cont
  /-- the capability of every person at every goal -/
  capability : ∀ h g, K.powerCap Q h g = G.powerCap P h g
  /-- the count of every person -/
  count : ∀ h x, Q.countOf (K.powerCap Q) h x = P.countOf (G.powerCap P) h x
  /-- individual power -/
  individual : ∀ h x, Q.indivOf (K.powerCap Q) h x = P.indivOf (G.powerCap P) h x
  /-- present power -/
  present : ∀ x, Q.presentOf (K.powerCap Q) x = P.presentOf (G.powerCap P) x
  /-- the powerlessness whose recursion defines long-term power -/
  low : ∀ x, K.powerLow Q x = G.powerLow P x
  /-- long-term power -/
  long : ∀ x, K.powerLong Q x = G.powerLong P x

section

variable {S : GameSig} {X D H Γ : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X]
  [Countable X] [Countable S.E] [Countable S.A] [Fintype H]

/-- **The theorem of agreement** (plan task 7.2): a well-formed finite form over ℝ on countably many
states agrees with its image `G.toKernelForm`, for every specification of the power quantities.

* `[MeasurableSpace X]`, `[DiscreteMeasurableSpace X]`, `[Countable X]`, `[Countable S.E]`,
  `[Countable S.A]`, `[Fintype H]`, `[WaitWF D]`: the measurable sets of `X`; every set in `X` is
  measurable; `X` is countable; `S.E` is countable; `S.A` is countable; `H` is finite; the laws of
  waits of `D`
* `G`: the game form (implicit)
* `hA`, `hσ`: `∀ (h : H) (g : Γ), (P.aim h g).IsPolicyAtDraws G`; `P.play.IsPolicyAtDraws G`
* `S`, `X`, `D`, `H`, `Γ`: the signature, the states, the laws of waits, the people, the goals
* `hG`: `G` is well formed
* `P`: the specification; `hA`, `hσ`: its behaviours are policies of `G`

The result is `Agreement G G.toKernelForm P P`. -/
theorem agreement [WaitWF D] {G : EventGameForm S X ℝ D} (hG : G.WF) (P : PowerSpec S X D H Γ)
    (hA : ∀ h g, (P.aim h g).IsPolicyAtDraws G) (hσ : P.play.IsPolicyAtDraws G) :
    Agreement G G.toKernelForm P P := by
  have hC : G.toKernelForm.powerCap P = G.powerCap P := by
    funext h g
    exact EventGameForm.gac_toKernelForm hG (hA h g) _ _ _
  have hL : G.toKernelForm.powerLow P = G.powerLow P := by
    unfold KernelForm.powerLow EventGameForm.powerLow
    rw [hC]
    exact EventGameForm.linValue_toKernelForm hG hσ _ _ _ _
  exact {
    terminal := G.toKernelForm_isTerminal hG
    move := fun σ h x => EventGameForm.moveLaw_toKernelForm hG h x
    path := fun σ h n x => EventGameForm.pathLaw_toKernelForm hG h n x
    linear := fun σ h w cm κ cont => EventGameForm.linValue_toKernelForm hG h w cm κ cont
    capability := fun h g => congrFun (congrFun hC h) g
    count := fun h x => by rw [hC]
    individual := fun h x => by rw [hC]
    present := fun x => by rw [hC]
    low := fun x => by rw [hL]
    long := fun x => by rw [KernelForm.powerLong, EventGameForm.powerLong, hL] }

/-! ### The core's finite family of laws -/

open Classical in
/-- a law of the finite family as a probability measure on `ℝ≥0`; a law that is not well formed
becomes no wait. `l`: the law. The result is a probability measure.

* `l`: an element of `WaitLaw ℝ` -/
noncomputable def WaitLaw.toProb (l : WaitLaw ℝ) : ProbabilityMeasure ℝ≥0 :=
  if h : l.WF then ⟨l.toMeasure, WaitLaw.isProbabilityMeasure_toMeasure h⟩ else NoWait.noWait

omit [Countable S.E] [Countable S.A] [Fintype H] in
/-- a well-formed law keeps its measure. `h`: the law `l` is well formed. The result is the equality
of the measures.

* `l`: an element of `WaitLaw ℝ`
* `h`: `l.WF` -/
theorem WaitLaw.toProb_coe {l : WaitLaw ℝ} (h : l.WF) : (l.toProb : Measure ℝ≥0) = l.toMeasure := by
  exact congrArg (fun μ : ProbabilityMeasure ℝ≥0 => (μ : Measure ℝ≥0)) (dite_eq_left h)

/-- **The theorem of agreement for the core's laws of waits**: a well-formed finite form over ℝ
whose waits are laws of the finite family, discounted by their standard weights at the rates `ωH`
(the capabilities) and `ωR` (long-term power), agrees with the measurable form in which every wait
is a probability measure `μ` on `ℝ≥0`, discounted by `∫ e^(−ω t) dμ(t)`.

* `[MeasurableSpace X]`, `[DiscreteMeasurableSpace X]`, `[Countable X]`, `[Countable S.E]`,
  `[Countable S.A]`, `[Fintype H]`: the measurable sets of `X`; every set in `X` is measurable; `X`
  is countable; `S.E` is countable; `S.A` is countable; `H` is finite
* `G`: the game form (implicit)
* `ωH`, `ωR`: a number (implicit)
* `hA`, `hσ`: `∀ (h : H) (g : Γ), (P.aim h g).IsPolicyAtDraws G`; `P.play.IsPolicyAtDraws G`
* `hcut`: `∀ (m : Move S X), G.IsMove m → ∀ (ps : List (WaitPiece ℝ)), FinDist.Charges (G.hold
  (WaitLaw ℝ) m) ps → ∀ (Λ d s : ℝ), WaitPiece.cut Λ d s ∈ ps → s = Real.exp (-(Λ * d))`
* `S`, `X`, `H`, `Γ`: the signature, the states, the people, the goals
* `hG`: `G` is well formed; `hcut`: at the moves of `G` every cut piece `cut Λ d s` of a charged
  sequence has the survival probability `s = e^(−Λ d)`
* `P`: the specification (its discounts are not read); `hA`, `hσ`: its behaviours are policies of
  `G`
* `hH`, `hR`: the rates are not negative

The result is the agreement of the two forms with these discounts. -/
theorem agreement_laws {G : EventGameForm S X ℝ (WaitLaw ℝ)} (hG : G.WF)
    (hcut : ∀ m, G.IsMove m → ∀ ps, (G.hold m).Charges ps → ∀ Λ d s, WaitPiece.cut Λ d s ∈ ps →
      s = Real.exp (-(Λ * d)))
    (P : PowerSpec S X (WaitLaw ℝ) H Γ) (hA : ∀ h g, (P.aim h g).IsPolicyAtDraws G)
    (hσ : P.play.IsPolicyAtDraws G) {ωH ωR : ℝ} (hH : 0 ≤ ωH) (hR : 0 ≤ ωR) :
    Agreement G (G.toKernelForm.mapLaw WaitLaw.toProb)
      (P.withDisc (fun l => l.discount ωH fun d => Real.exp (-(ωH * d)))
        fun l => l.discount ωR fun d => Real.exp (-(ωR * d)))
      (P.withDisc (laplaceWeight ωH) (laplaceWeight ωR)) := by
  set P₁ := P.withDisc (D' := WaitLaw ℝ) (fun l => l.discount ωH fun d => Real.exp (-(ωH * d)))
    fun l => l.discount ωR fun d => Real.exp (-(ωR * d)) with hP₁
  set P₂ := P.withDisc (laplaceWeight ωH) (laplaceWeight ωR) with hP₂
  have key := agreement hG P₁ hA hσ
  have hK : G.toKernelForm.WF := EventGameForm.toKernelForm_wf hG
  have hrk : Measurable G.toKernelForm.rank := Measurable.of_discrete
  have hw : ∀ {ω : ℝ}, 0 ≤ ω → ∀ {σ : StatePolicy S X ℝ}, σ.IsPolicyAtDraws G → ∀ x,
      ∀ᵐ m ∂(G.toKernelForm.moveLaw σ x), laplaceWeight ω (WaitLaw.toProb (G.hold m))
        = (G.hold m).discount ω fun d => Real.exp (-(ω * d)) := by
    intro ω hω σ hσ' x
    refine G.toKernelForm.ae_moveLaw_of_forAEMove hσ'.onMenu
      ((EventGameForm.forAEMove_toKernelForm_iff hG).2 fun m hm => ?_)
      (Set.to_countable _).measurableSet x
    have hl : (G.hold m).WF := hG.hold_wf m hm
    show ∫ t, Real.exp (-(ω * (t : ℝ))) ∂((G.hold m).toProb : Measure ℝ≥0) = _
    rw [WaitLaw.toProb_coe hl]
    exact WaitLaw.laplaceWeight_toMeasure hl (hcut m hm) hω
  have hC : (G.toKernelForm.mapLaw WaitLaw.toProb).powerCap P₂ = G.toKernelForm.powerCap P₁ := by
    funext h g x
    have h1 := G.toKernelForm.linValue_congr_ae hK.rank_lt (hA h g).onMenu hrk
      (w := fun m => laplaceWeight ωH (WaitLaw.toProb (G.hold m)))
      (w' := G.weight P₁.discH)
      (cm := fun m => if G.toKernelForm.hit (P.target h g) m then 1 else 0)
      (κ := fun m => if G.toKernelForm.hit (P.target h g) m then 0 else 1)
      (fun x => (hw hH (hA h g) x).mono fun m hm => ⟨hm, rfl, rfl⟩) (P.capEnd h g)
    show (if P.target h g x then 1 else _) = (if P.target h g x then 1 else _)
    exact congrArg (fun v => if P.target h g x then (1 : ℝ) else v) (congrFun h1 x)
  have hL : (G.toKernelForm.mapLaw WaitLaw.toProb).powerLow P₂ = G.toKernelForm.powerLow P₁ := by
    refine G.toKernelForm.linValue_congr_ae hK.rank_lt hσ.onMenu hrk
      (fun x => (hw hR hσ x).mono fun m hm => ⟨rfl, ?_, hm⟩) P.lowEnd
    show P₂.stayOf _ _ m = P₁.stayOf _ _ m
    rw [hC]
    exact congrArg (fun v => P.κ * (1 - v) * _) hm
  exact {
    terminal := key.terminal
    move := key.move
    path := fun σ h n x => by rw [KernelForm.pathLaw_mapLaw]; exact key.path σ h n x
    linear := key.linear
    capability := fun h g => by rw [hC]; exact key.capability h g
    count := fun h x => by rw [hC]; exact key.count h x
    individual := fun h x => by rw [hC]; exact key.individual h x
    present := fun x => by rw [hC]; exact key.present x
    low := fun x => by rw [hL]; exact key.low x
    long := fun x => by
      rw [KernelForm.powerLong, hL]
      exact key.long x }

end

end SafeAgents
