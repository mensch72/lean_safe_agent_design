import Trial.Measurable.Form

/-!
# Values of the measurable layer: a linear metric is measurable in the state (task 2.11)

Proof of `KernelForm.measurable_linValue` of `Trial/Measurable/Stated.lean` (specification
`notes/measurable-layer.md`, Section 6.5), under its name. The proof is
`KernelForm.measurable_linValue_of_rank`: the iterates of the one-step operator are measurable
(the integral against a kernel of a measurable function is measurable in the source), and the
value is the iterate of the fuel `rank x + 1`, a measurable choice among countably many
measurable functions. It uses of the hypotheses only the measurability of the rank, of `w`,
`cm`, `κ` and `cont`: neither the bounds nor the measurability of the policy.
-/

namespace SafeAgents

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace KernelForm

variable {S : GameSig} {X D : Type} [MeasurableSpace X] (G : KernelForm S X D)
  [Countable S.E] [Countable S.A]

/-- the one-step operator of a linear metric keeps measurability in the state

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `σ`: the state policy
* `w`: the weight of each move
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hw`, `hcm`, `hκ`, `hcont`: `w`, `cm`, `κ` and `cont` are measurable
* `v`: the value passed on
* `hv`: `v` is measurable

The result is the measurability of `x ↦ G.linOp w σ cm κ cont x v`. -/
theorem measurable_linOp (σ : StatePolicy S X ℝ) {w cm κ : Move S X → ℝ} {cont : X → ℝ}
    (hw : Measurable w) (hcm : Measurable cm) (hκ : Measurable κ) (hcont : Measurable cont)
    {v : X → ℝ} (hv : Measurable v) : Measurable fun x => G.linOp w σ cm κ cont x v := by
  classical
  have hg : Measurable fun m : Move S X => w m • (cm m + κ m • v m.dst) :=
    hw.smul (hcm.add (hκ.smul (hv.comp Move.measurable_dst)))
  have hint : Measurable fun x => ∫ m, w m • (cm m + κ m • v m.dst) ∂(G.moveLaw σ x) :=
    (hg.stronglyMeasurable.integral_kernel (κ := G.moveLaw σ)).measurable
  exact (Measurable.ite G.measurableSet_isTerminal hcont measurable_const).add hint

/-- **a linear metric with measurable data and a measurable rank is measurable in the state**

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `hr`: the rank is measurable
* `σ`: the state policy
* `w`: the weight of each move
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hw`, `hcm`, `hκ`, `hcont`: `w`, `cm`, `κ` and `cont` are measurable

The result is the measurability of `G.linValue w σ cm κ cont`. -/
theorem measurable_linValue_of_rank (hr : Measurable G.rank) (σ : StatePolicy S X ℝ)
    {w cm κ : Move S X → ℝ} {cont : X → ℝ} (hw : Measurable w) (hcm : Measurable cm)
    (hκ : Measurable κ) (hcont : Measurable cont) : Measurable (G.linValue w σ cm κ cont) := by
  have hn : ∀ n, Measurable (rankRec (G.linOp w σ cm κ cont) 0 n) := by
    intro n
    induction n with
    | zero => exact measurable_const
    | succ n ih =>
      show Measurable fun x => G.linOp w σ cm κ cont x (rankRec (G.linOp w σ cm κ cont) 0 n)
      exact G.measurable_linOp σ hw hcm hκ hcont ih
  have hp : Measurable fun p : X × ℕ => rankRec (G.linOp w σ cm κ cont) 0 (p.2 + 1) p.1 :=
    measurable_from_prod_countable_left fun n => hn (n + 1)
  have hcomp := hp.comp (measurable_id.prodMk hr)
  have heq : G.linValue w σ cm κ cont
      = (fun p : X × ℕ => rankRec (G.linOp w σ cm κ cont) 0 (p.2 + 1) p.1) ∘ fun x =>
        (x, G.rank x) := rfl
  rw [heq]
  exact hcomp

-- The statement is kept as reviewed; the proof does not use `hσm`, `hb` and `hc`.
set_option linter.unusedVariables false in
/-- a linear metric with measurable bounded data is measurable in the state

* `S`, `X`, `D`: the signature, the states and the laws of waiting times
* `[MeasurableSpace X]`: the σ-algebra on the states
* `G`: the measurable form
* `[Countable S.E]`, `[Countable S.A]`: countable event types and actions
* `[MeasurableSpace D]`: the σ-algebra on the laws
* `[IsSFiniteKernel G.pre]`, `[IsSFiniteKernel G.landKernel]`: the kernels are s-finite
* `hd`: the data of `G` that are not kernels are measurable
* `σ`: the state policy
* `hσm`: the weights of `σ` are measurable
* `w`: the weight of each move
* `cm`: the contribution of each move
* `κ`: the factor of each move
* `cont`: the continuation value at terminal states
* `hw`, `hcm`, `hκ`, `hcont`: `w`, `cm`, `κ` and `cont` are measurable
* `C`: a common bound
* `hb`: `|w|`, `|cm|` and `|κ|` are at most `C` at every move
* `hc`: `|cont|` is at most `C` at every state

The result is the measurability of `G.linValue w σ cm κ cont`.  `measurable_linValue_of_rank` is
stronger: it does without `hσm`, `hb` and `hc`, and of `hd` it needs only the measurable rank. -/
theorem measurable_linValue [MeasurableSpace D] [IsSFiniteKernel G.pre]
    [IsSFiniteKernel G.landKernel] (hd : G.MeasurableData) {σ : StatePolicy S X ℝ}
    (hσm : σ.MeasurableIn) {w cm κ : Move S X → ℝ} {cont : X → ℝ} (hw : Measurable w)
    (hcm : Measurable cm) (hκ : Measurable κ) (hcont : Measurable cont) (C : ℝ)
    (hb : ∀ m, |w m| ≤ C ∧ |cm m| ≤ C ∧ |κ m| ≤ C) (hc : ∀ x, |cont x| ≤ C) :
    Measurable (G.linValue w σ cm κ cont) :=
  G.measurable_linValue_of_rank hd.rank σ hw hcm hκ hcont

end KernelForm

end SafeAgents

section
open SafeAgents
#print axioms KernelForm.measurable_linValue
end
