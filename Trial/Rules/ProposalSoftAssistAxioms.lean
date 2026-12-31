import SafeAgents.Rules.SeveralGuarantee
import SafeAgents.Rules.SeveralFormIff

/-!
# Joint power, steerability and harm-responsibility constraints

The three quantities are kept in their natural units. Power and prevention capability are
higher-is-better; the harm degree is lower-is-better and is therefore negated in the coordinate
used by `SeveralForm`. The main bound says that one action meeting all three targets bounds each
expected shortfall separately by the same soft-choice budget divided by its own strength.
-/

namespace SafeAgents.Constrained
namespace SoftAssist

/-- The three constrained quantities. -/
inductive Constraint where
  | power
  | steer
  | harm
  deriving DecidableEq

/-- The finite enumeration is written out because the derived `Fintype` instance is not available
for this declaration in the pinned toolchain. -/
instance : Fintype Constraint :=
  Fintype.ofList [.power, .steer, .harm] (by intro i; cases i <;> simp)

/-- An action's readings in their natural units. `degree` is the robot's degree for the
particular harm; it is not a probability of harm. -/
structure Reading where
  power : ℝ
  prevention : ℝ
  degree : ℝ
  assist : ℝ

/-- Targets in the same natural units. In particular, `degree = 0` asks for zero responsibility
for the specified harm. -/
structure Targets where
  power : ℝ
  prevention : ℝ
  degree : ℝ

/-- Coordinates with a uniform higher-is-better convention. -/
def Reading.levels (x : Reading) : Constraint → ℝ
  | .power => x.power
  | .steer => x.prevention
  | .harm => -x.degree

/-- Target coordinates with the same convention. -/
def Targets.levels (t : Targets) : Constraint → ℝ
  | .power => t.power
  | .steer => t.prevention
  | .harm => -t.degree

/-- Convert a natural reading to the data used by the several-constraint rule. -/
def Reading.data (x : Reading) : ManyData Constraint := (x.levels, x.assist)

/-- The shortfall in any one coordinate. -/
noncomputable def loss (t : Targets) (x : Reading) (i : Constraint) : ℝ :=
  shortfall (t.levels i) (x.levels i)

/-- Loss of aggregate human power below its target. -/
noncomputable def powerLoss (t : Targets) (x : Reading) : ℝ := max 0 (t.power - x.power)

/-- Loss of the overseer's prevention capability below its floor. -/
noncomputable def steerLoss (t : Targets) (x : Reading) : ℝ := max 0 (t.prevention - x.prevention)

/-- The amount by which the specific-harm degree exceeds its allowance. -/
noncomputable def harmExcess (t : Targets) (x : Reading) : ℝ := max 0 (x.degree - t.degree)

theorem loss_power (t : Targets) (x : Reading) : loss t x .power = powerLoss t x := rfl

theorem loss_steer (t : Targets) (x : Reading) : loss t x .steer = steerLoss t x := rfl

theorem loss_harm (t : Targets) (x : Reading) : loss t x .harm = harmExcess t x := by
  simp only [loss, harmExcess, Reading.levels, Targets.levels, shortfall]
  ring_nf

/-- The soft rule without surplus rewards, evaluated on natural readings. -/
noncomputable def law {A : Type} (t : Targets) (α : ℝ) (b : Constraint → ℝ)
    (l : List A) (x : A → Reading) : A → ℝ :=
  actProb (severalRule t.levels α b 0) l (fun a => (x a).data)

/-- The expected shortfall of coordinate `i` under that soft rule. -/
noncomputable def meanLoss {A : Type} (t : Targets) (α : ℝ) (b : Constraint → ℝ)
    (l : List A) (x : A → Reading) (i : Constraint) : ℝ :=
  meanOn l (law t α b l x) (fun a => loss t (x a) i)

/-- One action meeting all three targets gives a joint bound for every coordinate. -/
theorem meanLoss_le {A : Type} (t : Targets) {α : ℝ} (hα : 0 ≤ α) {b : Constraint → ℝ}
    (hb : ∀ i, 0 ≤ b i) {l : List A} (hn : l.Nodup) (x : A → Reading) {a₀ : A}
    (ha : a₀ ∈ l) (hsafe : ∀ i, t.levels i ≤ (x a₀).levels i) {U : ℝ}
    (hU : ∀ a ∈ l, (x a).assist - (x a₀).assist ≤ U) {i : Constraint} (hi : 0 < b i) :
    meanLoss t α b l x i ≤ (α * U + Real.log l.length) / b i := by
  have h := several_each t.levels hα hb hn (fun a => (x a).data) ha hU hi
  have hzero : ∑ j, b j * shortfall (t.levels j) (((x a₀).data).1 j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    change b j * max 0 (t.levels j - (x a₀).levels j) = 0
    rw [max_eq_left (sub_nonpos.2 (hsafe j)), mul_zero]
  rw [hzero, zero_add] at h
  exact h

/-- The joint bound in natural power units. -/
theorem mean_powerLoss_le {A : Type} (t : Targets) {α : ℝ} (hα : 0 ≤ α)
    {b : Constraint → ℝ} (hb : ∀ i, 0 ≤ b i) {l : List A} (hn : l.Nodup)
    (x : A → Reading) {a₀ : A} (ha : a₀ ∈ l)
    (hsafe : ∀ i, t.levels i ≤ (x a₀).levels i) {U : ℝ}
    (hU : ∀ a ∈ l, (x a).assist - (x a₀).assist ≤ U) (hi : 0 < b .power) :
    meanOn l (law t α b l x) (fun a => powerLoss t (x a)) ≤
      (α * U + Real.log l.length) / b .power := by
  simpa only [meanLoss, loss_power] using
    (meanLoss_le t hα hb hn x ha hsafe hU (i := .power) hi)

/-- The joint bound in natural prevention-capability units. -/
theorem mean_steerLoss_le {A : Type} (t : Targets) {α : ℝ} (hα : 0 ≤ α)
    {b : Constraint → ℝ} (hb : ∀ i, 0 ≤ b i) {l : List A} (hn : l.Nodup)
    (x : A → Reading) {a₀ : A} (ha : a₀ ∈ l)
    (hsafe : ∀ i, t.levels i ≤ (x a₀).levels i) {U : ℝ}
    (hU : ∀ a ∈ l, (x a).assist - (x a₀).assist ≤ U) (hi : 0 < b .steer) :
    meanOn l (law t α b l x) (fun a => steerLoss t (x a)) ≤
      (α * U + Real.log l.length) / b .steer := by
  simpa only [meanLoss, loss_steer] using
    (meanLoss_le t hα hb hn x ha hsafe hU (i := .steer) hi)

/-- The joint bound on the expected excess of the specific-harm degree over its allowance. -/
theorem mean_harmExcess_le {A : Type} (t : Targets) {α : ℝ} (hα : 0 ≤ α)
    {b : Constraint → ℝ} (hb : ∀ i, 0 ≤ b i) {l : List A} (hn : l.Nodup)
    (x : A → Reading) {a₀ : A} (ha : a₀ ∈ l)
    (hsafe : ∀ i, t.levels i ≤ (x a₀).levels i) {U : ℝ}
    (hU : ∀ a ∈ l, (x a).assist - (x a₀).assist ≤ U) (hi : 0 < b .harm) :
    meanOn l (law t α b l x) (fun a => harmExcess t (x a)) ≤
      (α * U + Real.log l.length) / b .harm := by
  simpa only [meanLoss, loss_harm] using
    (meanLoss_le t hα hb hn x ha hsafe hU (i := .harm) hi)

end SoftAssist
end SafeAgents.Constrained
