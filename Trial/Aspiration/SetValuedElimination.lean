import SafeAgents.Aspiration.SetValued

/-!
# Elimination for rank-local set-valued recursions

`SetElim.expand` expands a step through eliminated states until it reaches retained states, where
it uses the supplied candidate values.  `SetElim.value` solves the resulting recursion on the
subtype of retained states.  The main theorem says that this eliminated recursion has exactly the
restriction of the original fixed point as its unique solution.  Taking the value type to be
`Set V` gives elimination for the feasibility sets of `SetSpec`; no policy or convex-hull
characterisation is used.
-/

namespace SafeAgents.Aspiration.SetElim

variable {X β : Type}

/-- Expand a rank-local step through the states in `Z`, using `w` at every retained state. -/
def expand (rank : X → ℕ) (F : X → (X → β) → β) (Z : Set X)
    [DecidablePred (· ∈ Z)] (w : X → β) : X → β :=
  rankFix rank (fun x rec => F x (fun y => if y ∈ Z then rec y else w y)) w

/-- The one-step equation for expansion through eliminated states. -/
theorem expand_eq {rank : X → ℕ} {F : X → (X → β) → β} (hF : RankLocal rank F)
    (Z : Set X) [DecidablePred (· ∈ Z)] (w : X → β) (x : X) :
    expand rank F Z w x = F x (fun y => if y ∈ Z then expand rank F Z w y else w y) := by
  apply rankFix_eq (F := fun x rec => F x (fun y => if y ∈ Z then rec y else w y)) ?_ w x
  intro x rec rec' h
  apply hF x
  intro y hy
  by_cases hyZ : y ∈ Z <;> simp [hyZ, h y hy]

/-- Expansion at `x` depends on retained candidate values only below the rank of `x`. -/
theorem expand_congr {rank : X → ℕ} {F : X → (X → β) → β} (hF : RankLocal rank F)
    (Z : Set X) [DecidablePred (· ∈ Z)] (x : X) (w w' : X → β)
    (h : ∀ y, y ∉ Z → rank y < rank x → w y = w' y) :
    expand rank F Z w x = expand rank F Z w' x := by
  induction hn : rank x using Nat.strong_induction_on generalizing x w w' with
  | _ n ih =>
    rw [expand_eq hF, expand_eq hF]
    apply hF x
    intro y hy
    by_cases hyZ : y ∈ Z
    · simp only [hyZ, ↓reduceIte]
      apply ih (rank y) (hn ▸ hy) y w w' ?_ rfl
      intro z hz hzy
      exact h z hz (lt_trans hzy hy)
    · simp only [hyZ, ↓reduceIte]
      exact h y hyZ hy

/-- If `v` is a fixed point and `w` agrees with it on retained states, expansion returns `v`. -/
theorem expand_eq_of_fixed {rank : X → ℕ} {F : X → (X → β) → β} (hF : RankLocal rank F)
    {v : X → β} (hv : ∀ x, v x = F x v) (Z : Set X) [DecidablePred (· ∈ Z)]
    (w : X → β) (hw : ∀ x, x ∉ Z → w x = v x) (x : X) :
    expand rank F Z w x = v x := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [expand_eq hF, hv x]
    apply hF x
    intro y hy
    by_cases hyZ : y ∈ Z
    · simp only [hyZ, ↓reduceIte]
      exact ih (rank y) (hn ▸ hy) y rfl
    · simp only [hyZ, ↓reduceIte]
      exact hw y hyZ

/-- Extend candidate values on retained states to all states, using `bot` on eliminated states. -/
def input (Z : Set X) [DecidablePred (· ∈ Z)] (bot : X → β)
    (w : {x // x ∉ Z} → β) : X → β :=
  fun x => if hx : x ∈ Z then bot x else w ⟨x, hx⟩

/-- One step of the eliminated recursion on the subtype of retained states. -/
def step (rank : X → ℕ) (F : X → (X → β) → β) (Z : Set X) [DecidablePred (· ∈ Z)]
    (bot : X → β) (x : {x // x ∉ Z}) (w : {x // x ∉ Z} → β) : β :=
  expand rank F Z (input Z bot w) x.1

/-- The eliminated one-step operator is rank-local. -/
theorem step_local {rank : X → ℕ} {F : X → (X → β) → β} (hF : RankLocal rank F)
    (Z : Set X) [DecidablePred (· ∈ Z)] (bot : X → β) :
    RankLocal (fun x : {x // x ∉ Z} => rank x.1) (step rank F Z bot) := by
  intro x w w' h
  apply expand_congr hF Z x.1
  intro y hy hyr
  simp only [input, dite_eq_right hy]
  exact h ⟨y, hy⟩ hyr

/-- The solution of the eliminated recursion on retained states. -/
def value (rank : X → ℕ) (F : X → (X → β) → β) (Z : Set X) [DecidablePred (· ∈ Z)]
    (bot : X → β) : {x // x ∉ Z} → β :=
  rankFix (fun x : {x // x ∉ Z} => rank x.1) (step rank F Z bot) (fun x => bot x.1)

/-- The defining equation of the eliminated recursion. -/
theorem value_eq {rank : X → ℕ} {F : X → (X → β) → β} (hF : RankLocal rank F)
    (Z : Set X) [DecidablePred (· ∈ Z)] (bot : X → β) (x : {x // x ∉ Z}) :
    value rank F Z bot x = step rank F Z bot x (value rank F Z bot) :=
  rankFix_eq (step_local hF Z bot) _ x

/-- Every solution of the eliminated recursion is its computed value. -/
theorem value_unique {rank : X → ℕ} {F : X → (X → β) → β} (hF : RankLocal rank F)
    (Z : Set X) [DecidablePred (· ∈ Z)] (bot : X → β) (w : {x // x ∉ Z} → β)
    (hw : ∀ x, w x = step rank F Z bot x w) : w = value rank F Z bot :=
  rankFix_unique (step_local hF Z bot) _ w hw

/-- **Elimination preserves the fixed point on retained states.**  The eliminated recursion is
solved only on `{x // x ∉ Z}`; eliminated states occur solely inside `expand`. -/
theorem value_eq_restrict {rank : X → ℕ} {F : X → (X → β) → β} (hF : RankLocal rank F)
    {v : X → β} (hv : ∀ x, v x = F x v) (Z : Set X) [DecidablePred (· ∈ Z)] (bot : X → β) :
    value rank F Z bot = fun x => v x.1 := by
  symm
  refine rankFix_unique (step_local hF Z bot) _ _ ?_
  intro x
  symm
  change expand rank F Z (input Z bot (fun y => v y.1)) x.1 = v x.1
  apply expand_eq_of_fixed hF hv
  intro y hy
  simp [input, hy]

/-- For a linear step, expansion is the existing eliminated constant plus the expectation under
the existing first-arrival kernel.  This identifies the generic construction with the core's Schur
complement. -/
theorem expand_linStep {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    {rank : X → ℕ} {c : X → V} {k : Kern K X X} (hk : RankDecreasing rank k)
    (Z : Set X) [DecidablePred (· ∈ Z)] (w : X → V) (x : X) :
    expand rank (linStep c k) Z w x =
      elimConst rank c k Z x + (elimKernel rank k Z x).expect w := by
  induction hn : rank x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    have hE : elimConst rank c k Z x =
        c x + (k x).expect (fun y => if y ∈ Z then elimConst rank c k Z y else 0) := by
      rw [elimConst, linSolve_eq (restrictTo_rankDecreasing Z hk), expect_restrictTo]
    have hK : (elimKernel rank k Z x).expect w = (k x).expect fun y =>
        if y ∈ Z then (elimKernel rank k Z y).expect w else w y := by
      rw [elimKernel_eq Z hk x, Meas.expect_bind]
      apply Meas.expect_congr
      intro y hy
      by_cases hyZ : y ∈ Z <;> simp [hyZ]
    rw [expand_eq (linStep_local hk c), hE, hK]
    conv_rhs => rw [add_assoc, ← Meas.expect_add_fun]
    apply congrArg (fun z : V => c x + z)
    apply Meas.expect_congr
    intro y hy
    by_cases hyZ : y ∈ Z
    · simp only [hyZ, ↓reduceIte]
      exact ih (rank y) (hn ▸ hk x y hy) y rfl
    · simp [hyZ]

/-- On linear systems, the generic eliminated fixed point is exactly the core's eliminated
solution on the retained subtype. -/
theorem value_linStep {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    {rank : X → ℕ} {c : X → V} {k : Kern K X X} (hk : RankDecreasing rank k)
    (Z : Set X) [DecidablePred (· ∈ Z)] (bot : X → V) :
    value rank (linStep c k) Z bot =
      linSolve (fun x : {x // x ∉ Z} => rank x.1) (fun x => elimConst rank c k Z x.1)
        (fun x => (elimKernel rank k Z x.1).subtypeDomain (· ∉ Z)) := by
  rw [value_eq_restrict (linStep_local hk c) (fun x => linSolve_eq hk c x) Z bot]
  exact (elimination_subtype Z hk c).symm

end SafeAgents.Aspiration.SetElim

namespace SafeAgents.Aspiration

open EventGameForm

variable {S : GameSig} {X K D V : Type} [Field K] [LinearOrder K]
  [AddCommGroup V] [Module K V] {G : EventGameForm S X K D}

/-- The feasibility recursion after eliminating `Z`, computed on the retained-state subtype. -/
noncomputable def SetSpec.eliminatedFeas (P : SetSpec G V) (Z : Set X)
    [DecidablePred (· ∈ Z)] (bot : X → Set V) : {x // x ∉ Z} → Set V :=
  SetElim.value G.rank P.stages.step Z bot

/-- **Set-valued elimination is exact.**  Under the rank and menu hypotheses of the original
feasibility recursion, the eliminated feasibility family is the restriction of `P.feas`. -/
theorem SetSpec.eliminatedFeas_eq (P : SetSpec G V) (hG : G.RankLaw) (hσ : P.σ.OnMenu G)
    (Z : Set X) [DecidablePred (· ∈ Z)] (bot : X → Set V) :
    P.eliminatedFeas Z bot = fun x => P.feas x.1 := by
  apply SetElim.value_eq_restrict (Staged.step_local hG (P.stages_local hσ))
  intro x
  exact Staged.value_eq hG (P.stages_local hσ) (fun _ => ∅) x

/-- The eliminated feasibility set at one retained state is the original feasibility set. -/
theorem SetSpec.eliminatedFeas_apply (P : SetSpec G V) (hG : G.RankLaw) (hσ : P.σ.OnMenu G)
    (Z : Set X) [DecidablePred (· ∈ Z)] (bot : X → Set V) (x : {x // x ∉ Z}) :
    P.eliminatedFeas Z bot x = P.feas x.1 :=
  congrFun (P.eliminatedFeas_eq hG hσ Z bot) x

end SafeAgents.Aspiration
