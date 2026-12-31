import Trial.Rules.TeamTieBreak
import Trial.Rules.RoughTables

/-!
# Two plans-ahead behaviours with different payments

With zero assistance and present-goal weights, `Team.ownWish` is zero.  The
score therefore does not depend on the payment.  If lottery costs and account
values are zero too, every payment within the current accounts is affordable.
We use this to turn one plans-ahead behaviour into two with different payments.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

namespace Team

namespace PaymentTie

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}

/-- Zero value for every account. -/
def zeroU (Rb J : Type) : Rb → J → ℝ := fun _ _ => 0

/-- Zero cost for every lottery and account. -/
def zeroY (J ι Rb Act : Type) (St : ι → Type) :
    J → Sit ι St → Rb → (Act → ℝ) → ℝ := fun _ _ _ _ => 0

/-- Zero weight on assistance or on the present goal. -/
def zeroWeight (Rb : Type) : Rb → ℝ := fun _ => 0

variable [DecidableEq Act]

/-- Zero lottery costs satisfy the two `LotShares` conditions. -/
theorem lotShares_zero (d : Sit ι St → Rb → Act) :
    T.LotShares d (zeroY J ι Rb Act St) := by
  constructor
  · intro j s hs i C hC
    simpa [zeroY, hC] using (isCompact_lawsOn (T.menu s i).toList).isClosed
  · intro j s hs i
    simp [zeroY]

variable [Fintype Rb] [DecidableEq Rb]

omit [DecidableEq Act] in
/-- With zero weights, the wish used by the complete team rule is identically zero. -/
theorem ownWish_zero (d : Sit ι St → Rb → Act)
    (f : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ))
    (i : Rb) (m : Rb → J → ℕ) (s : Sit ι St) (k : J → ℕ) :
    T.ownWish (zeroWeight Rb) (zeroWeight Rb) d f i m s k = fun _ => 0 := by
  funext x
  simp [Team.ownWish, HierProposal.realWish, zeroWeight]

omit [DecidableEq Act] in
/-- Changing only payments preserves the complete rule when all weights, account
values, and lottery costs are zero. -/
theorem plansAhead_zero_payment_variant (d : Sit ι St → Rb → Act)
    {f g : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ)}
    (hf : T.PlansAhead (zeroU Rb J) (zeroY J ι Rb Act St)
      (zeroWeight Rb) (zeroWeight Rb) d f)
    (hlots : ∀ m s i, (g m s i).1 = (f m s i).1)
    (hpay : ∀ m s i j, (g m s i).2 j ≤ m i j) :
    T.PlansAhead (zeroU Rb J) (zeroY J ι Rb Act St)
      (zeroWeight Rb) (zeroWeight Rb) d g := by
  unfold Team.PlansAhead Team.Plans at hf ⊢
  simp only [ownWish_zero] at hf ⊢
  intro m s hs i
  refine ⟨⟨?_, ?_, hpay m s i⟩, ?_⟩
  · rw [hlots]
    exact (hf m s hs i).1.1
  · intro j
    simp [zeroY, zeroU]
  · intro r hr k hk hkm
    rw [hlots]
    exact (hf m s hs i).2 r hr k (by simp [zeroY, zeroU]) hkm

/-- Under the hypotheses of `exists_plansAhead`, zero weights and zero costs
leave at least two complete-rule behaviours whenever some account is nonempty.
The two behaviours have the same lotteries; one pays nothing and the other
spends all current accounts. -/
theorem exists_two_plansAhead_zero [Fintype J]
    (hT : T.Ok) (d : Sit ι St → Rb → Act)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s)
    (m : Rb → J → ℕ) (s : Sit ι St)
    (i : Rb) (j : J) (hm : 0 < m i j) :
    ∃ f g : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ),
      T.PlansAhead (zeroU Rb J) (zeroY J ι Rb Act St)
          (zeroWeight Rb) (zeroWeight Rb) d f ∧
      T.PlansAhead (zeroU Rb J) (zeroY J ι Rb Act St)
          (zeroWeight Rb) (zeroWeight Rb) d g ∧
      (f m s i).2 j = 0 ∧ (g m s i).2 j = m i j ∧ f ≠ g := by
  obtain ⟨f, hf⟩ := exists_plansAhead (T := T) (u := zeroU Rb J)
    (y := zeroY J ι Rb Act St) (d := d) hT (lotShares_zero (T := T) d) hd
    (by simp [zeroU]) (zeroWeight Rb) (zeroWeight Rb)
  let f₀ : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ) :=
    fun m' s' i' => ((f m' s' i').1, fun _ => 0)
  let f₁ : (Rb → J → ℕ) → Sit ι St → Rb → (Act → ℝ) × (J → ℕ) :=
    fun m' s' i' => ((f m' s' i').1, m' i')
  have hf₀ : T.PlansAhead (zeroU Rb J) (zeroY J ι Rb Act St)
      (zeroWeight Rb) (zeroWeight Rb) d f₀ :=
    plansAhead_zero_payment_variant d hf (fun _ _ _ => rfl) (fun _ _ _ _ => Nat.zero_le _)
  have hf₁ : T.PlansAhead (zeroU Rb J) (zeroY J ι Rb Act St)
      (zeroWeight Rb) (zeroWeight Rb) d f₁ :=
    plansAhead_zero_payment_variant d hf (fun _ _ _ => rfl) (fun _ _ _ _ => le_rfl)
  refine ⟨f₀, f₁, hf₀, hf₁, rfl, rfl, ?_⟩
  intro heq
  have hp := congrArg (fun z => (z m s i).2 j) heq
  dsimp [f₀, f₁] at hp
  omega

/-! ### A finite one-step team -/

namespace Finite

/-- The number of transitions left: one at `false`, none at `true`. -/
def left : Bool → ℕ
  | false => 1
  | true => 0

/-- Both actions are available to the sole robot. -/
def turn (_ : Bool) (_ : Unit) : Finset Bool := Finset.univ

/-- Every transition ends at the terminal state `true`. -/
noncomputable def law (_ : Bool) (_ : Unit → Bool) : Meas ℝ Bool := Meas.pure true

/-- A two-state hierarchy with one transition. -/
noncomputable def hier : OpenHier Unit Unit (Unit → Bool) Unit (Pile.One Bool) :=
  Pile.plain true left (fun x => Fintype.piFinset (turn x)) law

/-- The sole robot has both actions in every situation. -/
def menu (_ : Sit Unit (Pile.One Bool)) (_ : Unit) : Finset Bool := Finset.univ

/-- The default action is `false`. -/
def defaultPlan (_ : Sit Unit (Pile.One Bool)) (_ : Unit) : Bool := false

/-- One robot, two actions, two underlying states, and only a harm constraint. -/
noncomputable def team : Team Unit Unit Unit Bool Unit Unit Unit Unit (Pile.One Bool) where
  hier := hier
  menu := menu
  own _ := Pile.onlyHarm hier true (fun _ => false)
  strengths _ := ⟨0, 0, fun _ => 0, 0, 0⟩

/-- The one-step hierarchy is lawful. -/
theorem hier_ok : hier.Ok := by
  unfold hier
  apply Pile.plain_ok (dead := true) (left := left)
    (menu := fun x => Fintype.piFinset (turn x)) (law := law)
  · rfl
  · intro x hx
    exact Fintype.piFinset_nonempty.2 fun i => ⟨false, Finset.mem_univ _⟩
  · intro x hx a ha y hy
    cases x with
    | false =>
        have hy' : y = true := by
          change y ∈ (Meas.pure true : Meas ℝ Bool).support at hy
          rw [Meas.pure, Finsupp.support_single _ one_ne_zero] at hy
          exact Finset.mem_singleton.1 hy
        subst y
        decide
    | true => exact (hx rfl).elim

/-- The finite team satisfies all the laws needed by `exists_plansAhead`. -/
theorem team_ok : team.Ok where
  hier := hier_ok
  robot _ := Pile.onlyHarm_ok hier_ok (fun _ => false)
  menu s hs := by
    obtain ⟨x, up, hx, rfl⟩ := Pile.plain_moves hs
    rfl

/-- The default plan is on every moving menu. -/
theorem defaultPlan_mem (s : Sit Unit (Pile.One Bool)) (hs : team.hier.Moves s) :
    defaultPlan s ∈ team.hier.base.menuAt s := by
  rw [team_ok.menu s hs]
  exact Fintype.mem_piFinset.2 fun _ => Finset.mem_univ _

/-- The initial state of the finite team. -/
def start : Sit Unit (Pile.One Bool) := Pile.sit false

/-- The robots really move at the initial state. -/
theorem start_moves : team.hier.Moves start := by
  unfold start team hier
  apply Pile.sit_moves (dead := true) (left := left)
    (menu := fun x => Fintype.piFinset (turn x)) (law := law)
  decide

/-- **A finite counterexample to payment uniqueness.** At a genuine moving
state, the complete team rule has two behaviours. They have the same lotteries,
but at the initial accounts the first pays `0` and the second pays `1` in the
sole account. -/
theorem two_plansAhead_different_payments :
    team.hier.Moves start ∧
    ∃ f g : (Unit → Unit → ℕ) → Sit Unit (Pile.One Bool) → Unit →
        (Bool → ℝ) × (Unit → ℕ),
      team.PlansAhead (zeroU Unit Unit) (zeroY Unit Unit Unit Bool (Pile.One Bool))
          (zeroWeight Unit) (zeroWeight Unit) defaultPlan f ∧
      team.PlansAhead (zeroU Unit Unit) (zeroY Unit Unit Unit Bool (Pile.One Bool))
          (zeroWeight Unit) (zeroWeight Unit) defaultPlan g ∧
      (f (fun _ _ => 1) start ()).2 () = 0 ∧
      (g (fun _ _ => 1) start ()).2 () = 1 ∧ f ≠ g := by
  refine ⟨start_moves, ?_⟩
  obtain ⟨f, g, hf, hg, h0, h1, hne⟩ :=
    exists_two_plansAhead_zero (T := team) (J := Unit) team_ok defaultPlan
      defaultPlan_mem (fun _ _ => 1) start () () (by decide)
  exact ⟨f, g, hf, hg, h0, h1, hne⟩

end Finite

end PaymentTie

end Team

end SafeAgents
