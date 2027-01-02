import Trial.Rules.HierTeamDegree
import Trial.Rules.RoughTables

/-!
# Hard account limits for a whole team play

The soft account rule already has a unique behaviour and a three-part promise.  This file proves
the corresponding hard-limit results: affordable soft choices exist independently for each robot,
their actual spending keeps all three accounts, and the same whole-play power, steering and harm
bounds follow.  Two free arrangements can give different hard-limit behaviours, so uniqueness is
false in general.
-/

namespace SafeAgents.TeamCoveredWhole

open Hierarchy Constrained Finset
open OpenHier (keepTo)

variable {H A Rb Act B Γ Θ ι J : Type} {St : ι → Type}
  {T : Team H A Rb Act B Γ Θ ι St}
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Act]

/-- The actions of one robot that its present accounts can pay for. -/
noncomputable def affordable (T : Team H A Rb Act B Γ Θ ι St)
    (y : J → Sit ι St → Rb → Act → ℝ) (i : Rb) (m : J → ℝ) (s : Sit ι St) : Finset Act := by
  classical
  exact (T.menu s i).filter fun x => ∀ j, y j s i x ≤ m j

/-- A soft choice among exactly the actions that one robot's accounts can pay for. -/
noncomputable def coveredChoice (T : Team H A Rb Act B Γ Θ ι St)
    (y : J → Sit ι St → Rb → Act → ℝ)
    (σ : Rb → (J → ℝ) → Sit ι St → Act → ℝ)
    (i : Rb) (m : J → ℝ) (s : Sit ι St) (x : Act) : ℝ :=
  (boltz (affordable T y i m s).toList (σ i m s)).toFinsupp x

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- The affordable soft choice is a probability on the robot's whole menu. -/
theorem coveredChoice_laws {y : J → Sit ι St → Rb → Act → ℝ}
    {σ : Rb → (J → ℝ) → Sit ι St → Act → ℝ}
    (hy : ∀ s, T.hier.Moves s → ∀ i, ∃ x ∈ T.menu s i, ∀ j, y j s i x ≤ 0)
    {i : Rb} {m : J → ℝ} (hm : ∀ j, 0 ≤ m j) {s : Sit ι St} (hs : T.hier.Moves s) :
    coveredChoice T y σ i m s ∈ lawsOn (T.menu s i).toList := by
  classical
  obtain ⟨a, ha, h0⟩ := hy s hs i
  have ha' : a ∈ affordable T y i m s := by
    simp only [affordable, Finset.mem_filter]
    exact ⟨ha, fun j => (h0 j).trans (hm j)⟩
  have h1 := boltz_mem (l := (affordable T y i m s).toList)
    (fun h => absurd (Finset.toList_eq_nil.1 h)
      (Finset.nonempty_iff_ne_empty.1 ⟨a, ha'⟩)) (Finset.nodup_toList _) (σ i m s)
  have h2 : ∀ x, x ∉ affordable T y i m s → coveredChoice T y σ i m s x = 0 :=
    fun x hx => boltz_apply_out _ fun h' => hx (Finset.mem_toList.1 h')
  refine ⟨h1.1, fun x hx => h2 x fun h' => ?_, ?_⟩
  · apply hx
    rw [Finset.mem_toList]
    exact (Finset.mem_filter.1 (by simpa only [affordable] using h')).1
  · have h3 := h1.2.2
    rw [Finset.sum_map_toList] at h3 ⊢
    exact (Finset.sum_subset (fun x hx =>
      (Finset.mem_filter.1 (by simpa only [affordable] using hx)).1)
      (fun x _ hx => h2 x (by simpa only [affordable] using hx))).symm.trans h3

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- An unaffordable action has zero probability under the affordable soft choice. -/
theorem coveredChoice_eq_zero_of_not_affordable {y : J → Sit ι St → Rb → Act → ℝ}
    {σ : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {i : Rb} {m : J → ℝ} {s : Sit ι St} {x : Act}
    (hx : x ∉ affordable T y i m s) : coveredChoice T y σ i m s x = 0 := by
  classical
  exact boltz_apply_out _ fun h => hx (Finset.mem_toList.1 h)

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- On an affordable action the choice has the explicit Boltzmann form. -/
theorem coveredChoice_apply {y : J → Sit ι St → Rb → Act → ℝ}
    {σ : Rb → (J → ℝ) → Sit ι St → Act → ℝ} {i : Rb} {m : J → ℝ} {s : Sit ι St} {x : Act}
    (hx : x ∈ affordable T y i m s) :
    coveredChoice T y σ i m s x = Real.exp (σ i m s x) /
      ∑ c ∈ affordable T y i m s, Real.exp (σ i m s c) := by
  classical
  rw [coveredChoice, boltz_apply (Finset.nodup_toList _) _ (Finset.mem_toList.2 hx)]
  exact congrArg _ (Finset.sum_map_toList _ _)

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- If every robot has a free action, affordable soft choices form a hard-limit behaviour. -/
theorem exists_covered {y : J → Sit ι St → Rb → Act → ℝ}
    (hy : ∀ s, T.hier.Moves s → ∀ i, ∃ x ∈ T.menu s i, ∀ j, y j s i x ≤ 0)
    (σ : Rb → (J → ℝ) → Sit ι St → Act → ℝ) :
    ∃ q, T.Covered y q ∧ ∀ i m s, (∀ j, 0 ≤ m j) → T.hier.Moves s →
      ∀ x ∈ T.menu s i, (∀ j, y j s i x ≤ m j) →
        q i m s x = Real.exp (σ i m s x) /
          ∑ c ∈ affordable T y i m s, Real.exp (σ i m s c) := by
  classical
  refine ⟨coveredChoice T y σ, ?_, ?_⟩
  · intro i m s hm hs
    refine ⟨coveredChoice_laws hy hm hs, ?_⟩
    intro x hx hne j
    by_contra h
    apply hne
    apply coveredChoice_eq_zero_of_not_affordable
    intro haff
    have haff' : x ∈ T.menu s i ∧ ∀ j, y j s i x ≤ m j := by
      simpa only [affordable, Finset.mem_filter] using haff
    exact h (haff'.2 j)
  · intro i m s hm hs x hx haff
    apply coveredChoice_apply
    simp only [affordable, Finset.mem_filter]
    exact ⟨hx, haff⟩

/-- A deterministic arrangement is a hard-limit behaviour when each arranged action is free. -/
noncomputable def planChoice (d : Sit ι St → Rb → Act) :
    Rb → (J → ℝ) → Sit ι St → Act → ℝ :=
  fun i _ s => sure (d s) i

omit [Fintype Rb] [DecidableEq Rb] in
/-- The deterministic arrangement satisfies every hard account limit. -/
theorem covered_planChoice {d : Sit ι St → Rb → Act} {y : J → Sit ι St → Rb → Act → ℝ}
    (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i)
    (hy : ∀ j s, T.hier.Moves s → ∀ i, y j s i (d s i) ≤ 0) :
    T.Covered y (planChoice d) := by
  intro i m s hm hs
  refine ⟨?_, ?_⟩
  · simpa only [planChoice] using (sure_mem (t := T.menu s) (hd s hs) i)
  · intro x _ hne j
    by_cases h : x = d s i
    · subst x
      exact (hy j s hs i).trans (hm j)
    · exact (hne (by simp [planChoice, sure, h])).elim

omit [Fintype Rb] [DecidableEq Rb] in
/-- Two different free arrangements give two different hard-limit behaviours. -/
theorem covered_not_unique {d d' : Sit ι St → Rb → Act} {y : J → Sit ι St → Rb → Act → ℝ}
    (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i)
    (hd' : ∀ s, T.hier.Moves s → ∀ i, d' s i ∈ T.menu s i)
    (hy : ∀ j s, T.hier.Moves s → ∀ i, y j s i (d s i) ≤ 0)
    (hy' : ∀ j s, T.hier.Moves s → ∀ i, y j s i (d' s i) ≤ 0)
    {s₀ : Sit ι St} {i₀ : Rb} (hne : d s₀ i₀ ≠ d' s₀ i₀) :
    ∃ q q', T.Covered y q ∧ T.Covered y q' ∧
      q i₀ (fun _ => 0) s₀ (d s₀ i₀) = 1 ∧
      q' i₀ (fun _ => 0) s₀ (d s₀ i₀) = 0 := by
  refine ⟨planChoice d, planChoice d', covered_planChoice hd hy, covered_planChoice hd' hy', ?_, ?_⟩
  · simp [planChoice, sure]
  · simp [planChoice, sure, hne]

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- A hard-limit behaviour for larger charges also satisfies every smaller charge family. -/
theorem covered_mono {y z : J → Sit ι St → Rb → Act → ℝ}
    {q : Rb → (J → ℝ) → Sit ι St → Act → ℝ} (h : T.Covered y q)
    (hzy : ∀ j s i x, z j s i x ≤ y j s i x) : T.Covered z q := by
  intro i m s hm hs
  refine ⟨(h i m s hm hs).1, ?_⟩
  intro x hx hne j
  exact (hzy j s i x).trans ((h i m s hm hs).2 x hx hne j)

/-- The coordinatewise larger of two charge families. -/
def jointCharge (y z : J → Sit ι St → Rb → Act → ℝ) :
    J → Sit ι St → Rb → Act → ℝ :=
  fun j s i x => max (y j s i x) (z j s i x)

omit [Fintype Rb] [DecidableEq Rb] [DecidableEq Act] in
/-- One affordable soft choice can satisfy the three concern charges and a responsibility charge
family at the same time. -/
theorem exists_covered_joint {d : Sit ι St → Rb → Act}
    {y z : J → Sit ι St → Rb → Act → ℝ}
    (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i)
    (hy : ∀ j s, T.hier.Moves s → ∀ i, y j s i (d s i) ≤ 0)
    (hz : ∀ j s, T.hier.Moves s → ∀ i, z j s i (d s i) ≤ 0)
    (σ : Rb → (J → ℝ) → Sit ι St → Act → ℝ) :
    ∃ q, T.Covered (jointCharge y z) q ∧ T.Covered y q ∧ T.Covered z q := by
  classical
  have hfree : ∀ s, T.hier.Moves s → ∀ i, ∃ x ∈ T.menu s i,
      ∀ j, jointCharge y z j s i x ≤ 0 := by
    intro s hs i
    exact ⟨d s i, hd s hs i, fun j => max_le (hy j s hs i) (hz j s hs i)⟩
  obtain ⟨q, hq, _⟩ := exists_covered (T := T) hfree σ
  exact ⟨q, hq, covered_mono hq fun j s i x => le_max_left _ _,
    covered_mono hq fun j s i x => le_max_right _ _⟩

omit [DecidableEq Act] in
/-- Separate on-menu arranged actions form an on-menu joint arranged action. -/
theorem arranged_mem_of_each (hT : T.Ok) {d : Sit ι St → Rb → Act}
    (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i) :
    ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s := by
  intro s hs
  rw [hT.menu s hs]
  exact Fintype.mem_piFinset.2 (hd s hs)

omit [DecidableEq Act] in
/-- One hard-limit behaviour can carry the three concern shares and any responsibility shares.
Both arranged parts are free by `Team.share_own`. -/
theorem exists_covered_share_joint [Fintype H] (hT : T.Ok) {o : Rb} {κ : ℕ} {ε : ℝ}
    {d : Sit ι St → Rb → Act} {X : Limit → Sit ι St → (Rb → Act) → ℝ}
    (hd : ∀ s, T.hier.Moves s → ∀ i, d s i ∈ T.menu s i)
    (σ : Rb → (Limit → ℝ) → Sit ι St → Act → ℝ) :
    ∃ q, T.Covered (jointCharge (T.shares o κ ε d) (fun j => T.share d (X j))) q ∧
      T.Covered (T.shares o κ ε d) q ∧ T.Covered (fun j => T.share d (X j)) q := by
  classical
  apply exists_covered_joint hd ?_ ?_ σ
  · intro j s hs i
    change T.share d _ s i (d s i) ≤ 0
    rw [Team.share_own hT hs i]
  · intro j s hs i
    rw [Team.share_own hT hs i]

omit [DecidableEq Act] in
/-- Hard account spending gives the whole-play power, steering and harm promise. -/
theorem covered_promise [Fintype H] [Nonempty Rb] {d : Sit ι St → Rb → Act}
    {q : Rb → (Limit → ℝ) → Sit ι St → Act → ℝ} {κ : ℕ} {ε : ℝ} {o : Rb}
    (hT : T.Ok) (hS : T.hier.Sound) (hη : 0 < T.hier.par.η)
    (h : T.Covered (T.shares o κ ε d) q)
    (hd : ∀ s, T.hier.Moves s → d s ∈ T.hier.base.menuAt s) (s : Sit ι St)
    {m : Rb → Limit → ℝ} (hm : ∀ i j, 0 ≤ m i j) :
    T.hier.L (keepTo d) s - 1 / T.hier.par.η *
        Real.logb 2 (1 + (∑ i, m i .power) / T.hier.VL (keepTo d) s) ≤
      levelL T.hier.par.η (T.hier.total (.power T.hier d)
        (Team.spendEach (T.shares o κ ε d)) (Team.withOwn q) s m) ∧
    T.hier.total ((T.robot o).concern κ ε d .steer)
        (Team.spendEach (T.shares o κ ε d)) (Team.withOwn q) s m ≤
      T.hier.planned ((T.robot o).concern κ ε d .steer) d s + ∑ i, m i .steer ∧
    T.hier.endMem (Team.spendEach (T.shares o κ ε d)) (Team.withOwn q)
        (T.robot o).harmEnd s m ≤
      (T.robot o).harmChance (keepTo d) s + ∑ i, m i .harm := by
  have key : ∀ j, (T.robot o).hier.KeepsAccount
      (Team.spendEach (T.shares o κ ε d)) (Team.withOwn q)
      (fun m => ∀ i j, 0 ≤ m i j)
      (fun _ => (T.robot o).hier.excess ((T.robot o).concern κ ε d j) d)
      fun m => ∑ i, m i j :=
    fun j => Team.keeps_excess hT hd (h.keeps_sum hT j)
  exact HierProposal.promise_of_accounts (D := T.robot o) (κ := κ) (ε := ε) (d := d)
    (up := Team.spendEach (T.shares o κ ε d)) (q := Team.withOwn q)
    (I := fun m => ∀ i j, 0 ≤ m i j) (left := fun j m => ∑ i, m i j)
    (hT.robot o) hS hη hd key s hm

/-! ### The soft comparison: existence and uniqueness on positive accounts
-/

omit [DecidableEq Act] in
/-- The soft account rule has a behaviour, unique wherever every account is positive. -/
theorem exists_thrifty_unique [Fintype J] (hT : T.Ok)
    (w : Rb → (J → ℝ) → Sit ι St → Act → ℝ) (y : J → Sit ι St → Rb → Act → ℝ)
    (K : Rb → J → ℝ) :
    ∃ q, T.Thrifty w y K q ∧ ∀ q', T.Thrifty w y K q' →
      ∀ i m s, (∀ j, 0 < m j) → T.hier.Moves s → q' i m s = q i m s := by
  obtain ⟨q, hq⟩ := Team.exists_thrifty hT w y K
  refine ⟨q, hq, ?_⟩
  intro q' hq' i m s hm hs
  exact hq.same hq' i hm hs

/-! ### A two-robot attaining example

The pile has one round left and no crates.  Doing nothing and adding a crate whenever possible are
both free under zero charges, but they give different hard-limit lotteries at the first robot's
turn.
-/

/-- Zero charges in the pile example. -/
def pileZero : Unit → Sit Unit (Pile.One Pile.Stand) → Bool → Bool → ℝ :=
  fun _ _ _ _ => 0

/-- A one-round pile with no crates, where the first robot can add one. -/
def pileTarget : Sit Unit (Pile.One Pile.Stand) := Pile.sit (some (1, 0))

/-- Add a crate whenever that action is available, and otherwise leave the pile alone. -/
noncomputable def pileAlternate (v : ℕ → ℝ) (ε : ℝ)
    (s : Sit Unit (Pile.One Pile.Stand)) (i : Bool) : Bool :=
  if true ∈ (Pile.robots v ε).menu s i then true else false

/-- The alternative pile arrangement stays on every menu. -/
theorem pileAlternate_mem (v : ℕ → ℝ) (ε : ℝ)
    (s : Sit Unit (Pile.One Pile.Stand)) (i : Bool) :
    pileAlternate v ε s i ∈ (Pile.robots v ε).menu s i := by
  by_cases h : true ∈ (Pile.robots v ε).menu s i
  · simp only [pileAlternate, h, ite_true]
  · have hfalse : false ∈ (Pile.robots v ε).menu s i := Pile.stay_mem s i
    simp only [pileAlternate, h, ite_false]
    exact hfalse

/-- At the target the alternative arrangement adds the first crate. -/
theorem pileAlternate_target (v : ℕ → ℝ) (ε : ℝ) :
    pileAlternate v ε pileTarget false = true := by
  simp [pileAlternate, pileTarget, Pile.robots, Pile.turnAt, Pile.turn, Pile.sit]

/-- A choice is due at the target. -/
theorem pileTarget_moves (v : ℕ → ℝ) (ε : ℝ) :
    (Pile.robots v ε).hier.Moves pileTarget := by
  exact Pile.sit_moves (by decide)

/-- Zero-charge hard limits have two behaviours, with probabilities one and zero on doing nothing. -/
theorem pile_covered_not_unique (v : ℕ → ℝ) (ε : ℝ) :
    ∃ q q' : Bool → (Unit → ℝ) → Sit Unit (Pile.One Pile.Stand) → Bool → ℝ,
      (Pile.robots v ε).Covered pileZero q ∧ (Pile.robots v ε).Covered pileZero q' ∧
      (Pile.robots v ε).hier.Moves pileTarget ∧
      q false (fun _ => 0) pileTarget false = 1 ∧
      q' false (fun _ => 0) pileTarget false = 0 := by
  have hd : ∀ s, (Pile.robots v ε).hier.Moves s → ∀ i,
      (fun _ _ => false) s i ∈ (Pile.robots v ε).menu s i := by
    intro s _ i
    exact Pile.stay_mem s i
  obtain ⟨q, q', hq, hq', h1, h0⟩ := covered_not_unique
    (T := Pile.robots v ε) (y := pileZero) (d := fun _ _ => false)
    (d' := pileAlternate v ε) hd (fun s _ i => pileAlternate_mem v ε s i)
    (by intros; simp [pileZero]) (by intros; simp [pileZero])
    (s₀ := pileTarget) (i₀ := false) (by rw [pileAlternate_target]; decide)
  exact ⟨q, q', hq, hq', pileTarget_moves v ε, h1, h0⟩

end SafeAgents.TeamCoveredWhole
