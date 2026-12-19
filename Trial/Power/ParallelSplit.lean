import Trial.Power.Parallel

/-!
# Trial: independence of the parallel product (plan task 2.19 (b), `par_split`)

The statement marked S in `notes/parallel-product.md`, Section 1.1, with the profiles on the menu
(Section 8; without them it is false, `ParallelCounter.lean`).  From a start state with equal
times, under the goal-wise product of two profiles on the menu, the law of the component moves
of the product's histories is the product of the components' path laws, whatever the order at
ties.  The file changes nothing in the core and nothing in the other trial files.

* **Candidates for the core** (facts about `Meas`, `FinDist` and path laws that do not mention
  the product).  `Meas.bind_comm` (binds of independent measures commute; commutative scalars),
  `Meas.map_bind`, `Meas.bind_map`, `Meas.map_pure`, `Meas.bind_congr`; the pairing `Meas.pair`
  with `bind_pair_left`, `bind_pair_right`, `map_pair_left`, `map_pair_right`,
  `pair_pure_pure`; `FinDist.exists_charges_of_mass_ne_zero`, `map_entries_eq_nil`,
  `bind_entries_eq_nil`; `EventGameForm.isTerminal_iff`, `isTerminal_eq_false_iff`,
  `lift_onMenu`, `not_charges_of_terminal`, `exists_isMove` (a non-terminal state of a
  well-formed form has a move), `rank_pos`, `isTerminal_of_rank_eq_zero`, `pathLaw_of_terminal`,
  `pathLawFrom_toFinsupp_terminal`, `contLaw` (the continuation of a draw), `pendLaw`,
  `moveLaw_bind_toFinsupp`, **`pathLaw_toFinsupp_of_rank_le`** (the fuel lemma: under `WF` and a
  state policy on the menu the path law does not change once the fuel is at least the rank) and
  `pathLawFrom_toFinsupp_unfold` (the path law from a non-terminal state: a draw, then its
  continuation).
* **The law of the remaining component moves** at a product state, `parLaw`: the pairing of one
  law per component (`parLaw₁`, `parLaw₂`), its path law, or the law of its pending draw where
  the other component moved last (nothing where none is pending).  `splitCons` and
  `parSplit_cons`: what `parSplit` does with one move.
* **One step.**  `parStep` (a product draw, the action, the landing, then `parLaw`);
  `parStep_inl`, `parStep_inr` (a draw of one component: its continuation paired with the other
  component's law); `parStep_race` (whichever component wins a race, the two continuations are
  paired; binds commute by `Meas.bind_comm`); `parLaw_step` (the phases: at a non-terminal
  reachable state the step gives `parLaw`); `parLaw_terminal`, `parLaw_of_terminal`.
* **The reachable states.**  `ParMid` (inside an event a component is not terminal: from
  `WaypointBeforeEnd`, `parMid_step`) with `ParInv` of `Parallel.lean`; `par_lift_onMenu`.
* **The induction** on the product's fuel, at least the sum of the ranks, over the reachable
  states: `par_split_fuel`; then `par_split`, the statement first left open (in
  `ParallelOpen.lean`, deleted when this file was added).  `InstantSubmoves` of the components is
  not used.
-/

namespace SafeAgents

/-! ### Candidates for the core: measures, weighted lists and path laws -/

namespace Meas

variable {K α β γ : Type}

section Semiring

variable [Semiring K]

/-- an image of a composition is a composition with images -/
theorem map_bind (f : β → γ) (d : Meas K α) (k : α → Meas K β) :
    map f (bind d k) = bind d fun a => map f (k a) := by
  rw [map_eq_bind, bind_assoc]
  congr 1
  funext a
  rw [← map_eq_bind]

/-- a composition after an image -/
theorem bind_map (f : α → β) (d : Meas K α) (k : β → Meas K γ) :
    bind (map f d) k = bind d fun a => k (f a) := by
  rw [map_eq_bind, bind_assoc]
  congr 1
  funext a
  rw [pure_bind]

theorem map_pure (f : α → β) (a : α) : map f (pure a : Meas K α) = pure (f a) := by
  rw [map_eq_bind, pure_bind]

/-- composition reads the continuation on the support only -/
theorem bind_congr {d : Meas K α} {k k' : α → Meas K β} (h : ∀ a ∈ d.support, k a = k' a) :
    bind d k = bind d k' := by
  rw [bind_eq_expect, bind_eq_expect]
  exact expect_congr h

/-- the pairing of two measures: draw from both, independently -/
noncomputable def pair (μ : Meas K α) (ν : Meas K β) : Meas K (α × β) :=
  bind μ fun a => map (fun b => (a, b)) ν

/-- a composition in the first factor of a pairing -/
theorem bind_pair_left (d : Meas K α) (k : α → Meas K β) (ν : Meas K γ) :
    bind d (fun a => pair (k a) ν) = pair (bind d k) ν :=
  (bind_assoc _ _ _).symm

/-- an image in the first factor of a pairing -/
theorem map_pair_left {δ : Type} (f : α → δ) (μ : Meas K α) (ν : Meas K β) :
    map (Prod.map f id) (pair μ ν) = pair (map f μ) ν := by
  rw [pair, pair, map_bind, bind_map]
  congr 1
  funext a
  rw [map_map]
  rfl

/-- an image in the second factor of a pairing -/
theorem map_pair_right {δ : Type} (g : β → δ) (μ : Meas K α) (ν : Meas K β) :
    map (Prod.map id g) (pair μ ν) = pair μ (map g ν) := by
  rw [pair, pair, map_bind]
  congr 1
  funext a
  rw [map_map, map_map]
  rfl

theorem pair_pure_pure (a : α) (b : β) : pair (pure a : Meas K α) (pure b) = pure (a, b) := by
  rw [pair, pure_bind, map_pure]

end Semiring

section CommSemiring

variable [CommSemiring K]

/-- **binds of independent measures commute** (commutative scalars) -/
theorem bind_comm (μ : Meas K α) (ν : Meas K β) (F : α → β → Meas K γ) :
    bind μ (fun a => bind ν fun b => F a b) = bind ν fun b => bind μ fun a => F a b := by
  simp only [bind, Finsupp.smul_sum]
  rw [Finsupp.sum_comm]
  refine Finsupp.sum_congr fun b _ => Finsupp.sum_congr fun a _ => ?_
  rw [smul_smul, smul_smul, mul_comm]

/-- a composition in the second factor of a pairing (commutative scalars) -/
theorem bind_pair_right (μ : Meas K α) (d : Meas K β) (k : β → Meas K γ) :
    bind d (fun b => pair μ (k b)) = pair μ (bind d k) := by
  simp only [pair, map_bind]
  exact (bind_comm _ _ _).symm

end CommSemiring

end Meas

namespace FinDist

variable {K α β : Type}

/-- a list of non-zero mass charges a point -/
theorem exists_charges_of_mass_ne_zero [AddMonoid K] {d : FinDist K α} (h : d.mass ≠ 0) :
    ∃ a, d.Charges a := by
  by_contra hc
  apply h
  refine List.sum_eq_zero fun w hw => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hw
  by_contra hne
  exact hc ⟨p.1, p.2, hp, hne⟩

theorem map_entries_eq_nil {f : α → β} {d : FinDist K α} :
    (d.map f).entries = [] ↔ d.entries = [] := by
  simp [FinDist.map]

theorem bind_entries_eq_nil [Mul K] {d : FinDist K α} {f : α → FinDist K β} :
    (d.bind f).entries = [] ↔ ∀ p ∈ d.entries, (f p.1).entries = [] := by
  simp [FinDist.bind, List.flatMap_eq_nil_iff]

end FinDist

namespace EventGameForm

variable {S : GameSig} {X K D : Type} (G : EventGameForm S X K D)

theorem isTerminal_iff {x : X} : G.isTerminal x = true ↔ (G.pre x).entries = [] :=
  List.isEmpty_iff

theorem isTerminal_eq_false_iff {x : X} : G.isTerminal x = false ↔ (G.pre x).entries ≠ [] := by
  rw [← Bool.not_eq_true]
  exact G.isTerminal_iff.not

/-- the lift of a profile on the menu is on the menu -/
theorem lift_onMenu [Zero K] {π : Profile S K} (hπ : π.OnMenu) : (G.lift π).OnMenu G :=
  fun e _ a h => hπ e _ a h

theorem not_charges_of_terminal [Zero K] {x : X} (h : G.isTerminal x = true) {p : S.E × X} :
    ¬ (G.pre x).Charges p := by
  rintro ⟨w, hw, -⟩
  rw [(G.isTerminal_iff).1 h] at hw
  exact List.not_mem_nil hw

section WF

variable [Semiring K] [PartialOrder K] [WaitWF D]

/-- a non-terminal state of a well-formed form has a move (no policy needed) -/
theorem exists_isMove [Nontrivial K] (hG : G.WF) {x : X} (ht : G.isTerminal x = false) :
    ∃ m, G.IsMove m ∧ m.src = x := by
  have hm : (G.pre x).mass = 1 := (hG.pre_mass x).resolve_left (by simp [ht])
  obtain ⟨p, hp⟩ := FinDist.exists_charges_of_mass_ne_zero (d := G.pre x)
    (by rw [hm]; exact one_ne_zero)
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hG.menu_ok x p hp).1
  obtain ⟨x', hx'⟩ := FinDist.exists_charges_of_mass_ne_zero (d := G.land p.1 p.2 a)
    (by rw [(hG.land_prob x p hp a ha).2]; exact one_ne_zero)
  exact ⟨⟨x, p.1, p.2, a, x'⟩, ⟨hp, ha, hx'⟩, rfl⟩

theorem rank_pos [Nontrivial K] (hG : G.WF) {x : X} (ht : G.isTerminal x = false) :
    0 < G.rank x := by
  obtain ⟨m, hm, rfl⟩ := G.exists_isMove hG ht
  exact lt_of_le_of_lt (Nat.zero_le _) (hG.rank_lt m hm)

/-- under `WF`, a state of rank 0 is terminal -/
theorem isTerminal_of_rank_eq_zero [Nontrivial K] (hG : G.WF) {x : X} (h : G.rank x = 0) :
    G.isTerminal x = true := by
  cases ht : G.isTerminal x with
  | true => rfl
  | false => have := G.rank_pos hG ht; omega

end WF

theorem pathLaw_of_terminal [Semiring K] (σ : StatePolicy S X K) {x : X}
    (ht : G.isTerminal x = true) : ∀ n, G.pathLaw σ n x = FinDist.pure []
  | 0 => rfl
  | n + 1 => by simp only [pathLaw, ht, ↓reduceIte]

/-- the path law from a terminal state -/
theorem pathLawFrom_toFinsupp_terminal [Semiring K] (σ : StatePolicy S X K) {x : X}
    (ht : G.isTerminal x = true) : (G.pathLawFrom σ x).toFinsupp = Meas.pure [] := by
  rw [pathLawFrom, G.pathLaw_of_terminal σ ht, FinDist.toFinsupp_pure]

/-- the continuation of a draw `p` from `x`: the owner's action, the landing, then the path law
from the landing state -/
noncomputable def contLaw [Semiring K] (σ : StatePolicy S X K) (x : X) (p : S.E × X) :
    Meas K (List (Move S X)) :=
  Meas.bind (σ p.1 p.2).toFinsupp fun a => Meas.bind (G.land p.1 p.2 a).toFinsupp fun x' =>
    Meas.map (fun h => (⟨x, p.1, p.2, a, x'⟩ : Move S X) :: h) (G.pathLawFrom σ x').toFinsupp

/-- the law of the rest of a component's moves: the continuation of a pending draw, or nothing
where there is none -/
noncomputable def pendLaw [Semiring K] (σ : StatePolicy S X K) (x : X) :
    Option (S.E × X) → Meas K (List (Move S X))
  | some p => G.contLaw σ x p
  | none => Meas.pure []

/-- the law of one move followed by a kernel, denoted: the three stages in turn -/
theorem moveLaw_bind_toFinsupp [Semiring K] {β : Type} (σ : StatePolicy S X K) (x : X)
    (k : Move S X → Meas K β) :
    Meas.bind (G.moveLaw σ x).toFinsupp k = Meas.bind (G.pre x).toFinsupp fun p =>
      Meas.bind (σ p.1 p.2).toFinsupp fun a => Meas.bind (G.land p.1 p.2 a).toFinsupp fun x' =>
        k ⟨x, p.1, p.2, a, x'⟩ := by
  simp only [moveLaw, FinDist.toFinsupp_bind, FinDist.toFinsupp_map, Meas.bind_assoc,
    Meas.bind_map]

section Fuel

variable [Semiring K] [PartialOrder K] [WaitWF D] [Nontrivial K]

/-- **the fuel lemma**: under `WF` and a state policy on the menu, the path law does not change
once the fuel is at least the rank -/
theorem pathLaw_toFinsupp_of_rank_le (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.OnMenu G) :
    ∀ n x, G.rank x ≤ n → (G.pathLaw σ n x).toFinsupp = (G.pathLawFrom σ x).toFinsupp := by
  suffices h : ∀ n m x, G.rank x ≤ n → G.rank x ≤ m →
      (G.pathLaw σ n x).toFinsupp = (G.pathLaw σ m x).toFinsupp from
    fun n x hn => h n (G.rank x) x hn le_rfl
  intro n
  induction n with
  | zero =>
    intro m x hn _
    have ht := G.isTerminal_of_rank_eq_zero hG (Nat.le_zero.1 hn)
    rw [G.pathLaw_of_terminal σ ht, G.pathLaw_of_terminal σ ht]
  | succ n ih =>
    intro m x hn hm
    cases ht : G.isTerminal x with
    | true => rw [G.pathLaw_of_terminal σ ht, G.pathLaw_of_terminal σ ht]
    | false =>
      have hpos := G.rank_pos hG ht
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      simp only [pathLaw, ht, Bool.false_eq_true, ↓reduceIte]
      apply FinDist.toFinsupp_bind_congr
      intro mv hmv
      obtain ⟨hs, hmove, -⟩ := G.moveLaw_charges hσ hmv
      have hr := hG.rank_lt mv hmove
      rw [hs] at hr
      rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map, ih k mv.dst (by omega) (by omega)]

/-- the path law from a non-terminal state: a draw, then its continuation -/
theorem pathLawFrom_toFinsupp_unfold (hG : G.WF) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    {x : X} (ht : G.isTerminal x = false) :
    (G.pathLawFrom σ x).toFinsupp = Meas.bind (G.pre x).toFinsupp (G.contLaw σ x) := by
  have hpos := G.rank_pos hG ht
  obtain ⟨k, hk⟩ : ∃ k, G.rank x = k + 1 := ⟨G.rank x - 1, by omega⟩
  rw [pathLawFrom, hk]
  simp only [pathLaw, ht, Bool.false_eq_true, ↓reduceIte]
  rw [FinDist.toFinsupp_bind_congr _ (g := fun m => (G.pathLawFrom σ m.dst).map (m :: ·)) ?_]
  · rw [FinDist.toFinsupp_bind, moveLaw_bind_toFinsupp]
    simp only [FinDist.toFinsupp_map]
    rfl
  · intro m hm
    obtain ⟨hs, hmove, -⟩ := G.moveLaw_charges hσ hm
    have hr := hG.rank_lt m hmove
    rw [hs, hk] at hr
    rw [FinDist.toFinsupp_map, FinDist.toFinsupp_map,
      G.pathLaw_toFinsupp_of_rank_le hG hσ k m.dst (by omega)]

end Fuel

end EventGameForm

/-! ### The law of the remaining component moves at a product state -/

variable {S₁ S₂ : GameSig} {X₁ X₂ K D : Type}

/-- the law of component 1's remaining moves at a product state: its path law, except where
component 2 moved last, where it is the law of component 1's pending draw -/
noncomputable def parLaw₁ [Semiring K] (G₁ : EventGameForm S₁ X₁ K D)
    (σ₁ : StatePolicy S₁ X₁ K) (x₁ : X₁) :
    ParPhase S₁.E X₁ S₂.E X₂ → Meas K (List (Move S₁ X₁))
  | .start => (G₁.pathLawFrom σ₁ x₁).toFinsupp
  | .last₁ _ _ => (G₁.pathLawFrom σ₁ x₁).toFinsupp
  | .last₂ _ pend => G₁.pendLaw σ₁ x₁ pend

/-- the law of component 2's remaining moves at a product state -/
noncomputable def parLaw₂ [Semiring K] (G₂ : EventGameForm S₂ X₂ K D)
    (σ₂ : StatePolicy S₂ X₂ K) (x₂ : X₂) :
    ParPhase S₁.E X₁ S₂.E X₂ → Meas K (List (Move S₂ X₂))
  | .start => (G₂.pathLawFrom σ₂ x₂).toFinsupp
  | .last₁ _ pend => G₂.pendLaw σ₂ x₂ pend
  | .last₂ _ _ => (G₂.pathLawFrom σ₂ x₂).toFinsupp

/-- **the law of the remaining component moves at a product state**: the pairing of the two
components' laws -/
noncomputable def parLaw [Semiring K] (G₁ : EventGameForm S₁ X₁ K D)
    (G₂ : EventGameForm S₂ X₂ K D) (σ₁ : StatePolicy S₁ X₁ K) (σ₂ : StatePolicy S₂ X₂ K)
    (x : ParState S₁ S₂ X₁ X₂) : Meas K (List (Move S₁ X₁) × List (Move S₂ X₂)) :=
  Meas.pair (parLaw₁ G₁ σ₁ x.s₁ x.ph) (parLaw₂ G₂ σ₂ x.s₂ x.ph)

/-- what one product move adds to the component moves -/
def splitCons {κ : S₂.M → S₁.M} (m : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (r : List (Move S₁ X₁) × List (Move S₂ X₂)) : List (Move S₁ X₁) × List (Move S₂ X₂) :=
  match m.e, m.a with
  | .inl e₁, .inl a₁ => (⟨m.src.s₁, e₁, m.y.s₁, a₁, m.dst.s₁⟩ :: r.1, r.2)
  | .inr e₂, .inr a₂ => (r.1, ⟨m.src.s₂, e₂, m.y.s₂, a₂, m.dst.s₂⟩ :: r.2)
  | _, _ => r

/-- `splitCons` is what `parSplit` does with the first move -/
theorem parSplit_cons {κ : S₂.M → S₁.M} (m : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂))
    (h : List (Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂))) :
    parSplit κ (m :: h) = splitCons m (parSplit κ h) := rfl

/-- inside an event of one component, that component is not at a terminal state -/
def ParMid (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
    (x : ParState S₁ S₂ X₁ X₂) : Prop :=
  match x.ph with
  | .last₁ true _ => G₁.isTerminal x.s₁ = false
  | .last₂ true _ => G₂.isTerminal x.s₂ = false
  | _ => True

section Split

variable [CommRing K] [LinearOrder K] [NoWait D] [DecidableEq X₁] [DecidableEq X₂]
  {G₁ : EventGameForm S₁ X₁ K D} {G₂ : EventGameForm S₂ X₂ K D}
  {c₁ : TimeData S₁ X₁ K} {c₂ : TimeData S₂ X₂ K} {κ : S₂.M → S₁.M}
  {I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B} {fixed : K → D}
  {tie : S₁.E → X₁ → S₂.E → X₂ → Bool}

/-- one product draw `d` from `x`, then the product's action and landing, then the law of the
remaining component moves -/
noncomputable def parStep (G₁ : EventGameForm S₁ X₁ K D) (G₂ : EventGameForm S₂ X₂ K D)
    (c₁ : TimeData S₁ X₁ K) (c₂ : TimeData S₂ X₂ K) (κ : S₂.M → S₁.M)
    (I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B) (fixed : K → D)
    (tie : S₁.E → X₁ → S₂.E → X₂ → Bool) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
    (x : ParState S₁ S₂ X₁ X₂) (d : (S₁.E ⊕ S₂.E) × ParState S₁ S₂ X₁ X₂) :
    Meas K (List (Move S₁ X₁) × List (Move S₂ X₂)) :=
  Meas.bind ((G₁.par G₂ c₁ c₂ κ I fixed tie).lift (Profile.par π₁ π₂) d.1 d.2).toFinsupp
    fun a => Meas.bind ((G₁.par G₂ c₁ c₂ κ I fixed tie).land d.1 d.2 a).toFinsupp fun z =>
      Meas.map (splitCons ⟨x, d.1, d.2, a, z⟩) (parLaw G₁ G₂ (G₁.lift π₁) (G₂.lift π₂) z)

/-- **a draw of component 1**: its continuation, paired with component 2's pending law -/
theorem parStep_inl (hI : ParInfoAgrees G₁ G₂ κ I) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
    (x : ParState S₁ S₂ X₁ X₂) {e₁ : S₁.E} {y : ParState S₁ S₂ X₁ X₂} {b : Bool}
    {pend : Option (S₂.E × X₂)} (hy : y.ph = .last₁ b pend) (hs : y.s₂ = x.s₂) :
    parStep G₁ G₂ c₁ c₂ κ I fixed tie π₁ π₂ x (.inl e₁, y)
      = Meas.pair (G₁.contLaw (G₁.lift π₁) x.s₁ (e₁, y.s₁))
          (G₂.pendLaw (G₂.lift π₂) x.s₂ pend) := by
  obtain ⟨y₁, y₂, yph⟩ := y
  simp only at hy hs
  subst hy hs
  simp only [parStep]
  rw [lift_par_inl hI, FinDist.toFinsupp_map, Meas.bind_map]
  have hl : ∀ a₁, (G₁.par G₂ c₁ c₂ κ I fixed tie).land (.inl e₁) ⟨y₁, x.s₂, .last₁ b pend⟩
      (.inl a₁) = (G₁.land e₁ y₁ a₁).map fun x' => ⟨x', x.s₂, .last₁ (!G₁.wp e₁ y₁) pend⟩ :=
    fun _ => rfl
  simp only [hl, FinDist.toFinsupp_map, Meas.bind_map]
  have hc : ∀ a₁ x', splitCons (⟨x, .inl e₁, ⟨y₁, x.s₂, .last₁ b pend⟩, .inl a₁,
      ⟨x', x.s₂, .last₁ (!G₁.wp e₁ y₁) pend⟩⟩ : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂))
      = Prod.map (List.cons ⟨x.s₁, e₁, y₁, a₁, x'⟩) id := fun _ _ => rfl
  simp only [hc, parLaw, parLaw₁, parLaw₂, Meas.map_pair_left, Meas.bind_pair_left]
  rfl

/-- **a draw of component 2**: component 1's pending law, paired with the continuation -/
theorem parStep_inr (hI : ParInfoAgrees G₁ G₂ κ I) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
    (x : ParState S₁ S₂ X₁ X₂) {e₂ : S₂.E} {y : ParState S₁ S₂ X₁ X₂} {b : Bool}
    {pend : Option (S₁.E × X₁)} (hy : y.ph = .last₂ b pend) (hs : y.s₁ = x.s₁) {x₂' : X₂}
    (hc : (G₂.pre x₂').Charges (e₂, y.s₂)) :
    parStep G₁ G₂ c₁ c₂ κ I fixed tie π₁ π₂ x (.inr e₂, y)
      = Meas.pair (G₁.pendLaw (G₁.lift π₁) x.s₁ pend)
          (G₂.contLaw (G₂.lift π₂) x.s₂ (e₂, y.s₂)) := by
  obtain ⟨y₁, y₂, yph⟩ := y
  simp only at hy hs hc
  subst hy hs
  simp only [parStep]
  rw [lift_par_inr hI π₁ π₂ hc, FinDist.toFinsupp_map, Meas.bind_map]
  have hl : ∀ a₂, (G₁.par G₂ c₁ c₂ κ I fixed tie).land (.inr e₂) ⟨x.s₁, y₂, .last₂ b pend⟩
      (.inr a₂) = (G₂.land e₂ y₂ a₂).map fun x' => ⟨x.s₁, x', .last₂ (!G₂.wp e₂ y₂) pend⟩ :=
    fun _ => rfl
  simp only [hl, FinDist.toFinsupp_map, Meas.bind_map]
  have hc' : ∀ a₂ x', splitCons (⟨x, .inr e₂, ⟨x.s₁, y₂, .last₂ b pend⟩, .inr a₂,
      ⟨x.s₁, x', .last₂ (!G₂.wp e₂ y₂) pend⟩⟩ : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂))
      = Prod.map id (List.cons ⟨x.s₂, e₂, y₂, a₂, x'⟩) := fun _ _ => rfl
  simp only [hc', parLaw, parLaw₁, parLaw₂, Meas.map_pair_right, Meas.bind_pair_right]
  rfl

/-- **a race**: whichever component wins, the two continuations are paired -/
theorem parStep_race (hI : ParInfoAgrees G₁ G₂ κ I) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K)
    (x : ParState S₁ S₂ X₁ X₂) (p₁ : S₁.E × X₁) {p₂ : S₂.E × X₂}
    (hc : (G₂.pre x.s₂).Charges p₂) :
    parStep G₁ G₂ c₁ c₂ κ I fixed tie π₁ π₂ x (parRace c₁ c₂ tie x.s₁ x.s₂ p₁ p₂)
      = Meas.pair (G₁.contLaw (G₁.lift π₁) x.s₁ p₁) (G₂.contLaw (G₂.lift π₂) x.s₂ p₂) := by
  unfold parRace
  split_ifs
  · exact parStep_inl hI π₁ π₂ x (b := false) (pend := some p₂) rfl rfl
  · exact parStep_inr hI π₁ π₂ x (b := false) (pend := some p₁) rfl rfl hc

/-- the product's lift of the product of two profiles on the menu is on the menu -/
theorem par_lift_onMenu {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.OnMenu)
    (hπ₂ : π₂.OnMenu) :
    ((G₁.par G₂ c₁ c₂ κ I fixed tie).lift (Profile.par π₁ π₂)).OnMenu
      (G₁.par G₂ c₁ c₂ κ I fixed tie) := by
  rintro (e₁ | e₂) y a h
  · obtain ⟨a₁, ha₁, rfl⟩ := FinDist.charges_map_iff.1 h
    exact List.mem_map_of_mem (hπ₁ e₁ _ a₁ ha₁)
  · obtain ⟨a₂, ha₂, rfl⟩ := FinDist.charges_map_iff.1 h
    exact List.mem_map_of_mem (hπ₂ e₂ _ a₂ ha₂)

omit [DecidableEq X₁] [DecidableEq X₂] in
/-- after a move of component 1 the phase is `last₁` -/
theorem setLast₁_eq (b : Bool) (ph : ParPhase S₁.E X₁ S₂.E X₂) :
    ∃ pend, ph.setLast₁ b = .last₁ b pend := by
  cases ph <;> exact ⟨_, rfl⟩

omit [DecidableEq X₁] [DecidableEq X₂] in
/-- after a move of component 2 the phase is `last₂` -/
theorem setLast₂_eq (b : Bool) (ph : ParPhase S₁.E X₁ S₂.E X₂) :
    ∃ pend, ph.setLast₂ b = .last₂ b pend := by
  cases ph <;> exact ⟨_, rfl⟩

/-- **every product move lands where an event in progress has not ended its component**
(`WaypointBeforeEnd`) -/
theorem parMid_step (hI : ParInfoAgrees G₁ G₂ κ I) (hw₁ : G₁.WaypointBeforeEnd)
    (hw₂ : G₂.WaypointBeforeEnd) {m : Move (S₁.par S₂ κ) (ParState S₁ S₂ X₁ X₂)}
    (hm : (G₁.par G₂ c₁ c₂ κ I fixed tie).IsMove m) : ParMid G₁ G₂ m.dst := by
  rcases he : m.e with e₁ | e₂
  · obtain ⟨a₁, -, hm₁, -, -, hph⟩ := par_isMove_inl hI hm he
    obtain ⟨pend, hpend⟩ := setLast₁_eq (!G₁.wp e₁ m.y.s₁) m.y.ph
    unfold ParMid
    rw [hph, hpend]
    cases hwp : G₁.wp e₁ m.y.s₁ with
    | true => trivial
    | false =>
      cases hT : G₁.isTerminal m.dst.s₁ with
      | false => rfl
      | true =>
        have := hw₁ _ hm₁ hT
        simp only at this
        rw [hwp] at this
        exact absurd this Bool.false_ne_true
  · obtain ⟨a₂, -, hm₂, -, -, hph⟩ := par_isMove_inr hI hm he
    obtain ⟨pend, hpend⟩ := setLast₂_eq (!G₂.wp e₂ m.y.s₂) m.y.ph
    unfold ParMid
    rw [hph, hpend]
    cases hwp : G₂.wp e₂ m.y.s₂ with
    | true => trivial
    | false =>
      cases hT : G₂.isTerminal m.dst.s₂ with
      | false => rfl
      | true =>
        have := hw₂ _ hm₂ hT
        simp only at this
        rw [hwp] at this
        exact absurd this Bool.false_ne_true

omit [NoWait D] [DecidableEq X₁] [DecidableEq X₂] in
/-- where both components are terminal nothing remains (the invariant: no pending draw) -/
theorem parLaw_of_terminal (π₁ : Profile S₁ K) (π₂ : Profile S₂ K) {x : ParState S₁ S₂ X₁ X₂}
    (hinv : ParInv G₁ G₂ c₁ c₂ x) (hT₁ : G₁.isTerminal x.s₁ = true)
    (hT₂ : G₂.isTerminal x.s₂ = true) :
    parLaw G₁ G₂ (G₁.lift π₁) (G₂.lift π₂) x = Meas.pure ([], []) := by
  obtain ⟨x₁, x₂, ph⟩ := x
  simp only at hT₁ hT₂
  rcases ph with _ | ⟨b, _ | p₂⟩ | ⟨b, _ | p₁⟩
  · simp only [parLaw, parLaw₁, parLaw₂, G₁.pathLawFrom_toFinsupp_terminal _ hT₁,
      G₂.pathLawFrom_toFinsupp_terminal _ hT₂, Meas.pair_pure_pure]
  · simp only [parLaw, parLaw₁, parLaw₂, EventGameForm.pendLaw,
      G₁.pathLawFrom_toFinsupp_terminal _ hT₁, Meas.pair_pure_pure]
  · obtain ⟨-, hp⟩ := hinv
    exact absurd (hp p₂ rfl).1 (G₂.not_charges_of_terminal hT₂)
  · simp only [parLaw, parLaw₁, parLaw₂, EventGameForm.pendLaw,
      G₂.pathLawFrom_toFinsupp_terminal _ hT₂, Meas.pair_pure_pure]
  · obtain ⟨-, hp⟩ := hinv
    exact absurd (hp p₁ rfl).1 (G₁.not_charges_of_terminal hT₁)

/-- at a state that passes the guard the product draws by `parPre` -/
theorem par_pre_eq {x : ParState S₁ S₂ X₁ X₂} (hok : parOK G₁ G₂ c₁ c₂ x = true) :
    (G₁.par G₂ c₁ c₂ κ I fixed tie).pre x = parPre G₁ G₂ c₁ c₂ tie x := by
  simp only [EventGameForm.par, hok, ↓reduceIte]

/-- **a terminal product state**: nothing remains -/
theorem parLaw_terminal (π₁ : Profile S₁ K) (π₂ : Profile S₂ K) {x : ParState S₁ S₂ X₁ X₂}
    (hinv : ParInv G₁ G₂ c₁ c₂ x) (hmid : ParMid G₁ G₂ x)
    (ht : (G₁.par G₂ c₁ c₂ κ I fixed tie).isTerminal x = true) :
    parLaw G₁ G₂ (G₁.lift π₁) (G₂.lift π₂) x = Meas.pure ([], []) := by
  have he : (parPre G₁ G₂ c₁ c₂ tie x).entries = [] := by
    rw [← par_pre_eq (κ := κ) (I := I) (fixed := fixed) (parOK_of_inv hinv)]
    exact (EventGameForm.isTerminal_iff _).1 ht
  obtain ⟨x₁, x₂, ph⟩ := x
  rcases ph with _ | ⟨_ | _, pend⟩ | ⟨_ | _, pend⟩
  · simp only [parPre] at he
    refine parLaw_of_terminal π₁ π₂ hinv ?_ ?_ <;> simp only
    · cases hT₁ : G₁.isTerminal x₁ with
      | true => rfl
      | false =>
        cases hT₂ : G₂.isTerminal x₂ with
        | true =>
          simp only [hT₁, hT₂, Bool.false_eq_true, ↓reduceIte, FinDist.map_entries_eq_nil] at he
          exact absurd ((G₁.isTerminal_iff).2 he) (by simp [hT₁])
        | false =>
          simp only [hT₁, hT₂, Bool.false_eq_true, ↓reduceIte, FinDist.bind_entries_eq_nil,
            FinDist.map_entries_eq_nil] at he
          obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ ((G₁.isTerminal_eq_false_iff).1 hT₁)
          exact absurd (he q hq) ((G₂.isTerminal_eq_false_iff).1 hT₂)
    · cases hT₁ : G₁.isTerminal x₁ with
      | true =>
        simp only [hT₁, ↓reduceIte, FinDist.map_entries_eq_nil] at he
        exact (G₂.isTerminal_iff).2 he
      | false =>
        cases hT₂ : G₂.isTerminal x₂ with
        | true => rfl
        | false =>
          simp only [hT₁, hT₂, Bool.false_eq_true, ↓reduceIte, FinDist.bind_entries_eq_nil,
            FinDist.map_entries_eq_nil] at he
          obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ ((G₁.isTerminal_eq_false_iff).1 hT₁)
          exact absurd (he q hq) ((G₂.isTerminal_eq_false_iff).1 hT₂)
  · rcases pend with _ | p₂
    · simp only [parPre, FinDist.map_entries_eq_nil] at he
      have hT₁ := (G₁.isTerminal_iff).2 he
      simp only [parLaw, parLaw₁, parLaw₂, EventGameForm.pendLaw,
        G₁.pathLawFrom_toFinsupp_terminal _ hT₁, Meas.pair_pure_pure]
    · simp only [parPre] at he
      split_ifs at he with hT₁
      · simp [FinDist.pure] at he
      · rw [FinDist.map_entries_eq_nil] at he
        exact absurd ((G₁.isTerminal_iff).2 he) hT₁
  · simp only [parPre, FinDist.map_entries_eq_nil] at he
    have hT₁ := (G₁.isTerminal_iff).2 he
    simp only [ParMid] at hmid
    rw [hT₁] at hmid
    simp at hmid
  · rcases pend with _ | p₁
    · simp only [parPre, FinDist.map_entries_eq_nil] at he
      have hT₂ := (G₂.isTerminal_iff).2 he
      simp only [parLaw, parLaw₁, parLaw₂, EventGameForm.pendLaw,
        G₂.pathLawFrom_toFinsupp_terminal _ hT₂, Meas.pair_pure_pure]
    · simp only [parPre] at he
      split_ifs at he with hT₂
      · simp [FinDist.pure] at he
      · rw [FinDist.map_entries_eq_nil] at he
        exact absurd ((G₂.isTerminal_iff).2 he) hT₂
  · simp only [parPre, FinDist.map_entries_eq_nil] at he
    have hT₂ := (G₂.isTerminal_iff).2 he
    simp only [ParMid] at hmid
    rw [hT₂] at hmid
    simp at hmid

/-- **one step of the product**: at a non-terminal reachable state, a draw and its
continuation give the law of the remaining component moves -/
theorem parLaw_step [IsOrderedRing K] [WaitWF D] [Nontrivial K] (hI : ParInfoAgrees G₁ G₂ κ I)
    (h₁ : G₁.WF) (h₂ : G₂.WF) {π₁ : Profile S₁ K} {π₂ : Profile S₂ K} (hπ₁ : π₁.OnMenu)
    (hπ₂ : π₂.OnMenu) {x : ParState S₁ S₂ X₁ X₂} (hinv : ParInv G₁ G₂ c₁ c₂ x)
    (hmid : ParMid G₁ G₂ x) (ht : (G₁.par G₂ c₁ c₂ κ I fixed tie).isTerminal x = false) :
    Meas.bind ((G₁.par G₂ c₁ c₂ κ I fixed tie).pre x).toFinsupp
        (parStep G₁ G₂ c₁ c₂ κ I fixed tie π₁ π₂ x)
      = parLaw G₁ G₂ (G₁.lift π₁) (G₂.lift π₂) x := by
  have hok := parOK_of_inv hinv
  have he : (parPre G₁ G₂ c₁ c₂ tie x).entries ≠ [] := by
    rw [← par_pre_eq (κ := κ) (I := I) (fixed := fixed) hok]
    exact (EventGameForm.isTerminal_eq_false_iff _).1 ht
  rw [par_pre_eq hok]
  have hL₁ := fun {x₁ : X₁} (h : G₁.isTerminal x₁ = false) =>
    G₁.pathLawFrom_toFinsupp_unfold h₁ (G₁.lift_onMenu (π := π₁) hπ₁) h
  have hL₂ := fun {x₂ : X₂} (h : G₂.isTerminal x₂ = false) =>
    G₂.pathLawFrom_toFinsupp_unfold h₂ (G₂.lift_onMenu (π := π₂) hπ₂) h
  obtain ⟨x₁, x₂, ph⟩ := x
  rcases ph with _ | ⟨_ | _, pend⟩ | ⟨_ | _, pend⟩
  · -- the start: both draw and race
    simp only [parPre] at he ⊢
    cases hT₁ : G₁.isTerminal x₁ with
    | true =>
      simp only [hT₁, ↓reduceIte, ne_eq, FinDist.map_entries_eq_nil] at he ⊢
      have hT₂ := (G₂.isTerminal_eq_false_iff).2 he
      rw [FinDist.toFinsupp_map, Meas.bind_map, Meas.bind_congr (k' := fun p =>
        Meas.pair (Meas.pure []) (G₂.contLaw (G₂.lift π₂) x₂ p)) fun p hp => ?_,
        Meas.bind_pair_right]
      · simp only [parLaw, parLaw₁, parLaw₂]
        rw [G₁.pathLawFrom_toFinsupp_terminal _ hT₁, hL₂ hT₂]
      · exact parStep_inr hI π₁ π₂ _ (b := false) (pend := none) rfl rfl
          (FinDist.charges_of_mem_support hp)
    | false =>
      cases hT₂ : G₂.isTerminal x₂ with
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [FinDist.toFinsupp_map, Meas.bind_map, Meas.bind_congr (k' := fun p =>
          Meas.pair (G₁.contLaw (G₁.lift π₁) x₁ p) (Meas.pure [])) fun p _ => ?_,
          Meas.bind_pair_left]
        · simp only [parLaw, parLaw₁, parLaw₂]
          rw [G₂.pathLawFrom_toFinsupp_terminal _ hT₂, hL₁ hT₁]
        · exact parStep_inl hI π₁ π₂ _ (b := false) (pend := none) rfl rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [FinDist.toFinsupp_bind, Meas.bind_assoc, Meas.bind_congr (k' := fun p₁ =>
          Meas.pair (G₁.contLaw (G₁.lift π₁) x₁ p₁)
            (Meas.bind (G₂.pre x₂).toFinsupp (G₂.contLaw (G₂.lift π₂) x₂))) fun p₁ _ => ?_,
          Meas.bind_pair_left]
        · simp only [parLaw, parLaw₁, parLaw₂]
          rw [hL₁ hT₁, hL₂ hT₂]
        · rw [FinDist.toFinsupp_map, Meas.bind_map, Meas.bind_congr (k' := fun p₂ =>
            Meas.pair (G₁.contLaw (G₁.lift π₁) x₁ p₁) (G₂.contLaw (G₂.lift π₂) x₂ p₂))
            fun p₂ hp₂ => ?_, Meas.bind_pair_right]
          exact parStep_race hI π₁ π₂ _ p₁ (FinDist.charges_of_mem_support hp₂)
  · rcases pend with _ | p₂
    · -- component 1 alone
      simp only [parPre, ne_eq, FinDist.map_entries_eq_nil] at he ⊢
      have hT₁ := (G₁.isTerminal_eq_false_iff).2 he
      rw [FinDist.toFinsupp_map, Meas.bind_map, Meas.bind_congr (k' := fun p =>
        Meas.pair (G₁.contLaw (G₁.lift π₁) x₁ p) (Meas.pure [])) fun p _ => ?_,
        Meas.bind_pair_left]
      · simp only [parLaw, parLaw₁, parLaw₂, EventGameForm.pendLaw]
        rw [hL₁ hT₁]
      · exact parStep_inl hI π₁ π₂ _ (b := false) (pend := none) rfl rfl
    · -- component 2's draw is pending
      obtain ⟨-, hp⟩ := hinv
      have hc := (hp p₂ rfl).1
      simp only [parPre] at he ⊢
      cases hT₁ : G₁.isTerminal x₁ with
      | true =>
        simp only [↓reduceIte, FinDist.toFinsupp_pure, Meas.pure_bind]
        rw [parStep_inr hI π₁ π₂ ⟨x₁, x₂, .last₁ false (some p₂)⟩
          (y := ⟨x₁, p₂.2, .last₂ false none⟩) (b := false) (pend := none) rfl rfl hc]
        simp only [parLaw, parLaw₁, parLaw₂, EventGameForm.pendLaw]
        rw [G₁.pathLawFrom_toFinsupp_terminal _ hT₁]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [FinDist.toFinsupp_map, Meas.bind_map, Meas.bind_congr (k' := fun p₁ =>
          Meas.pair (G₁.contLaw (G₁.lift π₁) x₁ p₁) (G₂.contLaw (G₂.lift π₂) x₂ p₂))
          fun p₁ _ => ?_, Meas.bind_pair_left]
        · simp only [parLaw, parLaw₁, parLaw₂, EventGameForm.pendLaw]
          rw [hL₁ hT₁]
        · exact parStep_race hI π₁ π₂ _ p₁ hc
  · -- inside an event of component 1
    simp only [ParMid] at hmid
    simp only [parPre]
    rw [FinDist.toFinsupp_map, Meas.bind_map, Meas.bind_congr (k' := fun p =>
      Meas.pair (G₁.contLaw (G₁.lift π₁) x₁ p) (G₂.pendLaw (G₂.lift π₂) x₂ pend))
      fun p _ => ?_, Meas.bind_pair_left]
    · simp only [parLaw, parLaw₁, parLaw₂]
      rw [hL₁ hmid]
    · exact parStep_inl hI π₁ π₂ _ (b := true) (pend := pend) rfl rfl
  · rcases pend with _ | p₁
    · -- component 2 alone
      simp only [parPre, ne_eq, FinDist.map_entries_eq_nil] at he ⊢
      have hT₂ := (G₂.isTerminal_eq_false_iff).2 he
      rw [FinDist.toFinsupp_map, Meas.bind_map, Meas.bind_congr (k' := fun p =>
        Meas.pair (Meas.pure []) (G₂.contLaw (G₂.lift π₂) x₂ p)) fun p hp => ?_,
        Meas.bind_pair_right]
      · simp only [parLaw, parLaw₁, parLaw₂, EventGameForm.pendLaw]
        rw [hL₂ hT₂]
      · exact parStep_inr hI π₁ π₂ _ (b := false) (pend := none) rfl rfl
          (FinDist.charges_of_mem_support hp)
    · -- component 1's draw is pending
      simp only [parPre] at he ⊢
      cases hT₂ : G₂.isTerminal x₂ with
      | true =>
        simp only [↓reduceIte, FinDist.toFinsupp_pure, Meas.pure_bind]
        rw [parStep_inl hI π₁ π₂ ⟨x₁, x₂, .last₂ false (some p₁)⟩
          (y := ⟨p₁.2, x₂, .last₁ false none⟩) (b := false) (pend := none) rfl rfl]
        simp only [parLaw, parLaw₁, parLaw₂, EventGameForm.pendLaw]
        rw [G₂.pathLawFrom_toFinsupp_terminal _ hT₂]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [FinDist.toFinsupp_map, Meas.bind_map, Meas.bind_congr (k' := fun p₂ =>
          Meas.pair (G₁.contLaw (G₁.lift π₁) x₁ p₁) (G₂.contLaw (G₂.lift π₂) x₂ p₂))
          fun p₂ hp₂ => ?_, Meas.bind_pair_right]
        · simp only [parLaw, parLaw₁, parLaw₂, EventGameForm.pendLaw]
          rw [hL₂ hT₂]
        · exact parStep_race hI π₁ π₂ _ p₁ (FinDist.charges_of_mem_support hp₂)
  · -- inside an event of component 2
    simp only [ParMid] at hmid
    simp only [parPre]
    rw [FinDist.toFinsupp_map, Meas.bind_map, Meas.bind_congr (k' := fun p =>
      Meas.pair (G₁.pendLaw (G₁.lift π₁) x₁ pend) (G₂.contLaw (G₂.lift π₂) x₂ p))
      fun p hp => ?_, Meas.bind_pair_right]
    · simp only [parLaw, parLaw₁, parLaw₂]
      rw [hL₂ hmid]
    · exact parStep_inr hI π₁ π₂ _ (b := true) (pend := pend) rfl rfl
        (FinDist.charges_of_mem_support hp)

/-- **the induction on the product's fuel**: from a reachable state, with at least the sum of
the ranks as fuel, the law of the component moves of the product's histories is the law of the
remaining component moves -/
theorem par_split_fuel [IsOrderedRing K] [WaitWF D] [Nontrivial K]
    (hI : ParInfoAgrees G₁ G₂ κ I) {fixed₁ fixed₂ : K → D} (h₁ : G₁.WF) (h₂ : G₂.WF)
    (ht₁ : G₁.TimeInState fixed₁ c₁.t) (ht₂ : G₂.TimeInState fixed₂ c₂.t)
    (hw₁ : G₁.WaypointBeforeEnd) (hw₂ : G₂.WaypointBeforeEnd)
    (he₁ : G₁.EventTimeAt c₁) (he₂ : G₂.EventTimeAt c₂)
    (hn₁ : G₁.EventNotEarly c₁) (hn₂ : G₂.EventNotEarly c₂) {π₁ : Profile S₁ K}
    {π₂ : Profile S₂ K} (hπ₁ : π₁.OnMenu) (hπ₂ : π₂.OnMenu) :
    ∀ n (x : ParState S₁ S₂ X₁ X₂), ParInv G₁ G₂ c₁ c₂ x → ParMid G₁ G₂ x →
      G₁.rank x.s₁ + G₂.rank x.s₂ ≤ n →
      (((G₁.par G₂ c₁ c₂ κ I fixed tie).pathLaw
          ((G₁.par G₂ c₁ c₂ κ I fixed tie).lift (Profile.par π₁ π₂)) n x).map
          (parSplit κ)).toFinsupp
        = parLaw G₁ G₂ (G₁.lift π₁) (G₂.lift π₂) x := by
  intro n
  induction n with
  | zero =>
    intro x hinv _ hr
    have hT₁ := G₁.isTerminal_of_rank_eq_zero h₁ (by omega : G₁.rank x.s₁ = 0)
    have hT₂ := G₂.isTerminal_of_rank_eq_zero h₂ (by omega : G₂.rank x.s₂ = 0)
    rw [parLaw_of_terminal π₁ π₂ hinv hT₁ hT₂]
    exact FinDist.toFinsupp_pure _
  | succ n ih =>
    intro x hinv hmid hr
    cases ht : (G₁.par G₂ c₁ c₂ κ I fixed tie).isTerminal x with
    | true =>
      simp only [EventGameForm.pathLaw, ht, ↓reduceIte]
      rw [parLaw_terminal π₁ π₂ hinv hmid ht]
      exact FinDist.toFinsupp_pure _
    | false =>
      simp only [EventGameForm.pathLaw, ht, Bool.false_eq_true, ↓reduceIte]
      rw [FinDist.toFinsupp_map, FinDist.toFinsupp_bind, Meas.map_bind,
        Meas.bind_congr (k' := fun m => Meas.map (splitCons m)
          (parLaw G₁ G₂ (G₁.lift π₁) (G₂.lift π₂) m.dst)) fun m hm => ?_,
        EventGameForm.moveLaw_bind_toFinsupp]
      · exact parLaw_step hI h₁ h₂ hπ₁ hπ₂ hinv hmid ht
      · obtain ⟨hs, hmv, -⟩ := EventGameForm.moveLaw_charges _ (par_lift_onMenu hπ₁ hπ₂)
          (FinDist.charges_of_mem_support hm)
        have hinv' := parInv_step hI ht₁ ht₂ he₁ he₂ hn₁ hn₂ hmv (hs ▸ hinv)
        have hmid' := parMid_step hI hw₁ hw₂ hmv
        have hr' := par_rankLaw hI h₁.rank_lt h₂.rank_lt m hmv
        rw [hs] at hr'
        change G₁.rank m.dst.s₁ + G₂.rank m.dst.s₂ < G₁.rank x.s₁ + G₂.rank x.s₂ at hr'
        rw [← ih m.dst hinv' hmid' (by omega), FinDist.toFinsupp_map, FinDist.toFinsupp_map,
          Meas.map_map, Meas.map_map]
        simp only [Function.comp_def, parSplit_cons]

end Split

/-- **independence of the parallel product** (ruling 47 (c)): from a start state with equal
times, under the goal-wise product of two profiles on the menu, the law of the component moves
of the product's histories is the product of the components' path laws, whatever the order at
ties.  `InstantSubmoves` of the components is not used. -/
theorem par_split [CommRing K] [LinearOrder K] [IsOrderedRing K] [NoWait D] [WaitWF D]
    [DecidableEq X₁] [DecidableEq X₂] {G₁ : EventGameForm S₁ X₁ K D}
    {G₂ : EventGameForm S₂ X₂ K D} {c₁ : TimeData S₁ X₁ K} {c₂ : TimeData S₂ X₂ K}
    {κ : S₂.M → S₁.M} {I : S₁.M → ParState S₁ S₂ X₁ X₂ → S₁.B × S₂.B} (fixed : K → D)
    (tie : S₁.E → X₁ → S₂.E → X₂ → Bool) (hI : ParInfoAgrees G₁ G₂ κ I)
    {fixed₁ fixed₂ : K → D} (h₁ : G₁.WF) (h₂ : G₂.WF)
    (ht₁ : G₁.TimeInState fixed₁ c₁.t) (ht₂ : G₂.TimeInState fixed₂ c₂.t)
    (_hi₁ : G₁.InstantSubmoves) (_hi₂ : G₂.InstantSubmoves)
    (hw₁ : G₁.WaypointBeforeEnd) (hw₂ : G₂.WaypointBeforeEnd)
    (he₁ : G₁.EventTimeAt c₁) (he₂ : G₂.EventTimeAt c₂)
    (hn₁ : G₁.EventNotEarly c₁) (hn₂ : G₂.EventNotEarly c₂) {x₁ : X₁} {x₂ : X₂}
    (h0 : c₁.t x₁ = c₂.t x₂) (π₁ : Profile S₁ K) (π₂ : Profile S₂ K) (hπ₁ : π₁.OnMenu)
    (hπ₂ : π₂.OnMenu) :
    (((G₁.par G₂ c₁ c₂ κ I fixed tie).pathLawFrom
        ((G₁.par G₂ c₁ c₂ κ I fixed tie).lift (Profile.par π₁ π₂)) ⟨x₁, x₂, .start⟩).map
        (parSplit κ)).toFinsupp
      = ((G₁.pathLawFrom (G₁.lift π₁) x₁).bind fun h₁ =>
          (G₂.pathLawFrom (G₂.lift π₂) x₂).map fun h₂ => (h₁, h₂)).toFinsupp := by
  rcases subsingleton_or_nontrivial K with hK | hK
  · ext
    exact Subsingleton.elim _ _
  rw [EventGameForm.pathLawFrom]
  refine (par_split_fuel (fixed := fixed) (tie := tie) hI h₁ h₂ ht₁ ht₂ hw₁ hw₂ he₁ he₂ hn₁
    hn₂ hπ₁ hπ₂ _ ⟨x₁, x₂, .start⟩ (parInv_start hn₁ hn₂ h0) trivial le_rfl).trans ?_
  simp only [FinDist.toFinsupp_bind, FinDist.toFinsupp_map]
  rfl

end SafeAgents
