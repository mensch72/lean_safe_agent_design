import SafeAgents.Models.Domains.RoundCopy
import SafeAgents.Power.Axioms.TickReadings

/-!
# The copying by round count: capabilities and the candidate axiom

The capabilities of the copy (`EventGameForm.roundCopy_gac` and the others,
`HumanModel.roundCopy_cap`), the candidate axiom `AxiomRoundCopy` with its parts per level (ruling
84), and the situations of the copy (`RoundCopy.sit`). The copy itself is in
`SafeAgents/Models/Domains/RoundCopy.lean`; the statements on the paper's formulas are trial
statements.

Moved from `Trial/Power/RoundCopy.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification:
`notes/semi-markov-domain.md`, Section 11.3; ruling 84 (c).
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

/-! ### The copy of a form -/

namespace EventGameForm

variable (G : EventGameForm S X K D)

theorem roundCopy_hit (g : X → Bool) (m : Move S (X × ℕ)) :
    G.roundCopy.hit (fun x => g x.1) m = G.hit g m.fst := rfl

/-! ### Linear metrics are unchanged -/

section Linear

variable [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]

/-- **GAC below the start state is unchanged**, for every weight -/
theorem roundCopy_gacBelow (hG : G.RankLaw) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (w : Move S X → K) (g : X → Bool) (cont : X → K) (x : X) (n : ℕ) :
    G.roundCopy.gacBelow (fun m => w m.fst) σ.onCopy (fun x => g x.1) (fun x => cont x.1) (x, n)
      = G.gacBelow w σ g cont x := by
  unfold gacBelow
  have := congrFun (G.roundCopy_linValue hG hσ w (fun m => if G.hit g m then (1 : K) else 0)
    (fun m => if G.hit g m then 0 else 1) cont) (x, n)
  exact this

/-- **GAC is unchanged**, for every weight -/
theorem roundCopy_gac (hG : G.RankLaw) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (w : Move S X → K) (g : X → Bool) (cont : X → K) (x : X) (n : ℕ) :
    G.roundCopy.gac (fun m => w m.fst) σ.onCopy (fun x => g x.1) (fun x => cont x.1) (x, n)
      = G.gac w σ g cont x := by
  unfold gac
  rw [roundCopy_gacBelow G hG hσ]

/-- **the capability of a waypoint sequence is unchanged**, for every weight, where the policies
of the legs charge menu actions only -/
theorem roundCopy_seqCap (hG : G.RankLaw) (w : Move S X → K) (legs : List (Leg S X K))
    (hlegs : ∀ l ∈ legs, l.1.OnMenu G) (cont : X → ℕ → K) (x : X) (n : ℕ) :
    G.roundCopy.seqCap (fun m => w m.fst)
        (legs.map fun l => (l.1.onCopy, fun y : X × ℕ => l.2 y.1)) (fun y j => cont y.1 j) (x, n)
      = G.seqCap w legs cont x := by
  unfold seqCap
  have hc : G.roundCopy.seqConst
        (legs.map fun l => (l.1.onCopy, fun y : X × ℕ => l.2 y.1)).length
        (fun y j => cont y.1 j)
      = G.seqConst legs.length cont ∘ fun s : (X × ℕ) × ℕ => (s.1.1, s.2) := by
    funext s
    simp only [seqConst, List.length_map, Function.comp, roundCopy_isTerminal]
  rw [hc]
  have hl : ∀ l ∈ legs.map (fun l : Leg S X K => (l.1.onCopy, fun y : X × ℕ => l.2 y.1)),
      l.1.OnMenu G.roundCopy := by
    intro l hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact G.onCopy_onMenu (hlegs l' hl')
  have := linSolve_lump_toKern (fun s : (X × ℕ) × ℕ => (s.1.1, s.2))
    (G.roundCopy.seqKernel_rankDecreasing (G.roundCopy_rankLaw hG) (fun m => w m.fst) _ hl)
    (G.seqKernel_rankDecreasing hG w legs hlegs) (G.seqConst legs.length cont) fun s => by
      obtain ⟨⟨x, n⟩, j⟩ := s
      simp only [seqKernel, List.getElem?_map]
      cases legs[j]? with
      | none => rfl
      | some st =>
        simp only [Option.map_some, moveLawAt, roundCopy_moveLaw, FinDist.reweight_map',
          FinDist.map_map']
        rfl
  exact congrFun this ((x, n), 0)

end Linear

end EventGameForm

/-! ### The copy of a world model and of a record -/

theorem Meaning.reachTarget_comap {X Y : Type} (f : Y → X) (m : Meaning X) (y : Y) :
    (m.comap f).reachTarget y = m.reachTarget (f y) := by
  cases m <;> rfl

section Record

variable {Γ A : Type} {H : HumanModel S (GoalSet Γ A X K) A X K}

/-- **the capability of a goal is unchanged**, for every weight, where the policies of its aims
charge menu actions only: a reach goal by `roundCopy_gac`, a waypoint sequence by
`roundCopy_seqCap` -/
theorem HumanModel.roundCopy_cap [Semiring K] {G : EventGameForm S X K D} (hG : G.RankLaw)
    (w : Move S X → K) (π : Profile S K) (h : S.M) (cont : X → ℕ → K) (g : Γ)
    (hσ : ∀ a ∈ (H.goals h).aims g, (H.aimed G π h a).OnMenu G) (x : X) (n : ℕ) :
    H.roundCopy.cap G.roundCopy (fun m => w m.fst) π h (fun y k => cont y.1 k) g (x, n)
      = H.cap G w π h cont g x := by
  unfold HumanModel.cap
  cases hm : (H.goals h).meaning g with
  | reach t =>
    have hm' : (H.roundCopy.goals h).meaning g = Meaning.reach fun y => t y.1 := by
      show ((H.goals h).meaning g).comap Prod.fst = _
      rw [hm]; rfl
    rw [hm']
    show H.roundCopy.capability G.roundCopy _ π h _ (Meaning.reach _) ((H.goals h).aims g) (x, n)
      = H.capability G w π h cont (Meaning.reach t) ((H.goals h).aims g) x
    cases ha : (H.goals h).aims g with
    | nil => rfl
    | cons a l =>
      cases l with
      | nil =>
        simp only [HumanModel.capability]
        rw [HumanModel.roundCopy_aimed]
        exact G.roundCopy_gac hG (hσ a (by rw [ha]; exact List.mem_singleton_self a)) w t
          (fun x => cont x 0) x n
      | cons b l => rfl
  | waypoints cells =>
    have hm' : (H.roundCopy.goals h).meaning g
        = Meaning.waypoints (cells.map fun c y => c y.1) := by
      show ((H.goals h).meaning g).comap Prod.fst = _
      rw [hm]; rfl
    rw [hm']
    show G.roundCopy.seqCap _ ((((H.goals h).aims g).map fun a =>
        (H.aimed G π h a).onCopy).zip (cells.map fun c y => c y.1)) _ (x, n)
      = G.seqCap w ((((H.goals h).aims g).map (H.aimed G π h)).zip cells) cont x
    rw [zip_onCopy]
    refine G.roundCopy_seqCap hG w _ (fun l hl => ?_) cont x n
    obtain ⟨a, ha, hl1⟩ := List.mem_map.1 (List.of_mem_zip hl).1
    rw [← hl1]
    exact hσ a ha

end Record

/-! ### The candidate axiom for the abstract objects, and the reach of the Tick domain -/

section Abstract

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **the candidate axiom of the copying by round count, level C** -/
def AxiomRoundCopyC (C : GACObject K) : Prop :=
  ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K)
    (π : Profile S K), RoundMember W H π → ∀ h g x n,
      C.val W.roundCopy H.roundCopy π h g (x, n) = C.val W H π h g x

/-- **level I** -/
def AxiomRoundCopyI (I : IPObject K) : Prop :=
  ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K)
    (π : Profile S K), RoundMember W H π → ∀ h x n,
      I.val W.roundCopy H.roundCopy π h (x, n) = I.val W H π h x

/-- **level P**, with the counted humans of the record -/
def AxiomRoundCopyP (P : PPObject K) : Prop :=
  ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K)
    (π : Profile S K), RoundMember W H π → ∀ x n,
      P.val W.roundCopy H.roundCopy π H.roundCopy.relevant (x, n) = P.val W H π H.relevant x

/-- **level T**, along the projection of the history -/
def AxiomRoundCopyT (T : TPObject K) : Prop :=
  ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K)
    (π : Profile S K), RoundMember W H π → ∀ x n (hist : List (Move S (X × ℕ))),
      T.val W.roundCopy H.roundCopy π H.roundCopy.relevant (x, n) hist
        = T.val W H π H.relevant x (hist.map Move.fst)

/-- **level L** -/
def AxiomRoundCopyL (L : LPObject K) : Prop :=
  ∀ {S : GameSig} {Γ X : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K)
    (π : Profile S K), RoundMember W H π → ∀ x n,
      L.val W.roundCopy H.roundCopy π π H.roundCopy.relevant (x, n) = L.val W H π π H.relevant x

/-- **the candidate axiom of the copying by round count** (ruling 84 (c)): at the levels C, I, P,
T and L, the values of the objects on the copy of a member of the Round domain are those on the
member -/
def AxiomRoundCopy (C : GACObject K) (I : IPObject K) (P : PPObject K) (T : TPObject K)
    (L : LPObject K) : Prop :=
  AxiomRoundCopyC C ∧ AxiomRoundCopyI I ∧ AxiomRoundCopyP P ∧ AxiomRoundCopyT T ∧
    AxiomRoundCopyL L

/-- **the situation of the Tick domain of the copy** of a member of the Round domain -/
def RoundCopy.sit [DecidableEq X] {Γ : Type} (W : WorldModel S X K)
    (H : HumanModel S (GoalSet Γ Γ X K) Γ X K) (r : S.M) (humans : List S.M) (stage : X → ℕ)
    (π : Profile S K) : TickSit K where
  S := S
  X := X × ℕ
  Γ := Γ
  decX := inferInstance
  W := W.roundCopy
  H := H.roundCopy
  r := r
  humans := humans
  start := fun x => stage x.1 == 0
  t := fun x => (x.2 : ℤ)
  τ := fun y => (y.2 : ℤ) + 1
  π := π

/-- **the copy of a member is an admissible situation of the Tick domain**, with every robot
policy -/
theorem RoundCopy.sit_adm [DecidableEq X] {Γ : Type} {W : WorldModel S X K}
    {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M} {humans : List S.M} {stage : X → ℕ}
    (hR : IsRound W H r humans stage) {π : Profile S K} (hπ : π.IsPolicy) :
    (RoundCopy.sit W H r humans stage π).Adm := by
  have hT := hR.roundCopy_isTick
  refine ⟨hT, hπ, Coverage.weak (fun h hh x hx => ?_) hT.dataWF.2 π⟩
  obtain ⟨g, hg, t, ht, htx⟩ := hR.coverage h hh x.1 (by simpa [RoundCopy.sit] using hx)
  refine ⟨g, hg, fun y => t y.1, ?_, htx⟩
  show ((H.goals h).meaning g).comap Prod.fst = _
  rw [ht]; rfl

/-- **every statement on the Tick domain reaches every member of the Round domain** (ruling 84
(c)): under the candidate axiom, the copy of a member with a robot policy is an admissible
situation of the Tick domain whose values at `(x, n)` are those of the member at `x` (along the
projection of the history for T); so what holds of the values at every admissible situation of
the Tick domain holds of the member -/
theorem RoundCopy.reaches [DecidableEq X] {Γ : Type} {C : GACObject K} {I : IPObject K}
    {P : PPObject K} {T : TPObject K} {L : LPObject K} (hax : AxiomRoundCopy C I P T L)
    {W : WorldModel S X K} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M}
    {humans : List S.M} {stage : X → ℕ} (hR : IsRound W H r humans stage) {π : Profile S K}
    (hπ : π.IsPolicy) :
    (RoundCopy.sit W H r humans stage π).Adm ∧
    (∀ h g x n, (RoundCopy.sit W H r humans stage π).capv C h g (x, n) = C.val W H π h g x) ∧
    (∀ h x n, (RoundCopy.sit W H r humans stage π).ipv I h (x, n) = I.val W H π h x) ∧
    (∀ x n, (RoundCopy.sit W H r humans stage π).ppv P (x, n) = P.val W H π H.relevant x) ∧
    (∀ x n hist, (RoundCopy.sit W H r humans stage π).tpv T (x, n) hist
      = T.val W H π H.relevant x (hist.map Move.fst)) ∧
    (∀ x n, (RoundCopy.sit W H r humans stage π).lpv L (x, n) = L.val W H π π H.relevant x) := by
  have hm : RoundMember W H π := ⟨hπ, r, humans, stage, hR⟩
  exact ⟨RoundCopy.sit_adm hR hπ, fun h g x n => hax.1 W H π hm h g x n,
    fun h x n => hax.2.1 W H π hm h x n, fun x n => hax.2.2.1 W H π hm x n,
    fun x n hist => hax.2.2.2.1 W H π hm x n hist, fun x n => hax.2.2.2.2 W H π hm x n⟩

end Abstract

end SafeAgents
