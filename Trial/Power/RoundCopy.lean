import Trial.Power.SemiMarkovReadings
import Trial.Power.SemiMarkovExamples

/-!
# Trial: the copying by round count (plan tasks 2.20 and 2.1 (b); ruling 84 (c))

The specification is `notes/semi-markov-domain.md`, Section 11.3.  The copy of an event game form
has the states `X × ℕ`: a state and the number of rounds so far.  Its draws, menus, information,
laws of waiting and rank are those of the state; a move that ends an event raises the count by 1,
a move inside an event keeps it (`EventGameForm.roundCopy`, `WorldModel.roundCopy`).  The
record's goals read the state (`Meaning.comap`, `GoalSet.comap`, `HumanModel.roundCopy`); its
joint policies read information states, which the copy keeps, so they and the robot's profile
serve the copy as they are.

On a member of the Round domain the count is the round count, and the copy is a member of the
Tick domain with the time `t (x, n) = n` and the event time `n + 1`
(`IsRound.roundCopy_isTick`), whether or not the member has a time function: the copy of example
(S1) (`SemiMarkovExample.Ungraded`) is in the Tick domain
(`SemiMarkovExample.Ungraded.copy_isTick`).

**The metrics are unchanged.**  The copy is an exact lumping along `Prod.fst`: the law of a move at
`(x, n)` is the law at `x` with the counts attached (`roundCopy_moveLaw`), so every linear metric
whose data are read through the projection of the moves has at `(x, n)` its value at `x`
(`roundCopy_linValue`, by the core's `linSolve_lump_toKern`).  Proved: GAC for every weight
(`roundCopy_gacBelow`, `roundCopy_gac`), the capability of a waypoint sequence
(`roundCopy_seqCap`), the capabilities of the record's goals of both kinds
(`HumanModel.roundCopy_cap`), the path law (`roundCopy_pathLaw`: its image along the projection
is the path law at the state), and the concrete forms of `SMConcrete` (`smC`, `smIP`, `smPP`, both
readings of T, `smTPEv` and `smTPInst`, along the projection of the history, and L, `smLP`), for
listed goals whose aims have policies on the menus (`SMConcrete.CopyOK`).

**The abstract objects.**  For an object of part (e) invariance under the copying is not a
theorem: an object is any function on models.  It is the candidate axiom `AxiomRoundCopy` (the
levels C, I, P, T and L, on the members of the Round domain; a definition, not an axiom of Lean).
Under it the copy of every member with a robot policy is an admissible situation of the Tick
domain with the same values at `(x, n)` (`RoundCopy.reaches`), so every statement on the Tick
domain about the values at admissible situations reaches every member of the Round domain.

## Choices to revisit

* The invariance of the capabilities asks the policies of the aims to be on the menus
  (`SMConcrete.CopyOK`), a hypothesis, not derived from the well-formedness of the record.
* The count is a natural number from 0 at the importance's support; the copy has every count at
  every state, most of them unreachable.
-/

namespace SafeAgents

variable {S : GameSig} {X K D : Type}

/-! ### List algebra of finite laws -/

namespace FinDist

variable {α β γ : Type}

theorem map_bind' [Mul K] (d : FinDist K α) (f : α → FinDist K β) (g : β → γ) :
    (d.bind f).map g = d.bind fun a => (f a).map g := by
  simp [bind, map, List.map_flatMap, List.map_map, Function.comp_def]

theorem bind_map' [Mul K] (d : FinDist K α) (f : α → β) (g : β → FinDist K γ) :
    (d.map f).bind g = d.bind fun a => g (f a) := by
  simp [bind, map, List.flatMap_map]

theorem map_map' (d : FinDist K α) (f : α → β) (g : β → γ) :
    (d.map f).map g = d.map (g ∘ f) := by
  simp [map, List.map_map, Function.comp_def]

theorem reweight_map' [Mul K] (d : FinDist K α) (f : α → β) (w : β → K) :
    (d.map f).reweight w = (d.reweight (w ∘ f)).map f := by
  simp [reweight, map, List.map_map, Function.comp_def]

theorem bind_congr' [Mul K] (d : FinDist K α) {f g : α → FinDist K β}
    (h : ∀ a, f a = g a) : d.bind f = d.bind g := by
  rw [funext h]

end FinDist

/-! ### The copy of a form -/

/-- the move of a copy as a move of the form: the counts left out -/
def Move.fst (m : Move S (X × ℕ)) : Move S X := ⟨m.src.1, m.e, m.y.1, m.a, m.dst.1⟩

/-- a state policy of the form as a state policy of the copy: it reads the state -/
def StatePolicy.onCopy (σ : StatePolicy S X K) : StatePolicy S (X × ℕ) K := fun e y => σ e y.1

namespace EventGameForm

/-- **the copy by round count**: the states carry the number of events so far; a move that ends an
event raises it by 1, a move inside an event keeps it; everything else is read at the state -/
def roundCopy (G : EventGameForm S X K D) : EventGameForm S (X × ℕ) K D where
  info := fun i x => G.info i x.1
  pre := fun x => (G.pre x.1).map fun p => (p.1, (p.2, x.2))
  land := fun e y a => (G.land e y.1 a).map fun x' => (x', if G.wp e y.1 then y.2 + 1 else y.2)
  hold := fun m => G.hold m.fst
  wp := fun e y => G.wp e y.1
  rank := fun x => G.rank x.1

variable (G : EventGameForm S X K D)

/-- a move of the form as a move of the copy, from the count `n` -/
def liftMove (n : ℕ) (m : Move S X) : Move S (X × ℕ) :=
  ⟨(m.src, n), m.e, (m.y, n), m.a, (m.dst, if G.wp m.e m.y then n + 1 else n)⟩

theorem fst_liftMove (n : ℕ) (m : Move S X) : (G.liftMove n m).fst = m := rfl

theorem roundCopy_isTerminal (x : X × ℕ) : G.roundCopy.isTerminal x = G.isTerminal x.1 := by
  simp [isTerminal, roundCopy, FinDist.map]

theorem roundCopy_menuAt (e : S.E) (y : X × ℕ) : G.roundCopy.menuAt e y = G.menuAt e y.1 := rfl

theorem roundCopy_weight (δ : D → K) (m : Move S (X × ℕ)) :
    G.roundCopy.weight δ m = G.weight δ m.fst := rfl

theorem roundCopy_hit (g : X → Bool) (m : Move S (X × ℕ)) :
    G.roundCopy.hit (fun x => g x.1) m = G.hit g m.fst := rfl

/-- **the law of a move of the copy**: the law at the state, with the counts attached -/
theorem roundCopy_moveLaw [Semiring K] (σ : StatePolicy S X K) (x : X) (n : ℕ) :
    G.roundCopy.moveLaw σ.onCopy (x, n) = (G.moveLaw σ x).map (G.liftMove n) := by
  simp only [moveLaw, roundCopy, StatePolicy.onCopy, FinDist.bind_map', FinDist.map_bind',
    FinDist.map_map']
  rfl

section Moves

variable [Zero K]

theorem charges_roundCopy_pre {x : X × ℕ} {p : S.E × (X × ℕ)}
    (h : (G.roundCopy.pre x).Charges p) : (G.pre x.1).Charges (p.1, p.2.1) ∧ p.2.2 = x.2 := by
  obtain ⟨q, hq, rfl⟩ := FinDist.charges_map_iff.1 h
  exact ⟨hq, rfl⟩

theorem charges_roundCopy_pre_iff {x : X} {n : ℕ} {e : S.E} {y : X} {k : ℕ} :
    (G.roundCopy.pre (x, n)).Charges (e, (y, k)) ↔ (G.pre x).Charges (e, y) ∧ k = n := by
  constructor
  · intro h
    exact ⟨(G.charges_roundCopy_pre h).1, (G.charges_roundCopy_pre h).2⟩
  · rintro ⟨h, rfl⟩
    exact FinDist.charges_map_iff.2 ⟨(e, y), h, rfl⟩

/-- **a move of the copy is a move of the form**, with the count kept to the pre-event state and
raised at the end of an event -/
theorem roundCopy_isMove {m : Move S (X × ℕ)} (hm : G.roundCopy.IsMove m) :
    G.IsMove m.fst ∧ m.y.2 = m.src.2 ∧
      m.dst.2 = if G.wp m.e m.y.1 then m.y.2 + 1 else m.y.2 := by
  obtain ⟨h1, h2, h3⟩ := hm
  obtain ⟨h1', hy⟩ := G.charges_roundCopy_pre h1
  obtain ⟨x', hx', hd⟩ := FinDist.charges_map_iff.1 h3
  refine ⟨⟨h1', h2, ?_⟩, hy, ?_⟩
  · show (G.land m.e m.y.1 m.a).Charges m.dst.1
    rw [← hd]
    exact hx'
  · rw [← hd]

/-- a move of the form lifted from the count `n` is a move of the copy -/
theorem liftMove_isMove {m : Move S X} (hm : G.IsMove m) (n : ℕ) :
    G.roundCopy.IsMove (G.liftMove n m) := by
  obtain ⟨h1, h2, h3⟩ := hm
  exact ⟨FinDist.charges_map_iff.2 ⟨(m.e, m.y), h1, rfl⟩, h2,
    FinDist.charges_map_iff.2 ⟨m.dst, h3, rfl⟩⟩

theorem roundCopy_rankLaw (hG : G.RankLaw) : G.roundCopy.RankLaw := fun m hm =>
  hG m.fst (G.roundCopy_isMove hm).1

theorem onCopy_onMenu {σ : StatePolicy S X K} (hσ : σ.OnMenu G) :
    σ.onCopy.OnMenu G.roundCopy := fun e y a ha => hσ e y.1 a ha

end Moves

/-! ### Linear metrics are unchanged -/

section Linear

variable [Semiring K] {V : Type} [AddCommMonoid V] [Module K V]

/-- **every linear metric whose data are read through the projection is unchanged**: at `(x, n)`
its value at `x` -/
theorem roundCopy_linValue (hG : G.RankLaw) {σ : StatePolicy S X K} (hσ : σ.OnMenu G)
    (w : Move S X → K) (cm : Move S X → V) (κ : Move S X → K) (cont : X → V) :
    G.roundCopy.linValue (fun m => w m.fst) σ.onCopy (fun m => cm m.fst) (fun m => κ m.fst)
        (fun x => cont x.1)
      = fun x => G.linValue w σ cm κ cont x.1 := by
  unfold linValue
  have hc : G.roundCopy.linConst σ.onCopy (fun m => w m.fst • cm m.fst) (fun x => cont x.1)
      = G.linConst σ (fun m => w m • cm m) cont ∘ Prod.fst := by
    funext x
    obtain ⟨x, n⟩ := x
    simp only [linConst, Function.comp, roundCopy_isTerminal, roundCopy_moveLaw,
      FinDist.expect_map, fst_liftMove]
  rw [hc]
  exact linSolve_lump_toKern Prod.fst
    (linKernel_rankDecreasing _ (G.roundCopy_rankLaw hG) _ (G.onCopy_onMenu hσ) _)
    (linKernel_rankDecreasing _ hG _ hσ _) _ fun x => by
      obtain ⟨x, n⟩ := x
      simp only [linKernel, roundCopy_moveLaw, FinDist.reweight_map', FinDist.map_map']
      rfl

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

/-- **the path law of the copy has the path law of the state as its image** -/
theorem roundCopy_pathLaw (σ : StatePolicy S X K) :
    ∀ (k : ℕ) (x : X) (n : ℕ),
      (G.roundCopy.pathLaw σ.onCopy k (x, n)).map (List.map Move.fst) = G.pathLaw σ k x := by
  intro k
  induction k with
  | zero => intro x n; simp [pathLaw, FinDist.pure, FinDist.map]
  | succ k ih =>
    intro x n
    simp only [pathLaw, roundCopy_isTerminal]
    split_ifs
    · simp [FinDist.pure, FinDist.map]
    · rw [roundCopy_moveLaw, FinDist.bind_map', FinDist.map_bind']
      refine FinDist.bind_congr' _ fun m => ?_
      rw [FinDist.map_map']
      have := ih m.dst (if G.wp m.e m.y then n + 1 else n)
      rw [← this, FinDist.map_map']
      rfl

theorem roundCopy_pathLawFrom (σ : StatePolicy S X K) (x : X) (n : ℕ) :
    (G.roundCopy.pathLawFrom σ.onCopy (x, n)).map (List.map Move.fst) = G.pathLawFrom σ x :=
  G.roundCopy_pathLaw σ (G.rank x) x n

omit [Semiring K] in
/-- the closed policy of the copy is that of the form: the copy keeps the information -/
theorem roundCopy_closeWith (own : S.M → Bool) (π : Profile S K) (τ : InfoPolicy S K) :
    G.roundCopy.closeWith own π τ = (G.closeWith own π τ).onCopy := rfl

end Linear

/-! ### Well-formedness -/

/-- **the copy of a well-formed form is well-formed** -/
theorem roundCopy_wf [Semiring K] [PartialOrder K] [WaitWF D] {G : EventGameForm S X K D}
    (hG : G.WF) : G.roundCopy.WF where
  pre_nonneg := fun x p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact hG.pre_nonneg x.1 q hq
  pre_mass := fun x => by
    rcases hG.pre_mass x.1 with h | h
    · exact Or.inl (by rw [roundCopy_isTerminal]; exact h)
    · refine Or.inr ?_
      simpa [FinDist.mass, roundCopy, FinDist.map, List.map_map, Function.comp_def] using h
  menu_ok := fun x p hp => hG.menu_ok x.1 (p.1, p.2.1) (G.charges_roundCopy_pre hp).1
  chance_forced := fun x p hp => hG.chance_forced x.1 (p.1, p.2.1) (G.charges_roundCopy_pre hp).1
  land_prob := fun x p hp a ha => by
    have := hG.land_prob x.1 (p.1, p.2.1) (G.charges_roundCopy_pre hp).1 a ha
    exact this.map _
  rank_lt := G.roundCopy_rankLaw hG.rank_lt
  hold_wf := fun m hm => hG.hold_wf m.fst (G.roundCopy_isMove hm).1

end EventGameForm

/-! ### The copy of a world model and of a record -/

/-- a meaning read through a map of states -/
def Meaning.comap {X Y : Type} (f : Y → X) : Meaning X → Meaning Y
  | .reach t => .reach fun y => t (f y)
  | .waypoints cells => .waypoints (cells.map fun c y => c (f y))

theorem Meaning.reachTarget_comap {X Y : Type} (f : Y → X) (m : Meaning X) (y : Y) :
    (m.comap f).reachTarget y = m.reachTarget (f y) := by
  cases m <;> rfl

/-- a goal set read through a map of states: the same goals, aims and volumes -/
def GoalSet.comap {Γ A Y : Type} (f : Y → X) (𝒢 : GoalSet Γ A X K) : GoalSet Γ A Y K where
  carrier := 𝒢.carrier
  meaning := fun g => (𝒢.meaning g).comap f
  aims := 𝒢.aims
  volume := 𝒢.volume

theorem GoalSet.comap_wf [Zero K] [LT K] {Γ A Y : Type} {𝒢 : GoalSet Γ A X K} (h : 𝒢.WF)
    (f : Y → X) : (𝒢.comap f).WF where
  volume_pos := h.volume_pos
  aims_reach := fun g t hg hm => by
    cases hmg : 𝒢.meaning g with
    | reach t' => exact h.aims_reach g t' hg hmg
    | waypoints cells => simp [GoalSet.comap, hmg, Meaning.comap] at hm
  aims_waypoints := fun g cells hg hm => by
    cases hmg : 𝒢.meaning g with
    | reach t' => simp [GoalSet.comap, hmg, Meaning.comap] at hm
    | waypoints cells' =>
      simp only [GoalSet.comap, hmg, Meaning.comap, Meaning.waypoints.injEq] at hm
      show (𝒢.aims g).length = cells.length
      rw [← hm, List.length_map]
      exact h.aims_waypoints g cells' hg hmg

theorem GoalSet.comap_listed {Γ Y : Type} (goals : List Γ) (target : Γ → X → Bool)
    (volume : Γ → K) (f : Y → X) :
    (GoalSet.listed goals target volume).comap f
      = GoalSet.listed goals (fun g y => target g (f y)) volume := rfl

/-- **the copy of a world model by round count**: the importance at the count 0 -/
def WorldModel.roundCopy (W : WorldModel S X K D) : WorldModel S (X × ℕ) K D :=
  { W.toEventGameForm.roundCopy with importance := W.importance.map fun x => (x, 0) }

/-- **the copy of a record**: the goals read the state; the movers, the joint policies (which read
information states) and the weights are those of the record -/
def HumanModel.roundCopy {Γ A : Type} (H : HumanModel S (GoalSet Γ A X K) A X K) :
    HumanModel S (GoalSet Γ A (X × ℕ) K) A (X × ℕ) K where
  own := H.own
  relevant := fun x => H.relevant x.1
  goals := fun h => (H.goals h).comap Prod.fst
  cond := H.cond
  joint := H.joint
  weight := H.weight

section Record

variable {Γ A : Type} {H : HumanModel S (GoalSet Γ A X K) A X K}

/-- the policy of a record under an aim, on the copy: that of the form, read at the state -/
theorem HumanModel.roundCopy_aimed (G : EventGameForm S X K D) (π : Profile S K) (h : S.M)
    (a : A) : H.roundCopy.aimed G.roundCopy π h a = (H.aimed G π h a).onCopy := rfl

/-- the policy of a record without an aim, on the copy -/
theorem HumanModel.roundCopy_plain (G : EventGameForm S X K D) (π : Profile S K) :
    H.roundCopy.plain G.roundCopy π = (H.plain G π).onCopy := rfl

theorem zip_onCopy [Semiring K] (as : List A) (cells : List (X → Bool))
    (f : A → StatePolicy S X K) :
    (as.map fun a => (f a).onCopy).zip (cells.map fun c (y : X × ℕ) => c y.1)
      = ((as.map f).zip cells).map fun l => (l.1.onCopy, fun y : X × ℕ => l.2 y.1) := by
  induction as generalizing cells with
  | nil => rfl
  | cons a as ih =>
    cases cells with
    | nil => rfl
    | cons c cells => simp only [List.map_cons, List.zip_cons_cons, ih]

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

/-- the laws of a joint policy on a group are kept by the copy -/
theorem InfoPolicy.IsPolicyOn.roundCopy [Semiring K] [PartialOrder K] {τ : InfoPolicy S K}
    {G : EventGameForm S X K D} {grp : S.M → Bool} (h : τ.IsPolicyOn G grp) :
    τ.IsPolicyOn G.roundCopy grp :=
  ⟨fun e he y a ha => h.onMenu e he y.1 a ha, fun x p hp hg hne =>
    h.prob x.1 (p.1, p.2.1) (G.charges_roundCopy_pre hp).1 hg hne⟩

/-- **the laws of a record are kept by the copy** -/
theorem HumanModel.roundCopy_wf [Semiring K] [PartialOrder K] {G : EventGameForm S X K D}
    (hH : H.WF G GoalSet.toGoalFamily) : H.roundCopy.WF G.roundCopy GoalSet.toGoalFamily where
  own_player := hH.own_player
  relevant_nodup := fun x => hH.relevant_nodup x.1
  relevant_believed := fun x => hH.relevant_believed x.1
  joint_isPolicy := hH.joint_isPolicy.roundCopy
  cond_isPolicy := fun x h hh g hg a ha => (hH.cond_isPolicy x.1 h hh g hg a ha).roundCopy

end Record

/-! ### The copy of a member of the Round domain is in the Tick domain -/

/-- **the copy of a member of the Round domain is a member of the Tick domain**, with the round
count as the time and the count plus 1 as the event time, whether or not the member has a time
function (ruling 84 (c)) -/
theorem IsRound.roundCopy_isTick [Ring K] [PartialOrder K] [IsOrderedRing K] {Γ : Type}
    {W : WorldModel S X K} {H : HumanModel S (GoalSet Γ Γ X K) Γ X K} {r : S.M}
    {humans : List S.M} {stage : X → ℕ} (hR : IsRound W H r humans stage) :
    IsTick W.roundCopy H.roundCopy r humans (fun x => stage x.1 == 0) (fun x => (x.2 : ℤ))
      fun y => (y.2 : ℤ) + 1 where
  gameWF := EventGameForm.roundCopy_wf hR.gameWF
  dataWF := ⟨HumanModel.roundCopy_wf hR.dataWF.1, fun h hh => GoalSet.comap_wf (hR.dataWF.2 h hh) _⟩
  flat := fun x h hh g hg => hR.flat x.1 h hh g hg
  unitWeights := fun x h hh => hR.unitWeights x.1 h hh
  robot := hR.robot
  relevant_eq := fun x => hR.relevant_eq x.1
  listed := fun h hh => by
    obtain ⟨goals, target, volume, hl⟩ := hR.listed h hh
    refine ⟨goals, fun g y => target g y.1, volume, ?_⟩
    show (H.goals h).comap Prod.fst = _
    rw [hl]; rfl
  reach := fun h hh g hg => by
    obtain ⟨t, ht⟩ := hR.reach h hh g hg
    refine ⟨fun y => t y.1, ?_⟩
    show ((H.goals h).meaning g).comap Prod.fst = _
    rw [ht]; rfl
  starts := ⟨fun m hm hw => hR.startStates.wp_lands m.fst
      (W.toEventGameForm.roundCopy_isMove hm).1 hw,
    fun m hm hw => hR.startStates.sub_lands m.fst (W.toEventGameForm.roundCopy_isMove hm).1 hw⟩
  time := fun m hm => by
    obtain ⟨hf, hy, hd⟩ := W.toEventGameForm.roundCopy_isMove hm
    refine ⟨fun hw => ?_, fun hw => ?_⟩
    · have hw' : W.wp m.fst.e m.fst.y = true := hw
      have h1 := hR.time m.fst hf
      simp only [hw', ↓reduceIte] at h1
      have hw'' : W.wp m.e m.y.1 = true := hw
      simp only [hw'', ↓reduceIte] at hd
      show W.hold m.fst = WaitLaw.fixed (((m.dst.2 : ℤ) : K) - ((m.src.2 : ℤ) : K))
      rw [h1, hd, hy]
      congr 1
      push_cast
      exact (add_sub_cancel_left _ _).symm
    · have hw' : W.wp m.e m.y.1 = false := hw
      simp only [hw', Bool.false_eq_true, ↓reduceIte] at hd
      show ((m.dst.2 : ℤ) : K) = ((m.src.2 : ℤ) : K)
      rw [hd, hy]
  unit := fun m hm hw => by
    obtain ⟨-, hy, hd⟩ := W.toEventGameForm.roundCopy_isMove hm
    have hw' : W.wp m.e m.y.1 = true := hw
    simp only [hw', ↓reduceIte] at hd
    right
    show (m.dst.2 : ℤ) = (m.src.2 : ℤ) + 1
    omega
  sub := fun m hm hw => by
    have h1 := hR.time m.fst (W.toEventGameForm.roundCopy_isMove hm).1
    have hw' : W.wp m.fst.e m.fst.y = false := hw
    simp only [hw', Bool.false_eq_true, ↓reduceIte] at h1
    exact h1
  events := by
    refine ⟨fun m hm hw => ?_, fun m hm hw p hp => ?_, fun x p hp => ?_⟩
    · obtain ⟨-, -, hd⟩ := W.toEventGameForm.roundCopy_isMove hm
      have hw' : W.wp m.e m.y.1 = true := hw
      simp only [hw', ↓reduceIte] at hd
      show ((m.dst.2 : ℤ) : K) = (((m.y.2 : ℤ) + 1 : ℤ) : K)
      rw [hd]
      push_cast
      rfl
    · obtain ⟨-, -, hd⟩ := W.toEventGameForm.roundCopy_isMove hm
      have hw' : W.wp m.e m.y.1 = false := hw
      simp only [hw', Bool.false_eq_true, ↓reduceIte] at hd
      have hp' := (W.toEventGameForm.charges_roundCopy_pre hp).2
      show ((((p.2.2 : ℤ) + 1 : ℤ)) : K) = (((m.y.2 : ℤ) + 1 : ℤ) : K)
      rw [hp', hd]
    · have hp' := (W.toEventGameForm.charges_roundCopy_pre hp).2
      show ((x.2 : ℤ) : K) ≤ (((p.2.2 : ℤ) + 1 : ℤ) : K)
      rw [hp']
      push_cast
      exact le_add_of_nonneg_right zero_le_one

/-! ### The concrete forms are unchanged -/

namespace SMConcrete

variable {Γ : Type}

/-- the hypothesis under which the capabilities of the listed goals `gl` transfer: the rank law,
and policies of the aims on the menus -/
def CopyOK (gl : S.M → List Γ) (W : WorldModel S X ℝ) (H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ)
    (π : Profile S ℝ) : Prop :=
  W.toEventGameForm.RankLaw ∧ ∀ h, ∀ g ∈ gl h,
    ∀ a ∈ (H.goals h).aims g, (H.aimed W.toEventGameForm π h a).OnMenu W.toEventGameForm

variable {gl : S.M → List Γ} {W : WorldModel S X ℝ} {H : HumanModel S (GoalSet Γ Γ X ℝ) Γ X ℝ}
  {π : Profile S ℝ}

/-- **the capability is unchanged** -/
theorem smC_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) {h : S.M} {g : Γ}
    (hg : g ∈ gl h) (x : X) (n : ℕ) :
    smC δ W.roundCopy H.roundCopy π h g (x, n) = smC δ W H π h g x :=
  HumanModel.roundCopy_cap hok.1 (W.weight δ) π h (fun _ _ => 0) g (hok.2 h g hg) x n

/-- **individual power is unchanged** -/
theorem smIP_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ : ℝ) (h : S.M) (x : X)
    (n : ℕ) : smIP δ ζ gl W.roundCopy H.roundCopy π h (x, n) = smIP δ ζ gl W H π h x := by
  unfold smIP
  congr 2
  exact List.map_congr_left fun g hg => by rw [smC_roundCopy hok δ hg]

/-- **the aggregate is unchanged**, with the counted humans read at the state -/
theorem smPP_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ)
    (who : X → List S.M) (x : X) (n : ℕ) :
    smPP δ ζ ξ gl W.roundCopy H.roundCopy π (fun y => who y.1) (x, n)
      = smPP δ ζ ξ gl W H π who x := by
  unfold smPP
  have : (fun h => smIP δ ζ gl W.roundCopy H.roundCopy π h (x, n))
      = fun h => smIP δ ζ gl W H π h x := funext fun h => smIP_roundCopy hok δ ζ h x n
  rw [this]

theorem tv_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ η : ℝ)
    (who : X → List S.M) (y : X × ℕ) :
    tv δ ζ ξ η gl W.roundCopy H.roundCopy π (fun y => who y.1) y = tv δ ζ ξ η gl W H π who y.1 := by
  unfold tv
  rw [smPP_roundCopy hok]

/-- the sum over the events, along the projection of the moves -/
theorem evFold_fst (w : Move S X → ℝ) (term : X → Move S X → ℝ) (last : X → ℝ)
    (w' : Move S (X × ℕ) → ℝ) (term' : X × ℕ → Move S (X × ℕ) → ℝ) (last' : X × ℕ → ℝ)
    (hw : ∀ m, w' m = w m.fst) (ht : ∀ y m, term' y m = term y.1 m.fst)
    (hl : ∀ y, last' y = last y.1) :
    ∀ (ms : List (Move S (X × ℕ))) (y : X × ℕ),
      evFold w' term' last' y ms = evFold w term last y.1 (ms.map Move.fst) := by
  intro ms
  induction ms with
  | nil => intro y; simp only [evFold, hl, List.map_nil]
  | cons m ms ih =>
    intro y
    simp only [evFold, List.map_cons, hw, ht, ih]
    rfl

theorem filter_wp_fst (hist : List (Move S (X × ℕ))) :
    (hist.filter fun m => W.roundCopy.wp m.e m.y).map Move.fst
      = (hist.map Move.fst).filter fun m => W.wp m.e m.y := by
  rw [List.filter_map]
  rfl

/-- **trajectory-specific power per event is unchanged** along the projection of the history -/
theorem smTPEv_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ)
    (δr : WaitLaw ℝ → ℝ) (η : ℝ) (who : X → List S.M) (x : X) (n : ℕ)
    (hist : List (Move S (X × ℕ))) :
    smTPEv δ ζ ξ δr η gl W.roundCopy H.roundCopy π (fun y => who y.1) (x, n) hist
      = smTPEv δ ζ ξ δr η gl W H π who x (hist.map Move.fst) := by
  unfold smTPEv
  rw [← filter_wp_fst]
  congr 2
  exact evFold_fst (fun m => δr (W.hold m))
    (fun y m => (1 - δr (W.hold m)) / (1 - δr (WaitLaw.fixed 1)) * tv δ ζ ξ η gl W H π who y)
    (tv δ ζ ξ η gl W H π who) _ _ _ (fun _ => rfl)
    (fun y m => by rw [tv_roundCopy hok]; rfl) (fun y => tv_roundCopy hok δ ζ ξ η who y) _ (x, n)

/-- **the capability at an instant state is unchanged** -/
theorem instCap_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) {h : S.M} {g : Γ}
    (hg : g ∈ gl h) (m : Move S (X × ℕ)) (d u : ℝ) :
    instCap δ W.roundCopy H.roundCopy π h g m d u = instCap δ W H π h g m.fst d u := by
  unfold instCap
  congr 1
  show ((W.land m.e m.y.1 m.a).map fun x' =>
      (x', if W.wp m.e m.y.1 then m.y.2 + 1 else m.y.2)).expect _ = _
  rw [FinDist.expect_map]
  congr 1
  funext x'
  rw [smC_roundCopy hok δ hg]
  exact congrArg (fun b => if b = true then (1 : ℝ) else smC δ W H π h g x')
    (Meaning.reachTarget_comap Prod.fst _ _)

theorem instP_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ : ℝ)
    (who : X → List S.M) (m : Move S (X × ℕ)) (d u : ℝ) :
    instP δ ζ ξ gl W.roundCopy H.roundCopy π (fun y => who y.1) m d u
      = instP δ ζ ξ gl W H π who m.fst d u := by
  unfold instP
  have : (fun h => Real.logb 2 ((gl h).map fun g =>
        instCap δ W.roundCopy H.roundCopy π h g m d u ^ ζ).sum)
      = fun h => Real.logb 2 ((gl h).map fun g => instCap δ W H π h g m.fst d u ^ ζ).sum := by
    funext h
    rw [List.map_congr_left fun g hg => by rw [instCap_roundCopy hok δ hg]]
  rw [this]
  rfl

theorem instTerm_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ ω η : ℝ)
    (who : X → List S.M) (y : X × ℕ) (m : Move S (X × ℕ)) :
    instTerm δ ζ ξ ω η gl W.roundCopy H.roundCopy π (fun y => who y.1) y m
      = instTerm δ ζ ξ ω η gl W H π who y.1 m.fst := by
  unfold instTerm
  show (match fixedDur? (W.hold m.fst) with
      | some d => _ | none => _) = (match fixedDur? (W.hold m.fst) with | some d => _ | none => _)
  split
  · simp only [instP_roundCopy hok]
  · rw [tv_roundCopy hok]
    rfl

/-- **trajectory-specific power, instant reading, is unchanged** along the projection of the
history -/
theorem smTPInst_roundCopy (hok : CopyOK gl W H π) (δ : WaitLaw ℝ → ℝ) (ζ ξ ω η : ℝ)
    (who : X → List S.M) (x : X) (n : ℕ) (hist : List (Move S (X × ℕ))) :
    smTPInst δ ζ ξ ω η gl W.roundCopy H.roundCopy π (fun y => who y.1) (x, n) hist
      = smTPInst δ ζ ξ ω η gl W H π who x (hist.map Move.fst) := by
  unfold smTPInst
  rw [← filter_wp_fst]
  congr 2
  exact evFold_fst (fun m => expWeight ω (W.hold m)) (instTerm δ ζ ξ ω η gl W H π who)
    (tv δ ζ ξ η gl W H π who) _ _ _ (fun _ => rfl) (instTerm_roundCopy hok δ ζ ξ ω η who)
    (fun y => tv_roundCopy hok δ ζ ξ η who y) _ (x, n)

/-- **long-term power is unchanged**, for a reading of T that is unchanged along the projection of
the histories -/
theorem smLP_roundCopy (ρ : ℝ) (tp : X → List (Move S X) → ℝ)
    (tp' : X × ℕ → List (Move S (X × ℕ)) → ℝ)
    (htp : ∀ y hist, tp' y hist = tp y.1 (hist.map Move.fst)) (x : X) (n : ℕ) :
    smLP ρ tp' W.roundCopy H.roundCopy π (x, n) = smLP ρ tp W H π x := by
  unfold smLP
  congr 2
  have hl := W.toEventGameForm.roundCopy_pathLawFrom (H.plain W.toEventGameForm π) x n
  rw [← hl, FinDist.expect_map]
  congr 1
  funext hist
  rw [htp]

end SMConcrete

/-! ### The candidate axiom for the abstract objects, and the reach of the Tick domain -/

section Abstract

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the members of the Round domain with a robot profile that is a policy -/
def RoundMember {Γ : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K)
    (π : Profile S K) : Prop :=
  π.IsPolicy ∧ ∃ r humans stage, IsRound W H r humans stage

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

/-- **the copy of example (S1) is in the Tick domain**, although (S1) has no time function
(`SemiMarkovExample.Ungraded.no_time`) -/
theorem SemiMarkovExample.Ungraded.copy_isTick :
    IsTick W.roundCopy H.roundCopy Mv.robot [Mv.human] (fun x => stage x.1 == 0)
      (fun x => (x.2 : ℤ)) fun y => (y.2 : ℤ) + 1 :=
  isRound.roundCopy_isTick

end SafeAgents
