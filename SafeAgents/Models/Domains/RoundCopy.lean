import SafeAgents.Models.Domains.Tick

/-!
# The copying by round count

The copy of an event game form has the states `X × ℕ`: a state and the number of rounds so far. Its
draws, menus, information, laws of waiting and rank are those of the state; a move that ends an
event raises the count by 1, a move inside an event keeps it (`EventGameForm.roundCopy`,
`WorldModel.roundCopy`). The record's goals read the state (`Meaning.comap`, `GoalSet.comap`,
`HumanModel.roundCopy`), and a member of the Round domain copies into the Tick domain
(`IsRound.roundCopy_isTick`). The capabilities of the copy and the candidate axiom `AxiomRoundCopy`
are in `SafeAgents/Power/Axioms/RoundCopy.lean`.

Moved from `Trial/Power/RoundCopy.lean` in Phase A, step 1 (`notes/phase-a-move.md`), with names,
statements, proofs and documentation comments unchanged. Specification:
`notes/semi-markov-domain.md`, Section 11.3; ruling 84 (c).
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

/-! ### The candidate axiom for the abstract objects, and the reach of the Tick domain -/

section Abstract

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the members of the Round domain with a robot profile that is a policy -/
def RoundMember {Γ : Type} (W : WorldModel S X K) (H : HumanModel S (GoalSet Γ Γ X K) Γ X K)
    (π : Profile S K) : Prop :=
  π.IsPolicy ∧ ∃ r humans stage, IsRound W H r humans stage

end Abstract

end SafeAgents
