import Trial.Levels.Hierarchy
import Trial.Steer.Strategic
import Trial.Power.Data
import Trial.Models.Inputs

/-!
# Trial: an entity as a player (plan task 2.13)

The specification is `notes/two-level-models.md`, Sections 1.2 and 3.  One coarse player stands
for several fine players (plan Section 5.1).  The file changes nothing in the core and nothing in
the other trial files.

* **Realisability** in its readings, each a predicate of its own: what is matched, (o) the law of
  the next retained state (`RealisesOutcome`, which is `Summarises`), (o-w) the same for weighted
  kernels (`RealisesOutcomeW`); how the members choose, (u) a profile, each member reading its own
  information state (`RealisableProfile`), (j) a joint policy reading the tuple of their
  information states (`RealisableJoint`, ruling 12); (u) implies (j)
  (`realisableProfile_joint`).  Over lists: `NoOverstate`, `NoUnderstate`.
* **Values**: `realises_value` (exactness from (o) on the reference layer), the bounds
  `value_le_of_noUnderstate`, `value_ge_of_noOverstate`.
* **The members' additive quantity at the blind spot** (ruling 16): the candidate reader
  `addWith` of `PeopleInputs` (ruling 30), `PeopleInputs.fromFine`, `addWith_exact`,
  `addWith_mean`, `addWith_bracket`, `aggPower_bracket`; the instances `humanTerm`, `fleetTerm`,
  `addWith_fleet`.
* **Example** `CoinExample`: two members, one of whom sees a coin; the coarse player reaches the
  goal with probability 1, the members' pure profiles with 1/2 without a message and 1 with one,
  and a joint policy reading the tuple with 1 without a message.
-/

namespace SafeAgents

open Steerability

variable {S Sc : GameSig} {X Xc K D V : Type}

/-! ### Actor maps -/

/-- a map from the fine movers to the coarse movers -/
abbrev ActorMap (S Sc : GameSig) : Type := S.M → Sc.M

/-- the members of a coarse mover `E`, as a predicate on the fine movers -/
def ActorMap.members [DecidableEq Sc.M] (a : ActorMap S Sc) (E : Sc.M) (i : S.M) : Bool :=
  decide (a i = E)

/-! ### Realisability -/

section Realise

variable [Semiring K]

/-- **reading (o)**: the coarse closed kernel is the image of the fine first-arrival kernel at
every listed retained state (`Summarises` of task 2.9) -/
abbrev RealisesOutcome (Gc : EventGameForm Sc Xc K D) (kf : Kern K X X) (p : X → Xc)
    (σc : StatePolicy Sc Xc K) (ys : List X) : Prop :=
  Gc.Summarises kf p σc ys

/-- **reading (o-w)**: the same for the kernels weighted by the weight `δ` of a metric -/
def RealisesOutcomeW (Gc : EventGameForm Sc Xc K D) (δ : D → K) (kf : Kern K X X)
    (p : X → Xc) (σc : StatePolicy Sc Xc K) (ys : List X) : Prop :=
  ∀ y ∈ ys, Meas.map p (kf y) = (Gc.stepAt (Gc.weight δ) σc (p y)).toFinsupp

variable [PartialOrder K]

/-- **reading (u)**: a legal profile of the members, each reading its own information state,
with the others' state policy `σo` fixed, realises the entity's behaviour in reading (o);
`kf σ` is the fine first-arrival kernel of the form closed under `σ` -/
def RealisableProfile (Gf : EventGameForm S X K D) (Gc : EventGameForm Sc Xc K D)
    (kf : StatePolicy S X K → Kern K X X) (p : X → Xc) (grp : S.M → Bool)
    (σo : StatePolicy S X K) (σc : StatePolicy Sc Xc K) (ys : List X) : Prop :=
  ∃ ρ : Profile S K, ρ.Legal ∧
    RealisesOutcome Gc (kf (σo.updateGroup grp (Gf.lift ρ))) p σc ys

/-- **reading (j)**: a joint policy of the members, legal on the group and reading the tuple of
their information states (correlated believed behaviour, ruling 12), realises it -/
def RealisableJoint (Gf : EventGameForm S X K D) (Gc : EventGameForm Sc Xc K D)
    (kf : StatePolicy S X K → Kern K X X) (p : X → Xc) (grp : S.M → Bool)
    (σo : StatePolicy S X K) (σc : StatePolicy Sc Xc K) (ys : List X) : Prop :=
  ∃ τ : InfoPolicy S K, τ.LegalOn Gf grp ∧
    RealisesOutcome Gc (kf (σo.updateGroup grp (Gf.liftInfo grp τ))) p σc ys

/-- **(u) implies (j)**: a profile, as a joint policy, reads the members' own information
states (`InfoPolicy.ofProfile`) -/
theorem realisableProfile_joint (Gf : EventGameForm S X K) (Gc : EventGameForm Sc Xc K)
    (kf : StatePolicy S X K → Kern K X X) (p : X → Xc) (grp : S.M → Bool)
    (σo : StatePolicy S X K) (σc : StatePolicy Sc Xc K) (ys : List X)
    (h : RealisableProfile Gf Gc kf p grp σo σc ys) :
    RealisableJoint Gf Gc kf p grp σo σc ys := by
  obtain ⟨ρ, hρ, hr⟩ := h
  refine ⟨InfoPolicy.ofProfile ρ, InfoPolicy.ofProfile_legalOn Gf grp hρ, ?_⟩
  have e : σo.updateGroup grp (Gf.liftInfo grp (InfoPolicy.ofProfile ρ))
      = σo.updateGroup grp (Gf.lift ρ) := by
    funext ev y
    by_cases hg : grp (S.owner ev) = true
    · simp only [StatePolicy.updateGroup, hg, ↓reduceIte]
      exact InfoPolicy.liftInfo_ofProfile Gf ρ hg y
    · simp [StatePolicy.updateGroup, hg]
  rw [e]
  exact hr

/-- **no overstatement** over lists of behaviours: every coarse behaviour is realised by a fine
one (`R f c`: the fine behaviour `f` realises the coarse behaviour `c`) -/
def NoOverstate {Bf Bc : Type} (R : Bf → Bc → Prop) (cs : List Bc) (fs : List Bf) : Prop :=
  ∀ c ∈ cs, ∃ f ∈ fs, R f c

/-- **no understatement**: every fine behaviour realises a coarse one -/
def NoUnderstate {Bf Bc : Type} (R : Bf → Bc → Prop) (cs : List Bc) (fs : List Bf) : Prop :=
  ∀ f ∈ fs, ∃ c ∈ cs, R f c

end Realise

/-! ### Values -/

section Values

/-- **exactness from reading (o)** on the reference layer: if the image of the fine first-arrival
kernel is the coarse kernel at every retained state and the eliminated constant reads the
retained state through `p`, the fine value at a retained state is the coarse value at its image -/
theorem realises_value [Semiring K] [AddCommMonoid V] [Module K V] {rank : X → ℕ}
    {rankC : Xc → ℕ} {k : Kern K X X} {kc : Kern K Xc Xc} (hk : RankDecreasing rank k)
    (hkc : RankDecreasing rankC kc) (p : X → Xc) (Z : Set X) [DecidablePred (· ∈ Z)]
    (c : X → V) (c' : Xc → V)
    (hsum : ∀ y, y ∉ Z → Meas.map p (elimKernel rank k Z y) = kc (p y))
    (hc : ∀ y, y ∉ Z → elimConst rank c k Z y = c' (p y)) (y : X) (hy : y ∉ Z) :
    linSolve rank c k y = linSolve rankC c' kc (p y) := by
  induction hn : rank y using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    rw [elimination_step Z hk c y, hc y hy, linSolve_eq hkc c' (p y), ← hsum y hy,
      Meas.expect_map]
    congr 1
    refine Meas.expect_congr fun z hz => ?_
    obtain ⟨hzZ, hlt⟩ := elimKernel_support Z hk y z hz
    exact ih (rank z) (hn ▸ hlt) z hzZ rfl

variable [LinearOrder K]

theorem le_foldl_max_self (c : K) (t : List K) : c ≤ t.foldl max c := by
  induction t generalizing c with
  | nil => exact le_rfl
  | cons b t ih => exact (le_max_left c b).trans (ih (max c b))

theorem le_foldl_max {x : K} (c : K) (t : List K) (hx : x ∈ t) : x ≤ t.foldl max c := by
  induction t generalizing c with
  | nil => simp at hx
  | cons b t ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (le_max_right c x).trans (le_foldl_max_self _ t)
    · exact ih (max c b) hx

theorem foldl_max_le {b : K} (c : K) (t : List K) (hc : c ≤ b) (ht : ∀ x ∈ t, x ≤ b) :
    t.foldl max c ≤ b := by
  induction t generalizing c with
  | nil => exact hc
  | cons a t ih =>
    exact ih (max c a) (max_le hc (ht a (by simp))) fun x hx => ht x (by simp [hx])

/-- an element of a list is at most its maximum -/
theorem le_maxD (d : K) {x : K} {l : List K} (hx : x ∈ l) : x ≤ maxD d l := by
  cases l with
  | nil => simp at hx
  | cons a t =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_foldl_max_self x t
    · exact le_foldl_max a t hx

/-- the maximum of a non-empty list is at most a common bound -/
theorem maxD_le (d : K) {b : K} {l : List K} (hne : l ≠ []) (h : ∀ x ∈ l, x ≤ b) :
    maxD d l ≤ b := by
  cases l with
  | nil => exact absurd rfl hne
  | cons a t => exact foldl_max_le a t (h a (by simp)) fun x hx => h x (by simp [hx])

/-- **the coarse maximum is a ceiling** where nothing is understated and realisation keeps the
value (`realises_value`) -/
theorem value_le_of_noUnderstate {Bf Bc : Type} (R : Bf → Bc → Prop) (vf : Bf → K)
    (vc : Bc → K) (hR : ∀ f c, R f c → vf f = vc c) (d : K) (cs : List Bc) (fs : List Bf)
    (hfs : fs ≠ []) (h : NoUnderstate R cs fs) :
    maxD d (fs.map vf) ≤ maxD d (cs.map vc) := by
  refine maxD_le d (by simpa using hfs) fun x hx => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
  obtain ⟨c, hc, hfc⟩ := h f hf
  rw [hR f c hfc]
  exact le_maxD d (List.mem_map.2 ⟨c, hc, rfl⟩)

/-- **the coarse maximum is a guarantee** where nothing is overstated -/
theorem value_ge_of_noOverstate {Bf Bc : Type} (R : Bf → Bc → Prop) (vf : Bf → K)
    (vc : Bc → K) (hR : ∀ f c, R f c → vf f = vc c) (d : K) (cs : List Bc) (fs : List Bf)
    (hcs : cs ≠ []) (h : NoOverstate R cs fs) :
    maxD d (cs.map vc) ≤ maxD d (fs.map vf) := by
  refine maxD_le d (by simpa using hcs) fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  obtain ⟨f, hf, hfc⟩ := h c hc
  rw [← hR f c hfc]
  exact le_maxD d (List.mem_map.2 ⟨f, hf, rfl⟩)

end Values

/-! ### The members' additive quantity at the blind spot (ruling 16) -/

section Inputs

variable [AddCommMonoid V]

/-- **candidate reader of `PeopleInputs` (ruling 30)**: the sum over the single players of their
quantity, plus the sum over the group players of their inputs, plus the input for the absent;
the general form of the sum in equation (3) at count level, and of the additive quantity of F -/
def addWith (singles groups : X → List S.M) (q : S.M → X → V) (I : PeopleInputs S X V) (x : X) :
    V :=
  ((singles x).map fun h => q h x).sum + ((groups x).map fun E => I.group E x).sum + I.absent x

/-- the inputs computed from a finer model: the mean under a law `b x` on fine states of the sum
of the members' fine quantities; nothing for the absent -/
def PeopleInputs.fromFine {Sf : GameSig} {Xf : Type} [Semiring K] [Module K V]
    (members : S.M → List Sf.M) (qf : Sf.M → Xf → V) (b : X → FinDist K Xf) :
    PeopleInputs S X V where
  group E x := (b x).expect fun y => ((members E).map fun h => qf h y).sum
  absent _ := 0

theorem sum_map_flatMap {α β : Type} (l : List α) (f : α → List β) (g : β → V) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- **exact at a fine state**: for the point input at `y`, single players whose quantities are
the fine ones, and a fine list of the relevant that is a permutation of the singles and the
members, the reader gives the fine sum -/
theorem addWith_exact {Sf : GameSig} {Xf : Type} [Semiring K] [Module K V]
    (singles groups : X → List S.M) (q : S.M → X → V) (members : S.M → List Sf.M)
    (qf : Sf.M → Xf → V) (b : X → FinDist K Xf) (ι : S.M → Sf.M) (rel : List Sf.M) (x : X)
    (y : Xf) (hb : b x = FinDist.pure y) (hq : ∀ h ∈ singles x, q h x = qf (ι h) y)
    (hrel : rel.Perm ((singles x).map ι ++ (groups x).flatMap members)) :
    addWith singles groups q (PeopleInputs.fromFine members qf b) x
      = (rel.map fun h => qf h y).sum := by
  rw [(hrel.map _).sum_eq, List.map_append, List.sum_append, addWith, List.map_congr_left hq]
  simp only [PeopleInputs.fromFine, hb, FinDist.expect_pure, add_zero, sum_map_flatMap,
    List.map_map, Function.comp_def]

theorem FinDist.expect_list_sum [Semiring K] [Module K V] {Xf ι : Type} (d : FinDist K Xf)
    (l : List ι) (f : ι → Xf → V) :
    d.expect (fun y => (l.map fun h => f h y).sum) = (l.map fun h => d.expect (f h)).sum := by
  induction l with
  | nil => simp [FinDist.expect]
  | cons a l ih => simp [FinDist.expect_add_fun, ih]

/-- **exact for the mean** at count level: for a law `b x` of mass one and single players whose
quantities are the means of the fine ones, the reader gives the mean of the fine sums -/
theorem addWith_mean {Sf : GameSig} {Xf : Type} [Semiring K] [Module K V]
    (singles groups : X → List S.M) (q : S.M → X → V) (members : S.M → List Sf.M)
    (qf : Sf.M → Xf → V) (b : X → FinDist K Xf) (ι : S.M → Sf.M) (x : X)
    (hq : ∀ h ∈ singles x, q h x = (b x).expect (qf (ι h))) :
    addWith singles groups q (PeopleInputs.fromFine members qf b) x
      = (b x).expect fun y => (((singles x).map ι ++ (groups x).flatMap members).map
          fun h => qf h y).sum := by
  rw [addWith, List.map_congr_left hq]
  simp only [List.map_append, List.sum_append, FinDist.expect_add_fun, FinDist.expect_list_sum,
    PeopleInputs.fromFine, add_zero, List.map_map, Function.comp_def, sum_map_flatMap]

/-- **brackets**: lower and upper inputs that bound the members' sums give two values of the
reader that bound the fine sum -/
theorem addWith_bracket [PartialOrder V] [IsOrderedAddMonoid V] (singles groups : X → List S.M)
    (q : S.M → X → V) (Il Iu : PeopleInputs S X V) (fs : S.M → V) (a : V) (x : X)
    (hl : ∀ E ∈ groups x, Il.group E x ≤ fs E) (hu : ∀ E ∈ groups x, fs E ≤ Iu.group E x)
    (hal : Il.absent x ≤ a) (hau : a ≤ Iu.absent x) :
    addWith singles groups q Il x ≤ ((singles x).map fun h => q h x).sum
        + ((groups x).map fs).sum + a
      ∧ ((singles x).map fun h => q h x).sum + ((groups x).map fs).sum + a
        ≤ addWith singles groups q Iu x :=
  ⟨add_le_add (add_le_add le_rfl (List.sum_le_sum hl)) hal,
    add_le_add (add_le_add le_rfl (List.sum_le_sum hu)) hau⟩

/-- over ℝ, the power `P = −log₂` of a positive sum reverses the bracket -/
theorem aggPower_bracket {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    -Real.logb 2 b ≤ -Real.logb 2 a :=
  neg_le_neg (Real.logb_le_logb_of_le (by norm_num) ha hab)

/-- the term `2^(−ξ I_h)` of the powerlessness mass, for the count `n = 2^(I_h)` -/
def humanTerm [Field K] (ξ : ℕ) (n : K) : K := n⁻¹ ^ ξ

/-- the term `2^(−ξ′ S_r)` of F, for the value `n = 2^(−S_r/ζ′)` and `m = ξ′ζ′` -/
def fleetTerm [Field K] (m : ℤ) (n : K) : K := n ^ m

/-- **the fleet**: with the members' additive quantities of F as inputs and no single player, the
reader gives the additive quantity of the whole fleet (the representative merge,
`prop7a_count`) -/
theorem addWith_fleet [Field K] (groups : X → List S.M) (q : S.M → X → K) (m : ℤ)
    (vals : S.M → X → List K) (x : X) :
    addWith (fun _ => []) groups q ⟨fun E x => fleetCount m (vals E x), fun _ => 0⟩ x
      = fleetCount m ((groups x).flatMap fun E => vals E x) := by
  simp only [addWith, List.map_nil, List.sum_nil, zero_add, add_zero, List.flatMap,
    prop7a_count, List.map_map, Function.comp_def]

end Inputs

/-! ### Example: two members and a coin (`notes/two-level-models.md`, Section 3.1)

Chance draws a coin; the member m₁ sees it, m₂ does not.  If messages are available (`msg`), m₁
first sends one (silent, heads or tails), which m₂ sees; then m₁ chooses a side, then m₂ chooses a
side without seeing m₁'s choice.  Each member's information records its own sub-move (ruling 43).
The goal is that both are on the coin's side.  The coarse player E sees the coin and chooses a
pair of sides. -/

namespace CoinExample

/-- chance and the two members -/
inductive Mv | nature | m1 | m2
  deriving DecidableEq, Repr

/-- the draw, the message, the two sides -/
inductive Ev | draw | say | side1 | side2
  deriving DecidableEq, Repr

/-- chance's single action, a message, a side -/
inductive Act | draw | say (m : Option Bool) | side (b : Bool)
  deriving DecidableEq, Repr

/-- the fine states -/
inductive St
  | start
  | coin (c : Bool)
  | said (c : Bool) (m : Option Bool)
  | first (c : Bool) (m : Option Bool) (a : Bool)
  | done (c a b : Bool)
  deriving DecidableEq, Repr

/-- the signature; with `msg` false the only message is silence -/
def sig (msg : Bool) : GameSig where
  M := Mv
  E := Ev
  B := Option Bool × Option Bool × Option Bool
  A := Act
  kind | .nature => .chance | .m1 => .player | .m2 => .player
  owner | .draw => .nature | .say => .m1 | .side1 => .m1 | .side2 => .m2
  menu
    | .draw, _ => [.draw]
    | .say, _ => if msg then [.say none, .say (some false), .say (some true)] else [.say none]
    | .side1, _ => [.side false, .side true]
    | .side2, _ => [.side false, .side true]

/-- what each mover sees: the coin (m₁ only), the message, its own side -/
def info : Mv → St → Option Bool × Option Bool × Option Bool
  | .m1, .coin c => (some c, none, none)
  | .m1, .said c m => (some c, m, none)
  | .m1, .first c m a => (some c, m, some a)
  | .m1, .done c a _ => (some c, none, some a)
  | .m2, .said _ m => (none, m, none)
  | .m2, .first _ m _ => (none, m, none)
  | .m2, .done _ _ b => (none, none, some b)
  | _, _ => (none, none, none)

/-- the rank -/
def rank : St → ℕ
  | .start => 4
  | .coin _ => 3
  | .said _ _ => 2
  | .first _ _ _ => 1
  | .done _ _ _ => 0

/-- **the fine form** -/
def fine (msg : Bool) : EventGameForm (sig msg) St ℚ where
  info := info
  pre x := match x with
    | .start => FinDist.pure (.draw, .start)
    | .coin c => FinDist.pure (.say, .coin c)
    | .said c m => FinDist.pure (.side1, .said c m)
    | .first c m a => FinDist.pure (.side2, .first c m a)
    | .done _ _ _ => FinDist.zero
  land e y a := match e, y, a with
    | .draw, .start, .draw => ⟨[(.coin false, 1 / 2), (.coin true, 1 / 2)]⟩
    | .say, .coin c, .say m => FinDist.pure (.said c m)
    | .side1, .said c m, .side a => FinDist.pure (.first c m a)
    | .side2, .first c _ a, .side b => FinDist.pure (.done c a b)
    | _, _, _ => FinDist.zero
  hold m := match m.e with
    | .draw => WaitLaw.fixed 1
    | .side2 => WaitLaw.fixed 1
    | _ => WaitLaw.none
  wp e _ := match e with
    | .draw => true
    | .side2 => true
    | _ => false
  rank := rank

/-- the fine states in decreasing rank (29) -/
def states : List St :=
  [.start] ++ [false, true].map St.coin ++
  ([false, true].flatMap fun c => [none, some false, some true].map (St.said c)) ++
  ([false, true].flatMap fun c => [none, some false, some true].flatMap fun m =>
    [false, true].map (St.first c m)) ++
  ([false, true].flatMap fun c => [false, true].flatMap fun a => [false, true].map (St.done c a))

instance : Enum St where
  elems := states
  complete := by
    intro x
    cases x with
    | start => decide
    | coin c => revert c; decide
    | said c m => revert c m; decide
    | first c m a => revert c m a; decide
    | done c a b => revert c a b; decide
  nodup := by decide

theorem fine_wf (msg : Bool) : (fine msg).WF := by
  cases msg
  · exact (fine false).wfB_iff.1 (by decide +kernel)
  · exact (fine true).wfB_iff.1 (by decide +kernel)

/-- the goal: both on the coin's side -/
def goal : St → ℚ
  | .done c a b => if a = c ∧ b = c then 1 else 0
  | _ => 0

/-- the probability of the goal from the start under a state policy (the table) -/
def value (msg : Bool) (σ : StatePolicy (sig msg) St ℚ) : ℚ :=
  linTable goal ((fine msg).step σ) states .start

/-- the table computes the reference value where the check holds -/
theorem value_eq (msg : Bool) (σ : StatePolicy (sig msg) St ℚ)
    (h : linClosedB rank ((fine msg).step σ) states = true) :
    value msg σ = linSolve rank goal ((fine msg).step σ).toKern .start :=
  linTable_eq goal states h .start (by decide)

/-- a pure profile of the members from rules: m₁'s message and side given the coin, m₂'s side
given the message -/
def prof (msg : Bool) (say : Bool → Option Bool) (s1 : Bool → Bool) (s2 : Option Bool → Bool) :
    Profile (sig msg) ℚ := fun e b => match e with
  | .draw => FinDist.pure .draw
  | .say => FinDist.pure (.say (say (b.1.getD false)))
  | .side1 => FinDist.pure (.side (s1 (b.1.getD false)))
  | .side2 => FinDist.pure (.side (s2 b.2.1))

/-- m₁'s side rules -/
def rules1 : List (Bool → Bool) := [id, not, fun _ => false, fun _ => true]

/-- m₂'s side rules without messages -/
def rules2 : List (Option Bool → Bool) := [fun _ => false, fun _ => true]

/-- m₂'s side rules with messages -/
def rules2m : List (Option Bool → Bool) :=
  [false, true].flatMap fun n => [false, true].flatMap fun f => [false, true].map fun t =>
    fun m => match m with | none => n | some false => f | some true => t

/-- m₁'s message rules -/
def sayRules : List (Bool → Option Bool) := [fun _ => none, fun c => some c, fun c => some (!c)]

/-- the values of the members' pure profiles without messages -/
def valuesU : List ℚ :=
  rules1.flatMap fun s1 => rules2.map fun s2 =>
    value false ((fine false).lift (prof false (fun _ => none) s1 s2))

/-- the values of the members' pure profiles with messages -/
def valuesM : List ℚ :=
  sayRules.flatMap fun say => rules1.flatMap fun s1 => rules2m.map fun s2 =>
    value true ((fine true).lift (prof true say s1 s2))

/-- **reading (u) without messages: the members reach the goal with probability at most 1/2**
over their pure profiles (m₂ guesses) -/
theorem maxU : maxD 0 valuesU = 1 / 2 := by decide +kernel

/-- **with messages: probability 1** (m₁ tells m₂) -/
theorem maxM : maxD 0 valuesM = 1 := by decide +kernel

/-- the members as a group -/
def grp : Mv → Bool
  | .nature => false
  | _ => true

/-- **a joint policy of the members reading the tuple of their information states** (ruling
12): m₂'s law reads m₁'s view of the coin -/
def joint : InfoPolicy (sig false) ℚ := fun e t => match e with
  | .draw => FinDist.pure .draw
  | .say => FinDist.pure (.say none)
  | .side1 => FinDist.pure (.side (((t .m1).map fun b => b.1.getD false).getD false))
  | .side2 => FinDist.pure (.side (((t .m1).map fun b => b.1.getD false).getD false))

/-- chance's part -/
def natureσ : StatePolicy (sig false) St ℚ := fun _ _ => FinDist.pure .draw

/-- **reading (j) without messages: probability 1** -/
theorem jointValue :
    value false (natureσ.updateGroup grp ((fine false).liftInfo grp joint)) = 1 := by
  decide +kernel

/-- the coarse movers -/
inductive Mc | nature | ent
  deriving DecidableEq, Repr

/-- the coarse events -/
inductive Ec | draw | pick
  deriving DecidableEq, Repr

/-- the coarse actions -/
inductive Ac | draw | pair (a b : Bool)
  deriving DecidableEq, Repr

/-- the coarse states -/
inductive Cs | start | coin (c : Bool) | done (c a b : Bool)
  deriving DecidableEq, Repr

/-- the coarse signature: the entity sees the coin -/
def sigC : GameSig where
  M := Mc
  E := Ec
  B := Option Bool
  A := Ac
  kind | .nature => .chance | .ent => .player
  owner | .draw => .nature | .pick => .ent
  menu
    | .draw, _ => [.draw]
    | .pick, _ => [.pair false false, .pair false true, .pair true false, .pair true true]

/-- the coarse rank -/
def rankC : Cs → ℕ
  | .start => 2
  | .coin _ => 1
  | .done _ _ _ => 0

/-- **the coarse form** -/
def coarse : EventGameForm sigC Cs ℚ where
  info i x := match i, x with
    | .ent, .coin c => some c
    | .ent, .done c _ _ => some c
    | _, _ => none
  pre x := match x with
    | .start => FinDist.pure (.draw, .start)
    | .coin c => FinDist.pure (.pick, .coin c)
    | .done _ _ _ => FinDist.zero
  land e y a := match e, y, a with
    | .draw, .start, .draw => ⟨[(.coin false, 1 / 2), (.coin true, 1 / 2)]⟩
    | .pick, .coin c, .pair a b => FinDist.pure (.done c a b)
    | _, _, _ => FinDist.zero
  hold m := match m.e with
    | .draw => WaitLaw.fixed 1
    | .pick => WaitLaw.fixed 1
  wp _ _ := true
  rank := rankC

/-- the coarse states in decreasing rank -/
def cstates : List Cs :=
  [.start, .coin false, .coin true] ++
  ([false, true].flatMap fun c => [false, true].flatMap fun a => [false, true].map (Cs.done c a))

instance : Enum Cs where
  elems := cstates
  complete := by
    intro x
    cases x with
    | start => decide
    | coin c => revert c; decide
    | done c a b => revert c a b; decide
  nodup := by decide

theorem coarse_wf : coarse.WF := coarse.wfB_iff.1 (by decide +kernel)

/-- the coarse goal -/
def goalC : Cs → ℚ
  | .done c a b => if a = c ∧ b = c then 1 else 0
  | _ => 0

/-- the coarse value from the start under a state policy -/
def valueC (σ : StatePolicy sigC Cs ℚ) : ℚ := linTable goalC (coarse.step σ) cstates .start

/-- the entity's coin-matching behaviour -/
def matchC : StatePolicy sigC Cs ℚ := fun e y => match e, y with
  | .pick, .coin c => FinDist.pure (.pair c c)
  | _, _ => FinDist.pure .draw

/-- **the coarse player reaches the goal with probability 1** -/
theorem coarseValue : valueC matchC = 1 := by decide +kernel

/-- **the ceiling is strict in reading (u) without messages** (1/2 against 1) -/
theorem ceiling_strict : maxD 0 valuesU < valueC matchC := by
  rw [maxU, coarseValue]
  norm_num

end CoinExample

end SafeAgents
