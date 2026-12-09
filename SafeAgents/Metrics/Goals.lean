import SafeAgents.Core.Fin

/-!
# Goals above the core, and the goal-attainment capability (GAC)

Goal labels are a type `Γ` fixed before the state type; meanings are separate maps (F9, L6).
The core does not mention goals: a metric receives the meaning as an argument.

Both goal types have semantics:

* a **reach goal** `g : X → Bool` (a set of states, first-hit semantics): `gac`.  The goal is
  attained by the first *waypoint* move that lands in `g` (F2), or at once if the start state is
  in `g`.  A hit contributes `1` and kills the continuation.
* a **waypoint-sequence goal** `cells : List (X → Bool)`: `seqCap`.  The successive waypoints must
  lie in the successive cells; the human aims at the next cell only (aiming map, C22).  It is a
  linear system on pairs (state, number of cells passed).

Both are linear metrics, take the weight `w` of every move (the metric's discounting, usually
`G.weight δ`), take continuation values read at terminal states only (C10), are defined by the
reference solver `linSolve` on denotations, and are evaluated by the table evaluator
(`gac_eq_table`, `seqCap_eq_table`).
-/

namespace SafeAgents

/-! ### Labels and meaning maps -/

/-- the meaning of a goal label -/
inductive Meaning (X : Type) : Type
  /-- a reach goal: a set of states, attained at the first waypoint in it (EMPO paper) -/
  | reach (target : X → Bool)
  /-- a waypoint-sequence goal: cells to be visited in this order at successive waypoints
  (a plain waypoint sequence is the case of one-point cells) -/
  | waypoints (cells : List (X → Bool))

/-- goal labels `Γ` (fixed before `X`) with their meanings and weights (F9) -/
structure GoalSpec (Γ : Type) (X : Type) (K : Type) where
  /-- the meaning map -/
  meaning : Γ → Meaning X
  /-- the weight of a goal label: a general function into `K` -/
  weight : Γ → K

/-- a goal-conditioned policy model: one profile per goal label; only the part of the human in
question is read (decision 6) -/
abbrev GoalPolicy (S : GameSig) (Γ : Type) (K : Type) : Type := Γ → Profile S K

/-- an aiming map: a profile per next target cell (C22); a goal-conditioned policy that aims at
the next target only is `fun γ => aim (next target of γ)` -/
abbrev AimPolicy (S : GameSig) (X : Type) (K : Type) : Type := (X → Bool) → Profile S K

namespace EventGameForm

variable {S : GameSig} {X K : Type} (G : EventGameForm S X K)

/-- the move `m` attains the reach goal `g`: it is a waypoint move and lands in `g` -/
def hit (g : X → Bool) (m : Move S X) : Bool := G.wp m.e m.y && g m.dst

/-! ### Reach goals -/

section GAC

variable [Semiring K]

/-- GAC from a state that does not itself count as a hit: the linear metric with contribution `1`
for a hit, continuation killed on hits, and continuation value `cont` at terminal states. -/
noncomputable def gacBelow (w : Move S X → K) (π : Profile S K) (g : X → Bool) (cont : X → K) :
    X → K :=
  G.linValue w π (fun m => if G.hit g m then 1 else 0) (fun m => if G.hit g m then 0 else 1) cont

/-- **Goal-attainment capability** for the reach goal `g` with the weight `w` of every move
under the profile `π`, with first-hit semantics; `cont` is read only at terminal states (C10). -/
noncomputable def gac (w : Move S X → K) (π : Profile S K) (g : X → Bool) (cont : X → K) (x : X) :
    K :=
  if g x then 1 else G.gacBelow w π g cont x

/-- the kernel of GAC, as data: the weighted closed kernel killed on hits -/
abbrev gacKernel (w : Move S X → K) (π : Profile S K) (g : X → Bool) : FinKernel K X X :=
  G.linKernel π fun m => w m * if G.hit g m then 0 else 1

/-- **Defining equation of GAC** below the start state, under the rank law and for a profile
that charges menu actions only. -/
theorem gacBelow_eq (hG : G.RankLaw) (w : Move S X → K) (π : Profile S K) (hπ : π.OnMenu)
    (g : X → Bool) (cont : X → K) (x : X) :
    G.gacBelow w π g cont x
      = (if G.isTerminal x then cont x else 0)
        + (G.moveLawAt w π x).expect fun m =>
            if G.hit g m then 1 else G.gacBelow w π g cont m.dst := by
  unfold gacBelow
  rw [G.linValue_eq hG w π hπ]
  congr 2
  funext m
  split_ifs <;> simp

/-- **The paper's equation.**  If every move is a waypoint, GAC satisfies
`C(x) = 1[x ∈ g] + 1[x ∉ g] · (cont at terminal states + E^w C(x′))` with the weighted closed
kernel `stepAt w π`. -/
theorem gac_eq_paper (hG : G.RankLaw) (w : Move S X → K) (π : Profile S K) (hπ : π.OnMenu)
    (g : X → Bool) (cont : X → K) (hwp : ∀ e y, G.wp e y = true) (x : X) :
    G.gac w π g cont x
      = if g x then 1
        else (if G.isTerminal x then cont x else 0)
          + (G.stepAt w π x).expect (G.gac w π g cont) := by
  unfold gac
  by_cases hx : g x = true
  · simp [hx]
  · simp only [hx]
    rw [G.gacBelow_eq hG w π hπ g cont x]
    simp [stepAt, FinDist.expect_map, hit, hwp]

/-- GAC by the staged recursion (the object that is evaluated): the contribution and the factor
of every move are scaled by its weight -/
def gacStaged (w : Move S X → K) (π : Profile S K) (g : X → Bool) (cont : X → K) :
    Staged G K K K :=
  Staged.linear G π (fun m => w m • if G.hit g m then 1 else 0)
    (fun m => w m * if G.hit g m then 0 else 1) cont

/-- the staged recursion of GAC is local when the profile charges menu actions only -/
theorem gacStaged_local (w : Move S X → K) (π : Profile S K) (hπ : π.OnMenu) (g : X → Bool)
    (cont : X → K) : (G.gacStaged w π g cont).Local :=
  Staged.linear_local G π hπ _ _ cont

/-- the table evaluator of GAC on a list of states -/
def gacTable [DecidableEq X] (w : Move S X → K) (π : Profile S K) (g : X → Bool) (cont : X → K)
    (xs : List X) (x : X) : K :=
  if g x then 1 else tableValue (G.gacStaged w π g cont).step 0 xs x

end GAC

theorem gacStaged_value [CommSemiring K] (G : EventGameForm S X K) (w : Move S X → K)
    (π : Profile S K) (g : X → Bool) (cont : X → K) :
    (G.gacStaged w π g cont).value 0 = G.gacBelow w π g cont :=
  Staged.linear_value G w π _ _ cont

/-- **Agreement lemma for GAC**: after the Boolean check `closedB` on the listed states, the
table computes GAC at every listed state, for every profile that charges menu actions only. -/
theorem gac_eq_table [CommSemiring K] [DecidableEq K] [DecidableEq X] (G : EventGameForm S X K)
    (w : Move S X → K) (π : Profile S K) (hπ : π.OnMenu) (g : X → Bool) (cont : X → K)
    (xs : List X) (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    G.gac w π g cont x = G.gacTable w π g cont xs x := by
  unfold gac gacTable
  rw [← gacStaged_value, Staged.table_eq (G.gacStaged_local w π hπ g cont) 0 xs h x hx]

/-- GAC with the action stage of the movers in `who` replaced by the minimum over their menu
(for the ambiguity agent: the minimum over resolutions that may depend on the state) -/
def gacMinOver [Semiring K] [LinearOrder K] (who : S.M → Bool) (w : Move S X → K)
    (π : Profile S K) (g : X → Bool) (cont : X → K) (x : X) : K :=
  if g x then 1 else ((G.gacStaged w π g cont).withChoice who min).value 0 x

/-- the same with the maximum -/
def gacMaxOver [Semiring K] [LinearOrder K] (who : S.M → Bool) (w : Move S X → K)
    (π : Profile S K) (g : X → Bool) (cont : X → K) (x : X) : K :=
  if g x then 1 else ((G.gacStaged w π g cont).withChoice who max).value 0 x

/-- the table evaluator of `gacMinOver` (with `op = min`) and `gacMaxOver` (with `op = max`) -/
def gacChoiceTable [Semiring K] [DecidableEq X] (who : S.M → Bool) (op : K → K → K)
    (w : Move S X → K) (π : Profile S K) (g : X → Bool) (cont : X → K) (xs : List X) (x : X) : K :=
  if g x then 1 else tableValue ((G.gacStaged w π g cont).withChoice who op).step 0 xs x

/-- agreement lemma for the minimum -/
theorem gacMinOver_eq_table [Semiring K] [LinearOrder K] [DecidableEq X] (who : S.M → Bool)
    (w : Move S X → K) (π : Profile S K) (hπ : π.OnMenu) (g : X → Bool) (cont : X → K)
    (xs : List X) (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    G.gacMinOver who w π g cont x = G.gacChoiceTable who min w π g cont xs x := by
  unfold gacMinOver gacChoiceTable
  rw [Staged.table_eq (Staged.withChoice_local (G.gacStaged_local w π hπ g cont) who min)
    0 xs h x hx]

/-- agreement lemma for the maximum -/
theorem gacMaxOver_eq_table [Semiring K] [LinearOrder K] [DecidableEq X] (who : S.M → Bool)
    (w : Move S X → K) (π : Profile S K) (hπ : π.OnMenu) (g : X → Bool) (cont : X → K)
    (xs : List X) (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    G.gacMaxOver who w π g cont x = G.gacChoiceTable who max w π g cont xs x := by
  unfold gacMaxOver gacChoiceTable
  rw [Staged.table_eq (Staged.withChoice_local (G.gacStaged_local w π hπ g cont) who max)
    0 xs h x hx]

/-- **Defining equation of the minimum and the maximum** (from locality; the rank law is the
only law of the game form that is needed) -/
theorem gacChoice_value_eq [Semiring K] (hG : G.RankLaw) (who : S.M → Bool) (op : K → K → K)
    (w : Move S X → K) (π : Profile S K) (hπ : π.OnMenu) (g : X → Bool) (cont : X → K) (x : X) :
    ((G.gacStaged w π g cont).withChoice who op).value 0 x
      = ((G.gacStaged w π g cont).withChoice who op).step x
          (((G.gacStaged w π g cont).withChoice who op).value 0) :=
  Staged.value_eq hG (Staged.withChoice_local (G.gacStaged_local w π hπ g cont) who op) 0 x

/-- **Transfer lemma for GAC.**  Along a ring homomorphism `φ : K →+* L`, GAC of the image model
is the image of GAC.  With `φ = Rat.castHom L` a value computed over `ℚ` holds over every ordered
field. -/
theorem gac_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (G : EventGameForm S X K) {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m))
    (π : Profile S K) (g : X → Bool) (cont : X → K) (x : X) :
    (G.mapK φ).gac w' (π.mapK φ) g (fun x => φ (cont x)) x = φ (G.gac w π g cont x) := by
  unfold gac
  by_cases hx : g x = true
  · simp [hx]
  · simp only [hx]
    have h1 : (fun m => if (G.mapK φ).hit g m then (1 : L) else 0)
        = fun m => φ (if G.hit g m then 1 else 0) := by
      funext m; simp only [hit, mapK]; split_ifs <;> simp
    have h0 : (fun m => if (G.mapK φ).hit g m then (0 : L) else 1)
        = fun m => φ (if G.hit g m then 0 else 1) := by
      funext m; simp only [hit, mapK]; split_ifs <;> simp
    unfold gacBelow
    rw [h1, h0]
    exact G.linValue_mapK φ hw π _ _ cont x

/-- **Transfer of the choice recursions of GAC**, for any binary operations that correspond
under `φ` -/
theorem gacChoice_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (G : EventGameForm S X K) (who : S.M → Bool) (op : K → K → K) (op' : L → L → L)
    (hop : ∀ a b, φ (op a b) = op' (φ a) (φ b)) {w : Move S X → K} {w' : Move S X → L}
    (hw : ∀ m, w' m = φ (w m)) (π : Profile S K) (g : X → Bool) (cont : X → K) (x : X) :
    (((G.mapK φ).gacStaged w' (π.mapK φ) g fun x => φ (cont x)).withChoice who op').value 0 x
      = φ (((G.gacStaged w π g cont).withChoice who op).value 0 x) := by
  have h1 : (fun m => w' m • if (G.mapK φ).hit g m then (1 : L) else 0)
      = fun m => φ (w m • if G.hit g m then 1 else 0) := by
    funext m
    show (w' m • if G.hit g m then (1 : L) else 0) = φ (w m • if G.hit g m then 1 else 0)
    rw [hw]; cases G.hit g m <;> simp
  have h0 : (fun m => w' m * if (G.mapK φ).hit g m then (0 : L) else 1)
      = fun m => φ (w m * if G.hit g m then 0 else 1) := by
    funext m
    show (w' m * if G.hit g m then (0 : L) else 1) = φ (w m * if G.hit g m then 0 else 1)
    rw [hw]; cases G.hit g m <;> simp
  unfold gacStaged
  rw [h1, h0]
  exact (Staged.value_map
    ((Staged.linear G π (fun m => w m • if G.hit g m then 1 else 0)
      (fun m => w m * if G.hit g m then 0 else 1) cont).withChoice who op)
    ((Staged.linear (G.mapK φ) (π.mapK φ) (fun m => φ (w m • if G.hit g m then 1 else 0))
      (fun m => φ (w m * if G.hit g m then 0 else 1)) fun x => φ (cont x)).withChoice who op')
    rfl φ 0 0 (fun _ => map_zero φ)
    (fun x v => Staged.linear_withChoice_step_mapK φ G who op op' hop π _ _ cont x v) x).symm

/-- **Transfer lemma for `gacMinOver`** along a monotone ring homomorphism between linearly
ordered semirings -/
theorem gacMinOver_mapK {K L : Type} [Semiring K] [LinearOrder K] [Semiring L] [LinearOrder L]
    (φ : K →+* L) (hφ : Monotone φ) (G : EventGameForm S X K) (who : S.M → Bool)
    {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m)) (π : Profile S K)
    (g : X → Bool) (cont : X → K) (x : X) :
    (G.mapK φ).gacMinOver who w' (π.mapK φ) g (fun x => φ (cont x)) x
      = φ (G.gacMinOver who w π g cont x) := by
  unfold gacMinOver
  by_cases hx : g x = true
  · simp [hx]
  · simp only [hx]
    exact gacChoice_mapK φ G who min min (fun _ _ => hφ.map_min) hw π g cont x

/-- **Transfer lemma for `gacMaxOver`** -/
theorem gacMaxOver_mapK {K L : Type} [Semiring K] [LinearOrder K] [Semiring L] [LinearOrder L]
    (φ : K →+* L) (hφ : Monotone φ) (G : EventGameForm S X K) (who : S.M → Bool)
    {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m)) (π : Profile S K)
    (g : X → Bool) (cont : X → K) (x : X) :
    (G.mapK φ).gacMaxOver who w' (π.mapK φ) g (fun x => φ (cont x)) x
      = φ (G.gacMaxOver who w π g cont x) := by
  unfold gacMaxOver
  by_cases hx : g x = true
  · simp [hx]
  · simp only [hx]
    exact gacChoice_mapK φ G who max max (fun _ _ => hφ.map_max) hw π g cont x

/-! ### Waypoint-sequence goals -/

section Seq

variable [Semiring K]

/-- the kernel on pairs (state, number of cells passed): a waypoint move must land in the next
cell (then the index advances) or the goal is lost; a sub-move keeps the index.  The human aims
at the next cell only (C22). -/
def seqKernel (w : Move S X → K) (aim : AimPolicy S X K) (cells : List (X → Bool)) :
    FinKernel K (X × ℕ) (X × ℕ) := fun s =>
  match cells[s.2]? with
  | none => FinDist.zero
  | some c =>
      ((G.moveLawAt w (aim c) s.1).reweight fun m =>
        if G.wp m.e m.y && !c m.dst then 0 else 1).map fun m =>
          (m.dst, if G.wp m.e m.y then s.2 + 1 else s.2)

/-- the constant of the waypoint-sequence system: `1` when all cells are passed; the
continuation value at a terminal state with cells left -/
def seqConst (cells : List (X → Bool)) (cont : X → K) (s : X × ℕ) : K :=
  if cells.length ≤ s.2 then 1 else if G.isTerminal s.1 then cont s.1 else 0

/-- **The capability of a waypoint-sequence goal**: the weighted probability that the
successive waypoints lie in the successive cells, under the aiming map `aim`. -/
noncomputable def seqCap (w : Move S X → K) (aim : AimPolicy S X K) (cells : List (X → Bool))
    (cont : X → K) (x : X) : K :=
  linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst cells cont) (G.seqKernel w aim cells).toKern
    (x, 0)

/-- **Agreement lemma for the waypoint-sequence capability**: the table over a list of pairs
that passes the Boolean check `linClosedB` -/
theorem seqCap_eq_table [DecidableEq K] [DecidableEq X] (w : Move S X → K)
    (aim : AimPolicy S X K) (cells : List (X → Bool)) (cont : X → K) (xs : List (X × ℕ))
    (h : linClosedB (fun s : X × ℕ => G.rank s.1) (G.seqKernel w aim cells) xs = true) (x : X)
    (hx : (x, 0) ∈ xs) :
    G.seqCap w aim cells cont x
      = linTable (G.seqConst cells cont) (G.seqKernel w aim cells) xs (x, 0) :=
  (linTable_eq _ xs h (x, 0) hx).symm

/-- **the rank law of the waypoint-sequence system**: every charged transition lowers the rank
of the state, for aiming maps that charge menu actions only -/
theorem seqKernel_rankDecreasing (hG : G.RankLaw) (w : Move S X → K) (aim : AimPolicy S X K)
    (haim : ∀ c, (aim c).OnMenu) (cells : List (X → Bool)) :
    RankDecreasingL (fun s : X × ℕ => G.rank s.1) (G.seqKernel w aim cells) := by
  intro s t ht
  unfold seqKernel at ht
  cases hc : cells[s.2]? with
  | none =>
    simp only [hc] at ht
    obtain ⟨w, hw, -⟩ := ht
    simp [FinDist.zero] at hw
  | some c =>
    simp only [hc] at ht
    obtain ⟨m, hm, rfl⟩ := FinDist.charges_map_iff.1 ht
    obtain ⟨hs, hmv, -⟩ := G.moveLawAt_charges (haim c) (FinDist.charges_reweight hm)
    show G.rank m.dst < G.rank s.1
    exact hs ▸ hG m hmv

/-- **Defining equation of the waypoint-sequence system** on pairs (state, cells passed) -/
theorem seqSolve_eq (hG : G.RankLaw) (w : Move S X → K) (aim : AimPolicy S X K)
    (haim : ∀ c, (aim c).OnMenu) (cells : List (X → Bool)) (cont : X → K) (s : X × ℕ) :
    linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst cells cont)
        (G.seqKernel w aim cells).toKern s
      = G.seqConst cells cont s + Meas.expect (G.seqKernel w aim cells s).toFinsupp
          (linSolve (fun s : X × ℕ => G.rank s.1) (G.seqConst cells cont)
            (G.seqKernel w aim cells).toKern) :=
  linSolve_eq (G.seqKernel_rankDecreasing hG w aim haim cells).toKern _ s

/-- **the capability of a goal label's meaning** (F9: both goal types), under an aiming map; a
reach goal is aimed at as a single cell -/
noncomputable def capability (w : Move S X → K) (aim : AimPolicy S X K) (cont : X → K) :
    Meaning X → X → K
  | .reach g => G.gac w (aim g) g cont
  | .waypoints cells => G.seqCap w aim cells cont

end Seq

/-- **Transfer lemma for the waypoint-sequence capability** along a ring homomorphism -/
theorem seqCap_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (G : EventGameForm S X K) {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m))
    (aim : AimPolicy S X K) (cells : List (X → Bool)) (cont : X → K) (x : X) :
    (G.mapK φ).seqCap w' (fun c => (aim c).mapK φ) cells (fun x => φ (cont x)) x
      = φ (G.seqCap w aim cells cont x) := by
  have hc : (G.mapK φ).seqConst cells (fun x => φ (cont x))
      = fun s => φ (G.seqConst cells cont s) := by
    funext s
    simp only [seqConst, isTerminal_mapK]
    split_ifs <;> simp
  have hk : ((G.mapK φ).seqKernel w' (fun c => (aim c).mapK φ) cells).toKern
      = fun s => Meas.mapK φ ((G.seqKernel w aim cells).toKern s) := by
    funext s
    simp only [FinKernel.toKern, seqKernel]
    cases hcs : cells[s.2]? with
    | none =>
      ext a
      simp [FinDist.zero, FinDist.toFinsupp, FinDist.expect, Meas.mapK]
    | some c =>
      have hwp : (fun m : Move S X => if (G.mapK φ).wp m.e m.y && !c m.dst then (0 : L) else 1)
          = fun m => φ (if G.wp m.e m.y && !c m.dst then 0 else 1) := by
        funext m
        show (if G.wp m.e m.y && !c m.dst then (0 : L) else 1)
          = φ (if G.wp m.e m.y && !c m.dst then 0 else 1)
        cases (G.wp m.e m.y && !c m.dst) <;> simp
      simp only [G.moveLawAt_mapK φ hw, hwp, ← FinDist.mapK_reweight, ← FinDist.mapK_map,
        FinDist.toFinsupp_mapK]
      rfl
  unfold seqCap
  rw [hc, hk]
  exact linSolve_mapK_scalar φ _ _ _ _

/-- **Transfer lemma for the capability of a goal label's meaning** -/
theorem capability_mapK {K L : Type} [Semiring K] [Semiring L] (φ : K →+* L)
    (G : EventGameForm S X K) {w : Move S X → K} {w' : Move S X → L} (hw : ∀ m, w' m = φ (w m))
    (aim : AimPolicy S X K) (cont : X → K) (γ : Meaning X) (x : X) :
    (G.mapK φ).capability w' (fun c => (aim c).mapK φ) (fun x => φ (cont x)) γ x
      = φ (G.capability w aim cont γ x) := by
  cases γ with
  | reach g => exact gac_mapK φ G hw (aim g) g cont x
  | waypoints cells => exact seqCap_mapK φ G hw aim cells cont x

end EventGameForm

end SafeAgents
