import Trial.Rules.HierPlanRule
import Trial.Rules.RoughMissing

/-!
# What people can really do beside a robot that keeps accounts

The promises of `Trial/Rules/HierPlanRule.lean` read long-term power for a robot that returns to its
default plan. Here all levels are read for what the robot will really do: for its lotteries, and for
what will be left in its accounts. This is possible if the content of the memory is a function of
the past situations, as it is if the robot pays for its lottery and not for the action that comes
out.

* `OpenHier.realV`, `.realP`, `.realVL`, `.realL`: the numbers of the metric for such a robot. For a
  robot that does not read the memory they are the numbers of the metric (`realV_plain` and so on).
* `OpenHier.personLoss`: the share of the number `V` of one person that a lottery takes away, if the
  robot keeps to the plan afterwards.
* **`KeepsLot.person_ge`**: if the robot keeps an account of these shares, each person keeps in
  every situation at least the share `1 − left` of the number `V` that he or she would have under
  the plan.
* **`KeepsLot.real_level_ge`**: with one such account for each person and one for long-term power,
  the long-term power that is really there falls below the one of the plan by at most the sum of
  both allowances, in bits.
* `personLoss_le_mean`: for `ζ ≤ 1` a lottery costs at most the mean of what its actions cost. For
  `ζ > 1` this is wrong: see `Trial/Rules/HierUnreliable.lean`.
-/

namespace SafeAgents

open Hierarchy Constrained Finset

open HierProposal (meanAct)

variable {H A Ar ι M : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-! ### Numbers for a robot whose memory is a function of the past situations -/

/-- **A number computed backwards for a robot with a memory**: `edge` where the play ends, the mean
at a hand-over, and at a move what `step` makes of the later values, with the memory that belongs to
them.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data
* `up`: how the memory changes after a situation
* `edge`: the value at the end
* `step`: one step backwards, for a content of the memory, a situation and the later values

The result is a number. -/
noncomputable def along (up : M → Sit ι St → M) (edge : Sit ι St → ℝ)
    (step : M → Sit ι St → (Sit ι St → ℝ) → ℝ) : Sit ι St → M → ℝ :=
  rankFix N.base.rank (fun s v m => match N.base.hand s with
    | some μ => Meas.expect μ fun s' => if N.base.rank s' < N.base.rank s then v s' m else 0
    | none => if N.base.atEdge s then edge s else step m s fun s' =>
        if N.base.rank s' < N.base.rank s then v s' (up m s) else 0) fun _ _ => 0

/-- `step` reads later values only: at situations of a lower rank.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data
* `step`: one step backwards, for a content of the memory, a situation and the later values

The result is a proposition. -/
def ReadsLater (step : M → Sit ι St → (Sit ι St → ℝ) → ℝ) : Prop :=
  ∀ m s, N.Moves s → ∀ v v' : Sit ι St → ℝ,
    (∀ s', N.base.rank s' < N.base.rank s → v s' = v' s') → step m s v = step m s v'

variable {N} {up : M → Sit ι St → M} {edge : Sit ι St → ℝ}
  {step : M → Sit ι St → (Sit ι St → ℝ) → ℝ} {q : M → Sit ι St → Ar → ℝ}

/-- The equation that defines the number.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `edge`, `step`: as in `along`
* `s`: the situation
* `m`: the memory

The result is an equation. -/
theorem along_eq (s : Sit ι St) (m : M) : N.along up edge step s m = match N.base.hand s with
    | some μ => Meas.expect μ fun s' =>
        if N.base.rank s' < N.base.rank s then N.along up edge step s' m else 0
    | none => if N.base.atEdge s then edge s else step m s fun s' =>
        if N.base.rank s' < N.base.rank s then N.along up edge step s' (up m s) else 0 := by
  refine congrFun (rankFix_eq (fun s v v' h => funext fun m => ?_) _ s) m
  have h1 : ∀ m', (fun s' => if N.base.rank s' < N.base.rank s then v s' m' else 0) =
      fun s' => if N.base.rank s' < N.base.rank s then v' s' m' else 0 :=
    fun m' => funext fun s' => by
    split_ifs with hs'
    · rw [h s' hs']
    · rfl
  simp only [h1]

/-- The number where the play ends.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `edge`, `step`: as in `along`
* `s`, `hs`, `he`: a situation at the end of the play
* `m`: the memory

The result is an equation. -/
theorem along_edge {s : Sit ι St} (hs : N.base.hand s = none) (he : N.base.atEdge s = true)
    (m : M) : N.along up edge step s m = edge s := by
  rw [along_eq, hs]
  simp only [he, ite_true]

/-- The number at a hand-over.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `edge`, `step`: as in `along`
* `hN`: the hierarchy is lawful
* `s`, `μ`, `hμ`: a situation where a hand-over is due, and its law
* `m`: the memory

The result is an equation. -/
theorem along_hand (hN : N.Ok) {s : Sit ι St} {μ : Meas ℝ (Sit ι St)}
    (hμ : N.base.hand s = some μ) (m : M) :
    N.along up edge step s m = Meas.expect μ fun s' => N.along up edge step s' m := by
  rw [along_eq, hμ]
  exact Meas.expect_congr fun s' hs' => ite_eq_left (hN.hand s μ hμ s' hs')

/-- The number at a move.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `edge`, `step`: as in `along`
* `hr`: the step reads later values only
* `s`, `hs`: a situation where the robot chooses
* `m`: the memory

The result is an equation. -/
theorem along_move (hr : N.ReadsLater step) {s : Sit ι St} (hs : N.Moves s) (m : M) :
    N.along up edge step s m = step m s fun s' => N.along up edge step s' (up m s) := by
  rw [along_eq, hs.1]
  simp only [hs.2, Bool.false_eq_true, ite_false]
  exact hr m s hs _ _ fun s' h => ite_eq_left h

/-- **Two steps that agree give the same number**, on the contents that the memory can have.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `edge`, `step`: as in `along`
* `hN`: the hierarchy is lawful
* `hr`: the step reads later values only
* `step'`, `hr'`: another step that reads later values only
* `I`, `hI`: which contents of the memory are admissible; the memory stays admissible
* `h`: the two steps agree for admissible contents
* `s`: the situation
* `m`: the memory

The result is an equation. -/
theorem along_congr (hN : N.Ok) (hr : N.ReadsLater step)
    {step' : M → Sit ι St → (Sit ι St → ℝ) → ℝ} (hr' : N.ReadsLater step') {I : M → Prop}
    (hI : ∀ m s, I m → N.Moves s → I (up m s))
    (h : ∀ m s, I m → N.Moves s → ∀ v, step m s v = step' m s v) (s : Sit ι St) :
    ∀ m, I m → N.along up edge step s m = N.along up edge step' s m := by
  refine hier_induction hN
    (T := fun s => ∀ m, I m → N.along up edge step s m = N.along up edge step' s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m _ => ?_) (fun s hs ih m hm => ?_) s
  · rw [along_hand hN hμ m, along_hand hN hμ m]
    exact Meas.expect_congr fun s' hs' => ih s' hs' m hm
  · rw [along_edge hs he m, along_edge hs he m]
  · rw [along_move hr hs m, along_move hr' hs m, h m s hm hs]
    exact hr' m s hs _ _ fun s' h => ih s' h _ (hI m s hm hs)

/-- **For a robot that does not read its memory** the number is the one that is computed backwards
without a memory (`OpenHier.back`).

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `up`: how the memory changes after a situation (implicit)
* `edge`: the value at the end (implicit)
* `hN`: the hierarchy is lawful
* `st`, `hr`: a step that reads the memory through the choice only, and later values only
* `p`: the behaviour; it does not read the memory (implicit)
* `s`: the situation
* `m`: the memory

The result is an equation. -/
theorem along_plain (hN : N.Ok) {st : (Ar → ℝ) → Sit ι St → (Sit ι St → ℝ) → ℝ}
    {p : Sit ι St → Ar → ℝ} (hr : N.ReadsLater fun (_ : M) s v => st (p s) s v) (s : Sit ι St) :
    ∀ m : M, N.along up edge (fun _ s v => st (p s) s v) s m = N.back edge st p s := by
  refine hier_induction hN (T := fun s => ∀ m : M,
      N.along up edge (fun _ s v => st (p s) s v) s m = N.back edge st p s)
    (fun s μ hμ ih m => ?_) (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · rw [along_hand hN hμ m, back_hand hN _ _ p hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs' m
  · rw [along_edge hs he m, back_edge _ _ p hs he]
  · rw [along_move hr hs m, back_move _ _ p hs]
    exact hr m s hs _ _ fun s' h => (ih s' h _).trans (ite_eq_left h).symm

/-- **The number in a situation reads what happens there and later only**: two robots that do the
same below the rank `n` have the same numbers there.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `up`, `step`, `hr`: how the memory changes, and a step that reads later values only
* `edge`: the value at the end (implicit)
* `hN`: the hierarchy is lawful
* `up'`, `step'`, `hr'`: the same for another robot
* `n`, `h`: the two agree in situations of a rank below `n`
* `s`: the situation

The result is an equation. -/
theorem along_below (hN : N.Ok) (hr : N.ReadsLater step) {up' : M → Sit ι St → M}
    {step' : M → Sit ι St → (Sit ι St → ℝ) → ℝ} (hr' : N.ReadsLater step') {n : ℕ}
    (h : ∀ m s, N.Moves s → N.base.rank s < n → up m s = up' m s ∧ ∀ v, step m s v = step' m s v)
    (s : Sit ι St) : N.base.rank s < n →
      ∀ m, N.along up edge step s m = N.along up' edge step' s m := by
  refine hier_induction hN (T := fun s => N.base.rank s < n →
      ∀ m, N.along up edge step s m = N.along up' edge step' s m)
    (fun s μ hμ ih hn m => ?_) (fun s hs he _ m => ?_) (fun s hs ih hn m => ?_) s
  · rw [along_hand hN hμ m, along_hand hN hμ m]
    exact Meas.expect_congr fun s' hs' => ih s' hs' ((hN.hand s μ hμ s' hs').trans hn) m
  · rw [along_edge hs he m, along_edge hs he m]
  · rw [along_move hr hs m, along_move hr' hs m, (h m s hs hn).2, (h m s hs hn).1]
    exact hr' m s hs _ _ fun s' h' => ih s' h' (h'.trans hn) _

/-! ### One step of the metric -/

variable (N) in
/-- **One step of the number `V` of a person**, in any situation.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data
* `h`: the person
* `p`: the probabilities of the robot's actions in this situation
* `s`: the situation
* `v`: the later values

The result is a number. -/
noncomputable def personStep (h : H) (p : Ar → ℝ) (s : Sit ι St) (v : Sit ι St → ℝ) : ℝ :=
  match s with
  | [] => 0
  | ix :: up => N.stepV p v h ix up

variable (N) in
/-- **One step of `V_L`**, in any situation, with the power `P` that all have now.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data
* `p`: the probabilities of the robot's actions in this situation
* `P`: the power of all in this situation
* `s`: the situation
* `v`: the later values

The result is a number. -/
noncomputable def longStep (p : Ar → ℝ) (P : ℝ) (s : Sit ι St) (v : Sit ι St → ℝ) : ℝ :=
  match s with
  | [] => 0
  | ix :: up => N.stepVL p P v ix up

/-- The number `V` of a person at a move, as one step.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `p`, `s`: as in `along_plain`
* `h`: the person
* `hs`: a situation where the robot chooses

The result is an equation. -/
theorem V_personStep (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (h : H) {s : Sit ι St} (hs : N.Moves s) :
    N.V p h s = N.personStep h (p s) s (N.V p h) :=
  match s, hs with
  | [], hs => absurd hs.2 (by simp [atEdge])
  | _ :: _, hs => V_move hN p h hs.1 hs.2

/-- `V_L` at a move, as one step.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `p`, `s`: as in `along_plain`
* `[Fintype H]`: finitely many players
* `hs`: a situation where the robot chooses

The result is an equation. -/
theorem VL_longStep [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) {s : Sit ι St}
    (hs : N.Moves s) : N.VL p s = N.longStep (p s) (N.P p s) s (N.VL p) :=
  match s, hs with
  | [], hs => absurd hs.2 (by simp [atEdge])
  | _ :: _, hs => VL_move hN p hs.1 hs.2

/-- One step of `V` reads later values only.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `hN`: the hierarchy is lawful
* `h`: the person

The result says that the step reads later values only. -/
theorem personStep_later (hN : N.Ok) (h : H) :
    N.ReadsLater fun (m : M) s v => N.personStep h (q m s) s v := by
  intro m s hs v v' hv
  match s, hs, hv with
  | [], hs, _ => rfl
  | ix :: up, hs, hv =>
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun y hy =>
      congrArg (_ * ·) (hv _ (hN.way ix.1 ix.2 up hs.1 hs.2 h y hy)))

/-- One step of `V_L` reads later values only.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `hN`: the hierarchy is lawful
* `P`: the power of all, for each content of the memory

The result says that the step reads later values only. -/
theorem longStep_later (hN : N.Ok) (P : Sit ι St → M → ℝ) :
    N.ReadsLater fun (m : M) s v => N.longStep (q m s) (P s m) s v := by
  intro m s hs v v' hv
  match s, hs, hv with
  | [], hs, _ => rfl
  | ix :: up, hs, hv =>
    exact Finset.sum_congr rfl fun a ha => congrArg (_ * ·) (Meas.expect_congr fun x hx =>
      congrArg (_ + _ * ·) (hv _ (hN.act ix.1 ix.2 up hs.1 hs.2 a ha x hx)))

/-! ### The numbers of the metric for what the robot will really do -/

variable (N) in
/-- **The number `V` of a person beside a robot with a memory**: what the robot will really do
counts, with its lotteries and with the later contents of its memory.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data
* `up`: how the memory changes after a situation
* `q`: the robot's behaviour, for each content of its memory
* `h`: the person

The result is a number. -/
noncomputable def realV (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) (h : H) :
    Sit ι St → M → ℝ :=
  N.along up (N.edgeV h) fun m s v => N.personStep h (q m s) s v

variable (N) in
/-- The power that all people have beside a robot with a memory.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data
* `[Fintype H]`: finitely many players
* `up`: how the memory changes after a situation
* `q`: the robot's behaviour, for each content of its memory
* `s`: the situation
* `m`: the memory

The result is a number. -/
noncomputable def realP [Fintype H] (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ)
    (s : Sit ι St) (m : M) : ℝ :=
  levelP N.par.ξ N.base.humans fun h => levelI N.par.ζ (N.realV up q h s m)

variable (N) in
/-- The number `V_L` beside a robot with a memory.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data
* `[Fintype H]`: finitely many players
* `up`: how the memory changes after a situation
* `q`: the robot's behaviour, for each content of its memory

The result is a number. -/
noncomputable def realVL [Fintype H] (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) :
    Sit ι St → M → ℝ :=
  N.along up N.edgeVL fun m s v => N.longStep (q m s) (N.realP up q s m) s v

variable (N) in
/-- **The long-term power that people have beside a robot with a memory.**

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data
* `[Fintype H]`: finitely many players
* `up`: how the memory changes after a situation
* `q`: the robot's behaviour, for each content of its memory
* `s`: the situation
* `m`: the memory

The result is a number. -/
noncomputable def realL [Fintype H] (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ)
    (s : Sit ι St) (m : M) : ℝ := levelL N.par.η (N.realVL up q s m)

/-- **For a robot that does not read its memory** the number of a person is that of the metric.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `hN`, `p`, `s`, `m`: as in `along_plain`
* `h`: the person

The result is an equation. -/
theorem realV_plain (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (h : H) (s : Sit ι St) :
    ∀ m : M, N.realV up (fun _ => p) h s m = N.V p h s := by
  refine hier_induction hN (T := fun s => ∀ m : M, N.realV up (fun _ => p) h s m = N.V p h s)
    (fun s μ hμ ih m => ?_) (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · rw [realV, along_hand hN hμ m, V_hand hN p h hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs' m
  · rw [realV, along_edge hs he m, V_edge p h hs he]
  · rw [realV, along_move (personStep_later hN h) hs m, V_personStep hN p h hs]
    exact personStep_later (q := fun _ : M => p) hN h m s hs _ _ fun s' h' => ih s' h' _

/-- For a robot that does not read its memory the power of all is that of the metric.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `hN`, `p`, `s`, `m`: as in `along_plain`
* `[Fintype H]`: finitely many players

The result is an equation. -/
theorem realP_plain [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (m : M) :
    N.realP up (fun _ => p) s m = N.P p s := by
  have h1 : (fun h => levelI N.par.ζ (N.realV up (fun _ => p) h s m)) =
      fun h => levelI N.par.ζ (N.V p h s) := funext fun h => by rw [realV_plain hN p h s m]
  rw [P_eq, realP, h1]

/-- For a robot that does not read its memory `V_L` is that of the metric.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `hN`, `p`, `s`, `m`: as in `along_plain`
* `[Fintype H]`: finitely many players

The result is an equation. -/
theorem realVL_plain [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) :
    ∀ m : M, N.realVL up (fun _ => p) s m = N.VL p s := by
  refine hier_induction hN (T := fun s => ∀ m : M, N.realVL up (fun _ => p) s m = N.VL p s)
    (fun s μ hμ ih m => ?_) (fun s hs he m => ?_) (fun s hs ih m => ?_) s
  · rw [realVL, along_hand hN hμ m, VL_hand hN p hμ]
    exact Meas.expect_congr fun s' hs' => ih s' hs' m
  · rw [realVL, along_edge hs he m, VL_edge p hs he]
  · rw [realVL, along_move (longStep_later hN _) hs m, VL_longStep hN p hs, realP_plain hN p s m]
    exact longStep_later (q := fun _ : M => p) hN (fun s _ => N.P p s) m s hs _ _
      fun s' h' => ih s' h' _

/-- **For a robot that does not read its memory** long-term power is that of the metric.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `hN`, `p`, `s`, `m`: as in `along_plain`
* `[Fintype H]`: finitely many players

The result is an equation. -/
theorem realL_plain [Fintype H] (hN : N.Ok) (p : Sit ι St → Ar → ℝ) (s : Sit ι St) (m : M) :
    N.realL up (fun _ => p) s m = N.L p s := congrArg (levelL N.par.η) (realVL_plain hN p s m)

/-! ### An account of what lotteries cost -/

variable (N) in
/-- **The robot keeps an account of what its lotteries cost.** The content `left` of the account
never falls below 0, and each lottery is paid from it.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data
* `up`: how the memory changes after a situation
* `q`: the robot's behaviour, for each content of its memory
* `I`: which contents of the memory are admissible
* `y`: what a lottery costs in a situation
* `left`: what is left in the account, for each content of the memory

The result is a structure of propositions. -/
structure KeepsLot (up : M → Sit ι St → M) (q : M → Sit ι St → Ar → ℝ) (I : M → Prop)
    (y : Sit ι St → (Ar → ℝ) → ℝ) (left : M → ℝ) : Prop where
  /-- the robot chooses by probabilities on the menu -/
  laws : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList
  /-- the memory stays admissible -/
  stays : ∀ m s, I m → N.Moves s → I (up m s)
  /-- what is left is not negative -/
  nonneg : ∀ m, I m → 0 ≤ left m
  /-- each lottery is paid from the account -/
  pays : ∀ m s, I m → N.Moves s → y s (q m s) + left (up m s) ≤ left m

/-- An account that charges more than it must is an account for less, too.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `I`, `y`, `left`: as in `KeepsLot`
* `y'`, `h`: other costs; the robot keeps an account for them
* `hy`: they are at least as great

The result says that the robot keeps this account. -/
theorem KeepsLot.mono {I : M → Prop} {y y' : Sit ι St → (Ar → ℝ) → ℝ} {left : M → ℝ}
    (h : N.KeepsLot up q I y' left)
    (hy : ∀ s, N.Moves s → ∀ p ∈ lawsOn (N.base.menuAt s).toList, y s p ≤ y' s p) :
    N.KeepsLot up q I y left where
  laws := h.laws
  stays := h.stays
  nonneg := h.nonneg
  pays m s hm hs := (add_le_add_left (hy s hs _ (h.laws m s hm hs)) _).trans (h.pays m s hm hs)

/-- **Costs of actions are a special case**: if a lottery costs the mean of what its actions cost,
the account is one of `Trial/Rules/HierMemory.lean`.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `I`, `left`: as in `KeepsLot`
* `y`, `h`: what each action costs; the robot pays the mean

The result says that the robot keeps this account. -/
theorem KeepsLot.keepsAccount {I : M → Prop} {y : Sit ι St → Ar → ℝ} {left : M → ℝ}
    (h : N.KeepsLot up q I (fun s p => meanAct (N.base.menuAt s) p (y s)) left) :
    N.KeepsAccount (fun m s _ => up m s) q I (fun _ => y) left where
  laws := h.laws
  stays m s hm hs _ _ _ := h.stays m s hm hs
  nonneg := h.nonneg
  pays m s hm hs := by
    have h1 := meanAct_lin (N.base.menuAt s) (q m s) (y s) (fun _ => left (up m s)) 1 1
    rw [meanAct_const (h.laws m s hm hs), one_mul, one_mul] at h1
    refine (le_of_eq ?_).trans (h.pays m s hm hs)
    rw [← h1]
    exact congrArg (meanAct _ _) (funext fun a => by rw [one_mul])

/-! ### The promise for each person -/

variable (N) in
/-- **What a lottery takes from a person**: the share of the number `V` that he or she would have
under the plan, if the robot draws once from the lottery and then keeps to the plan.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data
* `d`: the default plan
* `h`: the person
* `s`: the situation
* `p`: the probabilities of the robot's actions in this situation

The result is a number. -/
noncomputable def personLoss (d : Sit ι St → Ar) (h : H) (s : Sit ι St) (p : Ar → ℝ) : ℝ :=
  max 0 (1 - N.personStep h p s (N.V (keepTo d) h) / N.V (keepTo d) h s)

/-- The plan takes nothing.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `d`, `h`, `s`: as in `personLoss`
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `hd`: its action is on the menu
* `hs`: a situation where the robot chooses

The result is an equation. -/
theorem personLoss_plan (hN : N.Ok) (hS : N.Sound) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (h : H) {s : Sit ι St} (hs : N.Moves s) :
    N.personLoss d h s (keepTo d s) = 0 := by
  have h1 := one_le_V hN hS (keepTo_laws hd) h s
  rw [personLoss, ← V_personStep hN (keepTo d) h hs, div_self (zero_lt_one.trans_le h1).ne',
    sub_self, max_self]

/-- For `ζ ≤ 1` one step of `V` under a lottery is at least the mean over its actions.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `h`, `s`, `p`, `v`: as in `personStep`
* `hS`: its laws are laws of chances
* `hζ`: the exponent of the chances is at most 1
* `hs`: a situation where the robot chooses
* `hp`: a lottery on the menu
* `hv`: the later values; none is negative

The result is an inequality. -/
theorem mean_le_personStep (hS : N.Sound) (hζ : N.par.ζ ≤ 1) (h : H) {s : Sit ι St}
    (hs : N.Moves s) {p : Ar → ℝ} (hp : p ∈ lawsOn (N.base.menuAt s).toList) {v : Sit ι St → ℝ}
    (hv : ∀ s, 0 ≤ v s) : meanAct (N.base.menuAt s) p
      (fun a => N.personStep h (keepTo (fun _ => a) s) s v) ≤ N.personStep h p s v := by
  match s, hs, hp with
  | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
  | ix :: up, hs, hp =>
    have h1 : ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p a = 1 := sum_laws hp
    have h2 : ∀ y a, a ∈ (N.base.model ix.1).robotMenu ix.2 →
        ∑ b ∈ (N.base.model ix.1).robotMenu ix.2,
        keepTo (fun _ => a) (ix :: up) b *
          Meas.expect (N.aimOf ix.1 h ix.2 y b) (expFactor N.par.ωH) =
          Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) := fun y a ha =>
      meanAct_keepTo (N := N) (d := fun _ => a) (s := ix :: up) ha _
    show ∑ a ∈ (N.base.model ix.1).robotMenu ix.2, p a * (1 + ∑ y ∈ _, _) ≤ 1 + ∑ y ∈ _, _
    simp only [mul_add, mul_one, Finset.sum_add_distrib, h1]
    refine add_le_add le_rfl ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ => ?_
    have h3 : ∀ a, 0 ≤ Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH) := fun a =>
      Meas.expect_nonneg (hS.aim ix.1 h ix.2 y a) fun _ _ => (Real.exp_pos _).le
    have h4 := (Real.concaveOn_rpow hS.zeta.le hζ).le_map_sum
      (t := (N.base.model ix.1).robotMenu ix.2)
      (w := p) (p := fun a => Meas.expect (N.aimOf ix.1 h ix.2 y a) (expFactor N.par.ωH))
      (fun a _ => hp.1 a) h1 fun a _ => h3 a
    simp only [smul_eq_mul] at h4
    have h5 : 0 ≤ ((N.base.model ix.1).wayW h y / N.par.p₀) ^ (1 - N.par.ζ) :=
      Real.rpow_nonneg (Rough.volume_nonneg hS _ _ _) _
    refine le_trans (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 h5) (hv _))
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [h2 y a ha]
    unfold termReal
    ring

/-- **For `ζ ≤ 1` a lottery takes from a person at most the mean of what its actions take.** So it
is enough to keep an account of the actions. For `ζ > 1` this is wrong: randomness itself takes
power.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`: the data (implicit)
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `hζ`: the exponent of the chances is at most 1
* `d`: the default plan (implicit)
* `hd`: its action is on the menu
* `h`: the person
* `s`, `hs`: a situation where the robot chooses
* `p`, `hp`: a lottery on the menu

The result is an inequality. -/
theorem personLoss_le_mean (hN : N.Ok) (hS : N.Sound) (hζ : N.par.ζ ≤ 1) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (h : H) {s : Sit ι St} (hs : N.Moves s)
    {p : Ar → ℝ} (hp : p ∈ lawsOn (N.base.menuAt s).toList) : N.personLoss d h s p ≤
      meanAct (N.base.menuAt s) p fun a => N.personLoss d h s (keepTo (fun _ => a) s) := by
  have hV : ∀ s, 0 < N.V (keepTo d) h s := fun s =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  refine max_le (Finset.sum_nonneg fun a _ => mul_nonneg (hp.1 a) (le_max_left _ _)) ?_
  have h1 := mean_le_personStep hS hζ h hs hp fun s => (hV s).le
  have h2 := meanAct_mono hp (f := fun a => 1 * (1 : ℝ) + (-(N.V (keepTo d) h s)⁻¹) *
      N.personStep h (keepTo (fun _ => a) s) s (N.V (keepTo d) h))
    (g := fun a => N.personLoss d h s (keepTo (fun _ => a) s)) fun a _ => by
      refine (le_of_eq ?_).trans (le_max_right _ _)
      rw [div_eq_mul_inv]
      ring
  rw [meanAct_lin _ _ (fun _ => (1 : ℝ)), meanAct_const hp] at h2
  refine le_trans ?_ h2
  rw [div_eq_mul_inv]
  nlinarith [mul_le_mul_of_nonneg_right h1 (inv_pos.2 (hV s)).le]

/-- **For `ζ ≤ 1` accounts of actions are enough**: a robot that pays the mean of what its actions
take from a person also pays for what its lotteries take.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `hζ`: the exponent of the chances is at most 1
* `d`: the default plan (implicit)
* `hd`: its action is on the menu
* `h`: the person
* `I`, `left`, `hk`: which contents of the memory are admissible, and what is left: the robot pays
  the mean of what its actions take from the person

The result says that the robot keeps this account. -/
theorem KeepsLot.of_actions (hN : N.Ok) (hS : N.Sound) (hζ : N.par.ζ ≤ 1) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) (h : H) {I : M → Prop} {left : M → ℝ}
    (hk : N.KeepsLot up q I (fun s p => meanAct (N.base.menuAt s) p fun a =>
      N.personLoss d h s (keepTo (fun _ => a) s)) left) :
          N.KeepsLot up q I (N.personLoss d h) left :=
  hk.mono fun _ hs _ hp => personLoss_le_mean hN hS hζ hd h hs hp

/-- One step of `V` with later values that are at least the share `c` of others.

* `H`, `A`, `Ar`, `ι`, `St`: the players, their actions, the robot's actions, the names of the
  models, the states of each model (implicit)
* `N`, `hN`, `hS`, `p`, `h`, `s`, `hs`: as in `personLoss_le_mean`
* `hp`: the probabilities of the robot's actions; none is negative
* `v`: the later values (implicit)
* `v'`, `c`, `hc`, `hv`: a share, at most 1, and other later values that are at least this share of
  `v`

The result is an inequality. -/
theorem personStep_ge (hN : N.Ok) (hS : N.Sound) {p : Ar → ℝ} (hp : ∀ a, 0 ≤ p a) (h : H)
    {s : Sit ι St} (hs : N.Moves s) {v v' : Sit ι St → ℝ} {c : ℝ} (hc : c ≤ 1)
    (hv : ∀ s', N.base.rank s' < N.base.rank s → c * v s' ≤ v' s') :
    c * N.personStep h p s v ≤ N.personStep h p s v' := by
  match s, hs, hv with
  | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
  | ix :: up, hs, hv =>
    have h1 : c * N.stepV p v h ix up ≤ N.stepV p (fun s' => c * v s') h ix up := by
      unfold OpenHier.stepV
      rw [mul_add, mul_one, Finset.mul_sum]
      exact add_le_add hc (le_of_eq (Finset.sum_congr rfl fun y _ => mul_left_comm _ _ _))
    exact h1.trans (Rough.stepV_mono hS hp h ix up fun y hy =>
      hv _ (hN.way ix.1 ix.2 up hs.1 hs.2 h y hy))

/-- **The promise for each person.** If the robot keeps an account of what its lotteries take from a
person, and at most the share `left ≤ 1` is left in it, this person has in every situation at least
the share `1 − left` of the number `V` that he or she would have under the plan. All that the robot
will really do counts.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `d`: the default plan (implicit)
* `hd`: its action is on the menu
* `h`: the person (implicit)
* `I`, `left`, `hk`: which contents of the memory are admissible, and what is left in the account of
  the person: the robot keeps it
* `h1`: the account never holds more than 1
* `s`: the situation
* `m`: the memory

The result is a lower bound for what the robot will really do. -/
theorem KeepsLot.person_ge (hN : N.Ok) (hS : N.Sound) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {h : H} {I : M → Prop} {left : M → ℝ}
    (hk : N.KeepsLot up q I (N.personLoss d h) left) (h1 : ∀ m, I m → left m ≤ 1) (s : Sit ι St) :
    ∀ m, I m → (1 - left m) * N.V (keepTo d) h s ≤ N.realV up q h s m := by
  have hV : ∀ s, 0 < N.V (keepTo d) h s := fun s =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  refine hier_induction hN
    (T := fun s => ∀ m, I m → (1 - left m) * N.V (keepTo d) h s ≤ N.realV up q h s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m hm => ?_) (fun s hs ih m hm => ?_) s
  · rw [realV, along_hand hN hμ m, V_hand hN _ h hμ]
    have h2 := Meas.expect_smul_fun μ (1 - left m) (N.V (keepTo d) h)
    simp only [smul_eq_mul] at h2
    rw [← h2]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm
  · rw [realV, along_edge hs he m, ← V_edge (keepTo d) h hs he]
    exact mul_le_of_le_one_left (hV s).le (sub_le_self _ (hk.nonneg m hm))
  · rw [realV, along_move (personStep_later hN h) hs m]
    have hm' := hk.stays m s hm hs
    have h0 := hk.nonneg _ hm'
    have h3 := personStep_ge hN hS (hk.laws m s hm hs).1 h hs (sub_le_self 1 h0)
      fun s' h' => ih s' h' _ hm'
    refine le_trans ?_ h3
    have h4 := hk.pays m s hm hs
    have h5 : 1 - N.personStep h (q m s) s (N.V (keepTo d) h) / N.V (keepTo d) h s ≤
        N.personLoss d h s (q m s) := le_max_right _ _
    have h6 : (1 - N.personLoss d h s (q m s)) * N.V (keepTo d) h s ≤
        N.personStep h (q m s) s (N.V (keepTo d) h) := by
      have h7 := (div_le_div_iff_of_pos_right (hV s)).2 (le_refl
        (N.personStep h (q m s) s (N.V (keepTo d) h)))
      have h8 : N.personStep h (q m s) s (N.V (keepTo d) h) =
          N.personStep h (q m s) s (N.V (keepTo d) h) / N.V (keepTo d) h s * N.V (keepTo d) h s :=
        (div_mul_cancel₀ _ (hV s).ne').symm
      rw [h8]
      exact mul_le_mul_of_nonneg_right (by linarith) (hV s).le
    have h9 : 0 ≤ N.personLoss d h s (q m s) := le_max_left _ _
    have h10 := h1 _ hm'
    calc (1 - left m) * N.V (keepTo d) h s
        ≤ (1 - left (up m s)) * (1 - N.personLoss d h s (q m s)) * N.V (keepTo d) h s :=
          mul_le_mul_of_nonneg_right (by nlinarith) (hV s).le
      _ = (1 - left (up m s)) * ((1 - N.personLoss d h s (q m s)) * N.V (keepTo d) h s) :=
          mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 h10)

/-! ### The promise for all people, now and in the long run -/

/-- The mean of positive numbers is positive

* `Ar`, `t`: the actions and the menu (implicit)
* `p`, `hp`: a lottery on the menu
* `f`, `hf`: a function that is positive on the menu

The result is an inequality. -/
theorem meanAct_pos {t : Finset Ar} {p : Ar → ℝ} (hp : p ∈ lawsOn t.toList) {f : Ar → ℝ}
    (hf : ∀ a ∈ t, 0 < f a) : 0 < meanAct t p f := by
  have h0 : t.Nonempty := by
    by_contra h
    have h1 := sum_laws hp
    rw [Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨b, hb, h⟩ := Finset.exists_min_image t f h0
  have h2 := meanAct_mono hp (f := fun _ => f b) h
  rw [meanAct_const hp] at h2
  exact (hf b hb).trans_le h2

/-- **The promise for the power of all people now**: if each person has at least the share `1 − δ`
of his or her number `V` under the plan, the power of all is at most `log₂(1/(1 − δ))/ζ` bits lower.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `hN`, `hS`, `d`, `hd`, `s`, `m`: as in `person_ge`
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a person
* `hξ`: the exponents of the groups and of the time are positive
* `δ`, `hδ`, `h`: a share below 1 that nobody loses more than, for this content of the memory

The result is an inequality. -/
theorem realP_ge [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound) (hξ : 0 < N.par.ξ)
    {d : Sit ι St → Ar} (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {δ : ℝ} (hδ : δ < 1)
    {s : Sit ι St} {m : M} (h : ∀ h, (1 - δ) * N.V (keepTo d) h s ≤ N.realV up q h s m) :
    N.P (keepTo d) s - Rough.bitsLost δ / N.par.ζ ≤ N.realP up q s m := by
  have h1 : ∀ h, 0 < N.V (keepTo d) h s := fun h =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  have hδ' : 0 < 1 - δ := sub_pos.2 hδ
  have h2 : ∀ h, -(Rough.bitsLost δ / N.par.ζ) + levelI N.par.ζ (N.V (keepTo d) h s) ≤
      levelI N.par.ζ (N.realV up q h s m) := fun h' => by
    have h3 := Real.logb_le_logb_of_le one_lt_two (mul_pos hδ' (h1 h')) (h h')
    rw [Real.logb_mul hδ'.ne' (h1 h').ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 (one_div_nonneg.2 hS.zeta.le)
    unfold levelI Rough.bitsLost
    refine (le_of_eq ?_).trans h4
    ring
  have h5 := Rough.levelP_le_of_le hξ hS.humans h2
  rw [Rough.levelP_add hξ.ne' hS.humans] at h5
  rw [P_eq, realP]
  linarith

/-- `V_L` is positive, also for what the robot will really do.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `hN`, `hS`, `I`, `s`, `m`: as in `person_ge`
* `[Fintype H]`: finitely many players
* `hq`: the robot chooses by probabilities on the menu
* `hI`: which contents of the memory are admissible; the memory stays admissible

The result is an inequality. -/
theorem realVL_pos [Fintype H] (hN : N.Ok) (hS : N.Sound) {I : M → Prop}
    (hq : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList)
    (hI : ∀ m s, I m → N.Moves s → I (up m s)) (s : Sit ι St) :
    ∀ m, I m → 0 < N.realVL up q s m := by
  refine hier_induction hN (T := fun s => ∀ m, I m → 0 < N.realVL up q s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m _ => ?_) (fun s hs ih m hm => ?_) s
  · rw [realVL, along_hand hN hμ m]
    exact WholeLow.expect_pos_on (hS.handed s μ hμ) fun s' hs' => ih s' hs' m hm
  · rw [realVL, along_edge hs he m]
    exact hS.edge_pos s
  · rw [realVL, along_move (longStep_later hN _) hs m]
    match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: up', hs, ih =>
      exact meanAct_pos (hq m _ hm hs) fun a ha =>
        WholeLow.expect_pos_on (hS.move ix.1 ix.2 hs.2 a ha) fun x hx =>
          add_pos_of_nonneg_of_pos (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hs.2 a ha x hx)))
            (mul_pos (Real.exp_pos _) (ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 a ha x hx) _
              (hI m _ hm hs)))

/-- **What less power in each situation does to `V_L`**: if the power of all is never more than `a`
bits lower than under the plan, `V_L` is at most `2^(ηa)` times what it would be with the powers of
the plan.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`, `up`, `q`, `hN`, `hS`, `d`, `I`, `s`, `m`: as in `person_ge`
* `[Fintype H]`: finitely many players
* `hη`: the exponent of the time is positive
* `hq`: the robot chooses by probabilities on the menu
* `hI`: which contents of the memory are admissible; the memory stays admissible
* `a`, `ha`, `hP`: by how many bits at most the power of all is lower than under the plan

The result is an inequality. -/
theorem realVL_le [Fintype H] (hN : N.Ok) (hS : N.Sound) (hη : 0 < N.par.η) {d : Sit ι St → Ar}
    {I : M → Prop} (hq : ∀ m s, I m → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList)
    (hI : ∀ m s, I m → N.Moves s → I (up m s)) {a : ℝ} (ha : 0 ≤ a)
    (hP : ∀ s m, I m → N.P (keepTo d) s - a ≤ N.realP up q s m) (s : Sit ι St) :
    ∀ m, I m → N.realVL up q s m ≤
      2 ^ (N.par.η * a) * N.total (.power N d) (fun m s _ => up m s) q s m := by
  refine hier_induction hN (T := fun s => ∀ m, I m → N.realVL up q s m ≤
      2 ^ (N.par.η * a) * N.total (.power N d) (fun m s _ => up m s) q s m)
    (fun s μ hμ ih m hm => ?_) (fun s hs he m _ => ?_) (fun s hs ih m hm => ?_) s
  · rw [realVL, along_hand hN hμ m, total_hand hN hμ m]
    have h2 := Meas.expect_smul_fun μ ((2 : ℝ) ^ (N.par.η * a)) fun s' =>
      N.total (.power N d) (fun m s _ => up m s) q s' m
    simp only [smul_eq_mul] at h2
    rw [← h2]
    exact Meas.expect_mono (hS.handed s μ hμ).1 fun s' hs' => ih s' hs' m hm
  · rw [realVL, along_edge hs he m, total_edge hs he m]
    exact le_mul_of_one_le_left (hS.edge_pos s).le
      (Real.one_le_rpow one_le_two (mul_nonneg hη.le ha))
  · rw [realVL, along_move (longStep_later hN _) hs m, total_move hN hs m]
    match s, hs, ih with
    | [], hs, _ => exact absurd hs.2 (by simp [atEdge])
    | ix :: up', hs, ih =>
      show ∑ b ∈ (N.base.model ix.1).robotMenu ix.2, _ ≤
        _ * ∑ b ∈ (N.base.model ix.1).robotMenu ix.2, _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b hb => ?_
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ ((hq m _ hm hs).1 b)
      have h2 := Meas.expect_smul_fun ((N.base.model ix.1).moveLawOf ix.2 b)
        ((2 : ℝ) ^ (N.par.η * a)) fun x => (Tally.power N d).during (ix :: up') b x.1 +
          (Tally.power N d).fade x.1 * N.total (.power N d) (fun m s _ => up m s) q
            ((⟨ix.1, x.2⟩ : Σ i, St i) :: up') (up m (ix :: up'))
      simp only [smul_eq_mul] at h2
      refine le_trans ?_ (le_of_eq h2)
      refine Meas.expect_mono (hS.move ix.1 ix.2 hs.2 b hb).1 fun x hx => ?_
      rw [mul_add, mul_left_comm _ ((Tally.power N d).fade x.1)]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left
        (ih _ (hN.act ix.1 ix.2 up' hs.1 hs.2 b hb x hx) _ (hI m _ hm hs)) (Real.exp_pos _).le)
      show _ ≤ _ * ((2 : ℝ) ^ (-(N.par.η * N.P (keepTo d) (ix :: up'))) * stayExp N.par.ωr x.1)
      rw [← mul_assoc, ← Real.rpow_add two_pos]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
        (stayExp_nonneg hS.rate (hS.dur ix.1 ix.2 hs.2 b hb x hx))
      nlinarith [mul_le_mul_of_nonneg_left (hP (ix :: up') m hm) hη.le]

/-- **The promise for long-term power, for what the robot will really do.** Let the robot keep an
account of what its lotteries take from each person, with at most the share `δ` left in it, and one
for `V_L`. Then the long-term power that is really there is at most
`log₂(1/(1 − δ))/ζ + log₂(1 + left/V_L)/η` bits lower than under the plan.

* `H`, `A`, `Ar`, `ι`, `M`, `St`: the players, their actions, the robot's actions, the names of the
  models, what the memory can hold, the states of each model (implicit)
* `N`: the data (implicit)
* `up`: how the memory changes after a situation (implicit)
* `q`: the robot's behaviour, for each content of its memory (implicit)
* `[Fintype H]`: finitely many players
* `[Nonempty H]`: there is a person
* `hN`: the hierarchy is lawful
* `hS`: its laws are laws of chances
* `hξ`, `hη`: the exponents of the groups and of the time are positive
* `d`: the default plan (implicit)
* `hd`: its action is on the menu
* `I`: which contents of the memory are admissible (implicit)
* `left`, `hk`: what is left in the accounts of the persons; the robot keeps them
* `long`, `hL`: what is left in the account of long-term power; the robot keeps it
* `δ`, `hδ`, `hl`: a share below 1 that no account of a person exceeds
* `s`: the situation
* `m`, `hm`: the memory; it is admissible

The result is a lower bound for what the robot will really do. -/
theorem KeepsLot.real_level_ge [Fintype H] [Nonempty H] (hN : N.Ok) (hS : N.Sound)
    (hξ : 0 < N.par.ξ) (hη : 0 < N.par.η) {d : Sit ι St → Ar}
    (hd : ∀ s, N.Moves s → d s ∈ N.base.menuAt s) {I : M → Prop} {left : H → M → ℝ} {long : M → ℝ}
    (hk : ∀ h, N.KeepsLot up q I (N.personLoss d h) (left h)) {δ : ℝ} (hδ : δ < 1)
    (hl : ∀ h m, I m → left h m ≤ δ)
    (hL : N.KeepsLot up q I
        (fun s p => meanAct (N.base.menuAt s) p (N.excess (.power N d) d s)) long)
    (s : Sit ι St) (m : M) (hm : I m) :
    N.L (keepTo d) s - 1 / N.par.η * Real.logb 2 (1 + long m / N.VL (keepTo d) s) -
      Rough.bitsLost δ / N.par.ζ ≤ N.realL up q s m := by
  have h0 : ∀ m, I m → 0 ≤ δ := fun m hm => by
    obtain ⟨h⟩ := ‹Nonempty H›
    exact ((hk h).nonneg m hm).trans (hl h m hm)
  have hV : ∀ h s, 0 < N.V (keepTo d) h s := fun h s =>
    zero_lt_one.trans_le (one_le_V hN hS (keepTo_laws hd) h s)
  have h1 : ∀ s m, I m → N.P (keepTo d) s - Rough.bitsLost δ / N.par.ζ ≤ N.realP up q s m :=
    fun s m hm => realP_ge hN hS hξ hd hδ fun h => (mul_le_mul_of_nonneg_right
      (sub_le_sub_left (hl h m hm) 1) (hV h s).le).trans
        ((hk h).person_ge hN hS hd (fun m hm => (hl h m hm).trans hδ.le) s m hm)
  have h2 : 0 ≤ Rough.bitsLost δ / N.par.ζ := by
    refine div_nonneg (neg_nonneg.2 (Real.logb_nonpos one_lt_two (sub_pos.2 hδ).le ?_)) hS.zeta.le
    linarith [h0 m hm]
  have h3 := realVL_le hN hS hη hL.laws hL.stays h2 h1 s m hm
  have h4 := realVL_pos hN hS hL.laws hL.stays s m hm
  have h5 := hL.keepsAccount.power_ge hN hS hη hd s m hm
  have h6 := hL.keepsAccount.total_power_pos (d := d) hN hS s m hm
  have h7 := (WholeAgg.levelL_le_iff hη (mul_pos (Real.rpow_pos_of_pos two_pos _) h6) h4).2 h3
  rw [WholeAgg.levelL_mul _ (Real.rpow_pos_of_pos two_pos _) h6] at h7
  have h8 : levelL N.par.η (2 ^ (N.par.η * (Rough.bitsLost δ / N.par.ζ))) =
      -(Rough.bitsLost δ / N.par.ζ) := by
    rw [levelL, Real.logb_rpow two_pos (by norm_num)]
    field_simp
  rw [h8] at h7
  rw [realL]
  linarith

end OpenHier

end SafeAgents
