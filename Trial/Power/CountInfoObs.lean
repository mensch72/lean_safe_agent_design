import SafeAgents.Power.TrajCountPaths
import SafeAgents.Power.TrajCountSeq
import Trial.Power.CountInfo

/-!
# Trial: The count under partial observation, with observed states as the events of a goal

The second reading of step G4 of `notes/phase-a-g-semimarkov.md`, Section 5.4, at unit waits, beside
the reading with world states as waypoints of `Trial/Power/CountInfo.lean`. The definitions carry
meaning and are for review (plan rule 37); the claims are proved.

* **The goals are the cells of the information map** (`RoundModel.CellGoals`): for each information
  state `o` of the human the goal "the next observation is `o`", the set of the world states with
  `b_h(x) = o`. With full information these are the singletons of the world states
  (`cellGoals_id_iff`), so the two readings agree there.
* **The trajectory goals** are the finite sequences of these goals, aimed at one after the other;
  `RoundModel.seqProb` is the probability that such a sequence is met, a sum over the hidden world
  states, and `RoundModel.seqGoals` the multiset of (length, probability).
* **The axioms on this reading**: the compatibility `AxiomG4Unit` (with full information and unit
  waits the count is N2), (C1) `AxiomC1Obs` (the count depends only on `seqGoals`), and REC
  `AxiomRecObs`: the count is a function of the pairs (probability of the step to `c` while aiming
  at the cell of `c`, count at `c`) of the world successors, grouped by what the human observes
  (`cellPairs`); `AxiomRecObsBlind` is the stronger reading that does not see the groups.
* **The count of the observed sequences** `seqCount a ζ = Σ_{g₁ … g_k} (a^k P(g₁ … g_k))^ζ`: it
  meets (C1) (`seqCount_c1`) and the compatibility (`seqCount_full`: on the domain 𝒟₁ it is N2).

What the axioms force for this reading, each together with the compatibility:

* (C1): `seqCount a ζ` (`obsReadingC1`, `Trial/Power/CountInfoC1.lean`);
* REC on the world successors: N2 along the paths of world states, `cellCount a ζ` (`obsReadingRec`,
  `Trial/Power/CountInfoCell.lean`);
* both: `ζ = 1` (`obsReadingExponentOne`, `Trial/Power/CountInfoRec.lean`).

For every `ζ` the count `seqCount a ζ` meets REC on the laws of the hidden state
(`RoundModel.beliefCount_rec`, `Trial/Power/CountInfoBelief.lean`).

**Status**: every claim here is proved in Lean, with the standard axioms only; the definitions
are for review.
-/

namespace SafeAgents

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ O : Type}

/-! ### Goals as cells of the information maps, and their sequences -/

/-- **The goals of every human are the cells of its information map**: every listed goal is the
set of the states that look like some state `x`, `{s : b_h(s) = b_h(x)}`, and for every state `x`
exactly one listed goal is this set.

* `n`, `St`, `Ar`, `Ah`, `Γ`: the humans, states, actions and goal labels (implicit)
* `O`: the information states (implicit)
* `M`: the model
* `b`: the information map of each human

The result is a proposition. -/
def CellGoals (M : RoundModel n St Ar Ah Γ ℝ) (b : Fin n → St → O) : Prop :=
  ∀ h, (∀ g ∈ M.goals h, ∃ x, ∀ s, M.target g s = true ↔ b h s = b h x) ∧
    ∀ x, ∃! g, g ∈ M.goals h ∧ ∀ s, M.target g s = true ↔ b h s = b h x

/-- with full information the cells are the singletons of the world states.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `CellGoals` (implicit)
* `M`: the model

The result is `M.CellGoals (fun _ s => s) ↔ M.SingletonGoals`. -/
theorem cellGoals_id_iff (M : RoundModel n St Ar Ah Γ ℝ) :
    M.CellGoals (fun _ s => s) ↔ M.SingletonGoals := Iff.rfl

/-- **The probability that a sequence of goals is met**, step by step: in the first round the
human aims at the first goal `g` and the next state must lie in `g`; then it aims at the second
goal, and so on. The human's behaviour under the goal in question reads its information state (by
the law `InfoModel.ReadsInfo`); the probability is a sum over the world states that it does not see.
It is 1 for the empty sequence, and 0 for the others at a terminal state.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `CellGoals` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* the sequence of goals and the state

The result is a real. -/
noncomputable def seqProb (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n) :
    List Γ → St → ℝ
  | [], _ => 1
  | g :: gs, s => if M.terminal s then 0 else
      (M.stepLaw πr (M.cond h g) s).expect fun c =>
        if M.target g c then seqProb M πr h gs c else 0

/-- the empty sequence is met surely.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `CellGoals` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is `M.seqProb πr h [] s = 1`. -/
theorem seqProb_nil (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (s : St) : M.seqProb πr h [] s = 1 := by rw [seqProb]

/-- **The (length, probability) of the sequences of goals** that are met from `s` with a
probability other than 0: over all sequences of goals of `h` of length at most the rank of `s`
(longer ones have the probability 0).

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `CellGoals` (implicit)
* `M`: the model
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is a multiset of pairs of a length and a probability. -/
noncomputable def seqGoals (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar) (h : Fin n)
    (s : St) : Multiset (ℕ × ℝ) :=
  (((listsUpTo (M.goals h) (M.rank s)).map fun gs => (gs.length, M.seqProb πr h gs s) :
    List (ℕ × ℝ)) : Multiset (ℕ × ℝ)).filter fun kp => kp.2 ≠ 0

end RoundModel

/-! ### The situations, the compatibility, (C1) and REC -/

/-- **An admissible situation of step G4 with observed states as waypoints**, at unit waits: a
model of the Round domain whose goals are the cells of the information maps, whose menus and
believed behaviour read the information states, and a policy of the robot on its menus that reads
its information state.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`: the model of the Round domain
* `b`, `bR`: the information maps of the humans and of the robot
* `πr`: the robot's policy

The result is a proposition, the conjunction of the fields. -/
structure ObsAdm {n : ℕ} {St Ar Ah Γ O : Type} (M : RoundModel n St Ar Ah Γ ℝ)
    (b : Fin n → St → O) (bR : St → O) (πr : St → FinDist ℝ Ar) : Prop where
  /-- the laws of the Round domain -/
  wf : M.WF
  /-- the goals are the cells of the information maps -/
  cells : M.CellGoals b
  /-- menus and believed behaviour read information states -/
  reads : (InfoModel.ofDur M (fun _ => 1) b bR).ReadsInfo
  /-- the robot's policy is one on its menus -/
  policy : IsPolicy M.robotMenu πr
  /-- the robot's policy reads its information state -/
  policy_reads : (InfoModel.ofDur M (fun _ => 1) b bR).PolicyReads πr

/-- **The compatibility axiom at unit waits**: with full information the count is N2 with `a` and
`ζ` on the domain 𝒟₁ of acyclic graphs (the form that G1 forces, `firstTheoremCountGraphN2`).

* `V`: the count
* `a`, `ζ`: the discount per step and the exponent

The result is that proposition. -/
def AxiomG4Unit (V : InfoCountObject ℝ) (a ζ : ℝ) : Prop :=
  ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St), Adm singletonDagDomain M πr →
    V.val (InfoModel.ofFull M fun _ => 1) πr h s = (n2Count a ζ).val M πr h s

/-- **The count against the goals, observed states as waypoints, as far as the situations realise
it**: some admissible situation has at some state the multiset `m` of the pairs (length,
probability) of the sequences of observations that can be met, and the count `v`.

* `V`: the count
* `m`: the pairs of the sequences
* `v`: the count at the state

The result is that proposition. -/
def ObsGoalsAt (V : InfoCountObject ℝ) (m : Multiset (ℕ × ℝ)) (v : ℝ) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ O : Type) (M : RoundModel n St Ar Ah Γ ℝ) (b : Fin n → St → O)
    (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St),
    ObsAdm M b bR πr ∧ M.seqGoals πr h s = m ∧
      V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s = v

/-- **(C1) with observed states as waypoints**: the count depends only on the multiset of the pairs
(length, probability) of its goals, the sequences of observations.

* `V`: the count

The result is that proposition. -/
def AxiomC1Obs (V : InfoCountObject ℝ) : Prop :=
  ∀ (m : Multiset (ℕ × ℝ)) (v v' : ℝ), ObsGoalsAt V m v → ObsGoalsAt V m v' → v = v'

open Classical in
/-- **The pairs of the world successors, grouped by what the human observes**: for each goal `g` of
`h` that contains a successor, the multiset of the pairs (probability of the step to `c` while `h`
aims at `g`, count at `c`) over the successors `c` in `g`.

* `V`: the count
* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`: as in `InfoModel` (implicit)
* `M`: the model of the Round domain
* `b`, `bR`: the information maps
* `πr`: the robot's policy
* `h`: the human
* `s`: the state

The result is a multiset of multisets of pairs, one member for each observation that can follow. -/
noncomputable def cellPairs (V : InfoCountObject ℝ) {n : ℕ} {St Ar Ah Γ O : Type}
    (M : RoundModel n St Ar Ah Γ ℝ) (b : Fin n → St → O) (bR : St → O) (πr : St → FinDist ℝ Ar)
    (h : Fin n) (s : St) : Multiset (Multiset (ℝ × ℝ)) :=
  ((M.goals h : Multiset Γ).map fun g =>
    ((M.children s).filter fun c => M.target g c = true).val.map fun c =>
      ((M.stepLaw πr (M.cond h g) s).toFinsupp c,
        V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h c)).filter fun p => p ≠ 0

/-- **REC on the grouped pairs, as far as the situations realise it**: some admissible situation
has at some state the grouped pairs `m` of its world successors (`cellPairs`) and the count `v`.

* `V`: the count
* `m`: the grouped pairs
* `v`: the count at the state

The result is that proposition. -/
def ObsRecAt (V : InfoCountObject ℝ) (m : Multiset (Multiset (ℝ × ℝ))) (v : ℝ) : Prop :=
  ∃ (n : ℕ) (St Ar Ah Γ O : Type) (M : RoundModel n St Ar Ah Γ ℝ) (b : Fin n → St → O)
    (bR : St → O) (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St),
    ObsAdm M b bR πr ∧ cellPairs V M b bR πr h s = m ∧
      V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s = v

/-- **Axiom REC with observed states as waypoints**: the count is a function of the pairs of the
world successors, grouped by what the human observes; one function for all situations.

* `V`: the count

The result is that proposition. -/
def AxiomRecObs (V : InfoCountObject ℝ) : Prop :=
  ∀ (m : Multiset (Multiset (ℝ × ℝ))) (v v' : ℝ), ObsRecAt V m v → ObsRecAt V m v' → v = v'

/-- **REC that does not see the observations**: the count is a function of the pairs of the world
successors alone, as REC on 𝒟₁; the groups are joined. It asks more than `AxiomRecObs`
(`axiomRecObs_of_blind`).

* `V`: the count

The result is that proposition. -/
def AxiomRecObsBlind (V : InfoCountObject ℝ) : Prop :=
  ∀ (m m' : Multiset (Multiset (ℝ × ℝ))) (v v' : ℝ), m.join = m'.join → ObsRecAt V m v →
    ObsRecAt V m' v' → v = v'

/-- REC that does not see the observations gives REC on the grouped pairs.

* `V`: the count (implicit)
* `h`: `AxiomRecObsBlind V`

The result is `AxiomRecObs V`. -/
theorem axiomRecObs_of_blind {V : InfoCountObject ℝ} (h : AxiomRecObsBlind V) : AxiomRecObs V :=
  fun m v v' r r' => h m m v v' rfl r r'

/-- (C1) with observed states as waypoints, for two situations: the same goals, the same count.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`, `St'`, `Ar'`, `Ah'`, `Γ'`, `O'`: the number of humans, the
  states, the robot's actions, the humans' actions, the goals of the humans, the information states,
  the states, the robot's actions, the humans' actions, the goals of the humans, what is observed in
  the second model (implicit)
* `n'`: a natural number (implicit)
* `M`: an element of `RoundModel n St Ar Ah Γ ℝ`
* `b`: the information map of each human (implicit)
* `bR`: what the robot observes (implicit)
* `πr`: the robot's policy (implicit)
* `M'`: the second model (implicit)
* `b'`: what each human observes in the second model (implicit)
* `bR'`: what the robot observes in the second model (implicit)
* `πr'`: the robot's policy in the second model (implicit)
* `V`: the count (implicit)
* `hC`: `AxiomC1Obs V`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`, and the same with `'`: the types of the situations (implicit)
* `M`, `b`, `bR`, `πr`, and the same with `'`: the situations (implicit)
* `hA`, `hA'`: they are admissible
* `h`, `h'`, `s`, `s'`: the humans and the states (implicit)
* `e`: the same multiset of goals is reached

The result is that the counts agree. -/
theorem obsC1_eq {V : InfoCountObject ℝ} (hC : AxiomC1Obs V) {n n' : ℕ}
    {St Ar Ah Γ O St' Ar' Ah' Γ' O' : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {b : Fin n → St → O} {bR : St → O} {πr : St → FinDist ℝ Ar}
    {M' : RoundModel n' St' Ar' Ah' Γ' ℝ} {b' : Fin n' → St' → O'} {bR' : St' → O'}
    {πr' : St' → FinDist ℝ Ar'}
    (hA : ObsAdm M b bR πr) (hA' : ObsAdm M' b' bR' πr') {h : Fin n} {s : St} {h' : Fin n'}
    {s' : St'} (e : M.seqGoals πr h s = M'.seqGoals πr' h' s') :
    V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
      V.val (InfoModel.ofDur M' (fun _ => 1) b' bR') πr' h' s' :=
  hC _ _ _ ⟨n, St, Ar, Ah, Γ, O, M, b, bR, πr, h, s, hA, e, rfl⟩
    ⟨n', St', Ar', Ah', Γ', O', M', b', bR', πr', h', s', hA', rfl, rfl⟩

/-- REC with observed states as waypoints, for two situations: the same grouped pairs of the world
successors, the same count.

* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`, `St'`, `Ar'`, `Ah'`, `Γ'`, `O'`: the number of humans, the
  states, the robot's actions, the humans' actions, the goals of the humans, the information states,
  the states, the robot's actions, the humans' actions, the goals of the humans, what is observed in
  the second model (implicit)
* `n'`: a natural number (implicit)
* `M`: an element of `RoundModel n St Ar Ah Γ ℝ`
* `b`: the information map of each human (implicit)
* `bR`: what the robot observes (implicit)
* `πr`: the robot's policy (implicit)
* `M'`: the second model (implicit)
* `b'`: what each human observes in the second model (implicit)
* `bR'`: what the robot observes in the second model (implicit)
* `πr'`: the robot's policy in the second model (implicit)
* `V`: the count (implicit)
* `hR`: `AxiomRecObs V`
* `n`, `St`, `Ar`, `Ah`, `Γ`, `O`, and the same with `'`: the types of the situations (implicit)
* `M`, `b`, `bR`, `πr`, and the same with `'`: the situations (implicit)
* `hA`, `hA'`: they are admissible
* `h`, `h'`, `s`, `s'`: the humans and the states (implicit)
* `e`: the grouped pairs agree

The result is that the counts agree. -/
theorem obsRec_eq {V : InfoCountObject ℝ} (hR : AxiomRecObs V) {n n' : ℕ}
    {St Ar Ah Γ O St' Ar' Ah' Γ' O' : Type} {M : RoundModel n St Ar Ah Γ ℝ}
    {b : Fin n → St → O} {bR : St → O} {πr : St → FinDist ℝ Ar}
    {M' : RoundModel n' St' Ar' Ah' Γ' ℝ} {b' : Fin n' → St' → O'} {bR' : St' → O'}
    {πr' : St' → FinDist ℝ Ar'}
    (hA : ObsAdm M b bR πr) (hA' : ObsAdm M' b' bR' πr') {h : Fin n} {s : St} {h' : Fin n'}
    {s' : St'} (e : cellPairs V M b bR πr h s = cellPairs V M' b' bR' πr' h' s') :
    V.val (InfoModel.ofDur M (fun _ => 1) b bR) πr h s =
      V.val (InfoModel.ofDur M' (fun _ => 1) b' bR') πr' h' s' :=
  hR _ _ _ ⟨n, St, Ar, Ah, Γ, O, M, b, bR, πr, h, s, hA, e, rfl⟩
    ⟨n', St', Ar', Ah', Γ', O', M', b', bR', πr', h', s', hA', rfl, rfl⟩

/-! ### The count of the observed sequences -/

/-- **The count of the sequences of goals**: `Σ (a^k P(g₁ … g_k))^ζ` over the sequences of goals of
the human that can be met from the state. With the cells of the information map as goals it counts
the sequences of observations; with the singletons of the world states, the paths.

* `a`: the discount per step
* `ζ`: the exponent

The result is a count on models with information states; it ignores the waits. -/
noncomputable def seqCount (a ζ : ℝ) : InfoCountObject ℝ where
  val M πr h s := ((M.toRoundModel.seqGoals πr h s).map fun kp => (a ^ kp.1 * kp.2) ^ ζ).sum

/-- the count of the observed sequences meets (C1) with observed states as waypoints: it is a
function of the multiset.

* `a`, `ζ`: the discount per step and the exponent

The result is `AxiomC1Obs (seqCount a ζ)`. -/
theorem seqCount_c1 (a ζ : ℝ) : AxiomC1Obs (seqCount a ζ) := by
  rintro m v v' ⟨n, St, Ar, Ah, Γ, O, M, b, bR, πr, h, s, -, hm, rfl⟩
    ⟨n', St', Ar', Ah', Γ', O', M', b', bR', πr', h', s', -, hm', rfl⟩
  show ((M.seqGoals πr h s).map fun kp => (a ^ kp.1 * kp.2) ^ ζ).sum =
    ((M'.seqGoals πr' h' s').map fun kp => (a ^ kp.1 * kp.2) ^ ζ).sum
  rw [hm, hm']

namespace RoundModel

variable {n : ℕ} {St Ar Ah Γ : Type}

/-- the probability of a sequence of listed goals is at least 0.

* `gs`: the rest of the sequence
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `CellGoals` (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human
* the sequence, the hypothesis that its goals are listed, and the state

The result is `0 ≤ M.seqProb πr h gs s`. -/
theorem seqProb_nonneg {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (h : Fin n) :
    ∀ gs : List Γ, (∀ g ∈ gs, g ∈ M.goals h) → ∀ s, 0 ≤ M.seqProb πr h gs s
  | [], _, _ => zero_le_one
  | g :: gs, hg, s => by
    rw [seqProb]
    split_ifs with hs
    · exact le_rfl
    · have hP := stepLaw_isProb hM hπ (hM.cond_joint h g (hg g List.mem_cons_self))
        (Bool.eq_false_iff.2 hs)
      unfold FinDist.expect
      refine List.sum_nonneg fun x hx => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      refine mul_nonneg (hP.1 p hp) ?_
      show 0 ≤ if M.target g p.1 = true then M.seqProb πr h gs p.1 else 0
      split_ifs
      · exact seqProb_nonneg hM hπ h gs (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) _
      · exact le_rfl

/-- with singleton goals the first step of a sequence that begins with `{c}` has the aim
probability `q_h(s, c)`, and the rest is met from `c`.

* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `CellGoals` (implicit)
* `M`: the model (implicit)
* `hS`: `M.SingletonGoals`
* `πr`: the robot's policy
* `h`: the human
* `g`: the first goal (implicit)
* `hg`: `g` is listed
* `c`: its state (implicit)
* `hc`: `g` is the singleton `{c}`
* `gs`: the rest of the sequence
* `s`: the state (implicit)
* `hs`: `s` is not terminal

The result is `M.seqProb πr h (g :: gs) s = M.aimProb πr h s c * M.seqProb πr h gs c`. -/
theorem seqProb_cons_singleton {M : RoundModel n St Ar Ah Γ ℝ} (hS : M.SingletonGoals)
    (πr : St → FinDist ℝ Ar) (h : Fin n) {g : Γ} (hg : g ∈ M.goals h) {c : St}
    (hc : M.IsSingletonOf g c) (gs : List Γ) {s : St} (hs : M.terminal s = false) :
    M.seqProb πr h (g :: gs) s = M.aimProb πr h s c * M.seqProb πr h gs c := by
  classical
  have hf : (fun y => if M.target g y then M.seqProb πr h gs y else 0) =
      fun y => if y = c then M.seqProb πr h gs c else 0 := by
    funext y
    by_cases hy : y = c
    · subst hy
      rw [ite_eq_left ((hc y).2 rfl), ite_eq_left rfl]
    · rw [ite_eq_right (fun e => hy ((hc y).1 e)), ite_eq_right hy]
  rw [seqProb, ite_eq_right (by rw [hs]; exact Bool.false_ne_true), hf, ← FinDist.expect_toFinsupp,
    Meas.expect_ite_eq, aimProb_eq hS hg hc, smul_eq_mul]

/-- **With singleton goals the sum over the sequences is N2**: for every bound `k` that is at least
the rank of the state, `Σ (a^|gs| P(gs))^ζ` over the sequences of at most `k` goals is
`n2Count a ζ`.

* `k`: a natural number
* `s`: the state
* `n`, `St`, `Ar`, `Ah`, `Γ`: as in `CellGoals` (implicit)
* `M`: the model (implicit)
* `hM`: `M.WF`
* `hS`: `M.SingletonGoals`
* `πr`: the robot's policy (implicit)
* `hπ`: it is a policy on the robot's menus
* `h`: the human
* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 ≤ a`
* `hζ`: `ζ ≠ 0`
* the bound, the state and the hypothesis `M.rank s ≤ k`

The result is that equation. -/
theorem sum_seqProb_eq_n2Count {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF)
    (hS : M.SingletonGoals) {πr : St → FinDist ℝ Ar} (hπ : IsPolicy M.robotMenu πr) (h : Fin n)
    {a ζ : ℝ} (ha : 0 ≤ a) (hζ : ζ ≠ 0) : ∀ (k : ℕ) (s : St), M.rank s ≤ k →
      ((listsUpTo (M.goals h) k).map fun gs => (a ^ gs.length * M.seqProb πr h gs s) ^ ζ).sum =
        (n2Count a ζ).val M πr h s
  | 0, s, hs => by
    rw [n2Count_eq_sum a ζ hM.form, children_eq_empty_of_rank hM.form (Nat.le_zero.1 hs)]
    simp [listsUpTo, seqProb]
  | k + 1, s, hs => by
    classical
    have ih := sum_seqProb_eq_n2Count hM hS hπ h ha hζ k
    -- the term of one goal
    have hterm : ∀ g ∈ M.goals h, ∀ c, M.IsSingletonOf g c →
        ((listsUpTo (M.goals h) k).map fun gs =>
          (a ^ (gs.length + 1) * M.seqProb πr h (g :: gs) s) ^ ζ).sum =
        if M.IsChild s c then (a * M.aimProb πr h s c) ^ ζ * (n2Count a ζ).val M πr h c
          else 0 := by
      intro g hg c hc
      by_cases hterminal : M.terminal s = true
      · rw [ite_eq_right fun hch => by rw [hch.1] at hterminal; exact Bool.false_ne_true hterminal]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨gs, -, rfl⟩ := List.mem_map.1 hx
        rw [seqProb, ite_eq_left hterminal, mul_zero, Real.zero_rpow hζ]
      · have hs' : M.terminal s = false := Bool.eq_false_iff.2 hterminal
        have hP := stepLaw_isProb hM hπ (hM.cond_joint h g hg) hs'
        have hq : M.aimProb πr h s c = (M.stepLaw πr (M.cond h g) s).toFinsupp c :=
          aimProb_eq hS hg hc
        have hq0 : 0 ≤ M.aimProb πr h s c := by rw [hq]; exact hP.1.toFinsupp c
        have hsplit : ((listsUpTo (M.goals h) k).map fun gs =>
            (a ^ (gs.length + 1) * M.seqProb πr h (g :: gs) s) ^ ζ).sum =
            (a * M.aimProb πr h s c) ^ ζ * ((listsUpTo (M.goals h) k).map fun gs =>
              (a ^ gs.length * M.seqProb πr h gs c) ^ ζ).sum := by
          rw [← List.sum_map_mul_left]
          refine congrArg List.sum (List.map_congr_left fun gs hgs => ?_)
          have h0 := seqProb_nonneg hM hπ h gs (mem_listsUpTo.1 hgs).2 c
          rw [seqProb_cons_singleton hS πr h hg hc gs hs',
            ← Real.mul_rpow (mul_nonneg ha hq0) (mul_nonneg (pow_nonneg ha _) h0)]
          congr 1
          ring
        rw [hsplit]
        by_cases hch : M.IsChild s c
        · have := rank_lt_of_isChild hM.form hch
          rw [ite_eq_left hch, ih c (by omega)]
        · have hz : M.aimProb πr h s c = 0 := by
            rw [hq, FinDist.toFinsupp_apply]
            exact FinDist.weight_eq_zero_of_not_charges _ _ fun hcc =>
              hch (isChild_of_stepLaw hπ (hM.cond_joint h g hg) hs' hcc)
          rw [ite_eq_right hch, hz, mul_zero, Real.zero_rpow hζ, zero_mul]
    -- the sum over the goals is the sum over the successors
    have hflat : ∀ L : List Γ, ((L.flatMap fun g => (listsUpTo (M.goals h) k).map (g :: ·)).map
        fun gs => (a ^ gs.length * M.seqProb πr h gs s) ^ ζ).sum =
        (L.map fun g => ((listsUpTo (M.goals h) k).map fun gs =>
          (a ^ (gs.length + 1) * M.seqProb πr h (g :: gs) s) ^ ζ).sum).sum := by
      intro L
      induction L with
      | nil => rfl
      | cons g L ihL =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ihL, List.map_cons, List.sum_cons,
          List.map_map]
        rfl
    show (([] :: (M.goals h).flatMap fun g => (listsUpTo (M.goals h) k).map (g :: ·)).map
      fun gs => (a ^ gs.length * M.seqProb πr h gs s) ^ ζ).sum = _
    rw [List.map_cons, List.sum_cons, hflat, n2Count_eq_sum a ζ hM.form]
    congr 1
    · simp [seqProb]
    · rw [← List.sum_toFinset _ (hM.goals_nodup h)]
      have hlab : ∀ c, ∃ g, g ∈ M.goals h ∧ M.IsSingletonOf g c := fun c => ((hS h).2 c).exists
      choose lab hlab1 hlab2 using hlab
      refine (Finset.sum_of_injOn lab ?_ ?_ ?_ ?_).symm
      · intro c _ c' _ e
        have := (hlab2 c c).2 rfl
        rw [show lab c = lab c' from e] at this
        exact (hlab2 c' c).1 this
      · exact fun c _ => Finset.mem_coe.2 (List.mem_toFinset.2 (hlab1 c))
      · intro g hg hno
        have hg' := List.mem_toFinset.1 hg
        obtain ⟨c, hc⟩ := (hS h).1 g hg'
        rw [hterm g hg' c hc, ite_eq_right]
        intro hch
        exact hno ⟨c, Finset.mem_coe.2 (mem_children.2 hch),
          ((hS h).2 c).unique ⟨hlab1 c, hlab2 c⟩ ⟨hg', hc⟩⟩
      · intro c hc
        rw [hterm _ (hlab1 c) c (hlab2 c), ite_eq_left (mem_children.1 hc)]

end RoundModel

/-- **The count of the observed sequences meets the compatibility**: with full information, on the
domain 𝒟₁, it is N2 with the same `a` and `ζ`, for `a ≥ 0` and `ζ ≠ 0`. So the two readings of the
waypoints agree where the human observes the world state.

* `a`, `ζ`: the discount per step and the exponent (implicit)
* `ha`: `0 ≤ a`
* `hζ`: `ζ ≠ 0`

The result is `AxiomG4Unit (seqCount a ζ) a ζ`. -/
theorem seqCount_full {a ζ : ℝ} (ha : 0 ≤ a) (hζ : ζ ≠ 0) : AxiomG4Unit (seqCount a ζ) a ζ := by
  intro n St Ar Ah Γ M πr h s hA
  show ((M.seqGoals πr h s).map fun kp => (a ^ kp.1 * kp.2) ^ ζ).sum = _
  rw [RoundModel.seqGoals, sum_filter_depthProbs hζ, Multiset.map_coe, Multiset.sum_coe,
    List.map_map]
  exact RoundModel.sum_seqProb_eq_n2Count hA.1.1 hA.1.2.1 hA.2 h ha hζ (M.rank s) s le_rfl

end SafeAgents
