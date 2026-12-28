import SafeAgents.Rules.HierDegree
import Trial.Rules.HierAccount

/-!
# A robot whose responsibility for a harm never exceeds an allowance

Another way to keep an account (`Trial/Rules/HierMemory.lean`) is a hard limit: the robot never
takes an action that costs more than what is left of its allowance, and it pays for the action that
it takes. If in every situation some action costs nothing, such a behaviour exists, whatever else
guides it (`exists_covered`), for example a soft choice among the actions that are left.

* **`Covered.play_le_worst`**: let the costs be the contributions to harm by what the robot can
  still promise (reading 3). Then **whatever people do, and for any number of choices**, the chance
  of harm is at most the least one that the robot could promise at the start, plus the allowance.
  `Thrifty.play_le_worst`: so it is for the soft accounts of `Trial/Rules/HierAccount.lean`.
* **`Covered.degree_le`**: here more is true. **In every single play that can happen, the degree of
  responsibility of the robot for the harm is at most its allowance.** This holds in each of the
  variants 1 to 4 of the library `Responsibility`, if the costs are the contributions that belong to
  this variant.

With soft limits this is not so. Every action keeps a chance there, also one that contributes more
than the allowance; it is only unlikely.
-/

namespace SafeAgents

open Hierarchy Constrained Finset Responsibility

open HierProposal (meanAct)

variable {H A Ar C ι J : Type} {St : ι → Type}

namespace OpenHier

variable (N : OpenHier H A Ar ι St)

/-! ### Accounts that pay for the actions that are taken -/

/-- **The robot never takes an action that costs more than what is left**, in none of its accounts.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models
* `y`: what an action costs, for each account
* `q`: the behaviour, for each content of the accounts

The result is a condition on the behaviour. -/
def Covered (y : J → Sit ι St → Ar → ℝ) (q : (J → ℝ) → Sit ι St → Ar → ℝ) : Prop :=
  ∀ m s, (∀ j, 0 ≤ m j) → N.Moves s → q m s ∈ lawsOn (N.base.menuAt s).toList ∧
    ∀ a ∈ N.base.menuAt s, q m s a ≠ 0 → ∀ j, y j s a ≤ m j

variable {N} {y : J → Sit ι St → Ar → ℝ} {q : (J → ℝ) → Sit ι St → Ar → ℝ}

/-- **Then every account is kept**, whatever else guides the behaviour.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `y`: what an action costs, for each account (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `h`: the robot never takes an action that costs more than what is left
* `j`: one of the limits

The result is that the account of each limit is kept. -/
theorem Covered.keeps (h : N.Covered y q) (j : J) :
    N.KeepsAccount (fun m s a j => m j - y j s a) q (fun m => ∀ j, 0 ≤ m j) (fun _ => y j)
      fun m => m j where
  laws m s hm hs := (h m s hm hs).1
  stays m s hm hs a ha ha' i := sub_nonneg.2 ((h m s hm hs).2 a ha ha' i)
  nonneg _ hm := hm j
  pays m s hm hs := by
    refine le_of_eq ((congrArg _ (funext fun a => ?_)).trans
      (meanAct_const (h m s hm hs).1 (m j)))
    ring

open Classical in
/-- **Such a behaviour exists**, for example a soft choice among the actions that all accounts can
pay, if in every situation some action costs nothing.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`: the hierarchy of models (implicit)
* `y`: what an action costs, for each account (implicit)
* `hy`: in every situation some action costs nothing
* `σ`: the scores, for each content of the accounts, the situation and the action

The result is the existence of such a behaviour. -/
theorem exists_covered (hy : ∀ s, N.Moves s → ∃ a ∈ N.base.menuAt s, ∀ j, y j s a ≤ 0)
    (σ : (J → ℝ) → Sit ι St → Ar → ℝ) :
    ∃ q, N.Covered y q ∧ ∀ m s, (∀ j, 0 ≤ m j) → N.Moves s → ∀ a ∈ N.base.menuAt s,
      (∀ j, y j s a ≤ m j) → q m s a = Real.exp (σ m s a) /
        ∑ c ∈ (N.base.menuAt s).filter (fun c => ∀ j, y j s c ≤ m j), Real.exp (σ m s c) := by
  refine ⟨fun m s a => (boltz ((N.base.menuAt s).filter fun c => ∀ j, y j s c ≤ m j).toList
    (σ m s)).toFinsupp a, fun m s hm hs => ⟨?_, fun a _ h => ?_⟩, fun m s _ _ a ha h => ?_⟩
  · obtain ⟨a, ha, h0⟩ := hy s hs
    have h1 := boltz_mem (l := ((N.base.menuAt s).filter fun c => ∀ j, y j s c ≤ m j).toList)
      (fun h => absurd (Finset.toList_eq_nil.1 h) (Finset.nonempty_iff_ne_empty.1
        ⟨a, Finset.mem_filter.2 ⟨ha, fun j => (h0 j).trans (hm j)⟩⟩)) (Finset.nodup_toList _)
          (σ m s)
    have h2 : ∀ a, a ∉ (N.base.menuAt s).filter (fun c => ∀ j, y j s c ≤ m j) →
        (boltz ((N.base.menuAt s).filter fun c => ∀ j, y j s c ≤ m j).toList
          (σ m s)).toFinsupp a = 0 :=
      fun a h => boltz_apply_out _ fun h' => h (Finset.mem_toList.1 h')
    refine ⟨h1.1, fun a h => h2 a fun h' =>
      h (Finset.mem_toList.2 (Finset.mem_filter.1 h').1), ?_⟩
    have h3 := h1.2.2
    rw [Finset.sum_map_toList] at h3 ⊢
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun a _ h => h2 a h).symm.trans h3
  · by_contra h'
    exact h (boltz_apply_out _ fun h2 => h' (Finset.mem_filter.1 (Finset.mem_toList.1 h2)).2)
  · exact (boltz_apply (Finset.nodup_toList _) _
      (Finset.mem_toList.2 (Finset.mem_filter.2 ⟨ha, h⟩))).trans
        (congrArg _ (Finset.sum_map_toList _ _))

/-! ### The chance of harm, whatever people do -/

variable {R : Reactions ι St Ar C} {ν : HierPeople ι St Ar C} {e : Sit ι St → ℝ}

/-- **Whatever people do, and for any number of choices, the chance of harm is at most the least one
that can be promised plus the allowance**, if one of the accounts is for the harm that the worst
people could bring about.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `C`: what people can do in one move (implicit)
* `N`: the hierarchy of models (implicit)
* `y`: what an action costs, for each account (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `ν`, `hν`: what people really do: anything that they may do, and it may depend on all that has
  happened
* `e`: the number that is read at the end of the play, for example 1 for a harm and 0 else
  (implicit)
* `h`: the robot never takes an action that costs more than what is left
* `j`, `hj`: one of the accounts pays for the contributions to harm by what the robot can still
  promise
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the laws of what people may do are probabilities, and lead on
* `m`, `hm`: what is in each account at the start, at least 0
* `s`: the situation

The result is a bound that does not contain the number of choices. -/
theorem Covered.play_le_worst (h : N.Covered y q) {j : J} (hj : y j = N.worstRise R e)
    (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν) {m : J → ℝ}
    (hm : ∀ j, 0 ≤ m j) (s : Sit ι St) :
    N.playPast R ν (fun past => q (memory (fun m s a j => m j - y j s a) m past)) e s [] ≤
      N.worst R e s + m j :=
  (h.keeps j).play_le hN hS hR hν (f := fun s _ => N.worst R e s)
    (fun _ _ _ hs he => (worst_edge hs he).ge) (fun _ _ _ _ hμ => (worst_hand hN hμ).ge)
    (fun s _ _ _ a _ c hc => by
      have h1 : R.after (N.worst R e) s a c ≤ R.afterWorst (N.worst R e) s a := le_lmax _ hc
      rw [hj]
      show _ ≤ N.worst R e s + (R.afterWorst (N.worst R e) s a - N.worst R e s)
      linarith) m s [] hm

/-- The same for a robot that chooses softly and pays what its choices take on average, if one of
its accounts is for the harm that the worst people could bring about.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `C`: what people can do in one move (implicit)
* `N`: the hierarchy of models (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `ν`, `hν`: what people really do: anything that they may do, and it may depend on all that has
  happened
* `e`: the number that is read at the end of the play, for example 1 for a harm and 0 else
  (implicit)
* `[Fintype J]`: finitely many limits
* `w`: what speaks for an action apart from the limits; it may depend on the accounts (implicit)
* `y`: what an action costs, for each limit, the accounts and the situation (implicit)
* `K`: the constant from which the strength of each limit is made (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `h`: the robot chooses softly, with the strengths `K j` divided by what is left
* `U`: what another action can be worth more (implicit)
* `n`: a bound on the number of actions (implicit)
* `C'`, `hC`: a budget of one choice for `U` and `n`
* `hK`: each constant is greater than `C'`
* `hw`: in every situation some action takes nothing from any account
* `j`, `hj`: one of the accounts pays for the contributions to harm by what the robot can still
  promise
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the laws of what people may do are probabilities, and lead on
* `m`, `hm`: what is in each account, a positive number
* `s`: the situation

The result is a bound that does not contain the number of choices. -/
theorem Thrifty.play_le_worst [Fintype J] {w : (J → ℝ) → Sit ι St → Ar → ℝ}
    {y : J → (J → ℝ) → Sit ι St → Ar → ℝ} {K : J → ℝ} {q : (J → ℝ) → Sit ι St → Ar → ℝ}
    (h : N.Thrifty w y K q) {U : ℝ} {n : ℕ} {C' : ℝ} (hC : IsBudget U n C') (hK : ∀ j, C' < K j)
    (hw : N.HasWay w y U n) {j : J} (hj : ∀ m s a, y j m s a = N.worstRise R e s a) (hN : N.Ok)
    (hS : N.Sound) (hR : R.Ok N) (hν : R.Within N ν) {m : J → ℝ} (hm : ∀ j, 0 < m j)
    (s : Sit ι St) :
    N.playPast R ν (fun past => q (memory (N.pay y q) m past)) e s [] ≤ N.worst R e s + m j :=
  (h.keeps hC hK hw j).play_le hN hS hR hν (f := fun s _ => N.worst R e s)
    (fun _ _ _ hs he => (worst_edge hs he).ge) (fun _ _ _ _ hμ => (worst_hand hN hμ).ge)
    (fun s m _ _ a _ c hc => by
      have h1 : R.after (N.worst R e) s a c ≤ R.afterWorst (N.worst R e) s a := le_lmax _ hc
      rw [hj]
      show _ ≤ N.worst R e s + (R.afterWorst (N.worst R e) s a - N.worst R e s)
      linarith) m s [] hm

/-! ### The degree of responsibility in a single play -/

/-- **The robot can have made these choices**, one after the other, if at the start `m j` was in the
account `j`.

* `Ar`, `ι`, `J`, `St`: the robot's actions, the names of the models, the names of the limits, the
  states of each model (implicit)
* `y`: what an action costs, for each account
* `q`: the behaviour, for each content of the accounts

The result is a condition on the list of choices. -/
def CanChoose (y : J → Sit ι St → Ar → ℝ) (q : (J → ℝ) → Sit ι St → Ar → ℝ) :
    (J → ℝ) → List (Sit ι St × Ar) → Prop
  | _, [] => True
  | m, c :: l => q m c.1 c.2 ≠ 0 ∧ CanChoose y q (fun j => m j - y j c.1 c.2) l

/-- The costs of such choices add up to at most the allowance, in each account.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `N`, `y`, `q`, `h`, `j`: as in `keeps`
* `l`: the choices, situations and actions, in the order of the play
* `m`: what is in each account at the start, at least 0

The result is a bound on the sum of the costs. -/
theorem Covered.sum_le (h : N.Covered y q) (j : J) : ∀ (l : List (Sit ι St × Ar)) (m : J → ℝ),
    (∀ j, 0 ≤ m j) → (∀ c ∈ l, N.Moves c.1 ∧ c.2 ∈ N.base.menuAt c.1) → CanChoose y q m l →
      (l.map fun c => y j c.1 c.2).sum ≤ m j
  | [], _, hm, _, _ => hm j
  | c :: l, m, hm, hl, hc => by
    have h1 := hl c (List.mem_cons_self)
    have h2 := (h m c.1 hm h1.1).2 c.2 h1.2 hc.1
    have h3 := h.sum_le j l _ (fun i => sub_nonneg.2 (h2 i))
      (fun c' h' => hl c' (List.mem_cons_of_mem _ h')) hc.2
    rw [List.map_cons, List.sum_cons]
    linarith

variable [DecidableEq (Sit ι St)] {I : Type} [DecidableEq I] {F : Finset (Sit ι St)}
  {harmful : Sit ι St → Bool}
  {ag : OwnerMap ((N.rounds R F harmful).peopleSig fun x => N.roundMay R.may x.1) I}
  {G : Responsibility.Group I} {IM : InfoModel I
    ((N.rounds R F harmful).peopleSig fun x => N.roundMay R.may x.1) {s // s ∈ F} ℝ}

/-- **In every play that is possible the degree of responsibility of the robot for the harm is at
most its allowance**, in each of the variants 1 to 4, if one of the accounts pays for the
contributions of that variant.

* `H`, `A`, `Ar`, `ι`, `J`, `St`: the players, their actions, the robot's actions, the names of the
  models, the names of the limits, the states of each model (implicit)
* `C`: what people can do in one move (implicit)
* `N`: the hierarchy of models (implicit)
* `y`: what an action costs, for each account (implicit)
* `q`: the behaviour, for each content of the accounts (implicit)
* `R`: what people may do in each situation, and the law of the move for each of it (implicit)
* `[DecidableEq (Sit ι St)]`: equality of situations is decided
* `I`: the players of the tree of a play (implicit)
* `[DecidableEq I]`: equality of the players of the tree is decided
* `F`, `hF`: a finite set of situations that a play does not leave
* `harmful`: the harmful situations at the end of a play (implicit)
* `ag`, `G`, `hG`, `hP`: the group owns the decisions of the robot and none of the people; for
  example the robot alone
* `IM`, `hIM`: an information model that keeps the labels apart
* `h`: the robot never takes an action that costs more than what is left
* `hN`: the hierarchy is well formed: every step leads to a lower rank
* `hS`: the signs of the metric, and all chances are probabilities
* `hR`: the laws of what people may do are probabilities, and lead on
* `n`, `x`, `hn`: the start, and a bound of its rank
* `p`: a node of the tree, for example an end of the play
* `m`, `hm`: what is in each account at the start, at least 0
* `hc`: the robot can have made the choices on the way to this node
* `j`: one of the limits

The result has four parts, one for each variant. -/
theorem Covered.degree_le (h : N.Covered y q) (hN : N.Ok) (hS : N.Sound) (hR : R.Ok N)
    (hF : N.Closed R F) (hG : ∀ x, ag (.inl x) ∈ G) (hP : ∀ x, ag (.inr x) ∉ G)
    (hIM : KeepsLabels IM) {n : ℕ} {x : {s // s ∈ F}} (hn : N.base.rank x.1 ≤ n)
    (p : Path (N.playTree R F harmful n x)) {m : J → ℝ} (hm : ∀ j, 0 ≤ m j)
    (hc : CanChoose y q m (N.choicesTo R F harmful p)) (j : J) :
    (y j = N.helpRise R (atHarm harmful) →
      Rb_lbods ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p ≤ m j) ∧
    (y j = N.worstRise R (atHarm harmful) →
      Rb_quwods IM ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p ≤ m j) ∧
    (y j = N.riskRise R (atHarm harmful) →
      Rb_odquws IM ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p ≤ m j) ∧
    (y j = N.excessRise R (atHarm harmful) →
      Rb_odquwns IM ag G (N.rounds R F harmful).harmEvent (N.playTree R F harmful n x) p ≤
        m j) := by
  have h1 := h.sum_le j _ m hm (fun c hc => choices_ok (c := c) hN hS hR hF hn p hc) hc
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h1
  · rwa [helped_degree hN hS hR hF hG hP hn p]
  · rwa [worst_degree hN hS hR hF hG hP hIM hn p]
  · rwa [risk_degree hN hS hR hF hG hP hIM hn p]
  · rwa [negligence_degree hN hS hR hF hG hP hIM hn p]

end OpenHier

end SafeAgents
