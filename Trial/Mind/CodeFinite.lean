import Trial.Mind.Code
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Sym.Card

/-!
# Trial: finitely many reachable beliefs, memories and codes (plan task 5.4)

A form is finite in depth (the rank law) and in branching (weighted lists), so a mind that is
written by perception is in finitely many states of memory, whatever the updating rule.

* `reachable_finite`: finitely many states are reachable, in every form with the rank law; so also
  in `EventGameForm.augment`, `withMind` and `withCode`.
* `withMind_reach_iff`: the memory held after a history is the fold of the update over the readings
  of the history.  Hence `reachableMems_eq_image`: the reachable memories are the image of the
  reading histories `readingHistories`.
* `reachableMems_finite`, `reachableMems_ncard_le`: they are finitely many, at most as many as the
  reading histories, a number that depends neither on the update nor on the memories.
* `reachable_beliefs`: the case of an updating rule for beliefs (`UpdateRule`), for every rule.
* `reachable_codes`: the case of a learning update (`withCode`); the memory beside the code does
  not matter.
* `readingHistories_ncard_le`: with `k` readings and the rank `n` at the start there are at most
  `1 + k + … + kⁿ` reading histories.  `reachable_counts_ncard_le`: under the learning of counts
  at most `(n + k).choose k` codes are reachable, the multisets of at most `n` readings.
-/

namespace SafeAgents
namespace Mind

open EventGameForm

variable {S : GameSig} {X K D Ω Mem C : Type}

/-! ### Finitely many states -/

/-- **finitely many states are reachable** in a form with the rank law.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form (its states may be infinitely many, for example with a belief as a component)
* `hG`: `G` satisfies the rank law
* `x₀`: the start state

The result is that the set of the states reached from `x₀` by moves is finite. -/
theorem reachable_finite [Zero K] {G : EventGameForm S X K D} (hG : G.RankLaw) (x₀ : X) :
    {y | Relation.ReflTransGen G.Succ x₀ y}.Finite := by
  classical
  exact (List.finite_toSet (G.reachableStates x₀)).subset fun y hy =>
    (mem_reachableStates hG x₀ y).2 hy

/-- every reachable state is the end of a history.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `x₀`: the start state
* `y`: the state
* `hy`: `y` is reached from `x₀` by moves

The result is a history from `x₀` with the end state `y`. -/
theorem exists_history_of_reach [Zero K] {G : EventGameForm S X K D} {x₀ y : X}
    (hy : Relation.ReflTransGen G.Succ x₀ y) :
    ∃ h, G.IsHistory x₀ h ∧ EventGameForm.endState x₀ h = y := by
  induction hy with
  | refl => exact ⟨[], trivial, rfl⟩
  | tail _ hs ih =>
    obtain ⟨h, hh, he⟩ := ih
    obtain ⟨m, hm, hsrc, rfl⟩ := hs
    exact ⟨h ++ [m], Aspiration.isHistory_append_singleton G h x₀ m hh (by rw [hsrc, he]) hm,
      Aspiration.endState_append_singleton x₀ h m⟩

/-! ### The memory after a history -/

/-- **what a mind holds after a history** is the fold of the update over the readings: a state with
its memory is reachable iff some history of the form ends there and gives this memory.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`, `Mem`: the readings and the memories
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory by a reading (any)
* `z`: the state with its memory
* `x₀`, `μ₀`: the start state and the start memory

The result is: `z` is reached from `(x₀, μ₀)` in `withMind G see upd` iff there is a history `h` of
`G` from `x₀` that ends at `z.1` with `(view see h).foldl upd μ₀ = z.2`. -/
theorem withMind_reach_iff [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (z : X × Mem) (x₀ : X) (μ₀ : Mem) :
    Relation.ReflTransGen (withMind G see upd).Succ (x₀, μ₀) z ↔
      ∃ h, G.IsHistory x₀ h ∧ EventGameForm.endState x₀ h = z.1 ∧
        (view see h).foldl upd μ₀ = z.2 := by
  constructor
  · intro hz
    induction hz with
    | refl => exact ⟨[], trivial, rfl, rfl⟩
    | tail _ hs ih =>
      obtain ⟨h, hh, he, hμ⟩ := ih
      obtain ⟨m, hm, rfl, rfl⟩ := hs
      obtain ⟨hmv, hy, hd⟩ := (G.augment_isMove _ _ m).1 hm
      refine ⟨h ++ [m.forget],
        Aspiration.isHistory_append_singleton G h x₀ m.forget hh he.symm hmv,
        Aspiration.endState_append_singleton x₀ h m.forget, ?_⟩
      rw [view, List.map_append, List.foldl_append, ← view, hμ, hd, hy]
      rfl
  · rintro ⟨h, hh, he, hμ⟩
    induction h generalizing x₀ μ₀ with
    | nil =>
      obtain ⟨x, μ⟩ := z
      obtain rfl : x₀ = x := he
      obtain rfl : μ₀ = μ := hμ
      exact Relation.ReflTransGen.refl
    | cons m t ih =>
      obtain ⟨rfl, hm, ht⟩ := hh
      refine Relation.ReflTransGen.head (b := (m.dst, upd μ₀ (see.ofMove m)))
        ⟨⟨(m.src, μ₀), m.e, (m.y, μ₀), m.a, (m.dst, upd μ₀ (see.ofMove m))⟩,
          (G.augment_isMove _ _ _).2 ⟨hm, rfl, rfl⟩, rfl, rfl⟩ (ih _ _ ht ?_ hμ)
      rw [← he, EventGameForm.endState_cons]

/-- **the reading histories**: the lists of readings that the histories of a form show.

They are what a mind can have perceived; every memory written by perception is a function of them.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `see`: the sensor
* `x₀`: the start state

The result is the set of the views `view see h` of the histories `h` of `G` from `x₀`. -/
def readingHistories [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω) (x₀ : X) :
    Set (List Ω) :=
  {o | ∃ h, G.IsHistory x₀ h ∧ view see h = o}

/-- the reading histories are finitely many.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `hG`: `G` satisfies the rank law
* `see`: the sensor
* `x₀`: the start state

The result is `(readingHistories G see x₀).Finite`. -/
theorem readingHistories_finite [Zero K] {G : EventGameForm S X K D} (hG : G.RankLaw)
    (see : Sensor S X Ω) (x₀ : X) : (readingHistories G see x₀).Finite := by
  classical
  refine ((List.finite_toSet (G.histories (G.rank x₀) x₀)).image (view see)).subset ?_
  rintro o ⟨h, hh, rfl⟩
  exact ⟨h, (G.mem_histories _ x₀ h).2 ⟨hh, G.isHistory_length_le hG h x₀ hh⟩, rfl⟩

/-- **the reachable memories**: what a mind can hold, from the start memory, in a form in which
its memory is written by perception.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`, `Mem`: the readings and the memories
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory by a reading
* `x₀`, `μ₀`: the start state and the start memory

The result is the set of the memories `μ` with a state `(y, μ)` reached from `(x₀, μ₀)` in
`withMind G see upd`. -/
def reachableMems [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (x₀ : X) (μ₀ : Mem) : Set Mem :=
  {μ | ∃ y, Relation.ReflTransGen (withMind G see upd).Succ (x₀, μ₀) (y, μ)}

/-- **the reachable memories are the image of the reading histories** under the fold of the update.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`, `Mem`: the readings and the memories
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `see`: the sensor
* `upd`: the update of the memory (any)
* `x₀`, `μ₀`: the start state and the start memory

The result is `reachableMems G see upd x₀ μ₀ = (fun o => o.foldl upd μ₀) '' readingHistories …`. -/
theorem reachableMems_eq_image [Zero K] (G : EventGameForm S X K D) (see : Sensor S X Ω)
    (upd : Mem → Ω → Mem) (x₀ : X) (μ₀ : Mem) :
    reachableMems G see upd x₀ μ₀ = (fun o => o.foldl upd μ₀) '' readingHistories G see x₀ := by
  ext μ
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨h, hh, -, hμ⟩ := (withMind_reach_iff G see upd (y, μ) x₀ μ₀).1 hy
    exact ⟨_, ⟨h, hh, rfl⟩, hμ⟩
  · rintro ⟨_, ⟨h, hh, rfl⟩, hμ⟩
    exact ⟨_, (withMind_reach_iff G see upd (EventGameForm.endState x₀ h, μ) x₀ μ₀).2
      ⟨h, hh, rfl, hμ⟩⟩

/-- **finitely many memories are reachable, for every update**.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`, `Mem`: the readings and the memories (the memories may be infinitely many)
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `hG`: `G` satisfies the rank law
* `see`: the sensor
* `upd`: the update of the memory (any)
* `x₀`, `μ₀`: the start state and the start memory

The result is `(reachableMems G see upd x₀ μ₀).Finite`. -/
theorem reachableMems_finite [Zero K] {G : EventGameForm S X K D} (hG : G.RankLaw)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (x₀ : X) (μ₀ : Mem) :
    (reachableMems G see upd x₀ μ₀).Finite := by
  rw [reachableMems_eq_image]
  exact (readingHistories_finite hG see x₀).image _

/-- **a bound that is the same for all updates**: the reachable memories are at most as many as
the reading histories.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`, `Mem`: the readings and the memories
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `hG`: `G` satisfies the rank law
* `see`: the sensor
* `upd`: the update of the memory (any)
* `x₀`, `μ₀`: the start state and the start memory

The result is the inequality of the two numbers of elements (`Set.ncard`). -/
theorem reachableMems_ncard_le [Zero K] {G : EventGameForm S X K D} (hG : G.RankLaw)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (x₀ : X) (μ₀ : Mem) :
    (reachableMems G see upd x₀ μ₀).ncard ≤ (readingHistories G see x₀).ncard := by
  rw [reachableMems_eq_image]
  exact Set.ncard_image_le (readingHistories_finite hG see x₀)

/-! ### Beliefs and codes -/

/-- **the reachable beliefs are finitely many, for every updating rule**, and at most as many as
the reading histories.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`: the readings
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `hG`: `G` satisfies the rank law
* `σ`: the state policy that the rule reads
* `see`: the sensor
* `U`: the updating rule (any: `bayes`, `noUpdate`, `partialBayes`, …)
* `x₀`, `b₀`: the start state and the start belief

The result is the finiteness of the set of the beliefs held at the states reached from `(x₀, b₀)`
in `withMind G see (U G σ see)`, with the bound. -/
theorem reachable_beliefs [Zero K] {G : EventGameForm S X K D} (hG : G.RankLaw)
    (σ : StatePolicy S X K) (see : Sensor S X Ω) (U : UpdateRule S X K D Ω) (x₀ : X)
    (b₀ : FinDist K X) :
    (reachableMems G see (U G σ see) x₀ b₀).Finite ∧
      (reachableMems G see (U G σ see) x₀ b₀).ncard ≤ (readingHistories G see x₀).ncard :=
  ⟨reachableMems_finite hG see _ x₀ b₀, reachableMems_ncard_le hG see _ x₀ b₀⟩

/-- the fold of a pair of updates is the pair of the folds.

* `Ω`, `Mem`, `C`: the readings, the memories and the codes
* `upd`: the update of the memory
* `learn`: the update of the code
* `o`: the readings
* `μ`, `c`: the memory and the code at the start

The result is the pair of the two folds over `o`. -/
theorem foldl_pair (upd : Mem → Ω → Mem) (learn : C → Ω → C) (o : List Ω) (μ : Mem) (c : C) :
    o.foldl (fun (μc : Mem × C) ω => (upd μc.1 ω, learn μc.2 ω)) (μ, c)
      = (o.foldl upd μ, o.foldl learn c) := by
  induction o generalizing μ c with
  | nil => rfl
  | cons ω o ih => exact ih _ _

/-- **the reachable codes are finitely many, for every learning update**: they are the codes that a
mind with the code alone would hold, at most as many as the reading histories.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`, `Mem`, `C`: the readings, the memories and the codes
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `hG`: `G` satisfies the rank law
* `see`: the sensor
* `upd`: the update of the memory beside the code (any)
* `L`: the learning update (any)
* `x₀`, `μ₀`, `c₀`: the start state, the start memory and the start code

The result has three parts: the set of the codes held at the states reached from `(x₀, (μ₀, c₀))`
in `withCode G see upd L` is `reachableMems G see L.learn x₀ c₀`; it is finite; and it has at most
as many elements as there are reading histories. -/
theorem reachable_codes [Zero K] {G : EventGameForm S X K D} (hG : G.RankLaw)
    (see : Sensor S X Ω) (upd : Mem → Ω → Mem) (L : Learner Ω C) (x₀ : X) (μ₀ : Mem) (c₀ : C) :
    {c | ∃ z, Relation.ReflTransGen (withCode G see upd L).Succ (x₀, (μ₀, c₀)) z ∧ z.2.2 = c}
        = reachableMems G see L.learn x₀ c₀ ∧
      (reachableMems G see L.learn x₀ c₀).Finite ∧
      (reachableMems G see L.learn x₀ c₀).ncard ≤ (readingHistories G see x₀).ncard := by
  refine ⟨?_, reachableMems_finite hG see _ x₀ c₀, reachableMems_ncard_le hG see _ x₀ c₀⟩
  rw [reachableMems_eq_image]
  ext c
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h, hh, -, hμ⟩ := (withMind_reach_iff G see _ z x₀ (μ₀, c₀)).1 hz
    refine ⟨_, ⟨h, hh, rfl⟩, ?_⟩
    rw [foldl_pair] at hμ
    exact congrArg Prod.snd hμ
  · rintro ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨(EventGameForm.endState x₀ h, _), (withMind_reach_iff G see _ _ x₀ (μ₀, c₀)).2
      ⟨h, hh, rfl, rfl⟩, by rw [foldl_pair]⟩

/-! ### Two numbers -/

/-- **at most `1 + k + … + kⁿ` reading histories**, for `k` readings and the rank `n` at the start.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`: the readings
* `[Fintype Ω]`: they are finitely many
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `hG`: `G` satisfies the rank law
* `see`: the sensor
* `x₀`: the start state

The result is the bound on the number of elements of `readingHistories G see x₀`. -/
theorem readingHistories_ncard_le [Fintype Ω] [Zero K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (see : Sensor S X Ω) (x₀ : X) :
    (readingHistories G see x₀).ncard
      ≤ ∑ i ∈ Finset.range (G.rank x₀ + 1), Fintype.card Ω ^ i := by
  classical
  have hsub : readingHistories G see x₀ ⊆ ((Finset.range (G.rank x₀ + 1)).biUnion fun i =>
      (Finset.univ : Finset (List.Vector Ω i)).image List.Vector.toList : Finset (List Ω)) := by
    rintro o ⟨h, hh, rfl⟩
    have hl := G.isHistory_length_le hG h x₀ hh
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image, Set.mem_image]
    exact ⟨(view see h).length, by simp [view]; omega, ⟨view see h, rfl⟩,
      Finset.mem_coe.2 (Finset.mem_univ _), rfl⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
  exact Finset.card_image_le.trans (by rw [Finset.card_univ, card_vector])

/-- the learning of counts adds the readings to the count.

* `Ω`: the readings
* `o`: the readings in their order
* `c`: the count at the start

The result is that the fold of `Counts.learn` over `o` from `c` is the multiset of `o` plus `c`. -/
theorem foldl_learn_counts (o : List Ω) (c : Counts Ω) :
    o.foldl Counts.learn.learn c = (o : Multiset Ω) + c := by
  induction o generalizing c with
  | nil => simp
  | cons ω o ih =>
    rw [List.foldl_cons, ih]
    show (o : Multiset Ω) + (ω ::ₘ c) = _
    rw [Multiset.add_cons, ← Multiset.cons_add, Multiset.cons_coe]

/-- **under the learning of counts at most `(n + k).choose k` codes are reachable**, for `k`
readings and the rank `n` at the start: the order of the readings does not count, so there can be
far fewer codes than reading histories.

* `S`, `X`, `K`, `D`: the signature, the states, the scalars and the laws of waiting times of the
  form
* `Ω`: the readings
* `[Fintype Ω]`: they are finitely many
* `[Zero K]`: the 0 of the weights (for the moves)
* `G`: the form
* `hG`: `G` satisfies the rank law
* `see`: the sensor
* `x₀`: the start state
* `c₀`: the count at the start

The result is the bound on the number of the reachable counts. -/
theorem reachable_counts_ncard_le [Fintype Ω] [Zero K] {G : EventGameForm S X K D}
    (hG : G.RankLaw) (see : Sensor S X Ω) (x₀ : X) (c₀ : Counts Ω) :
    (reachableMems G see Counts.learn.learn x₀ c₀).ncard
      ≤ (G.rank x₀ + Fintype.card Ω).choose (Fintype.card Ω) := by
  classical
  have hsub : reachableMems G see Counts.learn.learn x₀ c₀
      ⊆ ((Finset.range (G.rank x₀ + 1)).biUnion fun i =>
        (Finset.univ : Finset (Sym Ω i)).image fun s => s.1 + c₀ : Finset (Counts Ω)) := by
    rw [reachableMems_eq_image]
    rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    have hl := G.isHistory_length_le hG h x₀ hh
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image, Set.mem_image]
    exact ⟨(view see h).length, by simp [view]; omega,
      ⟨(view see h : Multiset Ω), Multiset.coe_card _⟩, Finset.mem_coe.2 (Finset.mem_univ _),
      (foldl_learn_counts _ _).symm⟩
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset, ← Nat.sum_range_multichoose]
  refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
  exact Finset.card_image_le.trans (by rw [Finset.card_univ, Sym.card_sym_eq_multichoose])

end Mind
end SafeAgents
