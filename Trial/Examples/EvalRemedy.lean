import Trial.Examples.Grid

/-!
# Trial: the remedy of L15, a listing by rank and a table on a search tree (plan task 2.17)

On the grid of `Trial/Examples/Grid.lean` (2,440 states) the test of L15 applied on both counts:
`reachableStates` does not evaluate in the kernel (its sort `List.mergeSort` is defined by
well-founded recursion), and the lookups dominate the table.  This file tries the remedy.  Nothing
in the core changes; no `sorry`; the axioms are `propext`, `Classical.choice`, `Quot.sound`.

**The listing.**  `rankSearch succ rank key d x₀` (for a game form `reachByRank G key d x₀`) runs
one round for each rank from `rank x₀` down to `0`, a structural recursion on the fuel
`rank x₀ + 1`: it lists the pending states of that rank and adds their successors not yet seen to
the pending states; the seen states are kept in a trie (below).  The output is in decreasing rank
by construction, so there is no sort.  Proved: it lists exactly the reachable states
(`mem_rankSearch`, `mem_reachByRank`), each once (`rankSearch_nodup`), and every successor of a
listed state later and of lower rank (`rankSearch_closed`); under the rank law, the hypothesis of
`closedB_reachableStates`, it passes `closedB` (`closedB_reachByRank`), and it has the members of
`reachableStates` (`mem_reachByRank_iff`); the order within a rank may differ.  On the grid it is
the generated list itself (`grid_reach_eq_states`, by the kernel).

**The table.**  `tableValueT F bot key d xs` files the entries of `tableFix` in a binary trie of
buckets: the `d` low bits of `key x` choose the path, and the bucket at its end holds the entries
with those bits.  Proved: `tableValueT_eq`, it equals `tableValue F bot xs` for every key and
every `d`, so the agreement lemmas carry over (`linTableT_eq_linSolve`, `gac_eq_tableT`,
`gac_eq_reachByRank`, `Staged.tableT_eq_reachByRank`).  With `key = rank` the buckets are the rank
layers (the table indexed by rank layers); with a key injective on the listed states each bucket
holds one entry (a search tree of depth `d`); a constant key gives back the present list.

**Measurements** (14 December 2026; wall clock of `lake env lean` with the options of
`scripts/check.sh` and two threads, one process at a time, on variants of this file kept aside
with one statement each, net of the imports (5 to 7 s); two or three runs, whose spread is large
because the speed of the machine drifted; memory is the peak resident size, with about 6.4 GB of
mapped imports; the grid 10 × 20 has 185 states, 40 × 70 has 2,440, 100 × 200 has 17,600; the key
is `code W` with 8, 12, 15 bits):

| what | present | remedy |
|---|---|---|
| kernel, 185: list | `reachableStates` fails after 11 s | 1.1 s |
| kernel, 185: table of GAC | 1.8 to 2.1 s | 2.1 s; listing and table 3.7 to 3.8 s |
| kernel, 2,440: list | not evaluable | 26 to 50 s, 9.1 GB |
| kernel, 2,440: check `closedB` | 63 to 65 s | a theorem |
| kernel, 2,440: table of GAC | 85 to 118 s, 12.2 to 12.8 GB | 50 to 73 s, 10.3 GB; layers 71 s |
| kernel, 2,440: lookups only (`Bool`) | 61 to 73 s | 23 to 37 s; layers 53 s |
| kernel, 2,440: listing and table | check and table 148 to 159 s | 79 to 119 s, 12.2 GB |
| `#eval`, 2,440: list; table | 1.5 to 2.6 s; 94 to 155 ms | 49 to 87 ms; 91 to 155 ms |
| `#eval`, 17,600: list; table | 87 to 102 s; 1.1 to 1.8 s | 0.40 to 0.51 s; 0.77 to 0.94 s |

Measured in the same run, the table on the trie takes 0.59 to 0.69 of the time of the present
table, and its lookups 0.37 to 0.51 of theirs; the present search without its sort (`reach`) takes
10 s on 185 states.  This file takes 90 to 110 s, nearly all of it the kernel evaluations on
the large grid.  A level of the trie costs the kernel about 0.2 ms (2,440 insertions of 12 levels
in about 5 s).

**Verdict: the test of L15 is passed by the listing and the search tree, not by the rank layers.**
The list is produced at acceptable cost: in the kernel, where it was not at all, and by `#eval`
30 to 45 times faster on 2,440 states and 200 to 250 times on 17,600, since a successor is tested
against one bucket and not against every state seen.  With the search tree the lookups take about
half of the table of GAC, the steps over ℚ the other half, so they no longer dominate, and a lookup
costs `d` levels rather than a scan of about one row.  The rank layers gain little on this grid,
whose layers are as wide as those scans.  The kernel stays slow per step: the route on 2,440
states takes over a minute.

**Proposed change** (for the core batch at Checkpoint 2; not made here).  In `Core/Eval.lean`,
section `Table`: add `Trie` with `ins`, `bucket`, `bucket_ins_self`, `bucket_ins`, and `lookT`,
`lookT_ins`, `tableTrie`, `tableValueT`, `lookT_tableTrie`, `tableValueT_eq` as here; `tableValue`
stays the specification, with its lemmas; examples rewrite with `tableValueT_eq` (variants such as
`gacTableT` are optional).  Section `Reach`: `reachNew`, `reachAux`, `reach`, `reachSorted` and
their lemmas give way to `addNew`, `rounds`, `rankSearch`, `ClosedL`, `Seen` with the lemmas of
this file.  In `Core/Fin.lean`: `reachableStates G x₀ (key : X → ℕ := fun _ => 0) (d : ℕ := 0) :=
rankSearch G.succStates G.rank key d x₀`; `closedB_of_closedL` replaces `closedB_of_sorted`;
`mem_reachableStates`, `closedB_reachableStates` and `Staged.table_eq_reachable` keep their
statements, for every key and `d`, with the proofs of `mem_reachByRank`, `closedB_reachByRank`
and `Staged.tableT_eq_reachByRank`; `reachableStates_nodup` is new.  With the defaults the present
calls (`SafeAgents/Examples/Toy.lean`, `Trial/Examples/Grid.lean`) stay valid; the seen set is
then one list, as in the present search, and the listing still evaluates in the kernel.

**Cost.**  About 330 lines (the trie 50, the table 45, the listing with its lemmas 240) in place
of about 160; no new axiom; no statement changes beyond the two optional arguments; the proofs
take under a second.  Every example that wants speed must choose a key and a number of bits.
-/

namespace SafeAgents

namespace EvalRemedy

/-! ### A binary trie of buckets -/

/-- a binary trie of buckets: the bits of a key, lowest first, choose the path, and the bucket at
the end of the path holds the entries filed under that key -/
inductive Trie (α : Type) where
  | nil
  | node (b : List α) (l r : Trie α)

namespace Trie

variable {α : Type}

/-- file `a` under the key `k`, reading `d` bits of it -/
def ins (a : α) : ℕ → ℕ → Trie α → Trie α
  | 0, _, nil => node [a] nil nil
  | 0, _, node b l r => node (a :: b) l r
  | d + 1, k, nil =>
      if k % 2 = 0 then node [] (ins a d (k / 2) nil) nil else node [] nil (ins a d (k / 2) nil)
  | d + 1, k, node b l r =>
      if k % 2 = 0 then node b (ins a d (k / 2) l) r else node b l (ins a d (k / 2) r)

/-- the bucket filed under the key `k`, reading `d` bits of it -/
def bucket : ℕ → ℕ → Trie α → List α
  | _, _, nil => []
  | 0, _, node b _ _ => b
  | d + 1, k, node _ l r => if k % 2 = 0 then bucket d (k / 2) l else bucket d (k / 2) r

theorem bucket_ins_self (a : α) :
    ∀ d k (t : Trie α), (t.ins a d k).bucket d k = a :: t.bucket d k
  | 0, _, nil => rfl
  | 0, _, node _ _ _ => rfl
  | d + 1, k, nil => by
    by_cases h : k % 2 = 0 <;> simp [ins, bucket, h, bucket_ins_self a d (k / 2) nil]
  | d + 1, k, node b l r => by
    by_cases h : k % 2 = 0 <;> simp [ins, bucket, h, bucket_ins_self a d (k / 2)]

/-- filing an entry adds it to one bucket and leaves the others -/
theorem bucket_ins (a : α) : ∀ d k k' (t : Trie α),
    (t.ins a d k).bucket d k' = a :: t.bucket d k' ∨ (t.ins a d k).bucket d k' = t.bucket d k'
  | 0, _, _, nil => .inl rfl
  | 0, _, _, node _ _ _ => .inl rfl
  | d + 1, k, k', nil => by
    rcases bucket_ins a d (k / 2) (k' / 2) nil with e | e <;>
      by_cases h : k % 2 = 0 <;> by_cases h' : k' % 2 = 0 <;> simp_all [ins, bucket]
  | d + 1, k, k', node b l r => by
    rcases bucket_ins a d (k / 2) (k' / 2) l with e | e <;>
      rcases bucket_ins a d (k / 2) (k' / 2) r with f | f <;>
      by_cases h : k % 2 = 0 <;> by_cases h' : k' % 2 = 0 <;> simp_all [ins, bucket]

end Trie

/-! ### The table on a trie -/

section Table

variable {X β : Type} [DecidableEq X]

/-- look up `y` in a table on a trie: the bucket of its key, then the list lookup -/
def lookT (bot : X → β) (key : X → ℕ) (d : ℕ) (t : Trie (X × β)) (y : X) : β :=
  lookupD bot (t.bucket d (key y)) y

theorem lookT_ins (bot : X → β) (key : X → ℕ) (d : ℕ) (x : X) (v : β) (t : Trie (X × β))
    (y : X) :
    lookT bot key d (t.ins (x, v) d (key x)) y = if y = x then v else lookT bot key d t y := by
  unfold lookT
  by_cases h : y = x
  · subst h; simp [Trie.bucket_ins_self, lookupD]
  · rcases Trie.bucket_ins (x, v) d (key x) (key y) t with e | e <;> simp [e, lookupD, h]

/-- **the table on a trie**: the entries of `tableFix`, each filed under the key of its state -/
def tableTrie (F : X → (X → β) → β) (bot : X → β) (key : X → ℕ) (d : ℕ) :
    List X → Trie (X × β)
  | [] => .nil
  | x :: xs =>
      (tableTrie F bot key d xs).ins (x, F x (lookT bot key d (tableTrie F bot key d xs))) d (key x)

/-- the evaluator on a trie -/
def tableValueT (F : X → (X → β) → β) (bot : X → β) (key : X → ℕ) (d : ℕ) (xs : List X)
    (x : X) : β :=
  lookT bot key d (tableTrie F bot key d xs) x

theorem lookT_tableTrie (F : X → (X → β) → β) (bot : X → β) (key : X → ℕ) (d : ℕ) :
    ∀ xs, lookT bot key d (tableTrie F bot key d xs) = lookupD bot (tableFix F bot xs)
  | [] => by funext y; simp [lookT, tableTrie, Trie.bucket, tableFix, lookupD]
  | x :: xs => by
    funext y
    rw [tableTrie, lookT_ins, lookT_tableTrie F bot key d xs]
    simp [tableFix, lookupD]

/-- **agreement with the present table**: for every key and every number of bits, the table on a
trie gives the values of `tableValue` -/
theorem tableValueT_eq (F : X → (X → β) → β) (bot : X → β) (key : X → ℕ) (d : ℕ)
    (xs : List X) : tableValueT F bot key d xs = tableValue F bot xs := by
  funext x
  exact congrFun (lookT_tableTrie F bot key d xs) x

end Table

/-! ### The listing by rounds of decreasing rank -/

section Listing

variable {X : Type} [DecidableEq X] (succ : X → List X) (rank : X → ℕ) (key : X → ℕ) (d : ℕ)

/-- the states of `l` not in the seen set `s`, each once, with the seen set extended by them -/
def addNew : Trie X → List X → List X × Trie X
  | s, [] => ([], s)
  | s, y :: ys =>
      if y ∈ s.bucket d (key y) then addNew s ys
      else
        let r := addNew (s.ins y d (key y)) ys
        (y :: r.1, r.2)

/-- the rounds of the search, one for each rank from `n - 1` down to `0`: list the pending states
of that rank, and add their successors not seen before to the pending states -/
def rounds : ℕ → List X → Trie X → List X
  | 0, _, _ => []
  | n + 1, p, s =>
      let now := p.filter fun y => rank y = n
      let r := addNew key d s (now.flatMap succ)
      now ++ rounds n (p.filter (fun y => rank y ≠ n) ++ r.1) r.2

/-- **the states reachable from `x₀`, by rounds of decreasing rank** -/
def rankSearch (x₀ : X) : List X :=
  rounds succ rank key d (rank x₀ + 1) [x₀] (Trie.nil.ins x₀ d (key x₀))

/-- every successor of a listed state is listed later and has a lower rank -/
def ClosedL : List X → Prop
  | [] => True
  | x :: xs => (∀ z ∈ succ x, z ∈ xs ∧ rank z < rank x) ∧ ClosedL xs

/-- `y` is in the seen set `s` -/
def Seen (s : Trie X) (y : X) : Prop := y ∈ s.bucket d (key y)

theorem seen_ins (s : Trie X) (z y : X) :
    Seen key d (s.ins z d (key z)) y ↔ y = z ∨ Seen key d s y := by
  unfold Seen
  by_cases h : y = z
  · subst h; simp [Trie.bucket_ins_self]
  · rcases Trie.bucket_ins z d (key z) (key y) s with e | e <;> simp [e, h]

theorem addNew_cons_of_seen {s : Trie X} {y : X} (ys : List X) (h : Seen key d s y) :
    addNew key d s (y :: ys) = addNew key d s ys := by
  simp only [addNew]; exact ite_eq_left h

theorem addNew_cons_of_not_seen {s : Trie X} {y : X} (ys : List X) (h : ¬ Seen key d s y) :
    addNew key d s (y :: ys) =
      (y :: (addNew key d (s.ins y d (key y)) ys).1, (addNew key d (s.ins y d (key y)) ys).2) := by
  simp only [addNew]; exact ite_eq_right h

theorem addNew_spec : ∀ (l : List X) (s : Trie X),
    (∀ y, y ∈ (addNew key d s l).1 ↔ y ∈ l ∧ ¬ Seen key d s y) ∧
      (∀ y, Seen key d (addNew key d s l).2 y ↔ Seen key d s y ∨ y ∈ (addNew key d s l).1)
  | [], s => by simp [addNew]
  | y' :: ys, s => by
    by_cases h : Seen key d s y'
    · have ih := addNew_spec ys s
      rw [addNew_cons_of_seen key d ys h]
      refine ⟨fun y => ?_, ih.2⟩
      rw [ih.1]
      constructor
      · rintro ⟨hy, hn⟩; exact ⟨List.mem_cons_of_mem _ hy, hn⟩
      · rintro ⟨hy, hn⟩
        rcases List.mem_cons.1 hy with rfl | hy
        · exact absurd h hn
        · exact ⟨hy, hn⟩
    · have ih := addNew_spec ys (s.ins y' d (key y'))
      rw [addNew_cons_of_not_seen key d ys h]
      refine ⟨fun y => ?_, fun y => ?_⟩
      · rw [List.mem_cons, ih.1, seen_ins]
        by_cases hy : y = y'
        · subst hy; simp [h]
        · simp [hy]
      · rw [ih.2, seen_ins, List.mem_cons]
        tauto

theorem addNew_nodup : ∀ (l : List X) (s : Trie X), (addNew key d s l).1.Nodup
  | [], s => by simp [addNew]
  | y' :: ys, s => by
    by_cases h : Seen key d s y'
    · rw [addNew_cons_of_seen key d ys h]; exact addNew_nodup ys s
    · rw [addNew_cons_of_not_seen key d ys h]
      refine List.nodup_cons.2 ⟨fun hy => ?_, addNew_nodup ys _⟩
      exact (((addNew_spec key d ys (s.ins y' d (key y'))).1 y').1 hy).2
        ((seen_ins key d s y' y').2 (.inl rfl))

variable {succ rank key d}

omit [DecidableEq X] in
theorem closedL_append :
    ∀ l₁ l₂ : List X, (∀ y ∈ l₁, ∀ z ∈ succ y, z ∈ l₂ ∧ rank z < rank y) →
      ClosedL succ rank l₂ → ClosedL succ rank (l₁ ++ l₂)
  | [], _, _, h => h
  | a :: l₁, l₂, h1, h2 =>
    ⟨fun z hz => ⟨List.mem_append_right _ (h1 a List.mem_cons_self z hz).1,
        (h1 a List.mem_cons_self z hz).2⟩,
      closedL_append l₁ l₂ (fun y hy => h1 y (List.mem_cons_of_mem _ hy)) h2⟩

omit [DecidableEq X] in
theorem ClosedL.mem : ∀ {L : List X}, ClosedL succ rank L → ∀ y ∈ L, ∀ z ∈ succ y, z ∈ L
  | [], _, _, hy, _, _ => absurd hy List.not_mem_nil
  | _ :: _, h, y, hy, z, hz => by
    rcases List.mem_cons.1 hy with rfl | hy
    · exact List.mem_cons_of_mem _ (h.1 z hz).1
    · exact List.mem_cons_of_mem _ (ClosedL.mem h.2 y hy z hz)

/-- the pending states of the next round lie below its rank -/
theorem rounds_next_rank (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (n : ℕ) (p : List X)
    (s : Trie X) (hr : ∀ y ∈ p, rank y < n + 1) :
    ∀ y ∈ p.filter (fun y => rank y ≠ n) ++
      (addNew key d s ((p.filter fun y => rank y = n).flatMap succ)).1, rank y < n := by
  intro z hz
  rcases List.mem_append.1 hz with hz | hz
  · have h1 := hr z (List.mem_filter.1 hz).1
    have h2 := (List.mem_filter.1 hz).2
    simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not] at h2
    omega
  · obtain ⟨hz, -⟩ := ((addNew_spec key d _ s).1 z).1 hz
    obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.1 hz
    have h1 := hs w z hzw
    have h2 := (List.mem_filter.1 hw).2
    simp only [decide_eq_true_eq] at h2
    omega

theorem rounds_sound (P : X → Prop) (hP : ∀ y, P y → ∀ z ∈ succ y, P z) :
    ∀ n (p : List X) (s : Trie X), (∀ y ∈ p, P y) → ∀ y ∈ rounds succ rank key d n p s, P y
  | 0, _, _, _ => by simp [rounds]
  | n + 1, p, s, hp => by
    intro y hy
    simp only [rounds] at hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hp y (List.mem_filter.1 hy).1
    · refine rounds_sound P hP n _ _ (fun z hz => ?_) y hy
      rcases List.mem_append.1 hz with hz | hz
      · exact hp z (List.mem_filter.1 hz).1
      · obtain ⟨hz, -⟩ := ((addNew_spec key d _ s).1 z).1 hz
        obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.1 hz
        exact hP w (hp w (List.mem_filter.1 hw).1) z hzw

/-- every pending state below the fuel is listed -/
theorem rounds_complete (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) :
    ∀ n (p : List X) (s : Trie X), (∀ y ∈ p, rank y < n) →
      ∀ y ∈ p, y ∈ rounds succ rank key d n p s
  | 0, _, _, hr, y, hy => absurd (hr y hy) (Nat.not_lt_zero _)
  | n + 1, p, s, hr, y, hy => by
    simp only [rounds]
    by_cases hyn : rank y = n
    · exact List.mem_append_left _ (List.mem_filter.2 ⟨hy, by simpa using hyn⟩)
    · exact List.mem_append_right _ (rounds_complete hs n _ _ (rounds_next_rank hs n p s hr) y
        (List.mem_append_left _ (List.mem_filter.2 ⟨hy, by simpa using hyn⟩)))

/-- the output of the rounds is closed: every successor of a listed state is listed later -/
theorem rounds_closed (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) :
    ∀ n (p : List X) (s : Trie X), (∀ y ∈ p, rank y < n) →
      (∀ z, Seen key d s z → rank z < n → z ∈ p) → ClosedL succ rank (rounds succ rank key d n p s)
  | 0, _, _, _, _ => trivial
  | n + 1, p, s, hr, hseen => by
    simp only [rounds]
    have hr' := rounds_next_rank (key := key) (d := d) hs n p s hr
    have hspec := addNew_spec key d ((p.filter fun y => rank y = n).flatMap succ) s
    refine closedL_append _ _ (fun y hy z hz => ?_) (rounds_closed hs n _ _ hr' fun z hz hzn => ?_)
    · have hyn : rank y = n := by simpa using (List.mem_filter.1 hy).2
      have hzr : rank z < rank y := hs y z hz
      refine ⟨rounds_complete hs n _ _ hr' z ?_, hzr⟩
      by_cases hzs : Seen key d s z
      · exact List.mem_append_left _ (List.mem_filter.2
          ⟨hseen z hzs (by omega), by simp only [ne_eq, decide_eq_true_eq]; omega⟩)
      · exact List.mem_append_right _ ((hspec.1 z).2 ⟨List.mem_flatMap.2 ⟨y, hy, hz⟩, hzs⟩)
    · rcases (hspec.2 z).1 hz with hzs | hzn'
      · exact List.mem_append_left _ (List.mem_filter.2
          ⟨hseen z hzs (by omega), by simp only [ne_eq, decide_eq_true_eq]; omega⟩)
      · exact List.mem_append_right _ hzn'

/-- every state listed by the rounds lies below the fuel -/
theorem rounds_rank : ∀ n (p : List X) (s : Trie X), ∀ y ∈ rounds succ rank key d n p s, rank y < n
  | 0, _, _ => by simp [rounds]
  | n + 1, p, s => by
    intro y hy
    simp only [rounds] at hy
    rcases List.mem_append.1 hy with hy | hy
    · have := (List.mem_filter.1 hy).2
      simp only [decide_eq_true_eq] at this
      omega
    · have := rounds_rank n _ _ y hy
      omega

/-- the rounds list every state once -/
theorem rounds_nodup : ∀ n (p : List X) (s : Trie X), p.Nodup → (∀ y ∈ p, Seen key d s y) →
    (rounds succ rank key d n p s).Nodup
  | 0, _, _, _, _ => List.nodup_nil
  | n + 1, p, s, hp, hps => by
    simp only [rounds]
    have hspec := addNew_spec key d ((p.filter fun y => rank y = n).flatMap succ) s
    refine List.nodup_append.2 ⟨hp.filter _, rounds_nodup n _ _ ?_ ?_, ?_⟩
    · refine List.nodup_append.2 ⟨hp.filter _, addNew_nodup key d _ _, ?_⟩
      intro a ha b hb hab
      subst hab
      exact ((hspec.1 a).1 hb).2 (hps a (List.mem_filter.1 ha).1)
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact (hspec.2 z).2 (.inl (hps z (List.mem_filter.1 hz).1))
      · exact (hspec.2 z).2 (.inr hz)
    · intro a ha b hb hab
      subst hab
      have h1 := (List.mem_filter.1 ha).2
      simp only [decide_eq_true_eq] at h1
      have h2 := rounds_rank n _ _ a hb
      omega

/-- **the listing lists every state once** -/
theorem rankSearch_nodup (x₀ : X) : (rankSearch succ rank key d x₀).Nodup :=
  rounds_nodup _ _ _ (List.nodup_singleton x₀) fun y hy => by
    rw [List.mem_singleton.1 hy]; exact (seen_ins key d _ x₀ x₀).2 (.inl rfl)

theorem start_mem_rankSearch (x₀ : X) : x₀ ∈ rankSearch succ rank key d x₀ := by
  simp [rankSearch, rounds]

/-- **the listing is closed** (every successor of a listed state is listed later, of lower rank) -/
theorem rankSearch_closed (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (x₀ : X) :
    ClosedL succ rank (rankSearch succ rank key d x₀) := by
  refine rounds_closed hs _ _ _ (fun y hy => ?_) fun z hz _ => ?_
  · rw [List.mem_singleton.1 hy]; exact Nat.lt_succ_self _
  · rcases (seen_ins key d _ x₀ z).1 hz with rfl | hz
    · exact List.mem_singleton_self _
    · simp [Seen, Trie.bucket] at hz

/-- **the listing holds exactly the reachable states** -/
theorem mem_rankSearch (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (x₀ y : X) :
    y ∈ rankSearch succ rank key d x₀ ↔ Relation.ReflTransGen (fun a b => b ∈ succ a) x₀ y := by
  constructor
  · exact rounds_sound _ (fun _ hy _ hz => hy.tail hz) _ _ _
      (fun _ h => List.mem_singleton.1 h ▸ Relation.ReflTransGen.refl) y
  · intro h
    induction h with
    | refl => exact start_mem_rankSearch x₀
    | tail _ hbc ih => exact (rankSearch_closed hs x₀).mem _ ih _ hbc

end Listing

/-! ### The listing and the table for a game form -/

section Game

variable {S : GameSig} {X K D : Type} [Zero K] [DecidableEq K] [DecidableEq X]

/-- **the states reachable from `x₀`, listed by rounds of decreasing rank**: the remedy's
listing for the table -/
def reachByRank (G : EventGameForm S X K D) (key : X → ℕ) (d : ℕ) (x₀ : X) : List X :=
  rankSearch G.succStates G.rank key d x₀

theorem closedB_of_closedL (G : EventGameForm S X K D) :
    ∀ L : List X, ClosedL G.succStates G.rank L → G.closedB L = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [EventGameForm.closedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun m hm => h.1 m.dst (List.mem_map.2 ⟨m, hm, rfl⟩), closedB_of_closedL G xs h.2⟩

/-- **the listing passes the check of the table**, under the rank law (the hypothesis of
`closedB_reachableStates`) -/
theorem closedB_reachByRank {G : EventGameForm S X K D} (hG : G.RankLaw) (key : X → ℕ) (d : ℕ)
    (x₀ : X) : G.closedB (reachByRank G key d x₀) = true :=
  closedB_of_closedL G _ (rankSearch_closed (G.succStates_rank hG) x₀)

theorem start_mem_reachByRank (G : EventGameForm S X K D) (key : X → ℕ) (d : ℕ) (x₀ : X) :
    x₀ ∈ reachByRank G key d x₀ :=
  start_mem_rankSearch x₀

/-- the listing holds exactly the states reachable from `x₀` -/
theorem mem_reachByRank {G : EventGameForm S X K D} (hG : G.RankLaw) (key : X → ℕ) (d : ℕ)
    (x₀ y : X) : y ∈ reachByRank G key d x₀ ↔ Relation.ReflTransGen G.Succ x₀ y := by
  rw [reachByRank, mem_rankSearch (G.succStates_rank hG)]
  have : (fun a b => b ∈ G.succStates a) = G.Succ := by
    funext a b; exact propext (G.mem_succStates a b)
  rw [this]

theorem reachByRank_nodup (G : EventGameForm S X K D) (key : X → ℕ) (d : ℕ) (x₀ : X) :
    (reachByRank G key d x₀).Nodup :=
  rankSearch_nodup x₀

/-- **agreement with `reachableStates` as a set** -/
theorem mem_reachByRank_iff {G : EventGameForm S X K D} (hG : G.RankLaw) (key : X → ℕ) (d : ℕ)
    (x₀ y : X) : y ∈ reachByRank G key d x₀ ↔ y ∈ G.reachableStates x₀ := by
  rw [mem_reachByRank hG, G.mem_reachableStates hG]

/-- the table on a trie over the listing computes every local staged recursion at every state
reachable from `x₀` -/
theorem Staged.tableT_eq_reachByRank {G : EventGameForm S X K D} (hG : G.RankLaw) {β γ δ : Type}
    {T : EventGameForm.Staged G β γ δ} (hT : T.Local) (bot : X → β) (key : X → ℕ) (d : ℕ)
    (key' : X → ℕ) (d' : ℕ) (x₀ x : X) (hx : Relation.ReflTransGen G.Succ x₀ x) :
    tableValueT T.step bot key' d' (reachByRank G key d x₀) x = T.value bot x := by
  rw [tableValueT_eq]
  exact EventGameForm.Staged.table_eq hT bot _ (closedB_reachByRank hG key d x₀) x
    ((mem_reachByRank hG key d x₀ x).2 hx)

end Game

/-! ### The instances: linear systems and GAC -/

section Instances

/-- the table of a linear system given by a list kernel, on a trie -/
def linTableT {X K V : Type} [Semiring K] [AddCommMonoid V] [Module K V] [DecidableEq X]
    (c : X → V) (k : FinKernel K X X) (key : X → ℕ) (d : ℕ) (xs : List X) (x : X) : V :=
  tableValueT (linStepL c k) 0 key d xs x

theorem linTableT_eq {X K V : Type} [Semiring K] [AddCommMonoid V] [Module K V] [DecidableEq X]
    (c : X → V) (k : FinKernel K X X) (key : X → ℕ) (d : ℕ) (xs : List X) :
    linTableT c k key d xs = linTable c k xs := by
  funext x
  simp [linTableT, linTable, tableValueT_eq]

/-- **agreement for linear systems**: after the check `linClosedB`, the table on a trie gives the
reference solution at every listed state -/
theorem linTableT_eq_linSolve {X K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]
    [DecidableEq X] [DecidableEq K] {rank : X → ℕ} {k : FinKernel K X X} (c : X → V)
    (key : X → ℕ) (d : ℕ) (xs : List X) (h : linClosedB rank k xs = true) (x : X)
    (hx : x ∈ xs) : linTableT c k key d xs x = linSolve rank c k.toKern x := by
  rw [linTableT_eq]
  exact linTable_eq c xs h x hx

variable {S : GameSig} {X K D : Type}

/-- the table of GAC on a trie -/
def gacTableT [Semiring K] [DecidableEq X] (G : EventGameForm S X K D) (w : Move S X → K)
    (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K) (key : X → ℕ) (d : ℕ) (xs : List X)
    (x : X) : K :=
  if g x then 1 else tableValueT (G.gacStaged w σ g cont).step 0 key d xs x

theorem gacTableT_eq [Semiring K] [DecidableEq X] (G : EventGameForm S X K D) (w : Move S X → K)
    (σ : StatePolicy S X K) (g : X → Bool) (cont : X → K) (key : X → ℕ) (d : ℕ)
    (xs : List X) : gacTableT G w σ g cont key d xs = G.gacTable w σ g cont xs := by
  funext x
  simp [gacTableT, EventGameForm.gacTable, tableValueT_eq]

/-- **agreement for GAC**: after the check `closedB`, the table on a trie gives GAC -/
theorem gac_eq_tableT [CommSemiring K] [DecidableEq K] [DecidableEq X]
    (G : EventGameForm S X K D) (w : Move S X → K) (σ : StatePolicy S X K) (hσ : σ.OnMenu G)
    (g : X → Bool) (cont : X → K) (key : X → ℕ) (d : ℕ) (xs : List X)
    (h : G.closedB xs = true) (x : X) (hx : x ∈ xs) :
    G.gac w σ g cont x = gacTableT G w σ g cont key d xs x := by
  rw [gacTableT_eq]
  exact G.gac_eq_table w σ hσ g cont xs h x hx

/-- **the remedy's route for GAC**: the table on a trie over the listing by rank, with no check
to evaluate -/
theorem gac_eq_reachByRank [CommSemiring K] [DecidableEq K] [DecidableEq X]
    {G : EventGameForm S X K D} (hG : G.RankLaw) (w : Move S X → K) (σ : StatePolicy S X K)
    (hσ : σ.OnMenu G) (g : X → Bool) (cont : X → K) (key : X → ℕ) (d : ℕ) (key' : X → ℕ)
    (d' : ℕ) (x₀ x : X) (hx : Relation.ReflTransGen G.Succ x₀ x) :
    G.gac w σ g cont x = gacTableT G w σ g cont key' d' (reachByRank G key d x₀) x :=
  gac_eq_tableT G w σ hσ g cont key' d' _ (closedB_reachByRank hG key d x₀) x
    ((mem_reachByRank hG key d x₀ x).2 hx)

end Instances

/-! ### The grid of task 2.17 -/

open Grid

/-- a key for the trie: one number for each state of a grid of width `W` -/
def code (W : ℕ) (x : ℕ × ℕ) : ℕ := x.1 * W + x.2

/-- **the listing evaluates in the kernel**; on the grid with 2,440 states it is the generated
list itself (12 bits of the key `code 40`, whose values are below 2,840) -/
theorem grid_reach_eq_states : reachByRank (grid 40 70) (code 40) 12 (0, 20) = states 40 70 := by
  decide +kernel

/-- the check of the table on the generated list, by the theorem of the listing -/
theorem grid_closed : (grid 40 70).closedB (states 40 70) = true := by
  rw [← grid_reach_eq_states]
  exact closedB_reachByRank (rankLaw 40 70) _ _ _

/-- **GAC at the start state by the table on a trie** (the value of `Grid.gac_start`) -/
theorem grid_gac_start :
    (grid 40 70).gac (fun _ => 9 / 10) pol (lastRow 70) (fun _ => 0) (0, 20) = (9 / 10) ^ 70 := by
  rw [gac_eq_tableT _ _ pol (pol_onMenu 40 70) _ _ (code 40) 12 (states 40 70) grid_closed (0, 20)
    (by rw [← grid_reach_eq_states]; exact start_mem_reachByRank _ _ _ _)]
  decide +kernel

/-- **the route of the remedy in one kernel evaluation** (listing and table, no check), on the
grid with 185 states -/
theorem grid_small_gac :
    (grid 10 20).gac (fun _ => 9 / 10) pol (lastRow 20) (fun _ => 0) (0, 5) = (9 / 10) ^ 20 := by
  rw [gac_eq_reachByRank (rankLaw 10 20) _ pol (pol_onMenu 10 20) _ _ (code 10) 8 (code 10) 8
    (0, 5) (0, 5) .refl]
  decide +kernel

end EvalRemedy

end SafeAgents
