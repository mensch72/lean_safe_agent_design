import SafeAgents.Core.Dist.FinDist
import SafeAgents.Core.Linear

/-!
# Evaluation: the table evaluator and its agreement lemma

**What examples evaluate.**  `tableValue F bot xs x` fills a table for the listed states `xs`
(successors after their predecessors): the value of the head is computed from the table of the
tail, so each listed state is solved once and the cost is linear in the number of listed states.
The states need decidable equality; no enumeration of the state type is used (C35).

**The agreement lemma.**  `tableValue_eq`: if at each listed state `F` reads its argument only at
states listed later and of lower rank (`ReadsBelow`), then `tableValue F bot xs x = rankFix rank F
bot x` for every listed `x`.  No rank law on unlisted states is needed.

For a linear system given by a list kernel, `ReadsBelow` is the Boolean check `linClosedB`, and
`linTable_eq` gives the reference value `linSolve rank c k.toKern x`.  For the staged recursions
of a game form the check is `EventGameForm.closedB` (`SafeAgents/Core/Fin.lean`).

**The table on a trie** (ruling 76).  `tableValueT F bot key d xs x` files the same entries in a
binary trie of buckets, by `d` bits of `key x`, so that a lookup reads one bucket and not the
whole table.  `tableValueT_eq`: it is `tableValue F bot xs` for every key and every `d`, so an
example evaluates it and rewrites into the agreement lemmas.  With `key = rank` the buckets are
the rank layers, with a key injective on the listed states each bucket holds one entry (a search
tree of depth `d`), and `d = 0` gives back the list.

**The listing.**  `rankSearch` lists the states reachable from a state, each once, in decreasing
rank, by a structural recursion that the kernel evaluates (section `Reach`; for a game form
`EventGameForm.reachableStates`).

The fuel recursion `rankFix` on list data also evaluates, but shares nothing: its cost is the
number of paths (measured: no result at 16 levels of a two-successor ladder), so it is the
specification of the table and not the evaluator of examples.
-/

namespace SafeAgents

/-! ### The table evaluator of the recursion on the rank -/

section Table

variable {X β : Type} [DecidableEq X]

/-- look up a state in a table (default `bot`) -/
def lookupD (bot : X → β) : List (X × β) → X → β
  | [], y => bot y
  | (x, v) :: t, y => if y = x then v else lookupD bot t y

/-- the table of the values of the listed states -/
def tableFix (F : X → (X → β) → β) (bot : X → β) : List X → List (X × β)
  | [] => []
  | x :: xs => (x, F x (lookupD bot (tableFix F bot xs))) :: tableFix F bot xs

/-- **the evaluator**: the value of `x` read from the table of `xs` -/
def tableValue (F : X → (X → β) → β) (bot : X → β) (xs : List X) (x : X) : β :=
  lookupD bot (tableFix F bot xs) x

/-- at each listed state, `F` reads its argument only at states listed later and of lower rank -/
def ReadsBelow (rank : X → ℕ) (F : X → (X → β) → β) : List X → Prop
  | [] => True
  | x :: xs =>
      (∀ v v', (∀ y ∈ xs, rank y < rank x → v y = v' y) → F x v = F x v') ∧ ReadsBelow rank F xs

theorem tableValue_eq_rankRec {rank : X → ℕ} {F : X → (X → β) → β} (bot : X → β) :
    ∀ xs, ReadsBelow rank F xs → ∀ x ∈ xs, ∀ n, rank x < n →
      rankRec F bot n x = tableValue F bot xs x := by
  intro xs
  induction xs with
  | nil => intro _ x hx; simp at hx
  | cons a xs ih =>
    intro hcl x hx n hn
    by_cases hxa : x = a
    · subst hxa
      cases n with
      | zero => exact absurd hn (Nat.not_lt_zero _)
      | succ m =>
        have : tableValue F bot (x :: xs) x = F x (lookupD bot (tableFix F bot xs)) := by
          simp [tableValue, tableFix, lookupD]
        rw [this]
        show F x (rankRec F bot m) = _
        exact hcl.1 _ _ fun y hy hlt => ih hcl.2 y hy m (by omega)
    · have hx' : x ∈ xs := by simpa [hxa] using hx
      have : tableValue F bot (a :: xs) x = tableValue F bot xs x := by
        simp [tableValue, tableFix, lookupD, hxa]
      rw [this]
      exact ih hcl.2 x hx' n hn

/-- **Agreement lemma of the table evaluator**: on every listed state it computes the recursion
on the rank. -/
theorem tableValue_eq {rank : X → ℕ} {F : X → (X → β) → β} (bot : X → β) (xs : List X)
    (h : ReadsBelow rank F xs) (x : X) (hx : x ∈ xs) :
    tableValue F bot xs x = rankFix rank F bot x :=
  (tableValue_eq_rankRec bot xs h x hx _ (Nat.lt_succ_self _)).symm

/-- **the defining equation on a closed list**: where `F` reads below along the list, the
recursion on the rank satisfies its equation at every listed state, without a rank law on the
other states -/
theorem rankFix_eq_of_readsBelow {rank : X → ℕ} {F : X → (X → β) → β} (bot : X → β) :
    ∀ xs, ReadsBelow rank F xs → ∀ x ∈ xs, rankFix rank F bot x = F x (rankFix rank F bot) := by
  intro xs
  induction xs with
  | nil => intro _ x hx; simp at hx
  | cons a xs ih =>
    intro hcl x hx
    by_cases hxa : x = a
    · subst hxa
      show F x (rankRec F bot (rank x)) = _
      exact hcl.1 _ _ fun y hy hlt =>
        (tableValue_eq_rankRec bot xs hcl.2 y hy _ hlt).trans (tableValue_eq bot xs hcl.2 y hy)
    · exact ih hcl.2 x (by simpa [hxa] using hx)

/-! #### The table on a binary trie of buckets (ruling 76) -/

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

/-- **the evaluator on a trie**: the value of `x` read from the table on a trie of `xs`, filed
under `d` bits of `key` -/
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

/-- **agreement of the two tables**: for every key and every number of bits, the table on a trie
gives the values of `tableValue` -/
theorem tableValueT_eq (F : X → (X → β) → β) (bot : X → β) (key : X → ℕ) (d : ℕ)
    (xs : List X) : tableValueT F bot key d xs = tableValue F bot xs := by
  funext x
  exact congrFun (lookT_tableTrie F bot key d xs) x

end Table

/-! ### Linear systems given by list kernels -/

section Solve

variable {X Y : Type} {K V : Type} [Semiring K] [AddCommMonoid V] [Module K V]

/-- one step of the linear system, computed on the list -/
def linStepL (c : X → V) (k : FinKernel K X X) (x : X) (v : X → V) : V := c x + (k x).expect v

/-- **agreement: one step** (no law needed) -/
theorem linStepL_eq (c : X → V) (k : FinKernel K X X) : linStepL c k = linStep c k.toKern := by
  funext x v
  simp [linStepL, linStep, FinKernel.toKern, FinDist.expect_toFinsupp]

/-- the fuel recursion on the list is the reference solver of the denoted kernel (no law needed) -/
theorem rankFix_linStepL (rank : X → ℕ) (c : X → V) (k : FinKernel K X X) :
    rankFix rank (linStepL c k) 0 = linSolve rank c k.toKern := by
  rw [linStepL_eq]; rfl

/-- the rank law of the data: every listed transition of non-zero weight lowers the rank -/
def RankDecreasingL (rank : X → ℕ) (k : FinKernel K X X) : Prop :=
  ∀ x y, (k x).Charges y → rank y < rank x

/-- **agreement: rank law** (the law of the data implies the law of the denotation) -/
theorem RankDecreasingL.toKern {rank : X → ℕ} {k : FinKernel K X X} (h : RankDecreasingL rank k) :
    RankDecreasing rank k.toKern := fun x y hy => h x y (FinDist.charges_of_mem_support hy)

/-- Boolean checker of the rank law on a list of states -/
def rankDecreasingB [DecidableEq K] (xs : List X) (rank : X → ℕ) (k : FinKernel K X X) : Bool :=
  xs.all fun x => (k x).entries.all fun p => decide (p.2 ≠ 0 → rank p.1 < rank x)

theorem rankDecreasingB_iff [DecidableEq K] [Enum X] (rank : X → ℕ) (k : FinKernel K X X) :
    rankDecreasingB Enum.elems rank k = true ↔ RankDecreasingL rank k := by
  simp only [rankDecreasingB, RankDecreasingL, List.all_eq_true, decide_eq_true_eq,
    Enum.forall_mem, FinDist.Charges]
  exact ⟨fun h x y ⟨w, hw, h0⟩ => h x (y, w) hw h0, fun h x p hp h0 => h x p.1 ⟨p.2, hp, h0⟩⟩

/-- Boolean check for the table: every listed transition of non-zero weight from a listed state
goes to a state listed later and of lower rank -/
def linClosedB [DecidableEq X] [DecidableEq K] (rank : X → ℕ) (k : FinKernel K X X) : List X → Bool
  | [] => true
  | x :: xs =>
      ((k x).entries.all fun p => decide (p.2 ≠ 0 → p.1 ∈ xs ∧ rank p.1 < rank x)) &&
        linClosedB rank k xs

theorem readsBelow_of_linClosedB [DecidableEq X] [DecidableEq K] {rank : X → ℕ}
    {k : FinKernel K X X} (c : X → V) :
    ∀ xs, linClosedB rank k xs = true → ReadsBelow rank (linStepL c k) xs := by
  intro xs
  induction xs with
  | nil => intro _; trivial
  | cons a xs ih =>
    intro h
    simp only [linClosedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    refine ⟨fun v v' hv => ?_, ih h.2⟩
    unfold linStepL
    congr 1
    exact FinDist.expect_congr _ _ _ fun p hp hw => hv p.1 (h.1 p hp hw).1 (h.1 p hp hw).2

/-- the table evaluator of a linear system given by a list kernel -/
def linTable [DecidableEq X] (c : X → V) (k : FinKernel K X X) (xs : List X) (x : X) : V :=
  tableValue (linStepL c k) 0 xs x

/-- **Agreement lemma for linear systems**: after the Boolean check, the table computes the
reference solution of the denoted kernel at every listed state. -/
theorem linTable_eq [DecidableEq X] [DecidableEq K] {rank : X → ℕ} {k : FinKernel K X X}
    (c : X → V) (xs : List X) (h : linClosedB rank k xs = true) (x : X) (hx : x ∈ xs) :
    linTable c k xs x = linSolve rank c k.toKern x := by
  rw [linTable, tableValue_eq 0 xs (readsBelow_of_linClosedB c xs h) x hx, rankFix_linStepL]

/-- exact lumping for list data: the hypothesis is an equation between denotations of
pushforwards (decided by `FinDist.equivB` on concrete lists) -/
theorem linSolve_lump_toKern (p : X → Y) {rank : X → ℕ} {rank' : Y → ℕ} {k : FinKernel K X X}
    {k' : FinKernel K Y Y} (hk : RankDecreasingL rank k) (hk' : RankDecreasingL rank' k')
    (c' : Y → V) (hp : ∀ x, ((k x).map p).toFinsupp = (k' (p x)).toFinsupp) :
    linSolve rank (c' ∘ p) k.toKern = linSolve rank' c' k'.toKern ∘ p :=
  linSolve_lump p hk.toKern hk'.toKern c' fun x => by
    rw [FinKernel.toKern, ← FinDist.toFinsupp_map, hp]; rfl

/-! ### A recursively defined kernel that must evaluate exists twice

The first-arrival kernel on lists, and its agreement lemma through `rankFix_rel` (no law). -/

/-- list form of one step of the first-arrival kernel -/
def elimStepL (k : FinKernel K X X) (keep : X → Bool) (x : X) (kt : FinKernel K X X) :
    FinDist K X :=
  (k x).bind fun y => if keep y then FinDist.pure y else kt y

/-- list form of the first-arrival kernel -/
def elimKernelL (rank : X → ℕ) (k : FinKernel K X X) (keep : X → Bool) : FinKernel K X X :=
  rankFix rank (elimStepL k keep) fun _ => FinDist.zero

/-- **agreement: first-arrival kernel** -/
theorem elimKernelL_toFinsupp (rank : X → ℕ) (k : FinKernel K X X) (keep : X → Bool) (x : X) :
    (elimKernelL rank k keep x).toFinsupp
      = elimKernel rank k.toKern {y | keep y = false} x :=
  rankFix_rel (fun (l : FinDist K X) (m : Meas K X) => l.toFinsupp = m) rank (fun _ => rfl)
    (fun x v v' hv => by
      rw [elimStepL, elimStep, FinDist.toFinsupp_bind]
      congr 1
      funext y
      by_cases hy : keep y = true
      · simp [hy, FinDist.toFinsupp_pure]
      · simp [hy, hv]) x

end Solve

/-! ### The reachable states, in an order the table accepts (task 1.12; ruling 76)

`rankSearch succ rank key d x₀` runs one round for each rank from `rank x₀` down to `0`, a
structural recursion on the fuel `rank x₀ + 1`: it lists the pending states of that rank and adds
their successors not yet seen to the pending states.  The output is in decreasing rank by
construction, so there is no sort, and the kernel evaluates it.  The seen states are kept in a
trie of buckets (`d` bits of `key`), so a successor is tested against one bucket; with `d = 0`
the seen set is one list.  Proved: with the rank lowered by every successor step it lists exactly
the states reachable from `x₀` (`mem_rankSearch`), each once (`rankSearch_nodup`), and every
successor of a listed state later and of lower rank (`rankSearch_closed`). -/

section Reach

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
of that rank, and add their successors not seen before to the pending states (the rounds of a
search, not those of the Round domain) -/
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

/-- soundness: a property of the pending states that successors preserve holds for every
output -/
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

end Reach

end SafeAgents
