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

/-! ### The reachable states, in an order the table accepts (task 1.12)

`reach succ rank x₀` searches from `x₀` frontier by frontier; with the rank lowered by every
successor step it stops after at most `rank x₀ + 1` rounds, and its output is exactly the set of
states reachable from `x₀` (`mem_reach`).  `reachSorted` sorts it by decreasing rank, so that every
state comes before its successors.  Membership is tested in lists, so a round costs the product of
the sizes of the frontier's successors and of the states seen. -/

section Reach

variable {X : Type} [DecidableEq X] (succ : X → List X)

/-- one round of the search: the successors of the frontier not seen before -/
def reachNew (seen frontier : List X) : List X :=
  ((frontier.flatMap succ).filter fun y => decide (y ∉ seen)).dedup

/-- the search with fuel `n`, the states `seen` so far and the current frontier -/
def reachAux : ℕ → List X → List X → List X
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | n + 1, seen, y :: ys =>
      reachAux n (seen ++ reachNew succ seen (y :: ys)) (reachNew succ seen (y :: ys))

/-- the states reachable from `x₀` (each listed once) -/
def reach (rank : X → ℕ) (x₀ : X) : List X := reachAux succ (rank x₀ + 1) [x₀] [x₀]

/-- the states reachable from `x₀`, sorted by decreasing rank -/
def reachSorted (rank : X → ℕ) (x₀ : X) : List X :=
  (reach succ rank x₀).mergeSort fun a b => decide (rank b ≤ rank a)

theorem mem_reachNew {seen frontier : List X} {z : X} :
    z ∈ reachNew succ seen frontier ↔ (∃ y ∈ frontier, z ∈ succ y) ∧ z ∉ seen := by
  simp [reachNew, List.mem_dedup]

theorem subset_reachAux :
    ∀ n (seen frontier : List X), ∀ y ∈ seen, y ∈ reachAux succ n seen frontier
  | 0, _, _, _, hy => hy
  | _ + 1, _, [], _, hy => hy
  | n + 1, seen, y :: ys, z, hz => by
    unfold reachAux
    exact subset_reachAux n _ _ z (List.mem_append_left _ hz)

/-- soundness: a property of the seen states and the frontier that successors preserve holds for
every output -/
theorem reachAux_sound (P : X → Prop) (hP : ∀ y, P y → ∀ z ∈ succ y, P z) :
    ∀ n (seen frontier : List X), (∀ y ∈ seen, P y) → (∀ y ∈ frontier, P y) →
      ∀ y ∈ reachAux succ n seen frontier, P y
  | 0, _, _, hs, _ => hs
  | _ + 1, _, [], hs, _ => hs
  | n + 1, seen, y :: ys, hs, hf => by
    unfold reachAux
    have hnew : ∀ z ∈ reachNew succ seen (y :: ys), P z := fun z hz => by
      obtain ⟨⟨w, hw, hzw⟩, -⟩ := (mem_reachNew succ).1 hz
      exact hP w (hf w hw) z hzw
    exact reachAux_sound P hP n _ _
      (fun z hz => (List.mem_append.1 hz).elim (hs z) (hnew z)) hnew

variable {succ}

/-- closure: if the frontier is contained in the seen states, every seen state off the frontier
has its successors seen, and the frontier lies below the fuel in rank, the output is closed under
successors -/
theorem reachAux_closed {rank : X → ℕ} (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) :
    ∀ n (seen frontier : List X), (∀ y ∈ frontier, y ∈ seen) →
      (∀ y ∈ seen, y ∉ frontier → ∀ z ∈ succ y, z ∈ seen) → (∀ y ∈ frontier, rank y < n) →
      ∀ y ∈ reachAux succ n seen frontier, ∀ z ∈ succ y, z ∈ reachAux succ n seen frontier
  | 0, _, [], _, hcl, _ => fun y hy z hz => hcl y hy (List.not_mem_nil) z hz
  | 0, _, w :: _, _, _, hr => absurd (hr w List.mem_cons_self) (Nat.not_lt_zero _)
  | _ + 1, _, [], _, hcl, _ => fun y hy z hz => hcl y hy (List.not_mem_nil) z hz
  | n + 1, seen, w :: ws, hfs, hcl, hr => by
    unfold reachAux
    set new := reachNew succ seen (w :: ws)
    refine reachAux_closed hs n _ _ (fun z hz => List.mem_append_right _ hz) ?_ ?_
    · intro y hy hyn z hz
      rcases List.mem_append.1 hy with hy | hy
      · by_cases hyf : y ∈ w :: ws
        · by_cases hzs : z ∈ seen
          · exact List.mem_append_left _ hzs
          · exact List.mem_append_right _ ((mem_reachNew succ).2 ⟨⟨y, hyf, hz⟩, hzs⟩)
        · exact List.mem_append_left _ (hcl y hy hyf z hz)
      · exact absurd hy hyn
    · intro z hz
      obtain ⟨⟨y, hy, hzy⟩, -⟩ := (mem_reachNew succ).1 hz
      have := hs y z hzy
      have := hr y hy
      omega

/-- **the search lists exactly the reachable states** -/
theorem mem_reach {rank : X → ℕ} (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (x₀ y : X) :
    y ∈ reach succ rank x₀ ↔ Relation.ReflTransGen (fun a b => b ∈ succ a) x₀ y := by
  constructor
  · exact reachAux_sound succ (Relation.ReflTransGen (fun a b => b ∈ succ a) x₀)
      (fun _ hy _ hz => hy.tail hz) _ _ _
      (fun _ h => List.mem_singleton.1 h ▸ Relation.ReflTransGen.refl)
      (fun _ h => List.mem_singleton.1 h ▸ Relation.ReflTransGen.refl) y
  · intro h
    induction h with
    | refl => exact subset_reachAux succ _ _ _ x₀ List.mem_cons_self
    | tail _ hbc ih =>
      exact reachAux_closed hs _ [x₀] [x₀] (fun _ h => h)
        (fun _ h hn => absurd h hn) (fun _ h => List.mem_singleton.1 h ▸ Nat.lt_succ_self _)
        _ ih _ hbc

theorem reach_closed {rank : X → ℕ} (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (x₀ : X) :
    ∀ y ∈ reach succ rank x₀, ∀ z ∈ succ y, z ∈ reach succ rank x₀ :=
  reachAux_closed hs _ [x₀] [x₀] (fun _ h => h) (fun _ h hn => absurd h hn)
    (fun _ h => List.mem_singleton.1 h ▸ Nat.lt_succ_self _)

theorem mem_reachSorted {rank : X → ℕ} (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (x₀ y : X) :
    y ∈ reachSorted succ rank x₀ ↔ Relation.ReflTransGen (fun a b => b ∈ succ a) x₀ y := by
  rw [reachSorted, List.mem_mergeSort, mem_reach hs]

theorem reachSorted_closed {rank : X → ℕ} (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (x₀ : X) :
    ∀ y ∈ reachSorted succ rank x₀, ∀ z ∈ succ y, z ∈ reachSorted succ rank x₀ := by
  simp only [reachSorted, List.mem_mergeSort]
  exact reach_closed hs x₀

theorem reachSorted_pairwise (rank : X → ℕ) (x₀ : X) :
    (reachSorted succ rank x₀).Pairwise fun a b => rank b ≤ rank a := by
  have := List.pairwise_mergeSort (le := fun a b => decide (rank b ≤ rank a))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) (reach succ rank x₀)
  exact this.imp fun h => by simpa using h

omit [DecidableEq X] in
/-- a list sorted by decreasing rank and closed under rank-lowering successors lists every
successor of a state after it -/
theorem sorted_closed_tail {rank : X → ℕ} (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) :
    ∀ (L : List X), L.Pairwise (fun a b => rank b ≤ rank a) → (∀ y ∈ L, ∀ z ∈ succ y, z ∈ L) →
      ∀ (a : X) (xs : List X), L = a :: xs → (∀ z ∈ succ a, z ∈ xs) ∧
        (∀ y ∈ xs, ∀ z ∈ succ y, z ∈ xs) ∧ xs.Pairwise (fun a b => rank b ≤ rank a) := by
  rintro L hP hcl a xs rfl
  obtain ⟨hle, hP'⟩ := List.pairwise_cons.1 hP
  have hne : ∀ y ∈ a :: xs, ∀ z ∈ succ y, z ≠ a := fun y hy z hz hza => by
    have h1 := hs y z hz
    rcases List.mem_cons.1 hy with rfl | hy
    · subst hza; omega
    · have := hle y hy; subst hza; omega
  refine ⟨fun z hz => ?_, fun y hy z hz => ?_, hP'⟩
  · exact (List.mem_cons.1 (hcl a List.mem_cons_self z hz)).resolve_left
      (hne a List.mem_cons_self z hz)
  · exact (List.mem_cons.1 (hcl y (List.mem_cons_of_mem _ hy) z hz)).resolve_left
      (hne y (List.mem_cons_of_mem _ hy) z hz)

end Reach

end SafeAgents
