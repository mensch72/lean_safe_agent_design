import SafeAgents.Core.Fin

/-!
# Trial: the table by layers, the check with a mask of keys, the listing by layers (task 2.17)

The specification is `notes/design-examples.md`, Section 9 (the remedy of task 2.17).  The core
is not changed.  Three evaluators for large models, each with its agreement lemma:

* **The table by layers** `layerValue rank key d F bot xs`: the listed states grouped in runs of
  equal rank, each run a keyed trie (`KeyTrie`, a binary trie on the low `d` bits of a natural key
  with a list at each leaf).  A lookup of `y` goes to the runs of rank `rank y` and there to the
  bucket of `key y`.  `layerValue_eq_tableValue`: it equals `tableValue` **with no condition**, for
  every rank, key, depth and list; so `Staged.table_eq` and the metrics' `*_eq_table` lemmas carry
  over by rewriting (`Staged.layer_eq`).
* **The check with a mask of keys** `closedKB G key xs`: `closedB` with the membership in the tail
  replaced by a bit of the natural number `keyMask key xs`.  `closedKB_eq_closedB`: equal to
  `closedB` for an injective key.  The exact check `closedLB` (membership by the table by layers
  of the tail) needs no condition (`closedLB_eq_closedB`).
* **The listing by layers** `reachLayers succ rank key x₀`: the states reachable from `x₀`, layer
  by layer down the rank, by structural recursion on a fuel; duplicates removed by the mask of
  keys.  Sound, sorted by decreasing rank and without repetitions with no condition; complete and
  closed under successors under the rank law and for an injective key (`mem_reachLayers`,
  `closedB_reachableLayers`).  The exact listing `reachLayersExact` removes duplicates by states
  and needs the rank law only.

The kernel evaluates all of them; the measured figures are in Section 9.7 of the note.
-/

namespace SafeAgents

/-! ### Keyed tries -/

/-- a binary trie on the low bits of a natural key, with a list (bucket) at each leaf -/
inductive KeyTrie (α : Type) : Type where
  | empty : KeyTrie α
  | leaf (bucket : List α) : KeyTrie α
  | node (l r : KeyTrie α) : KeyTrie α

namespace KeyTrie

variable {α : Type}

/-- the list at a leaf (empty elsewhere) -/
def bucket : KeyTrie α → List α
  | leaf b => b
  | _ => []

/-- the left subtrie (empty at a leaf) -/
def left : KeyTrie α → KeyTrie α
  | node l _ => l
  | _ => empty

/-- the right subtrie (empty at a leaf) -/
def right : KeyTrie α → KeyTrie α
  | node _ r => r
  | _ => empty

/-- the bucket of the key `k` at depth `d` -/
def find : ℕ → ℕ → KeyTrie α → List α
  | 0, _, t => t.bucket
  | d + 1, k, t => if k % 2 = 0 then find d (k / 2) t.left else find d (k / 2) t.right

/-- the trie with `a` put in front of the bucket of the key `k` at depth `d` -/
def insert : ℕ → ℕ → α → KeyTrie α → KeyTrie α
  | 0, _, a, t => leaf (a :: t.bucket)
  | d + 1, k, a, t =>
      if k % 2 = 0 then node (insert d (k / 2) a t.left) t.right
      else node t.left (insert d (k / 2) a t.right)

theorem find_empty : ∀ (d k : ℕ), find d k (empty : KeyTrie α) = []
  | 0, _ => rfl
  | d + 1, k => by by_cases h : k % 2 = 0 <;> simp [find, h, left, right, find_empty d]

/-- after inserting `a` at `k`, the bucket of `k` is `a` followed by the old one -/
theorem find_insert_self : ∀ (d k : ℕ) (a : α) (t : KeyTrie α),
    find d k (insert d k a t) = a :: find d k t
  | 0, _, _, _ => rfl
  | d + 1, k, a, t => by
    by_cases h : k % 2 = 0
    · simp [find, insert, h, left, find_insert_self d]
    · simp [find, insert, h, right, find_insert_self d]

/-- after inserting `a` at `k`, the bucket of any key is `a` followed by the old one, or the old
one -/
theorem find_insert : ∀ (d k k' : ℕ) (a : α) (t : KeyTrie α),
    find d k' (insert d k a t) = a :: find d k' t ∨ find d k' (insert d k a t) = find d k' t
  | 0, _, _, _, _ => Or.inl rfl
  | d + 1, k, k', a, t => by
    by_cases h : k % 2 = 0 <;> by_cases h' : k' % 2 = 0
    · simpa [find, insert, h, h', left] using find_insert d (k / 2) (k' / 2) a t.left
    · simp [find, insert, h, h', right]
    · simp [find, insert, h, h', left]
    · simpa [find, insert, h, h', right] using find_insert d (k / 2) (k' / 2) a t.right

end KeyTrie

/-! ### The table by layers -/

section Layers

variable {X β : Type} [DecidableEq X] (rank key : X → ℕ) (d : ℕ)

/-- look `y` up in a table by layers, a list of runs `(r, trie)`: in each run of rank `rank y`
the bucket of `key y` is searched for `y`; runs of other ranks are skipped; if no run holds `y`,
the default `bot y` -/
def layerLook (bot : X → β) : List (ℕ × KeyTrie (X × β)) → X → β
  | [], y => bot y
  | r :: t, y =>
      bif (rank y).beq r.1 then
        (match (r.2.find d (key y)).find? (fun e => decide (e.1 = y)) with
         | some e => e.2
         | none => layerLook bot t y)
      else layerLook bot t y

/-- the table by layers of the listed states, filled from the end of the list as `tableFix` is:
the value of `x` is `F x` of the lookup in the table of the tail; `x` joins the first run if it
has its rank, and opens a run otherwise -/
def layerFix (F : X → (X → β) → β) (bot : X → β) : List X → List (ℕ × KeyTrie (X × β))
  | [] => []
  | x :: xs =>
      let e := (x, F x (layerLook rank key d bot (layerFix F bot xs)))
      match layerFix F bot xs with
      | [] => [(rank x, KeyTrie.empty.insert d (key x) e)]
      | r :: t => bif (rank x).beq r.1 then (r.1, r.2.insert d (key x) e) :: t
          else (rank x, KeyTrie.empty.insert d (key x) e) :: r :: t

/-- **the table by layers**: the value of `x` read from the table by layers of `xs` -/
def layerValue (F : X → (X → β) → β) (bot : X → β) (xs : List X) (x : X) : β :=
  layerLook rank key d bot (layerFix rank key d F bot xs) x

omit [DecidableEq X] in
private theorem find?_insert [DecidableEq X] (t : KeyTrie (X × β)) (x y : X) (v : β) :
    ((t.insert d (key x) (x, v)).find d (key y)).find? (fun e => decide (e.1 = y))
      = if x = y then some (x, v) else (t.find d (key y)).find? (fun e => decide (e.1 = y)) := by
  by_cases hxy : x = y
  · subst hxy; simp [KeyTrie.find_insert_self]
  · rcases KeyTrie.find_insert d (key x) (key y) (x, v) t with h | h <;> simp [h, hxy]

theorem layerLook_layerFix (F : X → (X → β) → β) (bot : X → β) :
    ∀ xs, layerLook rank key d bot (layerFix rank key d F bot xs) = lookupD bot (tableFix F bot xs)
  | [] => by funext y; simp [layerFix, layerLook, tableFix, lookupD]
  | x :: xs => by
    have ih := layerLook_layerFix F bot xs
    funext y
    simp only [layerFix, tableFix, lookupD]
    rw [ih]
    generalize layerFix rank key d F bot xs = T at ih
    cases T with
    | nil =>
      by_cases hxy : x = y
      · subst hxy; simp [layerLook, find?_insert]
      · have : y ≠ x := fun h => hxy h.symm
        simp [layerLook, find?_insert, KeyTrie.find_empty, hxy, this, ← ih]
    | cons r t =>
      have ihy := congrFun ih y
      by_cases hxy : x = y
      · subst hxy
        by_cases hr : (rank x).beq r.1 = true <;> simp [layerLook, find?_insert, hr]
      · have hyx : y ≠ x := fun h => hxy h.symm
        rw [ite_eq_right_iff.2 fun h => absurd h hyx, ← ihy]
        by_cases hr : (rank x).beq r.1 = true
        · simp only [hr, Bool.cond_true, layerLook]
          by_cases hy : (rank y).beq r.1 = true <;> simp [hy, find?_insert, hxy]
        · simp only [Bool.not_eq_true] at hr
          simp only [hr, Bool.cond_false]
          conv_lhs => unfold layerLook
          by_cases hy : (rank y).beq (rank x) = true <;>
            simp [hy, find?_insert, hxy, KeyTrie.find_empty]

/-- **Agreement lemma of the table by layers**: it is the table evaluator, with no condition on
the rank, the key, the depth or the list -/
theorem layerValue_eq_tableValue (F : X → (X → β) → β) (bot : X → β) (xs : List X) :
    layerValue rank key d F bot xs = tableValue F bot xs :=
  layerLook_layerFix rank key d F bot xs

/-- the table by layers computes the recursion on the rank at every listed state, under the
condition of the table evaluator (`ReadsBelow`) -/
theorem layerValue_eq {F : X → (X → β) → β} (bot : X → β) (xs : List X)
    (h : ReadsBelow rank F xs) (x : X) (hx : x ∈ xs) :
    layerValue rank key d F bot xs x = rankFix rank F bot x := by
  rw [layerValue_eq_tableValue, tableValue_eq bot xs h x hx]

end Layers

/-! ### Masks of keys -/

section Mask

variable {X : Type} (key : X → ℕ)

/-- the natural number with the bit `key x` set for every listed `x` -/
def keyMask : List X → ℕ
  | [] => 0
  | x :: xs => keyMask xs ||| (1 <<< key x)

theorem testBit_keyMask (xs : List X) (k : ℕ) :
    (keyMask key xs).testBit k = true ↔ ∃ x ∈ xs, key x = k := by
  induction xs with
  | nil => simp [keyMask]
  | cons x xs ih =>
    rw [keyMask, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, ih,
      decide_eq_true_iff]
    simp only [List.mem_cons, exists_eq_or_imp]
    exact or_comm

theorem testBit_keyMask_iff [DecidableEq X] (hkey : Function.Injective key) (xs : List X) (y : X) :
    (keyMask key xs).testBit (key y) = true ↔ y ∈ xs := by
  rw [testBit_keyMask]
  exact ⟨fun ⟨x, hx, h⟩ => hkey h ▸ hx, fun h => ⟨y, h, rfl⟩⟩

end Mask

/-! ### The listing by layers -/

section Listing

variable {X : Type} (succ : X → List X) (rank : X → ℕ)

/-- the states of `ys` whose key is neither in the mask `m` nor the key of a state kept before
them (the first occurrence of each key) -/
def dedupKey (key : X → ℕ) : ℕ → List X → List X
  | _, [] => []
  | m, y :: ys =>
      bif m.testBit (key y) then dedupKey key m ys else y :: dedupKey key (m ||| (1 <<< key y)) ys

/-- the states of `ys` not in `kept` and not equal to a state kept before them -/
def dedupState [DecidableEq X] : List X → List X → List X
  | _, [] => []
  | kept, y :: ys => if y ∈ kept then dedupState kept ys else y :: dedupState (y :: kept) ys

/-- layer by layer down the rank, with a way `dd` to remove duplicates: with fuel `n + 1`, the
pending states of rank `n` by `dd`, followed by the same for fuel `n` from the pending states of
rank below `n` and the successors of those just listed -/
def layersWith (dd : List X → List X) : ℕ → List X → List X
  | 0, _ => []
  | n + 1, pending =>
      let cur := dd (pending.filter fun y => (rank y).beq n)
      cur ++ layersWith dd n ((pending.filter fun y => (rank y).blt n) ++ cur.flatMap succ)

/-- the listing by layers with duplicates removed by the mask of keys -/
def layersFrom (key : X → ℕ) : ℕ → List X → List X := layersWith succ rank (dedupKey key 0)

/-- **the states reachable from `x₀`, layer by layer down the rank** (duplicates removed by the
keys) -/
def reachLayers (key : X → ℕ) (x₀ : X) : List X := layersFrom succ rank key (rank x₀ + 1) [x₀]

/-- the states reachable from `x₀`, layer by layer, with duplicates removed by states -/
def reachLayersExact [DecidableEq X] (x₀ : X) : List X :=
  layersWith succ rank (dedupState []) (rank x₀ + 1) [x₀]

section Dedup

variable (key : X → ℕ)

theorem mem_of_mem_dedupKey : ∀ (m : ℕ) (ys : List X) (y : X), y ∈ dedupKey key m ys → y ∈ ys
  | _, [], _, h => h
  | m, z :: ys, y, h => by
    unfold dedupKey at h
    cases hb : m.testBit (key z) <;> simp only [hb, Bool.cond_false, Bool.cond_true] at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupKey _ ys y h)
    · exact List.mem_cons_of_mem _ (mem_of_mem_dedupKey m ys y h)

/-- the kept states have distinct keys, not in the mask -/
theorem dedupKey_keys : ∀ (m : ℕ) (ys : List X),
    (∀ y ∈ dedupKey key m ys, m.testBit (key y) = false) ∧ (dedupKey key m ys).Nodup
  | _, [] => by simp [dedupKey]
  | m, z :: ys => by
    unfold dedupKey
    cases hb : m.testBit (key z)
    · obtain ⟨h1, h2⟩ := dedupKey_keys (m ||| (1 <<< key z)) ys
      have hb' : ∀ y ∈ dedupKey key (m ||| (1 <<< key z)) ys,
          m.testBit (key y) = false ∧ key z ≠ key y := fun y hy => by
        have := h1 y hy
        simp only [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_false_iff,
          decide_eq_false_iff_not] at this
        exact this
      simp only [Bool.cond_false, List.mem_cons, forall_eq_or_imp, List.nodup_cons]
      exact ⟨⟨hb, fun y hy => (hb' y hy).1⟩,
        fun hz => (hb' z hz).2 rfl, h2⟩
    · simpa [hb] using dedupKey_keys m ys

/-- for an injective key, `dedupKey` keeps every state whose key is not in the mask -/
theorem mem_dedupKey (hkey : Function.Injective key) :
    ∀ (m : ℕ) (ys : List X) (y : X), y ∈ ys → m.testBit (key y) = false → y ∈ dedupKey key m ys
  | _, [], _, h, _ => h
  | m, z :: ys, y, h, hy => by
    unfold dedupKey
    cases hb : m.testBit (key z)
    · simp only [Bool.cond_false, List.mem_cons]
      by_cases hyz : y = z
      · exact Or.inl hyz
      · refine Or.inr (mem_dedupKey hkey _ ys y ((List.mem_cons.1 h).resolve_left hyz) ?_)
        have : key z ≠ key y := fun h => hyz (hkey h).symm
        simp [Nat.testBit_or, Nat.one_shiftLeft, hy, this]
    · simp only [Bool.cond_true]
      have hyz : y ≠ z := by rintro rfl; rw [hy] at hb; exact absurd hb (by simp)
      exact mem_dedupKey hkey m ys y ((List.mem_cons.1 h).resolve_left hyz) hy

variable [DecidableEq X]

theorem dedupState_spec : ∀ (kept ys : List X),
    (∀ y, y ∈ dedupState kept ys ↔ y ∈ ys ∧ y ∉ kept) ∧ (dedupState kept ys).Nodup
  | _, [] => by simp [dedupState]
  | kept, z :: ys => by
    unfold dedupState
    by_cases hz : z ∈ kept
    · obtain ⟨h1, h2⟩ := dedupState_spec kept ys
      simp only [hz, ite_true, h2, and_true]
      intro y
      rw [h1, List.mem_cons]
      constructor
      · exact fun ⟨h, h'⟩ => ⟨Or.inr h, h'⟩
      · rintro ⟨rfl | h, h'⟩
        · exact absurd hz h'
        · exact ⟨h, h'⟩
    · obtain ⟨h1, h2⟩ := dedupState_spec (z :: kept) ys
      simp only [hz, ite_false, List.nodup_cons, h2, and_true]
      refine ⟨fun y => ?_, fun h => ((h1 z).1 h).2 List.mem_cons_self⟩
      rw [List.mem_cons, h1, List.mem_cons, List.mem_cons, not_or]
      constructor
      · rintro (rfl | ⟨h, h', h''⟩)
        · exact ⟨Or.inl rfl, hz⟩
        · exact ⟨Or.inr h, h''⟩
      · rintro ⟨rfl | h, h'⟩
        · exact Or.inl rfl
        · by_cases hyz : y = z
          · exact Or.inl hyz
          · exact Or.inr ⟨h, hyz, h'⟩

end Dedup

section LayersWith

variable {succ rank} {dd : List X → List X}

theorem rank_of_mem_layersWith (hsub : ∀ l, ∀ y ∈ dd l, y ∈ l) :
    ∀ n (p : List X), ∀ y ∈ layersWith succ rank dd n p, rank y < n
  | 0, _, _, h => by simp [layersWith] at h
  | n + 1, p, y, h => by
    simp only [layersWith, List.mem_append] at h
    rcases h with h | h
    · have := List.of_mem_filter (hsub _ y h)
      simp only [Nat.beq_eq] at this
      omega
    · have := rank_of_mem_layersWith hsub n _ y h
      omega

theorem layersWith_pairwise (hsub : ∀ l, ∀ y ∈ dd l, y ∈ l) :
    ∀ n (p : List X), (layersWith succ rank dd n p).Pairwise fun a b => rank b ≤ rank a
  | 0, _ => by simp [layersWith]
  | n + 1, p => by
    have hcur : ∀ y ∈ dd (p.filter fun y => (rank y).beq n), rank y = n := fun y hy => by
      simpa using List.of_mem_filter (hsub _ y hy)
    simp only [layersWith]
    refine List.pairwise_append.2 ⟨?_, layersWith_pairwise hsub n _, fun a ha b hb => ?_⟩
    · exact List.pairwise_of_forall_mem_list fun a ha b hb => by rw [hcur a ha, hcur b hb]
    · have := rank_of_mem_layersWith hsub n _ b hb
      rw [hcur a ha]; omega

theorem layersWith_nodup (hsub : ∀ l, ∀ y ∈ dd l, y ∈ l) (hnd : ∀ l, (dd l).Nodup) :
    ∀ n (p : List X), (layersWith succ rank dd n p).Nodup
  | 0, _ => by simp [layersWith]
  | n + 1, p => by
    simp only [layersWith]
    refine List.nodup_append.2 ⟨hnd _, layersWith_nodup hsub hnd n _, fun a ha b hb hab => ?_⟩
    have h1 : rank a = n := by simpa using List.of_mem_filter (hsub _ a ha)
    have h2 := rank_of_mem_layersWith hsub n _ b hb
    subst hab; omega

/-- soundness: a property of the pending states that successors preserve holds for every listed
state -/
theorem layersWith_sound (hsub : ∀ l, ∀ y ∈ dd l, y ∈ l) (P : X → Prop)
    (hP : ∀ y, P y → ∀ z ∈ succ y, P z) :
    ∀ n (p : List X), (∀ y ∈ p, P y) → ∀ y ∈ layersWith succ rank dd n p, P y
  | 0, _, _, _, h => by simp [layersWith] at h
  | n + 1, p, hp, y, h => by
    simp only [layersWith, List.mem_append] at h
    have hcur : ∀ y ∈ dd (p.filter fun y => (rank y).beq n), P y :=
      fun y hy => hp y (List.mem_of_mem_filter (hsub _ y hy))
    rcases h with h | h
    · exact hcur y h
    · refine layersWith_sound hsub P hP n _ (fun z hz => ?_) y h
      rcases List.mem_append.1 hz with hz | hz
      · exact hp z (List.mem_of_mem_filter hz)
      · obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.1 hz
        exact hP w (hcur w hw) z hzw

variable (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (hsub : ∀ l, ∀ y ∈ dd l, y ∈ l)
  (hcomp : ∀ l, ∀ y ∈ l, y ∈ dd l)
include hs hsub hcomp

omit hcomp in
/-- the pending states of the next round lie below its fuel -/
private theorem next_rank (n : ℕ) (p : List X) :
    ∀ z ∈ (p.filter fun y => (rank y).blt n) ++
      (dd (p.filter fun y => (rank y).beq n)).flatMap succ, rank z < n := fun z hz => by
  rcases List.mem_append.1 hz with hz | hz
  · simpa using List.of_mem_filter hz
  · obtain ⟨w, hw, hzw⟩ := List.mem_flatMap.1 hz
    have h1 : rank w = n := by simpa using List.of_mem_filter (hsub _ w hw)
    have := hs w z hzw
    omega

/-- coverage: every pending state below the fuel is listed -/
theorem mem_layersWith :
    ∀ n (p : List X), (∀ y ∈ p, rank y < n) → ∀ y ∈ p, y ∈ layersWith succ rank dd n p
  | 0, _, hp, y, hy => absurd (hp y hy) (Nat.not_lt_zero _)
  | n + 1, p, hp, y, hy => by
    simp only [layersWith, List.mem_append]
    by_cases hr : rank y = n
    · exact Or.inl (hcomp _ y (List.mem_filter.2 ⟨hy, by simpa using hr⟩))
    · have : rank y < n := by have := hp y hy; omega
      exact Or.inr (mem_layersWith n _ (next_rank hs hsub n p) y
        (List.mem_append_left _ (List.mem_filter.2 ⟨hy, by simpa using this⟩)))

/-- closure: the listing is closed under successors -/
theorem layersWith_closed :
    ∀ n (p : List X), (∀ y ∈ p, rank y < n) →
      ∀ y ∈ layersWith succ rank dd n p, ∀ z ∈ succ y, z ∈ layersWith succ rank dd n p
  | 0, _, _, _, h, _, _ => by simp [layersWith] at h
  | n + 1, p, hp, y, hy, z, hz => by
    simp only [layersWith, List.mem_append] at hy ⊢
    refine Or.inr ?_
    rcases hy with hy | hy
    · exact mem_layersWith hs hsub hcomp n _ (next_rank hs hsub n p) z
        (List.mem_append_right _ (List.mem_flatMap.2 ⟨y, hy, hz⟩))
    · exact layersWith_closed n _ (next_rank hs hsub n p) y hy z hz

end LayersWith

section Reach

variable {succ rank}

private theorem dedupKey_sub (key : X → ℕ) : ∀ l, ∀ y ∈ dedupKey key 0 l, y ∈ l :=
  fun l y => mem_of_mem_dedupKey key 0 l y

theorem reachLayers_pairwise (key : X → ℕ) (x₀ : X) :
    (reachLayers succ rank key x₀).Pairwise fun a b => rank b ≤ rank a :=
  layersWith_pairwise (dedupKey_sub key) _ _

theorem reachLayers_nodup (key : X → ℕ) (x₀ : X) : (reachLayers succ rank key x₀).Nodup :=
  layersWith_nodup (dedupKey_sub key) (fun l => (dedupKey_keys key 0 l).2) _ _

theorem start_mem_reachLayers (key : X → ℕ) (x₀ : X) : x₀ ∈ reachLayers succ rank key x₀ := by
  simp [reachLayers, layersFrom, layersWith, dedupKey]

/-- every listed state is reachable from `x₀` -/
theorem reachLayers_sound (key : X → ℕ) (x₀ y : X) (h : y ∈ reachLayers succ rank key x₀) :
    Relation.ReflTransGen (fun a b => b ∈ succ a) x₀ y :=
  layersWith_sound (dedupKey_sub key) _ (fun _ hy _ hz => hy.tail hz) _ _
    (fun _ h => List.mem_singleton.1 h ▸ Relation.ReflTransGen.refl) y h

variable (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) {key : X → ℕ} (hkey : Function.Injective key)
include hs hkey

/-- under the rank law and for an injective key, every successor of a listed state is listed -/
theorem reachLayers_closed (x₀ : X) :
    ∀ y ∈ reachLayers succ rank key x₀, ∀ z ∈ succ y, z ∈ reachLayers succ rank key x₀ :=
  layersWith_closed hs (dedupKey_sub key)
    (fun l y hy => mem_dedupKey key hkey 0 l y hy (Nat.zero_testBit _)) _ _
    (fun _ h => List.mem_singleton.1 h ▸ Nat.lt_succ_self _)

/-- **the listing holds exactly the reachable states** (rank law, injective key) -/
theorem mem_reachLayers (x₀ y : X) :
    y ∈ reachLayers succ rank key x₀ ↔ Relation.ReflTransGen (fun a b => b ∈ succ a) x₀ y := by
  refine ⟨reachLayers_sound key x₀ y, fun h => ?_⟩
  induction h with
  | refl => exact start_mem_reachLayers key x₀
  | tail _ hbc ih => exact reachLayers_closed hs hkey x₀ _ ih _ hbc

end Reach

section ReachExact

variable {succ rank} [DecidableEq X]

private theorem dedupState_sub : ∀ l, ∀ y ∈ dedupState ([] : List X) l, y ∈ l :=
  fun l y h => (((dedupState_spec ([] : List X) l).1 y).1 h).1

theorem reachLayersExact_pairwise (x₀ : X) :
    (reachLayersExact succ rank x₀).Pairwise fun a b => rank b ≤ rank a :=
  layersWith_pairwise dedupState_sub _ _

theorem reachLayersExact_nodup (x₀ : X) : (reachLayersExact succ rank x₀).Nodup :=
  layersWith_nodup dedupState_sub (fun l => (dedupState_spec [] l).2) _ _

/-- **the exact listing holds exactly the reachable states** (rank law only) -/
theorem mem_reachLayersExact (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (x₀ y : X) :
    y ∈ reachLayersExact succ rank x₀ ↔ Relation.ReflTransGen (fun a b => b ∈ succ a) x₀ y := by
  have hcomp : ∀ l, ∀ y ∈ l, y ∈ dedupState ([] : List X) l :=
    fun l y hy => ((dedupState_spec [] l).1 y).2 ⟨hy, List.not_mem_nil⟩
  have hp : ∀ y ∈ [x₀], rank y < rank x₀ + 1 :=
    fun _ h => List.mem_singleton.1 h ▸ Nat.lt_succ_self _
  refine ⟨layersWith_sound dedupState_sub _ (fun _ hy _ hz => hy.tail hz) _ _
    (fun _ h => List.mem_singleton.1 h ▸ Relation.ReflTransGen.refl) y, fun h => ?_⟩
  induction h with
  | refl => exact mem_layersWith hs dedupState_sub hcomp _ _ hp x₀ List.mem_cons_self
  | tail _ hbc ih => exact layersWith_closed hs dedupState_sub hcomp _ _ hp _ ih _ hbc

theorem reachLayersExact_closed (hs : ∀ x, ∀ y ∈ succ x, rank y < rank x) (x₀ : X) :
    ∀ y ∈ reachLayersExact succ rank x₀, ∀ z ∈ succ y, z ∈ reachLayersExact succ rank x₀ :=
  fun y hy z hz => (mem_reachLayersExact hs x₀ z).2
    (((mem_reachLayersExact hs x₀ y).1 hy).tail hz)

end ReachExact

end Listing

/-! ### Game forms: the checks, the listings, the table on them -/

namespace EventGameForm

variable {S : GameSig} {X K D : Type} [Zero K] [DecidableEq K] [DecidableEq X]

/-- **the check with a mask of keys**: `closedB` with the membership in the tail replaced by a bit
of the mask of the keys of the tail -/
def closedKB (G : EventGameForm S X K D) (key : X → ℕ) : List X → Bool
  | [] => true
  | x :: xs =>
      ((G.moves x).all fun m =>
        (keyMask key xs).testBit (key m.dst) && decide (G.rank m.dst < G.rank x)) &&
        closedKB G key xs

/-- **Agreement lemma of the check with a mask**: for an injective key it is `closedB` -/
theorem closedKB_eq_closedB (G : EventGameForm S X K D) {key : X → ℕ}
    (hkey : Function.Injective key) : ∀ xs, G.closedKB key xs = G.closedB xs
  | [] => rfl
  | x :: xs => by
    simp only [closedKB, closedB, closedKB_eq_closedB G hkey xs]
    congr 1
    congr 1
    funext m
    rw [Bool.eq_iff_iff]
    simp [testBit_keyMask_iff key hkey]

/-- membership in the tail, by the table by layers of the tail with values in `Bool` -/
def layerMem (rank key : X → ℕ) (d : ℕ) (xs : List X) (y : X) : Bool :=
  layerValue rank key d (fun _ _ => true) (fun _ => false) xs y

theorem layerMem_iff (rank key : X → ℕ) (d : ℕ) (xs : List X) (y : X) :
    layerMem rank key d xs y = true ↔ y ∈ xs := by
  rw [layerMem, layerValue_eq_tableValue, tableValue]
  induction xs with
  | nil => simp [tableFix, lookupD]
  | cons x xs ih => by_cases h : y = x <;> simp [tableFix, lookupD, h, ih]

/-- **the exact check**: `closedB` with the membership in the tail decided by the table by layers
of the tail (any key, any depth) -/
def closedLB (G : EventGameForm S X K D) (key : X → ℕ) (d : ℕ) : List X → Bool
  | [] => true
  | x :: xs =>
      ((G.moves x).all fun m =>
        layerMem G.rank key d xs m.dst && decide (G.rank m.dst < G.rank x)) && closedLB G key d xs

/-- the exact check is `closedB`, with no condition -/
theorem closedLB_eq_closedB (G : EventGameForm S X K D) (key : X → ℕ) (d : ℕ) :
    ∀ xs, G.closedLB key d xs = G.closedB xs
  | [] => rfl
  | x :: xs => by
    simp only [closedLB, closedB, closedLB_eq_closedB G key d xs]
    congr 1
    congr 1
    funext m
    rw [Bool.eq_iff_iff]
    simp [layerMem_iff]

/-- the table by layers computes every local staged recursion at every listed state, after the
check of the table -/
theorem Staged.layer_eq {G : EventGameForm S X K D} {β γ δ : Type} {T : Staged G β γ δ}
    (hT : T.Local) (key : X → ℕ) (d : ℕ) (bot : X → β) (xs : List X) (h : G.closedB xs = true)
    (x : X) (hx : x ∈ xs) : layerValue G.rank key d T.step bot xs x = T.value bot x := by
  rw [layerValue_eq_tableValue]
  exact Staged.table_eq hT bot xs h x hx

/-- **the states reachable from `x₀`, layer by layer** (duplicates removed by the keys) -/
def reachableLayers (G : EventGameForm S X K D) (key : X → ℕ) (x₀ : X) : List X :=
  reachLayers G.succStates G.rank key x₀

/-- the states reachable from `x₀`, layer by layer, duplicates removed by states -/
def reachableLayersExact (G : EventGameForm S X K D) (x₀ : X) : List X :=
  reachLayersExact G.succStates G.rank x₀

omit [DecidableEq X] in
private theorem succ_eq (G : EventGameForm S X K D) : (fun a b => b ∈ G.succStates a) = G.Succ := by
  funext a b; exact propext (G.mem_succStates a b)

omit [DecidableEq X] in
theorem mem_reachableLayers {G : EventGameForm S X K D} (hG : G.RankLaw) {key : X → ℕ}
    (hkey : Function.Injective key) (x₀ y : X) :
    y ∈ G.reachableLayers key x₀ ↔ Relation.ReflTransGen G.Succ x₀ y := by
  rw [reachableLayers, mem_reachLayers (G.succStates_rank hG) hkey, succ_eq]

/-- **the listing by layers passes the check of the table** (rank law, injective key) -/
theorem closedB_reachableLayers {G : EventGameForm S X K D} (hG : G.RankLaw) {key : X → ℕ}
    (hkey : Function.Injective key) (x₀ : X) : G.closedB (G.reachableLayers key x₀) = true :=
  closedB_of_sorted hG _ (reachLayers_pairwise key x₀)
    (reachLayers_closed (G.succStates_rank hG) hkey x₀)

/-- the exact listing passes the check of the table (rank law only) -/
theorem closedB_reachableLayersExact {G : EventGameForm S X K D} (hG : G.RankLaw) (x₀ : X) :
    G.closedB (G.reachableLayersExact x₀) = true :=
  closedB_of_sorted hG _ (reachLayersExact_pairwise x₀)
    (reachLayersExact_closed (G.succStates_rank hG) x₀)

/-- on the listing by layers, the table by layers computes every local staged recursion at every
reachable state, with no check by the kernel -/
theorem Staged.layer_eq_reachable {G : EventGameForm S X K D} (hG : G.RankLaw) {key : X → ℕ}
    (hkey : Function.Injective key) (d : ℕ) {β γ δ : Type} {T : Staged G β γ δ} (hT : T.Local)
    (bot : X → β) (x₀ x : X) (hx : Relation.ReflTransGen G.Succ x₀ x) :
    layerValue G.rank key d T.step bot (G.reachableLayers key x₀) x = T.value bot x :=
  Staged.layer_eq hT key d bot _ (closedB_reachableLayers hG hkey x₀) x
    ((mem_reachableLayers hG hkey x₀ x).2 hx)

end EventGameForm

end SafeAgents
