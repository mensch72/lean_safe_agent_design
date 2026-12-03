import Mathlib

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-!
# Aggregation functions of Hiller, Israel and Heitzig (PRIMA 2022, Section 4)

Aggregators combine the member contributions along a path into outcome responsibility.  We
state them as functions `List K → K` on finite lists (the order of a list is the order of the
decisions; (AAT) asks for invariance under permutations).  The axioms quantify over lists with
entries in `[0,1]` (`Agg.In01`); as in the paper, a list has at least one entry (`n ≥ 1`) and
for (NE0) the shortened list is nonempty (`n ≥ 2`, the paper's `agg` being undefined on the
empty list).

Aggregators: `Agg.sum`, `Agg.avg`, `Agg.max` (`0` on the empty list) and the modified product
`Agg.mprod l = 1 − Π (1 − x)`.

Axioms: (01B) `Agg.B01`, (BSM⁺) `Agg.BSMplus`, (BSM>) `Agg.BSMgt`, (LIN) `Agg.LIN`,
(AN1) `Agg.AN1`, (NE0) `Agg.NE0`, (SIP) `Agg.SIP`, (AAT) `Agg.AAT`, (RED) `Agg.RED`.

Verdicts (every ordered field `K`):

| | 01B | BSM⁺ | BSM> | LIN | AN1 | NE0 | SIP | AAT | RED |
|---|---|---|---|---|---|---|---|---|---|
| sum | ✗ | ✓ | ✓ | ✓ | ✗ | ✓ | ✗ | ✓ | ✓ |
| avg | ✓ | ✗ | ✓ | ✓ | ✗ | ✗ | ✓ | ✓ | ✓ |
| max | ✓ | ✗ | ✗ | ✗ | ✓ | ✓ | ✓ | ✓ | ✓ |
| mprod | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✗ | ✓ | ✓ |

Three cells differ from the paper's Table 3: (01B) for the sum (the table says ✓, the text ✗;
✗ is right), (LIN) for the average (the lemma says ✗, its proof and the table ✓; ✓ is right),
(NE0) for the maximum (the lemma and the table say ✗, the proof "clear by definition"; with
`n ≥ 2` it holds).
-/

namespace Responsibility

namespace Agg

variable (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the sum -/
def sum (l : List K) : K := l.sum
/-- the average (`0` on the empty list) -/
def avg (l : List K) : K := l.sum / l.length
/-- the maximum (`0` on the empty list) -/
def max (l : List K) : K := l.foldr Max.max 0
/-- the modified product `1 − Π (1 − x)` -/
def mprod (l : List K) : K := 1 - (l.map fun x => 1 - x).prod

variable {K}

/-- all entries lie in `[0,1]` -/
def In01 (l : List K) : Prop := ∀ x ∈ l, 0 ≤ x ∧ x ≤ 1

variable (f : List K → K)

/-- (01B) values in `[0,1]` -/
def B01 : Prop := ∀ l : List K, l ≠ [] → In01 l → 0 ≤ f l ∧ f l ≤ 1

/-- (BSM⁺) bounded strict monotonicity under adding nonzero entries -/
def BSMplus : Prop :=
  ∀ l : List K, l ≠ [] → In01 l → ∀ x : K, 0 < x → x ≤ 1 → f l = 1 ∨ f l < f (l ++ [x])

/-- (BSM>) bounded strict monotonicity under increasing an entry -/
def BSMgt : Prop :=
  ∀ l : List K, In01 l → ∀ (j : ℕ) (hj : j < l.length) (x : K), l[j] < x → x ≤ 1 →
    f l = 1 ∨ f l < f (l.set j x)

/-- (BSM) both forms of bounded strict monotonicity -/
def BSM : Prop := BSMplus f ∧ BSMgt f

/-- (LIN) affine in each entry -/
def LIN : Prop :=
  ∀ l : List K, In01 l → ∀ j < l.length, ∃ a b : K, ∀ x : K, 0 ≤ x → x ≤ 1 →
    f (l.set j x) = a * x + b

/-- (AN1) `1` is an annihilator -/
def AN1 : Prop := ∀ l : List K, In01 l → (1 : K) ∈ l → f l = 1

/-- (NE0) `0` is a neutral element (the shortened list being nonempty) -/
def NE0 : Prop :=
  ∀ l : List K, In01 l → ∀ (j : ℕ) (hj : j < l.length), l[j] = 0 → l.eraseIdx j ≠ [] →
    f l = f (l.eraseIdx j)

/-- (SIP) strong idempotency -/
def SIP : Prop :=
  ∀ l : List K, l ≠ [] → In01 l → ∀ k : ℕ, 1 ≤ k → f (List.replicate k l).flatten = f l

/-- (AAT) anonymity with respect to agents and time -/
def AAT : Prop := ∀ l l' : List K, In01 l → l.Perm l' → f l = f l'

/-- (RED) reducibility -/
def RED : Prop := ∀ l : List K, l ≠ [] → In01 l → (f l = 0 ↔ ∀ x ∈ l, x = 0)

/-! ### Helpers -/

theorem In01.cons {x : K} {l : List K} (h : In01 (x :: l)) : In01 l :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem In01.perm {l l' : List K} (h : In01 l) (hp : l.Perm l') : In01 l' :=
  fun y hy => h y (hp.symm.subset hy)

theorem In01.eraseIdx {l : List K} (h : In01 l) (j : ℕ) : In01 (l.eraseIdx j) :=
  fun y hy => h y (List.mem_of_mem_eraseIdx hy)

theorem In01.getElem {l : List K} (h : In01 l) {j : ℕ} (hj : j < l.length) :
    0 ≤ l[j] ∧ l[j] ≤ 1 := h _ (List.getElem_mem hj)

theorem prod_one_sub_bounds : ∀ l : List K, In01 l →
    0 ≤ (l.map fun x => 1 - x).prod ∧ (l.map fun x => 1 - x).prod ≤ 1
  | [], _ => by simp
  | x :: l, h => by
      obtain ⟨h0, h1⟩ := prod_one_sub_bounds l h.cons
      obtain ⟨hx0, hx1⟩ := h x List.mem_cons_self
      simp only [List.map_cons, List.prod_cons]
      exact ⟨mul_nonneg (by linarith) h0, by nlinarith⟩

theorem fmax_nonneg : ∀ l : List K, 0 ≤ l.foldr Max.max 0
  | [] => le_rfl
  | x :: l => le_max_of_le_right (fmax_nonneg l)

theorem le_fmax {l : List K} {x : K} (hx : x ∈ l) : x ≤ l.foldr Max.max 0 := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hx)

theorem fmax_le {l : List K} {c : K} (hc : 0 ≤ c) (h : ∀ x ∈ l, x ≤ c) : l.foldr Max.max 0 ≤ c := by
  induction l with
  | nil => exact hc
  | cons y l ih =>
    exact max_le (h y List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem fmax_eq_of_mem_iff {l l' : List K} (h : ∀ x, x ∈ l ↔ x ∈ l') :
    l.foldr Max.max 0 = l'.foldr Max.max 0 :=
  le_antisymm (fmax_le (fmax_nonneg l') fun x hx => le_fmax ((h x).1 hx))
    (fmax_le (fmax_nonneg l) fun x hx => le_fmax ((h x).2 hx))

theorem sum_eq_zero_iff' : ∀ {l : List K}, (∀ x ∈ l, 0 ≤ x) → (l.sum = 0 ↔ ∀ x ∈ l, x = 0)
  | [], _ => by simp
  | x :: l, h => by
      have hx := h x List.mem_cons_self
      have hl : ∀ y ∈ l, 0 ≤ y := fun y hy => h y (List.mem_cons_of_mem _ hy)
      rw [List.sum_cons, add_eq_zero_iff_of_nonneg hx (List.sum_nonneg hl), sum_eq_zero_iff' hl]
      simp

/-! ### Permutation invariance (AAT) -/

theorem sum_perm {l l' : List K} (h : l.Perm l') : sum K l = sum K l' := h.sum_eq
theorem avg_perm {l l' : List K} (h : l.Perm l') : avg K l = avg K l' := by
  unfold avg; rw [h.sum_eq, h.length_eq]
theorem max_perm {l l' : List K} (h : l.Perm l') : max K l = max K l' :=
  fmax_eq_of_mem_iff fun _ => h.mem_iff
theorem mprod_perm {l l' : List K} (h : l.Perm l') : mprod K l = mprod K l' := by
  unfold mprod; rw [(h.map _).prod_eq]

theorem AggSum_AAT : AAT (sum K) := fun _ _ _ h => sum_perm h
theorem AggAvg_AAT : AAT (avg K) := fun _ _ _ h => avg_perm h
theorem AggMax_AAT : AAT (max K) := fun _ _ _ h => max_perm h
theorem AggMprod_AAT : AAT (mprod K) := fun _ _ _ h => mprod_perm h

/-! ### Values at a modified entry -/

theorem perm_set {l : List K} {j : ℕ} (hj : j < l.length) (x : K) :
    (l.set j x).Perm (x :: l.eraseIdx j) := List.set_perm_cons_eraseIdx hj x

theorem perm_get {l : List K} {j : ℕ} (hj : j < l.length) :
    l.Perm (l[j] :: l.eraseIdx j) := (List.getElem_cons_eraseIdx_perm hj).symm

theorem length_eraseIdx' {l : List K} {j : ℕ} (hj : j < l.length) :
    ((l.eraseIdx j).length : K) + 1 = l.length := by
  rw [List.length_eraseIdx_of_lt hj]
  have : 1 ≤ l.length := by omega
  push_cast [Nat.cast_sub this]
  ring

/-! ### The sum -/

theorem AggSum_not_B01 : ¬ B01 (sum K) := by
  intro h
  have := (h [1, 1] (by simp) (by intro x hx; simp at hx; subst hx; norm_num)).2
  simp [sum] at this
  try norm_num at this

theorem AggSum_BSMplus : BSMplus (sum K) := fun l _ _ x hx _ =>
  Or.inr (by simp [sum, List.sum_append]; exact hx)

theorem AggSum_BSMgt : BSMgt (sum K) := by
  intro l _ j hj x hx _
  right
  rw [sum_perm (perm_get hj), sum_perm (perm_set hj x)]
  simp only [sum, List.sum_cons]
  linarith

theorem AggSum_LIN : LIN (sum K) := by
  intro l _ j hj
  refine ⟨1, (l.eraseIdx j).sum, fun x _ _ => ?_⟩
  rw [sum_perm (perm_set hj x)]
  simp [sum]

theorem AggSum_not_AN1 : ¬ AN1 (sum K) := by
  intro h
  have := h [1, 1] (by intro x hx; simp at hx; subst hx; norm_num) (by simp)
  simp [sum] at this
  try norm_num at this

theorem AggSum_NE0 : NE0 (sum K) := by
  intro l _ j hj h0 _
  rw [sum_perm (perm_get hj), h0]
  simp [sum]

theorem AggSum_not_SIP : ¬ SIP (sum K) := by
  intro h
  have := h [1] (by simp) (by intro x hx; simp at hx; subst hx; norm_num) 2 (by norm_num)
  simp [sum, List.replicate] at this
  try norm_num at this

theorem AggSum_RED : RED (sum K) := fun l _ h =>
  sum_eq_zero_iff' fun x hx => (h x hx).1

/-! ### The average -/

theorem avg_cons (x : K) (l : List K) : avg K (x :: l) = (x + l.sum) / ((l.length : K) + 1) := by
  simp [avg]

theorem AggAvg_B01 : B01 (avg K) := by
  intro l hl h
  have hn : (0 : K) < l.length := by exact_mod_cast List.length_pos_of_ne_nil hl
  have h0 : 0 ≤ l.sum := List.sum_nonneg fun x hx => (h x hx).1
  have h1 : l.sum ≤ l.length := by
    have := List.sum_le_sum (f := fun x : K => x) (g := fun _ => (1 : K)) (l := l)
      fun x hx => (h x hx).2
    simpa using this
  unfold avg
  exact ⟨div_nonneg h0 hn.le, (div_le_one hn).2 h1⟩

theorem AggAvg_not_BSMplus : ¬ BSMplus (avg K) := by
  intro h
  rcases h [1 / 2] (by simp) (by intro x hx; simp at hx; subst hx; norm_num) (1 / 4)
    (by norm_num) (by norm_num) with e | e
  · simp [avg] at e
    try norm_num at e
  · simp [avg] at e
    try norm_num at e

theorem AggAvg_BSMgt : BSMgt (avg K) := by
  intro l _ j hj x hx _
  right
  rw [avg_perm (perm_get hj), avg_perm (perm_set hj x), avg_cons, avg_cons]
  have hn : (0 : K) < ((l.eraseIdx j).length : K) + 1 := by positivity
  exact div_lt_div_of_pos_right (by linarith) hn

theorem AggAvg_LIN : LIN (avg K) := by
  intro l _ j hj
  refine ⟨1 / (((l.eraseIdx j).length : K) + 1), (l.eraseIdx j).sum / (((l.eraseIdx j).length : K) + 1),
    fun x _ _ => ?_⟩
  rw [avg_perm (perm_set hj x), avg_cons]
  ring

theorem AggAvg_not_AN1 : ¬ AN1 (avg K) := by
  intro h
  have := h [1, 0] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) (by simp)
  simp [avg] at this
  try norm_num at this

theorem AggAvg_not_NE0 : ¬ NE0 (avg K) := by
  intro h
  have := h [1, 0] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) 1
    (by simp) (by simp) (by simp)
  simp [avg, List.eraseIdx] at this
  try norm_num at this

theorem AggAvg_SIP : SIP (avg K) := by
  intro l hl _ k hk
  have hk' : (k : K) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [avg, List.sum_flatten, List.map_replicate, List.sum_replicate, List.length_flatten,
    nsmul_eq_mul, Nat.cast_mul]
  push_cast
  rw [mul_div_mul_left _ _ hk']

theorem AggAvg_RED : RED (avg K) := by
  intro l hl h
  have hn : (l.length : K) ≠ 0 := by exact_mod_cast (List.length_pos_of_ne_nil hl).ne'
  unfold avg
  rw [div_eq_zero_iff, or_iff_left hn]
  exact sum_eq_zero_iff' fun x hx => (h x hx).1

/-! ### The maximum -/

theorem AggMax_B01 : B01 (max K) := fun l _ h =>
  ⟨fmax_nonneg l, fmax_le zero_le_one fun x hx => (h x hx).2⟩

theorem AggMax_not_BSMplus : ¬ BSMplus (max K) := by
  intro h
  rcases h [1 / 2] (by simp) (by intro x hx; simp at hx; subst hx; norm_num) (1 / 4)
    (by norm_num) (by norm_num) with e | e
  · simp [max] at e
    try norm_num at e
  · simp [max] at e
    try norm_num at e

theorem AggMax_not_BSMgt : ¬ BSMgt (max K) := by
  intro h
  rcases h [1 / 4, 1 / 2] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num) 0
    (by simp) (1 / 3) (by simp; norm_num) (by norm_num) with e | e
  · simp [max] at e
    try norm_num at e
  · simp [max] at e
    try norm_num at e

theorem AggMax_not_LIN : ¬ LIN (max K) := by
  intro h
  obtain ⟨a, b, hab⟩ := h [0, 1 / 2] (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> norm_num)
    0 (by simp)
  have e0 := hab 0 le_rfl zero_le_one
  have e1 := hab (1 / 2) (by norm_num) (by norm_num)
  have e2 := hab 1 zero_le_one le_rfl
  simp [max] at e0 e1 e2
  try norm_num at e0 e1 e2
  linarith

theorem AggMax_AN1 : AN1 (max K) := fun l h h1 =>
  le_antisymm (fmax_le zero_le_one fun x hx => (h x hx).2) (le_fmax h1)

theorem AggMax_NE0 : NE0 (max K) := by
  intro l _ j hj h0 _
  rw [max_perm (perm_get hj), h0]
  simp only [max, List.foldr_cons]
  exact max_eq_right (fmax_nonneg _)

theorem AggMax_SIP : SIP (max K) := by
  intro l hl _ k hk
  refine fmax_eq_of_mem_iff fun x => ?_
  simp only [List.mem_flatten, List.mem_replicate]
  constructor
  · rintro ⟨l', ⟨-, rfl⟩, hx⟩; exact hx
  · intro hx; exact ⟨l, ⟨by omega, rfl⟩, hx⟩

theorem AggMax_RED : RED (max K) := by
  intro l _ h
  constructor
  · intro e x hx
    exact le_antisymm (e ▸ le_fmax hx) (h x hx).1
  · intro hz
    exact le_antisymm (fmax_le le_rfl fun x hx => (hz x hx).le) (fmax_nonneg l)

/-! ### The modified product -/

theorem mprod_cons (x : K) (l : List K) :
    mprod K (x :: l) = 1 - (1 - x) * (l.map fun y => 1 - y).prod := by
  simp [mprod]

theorem AggMprod_B01 : B01 (mprod K) := by
  intro l _ h
  obtain ⟨h0, h1⟩ := prod_one_sub_bounds l h
  unfold mprod
  constructor <;> linarith

theorem AggMprod_BSMplus : BSMplus (mprod K) := by
  intro l _ h x hx _
  by_cases e : mprod K l = 1
  · exact Or.inl e
  · right
    have hP : 0 < (l.map fun y => 1 - y).prod := by
      rcases (prod_one_sub_bounds l h).1.lt_or_eq with h' | h'
      · exact h'
      · exact absurd (by unfold mprod; rw [← h', sub_zero]) e
    unfold mprod
    rw [List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    nlinarith

theorem AggMprod_BSMgt : BSMgt (mprod K) := by
  intro l h j hj x hx _
  by_cases e : mprod K l = 1
  · exact Or.inl e
  · right
    rw [mprod_perm (perm_get hj)] at e ⊢
    rw [mprod_perm (perm_set hj x), mprod_cons, mprod_cons]
    rw [mprod_cons] at e
    have hE := (prod_one_sub_bounds _ (h.eraseIdx j)).1
    have hE' : 0 < ((l.eraseIdx j).map fun y => 1 - y).prod := by
      rcases hE.lt_or_eq with h' | h'
      · exact h'
      · exact absurd (by rw [← h', mul_zero, sub_zero]) e
    nlinarith

theorem AggMprod_LIN : LIN (mprod K) := by
  intro l _ j hj
  refine ⟨((l.eraseIdx j).map fun y => 1 - y).prod, 1 - ((l.eraseIdx j).map fun y => 1 - y).prod,
    fun x _ _ => ?_⟩
  rw [mprod_perm (perm_set hj x), mprod_cons]
  ring

theorem AggMprod_AN1 : AN1 (mprod K) := by
  intro l _ h1
  unfold mprod
  rw [List.prod_eq_zero (List.mem_map.2 ⟨1, h1, sub_self 1⟩), sub_zero]

theorem AggMprod_NE0 : NE0 (mprod K) := by
  intro l _ j hj h0 _
  rw [mprod_perm (perm_get hj), h0, mprod_cons]
  simp [mprod]

theorem AggMprod_not_SIP : ¬ SIP (mprod K) := by
  intro h
  have := h [1 / 2] (by simp) (by intro x hx; simp at hx; subst hx; norm_num) 2 (by norm_num)
  simp [mprod, List.replicate] at this
  try norm_num at this

theorem prod_eq_one_iff : ∀ l : List K, In01 l →
    ((l.map fun x => 1 - x).prod = 1 ↔ ∀ x ∈ l, x = 0)
  | [], _ => by simp
  | x :: l, h => by
      obtain ⟨h0, h1⟩ := prod_one_sub_bounds l h.cons
      obtain ⟨hx0, hx1⟩ := h x List.mem_cons_self
      have ih := prod_eq_one_iff l h.cons
      simp only [List.map_cons, List.prod_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · intro e
        have hx : x = 0 := by nlinarith
        subst hx
        exact ⟨rfl, ih.1 (by linarith)⟩
      · rintro ⟨rfl, hl⟩
        rw [ih.2 hl]; ring

theorem AggMprod_RED : RED (mprod K) := by
  intro l _ h
  rw [← prod_eq_one_iff l h]
  unfold mprod
  constructor <;> intro e <;> linarith

end Agg

end Responsibility
