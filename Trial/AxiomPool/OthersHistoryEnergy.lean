import Trial.AxiomPool.OthersPotentialMeanPayoff
import Trial.AxiomPool.OthersProfileEnergy

/-!
# Energy games against history-dependent opponents

For a fixed memoryless Max strategy, a finite path is a list of state/action
pairs.  At Max states the action is forced to be the strategy action; at Min
states every valid action is allowed.  Thus these paths are exactly the finite
prefixes of plays against arbitrary history-dependent Min strategies.

The main development proves a uniform-credit criterion by deleting closed
subwalks.  No memoryless-response restriction is made.
-/

namespace SafeAgents.Others.HistoryEnergy

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy

variable {S A : Type*}

/-- A finite path following the fixed memoryless Max strategy `σ`.
The state stored in each pair is checked against the actual current state. -/
def ValidPath (G : Arena S A) (σ : S → A) : S → List (S × A) → Prop
  | _s, [] => True
  | s, (t, a) :: l =>
      t = s ∧ G.valid s a ∧ (G.owner s = .max → a = σ s) ∧
        ValidPath G σ (G.step s a) l

/-- The state reached by following a list of actions from `s`. -/
def endState (G : Arena S A) : S → List (S × A) → S
  | s, [] => s
  | s, (_t, a) :: l => endState G (G.step s a) l

/-- The total reward along a finite path. -/
def pathWeight (G : Arena S A) : S → List (S × A) → ℝ
  | _s, [] => 0
  | s, (_t, a) :: l => G.reward s a + pathWeight G (G.step s a) l

@[simp] theorem validPath_nil (G : Arena S A) (σ : S → A) (s : S) :
    ValidPath G σ s [] := by
  simp [ValidPath]

@[simp] theorem endState_nil (G : Arena S A) (s : S) :
    endState G s [] = s := by
  rfl

@[simp] theorem pathWeight_nil (G : Arena S A) (s : S) :
    pathWeight G s [] = 0 := by
  rfl

@[simp] theorem validPath_cons (G : Arena S A) (σ : S → A) (s t : S) (a : A)
    (l : List (S × A)) :
    ValidPath G σ s ((t, a) :: l) ↔
      t = s ∧ G.valid s a ∧ (G.owner s = .max → a = σ s) ∧
        ValidPath G σ (G.step s a) l := by
  rfl

@[simp] theorem endState_cons (G : Arena S A) (s t : S) (a : A)
    (l : List (S × A)) :
    endState G s ((t, a) :: l) = endState G (G.step s a) l := by
  rfl

@[simp] theorem pathWeight_cons (G : Arena S A) (s t : S) (a : A)
    (l : List (S × A)) :
    pathWeight G s ((t, a) :: l) = G.reward s a + pathWeight G (G.step s a) l := by
  rfl

/-- Concatenation of valid finite paths. -/
theorem validPath_append (G : Arena S A) (σ : S → A) (s : S)
    (l₁ l₂ : List (S × A)) :
    ValidPath G σ s (l₁ ++ l₂) ↔
      ValidPath G σ s l₁ ∧ ValidPath G σ (endState G s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [List.cons_append, validPath_cons, endState_cons]
      rw [ih]
      tauto

@[simp] theorem endState_append (G : Arena S A) (s : S)
    (l₁ l₂ : List (S × A)) :
    endState G s (l₁ ++ l₂) = endState G (endState G s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [List.cons_append, endState_cons]
      exact ih (G.step s a)

@[simp] theorem pathWeight_append (G : Arena S A) (s : S)
    (l₁ l₂ : List (S × A)) :
    pathWeight G s (l₁ ++ l₂) =
      pathWeight G s l₁ + pathWeight G (endState G s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [List.cons_append, pathWeight_cons, endState_cons]
      rw [ih]
      ring

/-- A prefix of a valid path is valid. -/
theorem validPath_take (G : Arena S A) (σ : S → A) {s : S} {l : List (S × A)}
    (hl : ValidPath G σ s l) (n : ℕ) : ValidPath G σ s (l.take n) := by
  have h := (validPath_append G σ s (l.take n) (l.drop n)).mp (by
    simpa only [List.take_append_drop] using hl)
  exact h.1

/-- A suffix of a valid path is valid from the state reached by its prefix. -/
theorem validPath_drop (G : Arena S A) (σ : S → A) {s : S} {l : List (S × A)}
    (hl : ValidPath G σ s l) (n : ℕ) :
    ValidPath G σ (endState G s (l.take n)) (l.drop n) := by
  have h := (validPath_append G σ s (l.take n) (l.drop n)).mp (by
    simpa only [List.take_append_drop] using hl)
  exact h.2

/-- Repeat the state at two prefix lengths `i < j`: split the path into a
prefix, a nonempty closed segment, and a suffix, and delete that segment. -/
theorem exists_shorter_path_of_repeat (G : Arena S A) (σ : S → A)
    {s : S} {l : List (S × A)} (hl : ValidPath G σ s l)
    {i j : ℕ} (hij : i < j) (hj : j ≤ l.length)
    (heq : endState G s (l.take i) = endState G s (l.take j)) :
    ∃ p c r : List (S × A),
      ValidPath G σ s p ∧
      ValidPath G σ (endState G s p) c ∧
      endState G (endState G s p) c = endState G s p ∧
      c ≠ [] ∧
      ValidPath G σ s r ∧
      r.length < l.length ∧
      pathWeight G s l =
        pathWeight G s r + pathWeight G (endState G s p) c ∧
      r.length + c.length = l.length ∧
      endState G s r = endState G s l ∧
      r = l.take i ++ l.drop j := by
  have hi : i ≤ l.length := by omega
  have htake : l.take j = l.take i ++ (l.drop i).take (j - i) := by
    calc
      l.take j = l.take (i + (j - i)) := by congr 2 <;> omega
      _ = l.take i ++ (l.drop i).take (j - i) := List.take_add
  have hsplit : l = l.take i ++ (l.drop i).take (j - i) ++ l.drop j := by
    calc
      l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
      _ = l.take i ++ (l.drop i).take (j - i) ++ l.drop j := by
        rw [htake, List.append_assoc]
  have hp : ValidPath G σ s (l.take i) := validPath_take G σ hl i
  have hc : ValidPath G σ (endState G s (l.take i)) ((l.drop i).take (j - i)) :=
    validPath_take G σ (validPath_drop G σ hl i) (j - i)
  have hq : ValidPath G σ (endState G s (l.take i)) (l.drop j) := by
    have h := validPath_drop G σ hl j
    rwa [← heq] at h
  have hendtake : endState G s (l.take j) =
      endState G (endState G s (l.take i)) ((l.drop i).take (j - i)) := by
    rw [htake, endState_append]
  have hclosed : endState G (endState G s (l.take i)) ((l.drop i).take (j - i)) =
      endState G s (l.take i) := hendtake.symm.trans heq.symm
  have hclen : 0 < ((l.drop i).take (j - i)).length := by
    simp only [List.length_take, List.length_drop]
    omega
  have hcne : (l.drop i).take (j - i) ≠ [] := by
    intro h
    rw [h] at hclen
    simp at hclen
  have hr : ValidPath G σ s (l.take i ++ l.drop j) :=
    (validPath_append G σ s _ _).mpr ⟨hp, hq⟩
  have hrl : (l.take i ++ l.drop j).length < l.length := by
    have hlen := congrArg List.length hsplit
    simp only [List.length_append, List.length_take, List.length_drop] at hlen ⊢
    omega
  refine ⟨l.take i, (l.drop i).take (j - i), l.take i ++ l.drop j,
    hp, hc, hclosed, hcne, hr, hrl, ?_, ?_, ?_, rfl⟩
  have hweightq : pathWeight G (endState G s (l.take j)) (l.drop j) =
      pathWeight G (endState G s (l.take i)) (l.drop j) := by
    rw [heq]
  calc
    pathWeight G s l = pathWeight G s
        (l.take i ++ (l.drop i).take (j - i) ++ l.drop j) :=
      congrArg (pathWeight G s) hsplit
    _ = pathWeight G s (l.take i ++ l.drop j) +
        pathWeight G (endState G s (l.take i)) ((l.drop i).take (j - i)) := by
      simp only [pathWeight_append]
      rw [← htake, hweightq]
      ring
  have hlen := congrArg List.length hsplit
  simp only [List.length_append, List.length_take, List.length_drop] at hlen ⊢
  omega
  calc
    endState G s (l.take i ++ l.drop j) =
        endState G (endState G s (l.take i)) (l.drop j) := by
      rw [endState_append]
    _ = endState G s (l.take i ++ (l.drop i).take (j - i) ++ l.drop j) := by
      symm
      simp only [endState_append, hclosed]
    _ = endState G s l := (congrArg (endState G s) hsplit).symm

/-- A nonempty closed walk at `t`, together with a valid prefix reaching it
from `s`.  The walk need not be simple; this is the closed-walk form of the
cycle hypothesis. -/
def ReachableClosedWalk (G : Arena S A) (σ : S → A) (s t : S)
    (c : List (S × A)) : Prop :=
  ∃ p : List (S × A), ValidPath G σ s p ∧ endState G s p = t ∧
    ValidPath G σ t c ∧ c ≠ [] ∧ endState G t c = t

/-- Every reachable nonempty closed walk has nonnegative weight. -/
def AllReachableClosedWalksNonNeg (G : Arena S A) (σ : S → A) (s : S) : Prop :=
  ∀ t c, ReachableClosedWalk G σ s t c → 0 ≤ pathWeight G t c

/-- A bound on every edge reward gives a lower bound proportional to path
length. -/
theorem neg_length_mul_le_pathWeight (G : Arena S A) (σ : S → A)
    (B : ℝ) (hB : ∀ s a, |G.reward s a| ≤ B)
    {s : S} {l : List (S × A)} (hl : ValidPath G σ s l) :
    -(l.length : ℝ) * B ≤ pathWeight G s l := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      rw [validPath_cons] at hl
      obtain ⟨hts, ha, hσ, hl⟩ := hl
      subst t
      rw [pathWeight_cons, List.length_cons]
      have hreward : -B ≤ G.reward s a := (abs_le.mp (hB s a)).1
      calc
        -((l.length + 1 : ℕ) : ℝ) * B =
            (-B) + (-(l.length : ℝ) * B) := by push_cast; ring
        _ ≤ G.reward s a + pathWeight G (G.step s a) l :=
          add_le_add hreward (ih hl)

/-- Strong-induction form of the uniform lower bound. -/
theorem neg_card_mul_le_pathWeight_aux [Fintype S] (G : Arena S A) (σ : S → A)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ s a, |G.reward s a| ≤ B) (n : ℕ) :
    ∀ {s : S} {l : List (S × A)}, l.length = n →
      AllReachableClosedWalksNonNeg G σ s → ValidPath G σ s l →
      -(Fintype.card S : ℝ) * B ≤ pathWeight G s l := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro s l hlen hcycles hl
      by_cases hn : n ≤ Fintype.card S
      · have hshort := neg_length_mul_le_pathWeight G σ B hB hl
        rw [hlen] at hshort
        have hcast : (n : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hn
        have hmul := mul_le_mul_of_nonneg_right hcast hB0
        linarith
      · have hncard : Fintype.card S < n := by omega
        let f : Fin (n + 1) → S := fun i => endState G s (l.take i.val)
        have hcard : Fintype.card S < Fintype.card (Fin (n + 1)) := by
          simp only [Fintype.card_fin]
          omega
        obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
        have hdelete : ∀ {a b : Fin (n + 1)}, a.val < b.val → f a = f b →
            -(Fintype.card S : ℝ) * B ≤ pathWeight G s l := by
          intro a b hab heqab
          have hb : b.val ≤ l.length := by
            have := b.isLt
            omega
          have heq' : endState G s (l.take a.val) = endState G s (l.take b.val) := by
            simpa only [f] using heqab
          obtain ⟨p, c, r, hp, hc, hclosed, hcne, hr, hrl, hweight, _, _, _⟩ :=
            exists_shorter_path_of_repeat G σ hl hab hb heq'
          have hreach : ReachableClosedWalk G σ s (endState G s p) c :=
            ⟨p, hp, rfl, hc, hcne, hclosed⟩
          have hcnonneg : 0 ≤ pathWeight G (endState G s p) c :=
            hcycles _ _ hreach
          have hrn : r.length < n := by omega
          have hir := ih r.length hrn (s := s) (l := r) rfl hcycles hr
          rw [hweight]
          linarith
        have hvalne : i.val ≠ j.val := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hvalne with hij | hji
        · exact hdelete hij heq
        · exact hdelete hji heq.symm

/-- **Explicit finite credit bound from closed-walk nonnegativity.**  Every
valid finite path has weight at least `-card S * B`, where `B` bounds all
absolute edge rewards. -/
theorem neg_card_mul_le_pathWeight [Fintype S] (G : Arena S A) (σ : S → A)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ s a, |G.reward s a| ≤ B)
    {s : S} (hcycles : AllReachableClosedWalksNonNeg G σ s)
    {l : List (S × A)} (hl : ValidPath G σ s l) :
    -(Fintype.card S : ℝ) * B ≤ pathWeight G s l := by
  exact neg_card_mul_le_pathWeight_aux G σ B hB0 hB l.length rfl hcycles hl

/-- A credit is safe on every finite path following `σ`. -/
def PathSafe (G : Arena S A) (σ : S → A) (s : S) (c : ℝ) : Prop :=
  ∀ l : List (S × A), ValidPath G σ s l → 0 ≤ c + pathWeight G s l

/-- `q` consecutive copies of a finite walk. -/
def repeatWalk (c : List (S × A)) : ℕ → List (S × A)
  | 0 => []
  | q + 1 => c ++ repeatWalk c q

@[simp] theorem repeatWalk_zero (c : List (S × A)) :
    repeatWalk c 0 = [] := by
  rfl

@[simp] theorem repeatWalk_succ (c : List (S × A)) (q : ℕ) :
    repeatWalk c (q + 1) = c ++ repeatWalk c q := by
  rfl

/-- Repeating a closed valid walk preserves validity and its endpoint. -/
theorem validPath_repeatWalk_and_endState (G : Arena S A) (σ : S → A)
    {t : S} {c : List (S × A)} (hc : ValidPath G σ t c)
    (hclosed : endState G t c = t) (q : ℕ) :
    ValidPath G σ t (repeatWalk c q) ∧ endState G t (repeatWalk c q) = t := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [repeatWalk_succ, validPath_append, endState_append, hclosed]
      exact ⟨⟨hc, ih.1⟩, ih.2⟩

/-- The weight of `q` copies of a closed walk is `q` times its weight. -/
theorem pathWeight_repeatWalk (G : Arena S A) {t : S} {c : List (S × A)}
    (hclosed : endState G t c = t) (q : ℕ) :
    pathWeight G t (repeatWalk c q) = (q : ℝ) * pathWeight G t c := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [repeatWalk_succ, pathWeight_append, hclosed, ih]
      push_cast
      ring

@[simp] theorem length_repeatWalk (c : List (S × A)) (q : ℕ) :
    (repeatWalk c q).length = q * c.length := by
  induction q with
  | zero => simp
  | succ q ih =>
      rw [repeatWalk_succ, List.length_append, ih, Nat.succ_mul]
      omega

/-- A negative reachable closed walk refutes every finite-path credit. -/
theorem allReachableClosedWalksNonNeg_of_pathSafe (G : Arena S A) (σ : S → A)
    {s : S} {c : ℝ} (hsafe : PathSafe G σ s c) :
    AllReachableClosedWalksNonNeg G σ s := by
  intro t w hreach
  obtain ⟨p, hp, hpend, hw, hwne, hclosed⟩ := hreach
  by_contra hnonpos
  have hW : pathWeight G t w < 0 := lt_of_not_ge hnonpos
  let d := -pathWeight G t w
  have hd : 0 < d := by dsimp [d]; linarith
  obtain ⟨q, hqdiv⟩ := exists_nat_gt ((c + pathWeight G s p) / d)
  have hq : c + pathWeight G s p < (q : ℝ) * d := by
    have h := (div_lt_iff₀ hd).mp hqdiv
    linarith
  have hrep : ValidPath G σ t (repeatWalk w q) :=
    (validPath_repeatWalk_and_endState G σ hw hclosed q).1
  have hpath : ValidPath G σ s (p ++ repeatWalk w q) := by
    apply (validPath_append G σ s _ _).mpr
    exact ⟨hp, by rwa [hpend]⟩
  have h := hsafe _ hpath
  rw [pathWeight_append, hpend, pathWeight_repeatWalk G hclosed] at h
  dsimp [d] at hq
  nlinarith

/-- The sum of all absolute state/action rewards is a uniform reward bound. -/
noncomputable def totalAbsReward (G : Arena S A) [Fintype S] [Fintype A] : ℝ :=
  ∑ x : S × A, |G.reward x.1 x.2|

theorem totalAbsReward_nonneg (G : Arena S A) [Fintype S] [Fintype A] :
    0 ≤ totalAbsReward G := by
  unfold totalAbsReward
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_reward_le_totalAbsReward (G : Arena S A) [Fintype S] [Fintype A]
    (s : S) (a : A) : |G.reward s a| ≤ totalAbsReward G := by
  unfold totalAbsReward
  exact Finset.single_le_sum (fun i _ => abs_nonneg (G.reward i.1 i.2))
    (Finset.mem_univ (s, a))

/-- **Finite uniform credit from nonnegative reachable closed walks.**  The
credit `(card S) * totalAbsReward G` is explicit and works for every finite
path, hence for every history-dependent Min response. -/
theorem exists_credit_pathSafe_of_closedWalks [Fintype S] [Fintype A]
    (G : Arena S A) (σ : S → A) (s : S)
    (hcycles : AllReachableClosedWalksNonNeg G σ s) :
    ∃ c : ℝ, 0 ≤ c ∧ PathSafe G σ s c := by
  let B := totalAbsReward G
  let C := (Fintype.card S : ℝ) * B
  have hB0 : 0 ≤ B := totalAbsReward_nonneg G
  have hC0 : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hB0
  refine ⟨C, hC0, ?_⟩
  intro l hl
  have h := neg_card_mul_le_pathWeight G σ B hB0
    (abs_reward_le_totalAbsReward G) hcycles hl
  dsimp [C, B] at *
  linarith

/-- **Closed-walk criterion for finite-path energy safety.** -/
theorem exists_credit_pathSafe_iff [Fintype S] [Fintype A]
    (G : Arena S A) (σ : S → A) (s : S) :
    (∃ c : ℝ, 0 ≤ c ∧ PathSafe G σ s c) ↔
      AllReachableClosedWalksNonNeg G σ s := by
  constructor
  · rintro ⟨c, _hc, hsafe⟩
    exact allReachableClosedWalksNonNeg_of_pathSafe G σ hsafe
  · exact exists_credit_pathSafe_of_closedWalks G σ s

/-- A play follows the fixed Max strategy; Min actions are unrestricted and
may therefore depend on the whole history. -/
def FollowsFixedMax (G : Arena S A) {s : S} (p : Play G s) (σ : S → A) : Prop :=
  ∀ n, G.owner (p.state n) = .max → p.action n = σ (p.state n)

/-- Safety against every valid infinite play following `σ`. -/
def HistorySafe (G : Arena S A) (σ : S → A) (s : S) (c : ℝ) : Prop :=
  ∀ p : Play G s, FollowsFixedMax G p σ → ∀ n, 0 ≤ c + p.rewardSum n

/-- The list of the first `n` state/action pairs of a play. -/
def playPrefix {G : Arena S A} {s : S} (p : Play G s) : ℕ → List (S × A)
  | 0 => []
  | n + 1 => playPrefix p n ++ [(p.state n, p.action n)]

@[simp] theorem playPrefix_zero {G : Arena S A} {s : S} (p : Play G s) :
    playPrefix p 0 = [] := by
  rfl

@[simp] theorem playPrefix_succ {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    playPrefix p (n + 1) = playPrefix p n ++ [(p.state n, p.action n)] := by
  rfl

@[simp] theorem endState_playPrefix {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    endState G s (playPrefix p n) = p.state n := by
  induction n with
  | zero => simp [p.state_zero]
  | succ n ih =>
      rw [playPrefix_succ, endState_append, ih]
      simp [p.state_succ]

@[simp] theorem pathWeight_playPrefix {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    pathWeight G s (playPrefix p n) = p.rewardSum n := by
  induction n with
  | zero => simp [Play.rewardSum]
  | succ n ih =>
      rw [playPrefix_succ, pathWeight_append, endState_playPrefix, ih]
      simp [Play.rewardSum_succ, Play.rewardAt]

/-- Every finite prefix of a play following `σ` is a valid finite path. -/
theorem validPath_playPrefix {G : Arena S A} {s : S} (p : Play G s)
    (σ : S → A) (hp : FollowsFixedMax G p σ) (n : ℕ) :
    ValidPath G σ s (playPrefix p n) := by
  induction n with
  | zero => simp [ValidPath]
  | succ n ih =>
      rw [playPrefix_succ, validPath_append]
      refine ⟨ih, ?_⟩
      rw [endState_playPrefix]
      rw [validPath_cons]
      exact ⟨rfl, p.valid n, fun h => hp n h, validPath_nil G σ _⟩

/-- Finite-path safety implies safety against all history-dependent plays. -/
theorem historySafe_of_pathSafe (G : Arena S A) (σ : S → A) {s : S} {c : ℝ}
    (h : PathSafe G σ s c) : HistorySafe G σ s c := by
  intro p hp n
  have hpre := h (playPrefix p n) (validPath_playPrefix p σ hp n)
  rwa [pathWeight_playPrefix] at hpre

/-- The endpoint after `k + 1` edges, expressed using the `k`th edge. -/
theorem endState_take_succ (G : Arena S A) (s : S) (l : List (S × A))
    {k : ℕ} (hk : k < l.length) :
    endState G s (l.take (k + 1)) =
      G.step (endState G s (l.take k)) (l[k].2) := by
  rw [← List.take_concat_get' l k hk, endState_append]
  simp [endState]

/-- The weight after `k + 1` edges, expressed using the `k`th edge. -/
theorem pathWeight_take_succ (G : Arena S A) (s : S) (l : List (S × A))
    {k : ℕ} (hk : k < l.length) :
    pathWeight G s (l.take (k + 1)) = pathWeight G s (l.take k) +
      G.reward (endState G s (l.take k)) (l[k].2) := by
  rw [← List.take_concat_get' l k hk, pathWeight_append]
  simp [pathWeight]

/-- Validity and the fixed-Max condition at each edge of a valid path. -/
theorem validPath_get (G : Arena S A) (σ : S → A) {s : S} {l : List (S × A)}
    (hl : ValidPath G σ s l) {k : ℕ} (hk : k < l.length) :
    l[k].1 = endState G s (l.take k) ∧
      G.valid (endState G s (l.take k)) (l[k].2) ∧
      (G.owner (endState G s (l.take k)) = .max → l[k].2 = σ (endState G s (l.take k))) := by
  have h := validPath_take G σ hl (k + 1)
  rw [← List.take_concat_get' l k hk, validPath_append] at h
  have hs := h.2
  rw [validPath_cons] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-- Action used to extend a finite path.  Before its end, use the recorded
edge; afterwards use `σ` at Max states and a valid arbitrary action elsewhere. -/
noncomputable def extendedAction (G : Arena S A) (σ : S → A)
    (l : List (S × A)) (k : ℕ) (s : S) : A :=
  if h : k < l.length then (l.get ⟨k, h⟩).2
  else if G.owner s = .max then σ s else Classical.choose (G.exists_valid s)

/-- States generated by `extendedAction`. -/
noncomputable def extendedState (G : Arena S A) (σ : S → A)
    (l : List (S × A)) (s : S) : ℕ → S
  | 0 => s
  | n + 1 => G.step (extendedState G σ l s n)
      (extendedAction G σ l n (extendedState G σ l s n))

@[simp] theorem extendedState_zero (G : Arena S A) (σ : S → A)
    (l : List (S × A)) (s : S) : extendedState G σ l s 0 = s := by
  rfl

theorem extendedAction_of_lt (G : Arena S A) (σ : S → A)
    (l : List (S × A)) {k : ℕ} (hk : k < l.length) (s : S) :
    extendedAction G σ l k s = (l.get ⟨k, hk⟩).2 := by
  simp [extendedAction, hk]

theorem extendedAction_of_not_lt (G : Arena S A) (σ : S → A)
    (l : List (S × A)) {k : ℕ} (hk : ¬k < l.length) (s : S) :
    extendedAction G σ l k s =
      if G.owner s = .max then σ s else Classical.choose (G.exists_valid s) := by
  simp [extendedAction, hk]

/-- Until the finite path ends, the extension follows exactly its states. -/
theorem extendedState_eq_endState_take (G : Arena S A) (σ : S → A)
    {s : S} {l : List (S × A)} (hl : ValidPath G σ s l)
    {k : ℕ} (hk : k ≤ l.length) :
    extendedState G σ l s k = endState G s (l.take k) := by
  induction k with
  | zero => simp [extendedState]
  | succ k ih =>
      have hklt : k < l.length := by omega
      rw [extendedState, ih (by omega), extendedAction_of_lt G σ l hklt]
      exact (endState_take_succ G s l hklt).symm

/-- Extend a valid finite path to an infinite valid play following `σ`. -/
noncomputable def extendedPlay (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) {s : S} (l : List (S × A))
    (hl : ValidPath G σ s l) : Play G s where
  state := extendedState G σ l s
  action n := extendedAction G σ l n (extendedState G σ l s n)
  state_zero := rfl
  valid n := by
    by_cases hn : n < l.length
    · have hstate := extendedState_eq_endState_take G σ hl hn.le
      rw [hstate, extendedAction_of_lt G σ l hn]
      simpa using (validPath_get G σ hl hn).2.1
    · by_cases ho : G.owner (extendedState G σ l s n) = .max
      · rw [extendedAction_of_not_lt G σ l hn, if_pos ho]
        exact hσ _ ho
      · rw [extendedAction_of_not_lt G σ l hn, if_neg ho]
        exact Classical.choose_spec (G.exists_valid _)
  state_succ n := by
    simp [extendedState]

/-- The extended play follows the fixed Max strategy everywhere. -/
theorem followsFixedMax_extendedPlay (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) {s : S} (l : List (S × A))
    (hl : ValidPath G σ s l) :
    FollowsFixedMax G (extendedPlay G σ hσ l hl) σ := by
  intro n ho
  change extendedAction G σ l n (extendedState G σ l s n) =
    σ (extendedState G σ l s n)
  change G.owner (extendedState G σ l s n) = .max at ho
  by_cases hn : n < l.length
  · have hstate := extendedState_eq_endState_take G σ hl hn.le
    rw [hstate] at ho ⊢
    rw [extendedAction_of_lt G σ l hn]
    simpa using (validPath_get G σ hl hn).2.2 ho
  · rw [extendedAction_of_not_lt G σ l hn, if_pos ho]

/-- Before the end of the finite path, the extended play has exactly its
accumulated reward. -/
theorem rewardSum_extendedPlay (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) {s : S} (l : List (S × A))
    (hl : ValidPath G σ s l) {n : ℕ} (hn : n ≤ l.length) :
    (extendedPlay G σ hσ l hl).rewardSum n = pathWeight G s (l.take n) := by
  induction n with
  | zero => simp [Play.rewardSum]
  | succ n ih =>
      have hnlt : n < l.length := by omega
      have hstate := extendedState_eq_endState_take G σ hl (show n ≤ l.length by omega)
      have hreward : (extendedPlay G σ hσ l hl).rewardAt n =
          G.reward (endState G s (l.take n)) (l[n].2) := by
        change G.reward (extendedState G σ l s n)
          (extendedAction G σ l n (extendedState G σ l s n)) = _
        rw [hstate, extendedAction_of_lt G σ l hnlt]
        rfl
      rw [Play.rewardSum_succ, ih (by omega), hreward, pathWeight_take_succ G s l hnlt]

/-- Every finite path can be extended, so history safety implies path safety. -/
theorem pathSafe_of_historySafe (G : Arena S A) (σ : S → A)
    (hσ : MaxValid G σ) {s : S} {c : ℝ}
    (h : HistorySafe G σ s c) : PathSafe G σ s c := by
  intro l hl
  let p := extendedPlay G σ hσ l hl
  have hp : FollowsFixedMax G p σ := followsFixedMax_extendedPlay G σ hσ l hl
  have hn := h p hp l.length
  have hsum : p.rewardSum l.length = pathWeight G s l := by
    dsimp [p]
    rw [rewardSum_extendedPlay G σ hσ l hl (le_refl _)]
    simp
  rwa [hsum] at hn

/-- **Energy games against arbitrary history-dependent Min responses.**
For a valid memoryless Max strategy, one nonnegative credit works against
every infinite opposing play exactly when every reachable nonempty closed walk
in the fixed-Max graph has nonnegative weight.  The forward credit is the
explicit finite bound `(card S) * totalAbsReward G`. -/
theorem exists_credit_historySafe_iff [Fintype S] [Fintype A]
    (G : Arena S A) (σ : S → A) (hσ : MaxValid G σ) (s : S) :
    (∃ c : ℝ, 0 ≤ c ∧ HistorySafe G σ s c) ↔
      AllReachableClosedWalksNonNeg G σ s := by
  constructor
  · rintro ⟨c, _hc, hsafe⟩
    exact allReachableClosedWalksNonNeg_of_pathSafe G σ
      (pathSafe_of_historySafe G σ hσ hsafe)
  · intro hcycles
    obtain ⟨c, hc, hpath⟩ := exists_credit_pathSafe_of_closedWalks G σ s hcycles
    exact ⟨c, hc, historySafe_of_pathSafe G σ hpath⟩

end SafeAgents.Others.HistoryEnergy
