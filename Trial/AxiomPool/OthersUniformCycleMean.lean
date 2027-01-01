import Trial.AxiomPool.OthersPotentialMeanPayoff

/-!
# Mean-payoff games whose simple cycles have one common mean

A finite path is represented by its start state and its list of actual edges.
This keeps the action at every occurrence of a state, so parallel actions and
history-dependent choices cause no difficulty.  Erasing the segment between
two equal edge sources leaves a shorter path and a closed segment.  The
resulting strong induction gives a uniform bound on shifted reward sums when
all state-simple cycles have the same mean.
-/

namespace SafeAgents.Others.UniformCycleMean

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff

variable {S A : Type*}

/-- An edge of an arena, including the action (and hence the reward) used. -/
abbrev Edge (S A : Type*) := S × A

/-- The sum of a real weight over a list of edges. -/
def edgeSum {S A : Type*} (w : Edge S A → ℝ) : List (Edge S A) → ℝ
  | [] => 0
  | e :: l => w e + edgeSum w l

@[simp] theorem edgeSum_nil {S A : Type*} (w : Edge S A → ℝ) :
    edgeSum w [] = 0 := rfl

@[simp] theorem edgeSum_cons {S A : Type*} (w : Edge S A → ℝ)
    (e : Edge S A) (l : List (Edge S A)) :
    edgeSum w (e :: l) = w e + edgeSum w l := rfl

theorem edgeSum_append {S A : Type*} (w : Edge S A → ℝ)
    (l₁ l₂ : List (Edge S A)) :
    edgeSum w (l₁ ++ l₂) = edgeSum w l₁ + edgeSum w l₂ := by
  induction l₁ with
  | nil => simp
  | cons e l ih => simp only [List.cons_append, edgeSum_cons, ih]; ring

/-- The endpoint of an edge list, starting at `s`. -/
def endpoint (G : Arena S A) (s : S) : List (Edge S A) → S
  | [] => s
  | e :: l => endpoint G (G.step e.1 e.2) l

@[simp] theorem endpoint_nil (G : Arena S A) (s : S) :
    endpoint G s [] = s := rfl

@[simp] theorem endpoint_cons (G : Arena S A) (s : S)
    (e : Edge S A) (l : List (Edge S A)) :
    endpoint G s (e :: l) = endpoint G (G.step e.1 e.2) l := rfl

theorem endpoint_append (G : Arena S A) (s : S)
    (l₁ l₂ : List (Edge S A)) :
    endpoint G s (l₁ ++ l₂) = endpoint G (endpoint G s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons e l ih => exact ih (G.step e.1 e.2)

/-- A valid finite path.  The source of every edge is the current state. -/
def Path (G : Arena S A) (s : S) : List (Edge S A) → Prop
  | [] => True
  | e :: l => e.1 = s ∧ G.valid e.1 e.2 ∧ Path G (G.step e.1 e.2) l

@[simp] theorem path_nil (G : Arena S A) (s : S) : Path G s [] := trivial

theorem path_cons_iff (G : Arena S A) (s : S)
    (e : Edge S A) (l : List (Edge S A)) :
    Path G s (e :: l) ↔
      e.1 = s ∧ G.valid e.1 e.2 ∧ Path G (G.step e.1 e.2) l := Iff.rfl

theorem path_append_iff (G : Arena S A) (s : S)
    (l₁ l₂ : List (Edge S A)) :
    Path G s (l₁ ++ l₂) ↔
      Path G s l₁ ∧ Path G (endpoint G s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [Path, endpoint]
  | cons e l ih =>
      simp only [List.cons_append, path_cons_iff, endpoint_cons]
      rw [ih]
      tauto

/-- A closed finite path. -/
def ClosedPath (G : Arena S A) (s : S) (l : List (Edge S A)) : Prop :=
  Path G s l ∧ endpoint G s l = s

/-- A positive-length closed path whose edge sources are pairwise distinct.
This is precisely a state-simple directed cycle, with actions retained. -/
def IsSimpleCycle (G : Arena S A) (s : S) (l : List (Edge S A)) : Prop :=
  ClosedPath G s l ∧ l ≠ [] ∧ (l.map Prod.fst).Nodup

/-- All state-simple cycles have total reward `length * μ`. -/
def AllCyclesMean (G : Arena S A) (μ : ℝ) : Prop :=
  ∀ {s : S} {l : List (Edge S A)}, IsSimpleCycle G s l →
    edgeSum (fun e => G.reward e.1 e.2) l = (l.length : ℝ) * μ

/-- Two occurrences of a value in a mapped list give an explicit split of the
original list.  The two selected original elements need not be equal. -/
theorem duplicate_map_split {α β : Type*} (f : α → β) {x : β} {l : List α}
    (h : List.Duplicate x (l.map f)) :
    ∃ (pre : List α) (a : α) (mid : List α) (b : α) (post : List α),
      l = pre ++ (a :: (mid ++ (b :: post))) ∧ f a = x ∧ f b = x := by
  induction l generalizing x with
  | nil => simp at h
  | cons a l ih =>
      rw [List.map_cons, List.duplicate_cons_iff] at h
      rcases h with ⟨hax, hxmem⟩ | hx
      · obtain ⟨b, hb, hbx⟩ := List.mem_map.mp hxmem
        obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb
        refine ⟨[], a, pre, b, post, ?_, hax, hbx⟩
        simp
      · obtain ⟨pre, b, mid, c, post, hl, hb, hc⟩ := ih hx
        refine ⟨a :: pre, b, mid, c, post, ?_, hb, hc⟩
        simp only [List.cons_append]
        rw [hl]

/-- A more readable version of `duplicate_map_split`, using separate binders. -/
theorem exists_split_of_not_nodup_map {α β : Type*} (f : α → β) {l : List α}
    (h : ¬(l.map f).Nodup) :
    ∃ (pre : List α) (a : α) (mid : List α) (b : α) (post : List α),
      l = pre ++ (a :: (mid ++ (b :: post))) ∧ f a = f b := by
  obtain ⟨x, hx⟩ := List.exists_duplicate_iff_not_nodup.mpr h
  obtain ⟨pre, a, mid, b, post, hl, ha, hb⟩ := duplicate_map_split f hx
  exact ⟨pre, a, mid, b, post, hl, ha.trans hb.symm⟩

/-- Erase the segment between two equal edge sources.  The segment is closed,
the remainder is a valid path with the same endpoint, and both are shorter. -/
theorem split_of_not_nodup_sources {G : Arena S A} {s : S} {l : List (Edge S A)}
    (hpath : Path G s l) (hnodup : ¬(l.map Prod.fst).Nodup) :
    ∃ (pre seg post : List (Edge S A)),
      l = pre ++ (seg ++ post) ∧
      ClosedPath G (endpoint G s pre) seg ∧
      Path G s (pre ++ post) ∧
      endpoint G s (pre ++ post) = endpoint G s l ∧
      seg ≠ [] ∧ (pre ++ post).length < l.length ∧ seg.length < l.length := by
  obtain ⟨pre, a, mid, b, post, hl, hab⟩ :=
    exists_split_of_not_nodup_map Prod.fst hnodup
  let seg : List (Edge S A) := a :: mid
  let suffix : List (Edge S A) := b :: post
  have hl' : l = pre ++ (seg ++ suffix) := by
    simpa only [seg, suffix, List.cons_append, List.append_assoc] using hl
  rw [hl', path_append_iff] at hpath
  rcases hpath with ⟨hpre, hrest⟩
  rw [path_append_iff] at hrest
  rcases hrest with ⟨hseg, hsuffix⟩
  have hpreEnd : endpoint G s pre = a.1 := by
    exact hseg.1.symm
  have hsegEnd : endpoint G (endpoint G s pre) seg = b.1 := by
    exact hsuffix.1.symm
  have hsegClosed : ClosedPath G (endpoint G s pre) seg := by
    refine ⟨hseg, hsegEnd.trans (hab.symm.trans hpreEnd.symm)⟩
  have hsuffix' : Path G (endpoint G s pre) suffix := by
    rw [hpreEnd, hab]
    rwa [hsegEnd] at hsuffix
  have hremPath : Path G s (pre ++ suffix) :=
    (path_append_iff G s pre suffix).2 ⟨hpre, hsuffix'⟩
  have hremEndpoint : endpoint G s (pre ++ suffix) = endpoint G s l := by
    calc
      endpoint G s (pre ++ suffix) = endpoint G (endpoint G s pre) suffix :=
        endpoint_append G s pre suffix
      _ = endpoint G (endpoint G (endpoint G s pre) seg) suffix := by
        rw [hsegClosed.2]
      _ = endpoint G (endpoint G s pre) (seg ++ suffix) :=
        (endpoint_append G (endpoint G s pre) seg suffix).symm
      _ = endpoint G s (pre ++ (seg ++ suffix)) :=
        (endpoint_append G s pre (seg ++ suffix)).symm
      _ = endpoint G s l := by rw [← hl']
  have hsegNe : seg ≠ [] := by simp [seg]
  have hsuffixNe : suffix ≠ [] := by simp [suffix]
  have hlen := congrArg List.length hl'
  simp only [List.length_append] at hlen
  have hsegl : 0 < seg.length := List.length_pos_iff.mpr hsegNe
  have hsuffixl : 0 < suffix.length := List.length_pos_iff.mpr hsuffixNe
  refine ⟨pre, seg, suffix, hl', hsegClosed, hremPath, hremEndpoint,
    hsegNe, ?_, ?_⟩
  · rw [List.length_append]
    omega
  · omega

/-- Subtracting `μ` from every edge reward subtracts `length * μ` from the sum. -/
theorem edgeSum_sub_const (G : Arena S A) (μ : ℝ) (l : List (Edge S A)) :
    edgeSum (fun e => G.reward e.1 e.2 - μ) l =
      edgeSum (fun e => G.reward e.1 e.2) l - (l.length : ℝ) * μ := by
  induction l with
  | nil => simp
  | cons e l ih =>
      simp only [edgeSum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]
      ring

/-- Strong-induction form of the closed-path mean theorem. -/
theorem closedPath_edgeSum_eq_aux (G : Arena S A) (μ : ℝ)
    (hcycles : AllCyclesMean G μ) :
    ∀ (n : ℕ) (l : List (Edge S A)), l.length = n → ∀ {s : S},
      ClosedPath G s l →
        edgeSum (fun e => G.reward e.1 e.2) l = (l.length : ℝ) * μ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro l hlen s hclosed
      by_cases hnodup : (l.map Prod.fst).Nodup
      · by_cases hl : l = []
        · subst l
          simp
        · exact hcycles ⟨hclosed, hl, hnodup⟩
      · obtain ⟨pre, seg, post, hl, hsegClosed, hremPath, hremEndpoint,
          hsegNe, hremlt, hseglt⟩ := split_of_not_nodup_sources hclosed.1 hnodup
        have hremClosed : ClosedPath G s (pre ++ post) :=
          ⟨hremPath, hremEndpoint.trans hclosed.2⟩
        have hseglt' : seg.length < n := by rw [← hlen]; exact hseglt
        have hremlt' : (pre ++ post).length < n := by rw [← hlen]; exact hremlt
        have hsegIH := ih seg.length hseglt' seg rfl hsegClosed
        have hremIH := ih (pre ++ post).length hremlt' (pre ++ post) rfl hremClosed
        have hsum := congrArg (edgeSum (fun e => G.reward e.1 e.2)) hl
        simp only [edgeSum_append] at hsum
        have hsum' : edgeSum (fun e => G.reward e.1 e.2) l =
            edgeSum (fun e => G.reward e.1 e.2) (pre ++ post) +
              edgeSum (fun e => G.reward e.1 e.2) seg := by
          rw [hsum, edgeSum_append]
          ring
        have hlength : l.length = (pre ++ post).length + seg.length := by
          have h₁ := congrArg List.length hl
          simp only [List.length_append] at h₁ ⊢
          omega
        rw [hsum', hremIH, hsegIH, hlength]
        push_cast
        ring

/-- Every closed valid path, not just a simple one, has the common mean. -/
theorem closedPath_edgeSum_eq (G : Arena S A) (μ : ℝ)
    (hcycles : AllCyclesMean G μ) {s : S} (l : List (Edge S A))
    (hclosed : ClosedPath G s l) :
    edgeSum (fun e => G.reward e.1 e.2) l = (l.length : ℝ) * μ :=
  closedPath_edgeSum_eq_aux G μ hcycles l.length l rfl hclosed

/-- Equivalently, every closed path has zero shifted reward. -/
theorem closedPath_shiftedEdgeSum_eq_zero (G : Arena S A) (μ : ℝ)
    (hcycles : AllCyclesMean G μ) {s : S} (l : List (Edge S A))
    (hclosed : ClosedPath G s l) :
    edgeSum (fun e => G.reward e.1 e.2 - μ) l = 0 := by
  rw [edgeSum_sub_const, closedPath_edgeSum_eq G μ hcycles l hclosed]
  ring

/-- A termwise absolute bound gives the length-times-bound estimate for an
edge sum. -/
theorem abs_edgeSum_le_length_mul {S A : Type*} {w : Edge S A → ℝ} {B : ℝ}
    (hB : ∀ e, |w e| ≤ B) (l : List (Edge S A)) :
    |edgeSum w l| ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons e l ih =>
      calc
        |edgeSum w (e :: l)| ≤ |w e| + |edgeSum w l| := by
          rw [edgeSum_cons]
          exact abs_add_le _ _
        _ ≤ B + (l.length : ℝ) * B := add_le_add (hB e) ih
        _ = ((e :: l).length : ℝ) * B := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
          ring

/-- On a source-nodup path, finiteness of the state space gives a uniform
bound independent of the particular path. -/
theorem abs_shiftedEdgeSum_le_of_nodup_sources [Fintype S] (G : Arena S A)
    (μ : ℝ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ e : Edge S A, |G.reward e.1 e.2 - μ| ≤ B)
    {l : List (Edge S A)} (hnodup : (l.map Prod.fst).Nodup) :
    |edgeSum (fun e => G.reward e.1 e.2 - μ) l| ≤ (Fintype.card S : ℝ) * B := by
  have hlenMap := hnodup.length_le_card
  have hlen : l.length ≤ Fintype.card S := by simpa using hlenMap
  calc
    |edgeSum (fun e => G.reward e.1 e.2 - μ) l| ≤ (l.length : ℝ) * B :=
      abs_edgeSum_le_length_mul hB l
    _ ≤ (Fintype.card S : ℝ) * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact_mod_cast hlen

/-- Strong-induction form of the uniform shifted-path bound. -/
theorem abs_shiftedEdgeSum_le_aux [Fintype S] (G : Arena S A) (μ : ℝ)
    (hcycles : AllCyclesMean G μ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ e : Edge S A, |G.reward e.1 e.2 - μ| ≤ B) :
    ∀ (n : ℕ) (l : List (Edge S A)), l.length = n → ∀ {s : S},
      Path G s l →
        |edgeSum (fun e => G.reward e.1 e.2 - μ) l| ≤ (Fintype.card S : ℝ) * B := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro l hlen s hpath
      by_cases hnodup : (l.map Prod.fst).Nodup
      · exact abs_shiftedEdgeSum_le_of_nodup_sources G μ hB0 hB hnodup
      · obtain ⟨pre, seg, post, hl, hsegClosed, hremPath, _hremEndpoint,
          _hsegNe, hremlt, _hseglt⟩ := split_of_not_nodup_sources hpath hnodup
        have hremlt' : (pre ++ post).length < n := by rw [← hlen]; exact hremlt
        have hremIH := ih (pre ++ post).length hremlt' (pre ++ post) rfl hremPath
        have hsegZero := closedPath_shiftedEdgeSum_eq_zero G μ hcycles seg hsegClosed
        have hsum := congrArg (edgeSum (fun e => G.reward e.1 e.2 - μ)) hl
        simp only [edgeSum_append] at hsum
        have hsum' : edgeSum (fun e => G.reward e.1 e.2 - μ) l =
            edgeSum (fun e => G.reward e.1 e.2 - μ) (pre ++ post) +
              edgeSum (fun e => G.reward e.1 e.2 - μ) seg := by
          rw [hsum, edgeSum_append]
          ring
        rw [hsum', hsegZero, add_zero]
        exact hremIH

/-- **Uniform finite-prefix bound.**  There is one constant for all valid
finite paths in the arena, with no potential or strategy hypothesis. -/
theorem exists_abs_shiftedEdgeSum_le [Fintype S] [Fintype A] (G : Arena S A)
    (μ : ℝ) (hcycles : AllCyclesMean G μ) :
    ∃ C : ℝ, ∀ {s : S} (l : List (Edge S A)), Path G s l →
      |edgeSum (fun e => G.reward e.1 e.2 - μ) l| ≤ C := by
  obtain ⟨M, hM⟩ := Finite.exists_le
    (fun e : Edge S A => |G.reward e.1 e.2 - μ|)
  let B : ℝ := max M 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hB : ∀ e : Edge S A, |G.reward e.1 e.2 - μ| ≤ B :=
    fun e => (hM e).trans (le_max_left _ _)
  refine ⟨(Fintype.card S : ℝ) * B, ?_⟩
  intro s l hpath
  exact abs_shiftedEdgeSum_le_aux G μ hcycles hB0 hB l.length l rfl hpath

/-- The first `n` actual edges of an infinite play. -/
def prefixEdges {G : Arena S A} {s : S} (p : Play G s) : ℕ → List (Edge S A)
  | 0 => []
  | n + 1 => prefixEdges p n ++ [(p.state n, p.action n)]

@[simp] theorem prefixEdges_zero {G : Arena S A} {s : S} (p : Play G s) :
    prefixEdges p 0 = [] := rfl

theorem prefixEdges_succ {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    prefixEdges p (n + 1) = prefixEdges p n ++ [(p.state n, p.action n)] := rfl

theorem endpoint_prefixEdges {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    endpoint G s (prefixEdges p n) = p.state n := by
  induction n with
  | zero => exact p.state_zero.symm
  | succ n _ =>
      rw [prefixEdges_succ, endpoint_append]
      simp only [endpoint_cons, endpoint_nil]
      exact (p.state_succ n).symm

theorem path_prefixEdges {G : Arena S A} {s : S} (p : Play G s) (n : ℕ) :
    Path G s (prefixEdges p n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [prefixEdges_succ, path_append_iff]
      refine ⟨ih, ?_⟩
      rw [endpoint_prefixEdges]
      exact ⟨rfl, p.valid n, by simp [Path]⟩

theorem edgeSum_prefixEdges {G : Arena S A} {s : S} (p : Play G s)
    (μ : ℝ) (n : ℕ) :
    edgeSum (fun e => G.reward e.1 e.2 - μ) (prefixEdges p n) =
      p.rewardSum n - (n : ℝ) * μ := by
  induction n with
  | zero => simp [Play.rewardSum]
  | succ n ih =>
      rw [prefixEdges_succ, edgeSum_append, ih]
      simp only [edgeSum_cons, edgeSum_nil, add_zero, Play.rewardSum_succ,
        Play.rewardAt]
      push_cast
      ring

/-- The uniform finite-path bound applied to every prefix of every valid
infinite play. -/
theorem exists_abs_rewardSum_sub_le [Fintype S] [Fintype A] (G : Arena S A)
    (μ : ℝ) (hcycles : AllCyclesMean G μ) :
    ∃ C : ℝ, ∀ {s : S} (p : Play G s) (n : ℕ),
      |p.rewardSum n - (n : ℝ) * μ| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_shiftedEdgeSum_le G μ hcycles
  refine ⟨C, ?_⟩
  intro s p n
  rw [← edgeSum_prefixEdges p μ n]
  exact hC (prefixEdges p n) (path_prefixEdges p n)

/-- **Potential-free mean-payoff theorem.**  If all state-simple cycles have
mean `μ`, every valid infinite play has Cesàro limit exactly `μ`.  Opposing
actions may depend on the whole history. -/
theorem tendsto_cesaro_of_allCyclesMean [Fintype S] [Fintype A]
    (G : Arena S A) (μ : ℝ) (hcycles : AllCyclesMean G μ)
    {s : S} (p : Play G s) :
    Tendsto (fun n => p.cesaro n) atTop (𝓝 μ) := by
  obtain ⟨C, hC⟩ := exists_abs_rewardSum_sub_le G μ hcycles
  let error : ℕ → ℝ := fun n => (p.rewardSum n - (n : ℝ) * μ) / (n : ℝ)
  have herror : Tendsto error atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    apply squeeze_zero (fun n => abs_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat C)
    intro n
    dsimp [error]
    rw [abs_div]
    have hnabs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
    rw [hnabs]
    exact div_le_div_of_nonneg_right (hC p n) (Nat.cast_nonneg n)
  have hadd := herror.const_add μ
  have heq : (fun n => μ + error n) =ᶠ[atTop] (fun n => p.cesaro n) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [error]
    rw [Play.cesaro]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    field_simp [hnR]
    ring
  simpa using hadd.congr' heq

/-- Both the liminf and limsup of every valid play are the common mean. -/
theorem liminf_eq_and_limsup_eq_of_allCyclesMean [Fintype S] [Fintype A]
    (G : Arena S A) (μ : ℝ) (hcycles : AllCyclesMean G μ)
    {s : S} (p : Play G s) :
    liminf (fun n => p.cesaro n) atTop = μ ∧
      limsup (fun n => p.cesaro n) atTop = μ :=
  ⟨(tendsto_cesaro_of_allCyclesMean G μ hcycles p).liminf_eq,
    (tendsto_cesaro_of_allCyclesMean G μ hcycles p).limsup_eq⟩

/-- A valid memoryless strategy, obtained by choosing a valid action at each
state. -/
noncomputable def arbitraryStrategy (G : Arena S A) : Strategy G where
  choose s := Classical.choose (G.exists_valid s)
  valid s := Classical.choose_spec (G.exists_valid s)

/-- **Memoryless mean-payoff determinacy without potentials.**  The common
cycle mean is the exact value from every initial state.  Any valid memoryless
strategies are optimal; in particular, optimal strategies exist.  The
statements hold against every history-dependent opposing play. -/
theorem meanPayoff_determinacy_of_allCyclesMean [Fintype S] [Fintype A]
    (G : Arena S A) (μ : ℝ) (hcycles : AllCyclesMean G μ) (s : S) :
    ∃ σ τ : Strategy G,
      (∀ p : Play G s, FollowsMax G p σ →
        liminf (fun n => p.cesaro n) atTop = μ) ∧
      (∀ p : Play G s, FollowsMin G p τ →
        limsup (fun n => p.cesaro n) atTop = μ) := by
  let σ : Strategy G := arbitraryStrategy G
  refine ⟨σ, σ, ?_, ?_⟩
  · intro p _hp
    exact (liminf_eq_and_limsup_eq_of_allCyclesMean G μ hcycles p).1
  · intro p _hp
    exact (liminf_eq_and_limsup_eq_of_allCyclesMean G μ hcycles p).2

end SafeAgents.Others.UniformCycleMean
