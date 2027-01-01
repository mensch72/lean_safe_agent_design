import Trial.AxiomPool.OthersHistoryEnergy
import Trial.AxiomPool.OthersMeanPayoffDeterminacy
import Trial.AxiomPool.OthersOnePlayerEnergy

/-!
# History-independent optimality from finite memoryless determinacy

This file develops the closed-walk argument for mean-payoff games.  All new
results are kept in this namespace; repository files are not changed.
-/

namespace SafeAgents.Others.HistoryOptimality

open Finset Filter
open scoped BigOperators Topology

open SafeAgents.Others.MeanPayoff
open SafeAgents.Others.PotentialMeanPayoff
open SafeAgents.Others.MemorylessProfileEnergy
open SafeAgents.Others.MemorylessMeanPayoff
open SafeAgents.Others.HistoryEnergy
open SafeAgents.Others.EnergyGames

variable {S A : Type*}

/-! ## Shifted rewards -/

/-- Subtract `μ` from every reward, leaving the game graph unchanged. -/
def shiftArena (G : Arena S A) (μ : ℝ) : Arena S A where
  owner := G.owner
  valid := G.valid
  step := G.step
  reward s a := G.reward s a - μ
  exists_valid := G.exists_valid

@[simp] theorem validPath_shiftArena (G : Arena S A) (σ : S → A) (μ : ℝ)
    (s : S) (l : List (S × A)) :
    ValidPath (shiftArena G μ) σ s l ↔ ValidPath G σ s l := by
  induction l generalizing s with
  | nil => simp [ValidPath]
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [validPath_cons]
      rw [ih]
      simp only [shiftArena]

@[simp] theorem endState_shiftArena (G : Arena S A) (μ : ℝ) (s : S)
    (l : List (S × A)) :
    endState (shiftArena G μ) s l = endState G s l := by
  induction l generalizing s with
  | nil => rfl
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [endState_cons]
      rw [ih]
      simp only [shiftArena]

theorem pathWeight_shiftArena (G : Arena S A) (μ : ℝ) (s : S)
    (l : List (S × A)) :
    pathWeight (shiftArena G μ) s l = pathWeight G s l - (l.length : ℝ) * μ := by
  induction l generalizing s with
  | nil => simp
  | cons e l ih =>
      rcases e with ⟨t, a⟩
      simp only [pathWeight_cons, List.length_cons]
      rw [ih]
      simp only [shiftArena]
      push_cast
      ring

/-! ## Elementary facts about valid paths -/

theorem valid_of_mem_of_validPath (G : Arena S A) (σ : S → A)
    {s : S} {l : List (S × A)} (hl : ValidPath G σ s l)
    {x : S} {a : A} (h : (x, a) ∈ l) : G.valid x a := by
  obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp h
  have hget := validPath_get G σ hl hk
  rw [hkEq] at hget
  dsimp only at hget
  rw [hget.1]
  exact hget.2.1

theorem eq_strategy_of_mem_of_validPath (G : Arena S A) (σ : S → A)
    {s : S} {l : List (S × A)} (hl : ValidPath G σ s l)
    {x : S} {a : A} (h : (x, a) ∈ l) (hx : G.owner x = .max) :
    a = σ x := by
  obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp h
  have hget := validPath_get G σ hl hk
  rw [hkEq] at hget
  dsimp only at hget
  rw [hget.1] at hx ⊢
  exact hget.2.2 hx

theorem start_mem_map_fst_of_validPath (G : Arena S A) (σ : S → A)
    {s : S} {l : List (S × A)} (hl : ValidPath G σ s l) (hne : l ≠ []) :
    s ∈ l.map Prod.fst := by
  cases l with
  | nil => exact (hne rfl).elim
  | cons e l =>
      rcases e with ⟨t, a⟩
      rw [validPath_cons] at hl
      obtain ⟨rfl, _⟩ := hl
      simp

/-! ## Rotation of a closed walk -/

/-- Rotating a valid closed walk gives another valid closed walk, based at the
state reached by the rotated prefix.  Its total weight is unchanged. -/
theorem validPath_rotate_closed (G : Arena S A) (σ : S → A)
    {t : S} {c : List (S × A)} (hc : ValidPath G σ t c)
    (hclosed : endState G t c = t) {k : ℕ} (hk : k ≤ c.length) :
    ValidPath G σ (endState G t (c.take k)) (c.rotate k) ∧
      endState G (endState G t (c.take k)) (c.rotate k) =
        endState G t (c.take k) ∧
      pathWeight G (endState G t (c.take k)) (c.rotate k) = pathWeight G t c := by
  let u := endState G t (c.take k)
  let d := c.drop k
  let p := c.take k
  have hsplit : p ++ d = c := List.take_append_drop k c
  have hp : ValidPath G σ t p := validPath_take G σ hc k
  have hd : ValidPath G σ u d := by
    have h := validPath_drop G σ hc k
    exact h
  have hud : endState G u d = t := by
    have h := congrArg (endState G t) hsplit
    rw [endState_append] at h
    exact h.trans hclosed
  have hrot : c.rotate k = d ++ p := List.rotate_eq_drop_append_take hk
  have hvalid : ValidPath G σ u (d ++ p) := by
    apply (validPath_append G σ u d p).mpr
    refine ⟨hd, ?_⟩
    rw [hud]
    exact hp
  have hend : endState G u (d ++ p) = u := by
    rw [endState_append, hud]
  have hweight : pathWeight G u (d ++ p) = pathWeight G t c := by
    rw [pathWeight_append, hud]
    have h := pathWeight_append G t p d
    rw [hsplit] at h
    change pathWeight G t c = pathWeight G t p + pathWeight G u d at h
    linarith
  rw [hrot]
  exact ⟨hvalid, hend, hweight⟩

theorem nodup_map_fst_rotate (c : List (S × A)) (k : ℕ)
    (h : (c.map Prod.fst).Nodup) : ((c.rotate k).map Prod.fst).Nodup := by
  rw [List.map_rotate]
  exact List.nodup_rotate.mpr h

/-! ## A negative closed walk contains a negative simple closed walk -/

/-- A reachable closed walk whose edge-start states are pairwise distinct and
whose total weight is negative. -/
def SimpleNegativeReachableClosedWalk (G : Arena S A) (σ : S → A)
    (s u : S) (c : List (S × A)) : Prop :=
  ReachableClosedWalk G σ s u c ∧ (c.map Prod.fst).Nodup ∧ pathWeight G u c < 0

theorem exists_simpleNegativeReachableClosedWalk_aux (G : Arena S A) (σ : S → A)
    (s : S) (n : ℕ) :
    ∀ {t : S} {c : List (S × A)}, c.length = n →
      ReachableClosedWalk G σ s t c → pathWeight G t c < 0 →
      ∃ u d, SimpleNegativeReachableClosedWalk G σ s u d := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro t c hlen hreach hneg
      obtain ⟨p, hp, hpend, hc, hcne, hclosed⟩ := hreach
      by_cases hnod : (c.map Prod.fst).Nodup
      · exact ⟨t, c, ⟨p, hp, hpend, hc, hcne, hclosed⟩, hnod, hneg⟩
      · rw [List.nodup_iff_injective_getElem] at hnod
        obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnod
        let i' : Fin c.length := ⟨i.val, by simpa using i.isLt⟩
        let j' : Fin c.length := ⟨j.val, by simpa using j.isLt⟩
        have heq' : (c.get i').1 = (c.get j').1 := by
          simpa [i', j'] using heq
        have hdelete : ∀ {a b : Fin c.length}, a.val < b.val →
            (c.get a).1 = (c.get b).1 →
            ∃ u d, SimpleNegativeReachableClosedWalk G σ s u d := by
          intro a b hab heqab
          have hb : b.val ≤ c.length := by omega
          have heqa := (validPath_get G σ hc a.isLt).1
          have heqb := (validPath_get G σ hc b.isLt).1
          have hend : endState G t (c.take a.val) = endState G t (c.take b.val) := by
            rw [← heqa, ← heqb]
            exact heqab
          obtain ⟨q, d, r, hq, hd, hddclosed, hdne, hr, hrl, hweight,
            hlen', hendr, hrdef⟩ :=
            exists_shorter_path_of_repeat G σ hc hab hb hend
          have hrpos : 0 < r.length := by
            rw [hrdef]
            simp only [List.length_append, List.length_take, List.length_drop]
            have hb' : b.val < c.length := b.isLt
            omega
          have hdlt : d.length < c.length := by omega
          have hrlt : r.length < c.length := by omega
          have hrclosed : endState G t r = t := by rw [hendr, hclosed]
          have hrne : r ≠ [] := by
            rw [← List.length_pos_iff]
            exact hrpos
          have hrreach : ReachableClosedWalk G σ s t r :=
            ⟨p, hp, hpend, hr, hrne, hrclosed⟩
          have hdpre : ValidPath G σ s (p ++ q) := by
            apply (validPath_append G σ s p q).mpr
            refine ⟨hp, ?_⟩
            rwa [hpend]
          have hdpend : endState G s (p ++ q) = endState G t q := by
            rw [endState_append, hpend]
          have hdreach : ReachableClosedWalk G σ s (endState G t q) d :=
            ⟨p ++ q, hdpre, hdpend, hd, hdne, hddclosed⟩
          rw [hweight] at hneg
          by_cases hdr : pathWeight G (endState G t q) d < 0
          · exact ih d.length (by omega) rfl hdreach hdr
          · have hrneg : pathWeight G t r < 0 := by linarith
            exact ih r.length (by omega) rfl hrreach hrneg
        have hival : i'.val ≠ j'.val := by
          intro h
          apply hne
          apply Fin.ext
          exact h
        rcases lt_or_gt_of_ne hival with hij | hji
        · exact hdelete hij heq'
        · exact hdelete hji heq'.symm

theorem exists_simpleNegativeReachableClosedWalk (G : Arena S A) (σ : S → A)
    {s t : S} {c : List (S × A)} (h : ReachableClosedWalk G σ s t c)
    (hneg : pathWeight G t c < 0) :
    ∃ u d, SimpleNegativeReachableClosedWalk G σ s u d :=
  exists_simpleNegativeReachableClosedWalk_aux G σ s c.length rfl h hneg

/-! ## Shortest compatible prefixes -/

theorem nodup_map_fst_of_shortest (G : Arena S A) (σ : S → A)
    {s : S} {q : List (S × A)} (hq : ValidPath G σ s q)
    (hmin : ∀ r : List (S × A), ValidPath G σ s r →
      endState G s r = endState G s q → q.length ≤ r.length) :
    (q.map Prod.fst).Nodup := by
  by_contra hnod
  rw [List.nodup_iff_injective_getElem] at hnod
  obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hnod
  let i' : Fin q.length := ⟨i.val, by simpa using i.isLt⟩
  let j' : Fin q.length := ⟨j.val, by simpa using j.isLt⟩
  have heq' : (q.get i').1 = (q.get j').1 := by
    simpa [i', j'] using heq
  have hdelete : ∀ {a b : Fin q.length}, a.val < b.val →
      (q.get a).1 = (q.get b).1 → False := by
    intro a b hab heqab
    have hb : b.val ≤ q.length := by omega
    have heqa := (validPath_get G σ hq a.isLt).1
    have heqb := (validPath_get G σ hq b.isLt).1
    have hend : endState G s (q.take a.val) = endState G s (q.take b.val) := by
      rw [← heqa, ← heqb]
      exact heqab
    obtain ⟨p, c, r, _hp, _hc, _hclosed, _hcne, hr, hrl, _hweight,
      _hlen, hendr, _hrdef⟩ := exists_shorter_path_of_repeat G σ hq hab hb hend
    have hle := hmin r hr hendr
    omega
  have hival : i'.val ≠ j'.val := by
    intro h
    apply hne
    apply Fin.ext
    exact h
  rcases lt_or_gt_of_ne hival with hij | hji
  · exact hdelete hij heq'
  · exact hdelete hji heq'.symm

theorem disjoint_map_fst_of_shortest_to_set (G : Arena S A) (σ : S → A)
    {s : S} {q : List (S × A)} (hq : ValidPath G σ s q)
    (states : List S)
    (hmin : ∀ r : List (S × A), ValidPath G σ s r →
      endState G s r ∈ states → q.length ≤ r.length) :
    (q.map Prod.fst).Disjoint states := by
  rw [List.disjoint_left]
  intro y hy hys
  obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hy
  have hkq : k < q.length := by simpa using hk
  have hget := (validPath_get G σ hq hkq).1
  simp only [List.getElem_map] at hkEq
  have hyEnd : y = endState G s (q.take k) := hkEq.symm.trans hget
  have hmem : endState G s (q.take k) ∈ states := by rwa [← hyEnd]
  have hle := hmin (q.take k) (validPath_take G σ hq k) hmem
  simp only [List.length_take, Nat.min_eq_left hkq.le] at hle
  omega

/-- A shortest prefix and a rotation of a negative simple cycle fit together
without repeating an edge-start state. -/
def CompatibleNegativeCycle (G : Arena S A) (σ : S → A)
    (s x : S) (q d : List (S × A)) : Prop :=
  ValidPath G σ s q ∧ endState G s q = x ∧
    ValidPath G σ x d ∧ d ≠ [] ∧ endState G x d = x ∧
    ((q ++ d).map Prod.fst).Nodup ∧ pathWeight G x d < 0

theorem exists_compatibleNegativeCycle (G : Arena S A) (σ : S → A)
    {s t : S} {c : List (S × A)}
    (h : SimpleNegativeReachableClosedWalk G σ s t c) :
    ∃ x q d, CompatibleNegativeCycle G σ s x q d := by
  classical
  obtain ⟨⟨p, hp, hpend, hc, hcne, hclosed⟩, hnod, hneg⟩ := h
  let states := c.map Prod.fst
  have htmem : t ∈ states := by
    change t ∈ c.map Prod.fst
    exact start_mem_map_fst_of_validPath G σ hc hcne
  let P : ℕ → Prop := fun n => ∃ q : List (S × A),
    q.length = n ∧ ValidPath G σ s q ∧ endState G s q ∈ states
  have hP : ∃ n, P n := by
    refine ⟨p.length, p, rfl, hp, ?_⟩
    rwa [hpend]
  let n := Nat.find hP
  obtain ⟨q, hqlen, hq, hqmem⟩ := Nat.find_spec hP
  have hmin : ∀ r : List (S × A), ValidPath G σ s r →
      endState G s r ∈ states → q.length ≤ r.length := by
    intro r hr hrmem
    rw [hqlen]
    exact Nat.find_min' hP (m := r.length) ⟨r, rfl, hr, hrmem⟩
  have hqnod : (q.map Prod.fst).Nodup := by
    apply nodup_map_fst_of_shortest G σ hq
    intro r hr hreq
    apply hmin r hr
    rwa [hreq]
  have hqdisj : (q.map Prod.fst).Disjoint states :=
    disjoint_map_fst_of_shortest_to_set G σ hq states hmin
  let x := endState G s q
  have hxmem : x ∈ c.map Prod.fst := hqmem
  obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hxmem
  have hkc : k < c.length := by simpa using hk
  simp only [List.getElem_map] at hkEq
  have hget := (validPath_get G σ hc hkc).1
  have hstart : endState G t (c.take k) = x := hget.symm.trans hkEq
  let d := c.rotate k
  obtain ⟨hdvalid, hdclosed, hdweight⟩ := validPath_rotate_closed G σ hc hclosed hkc.le
  rw [hstart] at hdvalid hdclosed hdweight
  have hdne : d ≠ [] := by
    rw [← List.length_pos_iff, show d.length = c.length from List.length_rotate c k,
      List.length_pos_iff]
    exact hcne
  have hdnod : (d.map Prod.fst).Nodup := nodup_map_fst_rotate c k hnod
  have hqdisjd : (q.map Prod.fst).Disjoint (d.map Prod.fst) := by
    rw [List.disjoint_left] at hqdisj ⊢
    intro y hyq hyd
    apply hqdisj hyq
    rw [show d = c.rotate k from rfl, List.map_rotate] at hyd
    exact List.mem_rotate.mp hyd
  have hcombined : ((q ++ d).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append']
    exact ⟨hqnod, hdnod, hqdisjd⟩
  refine ⟨x, q, d, hq, rfl, hdvalid, hdne, hdclosed, hcombined, ?_⟩
  rw [hdweight]
  exact hneg

end SafeAgents.Others.HistoryOptimality
