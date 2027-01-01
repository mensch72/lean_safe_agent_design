import Trial.AxiomPool.OthersInfiniteReach

/-!
# Safety objectives on an infinite arena

This file dualises the reachability attractor of
`Trial/AxiomPool/OthersInfiniteReach.lean` to a safety objective.

We reuse `Arena S A B` from that file, now reading `G.target` as the set of
*bad* states that the person wants to avoid forever.  At a state the person
chooses `a : A`, and the others respond with `b : B` after seeing `a`.

* `SafePre W` is the one-step controllable predecessor for keeping a play in
  `W` forever: `s` is not bad and some action `a` works against every response.
* `BadPre U` is its De Morgan dual: `s` is bad, or for every person action the
  others have a response into `U`.
* `BadWithin n s` is the ranked attractor for the *others* forcing a bad state.
  Its unbounded version `BadWinning` is the least fixed point of `BadPre`.
* `SafeWinning` is the complement of `BadWinning`.  It is the greatest fixed
  point of `SafePre`, and equals the set of states from which the person has a
  memoryless strategy that avoids bad states forever against every response
  strategy of the others.

The main theorems are `safeWinning_iff_pre`, `safeWinning_greatest`,
`safeWinning_iff_forcing_strategy` and `badWinning_iff_forcing_strategy`.
-/

namespace SafeAgents.Others.InfiniteReach

open Classical
open scoped BigOperators

variable {S A B : Type*}

namespace Arena

/-- Controllable predecessor for a safety objective: the current state is not
bad and the person has one action after which every response stays in `W`. -/
def SafePre (G : Arena S A B) (W : S → Prop) (s : S) : Prop :=
  ¬ G.target s ∧ ∃ a : A, ∀ b : B, W (G.step s a b)

/-- Dual predecessor for the others' reachability of a bad state: either the
state is already bad, or every person action can be answered into `U`. -/
def BadPre (G : Arena S A B) (U : S → Prop) (s : S) : Prop :=
  G.target s ∨ ∀ a : A, ∃ b : B, U (G.step s a b)

/-- The two predecessor operators are De Morgan duals. -/
theorem badPre_iff_not_safePre (G : Arena S A B) (U : S → Prop) (s : S) :
    G.BadPre U s ↔ ¬ G.SafePre (fun t => ¬ U t) s := by
  unfold SafePre BadPre
  constructor
  · rintro (ht | hall) ⟨hnt, a, ha⟩
    · exact hnt ht
    · obtain ⟨b, hb⟩ := hall a
      exact ha b hb
  · intro h
    by_cases ht : G.target s
    · exact Or.inl ht
    · refine Or.inr ?_
      intro a
      by_contra hnone
      apply h
      refine ⟨ht, a, ?_⟩
      intro b
      exact fun hb => hnone ⟨b, hb⟩

/-- A ranked derivation that the others force the play into a bad state, where
at a non-bad state every person action has a chosen response leading to a
smaller-rank derivation.  Only the person's action type needs to be finite. -/
inductive BadWithin (G : Arena S A B) [Fintype A] : ℕ → S → Prop
  | target {s : S} (h : G.target s) : BadWithin G 0 s
  | move {s : S} (hs : ¬ G.target s) (b : A → B) (r : A → ℕ)
      (h : ∀ a, BadWithin G (r a) (G.step s a (b a))) :
      BadWithin G (1 + ∑ a, r a) s

/-- The unbounded bad attractor: the others can force a bad state in finitely
many rounds. -/
def BadWinning (G : Arena S A B) [Fintype A] (s : S) : Prop :=
  ∃ n, G.BadWithin n s

/-- The least rank of a bad-attractor derivation, or zero outside it. -/
noncomputable def badRank (G : Arena S A B) [Fintype A] (s : S) : ℕ :=
  if h : G.BadWinning s then Nat.find h else 0

theorem badWithin_rank (G : Arena S A B) [Fintype A] {s : S}
    (h : G.BadWinning s) : G.BadWithin (G.badRank s) s := by
  rw [badRank, dite_eq_left h]
  exact Nat.find_spec h

theorem badRank_le (G : Arena S A B) [Fintype A] {n : ℕ} {s : S}
    (h : G.BadWithin n s) : G.badRank s ≤ n := by
  have hw : G.BadWinning s := ⟨n, h⟩
  rw [badRank, dite_eq_left hw]
  exact Nat.find_min' hw h

/-- A response function that leads into the bad attractor and strictly lowers
the rank against every person action. -/
def BadGood (G : Arena S A B) [Fintype A] (s : S) (b : A → B) : Prop :=
  ∀ a, G.BadWinning (G.step s a (b a)) ∧
    G.badRank (G.step s a (b a)) < G.badRank s

/-- At a non-bad bad-attractor state, a least-rank derivation supplies a good
response function. -/
theorem exists_badGood (G : Arena S A B) [Fintype A] {s : S}
    (hs : ¬ G.target s) (hw : G.BadWinning s) :
    ∃ b : A → B, G.BadGood s b := by
  have h := G.badWithin_rank hw
  generalize hn : G.badRank s = n at h
  cases h with
  | target ht => exact (hs ht).elim
  | @move s _ b r h =>
      refine ⟨b, fun a => ⟨⟨r a, h a⟩, ?_⟩⟩
      rw [hn]
      calc
        G.badRank (G.step s a (b a)) ≤ r a := G.badRank_le (h a)
        _ ≤ ∑ a', r a' :=
          Finset.single_le_sum (fun i _ => Nat.zero_le (r i))
            (Finset.mem_univ a)
        _ < 1 + ∑ a', r a' := by omega

/-- The memoryless response strategy of the others obtained by choosing a good
response function at every non-bad bad-attractor state. -/
noncomputable def badStrategy (G : Arena S A B) [Fintype A] [Nonempty B]
    (s : S) : A → B :=
  if h : ¬ G.target s ∧ G.BadWinning s then
    Classical.choose (G.exists_badGood h.1 h.2)
  else
    fun _ => Classical.choice inferInstance

theorem badStrategy_good (G : Arena S A B) [Fintype A] [Nonempty B]
    {s : S} (hs : ¬ G.target s) (hw : G.BadWinning s) :
    G.BadGood s (G.badStrategy s) := by
  rw [badStrategy, dite_eq_left ⟨hs, hw⟩]
  exact Classical.choose_spec (G.exists_badGood hs hw)

/-- From a bad-attractor state, the memoryless response strategy of the others
reaches a bad state against every memoryless person strategy, within at most
`badRank s` rounds.  Recursion is on the strictly decreasing rank. -/
theorem exists_play_bad_of_badWinning (G : Arena S A B) [Fintype A] [Nonempty B]
    {s : S} (hw : G.BadWinning s) (σ : S → A) :
    ∃ n ≤ G.badRank s, G.target (G.play σ G.badStrategy n s) := by
  by_cases hs : G.target s
  · exact ⟨0, Nat.zero_le _, hs⟩
  · have hgood := G.badStrategy_good hs hw
    let a := σ s
    let b := G.badStrategy s a
    let t := G.step s a b
    have ht : G.BadWinning t := (hgood a).1
    have hlt : G.badRank t < G.badRank s := (hgood a).2
    obtain ⟨n, hnle, hn⟩ :=
      G.exists_play_bad_of_badWinning (s := t) ht σ
    refine ⟨n + 1, ?_, ?_⟩
    · omega
    · simpa [play, next, a, b, t] using hn
termination_by G.badRank s
decreasing_by exact hlt

/-- The bad attractor is exactly the fixed point of the dual predecessor. -/
theorem badWinning_iff_pre (G : Arena S A B) [Fintype A] (s : S) :
    G.BadWinning s ↔ G.BadPre G.BadWinning s := by
  constructor
  · intro hw
    have h := G.badWithin_rank hw
    generalize hn : G.badRank s = n at h
    cases h with
    | target ht => exact Or.inl ht
    | @move s _ b r h =>
        exact Or.inr fun a => ⟨b a, ⟨r a, h a⟩⟩
  · rintro (ht | hresp)
    · exact ⟨0, .target ht⟩
    · by_cases hs : G.target s
      · exact ⟨0, .target hs⟩
      · choose b hb using hresp
        choose r hr using hb
        exact ⟨1 + ∑ a, r a, .move hs b r hr⟩

/-- **Leastness of the bad attractor:** every pre-fixed point of the dual
predecessor contains it. -/
theorem badWinning_least (G : Arena S A B) [Fintype A] {U : S → Prop}
    (hU : ∀ s, G.BadPre U s → U s) {n : ℕ} {s : S}
    (h : G.BadWithin n s) : U s := by
  induction h with
  | target ht => exact hU _ (Or.inl ht)
  | @move s _ b r h ih =>
      exact hU s (Or.inr fun a => ⟨b a, ih a⟩)

/-- The safety winning region: states from which the others cannot force a bad
state, i.e. the complement of `BadWinning`. -/
def SafeWinning (G : Arena S A B) [Fintype A] (s : S) : Prop :=
  ¬ G.BadWinning s

/-- The safety winning region is a fixed point of `SafePre`. -/
theorem safeWinning_iff_pre (G : Arena S A B) [Fintype A] (s : S) :
    G.SafeWinning s ↔ G.SafePre G.SafeWinning s := by
  constructor
  · intro hs
    have hnot : ¬ G.BadPre G.BadWinning s :=
      fun h => hs ((G.badWinning_iff_pre s).mpr h)
    unfold BadPre at hnot
    unfold SafePre
    constructor
    · intro ht
      exact hnot (Or.inl ht)
    · by_contra hno
      apply hnot
      right
      intro a
      by_contra hnone
      apply hno
      refine ⟨a, fun b => ?_⟩
      intro hb
      exact hnone ⟨b, hb⟩
  · intro hsp hbw
    have hpre := (G.badWinning_iff_pre s).mp hbw
    unfold BadPre at hpre
    unfold SafePre at hsp
    rcases hpre with ht | hall
    · exact hsp.1 ht
    · obtain ⟨a, ha⟩ := hsp.2
      obtain ⟨b, hb⟩ := hall a
      exact ha b hb

/-- **Greatestness of the safety region:** any post-fixed point of `SafePre`
lies inside `SafeWinning`. -/
theorem safeWinning_greatest (G : Arena S A B) [Fintype A] {W : S → Prop}
    (hW : ∀ s, W s → G.SafePre W s) {s : S} (hs : W s) :
    G.SafeWinning s := by
  intro hbw
  have hU : ∀ t, G.BadPre (fun u => ¬ W u) t → ¬ W t := by
    intro t ht hWt
    have hsp := hW t hWt
    unfold SafePre at hsp
    unfold BadPre at ht
    rcases ht with ht | hall
    · exact hsp.1 ht
    · obtain ⟨a, ha⟩ := hsp.2
      obtain ⟨b, hb⟩ := hall a
      exact hb (ha b)
  exact (G.badWinning_least hU (G.badWithin_rank hbw)) hs

/-- A safety winning state is not bad and has a person action that keeps every
response in the safety winning region. -/
theorem exists_safe_action (G : Arena S A B) [Fintype A] {s : S}
    (hs : G.SafeWinning s) :
    ¬ G.target s ∧ ∃ a : A, ∀ b : B,
      G.SafeWinning (G.step s a b) := by
  have hpre := (G.safeWinning_iff_pre s).mp hs
  unfold SafePre at hpre
  exact hpre

/-- The memoryless safety strategy of the person: at every safety winning state
choose an action that stays in the safety winning region against every response. -/
noncomputable def safeStrategy (G : Arena S A B) [Fintype A] [Nonempty A]
    (s : S) : A :=
  if h : G.SafeWinning s then
    Classical.choose (G.exists_safe_action h).2
  else
    Classical.choice inferInstance

theorem safeStrategy_spec (G : Arena S A B) [Fintype A] [Nonempty A]
    {s : S} (hs : G.SafeWinning s) :
    ∀ b : B, G.SafeWinning (G.step s (G.safeStrategy s) b) := by
  rw [safeStrategy, dite_eq_left hs]
  exact Classical.choose_spec (G.exists_safe_action hs).2

/-- The memoryless safety strategy keeps the whole play inside `SafeWinning`,
against every response strategy of the others. -/
theorem safeWinning_play (G : Arena S A B) [Fintype A] [Nonempty A]
    {s : S} (hs : G.SafeWinning s) (τ : S → A → B) (n : ℕ) :
    G.SafeWinning (G.play G.safeStrategy τ n s) := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
      rw [play]
      apply ih
      exact G.safeStrategy_spec (s := s) hs (τ s (G.safeStrategy s))

/-- In particular the chosen safety strategy never reaches a bad state. -/
theorem safeWinning_never_target (G : Arena S A B) [Fintype A] [Nonempty A]
    {s : S} (hs : G.SafeWinning s) (τ : S → A → B) (n : ℕ) :
    ¬ G.target (G.play G.safeStrategy τ n s) := by
  exact (G.exists_safe_action (G.safeWinning_play hs τ n)).1

/-- **Exact winning-region characterisation for a safety objective.**  The
person keeps the play away from bad states forever precisely from
`SafeWinning`, using a memoryless strategy. -/
theorem safeWinning_iff_forcing_strategy (G : Arena S A B) [Fintype A]
    [Nonempty A] [Nonempty B] (s : S) :
    G.SafeWinning s ↔ ∃ σ : S → A, ∀ τ : S → A → B, ∀ n : ℕ,
      ¬ G.target (G.play σ τ n s) := by
  constructor
  · intro hs
    exact ⟨G.safeStrategy, fun τ n => G.safeWinning_never_target hs τ n⟩
  · rintro ⟨σ, hσ⟩ hbw
    obtain ⟨n, _, hn⟩ := G.exists_play_bad_of_badWinning hbw σ
    exact hσ G.badStrategy n hn

/-- **Exact characterisation of the bad attractor by a memoryless response
strategy.**  The others can force a bad state against every memoryless person
strategy precisely from `BadWinning`; one fixed response strategy suffices and
the bad state is reached within `badRank s` rounds. -/
theorem badWinning_iff_forcing_strategy (G : Arena S A B) [Fintype A]
    [Nonempty A] [Nonempty B] (s : S) :
    G.BadWinning s ↔ ∃ τ : S → A → B, ∀ σ : S → A,
      ∃ n ≤ G.badRank s, G.target (G.play σ τ n s) := by
  constructor
  · intro hw
    exact ⟨G.badStrategy, fun σ => G.exists_play_bad_of_badWinning hw σ⟩
  · rintro ⟨τ, hτ⟩
    by_contra hs
    obtain ⟨n, _, hn⟩ := hτ G.safeStrategy
    exact G.safeWinning_never_target hs τ n hn


/-! ## Finite-horizon safety and bad stages -/

/-- States from which the others can force a bad state within `n` rounds,
without an explicit rank. -/
def BadStage (G : Arena S A B) : ℕ → S → Prop
  | 0 => fun s => G.target s
  | n + 1 => fun s => G.target s ∨ ∀ a : A, ∃ b : B,
      BadStage G n (G.step s a b)

/-- States from which the person can keep the play out of bad states for `n`
rounds (including the current state). -/
def SafeFor (G : Arena S A B) : ℕ → S → Prop
  | 0 => fun s => ¬ G.target s
  | n + 1 => fun s => ¬ G.target s ∧ ∃ a : A, ∀ b : B,
      SafeFor G n (G.step s a b)

theorem badStage_mono_succ (G : Arena S A B) (n : ℕ) {s : S}
    (h : G.BadStage n s) : G.BadStage (n + 1) s := by
  induction n generalizing s with
  | zero =>
      exact Or.inl h
  | succ n ih =>
      rcases h with ht | hall
      · exact Or.inl ht
      · right
        intro a
        obtain ⟨b, hb⟩ := hall a
        exact ⟨b, ih hb⟩

/-- `BadStage` is monotone in the horizon. -/
theorem badStage_mono (G : Arena S A B) {n m : ℕ} (h : n ≤ m) {s : S}
    (hs : G.BadStage n s) : G.BadStage m s := by
  induction h with
  | refl => exact hs
  | step hle ih => exact G.badStage_mono_succ _ ih

/-- Every ranked bad-attractor derivation is also a finite-horizon one. -/
theorem badWithin_imp_badStage (G : Arena S A B) [Fintype A] {n : ℕ} {s : S}
    (h : G.BadWithin n s) : G.BadStage n s := by
  induction h with
  | target ht => exact ht
  | @move s _ b r hr ih =>
      rw [show 1 + ∑ a, r a = (∑ a, r a) + 1 from by omega]
      rw [BadStage]
      right
      intro a
      refine ⟨b a, ?_⟩
      exact G.badStage_mono
        (Finset.single_le_sum (fun i _ => Nat.zero_le (r i))
          (Finset.mem_univ a)) (ih a)

/-- Conversely a finite-horizon bad state is in the bad attractor. -/
theorem badStage_imp_badWinning (G : Arena S A B) [Fintype A] {n : ℕ} {s : S}
    (h : G.BadStage n s) : G.BadWinning s := by
  induction n generalizing s with
  | zero => exact ⟨0, .target h⟩
  | succ n ih =>
      rcases h with ht | hall
      · exact ⟨0, .target ht⟩
      · by_cases hs : G.target s
        · exact ⟨0, .target hs⟩
        · choose b hbStage using hall
          have hbWin : ∀ a, G.BadWinning (G.step s a (b a)) :=
            fun a => ih (hbStage a)
          choose r hr using hbWin
          exact ⟨1 + ∑ a, r a, .move hs b r hr⟩

/-- The finite-horizon safety and bad predicates are complements. -/
theorem safeFor_iff_not_badStage (G : Arena S A B) (n : ℕ) (s : S) :
    G.SafeFor n s ↔ ¬ G.BadStage n s := by
  induction n generalizing s with
  | zero => simp [SafeFor, BadStage]
  | succ n ih =>
      unfold SafeFor BadStage
      constructor
      · rintro ⟨hnt, a, ha⟩
        rintro (ht | hall)
        · exact hnt ht
        · obtain ⟨b, hb⟩ := hall a
          exact (ih (G.step s a b)).mp (ha b) hb
      · intro h
        constructor
        · intro ht
          exact h (Or.inl ht)
        · by_contra hno
          apply h
          right
          intro a
          by_contra hnone
          apply hno
          refine ⟨a, fun b => ?_⟩
          by_contra hnb
          have hbad : G.BadStage n (G.step s a b) := by
            by_contra hb
            exact hnb ((ih (G.step s a b)).mpr hb)
          exact hnone ⟨b, hbad⟩

/-- The bad attractor is exactly the union of the finite-horizon bad stages. -/
theorem badWinning_iff_exists_badStage (G : Arena S A B) [Fintype A] (s : S) :
    G.BadWinning s ↔ ∃ n, G.BadStage n s := by
  constructor
  · intro hw
    exact ⟨G.badRank s, G.badWithin_imp_badStage (G.badWithin_rank hw)⟩
  · rintro ⟨n, hn⟩
    exact G.badStage_imp_badWinning hn

/-- **Safety as a greatest fixed point through finite horizons:** the safety
winning region consists precisely of the states that are safe for every finite
number of rounds. -/
theorem safeWinning_iff_forall_safeFor (G : Arena S A B) [Fintype A] (s : S) :
    G.SafeWinning s ↔ ∀ n, G.SafeFor n s := by
  rw [SafeWinning, G.badWinning_iff_exists_badStage]
  constructor
  · intro hs n
    exact (G.safeFor_iff_not_badStage n s).mpr
      (fun hbad => hs ⟨n, hbad⟩)
  · intro h hbw
    obtain ⟨n, hn⟩ := hbw
    exact (G.safeFor_iff_not_badStage n s).mp (h n) hn

end Arena

end SafeAgents.Others.InfiniteReach
