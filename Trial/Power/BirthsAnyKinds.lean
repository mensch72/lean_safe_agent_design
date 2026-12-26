import Trial.Power.BirthsKinds

/-!
# Groups with players of several kinds: which kinds count, for any metric

`Trial/Power/BirthsKinds.lean` treats groups whose players have a kind, for example "lives now" or
"is dead", and shows which weights the axioms (P1) to (P5) leave for the kinds. This file has the
tools for an arbitrary metric `Φ` of such groups, one that need not be a sum. One kind is the
*reference kind*, and every group has a player of it.

* `SameKind`, `CountsNot`: two kinds can be exchanged, and a player of a kind changes nothing;
* `CountsOnly`: only certain kinds count, and they count as if they were of the reference kind;
* `countsOnly_iff`: this can be seen kind by kind;
* `map_kinds`: if each kind can be exchanged for its image, all players may change at once;
* `not_countsNot`: if a common gain counts in full (`CommonGain`), players of the reference kind
  cannot all change nothing.

It is used for births and deaths over time, in `Trial/Power/BirthsAny.lean`, where the kinds are
what a metric sees of a human's life.
-/

namespace SafeAgents

open WholeAgg

namespace Births

variable {K : Type*} {k₀ : K} {Φ : Multiset (K × ℝ × ℝ) → ℝ}

/-! ### Which kinds count -/

/-- **A common gain counts in full**: if the power of everybody rises by `c ≥ 0`, so does the power
of the group.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `Φ`: the power of a group

The result is a proposition. -/
def CommonGain (k₀ : K) (Φ : Multiset (K × ℝ × ℝ) → ℝ) : Prop :=
  ∀ (c : ℝ) (g : Multiset (K × ℝ × ℝ)), 0 ≤ c → IsKindGroup k₀ g → Φ (raiseAll c g) = Φ g + c

/-- **The metric of one moment**: the power of a group whose members are all of the reference kind.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `Φ`: the power of a group
* `m`: the group, each player with its number of humans and their power

The result is a power. -/
def atOnce (k₀ : K) (Φ : Multiset (K × ℝ × ℝ) → ℝ) (m : Multiset (ℝ × ℝ)) : ℝ := Φ (ofKind k₀ m)

/-- the players who count, without their kinds.

* `K`: the kinds (implicit)
* `w`: which kinds count
* `g`: the group

The result is a group without kinds. -/
def countedOf (w : K → Bool) (g : Multiset (K × ℝ × ℝ)) : Multiset (ℝ × ℝ) :=
  (g.filter fun q => w q.1 = true).map Prod.snd

/-- **Only certain players count, and they count as at one moment.**

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `w`: which kinds count
* `Φ`: the power of a group

The result is a proposition: on every group the power is the metric of one moment, applied to those
who count. -/
def CountsOnly (k₀ : K) (w : K → Bool) (Φ : Multiset (K × ℝ × ℝ) → ℝ) : Prop :=
  ∀ g, IsKindGroup k₀ g → Φ g = atOnce k₀ Φ (countedOf w g)

/-- players of two kinds can be exchanged.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `Φ`: the power of a group
* `k`, `k'`: the two kinds

The result is a proposition: in no group does it matter of which of the two kinds a further player
is. -/
def SameKind (k₀ : K) (Φ : Multiset (K × ℝ × ℝ) → ℝ) (k k' : K) : Prop :=
  ∀ (ω x : ℝ) (g : Multiset (K × ℝ × ℝ)), 0 < ω → 0 ≤ x → IsKindGroup k₀ g →
    Φ ((k, ω, x) ::ₘ g) = Φ ((k', ω, x) ::ₘ g)

/-- a player of a kind changes nothing.

* `K`: the kinds (implicit)
* `k₀`: the reference kind
* `Φ`: the power of a group
* `k`: the kind

The result is a proposition: no group gets another power by a further player of this kind. -/
def CountsNot (k₀ : K) (Φ : Multiset (K × ℝ × ℝ) → ℝ) (k : K) : Prop :=
  ∀ (ω x : ℝ) (g : Multiset (K × ℝ × ℝ)), 0 < ω → 0 ≤ x → IsKindGroup k₀ g →
    Φ ((k, ω, x) ::ₘ g) = Φ g

/-- exchange in the other direction.

* `K`, `k₀`: the kinds and the reference kind (implicit)
* `Φ`, `k`, `k'`: the power of a group and the two kinds (implicit)
* `h`: they can be exchanged

The result is the same with the kinds in the other order. -/
theorem SameKind.symm {k k' : K} (h : SameKind k₀ Φ k k') : SameKind k₀ Φ k' k :=
  fun ω x g hω hx hg => (h ω x g hω hx hg).symm

/-- exchange in two steps.

* `K`, `k₀`: the kinds and the reference kind (implicit)
* `Φ`, `k`, `k'`, `k''`: the power of a group and three kinds (implicit)
* `h`, `h'`: the first two can be exchanged, and the last two

The result is that the first and the last can be exchanged. -/
theorem SameKind.trans {k k' k'' : K} (h : SameKind k₀ Φ k k') (h' : SameKind k₀ Φ k' k'') :
    SameKind k₀ Φ k k'' :=
  fun ω x g hω hx hg => (h ω x g hω hx hg).trans (h' ω x g hω hx hg)

/-- a kind that can be exchanged for one that does not count does not count.

* `K`, `k₀`: the kinds and the reference kind (implicit)
* `Φ`, `k`, `k'`: the power of a group and the two kinds (implicit)
* `h`: they can be exchanged
* `h'`: the second does not count

The result is that the first does not count. -/
theorem SameKind.not {k k' : K} (h : SameKind k₀ Φ k k') (h' : CountsNot k₀ Φ k') :
    CountsNot k₀ Φ k :=
  fun ω x g hω hx hg => (h ω x g hω hx hg).trans (h' ω x g hω hx hg)

/-- a player more among those who may count.

* `K`: the kinds of players (implicit)
* `w`: which kinds count
* `q`, `g`: the further player and the group

The result is that it is among those who count exactly if its kind counts. -/
theorem countedOf_cons (w : K → Bool) (q : K × ℝ × ℝ)
    (g : Multiset (K × ℝ × ℝ)) : countedOf w (q ::ₘ g) =
      if w q.1 = true then q.2 ::ₘ countedOf w g else countedOf w g := by
  unfold countedOf
  split_ifs with h
  · rw [Multiset.filter_cons_of_pos (p := fun q : K × ℝ × ℝ => w q.1 = true) _ h,
      Multiset.map_cons]
  · rw [Multiset.filter_cons_of_neg (p := fun q : K × ℝ × ℝ => w q.1 = true) _ h]

/-- the two cases of `countedOf_cons`.

* `K`: the kinds of players (implicit)
* `w`, `q`, `g`: which kinds count, the further player and the group (`w`, `q` implicit)

The result is the conjunction of the two cases. -/
theorem countedOf_cases {w : K → Bool} {q : K × ℝ × ℝ}
    (g : Multiset (K × ℝ × ℝ)) :
    (w q.1 = true → countedOf w (q ::ₘ g) = q.2 ::ₘ countedOf w g) ∧
      (w q.1 = false → countedOf w (q ::ₘ g) = countedOf w g) :=
  ⟨fun h => (countedOf_cons w q g).trans (ite_eq_left h),
    fun h => (countedOf_cons w q g).trans (ite_eq_right (by rw [h]; exact Bool.false_ne_true))⟩

/-- in a group whose members are all of the reference kind, everybody counts, if this kind counts.

* `K`, `k₀`: the kinds of players and the reference kind (implicit)
* `w`, `hw`: which kinds count; the reference kind does (`w` implicit)
* `m`: the group

The result is the equation. -/
theorem countedOf_ofKind {w : K → Bool} (hw : w k₀ = true)
    (m : Multiset (ℝ × ℝ)) : countedOf w (ofKind k₀ m) = m := by
  induction m using Multiset.induction_on with
  | empty => rfl
  | cons q m ih =>
    rw [ofKind, Multiset.map_cons, ← ofKind, countedOf_cons, ite_eq_left hw, ih]

/-- those who count are a group.

* `K`, `k₀`: the kinds of players and the reference kind (implicit)
* `w`, `hw`: which kinds count; the reference kind does (`w` implicit)
* `g`, `hg`: a group in which somebody is of the reference kind (`g` implicit)

The result is the condition of the axioms at one moment. -/
theorem isProfile_countedOf {w : K → Bool} (hw : w k₀ = true)
    {g : Multiset (K × ℝ × ℝ)} (hg : IsKindGroup k₀ g) :
    IsProfile (countedOf w g) := by
  have hmem : ∀ r ∈ countedOf w g, ∃ q ∈ g, q.2 = r := fun r hr => by
    obtain ⟨q, hq, e⟩ := Multiset.mem_map.1 hr
    exact ⟨q, (Multiset.mem_filter.1 hq).1, e⟩
  refine ⟨fun h0 => ?_, fun r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨q, hq, hk⟩ := hg.some
    have : q.2 ∈ countedOf w g :=
      Multiset.mem_map_of_mem _ (Multiset.mem_filter.2 ⟨hq, by rw [hk]; exact hw⟩)
    rw [h0] at this
    exact Multiset.notMem_zero _ this
  · obtain ⟨q, hq, rfl⟩ := hmem r hr
    exact hg.pos q hq
  · obtain ⟨q, hq, rfl⟩ := hmem r hr
    exact hg.nonneg q hq

/-- **Who counts, kind by kind**: only the kinds of `w` count, and as at one moment, exactly if each
of them can be exchanged for the reference kind and all other kinds change nothing.

* `K`, `k₀`: the kinds of players and the reference kind (implicit)
* `w`, `hw`: which kinds count; the reference kind does (`w` implicit)
* `Φ`: the power of a group

The result is the equivalence. -/
theorem countsOnly_iff {w : K → Bool} (hw : w k₀ = true) (Φ : Multiset (K × ℝ × ℝ) → ℝ) :
    CountsOnly k₀ w Φ ↔ ∀ k, (w k = true → SameKind k₀ Φ k k₀) ∧
      (w k = false → CountsNot k₀ Φ k) := by
  constructor
  · intro h k
    refine ⟨fun hk ω x g hω hx hg => ?_, fun hk ω x g hω hx hg => ?_⟩
    · rw [h _ (hg.cons (q := (k, ω, x)) hω hx), h _ (hg.cons (q := (k₀, ω, x)) hω hx),
        countedOf_cons, countedOf_cons, ite_eq_left hk, ite_eq_left hw]
    · rw [h _ (hg.cons (q := (k, ω, x)) hω hx), h g hg, countedOf_cons, ite_eq_right
        (by rw [hk]; exact Bool.false_ne_true)]
  · intro h g hg
    obtain ⟨r, hr, hk⟩ := hg.some
    obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hr
    obtain ⟨k, a⟩ := r
    obtain rfl : k₀ = k := hk.symm
    -- the players of `n` one by one; `l` are those who were found to count
    have key : ∀ (n : Multiset (K × ℝ × ℝ)) (l : Multiset (ℝ × ℝ)),
        IsKindGroup k₀ (ofKind k₀ (a ::ₘ l) + n) →
        Φ (ofKind k₀ (a ::ₘ l) + n) =
          Φ (ofKind k₀ (a ::ₘ (l + countedOf w n))) := by
      intro n
      induction n using Multiset.induction_on with
      | empty => intro l _; rw [add_zero, countedOf, Multiset.filter_zero, Multiset.map_zero,
          add_zero]
      | cons q n ih =>
        intro l hl
        have hq : q ∈ ofKind k₀ (a ::ₘ l) + q ::ₘ n :=
          Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_self _ _))
        have hsub : ∀ s ∈ ofKind k₀ (a ::ₘ l) + n,
            s ∈ ofKind k₀ (a ::ₘ l) + q ::ₘ n := fun s hs =>
          (Multiset.mem_add.1 hs).elim (fun h => Multiset.mem_add.2 (Or.inl h))
            fun h => Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_of_mem h))
        have hrest : IsKindGroup k₀ (ofKind k₀ (a ::ₘ l) + n) :=
          ⟨⟨(k₀, a), Multiset.mem_add.2 (Or.inl
            (Multiset.mem_map_of_mem _ (Multiset.mem_cons_self _ _))), rfl⟩,
            fun s hs => hl.pos s (hsub s hs), fun s hs => hl.nonneg s (hsub s hs)⟩
        have hω := hl.pos q hq
        have hx := hl.nonneg q hq
        rw [Multiset.add_cons, countedOf_cons]
        cases hk : w q.1 with
        | false =>
          rw [(h q.1).2 hk q.2.1 q.2.2 _ hω hx hrest, ih l hrest, ite_eq_right Bool.false_ne_true]
        | true =>
          have e : (k₀, q.2) ::ₘ (ofKind k₀ (a ::ₘ l) + n) =
              ofKind k₀ (a ::ₘ q.2 ::ₘ l) + n := by
            rw [← Multiset.cons_add, ofKind, ofKind, Multiset.map_cons, Multiset.map_cons,
              Multiset.map_cons, Multiset.cons_swap]
          have hnew : IsKindGroup k₀ (ofKind k₀ (a ::ₘ q.2 ::ₘ l) + n) :=
            e ▸ hrest.cons (q := (k₀, q.2)) hω hx
          rw [(h q.1).1 hk q.2.1 q.2.2 _ hω hx hrest, ite_eq_left rfl]
          show Φ ((k₀, q.2) ::ₘ _) = _
          rw [e, ih _ hnew, Multiset.cons_add, Multiset.add_cons]
    have e0 : (k₀, a) ::ₘ n = ofKind k₀ (a ::ₘ 0) + n := by
      rw [ofKind, Multiset.map_cons, Multiset.map_zero, Multiset.cons_add, zero_add]
    rw [e0] at hg
    rw [e0, key n 0 hg, atOnce, ← e0, countedOf_cons, ite_eq_left hw, zero_add]

/-- a group with a common gain is a group.

* `K`, `k₀`: the kinds of players and the reference kind (implicit)
* `t`, `ht`: the gain, which is not negative (`t` implicit)
* `g`, `hg`: the group (`g` implicit)

The result is the condition of the axioms at one moment. -/
theorem isKindGroup_raiseAll {t : ℝ} (ht : 0 ≤ t) {g : Multiset (K × ℝ × ℝ)}
    (hg : IsKindGroup k₀ g) : IsKindGroup k₀ (raiseAll t g) := by
  obtain ⟨r, hr, hk⟩ := hg.some
  refine ⟨⟨_, Multiset.mem_map_of_mem _ hr, hk⟩, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hs
    exact hg.pos q hq
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hs
    exact add_nonneg (hg.nonneg q hq) ht

/-- a group whose kinds are changed is a group, if the reference kind stays as it is.

* `K`, `k₀`: the kinds of players and the reference kind (implicit)
* `f`, `hf`: the change of the kinds (`f` implicit)
* `g`, `hg`: the group (`g` implicit)

The result is the condition of the axioms at one moment. -/
theorem isKindGroup_map {f : K → K} (hf : f k₀ = k₀)
    {g : Multiset (K × ℝ × ℝ)} (hg : IsKindGroup k₀ g) :
    IsKindGroup k₀ (g.map fun q => (f q.1, q.2)) := by
  obtain ⟨r, hr, hk⟩ := hg.some
  refine ⟨⟨_, Multiset.mem_map_of_mem _ hr, by rw [hk]; exact hf⟩, fun s hs => ?_, fun s hs => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hs
    exact hg.pos q hq
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hs
    exact hg.nonneg q hq

/-- if single players can be exchanged kind for kind, so can all of a group.

* `K`, `k₀`, `Φ`: the kinds of players, the reference kind and the power of a group (implicit)
* `f`, `hf`: the change of the kinds, which leaves the reference kind as it is (`f` implicit)
* `h`: each kind can be exchanged for its image
* `g`, `hg`: the group (`g` implicit)

The result is that the power of the group does not change. -/
theorem map_kinds {f : K → K} (hf : f k₀ = k₀)
    (h : ∀ k, SameKind k₀ Φ k (f k)) {g : Multiset (K × ℝ × ℝ)}
    (hg : IsKindGroup k₀ g) : Φ (g.map fun q => (f q.1, q.2)) = Φ g := by
  obtain ⟨r, hr, hk⟩ := hg.some
  obtain ⟨n, rfl⟩ := Multiset.exists_cons_of_mem hr
  -- the players of `n` one by one; those of `l` are done
  have key : ∀ n l : Multiset (K × ℝ × ℝ), IsKindGroup k₀ (r ::ₘ (l + n)) →
      Φ (r ::ₘ (l + n.map fun q => (f q.1, q.2))) = Φ (r ::ₘ (l + n)) := by
    intro n
    induction n using Multiset.induction_on with
    | empty => intro l _; rw [Multiset.map_zero]
    | cons q n ih =>
      intro l hl
      have hq : q ∈ r ::ₘ (l + q ::ₘ n) := Multiset.mem_cons_of_mem
        (Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_self _ _)))
      have hsub : ∀ s ∈ r ::ₘ (l + n), s ∈ r ::ₘ (l + q ::ₘ n) := fun s hs =>
        (Multiset.mem_cons.1 hs).elim (fun h => h ▸ Multiset.mem_cons_self _ _) fun hs =>
          Multiset.mem_cons_of_mem ((Multiset.mem_add.1 hs).elim
            (fun h => Multiset.mem_add.2 (Or.inl h))
            fun h => Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_of_mem h)))
      have hrest : IsKindGroup k₀ (r ::ₘ (l + n)) :=
        ⟨⟨r, Multiset.mem_cons_self _ _, hk⟩, fun s hs => hl.pos s (hsub s hs),
          fun s hs => hl.nonneg s (hsub s hs)⟩
      have hω := hl.pos q hq
      have hx := hl.nonneg q hq
      have e : ∀ (q : K × ℝ × ℝ) (n : Multiset (K × ℝ × ℝ)),
          r ::ₘ (l + q ::ₘ n) = r ::ₘ (q ::ₘ l + n) := fun q n => by
        rw [Multiset.add_cons, Multiset.cons_add]
      have e2 : ∀ (q : K × ℝ × ℝ),
          r ::ₘ (q ::ₘ l + n) = q ::ₘ (r ::ₘ (l + n)) := fun q => by
        rw [Multiset.cons_add, Multiset.cons_swap]
      have hnew : IsKindGroup k₀ (r ::ₘ ((f q.1, q.2) ::ₘ l + n)) := by
        rw [e2]
        exact hrest.cons (q := (f q.1, q.2)) hω hx
      rw [Multiset.map_cons, e, ih _ hnew, e2, e, e2]
      exact (h q.1 q.2.1 q.2.2 _ hω hx hrest).symm
  have e := key n 0 (by rwa [zero_add])
  rw [zero_add, zero_add] at e
  rw [Multiset.map_cons, ← e]
  refine congrArg (fun a => Φ (a ::ₘ _)) (Prod.ext ?_ rfl)
  show f r.1 = r.1
  rw [hk, hf]

/-- two numbers can be made equal by two gains.

* `x`, `y`: the numbers

The result is that there are such gains, none negative. -/
theorem exists_gains (x y : ℝ) : ∃ t t' : ℝ, 0 ≤ t ∧ 0 ≤ t' ∧ x + t = y + t' :=
  ⟨max 0 (y - x), max 0 (y - x) + x - y, le_max_left _ _, by linarith [le_max_right 0 (y - x)],
    by ring⟩

/-- **Not everybody can change nothing**: if a common gain counts in full, a further player of the
reference kind changes the power of some group.

* `K`, `k₀`: the kinds and the reference kind (implicit)
* `Φ`, `hG`: the power of a group, in which a common gain counts in full (`Φ` implicit)

The result is that players of the reference kind do not all change nothing. Otherwise one human with
the power 0 and one with the power 1 would have together the power of each of them. -/
theorem not_countsNot (hG : CommonGain k₀ Φ) : ¬ CountsNot k₀ Φ k₀ := fun hn => by
  have h0 : IsKindGroup k₀ ({(k₀, 1, 0)} : Multiset (K × ℝ × ℝ)) :=
    ⟨⟨_, Multiset.mem_singleton_self _, rfl⟩,
      fun q hq => by rw [Multiset.mem_singleton.1 hq]; exact one_pos,
      fun q hq => by rw [Multiset.mem_singleton.1 hq]⟩
  have h1 := isKindGroup_raiseAll zero_le_one h0
  have e : raiseAll 1 ({(k₀, 1, 0)} : Multiset (K × ℝ × ℝ)) = {(k₀, 1, 1)} := by
    rw [raiseAll, Multiset.map_singleton, zero_add]
  have e0 := hn 1 1 _ one_pos zero_le_one h0
  have e1 := hn 1 0 _ one_pos le_rfl h1
  have e2 : (k₀, (1 : ℝ), (1 : ℝ)) ::ₘ ({(k₀, 1, 0)} : Multiset (K × ℝ × ℝ)) =
      (k₀, 1, 0) ::ₘ raiseAll 1 ({(k₀, 1, 0)} : Multiset (K × ℝ × ℝ)) := by
    rw [e]
    exact Multiset.pair_comm _ _
  rw [e2, e1, hG 1 _ zero_le_one h0] at e0
  linarith

end Births

end SafeAgents
