import Trial.Power.BirthsDemandsPower

/-!
# Two families of rankings, each with one number

Which rankings of groups of any number are left if `RankEqual` (the axioms on groups of the same
number, `Trial/Power/BirthsCritical.lean`) and `AxiomNoCompRank` hold and one further kind of
comparison may not matter? There are two natural answers.

* **`level_family`**: *others who are the same on both sides do not matter* (`AxiomSeparable`,
  existence independence). Exactly the rankings by `∑_h ω_h 2^(−(ξ I_h)) − k N` are left, where less
  ranks higher, with `ξ > 0` and one real number `k`. For `0 < k ≤ 1` this is the critical level
  `c = log₂(1/k)/ξ`; for `k = 0` it is the total of the humans; for `k > 1` every birth is a gain,
  and for `k < 0` every birth is a loss that is larger than under the total.
* **`power_family`**: *a common shift of all powers does not matter* (`AxiomShiftAll`), and *copies*
  do not matter (`AxiomCopies`). Exactly the rankings by `(∑_h ω_h 2^(−(ξ I_h))) / N^θ` are left,
  with one real number `θ`: `θ = 0` is the total and `θ = 1` the mean. By **`birth_rate`** a further
  human is, to first order in the number of those who join, neither a gain nor a loss if its power
  exceeds the mean power of the group by `log₂(1/θ)/ξ`.
* **`both_families`**: only the total (`k = 0`, `θ = 0`) meets both demands.
* `one_conclusion`: in the first family exactly one of two conclusions arises at every `b ≥ 0`, the
  repugnant one or the strong sadistic one.

Both theorems use one more axiom, `AxiomFewMore`: at some group a few more humans can be
compensated by some change of power. It is a condition of regularity on the numbers of humans; the
other axioms leave it open (`Trial/Power/BirthsFamiliesNot.lean`, where also every other axiom is
shown to be needed).

*Reason.* In suitable coordinates a group is a point of the plane, and adding others, or shifting
and copying, is a translation. A ranking that translations do not change (`Moves`) is fixed by the
points that are as good as a given one. By `AxiomFewMore` there is one for every number of humans;
its distance is an additive function of the number, or of its logarithm, and it is bounded below
near 0, so it is linear (`linear_of_bounded`, `Moves.form`).
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Filter Topology

namespace Births

/-! ### Additive functions that are bounded below near zero -/

/-- **An additive function that is bounded below near zero is linear.**

* `f`, `ha`: the function; additive on positive numbers
* `δ`, `B`, `hδ`, `hB`: on the numbers between 0 and `δ` it is at least `−B`
* `N`, `hN`: a positive number

The result is `f N = f 1 * N`. -/
theorem linear_of_bounded {f : ℝ → ℝ} (ha : ∀ M N, 0 < M → 0 < N → f (M + N) = f M + f N)
    {δ B : ℝ} (hδ : 0 < δ) (hB : ∀ ω, 0 < ω → ω < δ → -B ≤ f ω) {N : ℝ} (hN : 0 < N) :
    f N = f 1 * N := by
  have hn : ∀ (n : ℕ) (x : ℝ), 0 < x → 1 ≤ n → f (n * x) = n * f x := fun n x hx hn => by
    induction n, hn using Nat.le_induction with
    | base => rw [Nat.cast_one, one_mul, one_mul]
    | succ n hn ih =>
      have h0 : (0 : ℝ) < n := by exact_mod_cast hn
      rw [Nat.cast_succ, add_mul, one_mul, ha _ _ (mul_pos h0 hx) hx, ih]
      ring
  obtain ⟨C, hC⟩ : ∃ C, C = |B| + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have hC1 : ∀ ω, 0 < ω → ω < δ → -C < f ω := fun ω h1 h2 => by
    linarith [hB ω h1 h2, le_abs_self B]
  have hpos : ∀ ω, 0 < ω → 0 < f ω + 2 * C / δ * ω := fun ω hω => by
    obtain ⟨j, hj⟩ := exists_nat_gt (2 * ω / δ)
    have hj0 : (0 : ℝ) < j := (by positivity : 0 < 2 * ω / δ).trans hj
    have hj1 : 1 ≤ j := by exact_mod_cast hj0
    obtain ⟨y, hy⟩ : ∃ y, y = ω / j := ⟨_, rfl⟩
    have hy0 : 0 < y := by rw [hy]; positivity
    have hy1 : y < δ / 2 := by
      rw [hy, div_lt_iff₀ hj0]
      have := (div_lt_iff₀ hδ).1 hj
      linarith
    have hjy : ω = j * y := by rw [hy]; field_simp
    have hi := Nat.le_ceil (δ / (2 * y))
    have hi' := Nat.ceil_lt_add_one (by positivity : 0 ≤ δ / (2 * y))
    generalize ⌈δ / (2 * y)⌉₊ = i at hi hi'
    have h2y : 0 < 2 * y := by linarith
    have hi0 : (0 : ℝ) < i := (by positivity : 0 < δ / (2 * y)).trans_le hi
    have hi1 : 1 ≤ i := by exact_mod_cast hi0
    have h1 : δ ≤ i * (2 * y) := (div_le_iff₀ h2y).1 hi
    have h2 : (i : ℝ) * (2 * y) < δ + 2 * y := by
      have := mul_lt_mul_of_pos_right hi' h2y
      rwa [add_mul, div_mul_cancel₀ _ h2y.ne', one_mul] at this
    have h3 := hC1 (i * y) (mul_pos hi0 hy0) (by linarith)
    rw [hn i y hy0 hi1] at h3
    have h4 : 0 < f y + 2 * C / δ * y := by
      have h5 : C ≤ 2 * C / δ * (i * y) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        nlinarith
      have h6 : 0 < i * (f y + 2 * C / δ * y) := by linarith
      exact pos_of_mul_pos_right h6 hi0.le
    rw [hjy, hn j y hy0 hj1]
    have := mul_pos hj0 h4
    linarith
  have h1 := linear_of_additive (u := fun ω => f ω + 2 * C / δ * ω) hpos
    (fun M N hM hN => by simp only [ha M N hM hN]; ring) hN
  simp only [mul_one] at h1
  linarith

/-! ### Rankings of the plane that translations do not change -/

/-- **A ranking of points of the plane that translations do not change**, on a set that is closed
under addition; for the same first coordinate more is better.

* `V`, `G`: the set of points and their value

The result is a proposition. -/
structure Moves (V : Set (ℝ × ℝ)) (G : ℝ × ℝ → ℝ) : Prop where
  /-- the set is closed under addition

  * `u`: a point of the set, to which any other one is added -/
  add : ∀ u ∈ V, ∀ v ∈ V, u + v ∈ V
  /-- every step can be taken from some point

  * `d`: the step -/
  reach : ∀ d : ℝ × ℝ, ∃ w ∈ V, w + d ∈ V
  /-- a common translation does not change a comparison

  * `u`: a point of the set; it is compared with any other one, before and after a translation by
    any point of the set -/
  sep : ∀ u ∈ V, ∀ v ∈ V, ∀ w ∈ V, (G (w + u) ≤ G (w + v) ↔ G u ≤ G v)
  /-- with the same first coordinate more is better

  * `N`: the first coordinate
  * `a`, `a'`: the two second coordinates -/
  inc : ∀ N a a' : ℝ, (N, a) ∈ V → (N, a') ∈ V → (G (N, a) ≤ G (N, a') ↔ a ≤ a')

/-- **A step that changes nothing**: whoever can take it stays as good as before.

* `V`, `G`: the set of points and their value
* `d`: the step

The result is a proposition. -/
def Still (V : Set (ℝ × ℝ)) (G : ℝ × ℝ → ℝ) (d : ℝ × ℝ) : Prop :=
  ∀ v ∈ V, v + d ∈ V → G (v + d) = G v

namespace Moves

variable {V : Set (ℝ × ℝ)} {G : ℝ × ℝ → ℝ}

/-- A step that changes nothing at one point changes nothing anywhere.

* `V`, `G`: the set of points and their value (implicit)
* `h`: translations do not change the ranking
* `d`, `v`, `hv`, `hd`, `e`: the step, and a point from which it leads to a point that is as good

The result is `Still V G d`. -/
theorem still (h : Moves V G) {d v : ℝ × ℝ} (hv : v ∈ V) (hd : v + d ∈ V)
    (e : G (v + d) = G v) : Still V G d := fun u hu hud => by
  have h1 : v + (u + d) = u + (v + d) := by abel
  refine le_antisymm ((h.sep _ hud _ hu _ hv).1 ?_) ((h.sep _ hu _ hud _ hv).1 ?_)
  · rw [h1, add_comm v u]
    exact (h.sep _ hd _ hv _ hu).2 e.le
  · rw [h1, add_comm v u]
    exact (h.sep _ hv _ hd _ hu).2 e.ge

/-- Two steps that change nothing, one after the other, change nothing.

* `V`, `G`, `h`, `d`: as in `still`
* `d'`: the second step (implicit)
* `h1`, `h2`: both steps change nothing

The result is `Still V G (d + d')`. -/
theorem still_add (h : Moves V G) {d d' : ℝ × ℝ} (h1 : Still V G d) (h2 : Still V G d') :
    Still V G (d + d') := fun v hv hvd => by
  obtain ⟨w, hw, hwd⟩ := h.reach d
  have p1 := h.add _ hv _ hw
  have p2 : v + w + d ∈ V := by rw [add_assoc]; exact h.add _ hv _ hwd
  have p3 : v + w + (d + d') ∈ V := by
    rw [show v + w + (d + d') = v + (d + d') + w by abel]
    exact h.add _ hvd _ hw
  have e := h2 _ p2 (by rw [add_assoc (v + w)]; exact p3)
  rw [add_assoc (v + w)] at e
  exact h.still p1 p3 (e.trans (h1 _ p1 p2)) v hv hvd

/-- For every first coordinate at most one step changes nothing.

* `V`, `G`: the set of points and their value (implicit)
* `h`: translations do not change the ranking
* `ω`, `a`, `a'`: two steps with the same first coordinate (implicit)
* `h1`, `h2`: both change nothing

The result is `a = a'`. -/
theorem still_unique (h : Moves V G) {ω a a' : ℝ} (h1 : Still V G (ω, a))
    (h2 : Still V G (ω, a')) : a = a' := by
  obtain ⟨w, hw, hwd⟩ := h.reach (ω, a)
  obtain ⟨w', hw', hwd'⟩ := h.reach (ω, a')
  have p := h.add _ hw _ hw'
  have p1 : w + w' + (ω, a) ∈ V := by
    rw [show w + w' + (ω, a) = w + (ω, a) + w' by abel]
    exact h.add _ hwd _ hw'
  have p2 : w + w' + (ω, a') ∈ V := by
    rw [add_assoc]
    exact h.add _ hw _ hwd'
  have e := (h1 _ p p1).trans (h2 _ p p2).symm
  have h3 := (h.inc _ _ _ p1 p2).1 e.le
  have h4 := (h.inc _ _ _ p2 p1).1 e.ge
  exact add_left_cancel (le_antisymm h3 h4)

/-- **Such a ranking is a ranking by a linear function**, if at some point small changes of the
first coordinate can be compensated by a bounded change of the second.

* `V`, `G`, `h`, `v`, `hv`: as in `still`
* `δ`, `B`, `hδ`, `hf`: each change `ω` of the first coordinate between 0 and `δ` is compensated by
  a change of the second that is at least `−B`

The result is a number `c`: the ranking is by the second coordinate less `c` times the first. -/
theorem form (h : Moves V G) {v : ℝ × ℝ} (hv : v ∈ V) {δ B : ℝ} (hδ : 0 < δ)
    (hf : ∀ ω, 0 < ω → ω < δ → ∃ a, -B ≤ a ∧ v + (ω, a) ∈ V ∧ G (v + (ω, a)) = G v) :
    ∃ c : ℝ, ∀ u ∈ V, ∀ w ∈ V, (G u ≤ G w ↔ u.2 - c * u.1 ≤ w.2 - c * w.1) := by
  have h1 : ∀ ω, 0 < ω → ω < δ → ∃ a, -B ≤ a ∧ Still V G (ω, a) := fun ω hω hωδ => by
    obtain ⟨a, ha, hva, e⟩ := hf ω hω hωδ
    exact ⟨a, ha, h.still hv hva e⟩
  have h2 : ∀ ω, 0 < ω → ∃ a, Still V G (ω, a) := fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_gt (ω / δ)
    have hn0 : (0 : ℝ) < n := (div_pos hω hδ).trans hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn0
    obtain ⟨a, _, ha⟩ := h1 (ω / n) (div_pos hω hn0)
      (by rw [div_lt_iff₀ hn0, mul_comm]; exact (div_lt_iff₀ hδ).1 hn)
    have h3 : ∀ k : ℕ, 1 ≤ k → Still V G (k * (ω / n), k * a) := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => rw [Nat.cast_one, one_mul, one_mul]; exact ha
      | succ k hk ih =>
        have := h.still_add ih ha
        rw [Prod.mk_add_mk] at this
        rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
        exact this
    have h4 := h3 n hn1
    rw [mul_div_cancel₀ _ hn0.ne'] at h4
    exact ⟨_, h4⟩
  choose! f hf using h2
  have h3 : ∀ N, 0 < N → f N = f 1 * N := fun N hN => by
    refine linear_of_bounded (B := B) (fun M N hM hN => ?_) hδ (fun ω hω hωδ => ?_) hN
    · have := h.still_add (hf M hM) (hf N hN)
      rw [Prod.mk_add_mk] at this
      exact h.still_unique (hf _ (add_pos hM hN)) this
    · obtain ⟨a, ha, h4⟩ := h1 ω hω hωδ
      rw [h.still_unique (hf ω hω) h4]
      exact ha
  have h4 : ∀ ω, Still V G (ω, f 1 * ω) := fun ω => by
    rcases lt_trichotomy ω 0 with h5 | rfl | h5
    · intro u hu hud
      have h6 := hf _ (neg_pos.2 h5)
      rw [h3 _ (neg_pos.2 h5)] at h6
      have h7 : u + (ω, f 1 * ω) + (-ω, f 1 * -ω) = u := by
        ext <;> simp
      have h8 := h6 _ hud (by rw [h7]; exact hu)
      rw [h7] at h8
      exact h8.symm
    · intro u _ _
      rw [mul_zero, Prod.mk_zero_zero, add_zero]
    · have := hf _ h5
      rwa [h3 _ h5] at this
  refine ⟨f 1, fun u hu w hw => ?_⟩
  obtain ⟨p, hp, hpd⟩ := h.reach (w.1 - u.1, f 1 * (w.1 - u.1))
  have p1 : p + u + (w.1 - u.1, f 1 * (w.1 - u.1)) ∈ V := by
    rw [show p + u + (w.1 - u.1, f 1 * (w.1 - u.1)) =
      p + (w.1 - u.1, f 1 * (w.1 - u.1)) + u by abel]
    exact h.add _ hpd _ hu
  have p2 := h.add _ hp _ hw
  have e1 : p + u + (w.1 - u.1, f 1 * (w.1 - u.1)) =
      (p.1 + w.1, p.2 + u.2 + f 1 * (w.1 - u.1)) := by
    ext
    · simp only [Prod.fst_add]
      ring
    · simp only [Prod.snd_add]
  have e2 : p + w = (p.1 + w.1, p.2 + w.2) := rfl
  rw [← h.sep _ hu _ hw _ hp, ← h4 _ _ (h.add _ hp _ hu) p1, e1, e2,
    h.inc _ _ _ (e1 ▸ p1) (e2 ▸ p2)]
  constructor <;> intro h5 <;> linarith

end Moves

/-! ### The axioms on several numbers -/

variable {Φ : Multiset (ℝ × ℝ) → ℝ} {ξ k θ : ℝ}

/-- **A few more humans can be compensated**: for some group of equals and some `δ > 0`, every
number of further humans below `δ` allows a common power with which the larger group is as good.

* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomFewMore (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∃ n x δ : ℝ, 0 < n ∧ 0 ≤ x ∧ 0 < δ ∧ ∀ ω, 0 < ω → ω < δ →
    ∃ x', 0 ≤ x' ∧ Φ {(n + ω, x')} = Φ {(n, x)}

/-- **A common shift does not matter**, also between groups of different numbers.

* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomShiftAll (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ) (m m' : Multiset (ℝ × ℝ)), 0 ≤ t → IsProfile m → IsProfile m' →
    (Φ (raise t m) ≤ Φ (raise t m') ↔ Φ m ≤ Φ m')

/-- **Copies do not matter**: if every number of humans is multiplied by the same factor in both
groups, the comparison stays.

* `Φ`: the value of a group, read as a ranking

The result is a proposition. -/
def AxiomCopies (Φ : Multiset (ℝ × ℝ) → ℝ) : Prop :=
  ∀ (t : ℝ) (m m' : Multiset (ℝ × ℝ)), 0 < t → IsProfile m → IsProfile m' →
    (Φ (scaled t m) ≤ Φ (scaled t m') ↔ Φ m ≤ Φ m')

/-- The powerlessness of a group is its number times the powerlessness at the mean power.

* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `m`, `hm`: the group

The result is an equation. -/
theorem size_mul_lowOf (hξ : 0 < ξ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) :
    size m * lowOf ξ (meanOf ξ m) = aggLow ξ m := by
  rw [← dividedBy_size hξ.ne' hm.ne_zero hm.allPos, dividedBy,
    lowOf_levelL hξ.ne' (div_pos (aggLow_pos' hm) hm.size_pos), mul_div_cancel₀ _ hm.size_pos.ne']

/-! ### The family with a level -/

/-- **The family with a level.** Existence independence leaves one real number `k`.

* `Φ`: the value of a group, read as a ranking

The result is an equivalence: the four axioms hold exactly for the rankings of this form. -/
theorem level_family (Φ : Multiset (ℝ × ℝ) → ℝ) :
    (RankEqual Φ ∧ AxiomNoCompRank Φ ∧ AxiomSeparable Φ ∧ AxiomFewMore Φ) ↔ ∃ ξ k, 0 < ξ ∧
      ∀ m m', IsProfile m → IsProfile m' → (Φ m ≤ Φ m' ↔ loss ξ k m' ≤ loss ξ k m) := by
  constructor
  · rintro ⟨h, h', hs, n, x, δ, hn, hx, hδ, hf⟩
    obtain ⟨h1, ξ, hξ, h2⟩ := h.exists_mean h'
    obtain ⟨V, hV⟩ : ∃ V : Set (ℝ × ℝ), V = {p | -p.1 ≤ p.2 ∧ p.2 < 0} := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun p => Φ {(p.1, levelL ξ (-p.2 / p.1))} := ⟨_, rfl⟩
    have hmV : ∀ m, IsProfile m → (size m, -aggLow ξ m) ∈ V := fun m hm => by
      rw [hV]
      exact ⟨neg_le_neg (hm.others.aggLow_mem hξ).2, neg_neg_of_pos (aggLow_pos' hm)⟩
    have hmG : ∀ m, IsProfile m → G (size m, -aggLow ξ m) = Φ m := fun m hm => by
      rw [hG, h2 m hm, ← dividedBy_size hξ.ne' hm.ne_zero hm.allPos, dividedBy]
      simp only [neg_neg]
    have hrep : ∀ p ∈ V, ∃ y, 0 ≤ y ∧ 0 < p.1 ∧ p = (p.1, -(p.1 * lowOf ξ y)) := fun p hp => by
      rw [hV] at hp
      obtain ⟨hp1, hp2⟩ := hp
      have hp0 : 0 < p.1 := by linarith
      have h3 : 0 < -p.2 / p.1 := div_pos (neg_pos.2 hp2) hp0
      have h4 : lowOf ξ (levelL ξ (-p.2 / p.1)) = -p.2 / p.1 := lowOf_levelL hξ.ne' h3
      refine ⟨levelL ξ (-p.2 / p.1), ?_, hp0, ?_⟩
      · rw [← lowOf_le_iff hξ, h4, lowOf_zero, div_le_one hp0]
        linarith
      · rw [h4, mul_div_cancel₀ _ hp0.ne', neg_neg]
    have hone : ∀ N y, 0 < N → 0 ≤ y → G (N, -(N * lowOf ξ y)) = Φ {(N, y)} := fun N y hN hy => by
      have := hmG _ (isProfile_one hN hy)
      rwa [size_one, aggLow_one'] at this
    have hM : Moves V G := by
      refine ⟨fun u hu v hv => ?_, fun d => ?_, fun u hu v hv w hw => ?_, fun N a a' ha ha' => ?_⟩
      · rw [hV] at *
        exact ⟨by rw [Prod.fst_add, Prod.snd_add]; linarith [hu.1, hv.1],
          by rw [Prod.snd_add]; linarith [hu.2, hv.2]⟩
      · refine ⟨(2 * (|d.1| + |d.2| + 1), -(|d.1| + |d.2| + 1)), ?_, ?_⟩ <;> rw [hV] <;>
          simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] <;>
          constructor <;> linarith [neg_abs_le d.1, le_abs_self d.2, neg_abs_le d.2, abs_nonneg d.1,
            abs_nonneg d.2]
      · obtain ⟨x, hx, hN, eu⟩ := hrep u hu
        obtain ⟨x', hx', hN', ev⟩ := hrep v hv
        obtain ⟨y, hy, hω, ew⟩ := hrep w hw
        have p1 := isProfile_one hN hx
        have p2 := isProfile_one hN' hx'
        have key : ∀ N x, 0 < N → 0 ≤ x → G ((w.1, -(w.1 * lowOf ξ y)) + (N, -(N * lowOf ξ x))) =
            Φ ((w.1, y) ::ₘ {(N, x)}) := fun N x hN hx => by
          rw [← hmG _ ((isProfile_one hN hx).others.cons hω hy), size_cons, size_one, aggLow_cons',
            aggLow_one', Prod.mk_add_mk, neg_add]
        rw [eu, ev, ew, key _ _ hN hx, key _ _ hN' hx', hone _ _ hN hx, hone _ _ hN' hx']
        exact hs (w.1, y) _ _ hω hy p1 p2
      · obtain ⟨x, hx, hN, e1⟩ := hrep _ ha
        obtain ⟨x', hx', _, e2⟩ := hrep _ ha'
        simp only [Prod.mk.injEq, true_and] at e1 e2 hN
        rw [e1, e2, hone _ _ hN hx, hone _ _ hN hx', h1.le_iff hN hx hx', neg_le_neg_iff,
          mul_le_mul_iff_right₀ hN, lowOf_le_iff hξ]
    obtain ⟨c, hc⟩ := hM.form (v := (n, -(n * lowOf ξ x))) (B := n + δ)
      (by have := hmV _ (isProfile_one hn hx); rwa [size_one, aggLow_one'] at this) hδ
      (fun ω hω hωδ => by
        obtain ⟨x', hx', e⟩ := hf ω hω hωδ
        have p := isProfile_one (add_pos hn hω) hx'
        have e1 : ((n, -(n * lowOf ξ x)) + (ω, n * lowOf ξ x - (n + ω) * lowOf ξ x') : ℝ × ℝ) =
            (n + ω, -((n + ω) * lowOf ξ x')) := by
          rw [Prod.mk_add_mk]
          congr 1
          ring
        refine ⟨n * lowOf ξ x - (n + ω) * lowOf ξ x', ?_, ?_, ?_⟩
        · have h3 := mul_le_mul_of_nonneg_left (lowOf_le_one hξ hx') (add_pos hn hω).le
          have h4 := mul_pos hn (lowOf_pos ξ x)
          linarith
        · rw [e1]
          have := hmV _ p
          rwa [size_one, aggLow_one'] at this
        · rw [e1, hone _ _ (add_pos hn hω) hx', hone _ _ hn hx, e])
    refine ⟨ξ, -c, hξ, fun m m' hm hm' => ?_⟩
    rw [← hmG m hm, ← hmG m' hm', hc _ (hmV m hm) _ (hmV m' hm'), loss_eq, loss_eq]
    simp only
    constructor <;> intro h5 <;> linarith
  · rintro ⟨ξ, k, hξ, h⟩
    have hlt : ∀ m m', IsProfile m → IsProfile m' → (Φ m < Φ m' ↔ loss ξ k m' < loss ξ k m) :=
      fun m m' hm hm' => by rw [← not_le, h m' m hm' hm, not_le]
    refine ⟨(rankEqual_iff Φ).2 ⟨fun N x y hN hx hxy => ?_, ξ, fun m hm => ?_⟩, ?_,
      fun q m m' hq hq' hm hm' => ?_, ?_⟩
    · rw [hlt _ _ (isProfile_one hN hx) (isProfile_one hN (hx.trans hxy.le)), loss_one, loss_one]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right ((lowOf_lt_iff hξ).2 hxy) _) hN
    · have hN := hm.size_pos
      have p := isProfile_one hN (meanOf_nonneg ξ hm)
      have e : loss ξ k {(size m, meanOf ξ m)} = loss ξ k m := by
        rw [loss_one, loss_eq, mul_sub, size_mul_lowOf hξ hm, mul_comm k]
      exact le_antisymm ((h _ _ hm p).2 e.le) ((h _ _ p hm).2 e.ge)
    · have p0 : IsProfile {((1 : ℝ), (0 : ℝ))} := isProfile_one one_pos le_rfl
      have p1 := isProfile_one (N := 1 + 1) (by norm_num) (one_div_pos.2 hξ).le
      refine ⟨1, 1 / ξ, {(1, 0)}, one_pos, (one_div_pos.2 hξ).le, p0, fun x hx => ?_⟩
      rw [size_one, h _ _ (p0.others.cons one_pos hx) p1, loss_one, loss_cons, loss_one, lowOf_zero]
      have e5 : lowOf ξ (1 / ξ) = 1 / 2 := by
        rw [lowOf, mul_one_div_cancel hξ.ne', Real.rpow_neg_one, one_div]
      rw [e5]
      linarith [lowOf_pos ξ x]
    · obtain ⟨ω, x⟩ := q
      rw [h _ _ (hm.others.cons hq hq') (hm'.others.cons hq hq'), h _ _ hm hm', loss_cons,
        loss_cons, add_le_add_iff_left]
    · have hk : 0 < 2 * (|k| + 1) := by positivity
      refine ⟨1, 1 / ξ, 1 / (2 * (|k| + 1)), one_pos, (one_div_pos.2 hξ).le, one_div_pos.2 hk,
        fun ω hω hωδ => ?_⟩
      have h3 := (lt_div_iff₀ hk).1 hωδ
      have h4 : |k| * ω < 1 / 2 := by linarith
      have h5 := mul_le_mul_of_nonneg_right (neg_abs_le k) hω.le
      have h6 := mul_le_mul_of_nonneg_right (le_abs_self k) hω.le
      have h7 : 0 < 1 + ω := by linarith
      have h8 : 0 < (1 / 2 + k * ω) / (1 + ω) := div_pos (by linarith) h7
      have h9 : lowOf ξ (levelL ξ ((1 / 2 + k * ω) / (1 + ω))) = (1 / 2 + k * ω) / (1 + ω) :=
        lowOf_levelL hξ.ne' h8
      have h10 : 0 ≤ levelL ξ ((1 / 2 + k * ω) / (1 + ω)) := by
        rw [← lowOf_le_iff hξ, h9, lowOf_zero, div_le_one h7]
        linarith
      have e5 : lowOf ξ (1 / ξ) = 1 / 2 := by
        rw [lowOf, mul_one_div_cancel hξ.ne', Real.rpow_neg_one, one_div]
      have p := isProfile_one h7 h10
      have p1 := isProfile_one one_pos (one_div_pos.2 hξ).le
      have e : loss ξ k {(1 + ω, levelL ξ ((1 / 2 + k * ω) / (1 + ω)))} =
          loss ξ k {(1, 1 / ξ)} := by
        rw [loss_one, loss_one, h9, e5, mul_sub, mul_div_cancel₀ _ h7.ne']
        ring
      exact ⟨_, h10, le_antisymm ((h _ _ p p1).2 e.ge) ((h _ _ p1 p).2 e.le)⟩

/-- **Exactly one of two conclusions.** With existence independence the repugnant conclusion above
`b` arises exactly if the strong sadistic conclusion for `b` does not.

* `Φ`: the value of a group, read as a ranking (implicit)
* `h`: `Φ` meets the axioms on groups of the same number
* `h'`: no gain of one player compensates everything
* `hs`: existence independence
* `hf`: a few more humans can be compensated
* `b`, `hb`: the level just above which a power is called small; its sign is given where it matters

The result is an equivalence. -/
theorem one_conclusion (h : RankEqual Φ) (h' : AxiomNoCompRank Φ) (hs : AxiomSeparable Φ)
    (hf : AxiomFewMore Φ) {b : ℝ} (hb : 0 ≤ b) :
    (¬ AxiomNoRepugnant b fun _ => Φ) ↔ AxiomNoStrongSadistic b Φ := by
  obtain ⟨ξ, k, hξ, h1⟩ := (level_family Φ).1 ⟨h, h', hs, hf⟩
  have h2 : RanksBy ξ k fun _ => Φ := fun N m m' hm hm' => h1 m m' hm.profile hm'.profile
  obtain ⟨h3, _, h4, _⟩ := h2.demands hξ hb
  rw [h4, ← not_lt, ← h3, not_iff_not]
  refine ⟨fun h5 => h3.2 (not_le.1 fun hk => h5 fun n x x' hn hx hx' => ?_), fun h5 => h5.alone⟩
  obtain ⟨K, hK, h6⟩ := exists_many hξ hk hx' n x 0
  refine ⟨K, K, hK, le_rfl, (h2.lt (isProfile_one hn hx)
    (isProfile_one (hn.trans_le hK) (hb.trans hx'.le))).2 ?_⟩
  rw [loss_one, loss_one]
  linarith

/-! ### The family with a power of the number -/

/-- The powerlessness of a power that is lowered by a multiple of the logarithm of the number.

* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `θ`: the power of the number in the divisor
* `x`: the power
* `N`, `hN`: the number of humans; positive

The result is an equation: the powerlessness of the whole divided by `N^θ`. -/
theorem lowOf_scale (hξ : ξ ≠ 0) (θ x : ℝ) {N : ℝ} (hN : 0 < N) :
    lowOf ξ (x - (1 - θ) / ξ * Real.logb 2 N) = N * lowOf ξ x / N ^ θ := by
  have h1 : (2 : ℝ) ^ Real.logb 2 N = N := Real.rpow_logb two_pos (by norm_num) hN
  have h2 : lowOf ξ (-((1 - θ) / ξ * Real.logb 2 N)) = N ^ (1 - θ) := by
    rw [lowOf, show -(ξ * -((1 - θ) / ξ * Real.logb 2 N)) = Real.logb 2 N * (1 - θ) by
      field_simp, Real.rpow_mul two_pos.le, h1]
  rw [sub_eq_add_neg, lowOf_add, h2, Real.rpow_sub hN, Real.rpow_one]
  ring

/-- A ranking by the mean power less a multiple of the logarithm of the number, written with sums.

* `Φ`: the value of a group, read as a ranking (implicit)
* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `θ`: the power of the number in the divisor (implicit)
* `h`: the ranking by the mean power less `(1 − θ)/ξ` times the logarithm of the number

The result is `RanksPower ξ θ Φ`. -/
theorem RanksPower.of_mean (hξ : 0 < ξ) (h : ∀ m m', IsProfile m → IsProfile m' →
    (Φ m ≤ Φ m' ↔ meanOf ξ m - (1 - θ) / ξ * Real.logb 2 (size m) ≤
      meanOf ξ m' - (1 - θ) / ξ * Real.logb 2 (size m'))) : RanksPower ξ θ Φ :=
  fun m m' hm hm' => by
    have hN := hm.size_pos
    have hN' := hm'.size_pos
    rw [h m m' hm hm', ← lowOf_le_iff hξ, lowOf_scale hξ.ne' _ _ hN, lowOf_scale hξ.ne' _ _ hN',
      size_mul_lowOf hξ hm, size_mul_lowOf hξ hm',
      div_le_div_iff₀ (Real.rpow_pos_of_pos hN' _) (Real.rpow_pos_of_pos hN _)]

/-- A common shift of one player.

* `t`: the shift, or the factor
* `N`, `x`: the number and the power of the player

The result is an equation. -/
theorem raise_one (t N x : ℝ) : raise t {(N, x)} = {(N, x + t)} := by
  rw [raise, Multiset.map_singleton]

/-- A multiple of one player.

* `t`: the shift, or the factor
* `N`, `x`: the number and the power of the player

The result is an equation. -/
theorem scaled_one' (t N x : ℝ) : scaled t {(N, x)} = {(t * N, x)} := by
  rw [scaled, Multiset.map_singleton]

/-- A multiple of a group is a group.

* `m`: the group (implicit)
* `h`: it is a group
* `t`, `ht`: the factor, which is positive (`t` implicit)

The result is `IsProfile (scaled t m)`. -/
theorem _root_.SafeAgents.WholeAgg.IsProfile.scaled {m : Multiset (ℝ × ℝ)} (h : IsProfile m)
    {t : ℝ} (ht : 0 < t) : IsProfile (scaled t m) where
  ne_zero := scaled_ne_zero t h.ne_zero
  weight_pos q hq := by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    exact mul_pos ht (h.weight_pos p hp)
  power_nonneg q hq := by
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hq
    exact h.power_nonneg p hp

/-- A group in which everybody gains is a group.

* `m`: the group (implicit)
* `h`: it is a group
* `t`, `ht`: the shift, which is not negative (`t` implicit)

The result is `IsProfile (raise t m)`. -/
theorem _root_.SafeAgents.WholeAgg.IsProfile.raise {m : Multiset (ℝ × ℝ)} (h : IsProfile m)
    {t : ℝ} (ht : 0 ≤ t) : IsProfile (raise t m) :=
  isProfile_raise h.ne_zero h.weight_pos fun q hq => add_nonneg (h.power_nonneg q hq) ht

/-- No gain of one player compensates everything, if groups of the same number are ranked by the sum
of the powerlessness for some positive `ξ`.

* `Φ`: the value of a group, read as a ranking (implicit)
* `ξ`, `hξ`: the exponent for the players; it is positive where this is needed
* `h`: of two groups of the same number the one with less powerlessness in sum is at least as good

The result is `AxiomNoCompRank Φ`. -/
theorem noCompRank_of (hξ : 0 < ξ) (h : ∀ m m', IsProfile m → IsProfile m' → size m = size m' →
    aggLow ξ m' ≤ aggLow ξ m → Φ m ≤ Φ m') : AxiomNoCompRank Φ := by
  have p0 : IsProfile {((1 : ℝ), (0 : ℝ))} := isProfile_one one_pos le_rfl
  have p1 := isProfile_one (N := 1 + 1) (by norm_num) (one_div_pos.2 hξ).le
  refine ⟨1, 1 / ξ, {(1, 0)}, one_pos, (one_div_pos.2 hξ).le, p0, fun x hx => ?_⟩
  have e5 : lowOf ξ (1 / ξ) = 1 / 2 := by
    rw [lowOf, mul_one_div_cancel hξ.ne', Real.rpow_neg_one, one_div]
  rw [size_one]
  refine h _ _ (p0.others.cons one_pos hx) p1 (by rw [size_cons, size_one, size_one]) ?_
  rw [aggLow_cons', aggLow_one', aggLow_one', lowOf_zero, e5]
  linarith [lowOf_pos ξ x]

/-- **Copies do not matter for a level**, although the axiom is not on its list.

* `Φ`: the value of a group, read as a ranking (implicit)
* `ξ`, `k`: the exponent for the players and the level term (implicit)
* `h`: `Φ` ranks by the sum of `ω (2^(−(ξ x)) − k)`, where less ranks higher

The result is `AxiomCopies Φ`. -/
theorem copies_of_level (h : ∀ m m', IsProfile m → IsProfile m' →
    (Φ m ≤ Φ m' ↔ loss ξ k m' ≤ loss ξ k m)) : AxiomCopies Φ := fun t m m' ht hm hm' => by
  have e : ∀ m, loss ξ k (scaled t m) = t * loss ξ k m := fun m => by
    rw [loss_eq, loss_eq, aggLow_scaled, size_scaled]
    ring
  rw [h _ _ (hm.scaled ht) (hm'.scaled ht), h _ _ hm hm', e, e]
  exact mul_le_mul_iff_right₀ ht

/-- **The family with a power of the number.** Common shifts and copies leave one real number `θ`.

* `Φ`: the value of a group, read as a ranking

The result is an equivalence: the five axioms hold exactly for the rankings of this form. -/
theorem power_family (Φ : Multiset (ℝ × ℝ) → ℝ) :
    (RankEqual Φ ∧ AxiomNoCompRank Φ ∧ AxiomShiftAll Φ ∧ AxiomCopies Φ ∧ AxiomFewMore Φ) ↔
      ∃ ξ θ, 0 < ξ ∧ RanksPower ξ θ Φ := by
  constructor
  · rintro ⟨h, h', hs, hc, n, x, δ, hn, hx, hδ, hf⟩
    obtain ⟨h1, ξ, hξ, h2⟩ := h.exists_mean h'
    obtain ⟨V, hV⟩ : ∃ V : Set (ℝ × ℝ), V = {p | 0 ≤ p.2} := ⟨_, rfl⟩
    obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun p => Φ {((2 : ℝ) ^ p.1, p.2)} := ⟨_, rfl⟩
    have h20 : ∀ s : ℝ, 0 < (2 : ℝ) ^ s := fun s => Real.rpow_pos_of_pos two_pos s
    have hlog : ∀ {N : ℝ}, 0 < N → (2 : ℝ) ^ Real.logb 2 N = N := fun hN =>
      Real.rpow_logb two_pos (by norm_num) hN
    have hM : Moves V G := by
      refine ⟨fun u hu v hv => ?_, fun d => ?_, fun u hu v hv w hw => ?_, fun N a a' ha ha' => ?_⟩
      · rw [hV] at *
        exact add_nonneg (a := u.2) (b := v.2) hu hv
      · refine ⟨(0, |d.2|), ?_, ?_⟩ <;> rw [hV]
        · exact abs_nonneg d.2
        · show 0 ≤ |d.2| + d.2
          linarith [neg_abs_le d.2]
      · rw [hV] at hu hv hw
        have p1 := isProfile_one (h20 u.1) hu
        have p2 := isProfile_one (h20 v.1) hv
        have key : ∀ u : ℝ × ℝ, G (w + u) = Φ (raise w.2 (scaled (2 ^ w.1) {(2 ^ u.1, u.2)})) :=
          fun u => by
            rw [hG, scaled_one', raise_one, ← Real.rpow_add two_pos, add_comm u.2]
            rfl
        rw [key, key, hs _ _ _ hw (p1.scaled (h20 _)) (p2.scaled (h20 _)), hc _ _ _ (h20 _) p1 p2,
          hG]
      · rw [hV] at ha ha'
        rw [hG]
        exact h1.le_iff (h20 N) ha ha'
    have hδ' : 0 < Real.logb 2 (1 + δ / n) := Real.logb_pos (by norm_num) (by
      linarith [div_pos hδ hn])
    obtain ⟨c, hc'⟩ := hM.form (v := (Real.logb 2 n, x)) (B := x) (by rw [hV]; exact hx) hδ'
      (fun s hs0 hs1 => by
        have h3 : 1 < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs0
        have h4 : (2 : ℝ) ^ s < 1 + δ / n := by
          have := Real.rpow_lt_rpow_of_exponent_lt (x := 2) (by norm_num) hs1
          rwa [hlog (by linarith [div_pos hδ hn])] at this
        obtain ⟨x', hx', e⟩ := hf (n * (2 ^ s - 1)) (mul_pos hn (by linarith)) (by
          have := mul_lt_mul_of_pos_left h4 hn
          rw [mul_add, mul_div_cancel₀ _ hn.ne'] at this
          linarith)
        refine ⟨x' - x, by linarith, ?_, ?_⟩
        · rw [hV]
          show 0 ≤ x + (x' - x)
          linarith
        · rw [hG]
          simp only [Prod.mk_add_mk]
          rw [add_sub_cancel, Real.rpow_add two_pos, hlog hn, ← e]
          congr 4
          ring)
    refine ⟨ξ, 1 - c * ξ, hξ, RanksPower.of_mean hξ fun m m' hm hm' => ?_⟩
    have hmG : ∀ m, IsProfile m → G (Real.logb 2 (size m), meanOf ξ m) = Φ m := fun m hm => by
      rw [hG]
      simp only
      rw [hlog hm.size_pos, ← h2 m hm]
    rw [← hmG m hm, ← hmG m' hm', hc' _ (by rw [hV]; exact meanOf_nonneg ξ hm) _
      (by rw [hV]; exact meanOf_nonneg ξ hm'), show (1 - (1 - c * ξ)) / ξ = c by field_simp; ring]
  · rintro ⟨ξ, θ, hξ, h⟩
    refine ⟨h.rankEqual hξ, noCompRank_of hξ fun m m' hm hm' e e' => (h _ _ hm hm').2 ?_,
      fun t m m' ht hm hm' => ?_, fun t m m' ht hm hm' => ?_, ?_⟩
    · rw [e]
      exact mul_le_mul_of_nonneg_right e' (Real.rpow_nonneg hm'.size_pos.le _)
    · rw [h _ _ (hm.raise ht) (hm'.raise ht), h _ _ hm hm', aggLow_raise, aggLow_raise, size_raise,
        size_raise, mul_assoc, mul_assoc, mul_le_mul_iff_right₀ (lowOf_pos ξ t)]
    · have ht' : 0 < t * t ^ θ := mul_pos ht (Real.rpow_pos_of_pos ht _)
      rw [h _ _ (hm.scaled ht) (hm'.scaled ht), h _ _ hm hm', aggLow_scaled, aggLow_scaled,
        size_scaled, size_scaled, Real.mul_rpow ht.le hm.size_pos.le,
        Real.mul_rpow ht.le hm'.size_pos.le,
        show t * aggLow ξ m' * (t ^ θ * size m ^ θ) =
          t * t ^ θ * (aggLow ξ m' * size m ^ θ) by ring,
        show t * aggLow ξ m * (t ^ θ * size m' ^ θ) =
          t * t ^ θ * (aggLow ξ m * size m' ^ θ) by ring,
        mul_le_mul_iff_right₀ ht']
    · -- near one half every small change of the number can be compensated
      have h3 : Tendsto (fun ω : ℝ => 1 / 2 * (1 + ω) ^ (θ - 1)) (𝓝 0)
          (𝓝 (1 / 2 * (1 + 0) ^ (θ - 1))) :=
        ((tendsto_const_nhds.add tendsto_id).rpow_const (Or.inl (by norm_num))).const_mul _
      rw [add_zero, Real.one_rpow, mul_one] at h3
      obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1
        (h3.eventually_lt_const (by norm_num : (1 / 2 : ℝ) < 1))
      refine ⟨1, 1 / ξ, δ, one_pos, (one_div_pos.2 hξ).le, hδ, fun ω hω hωδ => ?_⟩
      have h5 : 1 / 2 * (1 + ω) ^ (θ - 1) < 1 :=
        h4 (by rw [Real.dist_eq, sub_zero, abs_of_pos hω]; exact hωδ)
      have h7 : 0 < 1 + ω := by linarith
      have h8 : 0 < 1 / 2 * (1 + ω) ^ (θ - 1) := by positivity
      have h9 := lowOf_levelL hξ.ne' h8
      have h10 : 0 ≤ levelL ξ (1 / 2 * (1 + ω) ^ (θ - 1)) := by
        rw [← lowOf_le_iff hξ, h9, lowOf_zero]
        exact h5.le
      have e5 : lowOf ξ (1 / ξ) = 1 / 2 := by
        rw [lowOf, mul_one_div_cancel hξ.ne', Real.rpow_neg_one, one_div]
      have p := isProfile_one h7 h10
      have p1 := isProfile_one one_pos (one_div_pos.2 hξ).le
      have e : aggLow ξ {(1 + ω, levelL ξ (1 / 2 * (1 + ω) ^ (θ - 1)))} *
            size {((1 : ℝ), 1 / ξ)} ^ θ =
          aggLow ξ {(1, 1 / ξ)} * size {(1 + ω, levelL ξ (1 / 2 * (1 + ω) ^ (θ - 1)))} ^ θ := by
        rw [aggLow_one', aggLow_one', size_one, size_one, h9, e5, Real.one_rpow,
          Real.rpow_sub h7, Real.rpow_one]
        field_simp
      exact ⟨_, h10, le_antisymm ((h _ _ p p1).2 e.ge) ((h _ _ p1 p).2 e.le)⟩

/-- **How a birth changes the value**, to first order in the number `ω` of those who are born:
nothing if `2^(−(ξ x))` is `θ` times the powerlessness at the mean power of the group.

* `ξ`, `hξ`, `m`, `hm`: as in `size_mul_lowOf`
* `θ`: the power of the number in the divisor
* `x`: the power of those who are born

The result is a derivative at `ω = 0`. -/
theorem birth_rate (hξ : 0 < ξ) (θ : ℝ) {m : Multiset (ℝ × ℝ)} (hm : IsProfile m) (x : ℝ) :
    HasDerivAt (fun ω : ℝ => aggLow ξ ((ω, x) ::ₘ m) / size ((ω, x) ::ₘ m) ^ θ)
      ((lowOf ξ x - θ * lowOf ξ (meanOf ξ m)) / size m ^ θ) 0 := by
  have hN := hm.size_pos
  have h1 : HasDerivAt (fun ω : ℝ => ω * lowOf ξ x + aggLow ξ m) (1 * lowOf ξ x) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const _).add_const _
  have h2 : HasDerivAt (fun ω : ℝ => (ω + size m) ^ θ) (1 * θ * (0 + size m) ^ (θ - 1)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).add_const _).rpow_const (Or.inl (by simp [hN.ne']))
  have h3 := h1.div h2 (by rw [zero_add]; exact (Real.rpow_pos_of_pos hN _).ne')
  have h4 := Real.rpow_pos_of_pos hN θ
  convert h3 using 1
  · funext ω
    rw [aggLow_cons', size_cons]
    rfl
  · rw [← size_mul_lowOf hξ hm, zero_add, Real.rpow_sub hN, Real.rpow_one]
    field_simp
    ring

/-! ### What the two families share -/

/-- **Only the total meets both demands.**

* `Φ`: the value of a group, read as a ranking

The result is an equivalence: the axioms of both lists, without the one on copies, which then holds
too, leave exactly the total. -/
theorem both_families (Φ : Multiset (ℝ × ℝ) → ℝ) :
    (RankEqual Φ ∧ AxiomNoCompRank Φ ∧ AxiomSeparable Φ ∧ AxiomShiftAll Φ ∧ AxiomFewMore Φ) ↔
      ∃ ξ, 0 < ξ ∧ ∀ m m', IsProfile m → IsProfile m' →
        (Φ m ≤ Φ m' ↔ aggLow ξ m' ≤ aggLow ξ m) := by
  constructor
  · rintro ⟨h, h', hs, ht, hf⟩
    obtain ⟨ξ, k, hξ, h1⟩ := (level_family Φ).1 ⟨h, h', hs, hf⟩
    obtain ⟨n, x, δ, hn, hx, hδ, hf⟩ := hf
    obtain ⟨x', hx', e⟩ := hf (δ / 2) (by linarith) (by linarith)
    have hn' : 0 < n + δ / 2 := by linarith
    have p := isProfile_one hn' hx'
    have p1 := isProfile_one hn hx
    -- two groups of different sizes that are equally good, before and after a shift
    have e1 : loss ξ k {(n + δ / 2, x')} = loss ξ k {(n, x)} :=
      le_antisymm ((h1 _ _ p1 p).1 e.ge) ((h1 _ _ p p1).1 e.le)
    have e2 : loss ξ k (raise 1 {(n + δ / 2, x')}) = loss ξ k (raise 1 {(n, x)}) :=
      le_antisymm ((h1 _ _ (p1.raise one_pos.le) (p.raise one_pos.le)).1
        ((ht 1 _ _ one_pos.le p1 p).2 e.ge))
        ((h1 _ _ (p.raise one_pos.le) (p1.raise one_pos.le)).1 ((ht 1 _ _ one_pos.le p p1).2 e.le))
    rw [loss_one, loss_one] at e1
    rw [raise_one, raise_one, loss_one, loss_one, lowOf_add, lowOf_add] at e2
    have h3 : lowOf ξ 1 < 1 := by
      have := (lowOf_lt_iff hξ).2 (one_pos (α := ℝ))
      rwa [lowOf_zero] at this
    have hk : k = 0 := by
      have h4 : k * (δ / 2) * (1 - lowOf ξ 1) = 0 := by linear_combination lowOf ξ 1 * e1 - e2
      rcases mul_eq_zero.1 h4 with h5 | h5
      · rcases mul_eq_zero.1 h5 with h6 | h6
        · exact h6
        · linarith
      · linarith
    refine ⟨ξ, hξ, fun m m' hm hm' => ?_⟩
    rw [h1 m m' hm hm', hk, loss_eq, loss_eq, zero_mul, zero_mul, sub_zero, sub_zero]
  · rintro ⟨ξ, hξ, h⟩
    have h0 : ∀ m m', IsProfile m → IsProfile m' →
        (Φ m ≤ Φ m' ↔ loss ξ 0 m' ≤ loss ξ 0 m) := fun m m' hm hm' => by
      rw [h m m' hm hm', loss_eq, loss_eq, zero_mul, zero_mul, sub_zero, sub_zero]
    obtain ⟨h1, h2, h3, h4⟩ := (level_family Φ).2 ⟨ξ, 0, hξ, h0⟩
    refine ⟨h1, h2, h3, fun t m m' ht hm hm' => ?_, h4⟩
    rw [h _ _ (hm.raise ht) (hm'.raise ht), h _ _ hm hm', aggLow_raise, aggLow_raise,
      mul_le_mul_iff_right₀ (lowOf_pos ξ t)]

end Births

end SafeAgents
