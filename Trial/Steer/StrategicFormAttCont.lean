import Trial.Steer.StrategicFormAtt

/-!
# Continuity is not needed for the attainment form (plan task 4.5, part (A))

`attForm_iff` (`StrategicFormAtt.lean`) requires continuity, as the steerability note does in (sI2).
This file derives it from strict monotonicity, (sI1), (sI3), (sI4) and (sI7)
(`attAxioms_iff_mono`).  So continuity follows from the other axioms in all characterisations of
this strand: F on all reals (`SafeAgents/Steer/StrategicFleetShift.lean`), F⁰ and the prevention
form (`Trial/Steer/StrategicFleetZeroCont.lean`), and the attainment form.

Away from capabilities 0 a common factor moves the functional by a known amount, which gives the
continuity.  The point is a jump when a capability leaves 0 (`AttAxiomsMono.no_jump`).  Suppose that
`S [1, δ] ≥ −S [a]` for one `a < 1` and all `δ > 0`, and let `S [b] < −S [1, 1]`.  Comparing
`[s a, δ, t b]` with single goals in two ways gives `S [s, t b] < S [t, s a]`, and by iteration
`S [s, t b^k] ≤ S [t, s a^k]` for all `k`.  With `s = 1` and `t = b` the left side is above
`S [1] = 0` and the right side is at most `S [b, b] < 0` for large `k`.

Status [proved in Lean, standard axioms only].
-/

namespace SafeAgents

namespace Steerability

open Set

variable {S : List ℝ → ℝ}

/-- **The axioms of `AttAxioms` without continuity.**

* `S`: the steerability as a function of the list of capabilities, one for each goal

The result is the conjunction of the fields, those of `AttAxioms` other than `sI2_cont`. -/
structure AttAxiomsMono (S : List ℝ → ℝ) : Prop where
  /-- Neutrality: the order of the list does not matter. -/
  sI1 : ∀ l l' : List ℝ, AttCaps l → l.Perm l' → S l = S l'
  /-- Monotonicity, first part: strictly increasing in each capability. -/
  sI2_mono : ∀ (l₁ l₂ : List ℝ) (x y : ℝ), x < y → AttCaps (l₁ ++ x :: l₂) →
    AttCaps (l₁ ++ y :: l₂) → S (l₁ ++ x :: l₂) < S (l₁ ++ y :: l₂)
  /-- Independence: whether one profile is worse than another of the same size, if both have the
  same capability at one place, does not depend on that capability. -/
  sI3 : ∀ (l₁ l₂ m₁ m₂ : List ℝ) (z z' : ℝ), l₁.length = m₁.length → l₂.length = m₂.length →
    AttCaps (l₁ ++ z :: l₂) → AttCaps (m₁ ++ z :: m₂) → AttCaps (l₁ ++ z' :: l₂) →
    AttCaps (m₁ ++ z' :: m₂) →
      (S (l₁ ++ z :: l₂) < S (m₁ ++ z :: m₂) ↔ S (l₁ ++ z' :: l₂) < S (m₁ ++ z' :: m₂))
  /-- Unreachable Goal Invariance: a further goal of capability 0 does not change `S`. -/
  sI4 : ∀ l : List ℝ, AttCaps l → S (l ++ [0]) = S l
  /-- Composition Additivity: `S` is additive over independent product models with conjunction
  goals. -/
  sI7 : ∀ l l' : List ℝ, AttCaps l → AttCaps l' → S (conjCaps l l') = S l + S l'

/-- a profile stays one if capabilities in `[0, 1]` are added.

* `l`, `s`: the profile and the added capabilities (implicit)
* `hl`: `l` is a profile
* `hs`: the entries of `s` lie in `[0, 1]`

The result is `AttCaps (l ++ s)`. -/
theorem AttCaps.append {l s : List ℝ} (hl : AttCaps l) (hs : ∀ z ∈ s, 0 ≤ z ∧ z ≤ 1) :
    AttCaps (l ++ s) := by
  obtain ⟨h, x, hx, hx₀⟩ := hl
  exact ⟨fun y hy => (List.mem_append.1 hy).elim (h y) (hs y), x, List.mem_append_left _ hx, hx₀⟩

/-- two capabilities in `[0, 1]`, the first positive, are a profile.

* `x`, `y`: the capabilities (implicit)
* `hx₀`, `hx₁`, `hy₀`, `hy₁`: `0 < x ≤ 1` and `0 ≤ y ≤ 1`

The result is `AttCaps [x, y]`. -/
theorem attCaps_pair {x y : ℝ} (hx₀ : 0 < x) (hx₁ : x ≤ 1) (hy₀ : 0 ≤ y) (hy₁ : y ≤ 1) :
    AttCaps [x, y] :=
  (attCaps_single hx₀ hx₁).append (s := [y]) fun z hz => by
    rw [List.mem_singleton.1 hz]; exact ⟨hy₀, hy₁⟩

/-- raising the capabilities after a prefix to at least `δ` keeps a profile.

* `p`, `l`: the prefix and the rest (implicit)
* `hl`: `p ++ l` is a profile
* `δ`: the level (implicit)
* `h₀`, `h₁`: `0 < δ ≤ 1`

The result is that `p ++ max l δ` is a profile. -/
theorem AttCaps.raise {p l : List ℝ} (hl : AttCaps (p ++ l)) {δ : ℝ} (h₀ : 0 < δ) (h₁ : δ ≤ 1) :
    AttCaps (p ++ l.map fun x => max x δ) := by
  obtain ⟨h, x, hx, hx₀⟩ := hl
  refine ⟨fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact h y (List.mem_append_left _ hy)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact ⟨h₀.le.trans (le_max_right _ _), max_le (h z (List.mem_append_right _ hz)).2 h₁⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact ⟨x, List.mem_append_left _ hx, hx₀⟩
    · exact ⟨max x δ, List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩),
        h₀.trans_le (le_max_right _ _)⟩

/-- a relation between the entries of two near lists, from what is known of the entries of each.

* `δ`: the distance (implicit)
* `l`, `l'`: the lists (implicit)
* `hn`: corresponding entries differ by less than `δ`
* `P`, `Q`: properties of the entries of `l` and of `l'` (implicit)
* `hP`, `hQ`: they hold
* `R`: the relation (implicit)
* `hR`: it holds for two numbers with the properties that differ by less than `δ`

The result is that corresponding entries are related. -/
theorem NearList.forall₂ {δ : ℝ} {l l' : List ℝ} (hn : NearList δ l l') {P Q : ℝ → Prop}
    (hP : ∀ x ∈ l, P x) (hQ : ∀ x ∈ l', Q x) {R : ℝ → ℝ → Prop}
    (hR : ∀ x y, |x - y| < δ → P x → Q y → R x y) : List.Forall₂ R l l' := by
  unfold NearList at hn
  induction hn with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (hR _ _ h (hP _ List.mem_cons_self) (hQ _ List.mem_cons_self))
      (ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
        fun x hx => hQ x (List.mem_cons_of_mem _ hx))

namespace AttAxiomsMono

/-- capabilities added to both of two profiles of one size do not change their order.

* `S`: the steerability (implicit)
* `h`: the axioms
* `L`, `M`: the profiles (implicit)
* `hlen`: they have one size
* `hL`, `hM`: they are profiles
* `s`: the added capabilities
* `hs`: they lie in `[0, 1]`

The result is `S (L ++ s) < S (M ++ s) ↔ S L < S M`. -/
theorem append_lt_iff (h : AttAxiomsMono S) {L M : List ℝ} (hlen : L.length = M.length)
    (hL : AttCaps L) (hM : AttCaps M) (s : List ℝ) (hs : ∀ z ∈ s, 0 ≤ z ∧ z ≤ 1) :
    S (L ++ s) < S (M ++ s) ↔ S L < S M := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton s z ih =>
    have hs' : ∀ y ∈ s, 0 ≤ y ∧ y ≤ 1 := fun y hy => hs y (List.mem_append_left _ hy)
    have hz : ∀ y ∈ [z], 0 ≤ y ∧ y ≤ 1 := fun y hy => hs y (List.mem_append_right _ hy)
    have a := hL.append hs'
    have b := hM.append hs'
    have key := h.sI3 (L ++ s) [] (M ++ s) [] z 0 (by simp [hlen]) rfl (a.append hz)
      (b.append hz) a.append_zero b.append_zero
    rw [h.sI4 _ a, h.sI4 _ b, ih hs'] at key
    simpa only [List.append_assoc] using key

/-- raising capabilities does not lower the steerability.

* `S`: the steerability (implicit)
* `h`: the axioms
* `l`, `l'`: two lists (implicit)
* `hl`: `l` is a profile
* `hl'`: the entries of `l'` are at most 1
* `hle`: `l ≤ l'`, entry by entry

The result is `S l ≤ S l'`. -/
theorem mono (h : AttAxiomsMono S) {l l' : List ℝ} (hl : AttCaps l) (hl' : ∀ x ∈ l', x ≤ 1)
    (hle : List.Forall₂ (· ≤ ·) l l') : S l ≤ S l' := by
  have key : ∀ p : List ℝ, AttCaps (p ++ l) → S (p ++ l) ≤ S (p ++ l') := by
    clear hl
    induction hle with
    | nil => exact fun p _ => le_rfl
    | @cons x y t t' hxy _ ih =>
      intro p hp
      have hp' : AttCaps (p ++ y :: t) := by
        refine ⟨fun z hz => ?_, ?_⟩
        · rcases List.mem_append.1 hz with hz | hz
          · exact hp.1 z (List.mem_append_left _ hz)
          · rcases List.mem_cons.1 hz with rfl | hz
            · exact ⟨(hp.1 x (by simp)).1.trans hxy, hl' _ List.mem_cons_self⟩
            · exact hp.1 z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
        · obtain ⟨z, hz, hz₀⟩ := hp.2
          rcases List.mem_append.1 hz with hz | hz
          · exact ⟨z, List.mem_append_left _ hz, hz₀⟩
          · rcases List.mem_cons.1 hz with rfl | hz
            · exact ⟨y, by simp, hz₀.trans_le hxy⟩
            · exact ⟨z, List.mem_append_right _ (List.mem_cons_of_mem _ hz), hz₀⟩
      have h₁ : S (p ++ x :: t) ≤ S (p ++ y :: t) := by
        rcases hxy.lt_or_eq with hlt | rfl
        · exact (h.sI2_mono _ _ _ _ hlt hp hp').le
        · exact le_rfl
      have h₂ := ih (fun z hz => hl' z (List.mem_cons_of_mem _ hz)) (p ++ [y]) (by simpa using hp')
      simp only [List.append_assoc, List.singleton_append] at h₂
      exact h₁.trans h₂
  exact key [] hl

/-- a common factor adds the steerability of a single goal.

* `S`: the steerability (implicit)
* `h`: the axioms
* `l`: a list (implicit)
* `hl`: it is a profile
* `γ`: the factor (implicit)
* `h₀`, `h₁`: `0 < γ ≤ 1`

The result is `S (l * γ) = S l + S [γ]`. -/
theorem scale (h : AttAxiomsMono S) {l : List ℝ} (hl : AttCaps l) {γ : ℝ} (h₀ : 0 < γ)
    (h₁ : γ ≤ 1) : S (l.map (· * γ)) = S l + S [γ] := by
  rw [← conjCaps_single, h.sI7 _ _ hl (attCaps_single h₀ h₁)]

/-- a single goal can have every negative steerability.

* `S`: the steerability (implicit)
* `h`: the axioms
* `c`: the loss of steerability (implicit)
* `hc`: `0 < c`

The result is a capability `g ∈ (0, 1)` with `S [g] = −c`. -/
theorem exists_single (h : AttAxiomsMono S) {c : ℝ} (hc : 0 < c) :
    ∃ g : ℝ, 0 < g ∧ g < 1 ∧ S [g] = -c := by
  set f : ℝ → ℝ := fun x => (2 : ℝ) ^ (-x) with hf
  have hf₀ : ∀ x, 0 < f x := fun x => Real.rpow_pos_of_pos two_pos _
  have hf₁ : ∀ x, 0 ≤ x → f x ≤ 1 := fun x hx =>
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.2 hx)
  obtain ⟨hκ, hone⟩ := halfline_additive_linear (fun x => -S [f x])
    (fun x hx y hy hxy => neg_lt_neg (h.sI2_mono [] [] _ _
      (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (neg_lt_neg hxy))
      (attCaps_single (hf₀ y) (hf₁ y hy)) (attCaps_single (hf₀ x) (hf₁ x hx))))
    (fun x y hx hy => by
      have := h.sI7 [f x] [f y] (attCaps_single (hf₀ x) (hf₁ x hx))
        (attCaps_single (hf₀ y) (hf₁ y hy))
      rw [conjCaps_single, List.map_singleton, show f x * f y = f (x + y) by
        simp only [hf]; rw [neg_add, Real.rpow_add two_pos]] at this
      rw [this]
      ring)
  have hx : 0 < c / -S [f 1] := div_pos hc hκ
  refine ⟨f (c / -S [f 1]), hf₀ _,
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hx), ?_⟩
  have := hone _ hx.le
  rw [mul_div_cancel₀ _ hκ.ne'] at this
  linarith

/-- **No jump when a capability leaves 0**: beside a sure goal, a second goal of small capability
adds less than any given amount.

* `S`: the steerability (implicit)
* `h`: the axioms
* `a`: a capability that sets the amount `−S [a]` (implicit)
* `ha₀`, `ha₁`: `0 < a < 1`

The result is a `δ ∈ (0, 1]` with `S [1, δ] < −S [a]`. -/
theorem no_jump (h : AttAxiomsMono S) {a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ S [1, δ] < -S [a] := by
  by_contra hcon
  have hT : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → -S [a] ≤ S [1, δ] := fun δ h₀ h₁ =>
    not_lt.1 fun hlt => hcon ⟨δ, h₀, h₁, hlt⟩
  have hmul : ∀ x y : ℝ, 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → S [x * y] = S [x] + S [y] :=
    fun x y hx₀ hx₁ hy₀ hy₁ => h.scale (attCaps_single hx₀ hx₁) hy₀ hy₁
  have hone : S [1] = 0 := by
    have := hmul 1 1 one_pos le_rfl one_pos le_rfl
    rw [mul_one] at this
    linarith
  have hzero : ∀ x : ℝ, 0 < x → x ≤ 1 → S [x, 0] = S [x] := fun x h₀ h₁ =>
    h.sI4 [x] (attCaps_single h₀ h₁)
  have hscale : ∀ x y : ℝ, 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → S [x, x * y] = S [x] + S [1, y] := by
    intro x y hx₀ hx₁ hy₀ hy₁
    have := h.scale (attCaps_pair one_pos le_rfl hy₀.le hy₁) hx₀ hx₁
    simp only [List.map_cons, List.map_nil, one_mul] at this
    rw [mul_comm x y, this, add_comm]
  have hswap : ∀ x y : ℝ, 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → S [x, y] = S [y, x] :=
    fun x y hx₀ hx₁ hy₀ hy₁ => h.sI1 _ _ (attCaps_pair hx₀ hx₁ hy₀.le hy₁) (List.Perm.swap _ _ _)
  have hpos : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → 0 < S [1, δ] := fun δ h₀ h₁ => by
    rw [← hone, ← hzero 1 one_pos le_rfl]
    exact h.sI2_mono [1] [] 0 δ h₀ (attCaps_pair one_pos le_rfl le_rfl zero_le_one)
      (attCaps_pair one_pos le_rfl h₀.le h₁)
  have hle : ∀ x y z : ℝ, 0 < x → x ≤ 1 → 0 < y → y ≤ z → z ≤ 1 → S [x, y] ≤ S [x, z] :=
    fun x y z hx₀ hx₁ hy₀ hyz hz₁ => h.mono (attCaps_pair hx₀ hx₁ hy₀.le (hyz.trans hz₁))
      (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl <;> assumption)
      (.cons le_rfl (.cons hyz .nil))
  obtain ⟨b, hb₀, hb₁, hb⟩ := h.exists_single
    (show 0 < S [1, 1] + 1 by linarith [hpos 1 one_pos le_rfl])
  -- one step: two comparisons of `[s a, δ, t b]` with single goals
  have step : ∀ s t : ℝ, 0 < s → s ≤ 1 → 0 < t → t ≤ 1 → S [s, t * b] < S [t, s * a] := by
    intro s t hs₀ hs₁ ht₀ ht₁
    have hu₀ : 0 < s * a := mul_pos hs₀ ha₀
    have hu₁ : s * a ≤ 1 := (mul_le_of_le_one_left ha₀.le hs₁).trans ha₁.le
    have hv₀ : 0 < t * b := mul_pos ht₀ hb₀
    have hv₁ : t * b ≤ 1 := (mul_le_of_le_one_left hb₀.le ht₁).trans hb₁.le
    set u := s * a with hu
    set v := t * b with hv
    have hw₀ : 0 < u * v := mul_pos hu₀ hv₀
    have hw₁ : u * v ≤ 1 := (mul_le_of_le_one_left hv₀.le hu₁).trans hv₁
    have single₁ : ∀ x : ℝ, 0 < x → x ≤ 1 → ∀ z ∈ [x], 0 ≤ z ∧ z ≤ 1 := fun x h₀ h₁ z hz => by
      rw [List.mem_singleton.1 hz]; exact ⟨h₀.le, h₁⟩
    have i₁ : S [s, 0] ≤ S [u, u * v] := by
      rw [hzero s hs₀ hs₁, hscale u v hu₀ hu₁ hv₀ hv₁, hu, hmul s a hs₀ hs₁ ha₀ ha₁.le]
      linarith [hT v hv₀ hv₁]
    have i₂ : S [v, u * v] < S [t, 0] := by
      rw [mul_comm u v, hzero t ht₀ ht₁, hscale v u hv₀ hv₁ hu₀ hu₁, hv,
        hmul t b ht₀ ht₁ hb₀ hb₁.le, hb]
      linarith [hle 1 u 1 one_pos le_rfl hu₀ hu₁ le_rfl]
    have p₁ := attCaps_pair hs₀ hs₁ le_rfl zero_le_one
    have p₂ := attCaps_pair hu₀ hu₁ hw₀.le hw₁
    have p₃ := attCaps_pair hv₀ hv₁ hw₀.le hw₁
    have p₄ := attCaps_pair ht₀ ht₁ le_rfl zero_le_one
    have j₁ : S ([s, 0] ++ [v]) ≤ S ([u, u * v] ++ [v]) := not_lt.1 fun hlt =>
      absurd ((h.append_lt_iff (by rfl) p₂ p₁ _ (single₁ v hv₀ hv₁)).1 hlt) (not_lt.2 i₁)
    have j₂ : S ([v, u * v] ++ [u]) < S ([t, 0] ++ [u]) :=
      (h.append_lt_iff (by rfl) p₃ p₄ _ (single₁ u hu₀ hu₁)).2 i₂
    have e₁ : S ([u, u * v] ++ [v]) = S ([v, u * v] ++ [u]) :=
      h.sI1 _ _ (p₂.append (single₁ v hv₀ hv₁)) (List.reverse_perm [v, u * v, u])
    have e₂ : ∀ x y : ℝ, 0 < x → x ≤ 1 → 0 < y → y ≤ 1 → S ([x, 0] ++ [y]) = S [x, y] :=
      fun x y hx₀ hx₁ hy₀ hy₁ => (h.sI1 _ _ ((attCaps_pair hx₀ hx₁ le_rfl zero_le_one).append
        (single₁ y hy₀ hy₁)) (List.Perm.cons x (List.Perm.swap y 0 []))).trans
          (h.sI4 [x, y] (attCaps_pair hx₀ hx₁ hy₀.le hy₁))
    rw [e₂ s v hs₀ hs₁ hv₀ hv₁, e₁] at j₁
    rw [e₂ t u ht₀ ht₁ hu₀ hu₁] at j₂
    exact j₁.trans_lt j₂
  have iter : ∀ (k : ℕ) (s t : ℝ), 0 < s → s ≤ 1 → 0 < t → t ≤ 1 →
      S [s, t * b ^ k] ≤ S [t, s * a ^ k] := by
    intro k
    induction k with
    | zero =>
      intro s t hs₀ hs₁ ht₀ ht₁
      rw [pow_zero, pow_zero, mul_one, mul_one]
      exact (hswap s t hs₀ hs₁ ht₀ ht₁).le
    | succ k ih =>
      intro s t hs₀ hs₁ ht₀ ht₁
      have hbk : 0 < b ^ k := pow_pos hb₀ k
      have hv₀ : 0 < t * b ^ k := mul_pos ht₀ hbk
      have hv₁ : t * b ^ k ≤ 1 :=
        (mul_le_of_le_one_left hbk.le ht₁).trans (pow_le_one₀ hb₀.le hb₁.le)
      have hu₀ : 0 < s * a := mul_pos hs₀ ha₀
      have hu₁ : s * a ≤ 1 := (mul_le_of_le_one_left ha₀.le hs₁).trans ha₁.le
      have h₁ := step s (t * b ^ k) hs₀ hs₁ hv₀ hv₁
      have h₂ := ih (s * a) t hu₀ hu₁ ht₀ ht₁
      rw [hswap _ _ hv₀ hv₁ hu₀ hu₁] at h₁
      have e₁ : t * b ^ (k + 1) = t * b ^ k * b := by rw [pow_succ, mul_assoc]
      have e₂ : s * a ^ (k + 1) = s * a * a ^ k := by rw [pow_succ', mul_assoc]
      rw [e₁, e₂]
      exact h₁.le.trans h₂
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hb₀ ha₁
  have hbk : 0 < b * b ^ k := mul_pos hb₀ (pow_pos hb₀ k)
  have h₁ := iter k 1 b one_pos le_rfl hb₀ hb₁.le
  rw [one_mul] at h₁
  have h₂ := hpos _ hbk ((mul_le_of_le_one_left (pow_pos hb₀ k).le hb₁.le).trans
    (pow_le_one₀ hb₀.le hb₁.le))
  have h₃ := hle b (a ^ k) b hb₀ hb₁.le (pow_pos ha₀ k) hk.le hb₁.le
  have h₄ := hscale b 1 hb₀ hb₁.le one_pos le_rfl
  rw [mul_one] at h₄
  linarith

/-- **A goal of capability 0 can be raised a little**: in any profile the effect of raising one
capability from 0 is as small as we like.

* `S`: the steerability (implicit)
* `h`: the axioms
* `p`, `r`: the capabilities before and after the goal (implicit)
* `hl`: `p ++ 0 :: r` is a profile
* `ε`: the tolerance (implicit)
* `hε`: `0 < ε`

The result is a `δ ∈ (0, 1]` with `S (p ++ δ :: r) < S (p ++ 0 :: r) + ε`. -/
theorem raise_zero (h : AttAxiomsMono S) {p r : List ℝ} (hl : AttCaps (p ++ 0 :: r)) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ S (p ++ δ :: r) < S (p ++ 0 :: r) + ε := by
  classical
  obtain ⟨x, hx, hx₀⟩ := hl.2
  have hx₁ := (hl.1 x hx).2
  have hx' : x ∈ p ++ r := by
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_append_left _ hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hx₀ (lt_irrefl _)
      · exact List.mem_append_right _ hx
  set s := (p ++ r).erase x with hs
  have hp : ∀ z : ℝ, (p ++ z :: r).Perm ([x, z] ++ s) := fun z =>
    List.perm_middle.trans (((List.perm_cons_erase hx').cons z).trans (List.Perm.swap _ _ _))
  have hs₁ : ∀ z ∈ s, 0 ≤ z ∧ z ≤ 1 := fun z hz =>
    hl.1 z ((hp 0).mem_iff.2 (List.mem_append_right _ hz))
  obtain ⟨g, hg₀, hg₁, hg⟩ := h.exists_single (half_pos hε)
  obtain ⟨δ, hδ₀, hδ₁, hδ⟩ := h.no_jump hg₀ hg₁
  have hy₀ : 0 < x * g := mul_pos hx₀ hg₀
  have hy₁ : x * g ≤ 1 := (mul_le_of_le_one_left hg₀.le hx₁).trans hg₁.le
  have hw₀ : 0 < δ * (x * g) := mul_pos hδ₀ hy₀
  have hw₁ : δ * (x * g) ≤ 1 := (mul_le_of_le_one_left hy₀.le hδ₁).trans hy₁
  set w := δ * (x * g) with hw
  have q₁ := attCaps_pair hy₀ hy₁ hw₀.le hw₁
  have q₂ := attCaps_pair hx₀ hx₁ le_rfl zero_le_one
  have q₃ := (attCaps_pair hx₀ hx₁ hw₀.le hw₁).append hs₁
  have i₁ : S [x * g, w] < S [x, 0] := by
    have a := h.scale (attCaps_pair one_pos le_rfl hδ₀.le hδ₁) hy₀ hy₁
    simp only [List.map_cons, List.map_nil, one_mul] at a
    have b := h.scale (attCaps_single hx₀ hx₁) hg₀ hg₁.le
    simp only [List.map_cons, List.map_nil] at b
    have c : S [x, 0] = S [x] := h.sI4 [x] (attCaps_single hx₀ hx₁)
    rw [c, hw, a, b]
    linarith
  have i₂ := (h.append_lt_iff (by rfl) q₁ q₂ s hs₁).2 i₁
  have i₃ : S (([x, w] ++ s).map (· * g)) ≤ S ([x * g, w] ++ s) := by
    refine h.mono ?_ (fun z hz => ((q₁.append hs₁).1 z hz).2) ?_
    · rw [← conjCaps_single]
      exact (q₃.conj 1 (attCaps_single hg₀ hg₁.le)).1
    · refine .cons le_rfl (.cons (mul_le_of_le_one_right hw₀.le hg₁.le) ?_)
      rw [List.forall₂_map_left_iff, List.forall₂_same]
      exact fun z hz => mul_le_of_le_one_right (hs₁ z hz).1 hg₁.le
  rw [h.scale q₃ hg₀ hg₁.le, hg] at i₃
  refine ⟨w, hw₀, hw₁, ?_⟩
  have hl' : AttCaps (p ++ w :: r) :=
    ⟨fun z hz => q₃.1 z ((hp w).mem_iff.1 hz), x, (hp w).mem_iff.2 (by simp), hx₀⟩
  rw [h.sI1 _ _ hl (hp 0), h.sI1 _ _ hl' (hp w)]
  linarith

/-- **All goals of capability 0 can be raised a little**, after a fixed prefix.

* `S`: the steerability (implicit)
* `h`: the axioms
* `l`: the capabilities that are raised
* `p`: the prefix

The result is: if `p ++ l` is a profile, there is for every `ε > 0` a `δ ∈ (0, 1]` such that raising
all entries of `l` to at least `δ` adds less than `ε`. -/
theorem raise_zeros (h : AttAxiomsMono S) : ∀ (l p : List ℝ), AttCaps (p ++ l) → ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ S (p ++ l.map fun x => max x δ) < S (p ++ l) + ε := by
  intro l
  induction l with
  | nil => exact fun p _ ε hε => ⟨1, one_pos, le_rfl, by simpa using hε⟩
  | cons x l ih =>
    intro p hp ε hε
    have e : ∀ t : List ℝ, p ++ [x] ++ t = p ++ x :: t := fun t => by simp
    have hp' : AttCaps (p ++ [x] ++ l) := by rw [e]; exact hp
    obtain ⟨δ₁, h₁, h₁', H₁⟩ := ih (p ++ [x]) hp' (ε / 2) (half_pos hε)
    have hr := hp'.raise h₁ h₁'
    rw [e, e] at H₁
    rw [e] at hr
    have hx := hp.1 x (by simp)
    obtain ⟨δ₂, h₂, h₂', H₂⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        S (p ++ max x δ :: l.map fun x => max x δ₁)
          < S (p ++ x :: l.map fun x => max x δ₁) + ε / 2 := by
      rcases hx.1.lt_or_eq with hx₀ | rfl
      · exact ⟨x, hx₀, hx.2, by rw [max_self]; linarith⟩
      · obtain ⟨δ, a, b, c⟩ := h.raise_zero hr (half_pos hε)
        exact ⟨δ, a, b, by rwa [max_eq_right a.le]⟩
    have h₀ : 0 < min δ₁ δ₂ := lt_min h₁ h₂
    have h₀' : min δ₁ δ₂ ≤ 1 := (min_le_left _ _).trans h₁'
    refine ⟨min δ₁ δ₂, h₀, h₀', lt_of_le_of_lt (h.mono (hp.raise h₀ h₀') ?_ ?_)
      (show S (p ++ max x δ₂ :: l.map fun x => max x δ₁) < S (p ++ x :: l) + ε by linarith)⟩
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · exact (hp.1 z (List.mem_append_left _ hz)).2
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact max_le hx.2 h₂'
        · exact (hr.1 z (List.mem_append_right _ (List.mem_cons_of_mem _ hz))).2
    · refine List.rel_append (List.forall₂_same.2 fun _ _ => le_rfl)
        (.cons (max_le_max le_rfl (min_le_right _ _)) ?_)
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      exact fun _ _ => max_le_max le_rfl (min_le_left _ _)

/-- **The other axioms imply continuity.**  Status [proved in Lean, standard axioms only].

* `S`: the steerability (implicit)
* `h`: the axioms without continuity

The result is `AttAxioms S`. -/
theorem toAttAxioms (h : AttAxiomsMono S) : AttAxioms S := by
  refine ⟨h.sI1, h.sI2_mono, fun l hl ε hε => ?_, h.sI3, h.sI4, h.sI7⟩
  obtain ⟨g, hg₀, hg₁, hg⟩ := h.exists_single (half_pos hε)
  obtain ⟨δ₀, hδ₀, hδ₀', H⟩ := h.raise_zeros l [] hl (ε / 2) (half_pos hε)
  obtain ⟨m, hm₀, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ x ∈ l, 0 < x → m ≤ x := by
    clear hl H
    induction l with
    | nil => exact ⟨1, one_pos, fun x hx => absurd hx List.not_mem_nil⟩
    | cons y l ih =>
      obtain ⟨m, hm₀, hm⟩ := ih
      rcases lt_or_ge 0 y with hy | hy
      · refine ⟨min y m, lt_min hy hm₀, fun x hx hx₀ => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (hm x hx hx₀)
      · refine ⟨m, hm₀, fun x hx hx₀ => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hx₀ (not_lt.2 hy)
        · exact hm x hx hx₀
  have hg' : 0 < 1 - g := sub_pos.2 hg₁
  have hP : ∀ x ∈ l, (0 ≤ x ∧ x ≤ 1) ∧ (0 < x → m ≤ x) := fun x hx => ⟨hl.1 x hx, hm x hx⟩
  have hsc : ∀ v : List ℝ, AttCaps v → AttCaps (v.map (· * g)) := fun v hv => by
    rw [← conjCaps_single]
    exact (hv.conj 1 (attCaps_single hg₀ hg₁.le)).1
  refine ⟨min δ₀ ((1 - g) * m), lt_min hδ₀ (mul_pos hg' hm₀), fun l' hl' hn => ?_⟩
  have a₁ : S (l.map (· * g)) ≤ S l' := by
    refine h.mono (hsc l hl) (fun x hx => (hl'.1 x hx).2) (List.forall₂_map_left_iff.2
      (NearList.forall₂ hn hP hl'.1 fun x y hxy hx hy => ?_))
    rcases hx.1.1.lt_or_eq with hx₀ | rfl
    · have b₁ := (abs_lt.1 hxy).2.trans_le (min_le_right _ _)
      have b₂ := mul_le_mul_of_nonneg_left (hx.2 hx₀) hg'.le
      linarith
    · rw [zero_mul]
      exact hy.1
  have a₂ : S (l'.map (· * g)) ≤ S (l.map fun x => max x δ₀) := by
    have hr : AttCaps (l.map fun x => max x δ₀) := AttCaps.raise (p := []) hl hδ₀ hδ₀'
    refine h.mono (hsc l' hl') (fun x hx => (hr.1 x hx).2) (List.forall₂_map_left_iff.2
      (List.forall₂_map_right_iff.2 (List.Forall₂.flip
        (NearList.forall₂ hn hP hl'.1 fun x y hxy hx hy => ?_))))
    change y * g ≤ max x δ₀
    rcases hx.1.1.lt_or_eq with hx₀ | rfl
    · refine le_trans ?_ (le_max_left _ _)
      have b₁ := (abs_lt.1 hxy).1
      have b₂ := min_le_right δ₀ ((1 - g) * m)
      have b₃ := mul_le_mul_of_nonneg_left (hx.2 hx₀) hg'.le
      have b₄ : y ≤ x + (1 - g) * x := by linarith
      have b₅ := mul_le_mul_of_nonneg_right b₄ hg₀.le
      nlinarith [mul_nonneg hx₀.le (sq_nonneg (1 - g))]
    · refine le_trans ?_ (le_max_right _ _)
      have b₁ := (abs_lt.1 hxy).1
      have b₂ := min_le_left δ₀ ((1 - g) * m)
      exact (mul_le_of_le_one_right hy.1 hg₁.le).trans (by linarith)
  rw [h.scale hl hg₀ hg₁.le, hg] at a₁
  rw [h.scale hl' hg₀ hg₁.le, hg] at a₂
  rw [List.nil_append, List.nil_append] at H
  rw [abs_lt]
  constructor <;> linarith

end AttAxiomsMono

/-- **Continuity is redundant in Proposition 1(a)** and in the form of S⁺ of Observation 1.  Status
[proved in Lean, standard axioms only].

* `S`: the steerability as a function of the list of capabilities (implicit)

The result is that `AttAxioms` holds iff its fields other than continuity hold. -/
theorem attAxioms_iff_mono : AttAxioms S ↔ AttAxiomsMono S :=
  ⟨fun h => ⟨h.sI1, h.sI2_mono, h.sI3, h.sI4, h.sI7⟩, AttAxiomsMono.toAttAxioms⟩

end Steerability

end SafeAgents
