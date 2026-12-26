import SafeAgents.Power.Axioms.TickZ2Power

/-!
# (M13), (PE3) on the Tick domain with (I7-Z) at the pairs where the capabilities multiply

The core of the repaired claim (wave 12, task S3TC).  (I7-Z) is used only at products of the
gadgets of `TickZ2Gadget.lean` whose events end by a waypoint move (`AddsAtPairs`), which meet
every condition of (PE2); (I7-Z) with these conditions is not yet stated as an axiom.  The
individual power has the sum form `F (∑ f(C))` with `f ≥ 0` on `[0, 1]`, and (I5a) holds.

* `super_of_axiomI5aTick`: `f x + f y < f (x + y)` for `0 < x < y`, `x + y ≤ G 1`.
* `power_of_addsAtPairs`: for `C = G (E a^τ)`, `f (G E) = f (G 1) E ^ η` on `[0, 1]` and
  `F S = λ ld (S / f (G 1))` for `S > 0`, with `λ, η > 0`.
* `powForm_of_addsAtPairs`: for the power form `C = (E a^τ) ^ s`, `f x = f 1 * x ^ ζ` with `ζ > 1`.
* `logPowTick_of_addsAtPairs`: formula (2) on every realised list of capabilities.

The condition `f ≥ 0` is used.  The parts of a counter-model without it, the individual power
`λ ld ∑ C^ζ` with `λ < 0 < ζ < 1`, are proved on the SemiMarkov domain
(`SafeAgents/Power/Axioms/SMZ2Model.lean`, `SafeAgents/Power/Axioms/SMZ2Forms.lean`).
-/

namespace SafeAgents

namespace Z2Gadget

open Set

/-- **The individual powers add at the products of the gadgets** (a device of the proofs): (I7-Z)
for two gadgets whose events end by a waypoint move, the first of duration 1 and the second of
duration 0, at the pair of the start states, where the two gadgets and their product are
admissible and a goal of the second that holds at `start` holds at every state.

* `I`: the individual power

The result is the proposition that `I` adds at these products. -/
def AddsAtPairs (I : IPObject ℝ) : Prop :=
  ∀ {n m : ℕ} (T₁ : Fin n → St → Bool) (p₁ : Fin n → ℝ) (T₂ : Fin m → St → Bool)
    (p₂ : Fin m → ℝ), (sit 1 true T₁ p₁).Adm → (sit 0 true T₂ p₂).Adm →
    (par true T₁ p₁ T₂ p₂).Adm → (∀ g, T₂ g St.start = true → ∀ x, T₂ g x = true) →
    (par true T₁ p₁ T₂ p₂).ipv I Mv.human (St.start, St.start, .fresh) =
      (sit 1 true T₁ p₁).ipv I Mv.human St.start + (sit 0 true T₂ p₂).ipv I Mv.human St.start

section Forms

variable {C : GACObject ℝ} {I : IPObject ℝ} {f F G : ℝ → ℝ} {a : ℝ}

/-- **The individual powers at two components of the family and at their product**, from the sum
form: the first component has `k ≥ 1` goals of the mean discount 1 and `n₁` of the mean discount
`a u`, the second one goal of the mean discount 1 or 0 (the flag `β`) and `n₂` of the mean discount
`v`; at the product the mean discounts multiply.

* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `G`, `a`: the capability is `G` of the mean of `a^τ` (implicit)
* `ha`: `0 < a`
* `hform`: that form of the capability
* `hI`: the sum form of the individual power
* `hG0`: `G 0 = 0`
* `hf0`: `f 0 = 0`
* `k`, `n₁`, `n₂`: the numbers of the goals
* `β`: the flag
* `u`, `v`: the probabilities of `hit` in the two components
* `hk`: `1 ≤ k`
* `hu`, `hv`: they lie in `[0, 1]`
* `hc`: some goal of the second component has a positive mean discount

The result is that the two components and the product are admissible, with the three values. -/
theorem pair_values (ha : 0 < a)
    (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v → v = F (m.map f).sum)
    (hG0 : G 0 = 0) (hf0 : f 0 = 0) (k n₁ n₂ : ℕ) (β : Bool) (u v : ℝ)
    (hk : 1 ≤ k) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hc : β = true ∨ (1 ≤ n₂ ∧ 0 < v)) :
    ((sit 1 true (famT true k n₁) (famP k n₁ u)).Adm ∧
      (sit 0 true (famT β 1 n₂) (famP 1 n₂ v)).Adm ∧
      (par true (famT true k n₁) (famP k n₁ u) (famT β 1 n₂) (famP 1 n₂ v)).Adm) ∧
    (sit 1 true (famT true k n₁) (famP k n₁ u)).ipv I Mv.human St.start =
      F (k * f (G 1) + n₁ * f (G (a * u))) ∧
    (sit 0 true (famT β 1 n₂) (famP 1 n₂ v)).ipv I Mv.human St.start =
      F ((if β then f (G 1) else 0) + n₂ * f (G v)) ∧
    (par true (famT true k n₁) (famP k n₁ u) (famT β 1 n₂) (famP 1 n₂ v)).ipv I Mv.human
        (St.start, St.start, .fresh) =
      F (k * ((if β then f (G 1) else 0) + n₂ * f (G v)) +
        n₁ * ((if β then f (G (a * u)) else 0) + n₂ * f (G (a * u * v)))) := by
  have hA₁ : (sit 1 true (famT true k n₁) (famP k n₁ u)).Adm :=
    fam_adm (Or.inr rfl) hk hu (Or.inl rfl)
  have hA₂ : (sit 0 true (famT β 1 n₂) (famP 1 n₂ v)).Adm :=
    fam_adm (Or.inl rfl) le_rfl hv hc
  have hA : (par true (famT true k n₁) (famP k n₁ u) (famT β 1 n₂) (famP 1 n₂ v)).Adm :=
    par_adm_of_adm (famP_mem k n₁ hu) (famP_mem 1 n₂ hv) (g₁ := Fin.castAdd n₁ ⟨0, hk⟩)
      (fun x => by rw [famT, Fin.append_left]; rfl) hA₂
  have e1 : ∀ w : ℝ → ℝ, ∑ g, w (LevelCEndPow.tickDisc a
      (sit 1 true (famT true k n₁) (famP k n₁ u)) Mv.human g St.start) =
        k * w 1 + n₁ * w (a * u) := fun w => by
    refine (fam_sum ha 1 hA₁ w).trans ?_
    simp only [↓reduceIte, pow_one]
  have e2 : ∀ w : ℝ → ℝ, ∑ g, w (LevelCEndPow.tickDisc a
      (sit 0 true (famT β 1 n₂) (famP 1 n₂ v)) Mv.human g St.start) =
        w (if β then 1 else 0) + n₂ * w v := fun w => by
    refine (fam_sum ha 0 hA₂ w).trans ?_
    simp only [Nat.cast_one, one_mul, pow_zero]
  refine ⟨⟨hA₁, hA₂, hA⟩, ?_, ?_, ?_⟩
  · rw [ipv_sit hform hI 1 hA₁, e1 fun E => f (G E)]
  · rw [ipv_sit hform hI 0 hA₂, e2 fun E => f (G E)]
    cases β
    · simp only [Bool.false_eq_true, ↓reduceIte, hG0, hf0]
    · simp only [↓reduceIte]
  · rw [ipv_par ha hform hI hA₁ hA₂ hA (famT_kept β 1 n₂), e1 fun E => ∑ j, f (G (E *
        LevelCEndPow.tickDisc a (sit 0 true (famT β 1 n₂) (famP 1 n₂ v)) Mv.human j St.start)),
      e2 fun E => f (G (1 * E)), e2 fun E => f (G (a * u * E))]
    cases β
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, one_mul, hG0, hf0]
    · simp only [↓reduceIte, mul_one, one_mul]

/-- **(I7-Z) at two components of the family** as an equation for the inner and the outer
function (`pair_values`).

* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `G`, `a`: the capability is `G` of the mean of `a^τ` (implicit)
* `ha`: `0 < a`
* `hform`: that form of the capability
* `hI`: the sum form of the individual power
* `hG0`: `G 0 = 0`
* `hf0`: `f 0 = 0`
* `h7`: the individual powers add at the products of the gadgets
* `k`, `n₁`, `n₂`: the numbers of the goals
* `β`: the flag of the first goal of the second component
* `u`, `v`: the probabilities of `hit` in the two components
* `hk`: `1 ≤ k`
* `hu`, `hv`: they lie in `[0, 1]`
* `hc`: some goal of the second component has a positive mean discount

The result is the equation. -/
theorem pair_equation (ha : 0 < a)
    (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v → v = F (m.map f).sum)
    (hG0 : G 0 = 0) (hf0 : f 0 = 0) (h7 : AddsAtPairs I) (k n₁ n₂ : ℕ) (β : Bool) (u v : ℝ)
    (hk : 1 ≤ k) (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (hc : β = true ∨ (1 ≤ n₂ ∧ 0 < v)) :
    F (k * ((if β then f (G 1) else 0) + n₂ * f (G v)) +
        n₁ * ((if β then f (G (a * u)) else 0) + n₂ * f (G (a * u * v)))) =
      F (k * f (G 1) + n₁ * f (G (a * u))) + F ((if β then f (G 1) else 0) + n₂ * f (G v)) := by
  obtain ⟨⟨hA₁, hA₂, hA⟩, h1, h2, h3⟩ :=
    pair_values ha hform hI hG0 hf0 k n₁ n₂ β u v hk hu hv hc
  rw [← h1, ← h2, ← h3]
  exact h7 _ _ _ _ hA₁ hA₂ hA (famT_kept β 1 n₂)

/-- **The targets of the gadget with four goals**: three goals `{hit}` and one that contains every
state.

It has no parameters; the result maps a goal to its target. -/
def quadT : Fin 4 → St → Bool :=
  ![fun x => decide (x = St.hit), fun x => decide (x = St.hit), fun x => decide (x = St.hit),
    fun _ => true]

/-- **Three capabilities of any size are realised beside the capability `G 1`**, by one event of
duration 0.

* `C`: the capability (implicit)
* `I`: the individual power
* `G`, `a`: the capability is `G` of the mean of `a^τ` (implicit)
* `ha`: `0 < a`
* `hform`: that form of the capability
* `hGc`: `G` is continuous on `[0, 1]`
* `hG0`: `G 0 = 0`
* `c₁`, `c₂`, `c₃`: the capabilities (implicit)
* `h₁`, `h₂`, `h₃`: they lie in `[0, G 1]`

The result is a value of the individual power at the list `c₁`, `c₂`, `c₃`, `G 1`. -/
theorem ipAt_quad (I : IPObject ℝ) (ha : 0 < a)
    (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) {c₁ c₂ c₃ : ℝ} (h₁ : c₁ ∈ Icc 0 (G 1))
    (h₂ : c₂ ∈ Icc 0 (G 1)) (h₃ : c₃ ∈ Icc 0 (G 1)) :
    ∃ v, TickIPAt C I {c₁, c₂, c₃, G 1} v := by
  have hiv : Icc (G 0) (G 1) ⊆ G '' Icc 0 1 := intermediate_value_Icc zero_le_one hGc
  rw [hG0] at hiv
  obtain ⟨e₁, he₁, rfl⟩ := hiv h₁
  obtain ⟨e₂, he₂, rfl⟩ := hiv h₂
  obtain ⟨e₃, he₃, rfl⟩ := hiv h₃
  have hp : ∀ g : Fin 4, (![e₁, e₂, e₃, 0] : Fin 4 → ℝ) g ∈ Icc (0 : ℝ) 1 := by
    intro g
    fin_cases g
    exacts [he₁, he₂, he₃, ⟨le_rfl, zero_le_one⟩]
  have hA : (sit 0 true quadT ![e₁, e₂, e₃, 0]).Adm :=
    sit_adm (w := true) (T := quadT) (Or.inl rfl) nofun hp (g := 3) fun _ => rfl
  refine ⟨_, sit 0 true quadT ![e₁, e₂, e₃, 0], Mv.human, St.start, List.finRange 4, quadT, _, hA,
    List.mem_singleton.2 rfl, rfl, List.nodup_finRange 4, rfl, ?_, rfl⟩
  have hc : ∀ g : Fin 4, (sit 0 true quadT ![e₁, e₂, e₃, 0]).capv C Mv.human g St.start =
      (![G e₁, G e₂, G e₃, G 1] : Fin 4 → ℝ) g := fun g =>
    (hform (sit 0 true quadT ![e₁, e₂, e₃, 0]) Mv.human g St.start hA
      ⟨List.mem_singleton.2 rfl, List.mem_finRange _⟩ rfl).trans
      ((congrArg G (tickDisc_sit ha 0 hA g)).trans (by fin_cases g <;> simp [quadT]))
  exact congrArg (fun l : List ℝ => (l : Multiset ℝ))
    (List.map_congr_left (l := List.finRange 4) fun g _ => hc g)

/-- **(I5a) makes the inner function strictly superadditive**, if it is not negative: with a
further goal of positive value both sums are positive, where `F` is strictly increasing, and the
transfer of the whole smaller capability raises the sum.

* `x`, `y`: a number
* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `G`, `a`: the capability is `G` of the mean of `a^τ` (implicit)
* `ha`: `0 < a`
* `hform`: that form of the capability
* `hI`: the sum form of the individual power
* `hGc`: `G` is continuous on `[0, 1]`
* `hG0`: `G 0 = 0`
* `hGp`: `0 < G 1`
* `hf0`: `f 0 = 0`
* `hnn`: `f ≥ 0` on `[0, G 1]`
* `hFm`: `F` is strictly increasing on `(0, ∞)`
* `h5`: (I5a) on the Tick domain

The result is `f x + f y < f (x + y)` for `0 < x < y` with `x + y ≤ G 1`. -/
theorem super_of_axiomI5aTick (ha : 0 < a)
    (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hI : ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v → v = F (m.map f).sum)
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) (hGp : 0 < G 1) (hf0 : f 0 = 0)
    (hnn : ∀ x ∈ Icc 0 (G 1), 0 ≤ f x) (hFm : StrictMonoOn F (Ioi 0)) (h5 : AxiomI5aTick C I) :
    ∀ x y : ℝ, 0 < x → x < y → x + y ≤ G 1 → f x + f y < f (x + y) := by
  have key : ∀ {c₁ c₂ c₃ v : ℝ}, TickIPAt C I {c₁, c₂, c₃, G 1} v →
      v = F (f c₁ + (f c₂ + (f c₃ + f (G 1)))) := fun h => (hI _ _ h).trans (by
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
      Multiset.map_singleton, Multiset.sum_singleton])
  have hquad : ∀ {c₁ c₂ c₃ : ℝ}, c₁ ∈ Icc 0 (G 1) → c₂ ∈ Icc 0 (G 1) → c₃ ∈ Icc 0 (G 1) →
      ∃ v, TickIPAt C I {c₁, c₂, c₃, G 1} v := fun h₁ h₂ h₃ =>
    ipAt_quad I ha hform hGc hG0 h₁ h₂ h₃
  have h0m : (0 : ℝ) ∈ Icc 0 (G 1) := ⟨le_rfl, hGp.le⟩
  have hG1 : 0 ≤ f (G 1) := hnn _ ⟨hGp.le, le_rfl⟩
  obtain ⟨w, hw, hfw⟩ : ∃ w ∈ Icc 0 (G 1), 0 < f w := by
    by_contra hc
    have hz : ∀ w ∈ Icc 0 (G 1), f w = 0 := fun w hw =>
      le_antisymm (not_lt.1 fun h => hc ⟨w, hw, h⟩) (hnn w hw)
    have m1 : G 1 / 3 ∈ Icc 0 (G 1) := ⟨by linarith, by linarith⟩
    have m2 : G 1 / 2 ∈ Icc 0 (G 1) := ⟨by linarith, by linarith⟩
    have m3 : G 1 / 3 - G 1 / 3 ∈ Icc 0 (G 1) := by rw [sub_self]; exact h0m
    have m4 : G 1 / 2 + G 1 / 3 ∈ Icc 0 (G 1) := ⟨by linarith, by linarith⟩
    obtain ⟨v, hv⟩ := hquad m1 m2 h0m
    obtain ⟨v', hv'⟩ := hquad m3 m4 h0m
    have h := h5 {0, G 1} _ _ _ v v' (show G 1 / 3 < G 1 / 2 by linarith)
      (show 0 < G 1 / 3 by linarith) hv hv'
    rw [key hv, key hv', hz _ m1, hz _ m2, hz _ m3, hz _ m4] at h
    exact lt_irrefl _ h
  intro x y hx hxy hxy1
  obtain ⟨v, hv⟩ := hquad (c₁ := x) (c₂ := y) ⟨hx.le, by linarith⟩
    ⟨by linarith, by linarith⟩ hw
  obtain ⟨v', hv'⟩ := hquad (c₁ := x - x) (c₂ := y + x) (by rw [sub_self]; exact h0m)
    ⟨by linarith, by linarith⟩ hw
  have h := h5 {w, G 1} x y x v v' hxy hx hv hv'
  rw [key hv, key hv', sub_self, hf0, zero_add] at h
  have n1 := hnn x ⟨hx.le, by linarith⟩
  have n2 := hnn y ⟨by linarith, by linarith⟩
  have n3 := hnn (y + x) ⟨by linarith, by linarith⟩
  have p1 : 0 < f x + (f y + (f w + f (G 1))) := by linarith
  have p2 : 0 < f (y + x) + (f w + f (G 1)) := by linarith
  have h' : f x + (f y + (f w + f (G 1))) < f (y + x) + (f w + f (G 1)) :=
    (hFm.lt_iff_lt p1 p2).1 h
  rw [add_comm x y]
  linarith

/-- **The inner function is a power of the mean discount, the outer one a logarithm** (M13), (PE3):
for a capability `C = G (E a^τ)` with `0 < a < 1` and an individual power `F (∑ f(C))` with
`f ≥ 0` on `[0, 1]`, (I5a) and (I7-Z) at the products of the gadgets give
`f (G x) = f (G 1) * x ^ η` on `[0, 1]` and `F S = λ ld (S / f (G 1))` for `S > 0`, with
`λ, η > 0`.

* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `G`, `a`: the capability is `G` of the mean of `a^τ` (implicit)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `ha`, `ha1`: `0 < a < 1`
* `hform`: the form of the capability
* `hGc`: `G` is continuous on `[0, 1]`
* `hGm`: `G` is strictly increasing on `[0, 1]`
* `hG0`: `G 0 = 0`
* `hG1`: `G 1 ≤ 1`
* `hI`: the sum form (A-I)
* `hnn`: `f ≥ 0` on `[0, 1]`
* `h5`: (I5a) on the Tick domain
* `h7`: the individual powers add at the products of the gadgets

The result is `0 < f (G 1)` with the existence of `λ` and `η`. -/
theorem power_of_addsAtPairs (hAO : AdditiveOuter) (ha : 0 < a) (ha1 : a < 1)
    (hform : ∀ (σ : TickSit ℝ) (h : σ.S.M) (g : σ.Γ) (x : σ.X), σ.Adm →
      σ.IsGoal h g → σ.start x = true → σ.capv C h g x = G (LevelCEndPow.tickDisc a σ h g x))
    (hGc : ContinuousOn G (Icc 0 1)) (hGm : StrictMonoOn G (Icc 0 1)) (hG0 : G 0 = 0)
    (hG1 : G 1 ≤ 1) (hI : TickIPSumForm C I f F) (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x)
    (h5 : AxiomI5aTick C I) (h7 : AddsAtPairs I) :
    0 < f (G 1) ∧ ∃ lam η : ℝ, 0 < lam ∧ 0 < η ∧
      (∀ x ∈ Icc (0 : ℝ) 1, f (G x) = f (G 1) * x ^ η) ∧
      ∀ S : ℝ, 0 < S → F S = lam * Real.logb 2 (S / f (G 1)) := by
  obtain ⟨hfc, hf0, hFc, hFm, hI⟩ := hI
  have h0m : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hGp : 0 < G 1 := hG0 ▸ hGm h0m h1m one_pos
  have hmaps : MapsTo G (Icc 0 1) (Icc 0 (G 1)) := fun x hx =>
    ⟨hG0 ▸ hGm.monotoneOn h0m hx hx.1, hGm.monotoneOn hx h1m hx.2⟩
  have hsub : Icc 0 (G 1) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hG1
  have hfm : StrictMonoOn f (Icc 0 (G 1)) := strictMonoOn_of_super hf0
    (fun x hx => hnn x (hsub hx)) (super_of_axiomI5aTick ha hform hI hGc hG0 hGp hf0
      (fun x hx => hnn x (hsub hx)) hFm h5)
  have hg0 : f (G 0) = 0 := by rw [hG0, hf0]
  have hgm : StrictMonoOn (fun x => f (G x)) (Icc 0 1) := fun x hx y hy hxy =>
    hfm (hmaps hx) (hmaps hy) (hGm hx hy hxy)
  refine ⟨hg0 ▸ hgm h0m h1m one_pos, ?_⟩
  exact power_of_pairs (g := fun x => f (G x)) hAO ha ha1.le
    (hfc.comp hGc fun x hx => hsub (hmaps hx)) hg0 hgm hFc hFm
    (pair_equation ha hform hI hG0 hf0 h7)

/-- **The inner function is a power of the capability with an exponent above 1** (M13), (PE3), for
the power form `C = (E a^τ) ^ s`: the exponent of `power_of_addsAtPairs`, divided by `s`; it is
above 1 since `f (1/3) + f (2/3) < f 1` by (I5a).

* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `hC`: the capability has the power form
* `hI`: the sum form (A-I)
* `hnn`: `f ≥ 0` on `[0, 1]`
* `h5`: (I5a) on the Tick domain
* `h7`: the individual powers add at the products of the gadgets

The result is `0 < f 1` with the existence of `λ > 0` and `ζ > 1` such that `f x = f 1 * x ^ ζ` on
`[0, 1]` and `F S = λ ld (S / f 1)` for `S > 0`. -/
theorem powForm_of_addsAtPairs (hAO : AdditiveOuter) (hC : TickGACPowForm C)
    (hI : TickIPSumForm C I f F) (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) (h5 : AxiomI5aTick C I)
    (h7 : AddsAtPairs I) :
    0 < f 1 ∧ ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ (∀ x ∈ Icc (0 : ℝ) 1, f x = f 1 * x ^ ζ) ∧
      ∀ S : ℝ, 0 < S → F S = lam * Real.logb 2 (S / f 1) := by
  obtain ⟨s, a, hs, ha, ha1, hform⟩ := hC
  have hGc : ContinuousOn (fun q : ℝ => q ^ s) (Icc 0 1) :=
    (Real.continuous_rpow_const hs.le).continuousOn
  have hG0 : (fun q : ℝ => q ^ s) 0 = 0 := Real.zero_rpow hs.ne'
  have hG1 : (fun q : ℝ => q ^ s) 1 = 1 := Real.one_rpow s
  obtain ⟨h1, lam, η, hlam, -, hg, hF⟩ := power_of_addsAtPairs (G := fun q => q ^ s) hAO ha ha1
    hform hGc (fun x hx _ _ hxy => Real.rpow_lt_rpow hx.1 hxy hs) hG0 hG1.le hI hnn h5 h7
  simp only [Real.one_rpow] at h1 hg hF
  have hfx : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 1 * x ^ (η / s) := by
    intro x hx
    have h := hg (x ^ s⁻¹) ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2
      (inv_nonneg.2 hs.le)⟩
    rwa [← Real.rpow_mul hx.1, inv_mul_cancel₀ hs.ne', Real.rpow_one, ← Real.rpow_mul hx.1,
      inv_mul_eq_div] at h
  refine ⟨h1, lam, η / s, hlam, ?_, hfx, hF⟩
  have h := super_of_axiomI5aTick (G := fun q => q ^ s) ha hform hI.2.2.2.2 hGc hG0
    (one_pos.trans_eq hG1.symm) hI.2.1 (fun x hx => hnn x ⟨hx.1, hx.2.trans_eq hG1⟩) hI.2.2.2.1
    h5 (1 / 3) (2 / 3) (by norm_num) (by norm_num) (hG1.symm ▸ by norm_num)
  rw [show (1 : ℝ) / 3 + 2 / 3 = 1 by norm_num, hfx (1 / 3) ⟨by norm_num, by norm_num⟩,
    hfx (2 / 3) ⟨by norm_num, by norm_num⟩, ← mul_add] at h
  by_contra hle
  have hle := not_lt.1 hle
  have e1 := Real.rpow_le_rpow_of_exponent_ge (x := 1 / 3) (by norm_num) (by norm_num) hle
  have e2 := Real.rpow_le_rpow_of_exponent_ge (x := 2 / 3) (by norm_num) (by norm_num) hle
  rw [Real.rpow_one] at e1 e2
  have h' := le_mul_of_one_le_right h1.le
    (show (1 : ℝ) ≤ (1 / 3) ^ (η / s) + (2 / 3) ^ (η / s) by linarith)
  linarith

/-- **The capabilities of a realised list lie in `[0, 1]` and one of them is positive**, for the
power form on the Tick domain, by weak coverage.

* `C`, `I`: the capability and the individual power (implicit)
* `hC`: the capability has the power form
* `m`: the list of the capabilities (implicit)
* `v`: the value of the individual power (implicit)
* `hm`: the list is realised

The result is the conjunction of the two facts. -/
theorem entries_of_powForm (hC : TickGACPowForm C) {m : Multiset ℝ} {v : ℝ}
    (hm : TickIPAt C I m v) : (∀ c ∈ m, c ∈ Icc (0 : ℝ) 1) ∧ ∃ c ∈ m, 0 < c := by
  obtain ⟨s, a, hs, ha, ha1, hform⟩ := hC
  obtain ⟨σ, h, x, goals, tg, vol, hA, hh, hL, -, hx, rfl, -⟩ := hm
  have hcar : ∀ g, (σ.H.goals h).carrier g ↔ g ∈ goals := fun g => by rw [hL]; exact Iff.rfl
  refine ⟨fun c hc => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hc)
    have hg' : σ.IsGoal h g := ⟨hh, (hcar g).2 hg⟩
    have hE := tickDisc_mem ha ha1.le hA hg' x
    have he : σ.capv C h g x = LevelCEndPow.tickDisc a σ h g x ^ s := hform σ h g x hA hg' hx
    rw [he]
    exact ⟨Real.rpow_nonneg hE.1 s, Real.rpow_le_one hE.1 hE.2 hs.le⟩
  · obtain ⟨g, hg, hpos⟩ := hA.2.2 h hh x hx
    have he : σ.capv C h g x = LevelCEndPow.tickDisc a σ h g x ^ s :=
      hform σ h g x hA ⟨hh, hg⟩ hx
    refine ⟨σ.capv C h g x, Multiset.mem_coe.2 (List.mem_map_of_mem ((hcar g).1 hg)), ?_⟩
    rw [he]
    exact Real.rpow_pos_of_pos (tickDisc_pos ha ha1.le hA ⟨hh, hg⟩ hx hpos) s

/-- **The value of a list with a power as the inner function and a logarithm as the outer one** is
formula (2).

* `f`, `F`: the inner and the outer function (implicit)
* `lam`, `ζ`: the parameters (implicit)
* `hf1`: `0 < f 1`
* `hf`: `f x = f 1 * x ^ ζ` on `[0, 1]`
* `hF`: `F S = λ ld (S / f 1)` for `S > 0`
* `m`: the list of the capabilities (implicit)
* `hm`: they lie in `[0, 1]`
* `hpos`: one of them is positive

The result is `F (∑ f c) = λ ld (∑ c ^ ζ)`. -/
theorem value_of_power {lam ζ : ℝ} (hf1 : 0 < f 1)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, f x = f 1 * x ^ ζ)
    (hF : ∀ S : ℝ, 0 < S → F S = lam * Real.logb 2 (S / f 1)) {m : Multiset ℝ}
    (hm : ∀ c ∈ m, c ∈ Icc (0 : ℝ) 1) (hpos : ∃ c ∈ m, 0 < c) :
    F (m.map f).sum = lam * Real.logb 2 (m.map fun c => c ^ ζ).sum := by
  have h1 : (m.map f).sum = f 1 * (m.map fun c => c ^ ζ).sum := by
    rw [← Multiset.sum_map_mul_left]
    exact congrArg _ (Multiset.map_congr rfl fun c hc => hf c (hm c hc))
  have h2 : 0 < (m.map fun c => c ^ ζ).sum := by
    obtain ⟨c, hc, hc0⟩ := hpos
    refine (Real.rpow_pos_of_pos hc0 ζ).trans_le
      (Multiset.single_le_sum (fun x hx => ?_) _ (Multiset.mem_map_of_mem _ hc))
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact Real.rpow_nonneg (hm y hy).1 ζ
  rw [h1, hF _ (mul_pos hf1 h2), mul_div_cancel_left₀ _ hf1.ne']

/-- **(M13), (PE3) on the Tick domain with the repaired (I7-Z)**: for the power form of the
capability and an individual power of the sum form with `f ≥ 0` on `[0, 1]`, (I5a) and (I7-Z) at the
products of the gadgets give formula (2) with `ζ > 1` on every realised list of capabilities.

* `C`, `I`: the capability and the individual power (implicit)
* `f`, `F`: the inner and the outer function of the sum form (implicit)
* `hAO`: the named hypothesis Q3 (`AdditiveOuter`)
* `hC`: the capability has the power form
* `hI`: the sum form (A-I)
* `hnn`: `f ≥ 0` on `[0, 1]`
* `h5`: (I5a) on the Tick domain
* `h7`: the individual powers add at the products of the gadgets

The result is formula (2) for some `λ > 0` and `ζ > 1`. -/
theorem logPowTick_of_addsAtPairs (hAO : AdditiveOuter) (hC : TickGACPowForm C)
    (hI : TickIPSumForm C I f F) (hnn : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x) (h5 : AxiomI5aTick C I)
    (h7 : AddsAtPairs I) :
    ∃ lam ζ : ℝ, 0 < lam ∧ 1 < ζ ∧ ∀ (m : Multiset ℝ) (v : ℝ), TickIPAt C I m v →
      v = lam * Real.logb 2 (m.map fun a => a ^ ζ).sum := by
  obtain ⟨hf1, lam, ζ, hlam, hζ, hf, hF⟩ := powForm_of_addsAtPairs hAO hC hI hnn h5 h7
  refine ⟨lam, ζ, hlam, hζ, fun m v hm => ?_⟩
  obtain ⟨h1, h2⟩ := entries_of_powForm hC hm
  exact (hI.2.2.2.2 m v hm).trans (value_of_power hf1 hf hF h1 h2)

end Forms

end Z2Gadget

end SafeAgents
