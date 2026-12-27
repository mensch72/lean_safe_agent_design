import SafeAgents.GoalFree.MeanUnique
import Trial.GoalFree.CapacityOrders

/-!
# Menus alone, with any scale after a seen lot: the list and first consequences

The list `BitsAxioms` singles out Klyubin's empowerment. One of its axioms says that after a lot
that is seen power is the mean of the powers *in bits*. The list `MenuAxioms` of this file asks for
the mean on *some* increasing scale instead, as the lists for individual power do. `AllOrders.lean`
proves which metrics are left.

**Consequences.** For a metric `X` that meets the list:

* `MenuAxioms.le_of_made`, `MenuAxioms.le_of_map`: a situation that can be made from another one has
  at most its power.
* `MenuAxioms.freeChoice_eq`: the free choice among `n` sure outcomes gives `log₂ n` bits.
* `MenuAxioms.bits_or_mean`: the scale is that of the bits, or that of the numbers of options to
  the power `l`, for one `l ≠ 0` (`AxiomSeenLotMean l X`).

Definition: `MenuAxioms`.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ}

/-- **The list `BitsAxioms`, with any scale for the mean after a seen lot.**

* `X`: the metric

The result is a proposition, the conjunction of the four shared axioms and two more. -/
structure MenuAxioms (X : Situation → ℝ) : Prop extends AxiomsShared X where
  /-- volumes and delays do not matter

  * `X`: the metric (implicit)
  * `self`: `GoalFree.MenuAxioms X` -/
  menuOnly : AxiomMenuOnly X
  /-- the free choice between two sure outcomes gives one bit

  * `X`: the metric (implicit)
  * `self`: `GoalFree.MenuAxioms X` -/
  oneBit : AxiomOneBit X

/-! ### Comparisons -/

/-- **what can be made from the outcomes of a situation gives at most its power**; volumes and
delays need not fit, since they do not matter.

* `hX`, `hS`, `hT`, `hκ`: `GoalFree.MenuAxioms X`; `S.Ok`; `T.Ok`; `Pool.IsChannel κ`
* `hs`: `∀ (z : T.Out), ∃ y, κ y z ≠ 0`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws
* `κ`: what is made of each outcome, with `hκ`: it is a channel, `hs`: each outcome of `T` can arise
* `hl`: for each plan of `T` there is a plan of `S` whose law goes to its law

The result is the inequality. -/
theorem MenuAxioms.le_of_made (hX : MenuAxioms X) {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    (κ : S.Out → T.Out → ℝ) (hκ : IsChannel κ) (hs : ∀ z, ∃ y, κ y z ≠ 0)
    (hl : ∀ i, ∃ j, ∀ z, T.menu.law i z = ∑ y, S.menu.law j y * κ y z) : X T ≤ X S := by
  have hS' : (⟨S.Out, S.menu, fun _ => 1, fun _ => 0⟩ : Situation).Ok := ok_bare hS.menu
  have v0 : ∀ z, 0 < ∑ y, (1 : ℝ) * κ y z := fun z => by
    obtain ⟨y, hy⟩ := hs z
    exact Finset.sum_pos' (fun y _ => mul_nonneg zero_le_one (hκ.1 y z))
      ⟨y, Finset.mem_univ y, mul_pos one_pos ((hκ.1 y z).lt_of_ne' hy)⟩
  have hT' : (⟨T.Out, T.menu, fun z => ∑ y, 1 * κ y z, fun _ => 0⟩ : Situation).Ok :=
    ⟨hT.menu, v0, fun _ => le_rfl⟩
  have e1 : X S = X ⟨S.Out, S.menu, fun _ => 1, fun _ => 0⟩ :=
    hX.menuOnly S.Out S.menu S.vol S.delay _ _ hS.menu hS.vol hS.delay hS'.vol hS'.delay
  have e2 : X T = X ⟨T.Out, T.menu, fun z => ∑ y, 1 * κ y z, fun _ => 0⟩ :=
    hX.menuOnly T.Out T.menu T.vol T.delay _ _ hT.menu hT.vol hT.delay hT'.vol hT'.delay
  rw [e1, e2]
  exact le_of_simulated hX.toAxiomsShared hS' hT' κ hκ (fun _ => rfl) (fun _ _ _ => le_rfl) hl

/-- a law that is given by the means of all numbers.

* `[Fintype α]`, `[Fintype β]`: `α` is finite; `β` is finite
* `α`, `β`: the old and the new outcomes, finitely many (implicit)
* `p`: the chances of the old ones (implicit)
* `q`: those of the new ones (implicit)
* `g`: the new outcome for each old one (implicit)
* `h`: for each number `F` of the new outcomes the means agree
* `z`: the new outcome

The result is the equation for its chance. -/
theorem law_of_means {α β : Type} [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ} {g : α → β}
    (h : ∀ F : β → ℝ, ∑ z, q z * F z = ∑ y, p y * F (g y)) (z : β) :
    q z = ∑ y, p y * mergeBy g y z := by
  classical
  have e := h fun w => if w = z then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [e]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : g y = z <;> simp [mergeBy, hy]

/-- **a situation whose outcomes are read off from those of another one** has at most its power, if
each of its plans is imitated by one of the other.

* `hX`, `hS`, `hT`, `hg`: `GoalFree.MenuAxioms X`; `S.Ok`; `T.Ok`; `Function.Surjective g`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws
* `g`: what is read off from each outcome (implicit), with `hg`: each outcome of `T` can arise
* `hl`: for each plan of `T` there is a plan of `S` with the same mean for each number `F` of the
  outcomes of `T`

The result is the inequality. -/
theorem MenuAxioms.le_of_map (hX : MenuAxioms X) {S T : Situation} (hS : S.Ok) (hT : T.Ok)
    {g : S.Out → T.Out} (hg : Function.Surjective g)
    (hl : ∀ i, ∃ j, ∀ F : T.Out → ℝ,
      ∑ z, T.menu.law i z * F z = ∑ y, S.menu.law j y * F (g y)) : X T ≤ X S := by
  refine hX.le_of_made hS hT (mergeBy g) (mergeBy_channel g) (fun z => ?_) fun i => ?_
  · obtain ⟨y, hy⟩ := hg z
    exact ⟨y, by simp [mergeBy, hy]⟩
  · obtain ⟨j, hj⟩ := hl i
    exact ⟨j, law_of_means hj⟩

/-- the mean of a number of the outcome when one situation follows another.

* `S`, `T`: the first and the second situation
* `i`: the plan, a plan of `S` and a plan of `T` for each outcome of `S`
* `F`: the number

The result is the equation. -/
theorem sum_andThen (S T : Situation) (i : S.menu.Opt × (S.Out → T.menu.Opt))
    (F : S.Out × T.Out → ℝ) : ∑ z, (S.andThen T).menu.law i z * F z
      = ∑ y, S.menu.law i.1 y * ∑ y', T.menu.law (i.2 y) y' * F (y, y') := by
  show ∑ z : S.Out × T.Out, S.menu.law i.1 z.1 * T.menu.law (i.2 z.1) z.2 * F z = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, mul_assoc]

/-- the mean of a number of the outcome after a seen lot.

* `[Fintype C]`: `C` is finite
* `C`: the cases, finitely many (implicit)
* `γ`: their chances
* `S`: the situations
* `f`: the plan, one for each case
* `F`: the number

The result is the equation. -/
theorem sum_lot {C : Type} [Fintype C] (γ : C → ℝ) (S : C → Situation) (f : ∀ c, (S c).menu.Opt)
    (F : (Σ c, (S c).Out) → ℝ) : ∑ z, (lot γ S).menu.law f z * F z
      = ∑ c, γ c * ∑ y, (S c).menu.law (f c) y * F ⟨c, y⟩ := by
  show ∑ z : Σ c, (S c).Out, γ z.1 * (S z.1).menu.law (f z.1) z.2 * F z = _
  rw [Fintype.sum_sigma]
  simp only [Finset.mul_sum, mul_assoc]

/-! ### Free choices -/

/-- the free choice among more sure outcomes gives no less power.

* `[Fintype B]`, `[Nonempty B]`, `[Fintype B']`, `[Nonempty B']`: `B` is finite; `B` is not empty;
  `B'` is finite; `B'` is not empty
* `hX`, `h`: `GoalFree.MenuAxioms X`; `Fintype.card B' ≤ Fintype.card B`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `B`, `B'`: the outcomes, finitely many and at least one (implicit), with `h`: `B'` has no more

The result is the inequality. -/
theorem MenuAxioms.freeChoice_mono (hX : MenuAxioms X) {B B' : Type} [Fintype B] [Nonempty B]
    [Fintype B'] [Nonempty B'] (h : Fintype.card B' ≤ Fintype.card B) :
    X (freeChoice B') ≤ X (freeChoice B) := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  obtain ⟨b₀⟩ := (inferInstance : Nonempty B')
  obtain ⟨f, hf⟩ : ∃ f : B → B', ∀ b, f (e b) = b :=
    ⟨Function.extend e id fun _ => b₀, fun b => e.injective.extend_apply id _ b⟩
  exact hX.le_of_map (ok_freeChoice B) (ok_freeChoice B') (g := f) (fun b => ⟨e b, hf b⟩)
    fun (b : B') => ⟨e b, fun F => (sum_pickOne b F).trans
      ((congrArg F (hf b).symm).trans (sum_pickOne (e b) fun y => F (f y)).symm)⟩

/-- the free choice of a pair gives the sum of the powers.

* `[Fintype B]`, `[Nonempty B]`, `[Fintype B']`, `[Nonempty B']`: `B` is finite; `B` is not empty;
  `B'` is finite; `B'` is not empty
* `hX`: `GoalFree.MenuAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `B`, `B'`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem MenuAxioms.freeChoice_prod (hX : MenuAxioms X) (B B' : Type) [Fintype B] [Nonempty B]
    [Fintype B'] [Nonempty B'] :
    X (freeChoice (B × B')) = X (freeChoice B) + X (freeChoice B') := by
  have key : ∀ (b : B) (g : B → B') (z : B × B'), (pickOne (B × B')).law (b, g b) z
      = (pickOne B).law b z.1 * (pickOne B').law (g z.1) z.2 := fun b g z => by
    by_cases h1 : z.1 = b
    · by_cases h2 : z.2 = g b
      · rw [show z = (b, g b) from Prod.ext h1 h2, pickOne_law_self, pickOne_law_self,
          pickOne_law_self, one_mul]
      · rw [h1, pickOne_law_ne h2, mul_zero, pickOne_law_ne fun h => h2 (congrArg Prod.snd h)]
    · rw [pickOne_law_ne h1, zero_mul, pickOne_law_ne fun h => h1 (congrArg Prod.fst h)]
  rw [← hX.oneAfterOther _ _ (ok_freeChoice B) (ok_freeChoice B')]
  exact eq_of_relabel hX.toAxiomsShared ((ok_freeChoice B).andThen (ok_freeChoice B'))
    (ok_freeChoice (B × B')) (Equiv.refl (B × B')) (fun _ => (one_mul _).symm)
    (fun _ => (add_zero _).symm) (fun (i : B × B') => ⟨(i.1, fun _ => i.2), key i.1 fun _ => i.2⟩)
    fun (j : B × (B → B')) => ⟨(j.1, j.2 j.1), fun z => (key j.1 j.2 z).symm⟩

/-- one sure outcome gives no power.

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `hX`, `hB`: `GoalFree.MenuAxioms X`; `Fintype.card B = 1`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `B`: the outcomes (implicit), with `hB`: there is one

The result is the equation. -/
theorem MenuAxioms.freeChoice_one (hX : MenuAxioms X) {B : Type} [Fintype B] [Nonempty B]
    (hB : Fintype.card B = 1) : X (freeChoice B) = 0 := by
  have c : Fintype.card (B × B) = Fintype.card B := by rw [Fintype.card_prod, hB]
  have e := hX.freeChoice_prod B B
  rw [le_antisymm (hX.freeChoice_mono c.le) (hX.freeChoice_mono c.ge)] at e
  linarith

/-- the free choice among the `n^m` tuples gives `m` times the power of that among `n`.

* `[Fintype B]`, `[Nonempty B]`, `[Fintype D]`, `[Nonempty D]`: `B` is finite; `B` is not empty; `D`
  is finite; `D` is not empty
* `hX`, `hn`: `GoalFree.MenuAxioms X`; `0 < n`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `n`: the number of outcomes (implicit), with `hn`: at least 1
* `m`: the length of the tuples
* `B`: a finite set of `n^m` outcomes
* `D`: a finite set of `n` outcomes

The result is the equation for any two such sets. -/
theorem MenuAxioms.freeChoice_pow (hX : MenuAxioms X) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    ∀ (B D : Type) [Fintype B] [Nonempty B] [Fintype D] [Nonempty D], Fintype.card B = n ^ m →
      Fintype.card D = n → X (freeChoice B) = m * X (freeChoice D) := by
  induction m with
  | zero =>
    intro B D _ _ _ _ hB _
    rw [hX.freeChoice_one (hB.trans (pow_zero n)), Nat.cast_zero, zero_mul]
  | succ m ih =>
    intro B D _ _ _ _ hB hD
    have : Nonempty (Fin (n ^ m)) := ⟨⟨0, pow_pos hn m⟩⟩
    have c : Fintype.card B = Fintype.card (Fin (n ^ m) × D) := by
      rw [hB, Fintype.card_prod, Fintype.card_fin, hD, pow_succ]
    rw [le_antisymm (hX.freeChoice_mono c.le) (hX.freeChoice_mono c.ge), hX.freeChoice_prod,
      ih (Fin (n ^ m)) D (Fintype.card_fin _) hD]
    push_cast
    ring

/-- **the free choice among `n` sure outcomes gives `log₂ n` bits.**

* `[Fintype B]`, `[Nonempty B]`: `B` is finite; `B` is not empty
* `hX`: `GoalFree.MenuAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `B`: the outcomes, finitely many and at least one

The result is the equation. -/
theorem MenuAxioms.freeChoice_eq (hX : MenuAxioms X) (B : Type) [Fintype B] [Nonempty B] :
    X (freeChoice B) = Real.logb 2 (Fintype.card B) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card B = n := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ Fintype.card_pos
  have nr : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have one : X (freeChoice Bool) = 1 := hX.oneBit
  have two : ∀ k : ℕ, ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D), Fintype.card D = 2 ^ k ∧
      X (freeChoice D) = k := fun k => by
    have : Nonempty (Fin (2 ^ k)) := ⟨⟨0, by positivity⟩⟩
    refine ⟨Fin (2 ^ k), inferInstance, this, Fintype.card_fin _, ?_⟩
    rw [hX.freeChoice_pow two_pos k _ Bool (Fintype.card_fin _) Fintype.card_bool, one, mul_one]
  have pow : ∀ m : ℕ, ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D), Fintype.card D = n ^ m ∧
      X (freeChoice D) = m * X (freeChoice B) := fun m => by
    have : Nonempty (Fin (n ^ m)) := ⟨⟨0, pow_pos n0 m⟩⟩
    exact ⟨Fin (n ^ m), inferInstance, this, Fintype.card_fin _,
      hX.freeChoice_pow n0 m _ B (Fintype.card_fin _) hn⟩
  -- a fraction `k / m` of two whole numbers between two numbers that are not negative
  have frac : ∀ x y : ℝ, 0 ≤ x → x < y → ∃ k m : ℕ, 0 < m ∧ x * m < k ∧ (k : ℝ) < y * m := by
    intro x y hx hxy
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hxy
    have q0 : (0 : ℝ) < q := hx.trans_lt h1
    have q0' : 0 < q := by exact_mod_cast q0
    have d0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have e : ((q.num.toNat : ℕ) : ℝ) = q * q.den := by
      have e1 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 q0').le
      have e2 : ((q.num.toNat : ℕ) : ℝ) = ((q.num : ℤ) : ℝ) := by exact_mod_cast e1
      have e3 : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
      rw [e2, e3, div_mul_cancel₀ _ d0.ne']
    refine ⟨q.num.toNat, q.den, q.den_pos, ?_, ?_⟩
    · rw [e]
      exact mul_lt_mul_of_pos_right h1 d0
    · rw [e]
      exact mul_lt_mul_of_pos_right h2 d0
  have cmp : ∀ k m : ℕ, (k : ℝ) < Real.logb 2 n * m ↔ 2 ^ k < n ^ m := fun k m => by
    rw [mul_comm, ← Real.logb_pow, Real.lt_logb_iff_rpow_lt one_lt_two (by positivity),
      Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  have cmp' : ∀ k m : ℕ, Real.logb 2 n * m < k ↔ n ^ m < 2 ^ k := fun k m => by
    rw [mul_comm, ← Real.logb_pow, Real.logb_lt_iff_lt_rpow one_lt_two (by positivity),
      Real.rpow_natCast]
    exact_mod_cast Iff.rfl
  have x0 : 0 ≤ X (freeChoice B) := by
    rw [← hX.freeChoice_one Fintype.card_unit]
    exact hX.freeChoice_mono (by rw [Fintype.card_unit, hn]; exact n0)
  have l0 : 0 ≤ Real.logb 2 n := Real.logb_nonneg one_lt_two (by exact_mod_cast n0)
  rw [hn]
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · obtain ⟨k, m, _, h1, h2⟩ := frac _ _ l0 h
    obtain ⟨D, _, _, c, e⟩ := two k
    obtain ⟨D', _, _, c', e'⟩ := pow m
    have := hX.freeChoice_mono (B := D) (B' := D') (by rw [c, c']; exact ((cmp' k m).1 h1).le)
    rw [e, e'] at this
    linarith
  · obtain ⟨k, m, _, h1, h2⟩ := frac _ _ x0 h
    obtain ⟨D, _, _, c, e⟩ := two k
    obtain ⟨D', _, _, c', e'⟩ := pow m
    have := hX.freeChoice_mono (B := D') (B' := D) (by rw [c, c']; exact ((cmp k m).1 h2).le)
    rw [e, e'] at this
    linarith

/-! ### The scale -/

/-- a seen lot between situations of at most `m` bits has at most `m` bits.

* `[Fintype C]`: `C` is finite
* `hX`, `γ0`, `γ1`, `hS`, `h`: `GoalFree.AxiomsShared X`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀
  (c : C), (S c).Ok`; `∀ (c : C), X (S c) ≤ m`
* `X`: the metric (implicit), with `hX`: it meets the shared axioms
* `C`: the cases, finitely many (implicit)
* `γ`: their chances (implicit), with `γ0`: positive, `γ1`: of sum 1
* `S`: the situations (implicit), with `hS`: their laws
* `m`: the bound (implicit), with `h`: it holds in each case

The result is the inequality. -/
theorem lot_le_of (hX : AxiomsShared X) {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation}
    (γ0 : ∀ c, 0 < γ c) (γ1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) {m : ℝ}
    (h : ∀ c, X (S c) ≤ m) : X (lot γ S) ≤ m := by
  obtain ⟨φ, hφ, e⟩ := hX.seenLot
  rw [← hφ.le_iff_le, e C γ S γ0 γ1 hS]
  calc ∑ c, γ c * φ (X (S c)) ≤ ∑ c, γ c * φ m :=
        Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hφ.monotone (h c)) (γ0 c).le
    _ = φ m := by rw [← Finset.sum_mul, γ1, one_mul]

/-- **the scale is that of the bits, or that of a power of the numbers of options.**

* `hX`: `GoalFree.MenuAxioms X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list

The result: after a seen lot power is the mean of the powers, or for one number `l ≠ 0` it is the
mean of order `l` of the numbers of options `2^X`. -/
theorem MenuAxioms.bits_or_mean (hX : MenuAxioms X) :
    AxiomSeenLotBits X ∨ ∃ l : ℝ, l ≠ 0 ∧ AxiomSeenLotMean l X :=
  seenLot_form hX.toAxiomsShared ⟨_, ok_freeChoice Bool, hX.oneBit⟩

end GoalFree

end SafeAgents
