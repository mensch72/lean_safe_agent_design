import SafeAgents.GoalFree.MeanUnique
import Trial.GoalFree.CapacityOrders

/-!
# Menus alone, with any scale after a seen lot: the list and first consequences

The list `BitsAxioms` singles out Klyubin's empowerment. One of its axioms says that after a lot
that is seen power is the mean of the powers *in bits*. The list `MenuAxioms` of this file asks for
the mean on *some* increasing scale instead, as the lists for individual power do. `AllOrders.lean`
proves which metrics are left.

**Consequences.** For a metric `X` that meets the list:

* `MenuAxioms.le_of_offers`: a situation that can be made from what several finite sets of messages
  offer, one set for each case of a seen lot, has at most the power of this lot.
* `MenuAxioms.freeChoice_eq`: the free choice among `n` sure outcomes gives `log₂ n` bits.
  `MenuAxioms.le_card`: with `n` outcomes there are at most `log₂ n` bits, whatever the menu is.
* `MenuAxioms.bits_or_mean`: the scale is that of the bits, or that of the numbers of options to
  the power `l`, for one `l ≠ 0` (`AxiomSeenLotMean l X`).
* `MenuAxioms.order_le_one`: this `l` is at most 1.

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

/-- **a situation that can be made from offers.** A seen lot has the cases `C`. In the case `c` a
message out of a finite set `B` is sent, drawn as the plan `i` wants it (`s i c`), and it stands for
the outcome `g c b`. If each plan of `T` is imitated in this way, `T` has at most the power of the
seen lot over these menus of messages.

* `[Fintype C]`, `[Fintype B]`: `C` is finite; `B` is finite
* `hX`, `hT`, `γ0`, `γ1`: `GoalFree.MenuAxioms X`; `T.Ok`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`
* `hs`, `hg`: `∀ (i : T.menu.Opt) (c : C), SafeAgents.IsLaw (s i c)`; `∀ (z : T.Out), ∃ c b, g c b =
  z`
* `hl`: `∀ (i : T.menu.Opt) (F : T.Out → ℝ), ∑ z, T.menu.law i z * F z = ∑ c, γ c * ∑ b, s i c b *
  F (g c b)`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `T`: the situation (implicit), with `hT`: its laws
* `C`: the cases of the lot, finitely many (implicit)
* `B`: the messages, finitely many (implicit)
* `γ`: the chances of the cases (implicit), with `γ0`: positive, `γ1`: of sum 1
* `s`: the chance of each message for each plan and each case (implicit), with `hs`: laws
* `g`: what a message stands for in each case (implicit), with `hg`: every outcome is offered; by
  the equation above the mean of any number `F` of the outcomes is that over the messages

The result is the inequality. -/
theorem MenuAxioms.le_of_offers (hX : MenuAxioms X) {T : Situation} (hT : T.Ok) {C B : Type}
    [Fintype C] [Fintype B] {γ : C → ℝ} (γ0 : ∀ c, 0 < γ c) (γ1 : ∑ c, γ c = 1)
    {s : T.menu.Opt → C → B → ℝ} (hs : ∀ i c, IsLaw (s i c)) {g : C → B → T.Out}
    (hg : ∀ z, ∃ c b, g c b = z)
    (hl : ∀ i (F : T.Out → ℝ),
      ∑ z, T.menu.law i z * F z = ∑ c, γ c * ∑ b, s i c b * F (g c b)) :
    X T ≤ X (lot γ fun c => bare ⟨T.menu.Opt, fun i => s i c⟩) := by
  have ok : ∀ c, (bare ⟨T.menu.Opt, fun i => s i c⟩ : Situation).Ok := fun c =>
    ok_bare fun i => hs i c
  refine hX.le_of_map (ok_lot γ0 γ1 ok) hT (g := fun w : Σ _ : C, B => g w.1 w.2) (fun z => ?_)
    fun i => ⟨fun _ => i, fun F => ?_⟩
  · obtain ⟨c, b, h⟩ := hg z
    exact ⟨⟨c, b⟩, h⟩
  · rw [hl i F]
    exact (sum_lot γ (fun c => bare ⟨T.menu.Opt, fun i => s i c⟩) (fun _ => i) fun w =>
      F (g w.1 w.2)).symm

/-- **a mixture of menus has at most the power of the seen lot over them.** The chances of the lot
are the same for all plans, and the mixture forgets its result.

* `[Fintype C]`: `C` is finite
* `hX`, `hT`, `γ0`, `γ1`: `GoalFree.MenuAxioms X`; `T.Ok`; `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`
* `hs`, `hl`: `∀ (i : T.menu.Opt) (c : C), SafeAgents.IsLaw (s i c)`; `∀ (i : T.menu.Opt) (z :
  T.Out), T.menu.law i z = ∑ c, γ c * s i c z`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `T`: the situation (implicit), with `hT`: its laws, `hl`: they are mixtures
* `C`: the cases of the lot, finitely many (implicit)
* `γ`: their chances (implicit), with `γ0`: positive, `γ1`: of sum 1
* `s`: the law of the outcome for each plan and each case (implicit), with `hs`: laws

The result is the inequality. -/
theorem MenuAxioms.le_of_mixed (hX : MenuAxioms X) {T : Situation} (hT : T.Ok) {C : Type}
    [Fintype C] {γ : C → ℝ} (γ0 : ∀ c, 0 < γ c) (γ1 : ∑ c, γ c = 1)
    {s : T.menu.Opt → C → T.Out → ℝ} (hs : ∀ i c, IsLaw (s i c))
    (hl : ∀ i z, T.menu.law i z = ∑ c, γ c * s i c z) :
    X T ≤ X (lot γ fun c => bare ⟨T.menu.Opt, fun i => s i c⟩) := by
  have hC : Nonempty C := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at γ1
    exact zero_ne_one γ1
  obtain ⟨c₀⟩ := hC
  refine hX.le_of_offers hT γ0 γ1 hs (g := fun _ z => z) (fun z => ⟨c₀, z, rfl⟩) fun i F => ?_
  simp only [hl, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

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

/-- **with `n` outcomes there are at most `log₂ n` bits**, whatever the menu is.

* `hX`, `hS`: `GoalFree.MenuAxioms X`; `S.Ok`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list
* `S`: the situation (implicit), with `hS`: its laws

The result is the inequality. -/
theorem MenuAxioms.le_card (hX : MenuAxioms X) {S : Situation} (hS : S.Ok) :
    X S ≤ Real.logb 2 (Fintype.card S.Out) := by
  have := nonempty_out hS.menu
  rw [← hX.freeChoice_eq S.Out, hX.menuOnly S.Out S.menu S.vol S.delay (fun _ => 1) (fun _ => 0)
    hS.menu hS.vol hS.delay (fun _ => one_pos) fun _ => le_rfl]
  refine hX.morePlans S.Out _ _ S.menu (pickOne S.Out) (fun _ => one_pos) (fun _ => le_rfl)
    hS.menu (pickOne_ok S.Out).1 fun i => ⟨S.menu.law i, (hS.menu i).1, (hS.menu i).2, fun y => ?_⟩
  exact (mix_pickOne (S.menu.law i) y).symm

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

/-- **the order of the mean is at most 1.** With the chance `1/n` there is a free choice among `n`
sure outcomes, and else nothing. This can be made from yes or no, once one of the `n` outcomes has
been drawn and shown; so it is worth at most one bit for every `n`. For `l > 1` the mean of order
`l` would grow without bound.

* `hX`, `hm`: `GoalFree.MenuAxioms X`; `GoalFree.AxiomSeenLotMean l X`
* `X`: the metric (implicit), with `hX`: it meets the axioms of the list, `hm`: after a seen lot it
  takes the mean of order `l`
* `l`: the order (implicit)

The result is the inequality. -/
theorem MenuAxioms.order_le_one (hX : MenuAxioms X) {l : ℝ} (hm : AxiomSeenLotMean l X) :
    l ≤ 1 := by
  by_contra hl
  push Not at hl
  have key : ∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ (l - 1) ≤ 2 ^ l := fun n hn => by
    have n0 : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have n1 : (1 : ℝ) < n := by exact_mod_cast hn
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have c0 : (0 : ℝ) < 1 / n := one_div_pos.2 n0
    have c1 : (1 : ℝ) / n < 1 := (div_lt_one n0).2 n1
    have ok1 : (sure 1 0).Ok := ok_sure one_pos le_rfl
    have okL := ok_either (ok_freeChoice (Fin n)) ok1 c0 c1
    have g1 : ∑ _ : Fin n, (1 : ℝ) / n = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel n0.ne']
    have le : X ((freeChoice (Fin n)).either (1 / n) (sure 1 0)) ≤ 1 := by
      have hs : ∀ (i : Fin n × Unit) (c : Fin n),
          IsLaw fun b : Bool => if (decide (c = i.1)) = b then (1 : ℝ) else 0 := fun i c =>
        ⟨fun b => by positivity, by simp⟩
      have okB : ∀ c : Fin n, (bare ⟨Fin n × Unit, fun i (b : Bool) =>
          if (decide (c = i.1)) = b then (1 : ℝ) else 0⟩ : Situation).Ok := fun c =>
        ok_bare fun i => hs i c
      refine (hX.le_of_offers (T := (freeChoice (Fin n)).either (1 / n) (sure 1 0)) okL
        (C := Fin n) (B := Bool) (fun _ => c0) g1 hs
        (g := fun c b => (cond b (Sum.inl c) (Sum.inr ()) : Fin n ⊕ Unit)) ?_ ?_).trans
          (lot_le_of hX.toAxiomsShared (fun _ => c0) g1 okB
            fun c => (hX.le_card (okB c)).trans (le_of_eq ?_))
      · rintro (y | y)
        · exact ⟨y, true, rfl⟩
        · exact ⟨⟨0, by omega⟩, false, rfl⟩
      · intro (i : Fin n × Unit) (F : Fin n ⊕ Unit → ℝ)
        have e1 : ∑ z : Fin n ⊕ Unit, Sum.elim (fun y => 1 / (n : ℝ) * (pickOne (Fin n)).law i.1 y)
            (fun _ => (1 - 1 / (n : ℝ)) * 1) z * F z
              = 1 / n * F (Sum.inl i.1) + (1 - 1 / n) * F (Sum.inr ()) := by
          rw [Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)]
          simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, ← Finset.mul_sum, sum_pickOne, one_mul]
        have e2 : ∀ c : Fin n, 1 / (n : ℝ) * ∑ b : Bool, (if decide (c = i.1) = b then (1 : ℝ)
            else 0) * F (cond b (Sum.inl c) (Sum.inr ())) = 1 / n * F (Sum.inr ())
              + if c = i.1 then 1 / n * (F (Sum.inl i.1) - F (Sum.inr ())) else 0 := fun c => by
          rw [Fintype.sum_bool]
          by_cases h : c = i.1
          · simp [h]
            ring
          · simp [h]
        refine e1.trans (Eq.symm ((Finset.sum_congr rfl fun c _ => e2 c).trans ?_))
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        simp only [Finset.mem_univ, ite_true]
        field_simp
        ring
      · show Real.logb 2 (Fintype.card Bool) = 1
        rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two]
    have e := either_mean hX.toAxiomsShared hm (ok_freeChoice (Fin n)) ok1 c0 c1
    rw [sureWorld_of hX.toAxiomsShared, mul_zero, Real.rpow_zero, hX.freeChoice_eq,
      Fintype.card_fin, two_rpow_mul_logb n0] at e
    have h1 : (2 : ℝ) ^ (l * X ((freeChoice (Fin n)).either (1 / n) (sure 1 0))) ≤ 2 ^ l :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
    rw [e] at h1
    have h2 : 1 / (n : ℝ) * (n : ℝ) ^ l = (n : ℝ) ^ (l - 1) := by
      rw [Real.rpow_sub_one n0.ne']
      ring
    rw [h2] at h1
    linarith
  have lim := (tendsto_rpow_atTop (sub_pos.2 hl)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, h1, h2⟩ := ((lim.eventually_gt_atTop ((2 : ℝ) ^ l)).and
    (Filter.eventually_ge_atTop 2)).exists
  exact (key n h2).not_gt h1

end GoalFree

end SafeAgents
