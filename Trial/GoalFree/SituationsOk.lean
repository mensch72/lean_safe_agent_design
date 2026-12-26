import Trial.GoalFree.Situations

/-!
# Power without goals: the constructions give situations (trial, for review)

Each construction of `Situations.lean` keeps the laws `Situation.Ok`. These lemmas are used by the
verdicts (`Own.lean`, `Capacity.lean`) and by the characterisation (`Unique.lean`).

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

/-- one sure outcome is a situation.

* `ha`, `hδ`: `0 < a`; `0 ≤ δ`
* `a`: its volume, with `ha`: positive
* `δ`: its delay, with `hδ`: not negative

The result is the property. -/
theorem ok_sure {a δ : ℝ} (ha : 0 < a) (hδ : 0 ≤ δ) : (sure a δ).Ok where
  menu := fun _ => ⟨fun _ => zero_le_one, by
    show ∑ _y : Unit, (1 : ℝ) = 1
    simp⟩
  vol := fun _ => ha
  delay := fun _ => hδ

/-- a change of the outcome that nobody steers gives a situation.

* `[Fintype Ω]`: `Ω` is finite
* `hS`, `hκ`, `h`, `hd`: `S.Ok`; `Pool.IsChannel κ`; `∀ (z : Ω), ∃ y, κ y z ≠ 0`; `∀ (y : S.Out) (z
  : Ω), κ y z ≠ 0 → S.delay y ≤ d z`
* `S`: the situation (implicit), with `hS`: its laws
* `Ω`: the new outcomes, finitely many (implicit)
* `κ`: the channel (implicit), with `hκ`: it is one, and `h`: every new outcome can occur after some
  old one
* `d`: the new delays (implicit), with `hd`: nothing comes earlier

The result is the property. -/
theorem Situation.Ok.noise {S : Situation} (hS : S.Ok) {Ω : Type} [Fintype Ω]
    {κ : S.Out → Ω → ℝ} {d : Ω → ℝ} (hκ : IsChannel κ) (h : ∀ z, ∃ y, κ y z ≠ 0)
    (hd : ∀ y z, κ y z ≠ 0 → S.delay y ≤ d z) : (S.noise κ d).Ok where
  menu := hS.menu.garble hκ.1 hκ.2
  vol := fun z => by
    obtain ⟨y, hy⟩ := h z
    exact Finset.sum_pos' (fun y _ => mul_nonneg (hS.vol y).le (hκ.1 y z))
      ⟨y, Finset.mem_univ y, mul_pos (hS.vol y) (lt_of_le_of_ne (hκ.1 y z) hy.symm)⟩
  delay := fun z => by
    obtain ⟨y, hy⟩ := h z
    exact (hS.delay y).trans (hd y z hy)

/-- further outcomes out of reach leave a situation.

* `[Fintype Ω]`: `Ω` is finite
* `hS`, `hv`, `hd`: `S.Ok`; `∀ (y : Ω), 0 < v y`; `∀ (y : Ω), 0 ≤ d y`
* `S`: the situation (implicit), with `hS`: its laws
* `Ω`: the further outcomes, finitely many (implicit)
* `v`, `d`: their volumes and delays (implicit), with `hv`: positive, `hd`: not negative

The result is the property. -/
theorem Situation.Ok.idle {S : Situation} (hS : S.Ok) {Ω : Type} [Fintype Ω] {v d : Ω → ℝ}
    (hv : ∀ y, 0 < v y) (hd : ∀ y, 0 ≤ d y) : (S.idle v d).Ok where
  menu := fun (i : S.menu.Opt) => ⟨Sum.rec (hS.menu i).1 fun _ => le_rfl, by
    show ∑ y : S.Out ⊕ Ω, Sum.elim (S.menu.law i) (fun _ => 0) y = 1
    rw [Fintype.sum_sum_type]
    simp [(hS.menu i).2]⟩
  vol := Sum.rec hS.vol hv
  delay := Sum.rec hS.delay hd

/-- one situation after the other is a situation.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws

The result is the property. -/
theorem Situation.Ok.andThen {S T : Situation} (hS : S.Ok) (hT : T.Ok) : (S.andThen T).Ok where
  menu := fun (i : S.menu.Opt × (S.Out → T.menu.Opt)) =>
    ⟨fun z => mul_nonneg ((hS.menu i.1).1 _) ((hT.menu (i.2 z.1)).1 _), by
      show ∑ z : S.Out × T.Out, S.menu.law i.1 z.1 * T.menu.law (i.2 z.1) z.2 = 1
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, (hT.menu _).2, mul_one, (hS.menu _).2]⟩
  vol := fun z => mul_pos (hS.vol z.1) (hT.vol z.2)
  delay := fun z => add_nonneg (hS.delay z.1) (hT.delay z.2)

/-- a lot over situations is a situation.

* `[Fintype C]`: `C` is finite
* `h0`, `h1`, `hS`: `∀ (c : C), 0 < γ c`; `∑ c, γ c = 1`; `∀ (c : C), (S c).Ok`
* `C`: the results of the lot, finitely many (implicit)
* `γ`: the chances (implicit), with `h0`: positive, `h1`: of sum 1
* `S`: the situation after each result (implicit), with `hS`: their laws

The result is the property. -/
theorem ok_lot {C : Type} [Fintype C] {γ : C → ℝ} {S : C → Situation} (h0 : ∀ c, 0 < γ c)
    (h1 : ∑ c, γ c = 1) (hS : ∀ c, (S c).Ok) : (lot γ S).Ok where
  menu := fun (f : ∀ c, (S c).menu.Opt) =>
    ⟨fun z => mul_nonneg (h0 _).le (((hS z.1).menu (f z.1)).1 _), by
      show ∑ z : (Σ c, (S c).Out), γ z.1 * (S z.1).menu.law (f z.1) z.2 = 1
      rw [Fintype.sum_sigma]
      simp only [← Finset.mul_sum, ((hS _).menu _).2, mul_one, h1]⟩
  vol := fun z => mul_pos (h0 z.1) ((hS z.1).vol z.2)
  delay := fun z => (hS z.1).delay z.2

/-- the choice between two situations is a situation.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws

The result is the property. -/
theorem Situation.Ok.choice {S T : Situation} (hS : S.Ok) (hT : T.Ok) : (S.choice T).Ok where
  menu := (apart_ok hS.menu hT.menu).1
  vol := Sum.rec hS.vol hT.vol
  delay := Sum.rec hS.delay hT.delay

/-- a fair lot in the place of this choice is a situation.

* `hS`, `hT`: `S.Ok`; `T.Ok`
* `S`, `T`: the two situations (implicit), with `hS`, `hT`: their laws

The result is the property. -/
theorem Situation.Ok.coin {S T : Situation} (hS : S.Ok) (hT : T.Ok) : (S.coin T).Ok where
  menu := fun (i : S.menu.Opt × T.menu.Opt) =>
    ⟨Sum.rec (fun y => div_nonneg ((hS.menu i.1).1 y) zero_le_two)
      fun z => div_nonneg ((hT.menu i.2).1 z) zero_le_two, by
      show ∑ y : S.Out ⊕ T.Out, Sum.elim (fun y => S.menu.law i.1 y / 2)
        (fun z => T.menu.law i.2 z / 2) y = 1
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, ← Finset.sum_div, (hS.menu _).2, (hT.menu _).2]
      norm_num⟩
  vol := Sum.rec hS.vol hT.vol
  delay := Sum.rec hS.delay hT.delay

/-- to forget which case occurred leaves a menu.

* `[Fintype Ω]`: `Ω` is finite
* `hM`: `M.Ok`
* `Ω`: the outcomes, finitely many (implicit)
* `M`: the menu on the outcomes together with the case (implicit), with `hM`: its laws are
  probability laws

The result is the property. -/
theorem ok_forget {Ω : Type} [Fintype Ω] {M : Menu (Ω × Bool)} (hM : M.Ok) : (forget M).Ok :=
  fun (i : M.Opt) => ⟨fun y => show 0 ≤ ∑ b, M.law i (y, b) from
    Finset.sum_nonneg fun b _ => (hM i).1 (y, b), by
    show ∑ y, ∑ b, M.law i (y, b) = 1
    rw [← Fintype.sum_prod_type]
    exact (hM i).2⟩

end GoalFree

end SafeAgents
