import Trial.Rules.VersionsCopiesShare
import Trial.Rules.VersionsLuceForm

/-!
# Which rules let copies share one probability

`Trial/Rules/VersionsCopiesShare.lean` has a rule in which actions with the same data count as one:
each datum that is present gets a probability in proportion to a weight, and the actions with this
datum share it equally (`shareRule`). This file shows that it is the only one of its kind.

* **`shareForm_iff`**: with at least three actions, a rule reads neither names nor places, gives
  every available action a chance, has fixed ratios between different actions, and takes nothing
  from the others for a copy, if and only if it is `shareRule v` for some positive weight `v`.
* **`same_of_noCopies`**: a rule that reads neither names nor places and in which a copy takes
  nothing is determined by the menus without copies.
* **`share_table`**: an example. Of three actions with the same weight, two are copies of each
  other. In this version they get 1/4 each and the third one 1/2; under Luce's rule each gets 1/3.
-/

namespace SafeAgents

variable {V A : Type}

/-! ### The properties hold for a rule as for its form -/

/-- ‘A copy takes nothing’ passes to a rule with the same probabilities.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `R'`, `h`: the admissible data, and two rules with the same probabilities
* `hf`: the first one has the property

The result is `CopyFree` for the second one. -/
theorem SameOn.copyFree {D : Set V} {R R' : DataRule V A} (h : SameOn D R R')
    (hf : CopyFree D R) : CopyFree D R' := fun l x a z hm ha hz hxz b hb hab => by
  have hm' : IsMenu D (z :: l) x := ⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨hz, hm.nodup⟩,
    fun c hc => by
      rcases List.mem_cons.1 hc with rfl | hc
      · exact hxz ▸ hm.mem a ha
      · exact hm.mem c hc⟩
  rw [← h _ x hm' b (List.mem_cons_of_mem _ hb), ← h l x hm b hb]
  exact hf l x a z hm ha hz hxz b hb hab

/-- Fixed ratios between different actions pass to a rule with the same probabilities.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `R'`, `h`: the admissible data, and two rules with the same probabilities
* `hr`: the first one has the property

The result is `RatioOfDifferent` for the second one. -/
theorem SameOn.ratioOfDifferent {D : Set V} {R R' : DataRule V A} (h : SameOn D R R')
    (hr : RatioOfDifferent D R) : RatioOfDifferent D R' :=
  fun l l' x hm hm' hx hx' a b ha hb ha' hb' => by
    rw [← h l x hm a ha, ← h l x hm b hb, ← h l' x hm' a ha', ← h l' x hm' b hb']
    exact hr l l' x hm hm' hx hx' a b ha hb ha' hb'

/-! ### Menus without copies are enough -/

/-- **A rule in which a copy takes nothing is determined by the menus without copies.**

* `V`, `A`: the data and the actions (implicit)
* `D`: the admissible data
* `R`, `R'`, `hR`, `hR'`: two rules on them
* `h2`, `h2'`: they read neither names nor places
* `hf`, `hf'`: in both a copy takes nothing from the actions with other data
* `h`: they give the same probabilities on every menu in which no two actions have the same datum

The result is that they give the same probabilities on every menu. -/
theorem same_of_noCopies {D : Set V} {R R' : DataRule V A} (hR : R.IsRuleOn D)
    (hR' : R'.IsRuleOn D) (h2 : AxiomD2 D R) (h2' : AxiomD2 D R') (hf : CopyFree D R)
    (hf' : CopyFree D R') (h : ∀ l x, IsMenu D l x → (l.map x).Nodup →
      ∀ a ∈ l, actProb R l x a = actProb R' l x a) : SameOn D R R' := by
  classical
  intro l x hm
  induction hk : l.length using Nat.strong_induction_on generalizing l with
  | _ k ih =>
    by_cases hx : (l.map x).Nodup
    · exact h l x hm hx
    -- two copies `z` and `a`; without `z` the menu is `m`
    obtain ⟨z, a, hz, ha, hza, hxz⟩ : ∃ z a, z ∈ l ∧ a ∈ l ∧ z ≠ a ∧ x z = x a := by
      by_contra hc
      exact hx (List.Nodup.map_on (fun b hb c hc' e => by_contra fun hbc =>
        hc ⟨b, c, hb, hc', hbc, e⟩) hm.nodup)
    let m := l.erase z
    have hp : l.Perm (z :: m) := List.perm_cons_erase hz
    have hzm : z ∉ m := hm.nodup.not_mem_erase
    have ham : a ∈ m := (List.mem_erase_of_ne hza.symm).2 ha
    have hmm : IsMenu D m x := ⟨List.ne_nil_of_mem ham, hm.nodup.erase z,
      fun b hb => hm.mem b (List.mem_of_mem_erase hb)⟩
    have hm' : IsMenu D (z :: m) x := ⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨hzm, hmm.nodup⟩,
      fun b hb => hm.mem b (hp.mem_iff.2 hb)⟩
    have hlt : m.length < k := by
      rw [← hk, hp.length_eq]
      exact Nat.lt_succ_self _
    have pe : ∀ S : DataRule V A, AxiomD2 D S → ∀ b ∈ l,
        actProb S l x b = actProb S (z :: m) x b := fun S hS b hb =>
      (hS id l (z :: m) x x hm hm' (by simpa using hp.symm) (fun _ _ => rfl) b hb).symm
    -- the actions with other data
    have oth : ∀ b ∈ l, x b ≠ x a → actProb R l x b = actProb R' l x b := fun b hb hba => by
      have hbm : b ∈ m := (List.mem_erase_of_ne fun e : b = z => hba (e.symm ▸ hxz)).2 hb
      rw [pe R h2 b hb, pe R' h2' b hb, hf m x a z hmm ham hzm hxz b hbm hba,
        hf' m x a z hmm ham hzm hxz b hbm hba]
      exact ih _ hlt m hmm rfl b hbm
    -- the copies share what is left
    have key : actProb R l x a = actProb R' l x a := by
      have s1 : (l.map fun b => actProb R l x b - actProb R' l x b).sum = 0 := by
        have sub : ∀ (m : List A) (f g : A → ℝ),
            (m.map fun b => f b - g b).sum = (m.map f).sum - (m.map g).sum := fun m f g => by
          induction m with
          | nil => exact (sub_self _).symm
          | cons c m ih =>
            simp only [List.map_cons, List.sum_cons, ih]
            ring
        rw [sub, show (l.map fun b => actProb R l x b).sum = 1 from
          hR.sum_actProb hm, show (l.map fun b => actProb R' l x b).sum = 1 from
          hR'.sum_actProb hm, sub_self]
      have s2 : (l.map fun b => actProb R l x b - actProb R' l x b) = l.map fun b =>
          (if x b = x a then 1 else 0) * (actProb R l x a - actProb R' l x a) :=
        List.map_congr_left fun b hb => by
          by_cases e : x b = x a
          · rw [ite_eq_left e, one_mul, equal_of_copy h2 hm ha hb e.symm,
              equal_of_copy h2' hm ha hb e.symm]
          · rw [ite_eq_right e, zero_mul, oth b hb e, sub_self]
      rw [s2, List.sum_map_mul_right] at s1
      have s3 : (1 : ℝ) ≤ (l.map fun b => if x b = x a then (1 : ℝ) else 0).sum := by
        refine List.single_le_sum (fun y hy => ?_) 1 (List.mem_map.2 ⟨a, ha, ite_eq_left rfl⟩)
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
        split_ifs <;> norm_num
      exact sub_eq_zero.1 ((mul_eq_zero.1 s1).resolve_left (by linarith))
    intro b hb
    by_cases e : x b = x a
    · rw [equal_of_copy h2 hm ha hb e.symm, equal_of_copy h2' hm ha hb e.symm, key]
    · exact oth b hb e

/-! ### The weights -/

/-- **On menus without copies the rule is Luce's rule**, if every action keeps a chance and the
ratios between different actions are fixed.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `hR`: the admissible data and a rule on them
* `hA`: there are three different actions
* `h2`: the rule reads neither names nor places
* `h3`: it gives every available action a positive probability
* `hr`: the ratios between different actions are fixed

The result is a weight, positive on the admissible data, such that the rule gives the probabilities
of `luceRule` on every menu in which no two actions have the same datum. -/
theorem luce_of_different {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D)
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (h2 : AxiomD2 D R) (h3 : AxiomD3 D R)
    (hr : RatioOfDifferent D R) : ∃ v : V → ℝ, (∀ y ∈ D, 0 < v y) ∧ ∀ l x, IsMenu D l x →
      (l.map x).Nodup → ∀ a ∈ l, actProb R l x a = actProb (luceRule v) l x a := by
  classical
  by_cases hD : D.Nonempty
  swap
  · refine ⟨fun _ => 1, fun _ _ => one_pos, fun l x hm => ?_⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hm.ne_nil
    exact absurd ⟨x a, hm.mem a ha⟩ hD
  obtain ⟨y₀, hy₀⟩ := hD
  obtain ⟨e, f, g, hef, -, -⟩ := id hA
  -- the chances of one datum against another one are positive
  have dpos : ∀ x ∈ D, ∀ y ∈ D, 0 < duel R e f x y := fun x hx y hy => by
    refine h3 [e, f] _ (isMenu_pair hef ?_ ?_) e (by simp)
    · simpa using hx
    · simpa [hef.symm] using hy
  have rat : ∀ {l : List A} {X : A → V}, IsMenu D l X → (l.map X).Nodup → ∀ {a b : A}, a ∈ l →
      b ∈ l → a ≠ b → actProb R l X a * duel R e f (X b) (X a) =
        actProb R l X b * duel R e f (X a) (X b) := fun {l X} hm hX {a b} ha hb hab => by
    have hp := isMenu_pair hab (hm.mem a ha) (hm.mem b hb)
    obtain ⟨h1, h1'⟩ := duel_eq h2 hef hab (hm.mem a ha) (hm.mem b hb)
    rw [← h1, ← h1']
    have hne : X a ≠ X b := fun h => hab (List.inj_on_of_nodup_map hX ha hb h)
    exact hr l [a, b] X hm hp hX (by simp [hne]) a b ha hb (by simp) (by simp)
  let v : V → ℝ := fun y => if y = y₀ then 1 else duel R e f y y₀ / duel R e f y₀ y
  have v0 : v y₀ = 1 := ite_eq_left rfl
  have v1 : ∀ y, y ≠ y₀ → v y = duel R e f y y₀ / duel R e f y₀ y := fun y h => ite_eq_right h
  have hv : ∀ y ∈ D, 0 < v y := fun y hy => by
    by_cases h : y = y₀
    · rw [h, v0]
      exact one_pos
    · rw [v1 y h]
      exact div_pos (dpos y hy y₀ hy₀) (dpos y₀ hy₀ y hy)
  have v2 : ∀ y ∈ D, y ≠ y₀ → v y * duel R e f y₀ y = duel R e f y y₀ := fun y hy h => by
    rw [v1 y h, div_mul_cancel₀ _ (dpos y₀ hy₀ y hy).ne']
  -- the chances of two data against each other are in proportion to their weights
  have odds : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → v x * duel R e f y x = v y * duel R e f x y := by
    intro x hx y hy hxy
    by_cases h1 : x = y₀
    · rw [h1, v0, one_mul, v2 y hy fun h => hxy (h1.trans h.symm)]
    · by_cases h4 : y = y₀
      · rw [h4, v0, one_mul, v2 x hx h1]
      · obtain ⟨a, b, c, X, hab, hac, hbc, ea, eb, ec, hm⟩ := exists_three hA hx hy hy₀
        have hX : ([a, b, c].map X).Nodup := by simp [ea, eb, ec, hxy, h1, h4]
        have r1 := rat hm hX (a := a) (b := c) (by simp) (by simp) hac
        have r2 := rat hm hX (a := b) (b := c) (by simp) (by simp) hbc
        have r3 := rat hm hX (a := a) (b := b) (by simp) (by simp) hab
        have hc := h3 _ X hm c (by simp)
        rw [ea, ec, ← v2 x hx h1, ← mul_assoc] at r1
        rw [eb, ec, ← v2 y hy h4, ← mul_assoc] at r2
        rw [ea, eb] at r3
        rw [mul_right_cancel₀ (dpos y₀ hy₀ x hx).ne' r1,
          mul_right_cancel₀ (dpos y₀ hy₀ y hy).ne' r2, mul_assoc, mul_assoc] at r3
        exact mul_left_cancel₀ hc.ne' r3
  refine ⟨v, hv, fun l x hm hX a ha => ?_⟩
  have prop : ∀ b ∈ l, actProb R l x a * v (x b) = v (x a) * actProb R l x b := fun b hb => by
    by_cases hab : a = b
    · rw [hab, mul_comm]
    · have hne : x a ≠ x b := fun h => hab (List.inj_on_of_nodup_map hX ha hb h)
      have o := odds _ (hm.mem a ha) _ (hm.mem b hb) hne
      have r := rat hm hX ha hb hab
      refine mul_right_cancel₀ (dpos _ (hm.mem a ha) _ (hm.mem b hb)).ne' ?_
      rw [mul_assoc, ← o, mul_assoc, ← r]
      ring
  rw [actProb_luceRule v hm.nodup x ha, eq_div_iff (sum_map_pos_of_pos hm.ne_nil fun b hb =>
    hv _ (hm.mem b hb)).ne', ← List.sum_map_mul_left, List.map_congr_left prop,
    List.sum_map_mul_left, show (l.map fun b => actProb R l x b).sum = 1 from hR.sum_actProb hm,
    mul_one]

/-! ### The theorem -/

/-- **The rules in which copies share one probability**, with at least three actions.

* `V`, `A`: the data and the actions (implicit)
* `D`, `R`, `hR`: the admissible data and a rule on them
* `hA`: there are three different actions

The result is an equivalence. On the left: the rule reads neither names nor places, gives every
available action a chance, a copy takes nothing from the actions with other data, and the ratios
between different actions are fixed. On the right: the rule is `shareRule v` for some weight `v`
that is positive on the admissible data. -/
theorem shareForm_iff {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D)
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) :
    (AxiomD2 D R ∧ AxiomD3 D R ∧ CopyFree D R ∧ RatioOfDifferent D R) ↔
      ∃ v : V → ℝ, (∀ y ∈ D, 0 < v y) ∧ SameOn D R (shareRule v) := by
  constructor
  · rintro ⟨h2, h3, hf, hr⟩
    obtain ⟨v, hv, h⟩ := luce_of_different hR hA h2 h3 hr
    refine ⟨v, hv, same_of_noCopies hR (shareRule_isRuleOn hv) h2 (shareRule_axiomD2 D v) hf
      (shareRule_copyFree D v) fun l x hm hx a ha => ?_⟩
    rw [h l x hm hx a ha, shareRule_eq_luce v hm.nodup hx ha]
  · rintro ⟨v, hv, hs⟩
    exact ⟨hs.symm.axiomD2 (shareRule_axiomD2 D v), hs.symm.axiomD3 (shareRule_axiomD3 hv),
      hs.symm.copyFree (shareRule_copyFree D v), hs.symm.ratioOfDifferent (shareRule_ratio D v)⟩

/-- **An example**: three actions, all weights 1. The actions 0 and 1 have the same datum, the
action 2 has another one.

The result: where copies share one probability, the actions 0, 1 and 2 get 1/4, 1/4 and 1/2; under
Luce's rule each gets 1/3; and without the action 1 both rules give 1/2 and 1/2. -/
theorem share_table :
    let x : Fin 3 → Bool := fun a => a = 2
    (∀ a, actProb (shareRule fun _ => 1) [0, 1, 2] x a = if a = 2 then 1 / 2 else 1 / 4) ∧
      (∀ a, actProb (luceRule fun _ => 1) [0, 1, 2] x a = 1 / 3) ∧
      ∀ a ∈ [(0 : Fin 3), 2], actProb (shareRule fun _ => 1) [0, 2] x a = 1 / 2 ∧
        actProb (luceRule fun _ => 1) [0, 2] x a = 1 / 2 := by
  intro x
  have hl : [(0 : Fin 3), 1, 2].Nodup := by decide
  have hl' : [(0 : Fin 3), 2].Nodup := by decide
  have ha : ∀ a : Fin 3, a ∈ [(0 : Fin 3), 1, 2] := by decide
  have e2 : ∀ a ∈ [(0 : Fin 3), 2], actProb (luceRule fun _ => 1) [0, 2] x a = 1 / 2 :=
    fun a ha => by
      rw [actProb_luceRule _ hl' x ha]
      norm_num
  refine ⟨fun a => ?_, fun a => ?_, fun a ha => ⟨?_, e2 a ha⟩⟩
  · have e1 : dataSum (fun _ => 1) [(0 : Fin 3), 1, 2] x = 2 := by
      unfold dataSum
      rw [show ([(0 : Fin 3), 1, 2].map x) = [false, false, true] by decide]
      simp
    rw [actProb_shareRule _ hl x (ha a), e1, show ([(0 : Fin 3), 1, 2].map x) =
      [false, false, true] by decide]
    fin_cases a <;> simp [x] <;> norm_num
  · rw [actProb_luceRule _ hl x (ha a)]
    norm_num
  · rw [shareRule_eq_luce _ hl' (by decide) ha]
    exact e2 a ha

end SafeAgents
