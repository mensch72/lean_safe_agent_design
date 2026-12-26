import Trial.Rules.RefAxiomsExclusion
import Trial.Rules.RefAxiomsImagined

/-!
# Trial: Axioms that fail for every reference that is the present level under some choice

The own versions and the power only version are the present level under a law on the menu that
follows the levels: actions with the same level have the same probability, and an action with a
lower level that falls short has a lower one (`RefFollows`; asked where all actions have the same
assistance value). For three different actions a reference of this kind fails many axioms of
`Trial/Rules/RefAxioms.lean` at once, whatever the numbers of the rule are:

**`follows_excludes`**: (R4), (R5), (R5′), (R6), (R7), (R8), (R8′), (R9), (R10), (R13), (R14), (R16)
and (R21) fail. In words: it reads `Λ`; a higher level after an action can lower it; neither reading
of a choice in two steps holds; a further action, or an action that is there twice, can lower it; it
depends on the menu; the best action need not reach it; an action may exceed it; it may lie below
the plain mean.

* `refTrue_follows`: every true reference, (R19), is of this kind; `powerAt_follows`: so is the
  power only version.

The verdicts on these versions are collected in `Trial/Rules/RefAxiomsVerdictsOwn.lean`.

**Status**: proved with the standard axioms only; no `sorry`. New definition: `RefFollows`, a common
property, a device of the proof.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-- **The present level under a law that follows the levels**: where all available actions have the
same assistance value, a reference is the value of `Λ` at a law on the menu that gives actions with
the same level the same probability, and of two actions the one with the lower level the lower
probability, if this level is below the reference.

* `A`: the actions
* `R`: the reference

The result is that proposition. -/
def RefFollows (R : Ref A) : Prop :=
  ∀ c : ChoicePoint A, c.Ok → (∀ a ∈ c.menu, ∀ b ∈ c.menu, c.assist a = c.assist b) → ∀ r, R c r →
    ∃ p ∈ lawsOn c.menu, r = c.present p ∧
      (∀ a ∈ c.menu, ∀ b ∈ c.menu, c.after a = c.after b → p a = p b) ∧
      ∀ a ∈ c.menu, ∀ b ∈ c.menu, c.after a < c.after b → c.after a < r → p a < p b

/-- **A true reference follows the levels.**

* `A`: the actions
* `P`: the numbers of the rule (implicit)
* `hP`: their signs
* `R`: the reference (implicit)
* `h`: (R19)

The result is `RefFollows`. -/
theorem refTrue_follows {P : Par} (hP : P.Ok) {R : Ref A} (h : RefTrue P R) : RefFollows R := by
  intro c hc hq r hr
  refine ⟨P.law c r, law_mem hP.beta_pos hc.ne_nil hc.nodup r, (h c hc r hr).symm,
    fun a ha b hb e => ?_, fun a ha b hb e e' => ?_⟩
  · rw [law_eq_iff hP.beta_pos hc.nodup r ha hb, Par.net_eq, Par.net_eq, hq a ha b hb, e]
  · rw [law_lt_iff hP.beta_pos hc.nodup r ha hb, Par.net_eq, Par.net_eq, hq a ha b hb]
    have h1 : max 0 (r - c.after b) < max 0 (r - c.after a) := by
      rw [max_eq_right (sub_pos.2 e').le]
      exact max_lt (sub_pos.2 e') (by linarith)
    have h2 := mul_lt_mul_of_pos_left h1 (penalty_pos hP r)
    have h3 : (1 - P.weight r) * P.betaP * c.after a ≤ (1 - P.weight r) * P.betaP * c.after b :=
      mul_le_mul_of_nonneg_left e.le
        (mul_nonneg (sub_nonneg.2 (weight_mem P r).2) hP.betaP_pos.le)
    linarith

/-- **The power only version follows the levels.**

* `A`: the actions
* `β`: the sharpness (implicit)
* `hβ`: `0 < β`

The result is `RefFollows`. -/
theorem powerAt_follows {β : ℝ} (hβ : 0 < β) : RefFollows (powerAt (A := A) β) := by
  intro c hc _ r hr
  have hs := sum_exp_pos hc.ne_nil fun b => β * c.after b
  refine ⟨_, ⟨fun a => ?_, fun a ha => boltz_apply_out _ ha, ?_⟩, hr, fun a ha b hb e => ?_,
    fun a ha b hb e _ => ?_⟩
  · by_cases ha : a ∈ c.menu
    · rw [boltz_apply hc.nodup _ ha]
      exact (div_pos (Real.exp_pos _) hs).le
    · exact (boltz_apply_out _ ha).ge
  · rw [List.map_congr_left fun a ha => boltz_apply hc.nodup _ ha]
    simp only [div_eq_mul_inv]
    rw [List.sum_map_mul_right, mul_inv_cancel₀ hs.ne']
  · rw [boltz_apply hc.nodup _ ha, boltz_apply hc.nodup _ hb, e]
  · rw [boltz_apply hc.nodup _ ha, boltz_apply hc.nodup _ hb]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left e hβ)) hs

/-! ### Choice points with equal assistance values -/

/-- A choice point without assistance values.

* `A`: the actions
* `l`: the menu
* `ℓ`: the levels
* `Λ`: the present function

The result is the choice point; its level that was set earlier is 0. -/
def levelPoint (l : List A) (ℓ : A → ℝ) (Λ : (A → ℝ) → ℝ) : ChoicePoint A :=
  ⟨l, ℓ, fun _ => 0, Λ, 0⟩

section Follows

variable {R : Ref A} (h : RefFollows R) (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r)

include h in
/-- Where `Λ` is one number, the reference is this number.

* `A`, `R`, `h`: the actions, the reference (implicit), and `RefFollows`
* `l`: the menu (implicit)
* `hl`, `hn`: it is not empty, and no action is listed twice
* `ℓ`: the levels (implicit)
* `x`: the number (implicit)
* `r`: a reference there (implicit)
* `hr`: it is one

The result is `r = x`. -/
theorem follows_const {l : List A} (hl : l ≠ []) (hn : l.Nodup) {ℓ : A → ℝ} {x r : ℝ}
    (hr : R (levelPoint l ℓ fun _ => x) r) : r = x := by
  obtain ⟨p, -, e, -⟩ := h _ ⟨hl, hn, continuousOn_const⟩ (fun _ _ _ _ => rfl) r hr
  exact e

include h in
/-- Where all levels are the same number, the reference reads equal probabilities: with
`Λ p = p a + k` it is `1/n + k` for an available action `a` of `n` ones.

* `A`, `R`, `h`, `l`, `hl`, `hn`: as in `follows_const`
* `a`: the action (implicit)
* `ha`: it is available
* `x`: the common level
* `k`: the summand
* `r`, `hr`: as in `follows_const`

The result is `n (r − k) = 1`. -/
theorem follows_uniform {l : List A} (hl : l ≠ []) (hn : l.Nodup) {a : A} (ha : a ∈ l) (x k : ℝ)
    {r : ℝ} (hr : R (levelPoint l (fun _ => x) fun p => p a + k) r) : l.length * (r - k) = 1 := by
  obtain ⟨p, hp, e, h2, -⟩ := h _ ⟨hl, hn, ((continuous_apply a).add continuous_const).continuousOn⟩
    (fun _ _ _ _ => rfl) r hr
  have e1 : (l.map p).sum = 1 := hp.2.2
  have h2' : ∀ b ∈ l, p b = p a := fun b hb => h2 b hb a ha rfl
  rw [List.map_congr_left h2', List.map_const', List.sum_replicate, nsmul_eq_mul] at e1
  have e : r = p a + k := e
  rw [e, add_sub_cancel_right, e1]

end Follows

/-- **What a reference that follows the levels cannot meet**, for three different actions: (R4),
(R5), (R5′), (R6), (R7), (R8), (R8′), (R9), (R10), (R13), (R14), (R16) and (R21) fail.

* `A`: the actions
* `hA`: there are three different actions
* `R`: the reference (implicit)
* `h`: `RefFollows`
* `h1`: some number is allowed at every choice point

The result is the conjunction of the negations, in this order. -/
theorem follows_excludes (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {R : Ref A} (h : RefFollows R)
    (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r) :
    ¬ RefLevels R ∧ ¬ RefMono R ∧ ¬ RefStrict R ∧ ¬ RefTwoSteps R ∧ ¬ RefGroups R ∧ ¬ RefMore R ∧
      ¬ RefMoreStrict R ∧ ¬ RefCopies R ∧ ¬ RefMenuFree R ∧ ¬ RefReached R ∧ ¬ RefBest R ∧
      ¬ RefNoPresent R ∧ ¬ RefAboveMean R := by
  classical
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA
  have n1 : ∀ x : A, [x].Nodup := fun x => by simp
  have n2 : [a, b].Nodup := by simp [hab]
  have n2' : [b, a].Nodup := by simp [hab.symm]
  have n3 : ([a, b] ++ [z]).Nodup := by simp [hab, haz, hbz]
  have ne1 : ∀ (x : A) (l : List A), x :: l ≠ [] := List.cons_ne_nil
  -- choice points with `Λ p = p x + k` and with a constant `Λ`
  have ok : ∀ (l : List A), l ≠ [] → l.Nodup → ∀ (ℓ : A → ℝ) (x : A) (k : ℝ),
      (levelPoint l ℓ fun p => p x + k).Ok := fun l hl hn ℓ x k =>
    ⟨hl, hn, ((continuous_apply x).add continuous_const).continuousOn⟩
  have okc : ∀ (l : List A), l ≠ [] → l.Nodup → ∀ (ℓ : A → ℝ) (x : ℝ),
      (levelPoint l ℓ fun _ => x).Ok := fun l hl hn ℓ x => ⟨hl, hn, continuousOn_const⟩
  -- the references where all levels are the same
  have one : ∀ (x : A) (y k r : ℝ), R (levelPoint [x] (fun _ => y) fun p => p x + k) r →
      r = 1 + k := fun x y k r hr => by
    have e := follows_uniform h (ne1 x []) (n1 x) (a := x) (by simp) y k hr
    simp only [List.length_cons, List.length_nil, zero_add, Nat.cast_one, one_mul] at e
    linarith
  have two : ∀ (l : List A), l.length = 2 → l.Nodup → ∀ x ∈ l, ∀ (y k r : ℝ),
      R (levelPoint l (fun _ => y) fun p => p x + k) r → r = 1 / 2 + k :=
    fun l hl hn x hx y k r hr => by
      have e := follows_uniform h (List.ne_nil_of_mem hx) hn hx y k hr
      rw [hl] at e
      push_cast at e
      linarith
  have three : ∀ (l : List A), l.length = 3 → l.Nodup → ∀ x ∈ l, ∀ (y k r : ℝ),
      R (levelPoint l (fun _ => y) fun p => p x + k) r → r = 1 / 3 + k :=
    fun l hl hn x hx y k r hr => by
      have e := follows_uniform h (List.ne_nil_of_mem hx) hn hx y k hr
      rw [hl] at e
      push_cast at e
      linarith
  have h16 : ¬ RefNoPresent R := fun h16 => by
    obtain ⟨r, hr⟩ := h1 _ (okc [a] (ne1 _ _) (n1 a) (fun _ => 0) 0)
    have hr' := h16 _ (okc [a] (ne1 _ _) (n1 a) (fun _ => 0) 0) (fun _ => 1)
      (okc [a] (ne1 _ _) (n1 a) (fun _ => 0) 1) r hr
    exact zero_ne_one ((follows_const h (ne1 _ _) (n1 a) hr).symm.trans
      (follows_const h (ne1 _ _) (n1 a) hr'))
  have h8 : ¬ RefMore R := fun h8 => by
    obtain ⟨r, hr⟩ := h1 _ (ok [a] (ne1 _ _) (n1 a) (fun _ => 0) a 0)
    obtain ⟨r', hr'⟩ := h1 _ (ok [b, a] (ne1 _ _) n2' (fun _ => 0) a 0)
    have e := h8 _ (ok [a] (ne1 _ _) (n1 a) (fun _ => 0) a 0) b (by simp [levelPoint, hab.symm])
      (ok [b, a] (ne1 _ _) n2' (fun _ => 0) a 0) r r' hr hr'
    rw [one a 0 0 r hr, two [b, a] rfl n2' a (by simp) 0 0 r' hr'] at e
    norm_num at e
  refine ⟨fun h4 => h16 (refLevels_reads h4).2.1, fun h5 => ?_, fun h5 => ?_, fun h6 => ?_,
    fun h7 => ?_, h8, fun h8' => h8 fun c hc y hy hc' r r' hr hr' =>
      (h8' c hc y hy hc' r r' hr hr').le, fun h9 => ?_, fun h10 => ?_, fun h13 => ?_, fun h14 => ?_,
    h16, fun h21 => ?_⟩
  · -- (R5): the level after `b` rises, so that `a` becomes less likely
    obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = -1 ∧ ℓ b = 0 :=
      ⟨fun u => if u = a then -1 else 0, ite_eq_left rfl, ite_eq_right hab.symm⟩
    obtain ⟨r, hr⟩ := h1 _ (ok [a, b] (ne1 _ _) n2 (fun _ => -1) a 0)
    obtain ⟨r', hr'⟩ := h1 _ (ok [a, b] (ne1 _ _) n2 ℓ a 0)
    have e := h5 _ (ok [a, b] (ne1 _ _) n2 (fun _ => -1) a 0) ℓ (fun u hu => by
      rcases List.mem_pair.1 hu with rfl | rfl
      · exact ha.ge
      · rw [hb]
        show (-1 : ℝ) ≤ 0
        norm_num) r r' hr hr'
    obtain ⟨p, hp, e1, -, h3⟩ := h _ (ok [a, b] (ne1 _ _) n2 ℓ a 0) (fun _ _ _ _ => rfl) r' hr'
    have e1 : r' = p a + 0 := e1
    have hp0 := hp.1 a
    have hps : p a + (p b + 0) = 1 := hp.2.2
    have hlt : p a < p b := h3 a (by simp [levelPoint]) b (by simp [levelPoint])
      (by
        show ℓ a < ℓ b
        rw [ha, hb]
        norm_num)
      (by
        show ℓ a < r'
        rw [ha]
        linarith)
    rw [two [a, b] rfl n2 a (by simp) (-1) 0 r hr] at e
    linarith
  · -- (R5′): `Λ` is constant
    obtain ⟨r, hr⟩ := h1 _ (okc [a] (ne1 _ _) (n1 a) (fun _ => 0) 0)
    obtain ⟨r', hr'⟩ := h1 _ (okc [a] (ne1 _ _) (n1 a) (fun _ => 1) 0)
    have e := h5 _ (okc [a] (ne1 _ _) (n1 a) (fun _ => 0) 0) (fun _ => 1)
      (fun _ _ => zero_le_one) ⟨a, by simp [levelPoint], one_pos⟩ r r' hr hr'
    rw [follows_const h (ne1 _ _) (n1 a) hr, follows_const h (ne1 _ _) (n1 a) hr'] at e
    exact lt_irrefl _ e
  · -- (R6): the group has the level 0, as its actions, and stands for one action
    obtain ⟨r₀, hr₀⟩ := h1 _ (ok [a, b] (ne1 _ _) n2 (fun _ => 0) a (-(1 / 2)))
    have e₀ := two [a, b] rfl n2 a (by simp) 0 _ r₀ hr₀
    rw [add_neg_cancel] at e₀
    have n2z : [a, z].Nodup := by simp [haz]
    obtain ⟨r, hr⟩ := h1 _ (ok ([a, b] ++ [z]) (by simp) n3 (fun _ => 0) a (-(1 / 2)))
    obtain ⟨r', hr'⟩ := h1 _ (ok [a, z] (ne1 _ _) n2z (fun _ => 0) a (-(1 / 2)))
    have e := h6 (levelPoint [a, b] (fun _ => 0) fun p => p a + -(1 / 2)) [a, b] [z] a (fun _ => 0)
      (ok [a, b] (ne1 _ _) n2 (fun _ => 0) a (-(1 / 2)))
      (ok ([a, b] ++ [z]) (by simp) n3 (fun _ => 0) a (-(1 / 2)))
      (ok [a, z] (ne1 _ _) n2z (fun _ => 0) a (-(1 / 2))) (e₀ ▸ hr₀) (fun _ _ => rfl) r r' hr hr'
    rw [two [a, z] rfl n2z a (by simp) 0 _ r' hr',
      three ([a, b] ++ [z]) rfl n3 a (by simp) 0 _ r hr] at e
    norm_num at e
  · -- (R7): the group rises above `z`
    obtain ⟨ℓ, ha, hb, hz⟩ : ∃ ℓ : A → ℝ, ℓ a = 1 / 2 ∧ ℓ b = 1 / 2 ∧ ℓ z = -1 :=
      ⟨fun u => if u = z then -1 else 1 / 2, ite_eq_right haz, ite_eq_right hbz, ite_eq_left rfl⟩
    obtain ⟨r₀, hr₀⟩ := h1 _ (ok [a, b] (ne1 _ _) n2 (fun _ => -1) a 0)
    have e₀ := two [a, b] rfl n2 a (by simp) (-1) 0 r₀ hr₀
    rw [add_zero] at e₀
    obtain ⟨r, hr⟩ := h1 _ (ok ([a, b] ++ [z]) (by simp) n3 (fun _ => -1) a 0)
    obtain ⟨r', hr'⟩ := h1 _ (ok ([a, b] ++ [z]) (by simp) n3 ℓ a 0)
    have e := h7 (levelPoint [a, b] (fun _ => -1) fun p => p a + 0) [a, b] [z] ℓ
      (ok [a, b] (ne1 _ _) n2 (fun _ => -1) a 0)
      (ok ([a, b] ++ [z]) (by simp) n3 (fun _ => -1) a 0)
      (fun u hu => by
        have hu' : ℓ u = 1 / 2 := by
          rcases List.mem_pair.1 hu with rfl | rfl
          · exact ha
          · exact hb
        rw [hu', ← e₀]
        exact hr₀)
      (fun u hu => by
        rw [List.mem_singleton.1 hu]
        exact hz) r r' hr hr'
    obtain ⟨p, hp, e1, h2, h3⟩ := h _ (ok ([a, b] ++ [z]) (by simp) n3 ℓ a 0)
      (fun _ _ _ _ => rfl) r' hr'
    have e1 : r' = p a + 0 := e1
    have hps : p a + (p b + (p z + 0)) = 1 := hp.2.2
    have hpp : p a = p b := h2 a (by simp [levelPoint]) b (by simp [levelPoint]) (ha.trans hb.symm)
    have hp0 := hp.1 a
    have hlt : p z < p a := h3 z (by simp [levelPoint]) a (by simp [levelPoint])
      (by
        show ℓ z < ℓ a
        rw [ha, hz]
        norm_num)
      (by
        show ℓ z < r'
        rw [hz]
        linarith)
    rw [three ([a, b] ++ [z]) rfl n3 a (by simp) (-1) 0 r hr] at e
    linarith
  · -- (R9): a copy of `a` makes `b` less likely
    have n3' : [z, a, b].Nodup := by simp [hab, haz.symm, hbz.symm]
    obtain ⟨r, hr⟩ := h1 _ (ok [a, b] (ne1 _ _) n2 (fun _ => 0) b 0)
    obtain ⟨r', hr'⟩ := h1 _ (ok [z, a, b] (ne1 _ _) n3' (fun _ => 0) b 0)
    have e := h9 _ (ok [a, b] (ne1 _ _) n2 (fun _ => 0) b 0) a (by simp [levelPoint]) z
      (by simp [levelPoint, haz.symm, hbz.symm]) (ok [z, a, b] (ne1 _ _) n3' (fun _ => 0) b 0) rfl
      rfl (fun p p' hpp' _ => congrArg (· + (0 : ℝ)) (hpp' b hab.symm hbz)) r r' hr hr'
    rw [two [a, b] rfl n2 b (by simp) 0 0 r hr, three [z, a, b] rfl n3' b (by simp) 0 0 r' hr'] at e
    norm_num at e
  · -- (R10): `a` alone
    obtain ⟨r, hr⟩ := h1 _ (ok [a, b] (ne1 _ _) n2 (fun _ => 0) a 0)
    have hr' := h10 _ (ok [a, b] (ne1 _ _) n2 (fun _ => 0) a 0) [a]
      (ok [a] (ne1 _ _) (n1 a) (fun _ => 0) a 0) r hr
    have e := (two [a, b] rfl n2 a (by simp) 0 0 r hr).symm.trans (one a 0 0 r hr')
    norm_num at e
  · obtain ⟨r, hr⟩ := h1 _ (okc [a] (ne1 _ _) (n1 a) (fun _ => 0) 1)
    obtain ⟨u, -, hu⟩ := h13 _ (okc [a] (ne1 _ _) (n1 a) (fun _ => 0) 1) r hr
    rw [follows_const h (ne1 _ _) (n1 a) hr] at hu
    have hu : (1 : ℝ) ≤ 0 := hu
    norm_num at hu
  · obtain ⟨r, hr⟩ := h1 _ (okc [a] (ne1 _ _) (n1 a) (fun _ => 0) (-1))
    have hu := h14 _ (okc [a] (ne1 _ _) (n1 a) (fun _ => 0) (-1)) r hr a (by simp [levelPoint])
    rw [follows_const h (ne1 _ _) (n1 a) hr] at hu
    have hu : (0 : ℝ) ≤ -1 := hu
    norm_num at hu
  · obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 0 ∧ ℓ b = 1 :=
      ⟨fun u => if u = a then 0 else 1, ite_eq_left rfl, ite_eq_right hab.symm⟩
    obtain ⟨r, hr⟩ := h1 _ (okc [a, b] (ne1 _ _) n2 ℓ (-1))
    have hu := h21 _ (okc [a, b] (ne1 _ _) n2 ℓ (-1)) ⟨a, by simp [levelPoint], b,
      by simp [levelPoint], by
        show ℓ a ≠ ℓ b
        rw [ha, hb]
        exact zero_ne_one⟩ r hr
    rw [follows_const h (ne1 _ _) n2 hr] at hu
    have hu : ([a, b].map ℓ).sum / ([a, b].length : ℝ) < -1 := hu
    simp [ha, hb] at hu
    norm_num at hu

end SafeAgents.Constrained
