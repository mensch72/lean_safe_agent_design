import SafeAgents.Power.DecisionForms

/-!
# When the names of the actions do not matter

A rule of choice gives a law on every menu, from a datum of each action. The axiom (D2) says that
the names of the actions and their order do not matter. With at least three actions it follows from
Luce's axiom (D4) and what one asks of actions with the same datum.

* **`names_of_same`**: if two actions with the same datum always have the same probability, then the
  names do not matter. Some probabilities may be 0;
* **`names_of_order`**: this is so if a better action never has a lower probability (D6);
* **`names_of_strict`**: if a better action always has a higher probability (the strict (D6)), it is
  so as well, for positive probabilities, provided that between two costs there are others and that
  two actions with the same datum have probabilities that do not depend on which datum it is. A
  common shift that changes nothing gives that, and so does a common factor;
* **`luceForm_named`**: positive probabilities (D3) and Luce's axiom alone hold exactly if the
  probabilities are proportional to positive weights that may depend on the action and on its
  datum. This is Luce's theorem without the axiom on names (`exists_weights`,
  `exists_pair_ratio`).

`Trial/Power/DecisionNamesForms.lean` has what follows for the rules of the power law and of the
exponential, and for the rules that read a law through a certainty equivalent.
-/

namespace SafeAgents

variable {A V : Type}

/-- **The ratio of two probabilities depends only on the data of the two actions and on which two
actions they are.**

* `A`, `V`: the actions, and the type of the data (implicit)
* `D`, `R`: the data that are allowed, and the rule (implicit)
* `hR`, `h3`, `h4`: it obeys the laws of a rule, (D3) and (D4)

The result is a function `f` of two actions and two data, such that in every menu with `a` and `b`
the probability of `a` is `f a b` (at the data of `a` and `b`) times the probability of `b`. -/
theorem exists_pair_ratio {D : Set V} {R : DataRule V A} (hR : R.IsRuleOn D)
    (h3 : AxiomD3 D R) (h4 : AxiomD4 D R) :
    ∃ f : A → A → V → V → ℝ, ∀ (a b : A) (l : List A) (x : A → V), a ≠ b →
      IsMenu D l x → a ∈ l → b ∈ l →
        actProb R l x a = f a b (x a) (x b) * actProb R l x b := by
  classical
  refine ⟨fun a b y z => actProb R [a, b] (fun c => if c = a then y else z) a /
    actProb R [a, b] (fun c => if c = a then y else z) b, fun a b l x hab hm ha hb => ?_⟩
  have hp : IsMenu D [a, b] x := isMenu_pair hab (hm.mem a ha) (hm.mem b hb)
  have hx : ∀ c ∈ [a, b], x c = if c = a then x a else x b := fun c hc => by
    rcases List.mem_pair.1 hc with rfl | rfl
    · exact (ite_eq_left rfl).symm
    · exact (ite_eq_right hab.symm).symm
  have hb2 : b ∈ [a, b] := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  have h := h4 l [a, b] x hm hp a b ha hb List.mem_cons_self hb2
  show _ = actProb R [a, b] (fun c => if c = a then x a else x b) a /
    actProb R [a, b] (fun c => if c = a then x a else x b) b * _
  rw [← hR.actProb_congr hp hx a, ← hR.actProb_congr hp hx b, div_mul_eq_mul_div,
    eq_div_iff (h3 _ _ hp b hb2).ne', h, mul_comm]

/-- **Luce's theorem without the axiom on names**, the direction that gives the weights: with at
least three actions, positive probabilities and Luce's axiom give weights that depend on the action
and on its datum.

* `A`, `V`: the actions, and the type of the data (implicit)
* `hA`: there are three different actions
* `D`, `R`: the data that are allowed, and the rule (implicit)
* `hR`, `h3`, `h4`: it obeys the laws of a rule, (D3) and (D4)

The result is a positive weight for each action and each datum; the probabilities are proportional
to it. -/
theorem exists_weights (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {D : Set V} {R : DataRule V A}
    (hR : R.IsRuleOn D) (h3 : AxiomD3 D R) (h4 : AxiomD4 D R) :
    ∃ w : A → V → ℝ, (∀ a, ∀ t ∈ D, 0 < w a t) ∧ ∀ l x, IsMenu D l x → ∀ a ∈ l,
      actProb R l x a = w a (x a) / (l.map fun b => w b (x b)).sum := by
  classical
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ _ => 1, fun _ _ _ => one_pos, fun l x hm a ha => (hm.mem a ha).elim⟩
  obtain ⟨f, hf⟩ := exists_pair_ratio hR h3 h4
  -- menus with two and three given data
  have two : ∀ {a b : A} {y z : V}, a ≠ b → y ∈ D → z ∈ D →
      ∃ x : A → V, IsMenu D [a, b] x ∧ x a = y ∧ x b = z := fun {a b y z} hab hy hz =>
    ⟨fun c => if c = a then y else z,
      isMenu_pair hab ((ite_eq_left rfl).symm ▸ hy) ((ite_eq_right hab.symm).symm ▸ hz),
      ite_eq_left rfl, ite_eq_right hab.symm⟩
  have pos : ∀ {a b : A} {y z : V}, a ≠ b → y ∈ D → z ∈ D → 0 < f a b y z :=
    fun {a b y z} hab hy hz => by
      obtain ⟨x, hm, rfl, rfl⟩ := two hab hy hz
      have h := hf a b _ x hab hm (by simp) (by simp)
      have ha := h3 _ x hm a (by simp)
      rw [h] at ha
      exact (mul_pos_iff_of_pos_right (h3 _ x hm b (by simp))).1 ha
  have inv : ∀ {a b : A} {y z : V}, a ≠ b → y ∈ D → z ∈ D → f a b y z * f b a z y = 1 :=
    fun {a b y z} hab hy hz => by
      obtain ⟨x, hm, rfl, rfl⟩ := two hab hy hz
      have h1 := hf a b _ x hab hm (by simp) (by simp)
      rw [hf b a _ x hab.symm hm (by simp) (by simp), ← mul_assoc] at h1
      exact mul_right_cancel₀ (h3 _ x hm a (by simp)).ne' (h1.symm.trans (one_mul _).symm)
  have coc : ∀ {a b c : A} {y z u : V}, a ≠ b → a ≠ c → b ≠ c → y ∈ D → z ∈ D → u ∈ D →
      f a b y z * f b c z u = f a c y u := fun {a b c y z u} hab hac hbc hy hz hu => by
    let x : A → V := fun w => if w = a then y else if w = b then z else u
    have ea : x a = y := ite_eq_left rfl
    have eb : x b = z := (ite_eq_right hab.symm).trans (ite_eq_left rfl)
    have ec : x c = u := (ite_eq_right hac.symm).trans (ite_eq_right hbc.symm)
    have hm : IsMenu D [a, b, c] x := ⟨List.cons_ne_nil _ _, by simp [hab, hac, hbc],
      fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl
        exacts [ea ▸ hy, eb ▸ hz, ec ▸ hu]⟩
    have h1 := hf a b _ x hab hm (by simp) (by simp)
    rw [hf b c _ x hbc hm (by simp) (by simp), hf a c _ x hac hm (by simp) (by simp), ea, eb, ec,
      ← mul_assoc] at h1
    exact (mul_right_cancel₀ (h3 _ x hm c (by simp)).ne' h1).symm
  have hA' := hA
  obtain ⟨c₀, b₀, -, hcb, -, -⟩ := hA'
  obtain ⟨d, hdb, hdc⟩ := exists_third_action hA b₀ c₀
  -- the weight of an action is its ratio to `c₀` at a fixed datum of `c₀`
  let W : V → ℝ := fun y => f c₀ b₀ y z₀ * f b₀ c₀ z₀ z₀
  have hW : ∀ p, p ≠ c₀ → ∀ y ∈ D, ∀ z ∈ D, f p c₀ y z * W z = f p c₀ y z₀ := by
    intro p hp y hy z hz
    show f p c₀ y z * (f c₀ b₀ z z₀ * f b₀ c₀ z₀ z₀) = _
    by_cases hpb : p = b₀
    · subst hpb
      rw [← coc hdc.symm hcb hdb hz hz₀ hz₀, mul_assoc, coc hdb hdc hcb.symm hz₀ hz₀ hz₀,
        ← mul_assoc, coc hcb.symm hdb.symm hdc.symm hy hz hz₀, coc hdb.symm hcb.symm hdc hy hz₀ hz₀]
    · rw [← mul_assoc, coc hp hpb hcb hy hz hz₀, coc hpb hp hcb.symm hy hz₀ hz₀]
  let w : A → V → ℝ := fun a y => if a = c₀ then W y else f a c₀ y z₀
  have w0 : ∀ y, w c₀ y = W y := fun y => ite_eq_left rfl
  have w1 : ∀ {a}, a ≠ c₀ → ∀ y, w a y = f a c₀ y z₀ := fun h y => ite_eq_right h
  have hw : ∀ a, ∀ t ∈ D, 0 < w a t := fun a t ht => by
    by_cases ha : a = c₀
    · rw [ha, w0]
      exact mul_pos (pos hcb ht hz₀) (pos hcb.symm hz₀ hz₀)
    · rw [w1 ha]
      exact pos ha ht hz₀
  have key : ∀ {p q : A}, p ≠ q → ∀ y ∈ D, ∀ z ∈ D, f p q y z * w q z = w p y := by
    intro p q hpq y hy z hz
    by_cases hq : q = c₀
    · subst hq
      rw [w0, w1 hpq]
      exact hW p hpq y hy z hz
    · rw [w1 hq]
      by_cases hp : p = c₀
      · subst hp
        rw [w0, ← hW q hq z hz y hy, ← mul_assoc, inv hpq hy hz, one_mul]
      · rw [w1 hp]
        exact coc hpq hp hq hy hz hz₀
  refine ⟨w, hw, fun l x hm a ha => ?_⟩
  have hs : 0 < (l.map fun b => w b (x b)).sum := List.sum_pos _ (fun r hr => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
    exact hw b _ (hm.mem b hb)) (by simpa using hm.ne_nil)
  rw [eq_div_iff hs.ne', ← List.sum_map_mul_left]
  have e : ∀ b ∈ l, actProb R l x a * w b (x b) = w a (x a) * actProb R l x b := fun b hb => by
    by_cases hab : a = b
    · rw [hab, mul_comm]
    · rw [hf a b l x hab hm ha hb, ← key hab _ (hm.mem a ha) _ (hm.mem b hb)]
      ring
  rw [List.map_congr_left e, List.sum_map_mul_left, hR.sum_actProb hm, mul_one]

/-- **Luce's theorem without the axiom on names**: with at least three actions, (D3) and (D4) hold
exactly for the rules whose probabilities are proportional to positive weights that depend on the
action and on its datum.

* `A`, `V`: the actions, and the type of the data (implicit)
* `hA`: there are three different actions
* `D`, `R`: the data that are allowed, and the rule (implicit)
* `hR`: it obeys the laws of a rule

The result is the equivalence. -/
theorem luceForm_named (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {D : Set V} {R : DataRule V A}
    (hR : R.IsRuleOn D) : (AxiomD3 D R ∧ AxiomD4 D R) ↔
      ∃ w : A → V → ℝ, (∀ a, ∀ t ∈ D, 0 < w a t) ∧ ∀ l x, IsMenu D l x → ∀ a ∈ l,
        actProb R l x a = w a (x a) / (l.map fun b => w b (x b)).sum := by
  refine ⟨fun h => exists_weights hA hR h.1 h.2, ?_⟩
  rintro ⟨w, hw, h⟩
  have hs : ∀ l x, IsMenu D l x → 0 < (l.map fun b => w b (x b)).sum := fun l x hm =>
    List.sum_pos _ (fun r hr => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hr
      exact hw b _ (hm.mem b hb)) (by simpa using hm.ne_nil)
  refine ⟨fun l x hm a ha => ?_, fun l l' x hm hm' a b h1 h2 h3 h4 => ?_⟩
  · rw [h l x hm a ha]
    exact div_pos (hw a _ (hm.mem a ha)) (hs l x hm)
  · rw [h l x hm a h1, h l x hm b h2, h l' x hm' a h3, h l' x hm' b h4]
    ring

/-- **If actions with the same data are equally probable within every menu, the names do not
matter**, for a rule with Luce's axiom and at least three actions. Some probabilities may be 0.

* `A`, `V`: the actions, and the type of the data (implicit)
* `D`, `R`: the data that are allowed, and the rule (implicit)
* `hA`: there are three different actions
* `hR`, `h4`: `R` obeys the laws of a rule, and Luce's axiom (D4)
* `heq`: in every menu two actions with the same data have the same probability

The result is (D2). -/
theorem names_of_same {D : Set V} {R : DataRule V A} (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z)
    (hR : R.IsRuleOn D) (h4 : AxiomD4 D R)
    (heq : ∀ (l : List A) (x : A → V), IsMenu D l x → ∀ a ∈ l, ∀ b ∈ l, x a = x b →
      actProb R l x a = actProb R l x b) : AxiomD2 D R := by
  classical
  -- the probability of the first one of two actions with the data `y`, `z`
  let g : A → A → V → V → ℝ := fun a b y z => actProb R [a, b] (fun c => if c = a then y else z) a
  -- it determines the two probabilities in every menu up to a factor
  have hg : ∀ {l : List A} {x : A → V}, IsMenu D l x → ∀ {a b : A}, a ≠ b → a ∈ l → b ∈ l →
      actProb R l x a * (1 - g a b (x a) (x b)) = actProb R l x b * g a b (x a) (x b) :=
    fun {l x} hm {a b} hab ha hb => by
      have hp : IsMenu D [a, b] x := isMenu_pair hab (hm.mem a ha) (hm.mem b hb)
      have hx : ∀ c ∈ [a, b], x c = if c = a then x a else x b := fun c hc => by
        rcases List.mem_pair.1 hc with rfl | rfl
        · exact (ite_eq_left rfl).symm
        · exact (ite_eq_right hab.symm).symm
      have h1 : g a b (x a) (x b) = actProb R [a, b] x a := (hR.actProb_congr hp hx a).symm
      have h2 := hR.sum_actProb hp
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
      rw [h1, ← h2, add_sub_cancel_left]
      exact h4 l [a, b] x hm hp a b ha hb (by simp) (by simp)
  have hm3 : ∀ {a b c : A} {x : A → V}, a ≠ b → a ≠ c → b ≠ c → x a ∈ D → x b ∈ D → x c ∈ D →
      IsMenu D [a, b, c] x := fun h1 h2 h3 ha hb hc =>
    ⟨List.cons_ne_nil _ _, by simp [h1, h2, h3], by simp [ha, hb, hc]⟩
  have sum3 : ∀ {a b c : A} {x : A → V}, IsMenu D [a, b, c] x →
      actProb R [a, b, c] x a + (actProb R [a, b, c] x b + actProb R [a, b, c] x c) = 1 :=
    fun hm => by simpa using hR.sum_actProb hm
  -- replace the second action of a pair, then the first one
  have hsnd : ∀ {a b c : A} {y z : V}, y ∈ D → z ∈ D → a ≠ b → a ≠ c → g a b y z = g a c y z := by
    intro a b c y z hy hz hab hac
    by_cases hbc : b = c
    · rw [hbc]
    obtain ⟨x, rfl, rfl, ec⟩ : ∃ x : A → V, x a = y ∧ x b = z ∧ x c = z :=
      ⟨fun w => if w = a then y else z, ite_eq_left rfl, ite_eq_right hab.symm,
        ite_eq_right hac.symm⟩
    have hm := hm3 hab hac hbc hy hz (ec ▸ hz)
    have h1 := hg hm hab (by simp) (by simp)
    have h2 := hg hm hac (by simp) (by simp)
    have e := heq _ x hm c (by simp) b (by simp) ec
    have s := sum3 hm
    have p1 := hR.actProb_nonneg hm a
    rw [ec] at h2
    rw [e] at h2 s
    have hpos : 0 < actProb R [a, b, c] x a + actProb R [a, b, c] x b := by linarith
    refine mul_left_cancel₀ hpos.ne' ?_
    linarith
  have hfst : ∀ {a b c : A} {y z : V}, y ∈ D → z ∈ D → a ≠ b → c ≠ b → g a b y z = g c b y z := by
    intro a b c y z hy hz hab hcb
    by_cases hac : a = c
    · rw [hac]
    obtain ⟨x, rfl, rfl, ec⟩ : ∃ x : A → V, x a = y ∧ x b = z ∧ x c = y :=
      ⟨fun w => if w = b then z else y, ite_eq_right hab, ite_eq_left rfl, ite_eq_right hcb⟩
    have hm := hm3 hab hac hcb.symm hy hz (ec ▸ hy)
    have h1 := hg hm hab (by simp) (by simp)
    have h2 := hg hm hcb (by simp) (by simp)
    have e := heq _ x hm c (by simp) a (by simp) ec
    have s := sum3 hm
    have p1 := hR.actProb_nonneg hm b
    rw [ec] at h2
    rw [e] at h2 s
    have hpos : 0 < actProb R [a, b, c] x a + actProb R [a, b, c] x b := by linarith
    refine mul_left_cancel₀ hpos.ne' ?_
    linarith
  -- any two pairs of different actions have the same probability at the same data
  have hall : ∀ {a b a' b' : A} {y z : V}, y ∈ D → z ∈ D → a ≠ b → a' ≠ b' →
      g a b y z = g a' b' y z := by
    intro a b a' b' y z hy hz hab hab'
    by_cases h : a' = b
    · subst h
      obtain ⟨c, hca, hcb⟩ := exists_third_action hA a a'
      rw [hsnd hy hz hab hca.symm, hfst hy hz hca.symm hcb.symm, hsnd hy hz hcb.symm hab']
    · rw [hfst hy hz hab h, hsnd hy hz h hab']
  intro σ l l' x x' hm hm' hp hd a ha
  have hinj : ∀ b ∈ l, ∀ c ∈ l, σ b = σ c → b = c := fun b hb c hc e =>
    List.inj_on_of_nodup_map (hp.nodup_iff.1 hm'.nodup) hb hc e
  have hmem : ∀ b ∈ l, σ b ∈ l' := fun b hb => hp.mem_iff.2 (List.mem_map_of_mem hb)
  -- the probabilities in the two menus are proportional
  have hk : ∀ b ∈ l, actProb R l' x' (σ a) * actProb R l x b =
      actProb R l x a * actProb R l' x' (σ b) := fun b hb => by
    by_cases hab : a = b
    · rw [hab, mul_comm]
    · have hσ : σ a ≠ σ b := fun e => hab (hinj a ha b hb e)
      have h1 := hg hm hab ha hb
      have h2 := hg hm' hσ (hmem a ha) (hmem b hb)
      rw [hd a ha, hd b hb, ← hall (hm.mem a ha) (hm.mem b hb) hab hσ] at h2
      linear_combination (actProb R l x a + actProb R l x b) * h2 -
        (actProb R l' x' (σ a) + actProb R l' x' (σ b)) * h1
  -- and both add up to 1
  have h1 : (l.map fun b => actProb R l' x' (σ b)).sum = 1 := by
    have h := hR.sum_actProb hm'
    rw [(hp.map (actProb R l' x')).sum_eq, List.map_map] at h
    exact h
  have h2 := congrArg List.sum (List.map_congr_left hk)
  rwa [List.sum_map_mul_left, List.sum_map_mul_left, hR.sum_actProb hm, h1, mul_one, mul_one] at h2

/-- **The names do not matter if a better action never has a lower probability**, for a rule with
Luce's axiom and at least three actions. Some probabilities may be 0.

* `A`, `V`: the actions, and the type of the data (implicit)
* `D`, `s`, `R`: the data that are allowed, their cost, and the rule (implicit)
* `hA`: there are three different actions
* `hR`, `h4`, `h6`: `R` obeys the laws of a rule, (D4), and (D6) for this cost

The result is (D2). -/
theorem names_of_order {D : Set V} {s : V → ℝ} {R : DataRule V A}
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (hR : R.IsRuleOn D) (h4 : AxiomD4 D R)
    (h6 : AxiomD6 D s R) : AxiomD2 D R :=
  names_of_same hA hR h4 fun l x hm a ha b hb e =>
    le_antisymm (h6 l x hm b hb a ha (by rw [e])) (h6 l x hm a ha b hb (by rw [e]))

/-- **The names do not matter if a better action always has a higher probability**, for a rule with
(D3) and (D4) and at least three actions, provided that between two costs there are others, and that
two actions with the same datum have probabilities that do not depend on the datum.

* `A`, `V`: the actions, and the type of the data (implicit)
* `D`, `s`, `R`: the data that are allowed, their cost, and the rule (implicit)
* `hA`: there are three different actions
* `hR`, `h3`, `h4`, `h6`: `R` obeys the laws of a rule, (D3), (D4) and the strict (D6)
* `hne`: there are two different costs
* `hd`: between two different costs there is a third one
* `hi`: two actions with the same datum have the same probabilities as with another common datum

The result is (D2). -/
theorem names_of_strict {D : Set V} {s : V → ℝ} {R : DataRule V A}
    (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) (hR : R.IsRuleOn D) (h3 : AxiomD3 D R)
    (h4 : AxiomD4 D R) (h6 : AxiomD6Strict D s R) (hne : ∃ t ∈ D, ∃ u ∈ D, s t < s u)
    (hd : ∀ t ∈ D, ∀ u ∈ D, s t < s u → ∃ m ∈ D, s t < s m ∧ s m < s u)
    (hi : ∀ a b, a ≠ b → ∀ t ∈ D, ∀ u ∈ D,
      actProb R [a, b] (fun _ => t) a = actProb R [a, b] (fun _ => u) a) : AxiomD2 D R := by
  classical
  obtain ⟨w, hw, h⟩ := exists_weights hA hR h3 h4
  have two : ∀ {a b} {x : A → V}, a ≠ b → (hx : IsMenu D [a, b] x) →
      actProb R [a, b] x a = w a (x a) / (w a (x a) + w b (x b)) ∧
        actProb R [a, b] x b = w b (x b) / (w a (x a) + w b (x b)) := fun {a b x} _ hx =>
    ⟨(h _ _ hx a (by simp)).trans (by simp), (h _ _ hx b (by simp)).trans (by simp)⟩
  -- no action has a higher weight than another one at the same datum
  have no : ∀ a b, a ≠ b → ∀ t ∈ D, ¬ w b t < w a t := by
    intro a b hab t ht hlt
    set r := w a t / w b t with hr
    have hr1 : 1 < r := (one_lt_div (hw b t ht)).2 hlt
    have hall : ∀ u ∈ D, w a u = r * w b u := fun u hu => by
      have e := hi a b hab t ht u hu
      rw [(two hab (isMenu_pair hab ht ht)).1, (two hab (isMenu_pair hab hu hu)).1,
        div_eq_div_iff (add_pos (hw a t ht) (hw b t ht)).ne'
          (add_pos (hw a u hu) (hw b u hu)).ne'] at e
      rw [hr, div_mul_eq_mul_div, eq_div_iff (hw b t ht).ne']
      linarith
    -- so a worse datum lowers the weight at least by the factor `r`, and by every power of it
    have hS : ∀ n : ℕ, ∀ u ∈ D, ∀ v ∈ D, s u < s v → r ^ 2 ^ n * w b v < w b u := by
      intro n
      induction n with
      | zero =>
        intro u hu v hv huv
        obtain ⟨x, hxa, hxb⟩ : ∃ x : A → V, x a = v ∧ x b = u :=
          ⟨fun c => if c = a then v else u, ite_eq_left rfl, ite_eq_right hab.symm⟩
        have hx : IsMenu D [a, b] x := isMenu_pair hab (hxa ▸ hv) (hxb ▸ hu)
        have e := h6 _ _ hx b (by simp) a (by simp) (by rw [hxa, hxb]; exact huv)
        rw [(two hab hx).1, (two hab hx).2, hxa, hxb,
          div_lt_div_iff_of_pos_right (add_pos (hw a v hv) (hw b u hu)), hall v hv] at e
        simpa using e
      | succ n ih =>
        intro u hu v hv huv
        obtain ⟨m, hm, h1, h2⟩ := hd u hu v hv huv
        have e1 := ih u hu m hm h1
        have e2 := mul_lt_mul_of_pos_left (ih m hm v hv h2) (pow_pos (one_pos.trans hr1) (2 ^ n))
        calc r ^ 2 ^ (n + 1) * w b v = r ^ 2 ^ n * (r ^ 2 ^ n * w b v) := by
              rw [pow_succ, pow_mul, sq, mul_assoc]
          _ < r ^ 2 ^ n * w b m := e2
          _ < w b u := e1
    obtain ⟨u, hu, v, hv, huv⟩ := hne
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w b u / w b v) hr1
    have e := hS n u hu v hv huv
    have e' : r ^ n ≤ r ^ 2 ^ n := pow_le_pow_right₀ hr1.le Nat.lt_two_pow_self.le
    exact absurd ((lt_div_iff₀ (hw b v hv)).2 e) (not_lt.2 (hn.le.trans e'))
  refine names_of_same hA hR h4 fun l x hm a ha b hb e => ?_
  by_cases hab : a = b
  · rw [hab]
  · rw [h l x hm a ha, h l x hm b hb, e, le_antisymm (not_lt.1 (no a b hab _ (hm.mem b hb)))
      (not_lt.1 (no b a (Ne.symm hab) _ (hm.mem b hb)))]

end SafeAgents
