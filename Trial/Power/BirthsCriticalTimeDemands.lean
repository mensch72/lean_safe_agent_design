import Trial.Power.BirthsCriticalTime

/-!
# Births and deaths over time with a critical level: what the demands ask of the terms

`Trial/Power/BirthsCriticalTime.lean` defines the long-term value with a term for each human, which
reads whether the human lives now and there, and its power, and three demands on the ranking of
courses of events. Here is what each of them asks of the terms, as an equivalence; for the direction
from the demand to the terms one small example suffices (`toEnd`).

* *Absent* (`termAbsent_iff`): the term of who lives neither now nor there does not read the power.
* *Death* (`termDeath_iff`): no term reads whether somebody lives there.
* *Order* (`termOrder_iff`): the terms of those who do not live now are the terms of the living, up
  to one amount. The second form of the demand, with two next situations in one course of events, as
  in `AxiomSeenOrder`, asks the same (`termNext_iff`).

**Powers are a case of this**: if the exponent over time is `ξ`, the metric with the weights
`c(now, there)` of `Trial/Power/BirthsSeen.lean` has the terms `c(now, there) · 2^(−ξ x)`
(`seenFrom_eq_termFrom`). For these the demands on the ranking ask the same as those on the values
(`weightTerm_iff`). What a level adds are two amounts that the ranking does not see: one for those
who live neither now nor there, and one for all who do not live now.
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {S : Type} {p : LongPar} {T : PersonTerm}

/-! ### Absent humans and deaths -/

/-- **Absent human**: who lives in no situation from now on changes no comparison, exactly if the
term of those who live neither now nor there does not read their power.

* `p`, `T`: the parameters and the terms (implicit)

The result is the equivalence. The term need not be 0: an amount for each human who is not alive is
the same in all courses of events. -/
theorem termAbsent_iff :
    AxiomTermAbsent p T ↔ ∀ x, 0 ≤ x → T (false, false) x = T (false, false) 0 := by
  constructor
  · intro h
    have key : ∀ x y, 0 ≤ x → 0 ≤ y → T (false, false) x = T (false, false) y := fun x y hx hy => by
      obtain ⟨hP, hm⟩ := populated_testPop false false false false hx hy one_pos le_rfl le_rfl
      have hl := fun u => hP.nonneg _ (Multiset.mem_cons_self _ _) u
      have hn : ∀ b u, (toEnd b).Reach .now u →
          ¬ (testLife false false false false x y).alive u :=
        fun _ u _ => by cases u <;> exact nofun
      have e1 := (h Four (toEnd true) (toEnd false) _ 1 _ .now one_pos hm hl (hn _) (hn _)).2
        ((toEnd_compare p _).1.2 (le_of_eq rfl))
      have e2 := (h Four (toEnd false) (toEnd true) _ 1 _ .now one_pos hm hl (hn _) (hn _)).2
        ((toEnd_compare p _).2.2 (le_of_eq rfl))
      have hs := (testPop_sum T false false false false x y 1 0 0).2
      have e1' := (toEnd_compare p (personSum T (testPop false false false false x y 1 0 0)
        .now)).1.1 e1
      have e2' := (toEnd_compare p (personSum T (testPop false false false false x y 1 0 0)
        .now)).2.1 e2
      rw [hs.1, hs.2] at e1' e2'
      exact le_antisymm (le_of_add_le_add_right e1') (le_of_add_le_add_right e2')
    exact fun x hx => key x 0 hx le_rfl
  · intro h S F F' m ω l s hω hm hl ha ha'
    -- the further player adds the same amount in all situations that can be reached
    have key : ∀ G : Flow S, (∀ u, G.Reach s u → ¬ l.alive u) →
        termAt G p T ((ω, l) ::ₘ m) s = termAt G p T m s + p.κ * (ω * T (false, false) 0) :=
      fun G hG => by
        rw [termAt, termAt, termFrom, termFrom, ← longLow_add_const]
        refine longLow_congr p s fun u hu => ?_
        have hk : seen l s u = (false, false) :=
          seen_eq (iff_of_false (hG s ReflTransGen.refl) nofun) (iff_of_false (hG u hu) nofun)
        rw [personSum_cons, hk, h _ (hl u), add_comm]
    rw [key F ha, key F' ha', add_le_add_iff_right]

/-- **If no term reads whether somebody lives there, an earlier death changes no value.**

* `S`: the situations (implicit)
* `p`, `T`: the parameters and the terms (implicit)
* `h`: the terms do not read it
* `F`: the course of events
* `m`: the others
* `ω`: the number of humans who die earlier
* `l`, `l'`, `D`, `s`, `hF`: the life, the shorter life, the situations after the earlier death, and
  the situation of the evaluation (all but `hF` implicit)
* `hl`: the powers are not negative

The result is the equation. -/
theorem termAt_shorter (h : ∀ a x, 0 ≤ x → T (a, false) x = T (a, true) x) (F : Flow S)
    (m : Population (Life S)) (ω : ℝ) {l l' : Life S} {D : S → Prop} {s : S}
    (hF : Shorter F l l' D s) (hl : ∀ u, 0 ≤ l.power u) :
    termAt F p T ((ω, l') ::ₘ m) s = termAt F p T ((ω, l) ::ₘ m) s := by
  classical
  refine congrArg (fun y => longLow F p y s) (funext fun u => ?_)
  have hb : ∀ (a b : Bool) (x : ℝ), 0 ≤ x → T (a, b) x = T (a, true) x := fun a b x hx => by
    cases b
    exacts [h a x hx, rfl]
  have hs : (seen l' s u).1 = (seen l s u).1 :=
    decide_eq_decide.2 ((hF.alive s).trans (and_iff_left hF.before))
  rw [personSum_cons, personSum_cons, hF.power, ← Prod.mk.eta (p := seen l' s u),
    ← Prod.mk.eta (p := seen l s u), hs, hb _ _ _ (hl u), hb _ (seen l s u).2 _ (hl u)]

/-- **Death**: an earlier death changes no comparison before it, exactly if the terms do not read
whether somebody lives there.

* `p`, `T`: the parameters and the terms (implicit)

The result is the equivalence. Then an earlier death changes no value either
(`termAt_shorter`). -/
theorem termDeath_iff :
    AxiomTermDeath p T ↔ ∀ a x, 0 ≤ x → T (a, false) x = T (a, true) x := by
  constructor
  · intro h a x hx
    -- a human who lives at both ends, and the same human if it is dead at the left end
    have hD : ∀ b, Shorter (toEnd b) (testLife true a true true x x)
        (testLife true a false true x x) (· = .left) .now := fun b =>
      { closed := fun u v hu hm => absurd hm (by subst hu; exact ((toEnd_spec b).2.2 v).1)
        lived := ⟨.right, rfl, nofun⟩
        power := rfl
        alive := fun u => by cases u <;> simp [testLife, livedIn]
        before := nofun }
    obtain ⟨hP, hm⟩ := populated_testPop true a true true hx hx one_pos le_rfl le_rfl
    have hl := fun u => hP.nonneg _ (Multiset.mem_cons_self _ _) u
    have h1 := (testPop_sum T true a true true x x 1 0 0).2
    have h2 := (testPop_sum T true a false true x x 1 0 0).2
    have c1 := toEnd_compare p (personSum T (testPop true a true true x x 1 0 0) .now)
    have c2 := toEnd_compare p (personSum T (testPop true a false true x x 1 0 0) .now)
    rw [h1.1, h1.2] at c1
    rw [h2.1, h2.2] at c2
    have e1 := c2.1.1 ((h Four (toEnd true) (toEnd false) _ 1 _ _ _ .now one_pos hm hl (hD true)
      (hD false)).2 (c1.1.2 le_rfl))
    have e2 := c2.2.1 ((h Four (toEnd false) (toEnd true) _ 1 _ _ _ .now one_pos hm hl (hD false)
      (hD true)).2 (c1.2.2 le_rfl))
    exact le_antisymm (le_of_add_le_add_right e1) (le_of_add_le_add_right e2)
  · intro h S F F' m ω l l' D s hω hm hl hF hF'
    rw [termAt_shorter h F m ω hF hl, termAt_shorter h F' m ω hF' hl]

/-! ### The order -/

/-- **The value as counted from another situation**, if the terms of those who do not live now are
those of the living, up to one amount.

* `p`, `T`: the parameters and the terms (implicit)
* `K`, `h`: the amount (`K` implicit)
* `S`: the situations (implicit)
* `m`, `hm`: the population, whose powers are not negative (`m` implicit)
* `s`, `s'`: two situations of the evaluation

The result is that the values as counted from the two differ by an amount that reads neither the
course of events nor the situation whose value is asked for. -/
theorem termFrom_order {K : ℝ} (h : ∀ b x, 0 ≤ x → T (false, b) x = T (true, b) x + K)
    {m : Population (Life S)} (hm : ∀ q ∈ m, ∀ u, 0 ≤ q.2.power u) (s s' : S) :
    ∃ C : ℝ, ∀ (F : Flow S) (u : S), termFrom F p T m s u = termFrom F p T m s' u + C := by
  -- the terms as if everybody lived now
  obtain ⟨T', hT'⟩ : ∃ T' : PersonTerm, T' = fun k y => T (true, k.2) y := ⟨_, rfl⟩
  have hT : ∀ a b x, 0 ≤ x → T (a, b) x = T' (a, b) x + (if a then 0 else K) := fun a b x hx => by
    subst hT'
    cases a
    exacts [h b x hx, (add_zero _).symm]
  obtain ⟨C, hC⟩ := termFrom_shift p (K := fun a => if a then 0 else K) hT hm s
  obtain ⟨C', hC'⟩ := termFrom_shift p (K := fun a => if a then 0 else K) hT hm s'
  refine ⟨C - C', fun F u => ?_⟩
  have e : termFrom F p T' m s u = termFrom F p T' m s' u := by
    subst hT'
    rfl
  rw [hC, hC', e]
  ring

/-- **The earlier and the later robot rank alike**, exactly if the terms of those who do not live
now are those of the living, up to one amount.

* `p`, `T`: the parameters and the terms (implicit)
* `k`, `hT`: who lives at both moments adds powerlessness, less `k` (`k` implicit)

The result is the equivalence. For the direction to the terms: a human who is born at `now`, and the
two ends as counted from `before` and from `now`. -/
theorem termOrder_iff {k : ℝ} (hT : LevelTerm p.ξ k T) :
    AxiomTermOrder p T ↔ ∃ K, ∀ b x, 0 ≤ x → T (false, b) x = T (true, b) x + K := by
  constructor
  · intro h
    refine exists_shift (k := k) (k' := k) p.ξ_pos fun b e x y N z z' hx hy hN hz hz' => ?_
    have h1 := h Four (toEnd true) (toEnd false) _ .before .now
      (populated_testPop false true b e hx hy hN hz hz').1 (toEnd_spec _).1 (toEnd_spec _).1
    obtain ⟨⟨s1, s2⟩, s3, s4⟩ := testPop_sum T false true b e x y N z z'
    rw [termFrom, termFrom, termFrom, termFrom, (toEnd_compare p _).1, (toEnd_compare p _).1, s1,
      s2, s3, s4, hT _ hz, hT _ hz'] at h1
    exact h1
  · rintro ⟨K, h⟩ S F F' m s s' hm - -
    obtain ⟨C, hC⟩ := termFrom_order (p := p) h hm.nonneg s s'
    rw [hC, hC, add_le_add_iff_right]

/-- **The second form of the demand asks the same**: two next situations in one course of events
rank alike as counted from an earlier and from a later evaluation, exactly if the terms of those who
do not live now are those of the living, up to one amount.

* `p`, `T`: the parameters and the terms (implicit)
* `k`, `hT`: who lives at both moments adds powerlessness, less `k` (`k` implicit)

The result is the equivalence. -/
theorem termNext_iff {k : ℝ} (hT : LevelTerm p.ξ k T) :
    AxiomTermNext p T ↔ ∃ K, ∀ b x, 0 ≤ x → T (false, b) x = T (true, b) x + K := by
  constructor
  · intro h
    refine exists_shift (k := k) (k' := k) p.ξ_pos fun b e x y N z z' hx hy hN hz hz' => ?_
    have h1 := h Four fork _ .before .now (populated_testPop false true b e hx hy hN hz hz').1
      (.single fork_moves.1) _ _ fork_moves.2.1 fork_moves.2.2
    obtain ⟨⟨s1, s2⟩, s3, s4⟩ := testPop_sum T false true b e x y N z z'
    have hv : ∀ y : Four → ℝ, longLow fork p y .left ≤ longLow fork p y .right ↔
        y .left ≤ y .right := fun y => by
      rw [longLow_edge (F := fork) (Or.inl rfl), longLow_edge (F := fork) (Or.inr rfl),
        mul_le_mul_iff_right₀ p.κ_pos]
    rw [termFrom, termFrom, termFrom, termFrom, hv, hv, s1, s2, s3, s4, hT _ hz, hT _ hz'] at h1
    exact h1
  · rintro ⟨K, h⟩ S F m s s' hm - u v - -
    obtain ⟨C, hC⟩ := termFrom_order (p := p) h hm.nonneg s s'
    rw [hC, hC, add_le_add_iff_right]

/-! ### Powers as a case -/

/-- the terms of powers: powerlessness with a weight for each kind.

* `ξ`: the exponent
* `c`: the weights

The result is a term for each kind. -/
noncomputable def weightTerm (ξ : ℝ) (c : SeenKind → ℝ) : PersonTerm := fun k x => c k * lowOf ξ x

/-- **The metric with weights is a long-term value of terms**, if the exponent over time is the one
of the sum.

* `p`, `hη`: the parameters, with `η = ξ` (`p` implicit)
* `c`, `Φ`, `h`: the weights, and the power of groups that has them (`c`, `Φ` implicit)
* `S`: the situations (implicit)
* `F`: the course of events
* `m`, `hm`: the population (`m` implicit)
* `s`, `u`: the situation of the evaluation, and the one whose value is asked for

The result is the equation of the two values. -/
theorem seenFrom_eq_termFrom (hη : p.η = p.ξ) {c : SeenKind → ℝ} {Φ : SeenPower}
    (h : HasWeights p.ξ c Φ) (F : Flow S) {m : Population (Life S)} (hm : Populated m) (s u : S) :
    seenFrom F p Φ m s u = termFrom F p (weightTerm p.ξ c) m s u := by
  refine congrArg (fun y => longLow F p y u) (funext fun x => ?_)
  have hg := hm.group s x
  rw [hη, h.eq _ hg, lowOf_levelL p.ξ_pos.ne' (kindLow_pos _ h.nonneg h.one hg), kindLow, seenGroup,
    Multiset.map_map, personSum]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun q _ => mul_assoc _ _ _)

/-- **For powers, the demands on the ranking are conditions on the weights**, and they are the same
as those for the values (`absent_iff`, `deathSame_iff`, `order_iff`).

* `p`: the parameters (implicit)
* `c`, `h1`: the weights, 1 for who lives at both moments (`c` implicit)

The result is the conjunction of the three equivalences. -/
theorem weightTerm_iff {c : SeenKind → ℝ} (h1 : c (true, true) = 1) :
    (AxiomTermAbsent p (weightTerm p.ξ c) ↔ c (false, false) = 0) ∧
    (AxiomTermDeath p (weightTerm p.ξ c) ↔
      c (true, false) = 1 ∧ c (false, false) = c (false, true)) ∧
    (AxiomTermOrder p (weightTerm p.ξ c) ↔
      c (false, true) = 1 ∧ c (false, false) = c (true, false)) := by
  have hl : lowOf p.ξ 1 < 1 := by
    have e := (lowOf_lt_iff p.ξ_pos (x := 0) (y := 1)).2 one_pos
    rwa [lowOf_zero] at e
  have hT : LevelTerm p.ξ 0 (weightTerm p.ξ c) := fun x _ => by
    rw [weightTerm, h1, one_mul, sub_zero]
  refine ⟨termAbsent_iff.trans ⟨fun h => ?_, fun h x _ => ?_⟩,
    termDeath_iff.trans ⟨fun h => ?_, fun h a x _ => ?_⟩,
    (termOrder_iff hT).trans ⟨fun ⟨K, h⟩ => ?_, fun h => ⟨0, fun b x _ => ?_⟩⟩⟩
  · have e := h 1 zero_le_one
    rw [weightTerm, weightTerm, lowOf_zero, mul_one] at e
    by_contra h0
    exact hl.ne (mul_left_cancel₀ h0 (e.trans (mul_one _).symm))
  · rw [weightTerm, weightTerm, h, zero_mul, zero_mul]
  · have e := fun a => h a 0 le_rfl
    simp only [weightTerm, lowOf_zero, mul_one] at e
    exact ⟨(e true).trans h1, e false⟩
  · rw [weightTerm, weightTerm]
    cases a
    · rw [h.2]
    · rw [h.1, h1]
  · have key : ∀ b, c (false, b) = c (true, b) := fun b => by
      have e0 := h b 0 le_rfl
      have e1 := h b 1 zero_le_one
      rw [weightTerm, weightTerm, lowOf_zero, mul_one, mul_one] at e0
      rw [weightTerm, weightTerm] at e1
      have e2 : (c (false, b) - c (true, b)) * (1 - lowOf p.ξ 1) = 0 := by linarith
      exact sub_eq_zero.1 ((mul_eq_zero.1 e2).resolve_right (sub_pos.2 hl).ne')
    exact ⟨(key true).trans h1, key false⟩
  · rw [weightTerm, weightTerm, add_zero]
    cases b
    · rw [h.2]
    · rw [h.1, h1]

end Births

end SafeAgents
