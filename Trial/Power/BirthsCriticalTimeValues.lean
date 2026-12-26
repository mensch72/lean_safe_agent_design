import Trial.Power.BirthsCriticalTimeLists

/-!
# Births and deaths over time with a critical level: demands on the values

`Trial/Power/BirthsCriticalTime.lean` asks only that certain changes leave the *ranking* of courses
of events for one population as it is. One could ask more, namely that they leave the **long-term
value** as it is. This is the same as to ask that they change no comparison with any course of
events *and any population* (`value_eq_iff`). Then the demands have the form of those in
`Trial/Power/BirthsSeen.lean`, and constants are seen:

| Demand on the values | asks of the terms | theorem |
|---|---|---|
| *absent*: who does not live from now on changes none | `T(0,0,x) = 0` | `valueAbsent_iff` |
| *death*: an earlier death changes none before it | `T(a,0,x) = T(a,1,x)` | `valueDeath_iff` |
| *own values*: they suffice where a model is cut | `T(0,b,x) = T(1,b,x)` | `valueOwn_iff` |

Each two of them leave exactly one rule, with the amount `k` of those who live at both moments, and
all three contradict each other (`value_lists`): with *death* and *own values* everybody adds
`2^(−ξ x) − k`, with *absent* and *own values* those who live where the sum is taken, with *absent*
and *death* those who live now. So the level over time is then the one of one moment, while the
ranking for one population leaves it open in the second rule, and does not show it in the others.

Under the second rule the sum at a situation is the one that ranks groups at one moment, over those
who live there (`personSum_livesThere`).
-/

namespace SafeAgents

open WholeAgg WholeLow Lives Relation

namespace Births

variable {S : Type} {p : LongPar} {T : PersonTerm} {k : ℝ}

/-! ### The demands on the values -/

/-- **Absent human, for the values**: a player who is alive in no situation that can still be
reached changes nothing now. -/
def AxiomValueAbsent : TermAxiom := fun p T => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l : Life S) (s : S), 0 < ω → Populated m → (∀ u, 0 ≤ l.power u) →
    (∀ u, F.Reach s u → ¬ l.alive u) → termAt F p T ((ω, l) ::ₘ m) s = termAt F p T m s

/-- **Death, for the values**: an earlier death changes nothing before it. -/
def AxiomValueDeath : TermAxiom := fun p T => ∀ (S : Type) (F : Flow S) (m : Population (Life S))
  (ω : ℝ) (l l' : Life S) (D : S → Prop) (s : S), 0 < ω → Populated m → (∀ u, 0 ≤ l.power u) →
    Shorter F l l' D s → termAt F p T ((ω, l') ::ₘ m) s = termAt F p T ((ω, l) ::ₘ m) s

/-- **Own values suffice**: away from the edge, two populations with the same sum at `s`, and with
the same long-term value in every next situation *when it is evaluated there*, have the same
long-term value at `s`. -/
def AxiomValueOwn : TermAxiom := fun p T => ∀ (S : Type) (F : Flow S) (m m' : Population (Life S))
  (s : S), Populated m → Populated m' → ¬ F.edge s → personSum T m s s = personSum T m' s s →
    (∀ u, F.Moves s u → termAt F p T m u = termAt F p T m' u) →
      termAt F p T m s = termAt F p T m' s

/-- **To change no comparison with any population is to change no value.**

* `S`: the situations (implicit)
* `p`, `T`: the parameters and the terms (implicit)
* `F`, `s`: the course of events and the situation of the evaluation
* `m`, `m'`, `hm`, `hm'`: two populations (`m`, `m'` implicit)

The result is the equivalence: the values are the same exactly if both compare alike with each
course of events for each population. -/
theorem value_eq_iff (F : Flow S) (s : S) {m m' : Population (Life S)} (hm : Populated m)
    (hm' : Populated m') : termAt F p T m s = termAt F p T m' s ↔
      ∀ (G : Flow S) (n : Population (Life S)), Populated n →
        (termAt F p T m s ≤ termAt G p T n s ↔ termAt F p T m' s ≤ termAt G p T n s) :=
  ⟨fun h _ _ _ => by rw [h],
    fun h => le_antisymm ((h F m' hm').2 le_rfl) ((h F m hm).1 le_rfl)⟩

/-! ### What they ask of the terms -/

/-- **Absent human**: the value stays, exactly if the term of those who live neither now nor there
is 0.

* `p`, `T`: the parameters and the terms (implicit)

The result is the equivalence. -/
theorem valueAbsent_iff : AxiomValueAbsent p T ↔ ∀ x, 0 ≤ x → T (false, false) x = 0 := by
  constructor
  · intro h x hx
    -- a course of events in which nothing happens
    obtain ⟨hP, hm⟩ := populated_testPop false false false false hx hx one_pos le_rfl le_rfl
    have e := h Four stays _ 1 _ .now one_pos hm
      (fun u => hP.nonneg _ (Multiset.mem_cons_self _ _) u) fun u _ => by cases u <;> exact nofun
    rw [termAt, termAt, termFrom, termFrom, longLow_edge (F := stays) trivial,
      longLow_edge (F := stays) trivial, personSum_cons] at e
    have e1 := mul_left_cancel₀ p.κ_pos.ne' e
    have hk : seen (testLife false false false false x x) .now .now = (false, false) :=
      seen_eq Iff.rfl Iff.rfl
    rw [hk, one_mul] at e1
    exact add_eq_right.1 e1
  · intro h S F m ω l s hω hm hl ha
    refine longLow_congr p s fun u hu => ?_
    have hk : seen l s u = (false, false) :=
      seen_eq (iff_of_false (ha s ReflTransGen.refl) nofun) (iff_of_false (ha u hu) nofun)
    rw [personSum_cons, hk, h _ (hl u), mul_zero, zero_add]

/-- **Death**: the value stays, exactly if no term reads whether somebody lives there. This is what
the ranking for one population asks, too (`termDeath_iff`).

* `p`, `T`: the parameters and the terms (implicit)

The result is the equivalence. -/
theorem valueDeath_iff :
    AxiomValueDeath p T ↔ ∀ a x, 0 ≤ x → T (a, false) x = T (a, true) x :=
  ⟨fun h => termDeath_iff.1 fun S F F' m ω l l' D s hω hm hl hF hF' => by
      rw [h S F m ω l l' D s hω hm hl hF, h S F' m ω l l' D s hω hm hl hF'],
    fun h _ F m ω _ _ _ _ _ _ hl hF => termAt_shorter h F m ω hF hl⟩

/-- the sum does not depend on the evaluation if no term reads whether somebody lives now.

* `S`: the situations (implicit)
* `T`, `h`: the terms do not read it (`T` implicit)
* `m`, `hm`: the population, whose powers are not negative (`m` implicit)
* `s`, `s'`, `u`: two situations of the evaluation, and the one where the sum is taken

The result is the equation. -/
theorem personSum_own (h : ∀ b x, 0 ≤ x → T (false, b) x = T (true, b) x)
    {m : Population (Life S)} (hm : ∀ q ∈ m, ∀ u, 0 ≤ q.2.power u) (s s' u : S) :
    personSum T m s u = personSum T m s' u := by
  have hb : ∀ (a b : Bool) (x : ℝ), 0 ≤ x → T (a, b) x = T (true, b) x := fun a b x hx => by
    cases a
    exacts [h b x hx, rfl]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun q hq => congrArg (q.1 * ·) ?_)
  exact (hb _ _ _ (hm q hq u)).trans (hb _ _ _ (hm q hq u)).symm

/-- **Own values suffice**, exactly if no term reads whether somebody lives now.

* `p`, `T`: the parameters and the terms (implicit)
* `k`, `hT`: who lives at both moments adds powerlessness, less `k` (`k` implicit)

The result is the equivalence. For the direction to the terms: two populations that differ in
whether one human lives at `now`, and in the power that the others have there. -/
theorem valueOwn_iff (hT : LevelTerm p.ξ k T) :
    AxiomValueOwn p T ↔ ∀ b x, 0 ≤ x → T (false, b) x = T (true, b) x := by
  constructor
  · intro h b x hx
    obtain ⟨N, z, z', hN, hz, hz', e⟩ :=
      exists_equaliser p.ξ_pos (T (true, true) 0 - T (false, false) 0)
    have hs : ∀ n v, 0 ≤ v → personSum T (testPop false n b b x 0 N 0 v) .now .now =
        T (n, n) 0 + N * (lowOf p.ξ v - k) := fun n v hv =>
      (personSum_test _ _ _ _ _ _ _).trans (by rw [← hT v hv])
    have hl : ∀ n v, personSum T (testPop false n b b x 0 N 0 v) .left .left =
        T (b, b) x + N * T (true, true) 0 := fun n v => personSum_test _ _ _ _ _ _ _
    have h0 : personSum T (testPop false false b b x 0 N 0 z) .now .now =
        personSum T (testPop false true b b x 0 N 0 z') .now .now := by
      rw [hs _ _ hz, hs _ _ hz']
      linarith
    have hv := h Four (toEnd true) _ _ .now
      (populated_testPop false false b b hx le_rfl hN le_rfl hz).1
      (populated_testPop false true b b hx le_rfl hN le_rfl hz').1 (toEnd_spec true).2.1.1 h0
      fun u hu => by
        obtain rfl : u = .left := (path_moves.1 hu).2
        have he : (toEnd true).edge .left := rfl
        rw [termAt, termAt, termFrom, termFrom, longLow_edge he, longLow_edge he, hl, hl]
    rw [termAt, termAt, termFrom, termFrom, toEnd_value, toEnd_value, h0, add_right_inj] at hv
    have e1 := mul_left_cancel₀ (step_pos p).2.ne' hv
    have e2 : T (false, b) x + N * T (true, true) 0 = T (true, b) x + N * T (true, true) 0 :=
      (testPop_sum T false false b b x 0 N 0 z).2.1.symm.trans
        (e1.trans (testPop_sum T false true b b x 0 N 0 z').2.1)
    exact add_right_cancel e2
  · intro h S F m m' s hm hm' hs h0 hu
    have own : ∀ {n : Population (Life S)}, Populated n → ∀ u,
        termFrom F p T n s u = termAt F p T n u := fun hn u =>
      longLow_congr p u fun v _ => personSum_own h hn.nonneg s u v
    rw [termAt, termAt, termFrom, termFrom, longLow_step hs, longLow_step hs]
    refine Meas.expect_congr fun a ha => ?_
    have e := (own hm a.2).trans ((hu a.2 ⟨hs, a.1, ha⟩).trans (own hm' a.2).symm)
    rw [termFrom, termFrom] at e
    rw [e, h0]

/-! ### The lists -/

/-- **Which rules the demands on the values leave**: each two leave exactly one, with the amount `k`
of those who live at both moments, and all three contradict each other.

* `p`, `T`: the parameters and the terms (implicit)
* `k`, `hT`: who lives at both moments adds powerlessness, less `k` (`k` implicit)

The result is the conjunction of the three equivalences and of the contradiction. -/
theorem value_lists (hT : LevelTerm p.ξ k T) :
    (AxiomValueDeath p T ∧ AxiomValueOwn p T ↔
      ∀ q x, 0 ≤ x → T q x = countTerm p.ξ k everybody q x) ∧
    (AxiomValueAbsent p T ∧ AxiomValueOwn p T ↔
      ∀ q x, 0 ≤ x → T q x = countTerm p.ξ k livesThere q x) ∧
    (AxiomValueAbsent p T ∧ AxiomValueDeath p T ↔
      ∀ q x, 0 ≤ x → T q x = countTerm p.ξ k livesNow q x) ∧
    ¬ (AxiomValueAbsent p T ∧ AxiomValueDeath p T ∧ AxiomValueOwn p T) := by
  have h1 : ∀ {w : SeenKind → Bool} {q : SeenKind} (x : ℝ), w q = true →
      countTerm p.ξ k w q x = lowOf p.ξ x - k := fun _ h => ite_eq_left h
  have h0 : ∀ {w : SeenKind → Bool} {q : SeenKind} (x : ℝ), w q = false →
      countTerm p.ξ k w q x = 0 := fun _ h =>
    ite_eq_right fun h' => Bool.false_ne_true (h.symm.trans h')
  rw [valueAbsent_iff, valueDeath_iff, valueOwn_iff hT]
  refine ⟨⟨?_, fun h => ⟨fun a x hx => ?_, fun b x hx => ?_⟩⟩,
    ⟨?_, fun h => ⟨fun x hx => ?_, fun b x hx => ?_⟩⟩,
    ⟨?_, fun h => ⟨fun x hx => ?_, fun a x hx => ?_⟩⟩, ?_⟩
  · rintro ⟨hd, ho⟩ ⟨a, b⟩ x hx
    rw [h1 (w := everybody) x rfl]
    cases a <;> cases b
    exacts [(hd false x hx).trans ((ho true x hx).trans (hT x hx)), (ho true x hx).trans (hT x hx),
      (hd true x hx).trans (hT x hx), hT x hx]
  · rw [h _ x hx, h _ x hx, h1 (w := everybody) x rfl, h1 (w := everybody) x rfl]
  · rw [h _ x hx, h _ x hx, h1 (w := everybody) x rfl, h1 (w := everybody) x rfl]
  · rintro ⟨ha, ho⟩ ⟨a, b⟩ x hx
    cases b
    · rw [h0 (w := livesThere) x rfl]
      cases a
      exacts [ha x hx, (ho false x hx).symm.trans (ha x hx)]
    · rw [h1 (w := livesThere) x rfl]
      cases a
      exacts [(ho true x hx).trans (hT x hx), hT x hx]
  · rw [h _ x hx, h0 (w := livesThere) x rfl]
  · rw [h _ x hx, h _ x hx]
    rfl
  · rintro ⟨ha, hd⟩ ⟨a, b⟩ x hx
    cases a
    · rw [h0 (w := livesNow) x rfl]
      cases b
      exacts [ha x hx, (hd false x hx).symm.trans (ha x hx)]
    · rw [h1 (w := livesNow) x rfl]
      cases b
      exacts [(hd true x hx).trans (hT x hx), hT x hx]
  · rw [h _ x hx, h0 (w := livesNow) x rfl]
  · rw [h _ x hx, h _ x hx]
    rfl
  · rintro ⟨ha, hd, ho⟩
    have e : ∀ x, 0 ≤ x → lowOf p.ξ x - k = 0 := fun x hx =>
      (hT x hx).symm.trans ((ho true x hx).symm.trans ((hd false x hx).symm.trans (ha x hx)))
    have hl := (lowOf_lt_iff p.ξ_pos (x := 0) (y := 1)).2 one_pos
    linarith [e 0 le_rfl, e 1 zero_le_one]

/-! ### The sum at one moment -/

open Classical in
/-- the powers of those who live in a situation.

* `S`: the situations (implicit)
* `m`: the population of lives
* `u`: the situation

The result is a group at one moment. -/
noncomputable def livingAt (m : Population (Life S)) (u : S) : Population ℝ :=
  (m.filter fun q => q.2.alive u).map fun q => (q.1, q.2.power u)

/-- **Under the rule that counts those who live there, the sum is the one that ranks groups at one
moment** (`critical_iff`, with `k = 2^(−ξ c)`).

* `S`: the situations (implicit)
* `ξ`, `k`: the exponent, and what is taken off for each human who lives
* `m`: the population of lives
* `s`, `u`: the situation of the evaluation, and the one where the sum is taken

The result is the equation. -/
theorem personSum_livesThere (ξ k : ℝ) (m : Population (Life S)) (s u : S) :
    personSum (countTerm ξ k livesThere) m s u = loss ξ k (livingAt m u) := by
  classical
  induction m using Multiset.induction_on with
  | empty => simp [personSum, loss, livingAt]
  | cons q m ih =>
    obtain ⟨ω, l⟩ := q
    rw [personSum_cons, ih]
    by_cases h : l.alive u
    · have hk : livesThere (seen l s u) = true := decide_eq_true h
      rw [countTerm, ite_eq_left hk, livingAt, livingAt,
        Multiset.filter_cons_of_pos (p := fun q : ℝ × Life S => q.2.alive u) m h,
        Multiset.map_cons, loss, loss, Multiset.map_cons, Multiset.sum_cons]
    · have hk : ¬ livesThere (seen l s u) = true := fun h' => h (of_decide_eq_true h')
      rw [countTerm, ite_eq_right hk, livingAt, livingAt,
        Multiset.filter_cons_of_neg (p := fun q : ℝ × Life S => q.2.alive u) m h, mul_zero,
        zero_add]

end Births

end SafeAgents
