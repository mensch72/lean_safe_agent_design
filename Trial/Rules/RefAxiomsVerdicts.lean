import Trial.Rules.RefAxiomsVerdictsOwn

/-!
# Verdicts on references: soft maximum, soft mean, the level set earlier (trial)

Which axioms of `Trial/Rules/RefAxioms.lean` (and (R21), (R22), (R25) of the files that follow) the
versions of the reference meet that do not read the present function `Λ`: `softMaxRef_verdicts`,
`softMeanRef_verdicts`, `stateLevel_verdicts`. The numbers of the rule are any with `Par.Ok`; the
type of the actions has three different ones. The other versions are in
`Trial/Rules/RefAxiomsVerdictsOwn.lean`; the table of all is in `notes/constrained-rules.md`.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents.Constrained

variable {A : Type}

/-! ### General facts -/

/-- **A reference that is the present level under an imagined choice reads `Λ`**: (R20) and (R16)
exclude each other.

* `A`: the actions
* `a`: an action
* `R`: the reference (implicit)
* `h1`: some number is allowed at every choice point
* `h`: (R20) for some rule

The result is that (R16) fails. -/
theorem refImagined_reads (a : A) {R : Ref A} (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r)
    (h : ∃ K, RefImagined K R) : ¬ RefNoPresent R := fun h16 => by
  obtain ⟨K, -, hK⟩ := h
  have hc := plainPoint_ok (List.cons_ne_nil a []) (by simp) fun _ => (0 : ℝ)
  have hc' : ({ plainPoint [a] (fun _ => 0) with present := fun _ => 1 } : ChoicePoint A).Ok :=
    ⟨hc.ne_nil, hc.nodup, continuousOn_const⟩
  obtain ⟨r, hr⟩ := h1 _ hc
  exact zero_ne_one (((hK _ hc r).1 hr).symm.trans ((hK _ hc' r).1 (h16 _ hc _ hc' r hr)))

/-- A reference with (R1) that does not read `Λ` meets (R25).

* `A`: the actions
* `R`: the reference (implicit)
* `h1`, `h16`: (R1) and (R16)

The result is (R25). -/
theorem refPresentUp_of_noPresent {R : Ref A} (h1 : RefOne R) (h16 : RefNoPresent R) :
    RefPresentUp R := fun c hc Λ hc' _ r _ hr hr' =>
  ((h1 _ hc').unique (h16 c hc Λ hc' r hr) hr').le

/-- **What a reference that does not read `Λ` cannot meet**: (R12), (R19) and (R20) fail.

* `A`: the actions
* `a`: an action
* `P`: the numbers of the rule (implicit)
* `hP`: their signs
* `R`: the reference (implicit)
* `h1`: some number is allowed at every choice point
* `h16`: (R16)

The result is the conjunction of the negations. -/
theorem noPresent_excludes (a : A) {P : Par} (hP : P.Ok) {R : Ref A}
    (h1 : ∀ c : ChoicePoint A, c.Ok → ∃ r, R c r) (h16 : RefNoPresent R) :
    ¬ RefCalm R ∧ ¬ RefTrue P R ∧ ¬ ∃ K, RefImagined K R :=
  ⟨fun h => not_calm_noPresent a h1 h h16, fun h => not_calm_noPresent a h1 (refTrue_calm hP h) h16,
    fun h => refImagined_reads a h1 h h16⟩

/-! ### The soft maximum -/

/-- **Verdicts on `softMaxRef`**, for three different actions.

* `A`: the actions
* `hA`: there are three different actions
* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is the conjunction. -/
theorem softMaxRef_verdicts (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {P : Par} (hP : P.Ok) :
    (RefOne (softMaxRef (A := A) P) ∧ RefNames (softMaxRef (A := A) P) ∧
      RefShift (softMaxRef (A := A) P) ∧ RefLevels (softMaxRef (A := A) P) ∧
      RefMono (softMaxRef (A := A) P) ∧ RefStrict (softMaxRef (A := A) P) ∧
      RefTwoSteps (softMaxRef (A := A) P) ∧ RefMore (softMaxRef (A := A) P) ∧
      RefMoreStrict (softMaxRef (A := A) P) ∧ RefBest (softMaxRef (A := A) P) ∧
      RefNoAssist (softMaxRef (A := A) P) ∧ RefNoPresent (softMaxRef (A := A) P) ∧
      RefNoLevel (softMaxRef (A := A) P) ∧ RefCont (softMaxRef (A := A) P) ∧
      RefAboveMean (softMaxRef (A := A) P) ∧ RefLocal (softMaxRef (A := A) P) ∧
      RefPresentUp (softMaxRef (A := A) P)) ∧
    ¬ RefGroups (softMaxRef (A := A) P) ∧ ¬ RefCopies (softMaxRef (A := A) P) ∧
      ¬ RefMenuFree (softMaxRef (A := A) P) ∧ ¬ RefAgree (softMaxRef (A := A) P) ∧
      ¬ RefReached (softMaxRef (A := A) P) ∧ ¬ RefCalm (softMaxRef (A := A) P) ∧
      ¬ RefTrue P (softMaxRef (A := A) P) ∧ ¬ ∃ K, RefImagined K (softMaxRef (A := A) P) := by
  have hβ := hP.beta_pos
  have hA' := hA
  obtain ⟨a, b, z, hab, -, -⟩ := hA'
  obtain ⟨h1, h4, h2, h3, h5, h6⟩ := softMaxAt_axioms (A := A) hβ.ne'
  have hex : ∀ c : ChoicePoint A, c.Ok → ∃ r, softMaxRef P c r := fun c _ => ⟨_, rfl⟩
  obtain ⟨h15, h16, h17, h22⟩ := refLevels_reads h4
  have h5' : RefStrict (softMaxAt (A := A) P.beta) := by
    intro c hc ℓ hle ⟨u, hu, hlt⟩ r r' hr hr'
    have h : r = softMax P.beta c.menu c.after := hr
    have h' : r' = softMax P.beta c.menu ℓ := hr'
    rw [h, h', softMax, softMax]
    refine mul_lt_mul_of_pos_left (Real.log_lt_log (sum_exp_pos hc.ne_nil _) ?_) (one_div_pos.2 hβ)
    exact List.sum_lt_sum _ _
      (fun v hv => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hle v hv) hβ.le))
      ⟨u, hu, Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hlt hβ)⟩
  have h8' : RefMoreStrict (softMaxAt (A := A) P.beta) := by
    intro c hc y _ _ r r' hr hr'
    have h : r = softMax P.beta c.menu c.after := hr
    have h' : r' = softMax P.beta (y :: c.menu) c.after := hr'
    rw [h, h']
    exact softMax_lt_cons hβ hc.ne_nil y _
  have h14 : RefBest (softMaxAt (A := A) P.beta) := by
    intro c _ r hr u hu
    have h : r = softMax P.beta c.menu c.after := hr
    rw [h]
    exact le_softMax hβ c.after hu
  have h11 : ¬ RefAgree (softMaxAt (A := A) P.beta) := fun h =>
    not_moreStrict_agree hab hex h h8'
  refine ⟨⟨h1, h2, h3, h4, h5, h5', h6, fun c hc y hy hc' r r' hr hr' =>
      (h8' c hc y hy hc' r r' hr hr').le, h8', h14, h15, h16, h17, fun c hc => ?_,
      fun c hc h r hr => ?_, h22, refPresentUp_of_noPresent h1 h16⟩,
    fun h7 => not_twoSteps_groups hA _ ⟨h1, h4, h2, h3, h5', h6, h7⟩,
    fun h9 => not_moreStrict_copies hab hex h9 h8', fun h10 => ?_, h11, fun h13 => ?_,
    noPresent_excludes a hP hex h16⟩
  · exact ⟨fun x => softMax P.beta c.menu x.1,
      (continuous_softMax P.beta hc.ne_nil).comp continuous_fst, fun x => rfl⟩
  · -- the plain mean is at most the highest level, and one level is lower
    obtain ⟨u, hu, v, hv, huv⟩ := h
    have h : r = softMax P.beta c.menu c.after := hr
    have hn := length_pos_real hc.ne_nil
    have e := mean_lt_expMean hβ.ne' hu hv huv
    have e1 : expMean P.beta c.menu c.after ≤ softMax P.beta c.menu c.after := by
      rw [expMean, ite_eq_right hβ.ne', softMean_eq _ hc.ne_nil]
      exact sub_le_self _ (div_nonneg (Real.log_natCast_nonneg _) hβ.le)
    rw [h]
    exact (lt_of_mul_lt_mul_left e hβ.le).trans_le e1
  · have hc := plainPoint_ok (List.cons_ne_nil b []) (by simp) fun _ => (0 : ℝ)
    have hc' := plainPair_ok hab fun _ => (0 : ℝ)
    obtain ⟨r, hr⟩ := hex _ hc
    exact lt_irrefl _ (h8' _ hc a (by simp [plainPoint, hab]) hc' r r hr (h10 _ hc _ hc' r hr))
  · have hc := plainPair_ok hab fun _ => (0 : ℝ)
    obtain ⟨u, -, hu⟩ := h13 _ hc _ rfl
    have e2 : softMax P.beta (plainPoint [a, b] fun _ => (0 : ℝ)).menu
        (plainPoint [a, b] fun _ => (0 : ℝ)).after = 0 + Real.log 2 / P.beta :=
      softMax_two hβ.ne' a b 0
    rw [e2, zero_add] at hu
    exact absurd hu (not_le.2 (div_pos (Real.log_pos one_lt_two) hβ))

/-! ### The soft mean -/

/-- **Verdicts on `softMeanRef`**, for three different actions.

* `A`: the actions
* `hA`: there are three different actions
* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is the conjunction. -/
theorem softMeanRef_verdicts (hA : ∃ a b z : A, a ≠ b ∧ a ≠ z ∧ b ≠ z) {P : Par} (hP : P.Ok) :
    (RefOne (softMeanRef (A := A) P) ∧ RefNames (softMeanRef (A := A) P) ∧
      RefShift (softMeanRef (A := A) P) ∧ RefLevels (softMeanRef (A := A) P) ∧
      RefMono (softMeanRef (A := A) P) ∧ RefStrict (softMeanRef (A := A) P) ∧
      RefGroups (softMeanRef (A := A) P) ∧ RefAgree (softMeanRef (A := A) P) ∧
      RefReached (softMeanRef (A := A) P) ∧ RefNoAssist (softMeanRef (A := A) P) ∧
      RefNoPresent (softMeanRef (A := A) P) ∧ RefNoLevel (softMeanRef (A := A) P) ∧
      RefCont (softMeanRef (A := A) P) ∧ RefAboveMean (softMeanRef (A := A) P) ∧
      RefLocal (softMeanRef (A := A) P) ∧ RefPresentUp (softMeanRef (A := A) P)) ∧
    ¬ RefTwoSteps (softMeanRef (A := A) P) ∧ ¬ RefMore (softMeanRef (A := A) P) ∧
      ¬ RefMoreStrict (softMeanRef (A := A) P) ∧ ¬ RefCopies (softMeanRef (A := A) P) ∧
      ¬ RefMenuFree (softMeanRef (A := A) P) ∧ ¬ RefBest (softMeanRef (A := A) P) ∧
      ¬ RefCalm (softMeanRef (A := A) P) ∧ ¬ RefTrue P (softMeanRef (A := A) P) ∧
      ¬ ∃ K, RefImagined K (softMeanRef (A := A) P) := by
  classical
  have hβ := hP.beta_pos
  have hA' := hA
  obtain ⟨a, b, z, hab, haz, hbz⟩ := hA'
  rw [← expMeanAt_eq hβ.ne']
  obtain ⟨h1, h4, h2, h3, h5, h7⟩ := expMeanAt_axioms (A := A) P.beta
  have hex : ∀ c : ChoicePoint A, c.Ok → ∃ r, expMeanAt P.beta c r := fun c _ => ⟨_, rfl⟩
  obtain ⟨h15, h16, h17, h22⟩ := refLevels_reads h4
  have h11 : RefAgree (expMeanAt (A := A) P.beta) := fun c hc x hx _ _ r hr => by
    refine Eq.trans hr (Eq.symm ((expMean_iff P.beta hc.ne_nil _ _).2 ?_))
    rw [List.map_congr_left fun u hu => by rw [hx u hu], List.map_const', List.sum_replicate,
      nsmul_eq_mul]
  -- two actions with the levels 1 and 0
  obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 1 ∧ ℓ b = 0 :=
    ⟨fun u => if u = a then 1 else 0, ite_eq_left rfl, ite_eq_right hab.symm⟩
  have one : ∀ (l : List A), l ≠ [] → l.Nodup → ∀ k : A → ℝ, (∀ u ∈ l, k u = 1) → ∀ r,
      expMeanAt P.beta (plainPoint l k) r → r = 1 := fun l hl hn k hk r hr => by
    refine Eq.trans hr (Eq.symm ((expMean_iff P.beta hl _ _).2 ?_))
    show (l.map fun u => expGen P.beta (k u)).sum = l.length * expGen P.beta 1
    rw [List.map_congr_left fun u hu => by rw [hk u hu], List.map_const', List.sum_replicate,
      nsmul_eq_mul]
  have low : ∀ r, expMeanAt P.beta (plainPoint [b, a] ℓ) r → r < 1 := fun r hr => by
    have hc := plainPair_ok hab.symm ℓ
    have hc' := plainPair_ok hab.symm fun _ => (1 : ℝ)
    refine (h5 _ hc (fun _ => 1) (fun u hu => ?_) ⟨b, by simp [plainPoint], ?_⟩ r _ hr
      rfl).trans_eq (one _ hc'.ne_nil hc'.nodup (fun _ => 1) (fun _ _ => rfl) _ rfl)
    · rcases List.mem_pair.1 hu with rfl | rfl
      · exact hb.le.trans zero_le_one
      · exact ha.le
    · exact hb.trans_lt one_pos
  have h8 : ¬ RefMore (expMeanAt (A := A) P.beta) := fun h8 => by
    have hc := plainPoint_ok (List.cons_ne_nil a []) (by simp) ℓ
    have e := h8 _ hc b (by simp [plainPoint, hab.symm]) (plainPair_ok hab.symm ℓ) _ _ rfl rfl
    have e1 := one [a] hc.ne_nil hc.nodup ℓ (fun u hu => by rw [List.mem_singleton.1 hu, ha]) _ rfl
    have e2 := low _ rfl
    exact absurd (e1 ▸ e) (not_le.2 e2)
  refine ⟨⟨h1, h2, h3, h4, refMono_of_strict h1 h4 h5, h5, h7, h11, fun c hc r hr => ?_, h15, h16,
      h17, fun c hc => ?_, fun c hc h r hr => ?_, h22, refPresentUp_of_noPresent h1 h16⟩,
    fun h6 => not_twoSteps_groups hA _ ⟨h1, h4, h2, h3, h5, h6, h7⟩, h8,
    fun h8' => h8 fun c hc y hy hc' r r' hr hr' => (h8' c hc y hy hc' r r' hr hr').le,
    fun h9 => ?_, not_menuFree_levels hab hex h4 h11, fun h14 => ?_,
    noPresent_excludes a hP hex h16⟩
  · obtain ⟨u, hu, h⟩ := Set.exists_max_image {u | u ∈ c.menu} c.after (List.finite_toSet _)
      (List.exists_mem_of_ne_nil _ hc.ne_nil)
    refine ⟨u, hu, ?_⟩
    have e : r = expMean P.beta c.menu c.after := hr
    rw [e, expMean, ite_eq_right hβ.ne']
    exact softMean_le hβ hc.ne_nil h
  · refine ⟨fun x => softMean P.beta c.menu x.1,
      (continuous_softMean P.beta hc.ne_nil).comp continuous_fst, fun x => ?_⟩
    exact (ite_eq_right hβ.ne').symm
  · obtain ⟨u, hu, v, hv, huv⟩ := h
    have e : r = expMean P.beta c.menu c.after := hr
    rw [e]
    exact lt_of_mul_lt_mul_left (mean_lt_expMean hβ.ne' hu hv huv) hβ.le
  · -- a copy of the better action
    obtain ⟨k, hka, hkb, hkz⟩ : ∃ k : A → ℝ, k a = 1 ∧ k b = 0 ∧ k z = 1 :=
      ⟨fun u => if u = b then 0 else 1, ite_eq_right hab, ite_eq_left rfl, ite_eq_right hbz.symm⟩
    have n3 : [z, a, b].Nodup := by simp [hab, haz.symm, hbz.symm]
    have hc := plainPair_ok hab k
    have hc' := plainPoint_ok (List.cons_ne_nil z [a, b]) n3 k
    have e : expMean P.beta [z, a, b] k = expMean P.beta [a, b] k :=
      h9 _ hc a (by simp [plainPoint]) z (by simp [plainPoint, haz.symm, hbz.symm]) hc'
        (hkz.trans hka.symm) rfl (fun _ _ _ _ => rfl) _ _ rfl rfl
    have e1 := (expMean_iff P.beta hc.ne_nil k _).1 rfl
    have e2 := (expMean_iff P.beta hc'.ne_nil k _).1 rfl
    have e1 : expGen P.beta (k a) + (expGen P.beta (k b) + 0) =
        2 * expGen P.beta (expMean P.beta [a, b] k) := e1
    have e2 : expGen P.beta (k z) + (expGen P.beta (k a) + (expGen P.beta (k b) + 0)) =
        3 * expGen P.beta (expMean P.beta [z, a, b] k) := e2
    rw [hka, hkb] at e1
    rw [e, hka, hkb, hkz] at e2
    have h0 := expGen_strictMono P.beta one_pos
    linarith
  · have hu := h14 _ (plainPair_ok hab.symm ℓ) _ rfl a (by simp [plainPoint])
    have hu : ℓ a ≤ _ := hu
    rw [ha] at hu
    exact absurd hu (not_le.2 (low _ rfl))

/-! ### The level set earlier -/

/-- **Verdicts on `stateLevel`**, for two different actions.

* `A`: the actions
* `a`, `b`: two actions (implicit)
* `hab`: they differ
* `P`: the numbers of the rule (implicit)
* `hP`: their signs

The result is the conjunction. -/
theorem stateLevel_verdicts {a b : A} (hab : a ≠ b) {P : Par} (hP : P.Ok) :
    (RefOne (stateLevel (A := A) P) ∧ RefNames (stateLevel (A := A) P) ∧
      RefShift (stateLevel (A := A) P) ∧ RefMono (stateLevel (A := A) P) ∧
      RefTwoSteps (stateLevel (A := A) P) ∧ RefGroups (stateLevel (A := A) P) ∧
      RefMore (stateLevel (A := A) P) ∧ RefCopies (stateLevel (A := A) P) ∧
      RefMenuFree (stateLevel (A := A) P) ∧ RefAgree (stateLevel (A := A) P) ∧
      RefNoAssist (stateLevel (A := A) P) ∧ RefNoPresent (stateLevel (A := A) P) ∧
      RefCont (stateLevel (A := A) P) ∧ RefLocal (stateLevel (A := A) P) ∧
      RefPresentUp (stateLevel (A := A) P)) ∧
    ¬ RefLevels (stateLevel (A := A) P) ∧ ¬ RefStrict (stateLevel (A := A) P) ∧
      ¬ RefMoreStrict (stateLevel (A := A) P) ∧ ¬ RefReached (stateLevel (A := A) P) ∧
      ¬ RefBest (stateLevel (A := A) P) ∧ ¬ RefNoLevel (stateLevel (A := A) P) ∧
      ¬ RefAboveMean (stateLevel (A := A) P) ∧ ¬ RefCalm (stateLevel (A := A) P) ∧
      ¬ RefTrue P (stateLevel (A := A) P) ∧ ¬ ∃ K, RefImagined K (stateLevel (A := A) P) := by
  classical
  obtain ⟨h1, h4, h2, h3, h5, h6⟩ := stateLevel_twoSteps a P
  obtain ⟨-, h22, h10, h11⟩ := (stateLevel_iff hab P (stateLevel P)).2 fun _ _ _ => Iff.rfl
  have hex : ∀ c : ChoicePoint A, c.Ok → ∃ r, stateLevel P c r := fun c _ => ⟨_, rfl⟩
  have h16 : RefNoPresent (stateLevel (A := A) P) := fun _ _ _ _ _ h => h
  have ok : ∀ (l : List A), l ≠ [] → l.Nodup → ∀ (ℓ : A → ℝ) (v : ℝ),
      (⟨l, ℓ, fun _ => 0, fun _ => 0, v⟩ : ChoicePoint A).Ok := fun l hl hn ℓ v =>
    ⟨hl, hn, continuousOn_const⟩
  have ok1 := ok [a] (List.cons_ne_nil _ _) (by simp)
  refine ⟨⟨h1, h2, h3, h5, h6, fun _ _ _ _ _ _ _ _ r r' h h' => Eq.trans h' (Eq.symm h),
      fun _ _ _ _ _ r r' h h' => le_of_eq (Eq.trans h (Eq.symm h')),
      fun _ _ _ _ _ _ _ _ _ _ r r' h h' => Eq.trans h' (Eq.symm h), h10, h11,
      fun _ _ _ _ h => h, h16, fun c _ => ⟨fun _ => c.level, continuous_const, fun _ => rfl⟩, h22,
      refPresentUp_of_noPresent h1 h16⟩,
    h4, fun h5' => ?_, not_moreStrict_agree hab hex h11, fun h13 => ?_, fun h14 => ?_,
    fun h17 => ?_, fun h21 => ?_, noPresent_excludes a hP hex h16⟩
  · exact lt_irrefl (0 : ℝ) (h5' _ (ok1 (fun _ => 0) 0) (fun _ => 1) (fun _ _ => zero_le_one)
      ⟨a, by simp, one_pos⟩ 0 0 rfl rfl)
  · obtain ⟨u, -, hu⟩ := h13 _ (ok1 (fun _ => 0) 1) 1 rfl
    have hu : (1 : ℝ) ≤ 0 := hu
    norm_num at hu
  · have hu : (0 : ℝ) ≤ -1 := h14 _ (ok1 (fun _ => 0) (-1)) (-1) rfl a (by simp)
    norm_num at hu
  · have e : (0 : ℝ) = 1 := h17 _ (ok1 (fun _ => 0) 0) 1 0 rfl
    exact zero_ne_one e
  · obtain ⟨ℓ, ha, hb⟩ : ∃ ℓ : A → ℝ, ℓ a = 0 ∧ ℓ b = 1 :=
      ⟨fun u => if u = a then 0 else 1, ite_eq_left rfl, ite_eq_right hab.symm⟩
    have hu : ([a, b].map ℓ).sum / ([a, b].length : ℝ) < -1 :=
      h21 _ (ok [a, b] (List.cons_ne_nil _ _) (by simp [hab]) ℓ (-1)) ⟨a, by simp, b, by simp, by
        show ℓ a ≠ ℓ b
        rw [ha, hb]
        exact zero_ne_one⟩ (-1) rfl
    simp [ha, hb] at hu
    norm_num at hu

end SafeAgents.Constrained
