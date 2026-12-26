import Trial.Power.CountSMUnique
import Trial.Power.VersionsKindTimeForm
import Trial.Power.VersionsKindTimeTests

/-!
# A count that reads kinds and durations: each kind keeps a rate of its own

The axioms for counts by kind and those for counts that read durations, put together
(`Trial/Power/VersionsKindTime.lean`), leave exactly the counts
`V(s) = c_k(d) + a_k^(ζ d) Σ q^ζ V(c)`, where the event at `s` is of the kind `k` and takes the time
`d`, and `c_k(d) = (1 − a_k^(ζ d)) / (1 − a_k^ζ)`, or `d` if `a_k = 1`.

* **The characterisation** (`kindTime_iff`): each kind `k` keeps a rate `a_k > 0` per unit of time,
  and the exponent `ζ > 0` is the same for all kinds. The rates and the exponent are determined
  (`kindTime_unique`). Any rates are possible, so the kinds need not agree on them.
* **One step** (`kindDt_exponent`): two kinds one after the other force the same exponent.

A factor per event is not among the numbers that a kind keeps here, since a wait may be split into
two events. The axioms that leave one are in `Trial/Power/VersionsKindTimeEvent.lean`; the verdicts
on both lists are in `Trial/Power/VersionsKindTimeVerdicts.lean`.
-/

namespace SafeAgents

open Set

variable {κ : Type}

/-! ### The own count of a wait, and the counts -/

/-- **The own count of a wait at the rate `a`**: `(1 − a^(ζ d)) / (1 − a^ζ)`, or `d` if `a = 1`; the
discounted number of units of time in the wait.

* `a`: the rate per unit of time
* `ζ`: the exponent
* `d`: the duration

The result is a real number. -/
noncomputable def dtOwn (a ζ d : ℝ) : ℝ := if a = 1 then d else (1 - a ^ (ζ * d)) / (1 - a ^ ζ)

/-- the count with a rate per unit of time and an exponent for each kind: at a state whose event is
of the kind `k` and takes the time `d`, `V(s) = c_k(d) + a_k^(ζ_k d) Σ q^(ζ_k) V(c)`, with the own
count `c_k(d)` of the wait at the rate `a_k`.

* `κ`: the kinds (implicit)
* `a`: the rate of each kind
* `ζ`: the exponent of each kind

The result is a count that reads kinds and durations. -/
noncomputable def kindDtCount (a ζ : κ → ℝ) : KindTimeCountObject κ :=
  kindShapeCount (fun k => dtOwn (a k) (ζ k)) (fun k d => a k ^ (ζ k * d)) ζ

/-- **The count with a rate per unit of time for each kind** and one exponent: at a state whose
event is of the kind `k` and takes the time `d`, `V(s) = c_k(d) + a_k^(ζ d) Σ q^ζ V(c)`, with the
own count `c_k(d)` of the wait at the rate `a_k`.

* `κ`: the kinds (implicit)
* `a`: the rate of each kind
* `ζ`: the exponent

The result is a count that reads kinds and durations. -/
noncomputable def kindTimeCount (a : κ → ℝ) (ζ : ℝ) : KindTimeCountObject κ :=
  kindDtCount a fun _ => ζ

/-- two waits in a row have together the own count of the first and the discounted one of the
second.

* `a`, `ζ`: the rate and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `ζ ≠ 0`
* `d`, `d'`: the two durations

The result is that equality. -/
theorem dtOwn_add {a ζ : ℝ} (ha : 0 < a) (hζ : ζ ≠ 0) (d d' : ℝ) :
    dtOwn a ζ (d + d') = dtOwn a ζ d + a ^ (ζ * d) * dtOwn a ζ d' := by
  unfold dtOwn
  split_ifs with h
  · rw [h, Real.one_rpow, one_mul]
  · have h1 : (1 : ℝ) - a ^ ζ ≠ 0 := sub_ne_zero.2 (Ne.symm (rpow_ne_one_of ha h hζ))
    rw [mul_add, Real.rpow_add ha]
    field_simp
    ring

/-- the own counts of the durations 0 and 1 are 0 and 1.

* `a`, `ζ`: the rate and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `ζ ≠ 0`

The result is the conjunction of the two equalities. -/
theorem dtOwn_zero_one {a ζ : ℝ} (ha : 0 < a) (hζ : ζ ≠ 0) :
    dtOwn a ζ 0 = 0 ∧ dtOwn a ζ 1 = 1 := by
  unfold dtOwn
  split_ifs with h
  · exact ⟨rfl, rfl⟩
  · have h1 : (1 : ℝ) - a ^ ζ ≠ 0 := sub_ne_zero.2 (Ne.symm (rpow_ne_one_of ha h hζ))
    simp [div_self h1]

/-- the own count of a wait never falls with the duration.

* `a`, `ζ`: the rate and the exponent (implicit)
* `ha`: `0 < a`
* `hζ`: `0 < ζ`

The result is that `dtOwn a ζ` is monotone. -/
theorem dtOwn_mono {a ζ : ℝ} (ha : 0 < a) (hζ : 0 < ζ) : Monotone (dtOwn a ζ) := by
  intro d d' h
  unfold dtOwn
  split_ifs with h1
  · exact h
  · have hd : ζ * d ≤ ζ * d' := mul_le_mul_of_nonneg_left h hζ.le
    rcases lt_or_gt_of_ne h1 with ha1 | ha1
    · have hlt : a ^ ζ < 1 := Real.rpow_lt_one ha.le ha1 hζ
      exact div_le_div_of_nonneg_right
        (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_ge ha ha1.le hd) 1) (sub_pos.2 hlt).le
    · have hlt : 1 < a ^ ζ := Real.one_lt_rpow ha1 hζ
      exact div_le_div_of_nonpos_of_le (sub_neg.2 hlt).le
        (sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le ha1.le hd) 1)

/-! ### These counts meet the axioms -/

/-- with events of one kind the count has the shape D-t of this kind.

* `κ`: the kinds (implicit)
* `a`, `ζ`: the rates and the exponents
* `k`: the kind

The result is this shape on the domain. -/
theorem kindDtCount_shape (a ζ : κ → ℝ) (k : κ) :
    G3ShapeWith ((kindDtCount a ζ).pure k) durDagDomainT (dtOwn (a k) (ζ k))
      (fun d => a k ^ (ζ k * d)) (ζ k) :=
  kindShapeCount_shape _ _ ζ k

/-- **A count with a rate and an exponent for each kind meets the shared axioms**: with events of
one kind it is a count with durations, and one event at a time there is a rule for each kind.

* `κ`: the kinds (implicit)
* `a`, `ζ`: the rates and the exponents (implicit)
* `ha`, `hζ`: they are positive

The result is `KindTimeBase` for this count. -/
theorem kindDtCount_base {a ζ : κ → ℝ} (ha : ∀ k, 0 < a k) (hζ : ∀ k, 0 < ζ k) :
    KindTimeBase (kindDtCount a ζ) where
  unit k := durShapeCount_compat (c := dtOwn (a k) (ζ k)) (δ := fun d => a k ^ (ζ k * d)) (ha k)
    (hζ k) (dtOwn_zero_one (ha k) (hζ k).ne').2 (by rw [mul_one])
  shape k := ⟨_, _, _, fun _ _ => Real.rpow_pos_of_pos (ha k) _, dt_delta_mono (ha k) (hζ k),
    (dtOwn_mono (ha k) (hζ k)).monotoneOn _, kindDtCount_shape a ζ k⟩
  oneEvent := kindShapeCount_axiomRec _ _ ζ

/-- **A count with a rate and an exponent for each kind meets the split of a wait** with events of
one kind.

* `κ`: the kinds (implicit)
* `a`, `ζ`: the rates and the exponents (implicit)
* `ha`, `hζ`: they are positive
* `k`: the kind

The result is `AxiomG3SplitSM` for this count with events of the kind `k` only. -/
theorem kindDtCount_split {a ζ : κ → ℝ} (ha : ∀ k, 0 < a k) (hζ : ∀ k, 0 < ζ k) (k : κ) :
    AxiomG3SplitSM ((kindDtCount a ζ).pure k) durDagDomainT := by
  intro d₁ d₂ m v x v' r₁ r₂ r₃
  have hS := kindDtCount_shape a ζ k
  rw [hS _ _ _ r₁, hS _ _ _ r₃, hS _ _ _ r₂]
  simp only [durRule, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero,
    Real.one_rpow, one_mul, add_zero]
  rw [dtOwn_add (ha k) (hζ k).ne', mul_add (ζ k), Real.rpow_add (ha k)]
  ring

/-- **The counts with a rate for each kind and one exponent read of a goal** only the kinds and
durations of its events in their order and its probability.

* `κ`: the kinds (implicit)
* `a`: the rates
* `ζ`: the exponent

The result is `ReadsOnly id (kindTimeCount a ζ)`. -/
theorem kindTimeCount_readsOnly (a : κ → ℝ) (ζ : ℝ) : ReadsOnly id (kindTimeCount a ζ) :=
  kindShapeCount_readsOnly ζ (fun g => goalWeight (fun k => dtOwn (a k) ζ)
    (fun k d => a k ^ (ζ * d)) g * g.2.2 ^ ζ) fun _ => rfl

/-! ### The axioms leave no other count -/

/-- a count that agrees with one with a shape for each kind on the domain has this shape on the
trees with two branches.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `c`, `δ`, `ζ`: the shape for each kind (implicit)
* `e`: they agree on the domain
* `k₀`, `k₁`, `k₂`: the kinds of the three events

The result is `ShapeOnBranch V c δ ζ k₀ k₁ k₂`. -/
theorem SameCount.onBranch {V : KindTimeCountObject κ} {c δ : κ → ℝ → ℝ} {ζ : κ → ℝ}
    (e : SameCount V (kindShapeCount c δ ζ)) (k₀ k₁ k₂ : κ) : ShapeOnBranch V c δ ζ k₀ k₁ k₂ :=
  fun _ _ hp hr _ _ _ _ hx hy hx' hy' =>
    e _ _ _ _ _ _ (branch_adm hp hr hx hy hx' hy').1 (branch_adm hp hr hx hy hx' hy').2

/-- with events of one kind a count that meets the shared axioms and the split of a wait has the
shape D-t (`firstTheoremCountSMT`).

* `V`: the count, with events of one kind (implicit)
* `hU`: at unit durations it is a count of step G1
* `hS`: it has a shape with a positive and monotone discount
* `hSp`: the split of a wait

The result is that shape, for some positive rate and exponent. -/
theorem dtShape_of_axioms {V : SMCountObject ℝ} (hU : AxiomG3CompatSM V) (hS : AxiomDurShape V)
    (hSp : AxiomG3SplitSM V durDagDomainT) :
    ∃ a ζ : ℝ, 0 < a ∧ 0 < ζ ∧
      G3ShapeWith V durDagDomainT (dtOwn a ζ) (fun d => a ^ (ζ * d)) ζ := by
  obtain ⟨c, δ, ζ', hpos, hmono, hcm, hSh⟩ := hS
  obtain ⟨a, ζ, ha, hζ, hU, hδ, hc, hc1⟩ := firstTheoremCountSMT V c δ ζ' hU hpos hmono hSh hSp
  obtain rfl : ζ' = ζ := shape_exponent ha hU hSh
  refine ⟨a, ζ', ha, hζ, fun w m v r => ?_⟩
  have hw : 0 ≤ w := by
    obtain ⟨n, St, Ar, Ah, Γ, M, d, πr, h, s, hD, -, hw, -, -⟩ := r
    exact hw ▸ hD.2.1 s
  have e : c w = dtOwn a ζ' w := by
    unfold dtOwn
    split_ifs with h
    · exact hc1 h hcm w hw
    · exact hc h w hw
  rw [hSh w m v r, durRule, durRule, e, hδ w hw]

/-- a count that meets the shared axioms and has the shape D-t with events of one kind is the count
with a rate and an exponent for each kind.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `hB`: the shared axioms
* `a`, `ζ`: the rates and the exponents (implicit)
* `ha`, `hζ`: they are positive
* `hS`: with events of the kind `k` only `V` has the shape D-t with `a k`, `ζ k`

The result is `SameCount V (kindDtCount a ζ)`. -/
theorem sameCount_dt {V : KindTimeCountObject κ} (hB : KindTimeBase V) {a ζ : κ → ℝ}
    (ha : ∀ k, 0 < a k) (hζ : ∀ k, 0 < ζ k)
    (hS : ∀ k, G3ShapeWith (V.pure k) durDagDomainT (dtOwn (a k) (ζ k))
      (fun d => a k ^ (ζ k * d)) (ζ k)) : SameCount V (kindDtCount a ζ) := by
  have h0 : ∀ k, dtOwn (a k) (ζ k) 0 = 0 := fun k => (dtOwn_zero_one (ha k) (hζ k).ne').1
  have h1 : ∀ k, dtOwn (a k) (ζ k) 1 = 1 := fun k => (dtOwn_zero_one (ha k) (hζ k).ne').2
  have hb : ∀ k d, 0 ≤ d → 0 ≤ dtOwn (a k) (ζ k) d := fun k d hd =>
    (h0 k).symm.le.trans (dtOwn_mono (ha k) (hζ k) hd)
  intro n St Ar Ah Γ M d lab πr h s hD hπ
  exact kindShape_of_rec (V := V) (c := fun k => dtOwn (a k) (ζ k))
    (δ := fun k d => a k ^ (ζ k * d)) (ζ := ζ) (b := 0) le_rfl h0 hb h1
    (fun k _ _ => Real.rpow_pos_of_pos (ha k) _) hζ hS hB.oneEvent hD hπ lab h s

/-- **One exponent**: if a count with a rate and an exponent for each kind reads of a goal only the
kinds and durations of its events in their order and its probability, all exponents agree
(`branch_exponent`).

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `a`, `ζ`: the rates and the exponents (implicit)
* `ha`, `hζ`: they are positive
* `e`: `V` agrees with the count with these rates and exponents on the domain
* `hG`: what `V` reads of a goal
* `k`, `l`: two kinds

The result is `ζ k = ζ l`. -/
theorem kindDt_exponent {V : KindTimeCountObject κ} {a ζ : κ → ℝ} (ha : ∀ k, 0 < a k)
    (hζ : ∀ k, 0 < ζ k) (e : SameCount V (kindDtCount a ζ)) (hG : ReadsOnly id V) (k l : κ) :
    ζ k = ζ l := by
  have h1 : ∀ k, dtOwn (a k) (ζ k) 1 = 1 := fun k => (dtOwn_zero_one (ha k) (hζ k).ne').2
  have h2 : ∀ k, a k ^ (ζ k * 1) ≠ 0 := fun k => (Real.rpow_pos_of_pos (ha k) _).ne'
  have hV : ShapeOnBranch V (fun k => dtOwn (a k) (ζ k)) (fun k d => a k ^ (ζ k * d)) ζ k l l :=
    SameCount.onBranch (c := fun k => dtOwn (a k) (ζ k)) (δ := fun k d => a k ^ (ζ k * d)) (ζ := ζ)
      e k l l
  exact branch_exponent hG h1 h2 hζ hV

/-- **What the axioms leave** (one direction of `kindTime_iff`): a count that meets the shared
axioms and the split of a wait for each kind, and reads of a goal only the kinds and durations of
its events in their order and its probability, has a rate for each kind and one exponent.

* `κ`: the kinds (implicit)
* `V`: the count (implicit)
* `hB`: the shared axioms
* `hSp`: for each kind the split of a wait
* `hG`: what is read of a goal

The result is that `V` agrees with `kindTimeCount a ζ` on the domain, for some positive `a`, `ζ`. -/
theorem kindTime_form {V : KindTimeCountObject κ} (hB : KindTimeBase V)
    (hSp : ∀ k, AxiomG3SplitSM (V.pure k) durDagDomainT) (hG : ReadsOnly id V) :
    ∃ (a : κ → ℝ) (ζ : ℝ), (∀ k, 0 < a k) ∧ 0 < ζ ∧ SameCount V (kindTimeCount a ζ) := by
  choose a ζ ha hζ hS using fun k => dtShape_of_axioms (hB.unit k) (hB.shape k) (hSp k)
  have hV : SameCount V (kindDtCount a ζ) := sameCount_dt hB ha hζ hS
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · exact ⟨a, 1, ha, one_pos, fun _ _ lab _ _ s _ _ => (hκ.false (lab s)).elim⟩
  have hz : ∀ k, ζ k = ζ k₀ := fun k => kindDt_exponent ha hζ hV hG k k₀
  have hK : ζ = fun _ => ζ k₀ := funext hz
  refine ⟨a, ζ k₀, ha, hζ k₀, ?_⟩
  unfold kindTimeCount
  rw [← hK]
  exact hV

/-- **Kinds and durations in one count**: a count that reads the kinds of the events and how long
they take meets the axioms of both theorems, put together, if and only if it is `kindTimeCount a ζ`
on the domain: each kind keeps a rate `a k > 0` per unit of time of its own, and the exponent
`ζ > 0` is the same for all kinds. The axioms are: with events of one kind it is a count of step G1
at unit durations, it has the shape `c(d) + δ(d) Σ q^ζ V(c)`, and a wait may be split; one event at
a time there is a rule for each kind; and of a goal only the kinds and durations of its events in
their order and its probability are read.

* `κ`: the kinds (implicit)
* `V`: the count

The result is the equivalence. -/
theorem kindTime_iff (V : KindTimeCountObject κ) :
    (KindTimeBase V ∧ (∀ k, AxiomG3SplitSM (V.pure k) durDagDomainT) ∧ ReadsOnly id V) ↔
      ∃ (a : κ → ℝ) (ζ : ℝ), (∀ k, 0 < a k) ∧ 0 < ζ ∧ SameCount V (kindTimeCount a ζ) := by
  refine ⟨fun ⟨hB, hSp, hG⟩ => kindTime_form hB hSp hG, ?_⟩
  rintro ⟨a, ζ, ha, hζ, e⟩
  refine ⟨e.base (kindDtCount_base ha fun _ => hζ), fun k d₁ d₂ m v x v' r₁ r₂ r₃ => ?_,
    e.readsOnly (kindTimeCount_readsOnly a ζ)⟩
  exact kindDtCount_split ha (fun _ => hζ) k d₁ d₂ m v x v' (e.countRecD r₁) (e.countRecD r₂)
    (e.countRecD r₃)

/-- **The rates and the exponent are determined by the count**.

* `κ`: the kinds, at least one (implicit)
* `[Nonempty κ]`: there is a kind
* `a`, `a'`, `ζ`, `ζ'`: the rates and the exponents of two such counts (implicit)
* `ha`, `ha'`: the rates are positive
* `hζ`: the first exponent is positive
* `e`: the two counts agree on the domain

The result is `a = a' ∧ ζ = ζ'`. -/
theorem kindTime_unique [Nonempty κ] {a a' : κ → ℝ} {ζ ζ' : ℝ} (ha : ∀ k, 0 < a k)
    (ha' : ∀ k, 0 < a' k) (hζ : 0 < ζ)
    (e : SameCount (kindTimeCount a ζ) (kindTimeCount a' ζ')) : a = a' ∧ ζ = ζ' := by
  have key : ∀ k, ζ' = ζ ∧ a' k ^ (ζ' * 1) = a k ^ ζ := by
    intro k
    have hU : AxiomG3UnitSM ((kindTimeCount a ζ).pure k) (a k) ζ :=
      durShapeCount_unit (c := dtOwn (a k) ζ) (δ := fun d => a k ^ (ζ * d)) (ha k).le
        (dtOwn_zero_one (ha k) hζ.ne').2 (by rw [mul_one])
    have hS : G3ShapeWith ((kindTimeCount a ζ).pure k) durDagDomainT (dtOwn (a' k) ζ')
        (fun d => a' k ^ (ζ' * d)) ζ' := fun w m v r =>
      kindDtCount_shape a' (fun _ => ζ') k w m v (e.countRecD r)
    exact ⟨shape_exponent (ha k) hU hS, (shape_unit_values hU hS).2⟩
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  have hz := (key k₀).1
  refine ⟨funext fun k => ?_, hz.symm⟩
  have h := (key k).2
  rw [mul_one, hz] at h
  exact ((Real.rpow_left_inj (ha' k).le (ha k).le hζ.ne').1 h).symm

end SafeAgents
