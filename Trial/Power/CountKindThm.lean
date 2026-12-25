import SafeAgents.Power.Axioms.CountSMCherry
import Trial.Power.CountKindExp
import Trial.Power.CountSMCounts

/-!
# Trial: events of different kinds, 4: the characterisation (wave 12)

What the axioms on a count that reads the kinds of the events leave open (question B4 for events of
different kinds within one model; step (g) of `notes/phase-a-g-semimarkov.md`, Section 5).

* **The characterisation** (`firstTheoremCountKinds`): each kind alone counted as in step G1, REC
  with a rule for each kind and (C1) on the labelled sequences hold together only for
  `V(s) = 1 + Σ_c (a_k q(s, c))^ζ V(c)`, with one exponent `ζ > 0` and a discount `a_k > 0` for the
  kind `k` of the round from `s`. So every event of every kind is a goal with the weight 1, whoever
  decides in it.
* **The converse** (`kindCount_axioms`): every such count meets the three axioms, on the acyclic
  graphs. So the discounts of the kinds need not agree (`kindDiscounts_free`): the axioms leave a
  kind its discount and nothing else.
* **A discount for each kind is a duration for each kind** (`kindCount_eq_perStateCount`): with
  `a_k = b^(w_k)` the count is the per-state count of step G3 on the model in which an event of the
  kind `k` takes the time `w_k`. Whether a kind may differ from another is then the question how
  much time its events take.

**Status**: every claim is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

variable {n : ℕ} {St Ar Ah Γ κ : Type}

/-- with events of one kind the count with a rule for each kind is N2, as an object: the two folds
are the same, in every model.

* `κ`: the kinds (implicit)
* `a`, `ζ`: the discounts and the exponents
* `k`: the kind

The result is `(kindCount a ζ).pure k = n2Count (a k) (ζ k)`. -/
theorem kindCount_pure_eq (a ζ : κ → ℝ) (k : κ) :
    (kindCount a ζ).pure k = n2Count (a k) (ζ k) := by
  have key : ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ)
      (πr : St → FinDist ℝ Ar) (h : Fin n) (f : Multiset (ℝ × ℝ) → ℝ) (m : ℕ) (s : St),
      M.stateFold πr h (fun _ => f) m s = M.treeFold πr h f m s := by
    intro n St Ar Ah Γ M πr h f m
    induction m with
    | zero => intro s; rfl
    | succ m ih =>
      intro s
      simp only [RoundModel.stateFold, RoundModel.treeFold, ih]
  unfold KindCountObject.pure kindCount n2Count
  congr 1
  funext n St Ar Ah Γ M πr h s
  exact key M πr h _ _ s

/-- **Every count with one exponent and a discount for each kind meets the axioms**: each kind alone
is counted as in step G1, REC holds with a rule for each kind, and (C1) holds on the labelled
sequences, on the acyclic graphs.

* `κ`: the kinds (implicit)
* `a`: the discounts (implicit)
* `ζ`: the exponent (implicit)
* `ha`: `0 < a k` for every kind
* `hζ`: `0 < ζ`

The result is the conjunction of the three axioms for `kindCount a (fun _ => ζ)`. -/
theorem kindCount_axioms {a : κ → ℝ} {ζ : ℝ} (ha : ∀ k, 0 < a k) (hζ : 0 < ζ) :
    AxiomKindPure (kindCount a fun _ => ζ) ∧ AxiomRecKind (kindCount a fun _ => ζ) ∧
      AxiomC1Kind (kindCount a fun _ => ζ) singletonDagDomain := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [kindCount_pure_eq]
    exact n2Count_axioms (ha k) hζ singletonDagDomain_sub
  · rintro k m v v' ⟨n, St, Ar, Ah, Γ, M, lab, πr, h, s, hA, hk, hm, hv⟩
      ⟨n', St', Ar', Ah', Γ', M', lab', πr', h', s', hA', hk', hm', hv'⟩
    rw [← hv, ← hv', kindCount_rec a _ hA.1.1.form, kindCount_rec a _ hA'.1.1.form, hm, hm', hk,
      hk']
  · intro n St Ar Ah Γ n' St' Ar' Ah' Γ' M M' lab lab' πr πr' h h' s s' hA hA' hg
    rw [kindCount_eq_goals (fun k => (ha k).le) ζ hA.1.1 hA.2 lab h _ s le_rfl,
      kindCount_eq_goals (fun k => (ha k).le) ζ hA'.1.1 hA'.2 lab' h' _ s' le_rfl, hg]

/-- **The characterisation of a count that reads the kinds of the events** (question B4 for events
of different kinds): if every kind alone is counted as in step G1, REC holds with a rule for each
kind and (C1) holds on the labelled sequences (on trees is enough), then there are one exponent
`ζ > 0` and a discount `a_k > 0` for each kind such that on every model of 𝒟₁, with every
labelling, `V(s) = 1 + Σ_c (a_k q(s, c))^ζ V(c)`, `k` the kind of the round from `s`.

**Status**: proved in Lean (`firstTheoremCountKinds`); the converse is `kindCount_axioms`.

The result is the proposition. -/
def FirstTheoremCountKinds : Prop :=
  ∀ (κ : Type) (V : KindCountObject κ), AxiomKindPure V → AxiomRecKind V →
    AxiomC1Kind V singletonTreeDomain →
    ∃ (a : κ → ℝ) (ζ : ℝ), (∀ k, 0 < a k) ∧ 0 < ζ ∧
      ∀ {n : ℕ} {St Ar Ah Γ : Type} (M : RoundModel n St Ar Ah Γ ℝ) (lab : St → κ)
        (πr : St → FinDist ℝ Ar) (h : Fin n) (s : St), Adm singletonDagDomain M πr →
        V.val M lab πr h s = (kindCount a fun _ => ζ).val M lab πr h s

/-- `FirstTheoremCountKinds` holds: `firstTheoremCountKindRule` gives a discount and an exponent for
each kind, and `kind_one_exponent` makes the exponents agree.

The result is `FirstTheoremCountKinds`. -/
theorem firstTheoremCountKinds : FirstTheoremCountKinds := by
  intro κ V hP hR hC
  obtain ⟨a, ζ, ha, hζ, hV⟩ := firstTheoremCountKindRule κ V hP hR
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k₀⟩⟩
  · exact ⟨a, 1, ha, one_pos, fun _ lab _ _ s _ => (hκ.false (lab s)).elim⟩
  · refine ⟨a, ζ k₀, ha, hζ k₀, fun M lab πr h s hA => ?_⟩
    have hz : (fun _ : κ => ζ k₀) = ζ := funext fun k =>
      kind_one_exponent ha hζ (fun M lab πr h s hA => hV M lab πr h s hA) hC k₀ k
    rw [hz]
    exact hV M lab πr h s hA

/-- **The axioms do not make the discounts of the kinds agree**: for two kinds and any two positive
discounts there is a count that meets the three axioms, and at the root of a tree of one event it is
`1 + 2 (a_k/2)`, which reads the kind (`ζ = 1`).

* `a₁`, `a₂`: the discounts of the two kinds (implicit)
* `h₁`, `h₂`: they are positive

The result is the three axioms and the two values, on the cherry with the aim probabilities ½. -/
theorem kindDiscounts_free {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    ∃ V : KindCountObject Bool, AxiomKindPure V ∧ AxiomRecKind V ∧
      AxiomC1Kind V singletonDagDomain ∧
      V.val cherryHalf (fun _ => true) unitPolicy 0 0 = 1 + a₁ ∧
      V.val cherryHalf (fun _ => false) unitPolicy 0 0 = 1 + a₂ := by
  have ha : ∀ k : Bool, 0 < (bif k then a₁ else a₂) := by
    rintro (_ | _)
    · exact h₂
    · exact h₁
  obtain ⟨H1, H2, H3⟩ := kindCount_axioms ha one_pos
  refine ⟨_, H1, H2, H3, ?_, ?_⟩
  · rw [kindCount_pure _ _ cherryHalf_wf.form true, cherryHalf_n2_root, Real.rpow_one]
    show 1 + (a₁ * (1 / 2) + a₁ * (1 / 2)) = 1 + a₁
    ring
  · rw [kindCount_pure _ _ cherryHalf_wf.form false, cherryHalf_n2_root, Real.rpow_one]
    show 1 + (a₂ * (1 / 2) + a₂ * (1 / 2)) = 1 + a₂
    ring

/-- **A discount for each kind is a duration for each kind**: with the discounts `b^(w k)` the count
that reads the kinds is the per-state count of step G3, with the discount `b` per unit of time, on
the model in which the round from `s` takes the time `w` of its kind. The equality asks nothing of
the sign of `w`; a duration is at least 0, so for `b < 1` it covers the discounts at most 1.

* `b`: the discount per unit of time (implicit)
* `hb`: `0 < b`
* `ζ`: the exponent
* `w`: the duration of an event of each kind
* `n`, `St`, `Ar`, `Ah`, `Γ`, `κ`: the humans, states, actions, goal labels and kinds (implicit)
* `M`: the model (implicit)
* `hM`: the laws of `M`
* `πr`: the robot's policy (implicit)
* `hπ`: `πr` is a policy on the robot's menus
* `lab`: the kinds
* `h`: the human
* `s`: the state

The result is the equality of the two counts at `s`. -/
theorem kindCount_eq_perStateCount {b : ℝ} (hb : 0 < b) (ζ : ℝ) (w : κ → ℝ)
    {M : RoundModel n St Ar Ah Γ ℝ} (hM : M.WF) {πr : St → FinDist ℝ Ar}
    (hπ : IsPolicy M.robotMenu πr) (lab : St → κ) (h : Fin n) (s : St) :
    (kindCount (fun k => b ^ w k) fun _ => ζ).val M lab πr h s =
      (perStateCount b ζ).val (SemiMarkovModel.ofDur M fun x => w (lab x)) πr h s := by
  unfold perStateCount
  rw [durShapeCount_ofDur]
  refine RoundModel.stateVal_unique hM.form πr h _
    (fun s => (kindCount (fun k => b ^ w k) fun _ => ζ).val M lab πr h s) (fun s => ?_) s
  show (kindCount (fun k => b ^ w k) fun _ => ζ).val M lab πr h s = _
  rw [kindCount_rec _ _ hM.form, n2Rule, durRule]
  congr 1
  rw [← Multiset.sum_map_mul_left, Multiset.map_map, Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun c hc => ?_)
  have hq := RoundModel.aimProb_nonneg (h := h) hM hπ (RoundModel.mem_children.1 hc)
  simp only [Function.comp_apply]
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hb _).le hq, ← Real.rpow_mul hb.le,
    mul_comm (w (lab s)) ζ, mul_assoc]

end SafeAgents
