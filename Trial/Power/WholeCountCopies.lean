import Trial.Power.WholeCountMean

/-!
# Trial: the rival count with another exponent for the weight of an action

In the note's count the weight `α` of an action and the volume `v` of a state enter only as the
product `α v` (V1). The rivals of this file read them apart. `AxiomV6Act θ` says what the split of
an action in two copies does: aiming with the copy of weight `α` out of `α + α′` succeeds with the
share `(α/(α+α′))^θ` of the probability.

* `copiesCount θ ζ ω p₀`: the count `V(s) = 1 + ∑ α^(1−θζ) v^(1−ζ) κ(μ)^ζ V(s′)`.
* `countAxiomsCopies_iff`: for `θ ≥ 0`, the other eleven axioms, the weaker (V1)
  (`AxiomV1Apart`) and `AxiomV6Act θ` hold exactly for the counts `copiesCount θ ζ ω p₀` with
  `ζ > 0` and `ω ≥ 0`.
* `copiesCount_sameData_iff`: (V1) holds in addition exactly for `θ = 1`, and then the count is the
  note's (`copiesCount_one`).

So `θ = 1` (the shares are in proportion to the weights) gives the exponent `1 − ζ` of the volume of
a state, and `θ = 0` (the human can aim with each copy as well as with the one before) gives the
exponent 1: the weight of an action counts linearly.

**Status**: definitions for review; every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeCount

variable {H A Ar : Type} {𝒟 : HierClass H A Ar} {p₀ : ℝ}

/-- **The count that reads the weight of an action with another exponent** (for review).

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `θ`: the exponent of the shares, as in `AxiomV6Act`
* `ζ`, `ω`: the exponent and the discount rate
* `p₀`: the yardstick

The result is the count on hierarchies with `V(s) = 1 + ∑ α^(1−θζ) v^(1−ζ) κ(μ)^ζ V(s′)`, the given
counts at the edge and the mean at a hand-over. -/
noncomputable def copiesCount (θ ζ ω p₀ : ℝ) : HierCount ℝ ℝ H A Ar :=
  localCount p₀ (famCount id id (1 - θ * ζ) (1 - ζ) (capRead ζ ω))

namespace WholeCount

/-- the shares of the two copies of an action add up.

* `θ`, `ζ`: the exponents (implicit)
* `α`, `α'`: the weights of the copies (implicit)
* `hα`, `hα'`: they are positive

The result is the equation that makes the split of an action change nothing. -/
theorem share_split {θ ζ α α' : ℝ} (hα : 0 < α) (hα' : 0 < α') :
    (α + α') ^ (1 - θ * ζ) = α ^ (1 - θ * ζ) * ((α / (α + α')) ^ θ) ^ ζ +
      α' ^ (1 - θ * ζ) * ((α' / (α + α')) ^ θ) ^ ζ := by
  have hS : 0 < α + α' := add_pos hα hα'
  have h : ∀ x : ℝ, 0 < x → x ^ (1 - θ * ζ) * ((x / (α + α')) ^ θ) ^ ζ =
      x * (α + α') ^ (-(θ * ζ)) := fun x hx => by
    rw [← Real.rpow_mul (div_pos hx hS).le, Real.div_rpow hx.le hS.le, Real.rpow_neg hS.le,
      Real.rpow_sub hx, Real.rpow_one]
    have h1 := (Real.rpow_pos_of_pos hx (θ * ζ)).ne'
    have h2 := (Real.rpow_pos_of_pos hS (θ * ζ)).ne'
    field_simp
  rw [h α hα, h α' hα', ← add_mul, sub_eq_add_neg, Real.rpow_add hS, Real.rpow_one]

/-- the conditions of the axioms other than (V1) do not read the exponent of the action's weight.

* `β`: that exponent
* `ζ`, `ω`: the exponent and the discount rate (implicit)
* `hζ`, `hω`: `0 < ζ` and `0 ≤ ω`
* `a`: the axiom (implicit)
* `ha`: it is not `sameData`

The result is `FamCond` for `a`. -/
theorem famCond_copies (β : ℝ) {ζ ω : ℝ} (hζ : 0 < ζ) (hω : 0 ≤ ω) {a : CountAxiom}
    (ha : a ≠ .sameData) : FamCond id id β (1 - ζ) (capRead ζ ω) a := by
  have h := famCond_note hζ a fun _ => hω
  cases a with
  | sameData => exact absurd rfl ha
  | _ => exact h

end WholeCount

/-- the rival count does not change when an action is split with these shares.

* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `θ`: the exponent of the shares
* `ζ`: the exponent (implicit)
* `hζ`: `0 < ζ`
* `ω`: the discount rate

The result is `AxiomV6Act θ`. -/
theorem copiesCount_split (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (θ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (ω : ℝ) :
    AxiomV6Act θ (copiesCount θ ζ ω p₀) p₀ 𝒟 := by
  intro ι St Hy h V hV k α α' n s s' hs hs'
  have hr := localCount_reads h𝒟 p₀ (famCount id id (1 - θ * ζ) (1 - ζ) (capRead ζ ω)) _ _ Hy h V hV
  obtain ⟨Vbar, hD, _⟩ := hV
  have good := fun {s : Sit ι St} {m : Multiset WayDatum} (hs : Hy.Shows p₀ V h s m) {e : WayDatum}
    (he : e ∈ m) => Hy.of_mem_wayData (h𝒟.sound hD) hp hs.settled hs.inside (hs.data ▸ he)
  have hα : 0 < α := (good hs' (Multiset.mem_cons_self _ _)).1
  have hα' : 0 < α' :=
    (good hs' (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))).1
  have hμ : IsWaitLaw k.law := (good hs (Multiset.mem_cons_self _ _)).2.2.1
  have hS := add_pos hα hα'
  have hB : ∀ r : ℝ, 0 < r → capRead ζ ω (r • k.law) = r ^ ζ * capRead ζ ω k.law := fun r hr => by
    have h := famCond_note (ω := ω) hζ .split (fun h => by simp at h) k.law r hμ hr
    rwa [sub_sub_cancel] at h
  rw [hr s _ hs, hr s' _ hs']
  simp only [famCount, Multiset.map_cons, Multiset.sum_cons, id]
  rw [hB _ (Real.rpow_pos_of_pos (div_pos hα hS) θ), hB _ (Real.rpow_pos_of_pos (div_pos hα' hS) θ),
    share_split hα hα']
  ring

/-- `θ = 1` gives the note's count.

* `H`, `A`, `Ar`, `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `m`: the parameters of the metric
* `hp`: `0 < m.p₀`
* `ι`, `St`, `Hy`, `Vbar`: a hierarchy with counts at the edge (implicit)
* `hD`: it is in the class

The result is `copiesCount 1 m.ζ m.ωH m.p₀ = Hierarchy.metricV m` there. -/
theorem copiesCount_one (h𝒟 : 𝒟.Rich) (m : MetricPar) (hp : 0 < m.p₀) {ι : Type} {St : ι → Type}
    {Hy : Hierarchy ℝ ℝ H A Ar ι St} {Vbar : H → Sit ι St → ℝ} (hD : 𝒟 ι St Hy Vbar) :
    copiesCount 1 m.ζ m.ωH m.p₀ ι St Hy Vbar = Hy.metricV m Vbar := by
  rw [metricV_eq_localCount h𝒟 m hp hD]
  refine eq_localCount h𝒟 hp (one_le_dataCount _ _) (localCount_edge h𝒟 m.p₀ _)
    (localCount_hand h𝒟 m.p₀ _) (fun ι St Hy h V hV s D hs hm => ?_) hD
  rw [localCount_reads h𝒟 m.p₀ _ ι St Hy h V hV s D hs, one_mul, dataCount_eq_famCount _ _ hm]

/-- **`AxiomV6Act` on the data**, for a waypoint at which the human lands at once.

* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `r`, `h`: an action of the robot and a human
* `F`, `Φ`: a count and a function of the data (implicit)
* `hΦ`: the count is `Φ` of the data
* `hedge`: it has the given values at the edge
* `θ`: the exponent of the shares (implicit)
* `hθ`: `0 ≤ θ`
* `ha`: the axiom
* `ψ`: the weights of the actions (implicit)
* `hψ`: they are positive
* `a`, `b`, `c`: three actions (implicit)
* `hc`: the weight of `c` is the sum of the weights of `a` and `b`

The result is that the action `c` counts as much as the two copies `a` and `b`. -/
theorem AxiomV6Act.onData (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (r : Ar) (h : H) {F : HierCount ℝ ℝ H A Ar}
    {Φ : Multiset WayDatum → ℝ} (hΦ : F.Reads p₀ 𝒟 Φ) (hedge : AxiomV0Edge F 𝒟) {θ : ℝ}
    (hθ : 0 ≤ θ) (ha : AxiomV6Act θ F p₀ 𝒟) {ψ : A → ℝ} (hψ : ∀ a, 0 < ψ a) {a b c : A}
    (hc : ψ c = ψ a + ψ b) : Φ {⟨ψ c, 1, Meas.pure 0, 1⟩} =
      Φ (⟨ψ a, 1, (ψ a / ψ c) ^ θ • Meas.pure 0, 1⟩ ::ₘ
        {⟨ψ b, 1, (ψ b / ψ c) ^ θ • Meas.pure 0, 1⟩}) := by
  have hS := hψ c
  have fit : ∀ x : A, ψ x ≤ ψ c →
      WayDatum.Fits ψ ⟨ψ x, 1, (ψ x / ψ c) ^ θ • Meas.pure 0, 1⟩ := fun x hx =>
    ⟨Or.inr ⟨x, rfl⟩, one_pos, isWaitLaw_sure le_rfl
      (Real.rpow_nonneg (div_pos (hψ x) hS).le _)
      (Real.rpow_le_one (div_pos (hψ x) hS).le ((div_le_one hS).2 hx) hθ), le_rfl⟩
  have ha' := fit a (by rw [hc]; linarith [hψ b])
  have hb' := fit b (by rw [hc]; linarith [hψ a])
  obtain ⟨X, Hy, V, s, hV, hs, e⟩ := exists_shown h𝒟 hp r h hΦ hedge hψ
    (fun i : Bool => bif i then {⟨ψ c, 1, Meas.pure 0, 1⟩} else
      ⟨ψ a, 1, (ψ a / ψ c) ^ θ • Meas.pure 0, 1⟩ ::ₘ
        {⟨ψ b, 1, (ψ b / ψ c) ^ θ • Meas.pure 0, 1⟩}) fun i x hi => by
      cases i with
      | true =>
        change x ∈ {_} at hi
        rw [Multiset.mem_singleton.1 hi]
        exact ⟨Or.inr ⟨c, rfl⟩, one_pos, isWaitLaw_pure le_rfl, le_rfl⟩
      | false =>
        have hi' : x ∈ (⟨ψ a, 1, (ψ a / ψ c) ^ θ • Meas.pure 0, 1⟩ ::ₘ
          {⟨ψ b, 1, (ψ b / ψ c) ^ θ • Meas.pure 0, 1⟩} : Multiset WayDatum) := hi
        rcases Multiset.mem_cons.1 hi' with rfl | hi
        · exact ha'
        · rw [Multiset.mem_singleton.1 hi]
          exact hb'
  have h1 := ha _ _ Hy h V hV ⟨1, 1, Meas.pure 0, 1⟩ (ψ a) (ψ b) 0 (s true) (s false)
    (by rw [← hc]; exact hs true) (by rw [← hc]; exact hs false)
  rw [e, e] at h1
  exact h1

/-- **The axioms with the split of an action characterise the rival counts.** On a rich class of
hierarchies, with the yardstick `p₀ > 0` and at least three actions of the humans: a count meets the
axioms (V0) to (V6) with the weaker `AxiomV1Apart` in place of `AxiomV1`, and `AxiomV6Act θ`,
exactly if it is `copiesCount θ ζ ω p₀` for some exponent `ζ > 0` and some discount rate `ω ≥ 0`.

* `H`, `A`, `Ar`: the humans, their actions and the robot's actions (implicit)
* `𝒟`: the class of hierarchies with counts at the edge (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `hA`: there are three different actions; so an action and its two copies can occur in one model
* `θ`: the exponent of the shares (implicit)
* `hθ`: `0 ≤ θ`, so that the shares are at most 1
* `F`: the count on hierarchies

The result is the equivalence; the two counts are equal at every situation, for every human. -/
theorem countAxiomsCopies_iff (h𝒟 : 𝒟.Rich) (hp : 0 < p₀)
    (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) {θ : ℝ} (hθ : 0 ≤ θ) (F : HierCount ℝ ℝ H A Ar) :
    ((∀ a : CountAxiom, a ≠ .sameData → a.Holds F p₀ 𝒟) ∧ AxiomV1Apart F p₀ 𝒟 ∧
      AxiomV6Act θ F p₀ 𝒟) ↔ ∃ ζ ω : ℝ, 0 < ζ ∧ 0 ≤ ω ∧
        ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (Vbar : H → Sit ι St → ℝ),
          𝒟 ι St Hy Vbar → F ι St Hy Vbar = copiesCount θ ζ ω p₀ ι St Hy Vbar := by
  classical
  constructor
  · rintro ⟨hF, h1, hact⟩
    have hedge : AxiomV0Edge F 𝒟 := hF .edge (by simp)
    have hhand : AxiomV0Hand F 𝒟 := hF .handOver (by simp)
    by_cases hE : IsEmpty H ∨ IsEmpty Ar
    · exact ⟨1, 0, one_pos, le_rfl, fun ι St Hy Vbar hD => eq_localCount_of_isEmpty h𝒟 hp
        (one_le_famCount (famBase_note 1 0)) hedge hhand hE hD⟩
    obtain ⟨hH, hAr⟩ := not_or.1 hE
    obtain ⟨h₀⟩ := not_isEmpty_iff.1 hH
    obtain ⟨r⟩ := not_isEmpty_iff.1 hAr
    obtain ⟨Φ, ζ, hΦ, hb, hζ0, hζ, hV⟩ := exists_shape h𝒟 hp r h₀ h1 fun a ha _ _ _ => hF a ha
    have hψ : ∀ a : A, (0 : ℝ) < (fun _ => 1) a := fun _ => one_pos
    have on := fun {a : CountAxiom} => holds_onData (a := a) h𝒟 hp r h₀ hΦ hedge hψ
    obtain ⟨ω, hω0, hω⟩ := (hb _ hψ).exists_capRead hζ0 hζ (on (hF .longer (by simp)))
      (on (hF .someWait (by simp))) (on (hF .exchange (by simp)))
    -- the weight of an action
    have hG : ∀ α : ℝ, 0 < α → gain Φ ⟨α, 1, Meas.pure 0, 1⟩ = α ^ (1 - θ * ζ) := by
      obtain ⟨a, b, c, hab, hac, hbc⟩ := hA
      have form : ∀ α p : ℝ, 0 < α → 0 ≤ p → p ≤ 1 → gain Φ ⟨α, 1, p • Meas.pure 0, 1⟩ =
          gain Φ ⟨α, 1, Meas.pure 0, 1⟩ * p ^ ζ := fun α p hα hp0 hp1 => by
        have h := (hb (fun _ => α) fun _ => hα).gain_form hζ (e := ⟨α, 1, p • Meas.pure 0, 1⟩)
          ⟨Or.inr ⟨a, rfl⟩, one_pos, isWaitLaw_sure le_rfl hp0 hp1, le_rfl⟩
        rw [h, Real.one_rpow, mul_one, mul_one]
        exact congrArg _ (BaseLaws.lawGain_now hζ p hp0 hp1)
      have pos : ∀ α : ℝ, 0 < α → 0 ≤ gain Φ ⟨α, 1, Meas.pure 0, 1⟩ := fun α hα => by
        have h := (hb (fun _ => α) fun _ => hα).likelier ⟨α, 1, 0, 1⟩ 0 1 0 zero_lt_one
          ⟨Or.inr ⟨a, rfl⟩, one_pos, isWaitLaw_sure le_rfl le_rfl zero_le_one, le_rfl⟩
          ⟨Or.inr ⟨a, rfl⟩, one_pos, isWaitLaw_sure le_rfl zero_le_one le_rfl, le_rfl⟩ forall_none
        have h0 := form α 0 hα le_rfl zero_le_one
        rw [Real.zero_rpow hζ0.ne', mul_zero] at h0
        have h2 : gain Φ ⟨α, 1, (0 : ℝ) • Meas.pure 0, 1⟩ <
            gain Φ ⟨α, 1, (1 : ℝ) • Meas.pure 0, 1⟩ := sub_lt_sub_right h 1
        rw [h0, one_smul] at h2
        exact h2.le
      have add : ∀ α α' : ℝ, 0 < α → 0 < α' →
          gain Φ ⟨α + α', 1, Meas.pure 0, 1⟩ * (α + α') ^ (θ * ζ) =
            gain Φ ⟨α, 1, Meas.pure 0, 1⟩ * α ^ (θ * ζ) +
              gain Φ ⟨α', 1, Meas.pure 0, 1⟩ * α' ^ (θ * ζ) := fun α α' hα hα' => by
        have hS := add_pos hα hα'
        let ψ : A → ℝ := fun x => if x = a then α else if x = b then α' else α + α'
        have ea : ψ a = α := by simp [ψ]
        have eb : ψ b = α' := by simp [ψ, hab.symm]
        have ec : ψ c = α + α' := by simp [ψ, hac.symm, hbc.symm]
        have hψ' : ∀ x, 0 < ψ x := fun x => by
          show 0 < (if x = a then α else if x = b then α' else α + α')
          split_ifs
          exacts [hα, hα', hS]
        have h := hact.onData h𝒟 hp r h₀ hΦ hedge hθ hψ' (by rw [ea, eb, ec] : ψ c = ψ a + ψ b)
        rw [ea, eb, ec] at h
        have sh : ∀ x : ℝ, 0 < x → x ≤ α + α' → 0 ≤ (x / (α + α')) ^ θ ∧ (x / (α + α')) ^ θ ≤ 1 :=
          fun x hx hxS => ⟨Real.rpow_nonneg (div_pos hx hS).le _,
            Real.rpow_le_one (div_pos hx hS).le ((div_le_one hS).2 hxS) hθ⟩
        obtain ⟨s1, s2⟩ := sh α hα (by linarith)
        obtain ⟨s3, s4⟩ := sh α' hα' (by linarith)
        have hsum := (hb ψ hψ').sum (m := ⟨α, 1, (α / (α + α')) ^ θ • Meas.pure 0, 1⟩ ::ₘ
          {⟨α', 1, (α' / (α + α')) ^ θ • Meas.pure 0, 1⟩}) fun e he => by
            rcases Multiset.mem_cons.1 he with rfl | he
            · exact ⟨Or.inr ⟨a, ea⟩, one_pos, isWaitLaw_sure le_rfl s1 s2, le_rfl⟩
            · rw [Multiset.mem_singleton.1 he]
              exact ⟨Or.inr ⟨b, eb⟩, one_pos, isWaitLaw_sure le_rfl s3 s4, le_rfl⟩
        rw [Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
          Multiset.sum_singleton, form α _ hα s1 s2, form α' _ hα' s3 s4] at hsum
        have pw : ∀ x : ℝ, 0 < x → ((x / (α + α')) ^ θ) ^ ζ * (α + α') ^ (θ * ζ) = x ^ (θ * ζ) :=
          fun x hx => by
            rw [← Real.rpow_mul (div_pos hx hS).le, Real.div_rpow hx.le hS.le,
              div_mul_cancel₀ _ (Real.rpow_pos_of_pos hS _).ne']
        rw [gain, h, hsum, ← pw α hα, ← pw α' hα']
        ring
      intro α hα
      have h := eq_mul_of_add (G := fun α => gain Φ ⟨α, 1, Meas.pure 0, 1⟩ * α ^ (θ * ζ))
        (fun v hv => mul_nonneg (pos v hv) (Real.rpow_pos_of_pos hv _).le) add hα
      have h11 := hζ 1 1 1 one_pos zero_le_one le_rfl le_rfl
      rw [nowDatum, one_smul, termReal, Real.one_rpow, Real.one_rpow] at h11
      simp only [h11, Real.one_rpow, one_mul] at h
      rw [Real.rpow_sub hα, Real.rpow_one, eq_div_iff (Real.rpow_pos_of_pos hα _).ne', h]
    refine ⟨ζ, ω, hζ0, hω0, fun ι St Hy Vbar hD =>
      eq_localCount h𝒟 hp (one_le_famCount (famBase_note ζ ω)) hedge hhand ?_ hD⟩
    intro ι St Hy h V hV' s m hs hm
    rw [(hV ι St Hy h V hV' s m hs hm).1, famCount]
    refine congrArg (fun x => 1 + Multiset.sum x) (Multiset.map_congr rfl fun e he => ?_)
    rw [hG _ (hm e he).act_pos, hω _ (hm e he).wait]
    rfl
  · rintro ⟨ζ, ω, hζ, hω, hF⟩
    have on : ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H)
        (V : Sit ι St → ℝ), F.On 𝒟 Hy h V → (copiesCount θ ζ ω p₀).On 𝒟 Hy h V :=
      fun ι St Hy h V ⟨Vbar, hD, e⟩ => ⟨Vbar, hD, by rw [← hF ι St Hy Vbar hD]; exact e⟩
    have hr := localCount_reads (H := H) (A := A) (Ar := Ar) h𝒟 p₀
      (famCount id id (1 - θ * ζ) (1 - ζ) (capRead ζ ω))
    refine ⟨fun a ha => (famCount_holds h𝒟 hp (famBase_note ζ ω)
      (famCond_copies _ hζ hω ha)).congr fun ι St Hy Vbar hD => (hF ι St Hy Vbar hD).symm,
      fun _ _ Hy h V hV _ _ Hy' h' V' hV' s s' m hs hs' =>
        (hr _ _ Hy h V (on _ _ _ _ _ hV) s m hs).trans
          (hr _ _ Hy' h' V' (on _ _ _ _ _ hV') s' m hs').symm,
      fun ι St Hy h V hV => copiesCount_split h𝒟 hp θ hζ ω ι St Hy h V (on _ _ _ _ _ hV)⟩

/-- **(V1) holds for the rival count exactly for `θ = 1`**, if the humans have an action.

* `[Nonempty H]`, `[Nonempty A]`, `[Nonempty Ar]`: `H` is not empty; `A` is not empty; `Ar` is not
  empty
* `H`, `A`, `Ar`: there are a human, an action of the humans and one of the robot (implicit)
* `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `θ`: the exponent of the shares
* `ζ`: the exponent (implicit)
* `hζ`: `0 < ζ`
* `ω`: the discount rate

The result is the equivalence. -/
theorem copiesCount_sameData_iff [Nonempty H] [Nonempty A] [Nonempty Ar] (h𝒟 : 𝒟.Rich)
    (hp : 0 < p₀) (θ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (ω : ℝ) :
    AxiomV1 (copiesCount θ ζ ω p₀ : HierCount ℝ ℝ H A Ar) p₀ 𝒟 ↔ θ = 1 := by
  constructor
  · intro h1
    obtain ⟨h⟩ := ‹Nonempty H›
    obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨r⟩ := ‹Nonempty Ar›
    have h2 := holds_onData (a := .sameData) h𝒟 hp r h (localCount_reads h𝒟 p₀ _)
      (localCount_edge h𝒟 p₀ _) (ψ := fun _ : A => 2) (fun _ => two_pos) h1
      {⟨2, 1, Meas.pure 0, 1⟩} fun e he => by
        rw [Multiset.mem_singleton.1 he]
        exact ⟨Or.inr ⟨a, rfl⟩, one_pos, isWaitLaw_pure le_rfl, le_rfl⟩
    have e0 : capRead ζ ω (Meas.pure 0) = 1 :=
      (famCond_note (ω := ω) hζ .unit fun h => by simp at h).1
    simp only [famCount, Multiset.map_singleton, Multiset.sum_singleton, WayDatum.joint, id, e0,
      Real.one_rpow, mul_one, one_mul, add_right_inj] at h2
    have h3 := (Real.strictMono_rpow_of_base_gt_one (one_lt_two (α := ℝ))).injective h2
    exact mul_right_cancel₀ hζ.ne' (by linarith : θ * ζ = 1 * ζ)
  · rintro rfl
    exact famCount_holds (a := .sameData) h𝒟 hp (famBase_note ζ ω)
      (show 1 - 1 * ζ = 1 - ζ by rw [one_mul])

end SafeAgents
