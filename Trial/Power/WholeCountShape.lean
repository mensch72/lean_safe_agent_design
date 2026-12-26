import Trial.Power.WholeCountIff

/-!
# Trial: The form of a count while nothing is said on random waits and on the weight of an action

The rivals of the note's count differ from it in two axioms: the reading of a random wait (V4), and
whether the weight of an action is read as a volume (V1). This file says what the other axioms
leave open.

* `exists_shape`: a count that meets (V0), (V2), (V3), (V5), (V6) and the weaker `AxiomV1Apart` is
  `V(s) = 1 + ∑ G(α) v^(1−ζ) B(μ) V(s′)` over the waypoints of `s`, with one exponent `ζ > 0`, the
  weight `α` of the action, the volume `v` of the state and the law `μ` of the wait.
  `Trial/Power/WholeCountMean.lean` and `Trial/Power/WholeCountCopies.lean` determine `G` and `B`
  from the axioms of the rivals.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeCount

variable {H A Ar : Type} {𝒟 : HierClass H A Ar} {p₀ : ℝ}

/-- the waypoints that a situation shows fit the weights of the actions in its model.

* `hp`: `0 < p₀`
* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `Vbar`: the hierarchy and its counts at the edge (implicit)
* `hC`: they are sound
* `p₀`, `V`, `h`: as in `Hierarchy.Shows` (implicit)
* `ix`, `up`: the situation (implicit)
* `m`: its data (implicit)
* `hs`: the situation shows them
* `e`: a waypoint (implicit)
* `he`: it is in `m`
* `h1`: the count after it is at least 1

The result is that `e` fits the weights of the human's actions in the finest model. -/
theorem Hierarchy.Shows.fits {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St}
    {Vbar : H → Sit ι St → ℝ} (hC : CountClass ι St Hy Vbar) (hp : 0 < p₀) {V : Sit ι St → ℝ}
    {h : H} {ix : Σ i, St i} {up : Sit ι St} {m : Multiset WayDatum}
    (hs : Hy.Shows p₀ V h (ix :: up) m) {e : WayDatum} (he : e ∈ m) (h1 : 1 ≤ e.later) :
    e.Fits ((Hy.model ix.1).actW h) := by
  rw [← hs.data] at he
  obtain ⟨_, hv, hw, _⟩ := Hy.of_mem_wayData hC hp hs.settled hs.inside he
  refine ⟨?_, hv, hw, h1⟩
  obtain ⟨y, _, he⟩ := Multiset.mem_bind.1 he
  obtain ⟨s', _, rfl⟩ := Multiset.mem_map.1 he
  cases hy : y.1 with
  | none => exact Or.inl (by simp)
  | some a => exact Or.inr ⟨a, by simp⟩

/-- **With no human or no action of the robot** the edge and the hand-overs determine the count.

* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `Φ`: a function of the data (implicit)
* `hΦ`: it is at least 1 on good data
* `F`: a count (implicit)
* `hedge`, `hhand`: its two axioms
* `hE`: there is no human, or no action of the robot
* `ι`, `St`, `Hy`, `Vbar`: a hierarchy with counts at the edge (implicit)
* `hD`: it is in the class

The result is that `F` is the count that is `Φ` of the data. -/
theorem eq_localCount_of_isEmpty (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) {Φ : Multiset WayDatum → ℝ}
    (hΦ : ∀ m : Multiset WayDatum, (∀ e ∈ m, e.Good) → 1 ≤ Φ m) {F : HierCount ℝ ℝ H A Ar}
    (hedge : AxiomV0Edge F 𝒟) (hhand : AxiomV0Hand F 𝒟) (hE : IsEmpty H ∨ IsEmpty Ar) {ι : Type}
    {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {Vbar : H → Sit ι St → ℝ}
    (hD : 𝒟 ι St Hy Vbar) : F ι St Hy Vbar = localCount p₀ Φ ι St Hy Vbar := by
  rcases hE with hH | hAr
  · exact funext fun h => (hH.false h).elim
  refine eq_localCount h𝒟 hp hΦ hedge hhand ?_ hD
  rintro _ _ Hy h _ ⟨Vbar, hD, rfl⟩ s m hs _
  cases s with
  | nil => exact absurd hs.inside (by simp [Hierarchy.atEdge])
  | cons ix up =>
    obtain ⟨a, _⟩ := ((h𝒟.sound hD).sound.model ix.1).menu_nonempty ix.2 hs.inside
    exact (hAr.false a).elim

/-- **The form of the count without (V4) and with the weaker (V1).**

* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `r`, `h₀`: an action of the robot and a human
* `F`: the count (implicit)
* `h1`: the weaker (V1), with the weight of the action apart from the volume of the state
* `hF`: the axioms (V0), (V2), (V3), (V5), (V6)

The result is a function `Φ` of the data and an exponent `ζ > 0` such that

* the count is `Φ` of the data, and `Φ` meets the axioms on data that fit any positive weights;
* a waypoint at which the human lands at once gains `v^(1−ζ) c^ζ x`;
* `V(s) = 1 + ∑ G(α) v^(1−ζ) B(μ) V(s′)` at every situation that shows data, with
  `G(α) = gain Φ ⟨α, 1, δ₀, 1⟩` and `B = lawGain Φ`; and an action of weight other than 1 occurs
  only if the humans have an action. -/
theorem exists_shape (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (r : Ar) (h₀ : H) {F : HierCount ℝ ℝ H A Ar}
    (h1 : AxiomV1Apart F p₀ 𝒟) (hF : ∀ a : CountAxiom, a ≠ .sameData → a ≠ .longer →
      a ≠ .someWait → a ≠ .exchange → a.Holds F p₀ 𝒟) :
    ∃ (Φ : Multiset WayDatum → ℝ) (ζ : ℝ), F.Reads p₀ 𝒟 Φ ∧
      (∀ ψ : A → ℝ, (∀ a, 0 < ψ a) → BaseLaws Φ (WayDatum.Fits ψ)) ∧ 0 < ζ ∧
      (∀ v c x, 0 < v → 0 ≤ c → c ≤ 1 → 1 ≤ x → gain Φ (nowDatum v c x) = termReal ζ v c * x) ∧
      ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
        F.On 𝒟 Hy h V → ∀ s m, Hy.Shows p₀ V h s m → (∀ e ∈ m, e.Good) →
          V s = 1 + (m.map fun e => gain Φ ⟨e.act, 1, Meas.pure 0, 1⟩ * e.vol ^ (1 - ζ) *
            lawGain Φ e.law * e.later).sum ∧ ∀ e ∈ m, e.act = 1 ∨ Nonempty A := by
  obtain ⟨Φ, hΦ⟩ := exists_reads h1
  have hedge : AxiomV0Edge F 𝒟 := hF .edge (by simp) (by simp) (by simp) (by simp)
  have hb : ∀ ψ : A → ℝ, (∀ a, 0 < ψ a) → BaseLaws Φ (WayDatum.Fits ψ) := fun ψ hψ => by
    have on := fun {a : CountAxiom} => holds_onData (a := a) h𝒟 hp r h₀ hΦ hedge hψ
    refine ⟨on (a := .theEnd) (hF _ ?_ ?_ ?_ ?_), on (a := .separate) (hF _ ?_ ?_ ?_ ?_),
      on (a := .flat) (hF _ ?_ ?_ ?_ ?_), on (a := .likelier) (hF _ ?_ ?_ ?_ ?_),
      on (a := .unit) (hF _ ?_ ?_ ?_ ?_), on (a := .split) (hF _ ?_ ?_ ?_ ?_)⟩ <;> simp
  obtain ⟨ζ, hζ0, hζ⟩ := (hb (fun _ => 1) fun _ => one_pos).exists_exponent
  refine ⟨Φ, ζ, hΦ, hb, hζ0, hζ, fun ι St Hy h V hV s m hs hm => ?_⟩
  obtain ⟨Vbar, hD, _⟩ := id hV
  have hC := h𝒟.sound hD
  cases s with
  | nil => exact absurd hs.inside (by simp [Hierarchy.atEdge])
  | cons ix up =>
    have hf : ∀ e ∈ m, e.Fits ((Hy.model ix.1).actW h) := fun e he =>
      hs.fits hC hp he (hm e he).one_le
    have hb' := hb _ fun a => (hC.sound.model ix.1).actW_pos h a
    refine ⟨?_, fun e he => (hf e he).act.imp_right fun ⟨a, _⟩ => ⟨a⟩⟩
    rw [hΦ _ _ Hy h V hV _ m hs, hb'.sum hf]
    exact congrArg (fun x => 1 + Multiset.sum x)
      (Multiset.map_congr rfl fun e he => hb'.gain_form hζ (hf e he))

end SafeAgents
