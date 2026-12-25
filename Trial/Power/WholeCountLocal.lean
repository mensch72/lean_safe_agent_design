import Trial.Power.WholeCountFan

/-!
# Trial: counts that are a function of the data, and the axioms on that function

The bridge between the axioms of a count on hierarchies (`Trial/Power/WholeCountAxioms.lean`) and
statements on a function `Φ` of finite multisets of waypoints.

* `HierCount.Reads`: at every situation the count is `Φ` of the waypoints. A count that meets (V1)
  reads its data through some `Φ` (`exists_reads`).
* `CountAxiom.OnData`: each axiom, read on `Φ`. `holds_onData`: an axiom of the count gives the
  statement on `Φ` for all data that hierarchies can have (by the realisation lemma);
  `onData_holds`: the statement on `Φ` for good data gives the axiom of the count.

That every `Φ` gives a count is in `Trial/Power/WholeCountSolve.lean`.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeCount

variable {H A Ar : Type}

/-- **The count `F` is `Φ` of the waypoints**, at every situation of the class `𝒟` that is settled
and not at the edge.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`: the count
* `p₀`: the yardstick
* `𝒟`: the class of hierarchies
* `Φ`: the function of the data

The result is a proposition. -/
def HierCount.Reads (F : HierCount ℝ ℝ H A Ar) (p₀ : ℝ) (𝒟 : HierClass H A Ar)
    (Φ : Multiset WayDatum → ℝ) : Prop :=
  ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
    F.On 𝒟 Hy h V → ∀ s m, Hy.Shows p₀ V h s m → V s = Φ m

/-- **An axiom, read on a function `Φ` of the data**, for the data that meet `ok`.

* `Φ`: the function of the data
* `ok`: the condition on a waypoint
* the last argument: the name of the axiom

The result is a proposition; it is true for the two axioms that do not speak about the data. -/
def CountAxiom.OnData (Φ : Multiset WayDatum → ℝ) (ok : WayDatum → Prop) : CountAxiom → Prop
  | .edge => True
  | .handOver => True
  | .theEnd => Φ 0 = 1
  | .sameData => ∀ m, (∀ e ∈ m, ok e) → Φ m = Φ (m.map WayDatum.joint)
  | .separate => ∀ e m n, ok e → (∀ a ∈ m, ok a) → (∀ a ∈ n, ok a) →
      Φ (e ::ₘ m) - Φ m = Φ (e ::ₘ n) - Φ n
  | .flat => ∀ (k : WayDatum) m n, ok { k with later := Φ m } → ok { k with later := Φ 0 } →
      (∀ a ∈ m, ok a) → (∀ a ∈ m, ok (k.after a)) → (∀ a ∈ n, ok a) →
        Φ ({ k with later := Φ m } ::ₘ n) = Φ ({ k with later := Φ 0 } ::ₘ (m.map k.after + n))
  | .longer => ∀ (k : WayDatum) (p d d' : ℝ) n, d ≤ d' →
      ok { k with law := p • Meas.pure d } → ok { k with law := p • Meas.pure d' } →
        (∀ a ∈ n, ok a) → Φ ({ k with law := p • Meas.pure d' } ::ₘ n) ≤
          Φ ({ k with law := p • Meas.pure d } ::ₘ n)
  | .someWait => ∃ d p : ℝ, 0 < d ∧ 0 < p ∧ p ≤ 1 ∧ ∀ (k : WayDatum) n,
      ok { k with law := Meas.pure d } → ok { k with law := p • Meas.pure 0 } →
        (∀ a ∈ n, ok a) → Φ ({ k with law := p • Meas.pure 0 } ::ₘ n) ≤
          Φ ({ k with law := Meas.pure d } ::ₘ n)
  | .exchange => ∀ (k : WayDatum) μ μ' ν n, ok { k with law := μ } → ok { k with law := μ' } →
      ok { k with law := μ + ν } → ok { k with law := μ' + ν } → (∀ a ∈ n, ok a) →
        Φ ({ k with law := μ } ::ₘ n) = Φ ({ k with law := μ' } ::ₘ n) →
          Φ ({ k with law := μ + ν } ::ₘ n) = Φ ({ k with law := μ' + ν } ::ₘ n)
  | .likelier => ∀ (k : WayDatum) (p p' : ℝ) n, p < p' →
      ok { k with law := p • Meas.pure 0 } → ok { k with law := p' • Meas.pure 0 } →
        (∀ a ∈ n, ok a) → Φ ({ k with law := p • Meas.pure 0 } ::ₘ n) <
          Φ ({ k with law := p' • Meas.pure 0 } ::ₘ n)
  | .unit => ok ⟨1, 1, Meas.pure 0, Φ 0⟩ → Φ {⟨1, 1, Meas.pure 0, Φ 0⟩} = 2 * Φ 0
  | .split => ∀ (k : WayDatum) (v v' : ℝ) n, ok { k with vol := v + v' } →
      ok { k with vol := v, law := (v / (v + v')) • k.law } →
        ok { k with vol := v', law := (v' / (v + v')) • k.law } → (∀ a ∈ n, ok a) →
          Φ ({ k with vol := v + v' } ::ₘ n) =
            Φ ({ k with vol := v, law := (v / (v + v')) • k.law } ::ₘ
              { k with vol := v', law := (v' / (v + v')) • k.law } ::ₘ n)

/-! ### From the count to the function of the data -/

section ToData

variable {F : HierCount ℝ ℝ H A Ar} {p₀ : ℝ} {𝒟 : HierClass H A Ar}

/-- **A count that meets (V1) is a function of the data.**

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`, `p₀`, `𝒟`: the count, the yardstick and the class (implicit)
* `h1`: the weaker form of (V1)

The result is a function `Φ` with `F.Reads p₀ 𝒟 Φ`. -/
theorem exists_reads (h1 : AxiomV1Apart F p₀ 𝒟) :
    ∃ Φ : Multiset WayDatum → ℝ, F.Reads p₀ 𝒟 Φ := by
  classical
  let P : Multiset WayDatum → ℝ → Prop := fun m x =>
    ∃ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ)
      (s : Sit ι St), F.On 𝒟 Hy h V ∧ Hy.Shows p₀ V h s m ∧ V s = x
  refine ⟨fun m => if hm : ∃ x, P m x then hm.choose else 1, fun ι St Hy h V hV s m hs => ?_⟩
  have hm : ∃ x, P m x := ⟨V s, ι, St, Hy, h, V, s, hV, hs, rfl⟩
  show V s = dite _ _ _
  rw [dite_eq_left hm]
  obtain ⟨ι', St', Hy', h', V', s', hV', hs', e⟩ := hm.choose_spec
  rw [← e]
  exact h1 ι St Hy h V hV ι' St' Hy' h' V' hV' s s' m hs hs'

variable {Φ : Multiset WayDatum → ℝ}

/-- **Every family of data is shown**, at the situations of one hierarchy of the class.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`, `p₀`, `𝒟`, `Φ`: the count, the yardstick, the class and the function (implicit)
* `h𝒟`: the class is rich
* `hp`: `0 < p₀`
* `r`: an action of the robot
* `h`: a human
* `hΦ`: the count is `Φ` of the data
* `hedge`: the count has the given values at the edge
* `ψ`: the weights of the actions (implicit)
* `hψ`: they are positive
* `I`: the family (implicit)
* `l`: the data of each member
* `hl`: they fit the weights

The result is a hierarchy with situations that show the data, where the count is `Φ` of them. -/
theorem exists_shown (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (r : Ar) (h : H) (hΦ : F.Reads p₀ 𝒟 Φ)
    (hedge : AxiomV0Edge F 𝒟) {ψ : A → ℝ} (hψ : ∀ a, 0 < ψ a) {I : Type}
    (l : I → Multiset WayDatum) (hl : ∀ i, ∀ e ∈ l i, e.Fits ψ) :
    ∃ (X : Type) (Hy : Hierarchy ℝ ℝ H A Ar Unit fun _ => X) (V : Sit Unit (fun _ => X) → ℝ)
      (s : I → Sit Unit fun _ => X), F.On 𝒟 Hy h V ∧ (∀ i, Hy.Shows p₀ V h (s i) (l i)) ∧
        ∀ i, V (s i) = Φ (l i) := by
  obtain ⟨X, Hy, Vbar, s, hD, _, hs⟩ := exists_fan h𝒟 hp r hψ l hl one_pos
  have hV : F.On 𝒟 Hy h (F _ _ Hy Vbar h) := ⟨Vbar, hD, rfl⟩
  have hs' := hs h (F _ _ Hy Vbar h) (hedge _ _ Hy Vbar hD h)
  exact ⟨X, Hy, F _ _ Hy Vbar h, s, hV, hs', fun i => hΦ _ _ Hy h _ hV _ _ (hs' i)⟩

/-- the weight 1, no action: the data fit all weights.

* `A`: the humans' actions (implicit)
* `ψ`: the weights of the actions
* `e`: the waypoint (implicit)
* `he`: its data are good

The result is that `e.joint` fits `ψ`. -/
theorem WayDatum.Good.joint_fits (ψ : A → ℝ) {e : WayDatum} (he : e.Good) : e.joint.Fits ψ :=
  ⟨Or.inl rfl, mul_pos he.act_pos he.vol_pos, he.wait, he.one_le⟩

/-- data that fit positive weights are good.

* `A`: the humans' actions (implicit)
* `ψ`: the weights of the actions (implicit)
* `hψ`: they are positive
* `e`: the waypoint (implicit)
* `he`: it fits the weights

The result is `e.Good`. -/
theorem WayDatum.Fits.good {ψ : A → ℝ} (hψ : ∀ a, 0 < ψ a) {e : WayDatum} (he : e.Fits ψ) :
    e.Good := by
  refine ⟨?_, he.vol_pos, he.wait, he.one_le⟩
  rcases he.act with h | ⟨a, h⟩
  · rw [h]; exact one_pos
  · rw [← h]; exact hψ a

/-- **An axiom of the count is a statement on `Φ`**, for all data that fit given weights of the
actions.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`, `p₀`, `𝒟`, `Φ`: the count, the yardstick, the class and the function (implicit)
* `h𝒟`, `hp`, `r`, `h`, `hΦ`, `hedge`: as in `exists_shown`
* `ψ`: the weights of the actions (implicit)
* `hψ`: they are positive
* `a`: the axiom (implicit)
* `ha`: the count meets it

The result is `a.OnData Φ (WayDatum.Fits ψ)`. -/
theorem holds_onData (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (r : Ar) (h : H) (hΦ : F.Reads p₀ 𝒟 Φ)
    (hedge : AxiomV0Edge F 𝒟) {ψ : A → ℝ} (hψ : ∀ a, 0 < ψ a) {a : CountAxiom}
    (ha : a.Holds F p₀ 𝒟) : a.OnData Φ (WayDatum.Fits ψ) := by
  have fan := fun {n : ℕ} (l : Fin n → Multiset WayDatum) =>
    exists_shown h𝒟 hp r h hΦ hedge hψ l
  have cons : ∀ {e : WayDatum} {m : Multiset WayDatum}, e.Fits ψ → (∀ a ∈ m, a.Fits ψ) →
      ∀ a ∈ e ::ₘ m, a.Fits ψ := fun he hm a ha => by
    rcases Multiset.mem_cons.1 ha with rfl | ha
    exacts [he, hm a ha]
  have none : ∀ a ∈ (0 : Multiset WayDatum), a.Fits ψ := fun a ha =>
    absurd ha (Multiset.notMem_zero a)
  cases a with
  | edge => trivial
  | handOver => trivial
  | theEnd =>
    obtain ⟨X, Hy, V, s, hV, hs, e⟩ := fan ![0] (by intro i; fin_cases i; exact none)
    exact (e 0).symm.trans (ha _ _ Hy h V hV _ (hs 0))
  | sameData =>
    intro m hm
    obtain ⟨X, Hy, V, s, hV, hs, e⟩ := fan ![m, m.map WayDatum.joint] (by
      intro i; fin_cases i
      · exact hm
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
        exact ((hm b hb).good hψ).joint_fits ψ)
    refine (e 0).symm.trans ((ha _ _ Hy h V hV _ _ Hy h V hV _ _ _ _ (hs 0) (hs 1) ?_).trans (e 1))
    show m.map WayDatum.joint = (m.map WayDatum.joint).map WayDatum.joint
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun b _ => ?_
    simp [WayDatum.joint]
  | separate =>
    intro b m n hb hm hn
    obtain ⟨X, Hy, V, s, hV, hs, e⟩ := fan ![b ::ₘ m, m, b ::ₘ n, n] (by
      intro i; fin_cases i; exacts [cons hb hm, hm, cons hb hn, hn])
    have := ha _ _ Hy h V hV b m n _ _ _ _ (hs 0) (hs 1) (hs 2) (hs 3)
    rwa [e 0, e 1, e 2, e 3] at this
  | flat =>
    intro k m n hk hk0 hm hkm hn
    obtain ⟨X, Hy, V, s, hV, hs, e⟩ := fan ![m, 0, { k with later := Φ m } ::ₘ n,
        { k with later := Φ 0 } ::ₘ (m.map k.after + n)] (by
      intro i; fin_cases i
      · exact hm
      · exact none
      · exact cons hk hn
      · refine cons hk0 fun a ha => ?_
        rcases Multiset.mem_add.1 ha with ha | ha
        · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
          exact hkm b hb
        · exact hn a ha)
    have := ha _ _ Hy h V hV k m n (s 0) (s 1) (s 2) (s 3) (hs 0) (hs 1)
      (by rw [e 0]; exact hs 2) (by rw [e 1]; exact hs 3)
    rwa [e 2, e 3] at this
  | longer =>
    intro k p d d' n hd h1 h2 hn
    obtain ⟨X, Hy, V, s, hV, hs, e⟩ := fan ![{ k with law := p • Meas.pure d } ::ₘ n,
      { k with law := p • Meas.pure d' } ::ₘ n] (by
        intro i; fin_cases i; exacts [cons h1 hn, cons h2 hn])
    have := ha _ _ Hy h V hV k p d d' n _ _ hd (hs 0) (hs 1)
    rwa [e 0, e 1] at this
  | someWait =>
    obtain ⟨d, p, hd, hp0, hp1, ha⟩ := ha
    refine ⟨d, p, hd, hp0, hp1, fun k n h1 h2 hn => ?_⟩
    obtain ⟨X, Hy, V, s, hV, hs, e⟩ := fan ![{ k with law := Meas.pure d } ::ₘ n,
      { k with law := p • Meas.pure 0 } ::ₘ n] (by
        intro i; fin_cases i; exacts [cons h1 hn, cons h2 hn])
    have := ha _ _ Hy h V hV k n _ _ (hs 0) (hs 1)
    rwa [e 0, e 1] at this
  | exchange =>
    intro k μ μ' ν n h1 h2 h3 h4 hn heq
    obtain ⟨X, Hy, V, s, hV, hs, e⟩ := fan ![{ k with law := μ } ::ₘ n, { k with law := μ' } ::ₘ n,
      { k with law := μ + ν } ::ₘ n, { k with law := μ' + ν } ::ₘ n] (by
        intro i; fin_cases i; exacts [cons h1 hn, cons h2 hn, cons h3 hn, cons h4 hn])
    have := ha _ _ Hy h V hV k μ μ' ν n _ _ _ _ (hs 0) (hs 1) (by rw [e 0, e 1]; exact heq)
      (hs 2) (hs 3)
    rwa [e 2, e 3] at this
  | likelier =>
    intro k p p' n hpp h1 h2 hn
    obtain ⟨X, Hy, V, s, hV, hs, e⟩ := fan ![{ k with law := p • Meas.pure 0 } ::ₘ n,
      { k with law := p' • Meas.pure 0 } ::ₘ n] (by
        intro i; fin_cases i; exacts [cons h1 hn, cons h2 hn])
    have := ha _ _ Hy h V hV k p p' n _ _ hpp (hs 0) (hs 1)
    rwa [e 0, e 1] at this
  | unit =>
    intro h1
    obtain ⟨X, Hy, V, s, hV, hs, e⟩ := fan ![0, {⟨1, 1, Meas.pure 0, Φ 0⟩}] (by
      intro i; fin_cases i; exacts [none, cons h1 none])
    have := ha _ _ Hy h V hV _ (s 1) (hs 0) (by rw [e 0]; exact hs 1)
    rwa [e 0, e 1] at this
  | split =>
    intro k v v' n h1 h2 h3 hn
    obtain ⟨X, Hy, V, s, hV, hs, e⟩ := fan ![{ k with vol := v + v' } ::ₘ n,
      { k with vol := v, law := (v / (v + v')) • k.law } ::ₘ
        { k with vol := v', law := (v' / (v + v')) • k.law } ::ₘ n] (by
        intro i; fin_cases i; exacts [cons h1 hn, cons h2 (cons h3 hn)])
    have := ha _ _ Hy h V hV k v v' n _ _ (hs 0) (hs 1)
    rwa [e 0, e 1] at this

/-! ### From the function of the data to the count -/

/-- **A statement on `Φ` for good data is an axiom of the count.**

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F`, `p₀`, `𝒟`, `Φ`: the count, the yardstick, the class and the function (implicit)
* `h𝒟`: the class is rich
* `hp`: `0 < p₀`
* `hΦ`: the count is `Φ` of the data
* `hone`: it is at least 1 at every settled situation
* `a`: the axiom (implicit)
* `hedge`, `hhand`: the two axioms that do not speak about the data are premises, if `a` is one of
  them
* `ha`: the statement on `Φ`

The result is `a.Holds F p₀ 𝒟`. -/
theorem onData_holds (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (hΦ : F.Reads p₀ 𝒟 Φ)
    (hone : ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H)
      (V : Sit ι St → ℝ), F.On 𝒟 Hy h V → ∀ s, Hy.hand s = none → 1 ≤ V s) {a : CountAxiom}
    (hedge : a = .edge → AxiomV0Edge F 𝒟) (hhand : a = .handOver → AxiomV0Hand F 𝒟)
    (ha : a.OnData Φ WayDatum.Good) : a.Holds F p₀ 𝒟 := by
  have good : ∀ {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {h : H}
      {V : Sit ι St → ℝ}, F.On 𝒟 Hy h V → ∀ {s m}, Hy.Shows p₀ V h s m → ∀ e ∈ m, e.Good := by
    intro ι St Hy h V hV s m hs e he
    obtain ⟨Vbar, hD, _⟩ := id hV
    rw [← hs.data] at he
    obtain ⟨h1, h2, h3, s', hs', _, h4⟩ :=
      Hierarchy.of_mem_wayData (h𝒟.sound hD) hp hs.settled hs.inside he
    exact ⟨h1, h2, h3, h4 ▸ hone _ _ Hy h V hV s' hs'⟩
  have head : ∀ {e : WayDatum} {m : Multiset WayDatum}, (∀ a ∈ e ::ₘ m, a.Good) →
      e.Good ∧ ∀ a ∈ m, a.Good := fun h =>
    ⟨h _ (Multiset.mem_cons_self _ _), fun a ha => h a (Multiset.mem_cons_of_mem ha)⟩
  cases a with
  | edge => exact hedge rfl
  | handOver => exact hhand rfl
  | theEnd => exact fun _ _ Hy h V hV s hs => (hΦ _ _ Hy h V hV s 0 hs).trans ha
  | sameData =>
    intro _ _ Hy h V hV _ _ Hy' h' V' hV' s s' m m' hs hs' e
    rw [hΦ _ _ Hy h V hV s m hs, hΦ _ _ Hy' h' V' hV' s' m' hs', ha m (good hV hs),
      ha m' (good hV' hs'), e]
  | separate =>
    intro _ _ Hy h V hV e m n s₁ s₂ s₃ s₄ h1 h2 h3 h4
    rw [hΦ _ _ Hy h V hV _ _ h1, hΦ _ _ Hy h V hV _ _ h2, hΦ _ _ Hy h V hV _ _ h3,
      hΦ _ _ Hy h V hV _ _ h4]
    exact ha e m n (head (good hV h1)).1 (good hV h2) (good hV h4)
  | flat =>
    intro _ _ Hy h V hV k m n s₀ sE s₁ s₂ h0 hE h1 h2
    have e0 := hΦ _ _ Hy h V hV _ _ h0
    have eE := hΦ _ _ Hy h V hV _ _ hE
    have g1 := head (good hV h1)
    have g2 := head (good hV h2)
    rw [hΦ _ _ Hy h V hV _ _ h1, hΦ _ _ Hy h V hV _ _ h2, e0, eE]
    rw [e0] at g1
    rw [eE] at g2
    exact ha k m n g1.1 g2.1 (good hV h0) (fun a ha => g2.2 _
      (Multiset.mem_add.2 (Or.inl (Multiset.mem_map_of_mem _ ha)))) g1.2
  | longer =>
    intro _ _ Hy h V hV k p d d' n s s' hd h1 h2
    rw [hΦ _ _ Hy h V hV _ _ h1, hΦ _ _ Hy h V hV _ _ h2]
    exact ha k p d d' n hd (head (good hV h1)).1 (head (good hV h2)).1 (head (good hV h1)).2
  | someWait =>
    obtain ⟨d, p, hd, hp0, hp1, ha⟩ := ha
    refine ⟨d, p, hd, hp0, hp1, fun _ _ Hy h V hV k n s s' h1 h2 => ?_⟩
    rw [hΦ _ _ Hy h V hV _ _ h1, hΦ _ _ Hy h V hV _ _ h2]
    exact ha k n (head (good hV h1)).1 (head (good hV h2)).1 (head (good hV h1)).2
  | exchange =>
    intro _ _ Hy h V hV k μ μ' ν n s s' t t' h1 h2 e h3 h4
    rw [hΦ _ _ Hy h V hV _ _ h1, hΦ _ _ Hy h V hV _ _ h2] at e
    rw [hΦ _ _ Hy h V hV _ _ h3, hΦ _ _ Hy h V hV _ _ h4]
    exact ha k μ μ' ν n (head (good hV h1)).1 (head (good hV h2)).1 (head (good hV h3)).1
      (head (good hV h4)).1 (head (good hV h1)).2 e
  | likelier =>
    intro _ _ Hy h V hV k p p' n s s' hpp h1 h2
    rw [hΦ _ _ Hy h V hV _ _ h1, hΦ _ _ Hy h V hV _ _ h2]
    exact ha k p p' n hpp (head (good hV h1)).1 (head (good hV h2)).1 (head (good hV h1)).2
  | unit =>
    intro _ _ Hy h V hV s₀ s h0 h1
    have e0 := hΦ _ _ Hy h V hV _ _ h0
    have g := good hV h1
    rw [hΦ _ _ Hy h V hV _ _ h1, e0]
    rw [e0] at g
    exact ha (g _ (Multiset.mem_singleton_self _))
  | split =>
    intro _ _ Hy h V hV k v v' n s s' h1 h2
    rw [hΦ _ _ Hy h V hV _ _ h1, hΦ _ _ Hy h V hV _ _ h2]
    have g := head (good hV h2)
    exact ha k v v' n (head (good hV h1)).1 g.1 (head g.2).1 (head (good hV h1)).2

end ToData

end SafeAgents
