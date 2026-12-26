import Trial.Power.WholeCountExcept

/-!
# Trial: The twelve axioms on the count of one person are independent

* `countAxioms_independent`: for each axiom `a` of `CountAxioms`, the count `exceptCount p₀ a`
  meets exactly the other eleven, on every rich class of hierarchies. So no axiom of the list
  follows from the others. The table of the examples is in `Trial/Power/WholeCountExcept.lean`.
* `exceptCount_gate`: in each example a gate that opens with the probability `c`, with a situation
  of the count `x` behind it, adds `c^ζ g(x)` to the count, with `ζ ≥ 0` and `g` strictly
  increasing.
* `not_UnitFromNotConstant`: "the count is not constant" is not enough in place of the unit axiom.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents

open WholeCount

variable {H A Ar : Type}

/-! ### From one count to another -/

/-- the data of a situation read the count only at settled situations.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`: the hierarchy (implicit)
* `hl`: it is lawful
* `p₀`, `h`, `s`, `m`: as in `Hierarchy.Shows` (implicit)
* `V`, `V'`: two counts (implicit)
* `e`: they agree at the settled situations
* `hs`: `s` shows `m` for `V'`

The result is that `s` shows `m` for `V`. -/
theorem Hierarchy.Shows.of_settled {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St}
    (hl : Hy.Lawful) {p₀ : ℝ} {V V' : Sit ι St → ℝ} {h : H} {s : Sit ι St} {m : Multiset WayDatum}
    (e : ∀ s, Hy.hand s = none → V' s = V s) (hs : Hy.Shows p₀ V' h s m) : Hy.Shows p₀ V h s m :=
  ⟨hs.settled, hs.inside, (Hy.wayData_congr hl p₀ h hs.settled hs.inside
    fun s' h' _ => (e s' h').symm).trans hs.data⟩

/-- **An axiom passes from one count to another**, if on each hierarchy and for each human the
second is, at the settled situations, a count that meets it.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `F'`: the second count (implicit)
* `𝒟`, `𝒟'`: the classes on which the axiom is asked of the first and of the second (implicit)
* `h𝒟'`: the class of the second is rich
* `p₀`: the yardstick (implicit)
* `J`, `F`: the counts that serve as the first (implicit)
* `j₀`: one of them
* `b`: the axiom (implicit)
* `h1`, `h2`: it is none of the two that speak of the edge and of hand-overs
* `h3`: if it compares hierarchies or names a wait, there is only one first count
* `hF`: the first counts meet it
* `h`: on each hierarchy and for each human the second is one of the first

The result is that `F'` meets the axiom. -/
theorem CountAxiom.Holds.of_on {F' : HierCount ℝ ℝ H A Ar} {𝒟 𝒟' : HierClass H A Ar}
    (h𝒟' : 𝒟'.Rich) {p₀ : ℝ} {J : Type} {F : J → HierCount ℝ ℝ H A Ar} (j₀ : J) {b : CountAxiom}
    (h1 : b ≠ .edge) (h2 : b ≠ .handOver) (h3 : b = .sameData ∨ b = .someWait → ∀ j : J, j = j₀)
    (hF : ∀ j, b.Holds (F j) p₀ 𝒟) (h : ∀ (ι : Type) (St : ι → Type)
      (Hy : Hierarchy ℝ ℝ H A Ar ι St) (g : H) (V' : Sit ι St → ℝ), F'.On 𝒟' Hy g V' →
        ∃ j V, (F j).On 𝒟 Hy g V ∧ ∀ s, Hy.hand s = none → V' s = V s) : b.Holds F' p₀ 𝒟' := by
  have law : ∀ {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St} {g : H}
      {V' : Sit ι St → ℝ}, F'.On 𝒟' Hy g V' → Hy.Lawful := fun ⟨_, hD, _⟩ => (h𝒟'.sound hD).lawful
  cases b with
  | edge => exact absurd rfl h1
  | handOver => exact absurd rfl h2
  | sameData =>
    intro ι St Hy g V' hV' ι' St' Hy' g' W' hW' s s' m m' hs hs' hm
    obtain ⟨j, V, hV, e⟩ := h _ _ _ _ _ hV'
    obtain ⟨j', W, hW, e'⟩ := h _ _ _ _ _ hW'
    rw [h3 (.inl rfl) j] at hV
    rw [h3 (.inl rfl) j'] at hW
    rw [e _ hs.settled, e' _ hs'.settled]
    exact hF j₀ _ _ _ _ _ hV _ _ _ _ _ hW s s' m m' (hs.of_settled (law hV') e)
      (hs'.of_settled (law hW') e') hm
  | someWait =>
    obtain ⟨d, p, hd, hp, hp1, ha⟩ := hF j₀
    refine ⟨d, p, hd, hp, hp1, fun ι St Hy g V' hV' k n s s' hs hs' => ?_⟩
    obtain ⟨j, V, hV, e⟩ := h _ _ _ _ _ hV'
    rw [h3 (.inr rfl) j] at hV
    rw [e _ hs.settled, e _ hs'.settled]
    exact ha _ _ _ _ _ hV k n s s' (hs.of_settled (law hV') e) (hs'.of_settled (law hV') e)
  | theEnd =>
    intro ι St Hy g V' hV' s hs
    obtain ⟨j, V, hV, e⟩ := h _ _ _ _ _ hV'
    rw [e _ hs.settled]
    exact hF j _ _ _ _ _ hV s (hs.of_settled (law hV') e)
  | separate =>
    intro ι St Hy g V' hV' k m n s₁ s₂ s₃ s₄ t₁ t₂ t₃ t₄
    obtain ⟨j, V, hV, e⟩ := h _ _ _ _ _ hV'
    rw [e _ t₁.settled, e _ t₂.settled, e _ t₃.settled, e _ t₄.settled]
    exact hF j _ _ _ _ _ hV k m n _ _ _ _ (t₁.of_settled (law hV') e)
      (t₂.of_settled (law hV') e) (t₃.of_settled (law hV') e) (t₄.of_settled (law hV') e)
  | flat =>
    intro ι St Hy g V' hV' k m n s₀ sE s₁ s₂ t₀ tE t₁ t₂
    obtain ⟨j, V, hV, e⟩ := h _ _ _ _ _ hV'
    rw [e _ t₀.settled] at t₁
    rw [e _ tE.settled] at t₂
    rw [e _ t₁.settled, e _ t₂.settled]
    exact hF j _ _ _ _ _ hV k m n _ _ _ _ (t₀.of_settled (law hV') e)
      (tE.of_settled (law hV') e) (t₁.of_settled (law hV') e) (t₂.of_settled (law hV') e)
  | longer =>
    intro ι St Hy g V' hV' k p d d' n s s' hd hs hs'
    obtain ⟨j, V, hV, e⟩ := h _ _ _ _ _ hV'
    rw [e _ hs.settled, e _ hs'.settled]
    exact hF j _ _ _ _ _ hV k p d d' n s s' hd (hs.of_settled (law hV') e)
      (hs'.of_settled (law hV') e)
  | exchange =>
    intro ι St Hy g V' hV' k μ μ' ν n s s' t t' hs hs' hE ht ht'
    obtain ⟨j, V, hV, e⟩ := h _ _ _ _ _ hV'
    rw [e _ hs.settled, e _ hs'.settled] at hE
    rw [e _ ht.settled, e _ ht'.settled]
    exact hF j _ _ _ _ _ hV k μ μ' ν n s s' t t' (hs.of_settled (law hV') e)
      (hs'.of_settled (law hV') e) hE (ht.of_settled (law hV') e) (ht'.of_settled (law hV') e)
  | likelier =>
    intro ι St Hy g V' hV' k p p' n s s' hpp hs hs'
    obtain ⟨j, V, hV, e⟩ := h _ _ _ _ _ hV'
    rw [e _ hs.settled, e _ hs'.settled]
    exact hF j _ _ _ _ _ hV k p p' n s s' hpp (hs.of_settled (law hV') e)
      (hs'.of_settled (law hV') e)
  | unit =>
    intro ι St Hy g V' hV' s₀ s h₀ hs
    obtain ⟨j, V, hV, e⟩ := h _ _ _ _ _ hV'
    rw [e _ h₀.settled] at hs
    rw [e _ h₀.settled, e _ hs.settled]
    exact hF j _ _ _ _ _ hV s₀ s (h₀.of_settled (law hV') e) (hs.of_settled (law hV') e)
  | split =>
    intro ι St Hy g V' hV' k v v' n s s' hs hs'
    obtain ⟨j, V, hV, e⟩ := h _ _ _ _ _ hV'
    rw [e _ hs.settled, e _ hs'.settled]
    exact hF j _ _ _ _ _ hV k v v' n s s' (hs.of_settled (law hV') e)
      (hs'.of_settled (law hV') e)

/-! ### The examples read the data -/

variable {𝒟 : HierClass H A Ar} {p₀ : ℝ}

/-- the counts 1 at the edge are sound, if some counts are.

* `H`, `A`, `Ar`, `ι`, `St`: as in `Hierarchy` (implicit)
* `Hy`, `Vbar`: the hierarchy and its counts at the edge (implicit)
* `hC`: they are sound

The result is `CountClass` for `Hy` with 1 at the edge. -/
theorem CountClass.ones {ι : Type} {St : ι → Type} {Hy : Hierarchy ℝ ℝ H A Ar ι St}
    {Vbar : H → Sit ι St → ℝ} (hC : CountClass ι St Hy Vbar) :
    CountClass ι St Hy fun _ _ => 1 :=
  ⟨hC.lawful, hC.sound, hC.wait_nonneg, fun _ _ => le_rfl⟩

/-- **Each example is, at the settled situations, a count that is `exceptData` of the data.**

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick
* `a`: the axiom left out
* `ι`, `St`, `Hy`, `g`, `V'`: a hierarchy, a human and the count there (implicit)
* `hV'`: it is that of the example

The result is a count that is `localCount` of `exceptData` on the class of all sound hierarchies and
agrees with `V'` at the settled situations. -/
theorem exceptCount_on (h𝒟 : 𝒟.Rich) (p₀ : ℝ) (a : CountAxiom) {ι : Type} {St : ι → Type}
    {Hy : Hierarchy ℝ ℝ H A Ar ι St} {g : H} {V' : Sit ι St → ℝ}
    (hV' : (exceptCount p₀ a).On 𝒟 Hy g V') :
    ∃ V, (localCount p₀ (exceptData (Hy.humans g) a)).On CountClass Hy g V ∧
      ∀ s, Hy.hand s = none → V' s = V s := by
  obtain ⟨Vbar, hD, rfl⟩ := hV'
  have hC := h𝒟.sound hD
  cases a with
  | edge => exact ⟨_, ⟨_, hC.ones, rfl⟩, fun _ _ => rfl⟩
  | handOver =>
    refine ⟨_, ⟨_, hC, rfl⟩, fun s hs => ?_⟩
    show (if (Hy.hand s).isSome then _ else _ : ℝ) = _
    simp only [hs, Option.isSome_none, Bool.false_eq_true, ite_false]
    rfl
  | _ => exact ⟨_, ⟨_, hC, rfl⟩, fun _ _ => rfl⟩

/-- **Each example is `exceptData` of the data**, at every situation that shows data.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick (implicit)
* `a`: the axiom left out (implicit)
* `ι`, `St`, `Hy`, `g`, `V`: a hierarchy, a human and the count there (implicit)
* `hV`: it is that of the example
* `s`, `m`: a situation and its data (implicit)
* `hs`: `s` shows `m`

The result is `V s = exceptData w a m`, with `w` the weight of the human. -/
theorem exceptCount_shows (h𝒟 : 𝒟.Rich) {a : CountAxiom} {ι : Type} {St : ι → Type}
    {Hy : Hierarchy ℝ ℝ H A Ar ι St} {g : H} {V : Sit ι St → ℝ}
    (hV : (exceptCount p₀ a).On 𝒟 Hy g V) {s : Sit ι St} {m : Multiset WayDatum}
    (hs : Hy.Shows p₀ V g s m) : V s = exceptData (Hy.humans g) a m := by
  obtain ⟨V₁, h₁, e⟩ := exceptCount_on h𝒟 p₀ a hV
  obtain ⟨Vbar, hD, _⟩ := hV
  rw [e s hs.settled]
  exact localCount_reads countClass_rich p₀ _ _ _ Hy g V₁ h₁ s m
    (hs.of_settled (h𝒟.sound hD).lawful e)

/-- **A gate in front of a situation**, in each example.

* `hw`: `0 < w`
* `w`: the weight of the human
* `a`: the axiom left out

The result is: there are `ζ ≥ 0` and a function `g`, strictly increasing on `[1, ∞)`, such that a
waypoint of volume 1 that is reached at once with the probability `c`, with the count `x` after it,
adds `c^ζ g(x)` to the count. -/
theorem exceptData_gate {w : ℝ} (hw : 0 < w) (a : CountAxiom) :
    ∃ ζ : ℝ, 0 ≤ ζ ∧ ∃ g : ℝ → ℝ, StrictMonoOn g (Set.Ici 1) ∧ ∀ c x : ℝ, 0 ≤ c → 1 ≤ x →
      exceptData w a {nowDatum 1 c x} = exceptData w a 0 + c ^ ζ * g x := by
  have hid : StrictMonoOn (id : ℝ → ℝ) (Set.Ici 1) := strictMonoOn_id
  cases a with
  | separate =>
    refine ⟨2, zero_le_two, fun x => (1 + √(x - 1)) ^ 2, fun x hx y hy h => ?_, fun c x _ _ => ?_⟩
    · have h1 : √(x - 1) < √(y - 1) := Real.sqrt_lt_sqrt (sub_nonneg.2 hx) (by linarith)
      have h2 := Real.sqrt_nonneg (x - 1)
      show (1 + √(x - 1)) ^ 2 < (1 + √(y - 1)) ^ 2
      nlinarith
    · simp only [exceptData, famCount, nowDatum, Multiset.map_singleton, Multiset.sum_singleton,
        Multiset.map_zero, Multiset.sum_zero, capRead_one_now, Real.one_rpow, one_mul,
        Real.rpow_two]
      ring
  | flat =>
    refine ⟨1, zero_le_one, Real.sqrt, fun x hx y _ h =>
      Real.sqrt_lt_sqrt (zero_le_one.trans hx) h, fun c x _ _ => ?_⟩
    simp [exceptData, famCount, nowDatum, capRead_one_now]
  | unit =>
    refine ⟨1, zero_le_one, fun x => x + 1, fun x _ y _ h => by simpa using h, fun c x _ _ => ?_⟩
    simp [exceptData, famCount, nowDatum, capRead_one_now]
  | theEnd =>
    refine ⟨1, zero_le_one, id, hid, fun c x _ _ => ?_⟩
    simp only [exceptData, famCount, nowDatum, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_zero, Multiset.sum_zero, capRead_one_now, Real.one_rpow, one_mul, Real.rpow_one,
      id]
    ring
  | sameData =>
    refine ⟨1 + w, by linarith, id, hid, fun c x _ _ => ?_⟩
    simp [exceptData, famCount, nowDatum, capRead_sure, expFactor_zero]
  | longer =>
    refine ⟨1, zero_le_one, id, hid, fun c x _ _ => ?_⟩
    simp [exceptData, famCount, nowDatum, capRead_sure, expFactor_zero]
  | someWait =>
    refine ⟨1, zero_le_one, id, hid, fun c x _ _ => ?_⟩
    simp [exceptData, famCount, nowDatum, smul_pure]
  | exchange =>
    refine ⟨2, zero_le_two, id, hid, fun c x _ _ => ?_⟩
    simp [exceptData, famCount, nowDatum, mass_smul, Meas.expect_smul, Meas.expect_pure,
      Meas.mass_pure, expFactor_zero, sq]
  | likelier =>
    refine ⟨0, le_rfl, id, hid, fun c x _ _ => ?_⟩
    simp [exceptData, famCount, nowDatum]
  | edge =>
    refine ⟨1, zero_le_one, id, hid, fun c x _ _ => ?_⟩
    simp [exceptData, famCount, nowDatum, capRead_one_now]
  | handOver =>
    refine ⟨1, zero_le_one, id, hid, fun c x _ _ => ?_⟩
    simp [exceptData, famCount, nowDatum, capRead_one_now]
  | split =>
    refine ⟨1, zero_le_one, id, hid, fun c x _ _ => ?_⟩
    simp [exceptData, famCount, nowDatum, capRead_one_now]

/-- **A gate in front of a situation of a hierarchy**, in each example.

* `H`, `A`, `Ar`: as in `Hierarchy` (implicit)
* `𝒟`: the class (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick (implicit)
* `a`: the axiom left out
* `ι`, `St`, `Hy`: a hierarchy (implicit)
* `h`: a human with a positive weight
* `V`: the count there (implicit)
* `hV`: it is that of the example

The result is: there are `ζ ≥ 0`, a function `g`, strictly increasing on `[1, ∞)`, and a number `e`
such that `V s = e + c^ζ g(x)` at each situation `s` whose only waypoint has volume 1, is reached at
once with the probability `c` and has the count `x` after it; and `V s = e` at each situation
without waypoints. -/
theorem exceptCount_gate (h𝒟 : 𝒟.Rich) (a : CountAxiom) {ι : Type} {St : ι → Type}
    {Hy : Hierarchy ℝ ℝ H A Ar ι St} (h : H) {V : Sit ι St → ℝ}
    (hV : (exceptCount p₀ a).On 𝒟 Hy h V) :
    ∃ ζ : ℝ, 0 ≤ ζ ∧ ∃ g : ℝ → ℝ, StrictMonoOn g (Set.Ici 1) ∧ ∃ e : ℝ,
      (∀ s, Hy.Shows p₀ V h s 0 → V s = e) ∧ ∀ s c x, 0 ≤ c → 1 ≤ x →
        Hy.Shows p₀ V h s {nowDatum 1 c x} → V s = e + c ^ ζ * g x := by
  have hw : 0 < Hy.humans h := by
    obtain ⟨_, hD, _⟩ := hV
    exact (h𝒟.sound hD).sound.humans_pos h
  obtain ⟨ζ, hζ, g, hg, hd⟩ := exceptData_gate hw a
  exact ⟨ζ, hζ, g, hg, _, fun s hs => exceptCount_shows h𝒟 hV hs, fun s c x hc hx hs =>
    (exceptCount_shows h𝒟 hV hs).trans (hd c x hc hx)⟩

/-! ### The three examples that are no member of the family -/

/-- the example for `edge` meets exactly the other axioms.

* `[Nonempty H]`, `[Nonempty Ar]`: `H` is not empty; `Ar` is not empty
* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `b`: an axiom

The result is that the example meets `b` exactly if `b` is not `edge`. -/
theorem exceptCount_edge [Nonempty H] [Nonempty Ar] (h𝒟 : 𝒟.Rich) (hp : 0 < p₀) (b : CountAxiom) :
    b.Holds (exceptCount p₀ .edge : HierCount ℝ ℝ H A Ar) p₀ 𝒟 ↔ b ≠ .edge := by
  refine ⟨?_, fun hb => ?_⟩
  · rintro hb rfl
    obtain ⟨h⟩ := ‹Nonempty H›
    obtain ⟨r⟩ := ‹Nonempty Ar›
    have hl : ∀ i : Unit, ∀ e ∈ (fun _ : Unit => [nowDatum 1 1 2]) i,
        0 < e.vol ∧ IsWaitLaw e.law ∧ 1 ≤ e.later := fun _ e he => by
      rw [List.mem_singleton.1 he]
      exact ⟨one_pos, isWaitLaw_sure le_rfl zero_le_one le_rfl, one_le_two⟩
    have hD := fan_mem (H := H) (lab := fun _ => none) h𝒟 hp r (fun _ : A => one_pos) hl one_pos
    have h1 := hb _ _ _ _ hD h [⟨(), ((), some 0)⟩] (fanHier_hand _ _ _) rfl
    have h2 := localCount_edge countClass_rich p₀ (exceptData 1 .edge) _ _ _ _
      (h𝒟.sound hD).ones h [⟨(), ((), some 0)⟩] (fanHier_hand _ _ _) rfl
    have h3 := h2.symm.trans h1
    simp [fanBar, nowDatum] at h3
  · have on : ∀ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (g : H)
        (V : Sit ι St → ℝ), (exceptCount p₀ .edge).On 𝒟 Hy g V →
          (localCount p₀ (exceptData 1 .edge)).On CountClass Hy g V :=
      fun _ _ _ _ _ ⟨_, hD, e⟩ => ⟨_, (h𝒟.sound hD).ones, e⟩
    by_cases hh : b = .handOver
    · subst hh
      exact fun ι St Hy g V hV => localCount_hand countClass_rich p₀ _ _ _ Hy g V (on _ _ _ _ _ hV)
    · exact CountAxiom.Holds.of_on h𝒟 (J := Unit) () hb hh (fun _ _ => rfl)
        (fun _ => famCount_holds countClass_rich hp (famBase_note 1 0) (famCond_plain b))
        fun ι St Hy g V hV => ⟨(), V, on _ _ _ _ _ hV, fun _ _ => rfl⟩

/-- the example for `handOver` meets exactly the other axioms.

* `[Nonempty H]`, `[Nonempty Ar]`: `H` is not empty; `Ar` is not empty
* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `b`: an axiom

The result is that the example meets `b` exactly if `b` is not `handOver`. -/
theorem exceptCount_handOver [Nonempty H] [Nonempty Ar] (h𝒟 : 𝒟.Rich) (hp : 0 < p₀)
    (b : CountAxiom) :
    b.Holds (exceptCount p₀ .handOver : HierCount ℝ ℝ H A Ar) p₀ 𝒟 ↔ b ≠ .handOver := by
  have edge : AxiomV0Edge (exceptCount p₀ .handOver : HierCount ℝ ℝ H A Ar) 𝒟 := by
    intro ι St Hy Vbar hD g s hs hi
    show (if (Hy.hand s).isSome then _ else _ : ℝ) = _
    simp only [hs, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact localCount_edge h𝒟 p₀ _ _ _ Hy Vbar hD g s hs hi
  refine ⟨?_, fun hb => ?_⟩
  · rintro hb rfl
    obtain ⟨h⟩ := ‹Nonempty H›
    obtain ⟨r⟩ := ‹Nonempty Ar›
    have hD := fan_mem (H := H) (lab := fun _ => none) (l := fun _ : Unit => []) h𝒟 hp r
      (fun _ : A => one_pos) (fun _ e he => absurd he (List.not_mem_nil)) one_pos
    have hh : (fanHier (H := H) (fanModel p₀ r (fun _ : A => 1) (fun _ => none)
        fun _ : Unit => []) 1).hand [⟨(), ((), some 0)⟩, ⟨(), ((), none)⟩] =
          some (Meas.pure [⟨(), ((), some 0)⟩]) := by
      show some (Meas.map (fun x => [(⟨(), x⟩ : Σ _ : Unit, Unit × Option ℕ)])
        (Meas.pure ((), some 0))) = _
      rw [Meas.pure, Meas.map, Finsupp.mapDomain_single, Meas.pure]
    have h1 := hb _ _ _ h _ ⟨_, hD, rfl⟩ _ _ hh
    rw [Meas.expect_pure, edge _ _ _ _ hD h [⟨(), ((), some 0)⟩] (fanHier_hand _ _ _) rfl] at h1
    have h2 : exceptCount p₀ .handOver _ _ (fanHier (H := H) (fanModel p₀ r (fun _ : A => 1)
        (fun _ => none) fun _ : Unit => []) 1) (fanBar fun _ => []) h
          [⟨(), ((), some 0)⟩, ⟨(), ((), none)⟩] = 0 := by
      show (if (Hierarchy.hand _ _).isSome then (0 : ℝ) else _) = 0
      rw [hh]
      rfl
    have h3 : (0 : ℝ) = fanBar (H := H) (fun _ : Unit => []) h [⟨(), ((), some 0)⟩] :=
      h2.symm.trans h1
    simp [fanBar, noDatum] at h3
  · by_cases he : b = .edge
    · subst he
      exact edge
    · refine CountAxiom.Holds.of_on h𝒟 (J := Unit) () he hb (fun _ _ => rfl)
        (fun _ => famCount_holds countClass_rich hp (famBase_note 1 0) (famCond_plain b))
        fun ι St Hy g V hV => ?_
      obtain ⟨V₁, h₁, e⟩ := exceptCount_on h𝒟 p₀ _ hV
      exact ⟨(), V₁, h₁, e⟩

/-- the example for `sameData` meets exactly the other axioms.

* `[Nonempty H]`, `[Nonempty Ar]`: `H` is not empty; `Ar` is not empty
* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `b`: an axiom

The result is that the example meets `b` exactly if `b` is not `sameData`. -/
theorem exceptCount_sameData [Nonempty H] [Nonempty Ar] (h𝒟 : 𝒟.Rich) (hp : 0 < p₀)
    (b : CountAxiom) :
    b.Holds (exceptCount p₀ .sameData : HierCount ℝ ℝ H A Ar) p₀ 𝒟 ↔ b ≠ .sameData := by
  have cond : ∀ (w : ℝ) (c : CountAxiom), 0 < w →
      FamCond id id (-w) (-w) (capRead (1 + w) 0) c := fun w c hw => by
    have h := famCond_note (ζ := 1 + w) (ω := 0) (by linarith) c fun _ => le_rfl
    rwa [show 1 - (1 + w) = -w by ring] at h
  have edge : AxiomV0Edge (exceptCount p₀ .sameData : HierCount ℝ ℝ H A Ar) 𝒟 :=
    fun _ _ Hy Vbar hD g => localCount_edge h𝒟 p₀ _ _ _ Hy Vbar hD g
  refine ⟨?_, fun hb => ?_⟩
  · rintro hb rfl
    obtain ⟨h⟩ := ‹Nonempty H›
    obtain ⟨r⟩ := ‹Nonempty Ar›
    have hl : ∀ i : Unit, ∀ e ∈ (fun _ : Unit => ({nowDatum 1 (1 / 2) 1} : Multiset WayDatum)) i,
        e.Fits fun _ : A => 1 := fun _ e he => by
      rw [Multiset.mem_singleton.1 he]
      exact nowDatum_fits one_pos (by norm_num) (by norm_num) le_rfl
    have key : ∀ w : ℝ, 0 < w → ∃ (X : Type) (Hy : Hierarchy ℝ ℝ H A Ar Unit fun _ => X)
        (V : Sit Unit (fun _ => X) → ℝ) (s : Sit Unit fun _ => X),
          (exceptCount p₀ .sameData).On 𝒟 Hy h V ∧ Hy.Shows p₀ V h s {nowDatum 1 (1 / 2) 1} ∧
            V s = 1 + (1 / 2) ^ (1 + w) := fun w hw => by
      obtain ⟨X, Hy, Vbar, s, hD, hw', hs⟩ := exists_fan (H := H) h𝒟 hp r (fun _ => one_pos) _ hl hw
      have hV : (exceptCount p₀ .sameData).On 𝒟 Hy h (exceptCount p₀ .sameData _ _ Hy Vbar h) :=
        ⟨Vbar, hD, rfl⟩
      have hs' := hs h _ (edge _ _ Hy Vbar hD h) ()
      refine ⟨X, Hy, _, s (), hV, hs', (exceptCount_shows h𝒟 hV hs').trans ?_⟩
      rw [hw' h]
      simp [exceptData, famCount, nowDatum, capRead_sure, expFactor_zero]
    obtain ⟨X₁, Hy₁, V₁, s₁, hV₁, hs₁, e₁⟩ := key 1 one_pos
    obtain ⟨X₂, Hy₂, V₂, s₂, hV₂, hs₂, e₂⟩ := key 2 two_pos
    have h1 := hb _ _ _ _ _ hV₁ _ _ _ _ _ hV₂ s₁ s₂ _ _ hs₁ hs₂ rfl
    rw [e₁, e₂, show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, show (1 : ℝ) + 2 = (3 : ℕ) by norm_num,
      Real.rpow_natCast, Real.rpow_natCast] at h1
    norm_num at h1
  · by_cases he : b = .edge
    · subst he
      exact edge
    by_cases hh : b = .handOver
    · subst hh
      rintro ι St Hy g _ ⟨Vbar, hD, rfl⟩
      exact localCount_hand h𝒟 p₀ (exceptData (Hy.humans g) .sameData) _ _ Hy g _ ⟨Vbar, hD, rfl⟩
    by_cases hw : b = .someWait
    · subst hw
      refine ⟨1, 1, one_pos, one_pos, le_rfl, fun ι St Hy g V hV k n s s' hs hs' => le_of_eq ?_⟩
      rw [exceptCount_shows h𝒟 hV hs, exceptCount_shows h𝒟 hV hs']
      simp [exceptData, famCount, capRead, expFactor]
    · refine CountAxiom.Holds.of_on h𝒟 (J := {w : ℝ // 0 < w}) ⟨1, one_pos⟩ he hh
        (fun h => absurd h (not_or.2 ⟨hb, hw⟩)) (fun w => famCount_holds countClass_rich hp
          (famBase_note (1 + w.1) 0) (cond w.1 b w.2)) fun ι St Hy g V hV => ?_
      obtain ⟨V₁, h₁, e⟩ := exceptCount_on h𝒟 p₀ _ hV
      obtain ⟨_, hD, _⟩ := hV
      exact ⟨⟨Hy.humans g, (h𝒟.sound hD).sound.humans_pos g⟩, V₁, h₁, e⟩

/-! ### The theorem -/

/-- **A member of the family that meets every axiom but one**, on hierarchies.

* `[Nonempty H]`, `[Nonempty Ar]`: `H` is not empty; `Ar` is not empty
* `H`, `A`, `Ar`, `𝒟`, `p₀`: the class and the yardstick (implicit)
* `h𝒟`, `hp`: the class is rich and `0 < p₀`
* `a`: the axiom left out (implicit)
* `f`, `g`, `β`, `α`, `B`: as in `famCount` (implicit)
* `h`: the member is an example for `a`
* `b`: an axiom

The result is that the member meets `b` exactly if `b` is not `a`. -/
theorem FamExcept.holds_iff [Nonempty H] [Nonempty Ar] (h𝒟 : 𝒟.Rich) (hp : 0 < p₀)
    {a : CountAxiom} {f g : ℝ → ℝ} {β α : ℝ} {B : Meas ℝ ℝ → ℝ} (h : FamExcept A a f g β α B)
    (b : CountAxiom) :
    b.Holds (localCount p₀ (famCount f g β α B) : HierCount ℝ ℝ H A Ar) p₀ 𝒟 ↔ b ≠ a := by
  refine ⟨?_, fun hb => famCount_holds h𝒟 hp h.base (h.cond b hb)⟩
  rintro hb rfl
  obtain ⟨h₀⟩ := ‹Nonempty H›
  obtain ⟨r⟩ := ‹Nonempty Ar›
  exact h.fails (holds_onData h𝒟 hp r h₀ (localCount_reads h𝒟 p₀ _) (localCount_edge h𝒟 p₀ _)
    (fun _ => one_pos) hb)

/-- **The twelve axioms (V0) to (V6) are independent**: for each of them there is a count that
meets the other eleven and not this one.

* `[Nonempty H]`, `[Nonempty Ar]`: `H` is not empty; `Ar` is not empty
* `H`, `A`, `Ar`: the humans, their actions and the robot's actions; there is a human and an action
  of the robot (implicit)
* `𝒟`: the class of hierarchies (implicit)
* `h𝒟`: it is rich
* `p₀`: the yardstick (implicit)
* `hp`: `0 < p₀`
* `a`: the axiom left out
* `b`: an axiom

The result is that `exceptCount p₀ a` meets `b` exactly if `b` is not `a`. -/
theorem countAxioms_independent [Nonempty H] [Nonempty Ar] (h𝒟 : 𝒟.Rich) (hp : 0 < p₀)
    (a b : CountAxiom) :
    b.Holds (exceptCount p₀ a : HierCount ℝ ℝ H A Ar) p₀ 𝒟 ↔ b ≠ a := by
  cases a with
  | edge => exact exceptCount_edge h𝒟 hp b
  | handOver => exact exceptCount_handOver h𝒟 hp b
  | sameData => exact exceptCount_sameData h𝒟 hp b
  | theEnd => exact (except_theEnd A).holds_iff h𝒟 hp b
  | separate => exact (except_separate A).holds_iff h𝒟 hp b
  | flat => exact (except_flat A).holds_iff h𝒟 hp b
  | longer => exact (except_longer A).holds_iff h𝒟 hp b
  | someWait => exact (except_someWait A).holds_iff h𝒟 hp b
  | exchange => exact (except_exchange A).holds_iff h𝒟 hp b
  | likelier => exact (except_likelier A).holds_iff h𝒟 hp b
  | unit => exact (except_unit A).holds_iff h𝒟 hp b
  | split => exact (except_split A).holds_iff h𝒟 hp b

/-! ### The unit axiom is more than "not constant" -/

/-- **The claim that "the count is not constant" may stand in place of the unit axiom.** It is false
(`not_UnitFromNotConstant`).

The result is the proposition: a count that meets the other eleven axioms on a rich class, and has
different values at two situations of one hierarchy that show data, meets the unit axiom. -/
def UnitFromNotConstant : Prop :=
  ∀ (H A Ar : Type) (𝒟 : HierClass H A Ar), 𝒟.Rich → ∀ p₀ : ℝ, 0 < p₀ →
    ∀ F : HierCount ℝ ℝ H A Ar, (∀ b : CountAxiom, b ≠ .unit → b.Holds F p₀ 𝒟) →
      (∃ (ι : Type) (St : ι → Type) (Hy : Hierarchy ℝ ℝ H A Ar ι St) (h : H) (V : Sit ι St → ℝ),
        F.On 𝒟 Hy h V ∧ ∃ s s' m m', Hy.Shows p₀ V h s m ∧ Hy.Shows p₀ V h s' m' ∧ V s ≠ V s') →
          AxiomV5Unit F p₀ 𝒟

/-- `UnitFromNotConstant` is false: `V = 1 + ∑ κ (V(s′) + 1)` is not constant and meets the other
axioms. With `u` in place of 1 the same holds for `1 + u (V − 1)`, `V` the note's count.

The result is the negation. -/
theorem not_UnitFromNotConstant : ¬ UnitFromNotConstant := by
  intro h
  have ax := countAxioms_independent (H := Unit) (A := Unit) (Ar := Unit) countClass_rich one_pos
    .unit
  refine (ax .unit).1 (h Unit Unit Unit _ countClass_rich 1 one_pos _
    (fun b hb => (ax b).2 hb) ?_) rfl
  obtain ⟨X, Hy, V, s, hV, hs, e⟩ := exists_shown (H := Unit) (A := Unit) (Ar := Unit)
    countClass_rich one_pos () () (localCount_reads countClass_rich 1 (exceptData 1 .unit))
    (localCount_edge countClass_rich 1 _) (ψ := fun _ => 1) (fun _ => one_pos)
    (fun b : Bool => if b then {nowDatum 1 1 1} else 0) fun b e he => by
      cases b with
      | false => exact absurd he (Multiset.notMem_zero e)
      | true =>
        rw [Multiset.mem_singleton.1 he]
        exact now_one_fits Unit
  refine ⟨_, _, Hy, (), V, hV, s false, s true, _, _, hs false, hs true, ?_⟩
  rw [e, e]
  simp only [exceptData, famCount, nowDatum, Bool.false_eq_true, ite_false, ite_true,
    Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero,
    capRead_one_now, Real.one_rpow, id]
  norm_num

end SafeAgents
