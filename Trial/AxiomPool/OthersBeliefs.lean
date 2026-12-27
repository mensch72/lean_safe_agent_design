import Trial.AxiomPool.OthersBelief

/-!
# Several beliefs at once, and the least mean

Between one belief (`OthersBelief.lean`) and full caution (`sureHidden`) there is a family: the
person has a **set of beliefs** about what the others do, and counts the best chance that some lot
gives under each of them (`FromBeliefs`; after Gilboa and Schmeidler, 1989).

**`beliefs_iff`**: a reading belongs to this family exactly if it has the axioms

* `AxiomRise` and `AxiomOwnLots` (as before);
* `AxiomOneLot`: what all own options give, some lot over them gives;
* `AxiomCertain`: if a coin decides whether the game is played at all, and otherwise the goal has a
  known chance, then the numbers mix as chances do;
* `AxiomHedge`: a coin between two goals is worth at least the mean of the two numbers. (What is
  worst for one goal need not be worst for the other one.)

**The two ends** are the two readings characterised before:

* `beliefs_others`: if in addition fewer options of the others never hurt (`AxiomOthers`), the
  reading is `sureHidden`, the one that comes from the set of all beliefs (`hidden_all`);
* `beliefs_adds`: if in addition chances of exclusive goals add up (`AxiomAdds`), one belief is left
  (`believed_one`).

For a goal that names the own option, own lots play no role (`named_family`): the number is the
least mean over the beliefs of the set, and for one belief just the mean (`named_believed`).

`exists_belief` is the step that finds a belief for one row of chances. It uses the minimax theorem
for each finite list of rows, and then the fact that the laws form a compact set. That no axiom can
be left out is shown in `OthersNeeded.lean` (`beliefs_needed`).
-/

namespace SafeAgents.Others

open Finset

/-! ## axioms -/

/-- **one lot is enough**: some lot of the person, taken as the only option, has a reading at least
as high as all options together.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomOneLot (f : Reading) : Prop :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M : A → B → ℝ),
    Chances M → ∃ x : A → ℝ, IsLaw x ∧ f A B M ≤ f Unit B (fun _ => ownMix x M)

/-- **known chances mix as chances do**: with one own option, if the goal is played for with chance
`t` and otherwise reached with the known chance `c`, the reading is `t` times the old one plus `(1 -
t) * c`.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomCertain (f : Reading) : Prop :=
  ∀ (B : Type) [Fintype B] [Nonempty B] (r : B → ℝ) (t c : ℝ), (∀ b, 0 ≤ r b ∧ r b ≤ 1) →
    0 ≤ t → t ≤ 1 → 0 ≤ c → c ≤ 1 →
      f Unit B (fun _ b => t * r b + (1 - t) * c) = t * f Unit B (fun _ => r) + (1 - t) * c

/-- **a coin between two goals does not hurt**: with one own option, if a coin decides which of two
goals counts, the reading is at least the mean of the two readings.

* `f`: the reading

The result is a statement about `f`. -/
def AxiomHedge (f : Reading) : Prop :=
  ∀ (B : Type) [Fintype B] [Nonempty B] (r r' : B → ℝ) (t : ℝ), (∀ b, 0 ≤ r b ∧ r b ≤ 1) →
    (∀ b, 0 ≤ r' b ∧ r' b ≤ 1) → 0 ≤ t → t ≤ 1 →
      t * f Unit B (fun _ => r) + (1 - t) * f Unit B (fun _ => r') ≤
        f Unit B (fun _ b => t * r b + (1 - t) * r' b)

/-! ## one row -/

section Row

variable {B : Type} [Fintype B] [Nonempty B] {φ : (B → ℝ) → ℝ}

/-- **a belief for one row of chances.** Let `φ` give a number for each row of chances, such that
higher chances do not lower it, known chances mix, and a coin does not hurt. Then for each row `r₀`
there is a law whose mean is at least `φ` for all rows and equal to it for `r₀`.

* `B`: the options of the others (implicit)
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `φ`: a number for each row of chances (implicit)
* `rise`: `∀ (r r' : B → ℝ), (∀ (b : B), 0 ≤ r b ∧ r b ≤ 1) → (∀ (b : B), 0 ≤ r' b ∧ r' b ≤ 1) → (∀
  (b : B), r b ≤ r' b) → φ r ≤ φ r'`
* `certain`: `∀ (r : B → ℝ) (t c : ℝ), (∀ (b : B), 0 ≤ r b ∧ r b ≤ 1) → 0 ≤ t → t ≤ 1 → 0 ≤ c → c ≤
  1 → (φ fun b ↦ t * r b + (1 - t) * c) = t * φ r + (1 - t) * c`
* `hedge`: `∀ (r r' : B → ℝ) (t : ℝ), (∀ (b : B), 0 ≤ r b ∧ r b ≤ 1) → (∀ (b : B), 0 ≤ r' b ∧ r' b ≤
  1) → 0 ≤ t → t ≤ 1 → t * φ r + (1 - t) * φ r' ≤ φ fun b ↦ t *`
* `r₀`: the row for which the belief is wanted (implicit)
* `h₀`: `∀ (b : B), 0 ≤ r₀ b ∧ r₀ b ≤ 1`

The result: a law `β`; its mean is at least `φ r` for each row `r` of chances and at most `φ r₀` for
`r₀`. -/
theorem exists_belief
    (rise : ∀ r r' : B → ℝ, (∀ b, 0 ≤ r b ∧ r b ≤ 1) → (∀ b, 0 ≤ r' b ∧ r' b ≤ 1) →
      (∀ b, r b ≤ r' b) → φ r ≤ φ r')
    (certain : ∀ (r : B → ℝ) (t c : ℝ), (∀ b, 0 ≤ r b ∧ r b ≤ 1) → 0 ≤ t → t ≤ 1 → 0 ≤ c →
      c ≤ 1 → φ (fun b => t * r b + (1 - t) * c) = t * φ r + (1 - t) * c)
    (hedge : ∀ (r r' : B → ℝ) (t : ℝ), (∀ b, 0 ≤ r b ∧ r b ≤ 1) → (∀ b, 0 ≤ r' b ∧ r' b ≤ 1) →
      0 ≤ t → t ≤ 1 → t * φ r + (1 - t) * φ r' ≤ φ fun b => t * r b + (1 - t) * r' b)
    {r₀ : B → ℝ} (h₀ : ∀ b, 0 ≤ r₀ b ∧ r₀ b ≤ 1) :
    ∃ β : B → ℝ, IsLaw β ∧ (∀ r : B → ℝ, (∀ b, 0 ≤ r b ∧ r b ≤ 1) → φ r ≤ ∑ b, β b * r b) ∧
      ∑ b, β b * r₀ b ≤ φ r₀ := by
  classical
  have const : ∀ c : ℝ, 0 ≤ c → c ≤ 1 → φ (fun _ => c) = c := fun c h0 h1 => by
    simpa using certain (fun _ => c) 0 c (fun _ => ⟨h0, h1⟩) le_rfl zero_le_one h0 h1
  have mem : ∀ r : B → ℝ, (∀ b, 0 ≤ r b ∧ r b ≤ 1) → 0 ≤ φ r ∧ φ r ≤ 1 := fun r hr =>
    ⟨(const 0 le_rfl zero_le_one).symm.trans_le
      (rise _ _ (fun _ => ⟨le_rfl, zero_le_one⟩) hr fun b => (hr b).1),
      (rise _ _ hr (fun _ => ⟨zero_le_one, le_rfl⟩) fun b => (hr b).2).trans_eq
        (const 1 zero_le_one le_rfl)⟩
  -- a rise by the same amount everywhere raises the number
  have strict : ∀ (σ : B → ℝ) (d : ℝ), 0 < d → (∀ b, 0 ≤ σ b ∧ σ b + d ≤ 1) →
      φ σ < φ fun b => σ b + d := fun σ d hd hσ => by
    have d1 : d ≤ 1 := by
      obtain ⟨b⟩ := ‹Nonempty B›
      linarith [(hσ b).1, (hσ b).2]
    have s1 : ∀ b, 0 ≤ σ b ∧ σ b ≤ 1 := fun b => ⟨(hσ b).1, by linarith [(hσ b).2]⟩
    have low : φ σ ≤ 1 - d := (rise σ (fun _ => 1 - d) s1
      (fun _ => ⟨by linarith, by linarith⟩) fun b => by linarith [(hσ b).2]).trans_eq
        (const _ (by linarith) (by linarith))
    have e := certain σ (1 - d) 1 s1 (by linarith) (by linarith) zero_le_one le_rfl
    have g := rise (fun b => (1 - d) * σ b + (1 - (1 - d)) * 1) (fun b => σ b + d)
      (fun b => ⟨by nlinarith [(hσ b).1], by nlinarith [(s1 b).2, (hσ b).1]⟩)
      (fun b => ⟨by linarith [(hσ b).1], (hσ b).2⟩) fun b => by nlinarith [(hσ b).1]
    rw [e] at g
    nlinarith
  have conc : ConcaveOn ℝ {r : B → ℝ | ∀ b, 0 ≤ r b ∧ r b ≤ 1} φ := by
    refine ⟨fun r hr r' hr' s t hs ht hst b => ?_, fun r hr r' hr' s t hs ht hst => ?_⟩
    · constructor
      · exact add_nonneg (mul_nonneg hs (hr b).1) (mul_nonneg ht (hr' b).1)
      · calc s * r b + t * r' b ≤ s * 1 + t * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (hr b).2 hs) (mul_le_mul_of_nonneg_left (hr' b).2 ht)
          _ = 1 := by linarith
    · obtain rfl : t = 1 - s := by linarith
      exact hedge r r' s hr hr' hs (by linarith)
  let J := {r : B → ℝ // ∀ b, 0 ≤ r b ∧ r b ≤ 1}
  have cont : ∀ r : B → ℝ, Continuous fun β : B → ℝ => ∑ b, β b * r b := fun r => by fun_prop
  have comp : IsCompact ({β : B → ℝ | IsLaw β} ∩ {β | ∑ b, β b * r₀ b ≤ φ r₀}) :=
    laws_compact.inter_right (isClosed_le (cont r₀) continuous_const)
  obtain ⟨β, ⟨h1, h2⟩, h3⟩ := comp.inter_iInter_nonempty
    (fun r : J => {β | φ r.1 ≤ ∑ b, β b * r.1 b})
    (fun r => isClosed_le continuous_const (cont r.1)) fun u => by
      -- a game: one side picks a point of `B`, the other one a row of the finite list or `r₀`
      let N : B → Option u → ℝ := fun b o => o.elim (φ r₀ - r₀ b) fun r => r.1.1 b - φ r.1.1
      obtain ⟨⟨β, hβ, g1⟩, z, hz, g2⟩ := sureHidden_spec N
      rcases le_or_gt 0 (sureHidden N) with hv | hv
      · refine ⟨β, ⟨hβ, ?_⟩, ?_⟩
        · have := hv.trans (g1 none)
          simp only [ownMix, N, Option.elim_none, mul_sub, sum_sub_distrib, ← sum_mul, hβ.2,
            one_mul] at this
          exact sub_nonneg.1 this
        · simp only [Set.mem_iInter]
          intro r hr
          have := hv.trans (g1 (some ⟨r, hr⟩))
          simp only [ownMix, N, Option.elim_some, mul_sub, sum_sub_distrib, ← sum_mul, hβ.2,
            one_mul] at this
          exact sub_nonneg.1 this
      · exfalso
        set v := sureHidden N with hv'
        let rows : Option u → B → ℝ := fun o => o.elim (fun _ => φ r₀) fun r => r.1.1
        have hrows : ∀ o, ∀ b, 0 ≤ rows o b ∧ rows o b ≤ 1 := fun o => by
          cases o with
          | none => exact fun _ => mem r₀ h₀
          | some r => exact r.1.2
        let c : ℝ := ∑ r : u, z (some r) * φ r.1.1
        have z1 : z none + ∑ r : u, z (some r) = 1 := by
          rw [← hz.2, Fintype.sum_option]
        have c0 : 0 ≤ c := sum_nonneg fun r _ => mul_nonneg (hz.1 _) (mem _ r.1.2).1
        have c1 : c ≤ 1 - z none := by
          rw [← z1, add_sub_cancel_left]
          exact sum_le_sum fun r _ => mul_le_of_le_one_right (hz.1 _) (mem _ r.1.2).2
        let ℓ : B → ℝ := fun b => ∑ o, z o * rows o b
        have e1 : ∀ b, ℓ b = z none * φ r₀ + ∑ r : u, z (some r) * r.1.1 b := fun b => by
          simp only [ℓ, rows, Fintype.sum_option, Option.elim_none, Option.elim_some]
        have big : z none * φ r₀ + c ≤ φ ℓ := by
          have := conc.le_map_sum (t := univ) (w := z) (p := rows) (fun o _ => hz.1 o) hz.2
            fun o _ => hrows o
          have e2 : ∑ o, z o • φ (rows o) = z none * φ r₀ + c := by
            simp only [Fintype.sum_option, rows, Option.elim_none, Option.elim_some, smul_eq_mul, c]
            rw [const _ (mem r₀ h₀).1 (mem r₀ h₀).2]
          have e3 : ∑ o, z o • rows o = ℓ := by
            funext b
            simp [ℓ, Finset.sum_apply]
          rwa [e2, e3] at this
        have ub : ∀ b, ℓ b ≤ z none * r₀ b + c + v := fun b => by
          have := g2 b
          simp only [otherMix, N, Fintype.sum_option, Option.elim_none, Option.elim_some, mul_sub,
            sum_sub_distrib] at this
          rw [e1]
          linarith
        have l0 : ∀ b, 0 ≤ ℓ b := fun b => sum_nonneg fun o _ => mul_nonneg (hz.1 o) (hrows o b).1
        have l1 : ∀ b, ℓ b ≤ 1 := fun b => mean_le hz fun o => (hrows o b).2
        have z0 := hz.1 none
        have z01 : z none ≤ 1 := by linarith
        have r1 : ∀ b, z none * r₀ b + c ≤ 1 := fun b => by nlinarith [(h₀ b).2]
        have mid : φ (fun b => z none * r₀ b + c) = z none * φ r₀ + c := by
          rcases z01.eq_or_lt with h | h
          · have : c = 0 := le_antisymm (by linarith) c0
            rw [h, this]
            simp
          · have h' : 0 < 1 - z none := by linarith
            have := certain r₀ (z none) (c / (1 - z none)) h₀ z0 z01 (div_nonneg c0 h'.le)
              ((div_le_one h').2 c1)
            rwa [mul_div_cancel₀ _ h'.ne'] at this
        have s := strict (fun b => z none * r₀ b + c + v) (-v) (by linarith) fun b =>
          ⟨(l0 b).trans (ub b), by linarith [r1 b]⟩
        have e4 : (fun b => z none * r₀ b + c + v + -v) = fun b => z none * r₀ b + c :=
          funext fun b => by ring
        rw [e4, mid] at s
        have := rise ℓ _ (fun b => ⟨l0 b, l1 b⟩)
          (fun b => ⟨(l0 b).trans (ub b), by linarith [r1 b]⟩) ub
        linarith
  refine ⟨β, h1, fun r hr => ?_, h2⟩
  simp only [Set.mem_iInter] at h3
  exact h3 ⟨r, hr⟩

end Row

/-! ## the family -/

/-- a set of possible laws for each finite list of options of the others.

The result is a type; its elements are functions that take the list. -/
abbrev Beliefs : Type 1 := ∀ (B : Type) [Fintype B] [Nonempty B], Set (B → ℝ)

/-- for each list the set has at least one element, and all its elements are laws.

* `C`: a set of possible laws for each list of options of the others

The result is a statement. -/
def Beliefs.Ok (C : Beliefs) : Prop :=
  ∀ (B : Type) [Fintype B] [Nonempty B], (C B).Nonempty ∧ ∀ β ∈ C B, IsLaw β

/-- **the reading comes from a set of beliefs**: on each table of chances it is the greatest number
that some lot of the person gives in the mean under each belief of the set.

* `C`: a set of possible laws for each list of options of the others
* `f`: the reading

The result is a statement. -/
def FromBeliefs (C : Beliefs) (f : Reading) : Prop :=
  ∀ (A B : Type) [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M : A → B → ℝ), Chances M →
    IsGreatest {v | ∃ x : A → ℝ, IsLaw x ∧ ∀ β ∈ C B, v ≤ ∑ b, β b * ownMix x M b} (f A B M)

/-- if all own options have the same row, each lot has this row.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `x`: the lot of the person: a weight for each own option (implicit)
* `hx`: `IsLaw x`
* `r`: a row: the chance of the goal for each option of the others

The result is an equation of rows. -/
theorem ownMix_row {A B : Type} [Fintype A] {x : A → ℝ} (hx : IsLaw x) (r : B → ℝ) :
    ownMix x (fun _ => r) = r := funext fun b => by rw [ownMix, ← sum_mul, hx.2, one_mul]

/-- with one own option the reading is the least mean over the beliefs of the set.

* `C`: a set of possible laws for each list of options of the others (implicit)
* `f`: the reading (implicit)
* `h`: `FromBeliefs C f`
* `B`: the options of the others (implicit)
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `r`: a row: the chance of the goal for each option of the others (implicit)
* `hr`: `∀ (b : B), 0 ≤ r b ∧ r b ≤ 1`

The result: it is the greatest number that is at most the mean under each belief. -/
theorem FromBeliefs.row {C : Beliefs} {f : Reading} (h : FromBeliefs C f) {B : Type} [Fintype B]
    [Nonempty B] {r : B → ℝ} (hr : ∀ b, 0 ≤ r b ∧ r b ≤ 1) :
    IsGreatest {v | ∀ β ∈ C B, v ≤ ∑ b, β b * r b} (f Unit B fun _ => r) := by
  have g := h Unit B (fun _ => r) fun _ => hr
  constructor
  · obtain ⟨x, hx, h1⟩ := g.1
    rwa [ownMix_row hx] at h1
  · intro v hv
    exact g.2 ⟨_, isLaw_unit, by rwa [ownMix_row isLaw_unit]⟩

/-- **Goals that name the own option**: if the goal is reached only with the option `a`, a reading
that comes from a set of beliefs gives the number for this option alone, which is the least mean
over the beliefs (`FromBeliefs.row`).

* `C`: a set of possible laws for each list of options of the others (implicit)
* `hC`: `C.Ok`
* `f`: the reading (implicit)
* `h`: `FromBeliefs C f`
* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `[DecidableEq A]`: it can be decided whether two options of the person are the same
* `a`: the option of the person that the goal names
* `q`: the chance of the goal for each option of the others, if the person takes the option `a`
  (implicit)
* `hq`: `∀ (b : B), 0 ≤ q b ∧ q b ≤ 1`

The result is an equation. -/
theorem named_family {C : Beliefs} (hC : C.Ok) {f : Reading} (h : FromBeliefs C f) {A B : Type}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [DecidableEq A] (a : A) {q : B → ℝ}
    (hq : ∀ b, 0 ≤ q b ∧ q b ≤ 1) :
    f A B (fun a' b => if a' = a then q b else 0) = f Unit B fun _ => q := by
  have hM : Chances fun a' b => if a' = a then q b else 0 := fun a' b => by
    dsimp only
    split_ifs
    exacts [hq b, ⟨le_rfl, zero_le_one⟩]
  have e : ∀ (x : A → ℝ) b, ownMix x (fun a' b => if a' = a then q b else 0) b = x a * q b :=
    fun x b => by simp [ownMix]
  apply le_antisymm
  · obtain ⟨x, hx, g⟩ := (h A B _ hM).1
    refine (h.row hq).2 fun β hβ => (g β hβ).trans (sum_le_sum fun b _ => ?_)
    rw [e]
    have x1 : x a ≤ 1 := (single_le_sum (fun i _ => hx.1 i) (mem_univ a)).trans_eq hx.2
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hq b).1 x1) (((hC B).2 β hβ).1 b)
  · refine (h A B _ hM).2 ⟨Pi.single a 1, point_law a, fun β hβ => ?_⟩
    refine ((h.row hq).1 β hβ).trans_eq (sum_congr rfl fun b _ => ?_)
    rw [e, Pi.single_eq_same, one_mul]

/-- **A set of beliefs**: a reading has the five axioms exactly if there is a nonempty set of laws
on each list of options of the others such that the reading is the best chance that some lot gives
under each of them.

* `f`: the reading

The result is an equivalence. -/
theorem beliefs_iff (f : Reading) : (AxiomRise f ∧ AxiomOwnLots f ∧ AxiomOneLot f ∧
    AxiomCertain f ∧ AxiomHedge f) ↔ ∃ C : Beliefs, C.Ok ∧ FromBeliefs C f := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have key := fun (B : Type) [Fintype B] [Nonempty B] {r₀ : B → ℝ}
        (h₀ : ∀ b, 0 ≤ r₀ b ∧ r₀ b ≤ 1) =>
      exists_belief (φ := fun r : B → ℝ => f Unit B fun _ => r)
        (fun r r' h h' hrr => h1 Unit B _ _ (fun _ => h) (fun _ => h') fun _ => hrr)
        (fun r t c hr => h4 B r t c hr) (fun r r' t hr hr' => h5 B r r' t hr hr') h₀
    refine ⟨fun B _ _ => {β | IsLaw β ∧ ∀ r : B → ℝ, (∀ b, 0 ≤ r b ∧ r b ≤ 1) →
      f Unit B (fun _ => r) ≤ ∑ b, β b * r b}, fun B _ _ => ⟨?_, fun β hβ => hβ.1⟩,
      fun A B _ _ _ _ M hM => ⟨?_, ?_⟩⟩
    · obtain ⟨β, hβ, g, _⟩ := key B (r₀ := fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
      exact ⟨β, hβ, g⟩
    · obtain ⟨x, hx, g⟩ := h3 A B M hM
      exact ⟨x, hx, fun β hβ => g.trans (hβ.2 _ fun b => (hM.mix fun _ : Unit => hx) () b)⟩
    · rintro v ⟨x, hx, g⟩
      have hr := fun b => (hM.mix fun _ : Unit => hx) () b
      obtain ⟨β, hβ, g1, g2⟩ := key B hr
      exact ((g β ⟨hβ, g1⟩).trans g2).trans (h2 A Unit B (fun _ => x) M hM fun _ => hx)
  · rintro ⟨C, hC, h⟩
    refine ⟨fun A B _ _ _ _ M N hM hN hMN => ?_, fun A A' B _ _ _ _ _ _ x M hM hx => ?_,
      fun A B _ _ _ _ M hM => ?_, fun B _ _ r t c hr ht0 ht1 hc0 hc1 => ?_,
      fun B _ _ r r' t hr hr' ht0 ht1 => ?_⟩
    · obtain ⟨x, hx, g⟩ := (h A B M hM).1
      refine (h A B N hN).2 ⟨x, hx, fun β hβ => (g β hβ).trans (sum_le_sum fun b _ => ?_)⟩
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (hMN a b) (hx.1 a)) (((hC B).2 β hβ).1 b)
    · obtain ⟨z, hz, g⟩ := (h A' B _ (hM.mix hx)).1
      refine (h A B M hM).2 ⟨_, lot_of_lots hx hz, fun β hβ => (g β hβ).trans_eq ?_⟩
      exact sum_congr rfl fun b _ => by rw [mix_mix]
    · obtain ⟨x, hx, g⟩ := (h A B M hM).1
      exact ⟨x, hx, (h.row fun b => (hM.mix fun _ : Unit => hx) () b).2 g⟩
    · have hr' : ∀ b, 0 ≤ t * r b + (1 - t) * c ∧ t * r b + (1 - t) * c ≤ 1 := fun b => by
        constructor
        · exact add_nonneg (mul_nonneg ht0 (hr b).1) (mul_nonneg (by linarith) hc0)
        · nlinarith [mul_le_mul_of_nonneg_left (hr b).2 ht0,
            mul_le_mul_of_nonneg_left hc1 (by linarith : 0 ≤ 1 - t)]
      have e : ∀ β ∈ C B, ∑ b, β b * (t * r b + (1 - t) * c) =
          t * ∑ b, β b * r b + (1 - t) * c := fun β hβ => by
        have : ∀ b, β b * (t * r b + (1 - t) * c) = t * (β b * r b) + β b * ((1 - t) * c) :=
          fun b => by ring
        simp only [this, sum_add_distrib, ← mul_sum, ← sum_mul, ((hC B).2 β hβ).2, one_mul]
      refine (h.row hr').unique ⟨fun β hβ => ?_, fun v hv => ?_⟩
      · rw [e β hβ]
        have := mul_le_mul_of_nonneg_left ((h.row hr).1 β hβ) ht0
        linarith
      · rcases ht0.eq_or_lt with rfl | ht
        · obtain ⟨β, hβ⟩ := (hC B).1
          have := hv β hβ
          rw [e β hβ] at this
          simpa using this
        · have : (v - (1 - t) * c) / t ≤ f Unit B fun _ => r := (h.row hr).2 fun β hβ => by
            have := hv β hβ
            rw [e β hβ] at this
            rw [div_le_iff₀ ht]
            linarith
          rw [div_le_iff₀ ht] at this
          linarith
    · have hr2 : ∀ b, 0 ≤ t * r b + (1 - t) * r' b ∧ t * r b + (1 - t) * r' b ≤ 1 := fun b => by
        constructor
        · exact add_nonneg (mul_nonneg ht0 (hr b).1) (mul_nonneg (by linarith) (hr' b).1)
        · nlinarith [mul_le_mul_of_nonneg_left (hr b).2 ht0,
            mul_le_mul_of_nonneg_left (hr' b).2 (by linarith : 0 ≤ 1 - t)]
      refine (h.row hr2).2 fun β hβ => ?_
      have e : ∑ b, β b * (t * r b + (1 - t) * r' b) =
          t * ∑ b, β b * r b + (1 - t) * ∑ b, β b * r' b := by
        simp only [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun b _ => by ring
      rw [e]
      exact add_le_add (mul_le_mul_of_nonneg_left ((h.row hr).1 β hβ) ht0)
        (mul_le_mul_of_nonneg_left ((h.row hr').1 β hβ) (by linarith))

/-! ## the two ends of the family -/

/-- if own lots add nothing new, then fewer own options never help: a single option is a lot, too.

* `f`: the reading (implicit)
* `h`: `AxiomOwnLots f`

The result: `f` has `AxiomOwn`. -/
theorem own_of_lots {f : Reading} (h : AxiomOwnLots f) : AxiomOwn f :=
  fun A A' B _ _ _ _ _ _ i M hM => by
    classical
    have := h A A' B (fun a => Pi.single (i a) 1) M hM fun a => point_law (i a)
    refine (congrArg _ (funext fun a => funext fun b => ?_)).trans_le this
    simp [ownMix, Pi.single_apply]

/-- if lots of the others add nothing new, then fewer options of the others never hurt.

* `f`: the reading (implicit)
* `h`: `AxiomOthersLots f`

The result: `f` has `AxiomOthers`. -/
theorem others_of_lots {f : Reading} (h : AxiomOthersLots f) : AxiomOthers f :=
  fun A B B' _ _ _ _ _ _ j M hM => by
    classical
    have := h A B B' (fun b => Pi.single (j b) 1) M hM fun b => point_law (j b)
    refine this.trans_eq (congrArg _ (funext fun a => funext fun b => ?_))
    simp [otherMix, Pi.single_apply]

/-- in the family a sure chance counts as it is.

* `f`: the reading (implicit)
* `h1`: `AxiomOwnLots f`
* `h2`: `AxiomOneLot f`
* `h3`: `AxiomCertain f`

The result: `f` has `AxiomSure`. -/
theorem sure_of_certain {f : Reading} (h1 : AxiomOwnLots f) (h2 : AxiomOneLot f)
    (h3 : AxiomCertain f) : AxiomSure f := fun A B _ _ _ _ c h0 h4 => by
  have e : f Unit B (fun _ _ => c) = c := by
    simpa using h3 B (fun _ => c) 0 c (fun _ => ⟨h0, h4⟩) le_rfl zero_le_one h0 h4
  have hM : Chances fun (_ : A) (_ : B) => c := fun _ _ => ⟨h0, h4⟩
  apply le_antisymm
  · obtain ⟨x, hx, g⟩ := h2 A B _ hM
    rw [ownMix_row hx fun _ => c] at g
    exact g.trans_eq e
  · obtain ⟨a⟩ := ‹Nonempty A›
    exact e.symm.trans_le (own_of_lots h1 A Unit B (fun _ => a) _ hM)

/-- the sure chance with secret lots comes from the set of all beliefs.

The result: `FromBeliefs` for the set of all laws. -/
theorem hidden_all : FromBeliefs (fun B _ _ => {β : B → ℝ | IsLaw β}) hidden :=
  fun A B _ _ _ _ M _ => by
    classical
    constructor
    · obtain ⟨⟨x, hx, h⟩, _⟩ := sureHidden_spec M
      exact ⟨x, hx, fun β hβ => le_mean hβ h⟩
    · rintro v ⟨x, hx, h⟩
      refine le_sureHidden hx fun b => ?_
      simpa [Pi.single_apply] using h _ (point_law b)

/-- the best mean chance over a belief comes from the set that has only this belief.

* `β`: the belief about the others

The result: `FromBeliefs` for the set with one element. -/
theorem believed_one (β : Belief) : FromBeliefs (fun B _ _ => {β B}) (believed β) :=
  fun A B _ _ _ _ M _ => by
    classical
    constructor
    · obtain ⟨a, e⟩ := (bestMean_spec (β B) M).2
      refine ⟨Pi.single a 1, point_law a, ?_⟩
      rintro _ rfl
      refine e.trans_le (le_of_eq (sum_congr rfl fun b _ => ?_))
      simp [ownMix, Pi.single_apply]
    · rintro v ⟨x, hx, h⟩
      have := h _ rfl
      rw [mix_swap] at this
      exact this.trans (mean_le hx (bestMean_spec (β B) M).1)

/-- **One end of the family: all beliefs.** Among the readings that come from a set of beliefs,
fewer options of the others never hurt exactly for the sure chance with secret lots. (`AxiomHedge`
is not used.)

* `f`: the reading (implicit)
* `h1`: `AxiomRise f`
* `h2`: `AxiomOwnLots f`
* `h3`: `AxiomOneLot f`
* `h4`: `AxiomCertain f`

The result is an equivalence. -/
theorem beliefs_others {f : Reading} (h1 : AxiomRise f) (h2 : AxiomOwnLots f)
    (h3 : AxiomOneLot f) (h4 : AxiomCertain f) :
    AxiomOthers f ↔ SameOnChances f hidden := by
  constructor
  · intro h
    refine (hidden_iff f).1 ⟨sure_of_certain h2 h3 h4, h1, h2, ?_⟩
    intro A B B' _ _ _ _ _ _ y M hM hy
    obtain ⟨x, hx, g⟩ := h3 A B M hM
    have hx' : Chances fun (_ : Unit) => ownMix x M := hM.mix fun _ : Unit => hx
    have l := (between (sure_of_certain h2 h3 h4) h1 (own_of_lots h2) h hx').2
    refine g.trans (l.trans ?_)
    have low : ∀ b, sureSeeing (fun _ : Unit => ownMix x M) ≤ ownMix x M b := fun b =>
      sureSeeing_le b fun _ => le_rfl
    have hx2 : Chances fun (_ : Unit) => ownMix x fun a b => otherMix (y b) M a :=
      (hM.mix' hy).mix fun _ : Unit => hx
    refine le_trans ?_ (h2 A Unit B' (fun _ => x) _ (hM.mix' hy) fun _ => hx)
    refine le_trans ?_ (between (sure_of_certain h2 h3 h4) h1 (own_of_lots h2) h hx2).1
    refine le_sureShown () fun b' => ?_
    have e : ownMix x (fun a b => otherMix (y b) M a) b' = ∑ b, y b' b * ownMix x M b :=
      (mix_swap x (y b') M).symm
    rw [e]
    exact le_mean (hy b') low
  · exact fun h => (others_of_lots hidden_axioms.2.2.2).congr h

/-- for a goal that names the own option `a`, the best mean chance over a belief is the mean of the
chances for `a`.

* `β`: the belief about the others (implicit)
* `hβ`: `β.Ok`
* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `[DecidableEq A]`: it can be decided whether two options of the person are the same
* `a`: the option of the person that the goal names
* `q`: the chance of the goal for each option of the others, if the person takes the option `a`
  (implicit)
* `hq`: `∀ (b : B), 0 ≤ q b ∧ q b ≤ 1`

The result is an equation. -/
theorem named_believed {β : Belief} (hβ : β.Ok) {A B : Type} [Fintype A] [Nonempty A]
    [Fintype B] [Nonempty B] [DecidableEq A] (a : A) {q : B → ℝ} (hq : ∀ b, 0 ≤ q b ∧ q b ≤ 1) :
    believed β A B (fun a' b => if a' = a then q b else 0) = ∑ b, β B b * q b := by
  have hC : Beliefs.Ok fun B _ _ => {β B} := fun B _ _ =>
    ⟨⟨_, rfl⟩, by rintro _ rfl; exact hβ B⟩
  rw [named_family hC (believed_one β) a hq]
  exact bestMean_unit (β B) q

/-- **The other end: one belief.** Among the readings that come from a set of beliefs, chances of
exclusive goals add up exactly for the best mean chance over one belief. (`AxiomHedge` is not used.)

* `f`: the reading (implicit)
* `h1`: `AxiomRise f`
* `h2`: `AxiomOwnLots f`
* `h3`: `AxiomOneLot f`
* `h4`: `AxiomCertain f`

The result is an equivalence. -/
theorem beliefs_adds {f : Reading} (h1 : AxiomRise f) (h2 : AxiomOwnLots f)
    (h3 : AxiomOneLot f) (h4 : AxiomCertain f) :
    AxiomAdds f ↔ ∃ β : Belief, β.Ok ∧ SameOnChances f (believed β) := by
  classical
  constructor
  · intro h
    have s := sure_of_certain h2 h3 h4
    refine (believed_iff f).1 ⟨s, h1, own_of_lots h2, fun A B _ _ _ _ M hM => ?_, h⟩
    obtain ⟨x, hx, g⟩ := h3 A B M hM
    obtain ⟨-, k⟩ := mean_of_adds (φ := fun r : B → ℝ => f Unit B fun _ => r)
      (s Unit B 0 le_rfl zero_le_one) (s Unit B 1 zero_le_one le_rfl)
      (fun r r' h h' hrr => h1 Unit B _ _ (fun _ => h) (fun _ => h') fun _ => hrr) (h B)
    obtain ⟨g1, a, e⟩ := bestMean_spec (fun b => f Unit B fun _ => Pi.single b 1) M
    refine ⟨a, g.trans ?_⟩
    refine (k (ownMix x M) fun b => (hM.mix fun _ : Unit => hx) () b).trans_le ?_
    rw [mix_swap]
    exact (mean_le hx g1).trans (e.trans_le (k (M a) (hM a)).ge)
  · rintro ⟨β, hβ, h⟩
    exact (believed_axioms hβ).2.2.2.2.congr h

end SafeAgents.Others
