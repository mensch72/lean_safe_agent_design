import Trial.AxiomPool.OthersAtOnce
import Trial.AxiomPool.OthersBeliefs

/-!
# No axiom in the lists can be left out

The theorems in `OthersReadings.lean`, `OthersBelief.lean`, `OthersAtOnce.lean` and
`OthersBeliefs.lean` say that a list of axioms leaves one reading or one family. Here, for each list
and each axiom in it, there is a reading that breaks this axiom and has all other axioms of the
list:

* `hidden_needed` (for `hidden_iff`), `shown_needed` (for `shown_iff`), `seeing_needed` (for
  `seeing_iff`), `believed_needed` (for `believed_iff`), `atOnce_needed` (for `atOnce_iff`),
  `beliefs_needed` (for `beliefs_iff`).

The readings used are

| reading | what it is | what it breaks |
|---|---|---|
| `zero` | always 0 | `AxiomSure` |
| `lowest` | the least entry of the table | `AxiomOwn` |
| `highest` | the greatest entry of the table | `AxiomOthers`, `AxiomHedge` |
| `pinned`, `pinnedShown`, `pinnedSeeing` | a chance that one side can fix exactly | `AxiomRise` |
| `believed signed` | a mean with a negative weight | `AxiomRise` |
| `worstMean` | the mean over a belief for the worst own option | `AxiomOwn` |
| `foreseen` | the person sees what the others do and has a belief about it | `AxiomShown` |
| `rootSure` | the square root of the sure chance | `AxiomCertain` |

and those from the theorems themselves.
-/

namespace SafeAgents.Others

open Finset

/-! ## five further readings -/

/-- the reading that is always 0.

The result is a reading. -/
def zero : Reading := fun _ _ _ _ _ _ _ => 0

/-- the reading that takes the least entry of the table, as if the person could be made to choose
badly.

The result is a reading. -/
noncomputable def lowest : Reading := fun _ _ _ _ _ _ M =>
  univ.inf' univ_nonempty fun a => univ.inf' univ_nonempty fun b => M a b

/-- the reading that takes the greatest entry of the table, as if the others always helped.

The result is a reading. -/
noncomputable def highest : Reading := fun _ _ _ _ _ _ M =>
  univ.sup' univ_nonempty fun a => univ.sup' univ_nonempty fun b => M a b

/-- the greatest chance that some lot of the person brings about exactly, whatever the others do; 0
if there is none.

The result is a reading. -/
noncomputable def pinned : Reading := fun A _ _ _ _ _ M =>
  sSup {c | c = 0 ∨ ∃ x : A → ℝ, IsLaw x ∧ ∀ b, ownMix x M b = c}

/-- the greatest chance that some single option of the person brings about exactly, whatever the
others do; 0 if there is none.

The result is a reading. -/
noncomputable def pinnedShown : Reading := fun A _ _ _ _ _ M =>
  sSup {c | c = 0 ∨ ∃ a : A, ∀ b, M a b = c}

/-- the least chance that some single option of the others brings about exactly, whatever the person
does; 1 if there is none.

The result is a reading. -/
noncomputable def pinnedSeeing : Reading := fun _ B _ _ _ _ M =>
  sInf {c | c = 1 ∨ ∃ b : B, ∀ a, M a b = c}

/-- the reading that is always 0 breaks the axiom on sure chances; the other seven axioms listed
here hold.

The result: the eight statements about `zero`. -/
theorem zero_axioms : AxiomRise zero ∧ AxiomOwn zero ∧ AxiomOthers zero ∧ AxiomOwnLots zero ∧
    AxiomOthersLots zero ∧ AxiomShown zero ∧ AxiomSeeing zero ∧ ¬ AxiomSure zero := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ => le_rfl, fun A _ _ hA _ _ _ _ => hA.elim fun a => ⟨a, le_rfl⟩,
    fun _ B _ _ _ hB _ _ => hB.elim fun b => ⟨b, le_rfl⟩, fun h => ?_⟩
  exact zero_ne_one (h Unit Unit 1 zero_le_one le_rfl)

section Low

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- the least entry of a table is at most each entry, and it is one of them.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options

The result: the two statements. -/
theorem lowest_spec (M : A → B → ℝ) : (∀ a b, lowest A B M ≤ M a b) ∧
    ∃ a b, lowest A B M = M a b := by
  constructor
  · exact fun a b => (inf'_le (fun a => univ.inf' univ_nonempty fun b => M a b)
      (mem_univ a)).trans (inf'_le (M a) (mem_univ b))
  · obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' (univ_nonempty (α := A))
      fun a => univ.inf' univ_nonempty fun b => M a b
    obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := B)) fun b => M a b
    exact ⟨a, b, ha.trans hb⟩

/-- the greatest entry of a table is at least each entry, and it is one of them.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options

The result: the two statements. -/
theorem highest_spec (M : A → B → ℝ) : (∀ a b, M a b ≤ highest A B M) ∧
    ∃ a b, highest A B M = M a b := by
  constructor
  · exact fun a b => (le_sup' (M a) (mem_univ b)).trans
      (le_sup' (fun a => univ.sup' univ_nonempty fun b => M a b) (mem_univ a))
  · obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := A))
      fun a => univ.sup' univ_nonempty fun b => M a b
    obtain ⟨b, _, hb⟩ := exists_mem_eq_sup' (univ_nonempty (α := B)) fun b => M a b
    exact ⟨a, b, ha.trans hb⟩

end Low

/-- with the least entry fewer own options can help; the other six axioms listed here hold.

The result: the eight statements about `lowest`. -/
theorem lowest_axioms : AxiomSure lowest ∧ AxiomRise lowest ∧ AxiomOthers lowest ∧
    AxiomOthersLots lowest ∧ AxiomShown lowest ∧ AxiomSeeing lowest ∧ ¬ AxiomOwn lowest ∧
      ¬ AxiomOwnLots lowest := by
  have e : lowest Bool Unit (fun a _ => if a then 1 else 0) = 0 := by
    refine le_antisymm ((lowest_spec _).1 false ()) ?_
    obtain ⟨a, b, h⟩ := (lowest_spec fun (a : Bool) (_ : Unit) => if a then (1 : ℝ) else 0).2
    rw [h]
    split_ifs <;> simp
  have e' : lowest Unit Unit (fun _ _ => 1) = 1 := by
    obtain ⟨_, _, h⟩ := (lowest_spec fun (_ _ : Unit) => (1 : ℝ)).2
    exact h
  have hM : Chances fun (a : Bool) (_ : Unit) => if a then (1 : ℝ) else 0 := fun a _ => by
    cases a <;> simp
  refine ⟨fun A B _ _ _ _ c _ _ => ?_, fun A B _ _ _ _ M N _ _ h => ?_,
    fun A B B' _ _ _ _ _ _ j M _ => ?_, fun A B B' _ _ _ _ _ _ y M _ hy => ?_,
    fun A B _ hA _ _ M _ => ?_, fun A B _ _ _ hB M _ => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, h⟩ := (lowest_spec fun (_ : A) (_ : B) => c).2
    exact h
  · obtain ⟨a, b, e⟩ := (lowest_spec N).2
    exact ((lowest_spec M).1 a b).trans ((h a b).trans_eq e.symm)
  · obtain ⟨a, b, e⟩ := (lowest_spec fun a b => M a (j b)).2
    exact ((lowest_spec M).1 a (j b)).trans_eq e.symm
  · obtain ⟨a, b, e⟩ := (lowest_spec fun a b => otherMix (y b) M a).2
    exact (le_mean (hy b) ((lowest_spec M).1 a)).trans_eq e.symm
  · obtain ⟨_, b, e⟩ := (lowest_spec fun (_ : Unit) b => M hA.some b).2
    exact ⟨hA.some, ((lowest_spec M).1 _ b).trans_eq e.symm⟩
  · obtain ⟨a, b, e⟩ := (lowest_spec M).2
    exact ⟨b, ((lowest_spec fun a (_ : Unit) => M a b).1 a ()).trans_eq e.symm⟩
  · have := h Bool Unit Unit (fun _ => true) _ hM
    simp only [ite_true] at this
    rw [e, e'] at this
    norm_num at this
  · have := h Bool Unit Unit (fun _ => Pi.single true 1) _ hM fun _ => point_law true
    rw [e] at this
    have e2 : (fun (_ _ : Unit) => ownMix (Pi.single true 1)
        (fun (a : Bool) (_ : Unit) => if a then (1 : ℝ) else 0) ()) = fun _ _ => 1 := by
      funext _ _
      simp [ownMix]
    have e3 := this.trans_eq' (congrArg (lowest Unit Unit) e2)
    rw [e'] at e3
    norm_num at e3

/-- with the greatest entry fewer options of the others can hurt; the other six axioms listed here
hold.

The result: the eight statements about `highest`. -/
theorem highest_axioms : AxiomSure highest ∧ AxiomRise highest ∧ AxiomOwn highest ∧
    AxiomOwnLots highest ∧ AxiomShown highest ∧ AxiomSeeing highest ∧ ¬ AxiomOthers highest ∧
      ¬ AxiomOthersLots highest := by
  have e : highest Unit Bool (fun _ b => if b then 1 else 0) = 1 := by
    refine le_antisymm ?_ ((highest_spec fun (_ : Unit) (b : Bool) =>
      if b then (1 : ℝ) else 0).1 () true)
    obtain ⟨a, b, h⟩ := (highest_spec fun (_ : Unit) (b : Bool) => if b then (1 : ℝ) else 0).2
    rw [h]
    split_ifs <;> simp
  have e' : highest Unit Unit (fun _ _ => 0) = 0 := by
    obtain ⟨_, _, h⟩ := (highest_spec fun (_ _ : Unit) => (0 : ℝ)).2
    exact h
  have hM : Chances fun (_ : Unit) (b : Bool) => if b then (1 : ℝ) else 0 := fun _ b => by
    cases b <;> simp
  refine ⟨fun A B _ _ _ _ c _ _ => ?_, fun A B _ _ _ _ M N _ _ h => ?_,
    fun A A' B _ _ _ _ _ _ i M _ => ?_, fun A A' B _ _ _ _ _ _ x M _ hx => ?_,
    fun A B _ hA _ _ M _ => ?_, fun A B _ _ _ hB M _ => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, h⟩ := (highest_spec fun (_ : A) (_ : B) => c).2
    exact h
  · obtain ⟨a, b, e⟩ := (highest_spec M).2
    exact e.trans_le ((h a b).trans ((highest_spec N).1 a b))
  · obtain ⟨a, b, e⟩ := (highest_spec fun a b => M (i a) b).2
    exact e.trans_le ((highest_spec M).1 (i a) b)
  · obtain ⟨a, b, e⟩ := (highest_spec fun a b => ownMix (x a) M b).2
    exact e.trans_le (mean_le (hx a) fun k => (highest_spec M).1 k b)
  · obtain ⟨a, b, e⟩ := (highest_spec M).2
    exact ⟨a, e.trans_le ((highest_spec fun (_ : Unit) b => M a b).1 () b)⟩
  · obtain ⟨a, _, e⟩ := (highest_spec fun a (_ : Unit) => M a hB.some).2
    exact ⟨hB.some, e.trans_le ((highest_spec M).1 a _)⟩
  · have := h Unit Bool Unit (fun _ => false) _ hM
    simp only [Bool.false_eq_true, ite_false] at this
    rw [e, e'] at this
    norm_num at this
  · have := h Unit Bool Unit (fun _ => Pi.single false 1) _ hM fun _ => point_law false
    rw [e] at this
    have e2 : (fun (_ _ : Unit) => otherMix (Pi.single false 1)
        (fun (_ : Unit) (b : Bool) => if b then (1 : ℝ) else 0) ()) = fun _ _ => 0 := by
      funext _ _
      simp [otherMix]
    have e3 := this.trans_eq (congrArg (highest Unit Unit) e2)
    rw [e'] at e3
    norm_num at e3

section Pinned

variable {A B : Type}

/-- the chances that a lot of the person brings about exactly are bounded, by 1.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options (implicit)
* `hM`: `Chances M`

The result: the set has an upper bound. -/
theorem pinned_bdd [Fintype A] [Nonempty B] {M : A → B → ℝ} (hM : Chances M) :
    BddAbove {c | c = 0 ∨ ∃ x : A → ℝ, IsLaw x ∧ ∀ b, ownMix x M b = c} := by
  refine ⟨1, ?_⟩
  rintro c (rfl | ⟨x, hx, h⟩)
  · exact zero_le_one
  · obtain ⟨b⟩ := ‹Nonempty B›
    exact (h b).symm.trans_le (mean_le hx fun a => (hM a b).2)

/-- only finitely many chances are brought about exactly by single options of the person.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Fintype A]`: finitely many options of the person
* `[Nonempty B]`: the others have at least one option
* `M`: the chance of the goal for each pair of options

The result: the set is finite. -/
theorem pinnedShown_finite [Fintype A] [Nonempty B] (M : A → B → ℝ) :
    {c | c = 0 ∨ ∃ a : A, ∀ b, M a b = c}.Finite := by
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ((Set.finite_singleton (0 : ℝ)).union (Set.finite_range fun a => M a b)).subset ?_
  rintro c (rfl | ⟨a, h⟩)
  exacts [Or.inl rfl, Or.inr ⟨a, h b⟩]

/-- only finitely many chances are brought about exactly by single options of the others.

* `A`: the options of the person (implicit)
* `B`: the options of the others (implicit)
* `[Nonempty A]`: the person has at least one option
* `[Fintype B]`: finitely many options of the others
* `M`: the chance of the goal for each pair of options

The result: the set is finite. -/
theorem pinnedSeeing_finite [Nonempty A] [Fintype B] (M : A → B → ℝ) :
    {c | c = 1 ∨ ∃ b : B, ∀ a, M a b = c}.Finite := by
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ((Set.finite_singleton (1 : ℝ)).union (Set.finite_range fun b => M a b)).subset ?_
  rintro c (rfl | ⟨b, h⟩)
  exacts [Or.inl rfl, Or.inr ⟨b, h a⟩]

end Pinned

/-- the chance that a lot brings about exactly can fall when all chances rise; the other three
axioms of `hidden_iff` hold.

The result: the four statements about `pinned`. -/
theorem pinned_axioms : AxiomSure pinned ∧ AxiomOwnLots pinned ∧ AxiomOthersLots pinned ∧
    ¬ AxiomRise pinned := by
  have sure : AxiomSure pinned := by
    intro A B _ hA _ hB c h0 _
    refine IsGreatest.csSup_eq ⟨Or.inr ?_, ?_⟩
    · classical
      exact ⟨_, point_law hA.some, fun b => by
        rw [ownMix, ← sum_mul, (point_law hA.some).2, one_mul]⟩
    · rintro d (rfl | ⟨x, hx, h⟩)
      · exact h0
      · rw [← h hB.some, ownMix, ← sum_mul, hx.2, one_mul]
  refine ⟨sure, fun A A' B _ _ _ _ _ _ x M hM hx => ?_, fun A B B' _ _ _ _ _ _ y M hM hy => ?_,
    fun h => ?_⟩
  · refine csSup_le_csSup (pinned_bdd hM) ⟨0, Or.inl rfl⟩ ?_
    rintro c (rfl | ⟨z, hz, h⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨_, lot_of_lots hx hz, fun b => (mix_mix x z M b).symm.trans (h b)⟩
  · refine csSup_le_csSup (pinned_bdd (hM.mix' hy)) ⟨0, Or.inl rfl⟩ ?_
    rintro c (rfl | ⟨x, hx, h⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨x, hx, fun b => ?_⟩
      have := mix_swap x (y b) M
      simp only [h, ← sum_mul, (hy b).2, one_mul] at this
      exact this.symm
  · have := h Unit Bool (fun _ _ => 1 / 2) (fun _ b => if b then 1 else 1 / 2)
      (fun _ _ => by norm_num) (fun _ b => by cases b <;> norm_num)
      fun _ b => by cases b <;> norm_num
    rw [sure Unit Bool (1 / 2) (by norm_num) (by norm_num)] at this
    have e : pinned Unit Bool (fun _ b => if b then 1 else 1 / 2) = 0 := by
      refine IsGreatest.csSup_eq ⟨Or.inl rfl, ?_⟩
      rintro c (rfl | ⟨x, hx, h⟩)
      · exact le_rfl
      · have h1 := h true
        have h2 := h false
        have h3 := hx.2
        simp [ownMix] at h1 h2 h3
        rw [h3] at h1 h2
        norm_num at h1 h2
        linarith
    rw [e] at this
    norm_num at this

/-- the same for single options of the person, with the other axioms of `shown_iff`.

The result: the five statements about `pinnedShown`. -/
theorem pinnedShown_axioms : AxiomSure pinnedShown ∧ AxiomOwn pinnedShown ∧
    AxiomOthers pinnedShown ∧ AxiomShown pinnedShown ∧ ¬ AxiomRise pinnedShown := by
  have sure : AxiomSure pinnedShown := by
    intro A B _ hA _ hB c h0 _
    refine IsGreatest.csSup_eq ⟨Or.inr ⟨hA.some, fun _ => rfl⟩, ?_⟩
    rintro d (rfl | ⟨a, h⟩)
    exacts [h0, (h hB.some).symm.le]
  refine ⟨sure, fun A A' B _ _ _ _ _ _ i M _ => ?_, fun A B B' _ _ _ _ _ _ j M _ => ?_,
    fun A B _ hA _ _ M _ => ?_, fun h => ?_⟩
  · refine csSup_le_csSup (pinnedShown_finite M).bddAbove ⟨0, Or.inl rfl⟩ ?_
    rintro c (rfl | ⟨a, h⟩)
    exacts [Or.inl rfl, Or.inr ⟨i a, h⟩]
  · refine csSup_le_csSup (pinnedShown_finite _).bddAbove ⟨0, Or.inl rfl⟩ ?_
    rintro c (rfl | ⟨a, h⟩)
    exacts [Or.inl rfl, Or.inr ⟨a, fun b => h (j b)⟩]
  · have mem := Set.Nonempty.csSup_mem ⟨0, Or.inl rfl⟩ (pinnedShown_finite M)
    rcases mem with h | ⟨a, h⟩
    · refine ⟨hA.some, h.trans_le ?_⟩
      exact le_csSup (pinnedShown_finite _).bddAbove (Or.inl rfl)
    · exact ⟨a, le_csSup (pinnedShown_finite _).bddAbove (Or.inr ⟨(), h⟩)⟩
  · have := h Unit Bool (fun _ _ => 1 / 2) (fun _ b => if b then 1 else 1 / 2)
      (fun _ _ => by norm_num) (fun _ b => by cases b <;> norm_num)
      fun _ b => by cases b <;> norm_num
    rw [sure Unit Bool (1 / 2) (by norm_num) (by norm_num)] at this
    have e : pinnedShown Unit Bool (fun _ b => if b then 1 else 1 / 2) = 0 := by
      refine IsGreatest.csSup_eq ⟨Or.inl rfl, ?_⟩
      rintro c (rfl | ⟨a, h⟩)
      · exact le_rfl
      · have h1 := h true
        have h2 := h false
        norm_num at h1 h2
        linarith
    rw [e] at this
    norm_num at this

/-- the same for single options of the others, with the other axioms of `seeing_iff`.

The result: the five statements about `pinnedSeeing`. -/
theorem pinnedSeeing_axioms : AxiomSure pinnedSeeing ∧ AxiomOwn pinnedSeeing ∧
    AxiomOthers pinnedSeeing ∧ AxiomSeeing pinnedSeeing ∧ ¬ AxiomRise pinnedSeeing := by
  have sure : AxiomSure pinnedSeeing := by
    intro A B _ hA _ hB c _ h1
    refine IsLeast.csInf_eq ⟨Or.inr ⟨hB.some, fun _ => rfl⟩, ?_⟩
    rintro d (rfl | ⟨a, h⟩)
    exacts [h1, (h hA.some).le]
  refine ⟨sure, fun A A' B _ _ _ _ _ _ i M _ => ?_, fun A B B' _ _ _ _ _ _ j M _ => ?_,
    fun A B _ _ _ hB M _ => ?_, fun h => ?_⟩
  · refine csInf_le_csInf (pinnedSeeing_finite _).bddBelow ⟨1, Or.inl rfl⟩ ?_
    rintro c (rfl | ⟨b, h⟩)
    exacts [Or.inl rfl, Or.inr ⟨b, fun a => h (i a)⟩]
  · refine csInf_le_csInf (pinnedSeeing_finite M).bddBelow ⟨1, Or.inl rfl⟩ ?_
    rintro c (rfl | ⟨b, h⟩)
    exacts [Or.inl rfl, Or.inr ⟨j b, h⟩]
  · have mem := Set.Nonempty.csInf_mem ⟨1, Or.inl rfl⟩ (pinnedSeeing_finite M)
    rcases mem with h | ⟨b, h⟩
    · refine ⟨hB.some, le_trans ?_ h.ge⟩
      exact csInf_le (pinnedSeeing_finite _).bddBelow (Or.inl rfl)
    · exact ⟨b, csInf_le (pinnedSeeing_finite _).bddBelow (Or.inr ⟨(), h⟩)⟩
  · have := h Bool Unit (fun a _ => if a then 1 / 2 else 0) (fun _ _ => 1 / 2)
      (fun a _ => by cases a <;> norm_num) (fun _ _ => by norm_num)
      fun a _ => by cases a <;> norm_num
    rw [sure Bool Unit (1 / 2) (by norm_num) (by norm_num)] at this
    have e : pinnedSeeing Bool Unit (fun a _ => if a then 1 / 2 else 0) = 1 := by
      refine IsLeast.csInf_eq ⟨Or.inl rfl, ?_⟩
      rintro c (rfl | ⟨b, h⟩)
      · exact le_rfl
      · have h1 := h true
        have h2 := h false
        norm_num at h1 h2
        linarith
    rw [e] at this
    norm_num at this

/-! ## beliefs that are none, and other orders -/

/-- weights that add up to 1, although some are negative if there are two options or more: twice the
weight on one option, minus the even weights.

The result is a function that takes the list and one of its entries. -/
noncomputable def signed : Belief := fun B _ _ b =>
  open Classical in 2 * (Pi.single (Classical.arbitrary B) 1 : B → ℝ) b - 1 / Fintype.card B

/-- the belief that gives all options of the others the same chance.

The result is a function that takes the list and one of its entries. -/
noncomputable def even : Belief := fun B _ _ _ => 1 / Fintype.card B

/-- the mean over a belief for the worst own option.

* `β`: the belief about the others

The result is a reading. -/
noncomputable def worstMean (β : Belief) : Reading := fun _ B _ _ _ _ M =>
  univ.inf' univ_nonempty (otherMix (β B) M)

/-- the person sees what the others do before choosing, and has a belief about what this will be:
the mean of the best chances.

* `β`: the belief about the others

The result is a reading. -/
noncomputable def foreseen (β : Belief) : Reading := fun _ B _ _ _ _ M =>
  ∑ b, β B b * univ.sup' univ_nonempty fun a => M a b

/-- the even weights are a law on each list.

The result: `even.Ok`. -/
theorem even_ok : even.Ok := fun B _ _ => by
  refine ⟨fun _ => by unfold even; positivity, ?_⟩
  have : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp [even, this]

/-- with a negative weight the best mean can fall when chances rise; the other axioms of
`believed_iff` hold.

The result: the five statements about `believed signed`. -/
theorem signed_axioms : AxiomSure (believed signed) ∧ AxiomOwn (believed signed) ∧
    AxiomShown (believed signed) ∧ AxiomAdds (believed signed) ∧
      ¬ AxiomRise (believed signed) := by
  classical
  have hs : ∀ (B : Type) [Fintype B] [Nonempty B], ∑ b, signed B b = 1 := fun B _ _ => by
    have h : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    have e : ∑ b, (Pi.single (Classical.arbitrary B) 1 : B → ℝ) b = 1 := (point_law _).2
    simp only [signed, sum_sub_distrib, ← mul_sum]
    rw [show (∑ b, (Pi.single (Classical.arbitrary B) (1 : ℝ) : B → ℝ) b) = 1 by convert e]
    simp [h]
    norm_num
  obtain ⟨g1, g2, g3, g4⟩ := bestMean_axioms hs
  refine ⟨g1, g2, g3, g4, fun h => ?_⟩
  let r : Bool → ℝ := fun b => if b = Classical.arbitrary Bool then 0 else 1
  have := h Unit Bool (fun _ _ => 0) (fun _ => r) (fun _ _ => by norm_num)
    (fun _ b => by simp only [r]; split_ifs <;> norm_num)
    fun _ b => by simp only [r]; split_ifs <;> norm_num
  rw [g1 Unit Bool 0 le_rfl zero_le_one] at this
  have e : believed signed Unit Bool (fun _ => r) = - (1 / 2) := by
    change bestMean (signed Bool) (fun _ : Unit => r) = _
    rw [bestMean_unit, Fintype.sum_bool]
    rcases hx : Classical.arbitrary Bool with _ | _ <;> simp [r, signed, hx]
  rw [e] at this
  norm_num at this

/-- with the worst own option, more own options can hurt; the other axioms of `believed_iff` hold.

* `β`: the belief about the others (implicit)
* `hβ`: `β.Ok`

The result: the five statements about `worstMean β`. -/
theorem worstMean_axioms {β : Belief} (hβ : β.Ok) : AxiomSure (worstMean β) ∧
    AxiomRise (worstMean β) ∧ AxiomShown (worstMean β) ∧ AxiomAdds (worstMean β) ∧
      ¬ AxiomOwn (worstMean β) := by
  have le : ∀ {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M : A → B → ℝ)
      (a : A), worstMean β A B M ≤ otherMix (β B) M a := fun M a => inf'_le _ (mem_univ a)
  have ex : ∀ {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (M : A → B → ℝ),
      ∃ a, worstMean β A B M = otherMix (β B) M a := fun M => by
    obtain ⟨a, _, h⟩ := exists_mem_eq_inf' univ_nonempty (otherMix (β _) M)
    exact ⟨a, h⟩
  have sure : AxiomSure (worstMean β) := fun A B _ _ _ _ c _ _ => by
    obtain ⟨a, h⟩ := ex fun (_ : A) (_ : B) => c
    rw [h, otherMix, ← sum_mul, (hβ B).2, one_mul]
  refine ⟨sure, fun A B _ _ _ _ M N _ _ h => ?_, fun A B _ hA _ _ M _ => ?_,
    fun B _ _ r r' _ _ _ => ?_, fun h => ?_⟩
  · obtain ⟨a, e⟩ := ex N
    exact (le M a).trans ((sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (h a b)
      ((hβ B).1 b)).trans_eq e.symm)
  · obtain ⟨_, e⟩ := ex fun _ : Unit => M hA.some
    exact ⟨hA.some, (le M _).trans_eq e.symm⟩
  · obtain ⟨_, e⟩ := ex fun _ : Unit => fun b => r b + r' b
    obtain ⟨_, e1⟩ := ex fun _ : Unit => r
    obtain ⟨_, e2⟩ := ex fun _ : Unit => r'
    rw [e, e1, e2]
    simp only [otherMix, mul_add, sum_add_distrib]
  · have hM : Chances fun (a : Bool) (_ : Unit) => if a then (1 : ℝ) else 0 := fun a _ => by
      cases a <;> simp
    have := h Bool Unit Unit (fun _ => true) _ hM
    simp only [ite_true] at this
    rw [sure Unit Unit 1 zero_le_one le_rfl] at this
    have := this.trans (le _ false)
    simp [otherMix] at this
    norm_num at this

/-- if the person sees what the others do, one own option is not enough; the other axioms of
`believed_iff` hold.

The result: the five statements about `foreseen even`. -/
theorem foreseen_axioms : AxiomSure (foreseen even) ∧ AxiomRise (foreseen even) ∧
    AxiomOwn (foreseen even) ∧ AxiomAdds (foreseen even) ∧ ¬ AxiomShown (foreseen even) := by
  have top : ∀ {A B : Type} [Fintype A] [Nonempty A] (M : A → B → ℝ) (a : A) (b : B),
      M a b ≤ univ.sup' univ_nonempty fun a => M a b := fun M a b =>
    le_sup' (fun a => M a b) (mem_univ a)
  have row : ∀ {B : Type} [Fintype B] [Nonempty B] (r : B → ℝ),
      foreseen even Unit B (fun _ => r) = ∑ b, even B b * r b := fun r => by
    simp [foreseen]
  refine ⟨fun A B _ _ _ _ c _ _ => ?_, fun A B _ _ _ _ M N _ _ h => ?_,
    fun A A' B _ _ _ _ _ _ i M _ => ?_, fun B _ _ r r' _ _ _ => ?_, fun h => ?_⟩
  · simp only [foreseen, sup'_const, ← sum_mul, (even_ok B).2, one_mul]
  · exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (sup'_le _ _ fun a _ => (h a b).trans (top N a b)) ((even_ok B).1 b)
  · exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
      (sup'_le _ _ fun a _ => top M (i a) b) ((even_ok B).1 b)
  · rw [row, row, row]
    simp only [mul_add, sum_add_distrib]
  · obtain ⟨a, ha⟩ := h Bool Bool pennies pennies_chances
    rw [row] at ha
    have e : foreseen even Bool Bool pennies = 1 := by
      have : ∀ b, (univ.sup' univ_nonempty fun a => pennies a b) = 1 := fun b =>
        le_antisymm (sup'_le _ _ fun a _ => (pennies_chances a b).2)
          ((by simp [pennies] : (1 : ℝ) = pennies b b).trans_le (top pennies b b))
      simp only [foreseen, this, mul_one, (even_ok Bool).2]
    rw [e, Fintype.sum_bool] at ha
    cases a <;> · simp [even, pennies] at ha; norm_num at ha

/-! ## each axiom is needed -/

/-- **each of the four axioms of `hidden_iff` is needed.**

The result: for each axiom a reading that breaks it and has the other three. -/
theorem hidden_needed :
    (∃ f, AxiomRise f ∧ AxiomOwnLots f ∧ AxiomOthersLots f ∧ ¬ AxiomSure f) ∧
    (∃ f, AxiomSure f ∧ AxiomOwnLots f ∧ AxiomOthersLots f ∧ ¬ AxiomRise f) ∧
    (∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomOthersLots f ∧ ¬ AxiomOwnLots f) ∧
    ∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomOwnLots f ∧ ¬ AxiomOthersLots f :=
  ⟨⟨zero, zero_axioms.1, zero_axioms.2.2.2.1, zero_axioms.2.2.2.2.1, zero_axioms.2.2.2.2.2.2.2⟩,
    ⟨pinned, pinned_axioms⟩,
    ⟨lowest, lowest_axioms.1, lowest_axioms.2.1, lowest_axioms.2.2.2.1,
      lowest_axioms.2.2.2.2.2.2.2⟩,
    ⟨highest, highest_axioms.1, highest_axioms.2.1, highest_axioms.2.2.2.1,
      highest_axioms.2.2.2.2.2.2.2⟩⟩

/-- **each of the five axioms of `shown_iff` is needed.**

The result: for each axiom a reading that breaks it and has the other four. -/
theorem shown_needed :
    (∃ f, AxiomRise f ∧ AxiomOwn f ∧ AxiomOthers f ∧ AxiomShown f ∧ ¬ AxiomSure f) ∧
    (∃ f, AxiomSure f ∧ AxiomOwn f ∧ AxiomOthers f ∧ AxiomShown f ∧ ¬ AxiomRise f) ∧
    (∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomOthers f ∧ AxiomShown f ∧ ¬ AxiomOwn f) ∧
    (∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomOwn f ∧ AxiomShown f ∧ ¬ AxiomOthers f) ∧
    ∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomOwn f ∧ AxiomOthers f ∧ ¬ AxiomShown f := by
  refine ⟨⟨zero, zero_axioms.1, zero_axioms.2.1, zero_axioms.2.2.1, zero_axioms.2.2.2.2.2.1,
    zero_axioms.2.2.2.2.2.2.2⟩, ⟨pinnedShown, pinnedShown_axioms⟩,
    ⟨lowest, lowest_axioms.1, lowest_axioms.2.1, lowest_axioms.2.2.1, lowest_axioms.2.2.2.2.1,
      lowest_axioms.2.2.2.2.2.2.1⟩,
    ⟨highest, highest_axioms.1, highest_axioms.2.1, highest_axioms.2.2.1,
      highest_axioms.2.2.2.2.1, highest_axioms.2.2.2.2.2.2.1⟩,
    ⟨seeing, seeing_axioms.1, seeing_axioms.2.1, seeing_axioms.2.2.1, seeing_axioms.2.2.2.1,
      fun h => ?_⟩⟩
  have e : sureSeeing pennies = sureShown pennies := (shown_iff seeing).1 ⟨seeing_axioms.1,
    seeing_axioms.2.1, seeing_axioms.2.2.1, seeing_axioms.2.2.2.1, h⟩ Bool Bool pennies
      pennies_chances
  rw [pennies_values.1, pennies_values.2.2] at e
  exact one_ne_zero e

/-- **each of the five axioms of `seeing_iff` is needed.**

The result: for each axiom a reading that breaks it and has the other four. -/
theorem seeing_needed :
    (∃ f, AxiomRise f ∧ AxiomOwn f ∧ AxiomOthers f ∧ AxiomSeeing f ∧ ¬ AxiomSure f) ∧
    (∃ f, AxiomSure f ∧ AxiomOwn f ∧ AxiomOthers f ∧ AxiomSeeing f ∧ ¬ AxiomRise f) ∧
    (∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomOthers f ∧ AxiomSeeing f ∧ ¬ AxiomOwn f) ∧
    (∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomOwn f ∧ AxiomSeeing f ∧ ¬ AxiomOthers f) ∧
    ∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomOwn f ∧ AxiomOthers f ∧ ¬ AxiomSeeing f := by
  refine ⟨⟨zero, zero_axioms.1, zero_axioms.2.1, zero_axioms.2.2.1, zero_axioms.2.2.2.2.2.2.1,
    zero_axioms.2.2.2.2.2.2.2⟩, ⟨pinnedSeeing, pinnedSeeing_axioms⟩,
    ⟨lowest, lowest_axioms.1, lowest_axioms.2.1, lowest_axioms.2.2.1, lowest_axioms.2.2.2.2.2.1,
      lowest_axioms.2.2.2.2.2.2.1⟩,
    ⟨highest, highest_axioms.1, highest_axioms.2.1, highest_axioms.2.2.1,
      highest_axioms.2.2.2.2.2.1, highest_axioms.2.2.2.2.2.2.1⟩,
    ⟨shown, shown_axioms.1, shown_axioms.2.1, shown_axioms.2.2.1, shown_axioms.2.2.2.1,
      fun h => ?_⟩⟩
  have e : sureShown pennies = sureSeeing pennies := (seeing_iff shown).1 ⟨shown_axioms.1,
    shown_axioms.2.1, shown_axioms.2.2.1, shown_axioms.2.2.2.1, h⟩ Bool Bool pennies
      pennies_chances
  rw [pennies_values.1, pennies_values.2.2] at e
  exact zero_ne_one e

/-- **each of the five axioms of `believed_iff` is needed.**

The result: for each axiom a reading that breaks it and has the other four. -/
theorem believed_needed :
    (∃ f, AxiomRise f ∧ AxiomOwn f ∧ AxiomShown f ∧ AxiomAdds f ∧ ¬ AxiomSure f) ∧
    (∃ f, AxiomSure f ∧ AxiomOwn f ∧ AxiomShown f ∧ AxiomAdds f ∧ ¬ AxiomRise f) ∧
    (∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomShown f ∧ AxiomAdds f ∧ ¬ AxiomOwn f) ∧
    (∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomOwn f ∧ AxiomAdds f ∧ ¬ AxiomShown f) ∧
    ∃ f, AxiomSure f ∧ AxiomRise f ∧ AxiomOwn f ∧ AxiomShown f ∧ ¬ AxiomAdds f :=
  ⟨⟨zero, zero_axioms.1, zero_axioms.2.1, zero_axioms.2.2.2.2.2.1,
    fun _ _ _ _ _ _ _ _ => (add_zero (0 : ℝ)).symm, zero_axioms.2.2.2.2.2.2.2⟩,
    ⟨believed signed, signed_axioms⟩, ⟨worstMean even, worstMean_axioms even_ok⟩,
    ⟨foreseen even, foreseen_axioms⟩,
    ⟨shown, shown_axioms.1, shown_axioms.2.1, shown_axioms.2.2.1, shown_axioms.2.2.2.2,
      not_adds_of_others shown_axioms.1 shown_axioms.2.2.2.1⟩⟩

/-- **both demands of `atOnce_iff` are needed**: the reading of a person who sees the others has
only the first, and the one of a person who is seen only the second.

The result: the four statements. -/
theorem atOnce_needed : (AxiomCountsSure seeing ∧ ¬ AxiomAtOnce seeing) ∧
    AxiomAtOnce shown ∧ ¬ AxiomCountsSure shown := by
  refine ⟨⟨seeing_countsSure, seeing_not_atOnce⟩, shown_atOnce, fun h => ?_⟩
  have e := (countsSure_iff shown).1 h Bool Bool pennies pennies_chances
  change sureHidden pennies ≤ sureShown pennies at e
  rw [pennies_values.1, pennies_values.2.1] at e
  norm_num at e

/-- the square root of the sure chance with secret lots.

The result is a reading. -/
noncomputable def rootSure : Reading := fun _ _ _ _ _ _ M => Real.sqrt (sureHidden M)

/-- with one own option the sure chance is the least entry of the row.

* `B`: the options of the others (implicit)
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `r`: a row: the chance of the goal for each option of the others

The result: it is at most each entry, and it is one of them. -/
theorem sureHidden_row {B : Type} [Fintype B] [Nonempty B] (r : B → ℝ) :
    (∀ b, sureHidden (fun _ : Unit => r) ≤ r b) ∧ ∃ b, sureHidden (fun _ : Unit => r) = r b := by
  classical
  obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec fun _ : Unit => r
  rw [ownMix_row hx] at h1
  refine ⟨h1, ?_⟩
  obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := B)) r
  refine ⟨b, le_antisymm (h1 b) (le_sureHidden isLaw_unit fun c => ?_)⟩
  rw [ownMix_row isLaw_unit]
  exact hb.symm.trans_le (inf'_le _ (mem_univ c))

/-- the square root of the sure chance does not mix with known chances as chances do; the other
axioms of `beliefs_iff` hold.

The result: the five statements about `rootSure`. -/
theorem rootSure_axioms : AxiomRise rootSure ∧ AxiomOwnLots rootSure ∧ AxiomOneLot rootSure ∧
    AxiomHedge rootSure ∧ ¬ AxiomCertain rootSure := by
  obtain ⟨-, g2, g3, -⟩ := hidden_axioms
  refine ⟨fun A B _ _ _ _ M N hM hN h => Real.sqrt_le_sqrt (g2 A B M N hM hN h),
    fun A A' B _ _ _ _ _ _ x M hM hx => Real.sqrt_le_sqrt (g3 A A' B x M hM hx),
    fun A B _ _ _ _ M _ => ?_, fun B _ _ r r' t hr hr' ht0 ht1 => ?_, fun h => ?_⟩
  · obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec M
    refine ⟨x, hx, Real.sqrt_le_sqrt (le_sureHidden isLaw_unit fun b => ?_)⟩
    rw [ownMix_row isLaw_unit]
    exact h1 b
  · obtain ⟨h1, b1, e1⟩ := sureHidden_row r
    obtain ⟨h2, b2, e2⟩ := sureHidden_row r'
    obtain ⟨h3, b3, e3⟩ := sureHidden_row fun b => t * r b + (1 - t) * r' b
    have p1 : 0 ≤ sureHidden fun _ : Unit => r := e1.symm ▸ (hr b1).1
    have p2 : 0 ≤ sureHidden fun _ : Unit => r' := e2.symm ▸ (hr' b2).1
    have low : t * sureHidden (fun _ : Unit => r) + (1 - t) * sureHidden (fun _ : Unit => r') ≤
        sureHidden fun (_ : Unit) b => t * r b + (1 - t) * r' b := by
      rw [e3]
      exact add_le_add (mul_le_mul_of_nonneg_left (h1 b3) ht0)
        (mul_le_mul_of_nonneg_left (h2 b3) (by linarith))
    refine le_trans ?_ (Real.sqrt_le_sqrt low)
    have := Real.strictConcaveOn_sqrt.concaveOn.2 (Set.mem_Ici.2 p1) (Set.mem_Ici.2 p2) ht0
      (by linarith : 0 ≤ 1 - t) (by ring)
    simp only [smul_eq_mul] at this
    exact this
  · have := h Unit (fun _ => 0) 0 (1 / 4) (fun _ => by norm_num) le_rfl zero_le_one (by norm_num)
      (by norm_num)
    obtain ⟨_, _, e⟩ := sureHidden_row fun _ : Unit => (0 : ℝ) * 0 + (1 - 0) * (1 / 4)
    simp only [rootSure] at this
    rw [e] at this
    norm_num at this

/-- with one own option it does not matter whether the person sees the others.

* `B`: the options of the others (implicit)
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option
* `r`: a row: the chance of the goal for each option of the others

The result is an equation. -/
theorem seeing_row {B : Type} [Fintype B] [Nonempty B] (r : B → ℝ) :
    seeing Unit B (fun _ => r) = hidden Unit B fun _ => r := by
  obtain ⟨h1, b, e⟩ := sureHidden_row r
  change sureSeeing (fun _ : Unit => r) = sureHidden fun _ : Unit => r
  refine le_antisymm ?_ (sureShown_le_hidden _).2
  rw [e]
  exact sureSeeing_le b fun _ => le_rfl

/-- weights that add up to 1, positive or not, give a reading with all axioms of `beliefs_iff` other
than `AxiomRise`.

* `β`: weights for each list of options of the others (implicit)
* `hβ`: `∀ (B : Type) [Fintype B] [Nonempty B], ∑ b, β B b = 1`

The result: the four statements. -/
theorem bestMean_family {β : Belief}
    (hβ : ∀ (B : Type) [Fintype B] [Nonempty B], ∑ b, β B b = 1) : AxiomOwnLots (believed β) ∧
      AxiomOneLot (believed β) ∧ AxiomCertain (believed β) ∧ AxiomHedge (believed β) := by
  classical
  refine ⟨fun A A' B _ _ _ _ _ _ x M _ hx => ?_, fun A B _ _ _ _ M _ => ?_,
    fun B _ _ r t c _ _ _ _ _ => ?_, fun B _ _ r r' t _ _ _ _ => ?_⟩
  · obtain ⟨a, e⟩ := (bestMean_spec (β B) fun a b => ownMix (x a) M b).2
    refine e.trans_le ((mix_swap (x a) (β B) M).trans_le ?_)
    exact mean_le (hx a) (bestMean_spec (β B) M).1
  · obtain ⟨a, e⟩ := (bestMean_spec (β B) M).2
    refine ⟨Pi.single a 1, point_law a, ?_⟩
    have : ownMix (Pi.single a 1) M = M a := funext fun b => by simp [ownMix, Pi.single_apply]
    rw [this]
    exact (e.trans (bestMean_unit (β B) (M a)).symm).le
  · simp only [believed, bestMean_unit]
    have : ∀ b, β B b * (t * r b + (1 - t) * c) = t * (β B b * r b) + β B b * ((1 - t) * c) :=
      fun b => by ring
    simp only [this, sum_add_distrib, ← mul_sum, ← sum_mul, hβ B, one_mul]
  · simp only [believed, bestMean_unit]
    refine le_of_eq ?_
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by ring

/-- the weights `signed` add up to 1.

* `B`: the options of the others
* `[Fintype B]`: finitely many options of the others
* `[Nonempty B]`: the others have at least one option

The result is an equation. -/
theorem signed_sum (B : Type) [Fintype B] [Nonempty B] : ∑ b, signed B b = 1 := by
  have h := signed_axioms.1 Unit B 1 zero_le_one le_rfl
  simpa [believed, bestMean_unit] using h

/-- the sure chance with secret lots has the three axioms of `beliefs_iff` that are not in
`hidden_axioms`.

The result: the three statements. -/
theorem hidden_family : AxiomOneLot hidden ∧ AxiomCertain hidden ∧ AxiomHedge hidden := by
  refine ⟨fun A B _ _ _ _ M _ => ?_, fun B _ _ r t c _ ht0 ht1 _ _ => ?_,
    fun B _ _ r r' t _ _ ht0 ht1 => ?_⟩
  · obtain ⟨⟨x, hx, h1⟩, _⟩ := sureHidden_spec M
    refine ⟨x, hx, le_sureHidden isLaw_unit fun b => ?_⟩
    rw [ownMix_row isLaw_unit]
    exact h1 b
  · obtain ⟨h1, b1, e1⟩ := sureHidden_row r
    obtain ⟨h3, b3, e3⟩ := sureHidden_row fun b => t * r b + (1 - t) * c
    change sureHidden (fun (_ : Unit) b => t * r b + (1 - t) * c) =
      t * sureHidden (fun _ : Unit => r) + (1 - t) * c
    apply le_antisymm
    · exact (h3 b1).trans_eq (by rw [e1])
    · rw [e3]
      linarith [mul_le_mul_of_nonneg_left (h1 b3) ht0]
  · obtain ⟨h1, _⟩ := sureHidden_row r
    obtain ⟨h2, _⟩ := sureHidden_row r'
    obtain ⟨_, b3, e3⟩ := sureHidden_row fun b => t * r b + (1 - t) * r' b
    change t * sureHidden (fun _ : Unit => r) + (1 - t) * sureHidden (fun _ : Unit => r') ≤
      sureHidden fun (_ : Unit) b => t * r b + (1 - t) * r' b
    rw [e3]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1 b3) ht0)
      (mul_le_mul_of_nonneg_left (h2 b3) (by linarith))

/-- **each of the five axioms of `beliefs_iff` is needed.**

The result: for each axiom a reading that breaks it and has the other four. -/
theorem beliefs_needed :
    (∃ f, AxiomOwnLots f ∧ AxiomOneLot f ∧ AxiomCertain f ∧ AxiomHedge f ∧ ¬ AxiomRise f) ∧
    (∃ f, AxiomRise f ∧ AxiomOneLot f ∧ AxiomCertain f ∧ AxiomHedge f ∧ ¬ AxiomOwnLots f) ∧
    (∃ f, AxiomRise f ∧ AxiomOwnLots f ∧ AxiomCertain f ∧ AxiomHedge f ∧ ¬ AxiomOneLot f) ∧
    (∃ f, AxiomRise f ∧ AxiomOwnLots f ∧ AxiomOneLot f ∧ AxiomHedge f ∧ ¬ AxiomCertain f) ∧
    ∃ f, AxiomRise f ∧ AxiomOwnLots f ∧ AxiomOneLot f ∧ AxiomCertain f ∧ ¬ AxiomHedge f := by
  classical
  obtain ⟨s2, s3, s4, s5⟩ := bestMean_family signed_sum
  obtain ⟨-, -, e4, e5⟩ := bestMean_family fun B _ _ => (even_ok B).2
  obtain ⟨-, w2, -, -, w5⟩ := worstMean_axioms even_ok
  obtain ⟨-, l2, l3⟩ := hidden_family
  have wrow : ∀ (B : Type) [Fintype B] [Nonempty B] (r : B → ℝ),
      worstMean even Unit B (fun _ => r) = believed even Unit B fun _ => r := fun B _ _ r => by
    simp [worstMean, believed, bestMean]
  refine ⟨⟨believed signed, s2, s3, s4, s5, signed_axioms.2.2.2.2⟩,
    ⟨worstMean even, w2, fun A B _ hA _ _ M _ => ?_, fun B _ _ r t c hr h0 h1 h2 h3 => ?_,
      fun B _ _ r r' t hr hr' h0 h1 => ?_, fun h => w5 (own_of_lots h)⟩,
    ⟨seeing, seeing_axioms.2.1, fun A A' B _ _ _ _ _ _ x M _ hx => ?_,
      fun B _ _ r t c hr h0 h1 h2 h3 => ?_, fun B _ _ r r' t hr hr' h0 h1 => ?_, fun h => ?_⟩,
    ⟨rootSure, rootSure_axioms⟩,
    ⟨highest, highest_axioms.2.1, highest_axioms.2.2.2.1, fun A B _ _ _ _ M _ => ?_,
      fun B _ _ r t c _ h0 h1 _ _ => ?_, fun h => ?_⟩⟩
  · refine ⟨Pi.single hA.some 1, point_law _, ?_⟩
    have : ownMix (Pi.single hA.some 1) M = M hA.some := funext fun b => by
      simp [ownMix, Pi.single_apply]
    rw [this, wrow]
    exact (inf'_le _ (mem_univ hA.some)).trans_eq (bestMean_unit (even B) (M hA.some)).symm
  · rw [wrow, wrow]
    exact e4 B r t c hr h0 h1 h2 h3
  · rw [wrow, wrow, wrow]
    exact e5 B r r' t hr hr' h0 h1
  · obtain ⟨b, hb⟩ := (sureSeeing_spec M).1
    exact sureSeeing_le b fun a => mean_le (hx a) hb
  · rw [seeing_row, seeing_row]
    exact l2 B r t c hr h0 h1 h2 h3
  · rw [seeing_row, seeing_row, seeing_row]
    exact l3 B r r' t hr hr' h0 h1
  · obtain ⟨x, hx, g⟩ := h Bool Bool pennies pennies_chances
    rw [seeing_row] at g
    have g' := g.trans (hidden_axioms.2.2.1 Bool Unit Bool (fun _ => x) pennies pennies_chances
      fun _ => hx)
    change sureSeeing pennies ≤ sureHidden pennies at g'
    rw [pennies_values.2.2, pennies_values.2.1] at g'
    norm_num at g'
  · obtain ⟨a, b, e⟩ := (highest_spec M).2
    refine ⟨Pi.single a 1, point_law a, ?_⟩
    have : ownMix (Pi.single a 1) M = M a := funext fun b => by simp [ownMix, Pi.single_apply]
    rw [this, e]
    exact (highest_spec fun _ : Unit => M a).1 () b
  · obtain ⟨h2, _, b, e⟩ := highest_spec fun _ : Unit => r
    obtain ⟨h3, _, b', e'⟩ := highest_spec fun (_ : Unit) b => t * r b + (1 - t) * c
    apply le_antisymm
    · rw [e']
      linarith [mul_le_mul_of_nonneg_left (h2 () b') h0]
    · rw [e]
      exact h3 () b
  · have g := h Bool (fun b => if b then 1 else 0) (fun b => if b then 0 else 1) (1 / 2)
      (fun b => by cases b <;> simp) (fun b => by cases b <;> simp) (by norm_num) (by norm_num)
    have h2 := (highest_spec fun (_ : Unit) (b : Bool) => if b then (1 : ℝ) else 0).1 () true
    have h3 := (highest_spec fun (_ : Unit) (b : Bool) => if b then (0 : ℝ) else 1).1 () false
    obtain ⟨_, b, e⟩ := (highest_spec fun (_ : Unit) (b : Bool) =>
      1 / 2 * (if b then (1 : ℝ) else 0) + (1 - 1 / 2) * if b then 0 else 1).2
    rw [e] at g
    simp only [ite_true, Bool.false_eq_true, ite_false] at h2 h3
    cases b <;> norm_num at g <;> linarith

end SafeAgents.Others
