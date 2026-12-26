import Trial.GoalFree.MeanLots
import Trial.GoalFree.RegWords

/-!
# The mean of order β: disjoint sets of outcomes as the words of a code (trial, for review)

First part of the lower bound of `MeanBelow.lean`. A code is a set of words, each of which stands
for a plan and is read off some outcomes (`RegWords.lean`).

* `SureForm.mean_words`: the number of options of a situation with a code whose words are read
  correctly with a chance of at least `κ`. Here the mean of order `β` after a seen lot enters.
* `SureForm.family_le`: let the plan `i` yield each outcome of the set `E i` with a chance of at
  least `w`. Then `K` disjoint sets of `s` outcomes, each inside some `E i`, are such words, with
  `κ = s w / 2`. So `s K^β` is bounded.

**Status**: proved with the standard axioms only; no `sorry`; no new definition.
-/

namespace SafeAgents

open Pool

namespace GoalFree

variable {X : Situation → ℝ} {β b ρ : ℝ}

/-! ### Codes -/

/-- a sure outcome of less volume that comes earlier has more options.

* `hb`, `hρ`, `ha`, `h`: `0 ≤ b`; `0 ≤ ρ`; `0 < a`; `a ≤ a'`
* `hδ`: `δ ≤ δ'`
* `b`, `ρ`: the two numbers of the metric (implicit), with `hb`, `hρ`: not negative
* `a`, `a'`: the volumes (implicit), with `ha`: positive, `h`: ordered
* `δ`, `δ'`: the delays (implicit), with `hδ`: ordered

The result is the inequality. -/
theorem sureCount_anti (hb : 0 ≤ b) (hρ : 0 ≤ ρ) {a a' δ δ' : ℝ} (ha : 0 < a) (h : a ≤ a')
    (hδ : δ ≤ δ') : sureCount b ρ a' δ' ≤ sureCount b ρ a δ :=
  mul_le_mul (Real.rpow_le_rpow_of_nonpos ha h (neg_nonpos.2 hb))
    (Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (mul_le_mul_of_nonneg_left hδ hρ)))
    (Real.rpow_nonneg two_pos.le _) (Real.rpow_nonneg ha.le _)

open Classical in
/-- **the options of a situation with a code.**

* `[Fintype W]`, `[Nonempty W]`: `W` is finite; `W` is not empty
* `h`, `hm`, `h0`, `hS`: `GoalFree.SureForm X b ρ`; `GoalFree.AxiomSeenLotMean β X`; `0 < β`; `S.Ok`
* `k0`, `k1`, `δ0`, `hδ`: `0 < κ`; `κ < 1`; `0 ≤ δ`; `∀ (w : W) (y : S.Out), d y = some w → S.delay
  y ≤ δ`
* `hw`: `∀ (w : W), κ ≤ ∑ y, if d y = some w then S.menu.law (c w) y else 0`
* `hv`: `∀ (w : W), (∑ y, if d y = some w then S.vol y else 0) ≤ κ * v`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form, `hm`: after a seen
  lot the metric takes the mean of order `β`
* `β`: the order (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `W`: the words, finitely many and at least one (implicit)
* `c`: the plan for each word (implicit)
* `d`: the decoder (implicit)
* `κ`: a chance (implicit), with `k0`, `k1`: strictly between 0 and 1, `hw`: each word is read
  correctly with a chance of at least `κ`
* `v`, `δ`: a volume and a time (implicit), with `δ0`: the time is not negative, `hv`: the outcomes
  of a word have at most the volume `κ v` together, `hδ`: none of them comes later than `δ`

The result is the inequality; the summand `1 + b` pays for the knowledge whether the word is
right. -/
theorem SureForm.mean_words (h : SureForm X b ρ) (hm : AxiomSeenLotMean β X) (h0 : 0 < β)
    {S : Situation} (hS : S.Ok) {W : Type} [Fintype W] [Nonempty W] {c : W → S.menu.Opt}
    {d : S.Out → Option W} {κ : ℝ} (k0 : 0 < κ) (k1 : κ < 1)
    (hw : ∀ w, κ ≤ ∑ y, if d y = some w then S.menu.law (c w) y else 0) {v δ : ℝ} (δ0 : 0 ≤ δ)
    (hv : ∀ w, ∑ y, (if d y = some w then S.vol y else 0) ≤ κ * v)
    (hδ : ∀ w y, d y = some w → S.delay y ≤ δ) :
    κ * (Fintype.card W * sureCount b ρ v δ) ^ β ≤ 2 ^ (β * (X S + (1 + b))) := by
  obtain ⟨a, R, a0, a1, R0, _, okP, okR, le⟩ := h.exists_wordLot hS hS.menu k0 k1 hw δ0 hδ
    (D := ∑ y, S.delay y) fun y => Finset.single_le_sum (fun y _ => hS.delay y) (Finset.mem_univ y)
  have l := Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left le h0.le)
  rw [either_mean h.shared hm okP okR k0 k1] at l
  have a2 : ∀ w, a w ≤ v := fun w => by
    refine le_of_mul_le_mul_left ?_ k0
    rw [a1]
    refine (Finset.sum_le_sum fun y _ => ?_).trans (hv w)
    split_ifs
    exacts [half_le_self (hS.vol y).le, le_rfl]
  have v0 : 0 < v := (a0 (Classical.arbitrary W)).trans_le (a2 _)
  have n : Fintype.card W * sureCount b ρ v δ ≤ (2 : ℝ) ^ X (pick W a fun _ => δ) := by
    rw [h.two_rpow_pick W a (fun _ => δ) a0 fun _ => δ0, ← nsmul_eq_mul, ← Finset.card_univ,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun w _ => sureCount_anti h.vol h.rate (a0 w) (a2 w) le_rfl
  have n2 : (Fintype.card W * sureCount b ρ v δ) ^ β
      ≤ (2 : ℝ) ^ (β * X (pick W a fun _ => δ)) := by
    rw [mul_comm β, Real.rpow_mul two_pos.le]
    exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (sureCount_pos v0 δ).le) n h0.le
  have q : 0 ≤ (1 - κ) * (2 : ℝ) ^ (β * X (GoalFree.sure R (∑ y, S.delay y))) :=
    mul_nonneg (sub_pos.2 k1).le (Real.rpow_nonneg two_pos.le _)
  exact (mul_le_mul_of_nonneg_left n2 k0.le).trans (le_of_add_le_of_nonneg_left l q)

/-! ### Disjoint sets of outcomes as words -/

open Classical in
/-- **a bound for the number of disjoint sets of outcomes of one kind.**

* `h`, `hm`, `h0`, `hS`: `GoalFree.SureForm X b ρ`; `GoalFree.AxiomSeenLotMean β X`; `0 < β`; `S.Ok`
* `w0`, `δ0`, `hw`, `hv`: `0 < w`; `0 ≤ δ`; `∀ (i : S.menu.Opt), ∀ y ∈ E i, w ≤ S.menu.law i y`; `∀
  (i : S.menu.Opt), ∀ y ∈ E i, S.vol y ≤ v`
* `hδ`, `hs`, `hF`, `dis`: `∀ (i : S.menu.Opt), ∀ y ∈ E i, S.delay y ≤ δ`; `0 < s`; `F.Nonempty`;
  `(↑F).PairwiseDisjoint id`
* `mem`: `∀ A ∈ F, A.card = s ∧ ∃ i, A ⊆ E i`
* `X`, `b`, `ρ`: the metric and its two numbers (implicit), with `h`: their form, `hm`: after a seen
  lot the metric takes the mean of order `β`
* `β`: the order (implicit), with `h0`: positive
* `S`: the situation (implicit), with `hS`: its laws
* `E`: a set of outcomes for each plan (implicit)
* `w`, `v`, `δ`: a chance, a volume and a time (implicit), with `w0`: the chance is positive, `δ0`:
  the time is not negative, `hw`: the plan yields each outcome of its set with at least this chance,
  `hv`, `hδ`: these outcomes have at most this volume and come not later than `δ`
* `s`: a size (implicit), with `hs`: not 0
* `F`: finitely many sets of outcomes (implicit), with `hF`: at least one, `dis`: disjoint, `mem`:
  each has `s` elements and lies in the set of one plan

The result is the inequality. -/
theorem SureForm.family_le (h : SureForm X b ρ) (hm : AxiomSeenLotMean β X) (h0 : 0 < β)
    {S : Situation} (hS : S.Ok) {E : S.menu.Opt → Finset S.Out} {w v δ : ℝ} (w0 : 0 < w)
    (δ0 : 0 ≤ δ) (hw : ∀ i, ∀ y ∈ E i, w ≤ S.menu.law i y) (hv : ∀ i, ∀ y ∈ E i, S.vol y ≤ v)
    (hδ : ∀ i, ∀ y ∈ E i, S.delay y ≤ δ) {s : ℕ} (hs : 0 < s) {F : Finset (Finset S.Out)}
    (hF : F.Nonempty) (dis : (F : Set (Finset S.Out)).PairwiseDisjoint id)
    (mem : ∀ A ∈ F, A.card = s ∧ ∃ i, A ⊆ E i) :
    s * (F.card : ℝ) ^ β
      ≤ 2 / w * (2 ^ (β * (X S + (1 + b))) / sureCount b ρ (2 * v / w) δ ^ β) := by
  have s0 : (0 : ℝ) < s := Nat.cast_pos.2 hs
  have ex : ∀ y, ∃ o : Option F, ∀ A : F, o = some A ↔ y ∈ A.1 := fun y => by
    by_cases hy : ∃ A : F, y ∈ A.1
    · obtain ⟨A, hA⟩ := hy
      refine ⟨some A, fun B => ⟨fun e => Option.some.inj e ▸ hA, fun hB => ?_⟩⟩
      by_contra hne
      exact Finset.disjoint_left.1 (dis A.2 B.2 fun e => hne (congrArg some (Subtype.ext e))) hA hB
    · exact ⟨none, fun B => ⟨fun e => (Option.some_ne_none _ e.symm).elim,
        fun hB => (hy ⟨B, hB⟩).elim⟩⟩
  choose d hd using ex
  choose c hc using fun A : F => (mem A.1 A.2).2
  have card : ∀ A : F, (A.1.card : ℝ) = s := fun A => by rw [(mem A.1 A.2).1]
  have low : ∀ A : F, s * w ≤ ∑ y ∈ A.1, S.menu.law (c A) y := fun A => by
    have := Finset.card_nsmul_le_sum A.1 (S.menu.law (c A)) w fun y hy => hw _ y (hc A hy)
    rwa [nsmul_eq_mul, card] at this
  have : Nonempty F := hF.to_subtype
  have k1 : s * w ≤ 1 := by
    obtain ⟨A⟩ := this
    refine (low A).trans ((Finset.sum_le_univ_sum_of_nonneg (hS.menu (c A)).1).trans_eq ?_)
    exact (hS.menu (c A)).2
  have k0 : 0 < s * w / 2 := half_pos (mul_pos s0 w0)
  obtain ⟨A₀⟩ := this
  have : Nonempty F := ⟨A₀⟩
  have v0 : 0 < v := by
    obtain ⟨y, hy⟩ : A₀.1.Nonempty := Finset.card_pos.1 ((mem A₀.1 A₀.2).1 ▸ hs)
    exact (hS.vol y).trans_le (hv _ y (hc A₀ hy))
  have l := h.mean_words hm h0 hS (c := c) (d := d) k0 (by linarith)
    (fun A => by
      simp only [hd, Finset.sum_ite_mem, Finset.univ_inter]
      linarith [low A]) (v := 2 * v / w) δ0
    (fun A => by
      simp only [hd, Finset.sum_ite_mem, Finset.univ_inter]
      have := Finset.sum_le_card_nsmul A.1 S.vol v fun y hy => hv _ y (hc A hy)
      rw [nsmul_eq_mul, card] at this
      refine this.trans (le_of_eq ?_)
      field_simp)
    fun A y hy => hδ _ y (hc A ((hd y A).1 hy))
  have u0 : 0 < sureCount b ρ (2 * v / w) δ := sureCount_pos (by positivity) _
  rw [Fintype.card_coe, Real.mul_rpow (Nat.cast_nonneg _) u0.le, ← mul_assoc,
    ← le_div_iff₀ (Real.rpow_pos_of_pos u0 _)] at l
  calc s * (F.card : ℝ) ^ β = 2 / w * (s * w / 2 * (F.card : ℝ) ^ β) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left l (by positivity)

end GoalFree

end SafeAgents
