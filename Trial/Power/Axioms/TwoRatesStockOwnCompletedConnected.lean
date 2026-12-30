import Trial.Power.Axioms.TwoRatesStockOwnFilledGraph
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Connectedness of the completed graph of a monotone function

For a nondecreasing function `L : ℝ → ℝ`, the completed graph obtained by
filling each vertical jump section between the one-sided limits is connected.
The proof uses the vertical-section argument: under an open partition of the
completed graph, every vertical section lies wholly in one piece, and the sets
of abscissae attributed to the two pieces are both open in `ℝ`, contradicting
connectedness of `ℝ`.

We also specialise to the least own-reference fixed point `stockOwnLeast` on
the nonnegative strength domain `Ici 0`.
-/

namespace SafeAgents.StockChain.OwnFixedPoint.ConnectedCompletedGraph

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.M9FilledGraph
open Filter Set
open scoped Topology

section General

variable {L : ℝ → ℝ}

@[simp] theorem leftLimitOn_univ (L : ℝ → ℝ) (x : ℝ) :
    leftLimitOn L univ x = sSup (L '' Iio x) := by
  simp [leftLimitOn]

@[simp] theorem rightLimitOn_univ (L : ℝ → ℝ) (x : ℝ) :
    rightLimitOn L univ x = sInf (L '' Ioi x) := by
  simp [rightLimitOn]

theorem leftLimitOn_univ_le (hL : Monotone L) (x : ℝ) :
    leftLimitOn L univ x ≤ L x := by
  rw [leftLimitOn_univ]
  refine csSup_le ((nonempty_Iio (a := x)).image L) ?_
  rintro z ⟨t, ht, rfl⟩
  exact hL ht.le

theorem le_rightLimitOn_univ (hL : Monotone L) (x : ℝ) :
    L x ≤ rightLimitOn L univ x := by
  rw [rightLimitOn_univ]
  refine le_csInf ((nonempty_Ioi (a := x)).image L) ?_
  rintro z ⟨t, ht, rfl⟩
  exact hL ht.le

/-- The right-limit function converges to the left limit from below. -/
theorem tendsto_rightLimitOn_univ_nhdsLT (hL : Monotone L) (x : ℝ) :
    Tendsto (fun t => rightLimitOn L univ t) (𝓝[<] x)
      (𝓝 (leftLimitOn L univ x)) := by
  rw [leftLimitOn_univ, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨v, hv, has⟩ :=
      exists_lt_of_lt_csSup ((nonempty_Iio (a := x)).image L) ha
    obtain ⟨s, hsx, rfl⟩ := hv
    filter_upwards [Ioo_mem_nhdsLT hsx] with t ht
    rw [rightLimitOn_univ]
    have hlow : L s ≤ sInf (L '' Ioi t) := by
      refine le_csInf ((nonempty_Ioi (a := t)).image L) ?_
      rintro z ⟨u, htu, rfl⟩
      exact hL (le_trans ht.1.le htu.le)
    exact lt_of_lt_of_le has hlow
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [rightLimitOn_univ]
    have hbdd : BddBelow (L '' Ioi t) := hL.map_bddBelow bddBelow_Ioi
    have htx : t < x := ht
    obtain ⟨u, htu, hux⟩ := exists_between htx
    have hLu_le : L u ≤ sSup (L '' Iio x) :=
      le_csSup (hL.map_bddAbove bddAbove_Iio) (mem_image_of_mem L hux)
    have hLu_lt : L u < b := lt_of_le_of_lt hLu_le hb
    have hinf_le : sInf (L '' Ioi t) ≤ L u :=
      csInf_le hbdd (mem_image_of_mem L htu)
    exact lt_of_le_of_lt hinf_le hLu_lt

/-- The left-limit function converges to the right limit from above. -/
theorem tendsto_leftLimitOn_univ_nhdsGT (hL : Monotone L) (x : ℝ) :
    Tendsto (fun t => leftLimitOn L univ t) (𝓝[>] x)
      (𝓝 (rightLimitOn L univ x)) := by
  rw [rightLimitOn_univ, tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [leftLimitOn_univ]
    have ha_lt_all : ∀ z ∈ L '' Ioi x, a < z := by
      intro z hz
      exact lt_of_lt_of_le ha (csInf_le (hL.map_bddBelow bddBelow_Ioi) hz)
    have hxt : x < t := ht
    obtain ⟨u, hxu, hut⟩ := exists_between hxt
    have hLu : a < L u := ha_lt_all (L u) (mem_image_of_mem L hxu)
    have hsup_ge : L u ≤ sSup (L '' Iio t) :=
      le_csSup (hL.map_bddAbove bddAbove_Iio) (mem_image_of_mem L hut)
    exact lt_of_lt_of_le hLu hsup_ge
  · intro b hb
    obtain ⟨v, hv, hvb⟩ :=
      exists_lt_of_csInf_lt ((nonempty_Ioi (a := x)).image L) hb
    obtain ⟨u, hux, rfl⟩ := hv
    filter_upwards [Ioo_mem_nhdsGT hux] with t ht
    rw [leftLimitOn_univ]
    refine lt_of_le_of_lt (csSup_le ((nonempty_Iio (a := t)).image L) ?_) hvb
    rintro z ⟨s, hst, rfl⟩
    exact hL (hst.trans ht.2).le

/-- **Connectedness of the completed graph of a monotone function on `ℝ`.** -/
theorem isPreconnected_completedGraphOn_univ (hL : Monotone L) :
    IsPreconnected (completedGraphOn L univ) := by
  classical
  let l : ℝ → ℝ := fun x => leftLimitOn L univ x
  let r : ℝ → ℝ := fun x => rightLimitOn L univ x
  let J : ℝ → Set ℝ := fun x => Icc (l x) (r x)
  let C : Set (ℝ × ℝ) := completedGraphOn L univ
  have hl_le_L : ∀ x, l x ≤ L x := fun x => leftLimitOn_univ_le hL x
  have hL_le_r : ∀ x, L x ≤ r x := fun x => le_rightLimitOn_univ hL x
  have hl_le_r : ∀ x, l x ≤ r x := fun x => le_trans (hl_le_L x) (hL_le_r x)
  have hJ_ne : ∀ x, (J x).Nonempty := fun x => ⟨l x, left_mem_Icc.mpr (hl_le_r x)⟩
  have hsec_sub : ∀ x, ({x} ×ˢ J x) ⊆ C := by
    intro x p hp
    rcases hp with ⟨hpx, hpJ⟩
    have hpx' : p.1 = x := by simpa using hpx
    have hmid : l p.1 ≤ p.2 ∧ p.2 ≤ r p.1 := by
      rw [hpx']
      exact hpJ
    exact ⟨trivial, hmid.1, hmid.2⟩
  have hsec_pre : ∀ x, IsPreconnected ({x} ×ˢ J x) := by
    intro x
    exact isPreconnected_singleton.prod isPreconnected_Icc
  intro U V hUo hVo hsub hUne hVne
  by_contra hno
  let A : Set ℝ := {x | ({x} ×ˢ J x) ⊆ U}
  let B : Set ℝ := {x | ({x} ×ˢ J x) ⊆ V}
  have hsect : ∀ x, ({x} ×ˢ J x) ⊆ U ∨ ({x} ×ˢ J x) ⊆ V := by
    intro x
    by_contra h
    rw [not_or] at h
    rcases h with ⟨hnotU, hnotV⟩
    rw [Set.not_subset] at hnotU hnotV
    obtain ⟨p, hpS, hpU⟩ := hnotU
    obtain ⟨q, hqS, hqV⟩ := hnotV
    have hpV : p ∈ V := by
      have hpC := hsec_sub x hpS
      exact (hsub hpC).resolve_left hpU
    have hqU : q ∈ U := by
      have hqC := hsec_sub x hqS
      exact (hsub hqC).resolve_right hqV
    have hpre := hsec_pre x U V hUo hVo
      (fun z hz => hsub (hsec_sub x hz)) ⟨q, hqS, hqU⟩ ⟨p, hpS, hpV⟩
    rcases hpre with ⟨z, hzS, hzUV⟩
    exact hno ⟨z, hsec_sub x hzS, hzUV⟩
  have hU_to_A : ∀ t y, (t, y) ∈ ({t} ×ˢ J t) → (t, y) ∈ U → t ∈ A := by
    intro t y hyS hyU
    rcases hsect t with hsubU | hsubV
    · exact hsubU
    · exfalso
      have hyC := hsec_sub t hyS
      exact hno ⟨(t, y), hyC, ⟨hyU, hsubV hyS⟩⟩
  have hV_to_B : ∀ t y, (t, y) ∈ ({t} ×ˢ J t) → (t, y) ∈ V → t ∈ B := by
    intro t y hyS hyV
    rcases hsect t with hsubU | hsubV
    · exfalso
      have hyC := hsec_sub t hyS
      exact hno ⟨(t, y), hyC, ⟨hsubU hyS, hyV⟩⟩
    · exact hsubV
  have hAne : A.Nonempty := by
    obtain ⟨p, hpC, hpU⟩ := hUne
    have hmid : l p.1 ≤ p.2 ∧ p.2 ≤ r p.1 := by
      rcases hpC with ⟨_, hle, hge⟩
      exact ⟨hle, hge⟩
    have hpS : p ∈ ({p.1} ×ˢ J p.1) := ⟨rfl, hmid⟩
    exact ⟨p.1, hU_to_A p.1 p.2 hpS hpU⟩
  have hBne : B.Nonempty := by
    obtain ⟨p, hpC, hpV⟩ := hVne
    have hmid : l p.1 ≤ p.2 ∧ p.2 ≤ r p.1 := by
      rcases hpC with ⟨_, hle, hge⟩
      exact ⟨hle, hge⟩
    have hpS : p ∈ ({p.1} ×ˢ J p.1) := ⟨rfl, hmid⟩
    exact ⟨p.1, hV_to_B p.1 p.2 hpS hpV⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    obtain ⟨y, hyJ⟩ := hJ_ne x
    have hyS : (x, y) ∈ ({x} ×ˢ J x) := ⟨rfl, hyJ⟩
    exact hno ⟨(x, y), hsec_sub x hyS, ⟨hxA hyS, hxB hyS⟩⟩
  have hcover : (Set.univ : Set ℝ) ⊆ A ∪ B := by
    intro x _
    rcases hsect x with hU | hV
    · exact Or.inl hU
    · exact Or.inr hV
  have hconv_left : ∀ x : ℝ,
      Tendsto (fun t : ℝ => (t, r t)) (𝓝[<] x) (𝓝 (x, l x)) := by
    intro x
    have h1 : Tendsto (fun t : ℝ => t) (𝓝[<] x) (𝓝 x) :=
      (Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[<] x ≤ 𝓝 x))
    have h2 : Tendsto r (𝓝[<] x) (𝓝 (l x)) :=
      tendsto_rightLimitOn_univ_nhdsLT hL x
    exact h1.prodMk_nhds h2
  have hconv_right : ∀ x : ℝ,
      Tendsto (fun t : ℝ => (t, l t)) (𝓝[>] x) (𝓝 (x, r x)) := by
    intro x
    have h1 : Tendsto (fun t : ℝ => t) (𝓝[>] x) (𝓝 x) :=
      (Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] x ≤ 𝓝 x))
    have h2 : Tendsto l (𝓝[>] x) (𝓝 (r x)) :=
      tendsto_leftLimitOn_univ_nhdsGT hL x
    exact h1.prodMk_nhds h2
  have hAopen : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hptlS : (x, l x) ∈ ({x} ×ˢ J x) := ⟨rfl, left_mem_Icc.mpr (hl_le_r x)⟩
    have hptrS : (x, r x) ∈ ({x} ×ˢ J x) := ⟨rfl, right_mem_Icc.mpr (hl_le_r x)⟩
    have hptlU : (x, l x) ∈ U := hx hptlS
    have hptrU : (x, r x) ∈ U := hx hptrS
    have hev_left : ∀ᶠ t in 𝓝[<] x, t ∈ A := by
      have hUev : ∀ᶠ t in 𝓝[<] x, (t, r t) ∈ U :=
        (hconv_left x).eventually (hUo.mem_nhds hptlU)
      filter_upwards [hUev] with t ht
      have htS : (t, r t) ∈ ({t} ×ˢ J t) := ⟨rfl, right_mem_Icc.mpr (hl_le_r t)⟩
      exact hU_to_A t (r t) htS ht
    have hev_right : ∀ᶠ t in 𝓝[>] x, t ∈ A := by
      have hUev : ∀ᶠ t in 𝓝[>] x, (t, l t) ∈ U :=
        (hconv_right x).eventually (hUo.mem_nhds hptrU)
      filter_upwards [hUev] with t ht
      have htS : (t, l t) ∈ ({t} ×ˢ J t) := ⟨rfl, left_mem_Icc.mpr (hl_le_r t)⟩
      exact hU_to_A t (l t) htS ht
    unfold Filter.Eventually at hev_left hev_right
    rw [mem_nhdsLT_iff_exists_Ioo_subset] at hev_left
    rw [mem_nhdsGT_iff_exists_Ioo_subset] at hev_right
    obtain ⟨a, hax, hsubleft⟩ := hev_left
    obtain ⟨b, hxb, hsubright⟩ := hev_right
    refine Filter.mem_of_superset (Ioo_mem_nhds hax hxb) ?_
    intro t ht
    rcases lt_trichotomy t x with hlt | rfl | hgt
    · exact hsubleft ⟨ht.1, hlt⟩
    · exact hx
    · exact hsubright ⟨hgt, ht.2⟩
  have hBopen : IsOpen B := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hptlS : (x, l x) ∈ ({x} ×ˢ J x) := ⟨rfl, left_mem_Icc.mpr (hl_le_r x)⟩
    have hptrS : (x, r x) ∈ ({x} ×ˢ J x) := ⟨rfl, right_mem_Icc.mpr (hl_le_r x)⟩
    have hptlV : (x, l x) ∈ V := hx hptlS
    have hptrV : (x, r x) ∈ V := hx hptrS
    have hev_left : ∀ᶠ t in 𝓝[<] x, t ∈ B := by
      have hVev : ∀ᶠ t in 𝓝[<] x, (t, r t) ∈ V :=
        (hconv_left x).eventually (hVo.mem_nhds hptlV)
      filter_upwards [hVev] with t ht
      have htS : (t, r t) ∈ ({t} ×ˢ J t) := ⟨rfl, right_mem_Icc.mpr (hl_le_r t)⟩
      exact hV_to_B t (r t) htS ht
    have hev_right : ∀ᶠ t in 𝓝[>] x, t ∈ B := by
      have hVev : ∀ᶠ t in 𝓝[>] x, (t, l t) ∈ V :=
        (hconv_right x).eventually (hVo.mem_nhds hptrV)
      filter_upwards [hVev] with t ht
      have htS : (t, l t) ∈ ({t} ×ˢ J t) := ⟨rfl, left_mem_Icc.mpr (hl_le_r t)⟩
      exact hV_to_B t (l t) htS ht
    unfold Filter.Eventually at hev_left hev_right
    rw [mem_nhdsLT_iff_exists_Ioo_subset] at hev_left
    rw [mem_nhdsGT_iff_exists_Ioo_subset] at hev_right
    obtain ⟨a, hax, hsubleft⟩ := hev_left
    obtain ⟨b, hxb, hsubright⟩ := hev_right
    refine Filter.mem_of_superset (Ioo_mem_nhds hax hxb) ?_
    intro t ht
    rcases lt_trichotomy t x with hlt | rfl | hgt
    · exact hsubleft ⟨ht.1, hlt⟩
    · exact hx
    · exact hsubright ⟨hgt, ht.2⟩
  have hpre_univ : IsPreconnected (Set.univ : Set ℝ) := isPreconnected_univ
  rcases hpre_univ.subset_or_subset hAopen hBopen hdisj hcover with hunivA | hunivB
  · obtain ⟨x, hxB⟩ := hBne
    have hxA : x ∈ A := hunivA (mem_univ x)
    exact (Set.disjoint_left.mp hdisj hxA) hxB
  · obtain ⟨x, hxA⟩ := hAne
    have hxB : x ∈ B := hunivB (mem_univ x)
    exact (Set.disjoint_left.mp hdisj hxA) hxB

/-- The completed graph of a monotone function on `ℝ` is connected. -/
theorem isConnected_completedGraphOn_univ (hL : Monotone L) :
    IsConnected (completedGraphOn L univ) := by
  refine ⟨?_, isPreconnected_completedGraphOn_univ hL⟩
  refine ⟨(0, L 0), trivial, ?_, ?_⟩
  · exact leftLimitOn_univ_le hL 0
  · exact le_rightLimitOn_univ hL 0

end General

end SafeAgents.StockChain.OwnFixedPoint.ConnectedCompletedGraph

namespace SafeAgents.StockChain.OwnFixedPoint.ConnectedCompletedGraph

open SafeAgents SafeAgents.Constrained SafeAgents.TwoRates SafeAgents.ProposalEval
open SafeAgents.StockChain.OwnFixedPoint
open SafeAgents.StockChain.OwnFixedPoint.Order
open SafeAgents.StockChain.OwnFixedPoint.M9FilledGraph
open Filter Set
open scoped Topology

section NonnegativeDomain

variable {L : ℝ → ℝ}

/-- Left limit relative to `Ici 0` at a positive point is at most the function value. -/
theorem leftLimitOn_Ici_le_self (hL : MonotoneOn L (Ici 0)) {x : ℝ} (hx : 0 < x) :
    leftLimitOn L (Ici 0) x ≤ L x := by
  rw [leftLimitOn]
  have hne : (L '' (Ici (0 : ℝ) ∩ Iio x)).Nonempty := by
    refine ⟨L (x / 2), mem_image_of_mem L ?_⟩
    exact ⟨Set.mem_Ici.mpr (by linarith), Set.mem_Iio.mpr (by linarith)⟩
  refine csSup_le hne ?_
  rintro z ⟨t, ht, rfl⟩
  exact hL ht.1 (Set.mem_Ici.mpr hx.le) ht.2.le

/-- The function value at a positive point is at most the right limit relative to `Ici 0`. -/
theorem self_le_rightLimitOn_Ici (hL : MonotoneOn L (Ici 0)) {x : ℝ} (hx : 0 < x) :
    L x ≤ rightLimitOn L (Ici 0) x := by
  rw [rightLimitOn]
  have hne : (L '' (Ici (0 : ℝ) ∩ Ioi x)).Nonempty := by
    refine ⟨L (x + 1), mem_image_of_mem L ?_⟩
    exact ⟨Set.mem_Ici.mpr (by linarith), Set.mem_Ioi.mpr (by linarith)⟩
  refine le_csInf hne ?_
  rintro z ⟨t, ht, rfl⟩
  exact hL (Set.mem_Ici.mpr hx.le) ht.1 ht.2.le

/-- Left limit at `0` relative to `Ici 0` is the default `sSup ∅ = 0`. -/
theorem leftLimitOn_Ici_zero (L : ℝ → ℝ) :
    leftLimitOn L (Ici 0) 0 = 0 := by
  rw [leftLimitOn]
  have hI : Ici (0 : ℝ) ∩ Iio 0 = ∅ := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Iio, mem_empty_iff_false, iff_false, not_and]
    intro ht
    linarith
  rw [hI, image_empty, Real.sSup_empty]

/-- Right limit at `0` relative to `Ici 0` is the infimum over strictly positive points. -/
theorem rightLimitOn_Ici_zero (L : ℝ → ℝ) :
    rightLimitOn L (Ici 0) 0 = sInf (L '' Ioi 0) := by
  rw [rightLimitOn]
  have hI : Ici (0 : ℝ) ∩ Ioi 0 = Ioi 0 := by
    ext t
    constructor
    · intro ht
      exact ht.2
    · intro ht
      exact ⟨Set.mem_Ici.mpr ht.le, ht⟩
  rw [hI]

/-- Composing with `exp` turns a function monotone on `Ici 0` into a monotone
function on all of `ℝ`. -/
theorem monotone_exp_comp_of_monotoneOn_Ici (hL : MonotoneOn L (Ici 0)) :
    Monotone (fun u : ℝ => L (Real.exp u)) := by
  intro a b hab
  exact hL (Real.exp_pos a).le (Real.exp_pos b).le (Real.exp_le_exp.mpr hab)

/-- On `x > 0`, the left limit relative to `Ici 0` agrees with the left limit
of the `exp`-reparametrised function at `log x`. -/
theorem leftLimitOn_Ici_eq_exp (hL : MonotoneOn L (Ici 0)) {x : ℝ} (hx : 0 < x) :
    leftLimitOn (fun u : ℝ => L (Real.exp u)) univ (Real.log x) =
      leftLimitOn L (Ici 0) x := by
  have himg : (fun u : ℝ => L (Real.exp u)) '' Iio (Real.log x) =
      L '' Ioo (0 : ℝ) x := by
    change (L ∘ Real.exp) '' Iio (Real.log x) = L '' Ioo (0 : ℝ) x
    rw [Set.image_comp]
    simp [Real.image_exp_Iio, Real.exp_log hx]
  rw [leftLimitOn_univ, leftLimitOn, himg]
  have hI : Ici (0 : ℝ) ∩ Iio x = Ico 0 x := by
    ext t
    simp
  rw [hI, ← Set.insert_left_Ioo hx, Set.image_insert_eq]
  have hI' : (L '' Ioo (0 : ℝ) x).Nonempty := by
    refine ⟨L (x / 2), mem_image_of_mem L ?_⟩
    exact ⟨by linarith, by linarith⟩
  have hbdd : BddAbove (L '' Ioo (0 : ℝ) x) := by
    refine ⟨L x, ?_⟩
    rintro z ⟨t, ht, rfl⟩
    exact hL (Set.mem_Ici.mpr ht.1.le) (Set.mem_Ici.mpr hx.le) ht.2.le
  have hL0le : L 0 ≤ sSup (L '' Ioo (0 : ℝ) x) := by
    obtain ⟨z, hz⟩ := hI'
    have h0z : L 0 ≤ z := by
      rcases hz with ⟨t, ht, rfl⟩
      exact hL (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.1.le) ht.1.le
    exact le_trans h0z (le_csSup hbdd hz)
  rw [csSup_insert hbdd hI', max_eq_right hL0le]

/-- On `x > 0`, the right limit relative to `Ici 0` agrees with the right limit
of the `exp`-reparametrised function at `log x`. -/
theorem rightLimitOn_Ici_eq_exp (_hL : MonotoneOn L (Ici 0)) {x : ℝ} (hx : 0 < x) :
    rightLimitOn (fun u : ℝ => L (Real.exp u)) univ (Real.log x) =
      rightLimitOn L (Ici 0) x := by
  have himg : (fun u : ℝ => L (Real.exp u)) '' Ioi (Real.log x) =
      L '' Ioi x := by
    change (L ∘ Real.exp) '' Ioi (Real.log x) = L '' Ioi x
    rw [Set.image_comp]
    simp [Real.image_exp_Ioi, Real.exp_log hx]
  have hI : Ici (0 : ℝ) ∩ Ioi x = Ioi x := by
    ext t
    constructor
    · intro ht
      exact ht.2
    · intro ht
      exact ⟨Set.mem_Ici.mpr (le_trans hx.le ht.le), ht⟩
  simp only [rightLimitOn, univ_inter, himg, hI]

/-- On `x > 0`, the completed graph relative to `Ici 0` agrees with the image
of the completed graph of the `exp`-reparametrised function under
`(u,y) ↦ (exp u, y)`. -/
theorem completedGraphOn_Ici_pos_eq_image_exp (hL : MonotoneOn L (Ici 0)) :
    completedGraphOn L (Ici 0) ∩ {p : ℝ × ℝ | 0 < p.1} =
      (fun p : ℝ × ℝ => (Real.exp p.1, p.2)) ''
        completedGraphOn (fun u : ℝ => L (Real.exp u)) univ := by
  let F : ℝ → ℝ := fun u => L (Real.exp u)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p => (Real.exp p.1, p.2)
  ext p
  constructor
  · rintro ⟨hpC, hpPos⟩
    have hmid : leftLimitOn L (Ici 0) p.1 ≤ p.2 ∧
        p.2 ≤ rightLimitOn L (Ici 0) p.1 := by
      rcases hpC with ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
    refine ⟨(Real.log p.1, p.2), ?_, ?_⟩
    · have hl := leftLimitOn_Ici_eq_exp (L := L) hL hpPos
      have hr := rightLimitOn_Ici_eq_exp (L := L) hL hpPos
      refine ⟨trivial, ?_, ?_⟩
      · rw [hl]
        exact hmid.1
      · rw [hr]
        exact hmid.2
    · ext
      · simp [Real.exp_log hpPos]
      · rfl
  · rintro ⟨q, hq, rfl⟩
    have hmid : leftLimitOn F univ q.1 ≤ q.2 ∧
        q.2 ≤ rightLimitOn F univ q.1 := by
      rcases hq with ⟨_, h1, h2⟩
      exact ⟨h1, h2⟩
    have hxpos : 0 < Real.exp q.1 := Real.exp_pos q.1
    have hl : leftLimitOn F univ q.1 = leftLimitOn L (Ici 0) (Real.exp q.1) := by
      have h := leftLimitOn_Ici_eq_exp (L := L) hL (x := Real.exp q.1) hxpos
      simpa [F, Real.log_exp] using h
    have hr : rightLimitOn F univ q.1 = rightLimitOn L (Ici 0) (Real.exp q.1) := by
      have h := rightLimitOn_Ici_eq_exp (L := L) hL (x := Real.exp q.1) hxpos
      simpa [F, Real.log_exp] using h
    rw [hl] at hmid
    rw [hr] at hmid
    exact ⟨⟨hxpos.le, hmid.1, hmid.2⟩, hxpos⟩

/-- As `t → 0⁺`, a function monotone on `Ici 0` tends to its right limit at `0`
relative to `Ici 0`. -/
theorem tendsto_of_monotoneOn_Ici_at_zero_right (hL : MonotoneOn L (Ici 0)) :
    Tendsto L (𝓝[>] 0) (𝓝 (rightLimitOn L (Ici 0) 0)) := by
  rw [rightLimitOn_Ici_zero, tendsto_order]
  constructor
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hbdd : BddBelow (L '' Ioi (0 : ℝ)) := by
      refine ⟨L 0, ?_⟩
      rintro z ⟨s, hs, rfl⟩
      exact hL (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs.le) hs.le
    have hmem : L t ∈ L '' Ioi (0 : ℝ) := mem_image_of_mem L htpos
    exact lt_of_lt_of_le ha (csInf_le hbdd hmem)
  · intro b hb
    obtain ⟨v, hv, hvb⟩ :=
      exists_lt_of_csInf_lt ((nonempty_Ioi (a := (0 : ℝ))).image L) hb
    obtain ⟨u, hu, rfl⟩ := hv
    have hupos : 0 < u := hu
    filter_upwards [Ioo_mem_nhdsGT hupos] with t ht
    have htu : t ≤ u := ht.2.le
    have hle : L t ≤ L u :=
      hL ht.1.le hupos.le htu
    exact lt_of_le_of_lt hle hvb

/-- **Connectedness of the completed graph on `Ici 0`.**  For a function
monotone on `Ici 0` whose value at `0` is nonnegative, the completed graph
relative to `Ici 0` is connected. -/
theorem isConnected_completedGraphOn_Ici_of_monotoneOn
    (hL : MonotoneOn L (Ici 0)) (hL0 : 0 ≤ L 0) :
    IsConnected (completedGraphOn L (Ici 0)) := by
  classical
  let F : ℝ → ℝ := fun u => L (Real.exp u)
  let C : Set (ℝ × ℝ) := completedGraphOn L (Ici 0)
  let Cpos : Set (ℝ × ℝ) := C ∩ {p | 0 < p.1}
  let r0 : ℝ := rightLimitOn L (Ici 0) 0
  let S0 : Set (ℝ × ℝ) := {p | p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ r0}
  have hFmono : Monotone F := monotone_exp_comp_of_monotoneOn_Ici hL
  have hCpos_eq : Cpos = (fun p : ℝ × ℝ => (Real.exp p.1, p.2)) ''
      completedGraphOn F univ := by
    exact completedGraphOn_Ici_pos_eq_image_exp (L := L) hL
  have hCpos_pre : IsPreconnected Cpos := by
    rw [hCpos_eq]
    have hcont : Continuous (fun p : ℝ × ℝ => (Real.exp p.1, p.2)) :=
      (Real.continuous_exp.comp continuous_fst).prodMk continuous_snd
    exact (isPreconnected_completedGraphOn_univ hFmono).image _
      hcont.continuousOn
  have hL0_le_r0 : L 0 ≤ r0 := by
    rw [show r0 = sInf (L '' Ioi 0) from rightLimitOn_Ici_zero L]
    refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image L) ?_
    rintro z ⟨t, ht, rfl⟩
    exact hL (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht.le
  have hzero_le_r0 : 0 ≤ r0 := le_trans hL0 hL0_le_r0
  have hS0_pre : IsPreconnected S0 := by
    have himg : (fun y : ℝ => ((0 : ℝ), y)) '' Icc (0 : ℝ) r0 = S0 := by
      ext p
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨rfl, hy.1, hy.2⟩
      · rintro ⟨hp1, hp0, hpr⟩
        refine ⟨p.2, ⟨hp0, hpr⟩, ?_⟩
        exact Prod.ext hp1.symm rfl
    rw [← himg]
    have hcont : Continuous (fun y : ℝ => ((0 : ℝ), y)) :=
      continuous_const.prodMk continuous_id
    exact isPreconnected_Icc.image _ hcont.continuousOn
  have hpoint_mem_closure : ((0 : ℝ), r0) ∈ closure Cpos := by
    have hlim : Tendsto (fun x : ℝ => (x, L x)) (𝓝[>] 0) (𝓝 ((0 : ℝ), r0)) := by
      have h1 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 (0 : ℝ)) :=
        Filter.tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
      have h2 : Tendsto L (𝓝[>] 0) (𝓝 r0) :=
        tendsto_of_monotoneOn_Ici_at_zero_right hL
      exact h1.prodMk_nhds h2
    have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ), (x, L x) ∈ Cpos := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hxpos : 0 < x := hx
      have hleft := leftLimitOn_Ici_le_self hL hxpos
      have hright := self_le_rightLimitOn_Ici hL hxpos
      exact ⟨⟨hxpos.le, hleft, hright⟩, hxpos⟩
    exact mem_closure_of_tendsto hlim hev
  have hpoint_S0 : ((0 : ℝ), r0) ∈ S0 := ⟨rfl, hzero_le_r0, le_rfl⟩
  have hCeq : C = Cpos ∪ S0 := by
    ext p
    constructor
    · intro hpC
      rcases hpC with ⟨hpI, hle, hright⟩
      have hp0 : 0 ≤ p.1 := hpI
      rcases eq_or_lt_of_le hp0 with hpzero | hppos
      · have hleft0 : leftLimitOn L (Ici 0) p.1 = 0 := by
          rw [← hpzero]
          exact leftLimitOn_Ici_zero L
        have hp2ge : 0 ≤ p.2 := by
          rw [hleft0] at hle
          exact hle
        have hp2r0 : p.2 ≤ r0 := by
          rw [← hpzero] at hright
          exact hright
        exact Or.inr ⟨hpzero.symm, hp2ge, hp2r0⟩
      · exact Or.inl ⟨⟨hpI, hle, hright⟩, hppos⟩
    · rintro (hp | hp)
      · exact hp.1
      · rcases hp with ⟨hp1, hp0, hpr⟩
        have hle : leftLimitOn L (Ici 0) p.1 ≤ p.2 := by
          rw [hp1]
          rw [leftLimitOn_Ici_zero L]
          exact hp0
        have hright : p.2 ≤ rightLimitOn L (Ici 0) p.1 := by
          rw [hp1]
          exact hpr
        exact ⟨by rw [hp1]; exact Set.mem_Ici.mpr le_rfl, hle, hright⟩
  let T : Set (ℝ × ℝ) := Cpos ∪ {((0 : ℝ), r0)}
  have hT_pre : IsPreconnected T :=
    hCpos_pre.subset_closure (by intro p hp; exact Or.inl hp) (by
      intro p hp
      rcases hp with hp | hp
      · exact subset_closure hp
      · rw [Set.mem_singleton_iff] at hp
        rw [hp]
        exact hpoint_mem_closure)
  have hUnion_pre : IsPreconnected (T ∪ S0) := by
    refine hT_pre.union' ?_ hS0_pre
    refine ⟨((0 : ℝ), r0), ?_, hpoint_S0⟩
    exact Or.inr (Set.mem_singleton _)
  have hC_eq_union : C = T ∪ S0 := by
    rw [hCeq]
    ext p
    constructor
    · rintro (hp | hp)
      · exact Or.inl (Or.inl hp)
      · exact Or.inr hp
    · rintro ((hp | hp) | hp)
      · exact Or.inl hp
      · rw [Set.mem_singleton_iff] at hp
        rw [hp]
        exact Or.inr hpoint_S0
      · exact Or.inr hp
  have hpre : IsPreconnected C := by
    rw [hC_eq_union]
    exact hUnion_pre
  refine ⟨?_, hpre⟩
  refine ⟨((0 : ℝ), 0), ?_⟩
  have hleft0 := leftLimitOn_Ici_zero L
  exact ⟨Set.mem_Ici.mpr le_rfl,
    by rw [hleft0], hzero_le_r0⟩

end NonnegativeDomain

end SafeAgents.StockChain.OwnFixedPoint.ConnectedCompletedGraph
