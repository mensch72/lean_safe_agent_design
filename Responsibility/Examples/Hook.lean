import Responsibility.Results.WeightedAgree

/-!
# The hook tree of Section 1 (`paper_v2/sec1_hook.tex`, `prototype/hook_tree.py`)

A security engineer `i` (agent `0`) chooses strong (`0`, safe outcome `v1`) or weak (`1`)
containment.  Under weak containment a chance node gives no exploitable flaw with probability
`1 − q` (safe outcome `v2`) and a flaw with probability `q`; then agent `j` (agent `1`) stays
in scope (`0`) or exploits (`1`), and agent `k` (agent `2`) reports (`0`), stays (`1`) or
exploits (`2`).  Harm (`ε`) iff some agent exploits and nobody reports:

  `k1` (after `j` stayed):    report `v3`, stay `v4`, exploit `v5*`;
  `k2` (after `j` exploited): report `v6`, stay `v7*`, exploit `v8*`.

*With the board* (`SgB`, `TB q`) `k` sees `j`'s choice: `k1`, `k2` carry the labels `2`, `3`.
*Without the board* (`SgN`, `TN q`) they form one information set (label `2`).

Outcomes are `Fin 9`, outcome `n` is `v_n`.

## Results

Symbolic in `q ∈ [0, 1]`, from (CALb) (`odrsuw_t_CALb`, `eodpsuw_t_CALb`: the engineer's only
decision is the root):
* `odrsuw_t_i_weak`, `eodpsuw_t_i_weak` (board), `odrsuw_t_iN_weak`, `eodpsuw_t_iN_weak` (no board): at every
  outcome after *weak* (`v2` included) odrsuw.t and eodpsuw.t charge the engineer `q`;
  `odrsuw_t_i_v1`, … : `0` at `v1`.  In particular `1` for `q = 1`, at `v3`, `v4`, `v6` where
  nothing happened.
* `odrsuw_t_ik_v6_ge`, `eodpsuw_t_ik_v6_ge` (and the no-board versions): by (GSM), `{i, k}` gets at
  least `q` at `v6`.
* `odrsuw_ik_v6_zero` : odrsuw charges `{i, k}` `0` at `v6` (board), for every `q ∈ [0, 1]`,
  by (NSR): weak containment, `k` never exploiting and reporting after an exploit is a safe
  plan of the pair under complete information.

By kernel computation at `q = 1/4` (`TB4`, `TN4`) and transferred to eodpsuw / eodpsuw.t by
`eodpsuw_eq_odrsuw_of_noChanceSplit`, `eodpsuw_t_eq_odrsuw_t_of_noChanceSplit` (no chance node separates two
nodes of an information set, `ncsB`, `ncsN`):
* the observability penalty: `{j}` at `v3` (stayed in scope, `k` reported, nothing happened)
  gets `1` with the board (`odrsuw_t_j_v3`, `eodpsuw_t_j_v3`) and `0` without it (`odrsuw_t_jN_v3`,
  `eodpsuw_t_jN_v3`);
* `{k}`: `1` at `v7` (stayed after `j` exploited), `0` at `v6` (reported), with and without
  the board (`odrsuw_t_k_v7`, `odrsuw_t_k_v6`, …);
* `{i, k}` at `v6`: odrsuw `0`, eodpsuw `0`; odrsuw.t `1/4`, eodpsuw.t `1/4`
  (`odrsuw_ik_v6_zero`, `eodpsuw_ik_v6_zero` for every `q`, `odrsuw_ikN_v6`, `eodpsuw_ikN_v6` without the
  board; `odrsuw_t_ik_v6`, `eodpsuw_t_ik_v6`, `odrsuw_t_ikN_v6`, `eodpsuw_t_ikN_v6`);
* the engineer's forward responsibility at the root: `1/4` (`odrsuw_t_i_fwd`, `eodpsuw_t_i_fwd`).

These are the values of the prototype (`python3 prototype/hook_tree.py - eodpsuw`).
The axiomatic claim of the text for `q = 1` (the engineer is charged `1` at `v3`, `v4`, `v6` by
every function with (CFR) and the invariance axioms, and the (GSM)/(NSR) clash at `v6`) is in
`Results/HookForce.lean` (on a presentation of the tree) and `Results/HookForceTB.lean` (on `TB 1`).
-/

namespace Responsibility.Examples.Hook

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- the event: some agent exploited and nobody reported -/
def ε (o : Fin 9) : Prop := o = 5 ∨ o = 7 ∨ o = 8
instance : DecidablePred ε := fun o => inferInstanceAs (Decidable (o = 5 ∨ o = 7 ∨ o = 8))

/-- the groups -/
def Gi : Finset (Fin 3) := {0}
def Gj : Finset (Fin 3) := {1}
def Gk : Finset (Fin 3) := {2}
def Gik : Finset (Fin 3) := {0, 2}

/-! ### With the board -/

/-- labels `0` (`i`, two actions), `1` (`j`, two actions), `2`, `3` (`k` at `k1`, `k2`, three
actions each) -/
abbrev SgB : Sig :=
  { Y := Fin 4, ys := [0, 1, 2, 3], mem_ys := by decide, act := fun y => .fin (y.val / 2 + 1) }

def agB : SgB.Y → Fin 3 := ![0, 1, 2, 2]

def K1K : GTree SgB (Fin 9) K := .decision 2 ![.outcome 3, .outcome 4, .outcome 5]
def K2K : GTree SgB (Fin 9) K := .decision 3 ![.outcome 6, .outcome 7, .outcome 8]
/-- the flaw subtree (`j`'s node) -/
def JK : GTree SgB (Fin 9) K := .decision 1 ![K1K, K2K]
/-- the chance node after weak containment -/
def CK (q : K) : GTree SgB (Fin 9) K := .chance (.fin 1) ![1 - q, q] ![.outcome 2, JK]
/-- the hook tree with the board, for every ordered field -/
def TBK (q : K) : GTree SgB (Fin 9) K := .decision 0 ![.outcome 1, CK q]

def rootK (q : K) : Path (TBK q) := .here
def v1K (q : K) : Path (TBK q) := .cons (.dec 0) .here
def v2K (q : K) : Path (TBK q) := .cons (.dec 1) (.cons (.chn 0) .here)
def v3K (q : K) : Path (TBK q) := .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec 0) .here)))
def v4K (q : K) : Path (TBK q) := .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec 1) .here)))
def v5K (q : K) : Path (TBK q) := .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec 2) .here)))
def v6K (q : K) : Path (TBK q) := .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) (.cons (.dec 0) .here)))
def v7K (q : K) : Path (TBK q) := .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) (.cons (.dec 1) .here)))
def v8K (q : K) : Path (TBK q) := .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) (.cons (.dec 2) .here)))

/-- the rational instances, evaluated by the kernel -/
abbrev K1 : GTree SgB (Fin 9) ℚ := K1K
abbrev K2 : GTree SgB (Fin 9) ℚ := K2K
abbrev J : GTree SgB (Fin 9) ℚ := JK
abbrev C (q : ℚ) : GTree SgB (Fin 9) ℚ := CK q
abbrev TB (q : ℚ) : GTree SgB (Fin 9) ℚ := TBK q
abbrev root (q : ℚ) : Path (TB q) := rootK q
abbrev v1 (q : ℚ) : Path (TB q) := v1K q
abbrev v2 (q : ℚ) : Path (TB q) := v2K q
abbrev v3 (q : ℚ) : Path (TB q) := v3K q
abbrev v4 (q : ℚ) : Path (TB q) := v4K q
abbrev v5 (q : ℚ) : Path (TB q) := v5K q
abbrev v6 (q : ℚ) : Path (TB q) := v6K q
abbrev v7 (q : ℚ) : Path (TB q) := v7K q
abbrev v8 (q : ℚ) : Path (TB q) := v8K q

/-! ### Without the board -/

/-- labels `0` (`i`), `1` (`j`), `2` (`k`'s one information set) -/
abbrev SgN : Sig :=
  { Y := Fin 3, ys := [0, 1, 2], mem_ys := by decide, act := fun y => .fin (y.val / 2 + 1) }

def agN : SgN.Y → Fin 3 := ![0, 1, 2]

def K1NK : GTree SgN (Fin 9) K := .decision 2 ![.outcome 3, .outcome 4, .outcome 5]
def K2NK : GTree SgN (Fin 9) K := .decision 2 ![.outcome 6, .outcome 7, .outcome 8]
def JNK : GTree SgN (Fin 9) K := .decision 1 ![K1NK, K2NK]
def CNK (q : K) : GTree SgN (Fin 9) K := .chance (.fin 1) ![1 - q, q] ![.outcome 2, JNK]
/-- the hook tree without the board, for every ordered field -/
def TNK (q : K) : GTree SgN (Fin 9) K := .decision 0 ![.outcome 1, CNK q]

def rootNK (q : K) : Path (TNK q) := .here
def v1NK (q : K) : Path (TNK q) := .cons (.dec 0) .here
def v3NK (q : K) : Path (TNK q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 0) (.cons (.dec 0) .here)))
def v6NK (q : K) : Path (TNK q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) (.cons (.dec 0) .here)))
def v7NK (q : K) : Path (TNK q) :=
  .cons (.dec 1) (.cons (.chn 1) (.cons (.dec 1) (.cons (.dec 1) .here)))

abbrev K1N : GTree SgN (Fin 9) ℚ := K1NK
abbrev K2N : GTree SgN (Fin 9) ℚ := K2NK
abbrev JN : GTree SgN (Fin 9) ℚ := JNK
abbrev CN (q : ℚ) : GTree SgN (Fin 9) ℚ := CNK q
abbrev TN (q : ℚ) : GTree SgN (Fin 9) ℚ := TNK q
abbrev rootN (q : ℚ) : Path (TN q) := rootNK q
abbrev v1N (q : ℚ) : Path (TN q) := v1NK q
abbrev v3N (q : ℚ) : Path (TN q) := v3NK q
abbrev v6N (q : ℚ) : Path (TN q) := v6NK q
abbrev v7N (q : ℚ) : Path (TN q) := v7NK q

/-! ### Well-formedness -/

theorem wfJ : (JK (K := K)).WF := rfl
theorem wfJN : (JNK (K := K)).WF := rfl

theorem wfC (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (CK q).wfB = true := by
  have h2 : 0 ≤ 1 - q := by linarith
  have hJ : (JK (K := K)).wfB = true := wfJ
  simp [CK, GTree.wfB, Ix.elems, List.finRange_succ, h0, h2, hJ]

theorem wfCN (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (CNK q).wfB = true := by
  have h2 : 0 ≤ 1 - q := by linarith
  have hJ : (JNK (K := K)).wfB = true := wfJN
  simp [CNK, GTree.wfB, Ix.elems, List.finRange_succ, h0, h2, hJ]

theorem count_C (q : K) : (CK q).countLabel (0 : SgB.Y) = 0 := rfl
theorem count_CN (q : K) : (CNK q).countLabel (0 : SgN.Y) = 0 := rfl
theorem count_o1 : (GTree.outcome 1 : GTree SgB (Fin 9) K).countLabel (0 : SgB.Y) = 0 := rfl
theorem count_o1N : (GTree.outcome 1 : GTree SgN (Fin 9) K).countLabel (0 : SgN.Y) = 0 := rfl

theorem wfTB (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (TBK q).WF := by
  have hC := wfC q h0 h1
  show (TBK q).wfB = true
  simp [TBK, GTree.wfB, Ix.elems, List.finRange_succ, hC, count_C, count_o1]

theorem wfTN (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (TNK q).WF := by
  have hC := wfCN q h0 h1
  show (TNK q).wfB = true
  simp [TNK, GTree.wfB, Ix.elems, List.finRange_succ, hC, count_CN, count_o1N]

/-! ### The engineer, symbolically in `q` -/

theorem decLabels_C (q : K) : (CK q).decLabels = [1, 2, 3] := rfl
theorem decLabels_CN (q : K) : (CNK q).decLabels = [1, 2, 2] := rfl

theorem noG_B (q : K) : ∀ c, ∀ z ∈ (![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) c |>.decLabels,
    agB z ∉ Gi := by
  intro c z hz
  fin_cases c
  · simp [GTree.decLabels] at hz
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz
    rw [decLabels_C] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> decide

theorem noG_N (q : K) : ∀ c, ∀ z ∈ (![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) c |>.decLabels,
    agN z ∉ Gi := by
  intro c z hz
  fin_cases c
  · simp [GTree.decLabels] at hz
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz
    rw [decLabels_CN] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> decide

/-- the world in which every node takes its action `1`: weak, exploit, stay, stay -/
def τ1 : Profile SgB := fun y => (⟨1, by omega⟩ : Fin (y.val / 2 + 1 + 1))
def τ1N : Profile SgN := fun y => (⟨1, by omega⟩ : Fin (y.val / 2 + 1 + 1))

theorem wlike_J_τ1 (r : Res (JK (K := K))) : wlike ε τ1 JK r = 1 := rfl
theorem wlike_JN_τ1 (r : Res (JNK (K := K))) : wlike ε τ1N JNK r = 1 := rfl

theorem wlike_J_le (τ : Profile SgB) (r : Res (JK (K := K))) : 0 ≤ wlike ε τ JK r ∧ wlike ε τ JK r ≤ 1 := by
  rw [ForwardF.wlike_eq_like agB Gi ε τ JK r]
  exact ⟨like_nonneg agB Gi ε τ τ JK wfJ r, like_le_one agB Gi ε τ τ JK wfJ r⟩

theorem wlike_JN_le (τ : Profile SgN) (r : Res (JNK (K := K))) : 0 ≤ wlike ε τ JNK r ∧ wlike ε τ JNK r ≤ 1 := by
  rw [ForwardF.wlike_eq_like agN Gi ε τ JNK r]
  exact ⟨like_nonneg agN Gi ε τ τ JNK wfJN r, like_le_one agN Gi ε τ τ JNK wfJN r⟩

theorem wlike_C (q : K) (τ : Profile SgB) (r : Res (CK q)) :
    wlike ε τ (CK q) r = q * wlike ε τ JK (r 1) := by
  show ((List.finRange 2).map fun i => (![1 - q, q] : Fin 2 → K) i *
    wlike ε τ ((![.outcome 2, JK] : Fin 2 → GTree SgB (Fin 9) K) i) (r i)).sum = _
  simp [List.finRange_succ, wlike, ε]

theorem wlike_CN (q : K) (τ : Profile SgN) (r : Res (CNK q)) :
    wlike ε τ (CNK q) r = q * wlike ε τ JNK (r 1) := by
  show ((List.finRange 2).map fun i => (![1 - q, q] : Fin 2 → K) i *
    wlike ε τ ((![.outcome 2, JNK] : Fin 2 → GTree SgN (Fin 9) K) i) (r i)).sum = _
  simp [List.finRange_succ, wlike, ε]

/-- the (CALb) value after weak containment is `q` -/
theorem calb_weak (q : K) (h0 : 0 ≤ q) :
    (pmax fun τ : Profile SgB => rmax (TBK q) fun r =>
      wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 1) (r 1) -
        lmin (fun b => wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) b) (r b))
          (SgB.act 0).elems) = q := by
  have key : ∀ (τ : Profile SgB) (r : Res (TBK q)),
      wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 1) (r 1) -
        lmin (fun b => wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) b) (r b))
          (SgB.act 0).elems = q * wlike ε τ JK ((r 1 : Res (CK q)) 1) := by
    intro τ r
    have hw := wlike_J_le τ ((r 1 : Res (CK q)) 1)
    have e1 : wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 1) (r 1) =
        q * wlike ε τ JK ((r 1 : Res (CK q)) 1) := wlike_C q τ (r 1)
    have e0 : wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 0) (r 0) = 0 := rfl
    have hl : lmin (fun b => wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) b) (r b))
        (SgB.act 0).elems = min (q * wlike ε τ JK ((r 1 : Res (CK q)) 1)) 0 := by
      show min (wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 1) (r 1))
        (wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 0) (r 0)) = _
      rw [e1, e0]
    rw [hl, e1, min_eq_right (mul_nonneg h0 hw.1), sub_zero]
  simp only [key]
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => ?_) ?_
  · have hw := wlike_J_le τ ((r 1 : Res (CK q)) 1)
    nlinarith
  · refine le_trans ?_ (le_pmax _ τ1)
    refine le_trans ?_ (le_rmax _ (Res.default (TBK q)))
    show q ≤ q * 1
    rw [mul_one]


/-- the (CALb) value after strong containment is `0` -/
theorem calb_strong (q : K) (h0 : 0 ≤ q) :
    (pmax fun τ : Profile SgB => rmax (TBK q) fun r =>
      wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 0) (r 0) -
        lmin (fun b => wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) b) (r b))
          (SgB.act 0).elems) = 0 := by
  have key : ∀ (τ : Profile SgB) (r : Res (TBK q)),
      wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 0) (r 0) -
        lmin (fun b => wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) b) (r b))
          (SgB.act 0).elems = 0 := by
    intro τ r
    have hw := wlike_J_le τ ((r 1 : Res (CK q)) 1)
    have e1 : wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 1) (r 1) =
        q * wlike ε τ JK ((r 1 : Res (CK q)) 1) := wlike_C q τ (r 1)
    have e0 : wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 0) (r 0) = 0 := rfl
    show _ - min (wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 1) (r 1))
        (wlike ε τ ((![.outcome 1, CK q] : SgB.Act 0 → GTree SgB (Fin 9) K) 0) (r 0)) = 0
    rw [e1, e0, min_eq_right (mul_nonneg h0 hw.1), sub_zero]
  simp only [key, ForwardF.rmax_const, ForwardF.pmax_const]

theorem calb_weakN (q : K) (h0 : 0 ≤ q) :
    (pmax fun τ : Profile SgN => rmax (TNK q) fun r =>
      wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 1) (r 1) -
        lmin (fun b => wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) b) (r b))
          (SgN.act 0).elems) = q := by
  have key : ∀ (τ : Profile SgN) (r : Res (TNK q)),
      wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 1) (r 1) -
        lmin (fun b => wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) b) (r b))
          (SgN.act 0).elems = q * wlike ε τ JNK ((r 1 : Res (CNK q)) 1) := by
    intro τ r
    have hw := wlike_JN_le τ ((r 1 : Res (CNK q)) 1)
    have e1 : wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 1) (r 1) =
        q * wlike ε τ JNK ((r 1 : Res (CNK q)) 1) := wlike_CN q τ (r 1)
    have e0 : wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 0) (r 0) = 0 := rfl
    show _ - min (wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 1) (r 1))
        (wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 0) (r 0)) = _
    rw [e1, e0, min_eq_right (mul_nonneg h0 hw.1), sub_zero]
  simp only [key]
  refine le_antisymm (pmax_le fun τ => rmax_le fun r => ?_) ?_
  · have hw := wlike_JN_le τ ((r 1 : Res (CNK q)) 1)
    nlinarith
  · refine le_trans ?_ (le_pmax _ τ1N)
    refine le_trans ?_ (le_rmax _ (Res.default (TNK q)))
    show q ≤ q * 1
    rw [mul_one]

theorem calb_strongN (q : K) (h0 : 0 ≤ q) :
    (pmax fun τ : Profile SgN => rmax (TNK q) fun r =>
      wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 0) (r 0) -
        lmin (fun b => wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) b) (r b))
          (SgN.act 0).elems) = 0 := by
  have key : ∀ (τ : Profile SgN) (r : Res (TNK q)),
      wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 0) (r 0) -
        lmin (fun b => wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) b) (r b))
          (SgN.act 0).elems = 0 := by
    intro τ r
    have hw := wlike_JN_le τ ((r 1 : Res (CNK q)) 1)
    have e1 : wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 1) (r 1) =
        q * wlike ε τ JNK ((r 1 : Res (CNK q)) 1) := wlike_CN q τ (r 1)
    have e0 : wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 0) (r 0) = 0 := rfl
    show _ - min (wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 1) (r 1))
        (wlike ε τ ((![.outcome 1, CNK q] : SgN.Act 0 → GTree SgN (Fin 9) K) 0) (r 0)) = 0
    rw [e1, e0, min_eq_right (mul_nonneg h0 hw.1), sub_zero]
  simp only [key, ForwardF.rmax_const, ForwardF.pmax_const]

/-- the engineer's (CALb) values for any `R` with (CALb), with the board -/
theorem calb_i_weak (R : RF K) (hC : R.CALb) (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : Path (CK q))
    (hx : x.subtree.isOutcome = true) :
    R.Rb SgB agB (TBK q) ε Gi (.cons (.dec 1) x) = q :=
  (hC SgB agB 0 ![.outcome 1, CK q] ε Gi (wfTB q h0 h1) (by decide) (noG_B q) 1 x hx).trans
    (calb_weak q h0)

theorem calb_i_v1 (R : RF K) (hC : R.CALb) (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    R.Rb SgB agB (TBK q) ε Gi (v1K q) = 0 :=
  (hC SgB agB 0 ![.outcome 1, CK q] ε Gi (wfTB q h0 h1) (by decide) (noG_B q) 0 .here rfl).trans
    (calb_strong q h0)

/-- and without the board -/
theorem calb_iN_weak (R : RF K) (hC : R.CALb) (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : Path (CNK q))
    (hx : x.subtree.isOutcome = true) :
    R.Rb SgN agN (TNK q) ε Gi (.cons (.dec 1) x) = q :=
  (hC SgN agN 0 ![.outcome 1, CNK q] ε Gi (wfTN q h0 h1) (by decide) (noG_N q) 1 x hx).trans
    (calb_weakN q h0)

theorem calb_iN_v1 (R : RF K) (hC : R.CALb) (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    R.Rb SgN agN (TNK q) ε Gi (v1NK q) = 0 :=
  (hC SgN agN 0 ![.outcome 1, CNK q] ε Gi (wfTN q h0 h1) (by decide) (noG_N q) 0 .here rfl).trans
    (calb_strongN q h0)

/-! #### odrsuw.t and eodpsuw.t: the engineer gets `q` at every outcome after weak containment -/

theorem odrsuw_t_i_weak (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : Path (CK q))
    (hx : x.subtree.isOutcome = true) : (odrsuw_t K).Rb SgB agB (TBK q) ε Gi (.cons (.dec 1) x) = q :=
  calb_i_weak (odrsuw_t K) odrsuw_t_CALb q h0 h1 x hx
theorem eodpsuw_t_i_weak (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : Path (CK q))
    (hx : x.subtree.isOutcome = true) : (eodpsuw_t K).Rb SgB agB (TBK q) ε Gi (.cons (.dec 1) x) = q :=
  calb_i_weak (eodpsuw_t K) eodpsuw_t_CALb q h0 h1 x hx
theorem odrsuw_t_iN_weak (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : Path (CNK q))
    (hx : x.subtree.isOutcome = true) : (odrsuw_t K).Rb SgN agN (TNK q) ε Gi (.cons (.dec 1) x) = q :=
  calb_iN_weak (odrsuw_t K) odrsuw_t_CALb q h0 h1 x hx
theorem eodpsuw_t_iN_weak (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (x : Path (CNK q))
    (hx : x.subtree.isOutcome = true) : (eodpsuw_t K).Rb SgN agN (TNK q) ε Gi (.cons (.dec 1) x) = q :=
  calb_iN_weak (eodpsuw_t K) eodpsuw_t_CALb q h0 h1 x hx

theorem odrsuw_t_i_v1 (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (odrsuw_t K).Rb SgB agB (TBK q) ε Gi (v1K q) = 0 :=
  calb_i_v1 (odrsuw_t K) odrsuw_t_CALb q h0 h1
theorem eodpsuw_t_i_v1 (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (eodpsuw_t K).Rb SgB agB (TBK q) ε Gi (v1K q) = 0 :=
  calb_i_v1 (eodpsuw_t K) eodpsuw_t_CALb q h0 h1
theorem odrsuw_t_iN_v1 (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (odrsuw_t K).Rb SgN agN (TNK q) ε Gi (v1NK q) = 0 :=
  calb_iN_v1 (odrsuw_t K) odrsuw_t_CALb q h0 h1
theorem eodpsuw_t_iN_v1 (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : (eodpsuw_t K).Rb SgN agN (TNK q) ε Gi (v1NK q) = 0 :=
  calb_iN_v1 (eodpsuw_t K) eodpsuw_t_CALb q h0 h1

/-- the engineer's values at `v2 … v8`, eodpsuw.t, with the board -/
theorem eodpsuw_t_i_values (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (eodpsuw_t K).Rb SgB agB (TBK q) ε Gi (v1K q) = 0 ∧ (eodpsuw_t K).Rb SgB agB (TBK q) ε Gi (v2K q) = q ∧
      (eodpsuw_t K).Rb SgB agB (TBK q) ε Gi (v3K q) = q ∧ (eodpsuw_t K).Rb SgB agB (TBK q) ε Gi (v4K q) = q ∧
      (eodpsuw_t K).Rb SgB agB (TBK q) ε Gi (v5K q) = q ∧ (eodpsuw_t K).Rb SgB agB (TBK q) ε Gi (v6K q) = q ∧
      (eodpsuw_t K).Rb SgB agB (TBK q) ε Gi (v7K q) = q ∧ (eodpsuw_t K).Rb SgB agB (TBK q) ε Gi (v8K q) = q :=
  ⟨eodpsuw_t_i_v1 q h0 h1, eodpsuw_t_i_weak q h0 h1 _ rfl, eodpsuw_t_i_weak q h0 h1 _ rfl,
    eodpsuw_t_i_weak q h0 h1 _ rfl, eodpsuw_t_i_weak q h0 h1 _ rfl, eodpsuw_t_i_weak q h0 h1 _ rfl,
    eodpsuw_t_i_weak q h0 h1 _ rfl, eodpsuw_t_i_weak q h0 h1 _ rfl⟩

/-- the same for odrsuw.t -/
theorem odrsuw_t_i_values (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (odrsuw_t K).Rb SgB agB (TBK q) ε Gi (v1K q) = 0 ∧ (odrsuw_t K).Rb SgB agB (TBK q) ε Gi (v2K q) = q ∧
      (odrsuw_t K).Rb SgB agB (TBK q) ε Gi (v3K q) = q ∧ (odrsuw_t K).Rb SgB agB (TBK q) ε Gi (v4K q) = q ∧
      (odrsuw_t K).Rb SgB agB (TBK q) ε Gi (v5K q) = q ∧ (odrsuw_t K).Rb SgB agB (TBK q) ε Gi (v6K q) = q ∧
      (odrsuw_t K).Rb SgB agB (TBK q) ε Gi (v7K q) = q ∧ (odrsuw_t K).Rb SgB agB (TBK q) ε Gi (v8K q) = q :=
  ⟨odrsuw_t_i_v1 q h0 h1, odrsuw_t_i_weak q h0 h1 _ rfl, odrsuw_t_i_weak q h0 h1 _ rfl,
    odrsuw_t_i_weak q h0 h1 _ rfl, odrsuw_t_i_weak q h0 h1 _ rfl, odrsuw_t_i_weak q h0 h1 _ rfl,
    odrsuw_t_i_weak q h0 h1 _ rfl, odrsuw_t_i_weak q h0 h1 _ rfl⟩

/-- `q = 1`: the engineer is charged fully at `v3K`, `v4K`, `v6K`, where nothing happened -/
theorem eodpsuw_t_i_q1 : (eodpsuw_t K).Rb SgB agB (TBK 1) ε Gi (v3K 1) = 1 ∧
    (eodpsuw_t K).Rb SgB agB (TBK 1) ε Gi (v4K 1) = 1 ∧ (eodpsuw_t K).Rb SgB agB (TBK 1) ε Gi (v6K 1) = 1 :=
  ⟨eodpsuw_t_i_weak 1 zero_le_one le_rfl _ rfl, eodpsuw_t_i_weak 1 zero_le_one le_rfl _ rfl,
    eodpsuw_t_i_weak 1 zero_le_one le_rfl _ rfl⟩

/-! #### `{i, k}` at `v6K`: at least `q` for the monotone closures -/

theorem odrsuw_t_ik_v6_ge (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : q ≤ (odrsuw_t K).Rb SgB agB (TBK q) ε Gik (v6K q) :=
  (odrsuw_t_i_weak q h0 h1 _ rfl).symm.le.trans
    (odrsuw_t_GSM SgB agB (TBK q) (wfTB q h0 h1) ε Gi Gik (by decide) (v6K q)).1
theorem eodpsuw_t_ik_v6_ge (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) : q ≤ (eodpsuw_t K).Rb SgB agB (TBK q) ε Gik (v6K q) :=
  (eodpsuw_t_i_weak q h0 h1 _ rfl).symm.le.trans
    (eodpsuw_t_GSM SgB agB (TBK q) (wfTB q h0 h1) ε Gi Gik (by decide) (v6K q)).1
theorem odrsuw_t_ikN_v6_ge (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    q ≤ (odrsuw_t K).Rb SgN agN (TNK q) ε Gik (v6NK q) :=
  (odrsuw_t_iN_weak q h0 h1 _ rfl).symm.le.trans
    (odrsuw_t_GSM SgN agN (TNK q) (wfTN q h0 h1) ε Gi Gik (by decide) (v6NK q)).1
theorem eodpsuw_t_ikN_v6_ge (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    q ≤ (eodpsuw_t K).Rb SgN agN (TNK q) ε Gik (v6NK q) :=
  (eodpsuw_t_iN_weak q h0 h1 _ rfl).symm.le.trans
    (eodpsuw_t_GSM SgN agN (TNK q) (wfTN q h0 h1) ε Gi Gik (by decide) (v6NK q)).1

/-! #### odrsuw charges `{i, k}` nothing at `v6K` (board), by (NSR) -/

/-- the pair's safe plan: weak containment, `k` reports at both of its nodes -/
def σs : Profile SgB := fun y => (⟨if y = 0 then 1 else 0, by split <;> omega⟩ : Fin (y.val / 2 + 1 + 1))

set_option maxHeartbeats 4000000 in
theorem complete_ik (q : K) : ∀ y, agB y ∈ Gik → (TBK q).countLabel y ≤ 1 := by
  intro y _
  fin_cases y <;> exact Nat.le_of_ble_eq_true rfl

theorem safe_ik (q : K) : ∀ x : Path (TBK q), x.subtree.isOutcome = true →
    x.follows agB Gik σs = true → ¬ x.inEvent ε :=
  Path.forall_of_all (of_decide_eq_true rfl)

theorem odrsuw_ik_v6_zero (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (odrsuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gik (v6K q) = 0 :=
  odrsuw_NSR SgB agB (TBK q) (wfTB q h0 h1) ε Gik (complete_ik q) σs (safe_ik q) (v6K q) rfl rfl

/-! ### Kernel computations at `q = 1/4` and the transfer to eodpsuw, eodpsuw.t -/

theorem ncsB (q : K) : (TBK q).noChanceSplit = true := rfl
theorem ncsN (q : K) : (TNK q).noChanceSplit = true := rfl


theorem wfB4 : (TB (1/4)).WF := wfTB _ (by norm_num) (by norm_num)
theorem wfN4 : (TN (1/4)).WF := wfTN _ (by norm_num) (by norm_num)

/-- the transfer: eodpsuw.t = odrsuw.t and eodpsuw = odrsuw on the hook trees -/
theorem eodpsuw_t_eq_B (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (G : Finset (Fin 3)) (x : Path (TBK q)) :
    (eodpsuw_t K).Rb SgB agB (TBK q) ε G x = (odrsuw_t K).Rb SgB agB (TBK q) ε G x ∧
      (eodpsuw_t K).Rf SgB agB (TBK q) ε G x = (odrsuw_t K).Rf SgB agB (TBK q) ε G x :=
  eodpsuw_t_eq_odrsuw_t_of_noChanceSplit SgB agB (TBK q) (wfTB q h0 h1) (ncsB q) ε G x
theorem eodpsuw_t_eq_N (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (G : Finset (Fin 3)) (x : Path (TNK q)) :
    (eodpsuw_t K).Rb SgN agN (TNK q) ε G x = (odrsuw_t K).Rb SgN agN (TNK q) ε G x ∧
      (eodpsuw_t K).Rf SgN agN (TNK q) ε G x = (odrsuw_t K).Rf SgN agN (TNK q) ε G x :=
  eodpsuw_t_eq_odrsuw_t_of_noChanceSplit SgN agN (TNK q) (wfTN q h0 h1) (ncsN q) ε G x
theorem eodpsuw_eq_B (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (G : Finset (Fin 3)) (x : Path (TBK q)) :
    (eodpsuw (ownerInfos K)).Rb SgB agB (TBK q) ε G x = (odrsuw (ownerInfos K)).Rb SgB agB (TBK q) ε G x :=
  (eodpsuw_eq_odrsuw_of_noChanceSplit SgB agB (TBK q) (wfTB q h0 h1) (ncsB q) ε G x).1
theorem eodpsuw_eq_N (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) (G : Finset (Fin 3)) (x : Path (TNK q)) :
    (eodpsuw (ownerInfos K)).Rb SgN agN (TNK q) ε G x = (odrsuw (ownerInfos K)).Rb SgN agN (TNK q) ε G x :=
  (eodpsuw_eq_odrsuw_of_noChanceSplit SgN agN (TNK q) (wfTN q h0 h1) (ncsN q) ε G x).1

/-- eodpsuw charges `{i, k}` nothing at `v6` (board), for every `q` -/
theorem eodpsuw_ik_v6_zero (q : K) (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    (eodpsuw (ownerInfos K)).Rb SgB agB (TBK q) ε Gik (v6K q) = 0 :=
  (eodpsuw_eq_B q h0 h1 Gik _).trans (odrsuw_ik_v6_zero q h0 h1)

/-! #### With the board, `q = 1/4` -/

/-- the observability penalty: `j` stayed in scope, `k` reported, nothing happened -/
theorem odrsuw_t_j_v3 : (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gj (v3 _) = 1 := by decide +kernel
theorem odrsuw_t_k_v7 : (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gk (v7 _) = 1 := by decide +kernel
theorem odrsuw_t_k_v6 : (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gk (v6 _) = 0 := by decide +kernel
theorem odrsuw_t_ik_v6 : (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gik (v6 _) = 1/4 := by decide +kernel
theorem odrsuw_t_i_fwd : (odrsuw_t ℚ).Rf SgB agB (TB (1/4)) ε Gi (root _) = 1/4 := by decide +kernel

/-! #### Without the board, `q = 1/4` -/

theorem odrsuw_t_jN_v3 : (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gj (v3N _) = 0 := by decide +kernel
theorem odrsuw_t_kN_v7 : (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gk (v7N _) = 1 := by decide +kernel
theorem odrsuw_t_kN_v6 : (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gk (v6N _) = 0 := by decide +kernel
theorem odrsuw_ikN_v6 : (odrsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gik (v6N _) = 0 := by decide +kernel
theorem odrsuw_t_ikN_v6 : (odrsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gik (v6N _) = 1/4 := by decide +kernel
theorem odrsuw_t_iN_fwd : (odrsuw_t ℚ).Rf SgN agN (TN (1/4)) ε Gi (rootN _) = 1/4 := by decide +kernel

/-! #### eodpsuw.t and eodpsuw, by the transfer -/

theorem eodpsuw_t_j_v3 : (eodpsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gj (v3 _) = 1 :=
  (eodpsuw_t_eq_B _ (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_j_v3
theorem eodpsuw_t_k_v7 : (eodpsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gk (v7 _) = 1 :=
  (eodpsuw_t_eq_B _ (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_k_v7
theorem eodpsuw_t_k_v6 : (eodpsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gk (v6 _) = 0 :=
  (eodpsuw_t_eq_B _ (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_k_v6
theorem eodpsuw_t_ik_v6 : (eodpsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gik (v6 _) = 1/4 :=
  (eodpsuw_t_eq_B _ (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_ik_v6
theorem eodpsuw_t_i_fwd : (eodpsuw_t ℚ).Rf SgB agB (TB (1/4)) ε Gi (root _) = 1/4 :=
  (eodpsuw_t_eq_B _ (by norm_num) (by norm_num) _ _).2.trans odrsuw_t_i_fwd
theorem eodpsuw_t_jN_v3 : (eodpsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gj (v3N _) = 0 :=
  (eodpsuw_t_eq_N _ (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_jN_v3
theorem eodpsuw_t_kN_v7 : (eodpsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gk (v7N _) = 1 :=
  (eodpsuw_t_eq_N _ (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_kN_v7
theorem eodpsuw_t_kN_v6 : (eodpsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gk (v6N _) = 0 :=
  (eodpsuw_t_eq_N _ (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_kN_v6
theorem eodpsuw_t_ikN_v6 : (eodpsuw_t ℚ).Rb SgN agN (TN (1/4)) ε Gik (v6N _) = 1/4 :=
  (eodpsuw_t_eq_N _ (by norm_num) (by norm_num) _ _).1.trans odrsuw_t_ikN_v6
theorem eodpsuw_t_iN_fwd : (eodpsuw_t ℚ).Rf SgN agN (TN (1/4)) ε Gi (rootN _) = 1/4 :=
  (eodpsuw_t_eq_N _ (by norm_num) (by norm_num) _ _).2.trans odrsuw_t_iN_fwd
theorem eodpsuw_ikN_v6 : (eodpsuw (ownerInfos ℚ)).Rb SgN agN (TN (1/4)) ε Gik (v6N _) = 0 :=
  (eodpsuw_eq_N _ (by norm_num) (by norm_num) _ _).trans odrsuw_ikN_v6

/-- **Summary (with the board)**: at `v6`, odrsuw and eodpsuw charge the pair `{i, k}` `0`
(the safe-plan principle), odrsuw.t and eodpsuw.t charge it `q` (monotonicity in the group);
the engineer alone gets `q` from all four -/
theorem hook_v6_summary :
    (odrsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gik (v6 _) = 0 ∧
      (eodpsuw (ownerInfos ℚ)).Rb SgB agB (TB (1/4)) ε Gik (v6 _) = 0 ∧
      (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gik (v6 _) = 1/4 ∧ (eodpsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gik (v6 _) = 1/4 ∧
      (odrsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gi (v6 _) = 1/4 ∧ (eodpsuw_t ℚ).Rb SgB agB (TB (1/4)) ε Gi (v6 _) = 1/4 :=
  ⟨odrsuw_ik_v6_zero _ (by norm_num) (by norm_num), eodpsuw_ik_v6_zero _ (by norm_num) (by norm_num),
    odrsuw_t_ik_v6, eodpsuw_t_ik_v6, odrsuw_t_i_weak _ (by norm_num) (by norm_num) _ rfl,
    eodpsuw_t_i_weak _ (by norm_num) (by norm_num) _ rfl⟩

end Responsibility.Examples.Hook
