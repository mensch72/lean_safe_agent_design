import Responsibility.Results.General

/-!
# Table 2: two-option majority voting

The model of Fig. 6 (see finding F9 of the plan): the number `v` of the *other* voters who
vote for the undesired option `U` is one ambiguity node, followed by the group's single
information set with actions `u = 0, …, m` (the number of `U`-votes cast by the group); `U`
is elected iff `u + v > N/2`.  `N` is odd and the group has `m ≥ 1` of the `N` voters.

In this model the table's entries for `R_b^0`, `R_b^1` and `R_f^1` depend on `v` (they are
node-based): the corrected row reads

| `R_f^1` | `R_f^2` | `R_f^3` | `R_f^4` | `R_b^0`, `R_b^1` | `R_b^2` | `R_b^3`, `R_b^4` |
|---|---|---|---|---|---|---|
| `1_{v ≤ N/2 < m+v}` | `1_{m > N/2}` | `1` | `1` | `1_{v ≤ N/2 < u+v}` | `1_{u > m−N/2 > 0}` | `1_{u > max(m−N/2,0)}` |

The paper's `1_{m > N/2}` for `R_f^1` and `1_{u > N/2}` for `R_b^0`, `R_b^1` are the values
in the *other* model (the group's node first, then the others' votes as ambiguity nodes),
whose `R_b^3`, `R_b^4`, `R_f^4` in turn differ from the table (see `check_paper.py`).

This file checks the corrected row exhaustively for `N ∈ {3, 5}` (all `m`, `u`, `v`) by
`decide`; general theorems for all odd `N` are future work.

# Table 2: random dictator

Same model (the others' `U`-votes `v` first, then the group's `u`), followed by the lottery
over the `N` ballots, i.e. a chance node electing `U` with probability `(u+v)/N` (the
zero-probability branch is omitted when `u + v ∈ {0, N}`).  The paper's row holds:
`R_f^k = m/N` and `R_b^k = u/N` for `k = 1, …, 4`; `R_b^0 = 1` iff all `N` ballots name `U`
(`u + v = N`, which the paper writes as `u = N`).  Checked for `N ∈ {3, 5}`, all `m, u, v`.
-/

namespace Responsibility

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- a position of an outcome satisfying `P` below the root, if any -/
def GTree.findOutcome {S : Sig} {O : Type} {K : Type} (P : O → Bool) : (t : GTree S O K) → Option (Path t)
  | .outcome o => if P o then some .here else none
  | .decision _ child =>
      (S.act _).elems.findSome? fun a => (findOutcome P (child a)).map (Path.cons (.dec a))
  | .ambiguity ι child =>
      ι.elems.findSome? fun i => (findOutcome P (child i)).map (Path.cons (.amb i))
  | .chance ι _ child =>
      ι.elems.findSome? fun i => (findOutcome P (child i)).map (Path.cons (.chn i))

namespace Voting

/-- the group's single information set with `m + 1` actions -/
abbrev VSig (m : ℕ) : Sig where
  Y := Unit
  ys := [()]
  mem_ys := fun _ => List.mem_singleton_self _
  act := fun _ => .fin m

/-- the Fig. 6 model of two-option majority voting: outcome `true` = `U` elected -/
def majority2 (N m : ℕ) : GTree (VSig m) Bool K :=
  .ambiguity (.fin (N - m)) fun v => .decision () fun u =>
    .outcome (decide (2 * (u.val + v.val) > N))

def vag : Unit → Unit := fun _ => ()
def bad : Bool → Prop := fun b => b = true
instance : DecidablePred bad := fun b => inferInstanceAs (Decidable (b = true))

/-- the decision node after the others cast `v` votes for `U` -/
def dpos (N m : ℕ) (v : Fin (N - m + 1)) : (Path (K := K)) ((majority2 (K := K)) N m) := .cons (.amb v) .here
/-- the outcome after `v` votes of the others and `u` votes of the group for `U` -/
def opos (N m : ℕ) (v : Fin (N - m + 1)) (u : Fin (m + 1)) : (Path (K := K)) ((majority2 (K := K)) N m) :=
  .cons (.amb v) (.cons (.dec u) .here)

/-- indicator -/
def ind (P : Prop) [Decidable P] : K := if P then 1 else 0

/-- the corrected closed forms, compared with the computed values for all `u`, `v` -/
def check (N m : ℕ) : Bool :=
  (List.finRange (N - m + 1)).all fun v =>
    let T := majority2 N m
    let G : Finset Unit := {()}
    (Rf_lbods (K := K)) vag G bad T (dpos N m v) == ind (2 * v.val ≤ N ∧ N < 2 * (m + v.val)) &&
    (Rf_quwods (K := K)) ownerInfo vag G bad T (dpos N m v) == ind (2 * m > N) &&
    (Rf_odquws (K := K)) ownerInfo vag G bad T (dpos N m v) == 1 &&
    (Rf_odquwns (K := K)) ownerInfo vag G bad T (dpos N m v) == 1 &&
    (List.finRange (m + 1)).all fun u =>
      (Rb_clbodm (K := K)) vag G bad T (opos N m v u) == ind (2 * v.val ≤ N ∧ N < 2 * (u.val + v.val)) &&
      (Rb_lbods (K := K)) vag G bad T (opos N m v u) == ind (2 * v.val ≤ N ∧ N < 2 * (u.val + v.val)) &&
      (Rb_quwods (K := K)) ownerInfo vag G bad T (opos N m v u) == ind (2 * m > N ∧ 2 * u.val + N > 2 * m) &&
      (Rb_odquws (K := K)) ownerInfo vag G bad T (opos N m v u) == ind (0 < u.val ∧ 2 * u.val + N > 2 * m) &&
      (Rb_odquwns (K := K)) ownerInfo vag G bad T (opos N m v u) == ind (0 < u.val ∧ 2 * u.val + N > 2 * m)

theorem wf (N m : ℕ) : (majority2 (K := K) N m).WF := by
  simp [majority2, GTree.WF, GTree.wfB, GTree.countLabel, positionsWithLabel]

theorem check_3_1 : (check (K := ℚ)) 3 1 = true := by decide +kernel
theorem check_3_2 : (check (K := ℚ)) 3 2 = true := by decide +kernel
theorem check_3_3 : (check (K := ℚ)) 3 3 = true := by decide +kernel
theorem check_5_1 : (check (K := ℚ)) 5 1 = true := by decide +kernel
theorem check_5_2 : (check (K := ℚ)) 5 2 = true := by decide +kernel
theorem check_5_3 : (check (K := ℚ)) 5 3 = true := by decide +kernel
theorem check_5_4 : (check (K := ℚ)) 5 4 = true := by decide +kernel
theorem check_5_5 : (check (K := ℚ)) 5 5 = true := by decide +kernel

/-! ### Random dictator -/

/-- the lottery over the `N` ballots after `k` of them name `U` (no zero-probability branch) -/
def lottery (m N k : ℕ) : GTree (VSig m) Bool K :=
  if k = 0 then .outcome false
  else if k = N then .outcome true
  else .chance (.fin 1) (fun i => Fin.cases ((k : K) / N) (fun _ => ((N - k : ℕ) : K) / N) i)
    fun i => Fin.cases (.outcome true) (fun _ => .outcome false) i

/-- random dictator in the Fig. 6 model -/
def randomDictator (N m : ℕ) : GTree (VSig m) Bool K :=
  .ambiguity (.fin (N - m)) fun v => .decision () fun u => lottery m N (u.val + v.val)

def dposRD (N m : ℕ) (v : Fin (N - m + 1)) : Path ((randomDictator (K := K)) N m) := .cons (.amb v) .here
def oposRD (N m : ℕ) (v : Fin (N - m + 1)) (u : Fin (m + 1)) : Path ((randomDictator (K := K)) N m) :=
  .cons (.amb v) (.cons (.dec u) .here)

/-- the position of the outcome "`U` elected" below `oposRD`, if it exists -/
def bposRD (N m : ℕ) (v : Fin (N - m + 1)) (u : Fin (m + 1)) : Option (Path ((randomDictator (K := K)) N m)) :=
  ((oposRD N m v u).subtree.findOutcome fun b => b).map (oposRD N m v u).append

/-- the paper's row, with `R_b^0 = 1_{u+v=N}`, compared with the computed values -/
def checkRD (N m : ℕ) : Bool :=
  (List.finRange (N - m + 1)).all fun v =>
    let T := randomDictator N m
    let G : Finset Unit := {()}
    Rf_lbods vag G bad T (dposRD N m v) == (m : ℚ) / N &&
    Rf_quwods ownerInfo vag G bad T (dposRD N m v) == (m : ℚ) / N &&
    Rf_odquws ownerInfo vag G bad T (dposRD N m v) == (m : ℚ) / N &&
    Rf_odquwns ownerInfo vag G bad T (dposRD N m v) == (m : ℚ) / N &&
    (List.finRange (m + 1)).all fun u =>
      match bposRD N m v u with
      | none => u.val + v.val == 0
      | some p =>
        Rb_clbodm vag G bad T p == ind (u.val + v.val = N) &&
        Rb_lbods vag G bad T p == (u.val : ℚ) / N &&
        Rb_quwods ownerInfo vag G bad T p == (u.val : ℚ) / N &&
        Rb_odquws ownerInfo vag G bad T p == (u.val : ℚ) / N &&
        Rb_odquwns ownerInfo vag G bad T p == (u.val : ℚ) / N

theorem wfRD_3_1 : ((randomDictator (K := ℚ)) 3 1).WF := by decide +kernel
theorem wfRD_5_2 : ((randomDictator (K := ℚ)) 5 2).WF := by decide +kernel
theorem checkRD_3_1 : checkRD 3 1 = true := by decide +kernel
theorem checkRD_3_2 : checkRD 3 2 = true := by decide +kernel
theorem checkRD_3_3 : checkRD 3 3 = true := by decide +kernel
theorem checkRD_5_1 : checkRD 5 1 = true := by decide +kernel
theorem checkRD_5_2 : checkRD 5 2 = true := by decide +kernel
theorem checkRD_5_3 : checkRD 5 3 = true := by decide +kernel
theorem checkRD_5_4 : checkRD 5 4 = true := by decide +kernel
theorem checkRD_5_5 : checkRD 5 5 = true := by decide +kernel

end Voting

end Responsibility
