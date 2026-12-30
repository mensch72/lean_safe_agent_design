import Trial.Power.Axioms.TwoRatesAccount

/-!
# Two rates: the account on finite plays and acyclic finite hierarchies

`notes/two-rates.md`, Section 9: the robot carries an account along a play.  The existing file
`Trial/Power/Axioms/TwoRatesAccount.lean` studies a mere wait, where the states are the natural
numbers and the factor is constant.  This file studies a finite play in a state space `V`:

    m(v₀) = u(v₀),      m(v_{i+1}) = u(v_{i+1}) + ρ(vᵢ, v_{i+1}) * m(vᵢ).

* **`pathAccount`**: the account along a finite list of states, with the state-dependent factor `ρ`.
* **`pathAccountAux_bound`**, **`pathAccount_bound`**: if `|u v| ≤ M` and `|ρ s t| ≤ R`, then along
  a play with at most `N` states the account is bounded in absolute value by `M * geomSum R N`.
* **`pathAccount_bound_of_length_le_inv`**: if additionally `R < 1`, the finite-horizon bound
  has the uniform limit `M / (1 - R)` as the horizon grows.
* **`account_abs_bound`**: the finite-horizon version for the constant-factor `account`:
  `|account r u N| ≤ M * geomSum R (N + 1)` when `|r| ≤ R` and `|u t| ≤ M` for `t ≤ N`.
* **`Follows`**, **`Acyclic`**: consecutive states of a play follow the transition relation, and a
  directed graph is acyclic when no vertex reaches itself by a nonempty directed path.
* **`follows_length_le_card_of_acyclic`**: every play in a finite acyclic graph visits at most
  `Fintype.card V` states (no state repeats).
* **`pathAccount_bound_of_acyclic`**, **`pathAccount_bounded_of_acyclic`**: consequently, with
  uniformly bounded increments and factors, the account is uniformly bounded along every play in a
  finite acyclic graph, with the explicit bound `M * geomSum R (Fintype.card V)`.
* **`geomSum_le_card_mul_max_one_pow`**, **`pathAccount_bound_of_acyclic_simple`**: the same bound
  without `geomSum`, namely `M * |V| * (max 1 R)^|V|`.

The last section also gives **`acyclic_of_rank`**: a graph whose edges strictly lower a natural
rank is acyclic, matching the rank laws used for finite hierarchies in the repository.
-/

namespace SafeAgents

namespace TwoRatesFinite

open Finset
open SafeAgents.TwoRates

/-! ### The account along a finite list of states -/

/-- Transfer an accumulated account through a finite suffix of a play.  The arguments are the
increment `u`, the transition factor `ρ`, the current state, the current account, and the list of
states still to visit. -/
noncomputable def pathAccountAux {V : Type*} (u : V → ℝ) (ρ : V → V → ℝ) :
    V → ℝ → List V → ℝ
  | _, m, [] => m
  | s, m, t :: rest => pathAccountAux u ρ t (u t + ρ s t * m) rest

/-- **The account along a finite play**: `pathAccount u ρ [] = 0`, while for a nonempty list
`v :: rest` it starts at `u v` and moves through `rest` using the factor `ρ`. -/
noncomputable def pathAccount {V : Type*} (u : V → ℝ) (ρ : V → V → ℝ) :
    List V → ℝ
  | [] => 0
  | v :: rest => pathAccountAux u ρ v (u v) rest

theorem pathAccountAux_nil {V : Type*} (u : V → ℝ) (ρ : V → V → ℝ) (s : V) (m : ℝ) :
    pathAccountAux u ρ s m [] = m :=
  rfl

theorem pathAccountAux_cons {V : Type*} (u : V → ℝ) (ρ : V → V → ℝ) (s : V) (m : ℝ)
    (t : V) (rest : List V) :
    pathAccountAux u ρ s m (t :: rest) =
      pathAccountAux u ρ t (u t + ρ s t * m) rest :=
  rfl

theorem pathAccount_nil {V : Type*} (u : V → ℝ) (ρ : V → V → ℝ) :
    pathAccount u ρ [] = 0 :=
  rfl

theorem pathAccount_singleton {V : Type*} (u : V → ℝ) (ρ : V → V → ℝ) (v : V) :
    pathAccount u ρ [v] = u v :=
  rfl

/-- **A weighted geometric bound for the transfer through a finite suffix**.  If the current
account has absolute value at most `B`, every increment is at most `M` and every factor is at most
`R`, then after `n` further states the account is at most
`M * (1 + R + ⋯ + R^(n−1)) + R^n * B`. -/
theorem pathAccountAux_bound {V : Type*} {u : V → ℝ} {ρ : V → V → ℝ}
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hu : ∀ v, |u v| ≤ M) (hρ : ∀ s t, |ρ s t| ≤ R) :
    ∀ (p : List V) (B : ℝ), 0 ≤ B → ∀ (s : V) (m : ℝ), |m| ≤ B →
      |pathAccountAux u ρ s m p| ≤
        M * geomSum R p.length + R ^ p.length * B := by
  intro p
  induction p with
  | nil =>
      intro B hB s m hm
      simpa [pathAccountAux, geomSum] using hm
  | cons t rest ih =>
      intro B hB s m hm
      have hm' : |u t + ρ s t * m| ≤ M + R * B := by
        calc
          |u t + ρ s t * m| ≤ |u t| + |ρ s t * m| := abs_add_le _ _
          _ = |u t| + |ρ s t| * |m| := by rw [abs_mul]
          _ ≤ M + R * B :=
            add_le_add (hu t) (mul_le_mul (hρ s t) hm (abs_nonneg m) hR)
      have hB' : 0 ≤ M + R * B := add_nonneg hM (mul_nonneg hR hB)
      have h := ih (M + R * B) hB' t (u t + ρ s t * m) hm'
      calc
        |pathAccountAux u ρ s m (t :: rest)|
            = |pathAccountAux u ρ t (u t + ρ s t * m) rest| := rfl
        _ ≤ M * geomSum R rest.length + R ^ rest.length * (M + R * B) := h
        _ = M * geomSum R (t :: rest).length + R ^ (t :: rest).length * B := by
            rw [List.length_cons, geomSum_succ, pow_succ]
            ring

/-- **The finite-play bound for the account**: if `|u v| ≤ M` and `|ρ s t| ≤ R` everywhere,
then along any finite play `p` the account is at most `M * geomSum R p.length`, where `p.length`
is the number of states visited (one more than the number of steps). -/
theorem pathAccount_bound {V : Type*} {u : V → ℝ} {ρ : V → V → ℝ}
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hu : ∀ v, |u v| ≤ M) (hρ : ∀ s t, |ρ s t| ≤ R) :
    ∀ p : List V, |pathAccount u ρ p| ≤ M * geomSum R p.length := by
  intro p
  cases p with
  | nil => simp [pathAccount, geomSum]
  | cons v rest =>
      have h := pathAccountAux_bound (u := u) (ρ := ρ) hM hR hu hρ rest M hM v (u v) (hu v)
      calc
        |pathAccount u ρ (v :: rest)| = |pathAccountAux u ρ v (u v) rest| := rfl
        _ ≤ M * geomSum R rest.length + R ^ rest.length * M := h
        _ = M * geomSum R (v :: rest).length := by
            rw [List.length_cons, geomSum_succ]
            ring

/-- **Finite horizon bound**: if a play visits at most `N` states, then its account is bounded
by `M * geomSum R N`. -/
theorem pathAccount_bound_of_length_le {V : Type*} {u : V → ℝ} {ρ : V → V → ℝ}
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hu : ∀ v, |u v| ≤ M) (hρ : ∀ s t, |ρ s t| ≤ R)
    {p : List V} {N : ℕ} (hlen : p.length ≤ N) :
    |pathAccount u ρ p| ≤ M * geomSum R N := by
  refine (pathAccount_bound (u := u) (ρ := ρ) hM hR hu hρ p).trans ?_
  exact mul_le_mul_of_nonneg_left (geomSum_mono hR hlen) hM

/-- **The finite-horizon bound in the limit of growing horizon**: if the uniform factor bound
satisfies `R < 1`, the horizon-dependent bound `M * geomSum R N` is capped by the fixed limit
`M / (1 - R)`, independently of the number of states visited. -/
theorem pathAccount_bound_of_length_le_inv {V : Type*} {u : V → ℝ} {ρ : V → V → ℝ}
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R) (hR1 : R < 1)
    (hu : ∀ v, |u v| ≤ M) (hρ : ∀ s t, |ρ s t| ≤ R) (p : List V) :
    |pathAccount u ρ p| ≤ M * (1 / (1 - R)) := by
  refine (pathAccount_bound (u := u) (ρ := ρ) hM hR hu hρ p).trans ?_
  exact mul_le_mul_of_nonneg_left (geomSum_le_inv hR hR1 p.length) hM

/-- **Finite-horizon bound for the constant-factor account**.  If `|r| ≤ R` and `|u t| ≤ M` for
all `t ≤ N`, then `|account r u N| ≤ M * (1 + R + ⋯ + R^N)`. -/
theorem account_abs_bound {r M R : ℝ} {u : ℕ → ℝ} {N : ℕ}
    (hR : 0 ≤ R) (hr : |r| ≤ R)
    (hu : ∀ t, t ≤ N → |u t| ≤ M) :
    |account r u N| ≤ M * geomSum R (N + 1) := by
  induction N with
  | zero =>
      have h0 := hu 0 (le_refl 0)
      simpa [account, geomSum] using h0
  | succ N ih =>
      have huN : ∀ t, t ≤ N → |u t| ≤ M := fun t ht => hu t (Nat.le_succ_of_le ht)
      have hrec : |account r u N| ≤ M * geomSum R (N + 1) := ih huN
      have hlast : |u (N + 1)| ≤ M := hu (N + 1) (le_refl _)
      calc
        |account r u (N + 1)| = |u (N + 1) + r * account r u N| := by rw [account_succ]
        _ ≤ |u (N + 1)| + |r * account r u N| := abs_add_le _ _
        _ = |u (N + 1)| + |r| * |account r u N| := by rw [abs_mul]
        _ ≤ M + R * (M * geomSum R (N + 1)) :=
            add_le_add hlast (mul_le_mul hr hrec (abs_nonneg _) hR)
        _ = M * geomSum R (N + 1 + 1) := by
            have hgeom : geomSum R (N + 1 + 1) = 1 + R * geomSum R (N + 1) :=
              geomSum_succ_eq R (N + 1)
            rw [hgeom]
            ring

/-! ### Finite acyclic transition graphs -/

/-- A finite list of states follows the transition relation `edge` when every consecutive pair is
an edge. -/
def Follows {V : Type*} (edge : V → V → Prop) : List V → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => edge a b ∧ Follows edge (b :: rest)

/-- A directed graph is acyclic when no vertex reaches itself by a nonempty directed path. -/
def Acyclic {V : Type*} (edge : V → V → Prop) : Prop :=
  ∀ v : V, ¬ Relation.TransGen edge v v

/-- Along a valid play, every state appearing after the first is reachable from the first by a
nonempty directed path. -/
theorem follows_transGen_of_mem {V : Type*} {edge : V → V → Prop} :
    ∀ (a : V) (p : List V), Follows edge (a :: p) → ∀ b ∈ p,
      Relation.TransGen edge a b := by
  intro a p
  induction p generalizing a with
  | nil =>
      intro _ b hb
      simp at hb
  | cons c rest ih =>
      intro h b hb
      rcases h with ⟨hac, hrest⟩
      rcases List.mem_cons.mp hb with hbc | hbrest
      · rw [hbc]
        exact Relation.TransGen.single hac
      · exact Relation.TransGen.head hac (ih c hrest b hbrest)

/-- Every play following an acyclic transition relation has no repeated state. -/
theorem follows_nodup_of_acyclic {V : Type*} {edge : V → V → Prop}
    (hacyc : Acyclic edge) :
    ∀ p : List V, Follows edge p → p.Nodup := by
  intro p
  induction p with
  | nil => intro _; simp
  | cons a p ih =>
      cases p with
      | nil => intro _; simp
      | cons b rest =>
          intro h
          rcases h with ⟨hab, hrest⟩
          have htail : (b :: rest).Nodup := ih hrest
          have hnot : a ∉ b :: rest := by
            intro hmem
            have htrans : Relation.TransGen edge a a :=
              follows_transGen_of_mem a (b :: rest) ⟨hab, hrest⟩ a hmem
            exact hacyc a htrans
          exact List.nodup_cons.mpr ⟨hnot, htail⟩

/-- **Acyclic graphs have bounded play length**: on a finite state space, every play in an
acyclic directed graph visits at most `Fintype.card V` states. -/
theorem follows_length_le_card_of_acyclic {V : Type*} [Fintype V]
    {edge : V → V → Prop} (hacyc : Acyclic edge) {p : List V}
    (hp : Follows edge p) :
    p.length ≤ Fintype.card V :=
  List.Nodup.length_le_card (follows_nodup_of_acyclic hacyc p hp)

/-- **The account on every play of a finite acyclic graph is bounded**.  With `|u v| ≤ M` and
`|ρ s t| ≤ R`, the account along every valid play is bounded in absolute value by the explicit
number `M * geomSum R (Fintype.card V)`. -/
theorem pathAccount_bound_of_acyclic {V : Type*} [Fintype V]
    {edge : V → V → Prop} (hacyc : Acyclic edge)
    {u : V → ℝ} {ρ : V → V → ℝ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hu : ∀ v, |u v| ≤ M) (hρ : ∀ s t, |ρ s t| ≤ R)
    {p : List V} (hp : Follows edge p) :
    |pathAccount u ρ p| ≤ M * geomSum R (Fintype.card V) := by
  exact pathAccount_bound_of_length_le (u := u) (ρ := ρ) hM hR hu hρ
    (follows_length_le_card_of_acyclic hacyc hp)

/-- **Uniform boundedness over all plays in a finite acyclic graph**, stated with an explicit
witness `C ≥ 0`. -/
theorem pathAccount_bounded_of_acyclic {V : Type*} [Fintype V]
    {edge : V → V → Prop} (hacyc : Acyclic edge)
    {u : V → ℝ} {ρ : V → V → ℝ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hu : ∀ v, |u v| ≤ M) (hρ : ∀ s t, |ρ s t| ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : List V, Follows edge p →
      |pathAccount u ρ p| ≤ C := by
  refine ⟨M * geomSum R (Fintype.card V), ?_, ?_⟩
  · refine mul_nonneg hM ?_
    rw [geomSum]
    exact Finset.sum_nonneg (fun j _ => pow_nonneg hR j)
  · intro p hp
    exact pathAccount_bound_of_acyclic hacyc hM hR hu hρ hp

/-- The geometric sum is at most `N * (max 1 R)^N` for `0 ≤ R`. -/
theorem geomSum_le_card_mul_max_one_pow {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    geomSum R N ≤ (N : ℝ) * (max 1 R) ^ N := by
  rw [geomSum]
  calc
    ∑ j ∈ Finset.range N, R ^ j ≤ ∑ j ∈ Finset.range N, (max 1 R) ^ N := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjN : j < N := Finset.mem_range.mp hj
      have h1 : R ^ j ≤ (max 1 R) ^ j :=
        pow_le_pow_left₀ hR (le_max_right 1 R) j
      have h2 : (max 1 R) ^ j ≤ (max 1 R) ^ N :=
        pow_le_pow_right₀ (le_max_left 1 R) (Nat.le_of_lt hjN)
      exact h1.trans h2
    _ = (N : ℝ) * (max 1 R) ^ N := by simp

/-- A version of the acyclic bound written without `geomSum`: the account is at most
`M * |V| * (max 1 R)^|V|` along every play in a finite acyclic graph. -/
theorem pathAccount_bound_of_acyclic_simple {V : Type*} [Fintype V]
    {edge : V → V → Prop} (hacyc : Acyclic edge)
    {u : V → ℝ} {ρ : V → V → ℝ} {M R : ℝ}
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hu : ∀ v, |u v| ≤ M) (hρ : ∀ s t, |ρ s t| ≤ R)
    {p : List V} (hp : Follows edge p) :
    |pathAccount u ρ p| ≤
      M * (Fintype.card V : ℝ) * (max 1 R) ^ Fintype.card V := by
  refine (pathAccount_bound_of_acyclic hacyc hM hR hu hρ hp).trans ?_
  have hg := geomSum_le_card_mul_max_one_pow hR (Fintype.card V)
  calc
    M * geomSum R (Fintype.card V)
        ≤ M * ((Fintype.card V : ℝ) * (max 1 R) ^ Fintype.card V) :=
          mul_le_mul_of_nonneg_left hg hM
    _ = M * (Fintype.card V : ℝ) * (max 1 R) ^ Fintype.card V := by ring

/-- A strict natural-valued rank on edges certifies acyclicity; this is the shape of the rank
laws used for finite hierarchies in the repository. -/
theorem acyclic_of_rank {V : Type*} {edge : V → V → Prop} {rank : V → ℕ}
    (hrank : ∀ s t, edge s t → rank t < rank s) : Acyclic edge := by
  have hpath : ∀ a b, Relation.TransGen edge a b → rank b < rank a := by
    intro a b hab
    induction hab with
    | single h => exact hrank _ _ h
    | tail _ hbc ih => exact lt_trans (hrank _ _ hbc) ih
  intro v hv
  exact lt_irrefl (rank v) (hpath v v hv)

end TwoRatesFinite

end SafeAgents
