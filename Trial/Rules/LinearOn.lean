import Trial.Rules.HierPlay

/-!
# Linear systems on a finite set of situations (trial)

The numbers of the metric for plays in which situations recur solve linear systems: the number of a
situation is a given part plus a linear function of the numbers of the situations that may follow.
Let `F` be a finite set, and let `T` be linear and read a function on `F` only. Suppose that `T`
gives back only the function 0 on `F` (`LinearOn`).

* `LinearOn.exists_solution`: then `v = b + T v` has a solution on `F` for every `b`.
* `solution_continuous`: if `T` and `b` depend continuously on a parameter, so does the solution.

**Status**: every theorem is proved in Lean, with the standard axioms only.
-/

namespace SafeAgents.OpenHier

variable {S : Type} {F : Finset S}

/-- **A linear map on functions that reads them on a finite set only and gives back only 0 there.**

* `S`: the situations
* `F`: the finite set
* `T`: the map

The result is a proposition. -/
structure LinearOn (F : Finset S) (T : (S → ℝ) → S → ℝ) : Prop where
  /-- the map is linear

  * `c`, `f`, `g`, `s`: a number, two functions, and a situation of the set -/
  lin : ∀ (c : ℝ) (f g : S → ℝ), ∀ s ∈ F, T (fun s => c * f s + g s) s = c * T f s + T g s
  /-- only the values on the set are read

  * `f`, `g`: two functions that agree on the set -/
  loc : ∀ f g : S → ℝ, (∀ s ∈ F, f s = g s) → ∀ s ∈ F, T f s = T g s
  /-- only the function 0 is given back

  * `f`: a function that the map gives back on the set -/
  zero : ∀ f : S → ℝ, (∀ s ∈ F, f s = T f s) → ∀ s ∈ F, f s = 0

/-- A function on the finite set, with the value 0 elsewhere.

* `S`: the situations (implicit)
* `F`: the set
* `f`: the function on it
* `s`: any situation

The result is a number. -/
noncomputable def zeroOff (F : Finset S) (f : {s // s ∈ F} → ℝ) (s : S) : ℝ := by
  classical exact if h : s ∈ F then f ⟨s, h⟩ else 0

/-- on the set the extended function has the given values.

* `S`: the situations (implicit)
* `F`: an element of `Finset S`
* `f`, `s`, `h`: the function, and a situation of the set

The result is an equation. -/
theorem zeroOff_of (f : {s // s ∈ F} → ℝ) {s : S} (h : s ∈ F) : zeroOff F f s = f ⟨s, h⟩ :=
  dite_eq_left h

/-- **The system as a linear map on the functions on the finite set**: `v ↦ v − T v`.

* `S`: the situations (implicit)
* `F`: an element of `Finset S`
* `T`, `h`: the map and its laws

The result is a linear map. -/
noncomputable def LinearOn.map {T : (S → ℝ) → S → ℝ} (h : LinearOn F T) :
    ({s // s ∈ F} → ℝ) →ₗ[ℝ] ({s // s ∈ F} → ℝ) where
  toFun f i := f i - T (zeroOff F f) i.1
  map_add' f g := by
    funext i
    have e : T (zeroOff F (f + g)) i.1 = 1 * T (zeroOff F f) i.1 + T (zeroOff F g) i.1 := by
      rw [← h.lin 1 _ _ i.1 i.2]
      refine h.loc _ _ (fun s hs => ?_) i.1 i.2
      rw [zeroOff_of _ hs, zeroOff_of _ hs, zeroOff_of _ hs, one_mul]
      rfl
    show (f i + g i) - _ = (f i - _) + (g i - _)
    rw [e]
    ring
  map_smul' c f := by
    funext i
    have e0 : T (fun _ => 0) i.1 = 0 := by
      have := h.lin 1 (fun _ => 0) (fun _ => 0) i.1 i.2
      simp only [mul_zero, add_zero, one_mul] at this
      linarith
    have e : T (zeroOff F (c • f)) i.1 = c * T (zeroOff F f) i.1 + T (fun _ => 0) i.1 := by
      rw [← h.lin c _ _ i.1 i.2]
      refine h.loc _ _ (fun s hs => ?_) i.1 i.2
      rw [zeroOff_of _ hs, zeroOff_of _ hs, add_zero]
      rfl
    show c * f i - _ = c * (f i - _)
    rw [e, e0]
    ring

/-- **The system has at most one solution on the finite set.**

* `S`: the situations (implicit)
* `F`: an element of `Finset S`
* `T`, `h`: the map and its laws

The result is that `v ↦ v − T v` is injective. -/
theorem LinearOn.injective {T : (S → ℝ) → S → ℝ} (h : LinearOn F T) :
    Function.Injective h.map := by
  refine (injective_iff_map_eq_zero h.map).2 fun f hf => funext fun i => ?_
  have e := h.zero (zeroOff F f) (fun s hs => by
    have := congrFun hf ⟨s, hs⟩
    rw [zeroOff_of _ hs]
    exact sub_eq_zero.1 this) i.1 i.2
  rwa [zeroOff_of _ i.2] at e

/-- **The system has a solution for every given part.**

* `S`: the situations (implicit)
* `F`: an element of `Finset S`
* `T`, `h`: the map and its laws
* `b`: the given part

The result is that some function solves `v = b + T v` on the set. -/
theorem LinearOn.exists_solution {T : (S → ℝ) → S → ℝ} (h : LinearOn F T) (b : S → ℝ) :
    ∃ v : S → ℝ, ∀ s ∈ F, v s = b s + T v s := by
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.1 h.injective fun i => b i.1
  refine ⟨zeroOff F f, fun s hs => ?_⟩
  have := congrFun hf ⟨s, hs⟩
  rw [zeroOff_of _ hs]
  have e : f ⟨s, hs⟩ - T (zeroOff F f) s = b s := this
  linarith

/-- **The solution depends continuously on a parameter** if the system does.

* `S`: the situations (implicit)
* `[TopologicalSpace X]`: the topology of `X`
* `F`: an element of `Finset S`
* `s`: any situation
* `X`: the parameters
* `T`, `h`: a system for each parameter, and the laws
* `hc`: for each function the system is continuous in the parameter
* `b`, `v`, `hb`, `hv`: the given part, which is continuous in the parameter, and a solution for
  each parameter

The result is continuity in the parameter at each situation of the set. -/
theorem solution_continuous {X : Type} [TopologicalSpace X] {T : X → (S → ℝ) → S → ℝ}
    (h : ∀ x, LinearOn F (T x)) (hc : ∀ f, ∀ s ∈ F, Continuous fun x => T x f s)
    {b v : X → S → ℝ} (hb : ∀ s ∈ F, Continuous fun x => b x s)
    (hv : ∀ x, ∀ s ∈ F, v x s = b x s + T x (v x) s) :
    ∀ s ∈ F, Continuous fun x => v x s := by
  classical
  let A : X → Matrix {s // s ∈ F} {s // s ∈ F} ℝ := fun x => LinearMap.toMatrix' (h x).map
  have hA : Continuous A := continuous_matrix fun i j => by
    have e : ∀ x, A x i j = (Pi.single j 1 : {s // s ∈ F} → ℝ) i -
        T x (zeroOff F (Pi.single j 1)) i.1 := fun x => by
      rw [show A x = LinearMap.toMatrix' (h x).map from rfl, LinearMap.toMatrix'_apply]
      rfl
    exact (continuous_const.sub (hc _ i.1 i.2)).congr fun x => (e x).symm
  have hdet : ∀ x, (A x).det ≠ 0 := fun x h0 => by
    obtain ⟨f, hf, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [show A x = LinearMap.toMatrix' (h x).map from rfl, LinearMap.toMatrix'_mulVec] at e
    exact hf ((h x).injective (e.trans (map_zero _).symm))
  have hsol : ∀ x, (fun i : {s // s ∈ F} => v x i.1) =
      (A x)⁻¹.mulVec fun i => b x i.1 := fun x => by
    have e : (A x).mulVec (fun i => v x i.1) = fun i => b x i.1 := by
      rw [show A x = LinearMap.toMatrix' (h x).map from rfl, LinearMap.toMatrix'_mulVec]
      funext i
      show v x i.1 - T x (zeroOff F fun i => v x i.1) i.1 = b x i.1
      rw [(h x).loc _ (v x) (fun s hs => zeroOff_of _ hs) i.1 i.2, hv x i.1 i.2]
      ring
    rw [← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdet x)),
      Matrix.one_mulVec]
  have hinv : Continuous fun x => (A x)⁻¹ := by
    have e : (fun x => (A x)⁻¹) = fun x => (A x).det⁻¹ • (A x).adjugate := funext fun x => by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    exact (hA.matrix_det.inv₀ hdet).smul hA.matrix_adjugate
  have hall : Continuous fun x => (A x)⁻¹.mulVec fun i => b x i.1 :=
    hinv.matrix_mulVec (continuous_pi fun i => hb i.1 i.2)
  intro s hs
  exact ((continuous_apply (⟨s, hs⟩ : {s // s ∈ F})).comp hall).congr fun x =>
    (congrFun (hsol x) ⟨s, hs⟩).symm

end SafeAgents.OpenHier
