import Mathlib

/-!
# Theorem T★, the spectral square-root step (stage I hardening)

Setting of the special fibre.  `W` is the real span of numerical classes, `Q` the intersection form, `A` the
`Q`-self-adjoint operator of the algebraic correspondence `Γᵗ ∘ Γ - (t / h²) (Γᵗh ⊗ Γᵗh)`, `Z ⊆ W` an
`A`-stable subspace (algebraic classes are mapped to algebraic classes).  Characteristic zero, through the
specialization of cycles and of cohomology, gives a polynomial `P = ∏ (X - λ)` over a finite set of **negative**
reals with `P(A) = 0` (Hodge–Riemann on the generic fibre makes the generic `A` diagonalizable with negative
spectrum; the minimal polynomial is invariant under specialization).

* `interp_sqrt`        : a real polynomial `r` with `r(λ) = √(-λ)` on the nodes and `P ∣ r² + X`;
* `sq_eq_neg`          : `r(A)² = -A`;
* `isUnit_root`        : `r(A)` is invertible, with inverse a polynomial in `A`;
* `aeval_selfAdjoint`  : polynomials in a `Q`-self-adjoint operator are `Q`-self-adjoint;
* `aeval_stable`       : polynomials in `A` preserve `Z`;
* `spectral_transfer`  : if `Q(A w, w) ≤ 0` for every `w ∈ Z` (Hodge index on the target), then `Q(x, x) ≥ 0`
                         for every `x ∈ Z`.

No hypothesis on the signature of `Q` and no isometry is used.
-/

open Polynomial

namespace WeilTstar

/-- Lagrange interpolation of `√(-λ)` on a finite set of negative reals; `P = ∏ (X - λ)` divides `r² + X`. -/
theorem interp_sqrt (s : Finset ℝ) (hs : ∀ l ∈ s, l < 0) :
    ∃ r : ℝ[X], (∀ l ∈ s, r.eval l = Real.sqrt (-l)) ∧
      (∏ l ∈ s, (X - C l)) ∣ r ^ 2 + X := by
  classical
  set r : ℝ[X] := Lagrange.interpolate s id (fun l => Real.sqrt (-l)) with hr
  have hev : ∀ l ∈ s, r.eval l = Real.sqrt (-l) := by
    intro l hl
    have := Lagrange.eval_interpolate_at_node (s := s) (v := id) (fun l => Real.sqrt (-l))
      (Set.injOn_id _) hl
    simpa [hr] using this
  refine ⟨r, hev, ?_⟩
  -- every node is a root of r² + X
  have hroot : ∀ l ∈ s, (r ^ 2 + X).IsRoot l := by
    intro l hl
    rw [IsRoot.def, eval_add, eval_pow, eval_X, hev l hl, Real.sq_sqrt (by linarith [hs l hl])]
    ring
  by_cases h0 : r ^ 2 + X = 0
  · rw [h0]; exact dvd_zero _
  · have hle : s.val ≤ (r ^ 2 + X).roots := by
      rw [Multiset.le_iff_subset s.nodup]
      intro l hl
      exact (mem_roots h0).mpr (hroot l hl)
    have := (Multiset.prod_X_sub_C_dvd_iff_le_roots h0 s.val).mpr hle
    rw [Finset.prod_eq_multiset_prod]
    exact this

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- `r(A)² = -A` once `P(A) = 0` and `P ∣ r² + X`. -/
theorem sq_eq_neg (A : Module.End ℝ W) (P r : ℝ[X]) (hP : aeval A P = 0) (hdiv : P ∣ r ^ 2 + X) :
    aeval A r * aeval A r = -A := by
  obtain ⟨c, hc⟩ := hdiv
  have h := congrArg (aeval A) hc
  rw [aeval_mul, hP, zero_mul, map_add, map_pow, aeval_X] at h
  have : aeval A r ^ 2 = -A := by
    have h' : aeval A r ^ 2 + A = 0 := h
    exact eq_neg_of_add_eq_zero_left h'
  simpa [sq] using this

/-- `r(A)` is invertible when `r` is coprime to `P` and `P(A) = 0`; the inverse is a polynomial in `A`. -/
theorem isUnit_root (A : Module.End ℝ W) (P r : ℝ[X]) (hP : aeval A P = 0) (hcop : IsCoprime r P) :
    ∃ u : ℝ[X], aeval A u * aeval A r = 1 ∧ aeval A r * aeval A u = 1 := by
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨a, ?_, ?_⟩
  · have h := congrArg (aeval A) hab
    rw [map_add, aeval_mul, aeval_mul, hP, mul_zero, add_zero, map_one] at h
    exact h
  · have h := congrArg (aeval A) hab
    rw [map_add, aeval_mul, aeval_mul, hP, mul_zero, add_zero, map_one] at h
    rw [← aeval_mul, mul_comm, aeval_mul]
    exact h

/-- The interpolant is coprime to `P = ∏ (X - λ)` because it does not vanish at the nodes. -/
theorem coprime_interp (s : Finset ℝ) (r : ℝ[X]) (hr : ∀ l ∈ s, r.eval l ≠ 0) :
    IsCoprime r (∏ l ∈ s, (X - C l)) := by
  apply IsCoprime.prod_right
  intro l hl
  apply IsCoprime.symm
  rw [(irreducible_X_sub_C l).coprime_iff_not_dvd, dvd_iff_isRoot]
  exact hr l hl

/-- Polynomials in a `Q`-self-adjoint operator are `Q`-self-adjoint. -/
theorem aeval_selfAdjoint (Q : LinearMap.BilinForm ℝ W) (A : Module.End ℝ W)
    (hA : ∀ x y, Q (A x) y = Q x (A y)) (p : ℝ[X]) : ∀ x y, Q (aeval A p x) y = Q x (aeval A p y) := by
  have hpow : ∀ n : ℕ, ∀ x y, Q ((A ^ n) x) y = Q x ((A ^ n) y) := by
    intro n
    induction n with
    | zero => intro x y; simp
    | succ n ih =>
      intro x y
      rw [pow_succ', Module.End.mul_apply, hA, ih, ← Module.End.mul_apply, ← pow_succ', pow_succ,
        Module.End.mul_apply]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro x y
    simp only [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    intro x y
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    rw [hpow]

/-- Polynomials in `A` preserve an `A`-stable subspace. -/
theorem aeval_stable (A : Module.End ℝ W) (Z : Submodule ℝ W) (hZ : ∀ z ∈ Z, A z ∈ Z) (p : ℝ[X]) :
    ∀ z ∈ Z, aeval A p z ∈ Z := by
  have hpow : ∀ n : ℕ, ∀ z ∈ Z, (A ^ n) z ∈ Z := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hz
    | succ n ih =>
      intro z hz
      rw [pow_succ, Module.End.mul_apply]
      exact ih _ (hZ z hz)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro z hz
    simp only [map_add, LinearMap.add_apply]
    exact Z.add_mem (hp z hz) (hq z hz)
  | monomial n a =>
    intro z hz
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact Z.smul_mem a (hpow n z hz)

/-- **Spectral transfer (T★).**  Let `A` be `Q`-self-adjoint and annihilated by `∏ (X - λ)` over a finite set of
negative reals, and `Z` an `A`-stable subspace.  If `Q(A w, w) ≤ 0` on `Z`, then `Q(x, x) ≥ 0` on `Z`. -/
theorem spectral_transfer (Q : LinearMap.BilinForm ℝ W) (A : Module.End ℝ W)
    (hA : ∀ x y, Q (A x) y = Q x (A y)) (s : Finset ℝ) (hs : ∀ l ∈ s, l < 0)
    (hP : aeval A (∏ l ∈ s, (X - C l)) = 0) (Z : Submodule ℝ W) (hZ : ∀ z ∈ Z, A z ∈ Z)
    (hB : ∀ w ∈ Z, Q (A w) w ≤ 0) : ∀ x ∈ Z, 0 ≤ Q x x := by
  obtain ⟨r, hev, hdiv⟩ := interp_sqrt s hs
  have hne : ∀ l ∈ s, r.eval l ≠ 0 := by
    intro l hl
    rw [hev l hl]
    exact ne_of_gt (Real.sqrt_pos.mpr (by linarith [hs l hl]))
  obtain ⟨u, hu1, hu2⟩ := isUnit_root A _ r hP (coprime_interp s r hne)
  have hsq := sq_eq_neg A _ r hP hdiv
  have hRsa := aeval_selfAdjoint Q A hA r
  intro x hx
  set w := aeval A u x with hw
  have hwZ : w ∈ Z := aeval_stable A Z hZ u x hx
  have hxR : aeval A r w = x := by
    rw [hw, ← Module.End.mul_apply, hu2, Module.End.one_apply]
  have key : Q x x = -Q (A w) w := by
    calc Q x x = Q (aeval A r w) (aeval A r w) := by rw [hxR]
      _ = Q (aeval A r (aeval A r w)) w := (hRsa _ _).symm
      _ = Q ((aeval A r * aeval A r) w) w := by rw [Module.End.mul_apply]
      _ = Q ((-A) w) w := by rw [hsq]
      _ = -Q (A w) w := by simp
  rw [key]
  linarith [hB w hwZ]

/-- **Bloch–Srinivas injectivity.** If `g ∘ f = N • id` with `N ≠ 0`, then `f` is injective. -/
theorem injective_of_factor {V U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup U] [Module ℝ U]
    (f : V →ₗ[ℝ] U) (g : U →ₗ[ℝ] V) (N : ℝ) (hN : N ≠ 0) (hgf : ∀ x, g (f x) = N • x) :
    Function.Injective f := by
  intro x y hxy
  have h1 := hgf x
  have h2 := hgf y
  rw [hxy] at h1
  have : N • x = N • y := by rw [← h1, h2]
  exact smul_right_injective V hN this

end WeilTstar

#print axioms WeilTstar.interp_sqrt
#print axioms WeilTstar.sq_eq_neg
#print axioms WeilTstar.isUnit_root
#print axioms WeilTstar.coprime_interp
#print axioms WeilTstar.aeval_selfAdjoint
#print axioms WeilTstar.aeval_stable
#print axioms WeilTstar.spectral_transfer
#print axioms WeilTstar.injective_of_factor

