import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The positivity criterion for a Frobenius block

If a linear endomorphism `F` of a complex inner product space is a similarity of the Hermitian form
with real ratio `q ≥ 0`, then every eigenvalue `α` of `F` satisfies `‖α‖^2 = q`.

This is the abstract content of "RH ⇔ there is a definite Hermitian form making Frobenius unitary
up to `q^{w/2}`".  It is the only step of a Weil-type route that is pure finite-dimensional linear
algebra; everything geometric in a proof of the Weil conjectures is the *construction* of that form,
and it is exactly where the difficulty lies (see `H-GATES-AUDIT.md`).
-/

open Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A similarity of ratio `q` has eigenvalues of squared modulus `q`. -/
theorem spectrum_of_similarity (F : E →L[ℂ] E) (q : ℝ) (hq : 0 ≤ q)
    (hF : ∀ x y : E, inner ℂ (F x) (F y) = (q : ℂ) * inner ℂ x y)
    {v : E} (hv : v ≠ 0) {α : ℂ} (hα : F v = α • v) :
    ‖α‖ ^ 2 = q := by
  have h1 : inner ℂ (F v) (F v) = (q : ℂ) * inner ℂ v v := hF v v
  rw [hα] at h1
  rw [inner_smul_left, inner_smul_right] at h1
  have hvv : inner ℂ v v ≠ 0 := fun h => hv (inner_self_eq_zero.mp h)
  have hconj : (starRingEnd ℂ) α * α = ((normSq α : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj]
  rw [← mul_assoc, hconj] at h1
  have h3 : ((normSq α : ℝ) : ℂ) = (q : ℂ) := mul_right_cancel₀ hvv h1
  have h4 : normSq α = q := by exact_mod_cast h3
  rw [Complex.normSq_eq_norm_sq] at h4
  exact h4

/-- Spectral radius form of the criterion. -/
theorem norm_of_similarity (F : E →L[ℂ] E) (q : ℝ) (hq : 0 ≤ q)
    (hF : ∀ x y : E, inner ℂ (F x) (F y) = (q : ℂ) * inner ℂ x y)
    {v : E} (hv : v ≠ 0) {α : ℂ} (hα : F v = α • v) :
    ‖α‖ = Real.sqrt q := by
  have h := spectrum_of_similarity F q hq hF hv hα
  rw [← Real.sqrt_sq (norm_nonneg α), h]

#print axioms spectrum_of_similarity
#print axioms norm_of_similarity
