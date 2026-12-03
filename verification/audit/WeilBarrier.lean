import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The counting barrier

The positivity available from counting is a bound by the *degree* of a correspondence:
a self-adjoint operator has its spectrum in `[-d, d]` when the degree is `d`.  The Ramanujan
(Riemann hypothesis) bound is `2 * sqrt d`, strictly smaller than `d` for `d > 4`.  This file
records the elementary facts that make the gap formal and un-skippable.
-/

/-- The trivial bound `3` does not imply the Ramanujan bound `2 * sqrt 2`. -/
theorem counting_not_sharp : (3 : ℝ) > 2 * Real.sqrt 2 := by
  have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 2]

/-- For `q = 3`: trivial bound `q + 1 = 4`, Ramanujan bound `2 * sqrt 3 < 4`. -/
theorem bound_gap_q3 : (4 : ℝ) > 2 * Real.sqrt 3 := by
  have hsq : (2 * Real.sqrt 3) ^ 2 = 12 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith [Real.sqrt_nonneg 3]

/-- The all-ones `3 x 3` matrix is symmetric (hence self-adjoint for the standard form). -/
def J3 : Matrix (Fin 3) (Fin 3) ℝ := fun _ _ => 1

theorem J3_symm : J3 = Matrix.transpose J3 := by
  ext i j
  simp [J3]

/-- It fixes the constant vector with eigenvalue `3`, i.e. the "degree". -/
theorem J3_eigen :
    J3.mulVec (fun _ : Fin 3 => (1 : ℝ)) = (3 : ℝ) • (fun _ : Fin 3 => (1 : ℝ)) := by
  ext i
  simp [J3, Matrix.mulVec, dotProduct]

#print axioms counting_not_sharp
#print axioms bound_gap_q3
#print axioms J3_symm
#print axioms J3_eigen
