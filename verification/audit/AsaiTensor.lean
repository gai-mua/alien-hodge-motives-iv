import Mathlib

/-!
# The tensor identity behind the split-prime Asai test (stage III, Galois side)

For unit-circle normalized Frobenius pairs `{u, u⁻¹}` and `{v, v⁻¹}` with traces `a = u + u⁻¹`, `b = v + v⁻¹`,
the tensor product has eigenvalues `uv, u v⁻¹, u⁻¹ v, u⁻¹ v⁻¹`; its palindromic characteristic polynomial
`x⁴ - e₁ x³ + e₂ x² - e₁ x + 1` has `e₁ = a b` and `e₂ = a² + b² - 2`.
-/

namespace WeilAsai

variable {K : Type*} [Field K]

theorem tensor_e1 (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    (u * v + (u * v)⁻¹) + (u * v⁻¹ + (u * v⁻¹)⁻¹) = (u + u⁻¹) * (v + v⁻¹) := by
  field_simp
  ring

theorem tensor_e2 (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) :
    2 + (u * v + (u * v)⁻¹) * (u * v⁻¹ + (u * v⁻¹)⁻¹) = (u + u⁻¹) ^ 2 + (v + v⁻¹) ^ 2 - 2 := by
  field_simp
  ring

/-- The characteristic polynomial of the tensor product, as a product of the two palindromic quadratics. -/
theorem tensor_charpoly (s1 s2 X : K) :
    (X ^ 2 - s1 * X + 1) * (X ^ 2 - s2 * X + 1)
      = X ^ 4 - (s1 + s2) * X ^ 3 + (2 + s1 * s2) * X ^ 2 - (s1 + s2) * X + 1 := by
  ring

/-- Recovering the Hecke pair: `(A + A')² = S₂ + 2P` and `(A - A')² = S₂ - 2P`. -/
theorem pair_recovery (A A' : K) :
    (A + A') ^ 2 = (A ^ 2 + A' ^ 2) + 2 * (A * A') ∧ (A - A') ^ 2 = (A ^ 2 + A' ^ 2) - 2 * (A * A') := by
  constructor <;> ring

end WeilAsai

#print axioms WeilAsai.tensor_e1
#print axioms WeilAsai.tensor_e2
#print axioms WeilAsai.tensor_charpoly
#print axioms WeilAsai.pair_recovery

