import Mathlib

/-!
# The Hodge-index ladder (route D1)

The seed is the Goren–Oort divisor block on a quaternionic Shimura **surface** over the same totally real field
(Tian–Xiao Thm 4.3(3) with `d = 2`, `r = 1`): on a cuspidal `π`-part its intersection matrix is, up to a positive
diagonal congruence and a positive Petersson factor, `[[-2, T], [T, -2]]` with `T = a_𝔭(π) / N𝔭^{1/2}`.
The classes are primitive divisors (Hecke-orthogonal to the ample class), so the Hodge index theorem makes the
block negative semidefinite.  This file proves the purely algebraic steps:

* `seed_bound`        : a negative semidefinite seed `[[-2c, a], [a, -2c]]` (`c > 0`) has `|a| ≤ 2c`;
* `ramanujan_of_seed` : `α β = N > 0`, `α + β` real and `(α + β)^2 ≤ 4N` force `‖α‖^2 = ‖β‖^2 = N`;
* `equal_of_edge`     : on the edge `(α + β)^2 = 4N` one has `α = β` (excluded by the genericity condition (G));
* `ladder_g4`         : the seed bound with `|T| ≠ 2` makes the `g = 4` Goren–Oort Gram matrix of the fourfold
                        positive definite (Hodge standard conjecture on the `π`-part).

`G4`, `G4_quad`, `G4_posDef` are reproduced verbatim from `standard conjectures 2.0/lean/RamanujanHodge.lean`
(AHM II), so that this file compiles on its own.  No input depends on the Weil conjectures.
-/

open Matrix
open scoped ComplexOrder

namespace WeilD1

/-- **Seed bound.** If `-2c x² + 2a x y - 2c y² ≤ 0` for all real `x, y` and `c > 0`, then `|a| ≤ 2c`. -/
theorem seed_bound (c a : ℝ) (hc : 0 < c)
    (h : ∀ x y : ℝ, -2 * c * x ^ 2 + 2 * a * x * y - 2 * c * y ^ 2 ≤ 0) : |a| ≤ 2 * c := by
  have h1 := h 1 1
  have h2 := h 1 (-1)
  rw [abs_le]
  constructor <;> nlinarith

/-- Conversely, `|a| ≤ 2c` makes the seed negative semidefinite (the bound is exactly the Hodge index condition). -/
theorem seed_of_bound (c a : ℝ) (hc : 0 < c) (ha : |a| ≤ 2 * c) (x y : ℝ) :
    -2 * c * x ^ 2 + 2 * a * x * y - 2 * c * y ^ 2 ≤ 0 := by
  rcases abs_le.mp ha with ⟨h1, h2⟩
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y), mul_nonneg (by linarith : (0:ℝ) ≤ 2 * c - a) (sq_nonneg (x - y)),
    mul_nonneg (by linarith : (0:ℝ) ≤ 2 * c + a) (sq_nonneg (x + y))]

/-- **Ramanujan from the seed.** Real trace, product `N > 0`, trace squared at most `4N`: both roots have
squared modulus `N`. -/
theorem ramanujan_of_seed (α β : ℂ) (N : ℝ) (hN : 0 < N) (hprod : α * β = N)
    (hreal : (α + β).im = 0) (hbound : (α + β).re ^ 2 ≤ 4 * N) :
    Complex.normSq α = N ∧ Complex.normSq β = N := by
  obtain ⟨u, v⟩ := α
  obtain ⟨u', v'⟩ := β
  simp only [Complex.add_im, Complex.add_re] at hreal hbound
  have hv' : v' = -v := by linarith
  subst hv'
  have hre : u * u' - v * (-v) = N := by
    have := congrArg Complex.re hprod
    simpa [Complex.mul_re] using this
  have him : u * (-v) + v * u' = 0 := by
    have := congrArg Complex.im hprod
    simpa [Complex.mul_im] using this
  simp only [Complex.normSq_mk]
  -- v (u' - u) = 0
  have hfac : v * (u' - u) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hv | hu
  · -- real roots: then (u + u')^2 ≥ 4 u u' = 4N, so equality and u = u'
    subst hv
    have hprod' : u * u' = N := by linarith
    have hsq : (u - u') ^ 2 ≤ 0 := by nlinarith
    have huu : u = u' := by nlinarith [sq_nonneg (u - u')]
    subst huu
    constructor <;> nlinarith
  · have huu : u' = u := by linarith
    subst huu
    constructor <;> nlinarith

/-- **Edge case.** If moreover `(α + β)^2 = 4N` then `α = β`. -/
theorem equal_of_edge (α β : ℂ) (N : ℝ) (hprod : α * β = N) (hreal : (α + β).im = 0)
    (hedge : (α + β).re ^ 2 = 4 * N) : α = β := by
  obtain ⟨u, v⟩ := α
  obtain ⟨u', v'⟩ := β
  simp only [Complex.add_im, Complex.add_re] at hreal hedge
  have hv' : v' = -v := by linarith
  subst hv'
  have hre : u * u' - v * (-v) = N := by
    have := congrArg Complex.re hprod
    simpa [Complex.mul_re] using this
  have him : u * (-v) + v * u' = 0 := by
    have := congrArg Complex.im hprod
    simpa [Complex.mul_im] using this
  have hfac : v * (u' - u) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with hv | hu
  · subst hv
    have huu : u = u' := by nlinarith [sq_nonneg (u - u')]
    subst huu
    simp
  · have huu : u' = u := by linarith
    subst huu
    -- (2u)^2 = 4(u^2 + v^2) forces v = 0
    have hv0 : v = 0 := by nlinarith [sq_nonneg v]
    subst hv0
    simp

/-- The periodic Temperley–Lieb Gram matrix `(-2)^{m₀} T^{m_T}` for `g = 4`, `r = 2` (Tian–Xiao §3.2). The six
semi-meanders are listed in the order of `tools/tl_gram.py`. -/
def G4 (T : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![4, T, -2, T ^ 2, -2 * T, T;
     T, 4, -2 * T, T, -2, T ^ 2;
     -2, -2 * T, 4, -2, T, -2 * T;
     T ^ 2, T, -2, 4, -2 * T, T;
     -2 * T, -2, T, -2 * T, 4, -2;
     T, T ^ 2, -2 * T, T, -2, 4]

/-- The quadratic form of `G4` as a weighted sum of squares (LDLᵀ, `tools/tl_gram.py`). -/
theorem G4_quad (T : ℝ) (x : Fin 6 → ℝ) (h16 : T ^ 2 - 16 ≠ 0) (h2 : T ^ 2 + 2 ≠ 0) :
    x ⬝ᵥ (G4 T *ᵥ x) =
      4 * (x 0 + T / 4 * x 1 - 1 / 2 * x 2 + T ^ 2 / 4 * x 3 - T / 2 * x 4 + T / 4 * x 5) ^ 2
      + (16 - T ^ 2) / 4 * (x 1 + 6 * T / (T ^ 2 - 16) * x 2 + T * (T ^ 2 - 4) / (T ^ 2 - 16) * x 3
          - 2 * (T ^ 2 - 4) / (T ^ 2 - 16) * x 4 - 3 * T ^ 2 / (T ^ 2 - 16) * x 5) ^ 2
      + 12 * (4 - T ^ 2) / (16 - T ^ 2) * (x 2 + (T ^ 2 - 4) / 6 * x 3 - T / 4 * x 4 - T / 2 * x 5) ^ 2
      + (4 - T ^ 2) * (T ^ 2 + 2) / 3 * (x 3 - 3 * T / (2 * (T ^ 2 + 2)) * x 4) ^ 2
      + 3 * (4 - T ^ 2) / (2 * (T ^ 2 + 2)) * (x 4 - (T ^ 2 + 2) / 3 * x 5) ^ 2
      + (4 - T ^ 2) ^ 2 / 6 * x 5 ^ 2 := by
  have h16' : 16 - T ^ 2 ≠ 0 := fun h => h16 (by linarith)
  simp [G4, dotProduct, mulVec, Fin.sum_univ_six]
  field_simp
  ring

/-- **The Ramanujan–Hodge sign law for `g = 4`.** On the Ramanujan interval the Goren–Oort Gram matrix is
positive definite. -/
theorem G4_posDef (T : ℝ) (hT1 : -2 < T) (hT2 : T < 2) : (G4 T).PosDef := by
  have hT : T ^ 2 < 4 := by nlinarith
  have h16 : T ^ 2 - 16 ≠ 0 := by nlinarith
  have h2 : T ^ 2 + 2 ≠ 0 := by positivity
  refine PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [G4]
  · intro x hx
    rw [star_trivial, G4_quad T x h16 h2]
    have c1 : 0 < (16 - T ^ 2) / 4 := by apply div_pos <;> nlinarith
    have c2 : 0 < 12 * (4 - T ^ 2) / (16 - T ^ 2) := by apply div_pos <;> nlinarith
    have c3 : 0 < (4 - T ^ 2) * (T ^ 2 + 2) / 3 := by apply div_pos <;> nlinarith
    have c4 : 0 < 3 * (4 - T ^ 2) / (2 * (T ^ 2 + 2)) := by apply div_pos <;> nlinarith
    have c5 : 0 < (4 - T ^ 2) ^ 2 / 6 := by apply div_pos <;> nlinarith
    set y0 := x 0 + T / 4 * x 1 - 1 / 2 * x 2 + T ^ 2 / 4 * x 3 - T / 2 * x 4 + T / 4 * x 5 with hy0
    set y1 := x 1 + 6 * T / (T ^ 2 - 16) * x 2 + T * (T ^ 2 - 4) / (T ^ 2 - 16) * x 3
          - 2 * (T ^ 2 - 4) / (T ^ 2 - 16) * x 4 - 3 * T ^ 2 / (T ^ 2 - 16) * x 5 with hy1
    set y2 := x 2 + (T ^ 2 - 4) / 6 * x 3 - T / 4 * x 4 - T / 2 * x 5 with hy2
    set y3 := x 3 - 3 * T / (2 * (T ^ 2 + 2)) * x 4 with hy3
    set y4 := x 4 - (T ^ 2 + 2) / 3 * x 5 with hy4
    by_contra hle
    push Not at hle
    have q0 := sq_nonneg y0
    have q1 := mul_nonneg c1.le (sq_nonneg y1)
    have q2 := mul_nonneg c2.le (sq_nonneg y2)
    have q3 := mul_nonneg c3.le (sq_nonneg y3)
    have q4 := mul_nonneg c4.le (sq_nonneg y4)
    have q5 := mul_nonneg c5.le (sq_nonneg (x 5))
    have z : ∀ c y : ℝ, 0 < c → c * y ^ 2 = 0 → y = 0 := by
      intro c y hc h
      rcases mul_eq_zero.mp h with h | h
      · linarith
      · exact pow_eq_zero_iff two_ne_zero |>.mp h
    have e5 : x 5 = 0 := z _ _ c5 (by linarith)
    have e4' : y4 = 0 := z _ _ c4 (by linarith)
    have e3' : y3 = 0 := z _ _ c3 (by linarith)
    have e2' : y2 = 0 := z _ _ c2 (by linarith)
    have e1' : y1 = 0 := z _ _ c1 (by linarith)
    have e0' : y0 = 0 := z 4 _ (by norm_num) (by linarith)
    have e4 : x 4 = 0 := by rw [hy4, e5] at e4'; linarith
    have e3 : x 3 = 0 := by rw [hy3, e4] at e3'; linarith
    have e2 : x 2 = 0 := by rw [hy2, e3, e4, e5] at e2'; linarith
    have e1 : x 1 = 0 := by rw [hy1, e2, e3, e4, e5] at e1'; linarith
    have e0 : x 0 = 0 := by rw [hy0, e1, e2, e3, e4, e5] at e0'; linarith
    apply hx
    funext i
    fin_cases i <;> simp [e0, e1, e2, e3, e4, e5]

/-- **The ladder for `g = 4`.** The surface seed bound `|T| ≤ 2` (Hodge index) together with `|T| ≠ 2`
(genericity (G)) makes the fourfold's Goren–Oort Gram matrix positive definite. -/
theorem ladder_g4 (T : ℝ) (hseed : ∀ x y : ℝ, -2 * x ^ 2 + 2 * T * x * y - 2 * y ^ 2 ≤ 0)
    (hgen : |T| ≠ 2) : (G4 T).PosDef := by
  have hb := seed_bound 1 T one_pos (by simpa using hseed)
  have hlt : |T| < 2 := lt_of_le_of_ne (by simpa using hb) hgen
  rcases abs_lt.mp hlt with ⟨h1, h2⟩
  exact G4_posDef T h1 h2

/-- **Strictness from a pairing.** On a negative semidefinite plane, a vector that pairs nontrivially with some
other vector has strictly negative square (Cauchy–Schwarz). -/
theorem strict_of_pairing (A B C : ℝ) (h : ∀ s t : ℝ, s ^ 2 * A + 2 * s * t * C + t ^ 2 * B ≤ 0)
    (hC : C ≠ 0) : A < 0 := by
  have hA : A ≤ 0 := by simpa using h 1 0
  rcases lt_or_eq_of_le hA with hlt | heq
  · exact hlt
  · exfalso
    have := h ((1 - B) / (2 * C)) 1
    rw [heq] at this
    have key : 2 * ((1 - B) / (2 * C)) * 1 * C = 1 - B := by
      field_simp
    nlinarith [this, key]

/-- **Divisorial dissolution (cubic fourfolds).** Let `x, y` be primitive algebraic classes of codimension 2 on a
cubic fourfold and `α` the Beauville–Donagi correspondence to the Fano variety of lines, so that
`(αx)·(αy)·g² = -6 (x·y)`.  If the Hodge index theorem makes the divisor form `D·D'·g²` negative semidefinite on
the plane spanned by `αx, αy`, and `x·y ≠ 0`, then `x·x > 0`: the Hodge standard conjecture on `x`. -/
theorem divisorial_hsc (xx xy yy : ℝ)
    (hindex : ∀ s t : ℝ, s ^ 2 * (-6 * xx) + 2 * s * t * (-6 * xy) + t ^ 2 * (-6 * yy) ≤ 0)
    (hxy : xy ≠ 0) : 0 < xx := by
  have h := strict_of_pairing (-6 * xx) (-6 * yy) (-6 * xy) hindex (by
    intro h0; apply hxy; linarith)
  linarith

end WeilD1

#print axioms WeilD1.seed_bound
#print axioms WeilD1.seed_of_bound
#print axioms WeilD1.ramanujan_of_seed
#print axioms WeilD1.equal_of_edge
#print axioms WeilD1.ladder_g4
#print axioms WeilD1.strict_of_pairing
#print axioms WeilD1.divisorial_hsc

#print axioms WeilD1.G4_quad
#print axioms WeilD1.G4_posDef
