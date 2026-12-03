import Mathlib

/-!
# Divisorial dissolution (K1) and the Picard seed (K3)

**K1, cubic fourfolds and K3^[2]-type fourfolds.**  On a fourfold whose `H⁴` is `Sym² H²` with the Fujiki form
`(ab)·(cd) = q(a,b) q(c,d) + q(a,c) q(b,d) + q(a,d) q(b,c)`, write a class as a `q`-self-adjoint operator `S` on
`H²`; then the form is `tr S · tr S' + 2 tr (S S')`.  Primitivity for the ample class `h` says `S h = (-tr S / 2) h`.
The Hodge index theorem for divisors makes `q` negative definite on `h^⊥ ∩ NS`, so on the Néron–Severi part `S`
splits as an eigenvalue `l` on `h` plus a symmetric operator on a definite space.  `trace_mul_self_symm`,
`trace_mul_self_nonneg`, `trace_mul_self_eq_zero` and `sym2_form_pos` are the algebraic core; `divisorial_hsc`
in `HodgeLadder.lean` is the core for cubic fourfolds.

**K3, Picard modular surfaces at an inert prime** (de Shalit–Goren).  The supersingular curves `Z_i` are Fermat
curves of degree `p + 1` with `Z_i² = -2p² - p + 1`, each through `p³ + 1` superspecial points, `p + 1` curves through
each point, meeting transversally.  With `B` the incidence matrix the intersection matrix is
`B Bᵀ - p (p+1)² · 1`.  The Hodge index theorem bounds every nontrivial eigenvalue of `B Bᵀ` by `p (p+1)²`, which is
the upper edge `(p^{3/2} + p^{1/2})²` of the tempered spectrum of the `(p³+1, p+1)`-biregular tree.
-/

open Matrix

namespace WeilK

section sym2

variable {n : Type*} [Fintype n]

/-- For a symmetric real matrix, `tr (S S)` is the sum of the squares of the entries. -/
theorem trace_mul_self_symm (S : Matrix n n ℝ) (hS : S.IsSymm) :
    (S * S).trace = ∑ i, ∑ j, S i j ^ 2 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have h : S j i = S i j := by
    have := congrFun (congrFun hS i) j
    simpa [Matrix.transpose_apply] using this
  rw [h]
  ring

theorem trace_mul_self_nonneg (S : Matrix n n ℝ) (hS : S.IsSymm) : 0 ≤ (S * S).trace := by
  rw [trace_mul_self_symm S hS]
  positivity

theorem trace_mul_self_eq_zero (S : Matrix n n ℝ) (hS : S.IsSymm) (h0 : (S * S).trace = 0) : S = 0 := by
  rw [trace_mul_self_symm S hS] at h0
  have hrow : ∀ i, ∑ j, S i j ^ 2 = 0 := by
    intro i
    have hnn : ∀ k ∈ (Finset.univ : Finset n), 0 ≤ ∑ j, S k j ^ 2 :=
      fun k _ => Finset.sum_nonneg (fun j _ => sq_nonneg (S k j))
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 i (Finset.mem_univ i)
  ext i j
  have hent :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (S i k))).mp (hrow i) j (Finset.mem_univ j)
  simpa using hent

/-- **The `Sym²` lemma (scalar form).**  `τ` is the total trace, `l` the eigenvalue on `h`, `X = tr (A_⊥²)` on the
definite part of Néron–Severi, `Y` the transcendental Rosati square.  Primitivity is `τ = -2 l`.  The Fujiki form is
`τ² + 2(l² + X) + 2Y`; it is nonnegative, and zero only if everything vanishes. -/
theorem sym2_form_pos (τ l X Y : ℝ) (hprim : τ = -2 * l) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    0 ≤ τ ^ 2 + 2 * (l ^ 2 + X) + 2 * Y ∧
      (τ ^ 2 + 2 * (l ^ 2 + X) + 2 * Y = 0 → τ = 0 ∧ l = 0 ∧ X = 0 ∧ Y = 0) := by
  refine ⟨by positivity, fun h => ?_⟩
  have hl : l = 0 := by nlinarith [sq_nonneg τ, sq_nonneg l]
  refine ⟨by rw [hprim, hl]; ring, hl, by nlinarith [sq_nonneg τ, sq_nonneg l],
    by nlinarith [sq_nonneg τ, sq_nonneg l]⟩

/-- The Fujiki form in operator language: for `S_ab = (a ⊗ b♭ + b ⊗ a♭)/2`, `tr S_ab = q(a,b)` and
`tr (S_ab S_cd) = (q(a,c) q(b,d) + q(a,d) q(b,c)) / 2`; hence `tr · tr + 2 tr(··)` is the Fujiki form. -/
theorem fujiki_operator (qab qcd qac qbd qad qbc : ℝ) :
    qab * qcd + 2 * ((qac * qbd + qad * qbc) / 2) = qab * qcd + qac * qbd + qad * qbc := by
  ring

end sym2

section picard

/-- Self-intersection of a supersingular Fermat curve, from the incidence data. -/
theorem picard_selfint (p : ℝ) : (p ^ 3 + 1) - p * (p + 1) ^ 2 = -2 * p ^ 2 - p + 1 := by ring

/-- Every row of the intersection matrix sums to `(p² - 1)²`, the degree `Z_i · Z` of the Hasse divisor. -/
theorem picard_rowsum (p : ℝ) : (-2 * p ^ 2 - p + 1) + (p ^ 3 + 1) * p = (p ^ 2 - 1) ^ 2 := by ring

/-- The Hodge index constant is the upper tempered edge of the `(p³+1, p+1)`-biregular tree. -/
theorem picard_edge (p : ℝ) (hp : 0 ≤ p) :
    (p * Real.sqrt p + Real.sqrt p) ^ 2 = p * (p + 1) ^ 2 := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp
  have : (p * Real.sqrt p + Real.sqrt p) ^ 2 = Real.sqrt p ^ 2 * (p + 1) ^ 2 := by ring
  rw [this, hs]

/-- The trivial eigenvalue `(p³+1)(p+1)` exceeds the Hodge index constant, so the supersingular incidence graph on
each connected component of the surface is connected. -/
theorem picard_trivial_gt (p : ℝ) (hp : 1 < p) : p * (p + 1) ^ 2 < (p ^ 3 + 1) * (p + 1) := by
  have h1 : 0 < p - 1 := by linarith
  have h2 : 0 < p + 1 := by linarith
  have h3 : 0 < (p - 1) * (p + 1) * (p + 1) := by positivity
  have h4 : 0 < p * ((p - 1) * (p + 1) * (p + 1)) := by positivity
  nlinarith [h3, h4]

/-- **Eigenvalue bound from the Hodge index theorem.** If `G - c·1` is nonpositive on an eigenvector `v ≠ 0` of
`G` with eigenvalue `μ`, then `μ ≤ c`. -/
theorem eig_le_of_hodge_index {m : Type*} [Fintype m] [DecidableEq m] (G : Matrix m m ℝ) (c μ : ℝ)
    (v : m → ℝ) (hv : v ≠ 0) (hGv : G.mulVec v = μ • v)
    (hneg : v ⬝ᵥ ((G - c • (1 : Matrix m m ℝ)).mulVec v) ≤ 0) : μ ≤ c := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hGv, ← sub_smul, dotProduct_smul,
    smul_eq_mul] at hneg
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  have hpos : 0 < v ⬝ᵥ v := by
    rcases lt_or_eq_of_le hnn with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hv
  by_contra hlt
  push Not at hlt
  have : 0 < (μ - c) * (v ⬝ᵥ v) := mul_pos (by linarith) hpos
  linarith

/-- **Tempered or negative.** If `t = z + z⁻¹` is real and `t ≤ 2`, then `z` lies on the unit circle or on the
negative real axis.  With `λ = q₁ + q₂ + √(q₁ q₂) t`, the bound `λ ≤ (√q₁ + √q₂)²` is `t ≤ 2`. -/
theorem tempered_or_negative (z : ℂ) (hz : z ≠ 0) (him : (z + z⁻¹).im = 0) (hle : (z + z⁻¹).re ≤ 2) :
    Complex.normSq z = 1 ∨ (z.im = 0 ∧ z.re < 0) := by
  have hr : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  rw [Complex.add_im, Complex.inv_im] at him
  rw [Complex.add_re, Complex.inv_re] at hle
  have hy : z.im * (Complex.normSq z - 1) = 0 := by
    field_simp at him
    linarith
  rcases mul_eq_zero.mp hy with h0 | h1
  · have hn : Complex.normSq z = z.re * z.re := by rw [Complex.normSq_apply, h0]; ring
    have hx : z.re ≠ 0 := by
      intro hx
      apply hz
      apply Complex.ext <;> simp [hx, h0]
    rcases lt_or_gt_of_ne hx with hneg | hposx
    · exact Or.inr ⟨h0, hneg⟩
    · left
      rw [hn] at hle ⊢
      have hq : z.re / (z.re * z.re) = 1 / z.re := by field_simp
      rw [hq] at hle
      have h3 : z.re * (z.re + 1 / z.re) ≤ z.re * 2 := mul_le_mul_of_nonneg_left hle hposx.le
      have h4 : z.re * (z.re + 1 / z.re) = z.re ^ 2 + 1 := by field_simp
      have hone : z.re = 1 := by nlinarith [sq_nonneg (z.re - 1)]
      rw [hone]
      ring
  · left
    linarith

end picard

end WeilK

#print axioms WeilK.trace_mul_self_symm
#print axioms WeilK.trace_mul_self_eq_zero
#print axioms WeilK.sym2_form_pos
#print axioms WeilK.fujiki_operator
#print axioms WeilK.picard_selfint
#print axioms WeilK.picard_rowsum
#print axioms WeilK.picard_edge
#print axioms WeilK.picard_trivial_gt
#print axioms WeilK.eig_le_of_hodge_index
#print axioms WeilK.tempered_or_negative

#print axioms WeilK.trace_mul_self_nonneg
