import Mathlib

/-!
# Spectral positivity transfer (Theorem T): the linear-algebra core

`Q` is the intersection form on the middle cohomology of the special fibre, `B(x, y) = Q(A x, y)` the form
pulled back from the divisor form of an auxiliary variety by an algebraic correspondence, `Z` the subspace of
algebraic classes.  The char-0 input is that `P = -A` has a `Q`-self-adjoint square root `R` (a real polynomial
in `A`, hence preserving `Z ⊗ ℝ`).  Then positivity of `Q` on `Z` is *equivalent* to negativity of `B` on `Z`;
no isometry, no family and no monodromy are needed.

* `transfer_pos`  : `B ≤ 0` on `Z`  ⟹  `Q ≥ 0` on `Z`;
* `transfer_neg`  : `Q ≥ 0` on `Z`  ⟹  `B ≤ 0` on `Z` (the converse, so the criterion is sharp);
* `semidef_strict`: a positive semidefinite symmetric form is positive on every vector that pairs
                    nontrivially with some vector (Cauchy–Schwarz), giving definiteness modulo numerical equivalence.
-/

namespace WeilT

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Transfer.** Let `R` be `Q`-self-adjoint with a right inverse `S` (`R (S x) = x`), and suppose
`Q(A y, y) = -Q(R y, R y)` (i.e. `-A = R²`).  If `Q(A y, y) ≤ 0` for every `y` in a set `Z` stable under `S`,
then `Q(x, x) ≥ 0` for every `x ∈ Z`. -/
theorem transfer_pos (Q : LinearMap.BilinForm ℝ V) (A R S : V →ₗ[ℝ] V) (Z : Set V)
    (hRS : ∀ x, R (S x) = x) (hSZ : ∀ x ∈ Z, S x ∈ Z)
    (hsq : ∀ y, Q (A y) y = -Q (R y) (R y))
    (hB : ∀ y ∈ Z, Q (A y) y ≤ 0) : ∀ x ∈ Z, 0 ≤ Q x x := by
  intro x hx
  have h := hB (S x) (hSZ x hx)
  rw [hsq, hRS] at h
  linarith

/-- **Converse.** Under the same identity, `Q ≥ 0` on `R(Z)` gives `B ≤ 0` on `Z`. -/
theorem transfer_neg (Q : LinearMap.BilinForm ℝ V) (A R : V →ₗ[ℝ] V) (Z : Set V)
    (hRZ : ∀ x ∈ Z, R x ∈ Z) (hsq : ∀ y, Q (A y) y = -Q (R y) (R y))
    (hQ : ∀ x ∈ Z, 0 ≤ Q x x) : ∀ y ∈ Z, Q (A y) y ≤ 0 := by
  intro y hy
  rw [hsq]
  linarith [hQ (R y) (hRZ y hy)]

/-- **Strictness.** A positive semidefinite form on a plane is positive on `x` as soon as `x` pairs
nontrivially with some `y`. -/
theorem semidef_strict (qxx qxy qyy : ℝ)
    (h : ∀ s t : ℝ, 0 ≤ s ^ 2 * qxx + 2 * s * t * qxy + t ^ 2 * qyy) (hxy : qxy ≠ 0) : 0 < qxx := by
  have h0 : 0 ≤ qxx := by simpa using h 1 0
  rcases lt_or_eq_of_le h0 with hlt | heq
  · exact hlt
  · exfalso
    have key := h (-(1 + qyy) / (2 * qxy)) 1
    rw [← heq] at key
    have e : 2 * (-(1 + qyy) / (2 * qxy)) * 1 * qxy = -(1 + qyy) := by
      field_simp
    nlinarith [key, e]

/-- **Sign pattern** (Hodge–Riemann on both sides, characteristic zero).  On a Hodge component where `Q`
has sign `ε` and the pulled-back form has sign `-ε`, the comparison eigenvalue is negative. -/
theorem sign_pattern (q b a : ℝ) (hrel : b = a * q) (hopp : b * q < 0) : a < 0 := by
  rw [hrel] at hopp
  have hq2 : 0 < q * q := by
    rcases lt_or_gt_of_ne (show q ≠ 0 by intro h0; rw [h0] at hopp; simp at hopp) with h | h
    · nlinarith
    · nlinarith
  nlinarith

/-- **Hodge index with weight `t ≥ 1`.**  On the target, `D² g^{r-2} ≤ (D·g^{r-1})² / g^r` (Hodge index); then the
corrected form `B_t(D) = D² g^{r-2} - t (D·g^{r-1})² / g^r` is `≤ 0` for every `t ≥ 1`. -/
theorem hodge_index_t (a b c t : ℝ) (hc : 0 < c) (ht : 1 ≤ t) (hHI : a ≤ b ^ 2 / c) :
    a - t * (b ^ 2 / c) ≤ 0 := by
  have : 0 ≤ b ^ 2 / c := div_nonneg (sq_nonneg b) hc.le
  nlinarith

/-- **No kernel for `t > 1`** (characteristic zero, real `(2,2)` part).  Write `αx = k g + η`, `η` primitive with
`η² g^{r-2} = N ≤ 0` (Hodge–Riemann).  Then `B_t = k² G (1 - t) + N`, `G = g^r > 0`, is `< 0` unless `k = 0` and
`N = 0`. -/
theorem no_kernel_t (k G N t : ℝ) (hG : 0 < G) (ht : 1 < t) (hN : N ≤ 0) (h0 : k ^ 2 * G * (1 - t) + N = 0) :
    k = 0 ∧ N = 0 := by
  have h1 : k ^ 2 * G * (1 - t) ≤ 0 := by
    have : 0 ≤ k ^ 2 * G := by positivity
    nlinarith
  have hN0 : N = 0 := by linarith
  refine ⟨?_, hN0⟩
  have : k ^ 2 * G * (1 - t) = 0 := by linarith
  have hk2 : k ^ 2 = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact h'
      · linarith
    · linarith
  exact pow_eq_zero_iff two_ne_zero |>.mp hk2

/-- **Anchor count (hybrid of layer I and transfer).**  If the finite places give `s ≡ 0 (mod 4)` and a positive
definite subspace of dimension `m` with `m ≥ n - 3` is known, then `s = 0`. -/
theorem anchor_count (n m s : ℕ) (hmod : s % 4 = 0) (hle : s ≤ n - m) (hm : n - 3 ≤ m) (hmn : m ≤ n) : s = 0 := by
  omega

end WeilT

#print axioms WeilT.transfer_pos
#print axioms WeilT.transfer_neg
#print axioms WeilT.semidef_strict
#print axioms WeilT.sign_pattern
#print axioms WeilT.hodge_index_t
#print axioms WeilT.no_kernel_t
#print axioms WeilT.anchor_count

