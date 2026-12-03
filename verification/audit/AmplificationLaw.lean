import Mathlib

/-!
# The amplification law for the Hodge standard conjecture (route R1)

Let `Q` be the Hodge-type form on a space `Z` of primitive algebraic classes, of rank `n` and negative
index `s`.  On the `k`-fold product the classes `Z^{⊗k}` are primitive and carry a positive multiple of
`Q^{⊗k}`.  After diagonalising `Q` by a congruence, `Q^{⊗k}` is the diagonal form whose entries are the
products `∏ ε (f j)` of a sign vector `ε`.  This file proves, for an arbitrary sign vector:

* `neg_count_formula` : the number of negative entries is `(n^k - (n - 2s)^k)/2`;
* `hsc_of_amplified`  : for odd `k`, more than `(n^k + (n-2)^k)/2` positive entries force `s = 0`;
* `even_exception`    : for even `k` a negative definite form becomes positive definite, so the odd-`k`
                         hypothesis (or one positive vector) cannot be dropped;
* `mod4_neutral`      : the negative index at level `k` modulo 4 depends only on `s` modulo 4, so the
                         local (finite-place) information does not grow under amplification;
* `rosati_threshold`, `rosati_threshold_sharp` : at `k = 2` (the Kottwitz–Rosati form) a positive
                         vector and positivity on more than `(n-1)^2 + 1` directions force `s = 0`,
                         and this bound is attained at `s = 1`;
* `commutative_below_threshold` : a family of at most `n` positive directions never reaches that
                         threshold.

All statements depend only on the three standard axioms.
-/

open Finset

namespace WeilR1

/-- The sum over all `k`-tuples of the products of a weight vector is the `k`-th power of its sum. -/
theorem sum_prod_eq_pow {n : ℕ} (k : ℕ) (ε : Fin n → ℤ) :
    ∑ f : Fin k → Fin n, ∏ j, ε (f j) = (∑ i, ε i) ^ k :=
  (Fintype.sum_pow ε k).symm

/-- Products of signs are signs. -/
theorem prod_sign {n : ℕ} (k : ℕ) (ε : Fin n → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (f : Fin k → Fin n) : (∏ j, ε (f j)) = 1 ∨ (∏ j, ε (f j)) = -1 := by
  apply Finset.prod_induction (fun j => ε (f j)) (fun x : ℤ => x = 1 ∨ x = -1)
  · rintro a b (rfl | rfl) (rfl | rfl) <;> simp
  · simp
  · intro j _
    exact hε (f j)

/-- A sum of signs equals the number of terms minus twice the number of `-1`'s. -/
theorem sum_signs {α : Type*} [Fintype α] (g : α → ℤ) (hg : ∀ x, g x = 1 ∨ g x = -1) :
    ∑ x, g x = (Fintype.card α : ℤ) - 2 * ((univ.filter fun x => g x = -1).card : ℤ) := by
  have key : ∀ x, g x = 1 - 2 * (if g x = -1 then 1 else 0) := by
    intro x
    rcases hg x with h | h <;> simp [h]
  calc ∑ x, g x = ∑ x, (1 - 2 * (if g x = -1 then (1 : ℤ) else 0)) := by
        exact Finset.sum_congr rfl (fun x _ => key x)
    _ = (Fintype.card α : ℤ) - 2 * ((univ.filter fun x => g x = -1).card : ℤ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.card_filter]
        simp

/-- **Amplification law.** If `ε` has `s` entries equal to `-1`, the `k`-fold product form has exactly
`(n^k - (n-2s)^k)/2` negative diagonal entries. -/
theorem neg_count_formula {n : ℕ} (k : ℕ) (ε : Fin n → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    2 * (((univ : Finset (Fin k → Fin n)).filter fun f => (∏ j, ε (f j)) = -1).card : ℤ)
      = (n : ℤ) ^ k - ((n : ℤ) - 2 * ((univ.filter fun i => ε i = -1).card : ℤ)) ^ k := by
  have h1 := sum_signs (fun f : Fin k → Fin n => ∏ j, ε (f j)) (prod_sign k ε hε)
  have h2 := sum_signs ε hε
  rw [sum_prod_eq_pow] at h1
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at h1 h2
  rw [h2] at h1
  linarith

/-- For odd `k` and `1 ≤ s ≤ n`, the positive count `(n^k + (n-2s)^k)/2` is at most `(n^k + (n-2)^k)/2`. -/
theorem odd_threshold (n s : ℤ) (k : ℕ) (hk : Odd k) (hs : 1 ≤ s) :
    n ^ k + (n - 2 * s) ^ k ≤ n ^ k + (n - 2) ^ k := by
  have hmono := (Odd.strictMono_pow (R := ℤ) hk).monotone
  have : n - 2 * s ≤ n - 2 := by linarith
  linarith [hmono this]

/-- **Criterion.** For odd `k`: if the `k`-fold form has more than `(n^k + (n-2)^k)/2` positive entries,
then `s = 0`, i.e. the Hodge standard conjecture holds on `Z`. -/
theorem hsc_of_amplified (n s : ℤ) (k : ℕ) (hk : Odd k) (hs0 : 0 ≤ s)
    (h : n ^ k + (n - 2) ^ k < n ^ k + (n - 2 * s) ^ k) : s = 0 := by
  by_contra hne
  have hs : 1 ≤ s := by omega
  linarith [odd_threshold n s k hk hs]

/-- For even `k` a negative definite form (`s = n`) has no negative entries at level `k`. -/
theorem even_exception (n : ℤ) (k : ℕ) (hk : Even k) : n ^ k - (n - 2 * n) ^ k = 0 := by
  have : n - 2 * n = -n := by ring
  rw [this, hk.neg_pow]
  ring

/-- **Local neutrality.** Changing `s` by a multiple of 4 changes the level-`k` negative index by a
multiple of 4: the finite places see no more at level `k` than at level 1. -/
theorem mod4_neutral (n s t x y : ℤ) (k : ℕ)
    (hx : 2 * x = n ^ k - (n - 2 * s) ^ k) (hy : 2 * y = n ^ k - (n - 2 * (s + 4 * t)) ^ k) :
    x ≡ y [ZMOD 4] := by
  have hcong : (n - 2 * (s + 4 * t)) ≡ (n - 2 * s) [ZMOD 8] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨t, by ring⟩
  have hpow := (hcong.pow k)
  rw [Int.modEq_iff_dvd] at hpow
  obtain ⟨c, hc⟩ := hpow
  rw [Int.modEq_iff_dvd]
  exact ⟨c, by linarith⟩

/-- **Quantitative Kottwitz–Rosati.** At `k = 2`, with `1 ≤ s ≤ n - 1`, the positive count
`(n^2 + (n-2s)^2)/2` is at most `(n-1)^2 + 1`. -/
theorem rosati_threshold (n s : ℤ) (hs1 : 1 ≤ s) (hs2 : s ≤ n - 1) :
    n ^ 2 + (n - 2 * s) ^ 2 ≤ 2 * ((n - 1) ^ 2 + 1) := by
  nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hs2)]

/-- The bound is attained at `s = 1`. -/
theorem rosati_threshold_sharp (n : ℤ) : n ^ 2 + (n - 2 * 1) ^ 2 = 2 * ((n - 1) ^ 2 + 1) := by
  ring

/-- At most `n` positive directions (for example those of a commutative algebra of self-adjoint
correspondences) never exceed the `k = 2` threshold. -/
theorem commutative_below_threshold (n : ℤ) : n ≤ (n - 1) ^ 2 + 1 := by
  nlinarith [sq_nonneg (n - 1), sq_nonneg (n - 2), sq_nonneg (2 * n - 3)]

/-- The Hodge standard conjecture on `Z` passes to `Z^{⊗2}` (Mathlib's Kronecker positivity). -/
theorem posDef_tensor {m : Type*} [Fintype m] {Q : Matrix m m ℝ} (hQ : Q.PosDef) :
    (Matrix.kroneckerMap (fun a b => a * b) Q Q).PosDef :=
  hQ.kronecker hQ

/-- The tensor square of a diagonal form is the diagonal form of the products. -/
theorem diag_tensor {m : Type*} [DecidableEq m] (a : m → ℝ) :
    Matrix.kroneckerMap (fun x y => x * y) (Matrix.diagonal a) (Matrix.diagonal a)
      = Matrix.diagonal fun p : m × m => a p.1 * a p.2 :=
  Matrix.diagonal_kronecker_diagonal a a

/-- **Sign-blind bound.** An argument that produces positive directions for every form of rank `n`
having at least one positive vector (`0 ≤ s ≤ n - 1`) produces, at odd level `k`, at most
`(n^k + (2-n)^k)/2` of them (the case `s = n - 1`), which never exceeds the threshold
`(n^k + (n-2)^k)/2`.  Amplification can only help when the input distinguishes `s = 0` from `s ≥ 1`. -/
theorem sign_blind_bound (n : ℤ) (k : ℕ) (hk : Odd k) (hn : 2 ≤ n) :
    n ^ k + (n - 2 * (n - 1)) ^ k ≤ n ^ k + (n - 2) ^ k :=
  odd_threshold n (n - 1) k hk (by linarith)

end WeilR1

#print axioms WeilR1.neg_count_formula
#print axioms WeilR1.hsc_of_amplified
#print axioms WeilR1.even_exception
#print axioms WeilR1.mod4_neutral
#print axioms WeilR1.rosati_threshold
#print axioms WeilR1.commutative_below_threshold
#print axioms WeilR1.posDef_tensor
#print axioms WeilR1.sign_blind_bound

#print axioms WeilR1.sum_prod_eq_pow
#print axioms WeilR1.prod_sign
#print axioms WeilR1.sum_signs
#print axioms WeilR1.odd_threshold
#print axioms WeilR1.rosati_threshold_sharp
#print axioms WeilR1.diag_tensor
