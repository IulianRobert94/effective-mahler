/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.PrimePart

open Polynomial UniqueFactorizationMonoid Filter Real
noncomputable section

namespace Mahler

/-- Monic polynomial with prescribed consecutive or shifted roots. -/
def linearBlock (a : ℕ → ℤ) (k : ℕ) : ℤ[X] := ∏ i ∈ Finset.range k, (X - C (a i))

theorem degree_block (a : ℕ → ℤ) (k : ℕ) :
    (linearBlock a k).natDegree = k := by
  rw [linearBlock, natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (a i))]
  simp only [natDegree_X_sub_C, Finset.sum_const, nsmul_eq_mul, Finset.card_range, mul_one, Nat.cast_id]

theorem separable_block {a : ℕ → ℤ} (ha : Function.Injective a) (k : ℕ) :
    ((linearBlock a k).map (Int.castRingHom ℚ)).Separable := by
  simp only [linearBlock, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
  apply separable_prod_X_sub_C_iff'.2
  intro i _ j _ e
  exact ha ((Int.castRingHom ℚ).injective_int e)

private theorem length_eq_range (f : ℤ[X]) (k : ℕ) (hk : f.natDegree ≤ k) :
    length f = ∑ i ∈ Finset.range (k+1), |(f.coeff i : ℝ)| := by
  exact Finset.sum_subset (supp_subset_range_natDegree_succ.trans
    (Finset.range_mono (Nat.succ_le_succ hk))) (by simp +contextual)

theorem length_block (a : ℕ → ℤ) (k : ℕ) :
    length (linearBlock a k) ≤ ∏ i ∈ Finset.range k, (1 + |(a i : ℝ)|) := by
  induction k with
  | zero =>
    rw [length_eq_range _ 0 (degree_block a _).le]
    simp [linearBlock]
  | succ k ih =>
    let f := linearBlock a k
    have mul : linearBlock a (k + 1) = f * (X - C (a k)) := Finset.prod_range_succ _ _
    have bound : length (linearBlock a (k + 1)) ≤ length f + length f * |(a k : ℝ)| := by
      rw [length_eq_range _ (k + 1) (degree_block a _).le, mul, mul_sub]
      have first :
          ∑ i ∈ Finset.range (k + 1 + 1), |((f * X).coeff i : ℝ)| = length f := by
        rw [Finset.sum_range_succ', length_eq_range f k (degree_block a _).le]
        simp [coeff_mul_X]
      have second : ∑ i ∈ Finset.range (k + 1 + 1), |((f * C (a k)).coeff i : ℝ)| =
          length f * |(a k : ℝ)| := by
        rw [length_eq_range f (k + 1) (by rw [show f = _ from rfl, degree_block]; omega),
          Finset.sum_mul]
        simp [abs_mul]
      rw [← second, ← first]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [coeff_sub, Int.cast_sub]
        exact abs_sub _ _
    rw [Finset.prod_range_succ]
    refine bound.trans ?_
    simpa [f, mul_add] using mul_le_mul_of_nonneg_right ih
      (show 0 ≤ 1 + |(a k : ℝ)| by positivity)

def forward (i : ℕ) : ℤ := -((i : ℤ) + 1)
def backward (i : ℕ) : ℤ := i

theorem length_forward (k : ℕ) :
    length (linearBlock forward k) ≤ (k + 1).factorial := by
  refine (length_block forward k).trans_eq ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (k + 1)]
    unfold forward
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) + 1)]
    ring

theorem length_backward (k : ℕ) :
    length (linearBlock backward k) ≤ k.factorial := by
  refine (length_block backward k).trans_eq ?_
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    simp [backward]
    ring

/-- The block of k consecutive integers immediately after n. -/
def block (n k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (n + (i + 1))

theorem block_pos (n k : ℕ) : 0 < block n k :=
  Finset.prod_pos fun i _ ↦ by omega

theorem eval_forward (n k : ℕ) :
    (linearBlock forward k).eval (n : ℤ) = ↑(block n k) := by
  simp [linearBlock, eval_prod, forward, block]
  exact Finset.prod_congr rfl fun i _ ↦ by ring

theorem eval_backward {n k : ℕ} (hkn : k ≤ n) :
    (linearBlock backward k).eval (n : ℤ) = ↑(k.factorial * n.choose k) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod, linearBlock, eval_prod]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp [backward, Nat.cast_sub ((Finset.mem_range.1 hi).le.trans hkn)]

end Mahler
