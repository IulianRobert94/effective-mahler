/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset Real Filter
noncomputable section
namespace Mahler.Moving
/-!
Logarithmic weights from the prime powers in a factorial.
All cutoffs used later divide the endpoint, which avoids any rounding loss.
-/

def weight (t n : ℕ) : ℝ := ∑ p ∈ t.primesLE, (n.factorization p : ℝ) * log p

variable {p t k n : ℕ}

theorem weight_full (hn : 0 < n) (h : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ t) :
    weight t n = log n := by
  have sub : n.primeFactors ⊆ t.primesLE := by
    intro q hq
    obtain ⟨pq, dq, -⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_primesLE.mpr ⟨h q pq dq, pq⟩
  have main := congrArg (fun z : ℕ ↦ log (z : ℝ)) (Nat.prod_primeFactors_pow_factorization hn.ne')
  change log (n : ℝ) = log ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) at main
  rw [Nat.cast_prod, Real.log_prod (fun q hq ↦ by
    have := (Nat.mem_primeFactors.mp hq).1.pos
    positivity)] at main
  simp only [Nat.cast_pow, Real.log_pow] at main
  rw [main, weight]
  symm
  refine sum_subset sub fun q _ hq ↦ ?_
  have hz : n.factorization q = 0 := by
    simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hq
  simp [hz]

theorem weight_factorial (t : ℕ) : weight t t.factorial = log t.factorial :=
  weight_full (Nat.factorial_pos _) fun _ hp ↦ hp.dvd_factorial.mp

theorem weight_sum (t N : ℕ) :
    ∑ i ∈ range N, weight t (i+1) = weight t N.factorial := by
  unfold weight
  rw [sum_comm]
  apply sum_congr rfl
  intro p hp
  rw [← sum_mul, Nat.factorial_eq_prod_range_add_one,
    Nat.factorization_prod_apply (fun i _ ↦ Nat.succ_ne_zero i), Nat.cast_sum]

theorem log_factorial_ge (hn : 0 < n) :
    n * (log (n : ℝ) - 1) ≤ log n.factorial := by
  have h₁ := log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have h₂ := log_nonneg (show (1 : ℝ) ≤ 2 * π by linarith [Real.two_le_pi])
  linarith [Stirling.le_log_factorial_stirling hn.ne']

theorem log_factorial_le (n : ℕ) :
    log n.factorial ≤ n * log (n : ℝ) := by
  have step := log_le_log (by exact_mod_cast Nat.factorial_pos n : (0 : ℝ) < n.factorial)
    (show (n.factorial : ℝ) ≤ ((n ^ n : ℕ) : ℝ) from Nat.cast_le.mpr (Nat.factorial_le_pow n))
  simpa only [Nat.cast_pow, Real.log_pow] using step

theorem local_upper (hp : p.Prime) (hpt : p ≤ t) (k : ℕ) :
    (k * t).factorial.factorization p ≤
      k * (t.factorial.factorization p + 2 * Nat.log p t) := by
  have h₁ := (p.digits t).sum_le_length_nsmul (p - 1) fun _ hx ↦
    Nat.le_sub_one_of_lt (Nat.digits_lt_base hp.one_lt hx)
  rw [Nat.length_digits _ _ hp.one_lt (hp.pos.trans_le hpt).ne', smul_eq_mul] at h₁
  have h₂ : (p.digits t).sum ≤ 2 * Nat.log p t * (p - 1) :=
    h₁.trans (Nat.mul_le_mul_right _ (by have := Nat.log_pos hp.one_lt hpt; omega))
  have h₃ : t ≤ (p - 1) * (t.factorial.factorization p + 2 * Nat.log p t) := by
    rw [mul_add, Nat.sub_one_mul_factorization_factorial hp, mul_comm (p - 1)]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.sub_pos_of_lt hp.one_lt)
  rw [Nat.sub_one_mul_factorization_factorial hp, mul_left_comm (p - 1)]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left k h₃)

theorem weight_factorial_upper (k : ℕ) (ht : 0 < t) :
    weight t (k*t).factorial ≤ ((k*t : ℕ) : ℝ) * (log t + 14) := by
  have hψ : Chebyshev.psi (t : ℝ) ≤ 7 * t := by
    apply (Chebyshev.psi_le_const_mul_self (by positivity)).trans
    gcongr
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  calc
    _ ≤ ∑ p ∈ t.primesLE, (k : ℝ) *
        ((t.factorial.factorization p : ℝ) * log p + 2 * (Nat.log p t * log p)) := by
      refine sum_le_sum fun p hp ↦ ?_
      obtain ⟨hpt, pp⟩ := Nat.mem_primesLE.mp hp
      have h := local_upper pp hpt k
      have cast : ((k*t).factorial.factorization p : ℝ) ≤
          k * ((t.factorial.factorization p : ℝ) + 2 * (Nat.log p t : ℝ)) := by
        exact_mod_cast h
      have pos := log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast pp.pos)
      linarith only [mul_le_mul_of_nonneg_right cast pos]
    _ = k * (log t.factorial + 2 * Chebyshev.psi t) := by
      rw [← mul_sum, sum_add_distrib, ← mul_sum, ← Chebyshev.psi_eq_sum_mul_log_prime,
        ← weight_factorial]
      rfl
    _ ≤ _ := by
      rw [Nat.cast_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith [log_factorial_le t]) (by positivity)

theorem weight_factorial_lower (k : ℕ) (ht : 0 < t) :
    ((k*t : ℕ) : ℝ) * (log t - 1) ≤ weight t (k*t).factorial := by
  have dvd : t.factorial ^ k ∣ (k*t).factorial := by
    simpa using Nat.prod_factorial_dvd_factorial_sum (range k) (fun _ ↦ t)
  have hd := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.factorial_ne_zero t))
    (Nat.factorial_ne_zero _)).mpr dvd
  rw [Nat.factorization_pow] at hd
  rw [Nat.cast_mul, mul_assoc]
  apply (mul_le_mul_of_nonneg_left (log_factorial_ge ht) (Nat.cast_nonneg k)).trans
  rw [← weight_factorial, weight, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  have h : (k : ℝ) * (t.factorial.factorization p : ℝ) ≤
      ((k*t).factorial.factorization p : ℝ) := by
    have step : k * t.factorial.factorization p ≤ (k*t).factorial.factorization p := by
      simpa only [Finsupp.smul_apply, smul_eq_mul] using hd p
    exact_mod_cast step
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h
    (log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos))

end Mahler.Moving
