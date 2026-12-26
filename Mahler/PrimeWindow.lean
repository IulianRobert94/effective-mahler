/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.Applications
import Mathlib.NumberTheory.Chebyshev

open Polynomial UniqueFactorizationMonoid Filter Real
noncomputable section

namespace Mahler

variable {n k B : ℕ}

/-- The complete contribution of all prime powers with prime base at most B. -/
def binomialPart (n k B : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE B, p ^ (n.choose k).factorization p

/-- An effective lower bound for every prime cutoff from Erdős's 1979 question B(n,k).
This formulation does not require the minimum to exist for small n or k. -/
theorem prime_window (hk : 0 < k) (hn : 2 ≤ n) (hkn : k ≤ n)
    (large : threshold k 1 * max 8 (log k.factorial) ≤ log n)
    (hit : n ^ 2 ≤ binomialPart n k B) :
    log n / (threshold k 1 * log 4) < B := by
  have pos : (0 : ℝ) < threshold k 1 :=
    by exact_mod_cast (show 0 < threshold k 1 from threshold_one k 1)
  have pl : 0 < log 4 := log_pos (by norm_num)
  rw [div_lt_iff₀ (mul_pos pos pl)]
  by_contra! h
  have hf : 0 < (linearBlock backward k).natDegree := by simpa [degree_block] using hk
  have inj : Function.Injective backward := by
    intro i j e
    simpa [backward] using e
  have hS : ∀ q ∈ Nat.primesLE B, Nat.Prime q := fun _ hq ↦ (Nat.mem_primesLE.1 hq).2
  have bp : 0 < binomialPart n k B := primePart_pos hS _
  have nz : (linearBlock backward k).eval (n : ℤ) ≠ 0 := by
    rw [eval_backward hkn]
    exact_mod_cast (mul_pos (Nat.factorial_pos k) (Nat.choose_pos hkn)).ne'
  have dvd : (binomialPart n k B : ℤ) ∣ (linearBlock backward k).eval (n : ℤ) := by
    rw [eval_backward hkn, Int.natCast_dvd_natCast]
    exact dvd_mul_of_dvd_right (primePart_dvd _ _) _
  have len := log_le_log (length_pos hf) (length_backward k)
  have rad : log (radical (binomialPart n k B) : ℕ) ≤ log 4 * B := by
    refine le_trans (log_radical_primePart hS _) ?_
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (by positivity)
  have access : threshold k 1 * max 8 (max (log (length (linearBlock backward k)))
      (log (radical (binomialPart n k B) : ℕ))) ≤ log n := by
    rw [mul_max_of_nonneg _ _ pos.le, mul_max_of_nonneg _ _ pos.le]
    rw [mul_max_of_nonneg _ _ pos.le, max_le_iff] at large
    exact max_le large.1 (max_le
      ((mul_le_mul_of_nonneg_left len pos.le).trans large.2)
      ((mul_le_mul_of_nonneg_left rad pos.le).trans (by linarith only [h])))
  have bound := divisor_bound hf (separable_block inj k) hn bp le_rfl nz dvd
    (by simpa only [degree_block] using access)
  norm_num [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num] at bound
  exact (not_lt_of_ge hit) (by exact_mod_cast bound)

/-- For each fixed k the prime cutoff is at least a constant times log n for all large n. -/
theorem eventually_prime_window (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ B : ℕ, n ^ 2 ≤ binomialPart n k B →
      log n / (threshold k 1 * log 4) < B := by
  have grow : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop k,
    grow.eventually (eventually_ge_atTop (threshold k 1 * max 8 (log k.factorial)))]
      with n hn hkn h
  exact fun _ ↦ prime_window hk hn hkn h

end Mahler
