/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.Block

open Polynomial UniqueFactorizationMonoid Filter Real
noncomputable section

namespace Mahler

variable {n k u : ℕ} {S : Finset ℕ}

/-- The entire cost of the block of length k with support in the primes S. -/
def blockCost (k : ℕ) (S : Finset ℕ) : ℝ :=
  max 8 (max (log (k + 1).factorial) (∑ p ∈ S, log (p : ℝ)))

/-- Explicit form of Erdős's displayed bound (15), with S allowed to vary. -/
theorem effective15 (hk : 0 < k) (hn : 2 ≤ n) (hu : 1 ≤ u)
    (hS : ∀ p ∈ S, Nat.Prime p)
    (large : threshold k u * blockCost k S ≤ log n) :
    (primePart S (block n k) : ℝ) < (n : ℝ) ^ (1 + 1 / (u : ℝ)) := by
  have hf : 0 < (linearBlock forward k).natDegree := by simpa [degree_block] using hk
  have inj : Function.Injective forward := by
    intro i j h
    simpa [forward] using h
  have nz : (linearBlock forward k).eval (n : ℤ) ≠ 0 := by
    rw [eval_forward]
    exact_mod_cast (block_pos n k).ne'
  have len := log_le_log (length_pos hf) (length_forward k)
  have bound := primePart_bound hf (separable_block inj k) hn hu hS nz
    (by rw [degree_block]
        exact le_trans (mul_le_mul_of_nonneg_left
          (max_le_max_left _ (max_le_max_right _ len)) (by positivity)) large)
  simpa only [eval_forward, Int.natAbs_natCast] using bound

/-- An explicit reciprocal error at every sufficiently large n, tending to zero. -/
theorem vanishing15 (hk : 0 < k) (hS : ∀ p ∈ S, Nat.Prime p) :
    Tendsto (fun n ↦ 1 / (precision k (blockCost k S) n : ℝ)) atTop (nhds 0) ∧
    ∀ᶠ n : ℕ in atTop, (primePart S (block n k) : ℝ) <
      (n : ℝ) ^ (1 + 1 / (precision k (blockCost k S) n : ℝ)) := by
  refine ⟨error_tendsto .., ?_⟩
  have grow : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, grow.eventually (eventually_ge_atTop
    (threshold k 1 * blockCost k S))] with n hn h
  obtain ⟨hu, large⟩ := precision_spec (by omega : 1 ≤ n) h
  exact effective15 hk hn hu hS large

/-- Explicit cutoff for every prescribed positive exponent increment. -/
theorem epsilon15 (hk : 0 < k) (hn : 2 ≤ n) (hS : ∀ p ∈ S, Nat.Prime p)
    {ε : ℝ} (he : 0 < ε)
    (large : threshold k ⌈1 / ε⌉₊ * blockCost k S ≤ log n) :
    (primePart S (block n k) : ℝ) < (n : ℝ) ^ (1 + ε) := by
  have hu : 0 < ⌈1 / ε⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have small : 1 / (⌈1 / ε⌉₊ : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact (div_le_iff₀ he).1 (Nat.le_ceil _)
  exact (effective15 hk hn hu hS large).trans_le
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
      (add_le_add_right small _))

/-- The factor used in Erdős problem 684, with multiplicities. -/
def smallPrimePart (n k : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE k, p ^ ((n.choose k).factorization p)

theorem smallPrimePart_radical (n k : ℕ) :
    radical (smallPrimePart n k) ∣ k.factorial := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_dvd_iff (Nat.factorial_ne_zero k)]
  intro p hp
  have hS : ∀ q ∈ Nat.primesLE k, Nat.Prime q := fun _ h ↦ (Nat.mem_primesLE.1 h).2
  obtain ⟨le, pp⟩ := Nat.mem_primesLE.1 (primePart_support hS (n.choose k) hp)
  exact Nat.mem_primeFactors.2 ⟨pp, pp.dvd_factorial.2 le, Nat.factorial_ne_zero k⟩

/-- Every k in the explicit initial range fails the test in problem 684. -/
theorem binomial684 (hk : 0 < k) (hn : 2 ≤ n) (hkn : k ≤ n)
    (large : threshold k 1 * max 8 (log k.factorial) ≤ log n) :
    smallPrimePart n k < n ^ 2 := by
  have hf : 0 < (linearBlock backward k).natDegree := by simpa [degree_block] using hk
  have inj : Function.Injective backward := by
    intro i j h
    simpa [backward] using h
  have hS : ∀ q ∈ Nat.primesLE k, Nat.Prime q := fun _ h ↦ (Nat.mem_primesLE.1 h).2
  have pos : 0 < smallPrimePart n k := primePart_pos hS _
  have nz : (linearBlock backward k).eval (n : ℤ) ≠ 0 := by
    rw [eval_backward hkn]
    exact_mod_cast (mul_pos (Nat.factorial_pos k) (Nat.choose_pos hkn)).ne'
  have dvd : (smallPrimePart n k : ℤ) ∣ (linearBlock backward k).eval (n : ℤ) := by
    rw [eval_backward hkn, Int.natCast_dvd_natCast]
    exact dvd_mul_of_dvd_right (primePart_dvd _ _) _
  have len := log_le_log (length_pos hf) (length_backward k)
  have rad := log_natCast_le_log_natCast
    (Nat.le_of_dvd (Nat.factorial_pos k) (smallPrimePart_radical n k))
  have bound := divisor_bound hf (separable_block inj k) hn pos le_rfl nz dvd
    (by rw [degree_block]
        exact le_trans (mul_le_mul_of_nonneg_left
          (max_le_max_left _ (max_le len rad)) (by positivity)) large)
  norm_num [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num] at bound
  exact_mod_cast bound

end Mahler
