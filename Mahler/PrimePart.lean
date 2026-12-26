/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.Divisor

open Polynomial UniqueFactorizationMonoid Filter Real
noncomputable section

namespace Mahler

/-- The factor containing all powers of the primes belonging to S. -/
def primePart (S : Finset ℕ) (m : ℕ) : ℕ := ∏ p ∈ S, p ^ m.factorization p

variable {S : Finset ℕ} {m k n u : ℕ} {f : ℤ[X]} {Λ : ℝ}

theorem primePart_pos (hS : ∀ p ∈ S, Nat.Prime p) (m : ℕ) : 0 < primePart S m :=
  Finset.prod_pos fun p hp ↦ pow_pos (hS p hp).pos _

theorem primePart_dvd (S : Finset ℕ) (m : ℕ) : primePart S m ∣ m := by
  by_cases hm : m = 0
  · rw [hm]
    exact dvd_zero _
  have sub : ∏ p ∈ S ∩ m.primeFactors, p ^ m.factorization p = primePart S m := by
    refine Finset.prod_subset Finset.inter_subset_left fun p hp hnot ↦ ?_
    have h : p ∉ m.primeFactors := fun h ↦ hnot (Finset.mem_inter.2 ⟨hp, h⟩)
    have z : m.factorization p = 0 := by
      simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using h
    simp [z]
  rw [← sub]
  exact (Finset.prod_dvd_prod_of_subset _ _ (fun p ↦ p ^ m.factorization p)
    Finset.inter_subset_right).trans (Nat.prod_primeFactors_pow_factorization hm).symm.dvd

theorem primePart_support (hS : ∀ p ∈ S, Nat.Prime p) (m : ℕ) :
    (primePart S m).primeFactors ⊆ S := by
  intro p hp
  obtain ⟨pp, hpd, _⟩ := Nat.mem_primeFactors.1 hp
  obtain ⟨q, hq, hpq⟩ :=
    (pp.prime.dvd_finsetProd_iff (fun q ↦ q ^ m.factorization q)).1 hpd
  exact ((Nat.prime_dvd_prime_iff_eq pp (hS q hq)).1 (pp.dvd_of_dvd_pow hpq)).symm ▸ hq

theorem log_radical_primePart (hS : ∀ p ∈ S, Nat.Prime p) (m : ℕ) :
    log (radical (primePart S m) : ℕ) ≤ ∑ p ∈ S, log (p : ℝ) := by
  have pos : 0 < ∏ p ∈ S, p := Finset.prod_pos (fun p hp ↦ (hS p hp).pos)
  have dvd : radical (primePart S m) ∣ ∏ p ∈ S, p := by
    rw [Nat.radical_eq_prod_primeFactors]
    exact Finset.prod_dvd_prod_of_subset _ _ id (primePart_support hS m)
  have le := log_natCast_le_log_natCast (Nat.le_of_dvd pos dvd)
  rw [Nat.cast_prod, Real.log_prod (fun p hp ↦ by exact_mod_cast (hS p hp).ne_zero)] at le
  exact le

/-- The cost depends on the prime set, which may change between evaluations. -/
theorem primePart_bound (hf : 0 < f.natDegree) (sep : (f.map (Int.castRingHom ℚ)).Separable)
    (hn : 2 ≤ n) (hu : 1 ≤ u) (hS : ∀ p ∈ S, Nat.Prime p)
    (val : f.eval (n : ℤ) ≠ 0)
    (large : threshold f.natDegree u *
      max 8 (max (log (length f)) (∑ p ∈ S, log (p : ℝ))) ≤ log n) :
    (primePart S (f.eval (n : ℤ)).natAbs : ℝ) < (n : ℝ) ^ (1 + 1 / (u : ℝ)) := by
  apply divisor_bound hf sep hn (primePart_pos hS _) hu val (Int.natCast_dvd.2 (primePart_dvd _ _))
  exact le_trans (mul_le_mul_of_nonneg_left
    (max_le_max_left _ (max_le_max_left _ (log_radical_primePart hS _))) (by positivity)) large

/-- Largest admissible reciprocal error up to n, with the convention 0 if none works. -/
def precision (k : ℕ) (Λ : ℝ) (n : ℕ) : ℕ :=
  Nat.findGreatest (fun u ↦ threshold k u * Λ ≤ log n) n

theorem precision_spec (hk : 1 ≤ n) (large : threshold k 1 * Λ ≤ log n) :
    1 ≤ precision k Λ n ∧ threshold k (precision k Λ n) * Λ ≤ log n :=
  ⟨Nat.le_findGreatest hk large, Nat.findGreatest_spec (P := fun u ↦ threshold k u * Λ ≤ log n) hk large⟩

theorem precision_tendsto (k : ℕ) (Λ : ℝ) :
    Tendsto (precision k Λ) atTop atTop := by
  refine tendsto_atTop.2 fun u ↦ ?_
  have grow : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop u, grow.eventually (eventually_ge_atTop
    (threshold k u * Λ))] with n hn h
  exact Nat.le_findGreatest hn h

theorem error_tendsto (k : ℕ) (Λ : ℝ) :
    Tendsto (fun n ↦ 1 / (precision k Λ n : ℝ)) atTop (nhds 0) := by
  simpa only [one_div, Function.comp_def, Pi.inv_def] using
    (tendsto_natCast_atTop_atTop.comp (precision_tendsto k Λ) :
      Tendsto (fun n ↦ (precision k Λ n : ℝ)) atTop atTop).inv_tendsto_atTop

end Mahler
