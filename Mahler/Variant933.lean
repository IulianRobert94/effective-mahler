/-
The definitions k, l and the final theorem statement follow Formal Conjectures,
FormalConjectures/ErdosProblems/933.lean. Copyright 2026 The Formal Conjectures Authors.
Proof by Iulian Robert Andrei with OpenAI Codex. Licensed under Apache 2.0.
-/
import Mahler.Applications

open Mahler Filter

namespace Erdos933

def k (n : ℕ) : ℕ := padicValNat 2 (n * (n + 1))
def l (n : ℕ) : ℕ := padicValNat 3 (n * (n + 1))

theorem prime_part_eq (n : ℕ) :
    primePart {2,3} (n * (n + 1)) = 2 ^ k n * 3 ^ l n := by
  simp only [primePart, Finset.prod_insert (show 2 ∉ ({3} : Finset ℕ) by decide),
    Finset.prod_singleton, Nat.factorization_def _ Nat.prime_two,
    Nat.factorization_def _ Nat.prime_three, k, l, Nat.padicValNat_def]

/-- The known Mahler upper bound in the catalogue. The main limsup is not claimed. -/
theorem erdos_933.variants.mahler :
    ∃ c : ℕ → ℝ, (c =o[atTop] (1 : ℕ → ℝ)) ∧
      ∀ᶠ n in atTop, ((2 ^ k n * 3 ^ l n : ℕ) : ℝ) < (n : ℝ) ^ (1 + c n) := by
  let Λ := max (8 : ℝ) (max (Real.log ((2 : ℕ).factorial : ℝ))
    (∑ p ∈ ({2,3} : Finset ℕ), Real.log (p : ℝ)))
  refine ⟨fun n ↦ 1 / (precision 2 Λ n : ℝ),
    (Asymptotics.isLittleO_one_iff ℝ).2 (error_tendsto 2 Λ), ?_⟩
  have grow : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, grow.eventually (eventually_ge_atTop
    (threshold 2 1 * Λ))] with n hn h
  obtain ⟨hu, large⟩ := precision_spec (by omega : 1 ≤ n) h
  let a : ℕ → ℤ := fun i ↦ -(i : ℤ)
  have ainj : Function.Injective a := by
    intro i j e
    simpa [a] using e
  have ae : (linearBlock a 2).eval (n : ℤ) = ↑(n * (n + 1) : ℕ) := by
    simp [linearBlock, a, Finset.prod_range_succ]
  have deg : 0 < (linearBlock a 2).natDegree := by rw [degree_block]; decide
  have nz : (linearBlock a 2).eval (n : ℤ) ≠ 0 := by rw [ae]; positivity
  have len : length (linearBlock a 2) ≤ ((2 : ℕ).factorial : ℝ) :=
    (length_block ..).trans_eq (by norm_num [Finset.prod_range_succ, a, Nat.factorial])
  have primes : ∀ p ∈ ({2,3} : Finset ℕ), Nat.Prime p := by simp [Nat.prime_two, Nat.prime_three]
  have bound := primePart_bound deg (separable_block ainj _) hn hu primes nz
    (by rw [degree_block]
        exact le_trans (mul_le_mul_of_nonneg_left
          (max_le_max_left _ (max_le_max_right _ (Real.log_le_log (length_pos deg) len)))
            (by positivity)) large)
  simpa only [ae, Int.natAbs_natCast, prime_part_eq] using bound

end Erdos933
