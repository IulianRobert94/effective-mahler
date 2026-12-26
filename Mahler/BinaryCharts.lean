/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.BinaryForm
import Mahler.PrimePart
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Localization.Integral
open NumberField Real Matrix Polynomial UniqueFactorizationMonoid Subspace
noncomputable section
namespace Mahler.Binary
open scoped nonZeroDivisors
open IsLocalization
private theorem integral_multiple (P : ℚ[X]) :
    ∃ (m:ℤ) (A:ℤ[X]), m ≠ 0 ∧ A.map (Int.castRingHom ℚ) = C (m:ℚ) * P := by
  obtain ⟨m, hm, eq⟩ := integerNormalization_spec ℤ⁰ P
  rw [← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul] at eq
  exact ⟨m, integerNormalization ℤ⁰ P, mem_nonZeroDivisors_iff_ne_zero.mp hm, eq⟩

private theorem join_rat (p q : ℚ[X]) (hp : p.Separable) (hq : q.Separable) :
    ∃ U V : ℚ[X], p * U = q * V ∧ (p * U).Separable := by
  let G := GCDMonoid.gcd p q
  have hn : G ≠ 0 := gcd_ne_zero_of_right hq.ne_zero
  have hpG : G * (p/G) = p := EuclideanDomain.mul_div_cancel' hn (gcd_dvd_left _ _)
  have hqG : G * (q/G) = q := EuclideanDomain.mul_div_cancel' hn (gcd_dvd_right _ _)
  have sep : (G * (q/G)).Separable := hqG.symm ▸ hq
  have s₁ := (IsRelPrime.of_squarefree_mul sep.squarefree).isCoprime
  have s₂ : IsCoprime (p/G) (q/G) := isCoprime_div_gcd_div_gcd hq.ne_zero
  have cop : IsCoprime p (q/G) := by
    have hmul := s₁.mul_left s₂
    rwa [hpG] at hmul
  refine ⟨q/G, p/G, ?_, hp.mul sep.of_mul_right cop⟩
  calc
    _ = G * (p/G) * (q/G) := by rw [hpG]
    _ = G * (q/G) * (p/G) := by ring
    _ = _ := by rw [hqG]

/-- Clear the denominators of both cofactors using the same scalar. This also covers
overlap between the original and reciprocal root sets. -/
theorem exists_charts {f r : ℤ[X]} (deg : 0 < f.natDegree)
    (hf : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : (r.map (Int.castRingHom ℚ)).Separable) :
    ∃ g U V : ℤ[X], Charts f r g U V := by
  obtain ⟨P,Q,eq,sep⟩ := join_rat _ _ hf hr
  obtain ⟨m,A,hm,hA⟩ := integral_multiple P
  obtain ⟨n,B,hn,hB⟩ := integral_multiple Q
  let U := C n * A
  let V := C m * B
  let g := f * U
  have first : g.map (Int.castRingHom ℚ) = C (m:ℚ) * C (n:ℚ) * (f.map (Int.castRingHom ℚ) * P) := by
    simp only [g, U, Polynomial.map_mul, Polynomial.map_C, hA, Int.coe_castRingHom]
    ring
  have hu : IsUnit (C (m:ℚ) * C (n:ℚ)) := by
    apply IsUnit.mul
    · exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast hm))
    · exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn))
  have sg : (g.map (Int.castRingHom ℚ)).Separable := by
    rw [first]
    exact sep.unit_mul hu
  have gn : g ≠ 0 := by
    intro hz
    exact sg.ne_zero (by rw [hz, Polynomial.map_zero])
  refine ⟨g,U,V,deg.trans_le (natDegree_le_of_dvd ⟨U, rfl⟩ gn),sg,rfl,?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int
  rw [first, eq]
  simp only [V, Polynomial.map_mul, Polynomial.map_C, hB, Int.coe_castRingHom]
  ring

theorem effective_binary {f r : ℤ[X]} (deg : 0 < f.natDegree)
    (hf : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : (r.map (Int.castRingHom ℚ)).Separable) :
    ∃ g U V : ℤ[X], Charts f r g U V ∧ ∀ {k u a b d : ℕ} {M : ℤ},
      Input f r k a b M → 3 ≤ k → 1 ≤ u → 0 < d → (d:ℤ) ∣ M →
      cutoff (k+g.natDegree) u * cost f g U d ≤ log b →
      (d:ℝ) < |(M:ℝ)| ^ ((2 + 1/(u:ℝ))/(k:ℝ)) := by
  obtain ⟨g,U,V,C⟩ := exists_charts deg hf hr
  exact ⟨g,U,V,C, fun I hk hu hd dv hL ↦ small_part C I hk hu hd dv hL⟩

/-- Effective version of the exponent 2/k for a changing set of primes.
The prescribed chart equations appear in Input. -/
theorem effective_prime_part {f r : ℤ[X]} (deg : 0 < f.natDegree)
    (hf : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : (r.map (Int.castRingHom ℚ)).Separable) :
    ∃ g U V : ℤ[X], Charts f r g U V ∧ ∀ {k u a b : ℕ} {M : ℤ} {S : Finset ℕ},
      Input f r k a b M → 3 ≤ k → 1 ≤ u → (∀ p ∈ S, Nat.Prime p) →
      cutoff (k+g.natDegree) u *
        max 8 (max (∑ p ∈ S, log (p:ℝ)) (max (log (length g))
          (log (length f) + log (length U)))) ≤ log b →
      (primePart S M.natAbs : ℝ) < |(M:ℝ)| ^ ((2 + 1/(u:ℝ))/(k:ℝ)) := by
  obtain ⟨g,U,V,C⟩ := exists_charts deg hf hr
  refine ⟨g,U,V,C,?_⟩
  intro k u a b M S I hk hu hS large
  refine small_part C I hk hu (primePart_pos hS _) (Int.natCast_dvd.mpr (primePart_dvd _ _)) ?_
  exact le_trans (mul_le_mul_of_nonneg_left
    (max_le_max_left _ (max_le_max_right _ (log_radical_primePart hS _))) (by positivity)) large

end Mahler.Binary
