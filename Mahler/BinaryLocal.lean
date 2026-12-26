/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.Divisor
open NumberField Real Matrix Polynomial UniqueFactorizationMonoid Subspace
noncomputable section
namespace Mahler.Binary
/-!
Two charts allow either of the two coprime coordinates to be a unit at a prime.
The real place also detects smallness relative to the degree of the binary form.
-/

open IsDedekindDomain

variable {a b d k u : ℕ} {g : ℤ[X]} {Λ δ : ℝ}

def DividesAt (g : ℤ[X]) (a b d : ℕ) : Prop :=
  ∃ (j : ℕ) (z : ℤ), (b : ℚ)^j * aeval ((a : ℚ)/b) g = (d : ℚ) * z

structure Data (g : ℤ[X]) (a b d : ℕ) (Λ δ : ℝ) : Prop where
  degree : 0 < g.natDegree
  sep : (g.map (Int.castRingHom ℚ)).Separable
  apos : 0 < a
  order : a ≤ b
  large : 2 ≤ b
  coprime : a.Coprime b
  dpos : 0 < d
  eight : 8 ≤ Λ
  coeff : log (length g) ≤ Λ
  primes : log (radical d : ℕ) ≤ Λ
  delta : 0 ≤ δ
  local_one : DividesAt g a b d
  local_two : DividesAt g b a d
  real_small : |((aeval ((a : ℚ)/b) g : ℚ) : ℝ)| ≤ exp (Λ - δ)

abbrev FiniteSpot := HeightOneSpectrum (𝓞 ℚ)


theorem finite_nat (v : FiniteSpot) (n : ℕ) : (Place.finite v).abs (n : ℚ) ≤ 1 := by
  simpa using ((Place.finite v).abs).intCast_le_pow_arch (n : ℤ)

theorem finite_one (v : FiniteSpot) (hb : 0 < b) (h : ¬v.p ∣ b) :
    (Place.finite v).abs (b : ℚ) = 1 := by
  have hn : (Place.finite v).abs (b : ℚ) ≠ 0 := (((Place.finite v).abs).pos (by exact_mod_cast hb.ne')).ne'
  apply Real.log_injOn_pos (by exact lt_of_le_of_ne (((Place.finite v).abs).nonneg _) (Ne.symm hn))
    (show (0:ℝ) < 1 by norm_num)
  rw [Place.log_abs_finite, v.ord_natCast_of_not_dvd h]
  simp

theorem finite_ratio (v : FiniteSpot) (hb : 0 < b) (h : ¬v.p ∣ b) (a : ℕ) :
    (Place.finite v).abs ((a : ℚ)/b) ≤ 1 := by
  simpa [div_eq_mul_inv, finite_one v hb h] using finite_nat v a

theorem finite_gauss (v : FiniteSpot) (hb : 0 < b) (hd : 0 < d) (h : ¬v.p ∣ b)
    (div : DividesAt g a b d) :
    (Place.finite v).abs (aeval ((a : ℚ)/b) g * (d : ℚ)⁻¹) ≤ 1 := by
  obtain ⟨j,z,hz⟩ := div
  have zero : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have eq : (b : ℚ)^j * (aeval ((a : ℚ)/b) g * (d : ℚ)⁻¹) = z := by
    rw [← mul_assoc, hz, mul_comm (d : ℚ), mul_assoc, mul_inv_cancel₀ zero, mul_one]
  have val := congrArg (Place.finite v).abs eq
  rw [map_mul, map_pow, finite_one v hb h, one_pow, one_mul] at val
  rw [val]
  simpa using ((Place.finite v).abs).intCast_le_pow_arch z

theorem reduced_height (hb : 0 < b) (hab : a ≤ b) (cop : a.Coprime b) :
    absLogHeight₁ ((a : ℚ) / b) = log b := by
  have cop' : Nat.Coprime (a : ℤ).natAbs (b : ℤ).natAbs := by simpa
  have pos : 0 < (b : ℤ) := by exact_mod_cast hb
  have num : ((a : ℚ)/b).num = (a : ℤ) := by simpa using Rat.num_div_eq_of_coprime pos cop'
  have den : ((a : ℚ)/b).den = b := by
    apply Int.ofNat_injective
    simpa using Rat.den_div_eq_of_coprime pos cop'
  have eq := absLogHeight₁_ratCast (K:=ℚ) ((a : ℚ)/b)
  simpa [num, den, max_eq_right (Nat.cast_le.mpr hab : (a : ℝ) ≤ b)] using eq

namespace Data

variable (D : Data g a b d Λ δ)
include D

theorem bpos : 0 < b := D.apos.trans_le D.order
theorem hpos : 0 < log b := log_pos (by exact_mod_cast (show 1 < b from D.large))
theorem Lpos : 0 ≤ Λ := by linarith [D.eight]
theorem unit_a (v : FiniteSpot) (h : v.p ∣ b) : ¬v.p ∣ a := by
  intro ha
  have hd := Nat.dvd_gcd ha h
  rw [D.coprime.gcd_eq_one] at hd
  exact v.prime_p.not_dvd_one hd

end Data

end Mahler.Binary
