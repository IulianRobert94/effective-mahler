/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.BinaryJoint
open NumberField Real Matrix Polynomial UniqueFactorizationMonoid Subspace
noncomputable section
namespace Mahler.Binary
variable {a b d k u : ℕ} {f r g U V : ℤ[X]} {Λ : ℝ} {M : ℤ}

private theorem clears (a b : ℕ) (f : ℤ[X]) :
    ∃ (j : ℕ) (z : ℤ), (b : ℚ)^j * aeval ((a : ℚ)/b) f = z := by
  by_cases hb : b = 0
  · exact ⟨1, 0, by simp [hb]⟩
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ i₁ i₂ =>
    obtain ⟨j,z,hz⟩ := i₁
    obtain ⟨l,w,hw⟩ := i₂
    refine ⟨j+l, b^l*z + b^j*w, ?_⟩
    rw [map_add, pow_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_pow,
      Int.cast_pow, Int.cast_natCast, ← hz, ← hw]
    ring
  | monomial n z =>
    refine ⟨n, z * a^n, ?_⟩
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_X, aeval_C, div_pow]
    push_cast
    have nd : (b:ℚ) ≠ 0 := by exact_mod_cast hb
    field_simp
    simp [mul_comm]

theorem divides_product (value : (b : ℚ)^k * aeval ((a : ℚ)/b) f = M)
    (hd : (d : ℤ) ∣ M) (mul : g = f * U) : DividesAt g a b d := by
  obtain ⟨w, hw⟩ := hd
  obtain ⟨j,z,hz⟩ := clears a b U
  refine ⟨k+j, w*z, ?_⟩
  rw [mul, map_mul, pow_add, mul_mul_mul_comm, value, hz, hw]
  push_cast
  ring

private theorem abs_eval_le (f : ℤ[X]) (x : ℚ) (hx : |(x : ℝ)| ≤ 1) :
    |((aeval x f : ℚ) : ℝ)| ≤ length f := by
  simp only [length, aeval_def, eval₂_eq_sum, sum_def, Rat.cast_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  apply Finset.sum_le_sum
  intro i _
  simp only [Rat.cast_mul, Rat.cast_pow, abs_mul, abs_pow, algebraMap_int_eq, eq_intCast,
    Rat.cast_intCast]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)

theorem length_lb (hf : f ≠ 0) : 1 ≤ length f := by
  have hn := leadingCoeff_ne_zero.mpr hf
  have h : (1:ℝ) ≤ |(f.coeff f.natDegree : ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |f.leadingCoeff| from Int.one_le_abs hn)
  exact h.trans (coeff_le_length _ _)

def cost (f g U : ℤ[X]) (d : ℕ) : ℝ :=
  max 8 (max (log (radical d : ℕ)) (max (log (length g)) (log (length f) + log (length U))))

/-- The two polynomials are the affine charts of a binary form.
The equations certify its value at the primitive pair. -/
structure Input (f r : ℤ[X]) (k a b : ℕ) (M : ℤ) : Prop where
  apos : 0 < a
  order : a ≤ b
  large : 2 ≤ b
  coprime : a.Coprime b
  nonzero : M ≠ 0
  affine : (b : ℚ)^k * aeval ((a : ℚ)/b) f = (M : ℚ)
  opposite : (a : ℚ)^k * aeval ((b : ℚ)/a) r = (M : ℚ)

namespace Input

variable (I : Input f r k a b M)
include I

theorem bpos : 0 < b := I.apos.trans_le I.order

theorem eval_le (U : ℤ[X]) :
    |((aeval ((a:ℚ)/b) U : ℚ) : ℝ)| ≤ length U := by
  apply abs_eval_le
  have hb : (0:ℝ) < b := by exact_mod_cast I.bpos
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, abs_of_nonneg (by positivity)]
  exact (div_le_one hb).mpr (Nat.cast_le.mpr I.order)

theorem abs_value :
    (b : ℝ)^k * |((aeval ((a : ℚ)/b) f : ℚ) : ℝ)| = |(M : ℝ)| := by
  have h := congrArg (fun x : ℚ ↦ |(x:ℝ)|) I.affine
  simpa [abs_mul, abs_pow] using h

local notation "h" => log (b : ℝ)
local notation "K" => log |(M : ℝ)|
local notation "δ" => ((k:ℝ)*h + log (length f) - K)

theorem Mpos : 0 < |(M : ℝ)| := abs_pos.mpr (by exact_mod_cast I.nonzero)
theorem fpos : 1 ≤ length f := by
  apply length_lb
  intro hf
  have hv := I.affine
  rw [hf, map_zero, mul_zero] at hv
  exact I.nonzero (by exact_mod_cast hv.symm)

theorem defect_nonneg : 0 ≤ δ := by
  have upper := I.abs_value.symm.le.trans (mul_le_mul_of_nonneg_left (I.eval_le f)
    (pow_nonneg (Nat.cast_nonneg b) k))
  have hl := log_le_log I.Mpos upper
  have hb : (0:ℝ) < b := by exact_mod_cast I.bpos
  rw [log_mul (pow_pos hb k).ne' (by linarith [I.fpos] : length f ≠ 0), log_pow] at hl
  exact sub_nonneg.mpr hl

theorem real_estimate (mul : g = f*U) (hU : U ≠ 0)
    (size : log (length f) + log (length U) ≤ Λ) :
    |((aeval ((a:ℚ)/b) g : ℚ) : ℝ)| ≤ exp (Λ-δ) := by
  have hp := I.Mpos
  have hb : (0:ℝ) < b := by exact_mod_cast I.bpos
  have harch : |((aeval ((a:ℚ)/b) f : ℚ) : ℝ)| = |(M:ℝ)| / (b:ℝ)^k :=
    (eq_div_iff (pow_ne_zero _ hb.ne')).mpr (by rw [mul_comm]; exact I.abs_value)
  rw [mul, map_mul, Rat.cast_mul, abs_mul, harch]
  calc
    _ ≤ |(M:ℝ)| / (b:ℝ)^k * length U :=
      mul_le_mul_of_nonneg_left (I.eval_le U) (by positivity)
    _ = exp (K - (k:ℝ)*h + log (length U)) := by
      rw [exp_add, exp_sub, exp_log hp, ← log_pow, exp_log (pow_pos hb k),
        exp_log (show 0 < length U by linarith [length_lb hU])]
    _ ≤ _ := exp_le_exp.mpr (by linarith)

end Input

end Mahler.Binary
