/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.BinaryBox
open NumberField Real Matrix Polynomial UniqueFactorizationMonoid Subspace
noncomputable section
namespace Mahler.Binary
namespace Data

variable {a b d k u : ℕ} {g : ℤ[X]} {Λ δ : ℝ} (D : Data g a b d Λ δ)
include D

local notation "h" => log (b : ℝ)
local notation "J" => log (d : ℝ)
local notation "s" => (![h - (J+δ), 0] : Fin 2 → ℝ)
local notation "c" => (d : ℚ)⁻¹

theorem short : D.box.IsShort s (basis a b d) := by
  have bpos : (0 : ℝ) < b := by exact_mod_cast D.bpos
  have dpos : (0 : ℝ) < d := by exact_mod_cast D.dpos
  rintro (w | v)
  · have chart : D.box.chart (.infinite w) = true := rfl
    have sides : D.box.side (.infinite w) = ![Λ, δ] := by
      simp [box, posLog_eq_zero_iff, Nat.cast_inv_le_one]
    have firstBound : exp (Λ + (h - (J + δ))) = exp (Λ-δ) * (b * (d : ℝ)⁻¹) := by
      rw [show Λ + (h - (J + δ)) = (Λ - δ) + (h + -J) by ring,
        exp_add, exp_add h, exp_neg, exp_log bpos, exp_log dpos]
    have secondBound : exp (δ + (h - (J + δ))) = (b : ℝ) * (d : ℝ)⁻¹ := by
      rw [show δ + (h - (J + δ)) = h + -J by ring,
        exp_add, exp_neg, exp_log bpos, exp_log dpos]
    have arch := mul_le_mul_of_nonneg_right D.real_small
      (show 0 ≤ (b : ℝ) * (d : ℝ)⁻¹ by positivity)
    have one := Real.one_le_exp D.Lpos
    simp only [chart, sides, D.normal_forms]
    simp [Fin.forall_fin_two, abs_mul, firstBound, secondBound, one, exp_nonneg]
    exact ⟨by positivity, arch, by positivity⟩
  · have sides : D.box.side (.finite v) = ![0, log⁺ ((Place.finite v).abs c)] := by
      simp [box]
    let V := (Place.finite v).abs
    have low := le_exp_posLog (t := V c)
    have Vone := Real.one_le_exp (show 0 ≤ log⁺ (V c) from posLog_nonneg)
    have times (x : ℚ) (hx : V (x * c) ≤ 1) (r : ℕ) :
        V (x * (r * c)) ≤ 1 := by
      rw [mul_left_comm, map_mul]
      exact le_trans (mul_le_of_le_one_left (V.nonneg _) (finite_nat v r)) hx
    have den (r : ℕ) : V (r * c) ≤ exp (log⁺ (V c)) := by
      rw [map_mul]
      exact le_trans (mul_le_of_le_one_left (V.nonneg _) (finite_nat v r)) low
    by_cases hbad : v.p ∣ b
    · have ha := D.unit_a v hbad
      have chart : D.box.chart (.finite v) = false := by simp [box, first, hbad]
      have gauss := finite_gauss v D.apos D.dpos ha D.local_two
      have er := times _ gauss a
      have e : V (aeval ((b : ℚ)/a) g) ≤ 1 := by
        have hne : (d : ℚ) ≠ 0 := by exact_mod_cast D.dpos.ne'
        calc
          _ = V (aeval ((b : ℚ)/a) g * c) * V (d:ℚ) := by
            rw [← map_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
          _ ≤ 1 := le_trans (mul_le_of_le_one_left (V.nonneg _) gauss) (finite_nat v d)
      have rat := finite_ratio v D.apos ha b
      have ed := den a
      simp only [chart, sides, D.reciprocal_forms]
      simp [V] at er ed e Vone rat
      simp [Fin.forall_fin_two, exp_nonneg]
      exact ⟨⟨rat, ed, Vone⟩, er, e⟩
    · have chart : D.box.chart (.finite v) = true := by simp [box, first, hbad]
      have e := times _ (finite_gauss v D.bpos D.dpos hbad D.local_one) b
      have ed := den b
      simp only [chart, sides, D.normal_forms]
      simp [V] at e ed
      simp [Fin.forall_fin_two, exp_nonneg]
      exact ⟨ed, e⟩

end Data

end Mahler.Binary
