/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.BinaryShort
open NumberField Real Matrix Polynomial UniqueFactorizationMonoid Subspace
noncomputable section
namespace Mahler.Binary
variable {a b d k u : ℕ} {g : ℤ[X]} {Λ δ : ℝ}

/-- Explicit threshold including the cost of the real-place side. -/
def cutoff (k u : ℕ) := threshold k (4*u) + 2*u

private theorem scale {H B : ℝ} (hu : 1 ≤ u) (hp : 0 < H)
    (hl : (2 * (u : ℝ)) * Λ ≤ H) (big : (2 + 1/(u:ℝ)) * H ≤ B) :
    (2 * 2 + 1/8) * B ≤ ((8 * (4*u) : ℕ) + 1 : ℝ) * (B - 2*H - Λ) := by
  have up : (0 : ℝ) < u := by positivity
  have one : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have base : 2*H < B := by
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (lt_add_of_pos_right _ (by positivity)) hp) big
  have h₁ := mul_le_mul_of_nonneg_left big up.le
  field_simp at h₁
  have h₂ : 2*Λ ≤ B - 2*H := by
    apply le_of_mul_le_mul_left _ up
    linarith
  have h₃ : Λ ≤ B - 2*H := by linarith
  have h₄ : B ≤ (4 * (u:ℝ) + 2) * (B - 2*H - Λ) := by linarith
  push_cast
  have h₅ : (2 * 2 + 1/8) * (4 * (u:ℝ) + 2) ≤ 8*(4*(u : ℝ))+1 := by linarith
  linarith only [mul_le_mul_of_nonneg_right h₅ (sub_nonneg.mpr h₃), h₄]

namespace Data

variable (D : Data g a b d Λ δ)
include D

local notation "h" => log (b : ℝ)
local notation "J" => log (d : ℝ)
local notation "B" => (log (d : ℝ) + δ)

/-- Bound the finite contribution and the real smallness together. -/
theorem joint (hu : 1 ≤ u) (large : cutoff (k+g.natDegree) u * Λ ≤ h)
    (upper : B ≤ ((k:ℝ) + 1) * h) :
    B < (2 + 1/(u:ℝ)) * h := by
  by_contra! big
  have hpos := D.hpos
  have bh : 2*h ≤ B := le_trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hpos.le) big
  have bp : 0 < B := by linarith
  have jpos := log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast D.dpos)
  have slack : (2 * (u:ℝ)) * Λ ≤ h := by
    apply le_trans _ large
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_add_left (2*u)
      (threshold (k+g.natDegree) (4*u)))) D.Lpos
  have cost : Λ ≤ h := by
    have one : (1:ℝ) ≤ u := by exact_mod_cast hu
    exact le_trans (le_mul_of_one_le_left D.Lpos (by linarith)) slack
  let t := ![h-B, 0]
  have det : (basis a b d).det ≠ 0 := by
    have hb := D.bpos
    have hd := D.dpos
    simp [basis, det_fin_two, hb.ne', hd.ne']
  have gap : ∀ i ≠ 0, t 0 + (B-h) ≤ t i := by simp [Fin.forall_fin_two, t]
  have excess : B-h - logSize D.box.side - ∑ j, t j = B - 2*h - Λ := by
    simp [t, D.volume]
    ring
  have share : (2 * Fintype.card (Fin 2) + 1/8) * B ≤
      ((8 * (4*u) : ℕ) + 1 : ℝ) * (B-h - logSize D.box.side - ∑ j, t j) := by
    simpa only [excess, Fintype.card_fin, Nat.cast_ofNat] using scale hu hpos slack big
  have height := reduced_height D.bpos D.order D.coprime
  have beta_le : ∀ chart, absLogHeight₁ (D.box.β chart) ≤ 8 * B := by
    have h₁ : absLogHeight₁ ((b:ℚ)/a) = h := by
      rw [← inv_div, absLogHeight₁_inv, height]
    simp [box, point, height, h₁]
    linarith
  have Y_le (l j) : absLogHeight₁ (basis a b d l j) ≤ 8 * B := by
    have ha := log_le_log (by exact_mod_cast D.apos : (0:ℝ) < a)
      (Nat.cast_le.mpr D.order : (a:ℝ) ≤ b)
    have h₁ := absLogHeight₁_mul_le (a : ℚ) (d : ℚ)⁻¹
    have h₂ := absLogHeight₁_mul_le (b : ℚ) (d : ℚ)⁻¹
    simp at h₁ h₂
    revert l j
    simp [Fin.forall_fin_two, basis]
    repeat' apply And.intro
    all_goals linarith [D.delta]
  have t_le : ∀ j, |t j| ≤ B := by
    simp only [Fin.forall_fin_two, t, cons_val, abs_le]
    constructor <;> constructor <;> linarith
  have V_le : logSize D.box.side ≤ 2 * B := by linarith [D.volume]
  have frames : Fintype.card Bool * D.box.g.natDegree ≤ 2 * (k+g.natDegree) := by
    simpa only [Fintype.card_bool, box] using Nat.mul_le_mul_left 2
      ((natDegree_map_le (f:=Int.castRingHom (𝓞 ℚ)) (p:=g)).trans (Nat.le_add_left _ _))
  have scale_le : heightThreshold (Fintype.card (Fin 2)) (2 * (k+g.natDegree))
      (8*(4*u)) (Fintype.card Bool) * Λ ≤ B := by
    have sm : threshold (k+g.natDegree) (4*u) * Λ ≤ h :=
      le_trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_add_right _ (2*u))) D.Lpos) large
    simpa [threshold] using sm.trans (show h ≤ B by linarith)
  have bound : (2 * (k+g.natDegree) : ℕ) * (8*(4*u) : ℕ) *
      absLogHeight ((basis a b d).col 0) ≤ B :=
    D.box.height_col_le_of_gap frames det beta_le Y_le D.short
      (hd := by have := D.degree; simp; omega) (by omega) t_le (by linarith : 0 ≤ B-h) gap scale_le V_le share
  have ratio : h ≤ absLogHeight ((basis a b d).col 0) := by
    have hd : (d : ℚ) ≠ 0 := by exact_mod_cast D.dpos.ne'
    have h₁ := absLogHeight₁_div_le_absLogHeight ((basis a b d).col 0) 0 1
    simpa [basis, neg_div, mul_div_mul_right _ _ (inv_ne_zero hd), height] using h₁
  have strict : (k : ℝ) + 1 < (2 * (k+g.natDegree) : ℕ) * (8*(4*u) : ℕ) := by
    have := D.degree
    exact_mod_cast (show k + 1 < 2 * (k + g.natDegree) * (8*(4*u)) by nlinarith)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left ratio (by positivity :
    (0:ℝ) ≤ (2 * (k+g.natDegree) : ℕ) * (8*(4*u) : ℕ))).trans (bound.trans upper)))
    (mul_lt_mul_of_pos_right strict hpos)

end Data

end Mahler.Binary
