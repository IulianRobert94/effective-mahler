/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.BinaryValue
open NumberField Real Matrix Polynomial UniqueFactorizationMonoid Subspace
noncomputable section
namespace Mahler.Binary

variable {a b d k u : ℕ} {f r g U V : ℤ[X]} {Λ : ℝ} {M : ℤ}

/-- A certificate that the two affine polynomials have a common squarefree multiple. -/
structure Charts (f r g U V : ℤ[X]) : Prop where
  degree : 0 < g.natDegree
  sep : (g.map (Int.castRingHom ℚ)).Separable
  first : g = f * U
  second : g = r * V

local notation "h" => log (b : ℝ)
local notation "K" => log |(M : ℝ)|
local notation "J" => log (d : ℝ)

/-- The archimedean loss is retained, even for values much smaller than the height
raised to the degree. This gives bounds in terms of the value itself. -/
theorem binary_defect (cert : Charts f r g U V) (I : Input f r k a b M)
    (hu : 1 ≤ u) (hd : 0 < d) (dvd : (d:ℤ) ∣ M)
    (large : cutoff (k+g.natDegree) u * cost f g U d ≤ h) :
    J + ((k:ℝ)*h + log (length f) - K) < (2 + 1/(u:ℝ)) * h := by
  have hn : U ≠ 0 := by
    intro hz
    have := cert.degree
    simp [cert.first, hz] at this
  have len : 1 ≤ length U := length_lb hn
  have Hlen : log (length f) + log (length U) ≤ cost f g U d :=
    le_max_of_le_right (le_max_of_le_right (le_max_right ..))
  have D : Data g a b d (cost f g U d) ((k:ℝ)*h + log (length f) - K) :=
    ⟨cert.degree, cert.sep, I.apos, I.order, I.large, I.coprime, hd, le_max_left ..,
      le_max_of_le_right (le_max_of_le_right (le_max_left ..)),
      le_max_of_le_right (le_max_left ..), I.defect_nonneg, divides_product I.affine dvd cert.first,
      divides_product I.opposite dvd cert.second, I.real_estimate cert.first hn Hlen⟩
  apply D.joint hu large
  have h₁ : J ≤ K := by
    have bd : (d:ℤ) ≤ |M| := by
      simpa using Int.ofNat_le.mpr (Int.natAbs_le_of_dvd_ne_zero dvd I.nonzero)
    exact log_le_log (by exact_mod_cast hd) (by exact_mod_cast bd)
  have hc : 1 ≤ cutoff (k+g.natDegree) u :=
    le_trans (threshold_one _ _) (Nat.le_add_right ..)
  have cost_bd : cost f g U d ≤ h :=
    le_trans (le_mul_of_one_le_left D.Lpos (by exact_mod_cast hc)) large
  linarith [log_nonneg len]

private theorem ratio_bound {H x A R y price : ℝ} (hloss : 0 ≤ x*H + price - A) (hn : 0 < x)
    (hc : 0 < R) (hR : R ≤ x)
    (hprice : 0 ≤ price) (hbig : y + (x*H + price - A) < R*H) :
    y < R / x * A := by
  rw [div_mul_eq_mul_div, lt_div_iff₀ hn]
  rcases le_or_gt (x*H) A with h₁|h₁
  · have s : y < R*H := by linarith
    linarith only [mul_lt_mul_of_pos_right s hn, mul_le_mul_of_nonneg_left h₁ hc.le]
  · have v := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr h₁.le)
    linarith only [v, mul_nonneg hn.le hprice, mul_lt_mul_of_pos_right hbig hn]

theorem small_part (cert : Charts f r g U V) (I : Input f r k a b M)
    (hk : 3 ≤ k) (hu : 1 ≤ u) (hd : 0 < d) (dvd : (d:ℤ) ∣ M)
    (large : cutoff (k+g.natDegree) u * cost f g U d ≤ h) :
    (d:ℝ) < |(M:ℝ)| ^ ((2 + 1/(u:ℝ))/(k:ℝ)) := by
  have rate : 2 + 1/(u:ℝ) ≤ k := by
    have one : (1:ℝ) ≤ u := by exact_mod_cast hu
    have three : (3:ℝ) ≤ k := by exact_mod_cast hk
    linarith [one_div_le_one_div_of_le zero_lt_one one]
  rw [rpow_def_of_pos I.Mpos, mul_comm, ← log_lt_iff_lt_exp (by exact_mod_cast hd : (0:ℝ) < d)]
  exact ratio_bound I.defect_nonneg (by positivity) (by positivity) rate
    (log_nonneg I.fpos) (binary_defect cert I hu hd dvd large)

end Mahler.Binary
