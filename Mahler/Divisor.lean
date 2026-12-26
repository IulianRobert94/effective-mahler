/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0 (see LICENSE and NOTICE).
OpenAI Codex assisted with the mathematics and Lean development.

Parts of the proof and box definitions are adapted from the pinned Sernau edition,
src/New/Corollaries/Subspace/RothRidout.lean (Copyright 2026 Anthropic, PBC).
Changes include the finite-place frame, the sides, the basis with two negative
lengths, the polynomial bound and the separation argument for arbitrary divisors.
-/
import Mahler.SeparableBox

/-! Effective upper bounds for prime-supported divisors of separable polynomial values. -/

open NumberField Real Matrix Polynomial UniqueFactorizationMonoid Subspace

noncomputable section

namespace Mahler

/-- Sum of the absolute values of the coefficients. -/
def length (f : ℤ[X]) : ℝ := ∑ i ∈ f.support, |(f.coeff i : ℝ)|

/-- Threshold in terms of the degree and the reciprocal of the allowed error. -/
def threshold (k u : ℕ) : ℕ := heightThreshold 2 (2 * k) (8 * u) 2

theorem threshold_eq (k u : ℕ) :
    threshold k u = 2 ^ (15 * 2 ^ 62 * u ^ 4 * (max (4 * k + 2) (8 * u)).size ^ 3) := by
  unfold threshold heightThreshold widthBound
  rw [show (2 * k + 1) * 2 = 4 * k + 2 by ring]
  congr 1
  ring

variable {f : ℤ[X]} {n d u : ℕ} {Λ : ℝ}

theorem coeff_le_length (f : ℤ[X]) (i : ℕ) : |(f.coeff i : ℝ)| ≤ length f :=
  f.coeff.single_eval_le_sum (g := fun z : ℤ ↦ |(z : ℝ)|) (by simp) (fun _ ↦ abs_nonneg _) i

theorem length_pos (hf : 0 < f.natDegree) : 0 < length f := by
  have hc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt hf)
  exact lt_of_lt_of_le (abs_pos.2 (by exact_mod_cast hc)) (coeff_le_length f f.natDegree)

theorem eval_le (f : ℤ[X]) (hn : 1 ≤ n) :
    |(↑(f.eval (n : ℤ)) : ℝ)| ≤ length f * (n : ℝ) ^ f.natDegree := by
  calc _ = |∑ i ∈ f.support, (f.coeff i : ℝ) * (n : ℝ) ^ i| := by
            simp [eval_eq_sum, sum_def]
    _ ≤ ∑ i ∈ f.support, |(f.coeff i : ℝ)| * (n : ℝ) ^ f.natDegree := by
        grw [Finset.abs_sum_le_sum_abs]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [abs_mul, abs_pow, Nat.abs_cast]
        gcongr
        · exact_mod_cast hn
        · exact le_natDegree_of_mem_supp i hi
    _ = _ := (Finset.sum_mul ..).symm

theorem aeval_nat (f : ℤ[X]) (n : ℕ) :
    aeval (n : ℚ) f = (↑(f.eval (n : ℤ)) : ℚ) := by
  simp [aeval_def, eval₂_eq_sum, eval_eq_sum, sum_def]

/-- The box uses a single approximation, the integer n, at every finite prime. -/
private structure Data (f : ℤ[X]) (n d : ℕ) (Λ : ℝ) : Prop where
  degree : 0 < f.natDegree
  sep : (f.map (Int.castRingHom ℚ)).Separable
  n_large : 2 ≤ n
  d_pos : 0 < d
  dvd : (d : ℤ) ∣ f.eval (n : ℤ)
  eight : 8 ≤ Λ
  coeff : log (length f) ≤ Λ
  primes : log (radical d : ℕ) ≤ Λ

namespace Data

local notation "h" => log (n : ℝ)
local notation "J" => log (d : ℝ)
local notation "c" => (d : ℚ)⁻¹
local notation "Y" => !![-((n : ℚ) * c), 1; c, 0]

variable (D : Data f n d Λ)
include D

private theorem h_pos : 0 < h :=
  log_pos (by exact_mod_cast (show 1 < n from D.n_large))

private def box : SeparableRootBox ℚ (Fin 2) Bool Λ :=
  have nonneg : 0 ≤ Λ := by linarith [D.eight]
  have one_mem := Subring.one_mem_logHouseBall (⊤ : Subring (𝓞 ℚ)) nonneg
  { A _ := 1
    E chart := !![0, chart.toNat; 0, 0]
    g := f.map (Int.castRingHom _)
    β chart := chart.toNat * n
    chart w := w.arch = 0
    side w := ![w.arch * h, log⁺ (w.abs (d : ℚ)⁻¹)]
    degree_pos_field := by
      rw [Polynomial.map_map, RingHom.ext_int (.comp _ _) (Int.castRingHom ℚ),
        degree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
      exact natDegree_pos_iff_degree_pos.1 D.degree
    separable := by
      rw [Polynomial.map_map, RingHom.ext_int (.comp _ _) (Int.castRingHom ℚ)]
      exact D.sep
    det_ne := by simp
    det_eq := by simp [det_fin_two]
    A_mem := by simp [Fin.forall_fin_two, Subring.zero_mem_logHouseBall, one_mem]
    E_mem := by simp [Fin.forall_fin_two, Subring.zero_mem_logHouseBall, one_mem]
    coeff_mem i := ⟨trivial, by
      have bound := (coeff_le_length f i).trans (le_exp_of_log_le D.coeff)
      simpa using bound⟩
    abs_le := Place.rec (by simp [exp_nonneg]) (by
      intro v
      simpa using (Place.finite v).abs.intCast_le_pow_arch (n : ℤ))
    side_nonneg w := Fin.forall_fin_two.2 ⟨mul_nonneg (by positivity) D.h_pos.le, posLog_nonneg⟩
    field_le := logDegreeRootDiscr_rat.trans_le D.eight
    primes_le := by
      refine ⟨_, finite_setOf_p_dvd D.d_pos.ne', D.primes.trans' ?_, fun v hv ↦ ?_⟩
      · exact truncatedCount_le_log_of_p_dvd radical_ne_zero fun v ↦
          (dvd_radical_iff_of_irreducible v.prime_p D.d_pos.ne').2
      · simp [posLog_def, Place.log_abs_finite, v.ord_natCast_of_not_dvd hv] }

private theorem volume : logSize D.box.side = h + J := by
  simp only [logSize, Fin.sum_univ_two, box, cons_val]
  rw [placeAverage_arch_mul, ← absLogHeight₁_eq_placeAverage, absLogHeight₁_inv,
    absLogHeight₁_natCast]

private theorem forms_mul (chart error : Bool) :
    D.box.forms (algebraMap _ ℚ) chart (D.box.β chart) error * Y =
      if error then !![if chart then aeval (n : ℚ) f * c else 0, 0; 0, 0]
      else !![if chart then 0 else -((n : ℚ) * c), 1; c, 0] := by
  have value : D.box.g.eval₂ (algebraMap _ ℚ) (n : ℚ) = aeval (n : ℚ) f := by
    rw [box, eval₂_map, aeval_def, RingHom.ext_int (.comp ..)]
  cases chart <;> cases error <;>
    simp [← value, box, SeparableRootBox.forms, ← Matrix.ext_iff, Fin.forall_fin_two,
      Matrix.mul_apply]

private theorem short : D.box.IsShort ![-J, -h] Y := by
  have nd : (d : ℚ) ≠ 0 := by positivity [D.d_pos]
  have hn : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide) D.n_large)
  have hd : 0 < (d : ℝ) := by exact_mod_cast D.d_pos
  rintro (w | v)
  · have chart : D.box.chart (.infinite w) = false := by simp [box]
    have sides : D.box.side (.infinite w) = ![h, 0] := by
      simp [box, posLog_eq_zero_iff, Nat.cast_inv_le_one]
    have val : exp (h + -J) = (n : ℝ) * (d : ℝ)⁻¹ := by
      rw [exp_add, exp_neg, exp_log hn, exp_log hd]
    simp [D.forms_mul, chart, sides, Fin.forall_fin_two, exp_nonneg, val, abs_mul,
      exp_neg, exp_log hd]
    positivity
  · have chart : D.box.chart (.finite v) = true := by simp [box]
    have sides : D.box.side (.finite v) = ![0, log⁺ ((Place.finite v).abs (d : ℚ)⁻¹)] := by
      simp [box]
    have err : (Place.finite v).abs (aeval (n : ℚ) f * c) ≤ 1 := by
      obtain ⟨z, hz⟩ := D.dvd
      rw [aeval_nat, hz, Int.cast_mul, Int.cast_natCast, mul_comm, ← mul_assoc,
        inv_mul_cancel₀ nd, one_mul]
      simpa using (Place.finite v).abs.intCast_le_pow_arch z
    have low := le_exp_posLog (t := (Place.finite v).abs (d : ℚ)⁻¹)
    simpa [D.forms_mul, chart, sides, Fin.forall_fin_two, exp_nonneg] using And.intro low err

private theorem scale_le (hu : 1 ≤ u) (big : (1 + 1 / (u : ℝ)) * h ≤ J) :
    (2 * 2 + 1 / 8) * J ≤ ((8 * u : ℕ) + 1 : ℝ) * (J - h) := by
  have one : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have up : (0 : ℝ) < u := by linarith
  have hJ : h ≤ J := by nlinarith only [big, mul_nonneg (by positivity : 0 ≤ 1 / (u : ℝ)) D.h_pos.le]
  have z : J ≤ ((u : ℝ) + 1) * (J - h) := by
    have ineq := mul_le_mul_of_nonneg_left big up.le
    field_simp at ineq
    linarith
  push_cast
  calc _ ≤ (2 * 2 + 1 / 8) * (((u : ℝ) + 1) * (J - h)) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hJ)

private theorem key (hu : 1 ≤ u)
    (large : threshold f.natDegree u * Λ ≤ h)
    (big : (1 + 1 / (u : ℝ)) * h ≤ J) :
    (2 * f.natDegree : ℕ) * (8 * u : ℕ) * h ≤ J := by
  have hJ : h ≤ J := by nlinarith only [big, mul_nonneg (by positivity : 0 ≤ 1 / (u : ℝ)) D.h_pos.le]
  have Jpos : 0 < J := D.h_pos.trans_le hJ
  let t := ![-J, -h]
  have ne : c ≠ 0 := by positivity [D.d_pos]
  have det : (Y).det ≠ 0 := by simpa [det_fin_two] using ne
  have gap : ∀ b ≠ 0, t 0 + (J - h) ≤ t b := by simp [Fin.forall_fin_two, t]
  have excess : J - h - logSize D.box.side - ∑ j, t j = J - h := by
    simp [t, D.volume]
    ring
  have share : (2 * Fintype.card (Fin 2) + 1 / 8) * J ≤
      ((8 * u : ℕ) + 1 : ℝ) * (J - h - logSize D.box.side - ∑ j, t j) := by
    simpa only [excess, Fintype.card_fin, Nat.cast_ofNat] using D.scale_le hu big
  have beta_le : ∀ chart, absLogHeight₁ (D.box.β chart) ≤ 8 * J := by
    simp [box]
    constructor <;> linarith
  have Y_le (l j) : absLogHeight₁ (Y l j) ≤ 8 * J := by
    have product := absLogHeight₁_mul_le (n : ℚ) c
    simp at product
    revert l j
    simp [Fin.forall_fin_two]
    repeat' apply And.intro
    all_goals linarith
  have t_le : ∀ j, |t j| ≤ J := by
    simp [t, Fin.forall_fin_two, abs_of_nonneg, Jpos.le, D.h_pos.le, hJ]
  have V_le : logSize D.box.side ≤ 2 * J := by linarith [D.volume]
  have frames : Fintype.card Bool * D.box.g.natDegree ≤ 2 * f.natDegree := by
    simp [box, natDegree_map_le]
  have scale : heightThreshold (Fintype.card (Fin 2)) (2 * f.natDegree) (8 * u)
      (Fintype.card Bool) * Λ ≤ J := by simpa [threshold] using large.trans hJ
  have bound : (2 * f.natDegree : ℕ) * (8 * u : ℕ) * absLogHeight ((Y).col 0) ≤ J :=
    D.box.height_col_le_of_gap frames det beta_le Y_le D.short
      (hd := by simpa using by linarith [D.degree]) (by omega) t_le (sub_nonneg.2 hJ)
      gap scale V_le share
  have ratio : h ≤ absLogHeight ((Y).col 0) := by
    have hd : (d : ℚ) ≠ 0 := by positivity [D.d_pos]
    simpa [hd, mul_assoc] using absLogHeight₁_div_le_absLogHeight ((Y).col 0) 0 1
  exact le_trans (mul_le_mul_of_nonneg_left ratio (by positivity)) bound

private theorem upper_log (hf : f.eval (n : ℤ) ≠ 0)
    (bound : Λ ≤ h) : J ≤ ((f.natDegree : ℝ) + 1) * h := by
  have int_bound : (d : ℤ) ≤ |f.eval (n : ℤ)| := by
    simpa using Int.ofNat_le.mpr (Int.natAbs_le_of_dvd_ne_zero D.dvd hf)
  have size : (d : ℝ) ≤ |(↑(f.eval (n : ℤ)) : ℝ)| := by exact_mod_cast int_bound
  have hn : 1 ≤ n := by linarith [D.n_large]
  have eval := size.trans (eval_le f hn)
  have dp : (0 : ℝ) < d := by exact_mod_cast D.d_pos
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have bound' := log_le_log dp eval
  rw [log_mul (length_pos D.degree).ne' (pow_pos np _).ne', log_pow] at bound'
  linarith [D.coeff]

end Data

theorem threshold_one (k u : ℕ) : 1 ≤ threshold k u := by
  unfold threshold heightThreshold
  exact Nat.one_le_two_pow

/-- Logarithmic form. The admissible logarithmic cost may depend on the actual divisor. -/
theorem divisor_log (hf : 0 < f.natDegree) (sep : (f.map (Int.castRingHom ℚ)).Separable)
    (hn : 2 ≤ n) (hd : 0 < d) (hu : 1 ≤ u)
    (val : f.eval (n : ℤ) ≠ 0) (dvd : (d : ℤ) ∣ f.eval (n : ℤ))
    (eight : 8 ≤ Λ) (coeff : log (length f) ≤ Λ) (primes : log (radical d : ℕ) ≤ Λ)
    (large : threshold f.natDegree u * Λ ≤ log n) :
    log d < (1 + 1 / (u : ℝ)) * log n := by
  let D : Data f n d Λ := ⟨hf, sep, hn, hd, dvd, eight, coeff, primes⟩
  have bound : Λ ≤ log n :=
    le_trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast threshold_one f.natDegree u)) large
  have upper := D.upper_log val bound
  by_contra! big
  have low := D.key hu large big
  have strict : (f.natDegree : ℝ) + 1 < (2 * f.natDegree : ℕ) * (8 * u : ℕ) := by
    exact_mod_cast (show f.natDegree + 1 < 2 * f.natDegree * (8 * u) by nlinarith)
  exact (not_lt_of_ge (low.trans upper)) (mul_lt_mul_of_pos_right strict D.h_pos)

/-- Every divisor supported on small primes satisfies the effective Mahler estimate. -/
theorem divisor_bound (hf : 0 < f.natDegree) (sep : (f.map (Int.castRingHom ℚ)).Separable)
    (hn : 2 ≤ n) (hd : 0 < d) (hu : 1 ≤ u)
    (val : f.eval (n : ℤ) ≠ 0) (dvd : (d : ℤ) ∣ f.eval (n : ℤ))
    (large : threshold f.natDegree u *
      max 8 (max (log (length f)) (log (radical d : ℕ))) ≤ log n) :
    (d : ℝ) < (n : ℝ) ^ (1 + 1 / (u : ℝ)) := by
  have l := divisor_log hf sep hn hd hu val dvd (le_max_left ..)
    (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..)) large
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [rpow_def_of_pos np, mul_comm]
  exact (log_lt_iff_lt_exp (by positivity)).1 l

end Mahler
