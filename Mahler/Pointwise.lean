/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.Applications

open Real
noncomputable section
set_option maxRecDepth 3000


namespace Mahler

variable {n k : ℕ}

private theorem logk_lower (hk : 2 ≤ k) : 1 / 2 ≤ log (k : ℝ) := by
  have cmp := log_natCast_le_log_natCast hk
  norm_num at cmp
  linarith [log_two_gt_d9]

private theorem size_estimate (hk : 2 ≤ k) :
    ((max (4 * k + 2) (8 * 1)).size : ℝ) ≤ 10 * log k := by
  let m := max (4 * k + 2) (8 * 1)
  have size : m.size ≤ Nat.log 2 m + 1 :=
    Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two _)
  have hm : 0 < m := by unfold m; omega
  have cap : 2 ^ Nat.log 2 m ≤ 8 * k := (Nat.pow_log_le_self _ hm.ne').trans (by unfold m; omega)
  have est := log_natCast_le_log_natCast cap
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  push_cast at est
  rw [log_pow, log_mul (by norm_num) kp.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow] at est
  push_cast at est
  have half : (1 / 2 : ℝ) ≤ log 2 := by linarith [log_two_gt_d9]
  have base : (Nat.log 2 m : ℝ) ≤ log k * 2 + 3 := by
    by_cases small : (Nat.log 2 m : ℝ) ≤ 3
    · linarith [logk_lower hk]
    nlinarith only [est, mul_le_mul_of_nonneg_left half (sub_nonneg.2 (lt_of_not_ge small).le)]
  exact (Nat.cast_le.2 size).trans (by push_cast; linarith [logk_lower hk])

private theorem threshold_log_le (hk : 2 ≤ k) :
    log (threshold k 1 : ℝ) ≤ 2 ^ 78 * log (k : ℝ) ^ 3 := by
  rw [threshold_eq, Nat.cast_pow, log_pow]
  push_cast
  have d := size_estimate hk
  calc _ ≤ 15 * (2 : ℝ) ^ 62 * 1 ^ 4 * (10 * log k) ^ 3 * 1 := by
            gcongr
            · norm_num
            · linarith [log_two_lt_d9]
    _ ≤ _ := by
        have l : 0 ≤ log (k : ℝ) ^ 3 := pow_nonneg (log_natCast_nonneg _) _
        linarith

private theorem cost_log_le (hk : 2 ≤ k) :
    log (max 8 (log k.factorial)) ≤ 20 * log (k : ℝ) ^ 3 := by
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have bound : max 8 (log k.factorial) ≤ 8 * (k : ℝ) ^ 2 := by
    refine max_le (by nlinarith) ?_
    have fac := log_natCast_le_log_natCast (Nat.factorial_le_pow k)
    rw [Nat.cast_pow, log_pow] at fac
    nlinarith [log_le_sub_one_of_pos kp]
  have est := log_le_log (by positivity) bound
  rw [log_mul (by norm_num) (by positivity), show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow, log_pow] at est
  push_cast at est
  rw [show (2 : ℝ) ^ 3 = 8 by norm_num] at est
  have cmp := log_natCast_le_log_natCast hk
  norm_num at cmp
  have sq : (1 / 4 : ℝ) ≤ log k ^ 2 := by nlinarith [logk_lower hk]
  nlinarith [mul_le_mul_of_nonneg_left sq (log_natCast_nonneg k)]

/-- Necessary inequality for each individual k reaching the threshold n². -/
theorem pointwise_log684 (hn : 2 ≤ n) (hkn : k ≤ n) (hit : n ^ 2 ≤ smallPrimePart n k) :
    log (log n) < 2 ^ 80 * log (k : ℝ) ^ 3 := by
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp [smallPrimePart, Nat.primesLE_zero, Nat.primesLE_one] at hit <;> nlinarith
  have loss : log n < threshold k 1 * max 8 (log k.factorial) :=
    lt_of_not_ge fun h ↦ not_lt_of_ge hit (binomial684 (by omega) hn hkn h)
  have pos : (0 : ℝ) < threshold k 1 :=
    by exact_mod_cast (show 0 < threshold k 1 from threshold_one k 1)
  have b := log_lt_log (log_pos (by exact_mod_cast (show 1 < n from hn))) loss
  rw [log_mul pos.ne' (by positivity)] at b
  exact b.trans_le ((add_le_add (threshold_log_le hk) (cost_log_le hk)).trans
    (by linarith only [pow_nonneg (log_natCast_nonneg k) 3]))

/-- Every k reaching n² must be larger than exp((log log n / 2^80)^(1/3)). -/
theorem pointwise684 (hn : 4 ≤ n) (hkn : k ≤ n) (hit : n ^ 2 ≤ smallPrimePart n k) :
    exp ((log (log n) / 2 ^ 80) ^ (1 / 3 : ℝ)) < (k : ℝ) := by
  have low := pointwise_log684 (n := n) (k := k) (by omega : 2 ≤ n) hkn hit
  have large : 1 ≤ log n := by
    have est := log_natCast_le_log_natCast hn
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.cast_pow, log_pow] at est
    push_cast at est
    linarith [log_two_gt_d9]
  have small : log (log n) / 2 ^ 80 < log k ^ 3 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have bound := rpow_lt_rpow (div_nonneg (log_nonneg large) (by positivity))
    small (by norm_num : (0 : ℝ) < 1 / 3)
  rw [← rpow_natCast_mul (log_natCast_nonneg k), show (↑(3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
    rpow_one] at bound
  have kp : (0 : ℝ) < k := by
    have h : k ≠ 0 := by
      intro hz
      rw [hz] at small
      simp only [Nat.cast_zero, log_zero, zero_pow (by decide : 3 ≠ 0)] at small
      exact (not_lt_of_ge (div_nonneg (log_nonneg large) (by positivity))) small
    positivity
  exact (exp_lt_exp.2 bound).trans_eq (exp_log kp)

end Mahler
