/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.FactorialWeights

open Finset Real Filter
noncomputable section
namespace Mahler.Moving

variable {m n p t : ℕ}

def large (m n : ℕ) : Prop :=
  0 < n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ m^8 < p

open scoped Classical in
def pairs (m : ℕ) := (range (m^15)).filter fun n ↦ large m n ∧ large m (n+1)

theorem mem_pairs : n ∈ pairs m ↔ n < m^15 ∧ large m n ∧ large m (n+1) := by
  simp [pairs]

/-- At the two thresholds, either weight is zero for a prime above the cutoff,
or it counts the prime in full. -/
theorem weight_above (hp : p.Prime) (htp : t < p) (hn : 0 < n) :
    weight t (p*n) = weight t n := by
  refine sum_congr rfl fun q hq ↦ ?_
  have neq : p ≠ q := ((Nat.mem_primesLE.mp hq).1.trans_lt htp).ne'
  simp [Nat.factorization_mul hp.ne_zero hn.ne', hp.factorization, Finsupp.single_eq_of_ne neq.symm]

def score (m n : ℕ) : ℝ := 11 * log n - 15 * weight (m^8) n + 4 * weight (m^11) n

theorem score_zero (hm : 1 ≤ m) (neg : ¬large m n) : score m n = 0 := by
  by_cases hn : n = 0
  · simp [hn, score, weight]
  have support : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ m^8 := fun p hp hd ↦
    le_of_not_gt fun h ↦ neg ⟨Nat.pos_of_ne_zero hn, p, hp, hd, h⟩
  have bigger : m^8 ≤ m^11 := Nat.pow_le_pow_right hm (by decide)
  rw [score, weight_full (Nat.pos_of_ne_zero hn) support,
    weight_full (Nat.pos_of_ne_zero hn) (fun p hp hd ↦ (support p hp hd).trans bigger)]
  ring

theorem score_cap (hm : 1 ≤ m) (hn : n ≤ m^15) :
    score m n ≤ 165 * log m := by
  have h0 := log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  by_cases hl : large m n
  case neg => rw [score_zero hm hl]; positivity
  obtain ⟨npos, q, hq, ⟨c,rfl⟩, hbig⟩ := hl
  have hc := Nat.pos_of_mul_pos_left npos
  have hm8 : c ≤ m^8 := by
    refine Nat.le_of_mul_le_mul_left (le_trans hn ?_) hq.pos
    calc
      _ ≤ m^(8+8) := Nat.pow_le_pow_right hm (by decide)
      _ ≤ q*m^8 := by rw [pow_add]; exact Nat.mul_le_mul_right _ hbig.le
  have hfull : ∀ p : ℕ, p.Prime → p ∣ c → p ≤ m^8 :=
    fun p _ h ↦ (Nat.le_of_dvd hc h).trans hm8
  have hlog := Real.log_mul (show (q : ℝ) ≠ 0 by exact_mod_cast hq.ne_zero)
    (show (c : ℝ) ≠ 0 by exact_mod_cast hc.ne')
  rw [score, weight_above hq hbig hc, weight_full hc hfull]
  by_cases h11 : q ≤ m^11
  · have full : ∀ p : ℕ, p.Prime → p ∣ q*c → p ≤ m^11 := by
      intro p hp hd
      rcases hp.dvd_mul.mp hd with d|d
      · exact (Nat.le_of_dvd hq.pos d).trans h11
      · exact (hfull p hp d).trans (Nat.pow_le_pow_right hm (by decide))
    rw [weight_full npos full, Nat.cast_mul, hlog]
    have h := log_le_log (by exact_mod_cast hq.pos : (0:ℝ) < q)
      (Nat.cast_le.mpr h11 : (q:ℝ) ≤ ((m^11 : ℕ) : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at h
    norm_num at h
    linarith
  · have small : ∀ p : ℕ, p.Prime → p ∣ c → p ≤ m^11 :=
      fun p hp hd ↦ (hfull p hp hd).trans (Nat.pow_le_pow_right hm (by decide))
    rw [weight_above hq (lt_of_not_ge h11) hc, weight_full hc small]
    have h := log_le_log (by exact_mod_cast npos : (0:ℝ) < (↑(q*c : ℕ)))
      (Nat.cast_le.mpr hn : (↑(q*c : ℕ) : ℝ) ≤ ((m^15 : ℕ) : ℝ))
    rw [Nat.cast_pow, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith [log_nonneg (by exact_mod_cast hc : (1:ℝ) ≤ c)]

theorem score_mass (hm : 1 ≤ m) :
    (↑(m^15 : ℕ) : ℝ) * (89 * log m - 225) ≤ ∑ i ∈ range (m^15), score m (i+1) := by
  have hN := log_factorial_ge (show 0 < m^15 by positivity)
  have hlo := weight_factorial_lower (m^4) (show 0 < m^11 by positivity)
  have hhi := weight_factorial_upper (m^7) (show 0 < m^8 by positivity)
  rw [← pow_add, show 4+11 = 15 by decide] at hlo
  rw [← pow_add, show 7+8 = 15 by decide] at hhi
  simp only [score, sum_add_distrib, sum_sub_distrib, ← mul_sum, weight_sum, Nat.cast_succ,
    Real.sum_log_add_one_eq_log_factorial]
  simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hN hhi hlo ⊢
  linarith

theorem score_endpoint (hm : 1 ≤ m) : score m (m^15) = 0 := by
  apply score_zero hm
  rintro ⟨_, q, hq, hd, hbig⟩
  exact hbig.not_ge ((Nat.le_of_dvd hm (hq.dvd_of_dvd_pow hd)).trans
    (Nat.le_self_pow (by decide) m))

theorem pair_majorant (hm : 1 ≤ m) (hn : n < m^15) :
    score m n + score m (n+1) ≤ 165 * log m +
      if n ∈ pairs m then 165 * log m else 0 := by
  have h1 := score_cap hm hn.le
  have h2 := score_cap hm (Nat.succ_le_of_lt hn)
  split
  · exact add_le_add h1 h2
  · rename_i h
    by_cases h3 : large m n
    · have h4 : ¬large m (n+1) := fun h4 ↦ h (mem_pairs.mpr ⟨hn,h3,h4⟩)
      rw [score_zero hm h4]; exact add_le_add h1 le_rfl
    · rw [score_zero hm h3, zero_add, add_zero]; exact h2

/-- A positive fraction of the interval has *both* large prime factors.
No prime number theorem or correlation theorem is used. -/
theorem many_pairs (hm : 1 ≤ m) (hlog : 256 ≤ log m) :
    m^15 < 16 * (pairs m).card := by
  have bound := sum_le_sum (s := range (m^15)) fun i hi ↦ pair_majorant hm (mem_range.mp hi)
  have heq : ∑ i ∈ range (m^15), score m i =
      ∑ i ∈ range (m^15), score m (i+1) := by
    have h := sum_range_succ (score m) (m^15)
    rw [sum_range_succ', score_endpoint hm, score_zero hm (n := 0) (by simp [large])] at h
    simpa only [add_zero] using h.symm
  have hf : (range (m^15)).filter (· ∈ pairs m) = pairs m := by
    ext i
    exact ⟨fun h ↦ (mem_filter.mp h).2,
      fun h ↦ mem_filter.mpr ⟨mem_range.mpr (mem_pairs.mp h).1, h⟩⟩
  rw [sum_add_distrib, heq, sum_add_distrib, ← sum_filter, hf, sum_const, sum_const,
    card_range, nsmul_eq_mul, nsmul_eq_mul] at bound
  by_contra! h
  have hcast : 16 * ((pairs m).card : ℝ) ≤ (↑(m^15 : ℕ) : ℝ) := by exact_mod_cast h
  have hn : (0 : ℝ) < (↑(m^15 : ℕ) : ℝ) := by positivity
  have lo := score_mass hm
  have pos : 0 ≤ log m := by linarith
  linarith only [hn, lo, bound, mul_le_mul_of_nonneg_right hlog hn.le,
    mul_le_mul_of_nonneg_right hcast pos]

theorem arbitrarily_large (T : ℕ) :
    ∃ n p q : ℕ, T ≤ n ∧ Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
      p ∣ n+1 ∧ q ∣ n+2 ∧ n^16 < (p*q)^15 := by
  have grow : Tendsto (fun m : ℕ ↦ log (m : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨m, hm, ht, hlog⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((eventually_ge_atTop T).and (grow.eventually (eventually_ge_atTop 256)))).exists
  have pos : 0 < (pairs m).card := by have := many_pairs hm hlog; omega
  obtain ⟨i,hi⟩ := Finset.card_pos.mp pos
  obtain ⟨hiN, ⟨hi0, p, hp, hd, hap⟩, ⟨_, q, hq, he, haq⟩⟩ := mem_pairs.mp hi
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
  have hpn := Nat.le_of_dvd hi0 hd
  refine ⟨n, p, q, ?_, hp, hq, ?_, hd, he, ?_⟩
  · have := ht.trans (Nat.le_self_pow (by decide : 8 ≠ 0) m)
    omega
  · rintro rfl
    have h : p ∣ 1 := (Nat.dvd_add_right hd).mp he
    exact hp.not_dvd_one h
  · have hpq : m^16 < p*q := by
      rw [show 16 = 8+8 by decide, pow_add]
      exact Nat.mul_lt_mul_of_lt_of_lt hap haq
    have hs : n < m^15 := by omega
    calc
      _ < (m^15)^16 := Nat.pow_lt_pow_left hs (by decide)
      _ = (m^16)^15 := by rw [← pow_mul, ← pow_mul]
      _ < _ := Nat.pow_lt_pow_left hpq (by decide)

end Mahler.Moving
