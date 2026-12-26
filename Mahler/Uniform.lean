/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.MovingSupport
import Mahler.Block
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Prime.Infinite

open Finset Real Filter
noncomputable section
namespace Mahler.Moving

variable {n k r p q : ℕ} {S : Finset ℕ}

/-- The stronger reading in which the cutoff may depend on the *number* of primes
but their values may change with the argument. -/
def cardinalUniform (k r : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → S.card = r →
      (primePart S (block n k) : ℝ) < (n : ℝ) ^ (1 + ε)

theorem block_support_upper (hk : 0 < k) (n : ℕ) (S : Finset ℕ) :
    primePart S (block n k) ≤ k.factorial * (n+k)^S.card := by
  have hb : block n k = k.factorial * (n + k).choose k := by
    rw [← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]
    exact prod_congr rfl fun _ _ ↦ by omega
  have hc : 0 < (n+k).choose k := Nat.choose_pos (by omega)
  unfold primePart
  simp only [hb, Nat.factorization_mul (Nat.factorial_ne_zero k) hc.ne', Finsupp.coe_add,
    Pi.add_apply, pow_add, prod_mul_distrib]
  apply Nat.mul_le_mul (Nat.le_of_dvd (Nat.factorial_pos _) (primePart_dvd S _))
  calc
    _ ≤ ∏ _p ∈ S, (n+k) := by
      exact prod_le_prod fun p _ ↦ Nat.pow_factorization_choose_le (p:=p) (k:=k) (n:=n+k) (by omega)
    _ = (n+k)^S.card := prod_const (n+k)

theorem uniform_small (hk : 0 < k) (small : k ≤ 1 ∨ r ≤ 1) :
    cardinalUniform k r := by
  intro ε he
  have grow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop k,
    grow.eventually (eventually_gt_atTop (2 * (k.factorial : ℝ)))] with n hn hnε S _ hSr
  have bd : primePart S (block n k) ≤ n * (2 * k.factorial) := by
    rcases small with small|small
    · obtain rfl : k = 1 := by omega
      apply (Nat.le_of_dvd (block_pos n 1) (primePart_dvd S _)).trans
      simp [block]
      omega
    · apply (block_support_upper hk n S).trans
      have pow : (n+k)^S.card ≤ n+k :=
        (Nat.pow_le_pow_right (show 0 < n+k by omega) (hSr.le.trans small)).trans_eq (pow_one _)
      calc
        _ ≤ k.factorial * (n+n) := Nat.mul_le_mul_left _ (pow.trans (by omega))
        _ = _ := by ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hk.trans_le hn
  rw [Real.rpow_add hn0, Real.rpow_one]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hnε hn0)
  exact_mod_cast bd

theorem enlarge (hS : ∀ p ∈ S, Nat.Prime p) (hr : S.card ≤ r) :
    ∃ T : Finset ℕ, S ⊆ T ∧ (∀ p ∈ T, Nat.Prime p) ∧ T.card = r := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨S, Subset.rfl, hS, rfl⟩
  | succ k _ ih =>
    obtain ⟨T,sub,pr,card⟩ := ih
    obtain ⟨a,ha,pa⟩ := Nat.exists_infinite_primes (T.sup id + 1)
    have new : a ∉ T := fun h ↦ ha.not_gt (Nat.lt_succ_of_le (le_sup (f := id) h))
    refine ⟨insert a T, sub.trans (subset_insert ..), ?_, by rw [card_insert_of_notMem new, card]⟩
    intro b hb
    rcases mem_insert.mp hb with rfl|hb
    · exact pa
    · exact pr b hb

theorem pair_in_block (hk : 2 ≤ k) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (dp : p ∣ n+1) (dq : q ∣ n+2)
    (hs : ∀ a ∈ S, Nat.Prime a) (sub : ({p,q} : Finset ℕ) ⊆ S) :
    p*q ≤ primePart S (block n k) := by
  have hd : p ∣ block n k :=
    dp.trans (dvd_prod_of_mem (fun i ↦ n+(i+1)) (mem_range.mpr (by omega : 0 < k)))
  have he : q ∣ block n k :=
    dq.trans (dvd_prod_of_mem (fun i ↦ n+(i+1)) (mem_range.mpr (by omega : 1 < k)))
  have hdv : primePart {p,q} (block n k) ∣ primePart S (block n k) :=
    prod_dvd_prod_of_subset _ _ (fun j ↦ j ^ (block n k).factorization j) sub
  apply le_trans _ (Nat.le_of_dvd (primePart_pos hs _) hdv)
  rw [primePart, prod_insert (by simpa using hne : p ∉ ({q} : Finset ℕ)), prod_singleton]
  exact Nat.mul_le_mul
    (Nat.le_self_pow (hp.factorization_pos_of_dvd (block_pos n k).ne' hd).ne' p)
    (Nat.le_self_pow (hq.factorization_pos_of_dvd (block_pos n k).ne' he).ne' q)

/-- Uniformity in the cardinality fails already with two moving primes. -/
theorem moving_failure (hk : 2 ≤ k) (hr : 2 ≤ r) (T : ℕ) :
    ∃ n : ℕ, T ≤ n ∧ ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ S.card = r ∧
      (n : ℝ) ^ (1 + 1 / 15 : ℝ) < (primePart S (block n k) : ℝ) := by
  obtain ⟨n,p,q,hn,hp,hq,hne,dp,dq,gt⟩ := arbitrarily_large T
  have primes : ∀ a ∈ ({p,q} : Finset ℕ), Nat.Prime a := by
    simp [hp,hq]
  obtain ⟨S,sub,hs,card⟩ := enlarge primes (by simpa [hne] using hr : ({p,q} : Finset ℕ).card ≤ r)
  refine ⟨n,hn,S,hs,card,?_⟩
  have big := pair_in_block hk hp hq hne dp dq hs sub
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 15 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity),
    show (1+1/15 : ℝ) * (↑(15:ℕ) : ℝ) = ↑(16:ℕ) by norm_num, Real.rpow_natCast]
  exact_mod_cast gt.trans_le (Nat.pow_le_pow_left big 15)

theorem uniform_iff (hk : 0 < k) (r : ℕ) :
    cardinalUniform k r ↔ k = 1 ∨ r ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ uniform_small hk (by omega)⟩
  by_contra! hbad
  obtain ⟨T,hT⟩ := eventually_atTop.mp (h (1/15) (by norm_num))
  obtain ⟨n,hn,S,hs,card,gt⟩ := moving_failure (k:=k) (r:=r) (by omega) (by omega) T
  exact gt.not_ge (hT n hn S hs card).le

end Mahler.Moving
