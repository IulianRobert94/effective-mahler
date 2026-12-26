/-
Copyright 2026 Iulian Robert Andrei. Licensed under Apache 2.0 (see LICENSE and NOTICE).
The box construction adapts the method and supporting code of the pinned
Sernau edition, src/New/Corollaries/Subspace/RothRidout.lean (Copyright
2026 Anthropic, PBC), with two reciprocal charts and a real-place loss.
OpenAI Codex assisted with the mathematics and Lean development.
-/
import Mahler.BinaryLocal
open NumberField Real Matrix Polynomial UniqueFactorizationMonoid Subspace
noncomputable section
namespace Mahler.Binary
open Subring (logHouseBall)

variable {a b d k u : ℕ} {g : ℤ[X]} {Λ δ : ℝ}

def first (b : ℕ) : Place ℚ → Bool
  | .infinite _ => true
  | .finite v => if v.p ∣ b then false else true

def point (a b : ℕ) (chart : Bool) : ℚ := if chart then (a : ℚ)/b else (b : ℚ)/a

def basis (a b d : ℕ) : Matrix (Fin 2) (Fin 2) ℚ :=
  !![-((a : ℚ) * (d : ℚ)⁻¹), 1; b * (d : ℚ)⁻¹, 0]

theorem real_abs (w : InfinitePlace ℚ) (x : ℚ) :
    (Place.infinite w).abs x = |(x : ℝ)| := by
  rw [← Real.norm_eq_abs, Rat.norm_cast_real, Place.abs_infinite]
  simpa only [Rat.cast_id] using w.map_ratCast x

namespace Data
variable (D : Data g a b d Λ δ)
include D

theorem point_bound (w : Place ℚ) :
    w.abs (point a b (first b w)) ≤ Real.exp (w.arch * Λ) := by
  cases w with
  | infinite v =>
    have h : (0 : ℝ) < b := by exact_mod_cast D.bpos
    simp only [first, point, ↓reduceIte, real_abs, Rat.cast_div, Rat.cast_natCast, abs_of_nonneg
      (show 0 ≤ (a:ℝ) / b by positivity)]
    apply le_trans ((div_le_one h).mpr (Nat.cast_le.mpr D.order))
    exact Real.one_le_exp (by have := D.Lpos; positivity)
  | finite v =>
    by_cases h : v.p ∣ b
    · simpa [first, point, h] using finite_ratio v D.apos (D.unit_a v h) b
    · simpa [first, point, h] using finite_ratio v D.bpos h a

def box : SeparableRootBox ℚ (Fin 2) Bool Λ :=
  have one_mem := Subring.one_mem_logHouseBall (⊤ : Subring (𝓞 ℚ)) D.Lpos
  { A chart := if chart then 1 else !![0,1;1,0]
    E chart := if chart then !![0,1;0,0] else !![1,0;0,0]
    g := g.map (Int.castRingHom _)
    β := point a b
    chart := first b
    side w := ![w.arch * Λ, w.arch * δ + log⁺ (w.abs (d : ℚ)⁻¹)]
    degree_pos_field := by
      rw [Polynomial.map_map, RingHom.ext_int (.comp _ _) (Int.castRingHom ℚ),
        degree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]
      exact natDegree_pos_iff_degree_pos.1 D.degree
    separable := by
      rw [Polynomial.map_map, RingHom.ext_int (.comp _ _) (Int.castRingHom ℚ)]
      exact D.sep
    det_ne := by intro c; cases c <;> simp [det_fin_two]
    det_eq := by intro c; cases c <;> simp [det_fin_two]
    A_mem := by intro c; cases c <;>
      simp [Fin.forall_fin_two, Subring.zero_mem_logHouseBall, one_mem]
    E_mem := by intro c; cases c <;>
      simp [Fin.forall_fin_two, Subring.zero_mem_logHouseBall, one_mem]
    coeff_mem i := ⟨trivial, by
      have bound := (coeff_le_length g i).trans (le_exp_of_log_le D.coeff)
      simpa using bound⟩
    abs_le := D.point_bound
    side_nonneg w := Fin.forall_fin_two.2 ⟨mul_nonneg (by positivity) D.Lpos,
      add_nonneg (mul_nonneg (by positivity) D.delta) posLog_nonneg⟩
    field_le := logDegreeRootDiscr_rat.trans_le D.eight
    primes_le := by
      refine ⟨_, finite_setOf_p_dvd D.dpos.ne', D.primes.trans' ?_, fun v hv ↦ ?_⟩
      · exact truncatedCount_le_log_of_p_dvd radical_ne_zero fun v ↦
          (dvd_radical_iff_of_irreducible v.prime_p D.dpos.ne').2
      · simp [posLog_def, Place.log_abs_finite, v.ord_natCast_of_not_dvd hv] }

theorem volume : logSize D.box.side = Λ + (δ + log d) := by
  simp only [logSize, Fin.sum_univ_two, box, cons_val]
  rw [placeAverage_arch_mul, placeAverage_add, placeAverage_arch_mul,
    ← absLogHeight₁_eq_placeAverage, absLogHeight₁_inv, absLogHeight₁_natCast]

local notation "c" => (d : ℚ)⁻¹

theorem normal_forms (error : Bool) :
    D.box.forms (algebraMap _ ℚ) true (D.box.β true) error * basis a b d =
      if error then !![aeval ((a : ℚ)/b) g * (b * c), 0; 0, 0]
      else !![0, 1; b * c, 0] := by
  have value : D.box.g.eval₂ (algebraMap _ ℚ) ((a : ℚ)/b) = aeval ((a : ℚ)/b) g := by
    rw [box, eval₂_map, aeval_def, RingHom.ext_int (.comp ..)]
  have bn : (b : ℚ) ≠ 0 := by exact_mod_cast D.bpos.ne'
  cases error <;>
    simp [← value, point, basis, box, SeparableRootBox.forms, ← Matrix.ext_iff, Fin.forall_fin_two,
      Matrix.mul_apply, ← mul_assoc, div_mul_cancel₀ _ bn]

theorem reciprocal_forms (error : Bool) :
    D.box.forms (algebraMap _ ℚ) false (D.box.β false) error * basis a b d =
      if error then !![-(aeval ((b : ℚ)/a) g * (a * c)), aeval ((b : ℚ)/a) g; 0, 0]
      else !![0, (b : ℚ)/a; -(a * c), 1] := by
  have value : D.box.g.eval₂ (algebraMap _ ℚ) ((b : ℚ)/a) = aeval ((b : ℚ)/a) g := by
    rw [box, eval₂_map, aeval_def, RingHom.ext_int (.comp ..)]
  have an : (a : ℚ) ≠ 0 := by exact_mod_cast D.apos.ne'
  cases error <;>
    simp [← value, point, basis, box, SeparableRootBox.forms, ← Matrix.ext_iff, Fin.forall_fin_two,
      Matrix.mul_apply, ← mul_assoc, div_mul_cancel₀ _ an]

end Data

end Mahler.Binary
