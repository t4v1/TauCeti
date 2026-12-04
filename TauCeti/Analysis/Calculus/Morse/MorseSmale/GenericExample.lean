/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.Morse.MorseSmale.Basic
import TauCeti.Analysis.Calculus.Morse.SumAddProd
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A proper Morse function on the plane with a saddle connection

(work in progress)
-/

public section

open Set Filter Topology
open scoped Gradient NNReal

namespace TauCeti

/-! ### The four functions of one variable -/

/-- `A x = x² / 2 - log (1 + x²)`, a double well with wells at `±1` and a hill at `0`. -/
private noncomputable def potA (x : ℝ) : ℝ := x ^ 2 / 2 - Real.log (1 + x ^ 2)

/-- `C x = -2 / (1 + 4 (x - 1)²)`, a negative bump at `1`. -/
private noncomputable def potC (x : ℝ) : ℝ := -2 / (1 + 4 * (x - 1) ^ 2)

/-- `D y = y² / (1 + y²)`. -/
private noncomputable def potD (y : ℝ) : ℝ := y ^ 2 / (1 + y ^ 2)

private theorem one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private theorem one_add_four_mul_sq_pos (x : ℝ) : 0 < 1 + 4 * (x - 1) ^ 2 := by positivity

private theorem hasDerivAt_potA (x : ℝ) : HasDerivAt potA (x - 2 * x / (1 + x ^ 2)) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h := ((hasDerivAt_pow 2 x).div_const 2).sub (h1.log (one_add_sq_pos x).ne')
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

private theorem hasDerivAt_deriv_potA (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ x - 2 * x / (1 + x ^ 2))
      (1 - 2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add 1
  have h := (hasDerivAt_id x).sub
    (((hasDerivAt_id x).const_mul 2).div h1 (one_add_sq_pos x).ne')
  refine h.congr_deriv ?_
  have := (one_add_sq_pos x).ne'
  simp only [id_eq, mul_one]
  field_simp
  ring

private theorem hasDerivAt_potC (x : ℝ) :
    HasDerivAt potC (16 * (x - 1) / (1 + 4 * (x - 1) ^ 2) ^ 2) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 4 * (x - 1) ^ 2) (8 * (x - 1)) x := by
    have := ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul 4).const_add 1
    refine this.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have h := (hasDerivAt_const x (-2 : ℝ)).div h1 (one_add_four_mul_sq_pos x).ne'
  refine h.congr_deriv ?_
  have := (one_add_four_mul_sq_pos x).ne'
  field_simp
  ring

private theorem hasDerivAt_deriv_potC (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ 16 * (x - 1) / (1 + 4 * (x - 1) ^ 2) ^ 2)
      (16 * (1 - 12 * (x - 1) ^ 2) / (1 + 4 * (x - 1) ^ 2) ^ 3) x := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + 4 * (x - 1) ^ 2) (8 * (x - 1)) x := by
    have := ((((hasDerivAt_id x).sub_const 1).pow 2).const_mul 4).const_add 1
    refine this.congr_deriv ?_
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have h := (((hasDerivAt_id x).sub_const 1).const_mul 16).div (h1.pow 2)
    (pow_ne_zero 2 (one_add_four_mul_sq_pos x).ne')
  refine h.congr_deriv ?_
  have := (one_add_four_mul_sq_pos x).ne'
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, Pi.pow_apply]
  field_simp
  ring

private theorem hasDerivAt_potD (y : ℝ) : HasDerivAt potD (2 * y / (1 + y ^ 2) ^ 2) y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add 1
  have h := (hasDerivAt_pow 2 y).div h1 (one_add_sq_pos y).ne'
  refine h.congr_deriv ?_
  have := (one_add_sq_pos y).ne'
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  field_simp
  ring

private theorem hasDerivAt_deriv_potD (y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 2 * y / (1 + y ^ 2) ^ 2)
      (2 * (1 - 3 * y ^ 2) / (1 + y ^ 2) ^ 3) y := by
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add 1
  have h := ((hasDerivAt_id y).const_mul 2).div (h1.pow 2)
    (pow_ne_zero 2 (one_add_sq_pos y).ne')
  refine h.congr_deriv ?_
  have := (one_add_sq_pos y).ne'
  simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, Pi.pow_apply]
  field_simp
  ring

/-- `B y = y² / 2`. -/
private noncomputable def potB (y : ℝ) : ℝ := y ^ 2 / 2

private theorem deriv_potA : deriv potA = fun x ↦ x - 2 * x / (1 + x ^ 2) :=
  funext fun x ↦ (hasDerivAt_potA x).deriv

private theorem deriv_deriv_potA :
    deriv (deriv potA) = fun x ↦ 1 - 2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2 := by
  rw [deriv_potA]
  exact funext fun x ↦ (hasDerivAt_deriv_potA x).deriv

private theorem deriv_potB : deriv potB = fun y ↦ y := by
  funext y
  have h := (hasDerivAt_pow 2 y).div_const 2
  refine (h.congr_deriv ?_).deriv
  simp

private theorem deriv_deriv_potB : deriv (deriv potB) = fun _ ↦ 1 := by
  rw [deriv_potB]
  exact funext fun y ↦ (hasDerivAt_id y).deriv

private theorem deriv_potC : deriv potC = fun x ↦ 16 * (x - 1) / (1 + 4 * (x - 1) ^ 2) ^ 2 :=
  funext fun x ↦ (hasDerivAt_potC x).deriv

private theorem deriv_deriv_potC : deriv (deriv potC) =
    fun x ↦ 16 * (1 - 12 * (x - 1) ^ 2) / (1 + 4 * (x - 1) ^ 2) ^ 3 := by
  rw [deriv_potC]
  exact funext fun x ↦ (hasDerivAt_deriv_potC x).deriv

private theorem deriv_potD : deriv potD = fun y ↦ 2 * y / (1 + y ^ 2) ^ 2 :=
  funext fun y ↦ (hasDerivAt_potD y).deriv

private theorem deriv_deriv_potD :
    deriv (deriv potD) = fun y ↦ 2 * (1 - 3 * y ^ 2) / (1 + y ^ 2) ^ 3 := by
  rw [deriv_potD]
  exact funext fun y ↦ (hasDerivAt_deriv_potD y).deriv

private theorem contDiff_potA {n : WithTop ℕ∞} : ContDiff ℝ n potA :=
  ((contDiff_id.pow 2).div_const 2).sub
    ((contDiff_const.add (contDiff_id.pow 2)).log fun x ↦ (one_add_sq_pos x).ne')

private theorem contDiff_potB {n : WithTop ℕ∞} : ContDiff ℝ n potB :=
  (contDiff_id.pow 2).div_const 2

private theorem contDiff_potC {n : WithTop ℕ∞} : ContDiff ℝ n potC :=
  contDiff_const.div
    (contDiff_const.add (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2)))
    fun x ↦ (one_add_four_mul_sq_pos x).ne'

private theorem contDiff_potD {n : WithTop ℕ∞} : ContDiff ℝ n potD :=
  (contDiff_id.pow 2).div (contDiff_const.add (contDiff_id.pow 2)) fun y ↦ (one_add_sq_pos y).ne'

/-! ### The function -/

/-- The function `x² / 2 - log (1 + x²) + y² / 2 - 2 y² / ((1 + y²) (1 + 4 (x - 1)²))` on the
Euclidean plane. -/
noncomputable def saddlePairPotential (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  z 0 ^ 2 / 2 - Real.log (1 + z 0 ^ 2) + z 1 ^ 2 / 2 -
    2 * z 1 ^ 2 / ((1 + z 1 ^ 2) * (1 + 4 * (z 0 - 1) ^ 2))

@[simp]
theorem saddlePairPotential_apply (z : EuclideanSpace ℝ (Fin 2)) :
    saddlePairPotential z = z 0 ^ 2 / 2 - Real.log (1 + z 0 ^ 2) + z 1 ^ 2 / 2 -
      2 * z 1 ^ 2 / ((1 + z 1 ^ 2) * (1 + 4 * (z 0 - 1) ^ 2)) :=
  (rfl)

private theorem saddlePairPotential_eq : saddlePairPotential = sumAddProd potA potB potC potD := by
  funext z
  have h1 := (one_add_sq_pos (z 1)).ne'
  have h2 := (one_add_four_mul_sq_pos (z 0)).ne'
  simp only [saddlePairPotential_apply, sumAddProd_apply, potA, potB, potC, potD]
  field_simp
  ring

/-- The function is smooth. -/
theorem contDiff_saddlePairPotential {n : WithTop ℕ∞} : ContDiff ℝ n saddlePairPotential := by
  rw [saddlePairPotential_eq]
  exact contDiff_sumAddProd contDiff_potA contDiff_potB contDiff_potC contDiff_potD

/-- **The critical points.** The function has exactly five critical points: `(0, 0)`, `(1, 0)`,
`(-1, 0)`, `(1, 1)` and `(1, -1)`. -/
theorem fderiv_saddlePairPotential_eq_zero_iff {z : EuclideanSpace ℝ (Fin 2)} :
    fderiv ℝ saddlePairPotential z = 0 ↔
      (z 0 = 0 ∧ z 1 = 0) ∨ (z 0 = 1 ∧ z 1 = 0) ∨ (z 0 = -1 ∧ z 1 = 0) ∨
        (z 0 = 1 ∧ z 1 = 1) ∨ (z 0 = 1 ∧ z 1 = -1) := by
  rw [saddlePairPotential_eq, fderiv_sumAddProd_eq_zero_iff
    (contDiff_potA.differentiable one_ne_zero) (contDiff_potB.differentiable one_ne_zero)
    (contDiff_potC.differentiable one_ne_zero) (contDiff_potD.differentiable one_ne_zero),
    deriv_potA, deriv_potB, deriv_potC, deriv_potD]
  generalize z 0 = x
  generalize z 1 = y
  simp only [potC, potD]
  have hx := (one_add_sq_pos x).ne'
  have hy := (one_add_sq_pos y).ne'
  have ht := (one_add_four_mul_sq_pos x).ne'
  constructor
  · rintro ⟨h1, h2⟩
    -- The two equations, cleared of denominators.
    have e1 : x * (x ^ 2 - 1) * (1 + 4 * (x - 1) ^ 2) ^ 2 * (1 + y ^ 2) +
        16 * (x - 1) * y ^ 2 * (1 + x ^ 2) = 0 := by
      have := congrArg (· * ((1 + x ^ 2) * (1 + 4 * (x - 1) ^ 2) ^ 2 * (1 + y ^ 2))) h1
      simp only [zero_mul] at this
      rw [← this]
      field_simp
      ring
    have e2 : y * ((1 + y ^ 2) ^ 2 * (1 + 4 * (x - 1) ^ 2) - 4) = 0 := by
      have := congrArg (· * ((1 + y ^ 2) ^ 2 * (1 + 4 * (x - 1) ^ 2))) h2
      simp only [zero_mul] at this
      rw [← this]
      field_simp
      ring
    rcases eq_or_ne y 0 with rfl | hy0
    · -- On the axis `y = 0`.
      have e1' : x * ((x - 1) * (x + 1)) = 0 := by
        have h : x * ((x - 1) * (x + 1)) * (1 + 4 * (x - 1) ^ 2) ^ 2 = 0 := by
          linear_combination e1
        exact (mul_eq_zero.1 h).resolve_right (pow_ne_zero 2 ht)
      rcases mul_eq_zero.1 e1' with h | h
      · exact Or.inl ⟨h, rfl⟩
      rcases mul_eq_zero.1 h with h | h
      · exact Or.inr (Or.inl ⟨by linarith, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by linarith, rfl⟩))
    · -- Off the axis: `(1 + y²)² (1 + 4 (x - 1)²) = 4` forces `x > 0`, then `x = 1`.
      have e2' : (1 + y ^ 2) ^ 2 * (1 + 4 * (x - 1) ^ 2) = 4 := by
        linarith [(mul_eq_zero.1 e2).resolve_left hy0]
      have hy2 : 0 < y ^ 2 := by positivity
      have h1 : 1 < (1 + y ^ 2) ^ 2 := by nlinarith
      have ht2 : 4 * (x - 1) ^ 2 < 3 := by
        nlinarith [mul_pos (sub_pos.2 h1) (one_add_four_mul_sq_pos x)]
      have hxpos : 0 < x := by
        by_contra h
        nlinarith [sq_nonneg x, not_lt.1 h]
      have hx1 : x = 1 := by
        by_contra hne
        have hbr : 0 < x * (x + 1) * (1 + 4 * (x - 1) ^ 2) ^ 2 * (1 + y ^ 2) +
            16 * y ^ 2 * (1 + x ^ 2) :=
          add_pos (mul_pos (mul_pos (mul_pos hxpos (by linarith)) (by positivity))
            (one_add_sq_pos y)) (mul_pos (mul_pos (by norm_num) hy2) (one_add_sq_pos x))
        have h0 : (x - 1) * (x * (x + 1) * (1 + 4 * (x - 1) ^ 2) ^ 2 * (1 + y ^ 2) +
            16 * y ^ 2 * (1 + x ^ 2)) = 0 := by
          linear_combination e1
        exact sub_ne_zero.2 hne ((mul_eq_zero.1 h0).resolve_right hbr.ne')
      subst hx1
      have hy1 : (y - 1) * (y + 1) = 0 := by
        have h0 : ((y - 1) * (y + 1)) * (y ^ 2 + 3) = 0 := by linear_combination e2'
        exact (mul_eq_zero.1 h0).resolve_right (by positivity)
      rcases mul_eq_zero.1 hy1 with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by linarith⟩)))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-! ### The gradient is Lipschitz -/

/-- A quotient with positive denominator `q` is bounded by `c` in absolute value as soon as its
numerator is bounded by `c * q`. -/
private theorem abs_div_le_of_abs_le {p q c : ℝ} (hq : 0 < q) (h : |p| ≤ c * q) : |p / q| ≤ c := by
  rw [abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact h

private theorem abs_deriv_deriv_potA_le (x : ℝ) : |1 - 2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2| ≤ 3 := by
  have h : |2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2| ≤ 2 :=
    abs_div_le_of_abs_le (by positivity) (abs_le.2 ⟨by nlinarith [sq_nonneg (x ^ 2)],
      by nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]⟩)
  calc |1 - 2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2|
      ≤ |(1 : ℝ)| + |2 * (1 - x ^ 2) / (1 + x ^ 2) ^ 2| := abs_sub _ _
    _ ≤ 3 := by rw [abs_one]; linarith

private theorem abs_potC_le (x : ℝ) : |-2 / (1 + 4 * (x - 1) ^ 2)| ≤ 2 :=
  abs_div_le_of_abs_le (one_add_four_mul_sq_pos x)
    (by rw [abs_neg, abs_two]; nlinarith [sq_nonneg (x - 1)])

private theorem abs_deriv_potC_le (x : ℝ) :
    |16 * (x - 1) / (1 + 4 * (x - 1) ^ 2) ^ 2| ≤ 4 := by
  have h1 : 4 * (x - 1) ≤ 1 + 4 * (x - 1) ^ 2 := by nlinarith [sq_nonneg (2 * (x - 1) - 1)]
  have h2 : -(4 * (x - 1)) ≤ 1 + 4 * (x - 1) ^ 2 := by nlinarith [sq_nonneg (2 * (x - 1) + 1)]
  have h3 : 1 + 4 * (x - 1) ^ 2 ≤ (1 + 4 * (x - 1) ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (x - 1), sq_nonneg ((x - 1) ^ 2)]
  exact abs_div_le_of_abs_le (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

private theorem abs_deriv_deriv_potC_le (x : ℝ) :
    |16 * (1 - 12 * (x - 1) ^ 2) / (1 + 4 * (x - 1) ^ 2) ^ 3| ≤ 48 := by
  have hu : 0 ≤ 4 * (x - 1) ^ 2 := by positivity
  have h3 : 1 + 3 * (4 * (x - 1) ^ 2) ≤ (1 + 4 * (x - 1) ^ 2) ^ 3 := by
    nlinarith [mul_nonneg hu hu, mul_nonneg hu (mul_nonneg hu hu)]
  exact abs_div_le_of_abs_le (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

private theorem abs_potD_le (y : ℝ) : |y ^ 2 / (1 + y ^ 2)| ≤ 1 :=
  abs_div_le_of_abs_le (one_add_sq_pos y) (by rw [abs_of_nonneg (sq_nonneg y)]; linarith)

private theorem abs_deriv_potD_le (y : ℝ) : |2 * y / (1 + y ^ 2) ^ 2| ≤ 1 := by
  have h1 : 2 * y ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (y - 1)]
  have h2 : -(2 * y) ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (y + 1)]
  have h3 : 1 + y ^ 2 ≤ (1 + y ^ 2) ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg (y ^ 2)]
  exact abs_div_le_of_abs_le (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

private theorem abs_deriv_deriv_potD_le (y : ℝ) :
    |2 * (1 - 3 * y ^ 2) / (1 + y ^ 2) ^ 3| ≤ 6 := by
  have hu : 0 ≤ y ^ 2 := sq_nonneg y
  have h3 : 1 + 3 * y ^ 2 ≤ (1 + y ^ 2) ^ 3 := by
    nlinarith [mul_nonneg hu hu, mul_nonneg hu (mul_nonneg hu hu)]
  exact abs_div_le_of_abs_le (by positivity) (abs_le.2 ⟨by linarith, by linarith⟩)

/-- The bound of a sum `a + c * d` from bounds of `a`, `c` and `d`. -/
private theorem abs_add_mul_le {a c d Ma Mc Md : ℝ} (ha : |a| ≤ Ma) (hc : |c| ≤ Mc)
    (hd : |d| ≤ Md) : |a + c * d| ≤ Ma + Mc * Md :=
  (abs_add_le _ _).trans (add_le_add ha (by
    rw [abs_mul]
    exact mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc)))

/-- **The gradient is Lipschitz.** -/
theorem lipschitzWith_gradient_saddlePairPotential :
    LipschitzWith (2 * 51) (∇ saddlePairPotential) := by
  rw [saddlePairPotential_eq]
  refine lipschitzWith_gradient_sumAddProd contDiff_potA contDiff_potB contDiff_potC
    contDiff_potD (fun x y ↦ ?_) (fun x y ↦ ?_) fun x y ↦ ?_
  · rw [deriv_deriv_potA, deriv_deriv_potC]
    exact (abs_add_mul_le (abs_deriv_deriv_potA_le x) (abs_deriv_deriv_potC_le x)
      (abs_potD_le y)).trans (by norm_num)
  · rw [deriv_potC, deriv_potD, ← zero_add (_ * _)]
    exact (abs_add_mul_le (abs_zero.le) (abs_deriv_potC_le x)
      (abs_deriv_potD_le y)).trans (by norm_num)
  · rw [deriv_deriv_potB, deriv_deriv_potD]
    exact (abs_add_mul_le (abs_one.le) (abs_potC_le x)
      (abs_deriv_deriv_potD_le y)).trans (by norm_num)

/-! ### Nondegeneracy, Morse indices and compact sublevels -/

/-- **The critical points are nondegenerate.** -/
theorem isNondegenerateCriticalPoint_saddlePairPotential {z : EuclideanSpace ℝ (Fin 2)}
    (hz : fderiv ℝ saddlePairPotential z = 0) :
    IsNondegenerateCriticalPoint saddlePairPotential z := by
  have hcases := fderiv_saddlePairPotential_eq_zero_iff.1 hz
  rw [saddlePairPotential_eq] at hz ⊢
  refine isNondegenerateCriticalPoint_sumAddProd contDiff_potA contDiff_potB contDiff_potC
    contDiff_potD hz ?_ ?_ ?_
  · simp only [deriv_potC, deriv_potD]
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1] <;> norm_num
  · simp only [deriv_deriv_potA, deriv_deriv_potC, potD]
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1] <;> norm_num
  · simp only [deriv_deriv_potB, deriv_deriv_potD, potC]
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      rw [h0, h1] <;> norm_num

/-- **The function is a Morse function**: every critical point is nondegenerate. -/
theorem hasNondegenerateCriticalPointsOn_saddlePairPotential :
    HasNondegenerateCriticalPointsOn saddlePairPotential univ :=
  hasNondegenerateCriticalPointsOn_iff.2 fun _ _ hz ↦
    isNondegenerateCriticalPoint_saddlePairPotential hz

/-- The function has finitely many critical points. -/
theorem finite_setOf_fderiv_saddlePairPotential_eq_zero :
    {z | fderiv ℝ saddlePairPotential z = 0}.Finite := by
  refine (Set.toFinite ({!₂[0, 0], !₂[1, 0], !₂[-1, 0], !₂[1, 1], !₂[1, -1]} :
    Set (EuclideanSpace ℝ (Fin 2)))).subset fun z hz ↦ ?_
  have key : ∀ a b : ℝ, z 0 = a → z 1 = b → z = !₂[a, b] := fun a b h0 h1 ↦
    PiLp.ext <| Fin.forall_fin_two.2 ⟨by simpa using h0, by simpa using h1⟩
  rcases fderiv_saddlePairPotential_eq_zero_iff.1 hz with
    ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    rw [key _ _ h0 h1] <;> simp

/-- The critical point `(0, 0)` is a saddle. -/
theorem morseIndex_saddlePairPotential_zero : morseIndex saddlePairPotential !₂[0, 0] = 1 := by
  have hz : fderiv ℝ saddlePairPotential !₂[0, 0] = 0 :=
    fderiv_saddlePairPotential_eq_zero_iff.2 (Or.inl ⟨by simp, by simp⟩)
  rw [saddlePairPotential_eq] at hz ⊢
  refine morseIndex_sumAddProd_eq_one contDiff_potA contDiff_potB contDiff_potC contDiff_potD hz
    ?_ ?_
  · norm_num [deriv_potC, deriv_potD]
  · norm_num [deriv_deriv_potA, deriv_deriv_potB, deriv_deriv_potC, deriv_deriv_potD, potC, potD]

/-- The critical point `(1, 0)` is a saddle. -/
theorem morseIndex_saddlePairPotential_one : morseIndex saddlePairPotential !₂[1, 0] = 1 := by
  have hz : fderiv ℝ saddlePairPotential !₂[1, 0] = 0 :=
    fderiv_saddlePairPotential_eq_zero_iff.2 (Or.inr (Or.inl ⟨by simp, by simp⟩))
  rw [saddlePairPotential_eq] at hz ⊢
  refine morseIndex_sumAddProd_eq_one contDiff_potA contDiff_potB contDiff_potC contDiff_potD hz
    ?_ ?_
  · norm_num [deriv_potC, deriv_potD]
  · norm_num [deriv_deriv_potA, deriv_deriv_potB, deriv_deriv_potC, deriv_deriv_potD, potC, potD]

/-- **The sublevel sets are compact.** The function is at least `(x² + y²) / 4 - 5 / 4 - log 4`. -/
theorem isCompact_sublevel_saddlePairPotential (c : ℝ) :
    IsCompact {z | saddlePairPotential z ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (contDiff_saddlePairPotential (n := 0)).continuous continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (r := √(4 * c + 5 + 4 * Real.log 4))).subset fun z hz ↦ ?_
  have hz' : saddlePairPotential z ≤ c := hz
  rw [saddlePairPotential_apply] at hz'
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  refine Real.sqrt_le_sqrt ?_
  have hlog : Real.log (1 + z 0 ^ 2) ≤ (1 + z 0 ^ 2) / 4 - 1 + Real.log 4 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + z 0 ^ 2) / 4)
    rw [Real.log_div (one_add_sq_pos _).ne' (by norm_num)] at h
    linarith
  have hfrac : 2 * z 1 ^ 2 / ((1 + z 1 ^ 2) * (1 + 4 * (z 0 - 1) ^ 2)) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (z 1), sq_nonneg (z 0 - 1),
      mul_nonneg (sq_nonneg (z 1)) (sq_nonneg (z 0 - 1))]
  linarith [sq_nonneg (z 1)]

end TauCeti
