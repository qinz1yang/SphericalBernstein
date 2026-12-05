import Cartan.Lib.FoldedSliceParity
import Cartan.Lib.MovingSplineSpans

noncomputable section

open Polynomial Finset
open scoped ContDiff

namespace Cartan.FoldedBindingPolynomials

def homogeneous (degree : ℕ) (coeff : ℕ → ℝ) (pos : ℝ × ℝ) : ℝ :=
  ∑ index ∈ range (degree + 1), coeff index * pos.1 ^ (3 * (degree - index)) * pos.2 ^ index

theorem homogeneous_smooth (degree : ℕ) (coeff : ℕ → ℝ) : ContDiff ℝ ∞ (homogeneous degree coeff) := by
  unfold homogeneous
  fun_prop

theorem homogeneous_eq (degree : ℕ) (coeff : ℕ → ℝ) (radial arg : ℝ) :
    homogeneous degree coeff (radial, radial ^ 3 * arg) =
      radial ^ (3 * degree) * ∑ index ∈ range (degree + 1), coeff index * arg ^ index := by
  unfold homogeneous
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index hi
  have bound := Finset.mem_range.mp hi
  have powers : 3 * (degree - index) + 3 * index = 3 * degree := by omega
  simp only [mul_pow, ← pow_mul]
  rw [← powers, pow_add]
  ring

def legendrePoly (degree : ℕ) : ℝ[X] := ((shiftedLegendre degree).map (Int.castRingHom ℝ)).comp
  (C (2 : ℝ)⁻¹ * (1 - X))

theorem legendrePoly_eval (degree : ℕ) (value : ℝ) : (legendrePoly degree).eval value = legendre degree value := by
  simp only [legendrePoly, eval_comp, eval_mul, eval_C, eval_sub, eval_one, eval_X, legendre, eval_map]
  rw [div_eq_inv_mul]

theorem legendrePoly_degree (degree : ℕ) : (legendrePoly degree).natDegree ≤ degree := by
  have linear : (C (2 : ℝ)⁻¹ * (1 - X) : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le ..).trans ((natDegree_sub_le ..).trans (by simp))
  exact natDegree_comp_le.trans ((Nat.mul_le_mul (natDegree_map_le.trans (natDegree_shiftedLegendre _).le)
    linear).trans_eq (Nat.mul_one _))

def turnPoly (band : ℕ) : ℝ[X] := (Chebyshev.T ℝ band).comp (C 2 * X - 1)

theorem turnPoly_eval (band : ℕ) (value : ℝ) : (turnPoly band).eval value = cheb band (2 * value - 1) := by
  simp [turnPoly, cheb]

theorem turnPoly_degree (band : ℕ) : (turnPoly band).natDegree ≤ band := by
  have linear : (C 2 * X - 1 : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le ..).trans <|
    max_le ((natDegree_C_mul_le ..).trans (by simp)) (by simp)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul (by simp [Chebyshev.natDegree_T] :
    (Chebyshev.T ℝ (band : ℤ)).natDegree ≤ band) linear).trans_eq (Nat.mul_one _))

private theorem paired_sum (terms : ℕ → ℝ) (count : ℕ) :
    ∑ index ∈ range (2 * count), terms index =
      ∑ index ∈ range count, (terms (2*index) + terms (2*index+1)) := by
  induction count with
  | zero => simp
  | succ count ih => rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]; ring

theorem odd_expansion (poly : ℝ[X]) (band : ℕ) (bound : poly.natDegree ≤ 2 * band + 1)
    (parity : ∀ value, poly.eval (-value) = -poly.eval value) (value : ℝ) :
    poly.eval value = value * ∑ index ∈ range (band + 1), poly.coeff (2*index+1) * (value^2)^index := by
  have bound' : poly.natDegree < 2 * (band+1) := by omega
  have expand (arg : ℝ) := (eval_eq_sum_range' bound' arg).trans (paired_sum _ (band + 1))
  have diff := congrArg (fun val => poly.eval value - val) (parity value)
  change poly.eval value - poly.eval (-value) = poly.eval value - -poly.eval value at diff
  rw [expand value, expand (-value), ← sum_sub_distrib] at diff
  have terms (index : ℕ) : (poly.coeff (2*index) * value ^ (2*index) +
      poly.coeff (2*index+1) * value ^ (2*index+1)) -
      (poly.coeff (2*index) * (-value) ^ (2*index) + poly.coeff (2*index+1) * (-value) ^ (2*index+1)) =
      2 * value * (poly.coeff (2*index+1) * (value^2)^index) := by
    simp [pow_succ, pow_mul] <;> ring
  simp_rw [terms] at diff
  rw [← Finset.mul_sum] at diff
  rw [← expand value] at diff
  linarith

theorem odd_homogeneous (poly : ℝ[X]) (band : ℕ) (bound : poly.natDegree ≤ 2*band+1)
    (parity : ∀ value, poly.eval (-value) = -poly.eval value) (radius sine : ℝ) :
    (radius^3*sine) * homogeneous band (fun index => poly.coeff (2*index+1))
        (radius^2, (radius^3*sine)^2) = radius^3 * (radius^2)^(3*band) * poly.eval sine := by
  rw [show (radius ^ 3 * sine)^2 = (radius^2)^3 * sine^2 by ring, homogeneous_eq,
    odd_expansion poly band bound parity sine]
  ring

theorem row_at_zero (coeff : List ℚ) {scale : ℝ} (nonzero : scale ≠ 0) :
    ContDiffAt ℝ ∞ (radialRowAt scale coeff) 0 := by
  have denom : stretch scale 0 ≠ 0 := by simpa [stretch] using nonzero
  have smoothNative : ContDiffAt ℝ ∞ (native scale) 0 := contDiffAt_id.div (by unfold stretch; fun_prop) denom
  have smoothPolys := MovingSplineSpans.cheb_smooth
  unfold radialRowAt
  fun_prop

end Cartan.FoldedBindingPolynomials
