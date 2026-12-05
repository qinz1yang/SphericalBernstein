import Cartan.Lib.FoldedLabelReflection

noncomputable section

open Polynomial
open scoped ContDiff

namespace Cartan.BindingOddBandPolynomials

private theorem paired_difference (poly : ℝ[X]) (count : ℕ) (value : ℝ) :
    (∑ index ∈ Finset.range (2 * count), poly.coeff index * value ^ index) -
      (∑ index ∈ Finset.range (2 * count), poly.coeff index * (-value) ^ index) =
      2 * ∑ index ∈ Finset.range count, poly.coeff (2 * index + 1) * value ^ (2 * index + 1) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [show 2 * (count + 1) = 2 * count + 1 + 1 by omega]
    simp only [Finset.sum_range_succ, (even_two_mul count).neg_pow,
      (show Odd (2 * count + 1) from ⟨count, rfl⟩).neg_pow]
    linear_combination ih

theorem odd_expansion (poly : ℝ[X]) (band : ℕ) (degree : poly.natDegree ≤ 2 * band + 1)
    (parity : ∀ value, poly.eval (-value) = -poly.eval value) (value : ℝ) :
    poly.eval value = ∑ index ∈ Finset.range (band + 1), poly.coeff (2 * index + 1) * value ^ (2 * index + 1) := by
  have bound : poly.natDegree < 2 * (band + 1) := by omega
  have expansion := paired_difference poly (band + 1) value
  rw [← Polynomial.eval_eq_sum_range' bound, ← Polynomial.eval_eq_sum_range' bound, parity] at expansion
  linarith

def evenFactor (poly : ℝ[X]) (band : ℕ) (square cubicSquare : ℝ) : ℝ :=
  ∑ index ∈ Finset.range (band + 1), poly.coeff (2 * index + 1) *
    square ^ (3 * (band - index)) * cubicSquare ^ index

@[fun_prop] theorem evenFactor_smooth {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    (poly : ℝ[X]) (band : ℕ) {square cubicSquare : Space → ℝ} (hs : ContDiff ℝ ∞ square)
    (hc : ContDiff ℝ ∞ cubicSquare) : ContDiff ℝ ∞ (fun point => evenFactor poly band (square point) (cubicSquare point)) := by
  unfold evenFactor
  fun_prop

theorem homogenize (poly : ℝ[X]) (band : ℕ) (degree : poly.natDegree ≤ 2 * band + 1)
    (parity : ∀ value, poly.eval (-value) = -poly.eval value) (radius value : ℝ) :
    (radius ^ 3 * value) * evenFactor poly band (radius ^ 2) ((radius ^ 3 * value) ^ 2) =
      radius ^ (6 * band + 3) * poly.eval value := by
  rw [odd_expansion poly band degree parity, evenFactor, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro index member
  have hi := Finset.mem_range.mp member
  have radial : (radius ^ 2) ^ (3 * (band - index)) * ((radius ^ 3) ^ 2) ^ index * radius ^ 3
      = radius ^ (6 * band + 3) := by
    simp only [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [← radial, pow_succ value (2 * index), pow_mul value 2 index, mul_pow, mul_pow]
  ring

def chebPoly (band : ℕ) : ℝ[X] := Polynomial.Chebyshev.T ℝ ((2 * band + 1 : ℕ) : ℤ)

def legendrePoly (band : ℕ) : ℝ[X] :=
  ((shiftedLegendre (2 * band + 1)).map (Int.castRingHom ℝ)).comp ((1 - X) * C (1 / 2 : ℝ))

theorem eval_legendre (band : ℕ) (value : ℝ) : (legendrePoly band).eval value = legendre (2 * band + 1) value := by
  simp [legendrePoly, legendre, Polynomial.eval_comp, Polynomial.eval_map, div_eq_mul_inv]

theorem cheb_homogenize (band : ℕ) (radius value : ℝ) :
    (radius ^ 3 * value) * evenFactor (chebPoly band) band (radius ^ 2) ((radius ^ 3 * value) ^ 2) =
      radius ^ (6 * band + 3) * cheb (2 * band + 1) value := by
  apply homogenize
  · rw [chebPoly, Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  · exact FoldedLabelReflection.odd_cheb band

theorem legendre_homogenize (band : ℕ) (radius value : ℝ) :
    (radius ^ 3 * value) * evenFactor (legendrePoly band) band (radius ^ 2) ((radius ^ 3 * value) ^ 2) =
      radius ^ (6 * band + 3) * legendre (2 * band + 1) value := by
  rw [← eval_legendre]
  apply homogenize
  · have affine : ((1 - X : ℝ[X]) * C (1 / 2 : ℝ)).natDegree ≤ 1 := by compute_degree
    exact Polynomial.natDegree_comp_le.trans <| (Nat.mul_le_mul Polynomial.natDegree_map_le affine).trans
      (by simp)
  · simpa only [eval_legendre] using FoldedLabelReflection.odd_legendre band

end Cartan.BindingOddBandPolynomials
