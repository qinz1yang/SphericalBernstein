import Cartan.Lib.EquatorRotationDensity
import Cartan.Lib.EquatorLatitudeCoordinates
import Cartan.Lib.RoundCodimensionTwoTrace

noncomputable section

open Finset
open scoped InnerProductSpace

namespace Cartan.EquatorLatitudeArea

open Cartan.Round Cartan.Polar Cartan.Polar.Latitude

theorem rotation_square_sum {size : ℕ} (position covector : Fin size → ℝ) :
    ∑ row, ∑ col ∈ Ioi row, (position row * covector col - position col * covector row) ^ 2 =
      (∑ row, position row ^ 2) * (∑ row, covector row ^ 2) - (∑ row, position row * covector row) ^ 2 := by
  classical
  let term := fun row col => (position row * covector col - position col * covector row) ^ 2
  let upper := fun row col => if row < col then term row col else 0
  have split (row col) : term row col = upper row col + upper col row := by
    rcases lt_trichotomy row col with hlt | rfl | hgt
    · simp [upper, hlt, hlt.asymm]
    · simp [upper, term]
    · simp [upper, hgt, hgt.asymm, term]; ring
  have half : (∑ row, ∑ col, term row col) = 2 * ∑ row, ∑ col ∈ Ioi row, term row col := by
    conv_lhs => simp only [split, sum_add_distrib]
    rw [sum_comm (f := fun row col => upper col row)]
    have hup (row) : (∑ col, upper row col) = ∑ col ∈ Ioi row, term row col := by
      simp only [upper, ← sum_filter]
      congr 1; ext; simp
    simp_rw [hup]; ring
  have expansion (row col) : term row col = position row ^ 2 * covector col ^ 2 +
      covector row ^ 2 * position col ^ 2 - 2 * (position row * covector row) * (position col * covector col) := by
    dsimp [term]; ring
  change (∑ row, ∑ col ∈ Ioi row, term row col) = _
  conv at half => lhs; simp only [expansion, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  nlinarith only [half]

theorem slope_trace {dim : ℕ} (height : Vec (dim + 6) → ℝ) {point : Vec (dim + 6)}
    (hp : point ∈ inSpace (equator dim)) (tangent : Fin (dim + 4) → Vec (dim + 6))
    (hind : LinearIndependent ℝ tangent) (hrad : ∀ idx, ⟪tangent idx, point⟫_ℝ = 0)
    (hvert : ∀ idx, ⟪tangent idx, equatorUnitNormal dim point⟫_ℝ = 0) :
    (∑ row, ∑ col, (Matrix.gram ℝ tangent)⁻¹ row col *
      (fderiv ℝ height point (tangent col) * fderiv ℝ height point (tangent row))) =
      equatorSlopeSq dim height point := by
  let deriv := fderiv ℝ height point
  let normal := equatorUnitNormal dim point
  let form := deriv.toLinearMap.smulRight deriv.toLinearMap
  have coord (idx : Fin (dim + 6)) (vec : Vec (dim + 6)) : ⟪axis idx, vec⟫_ℝ = vec idx := by
    simp [axis, EuclideanSpace.inner_single_left]
  have hlast : point (Fin.last (dim + 5)) = 0 := (mem_base.mp hp).2
  have htrace := codimensionTwo_frame_trace tangent point normal form hind
    (by simp [real_inner_self_eq_norm_sq, (mem_base.mp hp).1])
    (by simp [normal, equatorUnitNormal, axis])
    (by rw [real_inner_comm]; exact (coord _ point).trans hlast) hrad hvert
  change (∑ row, ∑ col, (Matrix.gram ℝ tangent)⁻¹ row col * form (tangent col) (tangent row)) = _
  rw [← htrace, Fin.sum_univ_castSucc]
  let position := fun idx : Fin (dim + 5) => point idx.castSucc
  let coeff := fun idx : Fin (dim + 5) => deriv (axis idx.castSucc)
  have hnorm : (∑ idx, position idx ^ 2) = 1 := by
    have normSq := EuclideanSpace.real_norm_sq_eq point
    rw [(mem_base.mp hp).1, one_pow, Fin.sum_univ_castSucc] at normSq
    simpa [position, hlast, Real.norm_eq_abs] using normSq.symm
  have evalPoint : (∑ idx, position idx * coeff idx) = deriv point := by
    have hexp := (EuclideanSpace.basisFun (Fin (dim + 6)) ℝ).toBasis.sum_repr point
    have obs := congrArg deriv hexp
    simpa [Fin.sum_univ_castSucc, hlast, position, coeff, axis] using obs
  have projHoriz (idx : Fin (dim + 5)) :
      form (axis idx.castSucc - ⟪axis idx.castSucc, point⟫_ℝ • point - ⟪axis idx.castSucc, normal⟫_ℝ • normal)
        (axis idx.castSucc - ⟪axis idx.castSucc, point⟫_ℝ • point - ⟪axis idx.castSucc, normal⟫_ℝ • normal) =
          (coeff idx - position idx * deriv point) ^ 2 := by
    have hzero : ⟪axis idx.castSucc, normal⟫_ℝ = 0 := by
      rw [coord]; simp [normal, equatorUnitNormal, axis, PiLp.single_apply]
    simp [hzero, coord, form, coeff, position, sq]
  have projVert : axis (Fin.last (dim + 5)) - ⟪axis (Fin.last (dim + 5)), point⟫_ℝ • point -
      ⟪axis (Fin.last (dim + 5)), normal⟫_ℝ • normal = 0 := by
    simp only [coord, hlast]; simp [normal, equatorUnitNormal, axis]
  simp only [projHoriz, projVert, map_zero, LinearMap.zero_apply, add_zero]
  have heval (row col : Fin (dim + 5)) : equatorRotationDeriv row col height point =
      position row * coeff col - position col * coeff row := by
    simp [equatorRotationDeriv, position, coeff, deriv]
  simp only [equatorSlopeSq, heval, rotation_square_sum, hnorm, one_mul, evalPoint]
  have expand (idx) : (coeff idx - position idx * deriv point) ^ 2 = coeff idx ^ 2 -
      (position idx * coeff idx) * (2 * deriv point) + position idx ^ 2 * (deriv point) ^ 2 := by ring
  simp_rw [expand, sum_add_distrib, sum_sub_distrib, ← sum_mul, hnorm, evalPoint]; ring

end Cartan.EquatorLatitudeArea
