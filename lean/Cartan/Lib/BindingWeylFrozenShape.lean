import Cartan.Lib.BindingWeylJetAlgebra

noncomputable section

namespace Cartan.BindingWeylFrozenShape

open BindingDiagonalTrace BindingWeylJetAlgebra

def velocity (first second : ℝ) (axial height : Jet) : Fin 2 → Vec 4 :=
  ![!₂[1, 0, componentX first second axial.grad, componentX first second height.grad],
    !₂[0, 1, componentY first second axial.grad, componentY first second height.grad]]

def acceleration (first second : ℝ) (axial height : Jet) : Fin 2 → Fin 2 → Vec 4 :=
  ![![!₂[0, 0, hessXX first second axial, hessXX first second height],
      !₂[0, 0, hessXY first second axial, hessXY first second height]],
    ![!₂[0, 0, hessYX first second axial, hessYX first second height],
      !₂[0, 0, hessYY first second axial, hessYY first second height]]]

theorem raw_cofactor (first second axial height axialX axialY heightX heightY : ℝ) :
    WithLp.toLp 2 (exteriorNormal (![![first, second, axial, height], ![1, 0, axialX, heightX],
      ![0, 1, axialY, heightY]] : Fin 3 → Fin 4 → ℝ)) =
    let lower := first * heightX + second * heightY - height
    let upper := axial - (first * axialX + second * axialY)
    (!₂[-lower * axialX - upper * heightX, -lower * axialY - upper * heightY, lower, upper] : Vec 4) := by
  ext entry; fin_cases entry <;> norm_num [exteriorNormal, Matrix.det_fin_three, Fin.succAbove] <;> ring

def normalVector (first second : ℝ) (axial height : Jet) : Vec 4 :=
  let rad := first ^ 2 + second ^ 2
  let cub := 3 * first ^ 2 * second - second ^ 3
  let weight := planeNormal rad cub axial height
  let scale := (√(normalSq rad cub axial height))⁻¹
  !₂[scale * componentX first second weight, scale * componentY first second weight,
    scale * axialNormal rad cub height, scale * heightNormal rad cub axial]

theorem computed_normal (first second : ℝ) (axial height : Jet) :
    direction (WithLp.toLp 2 (exteriorNormal ![![first, second, axial.value, height.value],
      (velocity first second axial height 0).ofLp, (velocity first second axial height 1).ofLp])) =
      normalVector first second axial height := by
  let rad := first ^ 2 + second ^ 2
  let cub := 3 * first ^ 2 * second - second ^ 3
  let weight := planeNormal rad cub axial height
  let raw : Vec 4 := !₂[componentX first second weight, componentY first second weight,
    axialNormal rad cub height, heightNormal rad cub axial]
  have he : WithLp.toLp 2 (exteriorNormal ![![first, second, axial.value, height.value],
      (velocity first second axial height 0).ofLp, (velocity first second axial height 1).ofLp]) = raw := by
    refine (raw_cofactor first second axial.value height.value
      (componentX first second axial.grad) (componentY first second axial.grad)
      (componentX first second height.grad) (componentY first second height.grad)).trans ?_
    ext entry; fin_cases entry <;>
      simp [raw, weight, planeNormal, axialNormal, heightNormal, rad, cub, pairing_eq, componentX, componentY] <;> ring
  have hn : ‖raw‖ = √(normalSq rad cub axial height) := by
    rw [← Real.sqrt_sq (norm_nonneg raw), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    congr 1; simp [normalSq, rad, cub, pairing_eq, raw, weight]; ring
  rw [he, direction, hn]
  ext entry; fin_cases entry <;> rfl

theorem trace_inverse_two (metric form : SqMat 2) : (metric⁻¹ * form).trace =
    metric.det⁻¹ * (metric 1 1 * form 0 0 - metric 0 1 * form 1 0 -
      metric 1 0 * form 0 1 + metric 0 0 * form 1 1) := by
  simp [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, Matrix.trace,
    Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring

theorem computed_shape (first second : ℝ) (axial height : Jet) :
    let rad := first ^ 2 + second ^ 2
    let cub := 3 * first ^ 2 * second - second ^ 3
    let vel := velocity first second axial height
    let acc := acceleration first second axial height
    let normal := normalVector first second axial height
    ((Matrix.of fun row col => inner ℝ (vel row) (vel col))⁻¹ *
      Matrix.of fun row col => inner ℝ (acc row col) normal).trace =
    (√(normalSq rad cub axial height))⁻¹ * (determinant rad cub axial height)⁻¹ *
      (axialNormal rad cub height * contract rad cub axial height axial +
       heightNormal rad cub axial * contract rad cub axial height height) := by
  dsimp only
  let metric := Matrix.of fun row col => inner ℝ (velocity first second axial height row) (velocity first second axial height col)
  have hd : metric.det = determinant (first ^ 2 + second ^ 2) (3 * first ^ 2 * second - second ^ 3) axial height := by
    simp [metric, Matrix.det_fin_two, velocity, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_four, determinant, pairing_eq]; ring
  rw [trace_inverse_two, hd]
  simp [velocity, acceleration, normalVector, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_four, contract_eq]; ring

theorem trace_of_derivatives (dim : ℕ) (points : Field (Vec 4)) (first second : ℝ) (axial height : Jet)
    (regular : regularPair !₂[first, second])
    (hp : points first second = !₂[first, second, axial.value, height.value])
    (hv : ∀ axis, derivAxis axis points first second = velocity first second axial height axis)
    (ha : ∀ axis other, derivAxis axis (derivAxis other points) first second = acceleration first second axial height axis other) :
    (physicalGeometry dim points first second).trace =
      traceValue dim (first ^ 2 + second ^ 2) (3 * first ^ 2 * second - second ^ 3) axial height := by
  have hn : compactNormal points first second = normalVector first second axial height := by
    rw [compactNormal, hp, hv, hv]; exact computed_normal ..
  let rad := first ^ 2 + second ^ 2
  let cub := 3 * first ^ 2 * second - second ^ 3
  let scale := (√(normalSq rad cub axial height))⁻¹
  have hg : (∑ index : Fin 3, -(gap (normalVector first second axial height).ofLp index /
      gap (![first, second, axial.value, height.value] : Fin 4 → ℝ) index)) =
      -3 * scale * (planeNormal rad cub axial height).1 := by
    exact gap_sum first second scale (planeNormal rad cub axial height) regular
  unfold physicalGeometry; dsimp only
  simp only [hp, hn, hv, ha]
  rw [computed_shape, hg]
  change _ + _ + (dim - 1 : ℕ) * (-(scale * axialNormal rad cub height) / axial.value) = _
  simp only [traceValue, scale, rad, cub, div_eq_mul_inv]; ring

end Cartan.BindingWeylFrozenShape
