import Cartan.Defs

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace Cartan.BindingCayleyColumns

set_option backward.isDefEq.respectTransparency false

def center (time label height : ℝ) : Coords 6 := ![time, label, height, 0, 0, 0]

def insertMeridian : Vec 3 →L[ℝ] Vec 6 := LinearMap.toContinuousLinearMap
  { toFun := fun vec => !₂[vec 0, vec 1, 0, 0, 0, vec 2]
    map_add' := by intro first second; ext idx; fin_cases idx <;> simp
    map_smul' := by intro scalar vec; ext idx; fin_cases idx <;> simp }

theorem inner_insert (first second : Vec 3) :
    ⟪insertMeridian first, insertMeridian second⟫_ℝ = ⟪first, second⟫_ℝ := by
  simp [insertMeridian, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]

def skewOf (vec : Coords 6) : Mat := !![0,-vec 3,vec 4;vec 3,0,-vec 5;-vec 4,vec 5,0]

def cayley (skew : Mat) := (1 + skew) * (1 - skew)⁻¹

def diagonalOf (point : Vec 3) : Mat := frameMatrix !₂[point 0, point 1, 0, 0, 0]

def observe : Mat × ℝ →L[ℝ] Vec 6 := LinearMap.toContinuousLinearMap
  { toFun := fun pair => !₂[(pair.1 0 0 - pair.1 1 1) * √2 / 2,
      (pair.1 0 0 + pair.1 1 1 - 2 * pair.1 2 2) * √6 / 6,
      pair.1 0 1 * √2, pair.1 0 2 * √2, pair.1 1 2 * √2, pair.2]
    map_add' := by intro first second; ext idx; fin_cases idx <;> simp <;> ring
    map_smul' := by intro scalar vec; ext idx; fin_cases idx <;> simp <;> ring }

theorem chart_observe (points : Field (Vec 3)) (coord : Coords 6) :
    tubeChart points coord =
      let point := parallelSlice points (coord 0) (coord 1) (coord 2)
      let rotation := cayley (skewOf coord)
      observe (rotation * diagonalOf point * rotationᵀ, point 2) := by
  ext idx
  fin_cases idx <;> rfl

theorem chart_center (points : Field (Vec 3)) (time label height : ℝ) :
    tubeChart points (center time label height) = insertMeridian (parallelSlice points time label height) := by
  have zeroSkew : skewOf (center time label height) = 0 := by
    ext row col; fin_cases row <;> fin_cases col <;> simp [skewOf, center]
  rw [chart_observe]
  simp only [zeroSkew, cayley, add_zero, sub_zero, inv_one, one_mul, Matrix.transpose_one, mul_one]
  let point := parallelSlice points time label height
  change observe (diagonalOf point, point 2) = insertMeridian point
  ext idx
  fin_cases idx <;> norm_num [observe, diagonalOf, frameMatrix, insertMeridian] <;> ring_nf <;>
    norm_num <;> ring

theorem cayley_line_deriv (gen : Mat) :
    HasDerivAt (fun arg : ℝ => cayley (arg • gen)) (gen + gen) 0 := by
  have linear : HasDerivAt (fun arg : ℝ => arg • gen) gen 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const gen
  have minus := (hasDerivAt_const (0 : ℝ) (1 : Mat)).sub linear
  have invert := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Matˣ)).comp_hasDerivAt_of_eq 0 minus (by simp)
  have hi : HasDerivAt (fun arg : ℝ => (1 - arg • gen)⁻¹) gen 0 := by
    simpa! [Matrix.nonsing_inv_eq_ringInverse, Function.comp_def, ContinuousLinearMap.mulLeftRight_apply] using invert
  have hd := (((hasDerivAt_const (0 : ℝ) (1 : Mat)).add linear).mul hi)
  convert hd using 1 <;> first | rfl | simp

def rotatedTangent (gen diag : Mat) : Mat := (gen + gen) * diag + diag * (gen + gen)ᵀ

theorem orbit_line_deriv (gen : Mat) (point : Vec 3) :
    HasDerivAt (fun arg : ℝ => let rot := cayley (arg • gen)
      observe (rot * diagonalOf point * rotᵀ, point 2))
      (observe (rotatedTangent gen (diagonalOf point), 0)) 0 := by
  let transposeMap : Mat →L[ℝ] Mat :=
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap
  have rot := cayley_line_deriv gen
  have tr : HasDerivAt (fun arg : ℝ => (cayley (arg • gen))ᵀ) (gen + gen)ᵀ 0 :=
    transposeMap.hasFDerivAt.comp_hasDerivAt 0 rot
  have product := (rot.mul_const (diagonalOf point)).mul tr
  have total := observe.hasFDerivAt.comp_hasDerivAt 0 (product.prodMk (hasDerivAt_const (0 : ℝ) (point 2)))
  simpa! [Function.comp_def, cayley, rotatedTangent] using total

def generator (idx : Fin 3) : Mat := skewOf (Function.update (0 : Coords 6) (idx.natAdd 3) 1)

theorem orbit_velocity (points : Field (Vec 3)) (time label height : ℝ) (idx : Fin 3) :
    coordinateDeriv (tubeChart points) (center time label height) (idx.natAdd 3) =
    observe (rotatedTangent (generator idx) (diagonalOf (parallelSlice points time label height)), 0) := by
  let coord := center time label height
  let point := parallelSlice points time label height
  have orbit (arg : ℝ) : tubeChart points (Function.update coord (idx.natAdd 3) arg) =
      let rot := cayley (arg • generator idx)
      observe (rot * diagonalOf point * rotᵀ, point 2) := by
    rw [chart_observe]
    have skewEq : skewOf (Function.update coord (idx.natAdd 3) arg) = arg • generator idx := by
      ext row col
      fin_cases idx <;> fin_cases row <;> fin_cases col <;>
        simp [skewOf, generator, coord, center, Function.update, Pi.single, Fin.natAdd]
    simp only [skewEq]
    fin_cases idx <;> simp [coord, point, center, Function.update, Fin.natAdd]
  unfold coordinateDeriv
  change deriv (fun arg => tubeChart points (Function.update coord (idx.natAdd 3) arg)) (coord (idx.natAdd 3)) = _
  have zeroCoord : coord (idx.natAdd 3) = 0 := by fin_cases idx <;> rfl
  rw [funext orbit, zeroCoord]
  exact (orbit_line_deriv _ _).deriv

theorem orbit_orthogonal (points : Field (Vec 3)) (time label height : ℝ) (idx : Fin 3) (vec : Vec 3) :
    ⟪coordinateDeriv (tubeChart points) (center time label height) (idx.natAdd 3), insertMeridian vec⟫_ℝ = 0 := by
  rw [orbit_velocity, EuclideanSpace.inner_eq_star_dotProduct]
  fin_cases idx <;> simp [observe, rotatedTangent, insertMeridian, generator, skewOf, diagonalOf,
    frameMatrix, dotProduct, Matrix.mul_apply, Fin.sum_univ_succ, Function.update, Fin.natAdd,
    Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]

end Cartan.BindingCayleyColumns
