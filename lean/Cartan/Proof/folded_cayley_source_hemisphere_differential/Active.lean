import Cartan.Lib.FoldedCayleyMatrixScalarChart

noncomputable section

open Matrix Function
open scoped Matrix.Norms.Frobenius

namespace Cartan.CayleySourceHemisphere

open BindingCayleyColumns FoldedCayleyMatrixScalarChart

def weights (label : ℝ) : Coords 6 :=
  let point : Vec 3 := !₂[Real.cos label, Real.sin label, 0]
  ![1, Real.cos label, 1, 4 * sliceGap point 0, -2 * sliceGap point 1, -2 * sliceGap point 2]

theorem value_at_center (time label height : ℝ) :
    sourceChart (center time label height) = center time (Real.sin label) height := by
  have zeroSkew : skewOf (center time label height) = 0 := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [skewOf, center]
  simp only [sourceChart, zeroSkew, cayley, add_zero, sub_zero, inv_one, one_mul,
    Matrix.transpose_one, mul_one]
  ext slot
  fin_cases slot <;> norm_num [center, observe, diagonalOf, frameMatrix] <;> ring_nf <;> norm_num <;> ring

theorem active_column (time label height : ℝ) (index : Fin 3) :
    coordinateDeriv sourceChart (center time label height) (index.castAdd 3) =
      Pi.single (index.castAdd 3) (weights label (index.castAdd 3)) := by
  let base := center time label height
  let axis := index.castAdd 3
  have onLine (arg : ℝ) : sourceChart (update base axis arg) =
      center ((update base axis arg) 0) (Real.sin ((update base axis arg) 1))
        ((update base axis arg) 2) := by
    have fixed : update base axis arg = center ((update base axis arg) 0)
        ((update base axis arg) 1) ((update base axis arg) 2) := by
      funext slot
      fin_cases index <;> fin_cases slot <;> simp [axis, base, center, update, Fin.castAdd]
    exact (congrArg sourceChart fixed).trans (value_at_center ..)
  unfold coordinateDeriv
  change deriv (fun arg => sourceChart (update base axis arg)) (base axis) = _
  rw [funext onLine]
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro slot
  fin_cases index <;> fin_cases slot <;>
    simp [axis, base, center, update, Fin.castAdd, weights, Pi.single_apply] <;>
    first | exact hasDerivAt_id _ | exact Real.hasDerivAt_sin _ | exact hasDerivAt_const _ _

end Cartan.CayleySourceHemisphere
