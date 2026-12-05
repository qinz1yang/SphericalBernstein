import Cartan.Lib.FoldedCayleyMatrixScalarChart
import Cartan.Lib.FoldedTubeCayleyGapColumns

noncomputable section

open Matrix Function
open scoped Matrix.Norms.Frobenius

namespace Cartan.CayleySourceHemisphere

open BindingCayleyColumns FoldedCayleyMatrixScalarChart FoldedTubeCayleyGapColumns

def retain (time height : ℝ) (value : Vec 6) : Coords 6 :=
  ![time, value 1, height, value 2, value 3, value 4]

theorem orbit_column (time label height : ℝ) (index : Fin 3) :
    coordinateDeriv sourceChart (center time label height) (index.natAdd 3) =
      retain 0 0 (orbitColumns !₂[Real.cos label, Real.sin label, 0] index) := by
  let point : Vec 3 := !₂[Real.cos label, Real.sin label, 0]
  let base := center time label height
  let axis := index.natAdd 3
  let sample := fun arg : ℝ => let rot := cayley (arg • generator index)
    observe (rot * diagonalOf point * rotᵀ, point 2)
  have onLine (arg : ℝ) : sourceChart (update base axis arg) = retain time height (sample arg) := by
    have skewEq : skewOf (update base axis arg) = arg • generator index := by
      ext row col
      fin_cases index <;> fin_cases row <;> fin_cases col <;>
        simp [axis, base, center, skewOf, generator, update, Fin.natAdd]
    have fixed : (update base axis arg) 0 = time ∧ (update base axis arg) 1 = label ∧
        (update base axis arg) 2 = height := by
      fin_cases index <;> simp [axis, base, center, update, Fin.natAdd]
    simp only [sourceChart, skewEq, fixed.1, fixed.2.1, fixed.2.2]
    rfl
  have rawColumn := orbit_velocity_eq (fun _ _ => point) time label 0 index
  rw [orbit_velocity] at rawColumn
  have column : observe (rotatedTangent (generator index) (diagonalOf point), 0) =
      orbitColumns point index := by simpa [parallelSlice] using rawColumn
  have sampleDeriv : HasDerivAt sample (orbitColumns point index) 0 := by
    rw [← column]
    exact orbit_line_deriv _ _
  have component (slot : Fin 6) : HasDerivAt (fun arg => sample arg slot)
      (orbitColumns point index slot) 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) slot).hasFDerivAt.comp_hasDerivAt 0 sampleDeriv
  have zero : base axis = 0 := by fin_cases index <;> rfl
  unfold coordinateDeriv
  change deriv (fun arg => sourceChart (update base axis arg)) (base axis) = _
  rw [funext onLine, zero]
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro slot
  fin_cases slot <;> first | exact component _ | exact hasDerivAt_const _ _

end Cartan.CayleySourceHemisphere
