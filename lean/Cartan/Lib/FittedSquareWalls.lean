import Cartan.Lib.FittedSquareModel
import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

open Set

namespace Cartan.FittedSquareWalls

open FoldedSquareTube FittedSquareModel FittedSquareLevels

theorem cos_three_of_gap_zero (label : ℝ) (index : Fin 3) (zero : sourceGap label index = 0) :
    Real.cos (3*label) = 0 := by
  rw [← FoldedOrbitGapForms.source_product]
  exact Finset.prod_eq_zero (Finset.mem_univ index) zero

theorem fitted_wall {data : MovingData} {param square : ℝ} (tube : Folded.BufferedTube data param)
    (mem : square ∈ Ico (0 : ℝ) 1) (label : ℝ) (index : Fin 3) (zero : sourceGap label index = 0) :
    sliceGap (fittedPoints data param square label) index = 0 := by
  have wall := cos_three_of_gap_zero label index zero
  rw [fitted_model data param label tube mem]
  let radial := squareRoot data param square label
  let point := raw data param radial label
  let along := rayWeight data param radial label * √radial + normalWeight data param radial label *
    (radial * Real.sin (3*label) * (-radial * FoldedSlice.heightAt data.base radial *
      FoldedSlice.tangentAt data.base radial (Real.sin (3*label)^2) + (1-radial) *
      FoldedSlice.slopeAt data.base radial (Real.sin (3*label)^2)))
  have first : point 0 = Real.cos label * along := by simp [point, raw, wall, along]
  have second : point 1 = Real.sin label * along := by simp [point, raw, wall, along]
  change sliceGap (direction point) index = 0
  have scaled : sliceGap (direction point) index = ‖point‖⁻¹ * along * sourceGap label index := by
    fin_cases index <;> simp [sliceGap, sourceGap, gap, direction, PiLp.smul_apply, first, second] <;> ring
  rw [scaled, zero, mul_zero]

end Cartan.FittedSquareWalls
