import Cartan.Lib.FoldedSquareTubeStability

noncomputable section

namespace Cartan.FoldedOrbitGapReflection

open FoldedSquareTube

private def mirrorLinear : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun point := !₂[point 0, -point 1, -point 2]
  map_add' first second := by ext index; fin_cases index <;> simp [add_comm]
  map_smul' scalar point := by ext index; fin_cases index <;> simp

def mirror := LinearMap.toContinuousLinearMap mirrorLinear

theorem mirror_norm (point : Vec 3) : ‖mirror point‖ = ‖point‖ := by
  change ‖(!₂[point 0, -point 1, -point 2] : Vec 3)‖ = ‖point‖
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem cross_mirror (point tangent : Vec 3) :
    crossVec (mirror point) (-mirror tangent) = -mirror (crossVec point tangent) := by
  ext index
  fin_cases index <;> simp [crossVec, cross_apply, mirror, mirrorLinear] <;> ring

def swapGap : Fin 3 → Fin 3 := ![0, 2, 1]

theorem mirror_gap (point : Vec 3) (index : Fin 3) : sliceGap (mirror point) index = sliceGap point (swapGap index) := by
  fin_cases index <;> simp [sliceGap, gap, mirror, mirrorLinear, swapGap, sub_eq_add_neg]

theorem source_neg (label : ℝ) (index : Fin 3) :
    sourceGap (-label) index = sourceGap label (swapGap index) := by
  fin_cases index <;> simp [sourceGap, sliceGap, gap, swapGap, sub_eq_add_neg]

theorem parallel_neg {points : Field (Vec 3)} {square label : ℝ}
    (signed : FoldedMeridian.SignedSection (points square)) (mem : label ∈ labels) (height : ℝ) :
    parallelSlice points square (-label) height = mirror (parallelSlice points square label (-height)) := by
  have refl : (fun arg => points square (-arg)) = mirror ∘ points square := funext signed.reflect
  have diff := (signed.contDiffAt label mem).differentiableAt (by norm_num)
  have tangent := (mirror.hasFDerivAt.comp_hasDerivAt label diff.hasDerivAt).deriv
  rw [← refl, deriv_comp_neg] at tangent
  have tangent' := neg_eq_iff_eq_neg.mp tangent
  have point : points square (-label) = mirror (points square label) := signed.reflect label
  have normal : sliceNormal points square (-label) = -mirror (sliceNormal points square label) := by
    change direction (crossVec (points square (-label)) (deriv (points square) (-label))) =
      -mirror (direction (crossVec (points square label) (deriv (points square) label)))
    rw [point, tangent', cross_mirror]
    simp [direction, mirror_norm]
  simp [parallelSlice, point, normal]

end Cartan.FoldedOrbitGapReflection
