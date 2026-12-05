import Cartan.Lib.SquareRadialSelector
import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

namespace Cartan.SquareParallelWallReflection

open Folded FoldedSlice FoldedSquareTube FoldedCenterPreparation

private def flip (vec : Vec 4) : Vec 4 := !₂[vec 0, -vec 1, vec 2, vec 3]
private def reflectFour (edge : ℝ) (vec : Vec 4) := rotateSection (2 * edge) (flip vec)
private def reflectThree (edge : ℝ) (vec : Vec 3) : Vec 3 :=
  !₂[Real.cos (2*edge)*vec 0 + Real.sin (2*edge)*vec 1,
    Real.sin (2*edge)*vec 0 - Real.cos (2*edge)*vec 1, vec 2]

private theorem flip_direction (vec : Vec 4) : direction (flip vec) = flip (direction vec) := by
  have hn : ‖flip vec‖ = ‖vec‖ := by simp [flip, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  rw [direction, hn]; ext slot; fin_cases slot <;> simp [direction, flip]

private theorem rotate_flip (edge angle : ℝ) (vec : Vec 4) :
    rotateSection (2*edge-angle) (flip vec) = reflectFour edge (rotateSection angle vec) := by
  ext slot; fin_cases slot <;> simp [reflectFour, flip, rotateSection, Real.cos_sub, Real.sin_sub] <;> ring

private theorem frame_reflect (base : FoldedBase) (angle edge label : ℝ)
    (hs : Real.sin (3*(2*edge-label)) = Real.sin (3*label))
    (hc : Real.cos (3*(2*edge-label)) = -Real.cos (3*label)) :
    foldedFrame firstScale secondScale base angle (2*edge-label) =
      (reflectFour edge (foldedFrame firstScale secondScale base angle label).1,
       reflectFour edge (foldedFrame firstScale secondScale base angle label).2) := by
  have ha : rotAngle base angle (2*edge-label) = 2 * edge - rotAngle base angle label := by
    simp [rotAngle, hs, hc]; ring
  have hr : baseRay base angle (2*edge-label) = flip (baseRay base angle label) := by
    ext slot; fin_cases slot <;> simp [baseRay, rayVec, flip, hs]
  have hn : baseNormal base angle (2*edge-label) = flip (baseNormal base angle label) := by
    ext slot; fin_cases slot <;> simp [baseNormal, normalVec, flip, hs, hc]
  simp only [frame_eq, ha, hr, hn, flip_direction, rotate_flip]

theorem round_reflect (data : MovingData) (rows : BandRows) (angle edge label : ℝ) (wall : Real.cos (3*edge) = 0) :
    roundSection data rows angle (2*edge-label) = reflectFour edge (roundSection data rows angle label) := by
  have sin2 : Real.sin (2*(3*edge)) = 0 := by rw [Real.sin_two_mul, wall]; ring
  have cos2 : Real.cos (2*(3*edge)) = -1 := by rw [Real.cos_two_mul, wall]; ring
  have eq : 3*(2*edge-label) = 2*(3*edge) - 3*label := by ring
  have hs : Real.sin (3*(2*edge-label)) = Real.sin (3*label) := by simp [eq, Real.sin_sub, sin2, cos2]
  have hc : Real.cos (3*(2*edge-label)) = -Real.cos (3*label) := by simp [eq, Real.cos_sub, sin2, cos2]
  simp only [roundSection, hs, frame_reflect data.base angle edge label hs hc]
  ext slot; fin_cases slot <;> simp [reflectFour, rotateSection, flip] <;> ring

private theorem reflect_direction (edge : ℝ) (vec : Vec 3) : direction (reflectThree edge vec) = reflectThree edge (direction vec) := by
  have hn : ‖reflectThree edge vec‖ = ‖vec‖ := by
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_three, reflectThree, Real.norm_eq_abs, sq_abs, Matrix.cons_val]
    congr 1
    linear_combination (vec 0 ^ 2 + vec 1 ^ 2) * Real.sin_sq_add_cos_sq (2*edge)
  rw [direction, hn]; ext slot; fin_cases slot <;> simp [direction, reflectThree] <;> ring

private theorem slice_reflect (data : MovingData) (rows : BandRows) (square edge label : ℝ) (wall : Real.cos (3*edge) = 0) :
    sliceAtSquare (roundSection data rows) square (2*edge-label) = reflectThree edge (sliceAtSquare (roundSection data rows) square label) := by
  have axial (angle) : roundSection data rows angle (2*edge-label) 2 = roundSection data rows angle label 2 := by
    rw [round_reflect data rows angle edge label wall]; rfl
  have rootEq : SquareRadialSelector.root (roundSection data rows) square (2*edge-label) = SquareRadialSelector.root (roundSection data rows) square label := by
    simp only [SquareRadialSelector.root, SquareRadialSelector.level, axial]
  simp only [SquareRadialSelector.slice_eq, rootEq, round_reflect data rows _ edge label wall]
  rw [← reflect_direction]
  congr 1
  ext slot; fin_cases slot <;> simp [nonaxial, reflectThree, reflectFour, flip, rotateSection] <;> ring

private def reflectMap (edge : ℝ) : Vec 3 →L[ℝ] Vec 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := reflectThree edge
      map_add' := fun left right => by ext slot; fin_cases slot <;> simp [reflectThree] <;> ring
      map_smul' := fun coeff vec => by ext slot; fin_cases slot <;> simp [reflectThree] <;> ring }

private theorem anti_tangent {curve : ℝ → Vec 3} {edge : ℝ}
    (symm : ∀ arg, curve (2*edge-arg) = reflectThree edge (curve arg)) :
    reflectThree edge (deriv curve edge) = -(deriv curve edge) := by
  by_cases hd : DifferentiableAt ℝ curve edge
  · have he : 2*edge-edge = edge := by ring
    have left := (hd.hasDerivAt (x := edge))
    have shifted : HasDerivAt (fun arg => curve (2*edge-arg)) (-deriv curve edge) edge := by
      have hr : HasDerivAt curve (deriv curve edge) (2*edge-edge) := he.symm ▸ left
      have hg : HasDerivAt (fun arg : ℝ => 2*edge-arg) (-1) edge := (hasDerivAt_id edge).const_sub (2*edge)
      simpa [Function.comp_def] using hr.scomp edge hg
    have right := (reflectMap edge).hasFDerivAt.comp_hasDerivAt edge left
    change HasDerivAt (fun arg => reflectThree edge (curve arg)) (reflectThree edge (deriv curve edge)) edge at right
    simp_rw [symm] at shifted
    exact right.unique shifted
  · rw [deriv_zero_of_not_differentiableAt hd]; ext slot; fin_cases slot <;> simp [reflectThree]

private theorem reflected_cross (edge : ℝ) (point tangent : Vec 3) :
    reflectThree edge (crossVec point tangent) = -crossVec (reflectThree edge point) (reflectThree edge tangent) := by
  ext slot
  fin_cases slot <;> simp [crossVec, cross_apply, reflectThree] <;> try ring
  linear_combination (point 0 * tangent 1 - point 1 * tangent 0) * (Real.sin_sq_add_cos_sq (edge*2)).symm

private theorem fixed_gap {vec : Vec 3} {edge : ℝ} (fixed : reflectThree edge vec = vec)
    (index : Fin 3) (zero : sourceGap edge index = 0) : sliceGap vec index = 0 := by
  let along := Real.cos edge * vec 0 + Real.sin edge * vec 1
  have hf := congrArg (fun arg : Vec 3 => arg 0) fixed
  have hs := congrArg (fun arg : Vec 3 => arg 1) fixed
  simp [reflectThree, Real.cos_two_mul, Real.sin_two_mul] at hf hs
  have first : vec 0 = Real.cos edge * along := by dsimp [along]; linarith only [hf]
  have second : vec 1 = Real.sin edge * along := by
    dsimp [along]
    linear_combination - hs / 2 - vec 1 * Real.sin_sq_add_cos_sq edge
  calc
    sliceGap vec index = sourceGap edge index * along := by
      fin_cases index <;> simp [sliceGap, sourceGap, gap] <;> rw [first] <;> try rw [second] <;> ring
    _ = 0 := by rw [zero, zero_mul]

theorem wall_gap_zero (data : MovingData) (rows : BandRows) (square edge height : ℝ) (index : Fin 3)
    (zero : sourceGap edge index = 0) : sliceGap (parallelSlice (sliceAtSquare (roundSection data rows)) square edge height) index = 0 := by
  let curve := sliceAtSquare (roundSection data rows) square
  have wall : Real.cos (3*edge) = 0 := by rw [← FoldedOrbitGapForms.source_product]; exact Finset.prod_eq_zero (Finset.mem_univ index) zero
  have symm := fun arg => slice_reflect data rows square edge arg wall
  have fixed : reflectThree edge (curve edge) = curve edge := by simpa only [show 2*edge-edge = edge by ring] using (symm edge).symm
  have anti := anti_tangent (curve := curve) symm
  have crossFixed : reflectThree edge (crossVec (curve edge) (deriv curve edge)) = crossVec (curve edge) (deriv curve edge) := by
    rw [reflected_cross, fixed, anti]; ext slot; fin_cases slot <;> simp [crossVec, cross_apply] <;> ring
  have dirFixed := (reflect_direction edge (crossVec (curve edge) (deriv curve edge))).symm.trans (congrArg direction crossFixed)
  apply fixed_gap (edge := edge) _ index zero
  change reflectMap edge (Real.cos height • curve edge + Real.sin height • direction (crossVec (curve edge) (deriv curve edge))) = _
  simp only [map_add, map_smul]; change _ • reflectThree edge (curve edge) + _ • reflectThree edge _ = _
  rw [fixed, dirFixed]; rfl

end Cartan.SquareParallelWallReflection
