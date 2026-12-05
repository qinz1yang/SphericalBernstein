import Cartan.Lib.FoldedCubicMeridianFrame
import Cartan.Lib.FoldedMatrixAmbientBlocks
import Cartan.Lib.FoldedGraphChamber
import Cartan.Lib.BindingLevelRayDifferential
import Cartan.Lib.FoldedSlabRayCoordinates

noncomputable section

open Set Real
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.FoldedCubicMatrixRay

open FoldedCubicMeridianFrame FoldedMatrixAmbientBlocks FoldedMatrixCovariants
open FoldedSlabRayCoordinates AngularCylinder

def frameL : Vec 5 →L[ℝ] Mat := traceFree.subtypeL.comp frame.toContinuousLinearEquiv.toContinuousLinearMap

def matrix (vec : Vec 5) : Mat := frameL (direction vec)

theorem direction_norm (label : ℝ) (rotation : Rotation) : ‖matrixDirection label rotation‖ = 1 := by
  change ‖frame.symm (conjugate rotation (FoldedGraphDiagonal.circle label))‖ = 1
  rw [frame.symm.norm_map, Polar.norm_polar_conjugate, FoldedGraphDiagonal.circle_norm]

theorem scaled_matrix (label : ℝ) (rotation : Rotation) {scale : ℝ} (positive : 0 < scale) :
    matrix (scale • matrixDirection label rotation) = spin rotation (diagonal (cos label) (sin label)) := by
  rw [matrix, direction, norm_smul, direction_norm, mul_one, Real.norm_of_nonneg positive.le,
    smul_smul, inv_mul_cancel₀ positive.ne', one_smul]
  exact congrArg Subtype.val (frame.apply_symm_apply _)

theorem matrix_smooth {vec : Vec 5} (nz : vec ≠ 0) : ContDiffAt ℝ ∞ matrix vec :=
  frameL.contDiff.contDiffAt.comp vec (((contDiffAt_id.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul contDiffAt_id)

theorem invariant_mem {vec : Vec 5} (nz : vec ≠ 0) : cubic (matrix vec) ∈ Icc (-1 : ℝ) 1 := by
  have unit : ‖frame (direction vec)‖ = 1 := by
    rw [frame.norm_map]; exact NormedSpace.norm_normalize_eq_one_iff.mpr nz
  obtain ⟨label, _, rotation, eq⟩ := FoldedGraphChamber.unit_presentation _ unit
  have atRay : matrix vec = spin rotation (diagonal (cos label) (sin label)) := congrArg Subtype.val eq
  rw [atRay, cubic_spin, cubic_diagonal]
  exact ⟨neg_one_le_sin _, sin_le_one _⟩

def ambient (site : Mat × Vec 3) : Vec 6 :=
  Round.appendReal (coordMap (site.2 0 • site.1 + site.2 1 • velocity site.1)) (site.2 2)

private theorem append_smooth : ContDiff ℝ ∞ (fun pair : Vec 5 × ℝ => Round.appendReal pair.1 pair.2) := by
  apply (contDiff_piLp 2).mpr
  intro index
  refine Fin.lastCases ?_ (fun idx => ?_) index
  · simp only [Round.appendReal, PiLp.toLp_apply, Fin.snoc_last]
    exact contDiff_snd
  · simp only [Round.appendReal, PiLp.toLp_apply, Fin.snoc_castSucc]
    fun_prop

theorem ambient_smooth : ContDiff ℝ ∞ ambient := by
  have entry (index : Fin 3) : ContDiff ℝ ∞ (fun site : Mat × Vec 3 => site.2 index) := by fun_prop
  have block := ((entry 0).smul contDiff_fst).add ((entry 1).smul (smooth_velocity.comp contDiff_fst))
  exact append_smooth.comp ((coordMap.contDiff.comp block).prodMk (entry 2))

theorem ambient_at_ray (label : ℝ) (rotation : Rotation) (coeff : Vec 3) :
    ambient (spin rotation (diagonal (cos label) (sin label)), coeff) =
      BindingLevelRayDifferential.meridianEmbedding rotation (place label coeff) := by
  unfold ambient
  rw [combine_rotated]
  rfl

def forwardOf (param : ℝ) (center normal : Plane → Vec 3) (pos : Source) : Point 6 :=
  let unit := matrix pos.1.2
  let site := (pos.1.1, cubic unit)
  (FoldedCoreSlab.timeAt param pos.1.1,
   ‖pos.1.2‖ • ambient (unit, cos pos.2 • center site + sin pos.2 • normal site))

theorem forward_smooth {param : ℝ} (positive : 0 < param) {center normal : Plane → Vec 3}
    (cs : ContDiffOn ℝ ∞ center strip) (ns : ContDiffOn ℝ ∞ normal strip) :
    ContDiffOn ℝ ∞ (forwardOf param center normal) domain := by
  let vec := fun pos : Source => pos.1.2
  let time := fun pos : Source => pos.1.1
  let unit := fun pos : Source => matrix (vec pos)
  let site := fun pos : Source => (time pos, cubic (unit pos))
  have timeSmooth : ContDiff ℝ ∞ time := contDiff_fst.comp contDiff_fst
  have vecSmooth : ContDiff ℝ ∞ vec := contDiff_snd.comp contDiff_fst
  have nonzero : ∀ pos ∈ domain, vec pos ≠ 0 := fun _ member => member.1.2
  have unitSmooth : ContDiffOn ℝ ∞ unit domain := fun pos member =>
    ((matrix_smooth (nonzero pos member)).comp pos vecSmooth.contDiffAt).contDiffWithinAt
  have siteSmooth : ContDiffOn ℝ ∞ site domain := timeSmooth.contDiffOn.prodMk (smooth_cubic.comp_contDiffOn unitSmooth)
  have maps : MapsTo site domain strip := fun pos member => ⟨mem_univ _, invariant_mem (nonzero pos member)⟩
  have coeff := (contDiffOn_snd.cos.smul (cs.comp siteSmooth maps)).add (contDiffOn_snd.sin.smul (ns.comp siteSmooth maps))
  have rad : ContDiffOn ℝ ∞ (fun pos => ‖vec pos‖) domain := fun pos member =>
    (vecSmooth.contDiffAt.norm ℝ (nonzero pos member)).contDiffWithinAt
  have clock : ContDiff ℝ ∞ (fun pos => FoldedCoreSlab.timeAt param (time pos)) := by
    simp only [FoldedCoreSlab.timeAt, stripTime, ite_eq_right positive.ne']
    exact Real.contDiff_arsinh.comp ((Real.contDiff_exp.comp timeSmooth).div_const _)
  exact clock.contDiffOn.prodMk (rad.smul (ambient_smooth.comp_contDiffOn (unitSmooth.prodMk coeff)))

theorem forward_ray (param : ℝ) (center normal : Plane → Vec 3) (time label offset : ℝ) (rotation : Rotation)
    {scale : ℝ} (positive : 0 < scale) :
    forwardOf param center normal ((time, scale • matrixDirection label rotation), offset) =
      (FoldedCoreSlab.timeAt param time, scale • BindingLevelRayDifferential.meridianEmbedding rotation
        (cos offset • place label (center (time, phase label)) + sin offset • place label (normal (time, phase label)))) := by
  unfold forwardOf
  simp only [scaled_matrix label rotation positive, cubic_spin, cubic_diagonal, norm_smul, direction_norm,
    mul_one, Real.norm_of_nonneg positive.le, ambient_at_ray, place_add, place_smul, phase]

end Cartan.FoldedCubicMatrixRay
