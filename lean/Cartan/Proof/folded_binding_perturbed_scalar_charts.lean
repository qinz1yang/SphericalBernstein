import Cartan.Spec.folded_binding_perturbed_scalar_charts
import Cartan.Lib.BindingScalarTubeEquation
import Cartan.Lib.BindingDiskInvariantDifferential
import Cartan.Lib.UniformScalarTubeBranch

noncomputable section

open Set Metric Filter Topology
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.Proof

open BindingDiskAngularInversion BindingScalarSliceGeometry FoldedBindingAmbient FoldedBindingMatrix Round

private theorem bindingPole_in_base {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1)
    {base : Set (Sphere (dim+5))} {initial : ℝ} {scalar : Vec 5 → ℝ} (positive : 0 < initial)
    (vanish : scalar 0 = 0) (chart : AgreeOn dim (Iio initial) base (diskLocus dim scalar)) :
    sectionPoint axis 0 ∈ inSpace base := by
  let point : Sphere (dim+5) := ⟨sectionPoint axis 0, mem_sphere_zero_iff_norm.mpr (section_unit unit (by simp))⟩
  have radius := site_norm_sq point.val
  change ‖nonaxial dim point.val‖ ^ 2 = ‖(targetCoords dim (sectionPoint axis 0)).2.1‖ ^ 2 +
    (targetCoords dim (sectionPoint axis 0)).2.2 ^ 2 at radius
  rw [section_blocks] at radius
  have zero : ‖nonaxial dim point.val‖ = 0 := by simpa using radius
  refine ⟨point,(chart point (zero ▸ positive)).mpr ?_,rfl⟩
  change (targetCoords dim (sectionPoint axis 0)).2.2 = scalar (targetCoords dim (sectionPoint axis 0)).2.1
  rw [section_blocks]; exact vanish.symm

private theorem disk_of_section {dim : ℕ} {axis : Vec dim} (unit : ‖axis‖ = 1) {image : Set (Sphere (dim+5))}
    (symmetry : invariant image) (reflected : sigma '' image = image) {width cap bound : ℝ} (widthPos : 0 < width)
    (capPos : 0 < cap) {disk : Vec 5 → ℝ}
    (reg : ∀ matrix ∈ ball 0 width, ContDiffAt ℝ ∞ disk matrix ∧ disk matrix ∈ Ioo (-cap) cap ∧
      ‖iteratedFDeriv ℝ 2 disk matrix‖ ≤ bound)
    (sectional : ∀ matrix ∈ ball 0 width, ∀ time ∈ Icc (-cap) cap,
      sectionPoint axis (matrix,time) ∈ inSpace image ↔ time = disk matrix) :
    DiskBounds (min width cap) bound disk ∧ AgreeOn dim (Iio (min width cap)) image (diskLocus dim disk) := by
  have atGraph (matrix : Vec 5) (inside : matrix ∈ ball 0 width) : sectionPoint axis (matrix,disk matrix) ∈ inSpace image :=
    (sectional _ inside _ (Ioo_subset_Icc_self (reg _ inside).2.1)).mpr rfl
  have rotated (rotation : Rotation) (matrix : Vec 5) (inside : matrix ∈ ball 0 width) :
      disk (action rotation matrix) = disk matrix := by
    have moved := mem_image_of_mem (act rotation (1 : Matrix.orthogonalGroup (Fin dim) ℝ)) (atGraph matrix inside)
    rw [inSpace, symmetry, section_act] at moved
    have within : action rotation matrix ∈ ball 0 width := by simpa [mem_ball_zero_iff] using inside
    exact ((sectional _ within _ (Ioo_subset_Icc_self (reg _ inside).2.1)).mp moved).symm
  have odd (matrix : Vec 5) (inside : matrix ∈ ball 0 width) : disk (-matrix) = -disk matrix := by
    obtain ⟨point, hit, eqn⟩ := atGraph matrix inside
    have reflectedPoint : sigma point ∈ image := reflected ▸ mem_image_of_mem sigma hit
    have moved : reflection dim (sectionPoint axis (matrix,disk matrix)) ∈ inSpace image :=
      ⟨sigma point, reflectedPoint, congrArg (reflection dim) eqn⟩
    rw [section_reflect] at moved
    have within : -matrix ∈ ball 0 width := by simpa [mem_ball_zero_iff] using inside
    have height := (reg _ inside).2.1
    have between : -disk matrix ∈ Icc (-cap) cap := ⟨by linarith only [height.2], by linarith only [height.1]⟩
    exact ((sectional _ within _ between).mp moved).symm
  have origin := odd 0 (mem_ball_self widthPos)
  rw [neg_zero] at origin
  have flat := BindingDiskInvariantDifferential.fderiv_zero ((reg _ (mem_ball_self widthPos)).1.differentiableAt (by simp))
    (fun rotation => by filter_upwards [ball_mem_nhds (0 : Vec 5) widthPos] with matrix inside using rotated rotation matrix inside)
  have subset : ball (0 : Vec 5) (min width cap) ⊆ ball 0 width := ball_subset_ball (min_le_left ..)
  refine ⟨⟨fun matrix hm => (reg matrix (subset hm)).1.contDiffWithinAt, by linarith only [origin], flat,
    fun matrix hm => (reg matrix (subset hm)).2.2, fun rotation matrix hm => rotated rotation matrix (subset hm),
    fun matrix hm => odd matrix (subset hm)⟩, ?_⟩
  intro point collar
  let site := (targetCoords dim point.val).2
  let radial := ‖nonaxial dim point.val‖
  have radiusSq : radial ^ 2 = ‖site.1‖ ^ 2 + site.2 ^ 2 := site_norm_sq point.val
  have radialNonneg : 0 ≤ radial := norm_nonneg _
  change radial < min width cap at collar
  have matrixLe : ‖site.1‖ ≤ radial := by nlinarith only [radiusSq, sq_nonneg site.2, radialNonneg, norm_nonneg site.1]
  have timeLe : |site.2| ≤ radial := by nlinarith only [radiusSq, sq_nonneg ‖site.1‖, sq_abs site.2, abs_nonneg site.2, radialNonneg]
  have matrixMem : site.1 ∈ ball 0 width := mem_ball_zero_iff.mpr (matrixLe.trans_lt (lt_min_iff.mp collar).1)
  have timeMem := abs_le.mp (timeLe.trans (lt_min_iff.mp collar).2.le)
  exact (section_mem_iff unit symmetry point).trans (sectional _ matrixMem _ timeMem)

theorem folded_binding_perturbed_scalar_charts : Cartan.Spec.folded_binding_perturbed_scalar_charts := by
  intro dim large base normal signed initial pos scalar vanish _ chart
  let axis : Vec dim := EuclideanSpace.single ⟨0, by omega⟩ 1
  have unit : ‖axis‖ = 1 := by simp [axis]
  obtain ⟨tube, tubePos, factor, sign, height, foot, zero, normalized, near⟩ :=
    BindingScalarTubeEquation.local_equation signed unit (bindingPole_in_base unit pos vanish chart)
  let region : Set Site := {site | ∀ offset : Vec (dim+6) → ℝ, (∀ pos ∈ inSpace base, |offset pos| < tube) →
    (sectionPoint axis site ∈ inSpace (graph base normal offset) ↔ height site = factor * offset (foot site))}
  obtain ⟨width, widthPos, cap, capPos, bound, boundPos, radius, radiusPos, localRegion, select⟩ :=
    UniformScalarTubeBranch.common_branch (foot := foot) (carrier := inSpace base) (region := region) zero normalized near
  refine ⟨min width cap, lt_min widthPos capPos, bound, boundPos, min radius tube, lt_min radiusPos tubePos, ?_⟩
  intro offset smooth small image symmetry
  let field := factor • offset
  have short (point : Vec (dim+6)) (hit : point ∈ inSpace base) : |offset point| < tube := by
    have value := small 0 (by decide) point hit
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at value
    exact (lt_min_iff.mp value).2
  obtain ⟨disk,rules⟩ := select field (smooth.const_smul factor) (by
    intro degree order point hit
    change ‖iteratedFDeriv ℝ degree (factor • offset) point‖ < radius
    rw [iteratedFDeriv_const_smul_apply (smooth.contDiffAt.of_le (by simp)), norm_smul, Real.norm_eq_abs, sign, one_mul]
    exact (lt_min_iff.mp (small degree order point hit)).1)
  refine ⟨disk, disk_of_section unit symmetry.1 symmetry.2 widthPos capPos (fun matrix inside =>
    ⟨(rules _ inside).1, (rules _ inside).2.1, (rules _ inside).2.2.1⟩) ?_⟩
  intro matrix inside time shortTime
  exact ((localRegion matrix inside time shortTime) offset short).trans ((rules _ inside).2.2.2 time shortTime)

end Cartan.Proof
