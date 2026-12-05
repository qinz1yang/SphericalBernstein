import Cartan.Lib.BindingDividedRayJet
import Cartan.Lib.BindingLevelPolarRayLimits
import Cartan.Lib.FoldedPrescribedSignedSamples

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BindingDividedSignedRay

open Folded FoldedBindingCollar FoldedCenterPreparation SharpContinuation
open BindingDiskAngularInversion BindingDividedRayJet

set_option maxHeartbeats 800000

private theorem reorders {width bound : ℝ} {scalar : Vec 5 → ℝ} (disk : DiskBounds width bound scalar)
    {radial : ℝ} (pos : 0 < radial) (small : radial < width) {ray : Vec 3} (unit : ‖ray‖ = 1) :
    scalar (radial • matrixPart (FoldedOrbitGapReflection.mirror ray)) = -scalar (radial • matrixPart ray) := by
  obtain ⟨rotation, rotates⟩ := FoldedPrescribedSignedSamples.reordering
  have eqn := rotates ray
  rw [CoreSlabOrbitCoordinates.rotate_insert] at eqn
  have swap : FoldedBindingMatrix.action rotation (matrixPart ray) = -matrixPart (FoldedOrbitGapReflection.mirror ray) := by
    have proj := congrArg CoreSlabOrbitCoordinates.front eqn
    rw [CoreSlabOrbitCoordinates.front_append] at proj
    exact proj.trans (by ext idx; fin_cases idx <;> rfl)
  let mat := radial • matrixPart ray
  let other := radial • matrixPart (FoldedOrbitGapReflection.mirror ray)
  have move : FoldedBindingMatrix.action rotation mat = -other := by rw [map_smul, swap, smul_neg]
  have rotated := disk.rotated rotation mat (matrix_mem pos small unit)
  rw [move, disk.odd other (matrix_mem pos small ((FoldedOrbitGapReflection.mirror_norm ray).trans unit))] at rotated
  exact neg_eq_iff_eq_neg.mp rotated

variable {data : MovingData} {param : ℝ} {rows : BandRows}
variable (positive : 0 < param) (tube : BufferedTube data param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
variable (buffer : SectionBuffer (roundSection data rows))

include positive tube regular buffer

theorem reflected {width bound : ℝ} {scalar : Vec 5 → ℝ} (disk : DiskBounds width bound scalar)
    (time label amp : ℝ) (valid : label ∈ labels) (small : radiusAt param time < width) :
    dividedEquation param (roundSection data rows) scalar ((time,-label),-amp) =
      -dividedEquation param (roundSection data rows) scalar ((time,label),amp) := by
  let ray := parallelSlice (sectionSlice (roundSection data rows)) time label amp
  let radial := radiusAt param time
  have check := reorders disk (BindingCollarRadiusCalculus.radius_pos positive time) small
    (FoldedEndpointAngularFrame.parallel_unit tube regular buffer time valid amp)
  dsimp only [dividedEquation]
  rw [FoldedEndpointSignedGraph.parallel_reflect data rows time label amp]
  change -(ray 2) - scalar (radial • matrixPart (FoldedOrbitGapReflection.mirror ray)) / radial =
    -(ray 2 - scalar (radial • matrixPart ray) / radial)
  rw [check]; ring

omit tube regular buffer in
private theorem radial_smooth (time : ℝ) : ContDiffAt ℝ ∞ (radiusAt param) time := by
  have ep : 0 < Real.exp (2*time) := Real.exp_pos _
  have den : 0 < param + Real.exp (2*time) := add_pos positive ep
  have smooth : ContDiffAt ℝ ∞ (fun val : ℝ => param + Real.exp (2 * val)) time := by fun_prop
  exact (contDiffAt_const.div smooth den.ne').sqrt (div_pos positive den).ne'

attribute [local irreducible] roundSection sectionSlice radiusAt sliceNormal

theorem regular_at {width bound : ℝ} {scalar : Vec 5 → ℝ} (disk : DiskBounds width bound scalar)
    (time label amp : ℝ) (valid : label ∈ labels) (small : radiusAt param time < width) :
    ContDiffAt ℝ ∞ (dividedEquation param (roundSection data rows) scalar) ((time,label),amp) := by
  let points := sectionSlice (roundSection data rows)
  let site := ((time,label),amp)
  let radial := fun site : (ℝ × ℝ) × ℝ => radiusAt param site.1.1
  let ray := fun site : (ℝ × ℝ) × ℝ => parallelSlice points site.1.1 site.1.2 site.2
  have radPos := BindingCollarRadiusCalculus.radius_pos positive time
  have radSmooth : ContDiffAt ℝ ∞ radial site := (radial_smooth positive time).comp
    (f := fun pt : (ℝ × ℝ) × ℝ => pt.1.1) site (contDiffAt_fst.comp (f := Prod.fst) site contDiffAt_fst)
  have raySmooth : ContDiffAt ℝ ∞ ray site := by
    change ContDiffAt ℝ ∞ (fun pt : (ℝ × ℝ) × ℝ => Real.cos pt.2 • points pt.1.1 pt.1.2 +
      Real.sin pt.2 • sliceNormal points pt.1.1 pt.1.2) site
    have pc : ContDiffAt ℝ ∞ (Function.uncurry points) (time,label) :=
      (FoldedEndpointAngularFrame.log_slice tube regular buffer time valid).1
    have nc : ContDiffAt ℝ ∞ (Function.uncurry (sliceNormal points)) (time,label) :=
      (FoldedEndpointAngularFrame.log_normal tube regular buffer time valid).1
    exact ((Real.contDiff_cos.contDiffAt.comp (f := Prod.snd) site contDiffAt_snd).smul
      (pc.comp (f := Prod.fst) site contDiffAt_fst)).add
      ((Real.contDiff_sin.contDiffAt.comp (f := Prod.snd) site contDiffAt_snd).smul
        (nc.comp (f := Prod.fst) site contDiffAt_fst))
  have mem := matrix_mem radPos small (FoldedEndpointAngularFrame.parallel_unit tube regular buffer time valid amp)
  have ss : ContDiffAt ℝ ∞ scalar (radial site • matrixPart (ray site)) :=
    disk.smooth.contDiffAt (isOpen_ball.mem_nhds mem)
  have ms : ContDiffAt ℝ ∞ (fun pt => radial pt • matrixPart (ray pt)) site :=
    radSmooth.smul (matrixPart.contDiff.contDiffAt.comp (f := ray) site raySmooth)
  change ContDiffAt ℝ ∞ (fun pt => ray pt 2 - scalar (radial pt • matrixPart (ray pt)) / radial pt) site
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.contDiffAt.comp (f := ray) site raySmooth).sub
    ((ss.comp (f := fun pt => radial pt • matrixPart (ray pt)) site ms).div radSmooth radPos.ne')

end Cartan.BindingDividedSignedRay
