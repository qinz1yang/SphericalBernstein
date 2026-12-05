import Cartan.Lib.BindingSheetDiskSamples
import Cartan.Lib.BindingSheetDiskCoordinates
import Cartan.Lib.BindingLevelPhysicalVelocity
import Cartan.Lib.BindingSpeedRadialDivision
import Cartan.Lib.CylinderLiftDefining

noncomputable section

open Set Metric

namespace Cartan.BindingSheetDiskCoverage

open Folded FoldedCenterPreparation SharpContinuation FoldedBindingDisk FoldedBindingScalarReadout
open BindingSheetDiskSamples BindingSheetDiskCoordinates BindingSheetOrbitChords

theorem covers {dim : ℕ} {moving : MovingData} (positive : 0 < parameter dim)
    (tube : BufferedTube moving (parameter dim)) {rows : BandRows} (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {height : Field ℝ} {force time map}
    (sol : Solution dim (roundSection moving rows) force time map height) {width : ℝ} (small : width < 1)
    {disk : Vec 5 → Vec 6} (zero : disk 0 = 0) (continuous : ContinuousOn disk (closedBall 0 width))
    (reads : ∀ radial ∈ Ioc 0 width, ∀ label ∈ labels, ∀ spin : Rotation,
      disk (key radial label spin) = block (parameter dim) (roundSection moving rows) height radial label spin)
    {value : Vec 6} (inside : ‖value‖ < width) {axis : Vec dim} (unit : ‖axis‖ = 1) :
    capPoint axis value ∈ Round.inSpace (range map) ↔ value ∈ disk '' closedBall 0 width := by
  let samples := FoldedEndpointOrbitClosure.samples dim (physicalAngularGraph (parameter dim) (roundSection moving rows) height)
  have cl : Round.inSpace (range map) = closure (Round.inSpace samples) := by
    rw [sol.image]; exact (Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.closure_image_eq _).symm
  have tail : Continuous (Round.nonaxial dim) := (Cylinder.nonaxialL dim).continuous
  have readBack (direction : Vec dim) (target : Vec 6) : Round.nonaxial dim (capPoint direction target) = target :=
    Cylinder.nonaxial_join' ..
  have size (radial : ℝ) (nonneg : 0 ≤ radial) (label : ℝ) (valid : label ∈ labels) (spin : Rotation) :=
    block_norm tube (fun band => (caps band).1) buffer height nonneg valid spin
  constructor
  · intro member
    let good : Set (Vec (dim+6)) := {point | width ≤ ‖Round.nonaxial dim point‖} ∪
      (Round.nonaxial dim) ⁻¹' (disk '' closedBall 0 width)
    have closed : IsClosed good := (isClosed_le continuous_const tail.norm).union
      (((isCompact_closedBall (0 : Vec 5) width).image_of_continuousOn continuous).isClosed.preimage tail)
    have contains : Round.inSpace samples ⊆ good := by
      intro point member
      obtain ⟨radial, rad, label, valid, spin, direction, _, eqn⟩ := (samples_iff positive tube caps buffer height point).mp member
      rw [eqn]
      by_cases beyond : width ≤ radial
      · left; change width ≤ ‖Round.nonaxial dim (capPoint direction _)‖
        rw [readBack, size _ rad.1.le _ valid]; exact beyond
      · right; change Round.nonaxial dim (capPoint direction _) ∈ disk '' closedBall 0 width
        rw [readBack]
        refine ⟨key radial label spin, ?_, reads _ ⟨rad.1, le_of_not_ge beyond⟩ _ valid spin⟩
        rw [mem_closedBall, dist_zero_right, norm_key rad.1.le]; exact le_of_not_ge beyond
    have included := closure_minimal contains closed (cl ▸ member)
    rcases included with outside | located
    · change width ≤ ‖Round.nonaxial dim (capPoint axis value)‖ at outside
      rw [readBack] at outside; exact (not_le_of_gt inside outside).elim
    · change Round.nonaxial dim (capPoint axis value) ∈ disk '' closedBall 0 width at located
      rwa [readBack] at located
  · rintro ⟨matrix, validMatrix, rfl⟩
    by_cases atPole : matrix = 0
    · subst matrix
      rw [zero]
      have pole := (BindingSpeedRadialDivision.pole_facts positive sol unit).1
      simpa only [BindingLevelPhysicalVelocity.pole_join, capPoint, norm_zero, zero_pow (by decide : 2 ≠ 0),
        sub_zero, Real.sqrt_one, one_smul] using pole
    obtain ⟨label, valid, spin, repr⟩ := FoldedSlabSpectralDistance.presentation atPole
    change matrix = key ‖matrix‖ label spin at repr
    have rad : ‖matrix‖ ∈ Ioc 0 width := ⟨norm_pos_iff.mpr atPole, mem_closedBall_zero_iff.mp validMatrix⟩
    have read := reads _ rad _ valid spin
    rw [← repr] at read
    rw [cl]; apply subset_closure
    exact (samples_iff positive tube caps buffer height _).mpr ⟨_, ⟨rad.1, rad.2.trans_lt small⟩, label, valid, spin, axis, unit,
      congrArg (capPoint axis) read⟩

end Cartan.BindingSheetDiskCoverage
