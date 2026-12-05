import Cartan.Spec.folded_prescribed_contact_density_identity
import Cartan.Spec.folded_interior_rows_contact_euler
import Cartan.Spec.folded_contact_speed_stretch_ratio
import Cartan.Spec.folded_center_speed_radius_calibration
import Cartan.Spec.folded_prescribed_trace_volume_balance
import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Lib.FoldedMeridianUndilation
import Cartan.Lib.FoldedSeedMeridian
import Cartan.Lib.FoldedSquareInverse
import Cartan.Lib.SeedChamberGeometry

namespace Cartan.Glue

open Folded FoldedCenterPreparation SharpContinuation FoldedContactNormalVariation

theorem folded_prescribed_contact_density_identity :
    Cartan.Spec.folded_interior_rows_contact_euler →
    Cartan.Spec.folded_contact_speed_stretch_ratio →
    Cartan.Spec.folded_center_speed_radius_calibration →
    Cartan.Spec.folded_prescribed_trace_volume_balance →
    Cartan.Spec.folded_prescribed_contact_density_identity := by
  intro euler stretch calibrate balance moving dim dimension param tube rows regular sectionMap buffer
    force time map height solution gate logq label inside axis unitAxis
  have positive : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  have inLabels {angle : ℝ} (valid : angle ∈ Set.Ioo 0 (Real.pi / 6)) : angle ∈ labels :=
    ⟨by linarith [valid.1, Real.pi_pos], valid.2.le⟩
  let beta := sectionBeta sectionMap logq label
  let source := FoldedBindingSourceLoad.density dim sectionMap beta label
  let weight := parallelWeight param sectionMap logq label
  let ratio := FoldedAngularSpliceAssembly.ratio param sectionMap logq label
  let physical := fun field => graphTrace dim sectionMap field logq label
  let contact := fun field => contactTrace (sectionSlice sectionMap) param field logq label
  let error := volumeError param sectionMap force axis ![logq, label, height logq label, 0, 0, 0]
  have zeroRatio : ratio 0 = 1 := by simp [ratio, FoldedAngularSpliceAssembly.ratio]
  have weightAt (angle : ℝ) : ratio angle * weight 0 = weight angle := by
    change ratio angle * (_ * ratio 0) = _ * ratio angle
    rw [zeroRatio, mul_one, mul_comm]
  have center : weight 0 * physical 0 = source := by
    have agree (radial angle : ℝ) (valid : interior radial angle) :
        physicalAngularGraph param sectionMap 0 radial angle = dilatedSection param sectionMap radial angle :=
      FoldedSeedMeridian.zero_graph_eq positive buffer valid.1 (inLabels valid.2)
        (FoldedMeridianUndilation.roundSection_unit moving rows tube (inLabels valid.2))
    have radial := (FoldedSquareInverse.sectionBeta_facts buffer logq (inLabels inside)).1
    have same := congrArg PhysicalGeometry.trace
      (SeedChamberGeometry.geometry_eq agree dim (beta := beta) (label := label) ⟨radial, inside⟩)
    change (_ * ratio 0) * (physicalGeometry dim (physicalAngularGraph param sectionMap 0) beta label).trace = _
    rw [zeroRatio, mul_one, same] <;> rfl
  obtain ⟨orientation, unitSign, atZero⟩ := calibrate moving param positive tube rows regular buffer logq label inside
  have converted (field : Field ℝ) (smooth : ChamberSmooth field) (small : |field logq label| ≤ 1 / 2 ^ 23) :
      contact field = orientation * (weight (field logq label) * physical field) := by
    calc
      contact field = signedSpeedDensity param sectionMap field logq label * physical field :=
        euler moving dim dimension tube rows regular buffer field smooth logq label inside small
      _ = (ratio (field logq label) * (orientation * weight 0)) * physical field := by
        rw [stretch moving param positive tube rows regular buffer field smooth logq label inside small, atZero]
      _ = orientation * ((ratio (field logq label) * weight 0) * physical field) := by ring
      _ = _ := by rw [weightAt]
  have atGraph := converted height solution.smoothHeight (gate.1 logq label (inLabels inside))
  have atCenter : contact 0 = orientation * (weight 0 * physical 0) :=
    converted 0 contDiff_const.contDiffOn (by norm_num)
  have prescribed : weight (height logq label) * physical height = (1 - time) * (error + weight 0 * physical 0) :=
    balance moving dim dimension tube rows buffer force time map height solution axis unitAxis logq label inside
  change |contact height - contact 0| = |(1 - time) * error - time * source|
  rw [atGraph, atCenter, prescribed, center]
  calc
    _ = |orientation * ((1 - time) * error - time * source)| := by congr 1 <;> ring
    _ = _ := by rw [abs_mul, unitSign, one_mul]

end Cartan.Glue
