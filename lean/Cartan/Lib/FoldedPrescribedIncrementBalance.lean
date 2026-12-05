import Cartan.Proof.folded_prescribed_trace_volume_balance
import Cartan.Lib.FoldedBindingBarrierComparison
import Cartan.Lib.FoldedBindingSourceLoad

namespace Cartan.FoldedPrescribedIncrementBalance

open Folded FoldedCenterPreparation FoldedContactNormalVariation SharpContinuation

theorem weighted_zero_graph {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) {rows : BandRows}
    (buffer : SectionBuffer (roundSection moving rows)) (logq label : ℝ)
    (inside : label ∈ Set.Ioo 0 (Real.pi / 6)) :
    let sectionMap := roundSection moving rows
    parallelWeight (parameter dim) sectionMap logq label 0 * graphTrace dim sectionMap 0 logq label =
      FoldedBindingSourceLoad.density dim sectionMap (sectionBeta sectionMap logq label) label := by
  intro sectionMap
  have valid {angle : ℝ} (openLabel : angle ∈ Set.Ioo 0 (Real.pi / 6)) : angle ∈ labels :=
    ⟨by linarith [openLabel.1, Real.pi_pos], openLabel.2.le⟩
  have positive := (FoldedBracketingCoefficients.parameters dimension).1
  have agree (source angle : ℝ) (site : interior source angle) :=
    FoldedSeedMeridian.zero_graph_eq positive buffer site.1 (valid site.2)
      (FoldedMeridianUndilation.roundSection_unit moving rows tube (valid site.2))
  have radial := (FoldedSquareInverse.sectionBeta_facts buffer logq (valid inside)).1
  have zeroTrace := congrArg PhysicalGeometry.trace
    (SeedChamberGeometry.geometry_eq agree dim ⟨radial, inside⟩)
  change (_ * FoldedAngularSpliceAssembly.ratio _ _ _ _ 0) * _ = _ * _
  simp only [FoldedAngularSpliceAssembly.ratio, Real.sin_zero, Real.cos_zero, mul_zero, sub_zero,
    Finset.prod_const_one, mul_one]
  exact congrArg (_ * ·) zeroTrace

theorem weighted_graph_sub_center {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) {rows : BandRows}
    (buffer : SectionBuffer (roundSection moving rows))
    {force : Vec (dim + 6) → ℝ} {time : ℝ} {map : SphereMap dim} {height : Field ℝ}
    (solution : Solution dim (roundSection moving rows) force time map height)
    {logq label : ℝ} (inside : label ∈ Set.Ioo 0 (Real.pi / 6)) {axis : Vec dim} (unit : ‖axis‖ = 1) :
    let sectionMap := roundSection moving rows
    let weight := parallelWeight (parameter dim) sectionMap logq label
    let traceAt := fun field => graphTrace dim sectionMap field logq label
    weight (height logq label) * traceAt height - weight 0 * traceAt 0 =
      (1 - time) * volumeError (parameter dim) sectionMap force axis ![logq, label, height logq label, 0, 0, 0] -
        time * FoldedBindingSourceLoad.density dim sectionMap (sectionBeta sectionMap logq label) label := by
  intro sectionMap weight traceAt
  have balance := Proof.folded_prescribed_trace_volume_balance moving dim dimension tube rows buffer force time
    map height solution axis unit logq label inside
  change weight (height logq label) * traceAt height = (1 - time) * (_ + weight 0 * traceAt 0) at balance
  rw [balance, ← weighted_zero_graph dimension tube buffer logq label inside]
  change (1 - time) * (_ + weight 0 * traceAt 0) - weight 0 * traceAt 0 = _ - time * (weight 0 * traceAt 0)
  ring

theorem abs_increment_of_orientation {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube moving (parameter dim)) {rows : BandRows}
    (buffer : SectionBuffer (roundSection moving rows))
    {force : Vec (dim + 6) → ℝ} {time : ℝ} {map : SphereMap dim} {height : Field ℝ}
    (solution : Solution dim (roundSection moving rows) force time map height)
    {logq label : ℝ} (inside : label ∈ Set.Ioo 0 (Real.pi / 6)) {axis : Vec dim} (unit : ‖axis‖ = 1)
    {orientation : ℝ} (signUnit : |orientation| = 1)
    (converted : ∀ field ∈ ({height, 0} : Set (Field ℝ)),
      let sectionMap := roundSection moving rows
      contactTrace (sectionSlice sectionMap) (parameter dim) field logq label = orientation *
        (parallelWeight (parameter dim) sectionMap logq label (field logq label) * graphTrace dim sectionMap field logq label)) :
    let sectionMap := roundSection moving rows
    |FoldedBindingBarrierComparison.increment dim sectionMap height logq label| =
      |(1 - time) * volumeError (parameter dim) sectionMap force axis ![logq, label, height logq label, 0, 0, 0] -
        time * FoldedBindingSourceLoad.density dim sectionMap (sectionBeta sectionMap logq label) label| := by
  intro sectionMap
  change |contactTrace (sectionSlice (roundSection moving rows)) (parameter dim) height logq label -
    contactTrace (sectionSlice (roundSection moving rows)) (parameter dim) 0 logq label| = _
  rw [converted height (by simp), converted 0 (by simp), ← mul_sub, abs_mul, signUnit, one_mul]
  exact congrArg abs (weighted_graph_sub_center dimension tube buffer solution inside unit)

end Cartan.FoldedPrescribedIncrementBalance
