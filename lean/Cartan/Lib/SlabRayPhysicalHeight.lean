import Cartan.Lib.SlabOrbitLabelReader
import Cartan.Lib.SlabMeridianConormal
import Cartan.Lib.BindingLevelPhysicalSamples
import Cartan.Lib.CylinderLocationCoordinates

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

set_option maxHeartbeats 1600000
set_option maxRecDepth 4200

namespace Cartan.SlabRayPhysicalHeight

open FoldedSlabRayCoordinates SlabOrbitLabelReader Folded SharpContinuation FoldedCenterPreparation
  FoldedFocalMeridianCoordinates FoldedPhysicalParallelCoordinates Cylinder

def evaluate {param : ℝ} {sectionMap : Field (Vec 4)} (chart : Chart param sectionMap)
    {dim : ℕ} (axis : Vec dim) (source : Source) : Vec (dim+6) :=
  let point := chart.forward ((source.1.1, direction source.1.2),source.2)
  location point.1 point.2 axis

theorem evaluate_smooth {param : ℝ} {sectionMap : Field (Vec 4)} (chart : Chart param sectionMap)
    {dim : ℕ} (axis : Vec dim) {source : Source} (member : source ∈ domain) : ContDiffAt ℝ ∞ (evaluate chart axis) source := by
  let normalize := fun src : Source => ((src.1.1,direction src.1.2),src.2)
  have nz := member.1.2
  have unit := direction_norm nz
  have normed : normalize source ∈ domain := ⟨⟨member.1.1, norm_ne_zero_iff.mp (by rw [unit]; norm_num)⟩,member.2⟩
  have normSmooth : ContDiffAt ℝ ∞ normalize source :=
    ((contDiffAt_fst.comp source contDiffAt_fst).prodMk
      (FoldedRoundSectionRegularity.direction_smooth (contDiffAt_snd.comp source contDiffAt_fst) nz)).prodMk contDiffAt_snd
  have ray := (chart.smooth_forward.contDiffAt (isOpen_domain.mem_nhds normed)).comp source normSmooth
  let time := fun src => (chart.forward (normalize src)).1
  let angle := fun src => (chart.forward (normalize src)).2
  have ts : ContDiffAt ℝ ∞ time source := ray.fst
  have ang : ContDiffAt ℝ ∞ angle source := ray.snd
  have axial : ContDiffAt ℝ ∞ (fun src => Real.tanh (time src) • axis) source := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (ts.sinh.div ts.cosh (Real.cosh_pos _).ne').smul contDiffAt_const
  have rest := (ts.cosh.inv (Real.cosh_pos _).ne').smul ang
  exact (joinL dim 6).contDiff.contDiffAt.comp source (axial.prodMk rest)

private theorem packed_weights {param : ℝ} (positive : 0 < param) (time : ℝ) :
    Real.tanh (FoldedCoreSlab.timeAt param time) = coordinate param (timeAxis time) ∧
      warp (FoldedCoreSlab.timeAt param time) = √(1 - coordinate param (timeAxis time)^2) := by
  have weights := BindingLevelPhysicalSamples.physical_weights positive (FoldedTestPackedPath.axis_inside time) (timeAxis_sq time)
  have axial : FoldedEndpointRadialWeights.axial param (timeAxis time) = coordinate param (timeAxis time) := by
    unfold FoldedEndpointRadialWeights.axial FoldedEndpointRadialWeights.weight coordinate denominator
    congr 2; ring
  exact ⟨weights.1.trans axial,weights.2.trans (by rw [FoldedEndpointRadialWeights.radius,axial])⟩

private theorem tube_expansion (data : MovingData) (rows : BandRows) (param time label offset : ℝ) :
    tubeMap data rows param ((time,label),offset) = pack param (timeAxis time,
      parallelSlice (sectionSlice (roundSection data rows)) time label offset) := by
  have same : parallelSlice (sectionSlice (roundSection data rows)) time =
      parallelSlice (FoldedSignedAxialSlice.signedAngular data rows) (timeAxis time) := by
    rw [FoldedInteriorAngularChart.parallel_at_logSquare, FoldedSignedParallelCoordinates.parallel_at_square, timeAxis_sq]
  simp only [tubeMap,comp_apply,logInput,FoldedAngularReflectionLaw.packedChart,FoldedSignedParallelCoordinates.chart,same]

attribute [local irreducible] roundSection tubeMap sectionSlice parallelSlice meridianPoint act

theorem evaluate_ray {param : ℝ} (positive : 0 < param) {data : MovingData} {rows : BandRows}
    (chart : Chart param (roundSection data rows)) {dim : ℕ} (axis : Vec dim) {time label offset : ℝ}
    (strip : Real.exp time ∈ Ioo (1/4) 13) (valid : label ∈ labels) (small : |offset| < 1 / 2^22)
    (rotation : FoldedBindingDisk.Rotation) {matrix : Vec 5} (rep : direction matrix = matrixDirection label rotation) :
    evaluate chart axis ((time,matrix),offset) = act rotation 1 (meridianPoint axis (tubeMap data rows param ((time,label),offset))) := by
  let sectionMap := roundSection data rows
  let ray := parallelSlice (sectionSlice sectionMap) time label offset
  have leaf := (chart.ray_values time strip label valid offset small rotation).2 1 zero_lt_one
  simp only [one_smul] at leaf
  let clock := FoldedCoreSlab.timeAt param time
  let read := fun point : AngularCylinder.Point 6 => location point.1 point.2 axis
  change read (chart.forward ((time,direction matrix),offset)) = _
  rw [rep]
  apply (congrArg read leaf).trans
  apply (BindingLevelPhysicalSamples.location_sample axis rotation clock ray).trans
  apply congrArg (fun vec => act rotation 1 (meridianPoint axis vec))
  obtain ⟨axial,radius⟩ := packed_weights positive time
  change !₂[warp (FoldedCoreSlab.timeAt param time) * ray 0,warp (FoldedCoreSlab.timeAt param time) * ray 1,
    Real.tanh (FoldedCoreSlab.timeAt param time),warp (FoldedCoreSlab.timeAt param time) * ray 2] = _
  rw [tube_expansion,axial,radius]; rfl

theorem graph_mem {dim : ℕ} {data : MovingData} {rows : BandRows} (positive : 0 < parameter dim)
    (tube : BufferedTube data (parameter dim)) (cap : SmoothCapRows (fittedRows data (parameter dim)) rows)
    (buffer : SectionBuffer (roundSection data rows)) (chart : Chart (parameter dim) (roundSection data rows))
    {height force phase map} (solution : Solution dim (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter dim) (roundSection data rows) height) {axis : Vec dim} (unit : ‖axis‖ = 1)
    {site : Base} (member : site ∈ base) : evaluate chart axis (site,lift height site) ∈ Round.inSpace (range map) := by
  have valid := labelOf_mem site.2
  obtain ⟨rotation,rep⟩ := unit_presents (direction_norm member.2)
  rw [labelOf_direction member.2] at rep
  obtain ⟨time,matrix⟩ := site
  change evaluate chart axis ((time,matrix), height time (labelOf matrix)) ∈ _
  rw [evaluate_ray positive chart axis (time := time) member.1 valid ((gate.1 time _ valid).trans_lt (by norm_num)) rotation rep]
  simpa only [tubeMap,comp_apply,logInput,FoldedTestPackedPath.meridian,FoldedTestPackedPath.input,uncurry] using
    contains positive tube cap buffer solution (time,labelOf matrix) valid axis unit rotation

end Cartan.SlabRayPhysicalHeight
