import Cartan.Lib.FoldedOuterMeridian
import Cartan.Lib.AxialFaceSignedTube
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.PolarActionLinearIsometry
import Cartan.Lib.NormalTubeAmbient
import Cartan.Lib.BindingDecayPolarEstimates
import Cartan.Lib.BindingCollarRadiusCalculus

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedOuterRootSites

open Folded SharpContinuation FoldedCenterPreparation FoldedOuterMeridian FoldedAngularSpliceAssembly
open FoldedPhysicalParallelCoordinates FoldedSignedParallelCoordinates FoldedAxialRadiusDerivatives

abbrev Site := ℝ × ℝ
abbrev Input := Site × ℝ

def expSite (site : Site) : Site := (Real.exp site.1, site.2)

def chart {dim : ℕ} (moving : MovingData) (rows : BandRows) (param : ℝ) (axis : Vec dim) (arg : Input) :=
  meridianPoint axis (FoldedAngularReflectionLaw.packedChart moving rows param (compactAxis arg.1.1, arg.1.2, arg.2))

variable {dim : ℕ} {moving : MovingData} {rows : BandRows} {param : ℝ} {axis : Vec dim}

theorem chart_smooth (positive : 0 < param) (tube : BufferedTube moving param)
    (caps : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    (unit : ‖axis‖ = 1) (arg : Input) (valid : arg.1.2 ∈ labels) :
    ContDiffAt ℝ ∞ (chart moving rows param axis) arg := by
  let reflect := fun point : Input => ((point.1.1, AxialFocalWeightedEuler.wall - point.1.2), point.2)
  have smooth : ContDiff ℝ ∞ reflect := by dsimp [reflect]; fun_prop
  have folded := AxialFaceSignedTube.smooth positive tube caps buffer (reflect arg)
    (by simpa [reflect] using valid)
  let place := PhysicalGraphPlacement.meridian axis unit
  have eqn : chart moving rows param axis = place ∘ AxialFaceSignedTube.chart moving rows param ∘ reflect := by
    funext point
    simp only [reflect, chart, AxialFaceSignedTube.chart, AxialFaceSignedTube.toParameters, comp_apply, sub_sub_cancel]
    rfl
  rw [eqn]
  exact place.toContinuousLinearMap.contDiff.contDiffAt.comp arg (folded.comp arg smooth.contDiffAt)

theorem chart_exp (positive : 0 < param) (tube : BufferedTube moving param)
    (buffer : SectionBuffer (roundSection moving rows)) (axis : Vec dim) (site : Site) (valid : site.2 ∈ labels)
    (amount : ℝ) : chart moving rows param axis (expSite site, amount) =
      meridianPoint axis (sample param (roundSection moving rows) site.1 site.2 amount) := by
  let sectionMap := roundSection moving rows
  let beta := sectionBeta sectionMap site.1 site.2
  obtain ⟨_, pos, value⟩ := FoldedSquareInverse.sectionBeta_facts buffer site.1 valid
  have unit : ‖sectionMap beta site.2‖ = 1 := FoldedMeridianUndilation.roundSection_unit moving rows tube valid
  have rawAxis : sectionMap beta site.2 2 = timeAxis site.1 := by rw [timeAxis, ← value, Real.sqrt_sq pos.le]
  have actual : center param sectionMap site.1 site.2 2 = coordinate param (timeAxis site.1) :=
    (dilated_coordinate positive sectionMap beta site.2 unit (value.trans_lt (FoldedSquareInverse.logSquare_mem _).2)).trans (congrArg _ rawAxis)
  have angular : parallelSlice (sectionSlice sectionMap) site.1 = parallelSlice (FoldedSignedAxialSlice.signedAngular moving rows) (timeAxis site.1) := by
    rw [FoldedInteriorAngularChart.parallel_at_logSquare, parallel_at_square, timeAxis_sq]
  have time := AxialFaceSignedTube.time_parameter (Real.exp_pos site.1)
  rw [Real.log_exp] at time
  apply congrArg (meridianPoint axis)
  change pack param (FoldedSignedParallelCoordinates.chart _ (compactAxis (Real.exp site.1), site.2, amount)) = sample param sectionMap site.1 site.2 amount
  simp only [sample, pack, FoldedSignedParallelCoordinates.chart, actual, angular, time]

theorem chart_mem_base (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (unit : ‖axis‖ = 1) {height : Field ℝ} {base : Set (Sphere (dim + 5))}
    (presented : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    (site : Site) (valid : site.2 ∈ labels) :
    chart moving rows (parameter dim) axis (expSite site, uncurry height site) ∈ Round.inSpace base := by
  let mer := FoldedTestPackedPath.meridian moving rows (parameter dim) height site
  have time := AxialFaceSignedTube.time_parameter (Real.exp_pos site.1)
  rw [Real.log_exp] at time
  have equal : chart moving rows (parameter dim) axis (expSite site, uncurry height site) = meridianPoint axis mer := by
    simp only [chart, expSite, time, mer, FoldedTestPackedPath.meridian, FoldedTestPackedPath.input]
  obtain ⟨beta, inside, matchMer⟩ := FoldedTestPackedPath.sample_beta positive tube buffer height site valid
  let place := PhysicalGraphPlacement.meridian axis unit
  have normOne : ‖place mer‖ = 1 := (place.norm_map _).trans (FoldedTestPackedPath.meridian_unit positive tube caps buffer height site valid)
  let point : Sphere (dim + 5) := ⟨_, mem_sphere_zero_iff_norm.mpr normOne⟩
  refine ⟨point, presented.image ▸ subset_closure ⟨beta, inside, site.2, valid, ?_⟩, equal.symm⟩
  rw [matchMer]
  exact ⟨axis, unit, 1, (FoldedOrbitSymmetries.act_identity _).symm⟩

theorem orbit_hits_iff {surface : Set (Sphere (dim + 5))} (invariance : invariant surface)
    (unit : ‖axis‖ = 1) (value : Vec 4) :
    (meridianOrbit dim value ∩ surface).Nonempty ↔ meridianPoint axis value ∈ Round.inSpace surface := by
  constructor
  · rintro ⟨point, ⟨other, otherUnit, rotation, equal⟩, member⟩
    obtain ⟨orthogonal, sends⟩ := Polar.exists_axial_orthogonal axis other (unit.trans otherUnit.symm)
    have placed : act rotation orthogonal (meridianPoint axis value) = point.val := by
      rw [FoldedOrbitSymmetries.act_meridian, sends, equal]
    have onImage : point.val ∈ act rotation orthogonal '' Round.inSpace surface := by
      rw [show act rotation orthogonal '' Round.inSpace surface = Round.inSpace surface from invariance rotation orthogonal]
      exact ⟨point, member, rfl⟩
    obtain ⟨pre, inside, same⟩ := onImage
    exact (Polar.actLinearIsometry rotation orthogonal).injective (same.trans placed.symm) ▸ inside
  · rintro ⟨point, member, same⟩
    exact ⟨point, ⟨axis, unit, 1, same.trans (FoldedOrbitSymmetries.act_identity _).symm⟩, member⟩

theorem closed_graph {surface : Set (Sphere (dim + 5))} {normal offset}
    (closed : Round.ClosedSurface (dim + 4) surface) (unit : Round.UnitNormal (dim + 4) (Round.inSpace surface) normal)
    (continuous : Continuous offset) : IsClosed (Round.inSpace (Round.graph surface normal offset)) := by
  obtain ⟨_, data⟩ := NormalTube.exists_tubeData closed unit
  let place := fun point => Round.normalPoint point (normal point) (offset point)
  have placeC : ContinuousOn place (Round.inSpace surface) :=
    ((Real.continuous_cos.comp continuous).continuousOn.smul continuousOn_id).add
      ((Real.continuous_sin.comp continuous).continuousOn.smul data.continuousOn_normal)
  have equal : Round.inSpace (Round.graph surface normal offset) = place '' Round.inSpace surface := by
    ext target
    constructor
    · rintro ⟨spherePoint, member, rfl⟩; exact member
    · rintro ⟨point, member, rfl⟩
      exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr (data.norm_normalPoint member _)⟩, ⟨point, member, rfl⟩, rfl⟩
  rw [equal]
  exact (data.compact.image_of_continuousOn placeC).isClosed

theorem read_membership (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (buffer : SectionBuffer (roundSection moving rows)) (unit : ‖axis‖ = 1) {cut : ℝ} {angle : Field ℝ}
    {surface : Set (Sphere (dim + 5))} (invariance : invariant surface)
    (reads : Reads dim (roundSection moving rows) surface cut angle) {site : Site}
    (member : site ∈ logZone dim cut ×ˢ labels) {amount : ℝ} (small : |amount| ≤ 1 / 2^18) :
    chart moving rows (parameter dim) axis (expSite site, amount) ∈ Round.inSpace surface ↔ amount = uncurry angle site := by
  rw [chart_exp positive tube buffer axis site member.2, ← orbit_hits_iff invariance unit]
  exact (reads _ member.1 _ member.2).2 _ small

set_option maxRecDepth 4000 in
theorem read_continuous (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (caps : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (unit : ‖axis‖ = 1) {cut : ℝ} {angle : Field ℝ} {surface : Set (Sphere (dim + 5))}
    (closed : IsClosed (Round.inSpace surface)) (invariance : invariant surface)
    (reads : Reads dim (roundSection moving rows) surface cut angle) :
    ContinuousOn (uncurry angle) (logZone dim cut ×ˢ labels) := by
  let domain := logZone dim cut ×ˢ labels
  let band := Icc (-(1 / 2^18 : ℝ)) (1 / 2^18)
  let selected := fun site : domain => (⟨uncurry angle site.val, abs_le.mp (reads _ site.property.1 _ site.property.2).1⟩ : band)
  let input := fun arg : domain × band => (expSite arg.1.val, arg.2.val)
  let placed := chart moving rows (parameter dim) axis ∘ input
  have inputC : Continuous input := by dsimp [input, expSite]; fun_prop
  have placedC : Continuous placed := continuous_iff_continuousAt.mpr fun arg =>
    (chart_smooth positive tube caps buffer unit (input arg) arg.1.property.2).continuousAt.comp inputC.continuousAt
  have equal : selected.graph = placed ⁻¹' Round.inSpace surface := by
    ext arg
    have hit : placed arg ∈ Round.inSpace surface ↔ arg.2.val = uncurry angle arg.1.val := by
      dsimp only [placed, input, comp_apply]
      exact read_membership (moving := moving) (rows := rows) (dim := dim) (axis := axis)
        (site := arg.1.val) (amount := arg.2.val) (angle := angle) (cut := cut) (surface := surface)
        positive tube buffer unit invariance reads arg.1.property (abs_le.mpr arg.2.property)
    change selected arg.1 = arg.2 ↔ placed arg ∈ Round.inSpace surface
    rw [Subtype.ext_iff, hit, eq_comm]
  have continuous : Continuous selected := continuous_of_isClosed_graph (equal ▸ closed.preimage placedC)
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp continuous)

end Cartan.FoldedOuterRootSites
