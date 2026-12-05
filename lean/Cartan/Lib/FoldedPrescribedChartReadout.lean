import Cartan.Lib.FoldedPrescribedSignedSamples
import Cartan.Lib.FoldedPrescribedCayleyChart
import Cartan.Lib.UnitCylinderChartCometric
import Cartan.Lib.FoldedLevelRayCalculus

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedPrescribedChartReadout

open AngularCylinder Folded FoldedCenterPreparation FoldedPrescribedCylinderPullback CoreSlabOrbitCoordinates
open BindingCayleyColumns FoldedLevelRayCalculus FoldedPrescribedCayleyChart FoldedPrescribedSignedSamples

def signedChart (points : Field (Vec 3)) (param : ℝ) (rotation : FoldedBindingDisk.Rotation)
    (timeNeg angleNeg : Bool) (coord : Coords 6) : Point 6 :=
  (sign timeNeg * clock param (coord 0), sign angleNeg • rotate rotation (tubeChart points coord))

def signedRay (points : Field (Vec 3)) (param : ℝ) (rotation : FoldedBindingDisk.Rotation)
    (timeNeg angleNeg : Bool) (logq label angle : ℝ) : Point 6 :=
  (sign timeNeg * clock param logq,
    sign angleNeg • rotate rotation (insertMeridian (parallelSlice points logq label angle)))

theorem chart_columns {points : Field (Vec 3)} {param logq label angle : ℝ} (hp : 0 < param)
    (spatial : DifferentiableAt ℝ (tubeChart points) (center logq label angle))
    (rotation : FoldedBindingDisk.Rotation) (timeNeg angleNeg : Bool) (index : Fin 6) :
    let site := center logq label angle
    coordinateDeriv (signedChart points param rotation timeNeg angleNeg) site index =
      (sign timeNeg * (if index = 0 then (timeRate param logq)⁻¹ else 0),
       sign angleNeg • rotate rotation (coordinateDeriv (tubeChart points) site index)) := by
  intro site
  have temporal : HasDerivAt (fun arg => clock param ((Function.update site index arg) 0))
      (if index = 0 then (timeRate param logq)⁻¹ else 0) (site index) := by
    by_cases hz : index = 0
    · subst index; simpa [site,BindingCayleyColumns.center] using clock_rate hp logq
    · simp only [Function.update_of_ne (Ne.symm hz),ite_eq_right hz]; exact hasDerivAt_const ..
  have angular := (rotate rotation).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
    (UnitCylinderChartCometric.line_rate spatial index)
  exact ((temporal.const_mul (sign timeNeg)).prodMk (angular.const_smul (sign angleNeg))).deriv

theorem chart_metric {points : Field (Vec 3)} {param logq label angle : ℝ} (hp : 0 < param)
    (spatial : DifferentiableAt ℝ (tubeChart points) (center logq label angle))
    (rotation : FoldedBindingDisk.Rotation) (timeNeg angleNeg : Bool) (row col : Fin 6) :
    let site := center logq label angle
    let velocity := coordinateDeriv (signedChart points param rotation timeNeg angleNeg) site
    tubeMetric points param site row col = pairing (velocity row) (velocity col) := by
  dsimp only
  rw [chart_columns hp spatial, chart_columns hp spatial]
  simp only [pairing,real_inner_smul_left,real_inner_smul_right,LinearIsometryEquiv.inner_map_map,
    tubeMetric,Matrix.of_apply]
  change _ + (if row = 0 ∧ col = 0 then (timeRate param logq)⁻¹ ^ 2 else 0) = _
  cases timeNeg <;> cases angleNeg <;> by_cases hr : row = 0 <;> by_cases hc : col = 0 <;>
    simp [sign,hr,hc,pow_two,add_comm]

def bounded (field : Point 6 → ℝ) (valueBound gradientBound : ℝ) : Set (Point 6) :=
  {point | |field point| ≤ valueBound ∧ length (grad field point) ≤ gradientBound}

theorem bounded_closed {field : Point 6 → ℝ} (smooth : ContDiff ℝ ∞ field) (valueBound gradientBound : ℝ) :
    IsClosed (bounded field valueBound gradientBound) := by
  have gc : Continuous (grad field) := continuous_iff_continuousAt.mpr fun _ => (gradSmoothAt smooth.contDiffAt).continuousAt
  have lc : Continuous (fun point => length (grad field point)) :=
    Real.continuous_sqrt.comp ((gc.fst.mul gc.fst).add (gc.snd.inner gc.snd))
  exact (isClosed_le smooth.continuous.abs continuous_const).inter (isClosed_le lc continuous_const)

theorem regular_ray {moving : MovingData} {param : ℝ} {rows : BandRows} (hp : 0 < param)
    (tube : BufferedTube moving param) (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) {dim : ℕ} (axis : Vec dim)
    {force : Vec (dim+6) → ℝ} (signed : SignedForce dim force) {valueBound gradientBound scale : ℝ}
    (bounds : ChartJetBounds param (roundSection moving rows)
      (sampledForce param (roundSection moving rows) axis force) valueBound gradientBound)
    (scaleBound : |scale| ≤ 1) (rotation : FoldedBindingDisk.Rotation) (timeNeg angleNeg : Bool)
    (logq label angle : ℝ) (inside : label ∈ Ioo (0:ℝ) (Real.pi/6)) (small : |angle| < 1 / 2 ^ 22) :
    signedRay (sectionSlice (roundSection moving rows)) param rotation timeNeg angleNeg logq label angle ∈
      bounded (ambientForce axis force scale) valueBound gradientBound := by
  let sectionMap := roundSection moving rows
  let points := sectionSlice sectionMap
  let site := center logq label angle
  let source := signedChart points param rotation timeNeg angleNeg
  let model := fun coord : Coords 6 => sampledForce param sectionMap axis force (coord 0) (coord 1) (coord 2)
  let field := ambientForce axis force scale
  let factor := scale * sign angleNeg
  have smoothRows := fun band => (caps band).1
  have good := interior_label inside
  have spatial := spatial_diff (points := points) (angle := angle)
    ((FoldedEndpointAngularFrame.log_slice tube smoothRows buffer logq good).1.differentiableAt (by simp))
    ((FoldedEndpointAngularFrame.log_normal tube smoothRows buffer logq good).1.differentiableAt (by simp))
  have timeDiff : DifferentiableAt ℝ (fun coord : Coords 6 => clock param (coord 0)) site :=
    (clock_rate hp logq).differentiableAt.comp (f := fun coord : Coords 6 => coord 0) site (differentiableAt_apply 0 site)
  have sourceDiff : DifferentiableAt ℝ source site :=
    (timeDiff.const_mul (sign timeNeg)).prodMk
      (((rotate rotation).differentiableAt.comp site spatial).const_smul (sign angleNeg))
  have whereLabel : ∀ᶠ coord in 𝓝 site, coord 1 ∈ Ioo (0:ℝ) (Real.pi/6) :=
    (continuous_apply (1 : Fin 6)).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds inside)
  have placed (coord : Coords 6) : source coord = (sign timeNeg * clock param (coord 0),
      sign angleNeg • rotate (rotation * rotationAt coord)
        (insertMeridian (parallelSlice points (coord 0) (coord 1) (coord 2)))) := by
    dsimp only [source,signedChart]; rw [chart_rotated,rotate_product]
  have unit : ∀ᶠ coord in 𝓝 site, ‖(source coord).2‖ = 1 := by
    filter_upwards [whereLabel] with coord hl
    rw [placed]
    simp only [norm_smul,LinearIsometryEquiv.norm_map]
    have isometry (vec : Vec 3) : ‖insertMeridian vec‖ = ‖vec‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simpa only [real_inner_self_eq_norm_sq] using inner_insert vec vec
    rw [isometry,FoldedEndpointAngularFrame.parallel_unit tube smoothRows buffer _ (interior_label hl)]
    cases angleNeg <;> norm_num [sign]
  have agrees : field ∘ source =ᶠ[𝓝 site] fun coord => factor * model coord := by
    filter_upwards [whereLabel] with coord hl
    rw [Function.comp_apply,placed]
    change ambientForce axis force scale _ = _
    rw [signed_value axis signed]
    exact congrArg (factor * ·) (sampled_value hp tube buffer axis force (coord 0) (coord 1) (coord 2) (interior_label hl))
  have fSmooth := ambient_smooth axis signed.1 scale
  have lengthEq := UnitCylinderChartCometric.scaled_readout sourceDiff unit (fSmooth.differentiable (by simp) _)
    (chart_metric hp spatial rotation timeNeg angleNeg) (metric_positive hp tube caps buffer logq label angle inside
      (small.le.trans (by norm_num))) agrees
  have sampleEq : source site = signedRay points param rotation timeNeg angleNeg logq label angle := by
    dsimp only [source,signedChart,site,signedRay]; rw [chart_center]; rfl
  rw [← sampleEq]
  have factorBound : |factor| ≤ 1 := by cases angleNeg <;> simpa [factor,sign] using scaleBound
  have ceilings := bounds logq label angle inside small
  constructor
  · change |(field ∘ source) site| ≤ _
    rw [agrees.self_of_nhds,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) factorBound).trans ceilings.1
  · change length (grad field (source site)) ≤ _
    rw [lengthEq]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) factorBound).trans ceilings.2

end Cartan.FoldedPrescribedChartReadout
