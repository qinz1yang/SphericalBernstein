import Cartan.Spec.cartan_physical_distance_fiber_coordinates
import Cartan.Lib.PhysicalPrincipalRayGram
import Cartan.Lib.PhysicalPrincipalOrbitBlocks

noncomputable section

open Matrix

namespace Cartan.Proof

open PhysicalDistanceMassForms PhysicalDistanceHomotopy PhysicalChamberForms PhysicalPrincipalCongruence
open PhysicalPrincipalOrbitBlocks PhysicalSectionRayDifferential PhysicalPrincipalRayGram

private theorem fiber_graph_agrees {count : ℕ} {center : PhysicalCenter}
    {normal : Vec (count + 1 + 6) → Vec (count + 1 + 6)}
    (tube : PhysicalSignedTube.SignedTube (count + 1) center normal) {beta label : ℝ}
    (member : interior beta label) (chart : Chart (geometry (count + 1) center beta label).metric
      (geometry (count + 1) center beta label).secondForm)
    (axial : physicalPoint center beta label 2 ≠ 0) (gaps : ∀ index, gap (physicalPoint center beta label).ofLp index ≠ 0)
    (bound : (geometry (count + 1) center beta label).potential ≤ 4393)
    (height : SignedHeight (count + 1) center)
    (short : |sectionHeight (count + 1) center height.val beta label| ≤ 1 / 100000) :
    let geom := geometry (count + 1) center beta label
    let curv := curvatures count geom chart.curv
    let jet : Jet (count + 1 + 4) := (sectionHeight (count + 1) center height.val beta label,
      lift count chart.basis (sectionJet (count + 1) center height.val beta label))
    (physicalGeometry (count + 1) (displacedSection (count + 1) center height.val) beta label).density =
      geom.density * areaRatio curv jet ∧ distanceSquare (count + 1) center height.val beta label = gaugeSquare curv jet := by
  let points := physicalPoint center
  let geom := geometry (count + 1) center beta label
  let curv := curvatures count geom chart.curv
  let offset := sectionHeight (count + 1) center height.val beta label
  let slope := sectionJet (count + 1) center height.val beta label
  let jet : Jet (count + 1 + 4) := (offset, lift count chart.basis slope)
  let graph := displacedSection (count + 1) center height.val
  let graphGeom := physicalGeometry (count + 1) graph beta label
  have bound_curv : fiberPotential curv ≤ 4393 := (moments count points beta label chart).1.trans_le bound
  have pos (index : Fin 2) : 0 < parallelFactor chart.curv offset index := by
    have full := PhysicalParallelGramLaw.short_factor_pos bound_curv short (index.natAdd (count + 3))
    simpa only [curv, curvatures, parallelFactor, Fin.append_right] using full
  have metric_eq : chart.basisᵀ * graphGeom.metric * chart.basis =
      PhysicalParallelGramLaw.tiltedMetric (parallelFactor chart.curv offset) (chart.basisᵀ *ᵥ slope) :=
    displaced_metric (rayFrame_at (site := (beta, label)) tube member) chart offset slope _
      (displaced_rate (site := (beta, label)) tube member height)
  obtain ⟨area, inverse⟩ := graph_laws chart pos metric_eq
  have orbit := orbit_scaling count points beta label offset axial gaps
  change (∏ index, gap (graph beta label).ofLp index) * graph beta label 2 ^ count =
    ((∏ index, gap (points beta label).ofLp index) * points beta label 2 ^ count) *
      ((Real.cos offset - geom.axialCurv * Real.sin offset) ^ count * ∏ index, parallelFactor geom.gapCurv offset index) at orbit
  obtain ⟨slopes, product⟩ := parallel_blocks count geom chart.curv chart.basis offset slope
  change parallelSlopeSquare curv jet = _ at slopes
  change (∏ index, parallelFactor curv offset index) = _ at product
  constructor
  · change Real.sqrt graphGeom.metric.det * (∏ index, gap (graph beta label).ofLp index) * graph beta label 2 ^ count =
      (Real.sqrt geom.metric.det * (∏ index, gap (points beta label).ofLp index) * points beta label 2 ^ count) *
        ((∏ index, parallelFactor curv offset index) * Real.sqrt (1 + parallelSlopeSquare curv jet))
    rw [mul_assoc (Real.sqrt graphGeom.metric.det), orbit, area, slopes, product]
    ring
  · change quadratic graphGeom.metric⁻¹ slope + (160 * offset) ^ 2 =
      parallelSlopeSquare curv jet / (1 + parallelSlopeSquare curv jet) + (160 * offset) ^ 2
    rw [slopes, inverse]

private theorem fiber_model_exists (count : ℕ) (positive : 0 < count) (center : PhysicalCenter)
    (normal : Vec (count + 1 + 6) → Vec (count + 1 + 6))
    (tube : PhysicalSignedTube.SignedTube (count + 1) center normal) (bounds : ChamberBounds (count + 1) center) :
    ∃ model : FiberModel (count + 1), ModelAgrees model center := by
  classical
  let geom := geometry (count + 1) center
  have charts (beta label : ℝ) (member : interior beta label) : Nonempty (Chart (geom beta label).metric (geom beta label).secondForm) := by
    apply chart_exists (Matrix.posSemidef_gram (𝕜 := ℝ) _) (nondegenerate positive bounds member).1
    have regular := PhysicalSectionRealization.section_contDiffAt (pair := (beta, label)) tube member
    ext first second
    change inner ℝ (derivAxis second (derivAxis first (physicalPoint center)) beta label) _ =
      inner ℝ (derivAxis first (derivAxis second (physicalPoint center)) beta label) _
    rw [PhysicalChamberJets.second_axis_eq regular, PhysicalChamberJets.second_axis_eq regular,
      (regular.isSymmSndFDerivAt (by norm_num)).eq]
  let dataAt (beta label : ℝ) : Coords (count + 1 + 4) × (Coords 2 →ₗ[ℝ] Slope (count + 1 + 4)) :=
    if member : interior beta label then
      let chart := Classical.choice (charts beta label member)
      (curvatures count (geom beta label) chart.curv, lift count chart.basis)
    else (0, 0)
  let model : FiberModel (count + 1) := ⟨fun beta label => (dataAt beta label).1, fun beta label => (dataAt beta label).2⟩
  refine ⟨model, ?_⟩
  intro beta label member
  let chart := Classical.choice (charts beta label member)
  have values := moments count (physicalPoint center) beta label chart
  have orbit := (nondegenerate positive bounds member).2
  have bound := (bounds.curvature beta label member).2.1
  have curv_bound : (geom beta label).potential ≤ 4393 := bound.trans (by split <;> norm_num)
  simp only [model, FiberModel.jet, dataAt, dite_eq_left member]
  exact ⟨values.1, values.2, lift_norm chart count,
    fiber_graph_agrees tube member chart orbit.1 orbit.2 curv_bound⟩

theorem cartan_physical_distance_fiber_coordinates : Cartan.Spec.cartan_physical_distance_fiber_coordinates := by
  intro dim center normal small tube bounds
  rcases small with rfl | rfl
  · exact fiber_model_exists 3 (by decide) center normal tube bounds
  · exact fiber_model_exists 5 (by decide) center normal tube bounds

end Cartan.Proof
