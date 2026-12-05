import Cartan.Lib.ChordGaussianSurfaceMass
import Cartan.Lib.MeridianProfileLocalization

open Set MeasureTheory
open scoped MeasureTheory NNReal

namespace Cartan.WeightedSlabHalves

open PhysicalChordGauge

theorem sphere_integral (dim : ℕ) (sites : Set (Sphere (dim + 5))) (weight : Vec (dim + 6) → ℝ) :
    (∫ point in Round.inSpace sites, weight point ∂μH[(dim : ℝ) + 4]) =
      ∫ point in sites, weight point.val ∂μH[(dim : ℝ) + 4] := by
  let inclusion : Sphere (dim + 5) → Vec (dim + 6) := Subtype.val
  have isometry : Isometry inclusion := isometry_subtype_coe
  have embedding : MeasurableEmbedding inclusion :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  have preserves : MeasurePreserving inclusion μH[(dim : ℝ) + 4]
      ((μH[(dim : ℝ) + 4] : Measure (Vec (dim + 6))).restrict (range inclusion)) :=
    ⟨isometry.continuous.measurable, isometry.map_hausdorffMeasure (Or.inl (by positivity))⟩
  have transport := preserves.setIntegral_image_emb embedding weight sites
  rw [Measure.restrict_restrict_of_subset (image_subset_range inclusion sites)] at transport
  exact transport

theorem normalized_integral {dim : ℕ} {graph front : Set (Vec (dim + 6))}
    (degree : 2 * halfDim dim = dim + 4) (charts : ClosedCharts (halfDim dim) graph)
    (insideFront : front ⊆ graph) (insideBack : reflection dim '' front ⊆ graph)
    (frontMeas : MeasurableSet front) (backMeas : MeasurableSet (reflection dim '' front))
    (separate : Disjoint front (reflection dim '' front))
    (null : areaMeasure (halfDim dim) graph (graph ∩ (front ∪ reflection dim '' front)ᶜ) = 0)
    (weight : Vec (dim + 6) → ℝ) (continuous : ContinuousOn weight graph)
    (symmetric : ∀ point ∈ front, weight (reflection dim point) = weight point) :
    (∫ point, weight point ∂areaMeasure (halfDim dim) graph) =
      (2 / (PatchHausdorffArea.normalization (dim + 4) : ℝ)) *
        ∫ point in front, weight point ∂μH[(dim : ℝ) + 4] := by
  let measure := areaMeasure (halfDim dim) graph
  let back := reflection dim '' front
  have excluded : ∀ᵐ point ∂measure, point ∉ graph ∩ (front ∪ back)ᶜ := compl_mem_ae_iff.mpr null
  have full : ∀ᵐ point ∂measure, point ∈ front ∪ back := by
    filter_upwards [ChordGaussianSurfaceMass.ae_mem_surface charts, excluded] with point onGraph kept
    exact by_contra fun missing => kept ⟨onGraph, missing⟩
  have integrable : Integrable weight measure := ChordGaussianSurfaceMass.integrable_surface charts continuous
  have raw (region : Set (Vec (dim + 6))) (inside : region ⊆ graph) :
      (∫ point in region, weight point ∂measure) = (PatchHausdorffArea.normalization (dim + 4) : ℝ)⁻¹ *
        ∫ point in region, weight point ∂μH[(dim : ℝ) + 4] := by
    dsimp only [measure]
    rw [areaMeasure, degree, Measure.restrict_smul, Measure.restrict_restrict_of_subset inside,
      integral_smul_nnreal_measure]
    simp [NNReal.smul_def]
  have reflected : (∫ point in back, weight point ∂μH[(dim : ℝ) + 4]) =
      ∫ point in front, weight point ∂μH[(dim : ℝ) + 4] := by
    let motion := (reflection dim).toIsometryEquiv
    have embedding : MeasurableEmbedding motion := motion.toHomeomorph.isClosedEmbedding.measurableEmbedding
    exact ((motion.measurePreserving_hausdorffMeasure ((dim : ℝ) + 4)).setIntegral_image_emb embedding
      weight front).trans (setIntegral_congr_fun frontMeas (fun point member => symmetric point member))
  rw [integral_eq_setIntegral full weight, setIntegral_union separate backMeas integrable.integrableOn
    integrable.integrableOn, raw front insideFront, raw back insideBack, reflected]
  ring

end Cartan.WeightedSlabHalves
