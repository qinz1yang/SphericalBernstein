import Cartan.Spec.cartan_equator_compact_integral_second_derivative
import Cartan.Lib.CompactParameterHessian
import Cartan.Lib.EquatorLatitudeCoordinates

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace Cartan.Proof

theorem cartan_equator_compact_integral_second_derivative :
    Cartan.Spec.cartan_equator_compact_integral_second_derivative := by
  intro k density value harea hsmooth hpoint
  let inclusion : Cartan.Sphere (k + 5) → Cartan.Vec (k + 6) := Subtype.val
  let surface := Cartan.Polar.equator k
  let support := Cartan.Round.inSpace surface
  have hcompact : IsCompact support := Cartan.Polar.Latitude.compact_base k
  have hinclusion : MeasurableEmbedding inclusion :=
    MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet
  have hpreimage : inclusion ⁻¹' support = surface := hinclusion.injective.preimage_image _
  have hsurface : MeasurableSet surface := hpreimage ▸ hinclusion.measurable hcompact.measurableSet
  let source : Measure (Cartan.Sphere (k + 5)) := μH[(k : ℝ) + 4]
  letI : IsFiniteMeasure (source.restrict surface) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact harea⟩
  let measure := (source.restrict surface).map inclusion
  letI : IsFiniteMeasure measure := (source.restrict surface).isFiniteMeasure_map inclusion
  have hsupported : measure.restrict support = measure := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply hinclusion.ae_map_iff.mpr
    filter_upwards [ae_restrict_mem (μ := source) hsurface] with point hp
    exact ⟨point, hp, rfl⟩
  have hintegral (field : Cartan.Vec (k + 6) → ℝ) :
      (∫ point in support, field point ∂measure) = Cartan.Polar.equatorIntegral k field := by
    rw [hsupported]
    exact hinclusion.integral_map field
  have hderiv := Cartan.Variation.hasDerivAt_deriv_weighted_setIntegral
    (measure := measure) hcompact (weight := fun _ => (1 : ℝ)) continuousOn_const hsmooth hpoint
  simpa only [one_mul, hintegral] using hderiv

end Cartan.Proof
