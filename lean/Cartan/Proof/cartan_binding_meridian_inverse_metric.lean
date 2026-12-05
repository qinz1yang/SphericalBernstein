import Cartan.Spec.cartan_binding_meridian_inverse_metric
import Cartan.Lib.BindingMeridianBlockAlgebra
import Cartan.Lib.BindingPolarInverseCollar
import Cartan.Lib.BindingRadiusDifferential
import Cartan.Lib.BindingCayleyColumns

noncomputable section

open Set hiding center
open Matrix hiding gram
open Filter
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.BindingMeridianComparison

open Folded FoldedBindingCollar BindingCayleyColumns BindingPolarMetricModel BindingRadiusDifferential

set_option backward.isDefEq.respectTransparency false

theorem center_path_deriv {param sectionMap} (positive : 0 < param) (polar : PolarFrame param sectionMap)
    (time label height : ℝ → ℝ) {arg : ℝ} {tangent : Site}
    (regular : label arg ∈ Ioo 0 (Real.pi / 6)) (small : radiusAt param (time arg) < polar.width)
    (path : HasDerivAt (fun val => (radiusAt param (time val), label val, height val)) tangent arg) :
    HasDerivAt (fun val => tubeChart (sectionSlice sectionMap) (center (time val) (label val) (height val)))
      (insertMeridian (fderiv ℝ (angular polar) (radiusAt param (time arg), label arg, height arg) tangent)) arg := by
  let site (val : ℝ) : Site := (radiusAt param (time val), label val, height val)
  have diff := (angular_smooth polar (site := site arg) ⟨(radius_pos positive _).le, small.le⟩
    (Ioo_subset_Icc_self regular)).differentiableAt (by simp)
  have angularPath := diff.hasFDerivAt.comp_hasDerivAt (f := site) arg path
  apply (insertMeridian.hasFDerivAt.comp_hasDerivAt arg angularPath).congr_of_eventuallyEq
  have radialContinuous : ContinuousAt (fun val => (site val).1) arg := path.continuousAt.fst
  have labelContinuous : ContinuousAt label arg := path.continuousAt.snd.fst
  filter_upwards [radialContinuous.eventually_lt continuousAt_const small,
    labelContinuous (Ioo_mem_nhds regular.1 regular.2)] with val radiusSmall labelRegular
  obtain ⟨pt, normal, _⟩ := polar.samples (time val) (label val) labelRegular radiusSmall
  rw [chart_center]
  change insertMeridian (parallelSlice _ _ _ _) = insertMeridian (angular polar (site val))
  simp only [parallelSlice, pt, normal, angular, site]

theorem active_velocity {param sectionMap} (positive : 0 < param) (polar : PolarFrame param sectionMap)
    (time label height : ℝ) (regular : label ∈ Ioo 0 (Real.pi / 6))
    (small : radiusAt param time < polar.width) (idx : Fin 3) :
    coordinateDeriv (tubeChart (sectionSlice sectionMap)) (center time label height) (idx.castAdd 3) =
      insertMeridian (column polar (radiusAt param time, label, height) idx) := by
  let coord := center time label height
  fin_cases idx
  · have update (val : ℝ) : Function.update coord 0 val = center val label height := by
      funext col; fin_cases col <;> simp [coord, center, Function.update]
    change deriv (fun val => tubeChart _ (Function.update coord 0 val)) time = _
    simp only [update]
    exact (center_path_deriv positive polar id (fun _ => label) (fun _ => height) regular small
      ((radial_deriv positive time).prodMk ((hasDerivAt_const time label).prodMk (hasDerivAt_const time height)))).deriv
  · have update (val : ℝ) : Function.update coord 1 val = center time val height := by
      funext col; fin_cases col <;> simp [coord, center, Function.update]
    change deriv (fun val => tubeChart _ (Function.update coord 1 val)) label = _
    simp only [update]
    exact (center_path_deriv positive polar (fun _ => time) id (fun _ => height) regular small
      ((hasDerivAt_const label (radiusAt param time)).prodMk
        ((hasDerivAt_id label).prodMk (hasDerivAt_const label height)))).deriv
  · have update (val : ℝ) : Function.update coord 2 val = center time label val := by
      funext col; fin_cases col <;> simp [coord, center, Function.update]
    change deriv (fun val => tubeChart _ (Function.update coord 2 val)) height = _
    simp only [update]
    exact (center_path_deriv positive polar (fun _ => time) (fun _ => label) id regular small
      ((hasDerivAt_const height (radiusAt param time)).prodMk
        ((hasDerivAt_const height label).prodMk (hasDerivAt_id height)))).deriv

theorem metric_block {param sectionMap} (positive : 0 < param) (polar : PolarFrame param sectionMap)
    (time label height : ℝ) (regular : label ∈ Ioo 0 (Real.pi / 6))
    (small : radiusAt param time < polar.width) (vec : Coords 3) :
    tubeMetric (sectionSlice sectionMap) param (center time label height) *ᵥ BindingMeridianBlockAlgebra.extend vec =
      BindingMeridianBlockAlgebra.extend (gram polar (radiusAt param time, label, height) *ᵥ vec) := by
  apply BindingMeridianBlockAlgebra.invariant_block
  · intro row col
    simp only [tubeMetric, Matrix.of_apply, active_velocity positive polar time label height regular small,
      inner_insert, gram]
    fin_cases row <;> fin_cases col <;> simp [center, time_inverse_sq positive]
  · intro row col
    simp only [tubeMetric, Matrix.of_apply, active_velocity positive polar time label height regular small,
      orbit_orthogonal]
    fin_cases row <;> simp

end Cartan.BindingMeridianComparison

namespace Cartan.Proof

open Folded FoldedBindingCollar BindingPolarMetricModel BindingMeridianBlockAlgebra

theorem cartan_binding_meridian_inverse_metric : Cartan.Spec.cartan_binding_meridian_inverse_metric := by
  intro param sectionMap positive _ polar
  obtain ⟨collar, collarPos, bound⟩ := BindingPolarInverseCollar.inverse_collar polar
  refine ⟨min collar polar.width, lt_min collarPos polar.positive, 15, by norm_num, ?_⟩
  intro time label height regular heightBound small
  dsimp only
  intro timePart labelPart heightPart
  have radial := BindingRadiusDifferential.radius_pos positive time
  obtain ⟨unit, entries⟩ := bound _ label height radial.le (lt_min_iff.mp small).1
    (Ioo_subset_Icc_self regular) heightBound
  simpa [extend, BindingCayleyColumns.center, show (3 : ℝ) * 5 = 15 by norm_num] using inverse_bound (by norm_num : (0 : ℝ) ≤ 5)
    (BindingMeridianComparison.metric_block positive polar time label height regular (lt_min_iff.mp small).2)
    unit entries ![timePart, labelPart, heightPart]

end Cartan.Proof
