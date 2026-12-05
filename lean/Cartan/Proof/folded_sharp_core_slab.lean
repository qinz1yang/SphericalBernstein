import Cartan.Spec.folded_sharp_core_slab
import Cartan.Lib.FoldedCoreSlabCenterForm
import Cartan.Lib.FoldedCoreSlabMidpointComparison
import Cartan.Lib.SlabReaderTimeColumn
import Cartan.Lib.SlabPrincipalTensorBound
import Cartan.Proof.folded_core_slab_level_presentation
import Cartan.Proof.folded_core_slab_tangent_projection
import Cartan.Proof.folded_core_slab_parallel_trace
import Cartan.Proof.folded_core_slab_prescribed_trace
import Cartan.Proof.folded_core_slab_reflected_offset_reader_closure
import Cartan.Proof.folded_slab_meridian_acceleration_stability

noncomputable section

open Set Real
open scoped InnerProductSpace

namespace Cartan.Proof

open AngularCylinder FoldedSlabDistanceFrame FoldedChamberHessianFiber SlabReaderPrincipalFrame
open PresentedSlabRayFrame SlabPresentedOrbitEntries CoreSlabMeridianRates SlabReaderRayJets
open FoldedCoreSlabMidpointComparison

private theorem principal_form_estimate {param : ℝ} (positive : 0 < param) {sectionMap : Field (Vec 4)}
    (regular : Regular (Folded.sectionSlice sectionMap)) {distance : Point 6 → ℝ}
    (reader : ReadsPositive param sectionMap distance) {time label angle : ℝ}
    (radial : exp time ∈ Icc (1 / 3 : ℝ) 12) (valid : label ∈ Ioo (0 : ℝ) (π / 6)) (small : |angle| ≤ 1 / 2 ^ 23)
    (budget : (dataAt (Folded.sectionSlice sectionMap) param time label).WithinBudget)
    (bound : parallelFormBound (dataAt (Folded.sectionSlice sectionMap) param time label)
      (timeEntry (Folded.sectionSlice sectionMap) param time label) angle 51) (rot : FoldedBindingDisk.Rotation) :
    let point := FoldedCoreSlab.ray param sectionMap time label angle rot
    length (grad distance point) ≤ 1301 / 1000 ∧ hessianBound distance point 51 := by
  let points := Folded.sectionSlice sectionMap
  let fiber := dataAt points param time label
  have inside : exp time ∈ Ioo (1 / 4 : ℝ) 13 :=
    ⟨lt_of_lt_of_le (by norm_num) radial.1, lt_of_le_of_lt radial.2 (by norm_num)⟩
  have allowed : |angle| < 1 / 2 ^ 22 := small.trans_lt (by norm_num)
  have frame := regular_frame regular param time valid
  have stretch : stretchAt points param time label angle 0 ≠ 0 := (lt_of_lt_of_le (by norm_num) (half_stretch budget small 0)).ne'
  change length (grad distance (site points param time label angle rot)) ≤ _ ∧ hessianBound distance (site points param time label angle rot) _
  constructor
  · have identity := reader_gradient reader positive regular inside valid allowed rot
    change grad distance (site points param time label angle rot) = (-fiber.speed, unitRay points time label angle rot) at identity
    rw [identity]
    change √((-fiber.speed) * (-fiber.speed) + ⟪unitRay points time label angle rot, unitRay points time label angle rot⟫_ℝ) ≤ _
    rw [(placed_frame frame angle rot).1, neg_mul_neg, ← sq, add_comm]
    exact budget.2.1
  · apply SlabPrincipalTensorBound.from_columns (normal := unitRay points time label angle rot) (axes := axes points time label rot)
      (clock := clockEntry points param time label angle) (mixed := mixed points param time label angle)
      (bent := bend points param time label angle) (site_unit frame angle rot) (axes_orthonormal frame rot)
      (spatial_basis frame angle rot) (fun index => (axis_orthogonal frame angle rot index).1)
      (SlabReaderTimeColumn.time_column reader positive regular inside valid allowed rot stretch)
      (normal_column reader positive regular inside valid allowed rot)
    · intro index
      refine Fin.cases ?_ (fun pole => ?_) index
      · simp only [ite_true, axes, Fin.cons_zero]
        exact meridian_column reader positive regular inside valid allowed rot stretch
      · simp only [Fin.succ_ne_zero, ite_false, axes, Fin.cons_succ]
        exact orbit_column reader positive regular inside valid small rot budget pole
    · norm_num
    · intro clock angular
      have estimate := bound clock angular
      change |clockEntry points param time label angle * clock ^ 2 -
        2 * (fiber.gradient / stretchAt points param time label angle 0) * clock * angular 0 -
        ∑ index, ((sin angle + fiber.curv index * cos angle) / stretchAt points param time label angle index) * angular index ^ 2| ≤ _ at estimate
      convert estimate using 1
      congr 1
      simp only [mixed, bend, neg_div, neg_mul, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
      rfl

theorem folded_sharp_core_slab : Cartan.Spec.folded_sharp_core_slab := by
  intro moving dim dimension param forces tube cylinder
  have level := folded_core_slab_level_presentation moving dim dimension tube cylinder
  have tangent := folded_core_slab_tangent_projection moving dim dimension tube cylinder
  have parallel := folded_core_slab_parallel_trace moving dim dimension forces tube cylinder
  have prescribed := folded_core_slab_prescribed_trace moving dim dimension forces tube cylinder
  have forms := FoldedCoreSlabCenterForm.forms dimension forces tube cylinder
  have stability := folded_slab_meridian_acceleration_stability moving dim dimension tube 1 zero_lt_one
  have coefficients := FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension tube cylinder 1 zero_lt_one
  obtain ⟨cut, cutPos, common⟩ := level.and (tangent.and (parallel.and (prescribed.and (forms.and (stability.and coefficients)))))
  refine ⟨cut, cutPos, ?_⟩
  intro rows force ready sectionMap small time inTime map height solution gate boundary nonnegative slices
  obtain ⟨levelAt, tangentAt, parallelAt, prescribedAt, formAt, stableAt, _, regular, _, budgets⟩ := common rows force ready
  obtain ⟨graph, model⟩ := levelAt time inTime map height solution gate
  obtain ⟨positive, upper⟩ := FoldedBracketingCoefficients.parameters dimension
  have tensor := folded_core_slab_reflected_offset_reader_closure moving rows param (1301 / 1000) 51
    (fun logq radial => (stableAt logq radial).1)
    (fun distance reader logq radial label valid angle bound rotation => principal_form_estimate positive regular
      reader radial valid bound (budgets logq label valid) (formAt height graph model logq radial label valid angle bound) rotation)
    height gate.1 graph model
  exact height_of_contacts positive upper model solution.continuousHeight gate.1 (contacts_of_tensor positive.le
    (tangentAt height solution.smoothHeight solution.odd gate graph model) tensor (parallelAt height gate.1 graph model)
    (prescribedAt small time inTime map height solution gate graph model)) nonnegative slices

end Cartan.Proof
