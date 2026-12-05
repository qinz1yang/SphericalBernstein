import Cartan.Spec.folded_slab_principal_distance_frame
import Cartan.Lib.SlabReaderTimeColumn
import Cartan.Lib.SlabPrincipalTensorBound

noncomputable section

open Set Real
open scoped InnerProductSpace

namespace Cartan.Proof

open AngularCylinder FoldedSlabDistanceFrame FoldedChamberHessianFiber SlabReaderPrincipalFrame
open PresentedSlabRayFrame SlabPresentedOrbitEntries CoreSlabMeridianRates SlabReaderRayJets

theorem folded_slab_principal_distance_frame : Cartan.Spec.folded_slab_principal_distance_frame := by
  intro param positive sectionMap points regular distance reader time radial label valid angle small fiber budget bound rot point
  have inside : exp time ∈ Ioo (1/4 : ℝ) 13 :=
    ⟨lt_of_lt_of_le (by norm_num) radial.1,lt_of_le_of_lt radial.2 (by norm_num)⟩
  have allowed : |angle| < 1/2^22 := small.trans_lt (by norm_num)
  have frame := regular_frame regular param time valid
  have st : stretchAt points param time label angle 0 ≠ 0 := (lt_of_lt_of_le (by norm_num) (half_stretch budget small 0)).ne'
  change length (grad distance (site points param time label angle rot)) ≤ _ ∧ hessianBound distance (site points param time label angle rot) _
  constructor
  · have identity := reader_gradient reader positive regular inside valid allowed rot
    change grad distance (site points param time label angle rot) = (-fiber.speed,unitRay points time label angle rot) at identity
    rw [identity]
    have nn := (placed_frame frame angle rot).1
    change √((-fiber.speed) * (-fiber.speed) + ⟪unitRay points time label angle rot,unitRay points time label angle rot⟫_ℝ) ≤ _
    rw [nn,neg_mul_neg,← sq,add_comm]; exact budget.2.1
  · apply SlabPrincipalTensorBound.from_columns (normal := unitRay points time label angle rot) (axes := axes points time label rot)
      (clock := clockEntry points param time label angle) (mixed := mixed points param time label angle)
      (bent := bend points param time label angle) (site_unit frame angle rot) (axes_orthonormal frame rot)
      (spatial_basis frame angle rot) (fun index => (axis_orthogonal frame angle rot index).1)
      (SlabReaderTimeColumn.time_column reader positive regular inside valid allowed rot st)
      (normal_column reader positive regular inside valid allowed rot)
    · intro index
      refine Fin.cases ?_ (fun pole => ?_) index
      · simp only [ite_true,axes,Fin.cons_zero]
        exact meridian_column reader positive regular inside valid allowed rot st
      · simp only [Fin.succ_ne_zero,ite_false,axes,Fin.cons_succ]
        exact orbit_column reader positive regular inside valid small rot budget pole
    · norm_num
    · intro clock angular
      have estimate := bound clock angular
      change |clockEntry points param time label angle * clock ^ 2 -
        2 * (fiber.gradient / stretchAt points param time label angle 0) * clock * angular 0 -
        ∑ index, ((sin angle + fiber.curv index * cos angle) / stretchAt points param time label angle index) * angular index ^ 2| ≤ _ at estimate
      convert estimate using 1
      congr 1
      simp only [mixed,bend,neg_div,neg_mul,mul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]
      rfl

end Cartan.Proof
