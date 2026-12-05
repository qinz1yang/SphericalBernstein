import Cartan.Spec.cartan_binding_volume_error_polar_jet
import Cartan.Proof.cartan_binding_volume_error_polar_jet.Factor
import Cartan.Lib.BindingCollarPolarEstimate

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedBindingCollar BindingPolarVolume

theorem cartan_binding_volume_error_polar_jet : Cartan.Spec.cartan_binding_volume_error_polar_jet := by
  intro dim param sectionMap positive polar extension core coreSmooth trace
  obtain ⟨cap, capPos, traceEq⟩ := trace
  obtain ⟨sourceWidth, sourcePos, smallSource⟩ := polar.source_small cap capPos
  obtain ⟨curvWidth, curvPos, curvature, curvSmooth, curvEq⟩ := extension
  let width := min polar.width (min curvWidth sourceWidth)
  have widthPos : 0 < width := lt_min polar.positive (lt_min curvPos sourcePos)
  have toFrame : width ≤ polar.width := min_le_left _ _
  have toCurv : width ≤ curvWidth := (min_le_right _ _).trans (min_le_left _ _)
  have toSource : width ≤ sourceWidth := (min_le_right _ _).trans (min_le_right _ _)
  apply BindingCollarPolarEstimate.collarJet_of_factor positive widthPos
    (factor polar.point polar.normal curvature core)
  · intro state radial label
    have frameMem := show state.2.1.1 ∈ Icc 0 polar.width from ⟨radial.1, radial.2.trans toFrame⟩
    have curvMem := show state.2.1.1 ∈ Icc 0 curvWidth from ⟨radial.1, radial.2.trans toCurv⟩
    have inside := frameMem.2.trans_lt polar.small
    exact factor_smooth coreSmooth state (polar.point_smooth _ frameMem _ label)
      (polar.normal_smooth _ frameMem _ label) (fun index => curvSmooth index _ curvMem _ label)
      (by nlinarith [radial.1])
  · exact factor_zero _ _ _ _
  · intro axis unit coord label small
    exact error_eq polar curvature core axis coord label (small.trans_le toFrame)
      (BindingCollarRadiusCalculus.radius_pos positive _).le (curvEq _ _ label (small.trans_le toCurv))
      (traceEq axis unit _ (smallSource _ _ label (small.trans_le toSource)) _ label)

end Cartan.Proof
