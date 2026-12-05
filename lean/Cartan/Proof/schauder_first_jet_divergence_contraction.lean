import Cartan.Spec.schauder_first_jet_divergence_contraction
import Cartan.Lib.ClassicalDivergenceMoser

namespace Cartan.Proof

open DivergenceJets PhysicalSchauderLinearJets

theorem schauder_first_jet_divergence_contraction :
    Cartan.Spec.schauder_first_jet_divergence_contraction := by
  intro dim flux source graph point regular fluxRegular equation
  let jet := firstJet graph point
  have hessian (row column : Fin dim) :
      gradient (directionalSlope graph (axis row)) point column =
        iteratedFDeriv ℝ 2 graph point ![axis row, axis column] := by
    rw [gradient_coordinate, iteratedFDeriv_two_apply]
    have derivative := (ContinuousLinearMap.apply ℝ ℝ (axis row)).hasFDerivAt.comp point
      ((regular.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (axis row)) ∘ fderiv ℝ graph) point
      (axis column) = fderiv ℝ (fderiv ℝ graph) point (axis row) (axis column)
    rw [derivative.fderiv]
    exact (regular.isSymmSndFDerivAt (by simp)).eq (axis column) (axis row)
  have principal (row : Fin dim) :
      slopeDerivative flux jet (gradient (directionalSlope graph (axis row)) point) row =
        ∑ column, inner ℝ (axis row) (slopeDerivative flux jet (axis column)) *
          iteratedFDeriv ℝ 2 graph point ![axis row, axis column] := by
    calc
      _ = ∑ column, gradient (directionalSlope graph (axis row)) point column *
          slopeDerivative flux jet (axis column) row :=
        eval_eq_sum_axis ((EuclideanSpace.proj row (𝕜 := ℝ)).comp (slopeDerivative flux jet)) _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro column _
        rw [hessian]
        simp [axis, EuclideanSpace.inner_single_left, mul_comm]
  have horizontal (row : Fin dim) : horizontalFlux flux graph (axis row) point row =
      fderiv ℝ (fun arg => flux arg row) jet (axis row, jet.2.2 row, 0) := by
    have derivative := (EuclideanSpace.proj row (𝕜 := ℝ)).hasFDerivAt.comp jet fluxRegular.hasFDerivAt
    change fderiv ℝ flux jet (axis row, fderiv ℝ graph point (axis row), 0) row =
      fderiv ℝ ((EuclideanSpace.proj row (𝕜 := ℝ)) ∘ flux) jet
        (axis row, gradient graph point row, 0)
    rw [derivative.fderiv, gradient_coordinate]
    simp only [ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, jet]
  have jetRegular : ContDiffAt ℝ 1 (firstJet graph) point :=
    contDiffAt_firstJet (order := 1) regular
  rw [divergence_eq_fieldDivergence (fluxRegular.comp point (jetRegular.differentiableAt one_ne_zero)),
    fieldDivergence] at equation
  unfold contraction forcing
  apply eq_sub_iff_add_eq.mpr
  rw [← equation, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro row _
  rw [fderiv_flux_firstJet regular fluxRegular]
  change (∑ column, inner ℝ (axis row) (slopeDerivative flux jet (axis column)) *
      iteratedFDeriv ℝ 2 graph point ![axis row, axis column]) +
      fderiv ℝ (fun arg => flux arg row) jet (axis row, jet.2.2 row, 0) =
    horizontalFlux flux graph (axis row) point row +
      slopeDerivative flux jet (gradient (directionalSlope graph (axis row)) point) row
  rw [horizontal, principal, add_comm]

end Cartan.Proof
