import Cartan.Lib.PhysicalJetDivergenceEquation
import Cartan.Lib.EllipticInteriorRegularity

noncomputable section

open InnerProductSpace
open scoped InnerProductSpace

namespace Cartan.SchauderJetTraceEquation

open DivergenceJets

variable {dim : ℕ}

def remainder (flux : Jet dim → Space dim) (source : Jet dim → ℝ) (jet : Jet dim) : ℝ :=
  source jet - ∑ index : Fin dim, (fderiv ℝ flux jet (axis index, jet.2.2 index, 0)) index

private theorem axis_expansion (vector : Space dim) : ∑ index, vector index • axis index = vector := by
  simpa [axis] using (EuclideanSpace.basisFun (Fin dim) ℝ).sum_repr vector

private theorem slope_coordinate {graph : Space dim → ℝ} {point : Space dim}
    (regular : ContDiffAt ℝ 2 graph point) (row col : Fin dim) :
    gradient (directionalSlope graph (axis row)) point col =
      iteratedFDeriv ℝ 2 graph point ![axis row, axis col] := by
  have derivReg := (regular.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have eval := (ContinuousLinearMap.apply ℝ ℝ (axis row)).hasFDerivAt.comp point derivReg.hasFDerivAt
  have coord (vector : Space dim) : ⟪vector, axis col⟫_ℝ = vector col := by
    simp only [axis, EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_one]
  rw [← coord, inner_gradient_left, iteratedFDeriv_two_apply]
  change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (axis row)) ∘ fderiv ℝ graph) point (axis col) = _
  rw [eval.fderiv]
  exact (regular.isSymmSndFDerivAt (by simp)).eq (axis col) (axis row)

theorem contraction_eq_remainder {flux : Jet dim → Space dim} {source : Jet dim → ℝ}
    {graph : Space dim → ℝ} {point : Space dim} (regular : ContDiffAt ℝ 2 graph point)
    (fluxReg : DifferentiableAt ℝ flux (firstJet graph point))
    (equation : divergence flux graph point = source (firstJet graph point)) :
    ∑ row : Fin dim, ∑ col : Fin dim,
      ⟪axis row, slopeDerivative flux (firstJet graph point) (axis col)⟫_ℝ *
        iteratedFDeriv ℝ 2 graph point ![axis row, axis col] = remainder flux source (firstJet graph point) := by
  have jetReg := (contDiffAt_firstJet (order := 1) regular).differentiableAt (by decide)
  rw [divergence_eq_fieldDivergence (fluxReg.comp point jetReg), DivergenceJets.fieldDivergence] at equation
  have baseCoord (row : Fin dim) : directionalSlope graph (axis row) point = gradient graph point row := by
    rw [directionalSlope, ← inner_gradient_left]
    simp only [axis, EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_one]
  have column (row : Fin dim) :
      (slopeDerivative flux (firstJet graph point) (gradient (directionalSlope graph (axis row)) point)) row =
        ∑ col : Fin dim, ⟪axis row, slopeDerivative flux (firstJet graph point) (axis col)⟫_ℝ *
          iteratedFDeriv ℝ 2 graph point ![axis row, axis col] := by
    let vec := gradient (directionalSlope graph (axis row)) point
    change (slopeDerivative flux (firstJet graph point) vec) row = _
    conv_lhs => rw [← axis_expansion vec, map_sum]
    simp only [map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply, WithLp.ofLp_smul]
    apply Finset.sum_congr rfl
    intro col _
    simp [vec, slope_coordinate regular, axis, EuclideanSpace.inner_single_left, mul_comm]
  simp only [fderiv_flux_firstJet regular fluxReg, PiLp.add_apply, column, Finset.sum_add_distrib] at equation
  unfold remainder
  rw [eq_sub_iff_add_eq, add_comm]
  simpa only [horizontalFlux, baseCoord, firstJet] using equation

end Cartan.SchauderJetTraceEquation
