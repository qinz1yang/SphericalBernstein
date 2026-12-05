import Cartan.Lib.PhysicalCenterHausdorffEnergy

noncomputable section

open Set Function InnerProductSpace
open scoped InnerProductSpace ContDiff

namespace Cartan.IntrinsicChartGradientBounds

open EuclidVar.Analysis.GeometricMeasure.Submanifold

theorem chart_gradient_bounds {dim amb : ℕ} {carrier : Set (Vec amb)}
    {chart : Vec dim → Vec amb} {coord : Vec dim} {field : Vec amb → ℝ}
    (chartDiff : DifferentiableAt ℝ chart coord) (fieldDiff : DifferentiableAt ℝ field (chart coord))
    (reader : Vec amb →L[ℝ] Vec dim) (left : LeftInverse reader (fderiv ℝ chart coord))
    (tangent : tangentSpaceT carrier (chart coord) = (fderiv ℝ chart coord).toLinearMap.range) :
    let projected := tangentProjectionT carrier (chart coord) (gradient field (chart coord))
    let slope := gradient (field ∘ chart) coord
    ‖slope‖ ≤ ‖fderiv ℝ chart coord‖ * ‖projected‖ ∧ ‖projected‖ ≤ ‖reader‖ * ‖slope‖ := by
  let derivMap := fderiv ℝ chart coord
  let space := tangentSpaceT carrier (chart coord)
  let ambient := gradient field (chart coord)
  let projected := space.starProjection ambient
  let slope := gradient (field ∘ chart) coord
  have rangeEq : space = derivMap.toLinearMap.range := tangent
  have belongs (vector : Vec dim) : derivMap vector ∈ space := by
    rw [rangeEq]
    exact ⟨vector, rfl⟩
  have pairing (vector : Vec dim) : ⟪projected, derivMap vector⟫_ℝ = ⟪slope, vector⟫_ℝ := by
    rw [show ⟪projected, derivMap vector⟫_ℝ = ⟪ambient, derivMap vector⟫_ℝ from
      (space.inner_starProjection_left_eq_right _ _).trans
        (congrArg (inner ℝ ambient) (space.starProjection_eq_self_iff.mpr (belongs vector)))]
    simp only [ambient, slope, inner_gradient_left, fderiv_comp coord fieldDiff chartDiff,
      ContinuousLinearMap.comp_apply, derivMap]
  have first : slope = derivMap.adjoint projected := by
    apply ext_inner_right ℝ
    intro vector
    rw [ContinuousLinearMap.adjoint_inner_left, pairing]
  have second : space.starProjection (reader.adjoint slope) = projected := by
    apply space.eq_starProjection_of_mem_of_inner_eq_zero (space.starProjection_apply_mem _)
    intro vector member
    rw [rangeEq] at member
    obtain ⟨preimage, rfl⟩ := member
    change ⟪reader.adjoint slope - projected, derivMap preimage⟫_ℝ = 0
    rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, left preimage, pairing, sub_self]
  change ‖slope‖ ≤ ‖derivMap‖ * ‖projected‖ ∧ ‖projected‖ ≤ ‖reader‖ * ‖slope‖
  constructor
  · rw [first]
    simpa only [LinearIsometryEquiv.norm_map] using derivMap.adjoint.le_opNorm projected
  · calc
      ‖projected‖ = ‖space.starProjection (reader.adjoint slope)‖ := congrArg norm second.symm
      _ ≤ ‖reader.adjoint slope‖ := space.norm_starProjection_apply_le _
      _ ≤ _ := by simpa only [LinearIsometryEquiv.norm_map] using reader.adjoint.le_opNorm slope

end Cartan.IntrinsicChartGradientBounds
