import Cartan.Lib.SignedFocalAreaModel

noncomputable section

open Set Function
open scoped ContDiff InnerProductSpace

namespace Cartan.SignedFocalAreaIdentities

open AxialFocalWeightedEuler Folded SignedFocalAreaModel SignedFocalAreaRadial
open FoldedSignedAxialSlice FoldedPhysicalParallelCoordinates FoldedSignedParallelCoordinates
open FoldedBindingMeridianGram FoldedBindingWallFactors

private theorem axis_log {radius : ℝ} (inside : 0 < radius) :
    timeAxis (Real.log radius) = compactRadius radius := by rw [← compactRadius_exp, Real.exp_log inside]

private theorem gaps_at (data : MovingData) (rows : BandRows) {point : Plane} (inside : 0 < point.1) (height : ℝ) :
    (∏ index : Fin 3, sliceGap (parallelSlice (sectionSlice (roundSection data rows))
      (Real.log point.1) (wall - point.2) height) index) = point.2 * gapProduct data rows (input point height) := by
  rw [gap_factorization, show FoldedBindingContactGerms.wall - (wall - point.2) = point.2 by change wall-(wall-point.2)=point.2; ring]
  unfold gapFactor gapProduct input
  rw [axis_log inside]

private theorem radial_chain (curve : ℝ → Vec 3) (time : ℝ)
    (smooth : DifferentiableAt ℝ curve (compactRadius (Real.exp time))) :
    deriv (fun value => curve (compactRadius (Real.exp value))) time =
      (deriv compactRadius (Real.exp time) * Real.exp time) • deriv curve (compactRadius (Real.exp time)) :=
  (smooth.hasDerivAt.scomp time (((compactRadius_smooth.differentiable (by simp) _).hasDerivAt).comp time
    (Real.hasDerivAt_exp time))).deriv

private theorem rescale (param : ℝ) {radius : ℝ} (inside : 0 < radius) (compactSlope radialSlope : ℝ)
    (axis ray : Vec 3) :
    (speed param radius / radius) • ((compactSlope * radius) • axis + (radius * radialSlope) • ray) =
      speed param radius • (compactSlope • axis + radialSlope • ray) := by
  simp only [smul_add, smul_smul]
  rw [show speed param radius / radius * (compactSlope * radius) = speed param radius * compactSlope by field_simp,
    show speed param radius / radius * (radius * radialSlope) = speed param radius * radialSlope by field_simp]

private theorem gram_at {old points : Field (Vec 3)} {param : ℝ} (positive : 0 < param)
    {point : Plane} (inside : 0 < point.1) {height : ℝ} (regular : ContDiffAt ℝ ∞ (chart points) (input point height))
    (same : ∀ value, parallelSlice old value = parallelSlice points (compactRadius (Real.exp value))) (velocity : Plane) :
    gramRoot old param
      ((Real.log point.1, wall - point.2), height, point.1 * velocity.1, -velocity.2) =
      gram points param point height velocity := by
  let time := Real.log point.1
  let label := wall - point.2
  let pos := input point height
  have ev : Real.exp time = point.1 := Real.exp_log inside
  have here : parallelSlice old time = parallelSlice points pos.1 := by rw [same, ev]; rfl
  let curve := fun axis => parallelSlice points axis label height
  have surface : DifferentiableAt ℝ (fun arg : Parameter => parallelSlice points arg.1 arg.2.1 arg.2.2) pos :=
    regular.snd.differentiableAt (by simp)
  have curveReg : DifferentiableAt ℝ curve pos.1 :=
    surface.comp (f := fun axis : ℝ => (axis, label, height)) pos.1 (by fun_prop)
  have axisRate : deriv (fun value => parallelSlice old value label height) time =
      (deriv compactRadius point.1 * point.1) • axisTangent points pos := by
    rw [show (fun value => parallelSlice old value label height) = (fun value => curve (compactRadius (Real.exp value))) from
      funext fun value => congrFun (congrFun (same value) label) height]
    have chain := radial_chain curve time (by rw [ev]; exact curveReg)
    rw [ev] at chain
    exact chain
  let radial := speed param point.1 • (deriv compactRadius point.1 • axisTangent points pos + velocity.1 • heightTangent points pos)
  let angular := -labelTangent points pos + velocity.2 • heightTangent points pos
  have first : timeRate param time • (deriv (fun value => parallelSlice old value label height) time +
      (point.1 * velocity.1) • deriv (parallelSlice old time label) height) = radial := by
    rw [rate_at_log positive inside, axisRate, here]
    exact rescale _ inside _ _ _ _
  have second : deriv (fun angle => parallelSlice old time angle height) label +
      (-velocity.2) • deriv (parallelSlice old time label) height = -angular := by
    rw [here]
    change labelTangent points pos + (-velocity.2) • heightTangent points pos = -(-labelTangent points pos + velocity.2 • heightTangent points pos)
    simp [neg_smul, add_comm]
  let oldRadial := timeColumn old param ((time,label),height,point.1*velocity.1,-velocity.2)
  let oldAngular := FoldedContactDensitySmoothEval.angularColumn old (time,label) height (-velocity.2)
  change oldRadial = radial at first
  change oldAngular = -angular at second
  change √((1+‖oldRadial‖^2)*‖oldAngular‖^2 - ⟪oldRadial,oldAngular⟫_ℝ^2) =
    √((1+‖radial‖^2)*‖angular‖^2 - ⟪radial,angular⟫_ℝ^2)
  simp only [first, second, norm_neg, inner_neg_right, neg_sq]

theorem factors {data : MovingData} {rows : BandRows} {dim : ℕ} (large : 1 < dim)
    {domain : Set Plane} (valid : ∀ point ∈ domain, point.2 < wall ∧ ∀ height : ℝ, |height| ≤ width → Good data rows (input point height)) :
    let param := SharpContinuation.parameter dim
    Factors (sectionSlice (roundSection data rows)) param (dim - 1) domain (density data rows param (dim - 1))
      (mass data rows param (dim - 1)) := by
  intro param point member inside above
  let order := dim - 1
  let time := Real.log point.1
  let label := wall - point.2
  let old := sectionSlice (roundSection data rows)
  let points := signedAngular data rows
  have positive : 0 < param := parameter_pos large
  have timeFactor : timeWeight param time / timeRate param time = point.1 * point.1 ^ order * radialMass param order point.1 :=
    weight_at_log large inside
  obtain ⟨angleBound, good⟩ := valid point member
  constructor
  · have labelBound : 0 < label ∧ label < Real.pi/6 := ⟨sub_pos.mpr angleBound, sub_lt_self _ above⟩
    have cosine : Real.cos (3 * label) ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [labelBound.1, Real.pi_pos], by linarith [labelBound.2]⟩).ne'
    have same : old time = points (compactRadius point.1) := by
      rw [← axis_log inside]
      change _ = FoldedCenterPreparation.sliceAtSquare _ (timeAxis time ^ 2)
      rw [timeAxis_sq]
      exact FoldedSquareInverse.slice_eq_at_logSquare _ _
    have lengthEq : ‖deriv (old time) label‖ = ‖labelTangent points (input point 0)‖ := by
      simp only [labelTangent, input, parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, same]
      rfl
    have gapCenter : (∏ index : Fin 3, sliceGap (old time label) index) = point.2 * gapProduct data rows (input point 0) := by
      simpa only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using gaps_at data rows inside 0
    change timeWeight param time / timeRate param time * Real.cos (3*label) *
      (‖deriv (old time) label‖ * (∏ index : Fin 3, sliceGap (old time label) index) / Real.cos (3*label)) =
      (point.1 * (point.1 ^ order * point.2)) * (radialMass param order point.1 * gapProduct data rows (input point 0) * ‖labelTangent points (input point 0)‖)
    rw [timeFactor, lengthEq, gapCenter]
    field_simp [cosine]
  · intro height heightBound velocity
    change timeWeight param time / timeRate param time *
      gramRoot old param ((time,label),height,point.1*velocity.1,-velocity.2) *
      (∏ index : Fin 3, sliceGap (parallelSlice old time label height) index) =
      (point.1 * (point.1 ^ order * point.2)) * (radialMass param order point.1 * gapProduct data rows (input point height) *
        gram points param point height velocity)
    have same (value : ℝ) : parallelSlice old value = parallelSlice points (compactRadius (Real.exp value)) := by
      rw [compactRadius_exp]; exact parallel_log data rows value
    rw [timeFactor, gram_at positive inside (good height heightBound.le).smooth same, gaps_at data rows inside height]
    ring

end Cartan.SignedFocalAreaIdentities
