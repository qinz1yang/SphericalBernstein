import Cartan.Spec.angular_level_local_maximum_test
import Cartan.Lib.AngularRegularLevelCurves
import Cartan.Lib.AngularCylinderCurveHessian

noncomputable section

open Filter Cartan.AngularCylinder
open scoped ContDiff Topology

namespace Cartan.Proof

theorem angular_level_local_maximum_test : Cartan.Spec.angular_level_local_maximum_test := by
  intro size _ graph field drift point member positive smooth maximum
  have nonzero := regularLevel_length_ne_zero positive
  have unit : ‖point.2‖ = 1 := member.2.1
  have levelSmooth : ContDiffAt ℝ 2 graph.defining point :=
    (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds member.1)).of_le (by simp)
  let normal := unitNormal graph.defining point
  let project := levelProjection graph.defining point
  let magnitude := length (grad graph.defining point)
  let gradientVec := grad field point
  have tests (vec : Point size) : ∃ curve : ℝ → Point size, curve 0 = point ∧
      ContDiffAt ℝ 2 curve 0 ∧ HasDerivAt curve (project vec) 0 ∧
      (∀ᶠ time in 𝓝 0, curve time ∈ graph.carrier) ∧ IsLocalMax (field ∘ curve) 0 := by
    have tan := regularLevel_projection_tangent unit nonzero vec
    obtain ⟨curve, base, regular, slope, onLevel⟩ := regularCylinderLevelCurve member nonzero tan.1 tan.2
    have tends : Tendsto curve (𝓝 0) (𝓝[graph.carrier] point) :=
      tendsto_nhdsWithin_iff.mpr ⟨base ▸ regular.continuousAt, onLevel⟩
    refine ⟨curve, base, regular, slope, onLevel, ?_⟩
    exact (show IsMaxFilter field (𝓝[graph.carrier] point) (curve 0) from base.symm ▸ maximum).comp_of_tendsto tends
  have projectedZero : project gradientVec = 0 := by
    obtain ⟨curve, base, _, slope, _, extremum⟩ := tests gradientVec
    have df := (smooth.differentiableAt (by norm_num)).hasFDerivAt
    have first := extremum.hasDerivAt_eq_zero (df.comp_hasDerivAt_of_eq 0 slope base.symm)
    have tan := regularLevel_projection_tangent unit nonzero gradientVec
    have orthField : pairing gradientVec (project gradientVec) = 0 :=
      (pairing_grad_apply df.differentiableAt _ tan.1).trans first
    have radial : inner ℝ point.2 point.2 = 1 := by simp [unit]
    have angular : inner ℝ point.2 gradientVec.2 = 0 := (real_inner_comm _ _).trans (grad_radial_inner radial)
    have fixed : tangent point gradientVec = gradientVec := by simp [tangent, angular]
    apply regularLevel_pairing_self_eq_zero
    change pairing (tangent point gradientVec - pairing (tangent point gradientVec) normal • normal) (project gradientVec) = 0
    rw [fixed, regularLevel_pairing_sub_left, regularLevel_pairing_smul_left,
      regularLevel_pairing_comm normal, orthField, tan.2, mul_zero, sub_zero]
  refine ⟨projectedZero, ?_⟩
  let factor := pairing gradientVec normal / magnitude
  have radial : inner ℝ point.2 point.2 = 1 := by simp [unit]
  have angular : inner ℝ point.2 gradientVec.2 = 0 := (real_inner_comm _ _).trans (grad_radial_inner radial)
  have fixed : tangent point gradientVec = gradientVec := by simp [tangent, angular]
  have aligned : gradientVec = pairing gradientVec normal • normal := by
    simpa only [project, levelProjection, fixed, sub_eq_zero] using projectedZero
  have multiple : gradientVec = factor • grad graph.defining point := by
    calc gradientVec = pairing gradientVec normal • normal := aligned
         _ = _ := by rw [show normal = magnitude⁻¹ • grad graph.defining point from rfl, smul_smul]; rfl
  have bound (vec : Point size) : hessian field point (project vec) (project vec) ≤
      factor * hessian graph.defining point (project vec) (project vec) := by
    obtain ⟨curve, base, regular, slope, onLevel, extremum⟩ := tests vec
    have sphere := onLevel.mono fun _ member => member.2.1
    have second := secondDerivative_alongCylinderCurve smooth regular base slope sphere
    have secondLevel := secondDerivative_alongCylinderCurve levelSmooth regular base slope sphere
    have constant : graph.defining ∘ curve =ᶠ[𝓝 0] fun _ => (0 : ℝ) := onLevel.mono fun _ member => member.2.2
    have flat := constant.deriv.deriv_eq
    simp only [deriv_const', deriv_zero] at flat
    have continuous : ContinuousAt (field ∘ curve) 0 := (base.symm ▸ smooth.continuousAt).comp regular.continuousAt
    have nonpos := Cartan.localMax_secondDerivative_nonpos extremum continuous
    rw [second] at nonpos
    change _ + pairing gradientVec _ ≤ 0 at nonpos
    rw [multiple, regularLevel_pairing_smul_left] at nonpos
    rw [flat] at secondLevel
    linarith [congrArg (fun value : ℝ => factor * value) secondLevel]
  let trace := fun function : Point size → ℝ => hessian function point (project (1, 0)) (project (1, 0)) +
    ∑ index : Fin size, hessian function point (project (0, EuclideanSpace.single index 1))
      (project (0, EuclideanSpace.single index 1))
  have traceBound : trace field ≤ factor * trace graph.defining := by
    dsimp only [trace]
    rw [mul_add, Finset.mul_sum]
    exact add_le_add (bound _) (Finset.sum_le_sum fun index _ => bound _)
  change trace field + (0 - trace graph.defining / magnitude - drift point.1 * normal.1) *
    pairing gradientVec normal + drift point.1 * gradientVec.1 ≤ 0
  have timeComponent : gradientVec.1 = pairing gradientVec normal * normal.1 := congrArg Prod.fst aligned
  rw [timeComponent]
  dsimp only [factor] at traceBound
  linarith [show trace graph.defining / magnitude * pairing gradientVec normal =
    pairing gradientVec normal / magnitude * trace graph.defining by ring]

end Cartan.Proof
