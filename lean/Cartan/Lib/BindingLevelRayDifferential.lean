import Cartan.Lib.FoldedSharpLevelCoordinates
import Cartan.Lib.FoldedBindingMatrix
import Cartan.Lib.AngularRegularLevelCurves
import Cartan.Lib.AngularContactMetric

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.BindingLevelRayDifferential

open AngularCylinder FoldedSharpLevelCoordinates FoldedBindingMatrix Folded

set_option backward.isDefEq.respectTransparency false

def meridianEmbedding (rotation : Rotation) : Vec 3 →ₗᵢ[ℝ] Vec 6 where
  toFun vec := Round.appendReal (plane rotation (vec 0,vec 1)) (vec 2)
  map_add' left right := by
    have eqn : ((left+right) 0,(left+right) 1) = (left 0,left 1) + (right 0,right 1) := rfl
    rw [eqn,map_add]
    ext index
    refine Fin.lastCases ?_ (fun idx => ?_) index
    · rfl
    · simp [Round.appendReal]
  map_smul' scale vec := by
    have eqn : ((scale • vec) 0,(scale • vec) 1) = scale • (vec 0,vec 1) := rfl
    rw [eqn,map_smul]
    ext index
    refine Fin.lastCases ?_ (fun idx => ?_) index
    · rfl
    · simp [Round.appendReal]
  norm_map' vec := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have total (mat : Vec 5) (value : ℝ) : ‖Round.appendReal mat value‖ ^ 2 = ‖mat‖ ^ 2 + value ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, Round.appendReal, Fin.sum_univ_castSucc,
        Fin.snoc_last, Fin.snoc_castSucc]
    change ‖Round.appendReal (plane rotation (vec 0,vec 1)) (vec 2)‖ ^ 2 = ‖vec‖ ^ 2
    rw [total]
    change ‖action rotation (diagonal (vec 0) (vec 1))‖ ^ 2 + _ = _
    rw [(action rotation).norm_map]
    simp [EuclideanSpace.real_norm_sq_eq, FoldedBindingMatrix.diagonal, Fin.sum_univ_succ, add_assoc]

def vertical : Vec 6 := EuclideanSpace.single (Fin.last 5) 1

theorem embed_vertical (rotation : Rotation) : meridianEmbedding rotation !₂[0,0,1] = vertical := by
  change Round.appendReal (plane rotation (0,0)) 1 = _
  rw [show ((0,0) : ℝ × ℝ) = 0 from rfl, map_zero]
  ext index
  fin_cases index <;> rfl

theorem orbit_eq (sectionMap : Field (Vec 4)) (rotation : Rotation) (logq label amp : ℝ) :
    orbitRay sectionMap rotation logq label amp = meridianEmbedding rotation (parallelSlice (sectionSlice sectionMap) logq label amp) := rfl

theorem amp_deriv (sectionMap : Field (Vec 4)) (rotation : Rotation) (logq label amp : ℝ) :
    HasDerivAt (orbitRay sectionMap rotation logq label) (orbitRay sectionMap rotation logq label (amp+Real.pi/2)) amp := by
  let center := sectionSlice sectionMap logq label
  let normal := sliceNormal (sectionSlice sectionMap) logq label
  have ray := ((Real.hasDerivAt_cos amp).smul_const center).add ((Real.hasDerivAt_sin amp).smul_const normal)
  change HasDerivAt (fun value => meridianEmbedding rotation (Real.cos value • center + Real.sin value • normal))
    (meridianEmbedding rotation (Real.cos (amp+Real.pi/2) • center + Real.sin (amp+Real.pi/2) • normal)) amp
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  exact (meridianEmbedding rotation).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt amp ray

theorem at_ray {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    (pres : Presentation param sectionMap height graph) (logq : ℝ) {label amp : ℝ} (inside : label ∈ SharpContinuation.labels)
    (band : |amp| < 1/2^22) (rotation : Rotation) {time : ℝ} (timeEq : |time| = stripTime param (Real.exp logq))
    (unit : ‖orbitRay sectionMap rotation logq label (amp+Real.pi/2)‖ = 1) :
    let point : Point 6 := (time,orbitRay sectionMap rotation logq label amp)
    (grad graph.distance point).2 = orbitRay sectionMap rotation logq label (amp+Real.pi/2) ∧
      length (grad graph.defining point) ≠ 0 := by
  let ray := orbitRay sectionMap rotation logq label
  let turn := ray (amp+Real.pi/2)
  let point : Point 6 := (time,ray amp)
  let path := fun amplitude : ℝ => (time, ray amplitude)
  have nearby : ∀ᶠ amplitude in 𝓝 amp, |amplitude| < 1/2^22 := continuous_abs.continuousAt.eventually_lt continuousAt_const band
  have sample := pres.on_ray logq label inside amp band rotation time timeEq
  have pathDer : HasDerivAt path (0,turn) amp := (hasDerivAt_const amp time).prodMk (amp_deriv ..)
  have rayDer := amp_deriv sectionMap rotation logq label amp
  have normEq : (fun amplitude => ‖ray amplitude‖ ^ 2) =ᶠ[𝓝 amp] fun _ => (1 : ℝ) := by
    filter_upwards [nearby] with val ok
    simp only [(pres.on_ray logq label inside val ok rotation time timeEq).2.1, one_pow, ray]
  have orth : ⟪ray amp, turn⟫_ℝ = 0 := by
    have eqn := rayDer.norm_sq.unique ((hasDerivAt_const amp (1 : ℝ)).congr_of_eventuallyEq normEq)
    change 2 * ⟪ray amp, turn⟫_ℝ = 0 at eqn
    linarith
  have test (field : Point 6 → ℝ) (regular : DifferentiableAt ℝ field point)
      (one : HasDerivAt (field ∘ path) 1 amp) : ⟪(grad field point).2,turn⟫_ℝ = 1 := by
    have eqn := (regular.hasFDerivAt.comp_hasDerivAt amp pathDer).unique one
    have pair := pairing_grad_apply regular ((0,turn) : Point 6) orth
    simpa only [pairing, mul_zero, zero_add] using pair.trans eqn
  have distEq : graph.distance ∘ path =ᶠ[𝓝 amp] id := by
    filter_upwards [nearby] with val ok
    exact (pres.on_ray logq label inside val ok rotation time timeEq).2.2.1
  have defEq : graph.defining ∘ path =ᶠ[𝓝 amp] fun amplitude => amplitude - height logq label := by
    filter_upwards [nearby] with val ok
    exact (pres.on_ray logq label inside val ok rotation time timeEq).2.2.2
  have atTube := graph.tube_open.mem_nhds sample.1
  have dn := test _ ((graph.smooth_distance.contDiffAt atTube).differentiableAt (by simp))
    ((hasDerivAt_id amp).congr_of_eventuallyEq distEq)
  have fnorm := test _ ((graph.smooth_defining.contDiffAt atTube).differentiableAt (by simp))
    (((hasDerivAt_id amp).sub_const (height logq label)).congr_of_eventuallyEq defEq)
  constructor
  · have angular := graph.angular_unit point sample.1 sample.2.1
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have sq := norm_sub_sq_real (grad graph.distance point).2 turn
    rw [angular, dn, show ‖turn‖ = 1 from unit] at sq
    nlinarith
  · intro zero
    have eqn := Contact.snd_le_len (grad graph.defining point)
    rw [zero] at eqn
    rw [norm_le_zero_iff.mp eqn, inner_zero_left] at fnorm
    norm_num at fnorm

end Cartan.BindingLevelRayDifferential
