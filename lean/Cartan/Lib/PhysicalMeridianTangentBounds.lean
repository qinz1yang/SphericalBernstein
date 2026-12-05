import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.PhysicalChamberOrbitChords
import Cartan.Lib.PhysicalMeridianMatrixBounds

noncomputable section

open Set Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalMeridianTangentBounds

open PhysicalChamberOrbitChords PhysicalSectionRealization PhysicalChamberJets PhysicalMeridianMatrixBounds

private theorem norm_derivative_bound {front back : Type*} [NormedAddCommGroup front] [NormedSpace ℝ front]
    [NormedAddCommGroup back] [NormedSpace ℝ back] {left : ℝ → front} {right : ℝ → back}
    {leftVel : front} {rightVel : back} {bound : ℝ} (hl : HasDerivAt left leftVel 0)
    (hr : HasDerivAt right rightVel 0) (comparison : ∀ᶠ time in 𝓝 (0 : ℝ),
      dist (left time) (left 0) ≤ bound * dist (right time) (right 0)) : ‖leftVel‖ ≤ bound * ‖rightVel‖ := by
  apply le_of_tendsto_of_tendsto hl.tendsto_slope_zero.norm (tendsto_const_nhds.mul hr.tendsto_slope_zero.norm)
  filter_upwards [comparison.filter_mono nhdsWithin_le_nhds] with time htime
  simpa only [zero_add, norm_smul, ← dist_eq_norm, mul_left_comm] using
    mul_le_mul_of_nonneg_left htime (norm_nonneg time⁻¹)

def line (pair vel : ℝ × ℝ) (time : ℝ) : ℝ × ℝ := pair + time • vel

private theorem line_deriv (pair vel : ℝ × ℝ) : HasDerivAt (line pair vel) vel 0 := by
  change HasDerivAt (fun time : ℝ => pair + time • vel) vel 0
  simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const vel).const_add pair

theorem reference_velocity (pair vel : ℝ × ℝ) : ∃ tangent : Vec 4,
    HasDerivAt (reference ∘ line pair vel) tangent 0 ∧
      ‖tangent‖ ^ 2 = vel.1 ^ 2 + Real.sin pair.1 ^ 2 * vel.2 ^ 2 := by
  let beta := pair.1
  let label := pair.2
  let radial := vel.1
  let angular := vel.2
  let dSin := Real.cos beta * radial
  let dCos := -(Real.sin beta) * radial
  let dC := -(Real.sin label) * angular
  let dS := Real.cos label * angular
  refine ⟨!₂[dSin * Real.cos label + Real.sin beta * dC, dSin * Real.sin label + Real.sin beta * dS, dCos, 0], ?_, ?_⟩
  · have hb : HasDerivAt (fun time : ℝ => beta + time * radial) radial 0 := by
      simpa using ((hasDerivAt_id 0).mul_const radial).const_add beta
    have hz : HasDerivAt (fun time : ℝ => label + time * angular) angular 0 := by
      simpa using ((hasDerivAt_id 0).mul_const angular).const_add label
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
      (f := fun time => (reference (line pair vel time)).ofLp)
    apply hasDerivAt_pi.mpr
    intro index
    fin_cases index
    · simpa [Pi.mul_def, Function.comp_def, reference, line, beta, label, radial, angular, dSin, dC] using hb.sin.mul hz.cos
    · simpa [Pi.mul_def, Function.comp_def, reference, line, beta, label, radial, angular, dSin, dS] using hb.sin.mul hz.sin
    · simpa [Function.comp_def, reference, line, beta, radial, dCos] using hb.cos
    · exact hasDerivAt_const _ _
  · rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, dSin, dCos, dC, dS, radial, angular, beta, label]
    linear_combination (Real.cos pair.1 ^ 2 * vel.1 ^ 2 + Real.sin pair.1 ^ 2 * vel.2 ^ 2) *
      Real.sin_sq_add_cos_sq pair.2 + vel.1 ^ 2 * Real.sin_sq_add_cos_sq pair.1

private theorem metric_energy {points : Field (Vec 4)} {pair : ℝ × ℝ} {dim : ℕ}
    (smooth : DifferentiableAt ℝ (Function.uncurry points) pair) (vel : ℝ × ℝ) :
    energy (physicalGeometry dim points pair.1 pair.2).metric vel.1 vel.2 =
      ‖fderiv ℝ (Function.uncurry points) pair vel‖ ^ 2 := by
  let deriv := fderiv ℝ (Function.uncurry points) pair
  have combine : deriv vel = vel.1 • deriv (axis 0) + vel.2 • deriv (axis 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp [axis]
  change _ = ‖deriv vel‖ ^ 2
  rw [combine, ← real_inner_self_eq_norm_sq]
  simp only [energy, physicalGeometry, Matrix.of_apply, axis_eq_fderiv smooth, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  change _ = _
  dsimp only [deriv]
  rw [real_inner_comm (fderiv ℝ (Function.uncurry points) pair (axis 1)) (fderiv ℝ (Function.uncurry points) pair (axis 0))]
  ring

open PhysicalChamberForms

theorem tangent_controls {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {lower upper : ℝ} (lo : 0 < lower) (hi : 0 < upper) (bounds : SectionBounds center lower upper)
    {pair : ℝ × ℝ} (member : pair ∈ chamber) :
    Controls (geometry dim center pair.1 pair.2).metric (Real.sin pair.1) (lower ^ 2) (upper ^ 2) := by
  intro radial angular
  let vel := (radial, angular)
  let phys := Function.uncurry (physicalPoint center)
  have smooth := (section_contDiffAt tube member).differentiableAt (by norm_num)
  have hp : HasDerivAt (phys ∘ line pair vel) (fderiv ℝ phys pair vel) 0 := by
    have eqn : line pair vel 0 = pair := by simp [line]
    have deriv : DifferentiableAt ℝ phys (line pair vel 0) := by rw [eqn]; exact smooth
    simpa [eqn] using deriv.hasFDerivAt.comp_hasDerivAt 0 (line_deriv pair vel)
  obtain ⟨srcVel, hs, srcSq⟩ := reference_velocity pair vel
  have inBox : chamber ⊆ box := by
    intro arg harg
    exact ⟨⟨harg.1.1.le, harg.1.2.le⟩, ⟨by linarith [harg.2.1, Real.pi_pos], harg.2.2.le⟩⟩
  have lineMem : ∀ᶠ time in 𝓝 (0 : ℝ), line pair vel time ∈ chamber := by
    apply (line_deriv pair vel).continuousAt
    apply (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
    simpa [line, chamber] using member
  have eventual : ∀ᶠ time in 𝓝 (0 : ℝ), Compared lower upper
      (dist ((reference ∘ line pair vel) time) ((reference ∘ line pair vel) 0))
      (dist ((phys ∘ line pair vel) time) ((phys ∘ line pair vel) 0)) := by
    filter_upwards [lineMem] with time ht
    simpa only [phys, Function.uncurry_apply_pair, Function.comp_apply, line, zero_smul, add_zero, Function.uncurry] using bounds.meridian _ (inBox ht) pair (inBox member)
  have lowerVel := norm_derivative_bound hs hp (eventual.mono fun time h => (le_inv_mul_iff₀ lo).mpr h.1)
  have upperVel := norm_derivative_bound hp hs (eventual.mono fun time h => h.2)
  have lowerSq := (sq_le_sq₀ (mul_nonneg lo.le (norm_nonneg _)) (norm_nonneg _)).mpr ((le_inv_mul_iff₀ lo).mp lowerVel)
  have upperSq := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hi.le (norm_nonneg _))).mpr upperVel
  rw [mul_pow, srcSq] at lowerSq upperSq
  exact ⟨lowerSq.trans_eq (metric_energy (dim := dim) smooth vel).symm,
    (metric_energy (dim := dim) smooth vel).trans_le upperSq⟩

end Cartan.PhysicalMeridianTangentBounds
