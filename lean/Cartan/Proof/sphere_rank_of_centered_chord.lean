import Cartan.Spec.sphere_rank_of_centered_chord
import Cartan.Lib.RoundSphereFlow

open Set Filter Topology Manifold
open scoped ContDiff Manifold

namespace Cartan.Proof

private theorem centered_chord_derivative_bound
    {domain front back : Type*} [NormedAddCommGroup domain] [NormedSpace ℝ domain]
    [NormedAddCommGroup front] [NormedSpace ℝ front] [NormedAddCommGroup back] [NormedSpace ℝ back]
    {left : domain → front} {right : domain → back} {base : domain} {bound : ℝ}
    {leftD : domain →L[ℝ] front} {rightD : domain →L[ℝ] back}
    (leftDiff : HasFDerivAt left leftD base) (rightDiff : HasFDerivAt right rightD base)
    (nearby : ∀ᶠ arg in 𝓝 base, dist (left arg) (left base) ≤ bound * dist (right arg) (right base))
    (direction : domain) : ‖leftD direction‖ ≤ bound * ‖rightD direction‖ := by
  have leftLine : HasDerivAt (fun time : ℝ => left (base + time • direction)) (leftD direction) 0 :=
    leftDiff.hasLineDerivAt direction
  have rightLine : HasDerivAt (fun time : ℝ => right (base + time • direction)) (rightD direction) 0 :=
    rightDiff.hasLineDerivAt direction
  have lineCont : Continuous (fun time : ℝ => base + time • direction) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have along : Tendsto (fun time : ℝ => base + time • direction) (𝓝[≠] 0) (𝓝 base) := by
    simpa using (lineCont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
  apply le_of_tendsto_of_tendsto leftLine.tendsto_slope.norm (tendsto_const_nhds.mul rightLine.tendsto_slope.norm)
  filter_upwards [along.eventually nearby] with time estimate
  simp only [slope_def_module, sub_zero, zero_smul, add_zero, norm_smul, ← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left estimate (norm_nonneg (time⁻¹))).trans_eq (mul_left_comm ..)

set_option backward.isDefEq.respectTransparency false in
theorem sphere_rank_of_centered_chord : Cartan.Spec.sphere_rank_of_centered_chord := by
  intro sourceDim targetDim mapping point chord smooth
  let chart := chartAt (Vec sourceDim) point
  let base := chart point
  have sourceMem : point ∈ chart.source := mem_chart_source _ _
  have baseMem : base ∈ chart.target := chart.map_source sourceMem
  have atPoint : chart.symm base = point := chart.left_inv sourceMem
  rw [← atPoint] at chord smooth ⊢
  obtain ⟨bound, _, radius, radiusPos, compare⟩ := chord
  have chartDiff := (mdifferentiable_chart (I := 𝓡 sourceDim) point).symm
  have backDiff := chartDiff.mdifferentiableAt baseMem
  have sourceDiff := (contMDiff_coe_sphere (n := sourceDim) (E := Vec (sourceDim + 1))
    (m := 1) (chart.symm base)).mdifferentiableAt one_ne_zero
  have targetDiff := (contMDiff_coe_sphere (n := targetDim) (E := Vec (targetDim + 1))
    (m := 1) (mapping (chart.symm base))).mdifferentiableAt one_ne_zero
  have mapDiff := smooth.mdifferentiableAt (by simp [Round.smoothOrder])
  have leftDiff := (sourceDiff.hasMFDerivAt.comp base backDiff.hasMFDerivAt).hasFDerivAt
  have rightDiff := ((targetDiff.hasMFDerivAt.comp _ mapDiff.hasMFDerivAt).comp base
    backDiff.hasMFDerivAt).hasFDerivAt
  have nearby : ∀ᶠ arg in 𝓝 base, dist (chart.symm arg) (chart.symm base) ≤
      bound * dist (mapping (chart.symm arg)) (mapping (chart.symm base)) := by
    filter_upwards [backDiff.continuousAt (Metric.ball_mem_nhds _ radiusPos)] with arg inside
    exact compare _ (mem_univ _) inside
  intro first second equal
  obtain ⟨direction, image⟩ := chartDiff.mfderiv_surjective baseMem (first - second)
  have kernel : mfderiv (𝓡 sourceDim) (𝓡 targetDim) mapping (chart.symm base) (first - second) = 0 := by
    rw [map_sub, equal, sub_self]
  have estimate := centered_chord_derivative_bound leftDiff rightDiff nearby direction
  let inverseD := mfderiv (𝓡 sourceDim) (𝓡 sourceDim) chart.symm base
  let sourceIncl := mfderiv (𝓡 sourceDim) 𝓘(ℝ, Vec (sourceDim + 1)) Subtype.val (chart.symm base)
  let targetIncl := mfderiv (𝓡 targetDim) 𝓘(ℝ, Vec (targetDim + 1)) Subtype.val (mapping (chart.symm base))
  let sourceFlat := NormedSpace.fromTangentSpace (𝕜 := ℝ) (chart.symm base).val
  let targetFlat := NormedSpace.fromTangentSpace (𝕜 := ℝ) (mapping (chart.symm base)).val
  change ‖sourceFlat (sourceIncl (inverseD direction))‖ ≤ bound *
    ‖targetFlat (targetIncl (mfderiv (𝓡 sourceDim) (𝓡 targetDim) mapping (chart.symm base)
      (inverseD direction)))‖ at estimate
  have chartImage : inverseD direction = first - second := image
  simp only [chartImage, kernel, map_zero, norm_zero, mul_zero,
    norm_le_zero_iff] at estimate
  apply sub_eq_zero.mp
  apply mfderiv_coe_sphere_injective (chart.symm base)
  apply sourceFlat.injective
  simpa only [map_zero] using estimate

end Cartan.Proof
