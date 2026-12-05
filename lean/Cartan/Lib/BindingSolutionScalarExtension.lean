import Cartan.Lib.BindingSolutionNormalSecants

noncomputable section

open Set Filter Topology Asymptotics
open scoped ContDiff Matrix.Norms.Frobenius

namespace Cartan.BindingSolutionScalarExtension

open Round SharpContinuation Folded BindingSolutionNormalSecants

theorem flat_extension {dim amb : ℕ} {surface : Set (Vec amb)} {point : Vec amb}
    {patch : Patch dim amb} (chart : patch.At surface point) (read : Vec amb →L[ℝ] ℝ)
    (vanish : read point = 0)
    (flat : ∀ eps > (0 : ℝ), ∀ᶠ other in 𝓝 point, other ∈ surface → |read other| ≤ eps * dist other point) :
    ∃ extension : Vec amb → ℝ, ContDiffAt ℝ ∞ extension point ∧ HasFDerivAt (𝕜 := ℝ) extension 0 point ∧
      ∀ᶠ other in 𝓝 point, other ∈ surface → extension other = read other := by
  obtain ⟨coord, base, smooth, agrees⟩ := PatchCoordinates.smooth_local_coordinates chart
  let retract := patch.chart ∘ coord
  have fix : retract point = point := by simp [retract, base, chart.1]
  have reg : ContDiffAt ℝ ∞ retract point := (base ▸ chart.smoothAt).comp point smooth
  have near : Tendsto retract (𝓝 point) (𝓝 point) := by simpa only [fix] using reg.continuousAt.tendsto
  have landed : ∀ᶠ other in 𝓝 point, retract other ∈ surface :=
    (show Tendsto coord (𝓝 point) (𝓝 patch.base) from base ▸ smooth.continuousAt).eventually chart.locally_mem
  have small : (fun other => read (retract other)) =o[𝓝 point] (fun other => retract other - retract point) := by
    apply isLittleO_iff.mpr
    intro eps epsPos
    filter_upwards [landed, near.eventually (flat eps epsPos)] with other member estimate
    simpa only [fix, Real.norm_eq_abs, dist_eq_norm] using estimate member
  refine ⟨read ∘ retract, read.contDiff.contDiffAt.comp point reg, ?_, ?_⟩
  · apply HasFDerivAt.of_isLittleO
    simpa only [Function.comp_apply, fix, vanish, sub_zero, zero_apply] using
      small.trans_isBigO (reg.differentiableAt (by simp)).hasFDerivAt.isBigO_sub
  · filter_upwards [agrees] with other agree member
    exact congrArg read (agree member)

theorem solution_extension {dim : ℕ} (large : 8 ≤ dim) {data : MovingData} {rows : BandRows}
    {force time map height} (solution : Solution dim (roundSection data rows) force time map height)
    {axis : Vec dim} (unit : ‖axis‖ = 1) :
    ∃ extension : Vec (dim+6) → ℝ, ContDiffAt ℝ ∞ extension (pole axis) ∧ HasFDerivAt (𝕜 := ℝ) extension 0 (pole axis) ∧
      ∀ᶠ other in 𝓝 (pole axis), other ∈ inSpace (range map) → extension other = scalar dim other := by
  have positive : 0 < parameter dim := div_pos (by norm_num) (sub_pos.mpr (by exact_mod_cast (show 1 < dim by omega)))
  let point : Sphere (dim+5) := ⟨pole axis, mem_sphere_zero_iff_norm.mpr (by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← (coordinates dim).norm_map, pole_blocks, WithLp.prod_norm_sq_eq_of_L2]
    change ‖axis‖ ^ 2 + ‖(0 : WithLp 2 (traceFree × ℝ))‖ ^ 2 = 1 ^ 2
    simp [unit])⟩
  have fixed : sigma point = point := by
    apply Subtype.ext
    apply (coordinates dim).injective
    change coordinates dim (reflection dim (pole axis)) = coordinates dim (pole axis)
    rw [Polar.coordinates_reflection, pole_blocks]; simp
  have member : point ∈ range map := solution.image ▸ FoldedEndpointBindingLimit.fixed_in_graph data rows positive solution.odd point fixed
  let : Nonempty (Sphere (dim+4)) := ⟨(Set.mem_range.mp member).choose⟩
  obtain ⟨patch, chart⟩ := (RoundVar.closedSurface_of_embedding _ _ map solution.embedding).2.2 _
    (show pole axis ∈ inSpace (range map) from ⟨point,member,rfl⟩)
  exact flat_extension chart (scalar dim) (by rw [scalar_blocks, pole_blocks]; rfl)
    (fun _ => solution_flat large solution unit)

theorem tangent_small {amb : ℕ} {surface : Set (Vec amb)} {point : Vec amb} {read : Vec amb →L[ℝ] ℝ}
    {extension : Vec amb → ℝ} (smooth : ContDiffAt ℝ ∞ extension point) (flat : HasFDerivAt (𝕜 := ℝ) extension 0 point)
    (agrees : ∀ᶠ other in 𝓝 point, other ∈ surface → extension other = read other)
    {eps : ℝ} (positive : 0 < eps) :
    ∀ᶠ other in 𝓝 point, ∀ (curve : ℝ → Vec amb) (vel : Vec amb), curve 0 = other → HasDerivAt curve vel 0 →
      (∀ᶠ time in 𝓝 0, curve time ∈ surface) → |read vel| ≤ eps * ‖vel‖ := by
  have lim := (smooth.fderiv_right (m := 0) (by simp)).continuousAt.norm
  have small : ∀ᶠ other in 𝓝 point, ‖fderiv ℝ extension other‖ < eps := lim.eventually_lt continuousAt_const (by simpa [flat.fderiv])
  have locally := eventually_eventually_nhds.mpr agrees
  have first : ContDiffAt ℝ 1 extension point := smooth.of_le (by simp)
  filter_upwards [small, locally, first.eventually (by simp)] with other bound same reg
  intro curve vel base deriv onCurve
  have tends : Tendsto curve (𝓝 0) (𝓝 other) := base ▸ deriv.continuousAt
  have equal : extension ∘ curve =ᶠ[𝓝 0] read ∘ curve := by
    filter_upwards [tends.eventually same, onCurve] with time eqn member
    exact eqn member
  have derivAt : HasFDerivAt extension (fderiv ℝ extension other) (curve 0) := base ▸ (reg.differentiableAt (by simp)).hasFDerivAt
  have derivative := derivAt.comp_hasDerivAt 0 deriv
  have original := read.hasFDerivAt.comp_hasDerivAt 0 deriv
  rw [(original.congr_of_eventuallyEq equal).unique derivative]
  exact (fderiv ℝ extension other).le_opNorm vel |>.trans (mul_le_mul_of_nonneg_right bound.le (norm_nonneg _))

end Cartan.BindingSolutionScalarExtension
