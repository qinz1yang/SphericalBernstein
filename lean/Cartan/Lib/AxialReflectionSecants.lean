import Cartan.Lib.ReflectedAxialLift

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.AxialReflectionSecants

open Cartan.Round Cartan.Axial

theorem sub_reflection (point : Space 7) :
    point - axisReflection point = (2 * axial point) • axis (Fin.last 6) := by
  ext idx
  refine Fin.lastCases ?_ (fun col => ?_) idx
  · change axial point - Fin.snoc (α := fun _ : Fin 7 => ℝ) (fun index => horizontal point index) (-axial point) (Fin.last 6) = (2 * axial point) * (axis (Fin.last 6) (Fin.last 6))
    rw [Fin.snoc_last]
    simp [axis]
    ring
  · change point col.castSucc - Fin.snoc (α := fun _ : Fin 7 => ℝ) (fun index => horizontal point index) (-axial point) col.castSucc = (2 * axial point) * (axis (Fin.last 6) col.castSucc)
    rw [Fin.snoc_castSucc]
    simp only [horizontal, axis, PiLp.single_apply, Fin.castSucc_ne_last, ↓reduceIte, mul_zero]
    exact sub_self _

theorem reflected_axial (point : Space 7) : axial (axisReflection point) = -axial point := by
  exact Fin.snoc_last (α := fun _ : Fin 7 => ℝ) (-axial point) (fun index => horizontal point index)

theorem fixed_of_zero {point : Space 7} (hz : axial point = 0) : axisReflection point = point := by
  have diff := sub_reflection point
  rw [hz, mul_zero, zero_smul, sub_eq_zero] at diff
  exact diff.symm

theorem normal_axial_zero {surface : Set (Cartan.Sphere 6)} {normal : Space 7 → Space 7}
    (hr : Reflected surface normal) {point : Space 7} (hm : point ∈ inSpace surface) (hz : axial point = 0) :
    axial (normal point) = 0 := by
  have eqn := congrArg axial (hr.2.2.2 point hm)
  rw [fixed_of_zero hz, reflected_axial] at eqn
  linarith

theorem quotient_limit {surface : Set (Cartan.Sphere 6)} {normal : Space 7 → Space 7}
    {point : Space 7} (hr : Reflected surface normal) (hz : axial point = 0)
    {ambient : Space 7 → ℝ} {deriv : Space 7 →L[ℝ] ℝ} (hd : HasStrictFDerivAt ambient deriv point)
    (agree : ambient =ᶠ[𝓝[inSpace surface] point] (axial ∘ normal)) :
    Tendsto (fun pos => axial (normal pos) / axial pos) (𝓝[positivePart surface] point)
      (𝓝 (deriv (axis (Fin.last 6)))) := by
  let near := 𝓝[positivePart surface] point
  have sub : positivePart surface ⊆ inSpace surface := fun _ hp => hp.1
  have reflCont : Continuous axisReflection := by
    have eqn : axisReflection = fun pos => pos - (2 * axial pos) • axis (Fin.last 6) := by
      funext pos
      rw [← sub_reflection]
      abel
    rw [eqn]
    exact continuous_id.sub ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 6)).continuous).smul continuous_const)
  have reflectedNear : Tendsto axisReflection near (𝓝 point) := by
    rw [← fixed_of_zero hz]
    exact (reflCont.continuousAt (x := point)).continuousWithinAt (s := positivePart surface)
  have surfaceNear : Tendsto axisReflection near (𝓝[inSpace surface] point) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨reflectedNear, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := positivePart surface) (a := point)] with pos hpos
    rw [← hr.2.2.1]
    exact ⟨pos, hpos.1, rfl⟩
  have pairs : Tendsto (fun pos => (pos, axisReflection pos)) near (𝓝 (point, point)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds reflectedNear
  have small := (hasStrictFDerivAt_iff_isLittleO.mp hd).comp_tendsto pairs
  apply Metric.tendsto_nhds.mpr
  intro eps heps
  filter_upwards [small.bound (half_pos heps), agree.filter_mono (nhdsWithin_mono point sub),
    surfaceNear.eventually agree, self_mem_nhdsWithin (s := positivePart surface) (a := point)] with pos hbound hpos href hmem
  change ‖ambient pos - ambient (axisReflection pos) - deriv (pos - axisReflection pos)‖ ≤
    eps / 2 * ‖pos - axisReflection pos‖ at hbound
  change ambient pos = axial (normal pos) at hpos
  change ambient (axisReflection pos) = axial (normal (axisReflection pos)) at href
  rw [hpos, href, hr.2.2.2 _ hmem.1, reflected_axial, sub_reflection, map_smul, norm_smul] at hbound
  have positive : 0 < axial pos := hmem.2
  simp only [smul_eq_mul, Real.norm_eq_abs, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) positive),
    show ‖axis (Fin.last 6)‖ = 1 by simp [axis], mul_one] at hbound
  rw [Real.dist_eq, div_sub' (ne_of_gt positive), abs_div, abs_of_pos positive, div_lt_iff₀ positive]
  apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right (half_lt_self heps) positive)
  rw [abs_le] at hbound ⊢
  constructor <;> linarith only [hbound.1, hbound.2]

end Cartan.AxialReflectionSecants
