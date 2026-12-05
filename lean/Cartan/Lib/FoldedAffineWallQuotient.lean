import Cartan.Lib.SmoothIntegralWallDivision

noncomputable section

open Set Filter Function Metric
open scoped ContDiff Topology

namespace Cartan.FoldedAffineWallQuotient

variable {Source : Type*} [NormedAddCommGroup Source] [NormedSpace ℝ Source] [FiniteDimensional ℝ Source]

def divide (wall : Source →L[ℝ] ℝ) (level : ℝ) (transverse : Source) (field : Source → ℝ) (point : Source) : ℝ :=
  if wall point = level then fderiv ℝ field point transverse else field point / (wall point - level)

theorem factor_germ (wall : Source →L[ℝ] ℝ) {level : ℝ} (transverse : Source) (normalized : wall transverse = 1)
    {field : Source → ℝ} {base : Source} (onWall : wall base = level)
    (regular : ∀ᶠ point in 𝓝 base, ContDiffAt ℝ ∞ field point)
    (vanishes : ∀ᶠ point in 𝓝 base, wall point = level → field point = 0) :
    ∃ quotient : Source → ℝ, ContDiff ℝ ∞ quotient ∧ field =ᶠ[𝓝 base] fun point => (wall point - level) * quotient point := by
  obtain ⟨radius, positive, sub⟩ := Metric.mem_nhds_iff.mp (regular.and vanishes)
  let bump : ContDiffBump base := ⟨radius / 4, radius / 2, by positivity, by linarith⟩
  have nearSupport {point : Source} (inside : point ∈ tsupport bump) : point ∈ ball base radius := by
    rw [bump.tsupport_eq] at inside
    exact lt_of_le_of_lt (mem_closedBall.mp inside) (by change radius / 2 < radius; linarith)
  let cut := fun point => bump point * field point
  have hs : ContDiff ℝ ∞ cut := by
    apply contDiff_iff_contDiffAt.mpr
    intro point
    by_cases inside : point ∈ tsupport bump
    · exact bump.contDiff.contDiffAt.mul (sub (nearSupport inside)).1
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds inside] with arg outside
      have hz : bump arg = 0 := notMem_support.mp (fun hm => outside (subset_closure hm))
      simp [cut, hz]
  have vanishing (point : Source) (eq : wall point = level) : cut point = 0 := by
    by_cases inside : point ∈ tsupport bump
    · simp [cut, (sub (nearSupport inside)).2 eq]
    · have hz : bump point = 0 := notMem_support.mp (fun hm => inside (subset_closure hm))
      simp [cut, hz]
  let shifted := fun arg => cut (arg + base)
  have smoothShift : ContDiff ℝ ∞ shifted := hs.comp (contDiff_id.add contDiff_const)
  obtain ⟨quotient, smooth, factors⟩ := Polar.smooth_divide_linear_wall wall transverse normalized smoothShift
    (fun arg hz => vanishing (arg + base) (by rw [map_add, hz, onWall, zero_add]))
  refine ⟨fun point => quotient (point - base), smooth.comp (contDiff_id.sub contDiff_const), ?_⟩
  filter_upwards [bump.eventuallyEq_one] with point eq
  have h := factors (point - base)
  simpa only [shifted, sub_add_cancel, cut, eq, Pi.one_apply, one_mul, map_sub, onWall] using h

theorem divide_smooth (wall : Source →L[ℝ] ℝ) (level : ℝ) (transverse : Source) (normalized : wall transverse = 1)
    {field : Source → ℝ} {base : Source} (regular : ∀ᶠ point in 𝓝 base, ContDiffAt ℝ ∞ field point)
    (vanishes : ∀ᶠ point in 𝓝 base, wall point = level → field point = 0) :
    ContDiffAt ℝ ∞ (divide wall level transverse field) base := by
  by_cases onWall : wall base = level
  · obtain ⟨quotient, hs, agrees⟩ := factor_germ wall transverse normalized onWall regular vanishes
    apply hs.contDiffAt.congr_of_eventuallyEq
    filter_upwards [eventually_eventually_nhds.mpr agrees] with point around
    change field =ᶠ[𝓝 point] (fun arg => (wall arg - level) * quotient arg) at around
    by_cases eq : wall point = level
    · simp only [divide, eq, ite_true]
      have derivEq := around.fderiv_eq (𝕜 := ℝ)
      have hd := (wall.hasFDerivAt.sub_const level).mul (hs.differentiable (by simp) point).hasFDerivAt
      rw [derivEq]
      change (fderiv ℝ ((fun x => wall x - level) * quotient) point) transverse = quotient point
      rw [hd.fderiv]
      simp [eq, normalized]
    · simp only [divide, eq, ite_false, around.self_of_nhds, mul_div_cancel_left₀ _ (sub_ne_zero.mpr eq)]
  · apply (regular.self_of_nhds.div (wall.contDiff.contDiffAt.sub contDiffAt_const) (sub_ne_zero.mpr onWall)).congr_of_eventuallyEq
    filter_upwards [wall.continuous.continuousAt.eventually_ne onWall] with point off
    simp only [divide, off, ite_false, Pi.div_apply]

end Cartan.FoldedAffineWallQuotient
