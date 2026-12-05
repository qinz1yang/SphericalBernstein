import Cartan.Defs
import Cartan.Spec.axial_meridian_gram_formula
import Cartan.Lib.AxialTraceCharts
import Cartan.Lib.AxialLinkStretchMetric
import Cartan.Lib.CompactAxialLiftImage

noncomputable section

open scoped InnerProductSpace ContDiff Topology

namespace Cartan.Proof

open Cartan.Round Cartan.Axial

theorem axial_meridian_gram_formula : Cartan.Spec.axial_meridian_gram_formula := by
  intro dim scale hpos hle surface point source hat direction hunit
  show metric (fun coord => liftPoint scale (source.chart coord) direction) source.base =
    AxialTraceCharts.meridianMetric scale source
  obtain ⟨-, domain, hmem, hopen, hsmooth, -, -, nbhd, -, himage⟩ := hat
  have hnhds : domain ∈ 𝓝 source.base := hopen.mem_nhds hmem
  have hdiff : DifferentiableAt ℝ source.chart source.base :=
    (hsmooth.contDiffAt hnhds).differentiableAt (by simp)
  have hsphere : ∀ u ∈ domain, ⟪source.chart u, source.chart u⟫_ℝ = 1 := by
    intro u hu
    have hin : source.chart u ∈ source.chart '' domain := ⟨u, hu, rfl⟩
    rw [himage] at hin
    obtain ⟨q, -, hqe⟩ := hin.1
    rw [← hqe, real_inner_self_eq_norm_sq]
    have hq : ‖(q : Space 7)‖ = 1 := by simp
    rw [hq]
    norm_num
  have hperp : ∀ idx, ⟪first source.chart source.base idx, source.chart source.base⟫_ℝ = 0 := by
    intro idx
    have hev : (fun u => ⟪source.chart u, source.chart u⟫_ℝ) =ᶠ[𝓝 source.base] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem hnhds hsphere
    have hd1 : HasFDerivAt (fun u => ⟪source.chart u, source.chart u⟫_ℝ)
        (0 : Space 5 →L[ℝ] ℝ) source.base :=
      (hasFDerivAt_const (1 : ℝ) source.base).congr_of_eventuallyEq hev
    have hd2 := hdiff.hasFDerivAt.inner ℝ hdiff.hasFDerivAt
    have heq := congrArg (fun f : Space 5 →L[ℝ] ℝ => f (axis idx)) (hd1.unique hd2)
    simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, fderivInnerCLM_apply] at heq
    unfold first
    have hcomm := real_inner_comm (source.chart source.base)
      ((fderiv ℝ source.chart source.base) (axis idx))
    linarith
  have len_pos := CompactAxialLiftImage.dilation_pos hpos hle (axial (source.chart source.base))
  have len_sq : dilationLength scale (axial (source.chart source.base)) ^ 2 =
      1 + (scale⁻¹ - 1) * axial (source.chart source.base) ^ 2 :=
    Real.sq_sqrt (Real.sqrt_pos.mp len_pos).le
  funext row col
  have hentry := AxialLinkJacobian.lift_metric_entry hdiff hpos direction hunit
    (hsphere _ hmem) hperp len_pos len_sq row col
  simp only at hentry
  rw [hentry]
  simp only [AxialTraceCharts.meridianMetric]
  ring

end Cartan.Proof
