import Cartan.Lib.PhysicalChordGauge
import Cartan.Lib.EmbeddedPatchWeightedHausdorff

noncomputable section

open Set Function MeasureTheory Filter Metric
open scoped ENNReal NNReal Topology
open Cartan.PhysicalChordGauge Cartan.PatchHausdorffArea
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.ChordGaussianAreaChart

theorem integral_chart {amb half : ℕ} {surface : Set (Vec amb)} {chart : Vec (2 * half) → Vec amb}
    {piece : Set (Vec (2 * half))} (hp : MeasurableSet piece) (hsub : chart '' piece ⊆ surface)
    (hc : ∀ point ∈ piece, ContDiffAt ℝ 1 chart point)
    (hi : ∀ point ∈ piece, Injective (fderiv ℝ chart point)) (hinj : InjOn chart piece)
    {weight : Vec amb → ℝ} (hw : ContinuousOn weight (chart '' piece))
    (hn : ∀ point ∈ chart '' piece, 0 ≤ weight point) :
    (∫ point in chart '' piece, weight point ∂areaMeasure half surface) =
      ∫ point in piece, (fderiv ℝ chart point).normDet * weight (chart point) := by
  let dim := 2 * half
  have hcont : ContinuousOn chart piece := fun point hb => (hc point hb).continuousAt.continuousWithinAt
  have hmeas := hp.image_of_continuousOn_injOn hcont hinj
  have hj : ContinuousOn (fun point => (fderiv ℝ chart point).normDet) piece := fun point hb =>
    (continuous_normDet.continuousAt.comp ((hc point hb).continuousAt_fderiv (by simp))).continuousWithinAt
  have hwc := hw.comp hcont (mapsTo_image chart piece)
  have eqn : (∫ point in chart '' piece, weight point ∂μH[(dim : ℝ)]) =
      ∫ point in piece, (fderiv ℝ chart point).normDet * weight (chart point) ∂μH[(dim : ℝ)] := by
    have leftPos : ∀ᵐ point ∂(μH[(dim : ℝ)] : Measure (Vec amb)).restrict (chart '' piece),
        0 ≤ weight point := (ae_restrict_mem hmeas).mono fun point hb => hn point hb
    have rightPos : ∀ᵐ point ∂(μH[(dim : ℝ)] : Measure (Vec dim)).restrict piece,
        0 ≤ (fderiv ℝ chart point).normDet * weight (chart point) :=
      (ae_restrict_mem hp).mono fun point hb => mul_nonneg (fderiv ℝ chart point).normDet_nonneg
        (hn _ (mem_image_of_mem chart hb))
    rw [integral_eq_lintegral_of_nonneg_ae leftPos (hw.aestronglyMeasurable hmeas),
      integral_eq_lintegral_of_nonneg_ae rightPos ((hj.mul hwc).aestronglyMeasurable hp)]
    apply congrArg ENNReal.toReal
    simpa only [dim, Function.comp_apply, ENNReal.ofReal_mul (fderiv ℝ chart _).normDet_nonneg] using
      EmbeddedPatchWeightedHausdorff.weighted_chart hp hc hi hinj (ENNReal.continuous_ofReal.comp_continuousOn hw)
  have hsource : (μH[(dim : ℝ)] : Measure (Vec dim)) = normalization dim • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  rw [areaMeasure, Measure.restrict_smul, Measure.restrict_restrict_of_subset hsub,
    integral_smul_nnreal_measure, eqn, hsource, Measure.restrict_smul, integral_smul_nnreal_measure]
  simp [← mul_smul, dim, (normalization_pos _).ne']

theorem chord_lower_near {dim amb : ℕ} {chart : Vec dim → Vec amb} {base : Vec dim}
    (hc : DifferentiableAt ℝ chart base) (hinj : Injective (fderiv ℝ chart base)) :
    ∃ lower : ℝ, 0 < lower ∧ ∀ᶠ point in 𝓝 base,
      lower * ‖point - base‖ ≤ ‖chart point - chart base‖ := by
  let linear := fderiv ℝ chart base
  obtain ⟨bound, _, hbound⟩ := linear.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hinj)
  have hcomp : (fun point => point - base) =O[𝓝 base] (fun point => linear (point - base)) :=
    Asymptotics.IsBigO.of_bound (bound : ℝ) (.of_forall fun point => linear.bound_of_antilipschitz hbound _)
  have hrest := hc.hasFDerivAt.isLittleO.trans_isBigO hcomp
  have hfull : (fun point => point - base) =O[𝓝 base] (fun point => chart point - chart base) := by
    simpa [linear] using hcomp.trans hrest.right_isBigO_add
  obtain ⟨factor, hpos, hev⟩ := hfull.exists_pos
  exact ⟨factor⁻¹, inv_pos.mpr hpos, hev.bound.mono fun _ h => (inv_mul_le_iff₀ hpos).mpr h⟩

theorem image_mem_nhdsWithin {dim amb : ℕ} {chart : Vec dim → Vec amb} {base : Vec dim}
    {domain : Set (Vec dim)} {hood surface : Set (Vec amb)}
    (hc : IsLocalParametrization 2 surface domain hood chart) (hb : base ∈ domain)
    {piece : Set (Vec dim)} (hp : piece ∈ 𝓝 base) :
    chart '' piece ∈ 𝓝[surface] (chart base) := by
  have hy : chart base ∈ hood ∩ surface := hc.image_eq ▸ mem_image_of_mem chart hb
  have hr : invFunOn chart domain (chart base) = base := hc.injOn.leftInvOn_invFunOn hb
  have hev := (hc.invFunOn_continuousOn _ hy).preimage_mem_nhdsWithin (hr ▸ hp)
  have heq : 𝓝[hood ∩ surface] (chart base) = 𝓝[surface] (chart base) := by
    exact nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hc.isOpen_target.mem_nhds hy.1))
  apply heq ▸ mem_of_superset (inter_mem self_mem_nhdsWithin hev)
  intro point hpoint
  have him : point ∈ chart '' domain := by rw [hc.image_eq]; exact hpoint.1
  exact ⟨_, hpoint.2, invFunOn_eq him⟩

end Cartan.ChordGaussianAreaChart
