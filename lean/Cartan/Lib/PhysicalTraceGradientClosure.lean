import Cartan.Lib.PhysicalWeakTraceLimit
import Cartan.Lib.ScalarElliptic.Moser.PositivePart

noncomputable section

open MeasureTheory Filter Topology

namespace Cartan.PhysicalTraceGradientClosure

open PhysicalSchauderAtlas (ball)
open PhysicalWeakTraceLimit (ConvergesOnBall)

variable {dim : ℕ} {radius : ℝ}

theorem weakGrad_of_strong_limit {domain : Set (Vec dim)} (domainOpen : IsOpen domain)
    {fields : ℕ → Vec dim → ℝ} {gradients : ℕ → Vec dim → Vec dim}
    {value : Vec dim → ℝ} {derivative : Vec dim → Vec dim}
    (valueMem : MemLp value 2 (volume.restrict domain))
    (derivativeMem : MemLp derivative 2 (volume.restrict domain))
    (fieldsMem : ∀ index, MemLp (fields index) 2 (volume.restrict domain))
    (gradientsMem : ∀ index, MemLp (gradients index) 2 (volume.restrict domain))
    (weak : ∀ index, DeGiorgi.HasWeakGrad (gradients index) (fields index) domain)
    (valuesTend : Tendsto (fun index => eLpNorm (fields index - value) 2
      (volume.restrict domain)) atTop (𝓝 0))
    (derivativesTend : Tendsto (fun index => eLpNorm (gradients index - derivative) 2
      (volume.restrict domain)) atTop (𝓝 0)) : DeGiorgi.HasWeakGrad derivative value domain := by
  intro coordinate
  let projection := EuclideanSpace.proj (𝕜 := ℝ) coordinate
  have componentMem : MemLp (fun point => derivative point coordinate) 2
      (volume.restrict domain) := projection.comp_memLp' derivativeMem
  have componentDiffMem (index : ℕ) : MemLp
      (fun point => gradients index point coordinate - derivative point coordinate) 2
      (volume.restrict domain) := (projection.comp_memLp' (gradientsMem index)).sub componentMem
  refine DeGiorgi.HasWeakPartialDeriv.of_eLpNormApprox domainOpen valueMem componentMem
    (fun index => weak index coordinate) (fun index => (fieldsMem index).sub valueMem)
    valuesTend componentDiffMem ?_
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds derivativesTend
  · exact fun _ => bot_le
  · intro index
    exact eLpNorm_mono (componentDiffMem index).aestronglyMeasurable fun point =>
      PiLp.norm_apply_le (gradients index point - derivative point) coordinate

theorem convergesOnBall_of_sq_limits {fields : ℕ → Vec dim → ℝ}
    {value : Vec dim → ℝ} {derivative : Vec dim → Vec dim}
    (valueMem : MemLp value 2 (volume.restrict (ball dim radius)))
    (derivativeMem : MemLp derivative 2 (volume.restrict (ball dim radius)))
    (fieldsMem : ∀ index, MemLp (fields index) 2 (volume.restrict (ball dim radius)))
    (gradientsMem : ∀ index, MemLp (gradient (fields index)) 2 (volume.restrict (ball dim radius)))
    (valuesTend : Tendsto (fun index => ∫ point in ball dim radius,
      ‖fields index point - value point‖ ^ 2) atTop (𝓝 0))
    (derivativesTend : Tendsto (fun index => ∫ point in ball dim radius,
      ‖gradient (fields index) point - derivative point‖ ^ 2) atTop (𝓝 0)) :
    ∀ smaller ≤ radius, ConvergesOnBall smaller fields value derivative := by
  let error := fun index point => (fields index point - value point) ^ 2 +
    ‖gradient (fields index) point - derivative point‖ ^ 2
  have scalarInt (index : ℕ) := ((fieldsMem index).sub valueMem).integrable_sq
  have vectorInt (index : ℕ) := ((gradientsMem index).sub derivativeMem).integrable_norm_pow
    (p := 2) (by decide)
  have errorInt (index : ℕ) : IntegrableOn (error index) (ball dim radius) :=
    (scalarInt index).add (vectorInt index)
  have outer : Tendsto (fun index => ∫ point in ball dim radius, error index point) atTop (𝓝 0) := by
    have sum := valuesTend.add derivativesTend
    simp only [Real.norm_eq_abs, sq_abs, add_zero] at sum
    apply sum.congr fun index => ?_
    exact (integral_add (scalarInt index) (vectorInt index)).symm
  intro smaller smallerLe
  have subset := Metric.ball_subset_ball (x := (0 : Vec dim)) smallerLe
  refine ⟨fun index => (errorInt index).mono_set subset, ?_⟩
  change Tendsto (fun index => ∫ point in ball dim smaller, error index point) atTop (𝓝 0)
  apply squeeze_zero _ _ outer
  · exact fun index => integral_nonneg fun point => add_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact fun index => setIntegral_mono_set (errorInt index)
      (Eventually.of_forall fun point => add_nonneg (sq_nonneg _) (sq_nonneg _))
      (Filter.Eventually.of_forall subset)

end Cartan.PhysicalTraceGradientClosure
