import Cartan.Lib.PhysicalHeightSection
import Cartan.Lib.PhysicalTrialQuadrature
import Cartan.Lib.StripLipschitzConvolution

noncomputable section

open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped Topology NNReal ContDiff Convolution

namespace Cartan.PhysicalSeamApproximation

open PhysicalDistanceHomotopy PhysicalTrialQuadrature

private abbrev Plane := ℝ × ℝ

private def seam : Plane →L[ℝ] Plane := (fst ℝ ℝ ℝ).prod 0

private def subtractTrace (field : Plane → ℝ) (point : Plane) := field point - field (seam point)

private theorem trace_derivative {field : Plane → ℝ} (diff : Differentiable ℝ field) (point : Plane) :
    fderiv ℝ (subtractTrace field) point = fderiv ℝ field point - (fderiv ℝ field (seam point)).comp seam :=
  ((diff point).hasFDerivAt.sub ((diff (seam point)).hasFDerivAt.comp point seam.hasFDerivAt)).fderiv

private def radius (index : ℕ) : ℝ := 1 / ((index : ℝ) + 1)

private def kernel (index : ℕ) : ContDiffBump (0 : Plane) :=
  ⟨radius index / 2, radius index, half_pos (by unfold radius; positivity),
    half_lt_self (by unfold radius; positivity)⟩

private def smoothAt (index : ℕ) (field : Plane → ℝ) : Plane → ℝ :=
  (kernel index).normed volume ⋆[lsmul ℝ ℝ, volume] field

theorem approximate_subtract_trace {field : Plane → ℝ} (regular : ContDiff ℝ 1 field)
    (compact : HasCompactSupport field) : ∃ (family : ℕ → Plane → ℝ) (bound : ℝ≥0),
    (∀ index, ContDiff ℝ ∞ (family index) ∧ LipschitzWith bound (family index) ∧
      ∀ beta, family index (beta, 0) = 0) ∧
    ∀ point, Tendsto (fun index => family index point) atTop (𝓝 (field point - field (point.1, 0))) ∧
      Tendsto (fun index => fderiv ℝ (family index) point) atTop
        (𝓝 (fderiv ℝ (fun arg : Plane => field arg - field (arg.1, 0)) point)) := by
  obtain ⟨bound, lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport compact regular one_ne_zero
  have smooth (index : ℕ) : ContDiff ℝ ∞ (smoothAt index field) :=
    (kernel index).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (kernel index).contDiff_normed regular.continuous.locallyIntegrable
  have bounded (index : ℕ) : LipschitzWith bound (smoothAt index field) :=
    (kernel index).lipschitz_normed_convolution lip
  have shrinking : Tendsto (fun index => (kernel index).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have values (point : Plane) : Tendsto (fun index => smoothAt index field point) atTop (𝓝 (field point)) :=
    ContDiffBump.convolution_tendsto_right_of_continuous shrinking regular.continuous point
  have derivs (point : Plane) : Tendsto (fun index => fderiv ℝ (smoothAt index field) point) atTop
      (𝓝 (fderiv ℝ field point)) := by
    apply (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) shrinking
      (regular.continuous_fderiv (by decide)) point).congr
    intro index
    exact ((kernel index).hasFDerivAt_normed_convolution_of_lipschitz lip point).fderiv.symm
  refine ⟨fun index => subtractTrace (smoothAt index field), bound + bound * ‖seam‖₊, ?_, ?_⟩
  · intro index
    exact ⟨(smooth index).sub ((smooth index).comp seam.contDiff),
      (bounded index).sub ((bounded index).comp seam.lipschitzWith), fun beta => sub_self _⟩
  · intro point
    refine ⟨(values point).sub (values (seam point)), ?_⟩
    change Tendsto (fun index => fderiv ℝ (subtractTrace (smoothAt index field)) point) atTop
      (𝓝 (fderiv ℝ (subtractTrace field) point))
    simp_rw [trace_derivative ((smooth _).differentiable (by decide)),
      trace_derivative (regular.differentiable one_ne_zero)]
    exact (derivs point).sub (((ContinuousLinearMap.compL ℝ Plane Plane ℝ).flip seam).continuous.continuousAt.tendsto.comp
      (derivs (seam point)))

theorem signed_approximants {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {height : Height dim} (signed : SignedC2 dim center height) :
    ∃ (family : ℕ → Plane → ℝ) (bound : ℝ≥0),
      (∀ index, ContDiff ℝ ∞ (family index) ∧ LipschitzWith bound (family index) ∧
        ∀ beta, family index (beta, 0) = 0) ∧
      ∀ point ∈ PhysicalChamberForms.chamber,
        Tendsto (fun index => family index point) atTop (𝓝 (sectionHeight dim center height point.1 point.2)) ∧
        Tendsto (fun index => fderiv ℝ (family index) point) atTop
          (𝓝 (fderiv ℝ (Function.uncurry (sectionHeight dim center height)) point)) := by
  obtain ⟨extension, smooth, agrees⟩ := PhysicalHeightSection.height_extension tube signed
  let box := Icc (0 : ℝ) radialEnd ×ˢ Icc (0 : ℝ) angleEnd
  have bounded : Bornology.IsBounded box := (isCompact_Icc.prod isCompact_Icc).isBounded
  obtain ⟨radius, contains⟩ := (Metric.isBounded_iff_subset_ball (0 : Plane)).mp bounded
  have origin : (0 : Plane) ∈ box := ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, by positivity⟩⟩
  have radPos : 0 < radius := by simpa using contains origin
  let bump : ContDiffBump (0 : Plane) := ⟨radius, radius + 1, radPos, by linarith⟩
  let field : Plane → ℝ := fun point => bump point * extension point
  have fixed (point : Plane) (member : point ∈ box) : field point = sectionHeight dim center height point.1 point.2 := by
    have inBall := contains member
    have one := bump.one_of_mem_closedBall (Metric.ball_subset_closedBall inBall)
    change bump point * extension point = _
    rw [one, one_mul]
    exact agrees _ member.1 _ ⟨by linarith [member.2.1, Real.pi_pos], member.2.2⟩
  have identity (point : Plane) (member : point ∈ PhysicalChamberForms.chamber) :
      field point - field (point.1, 0) = sectionHeight dim center height point.1 point.2 := by
    have inside : point ∈ box := ⟨Ioo_subset_Icc_self member.1, Ioo_subset_Icc_self member.2⟩
    have atSeam : (point.1, (0 : ℝ)) ∈ box := ⟨inside.1, le_rfl, by positivity⟩
    have odd := PhysicalHeightSection.height_neg_label tube signed inside.1
      (show (0 : ℝ) ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) from ⟨by linarith [Real.pi_pos], by positivity⟩)
    rw [neg_zero] at odd
    rw [fixed point inside, fixed _ atSeam]
    dsimp only
    linarith
  obtain ⟨family, bound, props, limits⟩ := approximate_subtract_trace (field := field)
    (bump.contDiff.mul (smooth.of_le (by decide))) (bump.hasCompactSupport.mul_right)
  refine ⟨family, bound, props, fun point member => ?_⟩
  have eqg : (fun arg : Plane => field arg - field (arg.1, 0)) =ᶠ[𝓝 point]
      Function.uncurry (sectionHeight dim center height) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with arg harg using identity arg harg
  simpa only [identity point member, eqg.fderiv_eq] using limits point

end Cartan.PhysicalSeamApproximation
