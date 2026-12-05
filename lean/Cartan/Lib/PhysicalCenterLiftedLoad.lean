import Cartan.Lib.PhysicalCenterProjectedLoad
import Cartan.Lib.PhysicalHessianBallDensities
import Cartan.Lib.EmbeddedPatchWeightedHausdorff

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal ContDiff Topology

namespace Cartan.PhysicalCenterLiftedLoad

open PhysicalDistanceSchauder PhysicalDistanceHomotopy PhysicalSchauderAtlas PhysicalSchauderVariation
open PhysicalCenterHausdorffEnergy PhysicalHessianBallDensities PatchHausdorffArea

theorem chart_integral {dim amb : ℕ} {chart : Vec dim → Vec amb} {piece : Set (Vec dim)}
    (measurable : MeasurableSet piece) (regular : ∀ point ∈ piece, ContDiffAt ℝ 1 chart point)
    (rank : ∀ point ∈ piece, Function.Injective (fderiv ℝ chart point)) (injective : InjOn chart piece)
    {field : Vec amb → ℝ} (fieldReg : ContinuousOn field (chart '' piece)) :
    (∫ point in chart '' piece, field point ∂μH[(dim : ℝ)]) = (normalization dim : ℝ) *
      ∫ point in piece, Axial.areaElement chart point * field (chart point) := by
  let jac := fun point => ENNReal.ofReal ((normalization dim : ℝ) * (fderiv ℝ chart point).normDet)
  let source := (volume.restrict piece).withDensity jac
  have positive (point : Vec dim) : 0 ≤ (normalization dim : ℝ) * (fderiv ℝ chart point).normDet :=
    mul_nonneg (normalization dim).coe_nonneg (fderiv ℝ chart point).normDet_nonneg
  have jacMeas : AEMeasurable jac (volume.restrict piece) := by
    apply ContinuousOn.aemeasurable _ measurable
    intro point member
    exact (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul
      (continuous_normDet.continuousAt.comp ((regular point member).continuousAt_fderiv (by decide))))).continuousWithinAt
  have chartCont : ContinuousOn chart piece := fun point member => (regular point member).continuousAt.continuousWithinAt
  have chartMeas : AEMeasurable chart source := (chartCont.aemeasurable measurable).mono_ac (withDensity_absolutelyContinuous ..)
  have mapEq : source.map chart = (μH[(dim : ℝ)] : Measure (Vec amb)).restrict (chart '' piece) := by
    ext target ht
    have cut := EmbeddedPatchWeightedHausdorff.measurable_cut measurable chartCont ht
    have pre : NullMeasurableSet (chart ⁻¹' target) (volume.restrict piece) :=
      (chartCont.aemeasurable measurable).nullMeasurableSet_preimage ht
    rw [Measure.map_apply_of_aemeasurable chartMeas ht, Measure.restrict_apply ht, ← image_preimage_inter]
    change (volume.restrict piece).withDensity jac (chart ⁻¹' target) = _
    rw [withDensity_apply₀ _ pre, Measure.restrict_restrict₀ pre,
      EmbeddedPatchWeightedHausdorff.chart_mass cut (fun point member => (regular point member.2).differentiableAt (by decide))
        (fun point member => rank point member.2) (injective.mono inter_subset_right), integral_normDet_eq_gram]
    simp only [jac, normDet_eq_areaElement]
  have bigMeas := measurable.image_of_continuousOn_injOn chartCont injective
  have weightMeas : AEStronglyMeasurable field (source.map chart) := mapEq ▸ fieldReg.aestronglyMeasurable bigMeas
  rw [← mapEq, integral_map chartMeas weightMeas]
  change (∫ point, field (chart point) ∂(volume.restrict piece).withDensity jac) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ jacMeas (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  apply setIntegral_congr_fun measurable
  intro point _
  dsimp only [jac]
  rw [ENNReal.toReal_ofReal (positive point), normDet_eq_areaElement, smul_eq_mul, mul_assoc]

theorem patch_rank {dim amb : ℕ} {carrier : Set (Vec amb)} (patch : Patch dim amb carrier) {point : Vec dim}
    (member : point ∈ ball dim 3) : Function.Injective (fderiv ℝ patch.chart point) := by
  have nearby := Metric.isOpen_ball.mem_nhds member
  have identity : (fun pos => patch.project (patch.chart pos - patch.origin)) =ᶠ[𝓝 point] id := by
    filter_upwards [nearby] with pos hp
    exact patch.leftInverse pos hp
  have deriv := patch.project.hasFDerivAt.comp point
    (((patch.regular.contDiffAt nearby).differentiableAt (by decide)).hasFDerivAt.sub_const patch.origin)
  have eqn := deriv.unique ((hasFDerivAt_id point).congr_of_eventuallyEq identity)
  intro left right same
  exact (DFunLike.congr_fun eqn left).symm.trans ((congrArg patch.project same).trans (DFunLike.congr_fun eqn right))

theorem center_lifted_load {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal)
    (patch : Patch (dim + 4) (dim + 6) (centerSet dim center)) {probe : Vec (dim + 4) → ℝ}
    (compact : HasCompactSupport probe) (inside : tsupport probe ⊆ ball (dim + 4) 2)
    {field extension : Height dim} (reg : ContinuousOn field (centerSet dim center)) (extReg : Continuous extension)
    (liftProbe : LiftsTest (centerSet dim center) patch.chart (ball (dim + 4) 2) probe extension) :
    centerIntegral dim center (fun point => field point * extension point) = (normalization (dim + 4) : ℝ) *
      PhysicalHessianEnergyCore.ballLoad (fun point => volumeDensity (density patch.chart normal) point * field (patch.chart point)) probe := by
  let support := tsupport probe
  let image := patch.chart '' support
  have in3 : support ⊆ ball (dim + 4) 3 := inside.trans (Metric.ball_subset_ball (by norm_num))
  have mem : image ⊆ centerSet dim center := by
    rintro _ ⟨point, member, rfl⟩
    exact SchauderPatchRayCoordinates.chart_mem patch (in3 member)
  have zeroExt (point) (member : point ∈ centerSet dim center \ image) : extension point = 0 := by
    by_cases located : point ∈ patch.chart '' ball (dim + 4) 2
    · obtain ⟨pos, hp, rfl⟩ := located
      exact (liftProbe.1 hp).trans (image_eq_zero_of_notMem_tsupport (fun hs => member.2 ⟨pos, hs, rfl⟩))
    · exact liftProbe.2 _ member.1 located
  have zeroDen (point : Vec (dim + 4)) : volumeDensity (density patch.chart normal) point = Axial.areaElement patch.chart point := by
    change density patch.chart normal (point, 0, 0) = _
    simp only [density, Round.normalPoint, Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero,
      Round.normalDirection, PiLp.zero_apply]
    rfl
  have chartReg (point) (member : point ∈ support) :=
    (patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds (in3 member))).of_le (by decide : (1 : ℕ∞ω) ≤ 4)
  change (∫ point in centerSet dim center, field point * extension point ∂μH[(dim : ℝ) + 4]) = _
  rw [← Nat.cast_ofNat (R := ℝ) (n := 4), ← Nat.cast_add,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (SchauderShortGraphMass.center_compact tube).measurableSet mem
      (fun point member => by rw [zeroExt point member, mul_zero]),
    chart_integral (field := fun point => field point * extension point) compact.measurableSet chartReg (fun point member => patch_rank patch (in3 member))
      ((SchauderShortGraphPatchGeometry.chart_inj patch).mono in3) ((reg.mul extReg.continuousOn).mono mem)]
  congr 1
  unfold PhysicalHessianEnergyCore.ballLoad
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet inside
    (fun point member => by rw [image_eq_zero_of_notMem_tsupport member.2, mul_zero])]
  apply setIntegral_congr_fun compact.measurableSet
  intro point member
  change Axial.areaElement patch.chart point * (field (patch.chart point) * extension (patch.chart point)) =
    volumeDensity (density patch.chart normal) point * field (patch.chart point) * probe point
  rw [show extension (patch.chart point) = probe point from liftProbe.1 (inside member), zeroDen]
  ring

end Cartan.PhysicalCenterLiftedLoad
