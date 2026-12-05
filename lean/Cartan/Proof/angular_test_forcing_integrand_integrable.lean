import Cartan.Spec.angular_test_forcing_integrand_integrable
import Cartan.Lib.AngularCylinderInteriorCoordinates
import Cartan.Lib.AngularWeightInteriorContinuity
import Cartan.Lib.AxialBudgetCurvatureData
import Cartan.Lib.AxialBudgetNormalFactor

noncomputable section

open Set Filter Topology MeasureTheory

namespace Cartan.Proof

open Round Axial AngularResidual AxialBudgetCurvatureData

theorem angular_test_forcing_integrand_integrable : Cartan.Spec.angular_test_forcing_integrand_integrable := by
  intro scale scaleMem surface normal compact reflected speed test
  let pos : surface → Space 7 := fun site => site.val.val
  have posCont : Continuous pos := continuous_subtype_val.comp continuous_subtype_val
  have posMem (site : surface) : pos site ∈ inSpace surface := ⟨site.val, site.property, rfl⟩
  obtain ⟨normalOn, meanOn, bendOn⟩ := continuous_data reflected.1 reflected.2.1
  have speedOn : ContinuousOn speed (inSpace surface) := by
    intro point member
    obtain ⟨patch, valid⟩ := reflected.1 point member
    rw [ContinuousWithinAt, ← PatchFieldExtension.map_chart_nhds valid, tendsto_map'_iff, ← valid.1]
    exact (test.1 point patch valid).continuousAt
  let component := fun site : surface => axial (normal (pos site))
  let denom := fun site : surface => 1 - (1 - scale) * component site ^ 2
  have axialCont := AngularCylinderInteriorCoordinates.smooth_axial.continuous
  have heightCont : Continuous (fun site => axial (pos site)) := axialCont.comp posCont
  have normalCont := normalOn.comp_continuous posCont posMem
  have componentCont : Continuous component := axialCont.comp normalCont
  have denomCont : Continuous denom := continuous_const.sub (continuous_const.mul (componentCont.pow 2))
  have lengthCont : Continuous (fun site => normalLength scale (component site)) :=
    Real.continuous_sqrt.comp denomCont
  have horizontalCont : Continuous horizontal := Cylinder.horizontalMap.continuous
  have forceEq (site : surface) : force scale surface normal (pos site) =
      chosenMean surface normal (pos site) - (1 - scale) / denom site * chosenBending surface normal (pos site) -
        3 * component site / axial (pos site) := by
    have chosen := CompactRegularPatchArea.chosen_at reflected.1 (posMem site)
    simp only [force, forceAt, chosenMean, chosenBending, denom, component, chosen.1]
  have onSurface : ContinuousOn (forcingIntegrand scale surface normal speed) surface := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro site
    change ContinuousAt (fun other : surface => forcingIntegrand scale surface normal speed other.val) site
    by_cases active : pos site ∈ closure (Function.support speed ∩ inSpace surface)
    · have band := (test.2 site.val site.property active).1.2
      have horizontalPos := AngularCylinderInteriorCoordinates.horizontal_pos
        (mem_sphere_zero_iff_norm.mp site.val.property) band
      have denomPos : 0 < denom site := AxialBudgetNormalFactor.radicand_pos reflected (posMem site) scaleMem.1
      have horizontalAt : ContinuousAt (fun other => horizontal (pos other)) site :=
        (horizontalCont.comp posCont).continuousAt
      have angleAtCont : ContinuousAt (fun other => angleAt (pos other)) site :=
        (horizontalAt.norm.inv₀ horizontalPos.ne').smul horizontalAt
      have normalHorizontal : ContinuousAt (fun other => horizontal (normal (pos other))) site :=
        (horizontalCont.comp normalCont).continuousAt
      have projectionCont : ContinuousAt (fun other => sliceProjection normal (pos other)) site :=
        normalHorizontal.sub ((normalHorizontal.inner (𝕜 := ℝ) angleAtCont).smul angleAtCont)
      have forceCont : ContinuousAt (fun other => force scale surface normal (pos other)) site := by
        simp_rw [forceEq]
        exact ((meanOn.comp_continuous posCont posMem).continuousAt.sub
          ((continuousAt_const.div denomCont.continuousAt denomPos.ne').mul
            (bendOn.comp_continuous posCont posMem).continuousAt)).sub
              ((continuousAt_const.mul componentCont.continuousAt).div heightCont.continuousAt band.1.ne')
      have weightCont := AngularWeightInteriorContinuity.weight_continuousAt scaleMem.1
        (base := site) (height := fun other => axial (pos other)) band heightCont.continuousAt componentCont.continuousAt
      exact ((((horizontalAt.norm.mul projectionCont.norm).mul forceCont).mul
        (speedOn.comp_continuous posCont posMem).continuousAt).mul weightCont).div
          (lengthCont.continuousAt.pow 2) (pow_ne_zero _ (Real.sqrt_pos.mpr denomPos).ne')
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      have near : ∀ᶠ other in 𝓝 site, pos other ∉ closure (Function.support speed ∩ inSpace surface) :=
        posCont.continuousAt (isClosed_closure.isOpen_compl.mem_nhds active)
      filter_upwards [near] with other outside
      have zero : speed (pos other) = 0 := by
        by_contra nonzero
        exact outside (subset_closure ⟨nonzero, posMem other⟩)
      change speed other.val.val = 0 at zero
      simp [forcingIntegrand, zero]
  have interiorMeas : MeasurableSet (Axial.interior surface) := compact.isClosed.measurableSet.inter
    (isOpen_Ioo.preimage (axialCont.comp continuous_subtype_val)).measurableSet
  have sub : Axial.interior surface ⊆ surface := fun _ member => member.1
  have area := CompactRegularPatchArea.finite_area compact reflected.1
  exact onSurface.integrableOn_of_subset_isCompact compact interiorMeas sub ((measure_mono sub).trans_lt area).ne

end Cartan.Proof
