import Cartan.Spec.angular_budget_density_integrable
import Cartan.Lib.AxialBudgetCurvatureData
import Cartan.Lib.AxialBudgetNormalFactor
import Cartan.Lib.CylinderLevelGradientCoordinates

noncomputable section

open Set MeasureTheory

namespace Cartan.Proof

open Round Axial AxialBudgetCurvatureData

private theorem cancel_budget_height (height curvature component : ℝ) :
    (curvature - 3 * component / height) ^ 2 * height ^ 3 =
      height * (height * curvature - 3 * component) ^ 2 := by
  by_cases face : height = 0
  · simp [face]
  · field_simp

theorem angular_budget_density_integrable : Cartan.Spec.angular_budget_density_integrable := by
  intro scale scaleMem surface normal compact reflected
  obtain ⟨normalCont, meanCont, bendCont⟩ := continuous_data reflected.1 reflected.2.1
  let component := fun pos => axial (normal pos)
  let denom := fun pos => 1 - (1 - scale) * component pos ^ 2
  let curvature := fun pos => chosenMean surface normal pos -
    (1 - scale) / denom pos * chosenBending surface normal pos
  let density := fun pos => ‖horizontal pos‖ ^ 2 / Real.sqrt (denom pos) *
    (axial pos * (axial pos * curvature pos - 3 * component pos) ^ 2)
  have heightCont : Continuous axial := (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 6)).continuous
  have componentCont : ContinuousOn component (inSpace surface) := heightCont.comp_continuousOn normalCont
  have denomCont : ContinuousOn denom (inSpace surface) :=
    continuousOn_const.sub (continuousOn_const.mul (componentCont.pow 2))
  have denomPos (pos) (hp : pos ∈ inSpace surface) : 0 < denom pos :=
    AxialBudgetNormalFactor.radicand_pos reflected hp scaleMem.1
  have curvatureCont : ContinuousOn curvature (inSpace surface) :=
    meanCont.sub ((continuousOn_const.div denomCont (fun pos hp => (denomPos pos hp).ne')).mul bendCont)
  have horizontalCont : Continuous horizontal := Cylinder.horizontalMap.continuous
  have densityCont : ContinuousOn density (inSpace surface) :=
    ((horizontalCont.norm.pow 2).continuousOn.div (Real.continuous_sqrt.comp_continuousOn denomCont)
      (fun pos hp => (Real.sqrt_pos.2 (denomPos pos hp)).ne')).mul
      (heightCont.continuousOn.mul (((heightCont.continuousOn.mul curvatureCont).sub
        (continuousOn_const.mul componentCont)).pow 2))
  have onSurface : ContinuousOn (forcingBudgetDensity scale surface normal) surface := by
    apply (densityCont.comp (f := Subtype.val) continuous_subtype_val.continuousOn
      (fun pos hp => ⟨pos, hp, rfl⟩)).congr
    intro pos hp
    have chosen := CompactRegularPatchArea.chosen_at reflected.1 (show pos.val ∈ inSpace surface from ⟨pos, hp, rfl⟩)
    have value : force scale surface normal pos.val = curvature pos.val - 3 * component pos.val / axial pos.val := by
      simp only [force, forceAt, curvature, denom, component, chosenMean, chosenBending, chosen.1]
    dsimp only [Function.comp_apply, density, forcingBudgetDensity]
    rw [value, mul_assoc, cancel_budget_height]
    rfl
  have insideMeas : MeasurableSet (Axial.interior surface) :=
    compact.isClosed.measurableSet.inter (isOpen_Ioo.preimage (heightCont.comp continuous_subtype_val)).measurableSet
  have sub : Axial.interior surface ⊆ surface := fun _ hp => hp.1
  have area := CompactRegularPatchArea.finite_area compact reflected.1
  refine ⟨onSurface.integrableOn_of_subset_isCompact compact insideMeas sub ((measure_mono sub).trans_lt area).ne, ?_⟩
  unfold forcingBudget
  apply mul_nonneg (by norm_num) (setIntegral_nonneg insideMeas ?_)
  intro point mem
  have heightPos : 0 < axial point.val := mem.2.1
  unfold normalLength
  positivity

end Cartan.Proof
