import Cartan.Spec.cartan_equator_jacobi_green_identity
import Cartan.Spec.cartan_equator_borel_finite_area
import Cartan.Spec.cartan_equator_normal_extension_regular
import Cartan.Spec.cartan_equator_normal_extension_slope_sq
import Cartan.Spec.cartan_equator_patch_jacobi_eq_on
import Cartan.Spec.cartan_equator_jacobi_rotation_trace
import Cartan.Spec.cartan_equator_rotation_green_pairing

namespace Cartan.Glue

theorem cartan_equator_jacobi_green_identity :
    Cartan.Spec.cartan_equator_borel_finite_area →
    Cartan.Spec.cartan_equator_normal_extension_regular →
    Cartan.Spec.cartan_equator_normal_extension_slope_sq →
    Cartan.Spec.cartan_equator_patch_jacobi_eq_on →
    Cartan.Spec.cartan_equator_jacobi_rotation_trace →
    Cartan.Spec.cartan_equator_rotation_green_pairing →
    Cartan.Spec.cartan_equator_jacobi_green_identity := by
  intro area extension slope patchCongr rotationTrace green k speed smooth
  let base := Cartan.Round.inSpace (Cartan.Polar.equator k)
  let field := Cartan.EquatorChamber.normalExtension k speed
  let jacobi := Cartan.Polar.equatorPatchJacobi k speed
  obtain ⟨measurable, finiteArea⟩ := area k
  obtain ⟨agrees, regular⟩ := extension k speed smooth
  have fieldContinuous : ContinuousOn field base :=
    fun point member => (regular point member).continuousAt.continuousWithinAt
  have speedContinuous : ContinuousOn speed base := fieldContinuous.congr agrees.symm
  have derivativeContinuous : ContinuousOn (fderiv ℝ field) base :=
    fun point member => ((regular point member).continuousAt_fderiv (by decide)).continuousWithinAt
  refine ⟨(derivativeContinuous.norm.pow 2).sub (continuousOn_const.mul (speedContinuous.pow 2)), ?_⟩
  have patchEq := patchCongr k speed field agrees.symm
  have pairing := green k field jacobi finiteArea regular (fun point member =>
    (patchEq member).trans (rotationTrace k field point member (regular point member)))
  have integralCongr {left right : Cartan.Vec (k + 6) → ℝ} (same : Set.EqOn left right base) :
      Cartan.Polar.equatorIntegral k left = Cartan.Polar.equatorIntegral k right :=
    MeasureTheory.setIntegral_congr_fun measurable (fun point member => same ⟨point, member, rfl⟩)
  calc
    Cartan.Round.jacobiVariation (Cartan.Polar.equator k) (Cartan.Polar.equatorUnitNormal k) speed =
        -Cartan.Polar.equatorIntegral k (fun point => field point * jacobi point) :=
      congrArg Neg.neg (integralCongr (left := fun point => speed point * jacobi point)
        (fun point member => congrArg (· * jacobi point) (agrees member).symm))
    _ = Cartan.Polar.equatorIntegral k (Cartan.Polar.equatorEnergyDensity k field) := pairing.symm
    _ = Cartan.EquatorChamber.areaIntegral k (Cartan.EquatorChamber.energyDensity k speed) := by
      apply integralCongr
      intro point member
      exact congrArg₂ (· - ·) (slope k speed point member ((regular point member).differentiableAt (by decide)))
        (congrArg (fun value : ℝ => ((k : ℝ) + 4) * value ^ 2) (agrees member))

end Cartan.Glue
