import Cartan.Spec.polar_face_euler_continuity
import Cartan.Lib.PolarFaceEulerJets
import Cartan.Lib.PolarNormalDivision

noncomputable section

open Filter
open scoped Topology

namespace Cartan.Proof

open AxialFocalWeightedEuler PolarFaceEulerJets

theorem polar_face_euler_continuity : Cartan.Spec.polar_face_euler_continuity := by
  intro order domain density mass field point openDomain inside regular even smooth heightBound
  let graph : Plane → Jet := fun base => (base, field base, slope field base)
  let flux := fun base : Plane => momentum density base (field base) (slope field base)
  have graphSmooth : ContDiffAt ℝ 1 graph point :=
    contDiffAt_id.prodMk ((smooth.of_le (by norm_num)).prodMk (slope_contDiffAt (grade := 1) smooth))
  have densitySmooth : ContDiffAt ℝ 2 density (graph point) :=
    regular.smooth point inside (field point) heightBound (slope field point)
  have fluxSmooth : ContDiffAt ℝ 1 flux point :=
    (momentum_contDiffAt (grade := 1) densitySmooth).comp point graphSmooth
  let radial := fun base => (slope (fun arg => (flux arg).1) base).1
  let angular := fun base => (slope (fun arg => (flux arg).2) base).2
  have radialCont : ContinuousAt radial point :=
    (slope_contDiffAt (grade := 0) fluxSmooth.fst).fst.continuousAt
  have angularCont : ContinuousAt angular point :=
    (slope_contDiffAt (grade := 0) fluxSmooth.snd).snd.continuousAt
  have directCont := ((direct_contDiffAt (grade := 1) densitySmooth).comp point graphSmooth).continuousAt
  have heights : ∀ᶠ base in 𝓝 point, |field base| < width :=
    smooth.continuousAt.abs.eventually_lt continuousAt_const heightBound
  have axialDrift : ContinuousAt (fun base : Plane =>
      if base.1 = 0 then radial base else (flux base).1 / base.1) point := by
    apply PolarNormalDivision.continuousAt_filled_div (ContinuousLinearMap.fst ℝ ℝ ℝ) (1, 0)
      rfl fluxSmooth.fst radialCont
    · exact slope_fst_fderiv (fluxSmooth.fst.differentiableAt (by norm_num))
    · filter_upwards [openDomain.mem_nhds inside, heights] with base inDomain short
      intro face
      have velocity : slope field base = (0, (slope field base).2) :=
        Prod.ext (slope_fst_zero even face) rfl
      change (momentum density base (field base) (slope field base)).1 = 0
      rw [velocity]
      exact regular.axial base inDomain face (field base) short _
  have focalDrift : ContinuousAt (fun base : Plane =>
      if base.2 = 0 then angular base else (flux base).2 / base.2) point := by
    apply PolarNormalDivision.continuousAt_filled_div (ContinuousLinearMap.snd ℝ ℝ ℝ) (0, 1)
      rfl fluxSmooth.snd angularCont
    · exact slope_snd_fderiv (fluxSmooth.snd.differentiableAt (by norm_num))
    · filter_upwards [openDomain.mem_nhds inside, heights] with base inDomain short
      intro face
      have velocity : slope field base = ((slope field base).1, 0) :=
        Prod.ext rfl (slope_snd_zero even face)
      change (momentum density base (field base) (slope field base)).2 = 0
      rw [velocity]
      exact regular.focal base inDomain face (field base) short _
  have massCont := (regular.continuousMass point inside).continuousAt (openDomain.mem_nhds inside)
  exact ((((radialCont.add angularCont).sub directCont).add
    ((continuousAt_const (y := (order : ℝ))).mul axialDrift)).add focalDrift).div massCont
    (regular.positive point inside).ne'

end Cartan.Proof
