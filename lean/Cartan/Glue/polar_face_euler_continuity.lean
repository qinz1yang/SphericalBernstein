import Cartan.Spec.polar_face_euler_continuity
import Cartan.Spec.polar_euler_slope_regularity
import Cartan.Spec.polar_euler_graph_momentum_regularity
import Cartan.Spec.polar_euler_face_flux_vanishing
import Cartan.Spec.polar_euler_filled_normal_quotient

namespace Cartan.Glue

open AxialFocalWeightedEuler
open scoped Topology

theorem polar_face_euler_continuity :
    Cartan.Spec.polar_euler_slope_regularity → Cartan.Spec.polar_euler_graph_momentum_regularity →
    Cartan.Spec.polar_euler_face_flux_vanishing → Cartan.Spec.polar_euler_filled_normal_quotient →
    Cartan.Spec.polar_face_euler_continuity := by
  intro slopeReg momentumReg faceZeros quotientReg order domain density mass field point
    domainOpen pointIn regular evenField fieldReg inTube
  let flux (base : Plane) := momentum density base (field base) (slope field base)
  have fieldC1 : ContDiffAt ℝ 1 field point := fieldReg.of_le (by decide)
  obtain ⟨fluxReg, directCont⟩ := momentumReg density field (slope field) point
    (regular.smooth point pointIn (field point) inTube (slope field point)) fieldC1
    (slopeReg 1 field point fieldReg)
  change ContDiffAt ℝ 1 flux point at fluxReg
  have radialCont := (slopeReg 0 _ point fluxReg.fst).continuousAt.fst
  have angularCont := (slopeReg 0 _ point fluxReg.snd).continuousAt.snd
  have zeros : ∀ᶠ base in 𝓝 point,
      (base.1 = 0 → (flux base).1 = 0) ∧ (base.2 = 0 → (flux base).2 = 0) :=
    faceZeros domain density mass field point domainOpen pointIn regular evenField fieldC1 inTube
  have radialDrift := quotientReg _ point fluxReg.fst (zeros.mono fun _ hz => hz.1)
  let swap (base : Plane) : Plane := (base.2, base.1)
  have swapReg : ContDiff ℝ 1 swap := contDiff_snd.prodMk contDiff_fst
  have swapAt : ContinuousAt swap (swap point) := swapReg.continuous.continuousAt
  have swappedZeros : ∀ᶠ base in 𝓝 (swap point), base.1 = 0 → (flux (swap base)).2 = 0 :=
    (swapAt.tendsto.eventually zeros).mono fun _ hz => hz.2
  have swappedReg : ContDiffAt ℝ 1 ((fun base => (flux base).2) ∘ swap) (swap point) :=
    fluxReg.snd.comp _ swapReg.contDiffAt
  have angularDrift := (quotientReg _ (swap point) swappedReg swappedZeros).comp
    (show ContinuousAt swap point from swapReg.continuous.continuousAt)
  have orderCont : ContinuousAt (fun _ : Plane => (order : ℝ)) point := continuousAt_const
  have numerator := (((radialCont.add angularCont).sub directCont).add
    (orderCont.mul radialDrift)).add angularDrift
  exact numerator.div (regular.continuousMass.continuousAt (domainOpen.mem_nhds pointIn))
    (regular.positive point pointIn).ne'

end Cartan.Glue
