import Cartan.Lib.FoldedBindingSourceLoad
import Cartan.Lib.FoldedHessianMeridianJet
import Cartan.Lib.SquareRoundSpatialModel
import Cartan.Lib.FoldedRadialRowCollars
import Cartan.Lib.FoldedBufferRadialRecovery

noncomputable section

open Set Filter Function
open scoped Topology

namespace Cartan.FoldedSourceDensityCollars

open Folded FoldedCenterPreparation FoldedRadialRowCollars FoldedBindingSourceLoad

theorem density_congr {first second : Field (Vec 4)} {site : ℝ × ℝ}
    (same : uncurry first =ᶠ[𝓝 site] uncurry second) (dim : ℕ) :
    density dim first site.1 site.2 = density dim second site.1 site.2 := by
  let p := dilatedSection (SharpContinuation.parameter dim) first
  let q := dilatedSection (SharpContinuation.parameter dim) second
  have eqn : uncurry p =ᶠ[𝓝 site] uncurry q := by
    filter_upwards [same] with arg agree
    change first arg.1 arg.2 = second arg.1 arg.2 at agree
    simp only [uncurry, p, q, dilatedSection, agree]
  have sameVel := FoldedHessianMeridianJet.axis_germ eqn
  have pos : p site.1 site.2 = q site.1 site.2 := eqn.self_of_nhds
  have vel (i : Fin 2) : derivAxis i p site.1 site.2 = derivAxis i q site.1 site.2 := (sameVel i).self_of_nhds
  have acc (i j : Fin 2) : derivAxis i (derivAxis j p) site.1 site.2 = derivAxis i (derivAxis j q) site.1 site.2 :=
    (FoldedHessianMeridianJet.axis_germ (sameVel j) i).self_of_nhds
  change √(1 - p site.1 site.2 2 ^ 2) * (physicalGeometry dim p site.1 site.2).trace =
    √(1 - q site.1 site.2 2 ^ 2) * (physicalGeometry dim q site.1 site.2).trace
  simp only [physicalGeometry, compactNormal, pos, vel, acc]

theorem cap_density {data : MovingData} {original rows : BandRows} (caps : SmoothCapRows original rows)
    {site : ℝ × ℝ} (cap : InCap (Real.sin site.1 ^ 2)) (dim : ℕ) :
    density dim (roundSection data rows) site.1 site.2 = density dim (roundSection data original) site.1 site.2 := by
  have radial : ContinuousAt (fun arg : ℝ × ℝ => Real.sin arg.1 ^ 2) site := by fun_prop
  have cont := (native_closed_continuous (FoldedBufferRadialRecovery.radius_mem site.1)).comp
    (f := fun arg : ℝ × ℝ => Real.sin arg.1 ^ 2) radial
  have near : ∀ᶠ arg : ℝ × ℝ in 𝓝 site, InCap (Real.sin arg.1 ^ 2) := by
    rcases cap with low | high
    · exact (cont.eventually_lt continuousAt_const low).mono fun _ mem => Or.inl mem
    · exact (continuousAt_const.eventually_lt cont high).mono fun _ mem => Or.inr mem
  apply density_congr _ dim
  filter_upwards [near] with arg inside
  exact SquareRoundSpatialModel.round_congr _ _ (fun band => (caps band).2 _
    (native_closed_mem (FoldedBufferRadialRecovery.radius_mem arg.1)) (inside.imp LT.lt.le LT.lt.le))

end Cartan.FoldedSourceDensityCollars
