import Cartan.Lib.FoldedSignedSpeedRayChart
import Cartan.Lib.SphericalPatchRayPairing
import Cartan.Lib.SlabMeridianConormal

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Cartan.FoldedSignedSpeedRayDivision

open Folded SharpContinuation FoldedCenterPreparation FoldedGateNormalChart
open FoldedSignedSpeedRayChart FoldedFocalMeridianCoordinates

attribute [local irreducible] tubeMap meridianPoint

theorem factor_ne_on_half {size : ℕ} {data : MovingData} {rows : BandRows}
    (positive : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    {height force phase map} (solution : Solution (size+1) (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter (size+1)) (roundSection data rows) height) {normal}
    (hyp : SignedHypersurface (size+1) (range map) normal) (time label : ℝ)
    (half : label ∈ Icc 0 (Real.pi/6)) :
    let ray := chart data rows (parameter (size+1)) (Round.axis (0 : Fin (size+1)))
    factor ray normal (graphSite height (time,label)) ≠ 0 := by
  let axis := Round.axis (0 : Fin (size+1))
  have unit : ‖axis‖ = 1 := by simp [axis,Round.axis]
  let ray := chart data rows (parameter (size+1)) axis
  let site := (time,label)
  let amount := height time label
  let source := (site,amount)
  have valid : label ∈ labels := ⟨by linarith [half.1,Real.pi_pos], half.2⟩
  have member : ray source ∈ Round.inSpace (range map) := chart_mem positive tube cap buffer solution unit site valid
  obtain ⟨patch,here⟩ := hyp.closed.2.2 _ member
  obtain ⟨equation,smooth,vanish,transverse⟩ := SlabMeridianConormal.transverse_equation positive tube cap buffer solution gate time half
  change ContDiffAt ℝ ∞ equation (ray source) at smooth
  change fderiv ℝ (equation ∘ ray) source (0,1) ≠ 0 at transverse
  have rayDiff : DifferentiableAt ℝ ray source := (chart_smooth positive tube cap buffer unit source valid).differentiableAt (by simp)
  have eqDiff := smooth.differentiableAt (by simp)
  rw [fderiv_comp source eqDiff rayDiff] at transverse
  have rate := vertical_rate rayDiff
  have same : (fun angle : ℝ => ⟪ray (site,angle),ray (site,angle)⟫_ℝ) = fun _ => (1 : ℝ) := by
    funext angle
    rw [real_inner_self_eq_norm_sq, show ‖ray (site,angle)‖ = 1 from chart_unit positive tube cap buffer unit site valid angle, one_pow]
  have derivative := rate.inner ℝ rate
  have radial : ⟪vertical ray source,ray source⟫_ℝ = 0 := by
    have constRate : HasDerivAt (fun angle : ℝ => ⟪ray (site,angle),ray (site,angle)⟫_ℝ) 0 amount := by
      rw [same]; exact hasDerivAt_const _ _
    have equal := derivative.unique constRate
    change ⟪ray source,vertical ray source⟫_ℝ + ⟪vertical ray source,ray source⟫_ℝ = 0 at equal
    linarith only [equal, real_inner_comm (ray source) (vertical ray source)]
  exact SphericalPatchRayPairing.pairing_ne here (hyp.unit.2 _ _ here) radial eqDiff vanish transverse

def quotient {amb : ℕ} (ray : Input → Vec amb) (height : Field ℝ) (normal : Vec amb → Vec amb)
    (speed : Vec amb → ℝ) : Field ℝ := fun time label =>
  let source := graphSite height (time,label)
  speed (ray source) / factor ray normal source

theorem quotient_regular {dim : ℕ} {surface : Set (Sphere (dim+5))} {height : Field ℝ}
    {normal : Vec (dim+6) → Vec (dim+6)} {speed : Vec (dim+6) → ℝ} {ray : Input → Vec (dim+6)}
    (hyp : SignedHypersurface dim surface normal) (physical : Round.SmoothAlong (dim+4) (Round.inSpace surface) speed)
    (cont : ContinuousOn (uncurry height) (univ ×ˢ labels)) (smooth : ChamberSmooth height)
    (chartReg : ∀ site : Site, site.2 ∈ labels → ContDiffAt ℝ ∞ ray (graphSite height site))
    (member : ∀ site : Site, site.2 ∈ labels → ray (graphSite height site) ∈ Round.inSpace surface)
    (nonzero : ∀ site : Site, site.2 ∈ labels → factor ray normal (graphSite height site) ≠ 0) :
    ChamberSmooth (quotient ray height normal speed) ∧
      ContinuousOn (uncurry (quotient ray height normal speed)) (univ ×ˢ labels) := by
  let strip : Set Site := univ ×ˢ labels
  let chamber : Set Site := univ ×ˢ Ioo (0 : ℝ) (Real.pi/6)
  let graph := graphSite height
  let position := ray ∘ graph
  let velocity := vertical ray ∘ graph
  have sub : chamber ⊆ strip := fun site hit => ⟨trivial, by linarith [hit.2.1,Real.pi_pos],hit.2.2.le⟩
  have maps : MapsTo position strip (Round.inSpace surface) := fun site hit => member site hit.2
  have speedReg := SphericalPatchRayPairing.smoothOn_of_smoothAlong hyp.closed.2.2 physical
  have normalReg := SphericalPatchRayPairing.smoothOn_of_smoothAlong hyp.closed.2.2 hyp.unit.1
  have graphS : ContDiffOn ℝ ∞ graph chamber := contDiffOn_id.prodMk smooth
  have graphC : ContinuousOn graph strip := continuousOn_id.prodMk cont
  have posS : ContDiffOn ℝ ∞ position chamber := fun site hit =>
    (chartReg site (sub hit).2).comp_contDiffWithinAt site (graphS site hit)
  have posC : ContinuousOn position strip := fun site hit =>
    (chartReg site hit.2).continuousAt.comp_continuousWithinAt (graphC site hit)
  have velS : ContDiffOn ℝ ∞ velocity chamber := fun site hit =>
    (vertical_smooth (chartReg site (sub hit).2)).comp_contDiffWithinAt site (graphS site hit)
  have velC : ContinuousOn velocity strip := fun site hit =>
    (vertical_smooth (chartReg site hit.2)).continuousAt.comp_continuousWithinAt (graphC site hit)
  exact ⟨(speedReg.comp posS (maps.mono_left sub)).div (velS.inner ℝ (normalReg.comp posS (maps.mono_left sub)))
      (fun site hit => nonzero site (sub hit).2),
    (speedReg.continuousOn.comp posC maps).div (velC.inner (normalReg.continuousOn.comp posC maps))
      (fun site hit => nonzero site hit.2)⟩

end Cartan.FoldedSignedSpeedRayDivision
