import Cartan.Lib.CompactMeridianGraphFloor
import Cartan.Lib.OuterRayPresentationChart
import Cartan.Lib.OuterRayRadialCoordinates

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.OuterPrincipalRayPairing

open Folded SharpContinuation FoldedCenterPreparation FoldedShortAngularCover FoldedGateNormalChart
open FoldedBindingContactGerms OuterRayRadialCoordinates OuterRayPresentationChart

attribute [local irreducible] AxialFaceSignedTube.chart FoldedFocalMeridianCoordinates.tubeMap
  meridianPoint roundSection

theorem lower_on_strip {size : ℕ} {data : MovingData} {rows : BandRows}
    (positive : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    {base : Set (Sphere (size+1+5))} {height : Field ℝ} {normal}
    (pres : Presentation (size+1) (roundSection data rows) base height)
    (surface : SignedHypersurface (size+1) base normal) (top : ℝ) :
    let ray := FoldedSignedSpeedRayChart.chart data rows (parameter (size+1)) (FoldedGateChamberOrientation.baseAxis size)
    ∃ lower > (0 : ℝ), ∀ time, Real.exp time < top → ∀ label ∈ Ioo 0 wall,
      lower ≤ |FoldedSignedSpeedRayChart.factor ray normal ((time,label),height time label)| := by
  let param := parameter (size+1)
  let vector := FoldedGateChamberOrientation.baseAxis size
  have unit := FoldedGateChamberOrientation.baseAxis_unit size
  let place := FoldedGateChamberOrientation.place size
  let ray := FoldedSignedSpeedRayChart.chart data rows param vector
  let chart := AxialFaceSignedTube.chart data rows param
  let field := lifted height
  let source := fun site : OuterRayRadialCoordinates.Plane => (site,field site)
  let placed := place ∘ chart ∘ source
  let width := (1 / 2^18 : ℝ)
  let box := (Icc (0:ℝ) top ×ˢ Icc (0:ℝ) wall) ×ˢ Icc (-width) width
  have compact : IsCompact box := (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have valid {point : OuterRayRadialCoordinates.Input} (member : point ∈ box) : wall - point.1.2 ∈ labels := by
    have hw : (0:ℝ) < wall := by unfold wall; positivity
    exact ⟨by change -wall ≤ _; linarith [member.1.2.2],by change _ ≤ wall; linarith [member.1.2.1]⟩
  obtain ⟨bound,_,slopes⟩ := FoldedBoundedRadiusHeight.partial_bounds_on_box positive tube rows cap buffer pres.jet top
  obtain ⟨lower,pos,estimate⟩ := CompactMeridianGraphFloor.floor compact
    (chart := chart) (fun point member => AxialFaceSignedTube.smooth positive tube cap buffer point (valid member))
    (fun point member => AxialFaceSignedTube.rank positive tube cap buffer point (valid member) (abs_le.mpr member.2)) bound
  have on_graph {site : OuterRayRadialCoordinates.Plane} (radius : 0 < site.1) (hl : (address site).2 ∈ labels) :
      placed site ∈ Round.inSpace base := by
    change meridianPoint vector (AxialFaceSignedTube.chart data rows param ((site.1,site.2),field site)) ∈ _
    rw [AxialFaceSignedTube.log_chart radius]
    exact chart_member positive tube cap buffer pres (address site) hl unit
  have at_site (site : OuterRayRadialCoordinates.Plane) (radius : site.1 ∈ Ioo 0 top) (hl : (address site).2 ∈ Ioo 0 wall) :
      lower ≤ |FoldedSignedSpeedRayChart.factor ray normal (address site,field site)| := by
    let loc := source site
    have lab := open_label hl
    have location : chart loc = FoldedFocalMeridianCoordinates.tubeMap data rows param (address site,field site) :=
      AxialFaceSignedTube.log_chart radius.1 site.2 (field site)
    have locMem : loc ∈ box := by
      have a := hl.1
      have b := hl.2
      change 0 < wall-site.2 at a
      change wall-site.2 < wall at b
      exact ⟨⟨Ioo_subset_Icc_self radius,⟨by linarith,by linarith⟩⟩,
        abs_le.mp ((pres.jet.1 (address site).1 (address site).2 lab).trans (by norm_num [width]))⟩
    obtain ⟨vec,unitVec,normalEq⟩ := normal_in_meridian positive tube cap buffer pres surface (address site).1 hl
    have atNormal : normal (placed site) = place vec := (congrArg (normal ∘ place) location).trans normalEq
    have member := on_graph radius.1 lab
    obtain ⟨patch,here⟩ := surface.closed.2.2 _ member
    have normalAt := surface.unit.2 _ _ here
    have radial : ⟪vec,chart loc⟫_ℝ = 0 := by
      rw [← place.inner_map_map, ← atNormal, real_inner_comm]
      exact (RoundVar.unitNormal_at surface.closed.2.2 surface.unit member).2
    have hs := AxialFaceSignedTube.smooth positive tube cap buffer loc lab
    obtain ⟨fieldDiff,radialD,angularD⟩ := lifted_jet pres.smoothHeight radius.1 hl
    let slope := fun vel => fderiv ℝ field site vel
    have srcDiff := (hasFDerivAt_id site).prodMk fieldDiff.hasFDerivAt
    have graphDiff := (place.toContinuousLinearMap.hasFDerivAt.comp loc (hs.differentiableAt (by simp)).hasFDerivAt).comp site srcDiff
    have near : ∀ᶠ other in 𝓝 site, placed other ∈ Round.inSpace base := by
      filter_upwards [open_sites.mem_nhds (show 0 < site.1 ∧ (address site).2 ∈ Ioo 0 wall from ⟨radius.1,hl⟩)]
        with other good using on_graph good.1 (open_label good.2)
    have perp (vel : OuterRayRadialCoordinates.Plane) : ⟪vec,fderiv ℝ chart loc (vel,slope vel)⟫_ℝ = 0 := by
      have kill := RoundPatchNormalLine.orthogonal_derivative here normalAt (sample := placed) graphDiff.differentiableAt rfl near vel
      rw [show fderiv ℝ placed site = _ from graphDiff.fderiv] at kill
      change ⟪place (fderiv ℝ chart loc (vel,slope vel)),normal (placed site)⟫_ℝ = 0 at kill
      rw [atNormal,place.inner_map_map,real_inner_comm] at kill
      exact kill
    have jet := slopes site.1 radius (address site).2 hl
    have boundF : |slope (1,0)| ≤ bound := by change |fderiv ℝ (lifted height) site (1,0)| ≤ bound; rw [radialD]; exact jet.1
    have boundS : |slope (0,1)| ≤ bound := by change |fderiv ℝ (lifted height) site (0,1)| ≤ bound; rw [angularD,abs_neg]; exact jet.2
    have lowerBound := estimate loc locMem (slope (1,0),slope (0,1)) boundF boundS vec unitVec
      (chart_unit_near positive tube cap buffer radius.1 hl (field site)) radial (perp (1,0)) (perp (0,1))
    have focus : ray (address site,field site) = placed site := congrArg place location.symm
    change lower ≤ |⟪FoldedSignedSpeedRayChart.vertical ray (address site,field site),normal (ray (address site,field site))⟫_ℝ|
    rw [focus,atNormal,show FoldedSignedSpeedRayChart.vertical ray (address site,field site) =
      place (fderiv ℝ chart loc (0,1)) from vertical_log positive tube cap buffer unit radius.1 lab (field site),
      place.inner_map_map,real_inner_comm]
    exact lowerBound
  refine ⟨lower,pos,?_⟩
  intro time upper label hl
  let site := (Real.exp time,wall-label)
  have back : address site = (time,label) := by simp [site,address]
  have hit : (address site).2 ∈ Ioo 0 wall := back.symm ▸ hl
  simpa only [lifted,field,comp_apply,back,uncurry_apply_pair] using at_site site ⟨Real.exp_pos _,upper⟩ hit

end Cartan.OuterPrincipalRayPairing
