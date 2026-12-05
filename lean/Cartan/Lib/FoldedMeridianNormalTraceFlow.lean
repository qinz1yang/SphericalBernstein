import Cartan.Lib.FoldedMeridianAxisTrace
import Cartan.Lib.MeridianNormalGraphKinematics
import Cartan.Lib.RoundDisplacedTracePatch
import Cartan.Lib.MeridianProductChartMass
import Cartan.Lib.TransverseRayEstimates

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedMeridianNormalTraceFlow

open Round Angular Folded MeridianNormalGraphKinematics MeridianResidualTwoJet
open BindingTraceCoordinateJets BindingOrientedGraphTrace RoundAreaTransport NormalTube
open FoldedEndpointOrbitTangents

set_option maxHeartbeats 1400000

abbrev coords := MeridianProductChartMass.siteCoordinates

def domain : Set (Vec 2) := coords ⁻¹' (Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioo (0 : ℝ) (Real.pi / 6))

theorem domain_open : IsOpen domain := (isOpen_Ioo.prod isOpen_Ioo).preimage coords.continuous

theorem in_domain {site : ℝ × ℝ} (inside : interior site.1 site.2) : coords.symm site ∈ domain := by
  change interior (coords (coords.symm site)).1 (coords (coords.symm site)).2
  rw [coords.apply_symm_apply]; exact inside

private theorem compact_gap_smooth (idx : Fin 3) : ContDiff ℝ ∞ (fun value : Vec 4 => gap value.ofLp idx) := by
  fin_cases idx
  · change ContDiff ℝ ∞ (fun value : Vec 4 => value 0); fun_prop
  · change ContDiff ℝ ∞ (fun value : Vec 4 => value 0 + Real.sqrt 3 * value 1); fun_prop
  · change ContDiff ℝ ∞ (fun value : Vec 4 => value 0 - Real.sqrt 3 * value 1); fun_prop

theorem trace_agrees {size : ℕ} {surface : Set (Sphere (size+1+5))} {normal : Vec (size+1+6) → Vec (size+1+6)}
    {speed : Vec (size+1+6) → ℝ} (closed : ClosedSurface (size+1+4) surface)
    (smoothNormal : UnitNormal (size+1+4) (inSpace surface) normal) (smoothSpeed : SmoothAlong (size+1+4) (inSpace surface) speed)
    {vector : Vec (size+1)} (length : ‖vector‖ = 1) {chart : Vec 2 → Vec 4} {scalar : Vec 2 → ℝ}
    (smooth : ∀ site ∈ domain, ContDiffAt ℝ ∞ chart site) (scalarSmooth : ∀ site ∈ domain, ContDiffAt ℝ ∞ scalar site)
    (sphere : ∀ site ∈ domain, ‖chart site‖ = 1) (unit : ∀ site ∈ domain, ‖chartNormal chart site‖ = 1)
    {base : Vec 2} (inside : base ∈ domain) (rank : Injective (fderiv ℝ chart base))
    (axial : 0 < chart base 2) (gaps : ∀ index, 0 < gap (chart base).ofLp index)
    (aligned : normal (meridianPoint vector (chart base)) = meridianPoint vector (chartNormal chart base))
    (value : speed (meridianPoint vector (chart base)) = scalar base)
    (contains : ∀ t : ℝ, ∀ site : ℝ × ℝ, interior site.1 site.2 →
      ContainsOrbit (displace normal (fun point => t * speed point) '' inSpace surface)
        (normalMotion chart scalar (t,coords.symm site)))
    {patch : Patch (size+1+4) (size+1+6)} (here : patch.At (inSpace surface) (meridianPoint vector (chart base))) :
    ∀ᶠ t : ℝ in 𝓝 0, (physicalGeometry (size+1) (slices (slice (normalMotion chart scalar) t)) (base 0) (base 1)).trace =
      graphTrace patch.chart (normal ∘ patch.chart) (fun coord => t * speed (patch.chart coord)) patch.base := by
  let family := normalMotion chart scalar
  let place := PhysicalGraphPlacement.meridian vector length
  let point := place (chart base)
  let hgt (t : ℝ) (pos : Vec (size+1+6)) := t * speed pos
  let axisRay (t : ℝ) := normalDirection point (normal point) (hgt t point)
  have atZero : slice family 0 = chart := funext fun site => by simp [slice,family,normalMotion,normalPoint]
  have reg {arg : Parameter 2} (member : arg.2 ∈ domain) : ContDiffAt ℝ ∞ family arg :=
    contDiffAt_normalPoint ((smooth _ member).comp arg contDiffAt_snd)
      ((normal_reg (smooth _ member) (unit _ member)).comp arg contDiffAt_snd)
      (contDiffAt_fst.mul ((scalarSmooth _ member).comp arg contDiffAt_snd))
  have sliceReg (t : ℝ) {site : Vec 2} (member : site ∈ domain) : ContDiffAt ℝ ∞ (slice family t) site :=
    (reg (arg := (t,site)) member).comp (g := family) site (contDiffAt_const.prodMk contDiffAt_id)
  have regNear : ∀ᶠ arg in 𝓝 ((0:ℝ),base), ContDiffAt ℝ ∞ family arg := by
    filter_upwards [(continuous_snd.continuousAt (x := ((0:ℝ),base))).preimage_mem_nhds (domain_open.mem_nhds inside)] with arg member
    exact reg member
  have unitMotion (t : ℝ) {site : Vec 2} (member : site ∈ domain) : ‖slice family t site‖ = 1 :=
    NormalTube.norm_normalPoint (sphere _ member) (unit _ member) (perps chart site).1 _
  have linear (t : ℝ) : fderiv ℝ (slice family t) base = (fderiv ℝ family (t,base)).comp (ContinuousLinearMap.inr ℝ ℝ (Vec 2)) :=
    (((reg (arg := (t,base)) inside).differentiableAt (by simp)).hasFDerivAt.comp base (hasFDerivAt_prodMk_right (𝕜 := ℝ) t base)).fderiv
  have rankNear : ∀ᶠ t : ℝ in 𝓝 0, Injective (fderiv ℝ (slice family t) base) := by
    have mapCont : ContinuousAt (fun t : ℝ => fderiv ℝ family (t,base)) 0 :=
      ((reg (arg := ((0:ℝ),base)) inside).fderiv_right (m := ∞) (by simp)).continuousAt.comp (f := fun t : ℝ => (t,base)) (continuousAt_id.prodMk continuousAt_const)
    have slicedCont : ContinuousAt (fun t : ℝ => fderiv ℝ (slice family t) base) 0 := by
      simp_rw [linear]; exact mapCont.clm_comp continuousAt_const
    exact slicedCont.tendsto (ContinuousLinearMap.isOpen_injective.mem_nhds (atZero.symm ▸ rank))
  have along : ContinuousAt (fun t : ℝ => slice family t base) 0 :=
    (reg (arg := ((0:ℝ),base)) inside).continuousAt.comp (f := fun t : ℝ => (t,base)) (continuousAt_id.prodMk continuousAt_const)
  have axialNear := continuousAt_const.eventually_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.continuousAt.comp along)
    (show 0 < slice family 0 base 2 by rw [atZero]; exact axial)
  have gapsNear : ∀ᶠ t in 𝓝 (0:ℝ), ∀ idx, 0 < gap (slice family t base).ofLp idx := eventually_all.mpr fun idx =>
    continuousAt_const.eventually_lt ((compact_gap_smooth idx).continuous.continuousAt.comp along) (by rw [atZero]; exact gaps idx)
  have normalCont : ContinuousAt (fun t : ℝ => place (chartNormal (slice family t) base)) 0 := by
    have jetCont := (spatialJet_rate regNear).continuousAt
    have nc : ContDiffAt ℝ ∞ jetNormal (spatialJet (slice family 0) base) := by
      apply FoldedRoundSectionRegularity.direction_smooth (FoldedMeridianCofactor.area_smooth contDiffAt_fst (by fun_prop) (by fun_prop))
      rw [atZero]; exact raw_ne (unit _ inside)
    exact place.continuous.continuousAt.comp (f := fun t : ℝ => jetNormal (spatialJet (slice family t) base))
      (nc.continuousAt.comp (f := fun t : ℝ => spatialJet (slice family t) base) jetCont)
  have rayCont : ContinuousAt axisRay 0 := by dsimp [axisRay, hgt, normalDirection]; fun_prop
  have positive : ∀ᶠ t : ℝ in 𝓝 0, 0 < ⟪axisRay t, place (chartNormal (slice family t) base)⟫_ℝ := by
    apply continuousAt_const.eventually_lt (rayCont.inner normalCont)
    rw [atZero]; simp only [axisRay, hgt, zero_mul, normalDirection, Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add]
    change 0 < ⟪normal (meridianPoint vector (chart base)), place (chartNormal chart base)⟫_ℝ
    rw [aligned]; change 0 < ⟪place _, place _⟫_ℝ
    rw [place.inner_map_map, real_inner_self_eq_norm_sq, unit _ inside]; norm_num
  obtain ⟨radius,tube⟩ := exists_tubeData closed smoothNormal
  have small := eventually_small_height closed smoothNormal smoothSpeed tube.pos
  have clockReg (t : ℝ) : SmoothAlong (size+1+4) (inSpace surface) (hgt t) :=
    fun pos pat member => contDiffAt_const.mul (smoothSpeed pos pat member)
  have sampleEq (t : ℝ) : place (slice family t base) = displace normal (hgt t) point := by
    change place (Real.cos _ • chart base + Real.sin _ • chartNormal chart base) = Real.cos _ • point + Real.sin _ • normal point
    rw [map_add, map_smul, map_smul, show normal point = place (chartNormal chart base) from aligned, show hgt t point = t * scalar base from congrArg (t * ·) value]
  filter_upwards [rankNear, axialNear, gapsNear, positive, small] with t rankNow axNow gapsNow rayPos ht
  let moved : Patch (size+1+4) (size+1+6) := ⟨displace normal (hgt t) ∘ patch.chart, patch.base⟩
  have movedAt : moved.At (inSpace (graph surface normal (hgt t))) (place (slice family t base)) :=
    sampleEq t ▸ RoundDisplacedTracePatch.displaced_at tube closed smoothNormal (clockReg t) ht here
  let physical := slices (slice family t)
  let site := coords base
  have read (loc : ℝ × ℝ) : uncurry physical loc = slice family t (coords.symm loc) := rfl
  have b : coords.symm site = base := coords.symm_apply_apply _
  have chartSm : ContDiffAt ℝ ∞ (uncurry physical) site := by
    change ContDiffAt ℝ ∞ (slice family t ∘ coords.symm) site
    exact ((b.symm ▸ sliceReg t inside) : ContDiffAt ℝ ∞ (slice family t) (coords.symm site)).comp site coords.symm.contDiff.contDiffAt
  have chartRank : Injective (fderiv ℝ (uncurry physical) site) := by
    change Injective (fderiv ℝ (slice family t ∘ coords.symm) site)
    rw [fderiv_comp site (b.symm ▸ (sliceReg t inside).differentiableAt (by simp)) coords.symm.differentiableAt, ContinuousLinearEquiv.fderiv, b]
    exact rankNow.comp coords.symm.injective
  have chamber : interior site.1 site.2 := inside
  have normNear : ∀ᶠ loc in 𝓝 site, ‖uncurry physical loc‖ = 1 :=
    eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds chamber) fun loc member => unitMotion t (in_domain member)
  have location : uncurry physical site = slice family t base := (read site).trans (congrArg (slice family t) b)
  have full := FoldedMeridianAxisTrace.oriented_trace (physical := physical) (site := site) chamber (chartSm.of_le (by simp)) chartRank normNear
    (by change 0 < uncurry physical site 2; rw [location]; exact axNow)
    (by change ∀ idx, 0 < gap (uncurry physical site).ofLp idx; rw [location]; exact gapsNow) (carrier := inSpace (graph surface normal (hgt t)))
    (fun arg member => displace_image tube ▸ contains t arg member) length (location.symm ▸ movedAt)
  let orient := place (chartNormal (slice family t) base)
  have canonical : meridianPoint vector (compactNormal physical site.1 site.2) = orient := congrArg place (chartNormal_slices (sliceReg t inside))
  obtain ⟨perpendicular,meanValue⟩ := full
  rw [canonical] at perpendicular meanValue
  have rayOrth : ⟪axisRay t, place (slice family t base)⟫_ℝ = 0 := by
    have ref := smoothNormal.2 _ _ here
    have baseUnit := NormalTube.sphere_of_mem (here.1 ▸ here.locally_mem.self_of_nhds)
    have hpn : ⟪point, normal point⟫_ℝ = 0 := (congrArg (fun x => ⟪x,normal point⟫_ℝ) here.1.symm).trans ref.2.1
    rw [sampleEq]; exact (real_inner_comm ..).trans (TransverseRayEstimates.frame_inner baseUnit ref.1 hpn (hgt t point)).2
  have newNormal := FoldedMeridianAxisTrace.graphNormal_of_positive (chart := patch.chart) (frame := normal ∘ patch.chart)
    (height := hgt t ∘ patch.chart) movedAt perpendicular (by simp only [comp_apply,here.1]; exact rayOrth)
    (by simp only [comp_apply,here.1]; exact rayPos)
  change _ = mean moved.chart moved.base (graphNormal patch.chart (normal ∘ patch.chart) (hgt t ∘ patch.chart) patch.base)
  rw [newNormal]; exact meanValue.symm

end Cartan.FoldedMeridianNormalTraceFlow
