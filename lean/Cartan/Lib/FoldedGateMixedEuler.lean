import Cartan.Lib.FoldedContactEulerTesting
import Cartan.Lib.FoldedGateJacobiTesting
import Cartan.Lib.FoldedContactDensitySmoothEval
import Cartan.Lib.FoldedEndpointMeridianRank

noncomputable section

open Set Filter Topology Function MeasureTheory
open scoped ContDiff

namespace Cartan.FoldedGateMixedEuler

open Folded SharpContinuation FoldedContactEulerTesting FoldedContactTestIntegral FoldedGateJacobiTesting
open PlaneParametricEulerEquation FoldedCenterPreparation

set_option maxHeartbeats 950000

local notation "fieldJet" => FoldedContactEulerTesting.coordinates

theorem affine_smooth {height speed : Field ℝ} (hh : ChamberSmooth height) (hw : ChamberSmooth speed) (amp : ℝ) :
    ChamberSmooth (height + amp • speed) := hh.add (hw.const_smul amp)

theorem coordinates_affine {height speed : Field ℝ} {site : Site}
    (hh : DifferentiableAt ℝ (uncurry height) site) (hw : DifferentiableAt ℝ (uncurry speed) site) (amp : ℝ) :
    fieldJet (height + amp • speed) site = fieldJet height site + amp • fieldJet speed site := by
  have diff : DifferentiableAt ℝ (uncurry (height + amp • speed)) site := hh.add (hw.const_smul amp)
  have derivative : fderiv ℝ (uncurry (height + amp • speed)) site =
      fderiv ℝ (uncurry height) site + amp • fderiv ℝ (uncurry speed) site :=
    (hh.hasFDerivAt.add (hw.hasFDerivAt.const_smul amp)).fderiv
  simp only [FoldedContactEulerTesting.coordinates, PhysicalChamberJets.axis_eq_fderiv diff, PhysicalChamberJets.axis_eq_fderiv hh,
    PhysicalChamberJets.axis_eq_fderiv hw, derivative]
  rfl

theorem lagrangian_regular {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) {site : Site} (inside : site ∈ strip)
    (small : |height site.1 site.2| ≤ 1/2^18) :
    ContDiffAt ℝ ∞ (lagrangian (sectionSlice (roundSection data rows)) param) (site, fieldJet height site) := by
  let points := sectionSlice (roundSection data rows)
  have valid : site.2 ∈ labels := ⟨by linarith [inside.2.1, Real.pi_pos], inside.2.2.le⟩
  have ps := (FoldedEndpointAngularFrame.log_slice tube regular buffer site.1 valid).1
  have ns := (FoldedEndpointAngularFrame.log_normal tube regular buffer site.1 valid).1
  have hs := smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)
  have hd : DifferentiableAt ℝ (height site.1) site.2 := (hs.differentiableAt (by simp)).comp
    (f := fun label => (site.1, label)) site.2 (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have nonzero : FoldedContactDensitySmoothEval.angularColumn points site (height site.1 site.2)
      (derivAxis 1 height site.1 site.2) ≠ 0 := by
    change FoldedContactDensitySmoothEval.angularColumn points site (height site.1 site.2) (deriv (height site.1) site.2) ≠ 0
    rw [FoldedContactDensitySmoothEval.angularColumn_eq_deriv ps ns hd]
    exact FoldedEndpointMeridianRank.cylinder_angular_ne tube regular buffer inside.2 smooth small
  exact FoldedContactDensitySmoothEval.smooth (points := points) positive (siteAt := Prod.fst)
    contDiffAt_fst (contDiffAt_snd.fst) (contDiffAt_snd.snd.fst) (contDiffAt_snd.snd.snd) ps ns nonzero

private theorem tangent_family {joint : ℝ × Site → ℝ} {origin : ℝ × Site} (index : Fin 2)
    (smooth : ContDiffAt ℝ ∞ joint origin) :
    ContDiffAt ℝ ∞ (fun point : ℝ × Site => tangent (fun loc => joint (point.1, loc)) index point.2) origin := by
  apply ((smooth.fderiv_right (m := ∞) (by simp)).clm_apply
    (contDiffAt_const (c := ((0 : ℝ), PhysicalChamberJets.axis index)))).congr_of_eventuallyEq
  filter_upwards [(smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by decide)] with point hpoint
  exact congrArg (fun linear : Site →L[ℝ] ℝ => linear (PhysicalChamberJets.axis index))
    (((hpoint.differentiableAt one_ne_zero).hasFDerivAt.comp point.2 (hasFDerivAt_prodMk_right point.1 point.2)).fderiv)

theorem euler_family_smooth {lag : Site × ScalarJet → ℝ} {height speed : Field ℝ} {site : Site}
    (inside : site ∈ strip) (hh : ChamberSmooth height) (hw : ChamberSmooth speed)
    (smooth : ContDiffAt ℝ ∞ lag (site, fieldJet height site)) :
    ContDiffAt ℝ ∞ (fun point : ℝ × Site => euler lag (height + point.1 • speed) point.2) (0,site) := by
  let origin := ((0 : ℝ), site)
  let moved := fun point : ℝ × Site => fieldJet (height + point.1 • speed) point.2
  have hood := (isOpen_univ.prod isOpen_Ioo).mem_nhds inside
  have jet (field : Field ℝ) (hf : ChamberSmooth field) :
      ContDiffAt ℝ ∞ (fun point : ℝ × Site => fieldJet field point.2) origin :=
    (coordinates_regular (hf.contDiffAt hood)).comp (f := Prod.snd) origin contDiffAt_snd
  have movedSmooth : ContDiffAt ℝ ∞ moved origin := by
    apply ((jet height hh).add (contDiffAt_fst.smul (jet speed hw))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt (x := origin) hood] with point hp
    have hl := (isOpen_univ.prod isOpen_Ioo).mem_nhds hp
    exact coordinates_affine ((hh.contDiffAt hl).differentiableAt (by simp)) ((hw.contDiffAt hl).differentiableAt (by simp)) _
  have base : (site, moved origin) = (site, fieldJet height site) := by simp [moved, origin]
  have smooth' : ContDiffAt ℝ ∞ lag (site, moved origin) := base ▸ smooth
  have regular (velocity : ScalarJet) : ContDiffAt ℝ ∞
      (fun point : ℝ × Site => momentum lag (height + point.1 • speed) velocity point.2) origin :=
    ((smooth'.fderiv_right (m := ∞) (by simp)).comp origin (contDiffAt_snd.prodMk movedSmooth)).clm_apply
      (contDiffAt_const (c := ((0 : Site), velocity)))
  exact ((regular (1,0,0)).sub (tangent_family 0 (regular (0,1,0)))).sub (tangent_family 1 (regular (0,0,1)))

def eulerRate (param : ℝ) (sectionMap : Field (Vec 4)) (height speed : Field ℝ) (site : Site) :=
  deriv (fun amp : ℝ => euler (lagrangian (sectionSlice sectionMap) param) (height + amp • speed) site) 0

theorem areaPairing_eq {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))
    {height speed : Field ℝ} (hh : ChamberSmooth height) (hw : ChamberSmooth speed)
    (bound : ∀ time label, label ∈ labels → |height time label| ≤ 1/2^23) (test : chamberTests) :
    areaPairing param (roundSection data rows) height speed test = chamber (fun site =>
      3 * (test.val site * eulerRate param (roundSection data rows) height speed site)) := by
  let sectionMap := roundSection data rows
  let lag := lagrangian (sectionSlice sectionMap) param
  let carrier := tsupport test.val
  let moved := fun amp : ℝ => height + amp • speed
  let density := fun point : ℝ × Site => 3 * (test.val point.2 * euler lag (moved point.1) point.2)
  have facts := CylinderChamberDensity.test_properties test
  have compact : IsCompact carrier := facts.2.1
  have valid {site : Site} (hs : site ∈ carrier) : site.2 ∈ labels := ⟨by linarith [(facts.2.2 hs).2.1, Real.pi_pos], (facts.2.2 hs).2.2.le⟩
  have smooth (site : Site) (hs : site ∈ carrier) := euler_family_smooth (facts.2.2 hs) hh hw
    (lagrangian_regular positive tube regular buffer hh (facts.2.2 hs) ((bound _ _ (valid hs)).trans (by norm_num)))
  have law := FoldedGateCompactTestDerivative.hasDerivAt_chamber test (density := density)
    (rate := fun site => 3 * (test.val site * eulerRate param sectionMap height speed site))
    (fun site hs => (contDiffAt_const.mul ((facts.1.contDiffAt.comp (f := Prod.snd) _ contDiffAt_snd).mul (smooth site hs))).of_le (by simp))
    (fun amp site out => by simp [density, image_eq_zero_of_notMem_tsupport out])
    (fun site hs => (((smooth site hs).comp (f := fun amp : ℝ => (amp,site)) 0
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasDerivAt.const_mul (test.val site)).const_mul 3)
    (fun site out => by simp [image_eq_zero_of_notMem_tsupport out])
  have cont (site) (hs : site ∈ carrier) : ContinuousAt (fun p : ℝ × Site => uncurry (moved p.1) p.2) (0,site) := by
    have hl := (isOpen_univ.prod isOpen_Ioo).mem_nhds (facts.2.2 hs)
    exact ((hh.contDiffAt hl).continuousAt.comp (x := ((0 : ℝ),site)) (f := Prod.snd) continuousAt_snd).add
      (continuousAt_fst.mul ((hw.contDiffAt hl).continuousAt.comp (x := ((0 : ℝ),site)) (f := Prod.snd) continuousAt_snd))
  have hood : {p : ℝ × Site | |uncurry (moved p.1) p.2| < 1/2^18} ∈ 𝓝 (0 : ℝ) ×ˢ 𝓝ˢ carrier := by
    apply compact.mem_prod_nhdsSet_of_forall
    intro site hs
    rw [← nhds_prod_eq]
    apply (cont site hs).abs.eventually_lt continuousAt_const
    simpa [moved, uncurry] using (bound _ _ (valid hs)).trans_lt (by norm_num : (1:ℝ)/2^23 < 1/2^18)
  obtain ⟨amps, near, sites, nearSites, sub⟩ := Filter.mem_prod_iff.mp hood
  apply HasDerivAt.deriv
  apply law.congr_of_eventuallyEq
  filter_upwards [near] with amp ht
  apply firstVariation_euler
  · intro site hs
    exact (affine_smooth hh hw amp).contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds (facts.2.2 hs))
  · intro site hs
    exact lagrangian_regular positive tube regular buffer (affine_smooth hh hw amp) (facts.2.2 hs)
      (le_of_lt (@sub (amp,site) ⟨ht, subset_of_mem_nhdsSet nearSites hs⟩))

end Cartan.FoldedGateMixedEuler
