import Cartan.Spec.folded_contact_euler_normal_speed
import Cartan.Spec.folded_log_sample_regular_jet
import Cartan.Spec.folded_log_sample_jet_area
import Cartan.Spec.vertical_graph_euler_chain
import Cartan.Spec.regular_meridian_euler_projection
import Cartan.Spec.folded_sample_trace_reparametrization

namespace Cartan.Glue

open Set Filter Folded SharpContinuation FoldedContactNormalVariation ContactMeridianPullback
open PlaneParametricEulerEquation PhysicalMeridianEulerEquation
open scoped Topology

theorem folded_contact_euler_normal_speed :
    Cartan.Spec.folded_log_sample_regular_jet →
    Cartan.Spec.folded_log_sample_jet_area →
    Cartan.Spec.vertical_graph_euler_chain →
    Cartan.Spec.regular_meridian_euler_projection →
    Cartan.Spec.folded_sample_trace_reparametrization →
    Cartan.Spec.folded_contact_euler_normal_speed := by
  intro chart density chain projection transport moving dim dimBound param tube rows cap sectionMap buffer
    height smooth time label inside small
  let site : ℝ × ℝ := (time, label)
  let sample := FoldedAngularSpliceAssembly.sample param sectionMap
  let surface := graph sample height
  let velocity := deriv (sample time label) (height time label)
  let lag := contactDensity (sectionSlice sectionMap) param
  let scale := (Real.sqrt param) ^ 5
  let area := meridianArea dim
  have paramPos : 0 < param := by
    change 0 < 3 / ((dim : ℝ) - 1)
    have dimReal : (8 : ℝ) ≤ dim := by exact_mod_cast dimBound
    exact div_pos (by norm_num) (by linarith)
  have scaleNe : scale ≠ 0 := pow_ne_zero _ (Real.sqrt_pos.mpr paramPos).ne'
  obtain ⟨tubeSmooth, regular, perpendicular⟩ :=
    chart moving dim dimBound tube rows cap buffer height smooth time label inside small
  have domain : univ ×ˢ Ioo (0 : ℝ) (Real.pi / 6) ∈ 𝓝 site :=
    (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, inside⟩
  have heightSmooth : ContDiffAt ℝ 2 (Function.uncurry height) site :=
    (smooth.contDiffAt domain).of_le (by simp)
  have areaSmooth : ContDiffAt ℝ 2 area (jet (Function.uncurry surface) site) :=
    (area_regular dim (blade_nonzero regular.smooth regular.rank)).of_le (by simp)
  have localArea : ∀ᶠ base : ℝ × ℝ in 𝓝 site, ∀ angle slopeTime slopeLabel : ℝ,
      area (tubeJet sample base.1 base.2 angle slopeTime slopeLabel) =
        scale * lag base.1 base.2 angle slopeTime slopeLabel := by
    filter_upwards [domain] with base member
    exact density moving dim dimBound tube rows cap buffer base.1 base.2 member.2
  obtain ⟨value, differentiated⟩ :=
    chain sample lag area scale scaleNe height site tubeSmooth heightSmooth areaSmooth localArea
  have reg : RegularAt surface site := by simpa only [surface, sample, site, param, sectionMap] using regular
  have orth : inner ℝ velocity (surface site.1 site.2) = 0 := by
    simpa only [velocity, surface, sample, site, param, sectionMap] using perpendicular
  have projected := projection dim surface site reg velocity orth
  have transported := transport moving dim dimBound tube rows cap buffer height smooth time label inside regular velocity
  let normal := compactNormal (physicalAngularGraph param sectionMap height) (sectionBeta sectionMap time label) label
  have mass : meridianArea dim (jet (Function.uncurry surface) site) = scale * graphValue lag height time label := by
    simpa only [area, surface, site] using value
  have pairing : inner ℝ velocity (compactNormal surface site.1 site.2) * (physicalGeometry dim surface site.1 site.2).trace =
      inner ℝ velocity normal * graphTrace dim sectionMap height time label := by
    simpa only [normal, surface, site, sample, param, sectionMap] using transported
  have scaled : scale * eulerNumerator lag height time label = scale * (graphValue lag height time label *
      (inner ℝ velocity normal * graphTrace dim sectionMap height time label)) := by
    calc
      _ = -(residual area (Function.uncurry surface) site velocity) := differentiated
      _ = _ := by rw [projected, neg_neg, mass, pairing, mul_assoc]
  have numerator := mul_left_cancel₀ scaleNe scaled
  let reference := timeWeight param time / timeRate param time * Real.cos (3 * label) *
    (measureSlice (sectionSlice sectionMap) param time label).jac
  change eulerNumerator lag height time label / reference =
    graphValue lag height time label / reference * inner ℝ velocity normal * graphTrace dim sectionMap height time label
  rw [numerator]
  ring

end Cartan.Glue
