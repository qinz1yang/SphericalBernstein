import Cartan.Spec.folded_contact_line_density_regular
import Cartan.Lib.CylinderChamberDensity
import Cartan.Lib.FoldedContactDensitySmoothEval
import Cartan.Lib.FoldedEndpointMeridianRank
import Cartan.Lib.CylinderInteriorPartialJets

noncomputable section

open Set Function
open scoped ContDiff Topology

namespace Cartan.Proof

open Folded SharpContinuation

theorem folded_contact_line_density_regular : Cartan.Spec.folded_contact_line_density_regular := by
  intro moving dim dimension param tube rows cap sectionMap buffer height chamber bound test site supported
  have dimensionReal : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have positive : 0 < param := div_pos (by norm_num) (by linarith)
  have properties := CylinderChamberDensity.test_properties test
  have inside := properties.2.2 supported
  have label : site.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) := inside.2
  have valid : site.2 ∈ labels := ⟨by linarith [label.1, Real.pi_pos], label.2.le⟩
  have heightSmooth : ContDiffAt ℝ ∞ (uncurry height) site :=
    chamber.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds inside)
  let direction := testField test
  have testSmooth : ContDiffAt ℝ ∞ (uncurry direction) site := properties.1.contDiffAt
  let points := sectionSlice sectionMap
  have regular := fun band => (cap band).1
  have position : ContDiffAt ℝ ∞ (uncurry points) site :=
    (FoldedEndpointAngularFrame.log_slice tube regular buffer site.1 valid).1
  have normal : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) site :=
    (FoldedEndpointAngularFrame.log_normal tube regular buffer site.1 valid).1
  let origin := ((0 : ℝ), site)
  let angle := fun arg : ℝ × ℝ × ℝ => uncurry height arg.2 + arg.1 * uncurry direction arg.2
  let slope := fun (axis : Fin 2) (arg : ℝ × ℝ × ℝ) => uncurry (derivAxis axis height) arg.2 +
    arg.1 * uncurry (derivAxis axis direction) arg.2
  have combine {left right : ℝ × ℝ → ℝ} (hl : ContDiffAt ℝ ∞ left site) (hr : ContDiffAt ℝ ∞ right site) :
      ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ × ℝ => left arg.2 + arg.1 * right arg.2) origin :=
    (hl.comp (f := Prod.snd) origin contDiffAt_snd).add
      (contDiffAt_fst.mul (hr.comp (f := Prod.snd) origin contDiffAt_snd))
  have angleSmooth : ContDiffAt ℝ ∞ angle origin := combine heightSmooth testSmooth
  have slopeSmooth (axis : Fin 2) : ContDiffAt ℝ ∞ (slope axis) origin :=
    combine (CylinderInteriorPartialJets.axis_regular axis (order := ∞) (by simpa using heightSmooth))
      (CylinderInteriorPartialJets.axis_regular axis (order := ∞) (by simpa using testSmooth))
  have heightDiff : DifferentiableAt ℝ (height site.1) site.2 :=
    (heightSmooth.differentiableAt (by simp)).comp (f := fun label : ℝ => (site.1, label)) site.2
      (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have inTube : |height site.1 site.2| ≤ 1 / 2 ^ 18 :=
    (bound site.1 site.2 label).trans (by norm_num)
  have tangent : FoldedContactDensitySmoothEval.angularColumn points site (angle origin) (slope 1 origin) ≠ 0 := by
    simp only [angle, slope, origin, zero_mul, add_zero, uncurry, derivAxis, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    rw [FoldedContactDensitySmoothEval.angularColumn_eq_deriv position normal heightDiff]
    exact FoldedEndpointMeridianRank.cylinder_angular_ne tube regular buffer label chamber inTube
  exact (FoldedContactDensitySmoothEval.smooth (points := points) positive (siteAt := Prod.snd)
    contDiffAt_snd angleSmooth (slopeSmooth 0) (slopeSmooth 1) position normal tangent).of_le (by decide)

end Cartan.Proof
