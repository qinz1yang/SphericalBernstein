import Cartan.Lib.FoldedWindowOrbitArea
import Cartan.Lib.FoldedWindowOrbitExcision

noncomputable section

open Set Filter Function Topology MeasureTheory Real
open scoped ContDiff InnerProductSpace ENNReal

namespace Cartan.FoldedGraphWindowCalibration

open Folded SharpContinuation FoldedCenterPreparation FoldedLogMeridianWeights FoldedLogMeridianModel
open FoldedLogOrbitPatches FoldedWindowOrbitExcision FoldedWindowOrbitArea FoldedChamberAreaWindow
open FoldedChamberAreaPath FoldedLogGraphContactGram FoldedEndpointAngularFrame

set_option maxHeartbeats 800000

abbrev strip := CylinderChamberDensity.strip

theorem valid_label {site : ℝ × ℝ} (hs : site ∈ strip) : site.2 ∈ labels :=
  ⟨by linarith [hs.2.1,Real.pi_pos],hs.2.2.le⟩

private theorem axis_smooth {param : ℝ} (hp : 0 < param) : ContDiff ℝ ∞ (axis param) := by
  have smooth : ContDiff ℝ ∞ (timeRate param) := by unfold timeRate; fun_prop (disch := intros; positivity)
  exact smooth.inv (fun time => (rate_pos hp time).ne')

private theorem radius_smooth {param : ℝ} (hp : 0 < param) : ContDiff ℝ ∞ (radius param) :=
  (contDiff_const.mul contDiff_id.neg.exp).mul (axis_smooth hp)

private theorem lift_smooth {param : ℝ} (hp : 0 < param) {angular : Field (Vec 3)} {site : ℝ × ℝ}
    (smooth : ContDiffAt ℝ ∞ (uncurry angular) site) : ContDiffAt ℝ ∞ (uncurry (lift param angular)) site :=
  FoldedLogMeridianModel.insert.contDiff.contDiffAt.comp site ((((radius_smooth hp).comp contDiff_fst).contDiffAt.smul smooth).prodMk
    ((axis_smooth hp).comp contDiff_fst).contDiffAt)

variable {data : MovingData} {param : ℝ} {rows : BandRows} (hp : 0 < param) (tube : BufferedTube data param)
    (regular : ∀ band, ContDiff ℝ ∞ (rows band)) (buffer : SectionBuffer (roundSection data rows))

include tube regular buffer in
theorem angular_data {height : Field ℝ} (smooth : ChamberSmooth height) {site : ℝ × ℝ} (hs : site ∈ strip) :
    let pts := sectionSlice (roundSection data rows)
    ContDiffAt ℝ ∞ (uncurry (ray pts height)) site ∧ ∀ᶠ arg in 𝓝 site, ‖uncurry (ray pts height) arg‖ = 1 := by
  have hood := (isOpen_univ.prod isOpen_Ioo).mem_nhds hs
  refine ⟨ray_smooth (log_slice tube regular buffer _ (valid_label hs)).1 (log_normal tube regular buffer _ (valid_label hs)).1 (smooth.contDiffAt hood),?_⟩
  exact eventually_of_mem hood (fun arg member => parallel_unit tube regular buffer arg.1 (valid_label member) (uncurry height arg))

private theorem lift_independent {angular : Field (Vec 3)} {site : ℝ × ℝ} (hp : 0 < param)
    (diff : DifferentiableAt ℝ (uncurry angular) site) (unit : ∀ᶠ arg in 𝓝 site, ‖uncurry angular arg‖ = 1)
    (dz : derivAxis 1 angular site.1 site.2 ≠ 0) : LinearIndependent ℝ (fun idx : Fin 2 => derivAxis idx (lift param angular) site.1 site.2) := by
  apply Matrix.linearIndependent_of_det_gram_ne_zero
  let vx := timeRate param site.1 • derivAxis 0 angular site.1 site.2
  let vz := derivAxis 1 angular site.1 site.2
  have schwarz := real_inner_mul_inner_self_le vx vz
  simp only [real_inner_self_eq_norm_sq] at schwarz
  have gramPos : 0 < gram param site.1 (derivAxis 0 angular site.1 site.2) vz := by
    change 0 < (1 + ‖vx‖^2)*‖vz‖^2 - ⟪vx,vz⟫_ℝ^2
    nlinarith only [schwarz,sq_pos_of_pos (norm_pos_iff.mpr (show vz ≠ 0 from dz))]
  exact (gram_det hp diff unit).trans_ne (mul_pos (sq_pos_of_pos (mul_pos (sq_pos_of_pos (radius_pos hp _)) (axis_pos hp _))) gramPos).ne'

private theorem transfer_gaps {left right : Vec 4} (eqn : left = right) (h : ∀ idx, 0 < gap right.ofLp idx) :
    ∀ idx, 0 < gap left.ofLp idx := eqn ▸ h

private theorem positive_axis (param : ℝ) (angular : Field (Vec 3)) (site : ℝ × ℝ) (hp : 0 < param) :
    0 < uncurry (lift param angular) site 2 := axis_pos hp site.1

private theorem model_gaps (hp : 0 < param) (tube : BufferedTube data param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ} (smooth : ChamberSmooth height)
    (small : ∀ time label, label ∈ labels → |height time label| ≤ 1/2^18) {site : ℝ × ℝ} (hs : site ∈ strip) :
    ∀ idx, 0 < gap (uncurry (model param (roundSection data rows) height) site).ofLp idx := by
  let beta := sectionBeta (roundSection data rows) site.1 site.2
  obtain ⟨hb,eqn⟩ := model_eq_sample hp tube buffer height site.1 (valid_label hs)
  have source := FoldedEndpointPrincipalMeridian.regular hp tube regular buffer smooth small beta site.2 ⟨hb,hs.2⟩
  exact transfer_gaps eqn source.2.2.2.2

private theorem angular_ne (tube : BufferedTube data param) (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) {height : Field ℝ} (smooth : ChamberSmooth height)
    (small : ∀ time label, label ∈ labels → |height time label| ≤ 1/2^18) {site : ℝ × ℝ} (hs : site ∈ strip) :
    derivAxis 1 (ray (sectionSlice (roundSection data rows)) height) site.1 site.2 ≠ 0 :=
  FoldedEndpointMeridianRank.cylinder_angular_ne tube regular buffer (time := site.1) (label := site.2) hs.2 smooth (small _ _ (valid_label hs))

private theorem regular_from_ray (param : ℝ) (hp : 0 < param) (angular : Field (Vec 3)) (site : ℝ × ℝ)
    (facts : ContDiffAt ℝ ∞ (uncurry angular) site ∧ ∀ᶠ arg in 𝓝 site, ‖uncurry angular arg‖ = 1)
    (unit : ‖uncurry (lift param angular) site‖ = 1) (dz : derivAxis 1 angular site.1 site.2 ≠ 0)
    (gaps : ∀ idx, 0 < gap (uncurry (lift param angular) site).ofLp idx) :
    let field := lift param angular
    ContDiffAt ℝ ∞ (uncurry field) site ∧ ‖uncurry field site‖ = 1 ∧
      LinearIndependent ℝ (fun idx : Fin 2 => derivAxis idx field site.1 site.2) ∧ 0 < uncurry field site 2 ∧ ∀ idx, 0 < gap (uncurry field site).ofLp idx :=
  ⟨lift_smooth hp facts.1,unit,lift_independent hp (facts.1.differentiableAt (by simp)) facts.2 dz,positive_axis param angular site hp,gaps⟩

include hp tube regular buffer in
theorem model_regular {height : Field ℝ} (smooth : ChamberSmooth height) (small : ∀ time label, label ∈ labels → |height time label| ≤ 1/2^18)
    {site : ℝ × ℝ} (hs : site ∈ strip) :
    let field := model param (roundSection data rows) height
    ContDiffAt ℝ ∞ (uncurry field) site ∧ ‖uncurry field site‖ = 1 ∧
      LinearIndependent ℝ (fun idx : Fin 2 => derivAxis idx field site.1 site.2) ∧ 0 < uncurry field site 2 ∧ ∀ idx, 0 < gap (uncurry field site).ofLp idx := by
  exact regular_from_ray param hp (ray (sectionSlice (roundSection data rows)) height) site (angular_data tube regular buffer smooth hs)
    (model_unit hp tube regular buffer height site ⟨trivial,valid_label hs⟩) (angular_ne tube regular buffer smooth small hs)
    (model_gaps hp tube regular buffer smooth small hs)

include hp tube regular buffer in
theorem model_sweep (dim : ℕ) {height : Field ℝ} (cont : ContinuousOn (uncurry height) signedStrip)
    (small : ∀ time label, label ∈ labels → |height time label| ≤ 1/2^18)
    (signed : ∀ time label, label ∈ labels → height time (-label) = -height time label) :
    Sweep dim (model param (roundSection data rows) height) (axis param) where
  continuous := model_continuous hp tube regular buffer cont
  unit := model_unit hp tube regular buffer height
  unique left right := site_of_common buffer hp left right (small _ _ left.2) (small _ _ right.2)
  read := read_orbit hp _ _
  mono := axis_strictMono hp
  mirror := reflected_model data rows param signed

include hp tube regular buffer in
theorem window_mass {dim : ℕ} (hd : 0 < dim) (box : Window) {height : Field ℝ} (smooth : ChamberSmooth height)
    (small : ∀ time label, label ∈ labels → |height time label| ≤ 1/2^18) :
    let field := model param (roundSection data rows) height
    area (orbits dim field box.region) < ⊤ ∧ (area (orbits dim field box.region)).toReal = MeridianAngularMass.factor dim * box.integral (density dim field) := by
  apply partition_mass hd box (fun site h => (model_regular hp tube regular buffer smooth small (box.closed_inside h)).1)
    (fun site h => (model_regular hp tube regular buffer smooth small (box.closed_inside (region_closed box h))).2)
  intro first ha second hb ne
  have firstMem := closed_signed box (region_closed box ha)
  have secondMem := closed_signed box (region_closed box hb)
  exact disjoint_left.mpr (fun point mem mem' => ne (site_of_common buffer hp firstMem secondMem (small _ _ firstMem.2) (small _ _ secondMem.2) mem mem'))

theorem path_density {dim : ℕ} (hd : 1 < dim) (baseTube : BufferedTube data (parameter dim))
    (regularRows : ∀ band, ContDiff ℝ ∞ (rows band)) (buf : SectionBuffer (roundSection data rows))
    {height : Field ℝ} (smooth : ChamberSmooth height) (test : chamberTests) (amp : ℝ) {site : ℝ × ℝ} (hs : site ∈ strip) :
    let sectionMap := roundSection data rows
    let param := parameter dim
    density dim (model param sectionMap (oddLine height test amp)) site = (√param)^5 * lineDensity param sectionMap height test amp site := by
  let sectionMap := roundSection data rows
  let moved := oddLine height test amp
  have movedSmooth := FoldedOddChamberTestPath.smooth_path smooth test amp
  have hood := (isOpen_univ.prod isOpen_Ioo).mem_nhds hs
  have facts := angular_data baseTube regularRows buf movedSmooth hs
  have gramEq := density_model hd (log_slice baseTube regularRows buf _ (valid_label hs)).1
    (log_normal baseTube regularRows buf _ (valid_label hs)).1 (movedSmooth.contDiffAt hood) facts.2
  refine gramEq.trans ?_
  dsimp only [uncurry,lineDensity,testField]
  rw [FoldedOddChamberTestPath.positive_value height test amp site.1 hs.2.1.le,
    FoldedOddChamberTestPath.positive_axis smooth test amp hs 0,FoldedOddChamberTestPath.positive_axis smooth test amp hs 1]

end Cartan.FoldedGraphWindowCalibration
