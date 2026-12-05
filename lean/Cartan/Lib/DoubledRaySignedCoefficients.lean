import Cartan.Lib.DoubledRayInvariantRadius
import Cartan.Lib.FoldedCubicNormalCoefficients
import Cartan.Lib.FoldedSignedParallelCoordinates
import Cartan.Lib.RadialStripTimeBuffer

noncomputable section

open Set Function Filter Real
open scoped ContDiff Topology

namespace Cartan.DoubledRaySignedCoefficients

set_option maxHeartbeats 1600000

open Folded FoldedCenterPreparation FoldedCubicMeridianFrame FoldedCubicNormalCoefficients
open FoldedMatrixCoefficients hiding Plane
open DoubledRayInvariantRadius FoldedSignedParallelCoordinates FoldedSignedAxialSlice

def timeSquare (param time : ℝ) := (√param * sinh time) ^ 2 / (1 + (√param * sinh time) ^ 2)

theorem timeSquare_mem (param time : ℝ) : timeSquare param time ∈ Ico (0 : ℝ) 1 := by
  unfold timeSquare
  constructor
  · positivity
  · apply (div_lt_one (by positivity)).mpr
    linarith

theorem timeSquare_smooth (param : ℝ) : ContDiff ℝ ∞ (timeSquare param) := by
  have square : ContDiff ℝ ∞ (fun time : ℝ => (√param * sinh time) ^ 2) := by fun_prop
  exact square.div (contDiff_const.add square) (fun _ => by positivity)

theorem timeSquare_log {param time logq : ℝ} (positive : 0 < param)
    (clock : |time| = AngularCylinder.stripTime param (exp logq)) :
    timeSquare param time = FoldedSquareInverse.logSquare logq := by
  have eq : |sinh time| = exp logq / √param := by
    rw [abs_sinh, clock, AngularCylinder.stripTime, ite_eq_right positive.ne', sinh_arsinh]
  have square : (√param * sinh time) ^ 2 = exp (2 * logq) := by
    rw [mul_pow, ← sq_abs (sinh time), eq, div_pow, ← Real.exp_nat_mul]
    field_simp [(sqrt_pos.mpr positive).ne']
    norm_num
    ring
  change (√param * sinh time) ^ 2 / (1 + (√param * sinh time) ^ 2) = _
  rw [square]
  rfl

def points (sectionMap : Field (Vec 4)) (param : ℝ) (time : ℝ) :=
  sliceAtSquare sectionMap (timeSquare param time)

def raw (data : MovingData) (rows : BandRows) (param : ℝ) (site : Plane) : Vec 3 :=
  let pos := (√(radius data rows (timeSquare param site.1, site.2)), site.2)
  !₂[radialCoeff data rows pos, transverseCoeff data rows pos, heightCoeff data rows pos]

theorem raw_regular {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows)) :
    ContDiffOn ℝ ∞ (raw data rows param) strip := by
  let route := fun site : Plane => (timeSquare param site.1, site.2)
  have routeSmooth : ContDiff ℝ ∞ route := ((timeSquare_smooth param).comp contDiff_fst).prodMk contDiff_snd
  have maps : MapsTo route strip domain := fun site member => ⟨timeSquare_mem param site.1, member.2⟩
  have rs := (radius_smooth tube rows cap buffer).comp routeSmooth.contDiffOn maps
  intro site member
  have inside := (radius_facts buffer (maps member)).1
  have args := ((rs site member).sqrt inside.1.ne').prodMk contDiffWithinAt_snd
  obtain ⟨hr, ht, _, hh⟩ := coeffs_at tube rows cap inside member.2
  apply (contDiffWithinAt_piLp 2).mpr
  intro index
  fin_cases index
  · exact hr.comp_contDiffWithinAt site args
  · exact ht.comp_contDiffWithinAt site args
  · exact hh.comp_contDiffWithinAt site args

private theorem projected_section (data : MovingData) (rows : BandRows) (rad label : ℝ)
    (upper : rad ≤ 1) :
    FoldedSlice.nonaxial (roundSection data rows (arcsin (√rad)) label) =
      place label !₂[radialCoeff data rows (√rad, phase label), transverseCoeff data rows (√rad, phase label),
        heightCoeff data rows (√rad, phase label)] := by
  have hs := sin_arcsin (le_trans (by norm_num : (-1 : ℝ) ≤ 0) (sqrt_nonneg rad)) (sqrt_le_one.mpr upper)
  rw [FoldedMatrixMeridianFormula.roundSection_formula]
  simp only [FoldedMatrixMeridianFormula.parameters, hs]
  rfl

private theorem slice_source (sectionMap : Field (Vec 4)) (square label : ℝ) :
    sliceAtSquare sectionMap square label = direction (FoldedSlice.nonaxial (sectionMap
      (arcsin (√(FoldedSmoothSquareInverse.sourceAt sectionMap (square, label)))) label)) := rfl

theorem points_eq {data : MovingData} {rows : BandRows} (buffer : SectionBuffer (roundSection data rows))
    (param time label : ℝ) : points (roundSection data rows) param time label =
      direction (place label (raw data rows param (time, phase label))) := by
  let square := timeSquare param time
  let rad := radius data rows (square, phase label)
  have member : (square, phase label) ∈ domain := ⟨timeSquare_mem param time, (phase_mem time label).2⟩
  have inside := (radius_facts buffer member).1
  have root : FoldedSmoothSquareInverse.sourceAt (roundSection data rows) (square, label) = rad :=
    (radius_on_label data rows square label).symm
  change sliceAtSquare (roundSection data rows) square label = _
  rw [slice_source, root]
  exact congrArg direction (projected_section data rows rad label inside.2)

theorem angular_unit_at {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (time label : ℝ) : ‖points (roundSection data rows) param time label‖ = 1 := by
  have inside := timeSquare_mem param time
  have eqn := sq_sqrt inside.1
  simpa only [points, signedAngular, eqn] using angular_unit tube rows cap buffer (eqn.trans_lt inside.2) label

theorem normal_unit_at {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (time : ℝ) {label : ℝ} (valid : label ∈ SharpContinuation.labels) :
    ‖sliceNormal (points (roundSection data rows) param) time label‖ = 1 := by
  let curve := points (roundSection data rows) param time
  have inside := timeSquare_mem param time
  have eqn := sq_sqrt inside.1
  have same : signedAngular data rows (√(timeSquare param time)) = curve := by
    funext angle
    simp only [signedAngular, eqn, points, curve]
  have unit (arg : ℝ) : ‖curve arg‖ = 1 := angular_unit_at tube rows cap buffer time arg
  have speed := speed_signed buffer (eqn.trans_lt inside.2) valid
  rw [same] at speed
  have differentiable : DifferentiableAt ℝ curve label := by
    by_contra failure
    exact speed (deriv_zero_of_not_differentiableAt failure)
  change ‖direction (crossVec (curve label) (deriv curve label))‖ = 1
  exact norm_smul_inv_norm (𝕜 := ℝ) (FoldedMeridianFrenet.cross_ne_zero (unit label)
    (FoldedMeridianFrenet.perp_unit_of_germ differentiable (Eventually.of_forall unit)) speed)

theorem exists_coefficients {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows)) :
    ∃ center normal : Plane → Vec 3, ContDiffOn ℝ ∞ center strip ∧ ContDiffOn ℝ ∞ normal strip ∧
      ∀ time label, place label (center (time, phase label)) = points (roundSection data rows) param time label ∧
        place label (normal (time, phase label)) = sliceNormal (points (roundSection data rows) param) time label := by
  let curve := points (roundSection data rows) param
  let field := raw data rows param
  let center := fun site : Plane => normalize site.2 (field site)
  have placed (time label : ℝ) : place label (center (time, phase label)) = curve time label :=
    (place_normalize label _).trans (points_eq buffer param time label).symm
  have cs : ContDiffOn ℝ ∞ center strip := by
    apply normalize_smooth (raw_regular tube rows cap buffer)
    rintro ⟨time, value⟩ member
    obtain ⟨label, _, rfl⟩ := exists_phase member.2
    apply positive_of_direction
    rw [← points_eq buffer]
    exact angular_unit_at tube rows cap buffer time label
  let crossField := fun site : Plane => normalRaw site.2 (center site) (slope center site)
  let normal := fun site : Plane => normalize site.2 (crossField site)
  have cross (time label : ℝ) : crossVec (curve time label) (deriv (curve time) label) =
      place label (crossField (time, phase label)) := by simpa only [placed] using cross_eq cs time label
  have ns : ContDiffOn ℝ ∞ normal strip := by
    apply normalize_smooth (FoldedCubicNormalCoefficients.raw_smooth cs)
    rintro ⟨time, value⟩ member
    obtain ⟨label, valid, rfl⟩ := exists_phase member.2
    apply positive_of_direction
    change ‖direction (place label (crossField (time, phase label)))‖ = 1
    rw [← cross]
    exact normal_unit_at tube rows cap buffer time valid
  refine ⟨center, normal, cs, ns, fun time label => ⟨placed time label, ?_⟩⟩
  change place label (normalize _ _) = direction (crossVec (curve time label) (deriv (curve time) label))
  rw [place_normalize, cross]

end Cartan.DoubledRaySignedCoefficients
