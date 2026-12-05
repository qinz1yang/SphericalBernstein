import Cartan.Lib.FoldedDoubledRayAtlas
import Cartan.Lib.FoldedSlabSpectralDistance
import Cartan.Lib.FoldedCompactChartRecovery
import Cartan.Lib.FoldedInteriorAngularChart
import Cartan.Lib.FoldedContactRegularFrame
import Cartan.Lib.FoldedLevelRayMotions

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Cartan.FoldedDoubledRaySamples

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

open AngularCylinder Folded FoldedCenterPreparation FoldedDoubledRayAtlas FoldedSignedAxialSlice
  FoldedSignedParallelCoordinates FoldedCompactChartRecovery FoldedSlabSpectralDistance

def radius (param time : ℝ) := √param * Real.sinh |time|

def compactAxis (param time : ℝ) := radius param time / √(1 + radius param time ^ 2)

theorem compactAxis_continuous (param : ℝ) : Continuous (compactAxis param) := by
  unfold compactAxis radius
  fun_prop (disch := intros; positivity)

theorem axis_square (param time : ℝ) : compactAxis param time ^ 2 =
    radius param time ^ 2 / (1 + radius param time ^ 2) := by
  rw [compactAxis, div_pow, Real.sq_sqrt (by positivity)]

theorem axis_bound (param time : ℝ) : compactAxis param time ^ 2 < 1 := by
  rw [axis_square, div_lt_one (by positivity)]
  linarith

abbrev sample (moving : MovingData) (rows : BandRows) (param time : ℝ) :=
  FoldedSquareTube.strip (signedAngular moving rows) (compactAxis param time)

theorem place_eq_motion (rotation : FoldedBindingDisk.Rotation) (vec : Vec 3) :
    place rotation vec = FoldedLevelRayMotions.rotate rotation (FoldedLevelRayMotions.insert vec) := by
  ext index
  fin_cases index <;> rfl

private theorem log_orbit (sectionMap : Field (Vec 4)) (rotation : FoldedBindingDisk.Rotation) (logq label height : ℝ) :
    FoldedSharpLevelCoordinates.orbitRay sectionMap rotation logq label height =
      place rotation (parallelSlice (sectionSlice sectionMap) logq label height) := rfl

private theorem placed_continuous {points : Field (Vec 3)} {ax : ℝ → ℝ} (axCont : Continuous ax)
    {label height : ℝ} (rotation : FoldedBindingDisk.Rotation)
    (smooth : ∀ time, ContDiffAt ℝ ∞ (chart points) (ax time,label,height)) :
    Continuous (fun time => place rotation (FoldedSquareTube.strip points (ax time) (label,height))) := by
  simp only [place_eq_motion]
  apply (FoldedLevelRayMotions.rotate rotation).continuous.comp
  apply FoldedLevelRayMotions.insert.continuous.comp
  apply continuous_iff_continuousAt.mpr
  intro time
  exact (smooth time).continuousAt.snd.comp (f := fun t : ℝ => (ax t,label,height))
    (axCont.continuousAt.prodMk continuousAt_const)

theorem source_unit (rotation : FoldedBindingDisk.Rotation) (label : ℝ) :
    ‖sourceDirection rotation label‖ = 1 := unit_direction label rotation

theorem source_ne_zero (rotation : FoldedBindingDisk.Rotation) (label : ℝ) :
    sourceDirection rotation label ≠ 0 := norm_ne_zero_iff.mp ((source_unit rotation label).trans_ne one_ne_zero)

theorem height_wide {height : ℝ} (small : |height| < 1 / 2 ^ 22) : |height| ≤ 1 / 2 ^ 18 :=
  small.le.trans (by norm_num)

variable {moving : MovingData} {param : ℝ} {rows : BandRows} {ray : RayMap}

theorem forward_sample (positive : 0 < param) (tube : BufferedTube moving param)
    (cap : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward param (roundSection moving rows) ray) (time : ℝ) {label height : ℝ}
    (valid : label ∈ SharpContinuation.labels) (small : |height| < 1 / 2 ^ 22) (rotation : FoldedBindingDisk.Rotation) :
    ray (time, sourceDirection rotation label, height) = place rotation (sample moving rows param time (label,height)) := by
  let left := fun clock : ℝ => ray (clock, sourceDirection rotation label, height)
  let right := fun clock : ℝ => place rotation (sample moving rows param clock (label,height))
  have leftCont : Continuous left := continuous_iff_continuousAt.mpr fun clock => by
    have near := (isOpen_ne_fun (continuous_fst.comp continuous_snd) continuous_const).mem_nhds
      (show (clock, sourceDirection rotation label, height) ∈ {site : ℝ × Vec 5 × ℝ | site.2.1 ≠ 0} from source_ne_zero _ _)
    exact (forward.smooth.contDiffAt near).continuousAt.comp
      (f := fun t : ℝ => (t, sourceDirection rotation label,height)) (continuousAt_id.prodMk continuousAt_const)
  have rightCont : Continuous right := placed_continuous (points := signedAngular moving rows) (label := label) (height := height)
    (compactAxis_continuous param) rotation (fun clock => (signed_chart_regular tube rows cap buffer
      (compactAxis param clock,label,height) (axis_bound param clock) valid (height_wide small)).1.self_of_nhds)
  have eqn : EqOn left right ({0}ᶜ : Set ℝ) := by
    intro clock nonzero
    have radiusPos : 0 < radius param clock := mul_pos (Real.sqrt_pos.mpr positive)
      (Real.sinh_pos_iff.mpr (abs_pos.mpr nonzero))
    let logq := Real.log (radius param clock)
    have exponential : Real.exp logq = radius param clock := Real.exp_log radiusPos
    have clockEq : |clock| = stripTime param (Real.exp logq) := by
      rw [stripTime, ite_eq_right positive.ne', exponential, radius, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr positive).ne', Real.arsinh_sinh]
    have squareEq : compactAxis param clock ^ 2 = FoldedSquareInverse.logSquare logq := by
      rw [axis_square]
      change _ = Real.exp (2 * logq) / (1 + Real.exp (2 * logq))
      rw [two_mul, Real.exp_add, exponential, pow_two]
    dsimp only [left,right,sample,FoldedSquareTube.strip]
    rw [forward.regular logq label valid rotation clock clockEq height small, log_orbit,
      parallel_at_square, squareEq, FoldedInteriorAngularChart.parallel_at_logSquare]
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) leftCont rightCont eqn) time

theorem sample_frame (tube : BufferedTube moving param) (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) (time : ℝ) {label : ℝ} (valid : label ∈ SharpContinuation.labels) :
    FoldedContactGram.Frame (signedAngular moving rows) param (compactAxis param time) label := by
  apply FoldedContactRegularFrame.of_regular (site := (compactAxis param time,label)) param
    ((signedAngular_smooth tube rows cap buffer (axis_bound param time) label).of_le (by simp)) _
    (speed_signed buffer (axis_bound param time) valid)
  have near := (isOpen_lt ((continuous_fst (X := ℝ) (Y := ℝ)).pow 2) continuous_const).mem_nhds (x := (compactAxis param time,label)) (axis_bound param time)
  filter_upwards [near] with site inside using angular_unit tube rows cap buffer inside site.2

private theorem parallel_unit {points : Field (Vec 3)} {param axis label : ℝ} (frame : FoldedContactGram.Frame points param axis label)
    (height : ℝ) : ‖parallelSlice points axis label height‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [parallelSlice,norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, frame.pointNormal]
  simp [norm_smul, Real.norm_eq_abs, frame.pointUnit, frame.normalUnit, sq_abs, add_comm]

theorem sample_unit (tube : BufferedTube moving param) (cap : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) (time : ℝ) {label : ℝ} (valid : label ∈ SharpContinuation.labels)
    (height : ℝ) (rotation : FoldedBindingDisk.Rotation) : ‖place rotation (sample moving rows param time (label,height))‖ = 1 := by
  simp only [place_eq_motion, LinearIsometry.norm_map,sample,FoldedSquareTube.strip]
  exact parallel_unit (points := signedAngular moving rows) (axis := compactAxis param time) (label := label)
    (sample_frame tube cap buffer time valid) height

end Cartan.FoldedDoubledRaySamples
