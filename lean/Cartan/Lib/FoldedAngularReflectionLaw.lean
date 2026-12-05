import Cartan.Lib.FoldedTraceReflectionLaw

noncomputable section

open Set Function
open scoped InnerProductSpace

namespace Cartan.FoldedAngularReflectionLaw

open Folded FoldedCenterPreparation FoldedTraceMotion FoldedTraceReflectionLaw FoldedClosedPhysicalTrace
open FoldedClosedAngularGaps FoldedClosedVolumeRatio FoldedPhysicalTraceFrame FoldedAxialRowCoordinates
open FoldedSignedAxialSlice FoldedCompactAxialInverse FoldedPhysicalParallelCoordinates FoldedPhysicalCenterFrame
open FoldedSignedParallelCoordinates

def axisImage (motion : Mirror) (axis : ℝ) := if motion.swapAxis then -axis else axis

def action (motion : Mirror) (p : Parameter) : Parameter := (axisImage motion p.1, motion.label p.2.1, motion.sign * p.2.2)

theorem axisImage_sq (motion : Mirror) (axis : ℝ) : axisImage motion axis ^ 2 = axis ^ 2 := by
  unfold axisImage
  split_ifs <;> simp

theorem axisImage_coordinate (motion : Mirror) (param axis : ℝ) :
    coordinate param (axisImage motion axis) = axisImage motion (coordinate param axis) := by
  simp only [coordinate, denominator, axisImage_sq]
  unfold axisImage
  split_ifs <;> simp [neg_div]

theorem radial_image (motion : Mirror) (param axis : ℝ) : radial param (axisImage motion axis) = radial param axis := by
  rw [radial, radial, axisImage_coordinate, axisImage_sq]

theorem beta_image (motion : Mirror) (data : MovingData) (rows : BandRows) (axis label : ℝ) :
    sourceBetaSigned data rows (axisImage motion axis) (motion.label label) = motion.beta (sourceBetaSigned data rows axis label) := by
  have chamber : chamberLabel (motion.label label) = chamberLabel label := by
    cases motion with
    | axial => rfl
    | seam => simp [chamberLabel, Mirror.label, Mirror.swapAxis, Mirror.labelOrigin]
    | wall =>
      have eq := (FoldedSectionWallReflection.wall_phases (wall := wallLabel)
        (by rw [show 3 * wallLabel = Real.pi / 2 by unfold wallLabel; ring, Real.cos_pi_div_two]) label).1
      exact congrArg (fun arg : ℝ => Real.arcsin |arg| / 3) eq
  have src : source data rows (axisImage motion axis) (motion.label label) = source data rows axis label := by
    rw [source_chamber, source_chamber data rows axis label, axisImage_sq, chamber]
  have coef : axialFactor data rows (source data rows axis label) (motion.label label) = axialFactor data rows (source data rows axis label) label := by
    rw [← axialFactor_chamber data rows _ (motion.label label), chamber, axialFactor_chamber]
  simp only [sourceBetaSigned, sourceCos, src, coef]
  cases flag : motion.swapAxis <;> simp [axisImage, Mirror.beta, flag, neg_div, Real.arccos_neg]

def liftLinear : Vec 3 →L[ℝ] Vec 4 := LinearMap.toContinuousLinearMap
  { toFun := fun v => !₂[v 0, v 1, 0, v 2]
    map_add' := fun x y => by ext i; fin_cases i <;> simp
    map_smul' := fun s x => by ext i; fin_cases i <;> simp }

def dropLinear : Vec 4 →L[ℝ] Vec 3 := LinearMap.toContinuousLinearMap
  { toFun := FoldedSlice.nonaxial
    map_add' := fun x y => by ext i; fin_cases i <;> rfl
    map_smul' := fun s x => by ext i; fin_cases i <;> rfl }

def transform (motion : Mirror) : Vec 3 →L[ℝ] Vec 3 := dropLinear.comp (motion.linear.comp liftLinear)

theorem drop_move (motion : Mirror) (v : Vec 4) : dropLinear (motion.linear v) = transform motion (dropLinear v) := by
  cases motion <;> rfl

theorem three_invol (motion : Mirror) (v : Vec 3) : transform motion (transform motion v) = v := by
  change transform motion (dropLinear (motion.linear (liftLinear v))) = v
  rw [← drop_move, motion.invol]
  ext i; fin_cases i <;> rfl

theorem three_inner (motion : Mirror) (u v : Vec 3) : ⟪transform motion u, transform motion v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have h := motion.inner (liftLinear u) (liftLinear v)
  have zero (x : Vec 3) : motion.linear (liftLinear x) 2 = 0 := by cases motion <;> simp [Mirror.linear, Mirror.apply, flipAxis, FoldedLabelReflection.mirror, liftLinear]
  simp only [FoldedSlice.inner4, zero, show ∀ x : Vec 3, liftLinear x 2 = 0 from fun x => rfl, zero_mul, add_zero] at h
  have inner3 (x y : Vec 3) : ⟪x,y⟫_ℝ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; ring
  rw [inner3, inner3]
  exact h

theorem three_norm (motion : Mirror) (v : Vec 3) : ‖transform motion v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using three_inner motion v v

theorem packed_action (motion : Mirror) (param axis : ℝ) (v : Vec 3) :
    pack param (axisImage motion axis, transform motion v) = motion.linear (pack param (axis,v)) := by
  have same := radial_image motion param axis
  change √(1-coordinate param (axisImage motion axis)^2) = _ at same
  have h := axisImage_coordinate motion param axis
  simp only [pack, same, h]
  cases motion <;> ext i <;> fin_cases i <;> simp [transform, dropLinear, liftLinear, Mirror.linear, Mirror.apply, axisImage, Mirror.swapAxis,
    FoldedLabelReflection.mirror, flipAxis, FoldedSlice.nonaxial] <;> ring

theorem angular_image {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (motion : Mirror) {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) :
    signedAngular data rows (axisImage motion axis) (motion.label label) = transform motion (signedAngular data rows axis label) := by
  have bound' := (axisImage_sq motion axis).trans_lt bound
  have image : physicalFoot param data rows (axisImage motion axis) (motion.label label) = motion.linear (physicalFoot param data rows axis label) := by
    unfold physicalFoot
    rw [beta_image]
    exact motion.physical _ _ _ _ _
  rw [foot_is_packed positive tube rows cap buffer bound', foot_is_packed positive tube rows cap buffer bound,
    ← packed_action] at image
  have recovered := congrArg (unpack param) image
  rw [unpack_pack positive _ bound', unpack_pack positive _ bound'] at recovered
  exact congrArg Prod.snd recovered

theorem transformed_deriv (motion : Mirror) (curve : ℝ → Vec 3) (label : ℝ) :
    deriv (fun z => transform motion (curve z)) label = transform motion (deriv curve label) := by
  by_cases diff : DifferentiableAt ℝ curve label
  · exact ((transform motion).hasFDerivAt.comp_hasDerivAt label diff.hasDerivAt).deriv
  · have nd : ¬DifferentiableAt ℝ (fun z => transform motion (curve z)) label := by
      intro yes
      exact diff (by simpa only [Function.comp_def, three_invol] using (transform motion).differentiableAt.comp label yes)
    rw [deriv_zero_of_not_differentiableAt nd, deriv_zero_of_not_differentiableAt diff, map_zero]

theorem label_deriv (motion : Mirror) {next orig : ℝ → Vec 3} {weight : ℝ}
    (agreement : ∀ z, next (motion.label z) = weight • transform motion (orig z)) (z : ℝ) :
    deriv next (motion.label z) = (motion.rate 1 * weight) • transform motion (deriv orig z) := by
  have hd := congrArg (fun curve : ℝ → Vec 3 => deriv curve z) (funext agreement)
  simp only [deriv_fun_const_smul_field, transformed_deriv] at hd
  cases flag : motion.swapAxis <;> simp [Mirror.label, Mirror.rate, flag, deriv_comp_const_sub] at hd ⊢
  · exact neg_eq_iff_eq_neg.mp hd
  · exact hd

theorem cross_image (motion : Mirror) (base tangent : Vec 3) :
    crossVec (transform motion base) (motion.rate 1 • transform motion tangent) = motion.sign • transform motion (crossVec base tangent) := by
  cases motion <;> ext i <;> fin_cases i <;> simp [crossVec, cross_apply, transform, dropLinear, liftLinear, Mirror.linear, Mirror.apply,
    FoldedSlice.nonaxial, FoldedLabelReflection.mirror, flipAxis, Mirror.rate, Mirror.swapAxis, Mirror.sign] <;> ring_nf <;> norm_num <;> ring

theorem normal_image (motion : Mirror) {next orig : ℝ → Vec 3} (agree : ∀ z, next (motion.label z) = transform motion (orig z)) (z : ℝ) :
    FoldedMeridianFrenet.normal next (motion.label z) = motion.sign • transform motion (FoldedMeridianFrenet.normal orig z) := by
  have hd := label_deriv motion (weight := 1) (next := next) (orig := orig) (fun z => (agree z).trans (one_smul ℝ _).symm) z
  rw [mul_one] at hd
  simp only [FoldedMeridianFrenet.normal, agree, hd, cross_image]
  have dir (v : Vec 3) : direction (transform motion v) = transform motion (direction v) := by simp [direction, three_norm]
  have signDir (v : Vec 3) : direction (motion.sign • v) = motion.sign • direction v := by cases motion <;> simp [Mirror.sign, direction]
  rw [signDir, dir]

theorem parallel_image {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (motion : Mirror) {p : Parameter} (bound : p.1 ^ 2 < 1) :
    let points := signedAngular data rows
    parallelSlice points (action motion p).1 (action motion p).2.1 (action motion p).2.2 = transform motion (parallelSlice points p.1 p.2.1 p.2.2) := by
  let points := signedAngular data rows
  have hs := angular_image positive tube rows cap buffer motion bound
  have hn := normal_image motion hs p.2.1
  change Real.cos (motion.sign * p.2.2) • _ + Real.sin (motion.sign * p.2.2) • FoldedMeridianFrenet.normal _ _ =
    transform motion (Real.cos p.2.2 • points p.1 p.2.1 + Real.sin p.2.2 • FoldedMeridianFrenet.normal _ _)
  simp only [action] at *
  rw [hs, hn, map_add, map_smul, map_smul]
  cases motion <;> simp [Mirror.sign, points]

def packedChart (data : MovingData) (rows : BandRows) (param : ℝ) (p : Parameter) := pack param (chart (signedAngular data rows) p)

theorem chart_image {data : MovingData} {param : ℝ} (positive : 0 < param) (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (motion : Mirror) {p : Parameter} (bound : p.1 ^ 2 < 1) :
    packedChart data rows param (action motion p) = motion.linear (packedChart data rows param p) := by
  unfold packedChart chart
  rw [parallel_image positive tube rows cap buffer motion bound]
  exact packed_action _ _ _ _

end Cartan.FoldedAngularReflectionLaw
