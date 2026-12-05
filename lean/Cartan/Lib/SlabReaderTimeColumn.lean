import Cartan.Lib.SlabReaderRayJets

noncomputable section

open Set Filter Topology Real

namespace Cartan.SlabReaderTimeColumn

open AngularCylinder PresentedSlabRayFrame CoreSlabMeridianRates SlabReaderPrincipalFrame
open FoldedChamberHessianFiber FoldedSlabDistanceFrame SlabReaderRayJets

private abbrev normalSlide (points : Field (Vec 3)) (param time label angle : ℝ) :=
  let sl := measureSlice points param time label
  (-(sin angle + sl.curv 0 * cos angle)) * sl.drift * sl.length - cos angle * (dataAt points param time label).gradient

private theorem normal_time_jet {points : Field (Vec 3)} {param time label : ℝ}
    (frame : FoldedContactGram.Frame points param time label) (positive : 0 < param)
    (angle : ℝ) (rot : FoldedBindingDisk.Rotation) :
    HasDerivAt (fun arg => unitRay points arg label angle rot)
      ((timeRate param time)⁻¹ • ((-(measureSlice points param time label).speed) • (site points param time label angle rot).2 +
        normalSlide points param time label angle • along points time label rot)) time := by
  have jet := (place rot).hasFDerivAt.comp_hasDerivAt time (radial_derivative frame positive (angle + π/2))
  simp only [unitRay,normal_shift points _ label angle]
  apply jet.congr_deriv
  rw [map_smul,map_add,map_smul,map_smul,shifted_ray,map_neg,smul_neg,neg_smul]
  change _ • (_ + slideAt points param time label (angle + π/2) • _) = _ • (_ + normalSlide points param time label angle • _)
  congr 3
  simp only [slideAt,normalSlide,stretchAt,cos_add_pi_div_two,sin_add_pi_div_two]
  ring

private theorem resolve_shift (sine cosine curvature drift width gradient : ℝ)
    (unit : sine ^ 2 + cosine ^ 2 = 1) (stretch : cosine - curvature * sine ≠ 0) :
    -(sine + curvature * cosine) * drift * width - cosine * gradient =
      -gradient / (cosine - curvature * sine) + ((cosine - curvature * sine) * drift * width - sine * gradient) *
        (-(sine + curvature * cosine) / (cosine - curvature * sine)) := by
  generalize denomEq : cosine - curvature * sine = denom at stretch ⊢
  field_simp [stretch]
  rw [← denomEq]
  linear_combination -gradient * unit

set_option maxHeartbeats 1400000 in
theorem time_column {param time label angle : ℝ} {sectionMap : Field (Vec 4)} {distance : Point 6 → ℝ}
    (reader : ReadsPositive param sectionMap distance) (positive : 0 < param)
    (regular : Regular (Folded.sectionSlice sectionMap)) (radial : exp time ∈ Ioo (1/4 : ℝ) 13)
    (valid : label ∈ Ioo (0:ℝ) (π/6)) (small : |angle| < 1/2^22) (rot : FoldedBindingDisk.Rotation)
    (st : stretchAt (Folded.sectionSlice sectionMap) param time label angle 0 ≠ 0) :
    let points := Folded.sectionSlice sectionMap
    fderiv ℝ (grad distance) (site points param time label angle rot) (1,0) =
      (clockEntry points param time label angle,mixed points param time label angle • along points time label rot) := by
  let points := Folded.sectionSlice sectionMap
  let pos := site points param time label angle rot
  let normal := unitRay points time label angle rot
  let axis := along points time label rot
  let sl := measureSlice points param time label
  let gradZ := (dataAt points param time label).gradient
  let speedX := fun xx => (measureSlice points param xx label).speed
  let speedZ := fun zz => (measureSlice points param time zz).speed
  let rate := timeRate param time
  let stretch := stretchAt points param time label angle 0
  let slide := slideAt points param time label angle
  let shifted := normalSlide points param time label angle
  let crossTerm := mixed points param time label angle
  let curveTerm := bend points param time label angle 0
  let differential := fderiv ℝ (grad distance) pos
  let temporal : Point 6 := (1,0)
  let angular : Point 6 := (0,axis)
  let transverse : Point 6 := (0,normal)
  have frame := regular_frame regular param time valid
  have near := continuous_exp.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds radial)
  have jet := gradient_jet (reader time radial label valid angle small rot).1 (time_jet frame positive angle rot) rfl
    (near.mono fun xx hx => reader_gradient reader positive regular hx valid small rot) (normal_time_jet frame positive angle rot)
  change differential (rate⁻¹ • (temporal + sl.speed • transverse + slide • angular)) =
    (-deriv speedX time,rate⁻¹ • ((-sl.speed) • pos.2 + shifted • axis)) at jet
  rw [map_smul] at jet
  have ratePos : 0 < rate := by dsimp [rate,timeRate]; positivity
  have total : differential (temporal + sl.speed • transverse + slide • angular) =
      (-(rate * deriv speedX time),(-sl.speed) • pos.2 + shifted • axis) := by
    apply smul_right_injective (M := Point 6) (inv_ne_zero ratePos.ne')
    change rate⁻¹ • differential _ = rate⁻¹ • ((_, _) : Point 6)
    rw [jet]
    apply Prod.ext
    · change -(deriv speedX time) = rate⁻¹ * (-(rate * deriv speedX time))
      field_simp [ratePos.ne']
    · rfl
  have nc : differential transverse = (0,-pos.2) := normal_column reader positive regular radial valid small rot
  have ac : differential angular = (crossTerm,curveTerm • axis) := meridian_column reader positive regular radial valid small rot st
  rw [map_add,map_add,map_smul,map_smul,nc,ac] at total
  have rel : gradZ * sl.length = deriv speedZ label := div_mul_cancel₀ _ frame.positive.ne'
  have adjust : -(rate * deriv speedX time) - slide * crossTerm = clockEntry points param time label angle := by
    change -(rate * deriv speedX time) - (stretch * sl.drift * sl.length - sin angle * gradZ) * (-gradZ / stretch) =
      sl.drift * deriv speedZ label - rate * deriv speedX time - sin angle / stretch * gradZ ^ 2
    rw [← rel]; field_simp [show stretch ≠ 0 from st]; ring
  have corrected : shifted = crossTerm + slide * curveTerm :=
    resolve_shift (sin angle) (cos angle) (sl.curv 0) sl.drift sl.length gradZ (sin_sq_add_cos_sq angle) st
  apply Prod.ext
  · have first := congrArg Prod.fst total
    change (differential temporal).1 + sl.speed * 0 + slide * crossTerm = -(rate * deriv speedX time) at first
    change (differential temporal).1 = clockEntry points param time label angle
    rw [← adjust]; linarith only [first]
  · have space := congrArg Prod.snd total
    change (differential temporal).2 + sl.speed • (-pos.2) + slide • (curveTerm • axis) =
      (-sl.speed) • pos.2 + shifted • axis at space
    change (differential temporal).2 = crossTerm • axis
    rw [smul_neg,neg_smul,smul_smul,corrected,add_smul] at space
    linear_combination (norm := abel) space

end Cartan.SlabReaderTimeColumn
