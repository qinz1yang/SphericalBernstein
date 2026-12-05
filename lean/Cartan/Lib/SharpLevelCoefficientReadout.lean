import Cartan.Lib.SharpLevelSignedRayJets
import Cartan.Lib.SharpLevelMixedContraction

noncomputable section

open Set Filter Topology Real
open scoped ContDiff InnerProductSpace

namespace Cartan.SharpLevelCoefficientReadout

open AngularCylinder SharpLevelSignedRayJets SharpLevelMixedContraction
open PresentedSlabRayFrame SlabPresentedOrbitEntries FoldedContactGram CoreSlabMeridianRates

private theorem contraction_algebra (curv : Fin 4 → ℝ) (speed gradient sign angle : ℝ)
    (signSq : sign ^ 2 = 1) (small : narrow angle)
    (nonzero : ∀ idx, cos angle - curv idx * sin angle ≠ 0) :
    let stretch := fun idx => cos angle - curv idx * sin angle
    let shape := fun idx => (sin angle + curv idx * cos angle) / stretch idx
    4 + (∑ idx : Fin 4, (shape idx * curv idx +
        cos angle / (1 + (-sign * speed) ^ 2) * (if idx = 0 then -sign * gradient / stretch 0 else 0) *
          (if idx = 0 then -sign * gradient else 0))) =
      (∑ idx : Fin 4, (1 + curv idx ^ 2) / (1 - curv idx * tan angle)) +
        gradient ^ 2 / ((1 + speed ^ 2) * (1 - curv 0 * tan angle)) := by
  intro stretch shape
  have cosine : cos angle ≠ 0 := (cos_pos_of_mem_Ioo (abs_lt.mp (small.trans
    (by linarith [pi_gt_three] : (1 / 2 ^ 22 : ℝ) < π / 2)))).ne'
  have denom (idx : Fin 4) : 1 - curv idx * tan angle = stretch idx / cos angle := by
    rw [tan_eq_sin_div_cos]; dsimp [stretch]; field_simp
  have shapeId (idx : Fin 4) : (1 + curv idx ^ 2) / (1 - curv idx * tan angle) = 1 + shape idx * curv idx := by
    have st : stretch idx ≠ 0 := nonzero idx
    rw [denom,div_div_eq_mul_div]
    dsimp only [shape]
    field_simp [st]
    dsimp only [stretch]
    ring
  have sq : (-sign * speed) ^ 2 = speed ^ 2 := by rw [mul_pow,neg_sq,signSq,one_mul]
  have speedId : cos angle / (1 + speed ^ 2) * (-sign * gradient / stretch 0) * (-sign * gradient) =
      gradient ^ 2 / ((1 + speed ^ 2) * (1 - curv 0 * tan angle)) := by
    rw [denom]
    have st : stretch 0 ≠ 0 := nonzero 0
    have nz : 1 + speed ^ 2 ≠ 0 := by positivity
    field_simp [st,cosine,nz]
    linear_combination gradient ^ 2 * signSq
  rw [sq,← speedId]
  norm_num [shapeId,Fin.sum_univ_four]; ring

private theorem gradient_jet {points : Field (Vec 3)} {param sign logq label angle : ℝ} {field : Point 6 → ℝ}
    (reads : Reads points param sign field) (geometry : Geometry points param) (positive : 0 < param)
    (signSq : sign ^ 2 = 1) (valid : label ∈ chamber) (small : narrow angle) (rot : Rotation) (index : Fin 4) :
    let axis := axes points logq label rot index
    fderiv ℝ (grad field) (sample points param sign logq label angle rot) (0,axis) =
      (if index = 0 then speedEntry points param sign logq label angle else 0,
        -curvatureAt points param logq label angle index • axis) := by
  refine Fin.cases ?_ (fun pole => ?_) index
  · simpa only [axes,Fin.cons_zero,ite_true] using meridian_jet reads geometry positive signSq valid small rot
  · simpa only [axes,Fin.cons_succ,ite_eq_right (Fin.succ_ne_zero pole)] using
      orbit_jet reads geometry positive signSq valid small rot pole

theorem coefficient {points : Field (Vec 3)} {param sign logq label angle : ℝ} {current center reference : Point 6 → ℝ}
    {prefactor : ℝ → ℝ} (weightEq : prefactor angle = if angle = 0 then 1 else tan angle / angle)
    (reads : Reads points param sign current) (refReads : Reads points param sign reference)
    (geometry : Geometry points param) (positive : 0 < param) (signSq : sign ^ 2 = 1)
    (valid : label ∈ chamber) (small : narrow angle) (rot : Rotation)
    (centerEq : fderiv ℝ (grad center) (sample points param sign logq label 0 rot) =
      fderiv ℝ (grad reference) (sample points param sign logq label 0 rot)) :
    level prefactor current center (sample points param sign logq label angle rot) =
      tubeLevel points param ![logq,label,angle,0,0,0] := by
  let pos := sample points param sign logq label angle rot
  let foot := sample points param sign logq label 0 rot
  let normal := unitRay points logq label angle rot
  let sl := measureSlice points param logq label
  let gradZ := (FoldedChamberHessianFiber.dataAt points param logq label).gradient
  let family := axes points logq label rot
  let first := fderiv ℝ (grad current) pos
  let second := fderiv ℝ (grad reference) foot
  have frame := geometry.frame logq label valid
  have unit : ‖pos.2‖ = 1 := by
    have sq := SlabReaderPrincipalFrame.site_unit frame angle rot
    rw [real_inner_self_eq_norm_sq] at sq
    change ‖pos.2‖ ^ 2 = 1 at sq
    nlinarith [norm_nonneg pos.2]
  have normalized : radialPoint pos = pos := by simp [radialPoint,direction,unit]
  have value : current pos = angle := (reads.atRay logq label valid angle small rot).2.2
  have gradient : grad current pos = (-sign * sl.speed,normal) := gradient_at reads geometry positive signSq valid small rot
  have backEq : back current pos = foot := by
    refine Prod.ext ?_ ?_
    · rfl
    change cos (current pos) • pos.2 - sin (current pos) • (grad current pos).2 = foot.2
    rw [value,gradient]
    change cos angle • (place rot) (parallelSlice points logq label angle) - sin angle •
      (place rot) (FoldedContactGram.ray points logq label angle) = (place rot) (parallelSlice points logq label 0)
    rw [← map_smul,← map_smul,← map_sub]
    apply congrArg (place rot)
    simp only [parallelSlice,FoldedContactGram.ray,cos_zero,sin_zero,one_smul,zero_smul,add_zero,
      smul_add,smul_smul]
    calc
      _ = (cos angle ^ 2 + sin angle ^ 2) • points logq label := by module
      _ = _ := by rw [cos_sq_add_sin_sq,one_smul]
  have refAt : ∀ index : Fin 4, second (0,family index) =
      (if index = 0 then -sign * gradZ else 0, -sl.curv index • family index) := by
    intro index
    simpa only [speedEntry,curvatureAt,stretchAt,sin_zero,cos_zero,mul_zero,sub_zero,mul_one,zero_add,div_one] using
      gradient_jet (logq := logq) refReads geometry positive signSq valid (show narrow 0 by norm_num [narrow]) rot index
  let factor := cos angle / (1 + (-sign * sl.speed) ^ 2)
  change level prefactor current center pos = _
  change fderiv ℝ (grad center) foot = second at centerEq
  simp only [level,normalized,value,gradient,backEq,centerEq]
  change prefactor angle * (4 + contraction first second pos.2 normal factor) = _
  rw [in_frame first second factor (SlabReaderPrincipalFrame.spatial_basis frame angle rot),weightEq]
  change _ = (if angle = 0 then 1 else tan angle / angle) *
    ((∑ idx, (1 + sl.curv idx ^ 2) / (1 - sl.curv idx * tan angle)) + gradZ ^ 2 / ((1 + sl.speed ^ 2) * (1 - sl.curv 0 * tan angle)))
  apply congrArg ((if angle = 0 then 1 else tan angle / angle) * ·)
  refine Eq.trans (congrArg (4 + ·) (Finset.sum_congr rfl (fun index _ => ?_)))
    (contraction_algebra sl.curv sl.speed gradZ sign angle signSq small (geometry.stretches logq label valid angle small))
  change ⟪(first (0,family index)).2,(second (0,family index)).2⟫_ℝ + factor * (first (0,family index)).1 *
    (second (0,family index)).1 = _
  have jet := gradient_jet (logq := logq) reads geometry positive signSq valid small rot index
  change first (0,family index) = _ at jet
  rw [jet,refAt]
  have one : ⟪family index,family index⟫_ℝ = 1 := by simpa using (orthonormal_iff_ite.mp (axes_orthonormal frame rot) index index)
  change ⟪axes points logq label rot index,family index⟫_ℝ = 1 at one
  simp only [real_inner_smul_left,real_inner_smul_right,one,mul_one,neg_mul_neg]
  apply congrArg (· + (factor * (if index = 0 then speedEntry points param sign logq label angle else 0) *
    (if index = 0 then -sign * gradZ else 0)))
  exact mul_comm ..

end Cartan.SharpLevelCoefficientReadout
