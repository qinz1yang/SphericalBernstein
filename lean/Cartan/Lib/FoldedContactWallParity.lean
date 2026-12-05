import Cartan.Lib.FoldedContactEulerGerms
import Cartan.Lib.FoldedSectionWallReflection
import Cartan.Lib.FoldedHessianMeridianCharts

noncomputable section

namespace Cartan.FoldedContactWallParity

open FoldedParallelWallReflection FoldedContactEulerGerms
open scoped InnerProductSpace

set_option maxHeartbeats 1000000

abbrev wall : ℝ := Real.pi / 6
private abbrev mirrorMap := mirror wall

private theorem coordinates (point : Vec 3) : mirrorMap point =
    !₂[(point 0 + √3 * point 1)/2,(√3 * point 0 - point 1)/2,point 2] := by
  change !₂[Real.cos (2*wall)*point 0 + Real.sin (2*wall)*point 1,
    Real.sin (2*wall)*point 0 - Real.cos (2*wall)*point 1,point 2] = _
  rw [show 2*wall = Real.pi/3 by unfold wall; ring, Real.cos_pi_div_three,Real.sin_pi_div_three]
  ext index; fin_cases index <;> simp <;> ring

private theorem twice (point : Vec 3) : mirrorMap (mirrorMap point) = point := by
  rw [coordinates,coordinates point]
  ext index; fin_cases index <;> simp <;> ring_nf <;> norm_num <;> ring

private def iso : Vec 3 ≃L[ℝ] Vec 3 :=
  { mirrorMap.toLinearMap with
    invFun := mirrorMap
    left_inv := twice
    right_inv := twice
    continuous_toFun := mirrorMap.continuous
    continuous_invFun := mirrorMap.continuous }

private theorem deriv_mirror (fn : ℝ → Vec 3) (arg : ℝ) :
    deriv (fun value => mirrorMap (fn value)) arg = mirrorMap (deriv fn arg) :=
  congrArg (fun linear : ℝ →L[ℝ] Vec 3 => linear 1) (iso.comp_fderiv (f := fn) (x := arg))

private theorem mirror_cross (point tangent : Vec 3) :
    crossVec (mirrorMap point) (-mirrorMap tangent) = mirrorMap (crossVec point tangent) := by
  rw [coordinates point,coordinates tangent,coordinates]
  ext index; fin_cases index <;> simp [crossVec,cross_apply] <;> ring_nf <;> norm_num <;> ring

private theorem product_mirror (point : Vec 3) : (∏ index : Fin 3, sliceGap (mirrorMap point) index) =
    -(∏ index : Fin 3, sliceGap point index) := by
  have first : sliceGap (mirrorMap point) 0 = sliceGap point 1 / 2 := by rw [coordinates]; rfl
  have second : sliceGap (mirrorMap point) 1 = 2 * sliceGap point 0 := by
    rw [coordinates]; simp [sliceGap,gap]; ring_nf; norm_num; ring
  have third : sliceGap (mirrorMap point) 2 = -sliceGap point 2 := by
    rw [coordinates]; simp [sliceGap,gap]; ring_nf; norm_num; ring
  simp only [Fin.prod_univ_three,first,second,third]; ring

def Reflects (points : Field (Vec 3)) := ∀ time label, points time (2*wall-label) = mirrorMap (points time label)

theorem section_reflects (data : MovingData) (rows : Folded.BandRows) : Reflects (Folded.sectionSlice (Folded.roundSection data rows)) := by
  intro time label
  simp only [FoldedHessianMeridianCharts.at_log]
  exact FoldedSectionWallReflection.square_reflect (sectionMap := Folded.roundSection data rows) (wall := wall) (FoldedSectionWallReflection.round_reflect data rows
    (show Real.cos (3*wall) = 0 by rw [show 3*wall = Real.pi/2 by unfold wall; ring, Real.cos_pi_div_two])) (FoldedSlice.targetLevel time) label

private theorem label_deriv {curve : ℝ → Vec 3} (reflect : ∀ angle, curve (2*wall-angle) = mirrorMap (curve angle))
    (label : ℝ) : deriv curve (2*wall-label) = -mirrorMap (deriv curve label) := by
  have eqn := congrArg (fun fn : ℝ → Vec 3 => deriv fn label) (funext reflect)
  change deriv (fun arg => curve (2*wall-arg)) label = deriv (fun arg => mirrorMap (curve arg)) label at eqn
  rw [deriv_comp_const_sub,deriv_mirror] at eqn
  exact neg_eq_iff_eq_neg.mp eqn

theorem parallel_reflects {points : Field (Vec 3)} (reflect : Reflects points) (height : ℝ) :
    Reflects (fun time label => parallelSlice points time label height) := by
  intro time label
  have angular := label_deriv (reflect time) label
  simp only [parallelSlice,sliceNormal,derivAxis,show (1 : Fin 2) ≠ 0 by decide,ite_false,reflect time label,angular,
    mirror_cross,direction_mirror,map_add,map_smul]

theorem density_reflects {points : Field (Vec 3)} (reflect : Reflects points) (param time label height radial angular : ℝ) :
    contactDensity points param time (2*wall-label) height radial angular =
      -contactDensity points param time label height radial (-angular) := by
  let surface := fun time label => parallelSlice points time label height
  let vert := deriv (parallelSlice points time label) height
  let timeVel := timeRate param time • (derivAxis 0 surface time label + radial • vert)
  let tangent := derivAxis 1 surface time label + (-angular) • vert
  have symm := parallel_reflects reflect height
  have vertical : deriv (parallelSlice points time (2*wall-label)) height = mirrorMap vert := by
    rw [show parallelSlice points time (2*wall-label) = (fun arg => mirrorMap (parallelSlice points time label arg)) from
      funext fun arg => parallel_reflects reflect arg time label,deriv_mirror]
  have radialEq : derivAxis 0 surface time (2*wall-label) = mirrorMap (derivAxis 0 surface time label) := by
    change deriv (fun arg => surface arg (2*wall-label)) time = mirrorMap (deriv (fun arg => surface arg label) time)
    rw [show (fun arg => surface arg (2*wall-label)) = _ from funext fun arg => symm arg label,deriv_mirror]
  have angularEq : derivAxis 1 surface time (2*wall-label) = -mirrorMap (derivAxis 1 surface time label) :=
    label_deriv (symm time) label
  have timeEq : timeRate param time • (derivAxis 0 surface time (2*wall-label) + radial • deriv (parallelSlice points time (2*wall-label)) height) = mirrorMap timeVel := by
    simp only [vertical,radialEq,timeVel,map_smul,map_add]
  have tanEq : derivAxis 1 surface time (2*wall-label) + angular • deriv (parallelSlice points time (2*wall-label)) height = -mirrorMap tangent := by
    simp only [vertical,angularEq,tangent,map_add,map_neg,map_smul,neg_smul,neg_add_rev,neg_neg,add_comm]
  have innerEq := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) mirrorMap).mp (mirror_norm wall) timeVel tangent
  unfold contactDensity
  change _ * √((1 + ‖_‖^2)*‖_‖^2 - ⟪_,_⟫_ℝ^2) * (∏ index : Fin 3, sliceGap (surface time (2*wall-label)) index) =
    -(_ * √((1 + ‖timeVel‖^2)*‖tangent‖^2 - ⟪timeVel,tangent⟫_ℝ^2) * (∏ index : Fin 3, sliceGap (surface time label) index))
  rw [timeEq,tanEq,norm_neg,mirror_norm,mirror_norm,inner_neg_right,innerEq,neg_sq,
    show surface time (2*wall-label) = mirrorMap (surface time label) from symm time label,product_mirror,mul_neg]

theorem mass_wall {points : Field (Vec 3)} (reflect : Reflects points) (param time : ℝ) : mass points param time wall = 0 := by
  have fixed := reflect time wall
  rw [show 2*wall-wall = wall by ring] at fixed
  have eqn := product_mirror (points time wall)
  rw [← fixed] at eqn
  have hz : (∏ index : Fin 3, sliceGap (points time wall) index) = 0 := by linarith
  simp [mass,hz]

theorem numerator_wall {points : Field (Vec 3)} (reflect : Reflects points) (param time : ℝ) (shape : ℝ → ℝ) :
    numerator points param (fun arg _ => shape arg) time wall = 0 := by
  let density := contactDensity points param
  have self : 2*wall-wall = wall := by ring
  have wallZero (arg h radial : ℝ) : density arg wall h radial 0 = 0 := by
    have eqn := density_reflects reflect param arg wall h radial 0
    rw [self,neg_zero] at eqn; dsimp [density]; linarith only [eqn]
  have radialZero (arg : ℝ) : momentum 0 points param (fun arg _ => shape arg) arg wall = 0 := by
    simp [momentum,derivAxis,show ∀ vel, contactDensity points param arg wall (shape arg) vel 0 = 0 from wallZero arg (shape arg)]
  let flux := fun label => deriv (density time label (shape time) (deriv shape time)) 0
  have even (label : ℝ) : flux (2*wall-label) = flux label := by
    have eqn : density time (2*wall-label) (shape time) (deriv shape time) = fun angular => -density time label (shape time) (deriv shape time) (-angular) :=
      funext fun angular => density_reflects reflect ..
    unfold flux; rw [eqn]
    rw [show (fun angular => -density time label (shape time) (deriv shape time) (-angular)) =
      -(fun angular => density time label (shape time) (deriv shape time) (-angular)) from rfl,deriv.neg,deriv_comp_neg,neg_zero,neg_neg]
  have derivative := congrArg (fun fn : ℝ → ℝ => deriv fn wall) (funext even)
  change deriv (fun angle => flux (2*wall-angle)) wall = deriv flux wall at derivative
  rw [deriv_comp_const_sub,self] at derivative
  have angularZero : deriv flux wall = 0 := by linarith
  have directZero : direct points param (fun arg _ => shape arg) time wall = 0 := by
    simp [direct,derivAxis,show ∀ h, contactDensity points param time wall h (deriv shape time) 0 = 0 from fun h => wallZero ..]
  rw [numerator,directZero,sub_zero]
  change deriv (fun arg => momentum 0 points param (fun arg _ => shape arg) arg wall) time + _ = 0
  simp only [radialZero,deriv_const',Pi.zero_apply,zero_add]
  have fluxEq : momentum 1 points param (fun arg _ => shape arg) time = flux := by
    funext label; simp [momentum,derivAxis,flux,density]
  change deriv (momentum 1 points param (fun arg _ => shape arg) time) wall = 0
  rwa [fluxEq]

end Cartan.FoldedContactWallParity
