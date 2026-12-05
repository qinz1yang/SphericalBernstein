import Cartan.Lib.FoldedCubicMeridianFrame

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Cartan.FoldedCubicNormalCoefficients

open FoldedCubicMeridianFrame

def slope (field : Plane → Vec 3) (site : Plane) : Vec 3 := fderivWithin ℝ field strip site (0, 1)

theorem slope_smooth {field : Plane → Vec 3} (smooth : ContDiffOn ℝ ∞ field strip) :
    ContDiffOn ℝ ∞ (slope field) strip :=
  (smooth.fderivWithin strip_unique (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem field_rate {field : Plane → Vec 3} (smooth : ContDiffOn ℝ ∞ field strip) (time label : ℝ) :
    HasDerivAt (fun angle => field (time, phase angle))
      ((3 * cos (3 * label)) • slope field (time, phase label)) label := by
  have angleRate : HasDerivAt phase (3 * cos (3 * label)) label := by
    unfold phase
    simpa only [mul_comm (cos (3 * label)) 3] using (hasDerivAt_const_mul 3 (x := label)).sin
  have path := (hasDerivAt_const label time).prodMk angleRate
  have outer := ((smooth (time, phase label) (phase_mem _ _)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have rate := outer.comp_hasDerivAt label path (Eventually.of_forall (phase_mem time))
  change HasDerivAt _ ((fderivWithin ℝ field strip (time, phase label)) (0, 3 * cos (3 * label))) label at rate
  rw [show ((0, 3 * cos (3 * label)) : Plane) = (3 * cos (3 * label)) • (0, 1) by ext <;> simp, map_smul] at rate
  exact rate

def radialRate (coeff diff : Vec 3) := 3 * diff 0 - coeff 1

def transverseRate (value : ℝ) (coeff diff : Vec 3) :=
  coeff 0 - 3 * value * coeff 1 + 3 * (1 - value ^ 2) * diff 1

def normalRaw (value : ℝ) (coeff diff : Vec 3) : Vec 3 :=
  !₂[3 * (1 - value ^ 2) * coeff 1 * diff 2 - coeff 2 * transverseRate value coeff diff,
     coeff 2 * radialRate coeff diff - 3 * coeff 0 * diff 2,
     coeff 0 * transverseRate value coeff diff - (1 - value ^ 2) * coeff 1 * radialRate coeff diff]

private def turn (label first second height : ℝ) : Vec 3 :=
  !₂[cos label * first - sin label * second, sin label * first + cos label * second, height]

private def tangent (label : ℝ) (coeff diff : Vec 3) :=
  turn label (cos (3 * label) * radialRate coeff diff) (transverseRate (phase label) coeff diff)
    (3 * cos (3 * label) * diff 2)

private theorem place_turn (label : ℝ) (coeff : Vec 3) : place label coeff =
    turn label (coeff 0) (cos (3 * label) * coeff 1) (coeff 2) := by
  ext index
  fin_cases index <;> simp [place, turn, mul_assoc]

private theorem placed_rate {field : Plane → Vec 3} (smooth : ContDiffOn ℝ ∞ field strip) (time label : ℝ) :
    HasDerivAt (fun angle => place angle (field (time, phase angle)))
      (tangent label (field (time, phase label)) (slope field (time, phase label))) label := by
  let coeff := field (time, phase label)
  let diff := slope field (time, phase label)
  have entry (index : Fin 3) : HasDerivAt (fun angle => field (time, phase angle) index)
      ((3 * cos (3 * label)) * diff index) label :=
    (PiLp.proj 2 (fun _ : Fin 3 => ℝ) index).hasFDerivAt.comp_hasDerivAt label (field_rate smooth time label)
  have cosine := (hasDerivAt_const_mul 3 (x := label)).cos
  have vertical := cosine.mul (entry 1)
  have first := ((Real.hasDerivAt_cos label).mul (entry 0)).sub ((Real.hasDerivAt_sin label).mul vertical)
  have second := ((Real.hasDerivAt_sin label).mul (entry 0)).add ((Real.hasDerivAt_cos label).mul vertical)
  let vel := tangent label coeff diff
  suffices coords : HasDerivAt (fun angle => (place angle (field (time, phase angle))).ofLp) vel.ofLp label from
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt label coords
  have trig : cos (3 * label) ^ 2 = 1 - sin (3 * label) ^ 2 := by linarith [sin_sq_add_cos_sq (3 * label)]
  apply hasDerivAt_pi.mpr
  intro index
  fin_cases index
  · simp [place, vel, tangent, turn, radialRate, transverseRate, coeff, phase, mul_assoc, ← trig] at first ⊢
    convert first using 1; ring
  · simp [place, vel, tangent, turn, radialRate, transverseRate, coeff, phase, mul_assoc, ← trig] at second ⊢
    convert second using 1; ring
  · exact entry 2

private theorem cross_turn (label first second height horiz vert rise : ℝ) :
    crossVec (turn label first second height) (turn label horiz vert rise) =
      turn label (second * rise - height * vert) (height * horiz - first * rise) (first * vert - second * horiz) := by
  ext index
  fin_cases index <;> simp [crossVec, cross_apply, turn]
  · ring
  · ring
  · linear_combination (first * vert - second * horiz) * sin_sq_add_cos_sq label

theorem cross_eq {field : Plane → Vec 3} (smooth : ContDiffOn ℝ ∞ field strip) (time label : ℝ) :
    let curve := fun angle => place angle (field (time, phase angle))
    crossVec (curve label) (deriv curve label) =
      place label (normalRaw (phase label) (field (time, phase label)) (slope field (time, phase label))) := by
  dsimp only
  rw [(placed_rate smooth time label).deriv]
  let coeff := field (time, phase label)
  let diff := slope field (time, phase label)
  change crossVec (place label coeff) (tangent label coeff diff) = place label (normalRaw (phase label) coeff diff)
  rw [place_turn, tangent, cross_turn, place_turn]
  congr 1
  · change _ = 3 * (1 - phase label ^ 2) * coeff 1 * diff 2 - _
    unfold phase
    linear_combination 3 * coeff 1 * diff 2 * sin_sq_add_cos_sq (3 * label)
  · change _ = cos (3 * label) * (coeff 2 * radialRate coeff diff - 3 * coeff 0 * diff 2)
    ring
  · change _ = coeff 0 * transverseRate (phase label) coeff diff - (1 - phase label ^ 2) * coeff 1 * radialRate coeff diff
    unfold phase
    linear_combination -coeff 1 * radialRate coeff diff * sin_sq_add_cos_sq (3 * label)

theorem raw_smooth {field : Plane → Vec 3} (smooth : ContDiffOn ℝ ∞ field strip) :
    ContDiffOn ℝ ∞ (fun site : Plane => normalRaw site.2 (field site) (slope field site)) strip := by
  have entries := (contDiffOn_piLp 2).mp smooth
  have diffs := (contDiffOn_piLp 2).mp (slope_smooth smooth)
  apply (contDiffOn_piLp 2).mpr
  intro index
  fin_cases index <;> simp [normalRaw, radialRate, transverseRate] <;> fun_prop

end Cartan.FoldedCubicNormalCoefficients
