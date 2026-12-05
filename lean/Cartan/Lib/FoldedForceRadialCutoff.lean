import Cartan.Lib.FoldedCenterPreparation
import Cartan.Lib.CartanOrbitBlocks
import Cartan.Lib.PolarOrthogonalActions

noncomputable section

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace Cartan.FoldedForceRadialCutoff

open Folded FoldedCenterPreparation

def weight (scale square : ℝ) : ℝ := Real.smoothTransition (2 - √square / scale)

theorem weight_one {scale square : ℝ} (positive : 0 < scale) (small : square ≤ scale ^ 2) :
    weight scale square = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have divBound : √square / scale ≤ 1 := (div_le_one positive).mpr ((Real.sqrt_le_left positive.le).mpr small)
  linarith

theorem weight_smooth {scale : ℝ} (positive : 0 < scale) : ContDiff ℝ ∞ (weight scale) := by
  apply contDiff_iff_contDiffAt.mpr
  intro square
  by_cases small : square < scale ^ 2
  · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds small] with nearby bound using weight_one positive bound.le
  · have pos : 0 < square := lt_of_lt_of_le (sq_pos_of_pos positive) (le_of_not_gt small)
    exact Real.smoothTransition.contDiff.contDiffAt.comp square
      (contDiffAt_const.sub ((Real.contDiffAt_sqrt pos.ne').div_const scale))

def ambientWeight (dim : ℕ) (scale : ℝ) (point : Vec (dim + 6)) : ℝ :=
  weight scale (1 - ‖(coordinates dim point).fst‖ ^ 2)

theorem ambientWeight_smooth (dim : ℕ) {scale : ℝ} (positive : 0 < scale) :
    ContDiff ℝ ∞ (ambientWeight dim scale) := by
  have front : ContDiff ℝ ∞ (fun point => (coordinates dim point).fst) :=
    (contDiff_fst.comp WithLp.contDiff_ofLp).comp (coordinates dim).contDiff
  exact (weight_smooth positive).comp (contDiff_const.sub (front.norm_sq ℝ))

theorem ambientWeight_act {dim : ℕ} (scale : ℝ) (rotation orthogonal) (point : Vec (dim + 6)) :
    ambientWeight dim scale (act rotation orthogonal point) = ambientWeight dim scale point := by
  unfold ambientWeight
  rw [Polar.coordinates_act]
  change weight scale (1 - ‖WithLp.toLp 2 (orthogonal.val.mulVec _)‖ ^ 2) = _
  rw [Polar.norm_axial_orthogonal]

theorem ambientWeight_reflection {dim : ℕ} (scale : ℝ) (point : Vec (dim + 6)) :
    ambientWeight dim scale (reflection dim point) = ambientWeight dim scale point := by
  unfold ambientWeight
  rw [Polar.coordinates_reflection]
  rfl

theorem ambientWeight_meridian {dim : ℕ} (scale : ℝ) {axis : Vec dim} (unitAxis : ‖axis‖ = 1)
    (sample : Vec 4) : ambientWeight dim scale (meridianPoint axis sample) = weight scale (1 - sample 2 ^ 2) := by
  unfold ambientWeight meridianPoint
  rw [LinearIsometryEquiv.apply_symm_apply]
  change weight scale (1 - ‖sample 2 • axis‖ ^ 2) = _
  rw [norm_smul, unitAxis, mul_one, Real.norm_eq_abs, sq_abs]

def blend {dim : ℕ} (scale : ℝ) (core outer : Vec (dim + 6) → ℝ) (point : Vec (dim + 6)) :=
  ambientWeight dim scale point * core point + (1 - ambientWeight dim scale point) * outer point

theorem blend_signed {dim : ℕ} {scale : ℝ} {core outer : Vec (dim + 6) → ℝ} (positive : 0 < scale)
    (coreSigned : SignedForce dim core) (outerSigned : SignedForce dim outer) :
    SignedForce dim (blend scale core outer) := by
  have smooth := ambientWeight_smooth dim positive
  refine ⟨(smooth.mul coreSigned.1).add ((contDiff_const.sub smooth).mul outerSigned.1), ?_, ?_⟩
  · intro rotation orthogonal point
    simp only [blend, ambientWeight_act, coreSigned.2.1, outerSigned.2.1]
  · intro point
    simp only [blend, ambientWeight_reflection, coreSigned.2.2, outerSigned.2.2]
    ring

end Cartan.FoldedForceRadialCutoff
