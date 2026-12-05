import Cartan.Spec.folded_square_reference_chart
import Cartan.Lib.FittedSquareMeridians
import Cartan.Lib.FittedSquareWalls
import Cartan.Lib.FoldedOrbitGapContinuity

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace

namespace Cartan.Proof

open FoldedSquareTube FittedSquareLevels FittedSquareInverse FittedSquareMeridians

private theorem unit_curve_cross_ne {curve : ℝ → Vec 3} {label : ℝ}
    (unit : ∀ arg, ‖curve arg‖ = 1) (diff : DifferentiableAt ℝ curve label) (imm : deriv curve label ≠ 0) :
    crossVec (curve label) (deriv curve label) ≠ 0 := by
  let point := curve label
  let velocity := deriv curve label
  have constant : (fun arg => ⟪curve arg, curve arg⟫_ℝ) = fun _ => (1:ℝ) := by
    funext arg; simp [unit]
  have hd := (diff.hasDerivAt.inner ℝ diff.hasDerivAt).deriv
  rw [constant, deriv_const] at hd
  have orth : ⟪point, velocity⟫_ℝ = 0 := by
    dsimp only [point, velocity]; linarith [real_inner_comm (curve label) (deriv curve label)]
  have innerDot (first second : Vec 3) : ⟪first,second⟫_ℝ = first.ofLp ⬝ᵥ second.ofLp := by
    rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have gram : ‖crossVec point velocity‖^2 = ‖velocity‖^2 := by
    have hp : point.ofLp ⬝ᵥ point.ofLp = 1 := (innerDot point point).symm.trans (by simp [point, unit])
    have hv := (innerDot velocity velocity).symm.trans (real_inner_self_eq_norm_sq velocity)
    have ho := (innerDot point velocity).symm.trans orth
    rw [← real_inner_self_eq_norm_sq (crossVec point velocity), innerDot]
    change (crossProduct point.ofLp velocity.ofLp ⬝ᵥ crossProduct point.ofLp velocity.ofLp) = _
    rw [cross_dot_cross, hp, hv, ho, zero_mul, sub_zero, one_mul]
  intro zero
  rw [zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at gram
  have positive : 0 < ‖velocity‖^2 := sq_pos_of_pos (norm_pos_iff.mpr imm)
  exact positive.ne gram

private theorem parallel_of_jet {points : Field (Vec 3)} {label : ℝ} (height : ℝ)
    (value : ContinuousWithinAt (fun square => points square label) (Ici 0) 0)
    (gradient : ContinuousWithinAt (fun square => deriv (points square) label) (Ici 0) 0)
    (nonzero : crossVec (points 0 label) (deriv (points 0) label) ≠ 0) :
    ContinuousWithinAt (fun square => parallelSlice points square label height) (Ici 0) 0 := by
  have cross : ContinuousWithinAt (fun square => crossVec (points square label) (deriv (points square) label)) (Ici 0) 0 :=
    FoldedOrbitGapContinuity.cross_continuous.continuousAt.comp_continuousWithinAt (value.prodMk gradient)
  have normal : ContinuousWithinAt (fun square => sliceNormal points square label) (Ici 0) 0 :=
    (cross.norm.inv₀ (norm_ne_zero_iff.mpr nonzero)).smul cross
  exact ((continuousWithinAt_const (b := Real.cos height)).smul value).add
    ((continuousWithinAt_const (b := Real.sin height)).smul normal)

private theorem parallel_continuous {data : MovingData} {param : ℝ} (tube : Folded.BufferedTube data param)
    (pair : ℝ × ℝ) (mem : pair ∈ rectangle) :
    ContinuousWithinAt (fun square => strip (fittedPoints data param) square pair) (Ici 0) 0 := by
  let points := fittedPoints data param
  let label := pair.1
  have hm : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  obtain ⟨value, gradient⟩ := axial_jet_continuous tube hm label
  have nonzero : crossVec (points 0 label) (deriv (points 0) label) ≠ 0 :=
    unit_curve_cross_ne (fitted_unit tube hm) ((label_regular tube hm label).differentiableAt (by norm_num))
      (immersed tube hm mem.1)
  exact parallel_of_jet (points := points) (label := label) pair.2 value gradient nonzero

theorem folded_square_reference_chart : Cartan.Spec.folded_square_reference_chart := by
  intro data param tube _
  exact ⟨fitted_at_log data param, fun _ mem => signed tube mem,
    fun _ mem _ labelMem => immersed tube mem labelMem,
    fun _ mem label _ index zero => FittedSquareWalls.fitted_wall tube mem label index zero,
    parallel_continuous tube⟩

end Cartan.Proof
