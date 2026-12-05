import Cartan.Lib.FoldedLogGraphContactGram
import Cartan.Lib.FoldedBufferedVolumeRatio

noncomputable section

open Function Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedParallelVelocityCross

open FoldedLogMeridianModel FoldedLogGraphContactGram

theorem angle_derivative (points : Field (Vec 3)) (time label angle : ℝ) :
    HasDerivAt (parallelSlice points time label)
      ((-Real.sin angle) • points time label + Real.cos angle • sliceNormal points time label) angle :=
  ((Real.hasDerivAt_cos angle).smul_const _).add ((Real.hasDerivAt_sin angle).smul_const _)

private theorem cross_linear (first second third : Vec 3) (scale shift : ℝ) :
    crossVec first (scale • second + shift • third) = scale • crossVec first second + shift • crossVec first third := by
  ext slot
  fin_cases slot <;> simp [crossVec, cross_apply, PiLp.smul_apply, PiLp.add_apply] <;> ring

private theorem cross_shift (first second : Vec 3) (scale shift : ℝ) :
    crossVec (scale • first + shift • second) second = scale • crossVec first second := by
  ext slot
  fin_cases slot <;> simp [crossVec, cross_apply, PiLp.smul_apply, PiLp.add_apply] <;> ring

theorem frame_cross (point tangent : Vec 3) (unit : ‖point‖ = 1) (orth : ⟪point,tangent⟫_ℝ = 0)
    (nz : tangent ≠ 0) (angle : ℝ) :
    let normal := direction (crossVec point tangent)
    crossVec tangent ((-Real.sin angle) • point + Real.cos angle • normal) =
      ‖tangent‖ • (Real.cos angle • point + Real.sin angle • normal) := by
  intro normal
  have len := FoldedContactFrameCalculus.cross_norm unit orth
  have pos := (norm_pos_iff.mpr nz).ne'
  have dot (left right : Vec 3) : left.ofLp ⬝ᵥ right.ofLp = ⟪left,right⟫_ℝ := by
    rw [real_inner_comm right left, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have reverse : crossVec tangent point = -‖tangent‖ • normal := by
    have flip : crossVec tangent point = -crossVec point tangent := by
      apply WithLp.ofLp_injective 2
      exact (cross_anticomm point.ofLp tangent.ofLp).symm
    rw [flip,neg_smul]
    change _ = -(‖tangent‖ • (‖crossVec point tangent‖⁻¹ • crossVec point tangent))
    rw [len,smul_smul,mul_inv_cancel₀ pos,one_smul]
  have forward : crossVec tangent normal = ‖tangent‖ • point := by
    apply WithLp.ofLp_injective 2
    change crossProduct tangent.ofLp (‖crossVec point tangent‖⁻¹ • crossProduct point.ofLp tangent.ofLp) = ‖tangent‖ • point.ofLp
    rw [map_smul,cross_cross_eq_smul_sub_smul',dot,dot,orth,zero_smul,sub_zero,real_inner_self_eq_norm_sq,len,smul_smul]
    congr 1
    field_simp [pos]
  rw [cross_linear,reverse,forward]
  ext slot
  simp [PiLp.add_apply, PiLp.smul_apply]
  ring

theorem graph_cross {points : Field (Vec 3)} {height : Field ℝ} {time label : ℝ}
    (ps : ContDiffAt ℝ ∞ (uncurry points) (time,label))
    (ns : ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) (time,label))
    (hd : DifferentiableAt ℝ (uncurry height) (time,label))
    (unit : ∀ᶠ arg in 𝓝 label, ‖points time arg‖ = 1) (nz : deriv (points time) label ≠ 0) (param : ℝ) :
    let angle := height time label
    let sl := measureSlice points param time label
    crossVec (derivAxis 1 (ray points height) time label) (deriv (parallelSlice points time label) angle) =
      ((Real.cos angle - sl.curv 0 * Real.sin angle) * sl.length) • ray points height time label := by
  intro angle sl
  have cs : ContDiffAt ℝ ∞ (points time) label := ps.comp label (contDiffAt_const.prodMk contDiffAt_id)
  have ortho := FoldedMeridianFrenet.perp_unit_of_germ (cs.differentiableAt (by simp)) unit
  have width : derivAxis 1 (fun xx zz => parallelSlice points xx zz angle) time label =
      (Real.cos angle - sl.curv 0 * Real.sin angle) • deriv (points time) label :=
    FoldedBufferedVolumeRatio.parallel_deriv angle cs unit nz
  rw [ray_axis ps ns hd 1]
  change crossVec (derivAxis 1 (fun xx zz => parallelSlice points xx zz angle) time label +
    derivAxis 1 height time label • deriv (parallelSlice points time label) angle) (deriv _ angle) = _
  rw [width,cross_shift,(angle_derivative points time label angle).deriv]
  have result := frame_cross (points time label) (deriv (points time) label) unit.self_of_nhds ortho nz angle
  change crossVec _ ((-Real.sin angle) • points time label + Real.cos angle • sliceNormal points time label) =
    sl.length • ray points height time label at result
  rw [result,smul_smul]

end Cartan.FoldedParallelVelocityCross
