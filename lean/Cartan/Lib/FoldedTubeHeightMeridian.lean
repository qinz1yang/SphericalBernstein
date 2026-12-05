import Cartan.Lib.BindingCayleyColumns
import Cartan.Lib.FoldedBufferedVolumeRatio
import Cartan.Lib.FoldedContactFrameCalculus

noncomputable section

open Filter Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedTubeHeightMeridian

open BindingCayleyColumns FoldedMeridianFrenet

theorem height_partial {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (field : Coords 6 → Target) (time label height : ℝ) :
    coordinateDeriv field (center time label height) 2 = deriv (fun arg => field (center time label arg)) height := by
  have update (arg : ℝ) : Function.update (center time label height) 2 arg = center time label arg := by
    funext index
    fin_cases index <;> simp [center, Function.update]
  simp only [coordinateDeriv, update]
  rfl

abbrev along (points : Field (Vec 3)) (time label height : ℝ) :=
  deriv (fun arg => parallelSlice points time arg height) label

abbrev vertical (points : Field (Vec 3)) (time label height : ℝ) :=
  (-Real.sin height) • points time label + Real.cos height • sliceNormal points time label

theorem meridian_columns {points : Field (Vec 3)} {time label height : ℝ}
    (smooth : ContDiffAt ℝ ∞ (points time) label)
    (unitCurve : ∀ᶠ arg in 𝓝 label, ‖points time arg‖ = 1)
    (immersed : deriv (points time) label ≠ 0) :
    let columns := coordinateDeriv (tubeChart points) (center time label height)
    let tangent := along points time label height
    let ray := vertical points time label height
    columns 1 = insertMeridian tangent ∧ columns 2 = insertMeridian ray ∧
      ⟪tangent, ray⟫_ℝ = 0 ∧ ‖ray‖ ^ 2 = 1 := by
  have diff := smooth.differentiableAt (by simp)
  have perp := perp_unit_of_germ diff unitCurve
  have perpRev : ⟪deriv (points time) label, points time label⟫_ℝ = 0 := (real_inner_comm _ _).trans perp
  have nonzero := cross_ne_zero unitCurve.self_of_nhds perp immersed
  have normalDiff := (normal_smooth smooth nonzero).differentiableAt (by simp)
  have labelPath : DifferentiableAt ℝ (fun arg => parallelSlice points time arg height) label :=
    (diff.const_smul (Real.cos height)).add (normalDiff.const_smul (Real.sin height))
  have heightPath : HasDerivAt (parallelSlice points time label) (vertical points time label height) height :=
    ((Real.hasDerivAt_cos height).smul_const (points time label)).add
      ((Real.hasDerivAt_sin height).smul_const (sliceNormal points time label))
  have orth := FoldedContactFrameCalculus.normal_perps (points time label) (deriv (points time) label)
  have orthPoint : ⟪points time label, sliceNormal points time label⟫_ℝ = 0 := orth.1
  have orthDeriv : ⟪deriv (points time) label, sliceNormal points time label⟫_ℝ = 0 := orth.2
  have normNormal : ‖sliceNormal points time label‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) nonzero
  refine ⟨?_, ?_, ?_, ?_⟩
  · have update (arg : ℝ) : Function.update (center time label height) 1 arg = center time arg height := by
      funext index
      fin_cases index <;> simp [center, Function.update]
    simp only [coordinateDeriv, update, chart_center]
    exact (insertMeridian.hasFDerivAt.comp_hasDerivAt label labelPath.hasDerivAt).deriv
  · rw [height_partial]
    simp only [chart_center]
    exact (insertMeridian.hasFDerivAt.comp_hasDerivAt height heightPath).deriv
  · have eqn := FoldedBufferedVolumeRatio.parallel_deriv height smooth unitCurve immersed
    change along points time label height = _ at eqn
    rw [eqn, real_inner_smul_left, vertical, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      perpRev, orthDeriv]
    ring
  · rw [vertical, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, orthPoint,
      norm_smul, norm_smul, unitCurve.self_of_nhds, normNormal]
    simp [Real.norm_eq_abs, sq_abs]

theorem independent_of_perp {along ray : Vec 3} (nonzero : along ≠ 0)
    (perp : ⟪along, ray⟫_ℝ = 0) (unit : ‖ray‖ ^ 2 = 1)
    (first second : ℝ) (zero : first • along + second • ray = 0) : first = 0 ∧ second = 0 := by
  have eqn := congrArg (fun vec : Vec 3 => ⟪vec, ray⟫_ℝ) zero
  simp only [inner_add_left, real_inner_smul_left, perp, real_inner_self_eq_norm_sq, unit,
    inner_zero_left, mul_zero, zero_add, mul_one] at eqn
  exact ⟨(smul_eq_zero.mp (by simpa [eqn] using zero : first • along = 0)).resolve_right nonzero, eqn⟩

end Cartan.FoldedTubeHeightMeridian
