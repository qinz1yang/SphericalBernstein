import Cartan.Lib.FittedTraceDilationJets
import Cartan.Lib.FittedTraceSphericalFrame

noncomputable section

open scoped InnerProductSpace

namespace Cartan.FittedTraceDilationLaw

open FittedTraceDilationJets FittedTraceCofactorFrame FittedTraceRealCofactors FittedTraceSphericalFrame FoldedMeridianCofactor

local notation "axStretch" => FoldedMeridianUndilation.stretch

variable {scale length : ℝ} {point base : Vec 4} {vel tan : Fin 2 → Vec 4} {jets accel : Fin 2 → Fin 2 → Vec 4}

theorem gauge_normal (frame : Gauge scale length point base vel tan jets accel) :
    areaNormal point (vel 0) (vel 1) = length ^ 3 • dualStretch scale (areaNormal base (tan 0) (tan 1)) := by
  obtain ⟨left,hleft⟩ := frame.velocity 0
  obtain ⟨right,hright⟩ := frame.velocity 1
  rw [hleft, hright, frame.position, area_rescale, area_stretch]

theorem gauge_contraction (frame : Gauge scale length point base vel tan jets accel)
    (unit : ‖base‖ = 1) (perp : ∀ axis, ⟪base,tan axis⟫_ℝ = 0) :
    contraction (scale ^ 2) point (areaNormal point (vel 0) (vel 1)) vel jets =
      length ^ 8 * scale ^ 3 * meridianSum (areaNormal base (tan 0) (tan 1)) tan accel := by
  let normal := areaNormal base (tan 0) (tan 1)
  have perpBase : ⟪normal,base⟫_ℝ = 0 := (area_perps base (tan 0) (tan 1)).1
  have perpTan (axis : Fin 2) : ⟪normal,tan axis⟫_ℝ = 0 := by
    fin_cases axis
    · exact (area_perps base (tan 0) (tan 1)).2.1
    · exact (area_perps base (tan 0) (tan 1)).2.2
  have weights (first second : Fin 2) : minorWeight (scale ^ 2) point vel first second =
      length ^ 4 * scale ^ 2 * adjEntry tan first second := by
    obtain ⟨a,ha⟩ := frame.velocity (opposite first)
    obtain ⟨b,hb⟩ := frame.velocity (opposite second)
    rw [minorWeight,ha,hb,frame.position,wedge_rescale,wedge_stretch,real_inner_self_eq_norm_sq,unit,perp,perp]
    unfold adjEntry; ring
  have pair (first second : Fin 2) : ⟪areaNormal point (vel 0) (vel 1),jets first second⟫_ℝ =
      length ^ 4 * scale * ⟪normal,accel first second⟫_ℝ := by
    obtain ⟨mixed,left,right,eqn⟩ := frame.second first second
    rw [gauge_normal frame, eqn]
    change ⟪length ^ 3 • dualStretch scale normal, _⟫_ℝ = _
    simp only [real_inner_smul_left, inner_add_right, real_inner_smul_right,dual_pair,perpBase,perpTan]
    ring
  simp only [contraction, meridianSum, weights, pair, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro first _
  apply Finset.sum_congr rfl; intro second _
  dsimp [normal]; ring

theorem gauge_defect {dim : ℕ} (frame : Gauge scale length point base vel tan jets accel)
    (hs : 0 < scale) (hl : 0 < length) (dimScale : (dim - 1 : ℕ) * scale ^ 2 = (3 : ℝ))
    (unit : ‖base‖ = 1) (perp : ∀ axis, ⟪base,tan axis⟫_ℝ = 0)
    (hn : ‖areaNormal base (tan 0) (tan 1)‖ ≠ 0) :
    let normal := areaNormal point (vel 0) (vel 1)
    let spherical := areaNormal base (tan 0) (tan 1)
    (contraction (scale ^ 2) point normal vel jets / weightedNormalSq (scale ^ 2) normal -
      (∑ index, gap normal.ofLp index / gap point.ofLp index) - 3 * normal 2 / point 2) =
      length ^ 2 * scale * traceNumerator dim base spherical tan accel := by
  let compact := areaNormal point (vel 0) (vel 1)
  let normal := areaNormal base (tan 0) (tan 1)
  have eqn : compact = length ^ 3 • dualStretch scale normal := gauge_normal frame
  have weighted : weightedNormalSq (scale ^ 2) compact = length ^ 6 * scale ^ 2 * ‖normal‖ ^ 2 := by rw [eqn,weighted_dual_sq]
  have orbit (index : Fin 3) : gap compact.ofLp index / gap point.ofLp index =
      length ^ 2 * scale * (gap normal.ofLp index / gap base.ofLp index) := by
    rw [eqn,frame.position,gap_scale,gap_dual,gap_scale,gap_stretch]
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp [hl.ne'] <;> ring
  have axis : 3 * compact 2 / point 2 = length ^ 2 * scale * ((dim-1 : ℕ) * normal 2 / base 2) := by
    rw [eqn,frame.position,← dimScale]
    change _ * (length ^ 3 * normal 2) / (length * (scale * base 2)) = _
    simp only [div_eq_mul_inv,mul_inv_rev]
    field_simp [hl.ne',hs.ne'] <;> ring
  change contraction (scale ^ 2) point compact vel jets / weightedNormalSq (scale ^ 2) compact - _ - _ = _
  have body : contraction (scale ^ 2) point compact vel jets / weightedNormalSq (scale ^ 2) compact =
      length ^ 2 * scale * (meridianSum normal tan accel / ‖normal‖ ^ 2) := by
    rw [gauge_contraction frame unit perp,weighted]
    change length ^ 8 * scale ^ 3 * meridianSum normal tan accel / _ = _
    field_simp [hl.ne',hs.ne',show ‖normal‖ ≠ 0 from hn] <;> ring
  rw [body,axis]
  change _ - (∑ index, gap compact.ofLp index / gap point.ofLp index) - _ = _
  simp only [orbit, ← Finset.mul_sum, traceNumerator, ← show areaNormal base (tan 0) (tan 1) = normal from rfl]
  ring

theorem radius_eq (frame : Gauge scale length point base vel tan jets accel) (hl : 0 < length)
    (compactUnit : ‖point‖ = 1) (sphereUnit : ‖base‖ = 1) :
    √(1 - point 2 ^ 2) = length * √(1 - base 2 ^ 2) := by
  let horizontal (vec : Vec 4) := vec 0 ^ 2 + vec 1 ^ 2 + vec 3 ^ 2
  have horizontal_sq (vec : Vec 4) (h : ‖vec‖ = 1) : 1 - vec 2 ^ 2 = horizontal vec := by
    have eqn := FoldedSlice.norm4_sq vec; rw [h,one_pow] at eqn; dsimp [horizontal]; linarith only [eqn]
  have scaling : horizontal point = length ^ 2 * horizontal base := by
    rw [frame.position]; simp [horizontal,FoldedMeridianUndilation.stretch,PiLp.smul_apply]; ring
  rw [horizontal_sq point compactUnit,horizontal_sq base sphereUnit,scaling,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hl.le]

theorem normal_factor {compact normal : Vec 4} (hs : 0 < scale) (hl : 0 < length) (hn : ‖normal‖ ≠ 0)
    (eqn : compact = length ^ 3 • dualStretch scale normal) :
    0 < weightedNormalSq (scale ^ 2) compact ∧ ‖compact‖ ≠ 0 ∧
      √(1 - (1 - scale ^ 2) * (direction compact 2) ^ 2) = length ^ 3 * scale * ‖normal‖ / ‖compact‖ := by
  have w : weightedNormalSq (scale ^ 2) compact = length ^ 6 * scale ^ 2 * ‖normal‖ ^ 2 := by rw [eqn,weighted_dual_sq]
  have hpos : 0 < weightedNormalSq (scale ^ 2) compact := w ▸ by positivity
  have nz : compact ≠ 0 := by rintro rfl; simp [weightedNormalSq] at hpos
  have cn := norm_ne_zero_iff.mpr nz
  refine ⟨hpos,cn,?_⟩
  have square : 1 - (1 - scale ^ 2) * (direction compact 2) ^ 2 = (length ^ 3 * scale * ‖normal‖ / ‖compact‖) ^ 2 := by
    change 1 - (1-scale^2) * (‖compact‖⁻¹ * compact 2) ^ 2 = _
    rw [weightedNormalSq_eq] at w
    field_simp [cn]
    linear_combination w
  rw [square,Real.sqrt_sq (by positivity)]

end Cartan.FittedTraceDilationLaw
