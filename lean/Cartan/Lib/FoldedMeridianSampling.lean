import Cartan.Lib.FoldedBindingCollar
import Cartan.Lib.FoldedSliceSymmetry

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedMeridianSampling

open Folded FoldedSlice FoldedCenterPreparation FoldedBindingCollar

def scaled (param : ℝ) (point : Vec 4) : Vec 4 :=
  !₂[point 0, point 1, point 2 / √param, point 3]

theorem meridian_norm_split (point : Vec 4) : ‖point‖ ^ 2 = ‖nonaxial point‖ ^ 2 + point 2 ^ 2 := by
  rw [norm4_sq, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three, nonaxial, Real.norm_eq_abs, sq_abs]
  ring

theorem scaled_norm_split {param : ℝ} (positive : 0 < param) (point : Vec 4) :
    ‖scaled param point‖ ^ 2 = ‖nonaxial point‖ ^ 2 + point 2 ^ 2 / param := by
  rw [meridian_norm_split (scaled ..)]
  change _ + (point 2 / √param) ^ 2 = _
  rw [div_pow, Real.sq_sqrt positive.le]
  rfl

theorem radius_range {param : ℝ} (positive : 0 < param) (logq : ℝ) : radiusAt param logq ∈ Ioo 0 1 := by
  have he := Real.exp_pos (2*logq)
  exact ⟨Real.sqrt_pos.mpr (div_pos positive (by positivity)), (Real.sqrt_lt' one_pos).mpr
    (by rw [one_pow]; exact (div_lt_one (by positivity)).mpr (by linarith))⟩

theorem exists_logq {param radial : ℝ} (positive : 0 < param) (hr : radial ∈ Ioo 0 1) :
    ∃ logq, radiusAt param logq = radial := by
  have hr2 : 0 < 1 - radial^2 := by nlinarith [hr.1, hr.2, mul_pos (sub_pos.mpr hr.2) (by linarith [hr.1] : 0 < 1+radial)]
  let value := param * (1-radial^2) / radial^2
  have hv : 0 < value := div_pos (mul_pos positive hr2) (sq_pos_of_pos hr.1)
  refine ⟨Real.log value / 2, ?_⟩
  unfold radiusAt
  rw [show 2 * (Real.log value / 2) = Real.log value by ring, Real.exp_log hv]
  have he : param / (param + value) = radial^2 := by
    apply (div_eq_iff (by positivity : param + value ≠ 0)).mpr
    dsimp [value]; field_simp [hr.1.ne']; ring
  rw [he, Real.sqrt_sq hr.1.le]

theorem select_beta {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) {beta logq label : ℝ}
    (hl : label ∈ Icc (-(Real.pi/6)) (Real.pi/6)) (hb : beta ∈ Icc 0 (Real.pi/2))
    (level : (sectionMap beta label 2)^2 = targetLevel logq) : sectionBeta sectionMap logq label = beta := by
  let axial := fun radial => sectionMap (Real.arcsin (√radial)) label 2
  let func := fun radial => (axial radial)^2
  have negD := (buffer.radial label hl).2.2.2
  have hc : ContinuousOn func (Icc (0 : ℝ) 1) := fun radial hr =>
    (differentiableWithinAt_of_derivWithin_ne_zero (negD radial hr).ne).continuousWithinAt
  have anti : StrictAntiOn func (Icc (0 : ℝ) 1) := strictAntiOn_of_deriv_neg (convex_Icc ..) hc (by
    intro radial hr
    rw [interior_Icc] at hr
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
    exact negD radial (Ioo_subset_Icc_self hr))
  have hs : 0 ≤ Real.sin beta := Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2, Real.pi_pos])
  have recover : Real.arcsin (√(Real.sin beta ^ 2)) = beta := by
    rw [Real.sqrt_sq hs, Real.arcsin_sin (by linarith [hb.1, Real.pi_pos]) hb.2]
  have mem : Real.sin beta^2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, Real.sin_sq_le_one _⟩
  have eqn : func (Real.sin beta^2) = targetLevel logq := by simpa only [func, axial, recover] using level
  have single : {t ∈ Icc (0 : ℝ) 1 | func t = targetLevel logq} = {Real.sin beta^2} := by
    ext t
    exact ⟨fun ht => anti.injOn ht.1 mem (ht.2.trans eqn.symm), fun ht => by
      obtain rfl : t = Real.sin beta^2 := ht; exact ⟨mem,eqn⟩⟩
  change Real.arcsin (√(sInf {t ∈ Icc (0 : ℝ) 1 | func t = targetLevel logq})) = beta
  rw [single, csInf_singleton, recover]

theorem sample_coordinates {param logq : ℝ} {point : Vec 4} (hp : 0 < param) (unit : ‖point‖ = 1)
    (axis : 0 < point 2) (radial : ‖nonaxial point‖ / ‖scaled param point‖ = radiusAt param logq) :
    point 2 ^ 2 = targetLevel logq ∧ direction (scaled param point) =
      let angular := direction (nonaxial point)
      let radius := radiusAt param logq
      !₂[radius * angular 0, radius * angular 1, √(1-radius^2), radius * angular 2] := by
  let radius := radiusAt param logq
  let power := Real.exp (2*logq)
  have hpow : 0 < power := Real.exp_pos _
  have range := radius_range hp logq
  have hu := meridian_norm_split point
  rw [unit, one_pow] at hu
  have hd := scaled_norm_split hp point
  have hn : 0 < ‖scaled param point‖ := by
    apply lt_of_le_of_ne (norm_nonneg _) (fun eqn => ?_)
    rw [← eqn, zero_pow (by decide : 2 ≠ 0)] at hd
    linarith [sq_nonneg ‖nonaxial point‖, div_pos (sq_pos_of_pos axis) hp]
  have hratio : ‖nonaxial point‖ = radius * ‖scaled param point‖ := (div_eq_iff hn.ne').mp radial
  have hnax : 0 < ‖nonaxial point‖ := hratio ▸ mul_pos range.1 hn
  have hr : radius ^ 2 = param / (param + power) := Real.sq_sqrt (div_nonneg hp.le (by positivity))
  have hmul : ‖nonaxial point‖^2 * (param+power) = param * ‖scaled param point‖^2 := by
    rw [hratio, mul_pow, hr]; field_simp
  have scaledSq : param * ‖scaled param point‖ ^ 2 = param * ‖nonaxial point‖ ^ 2 + point 2 ^ 2 := by
    rw [hd]; field_simp
  have level : point 2 ^ 2 = targetLevel logq := by
    apply (eq_div_iff (by positivity : 1+power ≠ 0)).2
    change point 2 ^ 2 * (1+power) = power
    linear_combination -hmul - scaledSq - power * hu
  have haxis : (‖scaled param point‖⁻¹ * (point 2 / √param)) ^ 2 = 1-radius^2 := by
    rw [mul_pow, inv_pow, div_pow, Real.sq_sqrt hp.le]
    field_simp
    nlinarith only [scaledSq, congrArg (fun val : ℝ => val^2) hratio, hd,
      congrArg (fun val : ℝ => param * val^2) hratio]
  have ha : √(1-radius^2) = ‖scaled param point‖⁻¹ * (point 2 / √param) :=
    haxis ▸ Real.sqrt_sq (by positivity)
  have coord (arg : ℝ) : ‖scaled param point‖⁻¹ * arg = radius * (‖nonaxial point‖⁻¹ * arg) := by
    field_simp; linarith only [congrArg (· * arg) hratio]
  refine ⟨level, ?_⟩
  ext slot
  fin_cases slot
  · exact coord _
  · exact coord _
  · exact ha.symm
  · exact coord _

end Cartan.FoldedMeridianSampling
