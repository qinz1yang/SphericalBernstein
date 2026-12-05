import Cartan.Lib.BindingPolarMetricModel

noncomputable section

open Set Filter Metric Topology
open scoped ContDiff

namespace Cartan.BindingSheetFrameEstimates

open FoldedBindingCollar BindingPolarMetricModel

def reference (label : ℝ) : Vec 3 := !₂[Real.cos label, Real.sin label, 0]

def tangent (label : ℝ) : Vec 3 := !₂[-Real.sin label, Real.cos label, 0]

theorem reference_deriv (label : ℝ) : HasDerivAt reference (tangent label) label := by
  apply hasDerivAt_vector
  intro index
  fin_cases index
  · exact Real.hasDerivAt_cos label
  · exact Real.hasDerivAt_sin label
  · exact hasDerivAt_const _ _

theorem reference_norm (label : ℝ) : ‖reference label‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [reference, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.cos_sq_add_sin_sq]

theorem tangent_norm (label : ℝ) : ‖tangent label‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  simp [tangent, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sin_sq_add_cos_sq]

private theorem at_zero (label amp : ℝ) (small : |amp| ≤ 1 / 2^23) :
    ‖limitAngular label amp - reference label‖ < 1/128 ∧
    ‖limitLabel label amp - tangent label‖ < 1/128 ∧ ‖limitHeight label amp‖ < 3 := by
  let vertical : Vec 3 := !₂[0,0,1]
  have vert : ‖vertical‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    norm_num [vertical, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have closeCos : |Real.cos amp - 1| ≤ |amp| := by simpa using Real.abs_cos_sub_cos_le amp 0
  have closeSin := Real.abs_sin_le_abs (x := amp)
  have point : limitAngular label amp - reference label = (Real.cos amp - 1) • reference label +
      Real.sin amp • vertical := by
    ext index; fin_cases index <;> simp [reference, limitAngular, vertical] <;> ring
  have along : limitLabel label amp - tangent label = (Real.cos amp - 1) • tangent label := by
    ext index; fin_cases index <;> simp [tangent, limitLabel] <;> ring
  have up : limitHeight label amp = -Real.sin amp • reference label + Real.cos amp • vertical := by
    ext index; fin_cases index <;> simp [reference, limitHeight, vertical]
  rw [point, along, up]
  have size := norm_add_le ((Real.cos amp-1) • reference label) (Real.sin amp • vertical)
  have other := norm_add_le (-Real.sin amp • reference label) (Real.cos amp • vertical)
  simp only [norm_smul, Real.norm_eq_abs, reference_norm, tangent_norm, vert, mul_one, abs_neg] at size other ⊢
  exact ⟨by linarith only [size, closeCos, closeSin, small], by linarith only [closeCos, small],
    by linarith only [other, Real.abs_sin_le_one amp, Real.abs_cos_le_one amp]⟩

def FrameBounds {param sectionMap} (polar : PolarFrame param sectionMap) (radial label amp : ℝ) : Prop :=
  let site : Site := (radial, label, amp)
  let linear := fderiv ℝ (angular polar) site
  ‖angular polar site - reference label‖ < 1/128 ∧
    ‖linear (radial, 0, 0)‖ < 1/128 ∧
    ‖linear (0, 1, 0) - tangent label‖ < 1/128 ∧ ‖linear (0, 0, 1)‖ < 3

theorem collar {param sectionMap} (polar : PolarFrame param sectionMap) :
    ∃ width > (0 : ℝ), width ≤ polar.width ∧ ∀ radial ∈ Icc 0 width,
      ∀ label ∈ Icc 0 (Real.pi/6), ∀ amp : ℝ, |amp| ≤ 1/2^23 → FrameBounds polar radial label amp := by
  let box := Icc (0 : ℝ) (Real.pi/6) ×ˢ Icc (-(1/2^23 : ℝ)) (1/2^23)
  have near (pair : ℝ × ℝ) (valid : pair ∈ box) :
      ∀ᶠ site : Site in 𝓝 ((0 : ℝ), pair), FrameBounds polar site.1 site.2.1 site.2.2 := by
    let site : Site := (0, pair)
    have reg := angular_smooth polar (site := site) ⟨le_rfl, polar.positive.le⟩ valid.1
    have diff := reg.continuousAt_fderiv (by simp)
    have ref : ContinuousAt (fun arg : Site => reference arg.2.1) site :=
      (reference_deriv pair.1).continuousAt.comp (f := fun arg : Site => arg.2.1) (x := site) continuousAt_snd.fst
    have tan : ContinuousAt (fun arg : Site => tangent arg.2.1) site := by
      unfold tangent
      fun_prop
    have point := (reg.continuousAt.sub ref).norm
    have radial := (diff.clm_apply (show ContinuousAt (fun arg : Site => (arg.1, (0:ℝ), (0:ℝ))) site by fun_prop)).norm
    have along := ((diff.clm_apply (continuousAt_const (y := ((0:ℝ),(1:ℝ),(0:ℝ))))).sub tan).norm
    have up := (diff.clm_apply (continuousAt_const (y := ((0:ℝ),(0:ℝ),(1:ℝ))))).norm
    obtain ⟨pointSmall, tangentSmall, heightSmall⟩ := at_zero pair.1 pair.2 (abs_le.mpr valid.2)
    have cLabel := congrFun (columns_zero polar valid.1 pair.2) 1
    have cHeight := congrFun (columns_zero polar valid.1 pair.2) 2
    change fderiv ℝ (angular polar) site (0,1,0) = limitLabel pair.1 pair.2 at cLabel
    change fderiv ℝ (angular polar) site (0,0,1) = limitHeight pair.1 pair.2 at cHeight
    obtain ⟨label,amp⟩ := pair
    apply Filter.Eventually.and (point.eventually_lt_const _) (Filter.Eventually.and (radial.eventually_lt_const _)
      (Filter.Eventually.and (along.eventually_lt_const _) (up.eventually_lt_const _)))
    · change ‖angular polar (0,label,amp) - reference label‖ < 1/128
      rwa [angular_zero polar valid.1 amp]
    · change ‖fderiv ℝ (angular polar) site (0 : Site)‖ < 1/128
      norm_num
    · change ‖fderiv ℝ (angular polar) site (0,1,0) - tangent label‖ < 1/128
      rwa [cLabel]
    · change ‖fderiv ℝ (angular polar) site (0,0,1)‖ < 3
      rwa [cHeight]
  have uniform := (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    (P := fun radial (pair : ℝ × ℝ) => FrameBounds polar radial pair.1 pair.2) near
  obtain ⟨width, positive, bounds⟩ := Metric.mem_nhds_iff.mp uniform
  refine ⟨min (width/2) polar.width, lt_min (by linarith) polar.positive, min_le_right .., ?_⟩
  intro radial short label valid amp small
  apply bounds (show radial ∈ ball 0 width by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg short.1]
    linarith only [short.2.trans (min_le_left ..), positive]) (label, amp)
  exact ⟨valid, abs_le.mp small⟩

end Cartan.BindingSheetFrameEstimates
