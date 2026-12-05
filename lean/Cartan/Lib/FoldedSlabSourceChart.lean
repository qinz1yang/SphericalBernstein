import Cartan.Lib.FoldedHessianMeridianUniform
import Cartan.Lib.FoldedPhysicalCenterFrame
import Cartan.Lib.FoldedBufferRadialRecovery

noncomputable section

open Set Filter Function Topology

namespace Cartan.FoldedSlabSourceChart

open Folded FoldedSquareTube FoldedRowBanachParameter SquarePerturbedInverseChart SquareRadialSelector
open SquareRoundSpatialModel FoldedPhysicalCenterFrame

abbrev Site := ℝ × ℝ
abbrev Args := Parameter × Site
abbrev modelSection := SquarePerturbedInverseChart.Section
abbrev modelPhysical (data : MovingData) (param : ℝ) (change : Parameter) :=
  dilatedSection param (modelSection data param change)

def latitude (sectionMap : Field (Vec 4)) (axis label : ℝ) := beta (root sectionMap (axis ^ 2) label)

theorem beta_range {radial : ℝ} (inside : radial ∈ Ioo (0 : ℝ) 1) : beta radial ∈ Ioo (0 : ℝ) (Real.pi / 2) := by
  have low := Real.sqrt_pos.mpr inside.1
  have high : √radial < 1 := by nlinarith [Real.sq_sqrt inside.1.le, inside.2]
  exact ⟨Real.arcsin_pos.mpr low, Real.arcsin_lt_pi_div_two.mpr high⟩

theorem axis_square {axis : ℝ} (inside : axis ∈ Ioo (0 : ℝ) 1) : axis ^ 2 ∈ Ioo (0 : ℝ) 1 :=
  ⟨sq_pos_of_pos inside.1, by nlinarith [mul_pos inside.1 (sub_pos.mpr inside.2), inside.2]⟩

theorem unit_section {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (rows : BandRows) (angle label : ℝ) : ‖roundSection data rows angle label‖ = 1 :=
  FoldedSectionNormalization.roundSection_unit _ _ _ _ (factor_pos tube (FoldedBufferRadialRecovery.radius_mem angle) _)

theorem physical_joint {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {arg : Args} (inside : arg.2.1 ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    ContDiffAt ℝ 2 (fun pos : Args => modelPhysical data param pos.1 pos.2.1 pos.2.2) arg := by
  let rad := fun pos : Args => Real.sin pos.2.1 ^ 2
  have hsin := Real.sin_pos_of_pos_of_lt_pi inside.1 (by linarith [inside.2, Real.pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.1, Real.pi_pos], inside.2⟩
  have insideRad : rad arg ∈ Ioo (0 : ℝ) 1 :=
    ⟨sq_pos_of_pos hsin, by dsimp [rad]; nlinarith [Real.sin_sq_add_cos_sq arg.2.1, sq_pos_of_pos hcos]⟩
  have ray := section_regular tube (rad := rad) (label := fun pos : Args => pos.2.2) (change := Prod.fst)
    (by dsimp [rad]; fun_prop) (by fun_prop) (by fun_prop) insideRad
  have direct : ContDiffAt ℝ 2 (fun pos : Args => modelSection data param pos.1 pos.2.1 pos.2.2) arg := by
    apply ray.congr_of_eventuallyEq
    have near : ∀ᶠ pos : Args in 𝓝 arg, pos.2.1 ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
      (continuous_fst.comp continuous_snd).continuousAt.eventually_mem (Ioo_mem_nhds inside.1 inside.2)
    filter_upwards [near] with pos hpos
    rw [show beta (rad pos) = pos.2.1 from FoldedBufferRadialRecovery.beta_of_radius (Ioo_subset_Icc_self hpos)]
  have slots := (contDiffAt_piLp 2).mp direct
  let rayAt := fun pos : Args => modelSection data param pos.1 pos.2.1 pos.2.2
  let raw := fun pos : Args => (!₂[rayAt pos 0,rayAt pos 1,rayAt pos 2 / √param,rayAt pos 3] : Vec 4)
  apply direction_regular (vec := raw) _ (dilation_raw_ne_zero hp (unit_section tube _ _ _))
  apply (contDiffAt_piLp 2).mpr
  intro slot
  fin_cases slot
  · exact slots 0
  · exact slots 1
  · exact (slots 2).div_const _
  · exact slots 3

theorem latitude_chart {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) {site : Site}
    (inside : site.1 ∈ Ioo (0 : ℝ) 1) : ∃ branch : Args → ℝ, ContDiffAt ℝ 2 branch (0,site) ∧
      branch (0,site) ∈ Ioo (0 : ℝ) (Real.pi / 2) ∧
      ∀ᶠ arg : Args in 𝓝 (0,site), RadialDescent (modelSection data param arg.1) →
        branch arg = latitude (modelSection data param arg.1) arg.2.1 arg.2.2 := by
  let origin : Args := (0,site)
  let ref := roundSection data (fittedRows data param)
  let radial := root ref (site.1 ^ 2) site.2
  have hs := axis_square inside
  have hr : radial ∈ Ioo (0 : ℝ) 1 := root_interior desc hs _
  let residual := fun arg : Args × ℝ => level (modelSection data param arg.1.1) arg.2 arg.1.2.2 - arg.1.2.1 ^ 2
  have smooth : ContDiffAt ℝ 2 residual (origin,radial) := by
    have ray := section_regular (site := (origin,radial)) tube (rad := Prod.snd)
      (label := fun arg => arg.1.2.2) (change := fun arg => arg.1.1) (by fun_prop) (by fun_prop) (by fun_prop) hr
    apply (((contDiffAt_piLp 2).mp ray 2).pow 2).sub
    fun_prop
  have along : (fun value => residual (origin,value)) = fun value => level ref value site.2 - site.1 ^ 2 := by
    simp [origin,residual,modelSection,Section,ref]
  have neg := (level_data desc site.2).2.2 radial (Ioo_subset_Icc_self hr)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)] at neg
  let diff := fderiv ℝ residual (origin,radial) ∘L ContinuousLinearMap.inr ℝ Args ℝ
  have hd : HasFDerivAt (fun value => residual (origin,value)) diff radial :=
    (smooth.differentiableAt (by decide)).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right origin radial)
  have dn : deriv (fun value => residual (origin,value)) radial ≠ 0 := by rw [along,deriv_sub_const]; exact neg.ne
  have inv : diff.IsInvertible := ⟨_, (hd.differentiableAt.hasDerivAt.hasFDerivAt_equiv dn).unique hd⟩
  have nz : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let branch := smooth.implicitFunction nz inv
  have bs : ContDiffAt ℝ 2 branch origin := smooth.contDiffAt_implicitFunction nz inv
  have atSite : branch origin = radial := smooth.implicitFunction_apply_self nz inv
  have br : branch origin ∈ Ioo (0 : ℝ) 1 := atSite.symm ▸ hr
  have vanish : residual (origin,radial) = 0 := by
    rw [congrFun along radial, show level ref radial site.2 = _ from (root_spec desc (Ioo_subset_Icc_self hs) site.2).2, sub_self]
  refine ⟨fun arg => beta (branch arg), beta_regular bs br, beta_range br, ?_⟩
  have near : ∀ᶠ arg : Args in 𝓝 origin, arg.2.1 ∈ Ioo (0 : ℝ) 1 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually_mem (Ioo_mem_nhds inside.1 inside.2)
  filter_upwards [bs.continuousAt (Ioo_mem_nhds br.1 br.2), near, smooth.eventually_apply_implicitFunction nz inv] with arg hb ha he hdsc
  exact congrArg beta (eq_root hdsc (Ioo_subset_Icc_self (axis_square ha)) (Ioo_subset_Icc_self hb) (sub_eq_zero.mp (he.trans vanish)))

end Cartan.FoldedSlabSourceChart
