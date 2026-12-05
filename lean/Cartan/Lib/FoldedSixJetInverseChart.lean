import Cartan.Lib.FoldedSixJetRowChart
import Cartan.Lib.FoldedHessianMeridianCharts

noncomputable section

namespace Cartan.FoldedSixJetInverseChart

open Function Set Filter Topology Folded FoldedSquareTube FoldedCenterPreparation
open FoldedSixJetRowChart SquareRadialSelector FoldedHessianMeridianJet

abbrev points (data : MovingData) (param : ℝ) (change : Parameter) := sectionSlice (sectionAt data param change)

theorem points_zero (data : MovingData) (param : ℝ) : points data param 0 = angularSlice data param := by
  simp only [points, sectionAt, rowsAt_zero, FoldedFittedCenterHessian.fitted_slice]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
theorem local_chart {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) {site : Site}
    (hl : site.2 ∈ labels) : ∃ field : Parameter × Site → Vec 3, ContDiffAt ℝ 6 field (0,site) ∧
      ∀ᶠ arg : Parameter × Site in 𝓝 (0,site), RadialDescent (sectionAt data param arg.1) →
        uncurry (fiberField field arg.1) =ᶠ[𝓝 arg.2] uncurry (points data param arg.1) := by
  let origin : Parameter × Site := (0,site)
  let square := FoldedSlice.targetLevel site.1
  let original := roundSection data (fittedRows data param)
  let radial := root original square site.2
  have inside := FoldedSlice.targetLevel_mem site.1
  have hr : radial ∈ Ioo (0 : ℝ) 1 := root_interior desc inside site.2
  have he : level original radial site.2 = square := (root_spec desc (Ioo_subset_Icc_self inside) site.2).2
  let residual := fun arg : (Parameter × Site) × ℝ => level (sectionAt data param arg.1.1) arg.2 arg.1.2.2 - FoldedSlice.targetLevel arg.1.2.1
  have smooth : ContDiffAt ℝ 6 residual (origin,radial) := by
    have ray := section_regular (site := (origin,radial)) tube (rad := Prod.snd) (label := fun arg => arg.1.2.2)
      (change := fun arg => arg.1.1) (by fun_prop) (by fun_prop) (by fun_prop) hr
    apply (((contDiffAt_piLp 2).mp ray 2).pow 2).sub
    unfold FoldedSlice.targetLevel
    fun_prop (disch := positivity)
  have along : (fun value => residual (origin,value)) = fun value => level original value site.2 - square := by
    simp [origin, residual, sectionAt, original, square]
  have hneg := (level_data desc site.2).2.2 radial (Ioo_subset_Icc_self hr)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)] at hneg
  let diff := fderiv ℝ residual (origin,radial) ∘L ContinuousLinearMap.inr ℝ (Parameter × Site) ℝ
  have partialD : HasFDerivAt (fun value => residual (origin,value)) diff radial :=
    (smooth.differentiableAt (by decide)).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right origin radial)
  have dn : deriv (fun value => residual (origin,value)) radial ≠ 0 := by rw [along, deriv_sub_const]; exact hneg.ne
  have conjugate := partialD.differentiableAt.hasDerivAt.hasFDerivAt_equiv dn
  have inv : diff.IsInvertible := ⟨_, conjugate.unique partialD⟩
  have nonzero : (6 : WithTop ℕ∞) ≠ 0 := by decide
  let branch := smooth.implicitFunction nonzero inv
  have bs : ContDiffAt ℝ 6 branch origin := smooth.contDiffAt_implicitFunction nonzero inv
  have center : branch origin = radial := smooth.implicitFunction_apply_self nonzero inv
  have vanishes : residual (origin,radial) = 0 := by rw [congrFun along radial, he, sub_self]
  have localEq : ∀ᶠ arg in 𝓝 origin, RadialDescent (sectionAt data param arg.1) →
      branch arg = root (sectionAt data param arg.1) (FoldedSlice.targetLevel arg.2.1) arg.2.2 := by
    filter_upwards [bs.continuousAt.eventually_mem (Ioo_mem_nhds (center.symm ▸ hr.1) (center.symm ▸ hr.2)),
      smooth.eventually_apply_implicitFunction nonzero inv] with arg hrad hres descent
    exact eq_root descent (Ioo_subset_Icc_self (FoldedSlice.targetLevel_mem arg.2.1)) (Ioo_subset_Icc_self hrad)
      (sub_eq_zero.mp (hres.trans vanishes))
  let raw := fun arg : Parameter × Site => FoldedSlice.nonaxial (sectionAt data param arg.1 (beta (branch arg)) arg.2.2)
  have ray := section_regular (site := origin) tube (rad := branch) (label := fun arg => arg.2.2)
    (change := Prod.fst) bs (by fun_prop) (by fun_prop) (center.symm ▸ hr)
  have rawReg : ContDiffAt ℝ 6 raw origin := by
    apply (contDiffAt_piLp 2).2; intro index; fin_cases index <;> exact (contDiffAt_piLp 2).mp ray _
  have ref : direction (raw origin) = angularSlice data param site.1 site.2 := by
    rw [← FittedSquareLevels.fitted_at_log]
    change direction (raw origin) = sliceAtSquare original square site.2
    rw [slice_eq]; simp only [raw, origin, center, sectionAt, rowsAt_zero]; rfl
  have hn : raw origin ≠ 0 := by
    have unit := FoldedHessianMeridianCharts.fitted_unit data tube site
    intro hz; rw [← ref, hz] at unit; simpa [direction] using unit
  let field := fun arg => direction (raw arg)
  have agrees : ∀ᶠ arg in 𝓝 origin, RadialDescent (sectionAt data param arg.1) →
      field arg = points data param arg.1 arg.2.1 arg.2.2 := by
    filter_upwards [localEq] with arg h descent
    change direction (raw arg) = sliceAtSquare (sectionAt data param arg.1) (FoldedSlice.targetLevel arg.2.1) arg.2.2
    simp only [slice_eq, raw, h descent]
  refine ⟨field, SquareRoundSpatialModel.direction_regular rawReg hn, ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr agrees] with arg h descent
  have incl : ContinuousAt (fun pos : Site => (arg.1,pos)) arg.2 := by fun_prop
  filter_upwards [incl.tendsto h] with pos eqn using eqn descent

end Cartan.FoldedSixJetInverseChart
