import Cartan.Lib.FoldedSixPrimitiveParameter
import Cartan.Lib.FoldedMeridianFrameRegularity
import Cartan.Lib.FoldedHessianMeridianUniform

noncomputable section

namespace Cartan.FoldedSixJetSliceChart

open Set Filter Topology Folded FoldedCenterPreparation FoldedSlice FoldedSquareTube SquareRadialSelector
open FoldedSixPrimitiveParameter
open scoped ContDiff

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Site := ℝ × ℝ
abbrev Section (data : MovingData) (param : ℝ) (change : Parameter) := roundSection data (model (fittedRows data param) change)
abbrev points (data : MovingData) (param : ℝ) (change : Parameter) := sectionSlice (Section data param change)

theorem zero_points (data : MovingData) (param : ℝ) : points data param 0 = angularSlice data param := by
  simp only [points,Section,model_zero,FoldedFittedCenterHessian.fitted_slice]

private theorem section_regular {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {origin : Space}
    {rad label : Space → ℝ} {change : Space → Parameter} (hr : ContDiffAt ℝ 6 rad origin)
    (hl : ContDiffAt ℝ 6 label origin) (hc : ContDiffAt ℝ 6 change origin) (hm : rad origin ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 6 (fun arg => Section data param (change arg) (beta (rad arg)) (label arg)) origin := by
  let angle := fun arg => beta (rad arg)
  let radial := fun arg => Real.sin (angle arg)^2
  let sine := fun arg => Real.sin (3*label arg)
  let value := fun arg => native splineScale (radial arg)
  have small : √(rad origin) < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using hm.2)
  have ha : ContDiffAt ℝ 6 angle origin := (Real.contDiffAt_arcsin (by linarith [Real.sqrt_nonneg (rad origin)] : √(rad origin) ≠ -1) small.ne).comp origin (hr.sqrt hm.1.ne')
  have radialSmooth : ContDiffAt ℝ 6 radial origin := ha.sin.pow 2
  have sinSmooth : ContDiffAt ℝ 6 sine origin := (contDiffAt_const.mul hl).sin
  have inside : radial origin ∈ Ioo (0 : ℝ) 1 := by simpa only [radial,angle,sin_beta_sq (Ioo_subset_Icc_self hm)] using hm
  have fs : 0 < firstScale := by norm_num [firstScale]
  have ss : 0 < secondScale := by norm_num [secondScale]
  have sc : 0 < splineScale := by norm_num [splineScale]
  have secondNe := (native_interior ss inside).2.1.ne'
  have valueIn : value origin ∈ Ioo (0 : ℝ) 1 := (native_interior sc inside).2
  have hv : ContDiffAt ℝ 6 value origin := native_regular _ sc radialSmooth inside
  have rows (band : Fin 96) : ContDiffAt ℝ 6 (fun arg => model (fittedRows data param) (change arg) band (value arg)) origin :=
    ((FoldedRowBanachParameter.fitted_regular data param band valueIn).comp origin hv).add
      ((evaluate_smooth 6).contDiffAt.comp origin (hv.prodMk ((contDiffAt_pi.mp hc) band)))
  have seed : ContDiffAt ℝ 6 (fun arg => seedAngle firstScale secondScale data.seed (radial arg) (sine arg)) origin := by
    unfold seedAngle
    fun_prop (disch := assumption)
  have theta := seed.add (((hv.sqrt valueIn.1.ne').pow 3).mul (ContDiffAt.sum (s := Finset.univ)
    fun band _ => (legendre_regular (2*band.val+1) sinSmooth).mul (rows band)))
  have normalPos := (FittedSquareLevels.radial_facts tube (label origin) (Ioo_subset_Icc_self inside)).1
  change 0 < (baseFactors firstScale secondScale data.base (Real.sin (angle origin)^2) (Real.sin (3*label origin)^2)).2.1 at normalPos
  rw [← baseNormal_norm_sq] at normalPos
  have normalNe : baseNormal data.base (angle origin) (label origin) ≠ 0 := by rintro h; simp [h] at normalPos
  have frame := ((FoldedMeridianFrameRegularity.smooth_frame data.base (angle origin,label origin) normalNe).of_le
    (show (6 : WithTop ℕ∞) ≤ ∞ by decide)).comp origin (ha.prodMk hl)
  exact (theta.cos.smul (contDiffAt_fst.comp origin frame)).add (theta.sin.smul (contDiffAt_snd.comp origin frame))

theorem local_chart {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) {site : Site} :
    ∃ field : Parameter × Site → Vec 3, ContDiffAt ℝ 6 field (0,site) ∧
      ∀ᶠ arg in 𝓝 (0,site), RadialDescent (Section data param arg.1) → field arg = points data param arg.1 arg.2.1 arg.2.2 := by
  let origin : Parameter × Site := (0,site)
  let ref := roundSection data (fittedRows data param)
  let sq := targetLevel site.1
  let radial := root ref sq site.2
  have hi := targetLevel_mem site.1
  have hr : radial ∈ Ioo (0 : ℝ) 1 := root_interior desc hi _
  have he : level ref radial site.2 = sq := (root_spec desc (Ioo_subset_Icc_self hi) _).2
  let residual := fun arg : (Parameter × Site) × ℝ => level (Section data param arg.1.1) arg.2 arg.1.2.2 - targetLevel arg.1.2.1
  have smooth : ContDiffAt ℝ 6 residual (origin,radial) := by
    have ray := section_regular (origin := (origin,radial)) tube (rad := Prod.snd) (label := fun arg => arg.1.2.2)
      (change := fun arg => arg.1.1) (by fun_prop) (by fun_prop) (by fun_prop) hr
    exact (((contDiffAt_piLp 2).mp ray 2).pow 2).sub (by dsimp [targetLevel]; fun_prop (disch := positivity))
  have along : (fun value => residual (origin,value)) = fun value => level ref value site.2 - sq := by
    simp [origin,residual,Section,ref,sq]
  have hneg := (level_data desc site.2).2.2 radial (Ioo_subset_Icc_self hr)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)] at hneg
  let differential := fderiv ℝ residual (origin,radial) ∘L ContinuousLinearMap.inr ℝ (Parameter × Site) ℝ
  have partialD : HasFDerivAt (fun value => residual (origin,value)) differential radial :=
    (smooth.differentiableAt (by decide)).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right origin radial)
  have dn : deriv (fun value => residual (origin,value)) radial ≠ 0 := by rw [along,deriv_sub_const]; exact hneg.ne
  have conjugate := partialD.differentiableAt.hasDerivAt.hasFDerivAt_equiv dn
  have inv : differential.IsInvertible := ⟨_,conjugate.unique partialD⟩
  have orderNe : (6 : WithTop ℕ∞) ≠ 0 := by decide
  let branch := smooth.implicitFunction orderNe inv
  have branchSmooth : ContDiffAt ℝ 6 branch origin := smooth.contDiffAt_implicitFunction orderNe inv
  have center : branch origin = radial := smooth.implicitFunction_apply_self orderNe inv
  have baseZero : residual (origin,radial) = 0 := by rw [congrFun along radial,he,sub_self]
  have localEq : ∀ᶠ arg in 𝓝 origin, RadialDescent (Section data param arg.1) →
      branch arg = root (Section data param arg.1) (targetLevel arg.2.1) arg.2.2 := by
    have inRad := branchSmooth.continuousAt.eventually_mem (Ioo_mem_nhds (center.symm ▸ hr.1) (center.symm ▸ hr.2))
    filter_upwards [inRad,smooth.eventually_apply_implicitFunction orderNe inv] with arg hrad hres allowed
    exact eq_root allowed (Ioo_subset_Icc_self (targetLevel_mem _)) (Ioo_subset_Icc_self hrad) (sub_eq_zero.mp (hres.trans baseZero))
  let raw := fun arg : Parameter × Site => nonaxial (Section data param arg.1 (beta (branch arg)) arg.2.2)
  have ray := section_regular (origin := origin) tube (rad := branch) (label := fun arg => arg.2.2)
    (change := Prod.fst) branchSmooth (by fun_prop) (by fun_prop) (center.symm ▸ hr)
  have rawSmooth : ContDiffAt ℝ 6 raw origin := by
    apply (contDiffAt_piLp 2).2; intro index; fin_cases index <;> exact (contDiffAt_piLp 2).mp ray _
  have reference : direction (raw origin) = fittedPoints data param sq site.2 := by
    change direction (raw origin) = sliceAtSquare ref sq site.2
    rw [slice_eq]; simp only [raw,center,origin,Section,model_zero]; rfl
  have rawNe : raw origin ≠ 0 := by
    have unit := FittedSquareLevels.fitted_unit (square := sq) tube ⟨hi.1.le,hi.2⟩ site.2
    rw [← reference] at unit
    rintro hz; simpa [hz,direction] using unit
  refine ⟨fun arg => direction (raw arg), SquareRoundSpatialModel.direction_regular rawSmooth rawNe,?_⟩
  filter_upwards [localEq] with arg h allowed
  change direction (raw arg) = sliceAtSquare (Section data param arg.1) (targetLevel arg.2.1) arg.2.2
  rw [slice_eq]
  simp only [raw,h allowed]

theorem cap_germ {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) {rows : BandRows}
    (actual : RadialDescent (roundSection data rows)) (caps : SmoothCapRows (fittedRows data param) rows)
    {site : Site} (outside : targetLevel site.1 ∉ SquarePerturbedCapLevels.middleLevels data param) :
    Function.uncurry (sectionSlice (roundSection data rows)) =ᶠ[𝓝 site] Function.uncurry (angularSlice data param) := by
  have levelCont : ContinuousAt (fun arg : Site => targetLevel arg.1) site := by
    unfold targetLevel; fun_prop (disch := positivity)
  filter_upwards [levelCont.eventually_mem ((SquarePerturbedCapLevels.compact_levels tube).isClosed.isOpen_compl.mem_nhds outside)] with pos hpos
  let sq := targetLevel pos.1
  let ref := roundSection data (fittedRows data param)
  let radial := root ref sq pos.2
  have hi := Ioo_subset_Icc_self (targetLevel_mem pos.1)
  obtain ⟨hr,he⟩ := root_spec desc hi pos.2
  change radial ∈ Icc (0 : ℝ) 1 at hr
  change level ref radial pos.2 = sq at he
  have inCap : FoldedRadialRowCollars.InCap radial := by
    by_contra hn
    exact hpos ⟨(radial,regularLabel pos.2), FoldedRadialRowCollars.middle_of_not_cap hr (regularLabel_mem _) hn,
      (level_regularLabel data (fittedRows data param) radial pos.2).trans he⟩
  have eq : roundSection data rows (beta radial) pos.2 = ref (beta radial) pos.2 := by
    apply SquareRoundSpatialModel.round_congr
    intro band
    rw [sin_beta_sq hr]
    exact (caps band).2 _ (SquareRoundSpatialModel.native_mem hr) (inCap.imp LT.lt.le LT.lt.le)
  have same := eq_root actual (label := pos.2) hi hr (show level (roundSection data rows) radial pos.2 = sq by rw [level,eq]; exact he)
  change sliceAtSquare (roundSection data rows) sq pos.2 = angularSlice data param pos.1 pos.2
  rw [← FittedSquareLevels.fitted_at_log]
  change sliceAtSquare (roundSection data rows) sq pos.2 = sliceAtSquare ref sq pos.2
  change radial = root (roundSection data rows) sq pos.2 at same
  simp only [slice_eq,← same]
  exact congrArg (fun vec => direction (nonaxial vec)) eq

end Cartan.FoldedSixJetSliceChart
