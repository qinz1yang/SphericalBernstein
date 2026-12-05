import Cartan.Lib.SquareRoundSpatialModel
import Cartan.Lib.FoldedMeridianParallelFrame

noncomputable section

set_option maxHeartbeats 800000

namespace Cartan.SquarePerturbedInverseChart

open Set Filter Folded FoldedCenterPreparation FoldedSquareTube FoldedRowBanachParameter
open SquareRadialSelector SquareRoundSpatialModel
open scoped Topology

abbrev Base := Parameter × ℝ
abbrev Section (data : MovingData) (param : ℝ) (change : Parameter) :=
  roundSection data (model (fittedRows data param) change)
abbrev points (data : MovingData) (param : ℝ) (change : Parameter) := sliceAtSquare (Section data param change)

def Allowed (data : MovingData) (param : ℝ) (change : Parameter) :=
  RadialDescent (Section data param change) ∧ ∀ band value, value ∈ Icc (0 : ℝ) 1 →
    value ≤ clampedKnot 512 14 / 2 ∨ 1-clampedKnot 512 14 / 2 ≤ value →
    model (fittedRows data param) change band value = fittedRows data param band value

theorem allowed_zero {data : MovingData} {param : ℝ} (desc : RadialDescent (roundSection data (fittedRows data param))) :
    Allowed data param 0 := by refine ⟨by simpa only [Section, model_zero] using desc, ?_⟩; simp

theorem interior_chart {data : MovingData} {param square label : ℝ} (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (chart : FittedChart data param)
    (hu : square ∈ Ioo (0 : ℝ) 1) (hl : label ∈ labels) :
    ∃ curve : Base × ℝ → Vec 3, ContDiffAt ℝ 2 curve ((0, square),label) ∧
      ∀ᶠ arg in 𝓝 ((0, square), label), Allowed data param arg.1.1 → curve arg = points data param arg.1.1 arg.1.2 arg.2 := by
  let origin : Base × ℝ := ((0,square),label)
  let section₀ := roundSection data (fittedRows data param)
  let radial := root section₀ square label
  have hr := root_interior desc hu label
  have he := (root_spec desc (Ioo_subset_Icc_self hu) label).2
  change radial ∈ Ioo (0 : ℝ) 1 at hr
  change level section₀ radial label = square at he
  let residual := fun arg : (Base × ℝ) × ℝ => level (Section data param arg.1.1.1) arg.2 arg.1.2 - arg.1.1.2
  have smooth : ContDiffAt ℝ 2 residual (origin,radial) := by
    have ray := section_regular (site := (origin,radial)) tube (rad := Prod.snd) (label := fun arg => arg.1.2)
      (change := fun arg => arg.1.1.1) (by fun_prop) (by fun_prop) (by fun_prop) hr
    exact (((contDiffAt_piLp 2).mp ray 2).pow 2).sub (by fun_prop : ContDiffAt ℝ 2 (fun arg : (Base × ℝ) × ℝ => arg.1.1.2) _)
  have along : (fun value => residual (origin,value)) = fun value => level section₀ value label - square := by
    simp [origin,residual,Section,section₀]
  have hneg := (level_data desc label).2.2 radial (Ioo_subset_Icc_self hr)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)] at hneg
  let diff := fderiv ℝ residual (origin,radial) ∘L ContinuousLinearMap.inr ℝ (Base × ℝ) ℝ
  have partialD : HasFDerivAt (fun value => residual (origin,value)) diff radial :=
    (smooth.differentiableAt (by decide)).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right origin radial)
  have dn : deriv (fun value => residual (origin,value)) radial ≠ 0 := by
    rw [along, deriv_sub_const]; exact hneg.ne
  have conjugate := partialD.differentiableAt.hasDerivAt.hasFDerivAt_equiv dn
  have inv : diff.IsInvertible := ⟨_, conjugate.unique partialD⟩
  have nonzero : (2 : WithTop ℕ∞) ≠ 0 := by decide
  let branch := smooth.implicitFunction nonzero inv
  have branchSmooth : ContDiffAt ℝ 2 branch origin := smooth.contDiffAt_implicitFunction nonzero inv
  have center : branch origin = radial := smooth.implicitFunction_apply_self nonzero inv
  have baseZero : residual (origin,radial) = 0 := by rw [congrFun along radial, he, sub_self]
  have localEq : ∀ᶠ arg in 𝓝 origin, Allowed data param arg.1.1 → branch arg = root (Section data param arg.1.1) arg.1.2 arg.2 := by
    have inRad := branchSmooth.continuousAt.eventually_mem (Ioo_mem_nhds (center.symm ▸ hr.1) (center.symm ▸ hr.2))
    have inSq : ∀ᶠ arg : Base × ℝ in 𝓝 origin, arg.1.2 ∈ Ioo (0 : ℝ) 1 :=
      (continuous_snd.comp continuous_fst).continuousAt.eventually_mem (Ioo_mem_nhds hu.1 hu.2)
    filter_upwards [inRad, inSq, smooth.eventually_apply_implicitFunction nonzero inv] with arg hrad hsq hres allowed
    exact eq_root allowed.1 (Ioo_subset_Icc_self hsq) (Ioo_subset_Icc_self hrad) (sub_eq_zero.mp (hres.trans baseZero))
  let raw := fun arg : Base × ℝ => FoldedSlice.nonaxial (Section data param arg.1.1 (beta (branch arg)) arg.2)
  have ray := section_regular (site := origin) tube (rad := branch) (label := Prod.snd) (change := fun arg => arg.1.1)
    branchSmooth (by fun_prop) (by fun_prop) (center.symm ▸ hr)
  have rawSmooth : ContDiffAt ℝ 2 raw origin := by
    apply (contDiffAt_piLp 2).2; intro index; fin_cases index <;> exact (contDiffAt_piLp 2).mp ray _
  have normOne := (chart.signed square ⟨hu.1.le,hu.2⟩).norm_eq_one label hl
  have reference : direction (raw origin) = fittedPoints data param square label := by
    change direction (raw origin) = sliceAtSquare section₀ square label
    rw [slice_eq]; simp only [raw, center, origin, Section, model_zero]; rfl
  have rawNe : raw origin ≠ 0 := by intro hz; rw [← reference, hz] at normOne; simpa [direction] using normOne
  refine ⟨fun arg => direction (raw arg), direction_regular rawSmooth rawNe, ?_⟩
  filter_upwards [localEq] with arg h allowed
  simp only [points, slice_eq, raw, h allowed]

theorem cross_regular {space : Type*} [NormedAddCommGroup space] [NormedSpace ℝ space]
    {site : space} {left right : space → Vec 3} (hl : ContDiffAt ℝ 1 left site) (hr : ContDiffAt ℝ 1 right site) :
    ContDiffAt ℝ 1 (fun arg => crossVec (left arg) (right arg)) site := by
  have lc := (contDiffAt_piLp 2).mp hl
  have rc := (contDiffAt_piLp 2).mp hr
  apply (contDiffAt_piLp 2).mpr
  intro index; fin_cases index <;> apply ContDiffAt.sub <;> exact (lc _).mul (rc _)

theorem parallel_chart {data : MovingData} {param square : ℝ} {pair : ℝ × ℝ} (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (chart : FittedChart data param)
    (hu : square ∈ Ioo (0 : ℝ) 1) (hp : pair ∈ rectangle) :
    ∃ parallel : Base × (ℝ × ℝ) → Vec 3, ContDiffAt ℝ 1 parallel ((0, square),pair) ∧
      ∀ᶠ arg in 𝓝 ((0, square),pair), Allowed data param arg.1.1 → parallel arg = strip (points data param arg.1.1) arg.1.2 arg.2 := by
  let origin : Base × ℝ := ((0,square),pair.1)
  obtain ⟨curve, smooth, eq⟩ := interior_chart tube desc chart hu hp.1
  change ContDiffAt ℝ 2 curve origin at smooth
  let rate := fun arg : Base × ℝ => deriv (fun label => curve (arg.1,label)) arg.2
  have rateSmooth : ContDiffAt ℝ 1 rate origin := by
    have hf : ContDiffAt ℝ (1+1) (Function.uncurry (fun (arg : Base × ℝ) label => curve (arg.1,label))) (origin,origin.2) :=
      smooth.comp (origin,origin.2) (by fun_prop : ContDiffAt ℝ 2 (fun arg : (Base × ℝ) × ℝ => (arg.1.1,arg.2)) _)
    exact (hf.fderiv_succ (g := Prod.snd) (by fun_prop)).clm_apply (contDiffAt_const (c := (1 : ℝ)))
  have germ : ∀ᶠ arg in 𝓝 origin, Allowed data param arg.1.1 →
      (fun label => curve (arg.1,label)) =ᶠ[𝓝 arg.2] points data param arg.1.1 arg.1.2 := by
    filter_upwards [eventually_eventually_nhds.mpr eq] with arg hh allowed
    have pull : ContinuousAt (fun label : ℝ => (arg.1,label)) arg.2 := (continuous_const.prodMk continuous_id).continuousAt
    filter_upwards [pull.tendsto hh] with value hx using hx allowed
  have g₀ := germ.self_of_nhds (allowed_zero desc)
  change (fun label => curve ((0,square),label)) =ᶠ[𝓝 pair.1] points data param 0 square at g₀
  simp only [points, Section, model_zero] at g₀
  have normOne := (FoldedMeridianParallelFrame.unit_normal_frame (chart.signed square ⟨hu.1.le,hu.2⟩) hp.1
    (chart.immersed square ⟨hu.1.le,hu.2⟩ pair.1 hp.1)).1
  have crossNe : crossVec (curve origin) (rate origin) ≠ 0 := by
    change crossVec (curve ((0,square),pair.1)) (deriv (fun label => curve ((0,square),label)) pair.1) ≠ 0
    rw [show curve ((0,square),pair.1) = fittedPoints data param square pair.1 from g₀.eq_of_nhds, g₀.deriv_eq]
    exact NormedSpace.norm_normalize_eq_one_iff.mp normOne
  let unit := fun arg => direction (crossVec (curve arg) (rate arg))
  have unitSmooth : ContDiffAt ℝ 1 unit origin := direction_regular (cross_regular (smooth.of_le (by decide)) rateSmooth) crossNe
  let lift := fun arg : Base × (ℝ × ℝ) => (arg.1,arg.2.1)
  let site : Base × (ℝ × ℝ) := ((0,square),pair)
  have liftSmooth : ContDiffAt ℝ 1 lift site := by dsimp [lift]; fun_prop
  let parallel := fun arg : Base × (ℝ × ℝ) => Real.cos arg.2.2 • curve (lift arg) + Real.sin arg.2.2 • unit (lift arg)
  refine ⟨parallel, ?_, ?_⟩
  · exact ((by fun_prop : ContDiffAt ℝ 1 (fun arg : Base × (ℝ × ℝ) => Real.cos arg.2.2) site).smul
      ((smooth.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp (f := lift) site liftSmooth)).add
      ((by fun_prop : ContDiffAt ℝ 1 (fun arg : Base × (ℝ × ℝ) => Real.sin arg.2.2) site).smul (unitSmooth.comp (f := lift) site liftSmooth))
  · filter_upwards [liftSmooth.continuousAt.tendsto germ] with arg h allowed
    have gg := h allowed
    let pts := points data param arg.1.1 arg.1.2
    have hpos : curve (lift arg) = pts arg.2.1 := gg.eq_of_nhds
    have hrate : rate (lift arg) = deriv pts arg.2.1 := gg.deriv_eq
    change Real.cos arg.2.2 • curve (lift arg) + Real.sin arg.2.2 • direction (crossVec (curve (lift arg)) (rate (lift arg))) = _
    rw [hpos, hrate]; rfl

end Cartan.SquarePerturbedInverseChart
