import Cartan.Lib.FoldedEndpointSignedGraph
import Cartan.Lib.FoldedMeridianFrameRegularity
import Cartan.Lib.FoldedMeridianSampling
import Cartan.Lib.FoldedMeridianUndilation
import Cartan.Lib.SquarePerturbedInverseChart

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

set_option maxHeartbeats 900000

namespace Cartan.FoldedEndpointRegularSlice

open Folded FoldedSlice FoldedCenterPreparation SquareRadialSelector

theorem round_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band)) {site : ℝ × ℝ}
    (positive : 0 < Real.sin site.1 ^ 2) : ContDiffAt ℝ ∞ (uncurry (roundSection data rows)) site := by
  let radial (point : ℝ × ℝ) := Real.sin point.1 ^ 2
  let sine (point : ℝ × ℝ) := Real.sin (3 * point.2)
  have radSmooth : ContDiffAt ℝ ∞ radial site := contDiffAt_fst.sin.pow 2
  have sinSmooth : ContDiffAt ℝ ∞ sine site := (contDiffAt_const.mul contDiffAt_snd).sin
  have mem : radial site ∈ Icc (0 : ℝ) 1 := ⟨positive.le, Real.sin_sq_le_one _⟩
  have firstPos : 0 < firstScale := by norm_num [firstScale]
  have secondPos : 0 < secondScale := by norm_num [secondScale]
  have splinePos : 0 < splineScale := by norm_num [splineScale]
  have secondNe : native secondScale (radial site) ≠ 0 :=
    (div_pos positive (FittedSquareModel.stretch_positive secondPos mem)).ne'
  have splineNe : native splineScale (radial site) ≠ 0 :=
    (div_pos positive (FittedSquareModel.stretch_positive splinePos mem)).ne'
  have seedSmooth : ContDiffAt ℝ ∞ (fun point => seedAngle firstScale secondScale data.seed
      (radial point) (sine point)) site := by unfold seedAngle; fun_prop (disch := assumption)
  have valueSmooth : ContDiffAt ℝ ∞ (fun point => native splineScale (radial point)) site := by
    fun_prop (disch := assumption)
  have angleSmooth := seedSmooth.add (((valueSmooth.sqrt splineNe).pow 3).mul (ContDiffAt.sum (s := Finset.univ)
    fun band _ => (legendre_regular (2 * band.val + 1) sinSmooth).mul ((regular band).contDiffAt.comp site valueSmooth)))
  have normalPos := (FittedSquareLevels.radial_facts tube site.2 mem).1
  rw [← baseNormal_norm_sq] at normalPos
  have normalNe : baseNormal data.base site.1 site.2 ≠ 0 := by rintro zero; simp [zero] at normalPos
  have frameSmooth := FoldedMeridianFrameRegularity.smooth_frame data.base site normalNe
  exact (angleSmooth.cos.smul (contDiffAt_fst.comp site frameSmooth)).add
    (angleSmooth.sin.smul (contDiffAt_snd.comp site frameSmooth))

private theorem beta_smooth {radial : ℝ} (inside : radial ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ ∞ beta radial := by
  have lo := Real.sqrt_nonneg radial
  have hi : √radial < 1 := (Real.sqrt_lt' one_pos).mpr (by simpa using inside.2)
  exact (Real.contDiffAt_arcsin (by linarith : √radial ≠ -1) hi.ne).comp radial
    (contDiffAt_id.sqrt inside.1.ne')

theorem root_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) {square : ℝ} (inside : square ∈ Ioo (0 : ℝ) 1)
    (label : ℝ) : ContDiffAt ℝ ∞ (uncurry (root (roundSection data rows))) (square, label) := by
  let sectionMap := roundSection data rows
  let origin := (square, label)
  let radial := SquareRadialSelector.root sectionMap square label
  have hr : radial ∈ Ioo (0 : ℝ) 1 := root_interior buffer.radial inside label
  have he : level sectionMap radial label = square := (root_spec buffer.radial (Ioo_subset_Icc_self inside) label).2
  let residual := fun arg : (ℝ × ℝ) × ℝ => level sectionMap arg.2 arg.1.2 - arg.1.1
  have centerSmooth := round_smooth tube regular (site := (beta radial,label))
    ((sin_beta_sq (Ioo_subset_Icc_self hr)).symm ▸ hr.1)
  have inputs : ContDiffAt ℝ ∞ (fun arg : (ℝ × ℝ) × ℝ => (beta arg.2, arg.1.2)) (origin,radial) :=
    ((beta_smooth hr).comp (origin,radial) contDiffAt_snd).prodMk (contDiffAt_snd.comp (origin,radial) contDiffAt_fst)
  have smooth : ContDiffAt ℝ ∞ residual (origin,radial) :=
    (((contDiffAt_piLp 2).mp (centerSmooth.comp (origin,radial) inputs) 2).pow 2).sub
      (contDiffAt_fst.comp (origin,radial) contDiffAt_fst)
  have hneg := (level_data buffer.radial label).2.2 radial (Ioo_subset_Icc_self hr)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)] at hneg
  let partialMap := fderiv ℝ residual (origin,radial) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have partialD : HasFDerivAt (fun value => residual (origin,value)) partialMap radial :=
    (smooth.differentiableAt (by simp)).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right origin radial)
  have dn : deriv (fun value => residual (origin,value)) radial ≠ 0 := by
    change deriv (fun value => level sectionMap value label - square) radial ≠ 0
    rw [deriv_sub_const]; exact hneg.ne
  have inv : partialMap.IsInvertible := ⟨_, partialD.differentiableAt.hasDerivAt.hasFDerivAt_equiv dn |>.unique partialD⟩
  have order : (∞ : ℕ∞ω) ≠ 0 := by simp
  let branch := smooth.implicitFunction order inv
  have branchSmooth : ContDiffAt ℝ ∞ branch origin := smooth.contDiffAt_implicitFunction order inv
  have center : branch origin = radial := smooth.implicitFunction_apply_self order inv
  have zero : residual (origin,radial) = 0 := sub_eq_zero.mpr he
  apply branchSmooth.congr_of_eventuallyEq
  have inRad := branchSmooth.continuousAt.eventually_mem (Ioo_mem_nhds (center.symm ▸ hr.1) (center.symm ▸ hr.2))
  have inSq : ∀ᶠ arg : ℝ × ℝ in 𝓝 origin, arg.1 ∈ Ioo (0 : ℝ) 1 :=
    continuous_fst.continuousAt.eventually_mem (Ioo_mem_nhds inside.1 inside.2)
  filter_upwards [inRad, inSq, smooth.eventually_apply_implicitFunction order inv] with arg hrad hsq hres
  exact (eq_root buffer.radial (Ioo_subset_Icc_self hsq) (Ioo_subset_Icc_self hrad)
    (sub_eq_zero.mp (hres.trans zero))).symm

theorem square_slice {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {rows : BandRows} (regular : ∀ band, ContDiff ℝ ∞ (rows band))
    (buffer : SectionBuffer (roundSection data rows)) {square label : ℝ}
    (inside : square ∈ Ioo (0 : ℝ) 1) (valid : label ∈ SharpContinuation.labels) :
    ContDiffAt ℝ ∞ (uncurry (sliceAtSquare (roundSection data rows))) (square, label) ∧
      ‖sliceAtSquare (roundSection data rows) square label‖ = 1 := by
  let sectionMap := roundSection data rows
  let radial := SquareRadialSelector.root sectionMap square label
  let point := sectionMap (beta radial) label
  have hr : radial ∈ Ioo (0 : ℝ) 1 := root_interior buffer.radial inside label
  have he : point 2 ^ 2 = square := (root_spec buffer.radial (Ioo_subset_Icc_self inside) label).2
  have unit : ‖point‖ = 1 := FoldedMeridianUndilation.roundSection_unit data rows (beta := beta radial) tube valid
  have hn : nonaxial point ≠ 0 := by
    intro zero
    have hs := FoldedMeridianSampling.meridian_norm_split point
    rw [unit, zero, norm_zero, he] at hs
    linarith [inside.2]
  let input := fun arg : ℝ × ℝ => (beta (SquareRadialSelector.root sectionMap arg.1 arg.2), arg.2)
  have rootReg : ContDiffAt ℝ ∞ (uncurry (SquareRadialSelector.root sectionMap)) (square,label) :=
    root_smooth tube regular buffer inside label
  have betaReg : ContDiffAt ℝ ∞ SquareRadialSelector.beta ((uncurry (SquareRadialSelector.root sectionMap)) (square,label)) := beta_smooth hr
  have inputs : ContDiffAt ℝ ∞ input (square,label) :=
    (ContDiffAt.comp (f := uncurry (SquareRadialSelector.root sectionMap)) (g := SquareRadialSelector.beta)
      (square,label) betaReg rootReg).prodMk contDiffAt_snd
  have centerSmooth : ContDiffAt ℝ ∞ (uncurry sectionMap) (input (square,label)) :=
    round_smooth tube regular (site := (beta radial,label)) ((sin_beta_sq (Ioo_subset_Icc_self hr)).symm ▸ hr.1)
  have ray : ContDiffAt ℝ ∞ (uncurry sectionMap ∘ input) (square,label) := centerSmooth.comp (square,label) inputs
  let raw := fun arg : ℝ × ℝ => nonaxial ((uncurry sectionMap ∘ input) arg)
  have rawSmooth : ContDiffAt ℝ ∞ raw (square,label) := by
    apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index
    · exact (contDiffAt_piLp 2).mp ray 0
    · exact (contDiffAt_piLp 2).mp ray 1
    · exact (contDiffAt_piLp 2).mp ray 3
  have ident : uncurry (sliceAtSquare sectionMap) = fun arg => direction (raw arg) :=
    funext fun arg => slice_eq sectionMap arg.1 arg.2
  constructor
  · change ContDiffAt ℝ ∞ (uncurry (sliceAtSquare sectionMap)) (square,label)
    rw [ident]
    exact SquareRoundSpatialModel.direction_regular (vec := raw) rawSmooth hn
  · rw [slice_eq]
    exact norm_smul_inv_norm (𝕜 := ℝ) hn

end Cartan.FoldedEndpointRegularSlice
