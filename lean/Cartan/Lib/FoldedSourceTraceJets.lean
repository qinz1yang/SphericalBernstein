import Cartan.Lib.SquareRoundSpatialModel
import Cartan.Lib.FoldedPhysicalTraceFrame
import Cartan.Lib.FoldedBufferRadialRecovery

noncomputable section

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedSourceTraceJets

set_option maxHeartbeats 1200000

open Folded FoldedRowBanachParameter FoldedMeridianCofactor FoldedPhysicalTraceFrame

abbrev Site := ℝ × ℝ
abbrev Joint := (Parameter × ℝ) × ℝ
abbrev rowsAt (data : MovingData) (param : ℝ) (change : Parameter) := model (fittedRows data param) change
abbrev ray (data : MovingData) (param : ℝ) (change : Parameter) := physical data (rowsAt data param change) param

def joined {V : Type*} (family : Parameter → Field V) (point : Joint) := family point.1.1 point.1.2 point.2

def band := Ioo (0 : ℝ) (Real.pi / 2)

theorem radial_mem {angle : ℝ} (hb : angle ∈ band) : Real.sin angle ^ 2 ∈ Ioo (0 : ℝ) 1 := by
  have pos := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2, Real.pi_pos])
  have cosPos := Real.cos_pos_of_mem_Ioo (show angle ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩)
  exact ⟨sq_pos_of_pos pos, by linarith [Real.sin_sq_add_cos_sq angle, sq_pos_of_pos cosPos]⟩

theorem compact_regular {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {point : Joint} (hb : point.1.2 ∈ band) :
    ContDiffAt ℝ 2 (joined (fun change => roundSection data (rowsAt data param change))) point := by
  have hs := SquareRoundSpatialModel.section_regular (site := point) tube
    (rad := fun arg : Joint => Real.sin arg.1.2 ^ 2) (label := Prod.snd) (change := fun arg => arg.1.1)
    (by fun_prop) (by fun_prop) (by fun_prop) (radial_mem hb)
  apply hs.congr_of_eventuallyEq
  have hloc : ContinuousAt (fun arg : Joint => arg.1.2) point := by fun_prop
  filter_upwards [hloc.eventually_mem (Ioo_mem_nhds hb.1 hb.2)] with arg inside
  rw [show SquareRadialSelector.beta (Real.sin arg.1.2 ^ 2) = arg.1.2 from
    FoldedBufferRadialRecovery.beta_of_radius (Ioo_subset_Icc_self inside)]
  rfl

theorem compact_unit {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (angle label : ℝ) : ‖roundSection data rows angle label‖ = 1 :=
  FoldedSectionNormalization.roundSection_unit _ _ _ _ (SquareRoundSpatialModel.factor_pos tube
    (FoldedBufferRadialRecovery.radius_mem angle) label)

theorem ray_regular {data : MovingData} {param : ℝ} (hp : 0 < param) (tube : BufferedTube data param)
    {point : Joint} (hb : point.1.2 ∈ band) : ContDiffAt ℝ 2 (joined (ray data param)) point := by
  let sectionMap := joined (fun change => roundSection data (rowsAt data param change))
  let scaled := fun arg : Joint => (!₂[sectionMap arg 0, sectionMap arg 1, sectionMap arg 2 / √param,
    sectionMap arg 3] : Vec 4)
  have slots := (contDiffAt_piLp 2).mp (compact_regular tube hb)
  have regular : ContDiffAt ℝ 2 scaled point := by
    apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index
    · exact slots 0
    · exact slots 1
    · exact (slots 2).div_const _
    · exact slots 3
  apply SquareRoundSpatialModel.direction_regular (vec := scaled) regular
  exact FoldedPhysicalCenterFrame.dilation_raw_ne_zero hp (compact_unit tube _ _ _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def rate (index : Fin 2) (family : Parameter → Field V) (change : Parameter) := derivAxis index (family change)

theorem partial_regular {family : Parameter → Field V} {point : Joint} {order : ℕ}
    (smooth : ContDiffAt ℝ (order + 1 : ℕ) (joined family) point) (index : Fin 2) :
    ContDiffAt ℝ order (joined (rate index family)) point := by
  let dir : Joint := if index = 0 then ((0,1),0) else ((0,0),1)
  have derivative := (smooth.fderiv_right (m := order) (by norm_cast)).clm_apply (contDiffAt_const (c := dir))
  apply derivative.congr_of_eventuallyEq
  filter_upwards [(smooth.of_le (show (1 : ℕ∞ω) ≤ (↑(order+1 : ℕ) : ℕ∞ω) by norm_cast; omega)).eventually
    (by decide)] with arg harg
  have hd := (harg.differentiableAt (by decide)).hasFDerivAt
  by_cases idx : index = 0
  · have line : HasDerivAt (fun t : ℝ => ((arg.1.1, t), arg.2)) (((0,1),0) : Joint) arg.1.2 :=
      (((hasDerivAt_const _ arg.1.1).prodMk (hasDerivAt_id _)).prodMk (hasDerivAt_const _ arg.2))
    simpa only [Function.comp_def, joined, rate, derivAxis, if_pos idx, dir] using (hd.comp_hasDerivAt arg.1.2 line).deriv
  · have line : HasDerivAt (fun t : ℝ => (arg.1, t)) ((0,1) : Joint) arg.2 :=
      (hasDerivAt_const _ arg.1).prodMk (hasDerivAt_id _)
    simpa only [Function.comp_def, joined, rate, derivAxis, if_neg idx, dir, Prod.zero_eq_mk] using (hd.comp_hasDerivAt arg.2 line).deriv

def fixedFrame (points : Field (Vec 4)) (site : Site) : Prop :=
  (metric points site).det ≠ 0 ∧ areaNormal (points site.1 site.2)
    (derivAxis 0 points site.1 site.2) (derivAxis 1 points site.1 site.2) ≠ 0

theorem frame_regular_two {family : Parameter → Field (Vec 4)} {point : Joint}
    (smooth : ContDiffAt ℝ 2 (joined family) point)
    (frame : fixedFrame (family point.1.1) (point.1.2, point.2)) :
    ContDiffAt ℝ 1 (joined (fun change => compactNormal (family change))) point ∧
    ContinuousAt (fun arg : Joint => meridianTrace (family arg.1.1) (arg.1.2, arg.2)) point := by
  have vel := partial_regular (order := 1) smooth
  let area : Vec 4 × (Vec 4 × Vec 4) → Vec 4 := fun triple => areaNormal triple.1 triple.2.1 triple.2.2
  have areaReg : ContDiff ℝ ∞ area := contDiff_iff_contDiffAt.mpr fun _ =>
    area_smooth (by fun_prop) (by fun_prop) (by fun_prop)
  have unit := SquareRoundSpatialModel.direction_regular (vec := fun arg : Joint => area
      (joined family arg, joined (rate 0 family) arg, joined (rate 1 family) arg))
    ((areaReg.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.comp point
      ((smooth.of_le (by decide)).prodMk ((vel 0).prodMk (vel 1)))) frame.2
  refine ⟨unit, ?_⟩
  have inv (row col : Fin 2) := Angular.contDiffAt_coordinateInv
    (field := fun arg : Joint => metric (family arg.1.1) (arg.1.2, arg.2))
    (fun i j => (vel i).inner ℝ (vel j)) frame.1 row col
  apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
  unfold meridianTrace Matrix.trace Matrix.diag
  apply ContDiffAt.sum
  intro index _
  simp only [Matrix.mul_apply]
  apply ContDiffAt.sum
  intro slot _
  exact ((inv index slot).of_le (by decide)).mul
    ((partial_regular (order := 0) (vel index) slot).inner ℝ (unit.of_le (by decide)))

end Cartan.FoldedSourceTraceJets
