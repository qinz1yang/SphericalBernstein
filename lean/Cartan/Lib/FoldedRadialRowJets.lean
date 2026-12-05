import Cartan.Lib.FoldedRadialRowModel
import Cartan.Lib.FoldedSliceFieldRegularity

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.FoldedRadialRowJets

open Folded FoldedSlice FoldedRadialRowModel FoldedCenterPreparation

theorem native_smooth {radial : ℝ} (hr : radial ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (native splineScale) radial :=
  native_regular _ (by norm_num [splineScale]) contDiffAt_id hr

theorem native_mem {radial : ℝ} (hr : radial ∈ Ioo (0 : ℝ) 1) :
    native splineScale radial ∈ Ioo (0 : ℝ) 1 :=
  (native_interior (by norm_num [splineScale]) hr).2

theorem fitted_row_regular (data : MovingData) (param : ℝ) (band : Fin 96) {value : ℝ}
    (hv : value ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 2 (fittedRows data param band) value := by
  have hb (index : Fin 525) := FoldedSpline.basisSpline_contDiffAt (spans := 512) (by decide) index hv
  unfold fittedRows
  fun_prop (disch := assumption)

theorem fitted_jet_continuous (data : MovingData) (param : ℝ) {radial : ℝ}
    (hr : radial ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (fun arg => rowJet (fittedRows data param) (native splineScale arg)) radial := by
  have hc := (native_smooth hr).continuousAt
  have hv := native_mem hr
  have regular := fitted_row_regular data param (value := native splineScale radial)
  have values : ContinuousAt (fun value band => fittedRows data param band value) (native splineScale radial) :=
    continuousAt_pi.mpr fun band => (regular band hv).continuousAt
  have slopes : ContinuousAt (fun value band => deriv (fittedRows data param band) value) (native splineScale radial) := by
    apply continuousAt_pi.mpr
    intro band
    have hd := (regular band hv).continuousAt_fderiv (by decide)
    simpa only [fderiv_apply_one_eq_deriv] using hd.clm_apply (continuousAt_const (y := (1 : ℝ)))
  exact (values.prodMk slopes).comp (f := native splineScale) hc

theorem angle_regular_at (data : MovingData) {point : State} (hr : point.1.1 ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 (angle data) point := by
  have hf : 0 < firstScale := by norm_num [firstScale]
  have hs : 0 < secondScale := by norm_num [secondScale]
  have hz : 0 < splineScale := by norm_num [splineScale]
  have hn := (native_interior hs hr).2.1.ne'
  have hn' := (native_interior hz hr).2.1.ne'
  unfold angle seedAngle
  fun_prop (disch := assumption)

theorem scale_regular (data : MovingData) {point : State} (hr : point.1.1 ∈ Ioo (0 : ℝ) 1)
    (hpos : 0 < (baseFactors firstScale secondScale data.base point.1.1 (Real.sin (3 * point.1.2)^2)).2.1) :
    ContDiffAt ℝ 2 (scale data) point := by
  let rad := fun arg : State => arg.1.1
  let sine := fun arg : State => Real.sin (3 * arg.1.2)
  let angular := fun arg => sine arg ^ 2
  let base := data.base
  let factors := fun arg => baseFactors firstScale secondScale base (rad arg) (angular arg)
  have hrad : ContDiffAt ℝ 2 rad point := by dsimp [rad]; fun_prop
  have hsine : ContDiffAt ℝ 2 sine point := by dsimp [sine]; fun_prop
  have ha : ContDiffAt ℝ 2 angular point := hsine.pow 2
  have hm : angular point ∈ Icc (0 : ℝ) 1 := square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)
  have ht := tangent_regular base hrad ha hr hm
  have hs := slope_regular base hrad ha hr hm
  have hh := height_regular base hrad hr
  have hRay : ContDiffAt ℝ 2 (fun arg => (factors arg).1) point := by
    change ContDiffAt ℝ 2 (fun arg => 1 + rad arg^3 * angular arg * heightAt base (rad arg)^2) point
    fun_prop (disch := assumption)
  have hNorm : ContDiffAt ℝ 2 (fun arg => (factors arg).2.1) point := by
    change ContDiffAt ℝ 2 (fun arg => (factors arg).1 * tangentAt base (rad arg) (angular arg)^2 +
      rad arg^2 * ((1-rad arg)*angular arg*slopeAt base (rad arg) (angular arg)^2 +
        9*(1-angular arg)*heightAt base (rad arg)^2)) point
    fun_prop (disch := assumption)
  have hAxial : ContDiffAt ℝ 2 (fun arg => (factors arg).2.2) point := by
    change ContDiffAt ℝ 2 (fun arg => -heightAt base (rad arg) * tangentAt base (rad arg) (angular arg) -
      slopeAt base (rad arg) (angular arg)) point
    fun_prop (disch := assumption)
  have rayPos : 0 < (factors point).1 := by
    change 0 < 1 + point.1.1^3 * sine point ^ 2 * heightAt base point.1.1^2
    have := hr.1
    positivity
  have normPos : 0 < (factors point).2.1 := hpos
  have hangle := angle_regular_at data hr
  have hradNe : rad point ≠ 0 := hr.1.ne'
  have hrr := rayPos.ne'
  have hnn := normPos.ne'
  have hrn := (Real.sqrt_pos.2 rayPos).ne'
  have hnn' := (Real.sqrt_pos.2 normPos).ne'
  change ContDiffAt ℝ 2 (fun arg => Real.cos (angle data arg) / √(factors arg).1 +
    Real.sin (angle data arg) * (√(rad arg))^3 * sine arg * (factors arg).2.2 / √(factors arg).2.1) point
  fun_prop (disch := assumption)

theorem square_regular (data : MovingData) {point : State} (hr : point.1.1 ∈ Ioo (0 : ℝ) 1)
    (hpos : 0 < (baseFactors firstScale secondScale data.base point.1.1 (Real.sin (3 * point.1.2)^2)).2.1) :
    ContDiffAt ℝ 2 (square data) point := by
  have hs := scale_regular data hr hpos
  unfold square
  fun_prop (disch := assumption)

theorem hasDerivAt_rowState {rows : BandRows} {radial label : ℝ} (hr : radial ∈ Ioo (0 : ℝ) 1)
    (hrd : ∀ band, DifferentiableAt ℝ (rows band) (native splineScale radial)) :
    HasDerivAt (fun arg => rowState rows arg label)
      (velocity radial (rowJet rows (native splineScale radial)).2) radial := by
  have hn := ((native_smooth hr).differentiableAt (by decide)).hasDerivAt
  exact ((hasDerivAt_id radial).prodMk (hasDerivAt_const radial label)).prodMk
    (hasDerivAt_pi.mpr fun band => (hrd band).hasDerivAt.comp radial hn)

theorem rate_eq_derivWithin (data : MovingData) (rows : BandRows) (label : ℝ) {radial : ℝ}
    (hr : radial ∈ Ioo (0 : ℝ) 1)
    (hpos : 0 < (baseFactors firstScale secondScale data.base radial (Real.sin (3 * label)^2)).2.1)
    (hrd : ∀ band, DifferentiableAt ℝ (rows band) (native splineScale radial)) :
    rate data (radial, label) (rowJet rows (native splineScale radial)) =
      derivWithin (fun arg => square data (rowState rows arg label)) (Icc 0 1) radial := by
  have hs := square_regular data (point := rowState rows radial label) hr hpos
  have hd := ((hs.differentiableAt (by decide)).hasFDerivAt).comp_hasDerivAt radial
    (hasDerivAt_rowState (label := label) hr hrd)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  exact hd.deriv.symm

theorem rate_continuous (data : MovingData) {point : Source × Jet} (hr : point.1.1 ∈ Ioo (0 : ℝ) 1)
    (hpos : 0 < (baseFactors firstScale secondScale data.base point.1.1 (Real.sin (3 * point.1.2)^2)).2.1) :
    ContinuousAt (fun arg : Source × Jet => rate data arg.1 arg.2) point := by
  have hs := (square_regular data (point := (point.1, point.2.1)) hr hpos).continuousAt_fderiv (by decide)
  have hd := ((native_smooth hr).continuousAt_fderiv (by decide)).clm_apply (continuousAt_const (y := (1 : ℝ)))
  simp only [fderiv_apply_one_eq_deriv] at hd
  have hvel : ContinuousAt (fun arg : Source × Jet => velocity arg.1.1 arg.2.2) point := by
    apply continuousAt_const.prodMk
    apply continuousAt_pi.mpr
    intro band
    exact (show ContinuousAt (fun arg : Source × Jet => arg.2.2 band) point by fun_prop).mul
      (hd.comp (f := fun arg : Source × Jet => arg.1.1) (by fun_prop))
  exact (hs.comp (f := fun arg : Source × Jet => (arg.1, arg.2.1)) (by fun_prop)).clm_apply hvel

theorem jet_sub_lt {original rows : BandRows} {bound value : ℝ} (hb : 0 < bound)
    (close : SixJetClose original rows bound) (hv : value ∈ Ioo (0 : ℝ) 1) :
    ‖rowJet rows value - rowJet original value‖ < bound := by
  rw [Prod.norm_def, max_lt_iff]
  constructor <;> apply (pi_norm_lt_iff hb).2 <;> intro band
  · simpa [rowJet, Real.norm_eq_abs] using close band 0 (by decide) value hv
  · simpa [rowJet, Real.norm_eq_abs] using close band 1 (by decide) value hv

end Cartan.FoldedRadialRowJets
