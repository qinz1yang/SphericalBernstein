import Cartan.Lib.BindingSheetPolarSlopes
import Cartan.Lib.BindingRadiusDifferential

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BindingSheetRadiusHeight

open Folded FoldedCenterPreparation FoldedBindingCollar SharpContinuation

def logAt (param radial : ℝ) := Real.log (param * (1 - radial ^ 2) / radial ^ 2) / 2

theorem logAt_radius {param : ℝ} (positive : 0 < param) (time : ℝ) :
    logAt param (radiusAt param time) = time := by
  have power := Real.exp_pos (2*time)
  have denom : 0 < param + Real.exp (2*time) := by positivity
  rw [logAt, BindingRadiusDifferential.radius_sq positive]
  have cancel : param * (1 - param / (param + Real.exp (2*time))) /
      (param / (param + Real.exp (2*time))) = Real.exp (2*time) := by
    field_simp [positive.ne', denom.ne']
    ring
  rw [cancel, Real.log_exp]; ring

theorem radius_logAt {param radial : ℝ} (positive : 0 < param) (inside : radial ∈ Ioo 0 1) :
    radiusAt param (logAt param radial) = radial := by
  obtain ⟨time, rfl⟩ := FoldedMeridianSampling.exists_logq positive inside
  rw [logAt_radius positive]

theorem logAt_hasDerivAt {param radial : ℝ} (positive : 0 < param) (inside : radial ∈ Ioo 0 1) :
    HasDerivAt (logAt param) (-(radial * (1 - radial ^ 2))⁻¹) radial := by
  have remPos : 0 < 1 - radial ^ 2 := sub_pos.mpr (by simpa using pow_lt_one₀ inside.1.le inside.2 (by decide : 2 ≠ 0))
  have sqDeriv := (hasDerivAt_id' radial).pow 2
  have insideDeriv := (((hasDerivAt_const radial (1 : ℝ)).sub sqDeriv).const_mul param).div sqDeriv
    (pow_ne_zero 2 inside.1.ne')
  have nonzero : param * (1 - radial ^ 2) / radial ^ 2 ≠ 0 := (div_pos (mul_pos positive remPos) (sq_pos_of_pos inside.1)).ne'
  convert (insideDeriv.log nonzero).div_const 2 using 1
  · rfl
  · change -(radial * (1 - radial ^ 2))⁻¹ =
      ((param * (0 - (2:ℝ) * radial ^ (2-1:ℕ) * 1) * radial ^ 2 -
        param * (1-radial^2) * ((2:ℝ) * radial ^ (2-1:ℕ) * 1)) / (radial^2)^2) /
          (param * (1-radial^2) / radial^2) / 2
    field_simp [inside.1.ne', positive.ne', remPos.ne']
    ring

def polarHeight (param : ℝ) (height : Field ℝ) : Field ℝ := fun radial => height (logAt param radial)

theorem collar {moving : MovingData} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube moving param) {rows : BandRows} (caps : SmoothCapRows (fittedRows moving param) rows)
    (buffer : SectionBuffer (roundSection moving rows)) :
    ∃ width > (0 : ℝ), width ≤ 1 / 2 ∧ ∀ height : Field ℝ, ChamberSmooth height →
      ClosedJet param (roundSection moving rows) height → ∀ radial ∈ Ioo 0 width,
      ∀ label ∈ Ioo 0 (Real.pi / 6),
      HasDerivAt (fun value => polarHeight param height value label)
        (derivAxis 0 (polarHeight param height) radial label) radial ∧
      HasDerivAt (polarHeight param height radial) (derivAxis 1 (polarHeight param height) radial label) label ∧
      |radial * derivAxis 0 (polarHeight param height) radial label| ≤ 2 / 120000 ∧
      |derivAxis 1 (polarHeight param height) radial label| ≤ 2 / 120000 := by
  obtain ⟨width, widthPos, half, bounds⟩ := BindingSheetPolarSlopes.uniform_collar positive tube caps buffer
  refine ⟨width, widthPos, half, ?_⟩
  intro height smooth jet radial short label valid
  have inside : radial ∈ Ioo 0 1 := ⟨short.1, by linarith only [short.2, half]⟩
  let time := logAt param radial
  have recover : radiusAt param time = radial := radius_logAt positive inside
  have reg := (smooth.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show (time, label) ∈ univ ×ˢ Ioo 0 (Real.pi / 6) from ⟨trivial, valid⟩))).differentiableAt (by simp)
  have timeDer := (reg.comp (f := fun value : ℝ => (value, label)) time
    (differentiableAt_id.prodMk (differentiableAt_const label))).hasDerivAt
  have compose := timeDer.comp radial (logAt_hasDerivAt positive inside)
  change HasDerivAt (fun value => height (logAt param value) label)
    (derivAxis 0 height time label * -(radial * (1-radial^2))⁻¹) radial at compose
  have labelDer := (reg.comp (f := fun value : ℝ => (time, value)) label
    ((differentiableAt_const time).prodMk differentiableAt_id)).hasDerivAt
  obtain ⟨timeBound, labelBound⟩ := bounds height jet time label valid (recover ▸ short.2)
  rw [recover] at timeBound
  have remPos : 0 < 1 - radial ^ 2 := sub_pos.mpr (by simpa using pow_lt_one₀ inside.1.le inside.2 (by decide : 2 ≠ 0))
  refine ⟨compose.differentiableAt.hasDerivAt, labelDer, ?_, labelBound⟩
  change |radial * deriv (fun value => height (logAt param value) label) radial| ≤ _
  rw [compose.deriv]
  rw [show radial * (derivAxis 0 height time label * -(radial * (1-radial^2))⁻¹) =
    -(derivAxis 0 height time label / (1-radial^2)) by field_simp [inside.1.ne', remPos.ne'],
    abs_neg, abs_div, abs_of_pos remPos]
  exact timeBound

end Cartan.BindingSheetRadiusHeight
