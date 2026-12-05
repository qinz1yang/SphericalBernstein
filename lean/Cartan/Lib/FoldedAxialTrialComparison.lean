import Cartan.Lib.FoldedAxialBarrierContact
import Cartan.Lib.FoldedEulerNumeratorRegularity
import Cartan.Lib.FoldedBarrierAmplitudeTransfer

noncomputable section

namespace Cartan.FoldedAxialTrialComparison

open Set Folded FoldedEulerNumeratorRegularity FoldedAxialBarrierContact
open scoped ContDiff

abbrev limit : ℝ := 1 / 2 ^ 20
abbrev window := Icc (-limit) limit
def axialShape (time : ℝ) := profile (Real.exp time)

theorem shape_regular : ContDiff ℝ ∞ axialShape := by unfold axialShape profile; fun_prop

theorem shape_bound {time : ℝ} (ht : Real.exp time ≤ 3/8) : |axialShape time| ≤ 1 := by
  rw [abs_le]; unfold axialShape profile
  have bound := sq_le_sq' (by linarith [Real.exp_pos time] : -(3/8) ≤ Real.exp time) ht
  constructor <;> nlinarith [sq_nonneg (Real.exp time)]

theorem fitted_drop {data : MovingData} {param time label amp : ℝ} (cylinder : CylinderBounds data param)
    (inside : regular time label) (small : |amp| ≤ limit) :
    amp * (contactTrace (angularSlice data param) param (radialTrial axialShape amp) time label -
      contactTrace (angularSlice data param) param (radialTrial axialShape 0) time label) ≤ -(amp^2) := by
  have fit := (cylinder.ends time label amp inside.2 small).1 inside.1
  have trialEq : (fun xx _ => amp * (1 - 4 * Real.exp (2*xx)) : Field ℝ) = radialTrial axialShape amp := by
    funext xx zz
    simp only [radialTrial,axialShape,profile,two_mul,Real.exp_add,pow_two]
  have zeroEq : radialTrial axialShape 0 = fun _ _ => 0 := by funext _ _; simp [radialTrial]
  unfold contactDrop at fit
  simpa only [trialEq,zeroEq] using fit

def DerivativeClose (actual reference : ℝ → ℝ) (amp : ℝ) :=
  ∃ value, HasDerivAt (fun scale => actual scale - reference scale) value amp ∧ |value| ≤ 1/4

theorem signed_transfer {actual reference : ℝ → ℝ} {amp : ℝ}
    (close : ∀ scale ∈ window, DerivativeClose actual reference scale) (small : amp ∈ window)
    (fitted : amp * (reference amp - reference 0) ≤ -(amp^2)) :
    amp * (actual amp - actual 0) ≤ -(3/4) * amp^2 := by
  have bound := FoldedBarrierAmplitudeTransfer.increment_error (before := reference) (after := actual)
    (loss := 1/4) (abs_le.mpr small) (fun scale hs => (close scale (abs_le.mp hs)).choose_spec.1.differentiableAt) (by
      intro scale hs
      obtain ⟨value,hv,estimate⟩ := close scale (abs_le.mp hs)
      change |deriv (fun scale => actual scale - reference scale) scale| ≤ _
      rwa [hv.deriv])
  convert FoldedBarrierAmplitudeTransfer.signed_drop fitted bound using 1 <;> ring

end Cartan.FoldedAxialTrialComparison
