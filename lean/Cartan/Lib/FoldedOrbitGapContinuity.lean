import Cartan.Lib.FoldedOrbitGapForms

noncomputable section

open Set Filter
open scoped Topology

namespace Cartan.FoldedOrbitGapContinuity

open FoldedOrbitGapForms

theorem cross_continuous : Continuous (fun pair : Vec 3 × Vec 3 => crossVec pair.1 pair.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro index
  fin_cases index <;> simp [cross_apply] <;> fun_prop

theorem extend_normal_bound {curve : ℝ → Vec 3} {domain : Set ℝ} {label constant : ℝ} (index : Fin 3)
    (mem : label ∈ closure domain) (smooth : ContDiffAt ℝ 2 curve label)
    (positive : 0 ≤ constant * sliceGap (curve label) index)
    (bound : ∀ arg ∈ domain, |sliceGap (direction (crossVec (curve arg) (deriv curve arg))) index| ≤
      constant * sliceGap (curve arg) index) :
    |sliceGap (direction (crossVec (curve label) (deriv curve label))) index| ≤ constant * sliceGap (curve label) index := by
  let cross := fun arg => crossVec (curve arg) (deriv curve arg)
  by_cases zero : cross label = 0
  · change |sliceGap (direction (cross label)) index| ≤ _
    rw [zero]
    simpa only [direction, smul_zero, show sliceGap (0 : Vec 3) index = 0 by
      simpa using gap_smul 0 (0 : Vec 3) index, abs_zero] using positive
  have tangent : ContDiffAt ℝ 1 (deriv curve) label := smooth.derivWithin (by norm_num)
  have crossCont : ContinuousAt cross label := cross_continuous.continuousAt.comp
    (smooth.continuousAt.prodMk tangent.continuousAt)
  have dirCont : ContinuousAt (fun arg => direction (cross arg)) label :=
    (crossCont.norm.inv₀ (norm_ne_zero_iff.mpr zero)).smul crossCont
  haveI := mem_closure_iff_nhdsWithin_neBot.mp mem
  apply le_of_tendsto_of_tendsto (b := 𝓝[domain] label) ((gap_continuous index).continuousAt.comp dirCont).abs.continuousWithinAt
    (continuousAt_const.mul ((gap_continuous index).continuousAt.comp smooth.continuousAt)).continuousWithinAt
  exact Filter.mem_of_superset self_mem_nhdsWithin bound

end Cartan.FoldedOrbitGapContinuity
