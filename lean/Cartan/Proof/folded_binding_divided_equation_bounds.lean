import Cartan.Spec.folded_binding_divided_equation_bounds
import Cartan.Lib.BindingDividedRayCoordinates
import Cartan.Lib.BindingDividedSignedRay

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open Folded FoldedBindingCollar SharpContinuation BindingDiskAngularInversion BindingPolarMetricModel
open BindingDividedPolarJet BindingDividedRayJet BindingDividedRayCoordinates

set_option maxHeartbeats 1500000

attribute [local irreducible] roundSection sectionSlice parallelSlice radiusAt angular column

theorem folded_binding_divided_equation_bounds : Cartan.Spec.folded_binding_divided_equation_bounds := by
  intro data param positive tube rows regular
  dsimp only
  intro buffer polar diskWidth diskPos bound boundPos limit limitPos
  obtain ⟨delta,deltaPos,uniform⟩ := BindingDividedPolarJet.uniform polar
  let width := min limit (min polar.width (min diskWidth (min delta (delta / bound))))
  have widthPos : 0 < width := lt_min limitPos (lt_min polar.positive (lt_min diskPos (lt_min deltaPos (div_pos deltaPos boundPos))))
  refine ⟨width,widthPos,min_le_left ..,?_⟩
  intro scalar disk
  let eqn := dividedEquation param (roundSection data rows) scalar
  have cuts {time : ℝ} (small : radiusAt param time < width) :
      radiusAt param time < polar.width ∧ radiusAt param time < diskWidth ∧
      radiusAt param time < delta ∧ bound * radiusAt param time < delta := by
    obtain ⟨_,hp,hd,hs,hb⟩ := (show radiusAt param time < limit ∧ radiusAt param time < polar.width ∧
      radiusAt param time < diskWidth ∧ radiusAt param time < delta ∧ radiusAt param time < delta / bound by
        simpa only [width,lt_min_iff] using small)
    exact ⟨hp,hd,hs,by simpa [mul_comm] using (lt_div_iff₀ boundPos).mp hb⟩
  have good {time label amp : ℝ} (small : radiusAt param time < width)
      (valid : label ∈ Icc 0 (Real.pi / 6)) (gate : amp ∈ heightWindow) :
      Good polar (location param time label amp) (valueAt polar scalar (location param time label amp))
        (gradientAt polar scalar (location param time label amp)) := by
    obtain ⟨hp,hd,hs,hb⟩ := cuts small
    have full : label ∈ labels := ⟨by linarith [valid.1,Real.pi_pos],valid.2⟩
    have unit := FoldedEndpointAngularFrame.parallel_unit tube regular buffer time full amp
    rw [ray_eq positive tube regular buffer polar hp valid amp] at unit
    have radPos := BindingRadiusDifferential.radius_pos positive time
    have size : ‖radiusAt param time • matrixPart (angular polar (location param time label amp))‖ ≤ radiusAt param time := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos radPos]
      exact mul_le_of_le_one_right radPos.le ((matrixPart_norm _).trans_eq unit)
    obtain ⟨hv,hg⟩ := disk_jet disk boundPos.le radPos hd size
    exact uniform _ _ _ (by rwa [abs_of_pos radPos]) (hv.trans_lt hb) (hg.trans_lt hb) label valid amp gate
  have reflect (time label amp : ℝ) (small : radiusAt param time < width) (valid : label ∈ labels) :
      eqn ((time,-label),-amp) = -eqn ((time,label),amp) :=
    BindingDividedSignedRay.reflected positive tube regular buffer disk time label amp valid (cuts small).2.1
  have ends {time label : ℝ} (small : radiusAt param time < width) (valid : label ∈ Icc 0 (Real.pi/6)) :
      eqn ((time,label),-heightCap) < 0 ∧ 0 < eqn ((time,label),heightCap) := by
    have err (amp : ℝ) (gate : amp ∈ heightWindow) : |eqn ((time,label),amp) - Real.sin amp| < Real.sin heightCap := by
      change |dividedEquation _ _ _ _ - _| < _
      rw [equation_eq positive tube regular buffer polar scalar (cuts small).1 valid amp]
      exact (good small valid gate).1
    have hn := (abs_lt.mp (err (-heightCap) (by constructor <;> norm_num [heightCap]))).2
    have hp := (abs_lt.mp (err heightCap (by constructor <;> norm_num [heightCap]))).1
    rw [Real.sin_neg] at hn
    exact ⟨by linarith only [hn],by linarith only [hp]⟩
  have transverse {time label amp : ℝ} (small : radiusAt param time < width) (valid : label ∈ Icc 0 (Real.pi/6))
      (gate : amp ∈ heightWindow) : ∃ rate : ℝ, HasDerivAt (fun arg => eqn ((time,label),arg)) rate amp ∧ 1/2 ≤ rate :=
    ⟨partialAt polar scalar (location param time label amp) 2,
      angle_equation positive tube regular buffer polar disk (cuts small).1 (cuts small).2.1 valid amp,
      (good small valid gate).2.1.le⟩
  constructor
  · rintro ⟨⟨time,label⟩,amp⟩ mem
    exact (BindingDividedSignedRay.regular_at positive tube regular buffer disk time label amp mem.1.2
      (cuts mem.1.1).2.1).continuousAt.continuousWithinAt
  · rintro ⟨time,label⟩ mem amp _
    exact BindingDividedSignedRay.regular_at positive tube regular buffer disk time label amp
      ⟨by linarith [mem.2.1,Real.pi_pos],mem.2.2.le⟩ (cuts mem.1).2.1
  · rintro ⟨time,label⟩ mem
    rcases le_total 0 label with pos | neg
    · exact ends mem.1 ⟨pos,mem.2.2⟩
    · obtain ⟨hn,hp⟩ := ends mem.1 (show -label ∈ Icc 0 (Real.pi/6) from ⟨neg_nonneg.mpr neg,neg_le.mp mem.2.1⟩)
      have left := reflect time label heightCap mem.1 mem.2
      have right := reflect time label (-heightCap) mem.1 mem.2
      rw [neg_neg] at right
      change eqn ((time,label),-heightCap) < 0 ∧ 0 < eqn ((time,label),heightCap)
      exact ⟨by linarith only [right,hp],by linarith only [left,hn]⟩
  · rintro ⟨time,label⟩ mem amp gate
    rcases le_total 0 label with pos | neg
    · exact transverse mem.1 ⟨pos,mem.2.2⟩ gate
    · have negGate : -amp ∈ heightWindow := ⟨neg_le_neg gate.2,neg_le.mp gate.1⟩
      obtain ⟨rate,der,lower⟩ := transverse mem.1
        (show -label ∈ Icc 0 (Real.pi/6) from ⟨neg_nonneg.mpr neg,neg_le.mp mem.2.1⟩) negGate
      have back : HasDerivAt (fun val => -eqn ((time,-label),-val)) rate amp := by
        simpa only [Function.comp_def, Pi.neg_def, mul_neg_one, neg_neg] using (der.comp amp (hasDerivAt_neg' (x := amp))).neg
      refine ⟨rate,back.congr_of_eventuallyEq (Eventually.of_forall ?_),lower⟩
      intro val
      change eqn ((time,label),val) = -eqn ((time,-label),-val)
      rw [reflect time label val mem.1 mem.2,neg_neg]
  · rintro ⟨time,label⟩ mem amp _
    exact reflect time label amp mem.1 mem.2
  · rintro ⟨time,label⟩ mem amp gate
    have estimate := slope_le positive tube regular buffer polar disk (cuts mem.1).1 (cuts mem.1).2.1 mem.2 amp
    have boundSq := (good mem.1 (Ioo_subset_Icc_self mem.2) gate).2.2
    exact (Real.sqrt_le_sqrt (estimate.trans boundSq.le)).trans_eq (Real.sqrt_sq (by norm_num : 0 ≤ slopeCap))

end Cartan.Proof
