import Cartan.Lib.FoldedBindingWallFactors
import Cartan.Lib.FoldedEndpointAngularFrame
import Cartan.Lib.FoldedParametricContactDensity
import Cartan.Lib.FoldedBarrierFittedRegularity

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Cartan.FoldedBindingCenterMass

open Folded FoldedCenterPreparation FoldedBindingContactGerms FoldedBindingWallFactors

def centerFactor (data : MovingData) (rows : BandRows) (param : ℝ) (site : ℝ × ℝ) :=
  timeWeight param site.1 / timeRate param site.1 *
    ‖derivAxis 1 (sectionSlice (roundSection data rows)) site.1 site.2‖ * gapFactor data rows (site.1, site.2, 0)

theorem mass_facts {data : MovingData} {rows : BandRows} {param : ℝ} (positive : 0 < param)
    (tube : BufferedTube data param) (cap : SmoothCapRows (fittedRows data param) rows)
    (buffer : SectionBuffer (roundSection data rows)) {site : ℝ × ℝ}
    (inside : site.2 ∈ Icc (0 : ℝ) wall) :
    let points := sectionSlice (roundSection data rows)
    ContDiffAt ℝ 2 (dividedMass points param) site ∧ 0 < dividedMass points param site := by
  let points := sectionSlice (roundSection data rows)
  have valid := FoldedBarrierFittedRegularity.chamber_mem inside
  have pointReg := (FoldedEndpointAngularFrame.log_slice tube (fun band => (cap band).1) buffer site.1 valid).1
  have immersed : derivAxis 1 points site.1 site.2 ≠ 0 := FoldedEndpointAngularFrame.log_immersed buffer site.1 valid
  have lengthReg := (FoldedRoundSectionRegularity.partial_smooth pointReg 1).norm ℝ immersed
  have weightReg := (FoldedParametricContactDensity.weight_regular positive site.1).comp (f := Prod.fst) site contDiffAt_fst
  have gapReg := gapFactor_smooth tube cap buffer (pos := (site.1, site.2, 0)) valid (by norm_num)
  have liftReg : ContDiffAt ℝ ∞ (fun arg : ℝ × ℝ => (arg.1, arg.2, (0 : ℝ))) site := by fun_prop
  have regular : ContDiffAt ℝ 2 (centerFactor data rows param) site :=
    ((weightReg.mul lengthReg).mul (gapReg.comp (f := fun arg : ℝ × ℝ => (arg.1, arg.2, (0 : ℝ))) site liftReg)).of_le (by simp)
  have positiveFactor : 0 < centerFactor data rows param site :=
    mul_pos (mul_pos (FoldedBarrierFittedRegularity.weight_pos positive site.1) (norm_pos_iff.mpr immersed))
      (gapFactor_positive tube cap buffer (pos := (site.1, site.2, 0)) inside (by norm_num))
  have germ : dividedMass points param =ᶠ[𝓝 site] centerFactor data rows param := by
    apply divideWall_germ (label := Prod.snd) (replace := fun arg label => (arg.1, label))
      (raw := fun (arg : ℝ × ℝ) label => timeWeight param arg.1 / timeRate param arg.1 *
        ‖derivAxis 1 points arg.1 label‖ * ∏ index : Fin 3, sliceGap (points arg.1 label) index)
      (fun _ => rfl) (fun _ => by fun_prop) _ regular
    intro arg label
    have gaps := gap_factorization data rows arg.1 label 0
    simp only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at gaps
    change (∏ index : Fin 3, sliceGap (points arg.1 label) index) = _ at gaps
    unfold centerFactor
    rw [gaps]
    change _ = (wall - label) * (timeWeight param arg.1 / timeRate param arg.1 * ‖derivAxis 1 points arg.1 label‖ * _)
    ring
  exact ⟨regular.congr_of_eventuallyEq germ, germ.self_of_nhds.symm ▸ positiveFactor⟩

end Cartan.FoldedBindingCenterMass
