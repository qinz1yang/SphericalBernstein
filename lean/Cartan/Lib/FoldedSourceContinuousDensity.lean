import Cartan.Lib.FoldedSourceTraceWall
import Cartan.Lib.SourceMeridianFirstJet
import Cartan.Lib.FoldedBindingSourceLoad

noncomputable section

open Function Set Filter
open scoped ContDiff Topology

namespace Cartan.FoldedSourceContinuousDensity

open Folded FoldedSourceTraceJets FoldedRowBanachParameter FittedSourceTraceFrame FoldedSourceTraceWall
open FoldedPhysicalTraceFrame FoldedPhysicalParallelCoordinates

set_option maxHeartbeats 1000000

def extended (data : MovingData) (dim : ℕ) (arg : Joint) :=
  let param := SharpContinuation.parameter dim
  let field := joined (ray data param)
  let normals := joined (FoldedSourceTraceWall.normal data param)
  Real.sqrt (1 - field arg 2 ^ 2) * (meridianTrace (ray data param arg.1.1) (arg.1.2,arg.2) +
    (∑ index : Fin 3, -(closedGap normals index arg / closedGap field index arg)) +
    (dim - 1 : ℕ) * (-(normals arg 2) / field arg 2))

theorem equals_density (data : MovingData) (dim : ℕ) {arg : Joint} (off : arg.2 ≠ wall) :
    extended data dim arg = FoldedBindingSourceLoad.density dim
      (roundSection data (rowsAt data (SharpContinuation.parameter dim) arg.1.1)) arg.1.2 arg.2 := by
  simp only [extended, gapRatio _ off]
  rfl

theorem extended_continuousAt {data : MovingData} {dim : ℕ} (positive : 0 < SharpContinuation.parameter dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim)) {site : Site} (hb : site.1 ∈ band) (hl : site.2 ∈ half) :
    ContinuousAt (extended data dim) (((0 : Parameter),site.1),site.2) := by
  let param := SharpContinuation.parameter dim
  let arg : Joint := ((0,site.1),site.2)
  let field := joined (ray data param)
  let normals := joined (FoldedSourceTraceWall.normal data param)
  have hs : ContDiffAt ℝ 2 field arg := ray_regular positive tube hb
  let incl := fun s : Site => (((0 : Parameter),s.1),s.2)
  have hd : DifferentiableAt ℝ (uncurry (ray data param 0)) site := by
    have reg := hs.comp (f := incl) site (by dsimp [incl]; fun_prop)
    simpa only [field, joined, incl, comp_def, uncurry_def] using reg.differentiableAt (by decide)
  have rank : Injective (fderiv ℝ (uncurry (ray data param 0)) site) := by
    simpa only [ray, physical, rowsAt, model_zero, sectionAt, param] using physical_rank positive tube hb (half_signed hl)
  have goodFrame := SourceMeridianFirstJet.frame_of_rank hd (physical_unit positive tube _) rank
  obtain ⟨normalsReg, traceCont⟩ := frame_regular_two (family := ray data param) (point := arg) hs goodFrame
  have pointCont := (contDiffAt_piLp 2).mp hs 2
  have normalCont := (contDiffAt_piLp 2).mp normalsReg 2
  have den : field arg 2 ≠ 0 := by
    have bounds := entry_bounds tube hb
    have eqn := dilated_coordinate positive (sectionAt data param) site.1 site.2 (compact_unit tube _ _ _) bounds.2
    have nz : coordinate param (entry data param site) ≠ 0 :=
      (div_pos bounds.1 (denominator_pos positive bounds.2)).ne'
    simpa only [field, arg, ray, physical, joined, rowsAt, model_zero, sectionAt] using eqn.trans_ne nz
  have gaps (index : Fin 3) : ContinuousAt (fun q : Joint => -(closedGap normals index q / closedGap field index q)) arg := by
    have top := closedGap_cont (field := normals) normalsReg (fun base => (vanishing data param base).2) index
    have bottom := closedGap_cont (field := field) (hs.of_le (by decide)) (fun base => (vanishing data param base).1) index
    exact (top.div bottom (denominator_positive positive tube hb hl index).ne').neg
  have total : ContinuousAt (fun q : Joint => ∑ index : Fin 3, -(closedGap normals index q / closedGap field index q)) arg := by
    simp only [Fin.sum_univ_three]
    exact ((gaps 0).add (gaps 1)).add (gaps 2)
  exact (continuousAt_const.sub (pointCont.continuousAt.pow 2)).sqrt.mul
    ((traceCont.add total).add
      (continuousAt_const.mul (normalCont.continuousAt.neg.div pointCont.continuousAt den)))

end Cartan.FoldedSourceContinuousDensity
