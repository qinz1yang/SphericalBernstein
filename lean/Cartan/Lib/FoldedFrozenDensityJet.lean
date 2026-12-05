import Cartan.Lib.FoldedFrozenSourceCoordinates
import Cartan.Lib.FoldedParametricGapJets
import Cartan.Lib.FoldedSlabOrbitRatios
import Cartan.Lib.FoldedBindingSourceLoad

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedFrozenDensityJet

open Folded FoldedSixJetRowChart FoldedSquareTube FoldedFrozenSourceCoordinates
open FoldedBarrierFittedRegularity
open FoldedBarrierRawEuler (wall)
open FoldedPhysicalParallelCoordinates FoldedPhysicalTraceFrame
open FittedSourceTraceFrame (entry factor)

attribute [local irreducible] Folded.roundSection Folded.fittedRows Folded.dilatedSection compactNormal
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

private abbrev Joint := (Parameter × ℝ) × ℝ
private def collect (arg : Joint) : Args := (arg.1.1,arg.1.2,arg.2)
private def separate (arg : Args) : Joint := ((arg.1,arg.2.1),arg.2.2)

theorem density_chart {data : MovingData} {dim : ℕ} (hp : 0 < SharpContinuation.parameter dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim)) {site : ℝ × ℝ}
    (inside : site.1 ∈ FoldedSourceTraceJets.band) (label : site.2 ∈ Icc (0:ℝ) wall) :
    let param := SharpContinuation.parameter dim
    ∃ value : Args → ℝ, ContDiffAt ℝ 1 value (0,site) ∧ ∀ᶠ arg in 𝓝 (0,site), arg.2.2 ∈ Ioo 0 wall →
      value arg = FoldedBindingSourceLoad.density dim (sectionAt data param arg.1) arg.2.1 arg.2.2 := by
  intro param
  let base : Parameter × ℝ := (0,site.1)
  let origin : Joint := (base,site.2)
  let point := fun arg : Joint => phys data param arg.1.1 arg.1.2 arg.2
  let normal := fun arg : Joint => compactNormal (phys data param arg.1.1) arg.1.2 arg.2
  have cs : ContDiffAt ℝ 2 collect origin := by unfold collect; fun_prop
  have ss : ContDiffAt ℝ 1 separate ((0:Parameter),site) := by unfold separate; fun_prop
  have ps : ContDiffAt ℝ 2 point origin := ((phys_regular hp tube (arg := (0,site)) inside).of_le (by decide)).comp (f := collect) origin cs
  obtain ⟨nr,mr⟩ := trace_frame hp tube inside (chamber_mem label)
  have ns : ContDiffAt ℝ 2 normal origin := nr.comp (f := collect) origin cs
  let top := fun (index : Fin 3) (arg : Joint) => gap (normal arg).ofLp index
  let bot := fun (index : Fin 3) (arg : Joint) => gap (point arg).ofLp index
  obtain ⟨reserve,positive,bounds⟩ := FittedSourceTraceFrame.gap_control hp tube
  let weight := fun z => factor param (entry data param (site.1,z)) * reserve
  have ax := FittedSourceTraceFrame.entry_bounds tube inside
  have axCont := (FoldedPhysicalCenterFrame.coordinate_smooth hp ax.2).continuousAt.comp
    (f := fun z => entry data param (site.1,z)) ((((contDiffAt_piLp 2).mp (FittedSourceTraceFrame.entry_regular tube inside) 2).continuousAt).comp
    (f := fun z : ℝ => (site.1,z)) (by fun_prop))
  have wc : ContinuousAt weight site.2 := ((continuousAt_const.sub (axCont.pow 2)).sqrt).mul continuousAt_const
  have wp : 0 < weight site.2 := mul_pos (Real.sqrt_pos.mpr (sub_pos.mpr (coordinate_sq_lt hp ax.2))) positive
  have lower (index : Fin 3) : ∀ᶠ z in 𝓝[Ioo 0 wall] site.2, (weight site.2 / 2) * sourceGap z index ≤ bot index (base,z) := by
    filter_upwards [wc.continuousWithinAt.tendsto.eventually_const_lt (half_lt_self wp),self_mem_nhdsWithin] with z hz iz
    have bd := bounds (site.1,z) inside (chamber_mem (Ioo_subset_Icc_self iz)) index
    exact (mul_le_mul_of_nonneg_right hz.le (FoldedBufferedVolumeRatio.source_gap_positive iz index).le).trans (by
      simpa only [weight,point,bot,base,phys,sectionAt,rowsAt_zero,param,sourceGap,FittedSourceTraceFrame.sectionAt] using bd)
  have zero (arg : Parameter × ℝ) : top 2 (arg,wall) = 0 ∧ bot 2 (arg,wall) = 0 :=
    FoldedSlabOrbitRatios.wall_fixed_gaps data (rowsAt data param arg.1) param arg.2
  choose ratio regular agree using fun index => FoldedParametricGapJets.ratio_chart (base := base) index label (half_pos wp)
    (FoldedSlabPhysicalJets.gap_joint ns index) (FoldedSlabPhysicalJets.gap_joint ps index) (lower index)
    (fun last _ => last ▸ (zero base).2)
  have atAx : point origin 2 = coordinate param (entry data param site) := by
    have axisEq := congrArg (fun vec : Vec 4 => vec 2) (FittedSourceTraceFrame.packed hp tube inside)
    change dilatedSection param (roundSection data (fittedRows data param)) site.1 site.2 2 = coordinate param (entry data param site) at axisEq
    simpa only [point,origin,base,phys,sectionAt,rowsAt_zero] using axisEq
  have nonzero : point origin 2 ≠ 0 := atAx.trans_ne (div_pos ax.1 (denominator_pos hp ax.2)).ne'
  have radial : 1 - (point origin 2)^2 ≠ 0 := by rw [atAx]; exact (sub_pos.mpr (coordinate_sq_lt hp ax.2)).ne'
  let trace := fun arg : Joint => √(1 - (point arg 2)^2) *
    (meridianTrace (phys data param arg.1.1) (arg.1.2,arg.2) + (∑ index, -(ratio index arg)) +
      (dim-1 : ℕ) * (-(normal arg 2) / point arg 2))
  have pc := ((contDiffAt_piLp 2).mp ps 2).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have nc := ((contDiffAt_piLp 2).mp ns 2).of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)
  have tc : ContDiffAt ℝ 1 trace origin := ((contDiffAt_const.sub (pc.pow 2)).sqrt radial).mul
    (((mr.comp (f := collect) origin (cs.of_le (by decide))).add (ContDiffAt.sum fun index _ => (regular index).neg)).add
    (contDiffAt_const.mul (nc.neg.div pc nonzero)))
  refine ⟨trace ∘ separate,tc.comp (f := separate) _ ss,?_⟩
  filter_upwards [ss.continuousAt.tendsto (eventually_all.mpr agree)] with arg ha valid
  have ratios (index : Fin 3) : ratio index (separate arg) = top index (separate arg) / bot index (separate arg) :=
    ha index valid (fun last _ => last ▸ zero (separate arg).1)
  simp only [comp_apply,trace,ratios]
  rfl

theorem weighted_chart {data : MovingData} {dim : ℕ} (hp : 0 < SharpContinuation.parameter dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim)) {site : ℝ × ℝ}
    (label : site.2 ∈ Icc (0:ℝ) wall) : let param := SharpContinuation.parameter dim
    ∃ value : Args → ℝ, ContDiffAt ℝ 1 value (0,site) ∧ ∀ᶠ arg in 𝓝 (0,site),
      RadialDescent (sectionAt data param arg.1) → arg.2.2 ∈ Ioo 0 wall → value arg =
      FoldedBindingSourceLoad.density dim (sectionAt data param arg.1) (sectionBeta (sectionAt data param arg.1) arg.2.1 arg.2.2) arg.2.2 := by
  intro param
  obtain ⟨foot,fs,inside,fe⟩ := foot_chart tube (FoldedRadialRowSection.fitted_descent tube) site
  obtain ⟨trace,ts,te⟩ := density_chart hp tube (site := (foot (0,site),site.2)) inside label
  let lift := fun arg : Args => (arg.1,foot arg,arg.2.2)
  have ls : ContDiffAt ℝ 1 lift ((0:Parameter),site) := contDiffAt_fst.prodMk ((fs.of_le (by decide)).prodMk (contDiffAt_snd.comp _ contDiffAt_snd))
  refine ⟨trace ∘ lift, ts.comp (f := lift) _ ls,?_⟩
  filter_upwards [ls.continuousAt.tendsto te,fe] with arg ht hf desc valid
  exact (ht valid).trans (congrArg (fun angle => FoldedBindingSourceLoad.density dim (sectionAt data param arg.1) angle arg.2.2) (hf desc))

end Cartan.FoldedFrozenDensityJet
